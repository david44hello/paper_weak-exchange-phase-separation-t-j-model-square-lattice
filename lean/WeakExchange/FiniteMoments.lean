-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Surface
import Mathlib

/-! # Finite label laws preserving a finite list of expectations exactly -/

@[expose] public section
noncomputable section
namespace WeakExchange.Moments
open MeasureTheory Filter Module

variable {X E : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On the essential span of a centered vector of observations, a
supporting hyperplane through zero would force a smaller essential span. -/
lemma origin_mem {g : X → E} (hg : Integrable g μ) (hzero : ∫ x, g x ∂μ = 0)
    (hs : ∀ V : Submodule ℝ E, (∀ᵐ x ∂μ, g x ∈ V) → V = ⊤)
    {A : Set E} (ha : ∀ᵐ x ∂μ, g x ∈ A) : (0:E) ∈ convexHull ℝ A := by
  let C := convexHull ℝ A
  have hc : Convex ℝ C := convex_convexHull ℝ A
  have hgc : ∀ᵐ x ∂μ, g x ∈ C := ha.mono fun _ h => subset_convexHull ℝ A h
  let D := affineSpan ℝ C
  have hd : ∀ᵐ x ∂μ, g x ∈ D := hgc.mono fun _ h => subset_affineSpan ℝ C h
  have hD : (0:E) ∈ D := by
    rw [← hzero]
    exact D.convex.integral_mem D.closed_of_finiteDimensional hd hg
  have hdir : D.direction = ⊤ := hs _ (hd.mono fun x hx => by
    simpa using D.vsub_mem_direction hx hD)
  have htop : D = ⊤ := (AffineSubspace.direction_eq_top_iff_of_nonempty (s := D) ⟨0,hD⟩).mp hdir
  have hint := hc.interior_nonempty_iff_affineSpan_eq_top.mpr htop
  by_contra hz
  obtain ⟨f,hne,hf⟩ := geometric_hahn_banach_of_nonempty_interior_point hc
    (show (0:E) ∉ interior C from fun h => hz (interior_subset h)) hint
  have hnn : 0 ≤ᵐ[μ] (fun x => -f (g x)) := hgc.mono fun x hx =>
    neg_nonneg.mpr ((hf _ hx).trans_eq (map_zero f))
  have he : (∫ x, -f (g x) ∂μ) = 0 := by
    rw [integral_neg, f.integral_comp_comm hg, hzero, map_zero,neg_zero]
  have he' := (integral_eq_zero_iff_of_nonneg_ae hnn (f.integrable_comp hg).neg).mp he
  have hk : LinearMap.ker f.toLinearMap = ⊤ := hs _ (he'.mono fun x hx => by
    change -f (g x) = 0 at hx
    exact LinearMap.mem_ker.mpr (neg_eq_zero.mp hx))
  exact hne (ContinuousLinearMap.ext fun x =>
    LinearMap.mem_ker.mp (show x ∈ LinearMap.ker f.toLinearMap by rw [hk]; trivial))


theorem centered_mem {f : X → E} (hf : Integrable f μ) (hzero : ∫ x, f x ∂μ = 0)
    {A : Set E} (ha : ∀ᵐ x ∂μ, f x ∈ A) : (0:E) ∈ convexHull ℝ A := by
  classical
  have hp : ∃ n : ℕ, ∃ S : Submodule ℝ E, finrank ℝ S = n ∧ ∀ᵐ x ∂μ, f x ∈ S :=
    ⟨_,⊤,rfl,ae_of_all _ fun _ => Submodule.mem_top⟩
  obtain ⟨S,hd,hS⟩ := Nat.find_spec hp
  obtain ⟨π,hπ⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let P := π.toContinuousLinearMap
  let g := fun x => P (f x)
  have hg := P.integrable_comp hf
  have hi : (∫ x, g x ∂μ) = 0 := by
    unfold g
    rw [P.integral_comp_comm hf,hzero,map_zero]
  have he : ∀ᵐ x ∂μ, S.subtype (g x) = f x := by
    refine hS.mono fun x hx => ?_
    have hv := LinearMap.congr_fun hπ (⟨f x,hx⟩ : S)
    exact congrArg S.subtype hv
  have hmin (V : Submodule ℝ S) (hv : ∀ᵐ x ∂μ, g x ∈ V) : V = ⊤ := by
    have hh : ∀ᵐ x ∂μ, f x ∈ V.map S.subtype :=
      (hv.and he).mono fun x hx => ⟨g x,hx.1,hx.2⟩
    have ht : finrank ℝ S ≤ finrank ℝ (V.map S.subtype) := by
      rw [hd]
      exact Nat.find_min' hp ⟨V.map S.subtype,rfl,hh⟩
    by_contra hne
    exact (not_lt.mpr (ht.trans (Submodule.finrank_map_le S.subtype V))) (Submodule.finrank_lt hne)
  have hv : ∀ᵐ x ∂μ, g x ∈ S.subtype ⁻¹' A :=
    (ha.and he).mono fun x hx => by rw [Set.mem_preimage,hx.2]; exact hx.1
  have hh := origin_mem hg hi hmin hv
  have hh' : (0:E) ∈ S.subtype '' convexHull ℝ (S.subtype ⁻¹' A) :=
    ⟨0,hh,map_zero S.subtype⟩
  rw [S.subtype.image_convexHull] at hh'
  exact convexHull_mono (Set.image_preimage_subset S.subtype A) hh'



theorem finite_mean {f : X → E} (hf : Integrable f μ) {T : Set X}
    (ht : ∀ᵐ x ∂μ, x ∈ T) :
    ∃ (n : ℕ) (π : Law (Fin n)) (x : Fin n → X), (∀ i, x i ∈ T) ∧
      ∑ i, π.weight i • f (x i) = ∫ x, f x ∂μ := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let m := ∫ x, f x ∂μ
  let g := fun x => f x - m
  have hg : Integrable g μ := hf.sub (integrable_const _)
  have he : ∫ x, g x ∂μ = 0 := by
    unfold g
    rw [integral_sub hf (integrable_const m),integral_const,probReal_univ,one_smul,sub_self]
  have hmem := centered_mem hg he (A := g '' T) (ht.mono fun x hx => ⟨x,hx,rfl⟩)
  rw [convexHull_eq] at hmem
  obtain ⟨ι,t,w,z,hw,hw₁,hz,hm⟩ := hmem
  let e := (Fintype.equivFin ↥t).symm
  have hw' : ∑ i, w (e i).val = 1 := by
    rw [Equiv.sum_comp e (fun j : ↥t => w j.val),Finset.sum_coe_sort,hw₁]
  let π : Law (Fin (Fintype.card ↥t)) := ⟨fun i => w (e i).val,fun i => hw _ (e i).property,hw'⟩
  choose x hx hx' using fun i => hz _ (e i).property
  refine ⟨_,π,x,hx,?_⟩
  have hs : ∑ i, w (e i).val • g (x i) = 0 := by
    simp only [hx']
    rw [Equiv.sum_comp e (fun j : ↥t => w j.val • z j.val),Finset.sum_coe_sort t (fun i => w i • z i)]
    simpa only [Finset.centerMass,hw₁,inv_one,one_smul] using hm
  simp only [g,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hw',one_smul] at hs
  exact sub_eq_zero.mp hs



/-- Exact simultaneous quadrature on any prescribed conull set. -/
theorem finite_law {ι : Type} [Fintype ι] {f : ι → X → ℝ}
    (hf : ∀ i, Integrable (f i) μ) {T : Set X} (ht : ∀ᵐ x ∂μ, x ∈ T) :
    ∃ (n : ℕ) (π : Law (Fin n)) (x : Fin n → X), (∀ i, x i ∈ T) ∧
      ∀ j, π.mean (fun i => f j (x i)) = ∫ y, f j y ∂μ := by
  let F := fun x i => f i x
  have hi : Integrable F μ := (integrable_pi_iff).mpr hf
  obtain ⟨n,π,x,hx,he⟩ := finite_mean hi ht
  refine ⟨n,π,x,hx,fun j => ?_⟩
  have hh := congrFun he j
  have hc := (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).integral_comp_comm hi
  change (∫ y, f j y ∂μ) = (∫ y, F y ∂μ) j at hc
  rw [hc]
  simpa only [Law.mean,F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hh

end WeakExchange.Moments
