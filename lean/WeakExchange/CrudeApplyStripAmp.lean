-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyStripSplit
import Mathlib

/-! # Partial exterior resolution in the glued vacancy gauge -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply.Strip

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney JointState Reading
open scoped ComplexConjugate Matrix

variable {d : Dim} {L : ℕ} [NeZero L] {W : Region d L}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {c : Sites d L → ι} {A : Finset ι} {u : ↥Wᶜ → ↥A}
  (hc : ∀ y : ↥Wᶜ, (u y).val = c y.val)
  (hE : ∀ x, x ∈ Wᶜ ↔ c x ∈ A)

omit [Fintype ι] in
include hc hE in
lemma cell_sites (S : Finset ↥W) (T : Finset ↥Wᶜ) (j : ↥A) :
    cellSites c (whole W S T) j.val = upSet Wᶜ (cellSites u T j) := by
  ext x
  simp only [Body.cellSites,Finset.mem_filter,Finset.mem_univ,true_and,upSet,Finset.mem_map,
    Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨he,hx⟩
    have hy : x ∈ Wᶜ := (hE x).mpr (he.symm ▸ j.property)
    let y : ↥Wᶜ := ⟨x,hy⟩
    exact ⟨y,⟨Subtype.ext ((hc y).trans he),fun h => hx ((right_mem W S T y).mpr h)⟩,rfl⟩
  · rintro ⟨y,⟨he,hy⟩,rfl⟩
    exact ⟨(hc y).symm.trans (congrArg Subtype.val he),mt (right_mem W S T y).mp hy⟩

omit [Fintype ι] in
include hc hE in
lemma product_cells (S : Finset ↥W) (T : Finset ↥Wᶜ) (ω : ↥A → Label ↥Wᶜ)
    (σ : Cfg ↥W) (τ : Cfg ↥Wᶜ) :
    extProdVec c A (whole W S T) (liftLabels Wᶜ ω) (stitch W σ τ) =
      ∏ j, cellVec (cellSites u T j) (ω j) τ := by
  unfold extProdVec
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [cell_sites hc hE S T j, liftLabels, cell_pull]
  simp only [stitch_r]

include hE in
lemma partial_sum (S : Finset ↥W) (T : Finset ↥Wᶜ) (p : Labels d L A)
    (v : Cfg (Sites d L) → ℂ) (hv : Dummy (whole W S T) v) (σ : Cfg ↥W) :
    partAmpl c A (whole W S T) p v (stitch W σ 0) =
      ∑ τ : Cfg ↥Wᶜ, conj (extProdVec c A (whole W S T) p (stitch W σ τ)) *
        v (stitch W σ τ) := by
  let Z := extSpinSites c A (whole W S T)
  have hW (x : ↥W) : x.val ∉ Z := by
    intro hx
    exact Finset.mem_compl.mp ((hE _).mpr (mem_extSpinSites_iff.mp hx).1) x.property
  have h0 : ∀ x ∈ Z, stitch W σ 0 x = 0 := by
    intro x hx
    exact stitch_r W σ 0 ⟨x,(hE _).mpr (mem_extSpinSites_iff.mp hx).1⟩
  unfold partAmpl partialInner
  rw [ite_eq_left h0,sum_stitch W,Finset.sum_eq_single σ]
  · refine Finset.sum_congr rfl fun τ _ => ?_
    split
    · rfl
    · rename_i hn
      push Not at hn
      obtain ⟨x,hx,hn⟩ := hn
      by_cases hw : x ∈ W
      · simp [stitch,hw] at hn
      have hh : x ∈ whole W S T := by
        by_contra h
        exact hx (mem_extSpinSites_iff.mpr ⟨(hE x).mp (Finset.mem_compl.mpr hw),h⟩)
      have hne : stitch W σ τ x ≠ 0 := by simpa [stitch,hw] using hn
      rw [hv _ ⟨x,hh,hne⟩,mul_zero]
  · intro ρ _ hn
    refine Finset.sum_eq_zero fun τ _ => ite_eq_right fun he => hn ?_
    exact funext fun x => by simpa only [stitch_l] using he x.val (hW x)
  · simp

def phase (W : Region d L) (X : Region d L) : ℂ :=
  (pairGauge (stdSign _) (regionGlueSign W) X : ℂ)

lemma phase_sq (W X : Region d L) : phase W X * phase W X = 1 := by
  unfold phase
  exact_mod_cast pairGauge_sq (stdSign _) (regionGlueSign W) X

lemma phase_unit (W X : Region d L) : ‖phase W X‖ = 1 := by
  have hh := congrArg norm (phase_sq W X)
  rw [norm_mul,norm_one] at hh
  nlinarith [norm_nonneg (phase W X)]

variable (ω : ↥A → Label ↥Wᶜ) (ψ : State d L κ) (i : κ)
    (S : Finset ↥W) (T : Finset ↥Wᶜ)

/-- Projection of the physical state before evaluation of the moving hole. -/
def resolved (c : Sites d L → ι) (A : Finset ι) (W : Region d L) (ω : ↥A → Label ↥Wᶜ)
    (ψ : State d L κ) (i : κ) (X : Region d L) (ρ : Cfg (Sites d L)) : ℂ :=
  phase W X * partAmpl c A X (liftLabels Wᶜ ω) (holeVec (fun η => ψ η i) X) ρ

include hc hE in
theorem resolve_pad (σ : Cfg ↥W) (hs : ∀ x ∈ S, σ x = 0) :
    resolved c A W ω ψ i (whole W S T) (stitch W σ 0) =
      partialLabelFock W u ω ψ i (mkConf S σ) T := by
  rw [resolved, partial_sum hE S T _ _ (holeVec_dummy _ _),Finset.mul_sum]
  unfold partialLabelFock
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [product_cells hc hE S T ω σ τ,holeVec_eq,holeVec_eq]
  simp only [dummy_iff]
  by_cases ht : ∀ y ∈ T, τ y = 0
  · rw [ite_eq_left ⟨hs,ht⟩,ite_eq_left ht,partialSliceWave,← mk_stitch,regionGauge,holes_mkConf]
    unfold phase
    ring
  · rw [ite_eq_right (fun h => ht h.2),ite_eq_right ht]
    simp only [mul_zero]

/-- The same phase on the other holes multiplies all moving-hole amplitudes. -/
lemma resolve_active (c : Sites d L → ι) (X : Region d L) (x : Sites d L)
    (ρ : Cfg (Sites d L)) :
    phase W X * partAmpl c A (insert x X) (liftLabels Wᶜ ω)
        (sector (fun η => ψ η i) X x) ρ =
      amp (regionGlueSign W).sgn (resolved c A W ω ψ i) X x ρ := by
  rw [sector,partAmpl_amp]
  exact (amp_pairGauge (stdSign _) (regionGlueSign W)
    (fun Z => partAmpl c A Z (liftLabels Wᶜ ω) (holeVec (fun η => ψ η i) Z)) X x ρ).symm

def active (c : Sites d L → ι) (A : Finset ι) (W : Region d L) (ω : ↥A → Label ↥Wᶜ)
    (ψ : State d L κ) (i : κ) (X : Region d L) (x : Sites d L) :=
  partAmpl c A (insert x X) (liftLabels Wᶜ ω) (sector (fun η => ψ η i) X x)

include hc hE in
lemma active_right (σ : Cfg ↥W) (hs : ∀ x ∈ S, σ x = 0) (y : ↥Wᶜ) :
    phase W (whole W S T) * active c A W ω ψ i (whole W S T) y.val (stitch W σ 0) =
      (-1:ℂ)^S.card * annihilate y (partialLabelFock W u ω ψ i (mkConf S σ)) T := by
  rw [active,resolve_active,annihilate_apply_eq_amp,amp,amp]
  by_cases hy : y ∈ T
  · simp [hy]
  rw [ite_eq_right (mt (right_mem W S T y).mp hy),ite_eq_right hy,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,sign_right,whole_right,resolve_pad hc hE ω ψ i S _ σ hs,
    jwSign_eq_prod_stdSign]
  push_cast
  ring

include hc hE in
lemma active_left (σ : Cfg ↥W) (hs : ∀ z ∈ S, σ z = 0) (x : ↥W) (hx : x ∉ S)
    (hσ : σ x = 0) :
    phase W (whole W S T) * active c A W ω ψ i (whole W S T) x.val (stitch W σ 0) =
      (jwSign x S : ℂ) * partialLabelFock W u ω ψ i (mkConf (insert x S) σ) T := by
  have hz : ∀ z ∈ insert x S, σ z = 0 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hσ
    · exact hs z hz
  rw [active,resolve_active,amp,ite_eq_right (mt (left_mem W S T x).mp hx),Pi.smul_apply,
    smul_eq_mul,sign_left,whole_left,resolve_pad hc hE ω ψ i _ _ σ hz]

end WeakExchange.CrudeApply.Strip
