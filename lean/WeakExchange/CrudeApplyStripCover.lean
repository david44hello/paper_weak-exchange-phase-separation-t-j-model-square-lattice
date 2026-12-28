-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyStripIntegral
public import WeakExchange.JointCharges
public import WeakExchange.HotCubesPrice
public import WeakExchange.CellSurfacePlacement
import Mathlib

/-! # The strip in Side.cost distributed over the original surface cubes -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply.Strip

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney JointState Reading
open scoped ComplexConjugate Matrix

open WeakExchange.Geometry
open HubbardTexture (sq2)

private lemma sum_partition {α β : Type} (S : Finset α) (U : Finset β) (p : α → β → Prop)
    [∀ a, DecidablePred (p a)]
    (h : ∀ y ∈ U, ∃ a ∈ S, p a y ∧ ∀ b ∈ S, p b y → b = a) (g : β → ℝ) :
    ∑ y ∈ U, g y = ∑ a ∈ S, ∑ y ∈ U.filter (p a), g y := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨a,ha,hp,hu⟩ := h y hy
  rw [Finset.sum_eq_single a,ite_eq_left hp]
  · exact fun b hb hn => ite_eq_right (fun h => hn (hu b hb h))
  · exact fun hh => (hh ha).elim

variable {d : Dim} {L : ℕ} [NeZero L] {W : Region d L}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {τ : ℝ} {P : Finset (Region d L)}
    (s : Side W τ P ι κ)
variable {R w ζ ς : ℝ} {kc q : ℕ} {O : Region d L}
    (hq : 0 < q) (hd : q ∣ L) (hR : 0 < R) (hw : 1 ≤ 10*w*R) (hz : 4*ζ ≤ 10*w)
    (hloc : ∀ z ∈ corners d L q,
      ((cube q z) ∩ thicken d (10*w*R) (rim d W ∪ rim d Wᶜ)).Nonempty →
        z ∈ surfaceCubes d q O)

/-- The actual snapped surfaces satisfy the collar localization property
at every sample, even those with zero weight. -/
lemma snapped_cover {m l : ℕ} (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    (hcollar : 10*w*R + 6*(l:ℝ) ≤ (q:ℝ)) (hL : 2 ≤ L)
    (a : Sample d L q m l) (O : Region d L) :
    ∀ z ∈ corners d L q,
      ((cube q z) ∩ thicken d (10*w*R) (rim d (inside O a) ∪ rim d (inside O a)ᶜ)).Nonempty →
        z ∈ surfaceCubes d q O := by
  intro z hz hn
  have := hp.l_pos
  refine CellSurface.collar_localized_of_shift_approx (v := shiftToSite a.1)
    hL hq (D := 2*l) (by omega) (by push_cast; linarith) ?_ ?_ ?_ hz hn
  · intro i
    dsimp [shiftToSite]
    rw [ZMod.val_natCast_of_lt ((a.1 i).isLt.trans_le hqL)]
    exact (a.1 i).isLt
  · intro x hx
    obtain ⟨y,hy,hd⟩ := exists_mem_shiftSet_lt_two_l_of_mem_snappedSurface hp hx
    exact ⟨y - shiftToSite a.1, mem_shiftSet.mp hy, by simpa using hd⟩
  · intro x hx
    obtain ⟨y,hy,hd⟩ := exists_not_mem_shiftSet_lt_two_l_of_not_mem_snappedSurface hp hx
    exact ⟨y - shiftToSite a.1,fun h => hy (mem_shiftSet.mpr h),by simpa using hd⟩

include hq hd hR hz hloc in
lemma covered_start (e) (he : e ∈ nearSurfaceBonds d L W Finset.univ (4*ζ*R))
    (hi : W.Nonempty) :
    ∃ z ∈ surfaceCubes d q O, e.1 ∈ cube q z ∧
      ∀ b ∈ surfaceCubes d q O, e.1 ∈ cube q b → b = z := by
  have hx := (Finset.mem_filter.mp he).2
  have hx' := Finset.mem_compl.mp (crudeLayer_subset_compl W _ _ hx)
  refine HotCubes.mem_surfaceCubes_of_rescaledDist_le hq hd hR hi hloc hx' ?_
  rw [GluePrice.rescaledDist,GluePrice.distSet,dite_eq_left hi,← Whitney.torusDist_eq_inf' hi]
  exact (div_le_iff₀ hR).mpr ((mem_crudeLayer_iff.mp hx).2.2.trans
    (mul_le_mul_of_nonneg_right hz hR.le))

include hq hd hR hw hloc in
lemma covered_edge (e) (he : e ∈ boundary d L W) :
    ∃ z ∈ surfaceCubes d q O, e.2 ∈ cube q z ∧
      ∀ b ∈ surfaceCubes d q O, e.2 ∈ cube q b → b = z := by
  obtain ⟨hm,ha⟩ := Finset.mem_filter.mp he
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
  refine HotCubes.mem_surfaceCubes_of_rescaledDist_le hq hd hR ⟨_,hx⟩ hloc
    (Finset.mem_compl.mp hy) ((div_le_iff₀ hR).mpr ?_)
  have h1 := (GluePrice.distSet_le_of_mem e.2 hx).trans
    (GluePrice.torusMaxDist_le_one_of_adj ha.symm)
  exact (show (GluePrice.distSet e.2 W : ℝ) ≤ 1 by exact_mod_cast h1).trans hw

include hq hd hR hw hz hloc in
theorem strip_sum (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) :
    s.strip R ζ ς kc ω = ∑ z ∈ surfaceCubes d q O, localStrip s R ζ ς kc ω (cube q z) := by
  unfold localStrip
  rw [Finset.sum_add_distrib]
  unfold Side.strip
  refine congrArg₂ (· + ·) ?_ ?_
  · have hh := sum_partition (surfaceCubes d q O)
      (nearSurfaceBonds d L W Finset.univ (4*ζ*R)) (fun z e => e.1 ∈ cube q z)
      (fun e he => covered_start hq hd hR hz hloc e he s.nonempty)
      (fun e => s.bond ς kc ω (fun _ => 1) e.1 e.2)
    refine hh.trans (Finset.sum_congr rfl fun z _ => Finset.sum_congr ?_ fun _ _ => rfl)
    ext e
    simp only [nearSurfaceBonds,Finset.mem_filter,mem_crudeLayer_iff,Finset.mem_univ,
      true_and,and_assoc,and_left_comm,and_comm]
  · exact sum_partition _ (boundary d L W) (fun z e => e.2 ∈ cube q z)
      (covered_edge hq hd hR hw hloc) (crossing s ς kc ω)

include hq hd hR hw hz hloc in
theorem full_charge {I J : Region d L} (K : Cells d L R w)
    (ω : ReadSpace W τ P ι) {μ : ℝ} (hμ : 0 ≤ μ) (hr : 1 ≤ R) (hw' : 2 ≤ w)
    (hζ : 4*ζ+1/R ≤ 1) (hς : 0 < ς) {u : Spinor} (hu : sq2 u = 1) (kc : ℕ)
    (hD : deepSites R w ζ W ⊆ layer I J) (he : layer I J ⊆ Wᶜ) (η b : ℝ) :
    s.cost I J R w ς μ b kc u (s.nonfull K η) (s.mNonfull K η) ω ≤
      (∑ z ∈ surfaceCubes d q O, R^2 * localQ s R ζ ς kc (cube q z) ω) +
        ∑ z ∈ activeBoxes K W, s.localCost ς ζ μ η b kc u K ω z := by
  refine (s.cost_le K ω hμ hr hw' hζ hς hu kc hD he η b).trans (add_le_add ?_ le_rfl)
  rw [strip_sum s hq hd hR hw hz hloc, Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (strip_le_localQ ..) (sq_nonneg R)

section Average

variable {A : Finset ι} {c : Sites d L → ι} (t : Side W τ P ↥A κ)
    (hc : ∀ y : ↥Wᶜ, (t.cell y).val = c y.val) (hE : ∀ x, x ∈ Wᶜ ↔ c x ∈ A)
    {l : ℕ} (hl : 5 ≤ l) (hp : IsCellPartition d l c A)
    (hL : 2^kc ∣ L) (hς : 0 < ς) (hs : ς < 1) (hτ : 0 < τ)

include hq hd hR hw hz hloc hc hE hl hp hL hς hs hτ in
theorem strip_average :
    (∫ ω, R^2 * t.strip R ζ ς kc ω ∂readMeasure W τ P ↥A) ≤
      ∑ z ∈ surfaceCubes d q O, R^2 * qCube t R ζ ς kc q z := by
  have hi (z) := (integral_localQ t hc hE kc hl hp hL hς hs (cube q z) ζ R).1
  have hh := (integral_univ t hc hE kc hl hp hL hς hs hτ ζ R).1
  rw [integral_const_mul, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg R)
  unfold qCube
  rw [← integral_finsetSum _ (fun z _ => hi z)]
  refine integral_mono hh (integrable_finsetSum _ fun z _ => hi z) fun ω => ?_
  rw [strip_sum t hq hd hR hw hz hloc]
  exact Finset.sum_le_sum fun _ _ => strip_le_localQ ..

end Average

end WeakExchange.CrudeApply.Strip
