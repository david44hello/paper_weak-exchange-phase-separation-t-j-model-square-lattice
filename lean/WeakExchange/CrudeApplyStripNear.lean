-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyStripFiltered
import Mathlib

/-! # Modified exterior bonds in the near strip, excluding the crossing edges -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply.Strip

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney JointState Reading
open scoped ComplexConjugate Matrix

open HotCubes
variable {d : Dim} {L : ℕ} [NeZero L] {W : Region d L}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {τ : ℝ} {P : Finset (Region d L)}
    (s : Side W τ P ι κ)
    {κ' : Type} [Fintype κ'] {q kc : ℕ} {R w ζ ς : ℝ} {O : Region d L}

/-- The mask of the fixed trial on the first exterior. The mask may
come from a different purification on the same read space. -/
def maskedNear (t : Side W τ P ι κ') (R w ζ ς : ℝ) (kc : ℕ) (S : Region d L)
    (ω : ReadSpace W τ P ι) : ℝ :=
  ∑ e ∈ nearSurfaceBonds d L W Finset.univ (4*ζ*R),
    t.bond ς kc ω (fun x => s.keep R w ω x * globalChiS R S x) e.1 e.2

def nearConst (d : Dim) : ℝ := max 2 (9 * (d.toNat:ℝ) * Real.pi^2)

lemma nearConst_nn (d : Dim) : 0 ≤ nearConst d :=
  (by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _)

lemma maskedNear_nn (t : Side W τ P ι κ') (R w ζ ς : ℝ) (kc : ℕ) (S : Region d L)
    (ω : ReadSpace W τ P ι) :
    0 ≤ maskedNear s t R w ζ ς kc S ω :=
  Finset.sum_nonneg fun _ _ => t.bond_nn ..

lemma keep_on_layer (hR : 0 < R) (hw : 1 ≤ w) (hzR : 4*ζ + 1/R ≤ 1)
    (ω : ReadSpace W τ P ι) (S : Region d L) :
    maskedNear s s R w ζ ς kc S ω =
    ∑ e ∈ nearSurfaceBonds d L W Finset.univ (4*ζ*R),
      s.bond ς kc ω (globalChiS R S) e.1 e.2 := by
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨hm,ha⟩ := Finset.mem_filter.mp he
  have hx : depth R W e.1 ≤ 4*ζ :=
    (div_le_iff₀ hR).mpr (mem_crudeLayer_iff.mp ha).2.2
  have hy := depth_step (W := W) hR (Finset.mem_filter.mp hm).2.symm
  have hk₁ : s.keep R w ω e.1 = 1 := keepWeight_eq_one_of_le_one hw
    (s.bound ω e.1).1.2 (by linarith [show 0 < 1/R by positivity])
  have hk₂ : s.keep R w ω e.2 = 1 := keepWeight_eq_one_of_le_one hw
    (s.bound ω e.2).1.2 (by linarith)
  simp only [Side.bond,exteriorPair,weightedG,hk₁,hk₂,one_mul]

lemma hot_weight_on_layer (hR : 0 < R) (hw : 1 ≤ w) (hzR : 4*ζ + 1/R ≤ 1)
    (ω : ReadSpace W τ P ι) (K : Cells d L R w) (N H : Region d L) (q kc : ℕ) (ς : ℝ) :
    maskedNear s s R w ζ ς kc (hotBoundary d R q W H) ω =
    ∑ e ∈ nearSurfaceBonds d L W Finset.univ (4*ζ*R),
      s.bond ς kc ω (hotKeepWeight K q W N H) e.1 e.2 := by
  rw [keep_on_layer s hR hw hzR]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨hm,ha⟩ := Finset.mem_filter.mp he
  have hx : GluePrice.rescaledDist R W e.1 ≤ 4*ζ := by
    simp only [GluePrice.rescaledDist,GluePrice.distSet,dite_eq_left s.nonempty,
      ← Whitney.torusDist_eq_inf' s.nonempty]
    exact (div_le_iff₀ hR).mpr (mem_crudeLayer_iff.mp ha).2.2
  have hy : GluePrice.rescaledDist R W e.2 ≤ 4*ζ + 1/R := by
    have ht := (abs_le.mp (GluePrice.abs_rescaledDist_sub_le hR W e.2 e.1)).2
    rw [Whitney.torusMaxDist_of_adj (Finset.mem_filter.mp hm).2.symm,Nat.cast_one] at ht
    linarith
  let D := hotNonFullRegion K q W N H
  have hk₁ : GluePrice.keepWeight R w W D e.1 = 1 :=
    GluePrice.keepWeight_of_le_one hw _ (hx.trans (by linarith [show 0 < 1/R by positivity]))
  have hk₂ : GluePrice.keepWeight R w W D e.2 = 1 :=
    GluePrice.keepWeight_of_le_one hw _ (hy.trans hzR)
  dsimp only [D] at hk₁ hk₂
  simp only [Side.bond,exteriorPair,weightedG,hotKeepWeight,hk₁,hk₂,one_mul]

/-- Every term on the right is a cold original cube. The surface-edge
component is used only as a nonnegative part of the original price. -/
theorem modified_le_cold
    (hq : 0 < q) (hd : q ∣ L) (hR : 2 ≤ R) (hw : 1 ≤ w)
    (hz : 0 < ζ) (hz' : ζ ≤ 1/100) (hzR : 4*ζ+1/R ≤ 1)
    (hς : 0 < ς) (hs : ς ≤ 1) (hL : 2^kc ∣ L)
    (hac : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hloc : ∀ z ∈ corners d L q,
      ((cube q z) ∩ thicken d (10*w*R) (rim d W ∪ rim d Wᶜ)).Nonempty →
        z ∈ surfaceCubes d q O)
    (K : Cells d L R w) (Q B : Sites d L → ℝ) (ω : ReadSpace W τ P ι) :
    maskedNear s s R w ζ ς kc (hotBoundary d R q W (hotCubes d q R O Q B)) ω ≤
      nearConst d * ∑ z ∈ coldCubes d q R O Q B, localQ s R ζ ς kc (cube q z) ω := by
  rw [hot_weight_on_layer s (by linarith : 0 < R) hw hzR ω K ∅]
  refine (near_modified s ω hq hd hR hw hz hz' hzR hς hs hL hac hloc K ∅ Q B).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [localQ,mul_add]
  refine add_le_add ?_ ?_
  · refine le_trans (mul_le_mul_of_nonneg_right (show 2 ≤ nearConst d from le_max_left _ _)
      (Finset.sum_nonneg fun _ _ => s.bond_nn ..)) ?_
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => crossing_nn ..)) (nearConst_nn d)
  · rw [div_mul_eq_mul_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Finset.sum_nonneg fun _ _ => vacancy_nn ..)) (sq_nonneg R)

private lemma row_dist {α β : Type} [Fintype β] (G : Matrix α β ℂ) (u v : α) :
    ∑ t, ‖G u t - G v t‖^2 =
      ((G*Gᴴ) u u - (G*Gᴴ) u v - (G*Gᴴ) v u + (G*Gᴴ) v v).re := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib,Complex.re_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [show G u t * star (G u t) - G u t * star (G v t) - G v t * star (G u t) +
      G v t * star (G v t) = (G u t - G v t) * star (G u t - G v t) by
        rw [star_sub]; ring]
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- Only the unnormalized Gram matrix enters an exterior bond.
These are exactly the mass and pair identities of the first-side trace. -/
theorem bond_of_pair (t : Side W τ P ι κ') (ω : ReadSpace W τ P ι)
    (hm : t.mass ω = s.mass ω) (hp : t.pair ω = s.pair ω)
    (ς : ℝ) (kc : ℕ) (φ : Sites d L → ℝ) (x y : Sites d L) :
    t.bond ς kc ω φ x y = s.bond ς kc ω φ x y := by
  have ht : t.χ ω = s.χ ω := congrArg Pair.χ hp
  have he : t.normalized ς kc ω = s.normalized ς kc ω := by
    unfold Side.normalized Side.matrixField
    rw [hp, ht]
  let D := scalarSiteDiag d L φ
  have hg : (D * t.filtered ς kc ω) * (D * t.filtered ς kc ω)ᴴ =
      (D * s.filtered ς kc ω) * (D * s.filtered ς kc ω)ᴴ := by
    rw [weighted_gram_left (t.filtered_gram ς kc ω) D,
        weighted_gram_left (s.filtered_gram ς kc ω) D,he,hm]
  rw [← bond_columns t,← bond_columns s]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hy := row_dist (D * t.filtered ς kc ω) (y,j) (x,j)
  rw [hg,← row_dist] at hy
  simpa only [D,scalarSiteDiag,Matrix.diagonal_mul] using hy

/-- First argument supplies the mask. The second supplies the Fock input.
The two purification dimensions may differ. -/
theorem maskedNear_of_pair (t : Side W τ P ι κ') (ω : ReadSpace W τ P ι)
    (hm : t.mass ω = s.mass ω) (hp : t.pair ω = s.pair ω)
    (R w ζ ς : ℝ) (kc : ℕ) (S : Region d L) :
    maskedNear s t R w ζ ς kc S ω = maskedNear s s R w ζ ς kc S ω :=
  Finset.sum_congr rfl fun _ _ => bond_of_pair s t ω hm hp _ _ _ _ _

end WeakExchange.CrudeApply.Strip
