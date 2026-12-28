-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Sec7Alignment

/-!
# Spin averages over marked holes

A cutoff on the point count is continuous on the configuration space.
The same nonnegative test estimate used for the Palm law then applies
to marks with bounded counts, on windows with few flips.
-/

@[expose] public section
noncomputable section

namespace HubbardSurface.Sec7

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface.Sec1
open HubbardTexture (TorMom)
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ComplexConjugate ENNReal


open scoped BoundedContinuousFunction

def countTest {d : ℕ} {ℓ : ℝ} (K : ℕ) : PointConfig d ℓ →ᵇ ℝ := by
  let f (ξ : PointConfig d ℓ) : ℝ := if ξ.1 ≤ K then 1 else 0
  have hc : Continuous f := by
    rw [continuous_sigma_iff]
    intro n
    change Continuous (fun _ : Quotient (symSetoid (Cube d ℓ) n) =>
      if n ≤ K then (1 : ℝ) else 0)
    exact continuous_const
  refine ⟨⟨f, hc⟩, 1, fun x y => ?_⟩
  change dist (f x) (f y) ≤ 1
  rw [Real.dist_eq]
  unfold f
  split_ifs <;> norm_num

lemma countTest_bounds {d : ℕ} {ℓ : ℝ} (K : ℕ) (ξ : PointConfig d ℓ) :
    0 ≤ countTest K ξ ∧ countTest K ξ ≤ 1 := by
  change 0 ≤ (if ξ.1 ≤ K then (1 : ℝ) else 0) ∧ (if ξ.1 ≤ K then (1 : ℝ) else 0) ≤ 1
  split_ifs <;> norm_num

lemma exists_countTest {d : ℕ} {ℓ : ℝ} (μ : ProbabilityMeasure (PointConfig d ℓ))
    {β : ℝ} (hβ : 0 < β) :
    ∃ K : ℕ, 1 - β ≤ ∫ ξ, countTest K ξ ∂(μ : Measure (PointConfig d ℓ)) := by
  have ht : Tendsto (fun K => ∫ ξ, countTest K ξ ∂(μ : Measure (PointConfig d ℓ)))
      atTop (𝓝 (∫ _ξ, (1 : ℝ) ∂(μ : Measure (PointConfig d ℓ)))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun K => (countTest K).continuous.aestronglyMeasurable) (integrable_const 1)
      (fun K => Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (countTest_bounds K ξ).1]
        exact (countTest_bounds K ξ).2) (Eventually.of_forall fun ξ => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ξ.1] with K hK
    exact (ite_eq_left hK).symm
  rw [integral_const, probReal_univ, one_smul] at ht
  obtain ⟨K, hk⟩ := (ht.eventually (lt_mem_nhds (by linarith : 1 - β < 1))).exists
  exact ⟨K, hk.le⟩

lemma grid_card_le (d : Dim) (L : ℕ) [NeZero L] {R ℓ : ℝ} (hR : 0 < R)
    (y : Site d.toNat L) (X : Finset (Site d.toNat L)) :
    (X ∩ typicalWindowBox d L R ℓ y).card ≤ (otherGridConfig d L R ℓ hR y X).1 + 1 := by
  let D := X ∩ typicalWindowBox d L R ℓ y
  let T := Finset.univ.filter fun a : ↥(typicalWindowBox d L R ℓ 0) =>
    y + a.1 ≠ y ∧ y + a.1 ∈ X
  have hs : D.erase y ⊆ T.image (fun a => y + a.1) := by
    intro z hz
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hz
    obtain ⟨hX, hW⟩ := Finset.mem_inter.mp hm
    have hmem : z - y ∈ typicalWindowBox d L R ℓ 0 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      simpa [Pi.sub_apply] using (Finset.mem_filter.mp hW).2 j
    refine Finset.mem_image.mpr ⟨⟨z - y, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      add_sub_cancel y z⟩
    simpa only [add_sub_cancel] using And.intro hne hX
  have h := (Finset.card_le_card hs).trans Finset.card_image_le
  change D.card ≤ T.card + 1
  by_cases hy : y ∈ D
  · rw [Finset.card_erase_of_mem hy] at h
    omega
  · rw [Finset.erase_eq_of_notMem hy] at h
    omega

namespace Retained

variable {d : Dim} {L : ℕ} [NeZero L] {R : ℝ} {h : ℕ} (A : Retained d L R h)


def spinAt (ℓ : ℝ) (a : A.Label) (x : Site d.toNat L) :=
  ∑ X, basisProb (A.hole a) X *
    ∑ y ∈ X ∩ typicalWindowBox d L R 1 x, A.spinRatio a X (typicalWindowBox d L R ℓ y)

lemma spinAt_nonneg (ℓ : ℝ) (a : A.Label) (x : Site d.toNat L) : 0 ≤ A.spinAt ℓ a x :=
  Finset.sum_nonneg fun X _ => mul_nonneg (basisProb_nonneg (A.hole_state a).1 X)
    (Finset.sum_nonneg fun _ _ => div_nonneg (A.score_nonneg _ _ _) (sq_nonneg _))

lemma sum_spinAt (ℓ : ℝ) :
    ∑ a, A.weight a * ∑ x, A.spinAt ℓ a x =
      ((typicalWindowBox d L R 1 0).card : ℝ) * A.averagedSpin ℓ := by
  rw [averagedSpin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm _ (A.weight a)]
  congr 1
  unfold spinAt
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← Finset.mul_sum, mul_left_comm, typicalWindowBox_mass_transport d L R 1 X
    (fun y => A.spinRatio a X (typicalWindowBox d L R ℓ y))]

def spinCost (ℓ : ℝ) (k : A.BoxIndex) (x : Site d.toNat L) :=
  A.cost ℓ k x + A.localFlips (ℓ + 2) k x

lemma spinCost_nonneg (ℓ : ℝ) (k : A.BoxIndex) (x : Site d.toNat L) :
    0 ≤ A.spinCost ℓ k x :=
  add_nonneg (A.cost_nonneg _ k x) (A.localFlips_nonneg _ k x)

lemma spinAt_cutoff (k : A.BoxIndex) {x : Site d.toNat L}
    (hx : x ∈ A.plateau k.1.1 k.2)
    {ℓ β : ℝ} {K : ℕ} (hℓ : 0 < ℓ) (hβ : 0 < β) (hw : 4 * (ℓ + 3) ≤ A.t)
    (ht : ThinCells A ℓ β ((K : ℝ) + 1))
    (hc : A.spinCost ℓ k x ≤ β * (ℓ ^ d.toNat / 2)) :
    (1 - 28 * β) * (∑ X, basisProb (A.hole k.1) X *
      markSum d L R ℓ A.Rpos (countTest K) x X) ≤ A.spinAt ℓ k.1 x := by
  have hmag : A.magCost k x ≤ β * (ℓ ^ d.toNat / 2) :=
    (le_add_of_nonneg_left (A.defect_nonneg (ℓ + 2) k x)).trans
      ((le_add_of_nonneg_right (A.localFlips_nonneg (ℓ + 2) k x)).trans hc)
  have hf := (le_add_of_nonneg_left (A.cost_nonneg ℓ k x)).trans hc
  unfold spinAt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (basisProb_nonneg (A.hole_state _).1 _)
  rw [markSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  change (1 - 28 * β) * (if (otherGridConfig d L R ℓ A.Rpos y X).1 ≤ K then 1 else 0) ≤ _
  split_ifs with hK
  · rw [mul_one]
    refine A.spinRatio_lower k hx (Finset.mem_inter.mp hy).2 hℓ hβ hw ht hmag hf X ?_
    exact_mod_cast (grid_card_le d L A.Rpos y X (ℓ := ℓ)).trans (Nat.add_le_add_right hK 1)
  · rw [mul_zero]
    exact div_nonneg (A.score_nonneg _ _ _) (sq_nonneg _)

lemma spin_upper {ℓ β K : ℝ} (hℓ : 0 < ℓ) (hp : A.ρ.IsPositive)
    (ht : ThinCells A ℓ β K) (hK : 1 ≤ K) :
    typicalHoleSpinNorm d L R ℓ h A.ρ ≤ 1 + 2 * β := by
  have hpt (X : Finset (Site d.toNat L)) (y : Site d.toNat L) :
      condBoxSpinSq A.ρ X (typicalWindowBox d L R ℓ y) /
        (1 / 2 * ((typicalWindowBox d L R ℓ y).card : ℝ)) ^ 2 ≤ 1 + 2 * β := by
    have hW := Finset.card_pos.mpr ⟨y, window_self d L A.Rpos hℓ y⟩
    refine (condBoxSpinSq_div_bounds hp X _ hW).2.1.trans ?_
    refine add_le_add le_rfl ?_
    rw [div_le_iff₀ (Nat.cast_pos.mpr hW), typicalWindowBox_card_eq_zero, mul_assoc]
    linarith only [ht.large, hK]
  have hh := A.hpos
  unfold typicalHoleSpinNorm
  calc
    _ ≤ ∑ X, holeSetProb A.ρ X * ((h : ℝ)⁻¹ * ∑ _y ∈ X, (1 + 2 * β)) :=
      Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hpt X y) (by positivity))
        (holeSetProb_nonneg_of_pos hp X)
    _ = (h : ℝ)⁻¹ * (∑ X, holeSetProb A.ρ X * (X.card : ℝ)) * (1 + 2 * β) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ = _ := by rw [A.total_holes, inv_mul_cancel₀ hh.ne', one_mul]

lemma spin_lower {ℓ β K u : ℝ} (hℓ : 0 < ℓ) (hp : A.ρ.IsPositive)
    (ht : ThinCells A ℓ β K) (hu : 0 < u) (hβ : 32 * β ≤ 1)
    (hvol : 1 - β ≤ (A.scaledPlateau - A.centerAvg (A.spinCost ℓ) / u) * rhoStarConst d)
    (hmark : ∀ k : A.BoxIndex, ∀ x ∈ A.plateau k.1.1 k.2, A.spinCost ℓ k x ≤ u →
      ((typicalWindowBox d L R 1 0).card : ℝ) * ((R ^ d.toNat)⁻¹ * rhoStarConst d) *
        (1 - 32 * β) ≤ A.spinAt ℓ k.1 x) :
    1 - 57 * β ≤ typicalHoleSpinNorm d L R ℓ h A.ρ := by
  let B := A.selected (A.spinCost ℓ) u
  let b : ℝ := (typicalWindowBox d L R 1 0).card
  let r := (R ^ d.toNat)⁻¹ * rhoStarConst d
  have hb : 0 < b := Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨0, window_self d L A.Rpos one_pos 0⟩)
  have hv : (1 - β) * h ≤ (∑ a, A.weight a * ((B a).card : ℝ)) * r := by
    have he := hvol.trans (mul_le_mul_of_nonneg_right
      (A.selected_volume_lower (A.spinCost ℓ) hu (fun k x _ => A.spinCost_nonneg ℓ k x))
      (rhoStarConst_pos d).le)
    rw [← le_div_iff₀ A.hpos]
    refine he.trans (le_of_eq ?_)
    unfold B r; ring
  have hl : (∑ a, A.weight a * ((B a).card : ℝ)) * (b * r * (1 - 32 * β)) ≤
      b * A.averagedSpin ℓ := by
    rw [← A.sum_spinAt, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (A.weight_nonneg a)
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (B a)) (fun x _ _ => A.spinAt_nonneg ℓ a x))
    intro x hx
    obtain ⟨i, hi, hxi⟩ := A.selected_mem hx
    exact hmark ⟨a, i⟩ x hi hxi
  have hprod : (1 - β) * (1 - 32 * β) ≤ typicalHoleSpinNorm d L R ℓ h A.ρ + 24 * β := by
    apply le_of_mul_le_mul_left _ (mul_pos hb A.hpos)
    have h1 := mul_le_mul_of_nonneg_right hv (mul_nonneg hb.le (sub_nonneg.mpr hβ))
    have h2 := mul_le_mul_of_nonneg_left (A.aggregated_transfer hp ht hℓ) hb.le
    linarith only [h1, hl, h2]
  nlinarith [sq_nonneg β]

end Retained
end HubbardSurface.Sec7
