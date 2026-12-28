-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Sec7TorusGrid
public import HubbardSurface.Sec5Localize
import all HubbardSurface.Sec5Localize

/-!
# From typical sites to typical holes

The configuration defined using a translated sampling grid agrees with the one
defined in the spinful occupation basis. The double counting identity then
expresses the law at a typical hole in terms of sums over site windows.
-/

@[expose] public section
noncomputable section

namespace HubbardSurface.Sec7

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface.Sec1
open scoped BigOperators Matrix ComplexOrder ENNReal

lemma otherWindowHoleConfig_eq_grid (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ)
    (hR : 0 < R) (x : Site d.toNat L) (S : Finset (Site d.toNat L × Fin 2)) :
    otherWindowHoleConfig d L R ℓ hR x S = otherGridConfig d L R ℓ hR x (emptySites S) := by
  let H := (typicalWindowBox d L R ℓ x).filter fun y =>
    y ≠ x ∧ (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S
  let T := Finset.univ.filter fun a : ↥(typicalWindowBox d L R ℓ 0) =>
    x + a.1 ≠ x ∧ x + a.1 ∈ emptySites S
  have hsub (y : ↥H) : y.1 - x ∈ typicalWindowBox d L R ℓ 0 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero] using
      (Finset.mem_filter.mp (Finset.mem_filter.mp y.2).1).2 j
  have hT (y : ↥H) : (⟨y.1 - x, hsub y⟩ : ↥(typicalWindowBox d L R ℓ 0)) ∈ T := by
    have hy := (Finset.mem_filter.mp y.2).2
    simpa only [T, emptySites, Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel] using hy
  have hH (a : ↥T) : x + a.1.1 ∈ H := by
    obtain ⟨hne, hem⟩ := (Finset.mem_filter.mp a.2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩,
      hne, (Finset.mem_filter.mp hem).2⟩
    simpa [Pi.add_apply] using (Finset.mem_filter.mp a.1.2).2 j
  let e : ↥H ≃ ↥T :=
    { toFun := fun y => ⟨⟨y.1 - x, hsub y⟩, hT y⟩
      invFun := fun a => ⟨x + a.1.1, hH a⟩
      left_inv := fun y => Subtype.ext (add_sub_cancel x y.1)
      right_inv := fun a => Subtype.ext (Subtype.ext (add_sub_cancel_left x a.1.1)) }
  have hc : H.card = T.card := by simpa only [Fintype.card_coe] using Fintype.card_congr e
  let σ := H.equivFin.symm.trans (e.trans T.equivFin)
  unfold otherWindowHoleConfig otherGridConfig indexedConfig
  refine Sec5.pointConfig_eq_of_bij hc _ _ σ (fun i => ?_)
  refine Subtype.ext (funext fun j => ?_)
  change (windowCoord ((H.equivFin.symm i).1 j - x j) : ℝ) / R =
    (windowCoord ((T.equivFin.symm (σ i)).1.1 j) : ℝ) / R
  simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

lemma sum_basisProb_emptySites {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : Module.End ℂ (Fock (V × Fin 2))) (f : Finset V → ℝ) :
    ∑ S, basisProb ρ S * f (emptySites S) = ∑ X, holeSetProb ρ X * f X := by
  unfold holeSetProb
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun S _ => ?_
  change basisProb ρ S * f (emptySites S) =
    ∑ X, (if emptySites S = X then basisProb ρ S else 0) * f X
  simp [ite_mul]

/-- Sum the observable over all possible marks in the central unit window. -/
def markSum (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (hR : 0 < R)
    (Φ : PointConfig d.toNat ℓ → ℝ) (x : Site d.toNat L) (X : Finset (Site d.toNat L)) : ℝ :=
  ∑ x₀ ∈ X ∩ typicalWindowBox d L R 1 x, Φ (otherGridConfig d L R ℓ hR x₀ X)

/-- Finite-volume Campbell identity, with the exact lattice cardinality before taking limits. -/
theorem typicalHole_campbell {d : Dim} {L : ℕ} [NeZero L] {R ℓ : ℝ} (hR : 0 < R)
    {h : ℕ} (hh1 : 1 ≤ h) (hhN : h ≤ torusSites d L)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    (hsupp : LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - h))
    (Φ : PointConfig d.toNat ℓ → ℝ) (hΦc : Continuous Φ) (hΦ1 : ∀ ζ, |Φ ζ| ≤ 1) :
    ((h : ℝ) * ((typicalWindowBox d L R 1 0).card : ℝ)) *
      (∫ ζ, Φ ζ ∂(typicalHoleProcessLaw d L R ℓ hR h hh1 hhN ρ hpos htr hsupp :
        Measure (PointConfig d.toNat ℓ))) =
      ∑ X, holeSetProb ρ X * ∑ x, markSum d L R ℓ hR Φ x X := by
  rw [Sec5.integral_typicalHoleProcessLaw hR hh1 hhN ρ hpos htr hsupp Φ hΦc hΦ1]
  simp_rw [otherWindowHoleConfig_eq_grid]
  let f (X : Finset (Site d.toNat L)) := ∑ x₀ ∈ X, Φ (otherGridConfig d L R ℓ hR x₀ X)
  have hh : (h : ℝ) ≠ 0 := by positivity
  rw [sum_basisProb_emptySites ρ f, ← mul_assoc, mul_right_comm (h : ℝ), mul_inv_cancel₀ hh,
    one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  unfold markSum
  rw [typicalWindowBox_mass_transport d L R 1 X (fun x₀ => Φ (otherGridConfig d L R ℓ hR x₀ X)),
    mul_left_comm]

/-- The centered sum can be evaluated from the outer window alone. -/
lemma markSum_restrict (d : Dim) (L : ℕ) [NeZero L] {R ℓ : ℝ} (hR : 0 < R)
    (hℓ : 0 < ℓ) (hL : (ℓ + 2) * R < (L : ℝ) / 2)
    (Φ : PointConfig d.toNat ℓ → ℝ) (x : Site d.toNat L) (X : Finset (Site d.toNat L)) :
    let W := typicalWindowBox d L R (ℓ + 2) x
    let T := Finset.univ.filter fun a : ↥W => a.1 ∈ X
    markSum d L R ℓ hR Φ x (T.image Subtype.val) = markSum d L R ℓ hR Φ x X := by
  intro W T
  have he (y : Site d.toNat L) : y ∈ T.image Subtype.val ↔ y ∈ W ∧ y ∈ X := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.2, (Finset.mem_filter.mp ha).2⟩
    · rintro ⟨hy, hyX⟩
      exact ⟨⟨y, hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyX⟩, rfl⟩
  have hB : typicalWindowBox d L R 1 x ⊆ W := by
    intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    have h := (Finset.mem_filter.mp hy).2 j
    constructor <;> nlinarith [h.1, h.2]
  unfold markSum
  refine Finset.sum_congr ?_ fun y hy => ?_
  · ext y
    rw [Finset.mem_inter, he, Finset.mem_inter]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hB h.2, h.1⟩, h.2⟩⟩
  · have hyB := (Finset.mem_inter.mp hy).2
    unfold otherGridConfig
    congr 2
    ext a
    have hw : y + a.1 ∈ W := by
      refine ((typicalWindowBox_shift_iff d L hR hℓ hL hyB _).mp ?_).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      simpa [Pi.add_apply] using (Finset.mem_filter.mp a.2).2 j
    simp only [Finset.mem_filter, he, hw, true_and]

/-- A uniform lower estimate for the grid laws applies to the sum over all marks
by linearity, before comparison with the mixed state. -/
lemma markSum_quasiFree_lower (d : Dim) (L : ℕ) [NeZero L] {R ℓ : ℝ}
    (hR : 0 < R) (hℓ : 0 < ℓ) (hL : (ℓ + 2) * R < (L : ℝ) / 2)
    (x : Site d.toNat L)
    (hG : (ballMat d L R (kappaConst d) x (typicalWindowBox d L R (ℓ + 2) x)).PosSemidef)
    (hG1 : (1 - ballMat d L R (kappaConst d) x (typicalWindowBox d L R (ℓ + 2) x)).PosSemidef)
    (Φ : PointConfig d.toNat ℓ → ℝ) (hc : Continuous Φ) {m : ℝ}
    (hm : ∀ μ : ProbabilityMeasure (PointConfig d.toNat ℓ),
      IsGridPalm d (R ^ d.toNat)⁻¹ (gridPoint d L R ℓ hR) μ →
        m ≤ ∫ ξ, Φ ξ ∂(μ : Measure (PointConfig d.toNat ℓ))) :
    let W := typicalWindowBox d L R (ℓ + 2) x
    let G := ballMat d L R (kappaConst d) x W
    ((typicalWindowBox d L R 1 0).card : ℝ) * ((R ^ d.toNat)⁻¹ * rhoStarConst d * m) ≤
      ∑ T : Finset ↥W, quasiFreeWeights G hG T * markSum d L R ℓ hR Φ x (T.image Subtype.val) := by
  intro W G
  let B := typicalWindowBox d L R 1 x
  have he (T : Finset ↥W) :
      quasiFreeWeights G hG T * markSum d L R ℓ hR Φ x (T.image Subtype.val) =
        ∑ y ∈ B, (if y ∈ T.image Subtype.val then quasiFreeWeights G hG T else 0) *
          Φ (otherGridConfig d L R ℓ hR y (T.image Subtype.val)) := by
    have hset : T.image Subtype.val ∩ B = B.filter fun y => y ∈ T.image Subtype.val := by
      ext y; simp only [Finset.mem_inter, Finset.mem_filter, and_comm]
    change quasiFreeWeights G hG T * (∑ y ∈ T.image Subtype.val ∩ B,
      Φ (otherGridConfig d L R ℓ hR y (T.image Subtype.val))) = _
    rw [hset, Finset.mul_sum, Finset.sum_filter]
    simp only [ite_mul, zero_mul]
  simp_rw [he]
  rw [Finset.sum_comm, ← typicalWindowBox_card_eq_zero d L R 1 x,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun y hy => ?_
  obtain ⟨μ, hμ, hF⟩ := ballMat_marked_grid_law d L hR hℓ hL x y hy hG hG1
  rw [hF Φ hc]
  exact mul_le_mul_of_nonneg_left (hm μ hμ)
    (mul_nonneg (inv_nonneg.mpr (pow_nonneg hR.le _)) (rhoStarConst_pos d).le)

/-- Clip a nonnegative count-weighted observable from above. All control of rare,
large counts comes from the second moment of the comparison law. -/
private lemma clip_count_lower {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (r : I → J) (f N : J → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ N j)
    {K C b δ : ℝ} (hK : 0 < K)
    (hC : ∑ j, q j * N j ^ 2 ≤ C) (hb : b ≤ ∑ j, q j * f j)
    (hcmp : ∀ g : J → ℝ, (∀ j, |g j| ≤ K) →
      |∑ i, p i * g (r i) - ∑ j, q j * g j| ≤ δ) :
    b - C / K - δ ≤ ∑ i, p i * f (r i) := by
  let g (j : J) := min (f j) K
  have hg (j) : |g j| ≤ K := by
    rw [abs_of_nonneg (le_min (hf j).1 hK.le)]
    exact min_le_right _ _
  have hQ : (∑ j, q j * f j) - (∑ j, q j * N j ^ 2) / K ≤ ∑ j, q j * g j := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_div_assoc, ← mul_sub]
    refine mul_le_mul_of_nonneg_left (le_min (sub_le_self _ (by positivity)) ?_) (hq j)
    rw [sub_le_comm, le_div_iff₀ hK]
    nlinarith [(hf j).2, sq_nonneg (N j - K), sq_nonneg (N j)]
  have hP : ∑ i, p i * g (r i) ≤ ∑ i, p i * f (r i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hp i)
  linarith only [hQ, hP, (abs_le.mp (hcmp g hg)).1, hb, div_le_div_of_nonneg_right hC hK.le]

/-- Error for a test clipped at `K` with an approximant of at most `k` modes.
The second moment bound is `N ^ 2 + N` when the mean of the comparison law is `N`. -/
def windowCost (K : ℝ) (k : ℕ) (N I E A : ℝ) : ℝ :=
  (N ^ 2 + N) / K + (4 * K * (Real.sqrt (E + A) + Real.sqrt A) +
    modeCost k * K * (Real.sqrt I + E))

open HubbardFerro.Holes (matTraceNorm)

/-- Lower estimate for a nonnegative test summed over the central marks in one
window of a mixed state. The errors are the local impurity, trace-norm discrepancy,
and finite-rank approximation error. -/
theorem markSum_mixed_lower (d : Dim) (L : ℕ) [NeZero L] {R ℓ : ℝ}
    (hR : 0 < R) (hℓ : 0 < ℓ) (hL : (ℓ + 2) * R < (L : ℝ) / 2)
    (hμ : kappaConst d * R ^ (-2 : ℤ) ≤ Real.pi ^ 2 / 4)
    (x : Site d.toNat L) (D : Finset (Site d.toNat L))
    (hsub : typicalWindowBox d L R (ℓ + 2) x ⊆ D)
    (ρ : Module.End ℂ (Fock (Site d.toNat L))) (hpos : ρ.IsPositive)
    (htr : LinearMap.trace ℂ _ ρ = 1) {h : ℕ}
    (hsec : LinearMap.range ρ ≤ electronSector (Site d.toNat L) h)
    (u : ↥D → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (Φ : PointConfig d.toNat ℓ → ℝ) (hc : Continuous Φ) (hf : ∀ ξ, 0 ≤ Φ ξ ∧ Φ ξ ≤ 1)
    {m : ℝ} (hm : ∀ μ : ProbabilityMeasure (PointConfig d.toNat ℓ),
      IsGridPalm d (R ^ d.toNat)⁻¹ (gridPoint d L R ℓ hR) μ →
        m ≤ ∫ ξ, Φ ξ ∂(μ : Measure (PointConfig d.toNat ℓ)))
    {K : ℝ} (hK : 0 < K) {M : ℕ} (hM : 1 ≤ M) (hR1 : 1 ≤ R) :
    let W := typicalWindowBox d L R (ℓ + 2) x
    let G := ballMat d L R (kappaConst d) x W
    let γ : Matrix ↥D ↥D ℂ := Matrix.of fun a b =>
      star (u a) * u b * LinearMap.trace ℂ (Fock (Site d.toNat L))
        (create b.1 * annihilate a.1 * ρ)
    let i : ↥W → ↥D := fun a => ⟨a.1, hsub a.2⟩
    let imp := ∑ a : ↥W, ((γ - γ * γ) (i a) (i a)).re
    let err := matTraceNorm (γ.submatrix i i - G)
    let r := (R ^ d.toNat)⁻¹ * rhoStarConst d
    let A := rhoStarConst d * (ℓ + 2 + 1) ^ d.toNat *
      ((d.toNat : ℝ) * (ℓ + 2) * Real.sqrt (kappaConst d)) / M
    ((typicalWindowBox d L R 1 0).card : ℝ) * (r * m) -
      windowCost K (M ^ d.toNat) (W.card * r) imp err A ≤
      ∑ S, basisProb ρ S * markSum d L R ℓ hR Φ x S := by
  intro W G γ i imp err r A
  have hℓ' : 0 < ℓ + 2 := by positivity
  obtain ⟨hG, hG1, _⟩ := ballMat_posSemidef_and_le_one d L (kappaConst_pos d) hR hμ x W
    hL (Finset.Subset.refl W)
  obtain ⟨B, hB⟩ := ballMat_finite_rank_approx d L hR1 (kappaConst_pos d) hℓ' hL x hM
  have htail : matTraceNorm (G - B * Bᴴ) ≤ A := hB
  let q := quasiFreeWeights G hG
  let f (T : Finset ↥W) := markSum d L R ℓ hR Φ x (T.image Subtype.val)
  let restrict (S : Finset (Site d.toNat L)) := Finset.univ.filter fun a : ↥W => a.1 ∈ S
  have hfT (T : Finset ↥W) : 0 ≤ f T ∧ f T ≤ T.card := by
    unfold f markSum
    refine ⟨Finset.sum_nonneg fun _ _ => (hf _).1, ?_⟩
    refine (Finset.sum_le_sum fun _ _ => (hf _).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_image_le
  have hr : 0 ≤ r := mul_nonneg (inv_nonneg.mpr (pow_nonneg hR.le _)) (rhoStarConst_pos d).le
  have hd (a : ↥W) : (G a a).re = r := by
    simp only [G, ballMat, Matrix.of_apply, sub_self, Int.cast_zero, zero_div]
    rw [show (fun _ : Fin d.toNat => (0 : ℝ)) = 0 from rfl,
      Sec7Palm.fermiKernel_zero_eq_rhoStar, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hC := quasiFreeWeights_second_moment_le G hG hr hd
  rw [Fintype.card_coe] at hC
  have hb := markSum_quasiFree_lower d L hR hℓ hL x hG hG1 Φ hc hm
  let δ := 4 * K * (Real.sqrt (err + A) + Real.sqrt A) +
    modeCost (M ^ d.toNat) * K * (Real.sqrt imp + err)
  have hcmp (g : Finset ↥W → ℝ) (hg : ∀ T, |g T| ≤ K) :
      |∑ S, basisProb ρ S * g (restrict S) - ∑ T, q T * g T| ≤ δ := by
    have hcmp := window_quasiFree_comparison W D hsub ρ hpos htr hsec u hu G hG hG1 B g hK.le hg
    dsimp only at hcmp
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcmp
    refine hcmp.trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_left
      (add_le_add (Real.sqrt_le_sqrt (add_le_add le_rfl htail)) (Real.sqrt_le_sqrt htail))
      (by positivity)
  have hcut := clip_count_lower (basisProb ρ) q (basisProb_nonneg hpos)
    (quasiFreeWeights_nonneg G hG hG1) restrict f (fun T => (T.card : ℝ)) hfT hK hC hb hcmp
  unfold windowCost
  rw [← sub_sub]
  refine hcut.trans (le_of_eq (Finset.sum_congr rfl fun S _ => ?_))
  exact congrArg (basisProb ρ S * ·) (markSum_restrict d L hR hℓ hL Φ x S)

/-- First truncate the point count, then increase the rank, and finally decrease
the impurity and trace-norm tolerance. This order leaves all three choices
independent of the size of the lattice. -/
lemma windowCost_small (d : Dim) {B C δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∃ M : ℕ, 1 ≤ M ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ N I E : ℝ, 0 ≤ N → N ≤ B → I ≤ τ → E ≤ τ →
        windowCost K (M ^ d.toNat) N I E (C / M) < δ := by
  have hcut : Tendsto (fun K : ℝ => (B ^ 2 + B) / K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨K, hK, hK'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hcut.eventually (gt_mem_nhds hδ))).exists
  have htail : Tendsto (fun M : ℕ => C / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hrank : Tendsto (fun M : ℕ => (B ^ 2 + B) / K + 4 * K *
      (Real.sqrt (C / M) + Real.sqrt (C / M))) atTop (𝓝 ((B ^ 2 + B) / K)) := by
    simpa using ((htail.sqrt.add htail.sqrt).const_mul (4 * K)).const_add ((B ^ 2 + B) / K)
  obtain ⟨M, hM, hM'⟩ := ((eventually_ge_atTop 1).and
    (hrank.eventually (gt_mem_nhds hK'))).exists
  let D := C / (M : ℝ)
  let F (t : ℝ) := windowCost K (M ^ d.toNat) B t t D
  have hF0 : F 0 < δ := by simpa [F, windowCost, D] using hM'
  have hF : Continuous F := by unfold F windowCost; fun_prop
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have htF : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := hF.continuousAt.continuousWithinAt
  obtain ⟨τ, hτ, hτ'⟩ := (htpos.and (htF.eventually (gt_mem_nhds hF0))).exists
  refine ⟨K, hK, M, hM, τ, hτ, fun N I E hN hNB hI hE => lt_of_le_of_lt ?_ hτ'⟩
  have hcost : 0 ≤ modeCost (M ^ d.toNat) := by unfold modeCost; positivity
  unfold F windowCost D
  gcongr

/-- Uniform estimate at every window whose two local errors are small. -/
theorem uniform_markSum_lower (d : Dim) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (L : ℕ → ℕ) [∀ k, NeZero (L k)] (R : ℕ → ℝ) (hRpos : ∀ k, 0 < R k)
    (hR : Tendsto R atTop atTop) (hLR : Tendsto (fun k => (L k : ℝ) / R k) atTop atTop)
    (μ : ProbabilityMeasure (PointConfig d.toNat ℓ)) (hμ : IsPalmDeterminantalProcess d ℓ μ)
    (Φ : BoundedContinuousFunction (PointConfig d.toNat ℓ) ℝ)
    (hf : ∀ ξ, 0 ≤ Φ ξ ∧ Φ ξ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ k in atTop,
      ∀ (x : Site d.toNat (L k)) (D : Finset (Site d.toNat (L k)))
        (hsub : typicalWindowBox d (L k) (R k) (ℓ + 2) x ⊆ D)
        (ρ : Module.End ℂ (Fock (Site d.toNat (L k)))), ρ.IsPositive →
        LinearMap.trace ℂ _ ρ = 1 → ∀ h, LinearMap.range ρ ≤ electronSector (Site d.toNat (L k)) h →
        ∀ u : ↥D → ℂ, (∀ i, ‖u i‖ = 1) →
          let W := typicalWindowBox d (L k) (R k) (ℓ + 2) x
          let G := ballMat d (L k) (R k) (kappaConst d) x W
          let γ : Matrix ↥D ↥D ℂ := Matrix.of fun a b => star (u a) * u b *
            LinearMap.trace ℂ (Fock (Site d.toNat (L k))) (create b.1 * annihilate a.1 * ρ)
          let i : ↥W → ↥D := fun a => ⟨a.1, hsub a.2⟩
          (∑ a : ↥W, ((γ - γ * γ) (i a) (i a)).re) ≤ τ →
          matTraceNorm (γ.submatrix i i - G) ≤ τ →
          ((typicalWindowBox d (L k) (R k) 1 0).card : ℝ) *
              ((R k ^ d.toNat)⁻¹ * rhoStarConst d *
                ((∫ ξ, Φ ξ ∂(μ : Measure (PointConfig d.toNat ℓ))) - δ)) - δ ≤
            ∑ S, basisProb ρ S * markSum d (L k) (R k) ℓ (hRpos k) Φ x S := by
  have hr := rhoStarConst_pos d
  let B := (ℓ + 2) ^ d.toNat * rhoStarConst d + 1
  let C := rhoStarConst d * (ℓ + 2 + 1) ^ d.toNat *
    ((d.toNat : ℝ) * (ℓ + 2) * Real.sqrt (kappaConst d))
  obtain ⟨K, hK, M, hM, τ, hτ, hsmall⟩ :=
    windowCost_small d (B := B) (C := C) hδ
  have ht := (typicalWindow_scaled_card_tendsto d (show 0 < ℓ + 2 by positivity)
    L R hRpos hR hLR).mul_const (rhoStarConst d)
  have hchem : Tendsto (fun k => kappaConst d * R k ^ (-2 : ℤ)) atTop (𝓝 0) := by
    have ht2 : Tendsto (fun k => R k ^ (2 : ℕ)) atTop atTop :=
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hR
    simpa [Function.comp_def, zpow_neg] using
      (tendsto_inv_atTop_zero.comp ht2).const_mul (kappaConst d)
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [hR.eventually_ge_atTop 1, hLR.eventually_gt_atTop (2 * (ℓ + 2)),
    hchem.eventually (gt_mem_nhds (by positivity : 0 < Real.pi ^ 2 / 4)),
    ht.eventually (gt_mem_nhds (show (ℓ + 2) ^ d.toNat * rhoStarConst d < B by unfold B; linarith)),
    uniform_torus_grid_palm d hℓ L R hRpos hR hLR μ hμ Φ hδ] with k hk hL hchem' hN hgrid
  intro x D hsub ρ hp htr h hsec u hu W G γ i hI hE
  have hL' : (ℓ + 2) * R k < (L k : ℝ) / 2 := by
    linarith [(lt_div_iff₀ (hRpos k)).mp hL]
  have hm : ∀ ν : ProbabilityMeasure (PointConfig d.toNat ℓ),
      IsGridPalm d (R k ^ d.toNat)⁻¹ (gridPoint d (L k) (R k) ℓ (hRpos k)) ν →
        (∫ ξ, Φ ξ ∂(μ : Measure (PointConfig d.toNat ℓ))) - δ ≤
          ∫ ξ, Φ ξ ∂(ν : Measure (PointConfig d.toNat ℓ)) :=
    fun ν hν => by linarith only [(abs_lt.mp (hgrid ν hν)).1]
  refine le_trans (sub_le_sub_left ?_ _) (markSum_mixed_lower d (L k) (hRpos k) hℓ hL'
    hchem'.le x D hsub ρ hp htr hsec u hu Φ Φ.continuous hf hm hK hM hk)
  have hRk := hRpos k
  refine (hsmall _ _ _ (by positivity) ?_ hI hE).le
  rw [typicalWindowBox_card_eq_zero, ← mul_assoc, mul_comm _ ((R k ^ d.toNat)⁻¹)]
  exact hN.le

end HubbardSurface.Sec7
