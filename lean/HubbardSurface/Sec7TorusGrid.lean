-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Sec7GridLimit
public import HubbardSurface.Sec7TypicalBase

/-!
# Reduced finite-grid laws in the half-open torus window

Translating by the marked site identifies the grid of other points with the
same grid at the origin. The extra two units in the outer window prevent
cutting off a neighbor of any point in the central unit window.
-/

@[expose] public section
noncomputable section

namespace HubbardSurface.Sec7

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface.Sec1
open scoped BigOperators Matrix ComplexOrder ENNReal

def gridPoint (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (hR : 0 < R)
    (a : ↥(typicalWindowBox d L R ℓ 0)) : Cube d.toNat ℓ :=
  ⟨fun j => (windowCoord (a.1 j) : ℝ) / R, fun j => by
    have hj := (Finset.mem_filter.mp a.2).2 j
    simp only [Pi.zero_apply, sub_zero] at hj
    rw [abs_div, abs_of_pos hR, div_le_iff₀ hR, abs_le]
    constructor <;> linarith [hj.1, hj.2]⟩

lemma typicalWindow_scaled_card_tendsto (d : Dim) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (L : ℕ → ℕ) [∀ k, NeZero (L k)] (R : ℕ → ℝ) (hRpos : ∀ k, 0 < R k)
    (hR : Tendsto R atTop atTop) (hLR : Tendsto (fun k => (L k : ℝ) / R k) atTop atTop) :
    Tendsto (fun k => (R k ^ d.toNat)⁻¹ * ((typicalWindowBox d (L k) (R k) ℓ 0).card : ℝ))
      atTop (𝓝 (ℓ ^ d.toNat)) := by
  have hi : Tendsto (fun k => (R k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hR
  have hsmall : ∀ᶠ k in atTop, ℓ * R k < (L k : ℝ) / 2 := by
    filter_upwards [hLR.eventually_gt_atTop (2 * ℓ)] with k hk
    linarith [(lt_div_iff₀ (hRpos k)).mp hk]
  have hlo := ((tendsto_const_nhds (x := ℓ)).sub hi).pow d.toNat
  have hhi := ((tendsto_const_nhds (x := ℓ)).add hi).pow d.toNat
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hsmall, hi.eventually (gt_mem_nhds hℓ)] with k hk hpos
    have h := (typicalWindowBox_card_bounds d (L k) (hRpos k) hℓ hk).1
    rw [inv_mul_eq_div, le_div_iff₀ (pow_pos (hRpos k) _), ← mul_pow, sub_mul,
      inv_mul_cancel₀ (hRpos k).ne']
    refine le_trans (pow_le_pow_left₀ ?_ (le_max_right _ _) _) h
    rw [sub_nonneg, ← div_le_iff₀ (hRpos k), one_div]
    exact hpos.le
  · filter_upwards [hsmall] with k hk
    rw [inv_mul_eq_div, div_le_iff₀ (pow_pos (hRpos k) _), ← mul_pow, add_mul,
      inv_mul_cancel₀ (hRpos k).ne']
    exact (typicalWindowBox_card_bounds d (L k) (hRpos k) hℓ hk).2

/-- The reduced grid laws converge to the Palm process for arbitrarily slowly
growing `R` and `L / R`. -/
theorem tendsto_torus_grid_palm (d : Dim) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (L : ℕ → ℕ) [∀ k, NeZero (L k)] (R : ℕ → ℝ) (hRpos : ∀ k, 0 < R k)
    (hR : Tendsto R atTop atTop) (hLR : Tendsto (fun k => (L k : ℝ) / R k) atTop atTop)
    (μs : ℕ → ProbabilityMeasure (PointConfig d.toNat ℓ))
    (hμs : ∀ k, IsGridPalm d (R k ^ d.toNat)⁻¹ (gridPoint d (L k) (R k) ℓ (hRpos k)) (μs k))
    (μ : ProbabilityMeasure (PointConfig d.toNat ℓ)) (hμ : IsPalmDeterminantalProcess d ℓ μ) :
    Tendsto μs atTop (𝓝 μ) := by
  refine tendsto_embedded_grid_palm d hℓ L R hRpos hR hLR
    (fun k => gridPoint d (L k) (R k) ℓ (hRpos k)) ?_ ?_ μs hμs μ hμ
  · simp only [Fintype.card_coe]
    exact typicalWindow_scaled_card_tendsto d hℓ L R hRpos hR hLR
  · filter_upwards [hLR.eventually_gt_atTop (2 * ℓ)] with k hk
    have hL : ℓ * R k < (L k : ℝ) / 2 := by linarith [(lt_div_iff₀ (hRpos k)).mp hk]
    have hsub := typicalWindowBox_sub_windowBox d (L k) (hRpos k) hℓ le_rfl hL 0
    refine ⟨⟨fun a => ⟨a.1, hsub a.2⟩, fun _ _ h =>
      Subtype.ext (congrArg (fun i : ↥(windowBox d (L k) (R k) ℓ 0) => i.1) h)⟩, ?_⟩
    intro a j
    change (torusCoord (a.1 j) : ℝ) / R k = (windowCoord (a.1 j) : ℝ) / R k
    have hj := (Finset.mem_filter.mp a.2).2 j
    simp only [Pi.zero_apply, sub_zero] at hj
    rw [windowCoord_eq_torusCoord_of_lt (Or.inr (by linarith [hj.1, Nat.cast_nonneg (α := ℝ) (L k)]
      : -(L k : ℝ) / 2 < (windowCoord (a.1 j) : ℝ)))]

/-- Coordinates of the other occupied sites relative to the chosen mark. -/
def otherGridConfig (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (hR : 0 < R)
    (x₀ : Site d.toNat L) (X : Finset (Site d.toNat L)) : PointConfig d.toNat ℓ :=
  indexedConfig (gridPoint d L R ℓ hR)
    (Finset.univ.filter fun a => x₀ + a.1 ≠ x₀ ∧ x₀ + a.1 ∈ X)

private lemma window_add (d : Dim) (L : ℕ) [NeZero L] {R ℓ : ℝ} (hR : 0 < R)
    (hℓ : 0 < ℓ) (hL : (ℓ + 2) * R < (L : ℝ) / 2) {x x₀ : Site d.toNat L}
    (hx : x₀ ∈ typicalWindowBox d L R 1 x) (a : ↥(typicalWindowBox d L R ℓ 0)) :
    x₀ + a.1 ∈ typicalWindowBox d L R (ℓ + 2) x ∧
    ∀ j, windowCoord ((x₀ + a.1) j - x j) = windowCoord (a.1 j) + windowCoord (x₀ j - x j) := by
  have ha : x₀ + a.1 ∈ typicalWindowBox d L R ℓ x₀ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    simpa [Pi.add_apply] using (Finset.mem_filter.mp a.2).2 j
  refine ⟨((typicalWindowBox_shift_iff d L hR hℓ hL hx _).mp ha).1, fun j => ?_⟩
  have hj := (Finset.mem_filter.mp a.2).2 j
  simp only [Pi.zero_apply, sub_zero] at hj
  have hxj := (Finset.mem_filter.mp hx).2 j
  let t : ℤ := windowCoord (a.1 j) + windowCoord (x₀ j - x j)
  have hcast : (t : ZMod L) = (x₀ + a.1) j - x j := by
    unfold t
    rw [Int.cast_add, windowCoord_coe_zmod, windowCoord_coe_zmod, Pi.add_apply,
      add_comm (x₀ j), add_sub_assoc]
  have ht1 : -(L : ℝ) ≤ 2 * (t : ℝ) := by
    unfold t
    push_cast
    linarith [hj.1, hxj.1]
  have ht2 : 2 * (t : ℝ) < (L : ℝ) := by
    unfold t
    push_cast
    linarith [hj.2, hxj.2]
  rw [← hcast]
  exact windowCoord_eq_of_bounds (by exact_mod_cast ht1) (by exact_mod_cast ht2)

/-- Exact reduced law at each mark in the unit window for the discretized Fermi kernel. -/
theorem ballMat_marked_grid_law (d : Dim) (L : ℕ) [NeZero L] {R ℓ : ℝ}
    (hR : 0 < R) (hℓ : 0 < ℓ) (hL : (ℓ + 2) * R < (L : ℝ) / 2)
    (x x₀ : Site d.toNat L) (hx : x₀ ∈ typicalWindowBox d L R 1 x)
    (hG : (ballMat d L R (kappaConst d) x (typicalWindowBox d L R (ℓ + 2) x)).PosSemidef)
    (hG1 : (1 - ballMat d L R (kappaConst d) x (typicalWindowBox d L R (ℓ + 2) x)).PosSemidef) :
    let W := typicalWindowBox d L R (ℓ + 2) x
    let G := ballMat d L R (kappaConst d) x W
    ∃ μ : ProbabilityMeasure (PointConfig d.toNat ℓ),
      IsGridPalm d (R ^ d.toNat)⁻¹ (gridPoint d L R ℓ hR) μ ∧
      ∀ Φ : PointConfig d.toNat ℓ → ℝ, Continuous Φ →
        (∑ T : Finset ↥W, (if x₀ ∈ T.image Subtype.val then quasiFreeWeights G hG T else 0) *
          Φ (otherGridConfig d L R ℓ hR x₀ (T.image Subtype.val))) =
          (R ^ d.toNat)⁻¹ * rhoStarConst d * ∫ ξ, Φ ξ ∂(μ : Measure (PointConfig d.toNat ℓ)) := by
  intro W G
  have ho : x₀ ∈ W := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    have hj := (Finset.mem_filter.mp hx).2 j
    constructor <;> nlinarith [hj.1, hj.2]
  let o : ↥W := ⟨x₀, ho⟩
  let v : ↥(typicalWindowBox d L R ℓ 0) ↪ ↥W :=
    ⟨fun a => ⟨x₀ + a.1, (window_add d L hR hℓ hL hx a).1⟩, fun a b h => by
      have hab : x₀ + a.1 = x₀ + b.1 := congrArg (fun i : ↥W => i.1) h
      exact Subtype.ext (add_left_cancel hab)⟩
  let pos (a : ↥W) (j : Fin d.toNat) :=
    ((windowCoord (a.1 j - x j) : ℝ) - windowCoord (x₀ j - x j)) / R
  have hz : pos o = 0 := by ext j; simp [pos, o]
  have hv (a) : pos (v a) = (gridPoint d L R ℓ hR a).1 := by
    funext j
    change ((windowCoord ((x₀ + a.1) j - x j) : ℝ) - windowCoord (x₀ j - x j)) / R = _
    rw [(window_add d L hR hℓ hL hx a).2 j, Int.cast_add, add_sub_cancel_right]
    rfl
  have hk (a b : ↥W) : G a b = (((R ^ d.toNat)⁻¹ : ℝ) : ℂ) *
      fermiKernel d (kappaConst d) (pos a - pos b) := by
    unfold G ballMat
    rw [Matrix.of_apply, Complex.ofReal_inv]
    congr 2
    funext j
    simp only [Pi.sub_apply, pos, Int.cast_sub, ← sub_div, sub_sub_sub_cancel_right]
  obtain ⟨μ, hμ, hΦ⟩ := marked_grid_law d (inv_pos.mpr (pow_pos hR _)) G hG hG1 o v
    (gridPoint d L R ℓ hR) pos hz hv hk
  refine ⟨μ, hμ, fun Φ hc => Eq.trans ?_ (hΦ Φ hc)⟩
  refine Finset.sum_congr rfl fun T _ => ?_
  have hmem (a : ↥W) : a.1 ∈ T.image Subtype.val ↔ a ∈ T :=
    by
      rw [Finset.mem_image]
      exact ⟨fun ⟨b, hb, he⟩ => (Subtype.ext he : b = a) ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩
  refine congrArg₂ (· * ·) (if_congr (hmem o) rfl rfl) ?_
  have he : otherGridConfig d L R ℓ hR x₀ (T.image Subtype.val) =
      indexedConfig (gridPoint d L R ℓ hR) (otherIndices o v T) := by
    unfold otherGridConfig otherIndices
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr (not_congr (show (v a).1 = o.1 ↔ v a = o from Subtype.val_injective.eq_iff)) (hmem (v a))
  rw [he]

/-- For a fixed bounded continuous test, a single threshold works for the grid
laws of every possible mark. -/
theorem uniform_torus_grid_palm (d : Dim) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (L : ℕ → ℕ) [∀ k, NeZero (L k)] (R : ℕ → ℝ) (hRpos : ∀ k, 0 < R k)
    (hR : Tendsto R atTop atTop) (hLR : Tendsto (fun k => (L k : ℝ) / R k) atTop atTop)
    (μ : ProbabilityMeasure (PointConfig d.toNat ℓ)) (hμ : IsPalmDeterminantalProcess d ℓ μ)
    (Φ : BoundedContinuousFunction (PointConfig d.toNat ℓ) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ ν : ProbabilityMeasure (PointConfig d.toNat ℓ),
      IsGridPalm d (R k ^ d.toNat)⁻¹ (gridPoint d (L k) (R k) ℓ (hRpos k)) ν →
        |(∫ ξ, Φ ξ ∂(ν : Measure (PointConfig d.toNat ℓ))) -
          ∫ ξ, Φ ξ ∂(μ : Measure (PointConfig d.toNat ℓ))| < δ := by
  rw [eventually_atTop]
  by_contra! hf
  choose k hk ν hν hbad using hf
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have ht := tendsto_torus_grid_palm d hℓ (fun n => L (k n)) (fun n => R (k n))
    (fun n => hRpos (k n)) (hR.comp hkt) (hLR.comp hkt) ν hν μ hμ
  have hi := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht Φ
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hi δ hδ).exists
  rw [Real.dist_eq] at hn
  exact (not_lt.mpr (hbad n)) hn

end HubbardSurface.Sec7
