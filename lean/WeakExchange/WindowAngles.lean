-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Scales
public import WeakExchange.ScaledPrice
import Mathlib

/-!
# Scalar window and fine classification angles for Section 3.2

This module constructs the real scalar cutoff angles of Section 3.2 on
arbitrary real arguments, independent of any lattice or torus:

* the scale sequence `b_0 = b / 2`, `b_1 = b`, and `b_j = (2 - 2^(1 - j)) * b`
  for `j ≥ 1`, together with the `0`-indexed level parameters (`k = j - 1`,
  matching `WeakExchange.Scale`) `b'_{k+1}`, `γ_{k+1} = b * 2^(-(k+1)-2)`, and
  `K_{k+1} = 2 / γ_{k+1}`;
* the one-sided linear-exponential ramp of total transition width `γ` (linear
  on `[0, γ / 2]` to `(π / 2) * exp (-K * γ / 2)` and exponential with rate `K`
  on `[γ / 2, γ]` of duration `γ / 2`, followed by a flat top at `π / 2`) and
  the resulting two-sided window angles `windowAngle b k`;
* exact branch-support equivalences, outer-window support inclusions (including
  the flat-top behavior at `k = 0`, i.e. `j = 1`, where `b'_1 + γ_1 = 7b / 8 < b`),
  global Lipschitz bounds, `LocalSlope` bounds for `WeakExchange.ScaledPrice`,
  and equation (3.2) slope estimates;
* the fine cube classification angles for mixed/few (`[b / 8, b / 4]`),
  occupied/void (`[1 / 32, 1 / 16]`), and low/high, with their support and
  Lipschitz / `LocalSlope` bounds.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

/-! ## General scalar `LocalSlope` and piecewise Lipschitz helpers -/

lemma localSlope_of_lipschitz {α : ℝ → ℝ} {A : ℝ}
    (h : ∀ x y : ℝ, |α x - α y| ≤ A * |x - y|) (u r : ℝ) :
    LocalSlope α u r A :=
  fun v _ => h v u

lemma localSlope_zero_of_const {α : ℝ → ℝ} {u r : ℝ}
    (h : ∀ v : ℝ, |v - u| ≤ r → α v = α u) :
    LocalSlope α u r 0 := by
  intro v hv
  simp [h v hv]

lemma localSlope_mono {α : ℝ → ℝ} {u r r' A A' : ℝ}
    (h : LocalSlope α u r A) (hr : r' ≤ r) (hA : A ≤ A') :
    LocalSlope α u r' A' := by
  intro v hv
  exact (h v (hv.trans hr)).trans (mul_le_mul_of_nonneg_right hA (abs_nonneg _))

lemma localSlope_pi_div_two_sub {α : ℝ → ℝ} {u r A : ℝ}
    (h : LocalSlope α u r A) :
    LocalSlope (fun x => Real.pi / 2 - α x) u r A := by
  intro v hv
  have heq : |(Real.pi / 2 - α v) - (Real.pi / 2 - α u)| = |α v - α u| := by
    rw [show (Real.pi / 2 - α v) - (Real.pi / 2 - α u) = -(α v - α u) by ring, abs_neg]
  rw [heq]
  exact h v hv

private lemma lipschitz_of_le {f : ℝ → ℝ} {L : ℝ}
    (h : ∀ x y : ℝ, x ≤ y → |f y - f x| ≤ L * (y - x)) (x y : ℝ) :
    |f x - f y| ≤ L * |x - y| := by
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h y x hyx
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h x y hxy

private lemma lipschitzWith_of_abs_sub_le {f : ℝ → ℝ} {L : ℝ}
    (h : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|) :
    LipschitzWith (Real.toNNReal L) f := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [Real.dist_eq]
  exact (h x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (abs_nonneg _))

private lemma abs_max_sub_max_le (a b c d : ℝ) :
    |max a b - max c d| ≤ max |a - c| |b - d| := by
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  constructor
  · refine max_le ?_ ?_
    · linarith [le_max_left c d, le_abs_self (a - c), le_max_left |a - c| |b - d|]
    · linarith [le_max_right c d, le_abs_self (b - d), le_max_right |a - c| |b - d|]
  · refine max_le ?_ ?_
    · linarith [le_max_left a b, neg_le_abs (a - c), le_max_left |a - c| |b - d|]
    · linarith [le_max_right a b, neg_le_abs (b - d), le_max_right |a - c| |b - d|]

private lemma exp_sub_exp_le_mul {u v : ℝ} :
    Real.exp v - Real.exp u ≤ Real.exp v * (v - u) := by
  have h1 : 1 - Real.exp (u - v) ≤ v - u := by
    linarith [Real.add_one_le_exp (u - v)]
  have hexp : Real.exp v * (1 - Real.exp (u - v)) = Real.exp v - Real.exp u := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    ring_nf
  rw [← hexp]
  exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos v).le

private lemma cos_ne_zero_iff_of_mem_Icc {θ : ℝ} (h0 : 0 ≤ θ) (hhi : θ ≤ Real.pi / 2) :
    Real.cos θ ≠ 0 ↔ θ < Real.pi / 2 := by
  constructor
  · intro hne
    refine lt_of_le_of_ne hhi ?_
    rintro rfl
    exact hne Real.cos_pi_div_two
  · intro hlt
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩).ne'

private lemma sin_ne_zero_iff_of_mem_Icc {θ : ℝ} (h0 : 0 ≤ θ) (hhi : θ ≤ Real.pi / 2) :
    Real.sin θ ≠ 0 ↔ 0 < θ := by
  constructor
  · intro hne
    refine lt_of_le_of_ne' h0 ?_
    rintro rfl
    exact hne Real.sin_zero
  · intro hgt
    exact (Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [Real.pi_pos])).ne'

private lemma cos_mem_Icc_of_mem_Icc {θ : ℝ} (h : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    Real.cos θ ∈ Set.Icc 0 1 :=
  ⟨Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos, h.1]) h.2,
    Real.cos_le_one θ⟩

private lemma sin_mem_Icc_of_mem_Icc {θ : ℝ} (h : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    Real.sin θ ∈ Set.Icc 0 1 :=
  ⟨Real.sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [Real.pi_pos, h.2]),
    Real.sin_le_one θ⟩

/-! ## Section 3.2 scale sequences -/

/-- The outer window sequence `b_j` of Section 3.2, indexed by `j : ℕ`:
`b_0 = b / 2` and `b_j = (2 - 2^(1 - j)) * b` for `j ≥ 1` (in particular `b_1 = b`). -/
def windowB (b : ℝ) : ℕ → ℝ
  | 0 => b / 2
  | k + 1 => (2 - (1 / 2 : ℝ) ^ k) * b

/-- Level-`k` outer half-width `b_{k+1}` (`k = 0` corresponds to `j = 1`, matching
`WeakExchange.Scale`). -/
def windowOuter (b : ℝ) (k : ℕ) : ℝ :=
  windowB b (k + 1)

/-- Level-`k` inner plateau half-width `b'_{k+1} = (b_k + b_{k+1}) / 2`. -/
def windowMid (b : ℝ) (k : ℕ) : ℝ :=
  (windowB b k + windowB b (k + 1)) / 2

/-- Level-`k` transition gap `γ_{k+1} = (b / 8) * (1 / 2)^k = b * 2^(-(k+1)-2)`,
definitionally `Scale.gap (b / 8) k`. -/
def windowGap (b : ℝ) (k : ℕ) : ℝ :=
  Scale.gap (b / 8) k

/-- Level-`k` exponential steepness `K_{k+1} = 2 / γ_{k+1}`, definitionally
`Scale.steepness (b / 8) k`. -/
def windowSteepness (b : ℝ) (k : ℕ) : ℝ :=
  Scale.steepness (b / 8) k

lemma windowB_zero (b : ℝ) : windowB b 0 = b / 2 := rfl

lemma windowB_succ (b : ℝ) (k : ℕ) :
    windowB b (k + 1) = (2 - (1 / 2 : ℝ) ^ k) * b := rfl

lemma windowB_one (b : ℝ) : windowB b 1 = b := by
  simp [windowB]
  ring

lemma windowB_eq_zpow (b : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    windowB b j = (2 - (2 : ℝ) ^ (1 - (j : ℤ))) * b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [windowB_succ]
  have hexp : (1 : ℤ) - ((k + 1 : ℕ) : ℤ) = -(k : ℤ) := by omega
  rw [hexp, zpow_neg, zpow_natCast, ← inv_pow, one_div]

lemma windowOuter_zero (b : ℝ) : windowOuter b 0 = b :=
  windowB_one b

lemma windowOuter_eq (b : ℝ) (k : ℕ) :
    windowOuter b k = (2 - (1 / 2 : ℝ) ^ k) * b := rfl

lemma windowMid_zero (b : ℝ) : windowMid b 0 = 3 * b / 4 := by
  unfold windowMid windowB
  norm_num
  ring

lemma windowMid_succ (b : ℝ) (k : ℕ) :
    windowMid b (k + 1) = (2 - 3 * (1 / 2 : ℝ) ^ (k + 2)) * b := by
  unfold windowMid windowB
  rw [pow_succ, pow_succ]
  ring

lemma windowGap_zero (b : ℝ) : windowGap b 0 = b / 8 := by
  simp [windowGap, Scale.gap]

lemma windowGap_step (b : ℝ) (k : ℕ) :
    windowGap b (k + 1) = windowGap b k / 2 :=
  Scale.gap_step (b / 8) k

lemma windowGap_eq_zpow (b : ℝ) (k : ℕ) :
    windowGap b k = b * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ) - 2) := by
  unfold windowGap Scale.gap
  have hexp : -((k + 1 : ℕ) : ℤ) - 2 = -((k + 3 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_neg, zpow_natCast, pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num,
    mul_inv, ← inv_pow, ← one_div]
  ring

lemma windowSteepness_eq (b : ℝ) (k : ℕ) :
    windowSteepness b k = 2 / windowGap b k := rfl

lemma windowSteepness_mul_gap {b : ℝ} (hb : b ≠ 0) (k : ℕ) :
    windowSteepness b k * windowGap b k = 2 := by
  have hg : windowGap b k ≠ 0 := by
    unfold windowGap Scale.gap
    exact mul_ne_zero (div_ne_zero hb (by norm_num)) (pow_ne_zero k (by norm_num))
  rw [windowSteepness_eq, div_mul_cancel₀ _ hg]

lemma windowGap_pos {b : ℝ} (hb : 0 < b) (k : ℕ) : 0 < windowGap b k :=
  Scale.gap_pos (by linarith) k

lemma windowGap_nonneg {b : ℝ} (hb : 0 ≤ b) (k : ℕ) : 0 ≤ windowGap b k := by
  unfold windowGap Scale.gap
  positivity

lemma windowSteepness_pos {b : ℝ} (hb : 0 < b) (k : ℕ) : 0 < windowSteepness b k := by
  rw [windowSteepness_eq]
  exact div_pos (by norm_num) (windowGap_pos hb k)

lemma windowB_nonneg {b : ℝ} (hb : 0 ≤ b) (j : ℕ) : 0 ≤ windowB b j := by
  cases j with
  | zero => unfold windowB; positivity
  | succ k =>
    rw [windowB_succ]
    have hk : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_nonneg (by linarith) hb

lemma windowB_pos {b : ℝ} (hb : 0 < b) (j : ℕ) : 0 < windowB b j := by
  cases j with
  | zero => unfold windowB; positivity
  | succ k =>
    rw [windowB_succ]
    have hk : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_pos (by linarith) hb

lemma windowMid_nonneg {b : ℝ} (hb : 0 ≤ b) (k : ℕ) : 0 ≤ windowMid b k := by
  unfold windowMid
  linarith [windowB_nonneg hb k, windowB_nonneg hb (k + 1)]

lemma windowMid_pos {b : ℝ} (hb : 0 < b) (k : ℕ) : 0 < windowMid b k := by
  unfold windowMid
  linarith [windowB_pos hb k, windowB_pos hb (k + 1)]

lemma windowMid_sub_windowB (b : ℝ) (k : ℕ) :
    windowMid b k - windowB b k =
      if k = 0 then 2 * windowGap b 0 else 4 * windowGap b k := by
  cases k with
  | zero =>
    rw [ite_eq_left rfl, windowMid_zero, windowB_zero, windowGap_zero]
    ring
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m)]
    unfold windowMid windowB windowGap Scale.gap
    rw [pow_succ]
    ring

lemma windowOuter_sub_windowMid (b : ℝ) (k : ℕ) :
    windowOuter b k - windowMid b k =
      if k = 0 then 2 * windowGap b 0 else 4 * windowGap b k := by
  have hsum : windowOuter b k - windowMid b k = windowMid b k - windowB b k := by
    unfold windowOuter windowMid
    ring
  rw [hsum, windowMid_sub_windowB]

/-- Equation (3.1), lower separation: in fact `b_{j-1} + 2 γ_j ≤ b'_j` for all levels. -/
lemma windowB_add_two_gap_le_mid {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    windowB b k + 2 * windowGap b k ≤ windowMid b k := by
  have hd := windowMid_sub_windowB b k
  have hg := windowGap_nonneg hb k
  split at hd
  · subst k; linarith
  · linarith

lemma windowB_add_gap_le_mid {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    windowB b k + windowGap b k ≤ windowMid b k := by
  linarith [windowB_add_two_gap_le_mid hb k, windowGap_nonneg hb k]

/-- Equation (3.1), upper separation: in fact `b'_j + 2 γ_j ≤ b_j` for all levels. -/
lemma windowMid_add_two_gap_le_outer {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    windowMid b k + 2 * windowGap b k ≤ windowOuter b k := by
  have hd := windowOuter_sub_windowMid b k
  have hg := windowGap_nonneg hb k
  split at hd
  · subst k; linarith
  · linarith

lemma windowMid_add_gap_le_outer {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    windowMid b k + windowGap b k ≤ windowOuter b k := by
  linarith [windowMid_add_two_gap_le_outer hb k, windowGap_nonneg hb k]

lemma windowMid_add_gap_lt_outer {b : ℝ} (hb : 0 < b) (k : ℕ) :
    windowMid b k + windowGap b k < windowOuter b k := by
  linarith [windowMid_add_two_gap_le_outer hb.le k, windowGap_pos hb k]

lemma windowMid_add_gap_zero (b : ℝ) :
    windowMid b 0 + windowGap b 0 = 7 * b / 8 := by
  rw [windowMid_zero, windowGap_zero]
  ring

lemma windowOuter_le_two_mul {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    windowOuter b k ≤ 2 * b := by
  rw [windowOuter_eq]
  have hk : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  nlinarith

lemma windowOuter_lt_two_mul {b : ℝ} (hb : 0 < b) (k : ℕ) :
    windowOuter b k < 2 * b := by
  rw [windowOuter_eq]
  have hk : 0 < (1 / 2 : ℝ) ^ k := by positivity
  nlinarith

lemma windowB_mono {b : ℝ} (hb : 0 ≤ b) : Monotone (windowB b) := by
  refine monotone_nat_of_le_succ fun k => ?_
  linarith [windowB_add_two_gap_le_mid hb k, windowMid_add_two_gap_le_outer hb k,
    windowGap_nonneg hb k, show windowOuter b k = windowB b (k + 1) from rfl]

/-! ## One-sided Section 3.2 linear-exponential ramp -/

/-- Corner value `ε = (π / 2) * exp (-K * γ / 2)` joining the linear and exponential
pieces of the Section 3.2 ramp. -/
def rampCorner (γ K : ℝ) : ℝ :=
  (Real.pi / 2) * Real.exp (-(K * γ / 2))

/-- The one-sided Section 3.2 ramp with transition width `γ` and exponential rate `K`:
* `0` on `(-∞, 0]`,
* linear from `0` to `rampCorner γ K` on `[0, γ / 2]`,
* exponential `(π / 2) * exp (K * (t - γ))` on `[γ / 2, γ]` (duration `γ / 2`),
* constant flat top `π / 2` on `[γ, ∞)`. -/
def expRamp (γ K t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ γ / 2 then (2 * rampCorner γ K / γ) * t
  else if t < γ then (Real.pi / 2) * Real.exp (K * (t - γ))
  else Real.pi / 2

lemma rampCorner_pos (γ K : ℝ) : 0 < rampCorner γ K := by
  unfold rampCorner
  exact mul_pos (half_pos Real.pi_pos) (Real.exp_pos _)

lemma rampCorner_le_pi_div_two {γ K : ℝ} (hγ : 0 ≤ γ) (hK : 0 ≤ K) :
    rampCorner γ K ≤ Real.pi / 2 := by
  unfold rampCorner
  have hexp : Real.exp (-(K * γ / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith [Real.pi_pos]

lemma rampCorner_two_div {γ : ℝ} (hγ : γ ≠ 0) :
    rampCorner γ (2 / γ) = (Real.pi / 2) * Real.exp (-1) := by
  unfold rampCorner
  congr 2
  field_simp

lemma expRamp_section_duration (γ : ℝ) : γ - γ / 2 = γ / 2 := by ring

lemma expRamp_of_nonpos {γ K t : ℝ} (ht : t ≤ 0) :
    expRamp γ K t = 0 :=
  ite_eq_left ht

lemma expRamp_of_mem_linear {γ K t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ γ / 2) :
    expRamp γ K t = (2 * rampCorner γ K / γ) * t := by
  unfold expRamp
  rcases ht0.eq_or_lt with rfl | hpos
  · simp
  · rw [ite_eq_right (not_le.mpr hpos), ite_eq_left ht1]

lemma expRamp_of_mem_exp {γ K t : ℝ} (hγ : 0 < γ) (ht0 : γ / 2 ≤ t) (ht1 : t ≤ γ) :
    expRamp γ K t = (Real.pi / 2) * Real.exp (K * (t - γ)) := by
  unfold expRamp
  have hpos : 0 < t := by linarith
  rw [ite_eq_right (not_le.mpr hpos)]
  rcases ht0.eq_or_lt with rfl | hgt
  · rw [ite_eq_left le_rfl]
    unfold rampCorner
    have hne : γ ≠ 0 := hγ.ne'
    have harg : -(K * γ / 2) = K * (γ / 2 - γ) := by ring
    rw [harg]
    field_simp
  · rw [ite_eq_right (not_le.mpr hgt)]
    rcases ht1.eq_or_lt with rfl | hlt
    · simp
    · exact ite_eq_left hlt

lemma expRamp_of_ge {γ K t : ℝ} (hγ : 0 < γ) (ht : γ ≤ t) :
    expRamp γ K t = Real.pi / 2 := by
  unfold expRamp
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (not_lt.mpr ht)]

lemma expRamp_mem_Icc {γ K : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (t : ℝ) :
    expRamp γ K t ∈ Set.Icc 0 (Real.pi / 2) := by
  have hpi : 0 ≤ Real.pi / 2 := (half_pos Real.pi_pos).le
  rcases le_total t 0 with ht0 | ht0
  · rw [expRamp_of_nonpos ht0]
    exact ⟨le_rfl, hpi⟩
  · rcases le_total t (γ / 2) with ht1 | ht1
    · rw [expRamp_of_mem_linear ht0 ht1]
      have hcr := (rampCorner_pos γ K).le
      have hcr_hi := rampCorner_le_pi_div_two hγ.le hK
      refine ⟨by positivity, ?_⟩
      have hmul : (2 * rampCorner γ K / γ) * t ≤ (2 * rampCorner γ K / γ) * (γ / 2) :=
        mul_le_mul_of_nonneg_left ht1 (by positivity)
      have hsimp : (2 * rampCorner γ K / γ) * (γ / 2) = rampCorner γ K := by
        have := hγ.ne'; field_simp
      linarith
    · rcases le_total t γ with ht2 | ht2
      · rw [expRamp_of_mem_exp hγ ht1 ht2]
        have hexp : Real.exp (K * (t - γ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hK (sub_nonpos.mpr ht2))
        exact ⟨by positivity, by nlinarith⟩
      · rw [expRamp_of_ge hγ ht2]
        exact ⟨hpi, le_rfl⟩

lemma expRamp_mono {γ K : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) :
    Monotone (expRamp γ K) := by
  intro x y hxy
  have hlin : ∀ a b, a ≤ b → b ≤ γ / 2 → expRamp γ K a ≤ expRamp γ K b := by
    intro a b hab hb
    rcases le_total b 0 with hb0 | hb0
    · rw [expRamp_of_nonpos (hab.trans hb0), expRamp_of_nonpos hb0]
    · rcases le_total a 0 with ha0 | ha0
      · rw [expRamp_of_nonpos ha0, expRamp_of_mem_linear hb0 hb]
        have := (rampCorner_pos γ K).le
        positivity
      · rw [expRamp_of_mem_linear ha0 (hab.trans hb), expRamp_of_mem_linear hb0 hb]
        have := (rampCorner_pos γ K).le
        exact mul_le_mul_of_nonneg_left hab (by positivity)
  have hexp : ∀ a b, γ / 2 ≤ a → a ≤ b → expRamp γ K a ≤ expRamp γ K b := by
    intro a b ha hab
    rcases le_total γ a with hγa | haγ
    · rw [expRamp_of_ge hγ hγa, expRamp_of_ge hγ (hγa.trans hab)]
    · rcases le_total b γ with hbγ | hγb
      · rw [expRamp_of_mem_exp hγ ha haγ, expRamp_of_mem_exp hγ (ha.trans hab) hbγ]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (half_pos Real.pi_pos).le
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right hab γ) hK
      · rw [expRamp_of_ge hγ hγb]
        exact (expRamp_mem_Icc hγ hK a).2
  rcases le_total y (γ / 2) with hy | hy
  · exact hlin x y hxy hy
  · rcases le_total (γ / 2) x with hx | hx
    · exact hexp x y hx hxy
    · exact (hlin x (γ / 2) hx le_rfl).trans (hexp (γ / 2) y le_rfl hy)

/-- On the open exponential interval `(γ / 2, γ)` (duration `γ / 2`), `expRamp γ K`
is differentiable and satisfies `f' = K * f`. -/
lemma hasDerivAt_expRamp_exp {γ K t : ℝ} (hγ : 0 < γ) (ht : t ∈ Set.Ioo (γ / 2) γ) :
    HasDerivAt (expRamp γ K) (K * expRamp γ K t) t := by
  have hg : HasDerivAt (fun s => (Real.pi / 2) * Real.exp (K * (s - γ)))
      (K * ((Real.pi / 2) * Real.exp (K * (t - γ)))) t := by
    have hinner : HasDerivAt (fun s => K * (s - γ)) K t := by
      simpa using ((hasDerivAt_id t).sub_const γ).const_mul K
    have hexp := (Real.hasDerivAt_exp (K * (t - γ))).comp t hinner
    simpa [mul_assoc, mul_left_comm, mul_comm] using hexp.const_mul (Real.pi / 2)
  have heq_t : expRamp γ K t = (Real.pi / 2) * Real.exp (K * (t - γ)) :=
    expRamp_of_mem_exp hγ ht.1.le ht.2.le
  rw [heq_t]
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact expRamp_of_mem_exp hγ hs.1.le hs.2.le

lemma expRamp_pos_iff {γ K : ℝ} (hγ : 0 < γ) (t : ℝ) :
    0 < expRamp γ K t ↔ 0 < t := by
  constructor
  · intro h
    by_contra! ht
    rw [expRamp_of_nonpos ht] at h
    exact lt_irrefl 0 h
  · intro ht
    rcases le_total t (γ / 2) with ht1 | ht1
    · rw [expRamp_of_mem_linear ht.le ht1]
      have := rampCorner_pos γ K
      positivity
    · rcases le_total t γ with ht2 | ht2
      · rw [expRamp_of_mem_exp hγ ht1 ht2]
        exact mul_pos (half_pos Real.pi_pos) (Real.exp_pos _)
      · rw [expRamp_of_ge hγ ht2]
        exact half_pos Real.pi_pos

lemma expRamp_eq_zero_iff {γ K : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (t : ℝ) :
    expRamp γ K t = 0 ↔ t ≤ 0 := by
  have h0 := (expRamp_mem_Icc hγ hK t).1
  rw [← not_lt, ← expRamp_pos_iff (K := K) hγ]
  exact ⟨fun h => by rw [h]; exact lt_irrefl 0, fun h => le_antisymm (not_lt.mp h) h0⟩

lemma expRamp_lt_pi_div_two_iff {γ K : ℝ} (hγ : 0 < γ) (hK : 0 < K) (t : ℝ) :
    expRamp γ K t < Real.pi / 2 ↔ t < γ := by
  constructor
  · intro h
    by_contra! ht
    rw [expRamp_of_ge hγ ht] at h
    exact lt_irrefl _ h
  · intro ht
    rcases le_total t 0 with ht0 | ht0
    · rw [expRamp_of_nonpos ht0]
      exact half_pos Real.pi_pos
    · rcases le_total t (γ / 2) with ht1 | ht1
      · have hle : expRamp γ K t ≤ expRamp γ K (γ / 2) :=
          expRamp_mono hγ hK.le ht1
        have hmid : expRamp γ K (γ / 2) < Real.pi / 2 := by
          rw [expRamp_of_mem_exp hγ le_rfl (by linarith)]
          have hexp : Real.exp (K * (γ / 2 - γ)) < 1 :=
            Real.exp_lt_one_iff.mpr (by nlinarith)
          nlinarith [Real.pi_pos]
        exact hle.trans_lt hmid
      · rw [expRamp_of_mem_exp hγ ht1 ht.le]
        have hexp : Real.exp (K * (t - γ)) < 1 :=
          Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hK (sub_neg.mpr ht))
        nlinarith [Real.pi_pos]

lemma expRamp_eq_pi_div_two_iff {γ K : ℝ} (hγ : 0 < γ) (hK : 0 < K) (t : ℝ) :
    expRamp γ K t = Real.pi / 2 ↔ γ ≤ t := by
  have hhi := (expRamp_mem_Icc hγ hK.le t).2
  rw [← not_lt, ← expRamp_lt_pi_div_two_iff hγ hK]
  exact ⟨fun h => by rw [h]; exact lt_irrefl _, fun h => le_antisymm hhi (not_lt.mp h)⟩

/-- Local incremental bound on `(-∞, γ / 2]`: the slope does not exceed `2 * rampCorner γ K / γ`. -/
lemma expRamp_sub_le_linear {γ K x y : ℝ} (hγ : 0 < γ) (hxy : x ≤ y) (hy : y ≤ γ / 2) :
    expRamp γ K y - expRamp γ K x ≤ (2 * rampCorner γ K / γ) * (y - x) := by
  have hcr := (rampCorner_pos γ K).le
  have hS : 0 ≤ 2 * rampCorner γ K / γ := by positivity
  rcases le_total y 0 with hy0 | hy0
  · rw [expRamp_of_nonpos hy0, expRamp_of_nonpos (hxy.trans hy0), sub_self]
    exact mul_nonneg hS (sub_nonneg.mpr hxy)
  · rcases le_total x 0 with hx0 | hx0
    · rw [expRamp_of_nonpos hx0, sub_zero, expRamp_of_mem_linear hy0 hy]
      exact mul_le_mul_of_nonneg_left (by linarith) hS
    · rw [expRamp_of_mem_linear hy0 hy, expRamp_of_mem_linear hx0 (hxy.trans hy)]
      exact le_of_eq (by ring)

/-- Pointwise upper-endpoint secant bound for `expRamp γ K` across all four pieces. -/
lemma expRamp_sub_le_max {γ K x y : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hxy : x ≤ y) :
    expRamp γ K y - expRamp γ K x ≤
      max (2 * rampCorner γ K / γ) (K * expRamp γ K y) * (y - x) := by
  let S := max (2 * rampCorner γ K / γ) (K * expRamp γ K y)
  have hcr := (rampCorner_pos γ K).le
  have hS1 : 2 * rampCorner γ K / γ ≤ S := le_max_left _ _
  have hS2 : K * expRamp γ K y ≤ S := le_max_right _ _
  have hS0 : 0 ≤ S := (by positivity : 0 ≤ 2 * rampCorner γ K / γ).trans hS1
  have hright : ∀ u v, γ / 2 ≤ u → u ≤ v → v ≤ y →
      expRamp γ K v - expRamp γ K u ≤ S * (v - u) := by
    intro u v hu huv hvy
    rcases le_total γ u with hγu | huγ
    · rw [expRamp_of_ge hγ (hγu.trans huv), expRamp_of_ge hγ hγu, sub_self]
      exact mul_nonneg hS0 (sub_nonneg.mpr huv)
    · let w := min v γ
      have huw : u ≤ w := le_min huv huγ
      have hwv : w ≤ v := min_le_left _ _
      have hwγ : w ≤ γ := min_le_right _ _
      have hvw_eq : expRamp γ K v = expRamp γ K w := by
        rcases le_total v γ with hvγ | hγv
        · rw [show w = v from min_eq_left hvγ]
        · rw [show w = γ from min_eq_right hγv, expRamp_of_ge hγ hγv, expRamp_of_ge hγ le_rfl]
      rw [hvw_eq]
      have hexp_step : expRamp γ K w - expRamp γ K u ≤
          (K * expRamp γ K w) * (w - u) := by
        have hw_val := expRamp_of_mem_exp (K := K) hγ (hu.trans huw) hwγ
        have hu_val := expRamp_of_mem_exp (K := K) hγ hu huγ
        rw [hw_val, hu_val, ← mul_sub]
        have he := exp_sub_exp_le_mul (u := K * (u - γ)) (v := K * (w - γ))
        have hmul := mul_le_mul_of_nonneg_left he (half_pos Real.pi_pos).le
        exact hmul.trans (le_of_eq (by ring))
      have hw_le_y : K * expRamp γ K w ≤ S :=
        (mul_le_mul_of_nonneg_left (expRamp_mono hγ hK (hwv.trans hvy)) hK).trans hS2
      calc
        expRamp γ K w - expRamp γ K u ≤ (K * expRamp γ K w) * (w - u) := hexp_step
        _ ≤ S * (w - u) := mul_le_mul_of_nonneg_right hw_le_y (sub_nonneg.mpr huw)
        _ ≤ S * (v - u) := mul_le_mul_of_nonneg_left (sub_le_sub_right hwv u) hS0
  rcases le_total y (γ / 2) with hy | hy
  · exact (expRamp_sub_le_linear hγ hxy hy).trans
      (mul_le_mul_of_nonneg_right hS1 (sub_nonneg.mpr hxy))
  · rcases le_total (γ / 2) x with hx | hx
    · exact hright x y hx hxy le_rfl
    · have h1 := (expRamp_sub_le_linear (K := K) hγ hx le_rfl).trans
        (mul_le_mul_of_nonneg_right hS1 (sub_nonneg.mpr hx))
      have h2 := hright (γ / 2) y le_rfl hy le_rfl
      linarith

lemma expRamp_lipschitz_general {γ K : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (x y : ℝ) :
    |expRamp γ K x - expRamp γ K y| ≤
      max (2 * rampCorner γ K / γ) ((Real.pi / 2) * K) * |x - y| := by
  refine lipschitz_of_le (fun a b hab => ?_) x y
  have hnonneg : 0 ≤ expRamp γ K b - expRamp γ K a :=
    sub_nonneg.mpr (expRamp_mono hγ hK hab)
  rw [abs_of_nonneg hnonneg]
  refine (expRamp_sub_le_max hγ hK hab).trans ?_
  refine mul_le_mul_of_nonneg_right (max_le_max_left _ ?_) (sub_nonneg.mpr hab)
  have hb := (expRamp_mem_Icc hγ hK b).2
  nlinarith

lemma expRamp_lipschitz_two_div {γ : ℝ} (hγ : 0 < γ) (x y : ℝ) :
    |expRamp γ (2 / γ) x - expRamp γ (2 / γ) y| ≤ (Real.pi / γ) * |x - y| := by
  have hK : 0 ≤ 2 / γ := by positivity
  refine (expRamp_lipschitz_general hγ hK x y).trans ?_
  refine mul_le_mul_of_nonneg_right (max_le ?_ ?_) (abs_nonneg _)
  · have hcr : rampCorner γ (2 / γ) ≤ Real.pi / 2 := rampCorner_le_pi_div_two hγ.le hK
    calc
      2 * rampCorner γ (2 / γ) / γ ≤ 2 * (Real.pi / 2) / γ := by gcongr
      _ = Real.pi / γ := by ring
  · exact le_of_eq (by have := hγ.ne'; field_simp)

lemma expRamp_continuous {γ K : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) :
    Continuous (expRamp γ K) :=
  (lipschitzWith_of_abs_sub_le (expRamp_lipschitz_general hγ hK)).continuous

/-! ## Two-sided Section 3.2 window angles -/

/-- Signed distance outside the central plateau `[lo, hi]`, clamped below at `0`. -/
def plateauDist (lo hi u : ℝ) : ℝ :=
  max (lo - u) (max 0 (u - hi))

lemma plateauDist_nonneg (lo hi u : ℝ) : 0 ≤ plateauDist lo hi u :=
  (le_max_left (0 : ℝ) (u - hi)).trans (le_max_right (lo - u) _)

lemma plateauDist_eq_zero_iff (lo hi u : ℝ) :
    plateauDist lo hi u = 0 ↔ lo ≤ u ∧ u ≤ hi := by
  have h0 := plateauDist_nonneg lo hi u
  constructor
  · intro h
    have hle : max (lo - u) (max (0 : ℝ) (u - hi)) ≤ 0 := h.le
    have h1 : lo - u ≤ 0 := (le_max_left _ _).trans hle
    have h2 : u - hi ≤ 0 := (le_max_right (0 : ℝ) _).trans ((le_max_right _ _).trans hle)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine le_antisymm ?_ h0
    exact max_le (by linarith) (max_le le_rfl (by linarith))

lemma plateauDist_pos_iff (lo hi u : ℝ) :
    0 < plateauDist lo hi u ↔ u < lo ∨ hi < u := by
  unfold plateauDist
  rw [lt_max_iff, lt_max_iff]
  exact ⟨fun h => h.elim (fun h1 => Or.inl (by linarith))
      (fun h2 => h2.elim (fun h0 => (lt_irrefl (0 : ℝ) h0).elim)
        (fun h3 => Or.inr (by linarith))),
    fun h => h.elim (fun h1 => Or.inl (by linarith))
      (fun h2 => Or.inr (Or.inr (by linarith)))⟩

lemma plateauDist_lt_iff {lo hi u γ : ℝ} (hγ : 0 < γ) :
    plateauDist lo hi u < γ ↔ lo - γ < u ∧ u < hi + γ := by
  unfold plateauDist
  rw [max_lt_iff, max_lt_iff]
  exact ⟨fun ⟨h1, _, h2⟩ => ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ => ⟨by linarith, hγ, by linarith⟩⟩

lemma le_plateauDist_iff {lo hi u γ : ℝ} (hγ : 0 < γ) :
    γ ≤ plateauDist lo hi u ↔ u ≤ lo - γ ∨ hi + γ ≤ u := by
  unfold plateauDist
  rw [le_max_iff, le_max_iff]
  exact ⟨fun h => h.elim (fun h1 => Or.inl (by linarith))
      (fun h2 => h2.elim (fun h0 => (not_lt_of_ge h0 hγ).elim)
        (fun h3 => Or.inr (by linarith))),
    fun h => h.elim (fun h1 => Or.inl (by linarith))
      (fun h2 => Or.inr (Or.inr (by linarith)))⟩

lemma plateauDist_of_le_left {lo hi u : ℝ} (hlh : lo ≤ hi) (hu : u ≤ lo) :
    plateauDist lo hi u = lo - u := by
  unfold plateauDist
  rw [max_eq_left (by linarith : u - hi ≤ 0), max_eq_left (by linarith : 0 ≤ lo - u)]

lemma plateauDist_of_ge_right {lo hi u : ℝ} (hlh : lo ≤ hi) (hu : hi ≤ u) :
    plateauDist lo hi u = u - hi := by
  unfold plateauDist
  rw [max_eq_right (by linarith : 0 ≤ u - hi), max_eq_right (by linarith : lo - u ≤ u - hi)]

lemma plateauDist_lipschitz (lo hi x y : ℝ) :
    |plateauDist lo hi x - plateauDist lo hi y| ≤ |x - y| := by
  unfold plateauDist
  refine (abs_max_sub_max_le _ _ _ _).trans (max_le ?_ ?_)
  · rw [show (lo - x) - (lo - y) = -(x - y) by ring, abs_neg]
  · refine (abs_max_sub_max_le _ _ _ _).trans (max_le ?_ ?_)
    · simp
    · rw [show (x - hi) - (y - hi) = x - y by ring]

/-- General two-sided Section 3.2 symmetric window angle around `[1, 2]`:
`0` on `[1 - bMid, 2 + bMid]`, ramping across width `γ` with exponential rate `K`
to `π / 2` on `(-∞, 1 - bMid - γ] ∪ [2 + bMid + γ, ∞)`. -/
def symmetricWindow (bMid γ K u : ℝ) : ℝ :=
  expRamp γ K (plateauDist (1 - bMid) (2 + bMid) u)

/-- Exact Section 3.2 level-`k` window angle `α_{k+1}` (`k = 0` corresponds to `j = 1`,
matching `WeakExchange.Scale`), with `b_0 = b / 2`, `b_1 = b`,
`b_{k+1} = (2 - 2^(-k)) * b`, `γ_{k+1} = b * 2^(-(k+1)-2)`, and `K_{k+1} = 2 / γ_{k+1}`. -/
def windowAngle (b : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  symmetricWindow (windowMid b k) (windowGap b k) (windowSteepness b k) u

lemma symmetricWindow_mem_Icc {γ K : ℝ} (bMid : ℝ) (hγ : 0 < γ) (hK : 0 ≤ K) (u : ℝ) :
    symmetricWindow bMid γ K u ∈ Set.Icc 0 (Real.pi / 2) :=
  expRamp_mem_Icc hγ hK _

lemma symmetricWindow_eq_zero_iff {bMid γ K : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (u : ℝ) :
    symmetricWindow bMid γ K u = 0 ↔ 1 - bMid ≤ u ∧ u ≤ 2 + bMid := by
  unfold symmetricWindow
  rw [expRamp_eq_zero_iff hγ hK]
  exact ⟨fun h => (plateauDist_eq_zero_iff _ _ _).mp (le_antisymm h (plateauDist_nonneg _ _ _)),
    fun h => ((plateauDist_eq_zero_iff _ _ _).mpr h).le⟩

lemma symmetricWindow_eq_pi_div_two_iff {bMid γ K : ℝ} (hγ : 0 < γ) (hK : 0 < K) (u : ℝ) :
    symmetricWindow bMid γ K u = Real.pi / 2 ↔
      u ≤ 1 - (bMid + γ) ∨ 2 + (bMid + γ) ≤ u := by
  unfold symmetricWindow
  rw [expRamp_eq_pi_div_two_iff hγ hK, le_plateauDist_iff hγ]
  constructor <;> intro h <;> rcases h with h | h <;> [left; right; left; right] <;> linarith

lemma cos_symmetricWindow_ne_zero_iff {bMid γ K : ℝ} (hγ : 0 < γ) (hK : 0 < K) (u : ℝ) :
    Real.cos (symmetricWindow bMid γ K u) ≠ 0 ↔
      1 - (bMid + γ) < u ∧ u < 2 + (bMid + γ) := by
  have hmem := symmetricWindow_mem_Icc bMid hγ hK.le u
  rw [cos_ne_zero_iff_of_mem_Icc hmem.1 hmem.2]
  unfold symmetricWindow
  rw [expRamp_lt_pi_div_two_iff hγ hK, plateauDist_lt_iff hγ]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

lemma sin_symmetricWindow_ne_zero_iff {bMid γ K : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (u : ℝ) :
    Real.sin (symmetricWindow bMid γ K u) ≠ 0 ↔
      u < 1 - bMid ∨ 2 + bMid < u := by
  have hmem := symmetricWindow_mem_Icc bMid hγ hK u
  rw [sin_ne_zero_iff_of_mem_Icc hmem.1 hmem.2]
  unfold symmetricWindow
  rw [expRamp_pos_iff hγ, plateauDist_pos_iff]

lemma symmetricWindow_lipschitz {γ K : ℝ} (bMid : ℝ) (hγ : 0 < γ) (hK : 0 ≤ K) (x y : ℝ) :
    |symmetricWindow bMid γ K x - symmetricWindow bMid γ K y| ≤
      max (2 * rampCorner γ K / γ) ((Real.pi / 2) * K) * |x - y| := by
  have hL0 : 0 ≤ max (2 * rampCorner γ K / γ) ((Real.pi / 2) * K) := by
    have := (rampCorner_pos γ K).le
    exact (by positivity : 0 ≤ 2 * rampCorner γ K / γ).trans (le_max_left _ _)
  exact (expRamp_lipschitz_general hγ hK _ _).trans
    (mul_le_mul_of_nonneg_left (plateauDist_lipschitz _ _ x y) hL0)

/-- On the lower open exponential interval `(1 - bMid - γ, 1 - bMid - γ / 2)` (duration `γ / 2`),
`symmetricWindow bMid γ K` satisfies `α' = -K * α`. -/
lemma hasDerivAt_symmetricWindow_lower_exp {bMid γ K u : ℝ}
    (hb : 0 ≤ bMid) (hγ : 0 < γ)
    (hu : u ∈ Set.Ioo (1 - bMid - γ) (1 - bMid - γ / 2)) :
    HasDerivAt (symmetricWindow bMid γ K) (-K * symmetricWindow bMid γ K u) u := by
  have ht : (1 - bMid) - u ∈ Set.Ioo (γ / 2) γ := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hinner : HasDerivAt (fun v => (1 - bMid) - v) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 - bMid)
  have hcomp := (hasDerivAt_expRamp_exp (K := K) hγ ht).comp u hinner
  have heq_u : symmetricWindow bMid γ K u = expRamp γ K ((1 - bMid) - u) := by
    unfold symmetricWindow
    rw [plateauDist_of_le_left (by linarith) (by linarith [hu.2])]
  have hd_eq : -K * symmetricWindow bMid γ K u =
      K * expRamp γ K ((1 - bMid) - u) * (-1) := by
    rw [heq_u]; ring
  rw [hd_eq]
  refine hcomp.congr_of_eventuallyEq ?_
  have hlt : u < 1 - bMid := by linarith [hu.2]
  filter_upwards [Iio_mem_nhds hlt] with v hv
  change symmetricWindow bMid γ K v = expRamp γ K ((1 - bMid) - v)
  unfold symmetricWindow
  have hvl : v ≤ 1 - bMid := le_of_lt hv
  rw [plateauDist_of_le_left (by linarith) hvl]

/-- On the upper open exponential interval `(2 + bMid + γ / 2, 2 + bMid + γ)` (duration `γ / 2`),
`symmetricWindow bMid γ K` satisfies `α' = K * α`. -/
lemma hasDerivAt_symmetricWindow_upper_exp {bMid γ K u : ℝ}
    (hb : 0 ≤ bMid) (hγ : 0 < γ)
    (hu : u ∈ Set.Ioo (2 + bMid + γ / 2) (2 + bMid + γ)) :
    HasDerivAt (symmetricWindow bMid γ K) (K * symmetricWindow bMid γ K u) u := by
  have ht : u - (2 + bMid) ∈ Set.Ioo (γ / 2) γ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hinner : HasDerivAt (fun v => v - (2 + bMid)) 1 u := by
    simpa using (hasDerivAt_id u).sub_const (2 + bMid)
  have hcomp := (hasDerivAt_expRamp_exp (K := K) hγ ht).comp u hinner
  have heq_u : symmetricWindow bMid γ K u = expRamp γ K (u - (2 + bMid)) := by
    unfold symmetricWindow
    rw [plateauDist_of_ge_right (by linarith) (by linarith [hu.1])]
  have hd_eq : K * symmetricWindow bMid γ K u =
      K * expRamp γ K (u - (2 + bMid)) * 1 := by
    rw [heq_u]; ring
  rw [hd_eq]
  refine hcomp.congr_of_eventuallyEq ?_
  have hgt : 2 + bMid < u := by linarith [hu.1]
  filter_upwards [Ioi_mem_nhds hgt] with v hv
  change symmetricWindow bMid γ K v = expRamp γ K (v - (2 + bMid))
  unfold symmetricWindow
  have hvr : 2 + bMid ≤ v := le_of_lt hv
  rw [plateauDist_of_ge_right (by linarith) hvr]

/-- Equation (3.2) in `LocalSlope` form for arbitrary exponential rate `K` satisfying
`1 ≤ K * γ / 2` and displacement radius `0 ≤ r` with `K * r ≤ 1 / 2` (as in the proof of
Proposition 3.4(i)). -/
theorem symmetricWindow_localSlope_eq_3_2 {bMid bOuter γ K u r : ℝ}
    (hγ : 0 < γ) (hK : 0 < K) (hKγ : 1 ≤ K * γ / 2)
    (hgap : bMid + γ ≤ bOuter) (hr0 : 0 ≤ r) (hKr : K * r ≤ 1 / 2) :
    ∃ A : ℝ, 0 ≤ A ∧ LocalSlope (symmetricWindow bMid γ K) u r A ∧
      A ^ 2 ≤ (Real.pi * Real.exp (1 / 2)) ^ 2 * K ^ 2 *
          Real.sin (symmetricWindow bMid γ K u) ^ 2 +
        (if u ∈ Set.Icc (1 - bOuter) (2 + bOuter) then
          (2 * rampCorner γ K / γ) ^ 2 else 0) := by
  let t := plateauDist (1 - bMid) (2 + bMid) u
  have hrγ : r ≤ γ / 4 := by
    have : K * r ≤ K * (γ / 4) := by linarith
    exact le_of_mul_le_mul_left this hK
  have h2γK : 2 / γ ≤ K := (div_le_iff₀ hγ).mpr (by linarith)
  have hlin_nonneg : 0 ≤ 2 * rampCorner γ K / γ := by
    have := (rampCorner_pos γ K).le; positivity
  by_cases h1 : t + r ≤ γ / 2
  · refine ⟨2 * rampCorner γ K / γ, hlin_nonneg, ?_, ?_⟩
    · intro v hv
      let s := plateauDist (1 - bMid) (2 + bMid) v
      have hst : |s - t| ≤ |v - u| := plateauDist_lipschitz _ _ v u
      have hs : s ≤ γ / 2 := by linarith [(abs_le.mp (hst.trans hv)).2]
      have ht : t ≤ γ / 2 := by linarith
      change |expRamp γ K s - expRamp γ K t| ≤ _
      rcases le_total t s with hts | hst'
      · rw [abs_of_nonneg (sub_nonneg.mpr (expRamp_mono hγ hK.le hts))]
        exact (expRamp_sub_le_linear hγ hts hs).trans
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hst) hlin_nonneg)
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (expRamp_mono hγ hK.le hst'))]
        have hts_abs : t - s ≤ |v - u| :=
          (le_abs_self (t - s)).trans (by rw [abs_sub_comm]; exact hst)
        exact (expRamp_sub_le_linear hγ hst' ht).trans
          (mul_le_mul_of_nonneg_left hts_abs hlin_nonneg)
    · have ht_lt : t < γ := by linarith
      obtain ⟨hlo, hhi⟩ := (plateauDist_lt_iff hγ).mp ht_lt
      have hmem : u ∈ Set.Icc (1 - bOuter) (2 + bOuter) := ⟨by linarith, by linarith⟩
      rw [ite_eq_left hmem]
      exact le_add_of_nonneg_left (by positivity)
  · by_cases h2 : γ ≤ t - r
    · refine ⟨0, le_rfl, localSlope_zero_of_const fun v hv => ?_, ?_⟩
      · let s := plateauDist (1 - bMid) (2 + bMid) v
        have hst : |s - t| ≤ r := (plateauDist_lipschitz _ _ v u).trans hv
        have hsγ : γ ≤ s := by linarith [(abs_le.mp hst).1]
        have htγ : γ ≤ t := by linarith
        change expRamp γ K s = expRamp γ K t
        rw [expRamp_of_ge hγ hsγ, expRamp_of_ge hγ htγ]
      · rw [sq, mul_zero]
        exact add_nonneg (by positivity) (by split <;> positivity)
    · have h1' : γ / 2 < t + r := lt_of_not_ge h1
      have h2' : t - r < γ := lt_of_not_ge h2
      let αu := symmetricWindow bMid γ K u
      let A := Real.pi * Real.exp (1 / 2) * K * Real.sin αu
      have hα_mem := symmetricWindow_mem_Icc bMid hγ hK.le u
      have hsin0 : 0 ≤ Real.sin αu := (sin_mem_Icc_of_mem_Icc hα_mem).1
      have hA0 : 0 ≤ A := by unfold A; positivity
      refine ⟨A, hA0, ?_, ?_⟩
      · intro v hv
        let s := plateauDist (1 - bMid) (2 + bMid) v
        have hst_v : |s - t| ≤ |v - u| := plateauDist_lipschitz _ _ v u
        have hst_r : |s - t| ≤ r := hst_v.trans hv
        have hmax_le : max s t ≤ t + r := max_le (by linarith [(abs_le.mp hst_r).2]) (by linarith)
        have hsec : |expRamp γ K s - expRamp γ K t| ≤
            max (2 * rampCorner γ K / γ) (K * expRamp γ K (t + r)) * |v - u| := by
          have hstep : ∀ a b, a ≤ b → b ≤ t + r →
              expRamp γ K b - expRamp γ K a ≤
                max (2 * rampCorner γ K / γ) (K * expRamp γ K (t + r)) * (b - a) := by
            intro a b hab hb
            refine (expRamp_sub_le_max hγ hK.le hab).trans ?_
            refine mul_le_mul_of_nonneg_right (max_le_max_left _ ?_) (sub_nonneg.mpr hab)
            exact mul_le_mul_of_nonneg_left (expRamp_mono hγ hK.le hb) hK.le
          have hS0 : 0 ≤ max (2 * rampCorner γ K / γ) (K * expRamp γ K (t + r)) :=
            hlin_nonneg.trans (le_max_left _ _)
          rcases le_total t s with hts | hst'
          · rw [abs_of_nonneg (sub_nonneg.mpr (expRamp_mono hγ hK.le hts))]
            exact (hstep t s hts ((le_max_left s t).trans hmax_le)).trans
              (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hst_v) hS0)
          · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (expRamp_mono hγ hK.le hst'))]
            have hts_abs : t - s ≤ |v - u| :=
              (le_abs_self (t - s)).trans (by rw [abs_sub_comm]; exact hst_v)
            exact (hstep s t hst' (by linarith)).trans
              (mul_le_mul_of_nonneg_left hts_abs hS0)
        refine hsec.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        have hjordan : αu ≤ (Real.pi / 2) * Real.sin αu := by
          have hm := Real.mul_le_sin hα_mem.1 hα_mem.2
          have hpi := Real.pi_pos
          calc αu = (Real.pi / 2) * (2 / Real.pi * αu) := by field_simp
            _ ≤ (Real.pi / 2) * Real.sin αu :=
              mul_le_mul_of_nonneg_left hm (half_pos hpi).le
        have ht_gt : γ / 4 < t := by linarith
        have hα_lb : rampCorner γ K / 2 ≤ αu := by
          change rampCorner γ K / 2 ≤ expRamp γ K t
          rcases le_total t (γ / 2) with ht1 | ht1
          · rw [expRamp_of_mem_linear (by linarith) ht1]
            have hcr := (rampCorner_pos γ K).le
            have hmul : (2 * rampCorner γ K / γ) * (γ / 4) ≤ (2 * rampCorner γ K / γ) * t :=
              mul_le_mul_of_nonneg_left ht_gt.le (by positivity)
            have hsimp : (2 * rampCorner γ K / γ) * (γ / 4) = rampCorner γ K / 2 := by
              have := hγ.ne'; field_simp; ring
            linarith
          · have hmid : expRamp γ K (γ / 2) ≤ expRamp γ K t := expRamp_mono hγ hK.le ht1
            have hval : expRamp γ K (γ / 2) = rampCorner γ K := by
              rw [expRamp_of_mem_linear (by linarith) le_rfl]
              have := hγ.ne'; field_simp
            linarith [rampCorner_pos γ K]
        have hexp1 : 1 ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
        have hlin_le_A : 2 * rampCorner γ K / γ ≤ A := by
          calc
            2 * rampCorner γ K / γ = (2 / γ) * rampCorner γ K := by ring
            _ ≤ K * (2 * αu) := by
              have hcr0 := (rampCorner_pos γ K).le
              calc (2 / γ) * rampCorner γ K ≤ K * rampCorner γ K :=
                    mul_le_mul_of_nonneg_right h2γK hcr0
                _ ≤ K * (2 * αu) := mul_le_mul_of_nonneg_left (by linarith) hK.le
            _ ≤ K * (2 * ((Real.pi / 2) * Real.sin αu)) :=
              mul_le_mul_of_nonneg_left (by linarith) hK.le
            _ = Real.pi * 1 * K * Real.sin αu := by ring
            _ ≤ A := by unfold A; gcongr
        have hexp_le_A : K * expRamp γ K (t + r) ≤ A := by
          have htr_le : expRamp γ K (t + r) ≤ 2 * Real.exp (1 / 2) * αu := by
            rcases le_total t (γ / 2) with ht1 | ht1
            · rcases le_total (t + r) γ with htrγ | hγtr
              · rw [expRamp_of_mem_exp hγ h1'.le htrγ]
                have hexp_le : (Real.pi / 2) * Real.exp (K * (t + r - γ)) ≤
                    Real.exp (1 / 2) * rampCorner γ K := by
                  unfold rampCorner
                  rw [mul_left_comm (Real.exp (1 / 2)), ← Real.exp_add]
                  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (half_pos Real.pi_pos).le
                  have : K * t ≤ K * (γ / 2) := mul_le_mul_of_nonneg_left ht1 hK.le
                  linarith
                calc
                  (Real.pi / 2) * Real.exp (K * (t + r - γ)) ≤
                      Real.exp (1 / 2) * rampCorner γ K := hexp_le
                  _ ≤ Real.exp (1 / 2) * (2 * αu) :=
                    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
                  _ = 2 * Real.exp (1 / 2) * αu := by ring
              · exfalso; linarith
            · rcases le_total (t + r) γ with htrγ | hγtr
              · have htγ : t ≤ γ := by linarith
                rw [expRamp_of_mem_exp hγ h1'.le htrγ]
                have hα_eq : αu = (Real.pi / 2) * Real.exp (K * (t - γ)) :=
                  expRamp_of_mem_exp hγ ht1 htγ
                calc
                  (Real.pi / 2) * Real.exp (K * (t + r - γ)) =
                      Real.exp (K * r) * αu := by
                    rw [hα_eq, mul_left_comm (Real.exp (K * r)), ← Real.exp_add]
                    congr 2; ring
                  _ ≤ Real.exp (1 / 2) * αu :=
                    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hKr) hα_mem.1
                  _ ≤ 2 * Real.exp (1 / 2) * αu := by nlinarith [Real.exp_pos (1 / 2 : ℝ), hα_mem.1]
              · rw [expRamp_of_ge hγ hγtr]
                rcases le_total t γ with htγ | hγt
                · have hα_eq : αu = (Real.pi / 2) * Real.exp (K * (t - γ)) :=
                    expRamp_of_mem_exp hγ ht1 htγ
                  have h1_le : 1 ≤ Real.exp (1 / 2) * Real.exp (K * (t - γ)) := by
                    rw [← Real.exp_add]
                    refine Real.one_le_exp ?_
                    have : K * (γ - t) ≤ K * r := mul_le_mul_of_nonneg_left (by linarith) hK.le
                    linarith
                  calc
                    Real.pi / 2 ≤ (Real.pi / 2) * (Real.exp (1 / 2) * Real.exp (K * (t - γ))) :=
                      le_mul_of_one_le_right (half_pos Real.pi_pos).le h1_le
                    _ = Real.exp (1 / 2) * αu := by rw [hα_eq]; ring
                    _ ≤ 2 * Real.exp (1 / 2) * αu := by
                      nlinarith [Real.exp_pos (1 / 2 : ℝ), hα_mem.1]
                · have hα_eq : αu = Real.pi / 2 := expRamp_of_ge hγ hγt
                  rw [hα_eq]
                  nlinarith [Real.pi_pos]
          calc
            K * expRamp γ K (t + r) ≤ K * (2 * Real.exp (1 / 2) * αu) :=
              mul_le_mul_of_nonneg_left htr_le hK.le
            _ ≤ K * (2 * Real.exp (1 / 2) * ((Real.pi / 2) * Real.sin αu)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hjordan (by positivity)) hK.le
            _ = A := by unfold A; ring
        exact max_le hlin_le_A hexp_le_A
      · have hnonneg_if : 0 ≤ if u ∈ Set.Icc (1 - bOuter) (2 + bOuter) then
            (2 * rampCorner γ K / γ) ^ 2 else 0 := by split <;> positivity
        have hAsq : A ^ 2 = (Real.pi * Real.exp (1 / 2)) ^ 2 * K ^ 2 * Real.sin αu ^ 2 := by
          unfold A; ring
        linarith

/-! ## Level-`k` Section 3.2 window angle properties (`K_j = 2 / γ_j`) -/

lemma windowAngle_mem_Icc {b : ℝ} (hb : 0 < b) (k : ℕ) (u : ℝ) :
    windowAngle b k u ∈ Set.Icc 0 (Real.pi / 2) :=
  symmetricWindow_mem_Icc _ (windowGap_pos hb k) (windowSteepness_pos hb k).le u

lemma cos_windowAngle_mem_Icc {b : ℝ} (hb : 0 < b) (k : ℕ) (u : ℝ) :
    Real.cos (windowAngle b k u) ∈ Set.Icc 0 1 :=
  cos_mem_Icc_of_mem_Icc (windowAngle_mem_Icc hb k u)

lemma sin_windowAngle_mem_Icc {b : ℝ} (hb : 0 < b) (k : ℕ) (u : ℝ) :
    Real.sin (windowAngle b k u) ∈ Set.Icc 0 1 :=
  sin_mem_Icc_of_mem_Icc (windowAngle_mem_Icc hb k u)

lemma cos_windowAngle_nonneg {b : ℝ} (hb : 0 < b) (k : ℕ) (u : ℝ) :
    0 ≤ Real.cos (windowAngle b k u) :=
  (cos_windowAngle_mem_Icc hb k u).1

lemma sin_windowAngle_nonneg {b : ℝ} (hb : 0 < b) (k : ℕ) (u : ℝ) :
    0 ≤ Real.sin (windowAngle b k u) :=
  (sin_windowAngle_mem_Icc hb k u).1

lemma windowAngle_eq_zero_iff {b : ℝ} (hb : 0 < b) (k : ℕ) (u : ℝ) :
    windowAngle b k u = 0 ↔ 1 - windowMid b k ≤ u ∧ u ≤ 2 + windowMid b k :=
  symmetricWindow_eq_zero_iff (windowGap_pos hb k) (windowSteepness_pos hb k).le u

lemma windowAngle_eq_zero_of_mem {b : ℝ} (hb : 0 < b) (k : ℕ) {u : ℝ}
    (hu : u ∈ Set.Icc (1 - windowMid b k) (2 + windowMid b k)) :
    windowAngle b k u = 0 :=
  (windowAngle_eq_zero_iff hb k u).mpr hu

/-- Explicit formula on the lower linear strip
`[1 - b'_{k+1} - γ_{k+1} / 2, 1 - b'_{k+1}]` of duration `γ_{k+1} / 2`. -/
lemma windowAngle_of_mem_lower_linear {b : ℝ} (hb : 0 < b) (k : ℕ) {u : ℝ}
    (hlo : 1 - windowMid b k - windowGap b k / 2 ≤ u)
    (hhi : u ≤ 1 - windowMid b k) :
    windowAngle b k u =
      (2 * rampCorner (windowGap b k) (windowSteepness b k) / windowGap b k) *
        ((1 - windowMid b k) - u) := by
  have hm := windowMid_nonneg hb.le k
  unfold windowAngle symmetricWindow
  rw [plateauDist_of_le_left (by linarith) hhi,
    expRamp_of_mem_linear (by linarith) (by linarith)]

/-- Explicit formula on the lower exponential strip
`[1 - b'_{k+1} - γ_{k+1}, 1 - b'_{k+1} - γ_{k+1} / 2]` of duration `γ_{k+1} / 2`. -/
lemma windowAngle_of_mem_lower_exp {b : ℝ} (hb : 0 < b) (k : ℕ) {u : ℝ}
    (hlo : 1 - windowMid b k - windowGap b k ≤ u)
    (hhi : u ≤ 1 - windowMid b k - windowGap b k / 2) :
    windowAngle b k u =
      (Real.pi / 2) * Real.exp (windowSteepness b k *
        ((1 - windowMid b k - windowGap b k) - u)) := by
  have hm := windowMid_nonneg hb.le k
  have hg := windowGap_pos hb k
  unfold windowAngle symmetricWindow
  rw [plateauDist_of_le_left (by linarith) (by linarith),
    expRamp_of_mem_exp hg (by linarith) (by linarith)]
  congr 2
  ring

/-- Explicit formula on the upper linear strip
`[2 + b'_{k+1}, 2 + b'_{k+1} + γ_{k+1} / 2]` of duration `γ_{k+1} / 2`. -/
lemma windowAngle_of_mem_upper_linear {b : ℝ} (hb : 0 < b) (k : ℕ) {u : ℝ}
    (hlo : 2 + windowMid b k ≤ u)
    (hhi : u ≤ 2 + windowMid b k + windowGap b k / 2) :
    windowAngle b k u =
      (2 * rampCorner (windowGap b k) (windowSteepness b k) / windowGap b k) *
        (u - (2 + windowMid b k)) := by
  have hm := windowMid_nonneg hb.le k
  unfold windowAngle symmetricWindow
  rw [plateauDist_of_ge_right (by linarith) hlo,
    expRamp_of_mem_linear (by linarith) (by linarith)]

/-- Explicit formula on the upper exponential strip
`[2 + b'_{k+1} + γ_{k+1} / 2, 2 + b'_{k+1} + γ_{k+1}]` of duration `γ_{k+1} / 2`. -/
lemma windowAngle_of_mem_upper_exp {b : ℝ} (hb : 0 < b) (k : ℕ) {u : ℝ}
    (hlo : 2 + windowMid b k + windowGap b k / 2 ≤ u)
    (hhi : u ≤ 2 + windowMid b k + windowGap b k) :
    windowAngle b k u =
      (Real.pi / 2) * Real.exp (windowSteepness b k *
        (u - (2 + windowMid b k + windowGap b k))) := by
  have hm := windowMid_nonneg hb.le k
  have hg := windowGap_pos hb k
  unfold windowAngle symmetricWindow
  rw [plateauDist_of_ge_right (by linarith) (by linarith),
    expRamp_of_mem_exp hg (by linarith) (by linarith)]
  congr 2
  ring

/-- Exact flat-top characterization: at every level `k` (including `k = 0`, i.e. `j = 1`,
where `b'_1 + γ_1 = 7b / 8 < b = b_1`), the ramp of duration `γ_{k+1}` reaches `π / 2`
inside `(1 - b_{k+1}, 2 + b_{k+1})` and has a flat top beyond `b'_{k+1} + γ_{k+1}`. -/
lemma windowAngle_eq_pi_div_two_iff {b : ℝ} (hb : 0 < b) (k : ℕ) (u : ℝ) :
    windowAngle b k u = Real.pi / 2 ↔
      u ≤ 1 - (windowMid b k + windowGap b k) ∨
        2 + (windowMid b k + windowGap b k) ≤ u :=
  symmetricWindow_eq_pi_div_two_iff (windowGap_pos hb k) (windowSteepness_pos hb k) u

lemma windowAngle_eq_pi_div_two_of_outside {b : ℝ} (hb : 0 < b) (k : ℕ) {u : ℝ}
    (hu : u ≤ 1 - windowOuter b k ∨ 2 + windowOuter b k ≤ u) :
    windowAngle b k u = Real.pi / 2 := by
  rw [windowAngle_eq_pi_div_two_iff hb k u]
  have hlt := windowMid_add_gap_le_outer hb.le k
  rcases hu with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Exact support of the nonzero cosine (full, label `f`) branch at level `k`. -/
theorem cos_windowAngle_ne_zero_iff {b : ℝ} (hb : 0 < b) (k : ℕ) (u : ℝ) :
    Real.cos (windowAngle b k u) ≠ 0 ↔
      1 - (windowMid b k + windowGap b k) < u ∧
        u < 2 + (windowMid b k + windowGap b k) :=
  cos_symmetricWindow_ne_zero_iff (windowGap_pos hb k) (windowSteepness_pos hb k) u

/-- Strict outer-window support inclusion for the cosine (full) branch: because the
ramp finishes at `b'_{k+1} + γ_{k+1} < b_{k+1}`, the support lies strictly inside
`(1 - b_{k+1}, 2 + b_{k+1})`. -/
theorem cos_windowAngle_support_strict {b : ℝ} (hb : 0 < b) (k : ℕ) {u : ℝ}
    (h : Real.cos (windowAngle b k u) ≠ 0) :
    1 - windowOuter b k < u ∧ u < 2 + windowOuter b k := by
  obtain ⟨h1, h2⟩ := (cos_windowAngle_ne_zero_iff hb k u).mp h
  have hlt := windowMid_add_gap_lt_outer hb k
  exact ⟨by linarith, by linarith⟩

/-- Section 3.2 support bound for the cosine (full) branch: `1 - b_j ≤ u ≤ 2 + b_j`. -/
theorem cos_windowAngle_support {b : ℝ} (hb : 0 < b) (k : ℕ) {u : ℝ}
    (h : Real.cos (windowAngle b k u) ≠ 0) :
    1 - windowOuter b k ≤ u ∧ u ≤ 2 + windowOuter b k := by
  obtain ⟨h1, h2⟩ := cos_windowAngle_support_strict hb k h
  exact ⟨h1.le, h2.le⟩

lemma cos_windowAngle_eq_zero_of_outside {b : ℝ} (hb : 0 < b) (k : ℕ) {u : ℝ}
    (hu : u ≤ 1 - windowOuter b k ∨ 2 + windowOuter b k ≤ u) :
    Real.cos (windowAngle b k u) = 0 := by
  rw [windowAngle_eq_pi_div_two_of_outside hb k hu, Real.cos_pi_div_two]

/-- Any block with occupancy `u ≤ 1 - 2 * b` (i.e. `u ≤ 1 - ν / 4` when `b = ν / 8`)
has zero cosine weight at every scale `k`, forcing the non-full branch. -/
lemma cos_windowAngle_eq_zero_of_le_one_sub_two_mul {b : ℝ} (hb : 0 < b) (k : ℕ) {u : ℝ}
    (hu : u ≤ 1 - 2 * b) :
    Real.cos (windowAngle b k u) = 0 := by
  refine cos_windowAngle_eq_zero_of_outside hb k (Or.inl ?_)
  linarith [windowOuter_le_two_mul hb.le k]

/-- Exact support of the nonzero sine (non-full, label `n`) branch at level `k`. -/
theorem sin_windowAngle_ne_zero_iff {b : ℝ} (hb : 0 < b) (k : ℕ) (u : ℝ) :
    Real.sin (windowAngle b k u) ≠ 0 ↔
      u < 1 - windowMid b k ∨ 2 + windowMid b k < u :=
  sin_symmetricWindow_ne_zero_iff (windowGap_pos hb k) (windowSteepness_pos hb k).le u

/-- Section 3.2 support bound for the sine (non-full) branch: `u ≤ 1 - b'_j ∨ 2 + b'_j ≤ u`. -/
theorem sin_windowAngle_support {b : ℝ} (hb : 0 < b) (k : ℕ) {u : ℝ}
    (h : Real.sin (windowAngle b k u) ≠ 0) :
    u ≤ 1 - windowMid b k ∨ 2 + windowMid b k ≤ u := by
  rcases (sin_windowAngle_ne_zero_iff hb k u).mp h with h1 | h2
  · exact Or.inl h1.le
  · exact Or.inr h2.le

/-- Exact cosine support at the base cube scale `k = 0` (`j = 1`), showing the flat top
between `1 - b` and `1 - 7b / 8` and between `2 + 7b / 8` and `2 + b`. -/
theorem cos_windowAngle_zero_ne_zero_iff {b : ℝ} (hb : 0 < b) (u : ℝ) :
    Real.cos (windowAngle b 0 u) ≠ 0 ↔ 1 - 7 * b / 8 < u ∧ u < 2 + 7 * b / 8 := by
  rw [cos_windowAngle_ne_zero_iff hb 0 u, windowMid_add_gap_zero]

theorem cos_windowAngle_zero_support {b : ℝ} (hb : 0 < b) {u : ℝ}
    (h : Real.cos (windowAngle b 0 u) ≠ 0) :
    1 - b ≤ u ∧ u ≤ 2 + b := by
  simpa only [windowOuter_zero] using cos_windowAngle_support hb 0 h

theorem sin_windowAngle_zero_ne_zero_iff {b : ℝ} (hb : 0 < b) (u : ℝ) :
    Real.sin (windowAngle b 0 u) ≠ 0 ↔ u < 1 - 3 * b / 4 ∨ 2 + 3 * b / 4 < u := by
  rw [sin_windowAngle_ne_zero_iff hb 0 u, windowMid_zero]

theorem sin_windowAngle_zero_support {b : ℝ} (hb : 0 < b) {u : ℝ}
    (h : Real.sin (windowAngle b 0 u) ≠ 0) :
    u ≤ 1 - 3 * b / 4 ∨ 2 + 3 * b / 4 ≤ u := by
  simpa only [windowMid_zero] using sin_windowAngle_support hb 0 h

/-- Global real Lipschitz bound `π / γ_{k+1}` for `windowAngle b k`. -/
theorem windowAngle_lipschitz {b : ℝ} (hb : 0 < b) (k : ℕ) (u v : ℝ) :
    |windowAngle b k v - windowAngle b k u| ≤
      (Real.pi / windowGap b k) * |v - u| := by
  have hg := windowGap_pos hb k
  unfold windowAngle symmetricWindow windowSteepness Scale.steepness
  exact (expRamp_lipschitz_two_div hg _ _).trans
    (mul_le_mul_of_nonneg_left (plateauDist_lipschitz _ _ v u) (by positivity))

theorem windowAngle_lipschitzWith {b : ℝ} (hb : 0 < b) (k : ℕ) :
    LipschitzWith (Real.toNNReal (Real.pi / windowGap b k)) (windowAngle b k) :=
  lipschitzWith_of_abs_sub_le (fun x y => windowAngle_lipschitz hb k y x)

lemma windowAngle_continuous {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Continuous (windowAngle b k) :=
  (windowAngle_lipschitzWith hb k).continuous

/-- `LocalSlope` estimate directly in the form required by `WeakExchange.ScaledPrice`. -/
theorem windowAngle_localSlope {b : ℝ} (hb : 0 < b) (k : ℕ) (u r : ℝ) :
    LocalSlope (windowAngle b k) u r (Real.pi / windowGap b k) :=
  localSlope_of_lipschitz (fun x y => windowAngle_lipschitz hb k y x) u r

/-- Zero `LocalSlope` in the outer flat-top region (e.g. when `u_B < 1 / 2` or `u_B > 4`
away from the window, so no read price is paid outside the window). -/
theorem windowAngle_localSlope_zero_outside {b : ℝ} (hb : 0 < b) (k : ℕ) {u r : ℝ}
    (hu : u + r ≤ 1 - (windowMid b k + windowGap b k) ∨
      2 + (windowMid b k + windowGap b k) ≤ u - r) :
    LocalSlope (windowAngle b k) u r 0 := by
  refine localSlope_zero_of_const fun v hv => ?_
  obtain ⟨h1, h2⟩ := abs_le.mp hv
  have hpi_v : windowAngle b k v = Real.pi / 2 := by
    rw [windowAngle_eq_pi_div_two_iff hb k v]
    rcases hu with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hpi_u : windowAngle b k u = Real.pi / 2 := by
    rw [windowAngle_eq_pi_div_two_iff hb k u]
    have hr0 : 0 ≤ r := (abs_nonneg _).trans hv
    rcases hu with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rw [hpi_v, hpi_u]

theorem windowAngle_localSlope_zero_of_outer {b : ℝ} (hb : 0 < b) (k : ℕ) {u r : ℝ}
    (hu : u + r ≤ 1 - windowOuter b k ∨ 2 + windowOuter b k ≤ u - r) :
    LocalSlope (windowAngle b k) u r 0 := by
  refine windowAngle_localSlope_zero_outside hb k ?_
  have hle := windowMid_add_gap_le_outer hb.le k
  rcases hu with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- When `2 * b + r ≤ 1 / 2`, any argument `u ≤ 1 / 2` or `5 / 2 ≤ u` (in particular
`4 ≤ u`, where `ScaledPrice.normalized_price` is not needed) lies in the flat-top region
with zero `LocalSlope`. -/
theorem windowAngle_localSlope_zero_of_far {b : ℝ} (hb : 0 < b) (k : ℕ) {u r : ℝ}
    (hbr : 2 * b + r ≤ 1 / 2) (hu : u ≤ 1 / 2 ∨ 5 / 2 ≤ u) :
    LocalSlope (windowAngle b k) u r 0 := by
  refine windowAngle_localSlope_zero_of_outer hb k ?_
  have hout := windowOuter_le_two_mul hb.le k
  rcases hu with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Zero `LocalSlope` deep inside the central plateau `[1 - b'_{k+1}, 2 + b'_{k+1}]`. -/
theorem windowAngle_localSlope_zero_inside {b : ℝ} (hb : 0 < b) (k : ℕ) {u r : ℝ}
    (hlo : 1 - windowMid b k ≤ u - r) (hhi : u + r ≤ 2 + windowMid b k) :
    LocalSlope (windowAngle b k) u r 0 := by
  refine localSlope_zero_of_const fun v hv => ?_
  obtain ⟨h1, h2⟩ := abs_le.mp hv
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hv
  rw [windowAngle_eq_zero_of_mem hb k ⟨by linarith, by linarith⟩,
    windowAngle_eq_zero_of_mem hb k ⟨by linarith, by linarith⟩]

/-- Dichotomy for `windowAngle b k`: either the `LocalSlope` at `(u, r)` is `0`, or `u`
lies within `r` of one of the two active transition strips and `LocalSlope` is bounded by
`π / γ_{k+1}`. -/
theorem windowAngle_localSlope_cases {b : ℝ} (hb : 0 < b) (k : ℕ) (u r : ℝ) :
    LocalSlope (windowAngle b k) u r 0 ∨
      ((1 - (windowMid b k + windowGap b k) - r < u ∧
          u < 2 + (windowMid b k + windowGap b k) + r) ∧
        (u - r < 1 - windowMid b k ∨ 2 + windowMid b k < u + r) ∧
        LocalSlope (windowAngle b k) u r (Real.pi / windowGap b k)) := by
  by_cases hout : u + r ≤ 1 - (windowMid b k + windowGap b k) ∨
      2 + (windowMid b k + windowGap b k) ≤ u - r
  · exact Or.inl (windowAngle_localSlope_zero_outside hb k hout)
  · by_cases hin : 1 - windowMid b k ≤ u - r ∧ u + r ≤ 2 + windowMid b k
    · exact Or.inl (windowAngle_localSlope_zero_inside hb k hin.1 hin.2)
    · refine Or.inr ⟨?_, ?_, windowAngle_localSlope hb k u r⟩
      · exact ⟨by by_contra h; exact hout (Or.inl (by linarith)),
          by by_contra h; exact hout (Or.inr (by linarith))⟩
      · by_cases h1 : u - r < 1 - windowMid b k
        · exact Or.inl h1
        · exact Or.inr (lt_of_not_ge fun h2 => hin ⟨not_lt.mp h1, h2⟩)

/-- Exact exponential ODE `α' = -K_{k+1} * α` on the lower exponential section
`(1 - b'_{k+1} - γ_{k+1}, 1 - b'_{k+1} - γ_{k+1} / 2)` of duration `γ_{k+1} / 2`. -/
lemma hasDerivAt_windowAngle_lower_exp {b : ℝ} (hb : 0 < b) (k : ℕ) {u : ℝ}
    (hu : u ∈ Set.Ioo (1 - windowMid b k - windowGap b k)
      (1 - windowMid b k - windowGap b k / 2)) :
    HasDerivAt (windowAngle b k) (-windowSteepness b k * windowAngle b k u) u :=
  hasDerivAt_symmetricWindow_lower_exp (windowMid_nonneg hb.le k) (windowGap_pos hb k) hu

/-- Exact exponential ODE `α' = K_{k+1} * α` on the upper exponential section
`(2 + b'_{k+1} + γ_{k+1} / 2, 2 + b'_{k+1} + γ_{k+1})` of duration `γ_{k+1} / 2`. -/
lemma hasDerivAt_windowAngle_upper_exp {b : ℝ} (hb : 0 < b) (k : ℕ) {u : ℝ}
    (hu : u ∈ Set.Ioo (2 + windowMid b k + windowGap b k / 2)
      (2 + windowMid b k + windowGap b k)) :
    HasDerivAt (windowAngle b k) (windowSteepness b k * windowAngle b k u) u :=
  hasDerivAt_symmetricWindow_upper_exp (windowMid_nonneg hb.le k) (windowGap_pos hb k) hu

/-- Equation (3.2) specialized to `windowAngle b k`. -/
theorem windowAngle_localSlope_eq_3_2 {b : ℝ} (hb : 0 < b) (k : ℕ) {u r : ℝ}
    (hr0 : 0 ≤ r) (hKr : windowSteepness b k * r ≤ 1 / 2) :
    ∃ A : ℝ, 0 ≤ A ∧ LocalSlope (windowAngle b k) u r A ∧
      A ^ 2 ≤ (Real.pi * Real.exp (1 / 2)) ^ 2 * windowSteepness b k ^ 2 *
          Real.sin (windowAngle b k u) ^ 2 +
        (if u ∈ Set.Icc (1 - windowOuter b k) (2 + windowOuter b k) then
          (2 * rampCorner (windowGap b k) (windowSteepness b k) /
            windowGap b k) ^ 2 else 0) :=
  symmetricWindow_localSlope_eq_3_2 (windowGap_pos hb k) (windowSteepness_pos hb k)
    (by rw [windowSteepness_mul_gap hb.ne' k]; norm_num)
    (windowMid_add_gap_le_outer hb.le k) hr0 hKr

/-! ## Fine classification angles on base cubes: general linear ramp, mixed/few, occupied/void, low/high -/

/-- Clamped linear angle transition from `0` on `(-∞, lo]` to `π / 2` on `[hi, ∞)`. -/
def linearAngle (lo hi x : ℝ) : ℝ :=
  if x ≤ lo then 0
  else if x < hi then (Real.pi / (2 * (hi - lo))) * (x - lo)
  else Real.pi / 2

lemma linearAngle_of_le {lo hi x : ℝ} (hx : x ≤ lo) :
    linearAngle lo hi x = 0 :=
  ite_eq_left hx

lemma linearAngle_of_mem {lo hi x : ℝ} (h : lo < hi) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    linearAngle lo hi x = (Real.pi / (2 * (hi - lo))) * (x - lo) := by
  unfold linearAngle
  rcases hlo.eq_or_lt with rfl | hgt
  · simp
  · rw [ite_eq_right (not_le.mpr hgt)]
    rcases hhi.eq_or_lt with rfl | hlt
    · rw [ite_eq_right (lt_irrefl x)]
      have hne : x - lo ≠ 0 := sub_ne_zero.mpr h.ne'
      field_simp
    · exact ite_eq_left hlt

lemma linearAngle_of_ge {lo hi x : ℝ} (h : lo < hi) (hx : hi ≤ x) :
    linearAngle lo hi x = Real.pi / 2 := by
  unfold linearAngle
  rw [ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hx)]

lemma linearAngle_mem_Icc {lo hi : ℝ} (h : lo < hi) (x : ℝ) :
    linearAngle lo hi x ∈ Set.Icc 0 (Real.pi / 2) := by
  have hpi : 0 ≤ Real.pi / 2 := (half_pos Real.pi_pos).le
  rcases le_total x lo with hx | hx
  · rw [linearAngle_of_le hx]
    exact ⟨le_rfl, hpi⟩
  · rcases le_total x hi with hxh | hxh
    · rw [linearAngle_of_mem h hx hxh]
      have hlen : 0 < hi - lo := sub_pos.mpr h
      have hslope : 0 ≤ Real.pi / (2 * (hi - lo)) := by positivity
      refine ⟨mul_nonneg hslope (sub_nonneg.mpr hx), ?_⟩
      calc
        (Real.pi / (2 * (hi - lo))) * (x - lo) ≤
            (Real.pi / (2 * (hi - lo))) * (hi - lo) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hxh lo) hslope
        _ = Real.pi / 2 := by have := hlen.ne'; field_simp
    · rw [linearAngle_of_ge h hxh]
      exact ⟨hpi, le_rfl⟩

lemma linearAngle_mono {lo hi : ℝ} (h : lo < hi) :
    Monotone (linearAngle lo hi) := by
  intro x y hxy
  have hlen : 0 < hi - lo := sub_pos.mpr h
  rcases le_total y lo with hy | hy
  · rw [linearAngle_of_le (hxy.trans hy), linearAngle_of_le hy]
  · rcases le_total hi x with hx | hx
    · rw [linearAngle_of_ge h hx, linearAngle_of_ge h (hx.trans hxy)]
    · have hclamp_x : linearAngle lo hi x = linearAngle lo hi (max lo x) := by
        rcases le_total x lo with hxl | hlx
        · rw [max_eq_left hxl, linearAngle_of_le hxl, linearAngle_of_le le_rfl]
        · rw [max_eq_right hlx]
      have hclamp_y : linearAngle lo hi y = linearAngle lo hi (min y hi) := by
        rcases le_total y hi with hyh | hhy
        · rw [min_eq_left hyh]
        · rw [min_eq_right hhy, linearAngle_of_ge h hhy, linearAngle_of_ge h le_rfl]
      rw [hclamp_x, hclamp_y,
        linearAngle_of_mem h (le_max_left _ _) (max_le h.le hx),
        linearAngle_of_mem h (le_min hy h.le) (min_le_right _ _)]
      refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ lo) (by positivity)
      exact max_le (le_min hy h.le) (le_min hxy hx)

lemma cos_linearAngle_ne_zero_iff {lo hi : ℝ} (h : lo < hi) (x : ℝ) :
    Real.cos (linearAngle lo hi x) ≠ 0 ↔ x < hi := by
  have hmem := linearAngle_mem_Icc h x
  rw [cos_ne_zero_iff_of_mem_Icc hmem.1 hmem.2]
  constructor
  · intro hlt
    by_contra! hge
    rw [linearAngle_of_ge h hge] at hlt
    exact lt_irrefl _ hlt
  · intro hlt
    rcases le_total x lo with hx | hx
    · rw [linearAngle_of_le hx]
      exact half_pos Real.pi_pos
    · rw [linearAngle_of_mem h hx hlt.le]
      have hlen : 0 < hi - lo := sub_pos.mpr h
      have hslope : 0 < Real.pi / (2 * (hi - lo)) := by positivity
      calc
        (Real.pi / (2 * (hi - lo))) * (x - lo) <
            (Real.pi / (2 * (hi - lo))) * (hi - lo) :=
          mul_lt_mul_of_pos_left (sub_lt_sub_right hlt lo) hslope
        _ = Real.pi / 2 := by have := hlen.ne'; field_simp

lemma sin_linearAngle_ne_zero_iff {lo hi : ℝ} (h : lo < hi) (x : ℝ) :
    Real.sin (linearAngle lo hi x) ≠ 0 ↔ lo < x := by
  have hmem := linearAngle_mem_Icc h x
  rw [sin_ne_zero_iff_of_mem_Icc hmem.1 hmem.2]
  constructor
  · intro hgt
    by_contra! hle
    rw [linearAngle_of_le hle] at hgt
    exact lt_irrefl _ hgt
  · intro hgt
    rcases le_total x hi with hxh | hxh
    · rw [linearAngle_of_mem h hgt.le hxh]
      have hlen : 0 < hi - lo := sub_pos.mpr h
      have hdx : 0 < x - lo := sub_pos.mpr hgt
      positivity
    · rw [linearAngle_of_ge h hxh]
      exact half_pos Real.pi_pos

lemma linearAngle_lipschitz {lo hi : ℝ} (h : lo < hi) (x y : ℝ) :
    |linearAngle lo hi x - linearAngle lo hi y| ≤
      (Real.pi / (2 * (hi - lo))) * |x - y| := by
  have hlen : 0 < hi - lo := sub_pos.mpr h
  have hslope : 0 ≤ Real.pi / (2 * (hi - lo)) := by positivity
  refine lipschitz_of_le (fun a b hab => ?_) x y
  rw [abs_of_nonneg (sub_nonneg.mpr (linearAngle_mono h hab))]
  rcases le_total b lo with hb | hb
  · rw [linearAngle_of_le hb, linearAngle_of_le (hab.trans hb), sub_self]
    exact mul_nonneg hslope (sub_nonneg.mpr hab)
  · rcases le_total hi a with ha | ha
    · rw [linearAngle_of_ge h (ha.trans hab), linearAngle_of_ge h ha, sub_self]
      exact mul_nonneg hslope (sub_nonneg.mpr hab)
    · let a' := max lo a
      let b' := min b hi
      have ha_eq : linearAngle lo hi a = linearAngle lo hi a' := by
        rcases le_total a lo with hal | hla
        · rw [show a' = lo from max_eq_left hal, linearAngle_of_le hal, linearAngle_of_le le_rfl]
        · rw [show a' = a from max_eq_right hla]
      have hb_eq : linearAngle lo hi b = linearAngle lo hi b' := by
        rcases le_total b hi with hbh | hhb
        · rw [show b' = b from min_eq_left hbh]
        · rw [show b' = hi from min_eq_right hhb, linearAngle_of_ge h hhb, linearAngle_of_ge h le_rfl]
      have ha'b' : a' ≤ b' := max_le (le_min hb h.le) (le_min hab ha)
      rw [ha_eq, hb_eq,
        linearAngle_of_mem h (le_max_left _ _) (max_le h.le ha),
        linearAngle_of_mem h (le_min hb h.le) (min_le_right _ _), ← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ hslope
      have hb'_le : b' ≤ b := min_le_left _ _
      have ha_le : a ≤ a' := le_max_right _ _
      linarith

lemma linearAngle_lipschitzWith {lo hi : ℝ} (h : lo < hi) :
    LipschitzWith (Real.toNNReal (Real.pi / (2 * (hi - lo)))) (linearAngle lo hi) :=
  lipschitzWith_of_abs_sub_le (linearAngle_lipschitz h)

lemma linearAngle_localSlope {lo hi : ℝ} (h : lo < hi) (u r : ℝ) :
    LocalSlope (linearAngle lo hi) u r (Real.pi / (2 * (hi - lo))) :=
  localSlope_of_lipschitz (linearAngle_lipschitz h) u r

lemma linearAngle_localSlope_zero_outside {lo hi u r : ℝ} (h : lo < hi)
    (hu : u + r ≤ lo ∨ hi ≤ u - r) :
    LocalSlope (linearAngle lo hi) u r 0 := by
  refine localSlope_zero_of_const fun v hv => ?_
  obtain ⟨h1, h2⟩ := abs_le.mp hv
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hv
  rcases hu with hlo | hhi
  · rw [linearAngle_of_le (by linarith), linearAngle_of_le (by linarith)]
  · rw [linearAngle_of_ge h (by linarith), linearAngle_of_ge h (by linarith)]

/-- Fine angle on `[b / 8, b / 4]` separating `few` (cosine branch, `u ≤ b / 4`) from
`mixed` (sine branch, `b / 8 ≤ u`). -/
def mixedFewAngle (b u : ℝ) : ℝ :=
  linearAngle (b / 8) (b / 4) u

lemma mixedFewAngle_mem_Icc {b : ℝ} (hb : 0 < b) (u : ℝ) :
    mixedFewAngle b u ∈ Set.Icc 0 (Real.pi / 2) :=
  linearAngle_mem_Icc (by linarith) u

lemma cos_mixedFewAngle_mem_Icc {b : ℝ} (hb : 0 < b) (u : ℝ) :
    Real.cos (mixedFewAngle b u) ∈ Set.Icc 0 1 :=
  cos_mem_Icc_of_mem_Icc (mixedFewAngle_mem_Icc hb u)

lemma sin_mixedFewAngle_mem_Icc {b : ℝ} (hb : 0 < b) (u : ℝ) :
    Real.sin (mixedFewAngle b u) ∈ Set.Icc 0 1 :=
  sin_mem_Icc_of_mem_Icc (mixedFewAngle_mem_Icc hb u)

/-- Exact support of the `few` (cosine) branch of `mixedFewAngle`. -/
theorem cos_mixedFewAngle_ne_zero_iff {b : ℝ} (hb : 0 < b) (u : ℝ) :
    Real.cos (mixedFewAngle b u) ≠ 0 ↔ u < b / 4 :=
  cos_linearAngle_ne_zero_iff (by linarith) u

theorem cos_mixedFewAngle_support {b : ℝ} (hb : 0 < b) {u : ℝ}
    (h : Real.cos (mixedFewAngle b u) ≠ 0) :
    u ≤ b / 4 :=
  ((cos_mixedFewAngle_ne_zero_iff hb u).mp h).le

/-- Exact support of the `mixed` (sine) branch of `mixedFewAngle`. -/
theorem sin_mixedFewAngle_ne_zero_iff {b : ℝ} (hb : 0 < b) (u : ℝ) :
    Real.sin (mixedFewAngle b u) ≠ 0 ↔ b / 8 < u :=
  sin_linearAngle_ne_zero_iff (by linarith) u

theorem sin_mixedFewAngle_support {b : ℝ} (hb : 0 < b) {u : ℝ}
    (h : Real.sin (mixedFewAngle b u) ≠ 0) :
    b / 8 ≤ u :=
  ((sin_mixedFewAngle_ne_zero_iff hb u).mp h).le

/-- Lipschitz bound `4 * π / b` (order `C / b`) for `mixedFewAngle`. -/
theorem mixedFewAngle_lipschitz {b : ℝ} (hb : 0 < b) (x y : ℝ) :
    |mixedFewAngle b x - mixedFewAngle b y| ≤ (4 * Real.pi / b) * |x - y| := by
  have heq : Real.pi / (2 * (b / 4 - b / 8)) = 4 * Real.pi / b := by
    have := hb.ne'; field_simp; ring
  simpa only [mixedFewAngle, heq] using linearAngle_lipschitz (lo := b / 8) (hi := b / 4) (by linarith) x y

theorem mixedFewAngle_lipschitzWith {b : ℝ} (hb : 0 < b) :
    LipschitzWith (Real.toNNReal (4 * Real.pi / b)) (mixedFewAngle b) :=
  lipschitzWith_of_abs_sub_le (mixedFewAngle_lipschitz hb)

theorem mixedFewAngle_localSlope {b : ℝ} (hb : 0 < b) (u r : ℝ) :
    LocalSlope (mixedFewAngle b) u r (4 * Real.pi / b) :=
  localSlope_of_lipschitz (mixedFewAngle_lipschitz hb) u r

theorem mixedFewAngle_localSlope_zero_outside {b u r : ℝ} (hb : 0 < b)
    (hu : u + r ≤ b / 8 ∨ b / 4 ≤ u - r) :
    LocalSlope (mixedFewAngle b) u r 0 :=
  linearAngle_localSlope_zero_outside (by linarith) hu

theorem mixedFewAngle_localSlope_cases {b : ℝ} (hb : 0 < b) (u r : ℝ) :
    LocalSlope (mixedFewAngle b) u r 0 ∨
      (b / 8 - r < u ∧ u < b / 4 + r ∧
        LocalSlope (mixedFewAngle b) u r (4 * Real.pi / b)) := by
  by_cases hout : u + r ≤ b / 8 ∨ b / 4 ≤ u - r
  · exact Or.inl (mixedFewAngle_localSlope_zero_outside hb hout)
  · refine Or.inr ⟨?_, ?_, mixedFewAngle_localSlope hb u r⟩
    · by_contra h; exact hout (Or.inl (by linarith))
    · by_contra h; exact hout (Or.inr (by linarith))

/-- Fine angle on `[1 / 32, 1 / 16]` of the smoothed hole count `n_Q`, separating
`void` (cosine branch, `n ≤ 1 / 16`) from `occupied` (sine branch, `1 / 32 ≤ n`). -/
def occupiedVoidAngle (n : ℝ) : ℝ :=
  linearAngle (1 / 32) (1 / 16) n

lemma occupiedVoidAngle_mem_Icc (n : ℝ) :
    occupiedVoidAngle n ∈ Set.Icc 0 (Real.pi / 2) :=
  linearAngle_mem_Icc (by norm_num) n

lemma cos_occupiedVoidAngle_mem_Icc (n : ℝ) :
    Real.cos (occupiedVoidAngle n) ∈ Set.Icc 0 1 :=
  cos_mem_Icc_of_mem_Icc (occupiedVoidAngle_mem_Icc n)

lemma sin_occupiedVoidAngle_mem_Icc (n : ℝ) :
    Real.sin (occupiedVoidAngle n) ∈ Set.Icc 0 1 :=
  sin_mem_Icc_of_mem_Icc (occupiedVoidAngle_mem_Icc n)

/-- Exact support of the `void` (cosine) branch of `occupiedVoidAngle`. -/
theorem cos_occupiedVoidAngle_ne_zero_iff (n : ℝ) :
    Real.cos (occupiedVoidAngle n) ≠ 0 ↔ n < 1 / 16 :=
  cos_linearAngle_ne_zero_iff (by norm_num) n

theorem cos_occupiedVoidAngle_support {n : ℝ}
    (h : Real.cos (occupiedVoidAngle n) ≠ 0) :
    n ≤ 1 / 16 :=
  ((cos_occupiedVoidAngle_ne_zero_iff n).mp h).le

/-- Exact support of the `occupied` (sine) branch of `occupiedVoidAngle`. -/
theorem sin_occupiedVoidAngle_ne_zero_iff (n : ℝ) :
    Real.sin (occupiedVoidAngle n) ≠ 0 ↔ 1 / 32 < n :=
  sin_linearAngle_ne_zero_iff (by norm_num) n

theorem sin_occupiedVoidAngle_support {n : ℝ}
    (h : Real.sin (occupiedVoidAngle n) ≠ 0) :
    1 / 32 ≤ n :=
  ((sin_occupiedVoidAngle_ne_zero_iff n).mp h).le

/-- Constant Lipschitz bound `16 * π` for `occupiedVoidAngle`. -/
theorem occupiedVoidAngle_lipschitz (x y : ℝ) :
    |occupiedVoidAngle x - occupiedVoidAngle y| ≤ (16 * Real.pi) * |x - y| := by
  have heq : Real.pi / (2 * ((1 : ℝ) / 16 - 1 / 32)) = 16 * Real.pi := by ring
  simpa only [occupiedVoidAngle, heq] using
    linearAngle_lipschitz (lo := (1 : ℝ) / 32) (hi := 1 / 16) (by norm_num) x y

theorem occupiedVoidAngle_lipschitzWith :
    LipschitzWith (Real.toNNReal (16 * Real.pi)) occupiedVoidAngle :=
  lipschitzWith_of_abs_sub_le occupiedVoidAngle_lipschitz

theorem occupiedVoidAngle_localSlope (n r : ℝ) :
    LocalSlope occupiedVoidAngle n r (16 * Real.pi) :=
  localSlope_of_lipschitz occupiedVoidAngle_lipschitz n r

theorem occupiedVoidAngle_localSlope_zero_outside {n r : ℝ}
    (hn : n + r ≤ 1 / 32 ∨ 1 / 16 ≤ n - r) :
    LocalSlope occupiedVoidAngle n r 0 :=
  linearAngle_localSlope_zero_outside (by norm_num) hn

theorem occupiedVoidAngle_localSlope_cases (n r : ℝ) :
    LocalSlope occupiedVoidAngle n r 0 ∨
      (1 / 32 - r < n ∧ n < 1 / 16 + r ∧
        LocalSlope occupiedVoidAngle n r (16 * Real.pi)) := by
  by_cases hout : n + r ≤ 1 / 32 ∨ 1 / 16 ≤ n - r
  · exact Or.inl (occupiedVoidAngle_localSlope_zero_outside hout)
  · refine Or.inr ⟨?_, ?_, occupiedVoidAngle_localSlope n r⟩
    · by_contra h; exact hout (Or.inl (by linarith))
    · by_contra h; exact hout (Or.inr (by linarith))

/-- The zero-price angle of Section 3.2 separating `low` mixed cubes (`u ≤ 1 - b'_1`)
from `high` mixed cubes (`2 + b'_1 ≤ u`), taking only the values `0` and `π / 2`. -/
def lowHighAngle (u : ℝ) : ℝ :=
  if u ≤ 3 / 2 then 0 else Real.pi / 2

lemma lowHighAngle_mem_Icc (u : ℝ) :
    lowHighAngle u ∈ Set.Icc 0 (Real.pi / 2) := by
  unfold lowHighAngle
  have hpi : 0 ≤ Real.pi / 2 := (half_pos Real.pi_pos).le
  split <;> [exact ⟨le_rfl, hpi⟩; exact ⟨hpi, le_rfl⟩]

lemma cos_lowHighAngle_mem_Icc (u : ℝ) :
    Real.cos (lowHighAngle u) ∈ Set.Icc 0 1 :=
  cos_mem_Icc_of_mem_Icc (lowHighAngle_mem_Icc u)

lemma sin_lowHighAngle_mem_Icc (u : ℝ) :
    Real.sin (lowHighAngle u) ∈ Set.Icc 0 1 :=
  sin_mem_Icc_of_mem_Icc (lowHighAngle_mem_Icc u)

theorem cos_lowHighAngle_ne_zero_iff (u : ℝ) :
    Real.cos (lowHighAngle u) ≠ 0 ↔ u ≤ 3 / 2 := by
  unfold lowHighAngle
  split
  · simp [‹u ≤ 3 / 2›]
  · simp [‹¬u ≤ 3 / 2›, Real.cos_pi_div_two]

theorem sin_lowHighAngle_ne_zero_iff (u : ℝ) :
    Real.sin (lowHighAngle u) ≠ 0 ↔ 3 / 2 < u := by
  unfold lowHighAngle
  split
  · rename_i h
    simp [not_lt.mpr h]
  · rename_i h
    simp [lt_of_not_ge h, Real.sin_pi_div_two]

/-- Any displacement of size `r < 1 / 2` from a non-full configuration
(`u ≤ 1 - 3b / 4` or `2 + 3b / 4 ≤ u`, with `0 ≤ b`) stays on one side of `3 / 2`,
so `lowHighAngle` has `LocalSlope` equal to `0` (zero read price). -/
theorem lowHighAngle_localSlope_zero {b u r : ℝ} (hb : 0 ≤ b)
    (hu : u ≤ 1 - 3 * b / 4 ∨ 2 + 3 * b / 4 ≤ u) (hr : r < 1 / 2) :
    LocalSlope lowHighAngle u r 0 := by
  refine localSlope_zero_of_const fun v hv => ?_
  obtain ⟨h1, h2⟩ := abs_le.mp hv
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hv
  unfold lowHighAngle
  rcases hu with hlo | hhi
  · rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]

/-! ## Combined scalar support bounds for all five read cube branches -/

/-- Support bound on the `low` mixed cube branch (`sin α_1 ≠ 0`, `sin α_mix ≠ 0`,
`cos α_lh ≠ 0`): `b / 8 ≤ r ∧ r ≤ 1 - 3 * b / 4`. -/
theorem low_branch_support {b r : ℝ} (hb : 0 < b)
    (hn : Real.sin (windowAngle b 0 r) ≠ 0)
    (hm : Real.sin (mixedFewAngle b r) ≠ 0)
    (hl : Real.cos (lowHighAngle r) ≠ 0) :
    b / 8 ≤ r ∧ r ≤ 1 - 3 * b / 4 := by
  have hlo := sin_mixedFewAngle_support hb hm
  have hle : r ≤ 3 / 2 := (cos_lowHighAngle_ne_zero_iff r).mp hl
  rcases sin_windowAngle_zero_support hb hn with h1 | h2
  · exact ⟨hlo, h1⟩
  · exfalso; linarith

/-- Support bound on the `high` mixed cube branch (`sin α_1 ≠ 0`, `sin α_mix ≠ 0`,
`sin α_lh ≠ 0`): `2 + 3 * b / 4 ≤ r`. -/
theorem high_branch_support {b r : ℝ} (hb : 0 < b)
    (hn : Real.sin (windowAngle b 0 r) ≠ 0)
    (hh : Real.sin (lowHighAngle r) ≠ 0) :
    2 + 3 * b / 4 ≤ r := by
  have hgt : 3 / 2 < r := (sin_lowHighAngle_ne_zero_iff r).mp hh
  rcases sin_windowAngle_zero_support hb hn with h1 | h2
  · exfalso; linarith
  · exact h2

/-- Support bound on the `occupied` cube branch (`cos α_mix ≠ 0`, `sin α_occ ≠ 0`):
`r ≤ b / 4 ∧ 1 / 32 ≤ n`. -/
theorem occupied_branch_support {b r n : ℝ} (hb : 0 < b)
    (hfew : Real.cos (mixedFewAngle b r) ≠ 0)
    (hocc : Real.sin (occupiedVoidAngle n) ≠ 0) :
    r ≤ b / 4 ∧ 1 / 32 ≤ n :=
  ⟨cos_mixedFewAngle_support hb hfew, sin_occupiedVoidAngle_support hocc⟩

/-- Support bound on the `void` cube branch (`cos α_mix ≠ 0`, `cos α_occ ≠ 0`):
`r ≤ b / 4 ∧ n ≤ 1 / 16`. -/
theorem void_branch_support {b r n : ℝ} (hb : 0 < b)
    (hfew : Real.cos (mixedFewAngle b r) ≠ 0)
    (hvoid : Real.cos (occupiedVoidAngle n) ≠ 0) :
    r ≤ b / 4 ∧ n ≤ 1 / 16 :=
  ⟨cos_mixedFewAngle_support hb hfew, cos_occupiedVoidAngle_support hvoid⟩

/-- Exact square partition of unity across the five read cube branches
(`full`, `void`, `occupied`, `low`, `high`) on arbitrary reals `b, r, n`. -/
theorem cube_branches_partition (b r n : ℝ) :
    Real.cos (windowAngle b 0 r) ^ 2 +
      (Real.sin (windowAngle b 0 r) * Real.cos (mixedFewAngle b r) *
        Real.cos (occupiedVoidAngle n)) ^ 2 +
      (Real.sin (windowAngle b 0 r) * Real.cos (mixedFewAngle b r) *
        Real.sin (occupiedVoidAngle n)) ^ 2 +
      (Real.sin (windowAngle b 0 r) * Real.sin (mixedFewAngle b r) *
        Real.cos (lowHighAngle r)) ^ 2 +
      (Real.sin (windowAngle b 0 r) * Real.sin (mixedFewAngle b r) *
        Real.sin (lowHighAngle r)) ^ 2 = 1 := by
  have h1 := Real.cos_sq_add_sin_sq (windowAngle b 0 r)
  have h2 := Real.cos_sq_add_sin_sq (mixedFewAngle b r)
  have h3 := Real.cos_sq_add_sin_sq (occupiedVoidAngle n)
  have h4 := Real.cos_sq_add_sin_sq (lowHighAngle r)
  calc
    _ = Real.cos (windowAngle b 0 r) ^ 2 +
        Real.sin (windowAngle b 0 r) ^ 2 *
          (Real.cos (mixedFewAngle b r) ^ 2 *
            (Real.cos (occupiedVoidAngle n) ^ 2 + Real.sin (occupiedVoidAngle n) ^ 2) +
          Real.sin (mixedFewAngle b r) ^ 2 *
            (Real.cos (lowHighAngle r) ^ 2 + Real.sin (lowHighAngle r) ^ 2)) := by ring
    _ = 1 := by rw [h3, h4, mul_one, mul_one, h2, mul_one, h1]

end WeakExchange
