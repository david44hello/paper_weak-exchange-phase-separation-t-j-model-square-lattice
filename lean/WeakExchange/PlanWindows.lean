-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Price
public import WeakExchange.Scales
import Mathlib

/-!
# Section 3.2. Smooth piecewise-linear windows for block and cube labels

Levels are indexed from `j = 0` at the base cubes, matching `WeakExchange.Scales`
and `WeakExchange.Grid`. At level `j`, the full plateau is
`[1 - innerMargin b j, 2 + innerMargin b j]` and the outer boundary is
`[1 - outerMargin b j, 2 + outerMargin b j]`, with slope bounded globally by
`Scale.steepness (b / 8) j`. Base cubes with label `n` are further split by
one-sided ramps into `few` or `mixed`, then `void` or `occupied` and `low` or `high`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

/-- Outer window margin `b_j` at 0-indexed level `j`. At `j = 0` this equals `b`. -/
def outerMargin (b : ℝ) (j : ℕ) : ℝ := (2 - (1 / 2 : ℝ) ^ j) * b

/-- Previous level's margin (`b / 2` at `j = 0`, `outerMargin b (j - 1)` for `j ≥ 1`). -/
def prevMargin (b : ℝ) (j : ℕ) : ℝ :=
  match j with
  | 0 => b / 2
  | m + 1 => outerMargin b m

/-- Midpoint margin `b'_j` between `prevMargin b j` and `outerMargin b j`. -/
def innerMargin (b : ℝ) (j : ℕ) : ℝ :=
  (prevMargin b j + outerMargin b j) / 2

/-- Volume-fraction gap `γ_j = (b / 8) * 2^(-j)` at 0-indexed level `j`. -/
def levelGap (b : ℝ) (j : ℕ) : ℝ := Scale.gap (b / 8) j

@[simp] lemma outerMargin_zero (b : ℝ) : outerMargin b 0 = b := by
  unfold outerMargin; norm_num

@[simp] lemma prevMargin_zero (b : ℝ) : prevMargin b 0 = b / 2 := rfl

@[simp] lemma prevMargin_succ (b : ℝ) (j : ℕ) :
    prevMargin b (j + 1) = outerMargin b j := rfl

lemma innerMargin_zero (b : ℝ) : innerMargin b 0 = 3 * b / 4 := by
  unfold innerMargin; rw [prevMargin_zero, outerMargin_zero]; ring

lemma levelGap_zero (b : ℝ) : levelGap b 0 = b / 8 := by
  unfold levelGap Scale.gap; norm_num

lemma levelGap_pos {b : ℝ} (hb : 0 < b) (j : ℕ) : 0 < levelGap b j :=
  Scale.gap_pos (by linarith) j

lemma levelGap_le_zero {b : ℝ} (hb : 0 ≤ b) (j : ℕ) : levelGap b j ≤ b / 8 := by
  unfold levelGap Scale.gap
  exact mul_le_of_le_one_right (by linarith)
    (pow_le_one₀ (by norm_num) (by norm_num))

lemma levelGap_le_one {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 8) (j : ℕ) :
    levelGap b j ≤ 1 :=
  (levelGap_le_zero hb j).trans (by linarith)

lemma outerMargin_mono {b : ℝ} (hb : 0 ≤ b) {i j : ℕ} (hij : i ≤ j) :
    outerMargin b i ≤ outerMargin b j := by
  unfold outerMargin
  refine mul_le_mul_of_nonneg_right ?_ hb
  have hpow : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ i :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  linarith

lemma outerMargin_nonneg {b : ℝ} (hb : 0 ≤ b) (j : ℕ) : 0 ≤ outerMargin b j := by
  calc (0 : ℝ) ≤ b := hb
    _ = outerMargin b 0 := (outerMargin_zero b).symm
    _ ≤ outerMargin b j := outerMargin_mono hb (Nat.zero_le j)

lemma prevMargin_nonneg {b : ℝ} (hb : 0 ≤ b) (j : ℕ) : 0 ≤ prevMargin b j := by
  cases j with
  | zero => simp; linarith
  | succ m => exact outerMargin_nonneg hb m

lemma innerMargin_pos {b : ℝ} (hb : 0 < b) (j : ℕ) : 0 < innerMargin b j := by
  unfold innerMargin
  have h1 : 0 ≤ prevMargin b j := prevMargin_nonneg hb.le j
  have h2 : b ≤ outerMargin b j := by
    simpa [outerMargin_zero] using outerMargin_mono hb.le (Nat.zero_le j)
  linarith

lemma outerMargin_lt_two_mul {b : ℝ} (hb : 0 < b) (j : ℕ) :
    outerMargin b j < 2 * b := by
  unfold outerMargin
  have hp : 0 < (1 / 2 : ℝ) ^ j := by positivity
  nlinarith

lemma outerMargin_le_two_mul {b : ℝ} (hb : 0 ≤ b) (j : ℕ) :
    outerMargin b j ≤ 2 * b := by
  unfold outerMargin
  have hp : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
  nlinarith

lemma prevMargin_le_two_mul {b : ℝ} (hb : 0 ≤ b) (j : ℕ) :
    prevMargin b j ≤ 2 * b := by
  cases j with
  | zero => simp; linarith
  | succ m => exact outerMargin_le_two_mul hb m

lemma prevMargin_add_gap_le {b : ℝ} (hb : 0 ≤ b) (j : ℕ) :
    prevMargin b j + levelGap b j ≤ innerMargin b j := by
  cases j with
  | zero =>
    rw [prevMargin_zero, levelGap_zero, innerMargin_zero]
    linarith
  | succ m =>
    unfold innerMargin prevMargin outerMargin levelGap Scale.gap
    rw [pow_succ]
    nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m * b by positivity]

lemma innerMargin_add_two_gap_le {b : ℝ} (hb : 0 ≤ b) (j : ℕ) :
    innerMargin b j + 2 * levelGap b j ≤ outerMargin b j := by
  cases j with
  | zero =>
    rw [innerMargin_zero, levelGap_zero, outerMargin_zero]
    linarith
  | succ m =>
    unfold innerMargin prevMargin outerMargin levelGap Scale.gap
    rw [pow_succ]
    nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m * b by positivity]

lemma innerMargin_lt_outerMargin {b : ℝ} (hb : 0 < b) (j : ℕ) :
    innerMargin b j < outerMargin b j := by
  have h1 := innerMargin_add_two_gap_le hb.le j
  have h2 := levelGap_pos hb j
  linarith

/-! ### Piecewise-linear one-sided and two-sided angle ramps -/

/-- One-sided ramp equal to `0` on `(-∞, lo]`, `π / 2` on `[hi, ∞)`, and linear between. -/
def upRamp (lo hi u : ℝ) : ℝ :=
  (Real.pi / 2) * min 1 (max 0 ((u - lo) / (hi - lo)))

lemma upRamp_mem_Icc (lo hi u : ℝ) :
    upRamp lo hi u ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
  unfold upRamp
  have h0 : 0 ≤ min (1 : ℝ) (max 0 ((u - lo) / (hi - lo))) :=
    le_min zero_le_one (le_max_left _ _)
  have h1 : min (1 : ℝ) (max 0 ((u - lo) / (hi - lo))) ≤ 1 := min_le_left _ _
  exact ⟨mul_nonneg (by positivity) h0,
    (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (by rw [mul_one])⟩

lemma upRamp_eq_zero {lo hi u : ℝ} (h : lo < hi) (hu : u ≤ lo) :
    upRamp lo hi u = 0 := by
  unfold upRamp
  have hneg : (u - lo) / (hi - lo) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [max_eq_left hneg, min_eq_right zero_le_one, mul_zero]

lemma upRamp_eq_pi_div_two {lo hi u : ℝ} (h : lo < hi) (hu : hi ≤ u) :
    upRamp lo hi u = Real.pi / 2 := by
  unfold upRamp
  have h1 : 1 ≤ (u - lo) / (hi - lo) :=
    (one_le_div (by linarith)).mpr (by linarith)
  rw [max_eq_right (zero_le_one.trans h1), min_eq_left h1, mul_one]

lemma lt_of_cos_upRamp_ne_zero {lo hi u : ℝ} (h : lo < hi)
    (hc : Real.cos (upRamp lo hi u) ≠ 0) : u < hi := by
  by_contra hge
  push Not at hge
  rw [upRamp_eq_pi_div_two h hge, Real.cos_pi_div_two] at hc
  exact hc rfl

lemma lt_of_sin_upRamp_ne_zero {lo hi u : ℝ} (h : lo < hi)
    (hs : Real.sin (upRamp lo hi u) ≠ 0) : lo < u := by
  by_contra hle
  push Not at hle
  rw [upRamp_eq_zero h hle, Real.sin_zero] at hs
  exact hs rfl

lemma upRamp_abs_sub_le {lo hi u v : ℝ} (h : lo < hi) :
    |upRamp lo hi v - upRamp lo hi u| ≤
      (Real.pi / (2 * (hi - lo))) * |v - u| := by
  have hw : 0 < hi - lo := sub_pos.mpr h
  unfold upRamp
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
  have h1 : |min (1 : ℝ) (max 0 ((v - lo) / (hi - lo))) -
      min 1 (max 0 ((u - lo) / (hi - lo)))| ≤
      |max (0 : ℝ) ((v - lo) / (hi - lo)) - max 0 ((u - lo) / (hi - lo))| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    exact max_le (abs_nonneg _) le_rfl
  have h2 : |max (0 : ℝ) ((v - lo) / (hi - lo)) - max 0 ((u - lo) / (hi - lo))| ≤
      |(v - lo) / (hi - lo) - (u - lo) / (hi - lo)| := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    exact max_le (abs_nonneg _) le_rfl
  have h3 : |(v - lo) / (hi - lo) - (u - lo) / (hi - lo)| = |v - u| / (hi - lo) := by
    rw [← sub_div, show (v - lo) - (u - lo) = v - u by ring, abs_div, abs_of_pos hw]
  calc (Real.pi / 2) * |min (1 : ℝ) (max 0 ((v - lo) / (hi - lo))) -
          min 1 (max 0 ((u - lo) / (hi - lo)))|
      ≤ (Real.pi / 2) * (|v - u| / (hi - lo)) :=
        mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3.le)) (by positivity)
    _ = (Real.pi / (2 * (hi - lo))) * |v - u| := by field_simp

lemma upRamp_localSlope {lo hi A : ℝ} (h : lo < hi)
    (hA : Real.pi / (2 * (hi - lo)) ≤ A) (u r : ℝ) :
    LocalSlope (upRamp lo hi) u r A := by
  intro v _
  exact (upRamp_abs_sub_le h).trans (mul_le_mul_of_nonneg_right hA (abs_nonneg _))

lemma upRamp_localSlope_zero_low {lo hi u r : ℝ} (h : lo < hi) (hur : u + r ≤ lo) :
    LocalSlope (upRamp lo hi) u r 0 := by
  intro v hv
  have hr : 0 ≤ r := (abs_nonneg _).trans hv
  have hvu := (abs_le.mp hv).2
  rw [upRamp_eq_zero h (by linarith), upRamp_eq_zero h (by linarith),
    sub_self, abs_zero, zero_mul]

lemma upRamp_localSlope_zero_high {lo hi u r : ℝ} (h : lo < hi) (hur : hi ≤ u - r) :
    LocalSlope (upRamp lo hi) u r 0 := by
  intro v hv
  have hr : 0 ≤ r := (abs_nonneg _).trans hv
  have hvu := (abs_le.mp hv).1
  rw [upRamp_eq_pi_div_two h (by linarith), upRamp_eq_pi_div_two h (by linarith),
    sub_self, abs_zero, zero_mul]

/-- Two-sided angle `α_j` for reading label `f` (`cos`) versus `n` (`sin`) at level `j`. -/
def blockAngle (b : ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  max (upRamp (innerMargin b j - 1) (outerMargin b j - 1) (-u))
      (upRamp (2 + innerMargin b j) (2 + outerMargin b j) u)

/-- Angle for splitting a level-0 `n` cube into `few` (`cos`) versus `mixed` (`sin`). -/
def mixAngle (b : ℝ) : ℝ → ℝ := upRamp (b / 8) (b / 4)

/-- Angle for splitting a `few` cube into `void` (`cos`) versus `occupied` (`sin`). -/
def occAngle : ℝ → ℝ := upRamp (1 / 32) (1 / 16)

/-- Angle for splitting a `mixed` cube into `low` (`cos`) versus `high` (`sin`). -/
def highAngle : ℝ → ℝ := upRamp (5 / 4) (7 / 4)

lemma blockAngle_mem_Icc (b : ℝ) (j : ℕ) (u : ℝ) :
    blockAngle b j u ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
  unfold blockAngle
  have h1 := upRamp_mem_Icc (innerMargin b j - 1) (outerMargin b j - 1) (-u)
  have h2 := upRamp_mem_Icc (2 + innerMargin b j) (2 + outerMargin b j) u
  exact ⟨h1.1.trans (le_max_left _ _), max_le h1.2 h2.2⟩

lemma blockAngle_cos_support {b u : ℝ} (hb : 0 < b) (j : ℕ)
    (hc : Real.cos (blockAngle b j u) ≠ 0) :
    1 - outerMargin b j ≤ u ∧ u ≤ 2 + outerMargin b j := by
  have hlt := innerMargin_lt_outerMargin hb j
  have hne : blockAngle b j u ≠ Real.pi / 2 := fun he => hc (by rw [he, Real.cos_pi_div_two])
  have hmax_lt : blockAngle b j u < Real.pi / 2 :=
    lt_of_le_of_ne (blockAngle_mem_Icc b j u).2 hne
  unfold blockAngle at hmax_lt
  obtain ⟨h1, h2⟩ := max_lt_iff.mp hmax_lt
  have hlo : -u < outerMargin b j - 1 := by
    by_contra hge
    push Not at hge
    rw [upRamp_eq_pi_div_two (by linarith) hge] at h1
    exact lt_irrefl _ h1
  have hhi : u < 2 + outerMargin b j := by
    by_contra hge
    push Not at hge
    rw [upRamp_eq_pi_div_two (by linarith) hge] at h2
    exact lt_irrefl _ h2
  exact ⟨by linarith, by linarith⟩

lemma blockAngle_sin_support {b u : ℝ} (hb : 0 < b) (j : ℕ)
    (hs : Real.sin (blockAngle b j u) ≠ 0) :
    u ≤ 1 - innerMargin b j ∨ 2 + innerMargin b j ≤ u := by
  have hlt := innerMargin_lt_outerMargin hb j
  have hpos : 0 < blockAngle b j u :=
    lt_of_le_of_ne (blockAngle_mem_Icc b j u).1 fun he => hs (by rw [← he, Real.sin_zero])
  unfold blockAngle at hpos
  rcases lt_max_iff.mp hpos with h1 | h2
  · left
    have : innerMargin b j - 1 < -u := by
      by_contra hle
      push Not at hle
      rw [upRamp_eq_zero (by linarith) hle] at h1
      exact lt_irrefl _ h1
    linarith
  · right
    have : 2 + innerMargin b j < u := by
      by_contra hle
      push Not at hle
      rw [upRamp_eq_zero (by linarith) hle] at h2
      exact lt_irrefl _ h2
    linarith

lemma blockAngle_localSlope {b : ℝ} (hb : 0 < b) (j : ℕ) (u r : ℝ) :
    LocalSlope (blockAngle b j) u r (Scale.steepness (b / 8) j) := by
  have hgap : 0 < levelGap b j := levelGap_pos hb j
  have hw : 2 * levelGap b j ≤ outerMargin b j - innerMargin b j := by
    linarith [innerMargin_add_two_gap_le hb.le j]
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hslope : Real.pi / (2 * (outerMargin b j - innerMargin b j)) ≤
      Scale.steepness (b / 8) j := by
    unfold Scale.steepness
    change _ ≤ 2 / levelGap b j
    calc Real.pi / (2 * (outerMargin b j - innerMargin b j))
        ≤ 4 / (4 * levelGap b j) := by
          apply div_le_div₀ (by norm_num) hpi (by positivity) (by linarith)
      _ = 1 / levelGap b j := by field_simp
      _ ≤ 2 / levelGap b j := by gcongr; norm_num
  intro v _
  unfold blockAngle
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · have h1 := upRamp_abs_sub_le (lo := innerMargin b j - 1) (hi := outerMargin b j - 1)
      (u := -u) (v := -v) (by linarith)
    rw [show (outerMargin b j - 1) - (innerMargin b j - 1) =
        outerMargin b j - innerMargin b j by ring,
      show (-v) - (-u) = -(v - u) by ring, abs_neg] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hslope (abs_nonneg _))
  · have h2 := upRamp_abs_sub_le (lo := 2 + innerMargin b j) (hi := 2 + outerMargin b j)
      (u := u) (v := v) (by linarith)
    rw [show (2 + outerMargin b j) - (2 + innerMargin b j) =
        outerMargin b j - innerMargin b j by ring] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right hslope (abs_nonneg _))

lemma blockAngle_eq_pi_div_two_low {b u : ℝ} (hb : 0 < b) (j : ℕ)
    (hu : u ≤ 1 - outerMargin b j) :
    blockAngle b j u = Real.pi / 2 := by
  have hlt := innerMargin_lt_outerMargin hb j
  unfold blockAngle
  rw [upRamp_eq_pi_div_two (by linarith) (by linarith : outerMargin b j - 1 ≤ -u)]
  exact max_eq_left (upRamp_mem_Icc _ _ _).2

lemma blockAngle_eq_pi_div_two_high {b u : ℝ} (hb : 0 < b) (j : ℕ)
    (hu : 2 + outerMargin b j ≤ u) :
    blockAngle b j u = Real.pi / 2 := by
  have hlt := innerMargin_lt_outerMargin hb j
  unfold blockAngle
  rw [upRamp_eq_pi_div_two (by linarith) hu]
  exact max_eq_right (upRamp_mem_Icc _ _ _).2

lemma blockAngle_localSlope_zero_low {b u r : ℝ} (hb : 0 < b) (j : ℕ)
    (hur : u + r ≤ 1 - outerMargin b j) :
    LocalSlope (blockAngle b j) u r 0 := by
  intro v hv
  have hr : 0 ≤ r := (abs_nonneg _).trans hv
  have hvu := (abs_le.mp hv).2
  rw [blockAngle_eq_pi_div_two_low hb j (by linarith),
    blockAngle_eq_pi_div_two_low hb j (by linarith), sub_self, abs_zero, zero_mul]

lemma blockAngle_localSlope_zero_high {b u r : ℝ} (hb : 0 < b) (j : ℕ)
    (hur : 2 + outerMargin b j ≤ u - r) :
    LocalSlope (blockAngle b j) u r 0 := by
  intro v hv
  have hr : 0 ≤ r := (abs_nonneg _).trans hv
  have hvu := (abs_le.mp hv).1
  rw [blockAngle_eq_pi_div_two_high hb j (by linarith),
    blockAngle_eq_pi_div_two_high hb j (by linarith), sub_self, abs_zero, zero_mul]

lemma mixAngle_cos_support {b u : ℝ} (hb : 0 < b)
    (hc : Real.cos (mixAngle b u) ≠ 0) : u ≤ b / 4 :=
  (lt_of_cos_upRamp_ne_zero (by linarith) hc).le

lemma mixAngle_sin_support {b u : ℝ} (hb : 0 < b)
    (hs : Real.sin (mixAngle b u) ≠ 0) : b / 8 ≤ u :=
  (lt_of_sin_upRamp_ne_zero (by linarith) hs).le

lemma mixAngle_localSlope {b : ℝ} (hb : 0 < b) (u r : ℝ) :
    LocalSlope (mixAngle b) u r (16 / b) := by
  apply upRamp_localSlope (by linarith)
  rw [show 2 * (b / 4 - b / 8) = b / 4 by ring, div_div_eq_mul_div, mul_comm]
  gcongr
  linarith [Real.pi_le_four]

lemma occAngle_cos_support {n : ℝ} (hc : Real.cos (occAngle n) ≠ 0) :
    n ≤ 1 / 16 :=
  (lt_of_cos_upRamp_ne_zero (by norm_num) hc).le

lemma occAngle_sin_support {n : ℝ} (hs : Real.sin (occAngle n) ≠ 0) :
    1 / 32 ≤ n :=
  (lt_of_sin_upRamp_ne_zero (by norm_num) hs).le

lemma occAngle_localSlope (n r : ℝ) : LocalSlope occAngle n r 64 := by
  apply upRamp_localSlope (by norm_num)
  rw [show (2 : ℝ) * (1 / 16 - 1 / 32) = 1 / 16 by norm_num]
  linarith [Real.pi_le_four]

lemma occAngle_eq_zero {n : ℝ} (hn : n ≤ 1 / 32) : occAngle n = 0 :=
  upRamp_eq_zero (by norm_num) hn

lemma highAngle_cos_support {u : ℝ} (hc : Real.cos (highAngle u) ≠ 0) :
    u ≤ 7 / 4 :=
  (lt_of_cos_upRamp_ne_zero (by norm_num) hc).le

lemma highAngle_sin_support {u : ℝ} (hs : Real.sin (highAngle u) ≠ 0) :
    5 / 4 ≤ u :=
  (lt_of_sin_upRamp_ne_zero (by norm_num) hs).le

lemma highAngle_localSlope (u r : ℝ) : LocalSlope highAngle u r 4 := by
  apply upRamp_localSlope (by norm_num)
  linarith [Real.pi_le_four]

lemma highAngle_eq_zero {u : ℝ} (hu : u ≤ 5 / 4) : highAngle u = 0 :=
  upRamp_eq_zero (by norm_num) hu

lemma highAngle_eq_pi_div_two {u : ℝ} (hu : 7 / 4 ≤ u) : highAngle u = Real.pi / 2 :=
  upRamp_eq_pi_div_two (by norm_num) hu

end WeakExchange
