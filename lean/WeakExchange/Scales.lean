-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Contour
import Mathlib

/-!
# A geometric choice of scales for the contour bounds

We index the first level by zero. Take the successive side ratio to be
four and the angle parameter to be twice the reciprocal of the gap.
This makes the entire read chargeable to the window. There is no need
to optimize the error on the central plateau. For d ≥ 2, the per-volume
price is bounded by A / (s² ℓ⁴ γ²), using only the local slope bound.
The price times the next length divided by the next gap then decreases
by a factor of eight at each step.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Scale

open Filter Topology

def length (s : ℝ) (j : ℕ) := s * 4 ^ j
def gap (g : ℝ) (j : ℕ) := g * (1 / 2 : ℝ) ^ j
def rate (A s g : ℝ) (j : ℕ) := A / (s ^ 6 * g ^ 2) * (1 / 64 : ℝ) ^ j
def steepness (g : ℝ) (j : ℕ) := 2 / gap g j

variable {s g A : ℝ}

lemma length_pos (hs : 0 < s) (j : ℕ) : 0 < length s j := by unfold length; positivity
lemma gap_pos (hg : 0 < g) (j : ℕ) : 0 < gap g j := by unfold gap; positivity
lemma rate_pos (ha : 0 < A) (hs : 0 < s) (hg : 0 < g) (j : ℕ) :
    0 < rate A s g j := by unfold rate; positivity

lemma length_step (s : ℝ) (j : ℕ) : length s (j+1) = 4 * length s j := by
  unfold length; rw [pow_succ]; ring

lemma gap_step (g : ℝ) (j : ℕ) : gap g (j+1) = gap g j / 2 := by
  unfold gap; rw [pow_succ]; ring

lemma length_top (hs : 0 < s) : Tendsto (length s) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).const_mul_atTop hs

lemma length_ge (hs : 1 ≤ s) (j : ℕ) : s ≤ length s j := by
  exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))

lemma rate_eq (A s g : ℝ) (j : ℕ) :
    A / (s ^ 2 * length s j ^ 4 * gap g j ^ 2) = rate A s g j := by
  induction j with
  | zero => simp [length, gap, rate]; ring
  | succ j ih =>
    rw [length_step, gap_step]
    have hr : rate A s g (j+1) = rate A s g j / 64 := by
      unfold rate; rw [pow_succ]; ring
    rw [hr, ← ih]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

lemma window_rate {d : ℕ} (hd : 2 ≤ d) (ha : 0 ≤ A) (hs : 1 ≤ s) (hg : 0 < g) (j : ℕ) :
    A / (s ^ 2 * length s j ^ (2 * d) * gap g j ^ 2) ≤ rate A s g j := by
  rw [← rate_eq]
  have hl := hs.trans (length_ge hs j)
  have hp := gap_pos hg j
  have hs' : 0 < s := by linarith
  gcongr
  omega

lemma rate_scaled (A s g : ℝ) (j : ℕ) :
    rate A s g j * length s j / gap g j =
      (A / (s ^ 6 * g ^ 2) * s / g) * (1 / 8 : ℝ) ^ j := by
  unfold rate length gap
  conv_rhs => rw [show (1 / 8 : ℝ) = (1 / 64) * 4 / (1 / 2) by norm_num, div_pow, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma rate_scaled_zero (A s g : ℝ) :
    Tendsto (fun j => rate A s g j * length s j / gap g j) atTop (𝓝 0) := by
  simp_rw [rate_scaled]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1 / 8) (by norm_num)).const_mul (A / (s ^ 6 * g ^ 2) * s / g)

lemma rate_gap_zero (A s g : ℝ) :
    Tendsto (fun j => rate A s g j / gap g j) atTop (𝓝 0) := by
  have h : ∀ j, rate A s g j / gap g j =
      A / (s ^ 6 * g ^ 2) / g * (1 / 32 : ℝ) ^ j := by
    intro j
    unfold rate gap
    conv_rhs => rw [show (1 / 32 : ℝ) = (1 / 64) / (1 / 2) by norm_num, div_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  simp_rw [h]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1 / 32) (by norm_num)).const_mul (A / (s ^ 6 * g ^ 2) / g)

/-- A bound uniform in the number of levels for the costs charged to
non-deep parents by the volume estimate of Lemma 3.3(b). -/
lemma parent_budget (ha : 0 ≤ A) (hs : 0 < s) (hg : 0 < g) (k : ℕ) :
    ∑ j ∈ Finset.range k, rate A s g j * length s (j+1) / gap g (j+1) ≤
      16 * A / (s ^ 5 * g ^ 3) := by
  have hterm (j : ℕ) : rate A s g j * length s (j+1) / gap g (j+1) =
      8 * (A / (s ^ 6 * g ^ 2) * s / g) * (1 / 8 : ℝ) ^ j := by
    rw [length_step, gap_step, mul_assoc (8:ℝ), ← rate_scaled]
    ring
  have hsum : ∑ j ∈ Finset.range k, (1 / 8 : ℝ) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 8 : ℝ) ≠ 1)]
    rw [div_le_iff_of_neg (by norm_num)]
    linarith [show (0 : ℝ) ≤ (1 / 8 : ℝ) ^ k by positivity]
  simp_rw [hterm, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  exact le_of_eq (by field_simp; ring)

end WeakExchange.Scale
