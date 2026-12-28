-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.QuarticFirst
import Mathlib

/-! # Choose the endpoint strip and normalize both difference estimates -/

@[expose] public section
noncomputable section
namespace WeakExchange.Quartic
open CellSurface HubbardCoexistence HubbardSurface HubbardFerro
open scoped BigOperators

variable {q : ℕ}

lemma normalized_first (hq : 2 ≤ q) {g : ℕ → ℝ} (hg : ∀ k, g k ∈ Set.Icc (0:ℝ) 1)
    {j : ℕ} (hj : j = 0 ∨ j = 2) {x y : ℝ} (hx : 0 ≤ x)
    (h₁ : line q g 1 = total q * x^2) (hj' : line q g j = total q * y^2) :
    |y^2 - x^2| ≤ 728 / (q:ℝ) * (x ^ (4/3:ℝ) + 1 / (q:ℝ)^2) := by
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have ht := total_pos hq
  let t := x ^ (2/3:ℝ)
  have ht0 : 0 ≤ t := Real.rpow_nonneg hx _
  have ht3 : t^3 = x^2 := by
    unfold t
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  have ht2 : t^2 = x ^ (4/3:ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  let n := ⌊(q:ℝ)*t⌋₊ + 1
  have hn : 1 ≤ n := Nat.succ_pos _
  have hn0 : 0 < (n:ℝ) := by positivity
  have hnlo : (q:ℝ)*t ≤ n := by
    unfold n
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hnhi : (n:ℝ) ≤ (q:ℝ)*t+1 := by
    unfold n
    push_cast
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  have hn2 : (n:ℝ)^2 ≤ 2 * ((q:ℝ)^2*t^2 + 1) := by
    nlinarith [pow_le_pow_left₀ hn0.le hnhi 2, sq_nonneg ((q:ℝ)*t-1)]
  have hline := line_first (q := q) hg hn hj
  rw [hj',h₁,← mul_sub,abs_mul,abs_of_pos ht] at hline
  have hm : 8 / (n:ℝ) * x^2 ≤ 8 / (q:ℝ) * t^2 := by
    rw [← ht3]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hnlo (sq_nonneg t)]
  have herr : 6 * (n:ℝ)^2 * (q:ℝ)^2 ≤ total q * (720 / (q:ℝ) * (t^2 + 1 / (q:ℝ)^2)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show (q:ℝ)^5 / 60 ≤ total q by linarith [total_lower hq]) (by positivity))
    calc
      _ ≤ 6 * (2 * ((q:ℝ)^2*t^2 + 1)) * (q:ℝ)^2 := by gcongr
      _ = _ := by field_simp; ring
  rw [← ht2]
  apply le_of_mul_le_mul_left _ ht
  refine hline.trans ?_
  have hl := mul_le_mul_of_nonneg_left hm ht.le
  have hxtra : 0 ≤ total q * (8 / (q:ℝ) * (1 / (q:ℝ)^2)) := by positivity
  linear_combination hl + herr + hxtra

lemma normalized_second (hq : 2 ≤ q) {g : ℕ → ℝ} (hg : ∀ k, g k ∈ Set.Icc (0:ℝ) 1)
    {x y z : ℝ} (h₀ : line q g 0 = total q * y^2) (h₁ : line q g 1 = total q * x^2)
    (h₂ : line q g 2 = total q * z^2) :
    |y^2 + z^2 - 2*x^2| ≤ 600 / (q:ℝ)^2 := by
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have ht := total_pos hq
  have hh := line_second (q := q) hq hg
  rw [h₀,h₁,h₂,← mul_add,mul_left_comm 2,← mul_sub,abs_mul,abs_of_pos ht] at hh
  apply le_of_mul_le_mul_left _ ht
  refine hh.trans ?_
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith [total_lower hq]

end WeakExchange.Quartic
