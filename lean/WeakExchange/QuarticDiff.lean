-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CellSurfaceCoord
import Mathlib

/-! # Differences of the exact quartic average on a coordinate line -/

@[expose] public section
noncomputable section
namespace WeakExchange.Quartic
open CellSurface HubbardCoexistence HubbardSurface HubbardFerro
open scoped BigOperators

variable {q : ℕ}

def total (q : ℕ) : ℝ := ∑ k : Fin q, quarticTerm q k.val

lemma total_lower (hq : 2 ≤ q) :
    (q : ℝ) ^ 5 ≤ 60 * total q := by
  have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h 4
  unfold total
  nlinarith only [thirty_mul_sum_quarticTerm q, mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg q),
    Nat.cast_nonneg (α := ℝ) q]

lemma total_pos (hq : 2 ≤ q) : 0 < total q := by
  have hp : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  linarith [total_lower hq,pow_pos hp 5]

def diff (q k : ℕ) := quarticTerm q (k + 1) - quarticTerm q k

lemma shift_index (q : ℕ) (g : ℕ → ℝ) :
    (∑ k ∈ Finset.range q, quarticTerm q k * g k) =
      ∑ k ∈ Finset.range q, quarticTerm q (k+1) * g (k+1) := by
  have e := Finset.sum_range_succ' (fun k => quarticTerm q k * g k) q
  rw [Finset.sum_range_succ] at e
  simpa [quarticTerm] using e

def line (q : ℕ) (g : ℕ → ℝ) (j : ℕ) :=
  ∑ k ∈ Finset.range q, quarticTerm q k * g (k+j)

lemma forward (q : ℕ) (g : ℕ → ℝ) :
    line q g 0 - line q g 1 = ∑ k ∈ Finset.range q, diff q k * g (k+1) := by
  simp only [line,Nat.add_zero]
  rw [shift_index q g,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => (sub_mul _ _ _).symm

lemma backward (q : ℕ) (g : ℕ → ℝ) :
    line q g 1 - line q g 2 = ∑ k ∈ Finset.range q, diff q k * g (k+2) := by
  unfold line
  rw [shift_index q (fun k => g (k+1)),← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => (sub_mul _ _ _).symm

lemma second_term (hq : 2 ≤ q) {k : ℕ} (hk : k < q) :
    |diff q (k+1) - diff q k| ≤ 4 * (q : ℝ) ^ 2 := by
  have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have ht : (k : ℝ) + 1 ≤ q := by exact_mod_cast hk
  have he : diff q (k+1) - diff q k =
      3 * (2*((k:ℝ)+1)-q)^2 - (q : ℝ)^2 + 2 := by
    unfold diff quarticTerm
    push_cast
    ring
  rw [he,abs_le]
  constructor
  · nlinarith [sq_nonneg (2*((k:ℝ)+1)-q)]
  · nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity) (sub_nonneg.mpr ht)]

lemma line_second (hq : 2 ≤ q) {g : ℕ → ℝ} (hg : ∀ k, g k ∈ Set.Icc (0:ℝ) 1) :
    |line q g 0 + line q g 2 - 2 * line q g 1| ≤ 10 * (q:ℝ)^3 := by
  let t (k : ℕ) := diff q k * g (k+1)
  have he : line q g 0 + line q g 2 - 2 * line q g 1 =
      (∑ k ∈ Finset.range q, (diff q (k+1) - diff q k) * g (k+2)) + (t 0 - t q) := by
    have hs := Finset.sum_range_succ' t q
    rw [Finset.sum_range_succ] at hs
    simp only [sub_mul, Finset.sum_sub_distrib]
    unfold t at *
    linarith only [hs,forward q g,backward q g]
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hmul (a : ℝ) (k) : |a * g k| ≤ |a| := by
    rw [abs_mul,abs_of_nonneg (hg k).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg k).2
  have h0 : |t 0| ≤ (q:ℝ)^2 := by
    refine (hmul _ _).trans ?_
    simp [diff,quarticTerm]
    nlinarith
  have hlast : |t q| ≤ 4 * (q:ℝ)^2 := by
    refine (hmul _ _).trans ?_
    simp [diff,quarticTerm]
    nlinarith
  rw [he]
  refine (abs_add_le ..).trans (le_trans (add_le_add
    ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun k hk =>
      (hmul _ _).trans (second_term hq (Finset.mem_range.mp hk)))))
    ((abs_sub _ _).trans (add_le_add h0 hlast))) ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right hq' (sq_nonneg (q:ℝ))]

end WeakExchange.Quartic
