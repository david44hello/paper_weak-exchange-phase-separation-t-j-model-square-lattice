-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.QuarticDiff
import Mathlib

/-! # First differences of the quartic average, uniform at both endpoints -/

@[expose] public section
noncomputable section
namespace WeakExchange.Quartic
open CellSurface HubbardCoexistence HubbardSurface HubbardFerro
open scoped BigOperators

variable {q : ℕ}

def edge (q n k : ℕ) := k < n ∨ q ≤ k+n
instance (q n k : ℕ) : Decidable (edge q n k) := by unfold edge; infer_instance

lemma edge_count (q n : ℕ) :
    ((Finset.range q).filter (edge q n)).card ≤ 2*n := by
  have hs : (Finset.range q).filter (edge q n) ⊆ Finset.range n ∪ Finset.Ico (q-n) q := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range,edge] at hk
    simp only [Finset.mem_union,Finset.mem_range,Finset.mem_Ico]
    omega
  refine (Finset.card_le_card hs).trans ((Finset.card_union_le ..).trans ?_)
  rw [Finset.card_range,Nat.card_Ico]
  omega

def height (q k : ℕ) : ℝ := (k : ℝ) * ((q:ℝ) - k)

lemma diff_le_height {k j : ℕ} (hk : k < q) (hj : j = k ∨ j = k+1) :
    |diff q k| ≤ (q : ℝ) * (2 * height q j + q) := by
  have he : diff q k = (height q (k+1) - height q k) *
       (height q (k+1) + height q k) := by unfold diff quarticTerm height; ring
  have hk' : (k:ℝ)+1 ≤ q := by exact_mod_cast hk
  have hh : |height q (k+1) - height q k| ≤ (q:ℝ) := by
    unfold height
    push_cast
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  have h₀ : 0 ≤ height q k := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h₁ : 0 ≤ height q (k+1) :=
    mul_nonneg (Nat.cast_nonneg _) (by push_cast; linarith)
  rw [he,abs_mul,abs_of_nonneg (add_nonneg h₁ h₀)]
  apply mul_le_mul hh _ (by positivity) (Nat.cast_nonneg _)
  rw [abs_le] at hh
  rcases hj with rfl | rfl <;> linarith

lemma diff_weighted {k j n : ℕ} (hk : k < q) (hj : j = k ∨ j = k+1)
    (hn : 1 ≤ n) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |diff q k * p| ≤ 8 / (n:ℝ) * (quarticTerm q j * p) +
      if edge q n k then 3 * (n:ℝ) * (q:ℝ)^2 else 0 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hjq : (j:ℝ) ≤ q := by exact_mod_cast (by omega : j ≤ q)
  have hw : quarticTerm q j = height q j ^ 2 := by unfold height quarticTerm; ring
  have hh0 : 0 ≤ height q j := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hjq)
  have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg _
  rw [hw,abs_mul,abs_of_nonneg hp.1, ← mul_assoc]
  by_cases he : edge q n k
  · rw [ite_eq_left he]
    have hmax : height q j ≤ (n:ℝ)*q := by
      unfold edge at he
      rcases (show j ≤ n ∨ q ≤ j + n by omega) with h | h
      · exact mul_le_mul (Nat.cast_le.mpr h) (sub_le_self _ (Nat.cast_nonneg _))
          (sub_nonneg.mpr hjq) (Nat.cast_nonneg _)
      · rw [height,mul_comm (j:ℝ)]
        have hr : (q:ℝ) ≤ j + (n:ℝ) := by exact_mod_cast h
        exact mul_le_mul (by linarith) hjq (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    refine (mul_le_of_le_one_right (abs_nonneg _) hp.2).trans
      ((diff_le_height hk hj).trans (le_add_of_nonneg_of_le (by have := hp.1; positivity) ?_))
    have h1 : 2 * height q j + q ≤ 3 * ((n:ℝ)*q) := by
      linarith [mul_le_mul_of_nonneg_right hn' hq0]
    exact (mul_le_mul_of_nonneg_left h1 hq0).trans (le_of_eq (by ring))
  · rw [ite_eq_right he,add_zero]
    apply mul_le_mul_of_nonneg_right _ hp.1
    unfold edge at he
    have hnj : (n:ℝ) ≤ j := by exact_mod_cast (by omega : n ≤ j)
    have hnj' : (n:ℝ) + j ≤ q := by exact_mod_cast (by omega : n+j ≤ q)
    have hlow : (n:ℝ) * q ≤ 2 * height q j := by
      unfold height
      nlinarith [mul_le_mul_of_nonneg_right hnj (sub_nonneg.mpr hjq),
        mul_le_mul_of_nonneg_left hnj' (Nat.cast_nonneg (α := ℝ) j)]
    have hqle : (q:ℝ) ≤ 2 * height q j := by
      linarith [mul_le_mul_of_nonneg_right hn' hq0]
    refine (diff_le_height hk hj).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hn0]
    nlinarith [mul_le_mul_of_nonneg_right hlow (show 0 ≤ 2*height q j + q by positivity),
      mul_le_mul_of_nonneg_left hqle hh0]

lemma line_first_aux {g : ℕ → ℝ} (hg : ∀ k, g k ∈ Set.Icc (0:ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) (j : ℕ → ℕ) (hj : ∀ k, j k = k ∨ j k = k + 1) :
    |∑ k ∈ Finset.range q, diff q k * g (j k+1)| ≤
    8 / (n:ℝ) * (∑ k ∈ Finset.range q, quarticTerm q (j k) * g (j k+1)) +
      6 * (n:ℝ)^2 * (q:ℝ)^2 := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun k hk =>
    diff_weighted (Finset.mem_range.mp hk) (hj k) hn (hg _)).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  have hc : (((Finset.range q).filter (edge q n)).card : ℝ) ≤ 2 * (n:ℝ) := by
    exact_mod_cast edge_count q n
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by ring))

lemma line_first {g : ℕ → ℝ} (hg : ∀ k, g k ∈ Set.Icc (0:ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (hj : j = 0 ∨ j = 2) :
    |line q g j - line q g 1| ≤
      8 / (n:ℝ) * line q g 1 + 6 * (n:ℝ)^2 * (q:ℝ)^2 := by
  rcases hj with rfl | rfl
  · rw [forward]
    exact line_first_aux hg hn id (fun _ => .inl rfl)
  · rw [abs_sub_comm,backward,line,shift_index q (fun k => g (k+1))]
    exact line_first_aux hg hn (fun k => k+1) (fun _ => .inr rfl)

end WeakExchange.Quartic
