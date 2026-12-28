-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.SingletsExact
public import SquareTJ.SingletsSmallSet
public import HubbardPlane.Jump.ZeroMean
public import HubbardPlane.Jump.Mean
import Mathlib

/-!
# Proposition 4.1 (`h:prop:singlets`): three facts about finite sums for Section 4.4

Proved here, for arbitrary complex numbers on finite sets:
1. `sum_sq_eq_half_sum_diff_sq`: equation `(4.4)`. If `∑_{s ∈ S} a(s) = 0`, then
   `∑_{s ∈ S} ‖a s‖² = (1 / (2 |S|)) ∑_{s ∈ S} ∑_{s' ∈ S} ‖a s - a s'‖²`.
2. `direct_pair_sum_le`: if every pair `s, s' ∈ T` has at least `|T| / 2` intermediate points
   `s° ∈ T` such that `(s, s°)` and `(s°, s')` are direct, then
   `∑_{s ∈ T} ∑_{s' ∈ T} ‖a s - a s'‖² ≤ 8 ∑_{(s, s') direct} ‖a s - a s'‖²`.
3. `norm_five_term_sq_le`: the Cauchy-Schwarz inequality for five differences.

Hypotheses: the sum zero in 1, and the number of intermediate points in 2.

Missing: Proposition 4.1. The step for one cell is `SingletsGood.prop_4_1_singlets_cell_Y`, and
that theorem is also only a part of the proposition.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Singlets

open SquareTJ.SingletsInside SquareTJ.SingletsMove SquareTJ.SingletsSmallSet
open scoped BigOperators

/-- **Equation `(4.4)`**: For any nonempty finite set `S` and complex amplitudes `a : α → ℂ`
with `∑ s ∈ S, a s = 0`, we have
`∑ s ∈ S, ‖a s‖² = (1 / (2 * |S|)) * ∑ s ∈ S, ∑ s' ∈ S, ‖a s - a s'‖²`. -/
theorem sum_sq_eq_half_sum_diff_sq {α : Type*} [DecidableEq α] (S : Finset α)
    (hS : S.Nonempty) (a : α → ℂ) (hzero : ∑ s ∈ S, a s = 0) :
    ∑ s ∈ S, ‖a s‖ ^ 2 =
      (1 / (2 * (S.card : ℝ))) * ∑ s ∈ S, ∑ s' ∈ S, ‖a s - a s'‖ ^ 2 := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hdiff : ∀ z w : ℂ, ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (starRingEnd ℂ z * w).re := by
    intro z w
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hcross : ∑ s ∈ S, ∑ s' ∈ S, (starRingEnd ℂ (a s) * a s').re = 0 := by
    have hre : ∑ s ∈ S, ∑ s' ∈ S, (starRingEnd ℂ (a s) * a s').re =
        (∑ s ∈ S, starRingEnd ℂ (a s) * ∑ s' ∈ S, a s').re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, Complex.re_sum]
    rw [hre, hzero]
    simp
  have hsum : ∑ s ∈ S, ∑ s' ∈ S, ‖a s - a s'‖ ^ 2 =
      2 * (S.card : ℝ) * ∑ s ∈ S, ‖a s‖ ^ 2 := by
    simp_rw [hdiff, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hcross, mul_zero, sub_zero]
    have h1 : ∑ s ∈ S, ∑ _s' ∈ S, ‖a s‖ ^ 2 = (S.card : ℝ) * ∑ s ∈ S, ‖a s‖ ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h2 : ∑ _s ∈ S, ∑ s' ∈ S, ‖a s'‖ ^ 2 = (S.card : ℝ) * ∑ s' ∈ S, ‖a s'‖ ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2]
    ring
  rw [hsum]
  field_simp [hSpos.ne']

/-- **Direct-pair reduction (Section 4.4)**:
Given a symmetric relation `Direct : α → α → Prop` on a finite set `T` such that every pair
`s, s' ∈ T` admits at least `|T| / 2` intermediate points `s° ∈ T` with `Direct s s° ∧ Direct s° s'`,
the sum of `‖a s - a s'‖²` over all pairs in `T × T` is at most `8` times the sum over direct pairs. -/
theorem direct_pair_sum_le {α : Type*} [DecidableEq α] (T : Finset α)
    (Direct : α → α → Prop) [DecidableRel Direct]
    (hmid : ∀ s ∈ T, ∀ s' ∈ T,
      (T.card : ℝ) / 2 ≤ ((T.filter fun s0 => Direct s s0 ∧ Direct s0 s').card : ℝ))
    (a : α → ℂ) :
    ∑ s ∈ T, ∑ s' ∈ T, ‖a s - a s'‖ ^ 2 ≤
      8 * ∑ s ∈ T, ∑ s' ∈ T, if Direct s s' then ‖a s - a s'‖ ^ 2 else 0 := by
  by_cases hT : T.card = 0
  · rw [Finset.card_eq_zero.mp hT]; simp
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
  have htri : ∀ x y z : ℂ, ‖x - y‖ ^ 2 ≤ 2 * ‖x - z‖ ^ 2 + 2 * ‖z - y‖ ^ 2 := by
    intro x y z
    have h1 : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
      have : x - y = (x - z) + (z - y) := by ring
      rw [this]; exact norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖x - z‖ - ‖z - y‖)]
  have hper : ∀ s ∈ T, ∀ s' ∈ T,
      ((T.card : ℝ) / 2) * ‖a s - a s'‖ ^ 2 ≤
        2 * ∑ s0 ∈ T, (if Direct s s0 then ‖a s - a s0‖ ^ 2 else 0) +
        2 * ∑ s0 ∈ T, (if Direct s0 s' then ‖a s0 - a s'‖ ^ 2 else 0) := by
    intro s hs s' hs'
    let M := T.filter fun s0 => Direct s s0 ∧ Direct s0 s'
    calc ((T.card : ℝ) / 2) * ‖a s - a s'‖ ^ 2
        ≤ (M.card : ℝ) * ‖a s - a s'‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hmid s hs s' hs') (sq_nonneg _)
      _ = ∑ _s0 ∈ M, ‖a s - a s'‖ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s0 ∈ M, (2 * ‖a s - a s0‖ ^ 2 + 2 * ‖a s0 - a s'‖ ^ 2) :=
          Finset.sum_le_sum fun s0 _ => htri (a s) (a s') (a s0)
      _ = 2 * (∑ s0 ∈ M, ‖a s - a s0‖ ^ 2) + 2 * (∑ s0 ∈ M, ‖a s0 - a s'‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (∑ s0 ∈ T, if Direct s s0 then ‖a s - a s0‖ ^ 2 else 0) +
          2 * (∑ s0 ∈ T, if Direct s0 s' then ‖a s0 - a s'‖ ^ 2 else 0) := by
          refine add_le_add ?_ ?_
          · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
            intro s0 hs0
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs0).1, (Finset.mem_filter.mp hs0).2.1⟩
          · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
            intro s0 hs0
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs0).1, (Finset.mem_filter.mp hs0).2.2⟩
  have hsum := Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun s' hs' => hper s hs s' hs'
  have hlhs : ∑ s ∈ T, ∑ s' ∈ T, ((T.card : ℝ) / 2) * ‖a s - a s'‖ ^ 2 =
      ((T.card : ℝ) / 2) * ∑ s ∈ T, ∑ s' ∈ T, ‖a s - a s'‖ ^ 2 := by
    simp_rw [← Finset.mul_sum]
  have hrhs1 : ∑ s ∈ T, ∑ _s' ∈ T, (2 * ∑ s0 ∈ T, if Direct s s0 then ‖a s - a s0‖ ^ 2 else 0) =
      2 * (T.card : ℝ) * ∑ s ∈ T, ∑ s0 ∈ T, if Direct s s0 then ‖a s - a s0‖ ^ 2 else 0 := by
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hrhs2 : ∑ _s ∈ T, ∑ s' ∈ T, (2 * ∑ s0 ∈ T, if Direct s0 s' then ‖a s0 - a s'‖ ^ 2 else 0) =
      2 * (T.card : ℝ) * ∑ s0 ∈ T, ∑ s' ∈ T, if Direct s0 s' then ‖a s0 - a s'‖ ^ 2 else 0 := by
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm]
    ring
  simp only [Finset.sum_add_distrib] at hsum
  rw [hlhs, hrhs1, hrhs2] at hsum
  nlinarith

/-- Five-term Cauchy-Schwarz decomposition for a direct pair `(s, s')` with corner `s''`:
`‖a s - a s'‖² ≤ 5 (‖a s - m1 s‖² + ‖m1 s - m1 s''‖² + ‖m1 s'' - m2 s''‖² + ‖m2 s'' - m2 s'‖² + ‖m2 s' - a s'‖²)`. -/
lemma norm_five_term_sq_le (x₁ x₂ x₃ x₄ x₅ : ℂ) :
    ‖x₁ + x₂ + x₃ + x₄ + x₅‖ ^ 2 ≤
      5 * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖x₃‖ ^ 2 + ‖x₄‖ ^ 2 + ‖x₅‖ ^ 2) := by
  have htri : ‖x₁ + x₂ + x₃ + x₄ + x₅‖ ≤ ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ + ‖x₅‖ := by
    calc ‖x₁ + x₂ + x₃ + x₄ + x₅‖
        ≤ ‖x₁ + x₂ + x₃ + x₄‖ + ‖x₅‖ := norm_add_le _ _
      _ ≤ ‖x₁ + x₂ + x₃‖ + ‖x₄‖ + ‖x₅‖ := by linarith [norm_add_le (x₁ + x₂ + x₃) x₄]
      _ ≤ ‖x₁ + x₂‖ + ‖x₃‖ + ‖x₄‖ + ‖x₅‖ := by linarith [norm_add_le (x₁ + x₂) x₃]
      _ ≤ ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ + ‖x₅‖ := by linarith [norm_add_le x₁ x₂]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖x₁‖ - ‖x₂‖), sq_nonneg (‖x₁‖ - ‖x₃‖), sq_nonneg (‖x₁‖ - ‖x₄‖),
    sq_nonneg (‖x₁‖ - ‖x₅‖), sq_nonneg (‖x₂‖ - ‖x₃‖), sq_nonneg (‖x₂‖ - ‖x₄‖),
    sq_nonneg (‖x₂‖ - ‖x₅‖), sq_nonneg (‖x₃‖ - ‖x₄‖), sq_nonneg (‖x₃‖ - ‖x₅‖),
    sq_nonneg (‖x₄‖ - ‖x₅‖)]

end SquareTJ.Singlets
