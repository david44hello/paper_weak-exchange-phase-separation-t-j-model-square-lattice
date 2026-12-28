-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Labels
import Mathlib

/-! # The price of a block label

A hop changes a sum of squared cutoff functions in just two places.
The additive fourth-power term in the estimate has to be counted only
in the thin outer layers, not once for every site of the block.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence.Phys
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Smoothed number of holes in a block. -/
def blockCount (χ : V → ℝ) (X : Finset V) : ℝ := ∑ x ∈ X, χ x ^ 2

omit [Fintype V] in
lemma move_count (χ : V → ℝ) {X : Finset V} {x y : V} (hx : x ∈ X) (hy : y ∉ X) :
    blockCount χ (insert y (X.erase x)) - blockCount χ X = χ y ^ 2 - χ x ^ 2 := by
  have hy' : y ∉ X.erase x := fun h => hy (Finset.mem_of_mem_erase h)
  unfold blockCount
  rw [Finset.sum_insert hy']
  linarith [Finset.add_sum_erase X (fun z => χ z ^ 2) hx]

/-- The local slope bound for α is needed only on possible displacements
from the original count. This includes piecewise differentiable angles. -/
def LocalSlope (α : ℝ → ℝ) (u r A : ℝ) : Prop :=
  ∀ v, |v - u| ≤ r → |α v - α u| ≤ A * |v - u|

/-- Cutoff bounds for a single edge. Away from a face the new cutoff does
not exceed twice the old one. The bound on the exceptional term is uniform. -/
lemma square_change (u v t : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (he : |v - u| ≤ t) (P : Prop) [Decidable P] (hrel : ¬ P → v ≤ 2 * u) :
    |v ^ 2 - u ^ 2| ≤ 2 * t ∧
    (v ^ 2 - u ^ 2) ^ 2 ≤ 9 * t ^ 2 * (u ^ 2 + if P then t ^ 2 else 0) := by
  have ht := (abs_nonneg _).trans he
  have hd : |v ^ 2 - u ^ 2| ≤ t * (v + u) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hv hu)]
    rw [mul_comm (v + u)]
    exact mul_le_mul_of_nonneg_right he (add_nonneg hv hu)
  refine ⟨hd.trans (by nlinarith), ?_⟩
  have hb : (v + u) ^ 2 ≤ 9 * (u ^ 2 + if P then t ^ 2 else 0) := by
    split
    · have hsum : v + u ≤ 2 * u + t := by linarith [(abs_le.mp he).2]
      calc
        _ ≤ (2 * u + t) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (u - 2 * t)]
    · rename_i h
      simp only [add_zero]
      nlinarith [hrel h]
  calc
    _ = |v ^ 2 - u ^ 2| ^ 2 := (sq_abs _).symm
    _ ≤ (t * (v + u)) ^ 2 := by gcongr
    _ ≤ _ := by rw [mul_pow]; linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg t)]

omit [Fintype V] in
lemma angle_change {χ : V → ℝ} {X S : Finset V} {x y : V} {B A t : ℝ} {α : ℝ → ℝ}
    (hB : 0 < B) (hχ : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1)
    (hx : x ∈ X) (hy : y ∉ X) (he : |χ y - χ x| ≤ t)
    (hrel : x ∉ S → χ y ≤ 2 * χ x)
    (hα : LocalSlope α (blockCount χ X / B) (2 * t / B) A) :
    (α (blockCount χ (insert y (X.erase x)) / B) - α (blockCount χ X / B)) ^ 2 ≤
      (A / B) ^ 2 * (9 * t ^ 2) * (χ x ^ 2 + if x ∈ S then t ^ 2 else 0) := by
  obtain ⟨hd, hs⟩ := square_change (χ x) (χ y) t (hχ x).1 (hχ x).2 (hχ y).1 (hχ y).2
    he (x ∈ S) hrel
  have h := hα (blockCount χ (insert y (X.erase x)) / B) (by
    rw [← sub_div, move_count χ hx hy, abs_div, abs_of_pos hB]
    exact div_le_div_of_nonneg_right hd hB.le)
  rw [← sub_div, move_count χ hx hy, abs_div, abs_of_pos hB, ← mul_div_assoc, mul_div_right_comm] at h
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, sq_abs] at hh
  exact hh.trans (by rw [mul_assoc ((A / B) ^ 2)]; gcongr)

/-- Squared price of a read, with degree bound Δ and outer layers S.
There is at most one hole at each site because X is a finite set. -/
theorem block_price {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ)
    (χ : V → ℝ) (X S : Finset V) {B A t : ℝ} {α : ℝ → ℝ}
    (hB : 0 < B) (hχ : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ x y, G.Adj x y → |χ y - χ x| ≤ t)
    (hrel : ∀ x y, G.Adj x y → x ∉ S → χ y ≤ 2 * χ x)
    (hα : LocalSlope α (blockCount χ X / B) (2 * t / B) A) :
    hopPrice G (fun Y => α (blockCount χ Y / B)) X ≤
      Δ * ((A / B) ^ 2 * (9 * t ^ 2)) * (blockCount χ X + S.card * t ^ 2) := by
  classical
  let C := (A / B) ^ 2 * (9 * t ^ 2)
  let W := fun x => χ x ^ 2 + if x ∈ S then t ^ 2 else 0
  have hC : 0 ≤ C := by unfold C; positivity
  have hW (x : V) : 0 ≤ W x := by unfold W; split <;> positivity
  calc
    _ ≤ ∑ x : V, if x ∈ X then (Δ:ℝ) * C * W x else 0 := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : x ∈ X
      · rw [ite_eq_left hx]
        calc
          _ ≤ ∑ y : V, if G.Adj x y then C * W x else 0 := by
            refine Finset.sum_le_sum fun y _ => ?_
            by_cases he' : G.Adj x y
            · by_cases hy : y ∈ X
              · simp only [he', hx, hy, not_true_eq_false, and_false, ite_false, ite_true]
                exact mul_nonneg hC (hW x)
              · simp only [he', hx, hy, not_false_eq_true, and_self, ite_true]
                exact angle_change hB hχ hx hy (he x y he') (hrel x y he') hα
            · simp [he']
          _ ≤ _ := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc (Δ : ℝ) C]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hG x)) (mul_nonneg hC (hW x))
      · simp [hx]
    _ ≤ _ := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) hC)
      unfold W blockCount
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact fun _ h => (Finset.mem_filter.mp h).2

end WeakExchange
