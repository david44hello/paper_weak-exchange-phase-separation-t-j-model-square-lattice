-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardFerro.Excess.LatticeJ
import Mathlib

/-!
# Integrating the oscillation of the spin texture

All lattice displacements in the maximum-norm unit cube in rescaled
coordinates are included. The factor R^(-2d) accounts for both site sums.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardFerro HubbardFerro.Excess MeasureTheory

abbrev Lattice (d : Dim) := Fin d.toNat → ℤ

def shifts (d : Dim) (R : ℝ) : Finset (Lattice d) :=
  Fintype.piFinset fun _ : Fin d.toNat => Finset.Icc (- (⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ)

def oscillation (d : Dim) (R : ℝ) (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ) : ℝ :=
  (∑ y ∈ shifts d R, ∑' x : Lattice d,
    ∑ a : Fin 3, (magField Ω χ (x + y) a - magField Ω χ x a) ^ 2) / (R ^ d.toNat) ^ 2

lemma boundary_nonneg (d : Dim) {μ : ℝ} (hμ : 0 < μ)
    (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ) :
    0 ≤ boundaryB d μ Ω χ := by
  unfold boundaryB
  refine integral_nonneg fun _ => mul_nonneg ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine le_min (div_nonneg ?_ hμ.le) zero_le_one
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma shifts_card (d : Dim) {R : ℝ} (hr : 1 ≤ R) :
    ((shifts d R).card : ℝ) ≤ (3 * R) ^ d.toNat := by
  unfold shifts
  rw [Fintype.card_piFinset_const, Int.card_Icc]
  have hh : ((⌊R⌋₊ : ℤ) + 1 - -(⌊R⌋₊ : ℤ)).toNat = 2 * ⌊R⌋₊ + 1 := by omega
  rw [hh]
  push_cast
  have hr' : 0 ≤ R := by linarith
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le hr']) _

lemma shift_length (d : Dim) {R : ℝ} (hr : 1 ≤ R) {y : Lattice d} (hy : y ∈ shifts d R) :
    ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2 ≤ d.toReal * R ^ 2 := by
  have hr' : 0 ≤ R := by linarith
  calc
    _ ≤ ∑ _j : Fin d.toNat, R ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy j)
      have ha : |y j| ≤ (⌊R⌋₊ : ℤ) := abs_le.mpr hi
      have hb : |(y j : ℝ)| ≤ R := le_trans (by exact_mod_cast ha :
        |(y j : ℝ)| ≤ (⌊R⌋₊ : ℝ)) (Nat.floor_le hr')
      exact sq_le_sq.mpr (hb.trans (le_abs_self _))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                cases d <;> norm_num [Dim.toReal, Dim.toNat]

theorem oscillation_bound (d : Dim) {R μ b : ℝ} (hr : 1 ≤ R) (hμ : 0 < μ)
    (hb : R ^ 2 * μ ≤ b) (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ) :
    oscillation d R Ω χ ≤ (3 : ℝ) ^ d.toNat * 4 * (1 + b * d.toReal) *
      boundaryB d μ Ω χ / R ^ d.toNat := by
  have hR : 0 < R := by linarith
  have hB := boundary_nonneg d hμ Ω χ
  have hd : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hb' : 0 < b := (show 0 < R ^ 2 * μ by positivity).trans_le hb
  let E := 4 * (1 + b * d.toReal) * boundaryB d μ Ω χ
  have hE : 0 ≤ E := by unfold E; positivity
  unfold oscillation
  refine le_trans (b := (∑ _y ∈ shifts d R, E) / (R ^ d.toNat) ^ 2)
    (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) ?_
  · refine Finset.sum_le_sum fun y hy => (lemma_2_2_part_a d hμ Ω χ y).trans ?_
    have hu : μ * (∑ j : Fin d.toNat, (y j : ℝ) ^ 2) ≤ b * d.toReal := by
      linarith only [mul_le_mul_of_nonneg_left (shift_length d hr hy) hμ.le,
        mul_le_mul_of_nonneg_right hb hd.le]
    unfold E
    gcongr
  · rw [Finset.sum_const, nsmul_eq_mul]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (shifts_card d hr) hE)
      (sq_nonneg _)).trans ?_
    unfold E
    rw [mul_pow]
    exact le_of_eq (by field_simp)

lemma scale_power (d : Dim) {R μ : ℝ} (hR : 0 < R) (hμ : 0 < μ) :
    (R ^ 2 * μ) ^ (1 + d.toReal / 2) =
      R ^ d.toNat * R ^ 2 * μ ^ (1 + d.toReal / 2) := by
  rw [Real.mul_rpow (by positivity) hμ.le, ← Real.rpow_natCast_mul hR.le,
    show (↑(2:ℕ) : ℝ) * (1 + d.toReal / 2) = (d.toNat : ℝ) + (↑(2:ℕ) : ℝ) by
      cases d <;> norm_num [Dim.toReal, Dim.toNat],
    Real.rpow_add hR, Real.rpow_natCast, Real.rpow_natCast]

end WeakExchange
