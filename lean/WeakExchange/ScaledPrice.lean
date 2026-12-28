-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Price
import Mathlib

/-! # Scaling the error of a block or cube read -/
@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence.Phys

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- The cost in the thin outer layers uses d ≤ 3. An area bound by
C(ℓR)² suffices for the normalization by the volume ℓ^d for d ≥ 2. -/
lemma outer_error {s R ℓ C : ℝ} {d : ℕ} (hd : 2 ≤ d)
    (hs : 1 ≤ s) (hR : 1 ≤ R) (hℓ : s ≤ ℓ) (hC : 0 ≤ C)
    (S : Finset V) (hS : S.card ≤ C * (ℓ * R) ^ 2) :
    (S.card : ℝ) * (C / (s * R)) ^ 2 ≤ C ^ 3 * ℓ ^ d / s ^ 2 := by
  have hs' : 0 < s := by linarith
  have hR' : 0 < R := by linarith
  calc
    _ ≤ C * (ℓ * R) ^ 2 * (C / (s * R)) ^ 2 := by gcongr
    _ = C ^ 3 * ℓ ^ 2 / s ^ 2 := by field_simp
    _ ≤ _ := by have := hs.trans hℓ; gcongr

/-- Lemma 3.2, normalized block estimate. The cutoff is given by its
edge bounds and the size bound on the outer layers. The local slope
A need only work within 2C/(ρℓ^dsR) of the current argument. -/
theorem normalized_price {G : SimpleGraph V} [DecidableRel G.Adj] {Δ d : ℕ} (hG : DegLe G Δ)
    (χ : V → ℝ) (X S : Finset V) {s R ℓ C ρ A : ℝ} {α : ℝ → ℝ}
    (hd : 2 ≤ d) (hs : 1 ≤ s) (hR : 1 ≤ R) (hℓ : s ≤ ℓ) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hS : S.card ≤ C * (ℓ * R) ^ 2)
    (hχ : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ x y, G.Adj x y → |χ y - χ x| ≤ C / (s * R))
    (hrel : ∀ x y, G.Adj x y → x ∉ S → χ y ≤ 2 * χ x)
    (hα : LocalSlope α (blockCount χ X / (ρ * ℓ ^ d))
      (2 * (C / (s * R)) / (ρ * ℓ ^ d)) A)
    (hu : blockCount χ X / (ρ * ℓ ^ d) ≤ 4) :
    R ^ 2 * hopPrice G (fun Y => α (blockCount χ Y / (ρ * ℓ ^ d))) X ≤
      (9 * Δ * C ^ 2 * (4 * ρ + C ^ 3) / ρ ^ 2) * A ^ 2 / (ℓ ^ d * s ^ 2) := by
  have hs' : 0 < s := by linarith
  have hR' : 0 < R := by linarith
  have hℓ' : 0 < ℓ := by linarith
  have hb := block_price hG χ X S (by positivity : 0 < ρ * ℓ ^ d) hχ he hrel hα
  have ho := outer_error hd hs hR hℓ hC S hS
  have hu' := (div_le_iff₀ (by positivity : 0 < ρ * ℓ ^ d)).mp hu
  have hn : blockCount χ X + S.card * (C / (s * R)) ^ 2 ≤ (4 * ρ + C ^ 3) * ℓ ^ d := by
    have := ho.trans (div_le_self (by positivity) (one_le_pow₀ hs))
    linarith
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg R)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (by positivity))
    (sq_nonneg R)).trans ?_
  exact le_of_eq (by field_simp)

/-- Unnormalized cube estimate for a square or a three-dimensional cube, with no
upper bound on its current occupation. -/
theorem cube_price {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ)
    (χ : V → ℝ) (X S : Finset V) {s R C A : ℝ} {α : ℝ → ℝ}
    (hs : 1 ≤ s) (hR : 1 ≤ R) (hC : 0 ≤ C) (hS : S.card ≤ C * (s * R) ^ 2)
    (hχ : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ x y, G.Adj x y → |χ y - χ x| ≤ C / (s * R))
    (hrel : ∀ x y, G.Adj x y → x ∉ S → χ y ≤ 2 * χ x)
    (hα : LocalSlope α (blockCount χ X) (2 * (C / (s * R))) A) :
    R ^ 2 * hopPrice G (fun Y => α (blockCount χ Y)) X ≤
      9 * Δ * C ^ 2 * A ^ 2 * (blockCount χ X + C ^ 3) / s ^ 2 := by
  have hs' : 0 < s := by linarith
  have hR' : 0 < R := by linarith
  have hb := block_price hG χ X S (B := 1) (α := α) (A := A) zero_lt_one hχ he hrel
    (by simpa only [div_one] using hα)
  simp only [div_one] at hb
  have ho := outer_error (d := 2) le_rfl hs hR le_rfl hC S hS
  rw [mul_div_cancel_right₀ _ (by positivity : s ^ 2 ≠ 0)] at ho
  have hn := add_le_add_right ho (blockCount χ X)
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg R)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (by positivity))
    (sq_nonneg R)).trans ?_
  exact le_of_eq (by field_simp)

end WeakExchange
