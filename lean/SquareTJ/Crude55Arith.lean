-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# The arithmetic of term (ii) in Proposition 5.5 (`SquareTJ.Crude55Arith`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Crude55

/-- The constant of term (ii). -/
def hopConst (A c₁ Cs C₃ cα : ℝ) : ℝ :=
  A * (c₁ + 8 + 4 * Cs * (18 * C₃ / cα + 20) + 4 * Cs / cα)

lemma hopConst_pos {A c₁ Cs C₃ cα : ℝ} (hA : 0 < A) (hc₁ : 0 ≤ c₁) (hCs : 0 ≤ Cs)
    (hC₃ : 0 ≤ C₃) (hcα : 0 < cα) : 0 < hopConst A c₁ Cs C₃ cα := by
  unfold hopConst
  positivity

/-- The last collection of terms. -/
lemma collect_terms {c₁ c₂ c₃ ζ a b K n D S W R : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hζ : 0 ≤ ζ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K) (hn : 0 ≤ n)
    (hD : 0 ≤ D) (hS : R * S ≤ c₁ * a * K + 4 * b * n + 4 * ζ * n)
    (hW : R * W ≤ c₃ * D + c₂ * (ζ * (K + n))) :
    R * (S + W) ≤ (c₁ + 8 + c₂ + c₃) * ((ζ + (a + b)) * (K + n) + D) := by
  obtain ⟨B, hBdef⟩ : ∃ B, B = (ζ + (a + b)) * (K + n) := ⟨_, rfl⟩
  have hB : 0 ≤ B := by rw [hBdef]; positivity
  have h1 : a * K ≤ B := by
    rw [hBdef]
    exact mul_le_mul (by linarith) (by linarith) hK (by positivity)
  have h2 : b * n ≤ B := by
    rw [hBdef]
    exact mul_le_mul (by linarith) (by linarith) hn (by positivity)
  have h3 : ζ * n ≤ B := by
    rw [hBdef]
    exact mul_le_mul (by linarith) (by linarith) hn (by positivity)
  have h4 : ζ * (K + n) ≤ B := by
    rw [hBdef]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h1' := mul_le_mul_of_nonneg_left h1 hc₁
  have h4' := mul_le_mul_of_nonneg_left h4 hc₂
  have h5 : 0 ≤ (c₁ + 8 + c₂) * D := by positivity
  have h6 : 0 ≤ c₃ * B := by positivity
  rw [← hBdef]
  have hexp : (c₁ + 8 + c₂ + c₃) * (B + D) =
      c₁ * B + 8 * B + c₂ * B + c₃ * D + (c₁ + 8 + c₂) * D + c₃ * B := by ring
  rw [hexp, mul_add]
  linarith

/-- Term (ii) from the sum over the bonds (`hT`), Proposition 4.1 (`hW`), the weighted kinetic
energy (`hkx`) and Theorem 3.1 with `δ = ζ²` (`hX`). Here `T` is the mean of term (ii), `W` the sum
of the window singlets, `X` the remainder of Theorem 3.1, all in lattice units. -/
theorem term_ii_arith {A c₁ Cs C₃ cα ζ R q l2 l4 r2 k n X Dp T W kx : ℝ}
    (hA : 0 ≤ A) (hc₁ : 0 ≤ c₁) (hCs : 0 ≤ Cs) (hC₃ : 0 ≤ C₃) (hcα : 0 < cα)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hR : 0 < R) (hq : 0 < q) (hqR : ζ⁻¹ ≤ q / R)
    (hk : 0 ≤ k) (hn : 0 ≤ n) (hDp : 0 ≤ Dp) (hX0 : 0 ≤ X) (hkx0 : 0 ≤ kx)
    (hl2 : 0 ≤ l2) (hl4 : 0 < l4) (hr2 : R / ζ ≤ r2) (hr2' : r2 ≤ 4 * (R / ζ))
    (hT : T ≤ A / q * (c₁ * l2 * k + 4 * (1 / l4 + 1 / r2) * n + W))
    (hW : W ≤ Cs * r2 * (X + ζ ^ 2 * kx + (2 / q) ^ 2 * n))
    (hkx : kx ≤ 2 * k + 16 / q ^ 2 * n)
    (hX : cα * R ^ 2 * X ≤ Dp + C₃ * ζ ^ 2 * (R ^ 2 * kx + n + (q / R)⁻¹ ^ 2 * n)) :
    R ^ 2 * T ≤ hopConst A c₁ Cs C₃ cα / (q / R) *
      ((ζ + (l2 / R + R / l4)) * (R ^ 2 * k + n) + ζ⁻¹ * Dp) := by
  set K : ℝ := R ^ 2 * k with hKdef
  set u : ℝ := R / q with hudef
  have hK : 0 ≤ K := by positivity
  have hu0 : 0 < u := by positivity
  have huζ : u ≤ ζ := by
    have h : (q / R)⁻¹ ≤ ζ := inv_le_of_inv_le₀ hζ hqR
    rwa [inv_div] at h
  have hu2 : u ^ 2 ≤ ζ ^ 2 := pow_le_pow_left₀ hu0.le huζ 2
  have hζ2 : ζ ^ 2 ≤ 1 := pow_le_one₀ hζ.le hζ1
  have hr20 : 0 < r2 := lt_of_lt_of_le (by positivity) hr2
  have hu2n : u ^ 2 * n ≤ ζ ^ 2 * n := mul_le_mul_of_nonneg_right hu2 hn
  have hζ2n : ζ ^ 2 * n ≤ n := mul_le_of_le_one_left hn hζ2
  -- the weighted kinetic energy
  have hkx' : R ^ 2 * kx ≤ 2 * K + 16 * n := by
    have h := mul_le_mul_of_nonneg_left hkx (sq_nonneg R)
    have he : R ^ 2 * (2 * k + 16 / q ^ 2 * n) = 2 * K + 16 * (u ^ 2 * n) := by
      rw [hKdef, hudef]
      field_simp
    linarith
  -- the remainder of Theorem 3.1
  have hXR : R ^ 2 * X ≤ Dp / cα + 18 * C₃ / cα * (ζ ^ 2 * (K + n)) := by
    have hinv : (q / R)⁻¹ = u := by rw [inv_div]
    rw [hinv] at hX
    have hin : R ^ 2 * kx + n + u ^ 2 * n ≤ 18 * (K + n) := by linarith
    have h2 := mul_le_mul_of_nonneg_left hin (show 0 ≤ C₃ * ζ ^ 2 by positivity)
    have h3 : cα * (R ^ 2 * X) ≤ Dp + 18 * C₃ * (ζ ^ 2 * (K + n)) := by
      calc cα * (R ^ 2 * X) = cα * R ^ 2 * X := by ring
        _ ≤ _ := hX
        _ ≤ Dp + C₃ * ζ ^ 2 * (18 * (K + n)) := by linarith
        _ = _ := by ring
    calc R ^ 2 * X = cα * (R ^ 2 * X) / cα := by field_simp
      _ ≤ (Dp + 18 * C₃ * (ζ ^ 2 * (K + n))) / cα := div_le_div_of_nonneg_right h3 hcα.le
      _ = _ := by ring
  -- the window singlets
  have hWR : R * W ≤ 4 * Cs / cα * (ζ⁻¹ * Dp) +
      4 * Cs * (18 * C₃ / cα + 20) * (ζ * (K + n)) := by
    have hpar : 0 ≤ X + ζ ^ 2 * kx + (2 / q) ^ 2 * n := by positivity
    have h1 : R * W ≤ R * (Cs * (4 * (R / ζ)) * (X + ζ ^ 2 * kx + (2 / q) ^ 2 * n)) := by
      refine mul_le_mul_of_nonneg_left (hW.trans ?_) hR.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2' hCs) hpar
    have h2 : R * (Cs * (4 * (R / ζ)) * (X + ζ ^ 2 * kx + (2 / q) ^ 2 * n)) =
        4 * Cs * ζ⁻¹ * (R ^ 2 * X + ζ ^ 2 * (R ^ 2 * kx) + 4 * (u ^ 2 * n)) := by
      rw [hudef]
      field_simp
      ring
    have h3 : R ^ 2 * X + ζ ^ 2 * (R ^ 2 * kx) + 4 * (u ^ 2 * n) ≤
        Dp / cα + (18 * C₃ / cα + 20) * (ζ ^ 2 * (K + n)) := by
      have h4 := mul_le_mul_of_nonneg_left hkx' (sq_nonneg ζ)
      have h5 : 0 ≤ ζ ^ 2 * K := by positivity
      have h6 : 0 ≤ ζ ^ 2 * n := by positivity
      nlinarith
    calc R * W ≤ _ := h1
      _ = _ := h2
      _ ≤ 4 * Cs * ζ⁻¹ * (Dp / cα + (18 * C₃ / cα + 20) * (ζ ^ 2 * (K + n))) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by
          field_simp
  -- the other terms
  have hrest : R * (c₁ * l2 * k + 4 * (1 / l4 + 1 / r2) * n) ≤
      c₁ * (l2 / R) * K + 4 * (R / l4) * n + 4 * ζ * n := by
    have h1 : R / r2 ≤ ζ := by
      rw [div_le_iff₀ hr20]
      calc R = ζ * (R / ζ) := by field_simp
        _ ≤ ζ * r2 := mul_le_mul_of_nonneg_left hr2 hζ.le
    have h2 := mul_le_mul_of_nonneg_right h1 hn
    have he : R * (c₁ * l2 * k + 4 * (1 / l4 + 1 / r2) * n) =
        c₁ * (l2 / R) * K + 4 * (R / l4) * n + 4 * (R / r2 * n) := by
      rw [hKdef]
      field_simp
      ring
    rw [he]
    linarith
  have hsum := collect_terms (R := R) (S := c₁ * l2 * k + 4 * (1 / l4 + 1 / r2) * n) (W := W)
    hc₁ (show 0 ≤ 4 * Cs * (18 * C₃ / cα + 20) by positivity) (show 0 ≤ 4 * Cs / cα by positivity)
    hζ.le (show 0 ≤ l2 / R by positivity) (show 0 ≤ R / l4 by positivity) hK hn
    (show 0 ≤ ζ⁻¹ * Dp by positivity) hrest hWR
  calc R ^ 2 * T ≤ R ^ 2 * (A / q * (c₁ * l2 * k + 4 * (1 / l4 + 1 / r2) * n + W)) :=
        mul_le_mul_of_nonneg_left hT (sq_nonneg R)
    _ = A / (q / R) * (R * (c₁ * l2 * k + 4 * (1 / l4 + 1 / r2) * n + W)) := by
        field_simp
    _ ≤ A / (q / R) * ((c₁ + 8 + 4 * Cs * (18 * C₃ / cα + 20) + 4 * Cs / cα) *
          ((ζ + (l2 / R + R / l4)) * (K + n) + ζ⁻¹ * Dp)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
        unfold hopConst
        ring

end SquareTJ.Crude55
