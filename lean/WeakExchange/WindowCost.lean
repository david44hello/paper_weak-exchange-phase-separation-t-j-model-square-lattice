-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.WindowAngles
import Mathlib

/-! # Paying for the whole active window at geometric scales -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence.Phys

def priceFactor (Δ : ℕ) (C ρ : ℝ) :=
  (9 * Δ * C ^ 2 * (4 * ρ + C ^ 3) / ρ ^ 2) * Real.pi ^ 2

/-- Small motion of the normalized count, uniformly over all levels. -/
lemma window_radius {s R C ρ b : ℝ} (hs : 1 ≤ s) (hR : 1 ≤ R)
    (_hc : 0 ≤ C) (hρ : 0 < ρ) (hb : b ≤ 1 / 8)
    (hsize : 8 * C ≤ ρ * s) (k D : ℕ) :
    2 * b + 2 * (C / (s * R)) / (ρ * Scale.length s k ^ D) ≤ 1 / 2 := by
  have hl := hs.trans (Scale.length_ge hs k)
  have hs' : 0 < s := by linarith
  have hR' : 0 < R := by linarith
  have hpow := one_le_pow₀ (n := D) hl
  have h : 2 * (C / (s * R)) / (ρ * Scale.length s k ^ D) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hprod : ρ * s ≤ ρ * Scale.length s k ^ D * (s * R) :=
      mul_le_mul (le_mul_of_one_le_right hρ.le hpow) (le_mul_of_one_le_right hs'.le hR)
        hs'.le (by positivity)
    linarith
  linarith

/-- Per unit of block volume the whole read costs at most the geometric
rate. Low-occupancy blocks make no contribution. The estimate is
independent of the number of levels and the exchange length. -/
theorem window_cost {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ D : ℕ} (hG : DegLe G Δ)
    (χ : V → ℝ) (X S : Finset V) {s R C ρ b : ℝ} (k : ℕ)
    (hd : 2 ≤ D) (hs : 1 ≤ s) (hR : 1 ≤ R) (hc : 0 ≤ C)
    (hρ : 0 < ρ) (hb : 0 < b) (hb' : b ≤ 1/8) (hsize : 8 * C ≤ ρ * s)
    (hS : S.card ≤ C * (Scale.length s k * R) ^ 2)
    (hχ : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ x y, G.Adj x y → |χ y - χ x| ≤ C / (s * R))
    (hrel : ∀ x y, G.Adj x y → x ∉ S → χ y ≤ 2 * χ x) :
    let vol := Scale.length s k ^ D
    let u := fun Y => blockCount χ Y / (ρ * vol)
    R ^ 2 * hopPrice G (fun Y => windowAngle b k (u Y)) X / vol ≤
      if u X ≤ 1/2 then 0 else Scale.rate (priceFactor Δ C ρ) s (b/8) k := by
  intro vol u
  have hg := windowGap_pos hb k
  have hgp : 0 < b / 8 := by positivity
  have hs' : 0 < s := by linarith
  have hℓ := Scale.length_pos hs' k
  have hvol : 0 < vol := pow_pos hℓ _
  have hrate : 0 ≤ Scale.rate (priceFactor Δ C ρ) s (b/8) k := by
    unfold Scale.rate priceFactor; positivity
  by_cases hfar : u X ≤ 1/2 ∨ 5/2 ≤ u X
  · have hz := windowAngle_localSlope_zero_of_far hb k
      (window_radius hs hR hc hρ hb' hsize k D) hfar
    have h := block_price hG χ X S (B := ρ * vol) (by positivity) hχ he hrel hz
    simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul] at h
    have hzero := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg R) h) hvol.le
    exact hzero.trans (by split <;> first | exact le_rfl | exact hrate)
  · push Not at hfar
    rw [ite_eq_right (not_le.mpr hfar.1)]
    have hup : u X ≤ 4 := by linarith [hfar.2]
    have hprice := normalized_price hG χ X S hd hs hR (Scale.length_ge hs k) hc hρ
      hS hχ he hrel (windowAngle_localSlope hb k _ _) hup
    refine (div_le_div_of_nonneg_right hprice hvol.le).trans ?_
    have hA : 0 ≤ priceFactor Δ C ρ := by unfold priceFactor; positivity
    refine le_trans (le_of_eq ?_) (Scale.window_rate hd hA hs hgp k)
    unfold priceFactor vol
    rw [Nat.mul_comm 2 D, pow_mul, show Scale.gap (b/8) k = windowGap b k from rfl]
    ring

end WeakExchange
