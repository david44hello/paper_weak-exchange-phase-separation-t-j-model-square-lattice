-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PlanBuild
public import WeakExchange.GridBuild
public import WeakExchange.WindowCost
import Mathlib

/-! # The price of an actual block read in the adaptive tree

Piecewise linear angles suffice with ratio four between consecutive sides.
The entire transition is charged to the parent count, and on the final level
to the volume. Indices start at zero.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

def slopeFactor (d : Dim) : ℝ :=
  9 * (2 * d.toNat : ℕ) * (24 : ℝ) ^ 2 * (4 * rhoStarConst d + (24 : ℝ) ^ 3) /
    rhoStarConst d ^ 2

lemma slopeFactor_pos (d : Dim) : 0 < slopeFactor d := by
  have := Sec1.rhoStarConst_pos d
  have : 0 < d.toNat := by have := dim_two_le d; omega
  unfold slopeFactor
  positivity

variable {d : Dim} {L q : ℕ} [NeZero L] {J b : ℝ}

theorem symGrid_blockChi (hL : q ∣ L) (h2q : 2*q ≤ L) {j : ℕ}
    (hj : blockSide q j ∣ L) {a : Sites d L} (ha : a ∈ corners d L (blockSide q j)) :
    (symGrid d L q hL h2q).blockChi j a = blockCutoff d L q (blockSide q j) a := by
  funext x
  unfold Grid.blockChi
  change Real.sqrt (∑ c ∈ baseCubes d L q j a, gridCutoff d L q c x ^ 2) = _
  unfold baseCubes subCorners
  rw [← blockCutoff_sq_eq_sum h2q (dvd_blockSide q j) hj ha x]
  exact Real.sqrt_sq (blockCutoff_mem_Icc (dvd_blockSide q j) hj a x).1

namespace Grid

def stepCost (D : Grid d L q) (J b : ℝ) (X : Finset (Sites d L)) (t : ReadStep d L) : ℝ :=
  polaronR d (4 / J) ^ 2 * hopPrice (torusGraph d.toNat L) (D.stepAngle J b t) X

lemma stepCost_nonneg (D : Grid d L q) (J b : ℝ) (X : Finset (Sites d L)) (t : ReadStep d L) :
    0 ≤ D.stepCost J b X t :=
  mul_nonneg (sq_nonneg _) (hopPrice_nonneg _ _ _)

end Grid

lemma radius_le {s R ρ : ℝ} (hs : 1 ≤ s) (hR : 1 ≤ R) (hρ : 0 < ρ)
    (hsize : 8 * 24 ≤ ρ * s) (j D : ℕ) :
    2 * (24 / (s * R)) / (ρ * Scale.length s j ^ D) ≤ 1/4 := by
  linarith only [window_radius (b := 1/8) hs hR (by norm_num : (0:ℝ) ≤ 24) hρ le_rfl hsize j D]

theorem symGrid_block_cost (hL : q ∣ L) (h2q : 2*q ≤ L) {j : ℕ}
    (hj : blockSide q j ∣ L) {a : Sites d L} (ha : a ∈ corners d L (blockSide q j))
    (hs : 1 ≤ width d J q) (hR : 1 ≤ polaronR d (4 / J))
    (hb : 0 < b) (hb' : b ≤ 1/8) (hsize : 8 * 24 ≤ rhoStarConst d * width d J q)
    (X : Finset (Sites d L)) :
    let D := symGrid d L q hL h2q
    let s := width d J q
    D.stepCost J b X (.block j a) ≤
      if 1/2 ≤ D.blockOcc J j a X then
        Scale.rate (4 * slopeFactor d) s (b/8) j * Scale.length s j ^ d.toNat else 0 := by
  intro D s
  let R := polaronR d (4 / J)
  let ρ := rhoStarConst d
  let ℓ := Scale.length s j
  let χ := blockCutoff d L q (blockSide q j) a
  let u := fun Y => blockCount χ Y / (ρ * ℓ ^ d.toNat)
  have hu : D.blockOcc J j a = u := by
    funext Y
    unfold Grid.blockOcc D
    rw [symGrid_blockChi hL h2q hj ha, width_blockSide]
  have hρ : 0 < ρ := Sec1.rhoStarConst_pos d
  have hR' : 0 < R := by simpa only [R] using (zero_lt_one.trans_le hR)
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hℓ : 0 < ℓ := Scale.length_pos hs' _
  have hsR : s * R = (q:ℝ) := div_mul_cancel₀ _ hR'.ne'
  have hℓR : ℓ * R = (blockSide q j:ℝ) := by
    unfold ℓ s
    rw [← width_blockSide]
    exact div_mul_cancel₀ _ hR'.ne'
  have hg : 0 < b/8 := by positivity
  have hc := slopeFactor_pos d
  let r := 2 * (24 / (s * R)) / (ρ * ℓ ^ d.toNat)
  have hr : r ≤ 1 / 4 := radius_le hs hR hρ hsize _ _
  change R ^ 2 * hopPrice _ (fun Y => blockAngle b j (D.blockOcc J j a Y)) X ≤ _
  rw [hu]
  by_cases hfar : u X < 1/2 ∨ 5/2 ≤ u X
  · have hz : LocalSlope (blockAngle b j) (u X) r 0 := by
      have hbound := outerMargin_le_two_mul hb.le j
      rcases hfar with hlo | hhi
      · apply blockAngle_localSlope_zero_low hb; linarith
      · apply blockAngle_localSlope_zero_high hb; linarith
    have hsmall : LocalSlope (blockAngle b j) (u X) (2 * (8 / (q:ℝ)) / (ρ * ℓ ^ d.toNat)) 0 := by
      intro v hv
      apply hz
      refine hv.trans ?_
      unfold r
      rw [hsR]
      gcongr
      norm_num
    have hp := blockCutoff_price (dvd_blockSide q j) hj a X (B := ρ * ℓ ^ d.toNat)
      (by positivity) hsmall
    simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      mul_zero] at hp
    refine (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg R) hp).trans ?_
    split
    · exact mul_nonneg (Scale.rate_pos (by positivity) hs' hg _).le (pow_pos hℓ _).le
    · exact le_rfl
  push Not at hfar
  rw [ite_eq_left hfar.1]
  have hprice := blockCutoff_normalized_price (dvd_blockSide q j) hj a X hs hR
    (Scale.length_ge hs j) hρ hsR hℓR (blockAngle_localSlope hb j _ _) (show u X ≤ 4 by linarith)
  refine hprice.trans ?_
  apply (div_le_iff₀ (pow_pos hℓ d.toNat)).mp
  refine le_trans (le_of_eq ?_) (Scale.window_rate (dim_two_le d)
    (show 0 ≤ 4 * slopeFactor d by positivity) hs hg j)
  unfold slopeFactor Scale.steepness ρ
  rw [Nat.mul_comm 2 d.toNat, pow_mul]
  ring

end WeakExchange
