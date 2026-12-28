-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PlanPrice
public import WeakExchange.Weighted
import Mathlib

/-! # Finer readings at the base scale -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

def occFactor (d : Dim) : ℝ :=
  9 * (2 * d.toNat : ℕ) * (24 : ℝ) ^ 2 * 64 ^ 2 * (1 + (24 : ℝ) ^ 3)

def fineFactor (d : Dim) (b : ℝ) : ℝ :=
  slopeFactor d * ((16/b)^2 + 4^2) + occFactor d

variable {d : Dim} {L q : ℕ} [NeZero L] {J b : ℝ}

lemma occFactor_nonneg (d : Dim) : 0 ≤ occFactor d := by unfold occFactor; positivity

lemma fineFactor_nonneg (d : Dim) (b : ℝ) : 0 ≤ fineFactor d b := by
  
  exact add_nonneg (mul_nonneg (slopeFactor_pos d).le (by positivity)) (occFactor_nonneg d)

theorem symGrid_occ_cost (hL : q ∣ L) (h2q : 2*q ≤ L) (a : Sites d L)
    (hs : 1 ≤ width d J q) (hR : 1 ≤ polaronR d (4 / J)) (hq : 96 ≤ q)
    (b : ℝ) (X : Finset (Sites d L)) :
    (symGrid d L q hL h2q).stepCost J b X (.occ a) ≤ occFactor d / width d J q ^ 2 := by
  let s := width d J q
  let R := polaronR d (4 / J)
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have he : s * R = (q:ℝ) := div_mul_cancel₀ _ hR'.ne'
  let n := blockCount (gridCutoff d L q a)
  by_cases h : n X ≤ 1
  · refine (gridCutoff_cube_price hL h2q a X hs hR he (occAngle_localSlope _ _)).trans ?_
    unfold occFactor
    gcongr
  have hrad : 2 * (24 / (s * R)) ≤ 1/2 := by
    rw [he, ← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < q))]
    have : (96:ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hz : LocalSlope occAngle (n X) (2 * (24 / (s * R))) 0 :=
    upRamp_localSlope_zero_high (by norm_num) (by linarith)
  refine (gridCutoff_cube_price hL h2q a X hs hR he hz).trans ?_
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, zero_div]
  exact div_nonneg (occFactor_nonneg d) (sq_nonneg _)

lemma symGrid_normal_cost (hL : q ∣ L) (h2q : 2*q ≤ L) (a : Sites d L)
    (hs : 1 ≤ width d J q) (hR : 1 ≤ polaronR d (4 / J))
    (hsize : 8 * 24 ≤ rhoStarConst d * width d J q) (X : Finset (Sites d L))
    {lo hi A : ℝ} (hl : lo < hi) (hu : hi ≤ 2)
    (ha : ∀ u r, LocalSlope (upRamp lo hi) u r A) :
    polaronR d (4 / J) ^ 2 * hopPrice (torusGraph d.toNat L)
      (fun Y => upRamp lo hi ((symGrid d L q hL h2q).occ J a Y)) X ≤
        slopeFactor d * A ^ 2 / width d J q ^ 2 := by
  let s := width d J q
  let R := polaronR d (4 / J)
  let ρ := rhoStarConst d
  let χ := blockCutoff d L q q a
  have hρ := Sec1.rhoStarConst_pos d
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have he : s * R = (q:ℝ) := div_mul_cancel₀ _ hR'.ne'
  have heq : (symGrid d L q hL h2q).χ a = χ :=
    funext fun x => (blockCutoff_self hL h2q a x).symm
  simp only [Grid.occ, heq]
  let u := blockCount χ X / (ρ * s ^ d.toNat)
  have hpos := slopeFactor_pos d
  by_cases h : u ≤ 4
  · refine (blockCutoff_normalized_price (dvd_refl q) hL a X hs hR le_rfl hρ he he
      (ha _ _) h).trans ?_
    change slopeFactor d * A ^ 2 / (s ^ d.toNat * s ^ 2) ≤ _
    exact div_le_div_of_nonneg_left (by positivity) (by have hs' : 0 < s := zero_lt_one.trans_le hs; positivity)
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hs))
  have hrad : 2 * (8 / (q:ℝ)) / (ρ * s ^ d.toNat) ≤ 1 / 4 := by
    have hh := radius_le hs hR hρ hsize 0 d.toNat
    simp only [Scale.length, pow_zero, mul_one] at hh
    rw [← he]
    refine le_trans ?_ hh
    unfold s R ρ
    gcongr
    norm_num
  have hz : LocalSlope (upRamp lo hi) u (2 * (8 / (q:ℝ)) / (ρ * s ^ d.toNat)) 0 :=
    upRamp_localSlope_zero_high hl (by linarith)
  have hp := blockCutoff_price (dvd_refl q) hL a X (B := ρ * s ^ d.toNat)
    (mul_pos hρ (pow_pos (zero_lt_one.trans_le hs) _)) hz
  simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    mul_zero] at hp
  exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg R) hp).trans (by positivity)

end WeakExchange
