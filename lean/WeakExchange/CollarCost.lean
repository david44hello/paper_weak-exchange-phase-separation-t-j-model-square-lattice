-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.StepCover
import Mathlib

/-! # The cost of the extra cube reads -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

variable {d : Dim} {L q M : ℕ} [NeZero L] {J b : ℝ}

def baseFactor (d : Dim) (b : ℝ) :=
  4 * slopeFactor d / (b/8)^2 + fineFactor d b

def collarFactor (d : Dim) (b : ℝ) (M : ℕ) :=
  (((2:ℝ) * M + 1) ^ d.toNat + 2) * 3 ^ d.toNat * baseFactor d b

lemma baseFactor_nonneg (d : Dim) (b : ℝ) : 0 ≤ baseFactor d b :=
  add_nonneg (div_nonneg (mul_nonneg (by norm_num) (slopeFactor_pos d).le) (sq_nonneg _))
    (fineFactor_nonneg d b)

lemma collarFactor_nonneg (d : Dim) (b : ℝ) (M : ℕ) : 0 ≤ collarFactor d b M :=
  mul_nonneg (by positivity) (baseFactor_nonneg d b)

lemma base_window_bound (d : Dim) {s : ℝ} (hs : 1 ≤ s) (b : ℝ) :
    Scale.rate (4 * slopeFactor d) s (b/8) 0 * Scale.length s 0 ^ d.toNat ≤
      (4 * slopeFactor d / (b/8)^2) / s^2 := by
  have hs' := zero_lt_one.trans_le hs
  have hc := slopeFactor_pos d
  have hdim : d.toNat ≤ 4 := by cases d <;> norm_num [Dim.toNat]
  simp only [Scale.rate, Scale.length, pow_zero, mul_one]
  calc
    _ ≤ 4 * slopeFactor d / (s ^ 6 * (b/8)^2) * s ^ 4 := by gcongr
    _ = _ := by
      rw [mul_comm (s^6), ← div_div]
      field_simp

lemma base_read_charge (hL : q ∣ L) (h2q : 2*q ≤ L) (hq : 96 ≤ q)
    (hs : 1 ≤ width d J q) (hR : 1 ≤ polaronR d (4 / J))
    (hb : 0 < b) (hb' : b ≤ 1/8) (hsize : 8 * 24 ≤ rhoStarConst d * width d J q)
    (X : Finset (Sites d L)) {a : Sites d L} (ha : a ∈ corners d L q) :
    let D := symGrid d L q hL h2q
    ∑ t ∈ baseSteps a, D.stepCost J b X t ≤ baseFactor d b / width d J q ^ 2 := by
  intro D
  let s := width d J q
  have hw : D.stepCost J b X (.block 0 a) ≤ (4 * slopeFactor d / (b/8)^2) / s^2 := by
    refine (symGrid_block_cost hL h2q (j := 0) (by simpa using hL) (a := a)
      (by simpa using ha) hs hR hb hb' hsize X).trans ?_
    split
    · exact base_window_bound d hs b
    · have := slopeFactor_pos d
      positivity
  have hm : D.stepCost J b X (.mix a) ≤ slopeFactor d * (16/b)^2 / s^2 :=
    symGrid_normal_cost hL h2q a hs hR hsize X (lo := b/8) (hi := b/4)
      (by linarith) (by linarith) (mixAngle_localSlope hb)
  have hv : D.stepCost J b X (.occ a) ≤ occFactor d / s^2 :=
    symGrid_occ_cost hL h2q a hs hR hq b X
  have hh : D.stepCost J b X (.high a) ≤ slopeFactor d * 4^2 / s^2 :=
    symGrid_normal_cost hL h2q a hs hR hsize X (lo := 5/4) (hi := 7/4)
      (by norm_num) (by norm_num) highAngle_localSlope
  simp [baseSteps]
  unfold baseFactor fineFactor
  change _ ≤ _ / s^2
  exact (add_le_add hw (add_le_add hm (add_le_add hv hh))).trans (le_of_eq (by ring))

theorem collar_charge (hL : q ∣ L) (h2q : 2*q ≤ L) (hq : 96 ≤ q) (hJ : 0 < J)
    (hs : 1 ≤ width d J q) (hR : 1 ≤ polaronR d (4 / J))
    (hb : 0 < b) (hb' : b ≤ 1/8) (hsize : 8 * 24 ≤ rhoStarConst d * width d J q)
    (X : Finset (Sites d L)) (u : Sites d L → Kind) :
    let D := symGrid d L q hL h2q
    let s := width d J q
    ∑ t ∈ collarSteps (d := d) q M u, D.stepCost J b X t ≤
      collarFactor d b M / s * (s ^ (d.toNat - 1) * D.pay J u X) := by
  intro D s
  let P := D.pay J u X
  let B := ((2:ℝ) * M + 1) ^ d.toNat
  let N := neighborsOfActive d L q M u
  have hp : 0 ≤ P := D.paid_nonneg hJ u X
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hsD : 1 ≤ s ^ d.toNat := one_le_pow₀ hs
  have hc := baseFactor_nonneg d b
  have hN : (N.card : ℝ) ≤ (B+2) * s ^ d.toNat * P * 3 ^ d.toNat := by
    refine (show (N.card:ℝ) ≤ (active d L q M u).card * (3:ℝ) ^ d.toNat from
      by exact_mod_cast neighbors_card_le (q := q) (M := M) u).trans ?_
    refine mul_le_mul_of_nonneg_right ((D.active_count (M := M) hJ u X).trans ?_) (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ hp
    have hB : 0 ≤ B := by unfold B; positivity
    change B + 1 + s ^ d.toNat ≤ _
    nlinarith
  refine (charge_cover (D.stepCost_nonneg J b X) N (baseSteps (d := d))).trans ?_
  calc
    _ ≤ ∑ _a ∈ N, baseFactor d b / s^2 := by
      refine Finset.sum_le_sum fun a ha => ?_
      obtain ⟨c,hc',hac⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hac
      exact base_read_charge hL h2q hq hs hR hb hb' hsize X
        (step_corner hL (Finset.mem_filter.mp hc').1 z)
    _ ≤ ((B+2) * s ^ d.toNat * P * 3 ^ d.toNat) * (baseFactor d b / s^2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := by
      have he : s ^ d.toNat = s ^ (d.toNat - 1) * s := by
        rw [← pow_succ, Nat.sub_add_cancel (by have := dim_two_le d; omega)]
      rw [he]
      change _ = ((B+2) * 3 ^ d.toNat * baseFactor d b) / s * (s ^ (d.toNat-1) * P)
      field_simp

end WeakExchange
