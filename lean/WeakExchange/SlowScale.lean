-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-! # A dyadic length almost of order R -/

@[expose] public section
noncomputable section
namespace WeakExchange.Balanced
open Filter Topology

/-- With the window parameter chosen as the upper dyadic endpoint
divided by R, its product with every positive power of R diverges.
The second clause gives the lower scale condition for the planar estimates. -/
def SlowScale (n : ℕ) (s : ℝ → ℕ) : Prop :=
  (∀ c : ℝ, 0 < c → Tendsto (fun R : ℝ => R ^ c * (((2^n * s R:ℕ):ℝ) / R)) atTop atTop) ∧
  ∀ c : ℝ, 0 < c → ∀ᶠ R : ℝ in atTop, R ^ (1-c/2) ≤ (s R:ℝ) ∧ (s R:ℝ) ≤ R

/-- At the j-th diagonal step require the inverse relative side,
raised to the power j+1, to be no larger than R. -/
lemma slow_of_lower (n : ℕ) (s : ℝ → ℕ) (j : ℝ → ℕ)
    (hj : Tendsto j atTop atTop)
    (hzero : Tendsto (fun R : ℝ => ((2^n * s R:ℕ):ℝ)/R) atTop (𝓝 0))
    (hlo : ∀ᶠ R : ℝ in atTop, ∃ B : ℝ, 0 < B ∧ B^(j R + 1) ≤ R ∧
      1 ≤ B * ((s R:ℝ)/R)) : SlowScale n s := by
  have hsmall (c : ℝ) (hc : 0 < c) :
      ∀ᶠ R : ℝ in atTop, 1 ≤ R ^ c * ((s R:ℝ)/R) := by
    obtain ⟨m,hm⟩ := exists_nat_gt (1/c)
    filter_upwards [hlo, hj.eventually_ge_atTop m, eventually_ge_atTop (1:ℝ)]
      with R hR hj' h1
    obtain ⟨B,hb,hle,hb'⟩ := hR
    have hr := zero_lt_one.trans_le h1
    have hpow : 1 ≤ c * ((j R + 1:ℕ):ℝ) := by
      have ht := ((div_lt_iff₀ hc).mp hm).le
      rw [mul_comm]
      exact ht.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (hj'.trans (Nat.le_succ _))) hc.le)
    have hbR : B ≤ R ^ c := by
      by_contra! hgt
      have he := pow_lt_pow_left₀ hgt (Real.rpow_nonneg hr.le c) (Nat.succ_ne_zero (j R))
      rw [← Real.rpow_mul_natCast hr.le] at he
      have h := Real.rpow_le_rpow_of_exponent_le h1 hpow
      rw [Real.rpow_one] at h
      exact (hle.trans h).not_gt he
    exact hb'.trans (mul_le_mul_of_nonneg_right hbR (by positivity))
  have hN : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  constructor
  · intro c hc
    refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (half_pos hc))
    filter_upwards [hsmall (c/2) (half_pos hc), eventually_gt_atTop (0:ℝ)] with R h hr
    calc
      R ^ (c/2) ≤ R ^ (c/2) * (R ^ (c/2) * ((s R:ℝ)/R)) :=
        le_mul_of_one_le_right (by positivity) h
      _ = R ^ c * ((s R:ℝ)/R) := by rw [← mul_assoc, ← Real.rpow_add hr, add_halves]
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hN) hr.le)
          (by positivity)
  · intro c hc
    filter_upwards [hsmall (c/2) (half_pos hc),
      hzero.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℝ)] with R h h' hr
    constructor
    · rw [Real.rpow_sub hr,Real.rpow_one,div_le_iff₀ (by positivity),mul_comm]
      rw [← mul_div_assoc,le_div_iff₀ hr,one_mul] at h
      exact h
    · have ht := (div_lt_iff₀ hr).mp h'
      push_cast at ht
      rw [one_mul] at ht
      exact (le_mul_of_one_le_left (Nat.cast_nonneg _) hN).trans ht.le

end WeakExchange.Balanced
