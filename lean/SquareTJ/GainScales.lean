-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Theorem31Coeff
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open Filter Topology

/-- Uniform logarithmic loss between the sizes of the cells and the first
scale in the window. Valid for arbitrary c₁ positive. -/
lemma log_power_small {p : ℝ} (hp : 0 < p) (n : ℕ) :
    Tendsto (fun R : ℝ => Real.log R ^ n / R ^ p) atTop (𝓝 0) := by
  by_cases hn : n = 0
  · subst n
    simp only [pow_zero,one_div]
    exact (tendsto_rpow_atTop hp).inv_tendsto_atTop
  have hn' : (0:ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have h := ((isLittleO_log_rpow_atTop (show 0 < p / n by positivity)).tendsto_div_nhds_zero).pow n
  rw [zero_pow hn] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  rw [div_pow, ← Real.rpow_mul_natCast (by linarith : 0 ≤ R),div_mul_cancel₀ _ hn'.ne']

lemma log_scale {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) (A : ℝ) (ha : 0 ≤ A) (n : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ l s : ℝ, 1 ≤ l → l ≤ R^(1-c) → R^(1-c/2) ≤ s →
      A * Real.log l ^ n * l ≤ ε * s := by
  have h0 := (log_power_small (show 0 < c/2 by positivity) n).const_mul A
  rw [mul_zero] at h0
  filter_upwards [eventually_ge_atTop (1:ℝ), h0.eventually (gt_mem_nhds he)]
    with R hR h
  intro l s hl hu hs
  have hr : 0 < R := by linarith
  have hlr : l ≤ R :=
    hu.trans ((Real.rpow_le_rpow_of_exponent_le hR (by linarith : 1-c ≤ 1)).trans_eq (Real.rpow_one _))
  have hlog : Real.log l ≤ Real.log R := Real.log_le_log (by linarith) hlr
  have hn := Real.log_nonneg hl
  have hn' := Real.log_nonneg hR
  have h1 : A * Real.log R ^ n ≤ ε * R ^ (c/2) := by
    rw [← div_le_iff₀ (by positivity),mul_div_assoc]
    exact le_of_lt h
  calc _ ≤ A * Real.log R ^ n * R ^ (1-c) := by gcongr
    _ ≤ ε * R^(c/2) * R^(1-c) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ε * R^(1-c/2) := by rw [mul_assoc,← Real.rpow_add hr]; ring_nf
    _ ≤ ε * s := mul_le_mul_of_nonneg_left hs he.le

def wallK (l : ℝ) : ℝ := (Real.log l)⁻¹ ^ 3

lemma large_sizes {c : ℝ} (hc : 0 < c) (A : ℝ) (ha : 0 ≤ A) (b : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ l s : ℝ, R^((1:ℝ)/3+c) ≤ l → l ≤ R^(1-c) → R^(1-c/2) ≤ s →
      b ≤ l ∧ 1 ≤ l ∧ 0 < wallK l ∧ wallK l ≤ 1/4 ∧ A*l ≤ s ∧ l ≤ R ∧ R ≤ l^3 := by
  have hm := tendsto_rpow_atTop (by linarith : (0:ℝ) < 1/3+c)
  have hl := Real.tendsto_log_atTop.comp hm
  filter_upwards [eventually_ge_atTop (1:ℝ),hm.eventually (eventually_ge_atTop b),
    hl.eventually (eventually_ge_atTop 2),log_scale hc one_pos A ha 0] with R hr hb ht hs
  intro l s h1 h2 h3
  have hr0 : 0 < R := by linarith
  have hl1 : 1 ≤ l := (Real.one_le_rpow hr (by linarith : (0:ℝ) ≤ 1/3+c)).trans h1
  have ht' : 2 ≤ Real.log l := ht.trans (Real.log_le_log (by positivity) h1)
  have htp : 0 < Real.log l := by linarith
  refine ⟨hb.trans h1,hl1,by unfold wallK; positivity,?_,?_,?_,?_⟩
  · unfold wallK
    rw [inv_pow,inv_eq_one_div,one_div_le_one_div (by positivity) (by norm_num : (0:ℝ) < 4)]
    exact le_trans (show (4:ℝ) ≤ 2^3 by norm_num) (pow_le_pow_left₀ (by norm_num) ht' 3)
  · simpa using hs l s hl1 h2 h3
  · exact h2.trans ((Real.rpow_le_rpow_of_exponent_le hr (by linarith : 1-c ≤ 1)).trans_eq (Real.rpow_one _))
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h1 3)
    rw [← Real.rpow_mul_natCast hr0.le]
    exact (Real.rpow_one R).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hr (by push_cast; linarith))

end SquareTJ.Large31
