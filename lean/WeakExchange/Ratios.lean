-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Packing
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

/-! # Fractions of a large torus covered by two populations of cubes -/

/-- Number of disjoint L-cubes used in a torus of side M. -/
def boxCount (D L M : ℕ) := (M / L) ^ D

/-- Round one population down and fill the rest with the other type. -/
def firstCount (D L : ℕ) (t : ℝ) (M : ℕ) := ⌊t * (boxCount D L M : ℝ)⌋₊

lemma firstCount_le (D L M : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    firstCount D L t M ≤ boxCount D L M := by
  have hh := (Nat.floor_le (mul_nonneg ht.1 (Nat.cast_nonneg (boxCount D L M)))).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) ht.2)
  exact_mod_cast hh

lemma ratio_length {L : ℕ} (hl : 0 < L) :
    Tendsto (fun M : ℕ => ((M / L : ℕ) : ℝ) / M) atTop (𝓝 (1 / L : ℝ)) := by
  have hL : (0:ℝ) < L := by positivity
  rw [Metric.tendsto_nhds]
  intro ε he
  have ht : Tendsto (fun M : ℕ => (M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop (1 / ε)] with M hM
  have hm : (0:ℝ) < M := (show (0:ℝ) < 1 / ε by positivity).trans hM
  have hi : ((M / L : ℕ) : ℝ) * L ≤ M := by exact_mod_cast Nat.div_mul_le_self M L
  have hlo : (M:ℝ) < ((M / L : ℕ) + 1 : ℝ) * L := by
    exact_mod_cast Nat.lt_mul_div_succ M hl |>.trans_eq (Nat.mul_comm _ _)
  have hx := mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp hM) hL
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add]
  constructor <;> field_simp <;> nlinarith

lemma ratio_boxes (D : ℕ) {L : ℕ} (hl : 0 < L) :
    Tendsto (fun M : ℕ => (boxCount D L M : ℝ) / (M:ℝ)^D) atTop
      (𝓝 (1 / (L:ℝ)^D)) := by
  simpa only [boxCount, Nat.cast_pow, div_pow, one_pow] using (ratio_length hl).pow D

lemma ratio_first {D L : ℕ} (hd : 0 < D) (hl : 0 < L) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun M : ℕ => (firstCount D L t M : ℝ) / (M:ℝ)^D) atTop
      (𝓝 (t / (L:ℝ)^D)) := by
  have htop : Tendsto (fun M : ℕ => (M:ℝ)^D) atTop atTop :=
    (tendsto_pow_atTop hd.ne').comp tendsto_natCast_atTop_atTop
  have hup := (ratio_boxes D hl).const_mul t
  rw [← mul_div_assoc, mul_one] at hup
  have hlo := hup.sub htop.inv_tendsto_atTop
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with M hm
    change t * _ - ((M : ℝ)^D)⁻¹ ≤ _
    rw [← mul_div_assoc, ← one_div, ← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le)
      (by positivity)
  · refine Eventually.of_forall fun M => ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (Nat.floor_le (mul_nonneg ht (Nat.cast_nonneg _))) (by positivity)

lemma ratio_second {D L : ℕ} (hd : 0 < D) (hl : 0 < L) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun M : ℕ => ((boxCount D L M - firstCount D L t M : ℕ) : ℝ) / (M:ℝ)^D)
      atTop (𝓝 ((1-t) / (L:ℝ)^D)) := by
  have h := (ratio_boxes D hl).sub (ratio_first hd hl ht.1)
  rw [← sub_div] at h
  refine h.congr' (Eventually.of_forall fun M => ?_)
  dsimp only
  rw [Nat.cast_sub (firstCount_le D L M ht), sub_div]

end WeakExchange
