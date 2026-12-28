-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Transfer
import Mathlib

/-! # Uniform torus cutoff error as the period tends to infinity -/
@[expose] public section
noncomputable section
namespace WeakExchange.Pair
open Filter Topology HubbardCoexistence

/-- Round the face width R√(L/R) outwards and allow an extra site for
the choice of a boundary plane. -/
def thickness (R : ℝ) (L : ℕ) := ⌈Real.sqrt R * Real.sqrt L⌉₊ + 1

lemma thickness_small {R : ℝ} (hr : 0 < R) :
    Tendsto (fun L : ℕ => (thickness R L : ℝ) / L) atTop (𝓝 0) := by
  have hL : Tendsto (fun L : ℕ => (L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu := ((Real.tendsto_sqrt_atTop.comp hL).inv_tendsto_atTop.const_mul
    (Real.sqrt R)).add (hL.inv_tendsto_atTop.const_mul 2)
  simp only [mul_zero, add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun L => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with L h
  have hl : 0 < (L:ℝ) := by exact_mod_cast h
  have hroot := Real.sqrt_pos.mpr hl
  have hh := Nat.ceil_lt_add_one (show 0 ≤ Real.sqrt R * Real.sqrt L by positivity)
  have hid : (Real.sqrt L)⁻¹ = Real.sqrt L / (L:ℝ) := by
    rw [eq_div_iff hl.ne']
    calc
      _ = (Real.sqrt L)⁻¹ * (Real.sqrt L) ^ 2 := by rw [Real.sq_sqrt hl.le]
      _ = _ := by field_simp
  change (thickness R L : ℝ) / L ≤ Real.sqrt R * (Real.sqrt L)⁻¹ + 2 * (L:ℝ)⁻¹
  rw [hid, ← mul_div_assoc, ← div_eq_mul_inv, ← add_div]
  apply div_le_div_of_nonneg_right _ hl.le
  unfold thickness
  push_cast
  linarith

def seamRatio (d : Dim) (R μ : ℝ) (L : ℕ) :=
  (seamCost d R μ * d.toNat * 2 * R ^ d.toNat) * ((thickness R L:ℝ) / L)

lemma seamRatio_zero (d : Dim) {R : ℝ} (hr : 0 < R) (μ : ℝ) :
    Tendsto (seamRatio d R μ) atTop (𝓝 0) := by
  have h := (thickness_small hr).const_mul (seamCost d R μ * d.toNat * 2 * R ^ d.toNat)
  rw [mul_zero] at h
  exact h

lemma seam_card_bound (d : Dim) {L : ℕ} [NeZero L] {R μ : ℝ} (hr : 0 < R) (hm : 0 ≤ μ) :
    seamCost d R μ * (strip d L (thickness R L)).card ≤
      seamRatio d R μ L * ((torusSites d L:ℝ) / R ^ d.toNat) := by
  have hl : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hc : 0 ≤ seamCost d R μ := by unfold seamCost; positivity
  have hb := mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr (strip_card d L (thickness R L))) hc
  refine hb.trans (le_of_eq ?_)
  unfold seamRatio torusSites
  push_cast
  cases d <;> norm_num [Dim.toNat] <;> field_simp

/-- Translate the scalar profile before acting on the state. -/
def translateCut {d : Dim} {L : ℕ} [NeZero L] (p : Pair d L) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1) (t : Sites d L) : Pair d L :=
  p.truncate (fun x => u (x-t)) (fun _ => hu _)

/-- The torus estimate of Section 4.1, for any profile whose deviation
from 1 is confined to the stated face strips. A fixed R and μ suffice.
The estimate holds before averaging in the translation. -/
theorem torus_transfer (d : Dim) {R μ : ℝ} (hr : 0 < R) (hm : 0 ≤ μ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (W : Window) (p : Pair d L)
      (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1),
      (∀ x, x ∉ strip d L (thickness R L) → u x = 1) →
      ∀ t : Sites d L, (p.translateCut u hu t).excess W R μ Finset.univ ≤
        p.excess W R μ Finset.univ + ε * ((torusSites d L : ℝ) / R ^ d.toNat) := by
  filter_upwards [(seamRatio_zero d hr μ).eventually (gt_mem_nhds he)] with L hl
  intro _ W p u hu hstrip t
  let T := strip d L (thickness R L)
  let S := T.image (fun x => x + t)
  have hs (x : Sites d L) (hx : x ∉ S) : u (x-t) = 1 :=
    hstrip _ (fun h => hx (Finset.mem_image.mpr ⟨x-t, h, sub_add_cancel _ _⟩))
  have hcost : 0 ≤ seamCost d R μ := by unfold seamCost; positivity
  have hb : seamCost d R μ * S.card ≤ seamCost d R μ * T.card :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr Finset.card_image_le) hcost
  exact (p.cutoff_excess (fun x => u (x-t)) (fun _ => hu _) S hs W hr hm).trans
    (add_le_add le_rfl ((hb.trans (seam_card_bound d hr hm)).trans
      (mul_le_mul_of_nonneg_right hl.le (by positivity))))

theorem torus_mean (d : Dim) {R μ : ℝ} (hr : 0 < R) (hm : 0 ≤ μ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (W : Window) (p : Pair d L)
      (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1),
      (∀ x, x ∉ strip d L (thickness R L) → u x = 1) →
      (∑ t : Sites d L, (p.translateCut u hu t).excess W R μ Finset.univ) / torusSites d L ≤
        p.excess W R μ Finset.univ + ε * ((torusSites d L : ℝ) / R ^ d.toNat) := by
  filter_upwards [torus_transfer d hr hm he] with L h
  intro _ W p u hu hs
  have hL := Nat.pos_of_ne_zero (NeZero.ne L)
  have hN : 0 < (torusSites d L:ℝ) := by unfold torusSites; positivity
  rw [div_le_iff₀ hN, mul_comm]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun t _ => h W p u hu hs t
  rw [Finset.sum_const, Finset.card_univ, Phys.card_site, nsmul_eq_mul] at hh
  exact hh

end WeakExchange.Pair
