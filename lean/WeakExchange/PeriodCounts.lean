-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PeriodEvent
import Mathlib

/-! # Uniform frequency of translations leaving a neighborhood unchanged -/

@[expose] public section
noncomputable section
namespace WeakExchange.Period
open HubbardCoexistence HubbardFerro HubbardSurface ShiftBounds Filter Topology

variable {d : Dim} {L q : ℕ} [NeZero L] {R w : ℝ}

lemma thicken_count (A : Finset (Sites d L)) {r : ℝ} (hr : 0 ≤ r) :
    (thicken d r A).card ≤ A.card * (shifts d r).card := by
  let f := fun z : Sites d L × Lattice d => foldSite z.1 z.2
  have hs : thicken d r A ⊆ (A ×ˢ shifts d r).image f := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := (Finset.mem_filter.mp hx).2
    let k : Lattice d := fun i => windowCoord (x i - y i)
    have hk : k ∈ shifts d r := by
      refine (Tails.mem_shifts_iff hr).mpr fun i => ?_
      rw [show k i = windowCoord (x i - y i) from rfl,natAbs_windowCoord_eq]
      exact (Nat.cast_le.mpr (Finset.le_sup
        (f := fun j => min (x j-y j).val (L-(x j-y j).val)) (Finset.mem_univ i))).trans hxy
    refine Finset.mem_image.mpr ⟨(y,k),Finset.mem_product.mpr ⟨hy,hk⟩,?_⟩
    ext i
    simp [f,foldSite,k,windowCoord_cast_zmod]
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans_eq (Finset.card_product _ _))

lemma badShifts_count (hR : 0 < R) (hw : 0 ≤ w) (hq : 0 < q) (hL : 3*q ≤ L)
    (a : Sites d L) (u : Sites d L → ℝ)
    (hu : ∀ x ∉ Pair.strip d L (Pair.thickness R L), u x = 1) :
    ((goodShifts d R w q u a)ᶜ).card ≤
      ((3*q)^d.toNat * (shifts d (50*w*R)).card) *
        (d.toNat * (2*Pair.thickness R L * L^(d.toNat-1))) := by
  let Y := protectedBox d R w q a
  let Z := Pair.strip d L (Pair.thickness R L)
  have hs : (goodShifts d R w q u a)ᶜ ⊆
      (Y ×ˢ Z).image (fun p => p.1 - p.2) := by
    intro t ht
    have hh : ¬ ∀ x ∈ Y, u (x-t) = 1 :=
      fun h => Finset.mem_compl.mp ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    push Not at hh
    obtain ⟨x,hx,h⟩ := hh
    have hz : x-t ∈ Z := Classical.byContradiction fun he => h (hu _ he)
    exact Finset.mem_image.mpr ⟨(x,x-t),Finset.mem_product.mpr ⟨hx,hz⟩,sub_sub_cancel _ _⟩
  have hy : Y.card ≤ (3*q)^d.toNat * (shifts d (50*w*R)).card := by
    refine (thicken_count (threeCube d L q a) (by positivity : 0 ≤ 50*w*R)).trans_eq ?_
    rw [threeCube_eq_cube hq hL,cube_card _ hL]
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product]
  exact Nat.mul_le_mul hy (Pair.strip_card _ _ _)

/-- Fixing R,w and the grid side, the loss can be made as small as
desired uniformly in the corner and in the cutoff on the face strips. -/
theorem goodShifts_large (d : Dim) (hR : 0 < R) (hw : 0 ≤ w) (hq : 0 < q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (u : Sites d L → ℝ),
      (∀ x ∉ Pair.strip d L (Pair.thickness R L), u x = 1) →
      ∀ a : Sites d L, (((goodShifts d R w q u a)ᶜ).card:ℝ) ≤ ε * (torusSites d L:ℝ) := by
  let M := ((((3*q)^d.toNat * (shifts d (50*w*R)).card):ℕ):ℝ) * d.toNat * 2
  have ht := (Pair.thickness_small hR).const_mul M
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop (3*q),ht.eventually (gt_mem_nhds hε)] with L hL h
  intro _ u hu a
  refine (Nat.cast_le.mpr (badShifts_count hR hw hq hL a u hu)).trans ?_
  have hl : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have he := mul_le_mul_of_nonneg_right h.le
    (show 0 ≤ (torusSites d L:ℝ) by positivity)
  refine le_trans (le_of_eq ?_) he
  unfold M torusSites
  push_cast
  cases d <;> norm_num [Dim.toNat] <;> field_simp

lemma thickness_large (hR : 0 < R) (r : ℝ) :
    ∀ᶠ L : ℕ in atTop, r ≤ (Pair.thickness R L:ℝ) := by
  have h := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
    (Real.sqrt_pos.mpr hR)
  filter_upwards [h.eventually (eventually_ge_atTop r)] with L hl
  unfold Pair.thickness
  push_cast
  change r ≤ Real.sqrt R * Real.sqrt L at hl
  exact hl.trans ((Nat.le_ceil _).trans (by linarith))

end WeakExchange.Period
