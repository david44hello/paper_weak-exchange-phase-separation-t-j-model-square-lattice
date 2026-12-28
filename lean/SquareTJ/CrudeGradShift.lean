-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradFar
public import SquareTJ.Crude55Prob
import Mathlib

/-!
# The layer next to the surface, estimated with the shift alone (`CrudeGradShift`)

If a site outside of the snapped surface has a distance of at most `m` from it, then one of its
coordinates is close to a plane of the shifted grid. This event does not depend on the partition.
So its probability for the shift can be taken first, and the mean over the partition afterwards.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

variable {L : ℕ} [NeZero L]

/-- One coordinate of `x` is within `m` of a plane of the shifted grid. -/
def nearPlane (q m : ℕ) (x : Sites .d2 L) (τ : ShiftDraw .d2 q) : Prop :=
  ∃ i : Fin Dim.d2.toNat, ∃ w ∈ cornerTorusGrid .d2 L q i,
    (x i + ((m : ℕ) : ZMod L) - (w + ((τ i).val : ZMod L))).val < 2 * m

open Classical in
/-- The probability of this event for the quartic shift. -/
lemma nearPlane_prob {q m : ℕ} (hq : 2 ≤ q) (hqL : q ∣ L) (hm : 1 ≤ m) (hmq : 8 * m ≤ q)
    (x : Sites .d2 L) :
    (shiftProdLaw (quarticShiftWeights_valid 2 hq)).mean
      (fun τ => if nearPlane q m x τ then (1 : ℝ) else 0) ≤ 24 * m / q := by
  have hq0 : 0 < q := by omega
  have hqL' : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hqL
  have hw := quarticShiftWeights_valid 2 hq
  have hG := cornerTorusGrid_isTorusGrid .d2 hqL
  let E (i : Fin 2) (k : Fin q) : ℝ := if ∃ w ∈ cornerTorusGrid .d2 L q i,
    (x i + ((m : ℕ) : ZMod L) - (w + (k.val : ZMod L))).val < 2 * m then 1 else 0
  have hE (i : Fin 2) (k : Fin q) : 0 ≤ E i k := by
    simp only [E]; split_ifs <;> norm_num
  have hpt (τ : ShiftDraw .d2 q) :
      (if nearPlane q m x τ then (1 : ℝ) else 0) ≤ ∑ i : Fin 2, E i (τ i) := by
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun j _ => hE j (τ j))
        (Finset.mem_univ i))
      exact (ite_eq_left hi).symm
    · exact Finset.sum_nonneg fun i _ => hE i (τ i)
  refine ((shiftProdLaw hw).mean_le fun τ _ => hpt τ).trans ?_
  rw [(shiftProdLaw hw).mean_sum Finset.univ fun i τ => E i (τ i)]
  have hone (i : Fin 2) : (shiftProdLaw hw).mean (fun τ => E i (τ i)) ≤ 6 * 2 * m / q := by
    rw [shiftProdLaw_mean_coord hw i (E i)]
    exact shift_near_plane_prob_le hq0 hqL' hm (by omega : q ≤ 2 * q) hmq (hG i)
      (hw.nonneg i) (hw.le_bound i) (x i + ((m : ℕ) : ZMod L))
  refine (Finset.sum_le_sum fun i _ => hone i).trans (le_of_eq ?_)
  rw [Fin.sum_univ_two]
  ring

/-- A number close to `0` on the circle, shifted by `m`. -/
lemma val_shift_lt {m r : ℕ} (hrm : r < m) (hmL : 2 * m ≤ L) {u v : ZMod L}
    (h : CellSurface.coordDist u v ≤ r) : (u + ((m : ℕ) : ZMod L) - v).val < 2 * m := by
  unfold CellSurface.coordDist at h
  have hm0 : m < L := by omega
  rcases min_le_iff.mp h with h1 | h1
  · have e : u + ((m : ℕ) : ZMod L) - v = (((u - v).val + m : ℕ) : ZMod L) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]; ring
    rw [e, ZMod.val_natCast_of_lt (by omega)]
    omega
  · have hv := ZMod.val_lt (u - v)
    have e : u + ((m : ℕ) : ZMod L) - v = ((m - (L - (u - v).val) : ℕ) : ZMod L) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hv.le, ZMod.natCast_self, ZMod.natCast_zmod_val]
      ring
    rw [e, ZMod.val_natCast_of_lt (by omega)]
    omega

/-- A site near the snapped surface is near a plane of the shifted grid, for every partition. -/
theorem nearPlane_of_dist {q p l m : ℕ} (hp : CellParams L p l) (h2l : 2 * l ≤ L) (hL : 2 ≤ L)
    (hqL : q ∣ L) {S_O : Finset (Sites .d2 L)} (hS : S_O ⊆ corners .d2 L q)
    (s : Draw L q p l) {x : Sites .d2 L}
    (hx : x ∉ surf p l (S_O.biUnion (cube q)) s)
    (hne : (surf p l (S_O.biUnion (cube q)) s).Nonempty)
    (hr : Whitney.torusDist (surf p l (S_O.biUnion (cube q)) s) x + 6 * l + 1 < m)
    (hmL : 2 * m ≤ L) : nearPlane q m x s.1 := by
  set O := S_O.biUnion (cube q) with hO
  set v : Sites .d2 L := shiftSite s.1
  obtain ⟨z, hz, hxz⟩ := Whitney.exists_mem_torusDist hne x
  obtain ⟨a, haO, haz⟩ := snappedBoundary_approx_in hp hz
  obtain ⟨b, hbO, hbx⟩ := snappedBoundary_approx_out hp h2l hx
  have hl1 := hp.l_pos
  have ha : a + v ∈ shiftRegion O v := mem_shiftRegion.mpr (by rwa [add_sub_cancel_right])
  have hb : b + v ∉ shiftRegion O v := fun h => hbO (by
    have := mem_shiftRegion.mp h
    rwa [add_sub_cancel_right] at this)
  -- a site of the rim of the shifted set close to `x`
  have hb' : b + v ∈ (shiftRegion O v)ᶜ := Finset.mem_compl.mpr hb
  have ha' : a + v ∉ (shiftRegion O v)ᶜ := fun h => Finset.mem_compl.mp h ha
  obtain ⟨w, hw, hbw⟩ := exists_mem_rim_le_torusMaxDist hL hb' ha'
  obtain ⟨e, he, hew⟩ := Finset.mem_image.mp hw
  obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp he
  obtain ⟨he1, he2⟩ := Finset.mem_product.mp hprod
  subst hew
  have t1 := CellSurface.torusMaxDist_triangle' x z (a + v)
  have t2 := CellSurface.torusMaxDist_triangle' (b + v) x (a + v)
  have t3 := CellSurface.torusMaxDist_triangle' x (b + v) e.1
  rw [CellSurface.torusMaxDist_comm' (b + v) x] at t2
  have haz' : torusMaxDist z (a + v) < 2 * l := haz
  have hbx' : torusMaxDist x (b + v) < 2 * l := hbx
  have hxe : torusMaxDist x e.1 ≤ Whitney.torusDist (surf p l O s) x + 6 * l := by omega
  have hG := cornerTorusGrid_isTorusGrid .d2 hqL
  have hgrid := cornerTorusGrid_isGridUnion .d2 hqL hS
  -- a site `y` such that the bond from `y` to `y + e_j` leaves the shifted set
  have key (j : Fin Dim.d2.toNat) (y : Sites .d2 L)
      (hy : ¬ (y ∈ shiftRegion O v ↔ y + Pi.single j 1 ∈ shiftRegion O v))
      (hd : CellSurface.coordDist (x j) (y j + 1) ≤
        Whitney.torusDist (surf p l O s) x + 6 * l + 1) : nearPlane q m x s.1 := by
    have hy' : ¬ (y - v ∈ O ↔ y - v + Pi.single j 1 ∈ O) := by
      rw [mem_shiftRegion, mem_shiftRegion] at hy
      rwa [show y - v + Pi.single j 1 = y + Pi.single j 1 - v by abel]
    have hcube : y - v ∈ cube 1 (y - v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by simp⟩
    have hpl : (y - v) j ∈ planes .d2 O (cube 1 (y - v)) j :=
      Finset.mem_image.mpr ⟨y - v, Finset.mem_filter.mpr ⟨hcube, hy'⟩, rfl⟩
    have hmem := planes_image_add_one_subset (fun i => (hG i).nonempty) hgrid 1 (y - v) j
      (Finset.mem_image_of_mem (· + 1) hpl)
    refine ⟨j, (y - v) j + 1, (Finset.mem_inter.mp hmem).1, ?_⟩
    have e : (y - v) j + 1 + (((s.1 j).val : ℕ) : ZMod L) = y j + 1 := by
      change y j - (((s.1 j).val : ℕ) : ZMod L) + 1 + (((s.1 j).val : ℕ) : ZMod L) = y j + 1
      ring
    rw [e]
    exact val_shift_lt (by omega) hmL hd
  have he1' : e.1 ∉ shiftRegion O v := Finset.mem_compl.mp he1
  have he2' : e.2 ∈ shiftRegion O v := by
    by_contra h
    exact Finset.mem_compl.mp he2 (Finset.mem_compl.mpr h)
  have hcoord (j : Fin Dim.d2.toNat) : CellSurface.coordDist (x j) (e.1 j) ≤
      Whitney.torusDist (surf p l O s) x + 6 * l :=
    (CellSurface.coordDist_le_torusMaxDist x e.1 j).trans hxe
  obtain ⟨-, j, hj | hj⟩ := hadj
  · refine key j e.1 (fun h => he1' (h.mpr (by rw [← hj]; exact he2'))) ?_
    have h1 := CellSurface.coordDist_triangle (x j) (e.1 j) (e.1 j + 1)
    have h2 : CellSurface.coordDist (e.1 j) (e.1 j + 1) ≤ 1 := by
      have h3 := NearSurface.coordDist_add_nat_le (e.1 j) 1
      rw [Nat.cast_one] at h3
      exact h3
    have h4 := hcoord j
    omega
  · refine key j e.2 (fun h => he1' (by rw [hj]; exact h.mp he2')) ?_
    have h1 : e.2 j + 1 = e.1 j := by
      rw [hj]; simp
    rw [h1]
    have h4 := hcoord j
    omega

end SquareTJ.CrudeGrad
