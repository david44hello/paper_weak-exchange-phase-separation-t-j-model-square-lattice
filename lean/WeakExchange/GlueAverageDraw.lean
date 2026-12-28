-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExteriorMany
public import WeakExchange.CellSurfacePlacement
public import WeakExchange.JointSnapGap
public import WeakExchange.JointMarginalCost
import Mathlib

/-! # The two snapped surfaces with a shared shift and independent partitions -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open CellSurface WeakExchange.Geometry JointState

variable {d : Dim} {L q p l T : ℕ} [NeZero L]

abbrev Draw (d : Dim) (L q p l : ℕ) :=
  SurfaceSample d.toNat L q p l × PartSample d.toNat L p l

def draws (d : Dim) (L : ℕ) [NeZero L] {q : ℕ} (hq : 2 ≤ q) (p l : ℕ) :
    Law (Draw d L q p l) :=
  ((shiftLaw (quarticIsBoundedShiftLaw d.toNat hq)).withUniform
    (PartSample d.toNat L p l)).withUniform (PartSample d.toNat L p l)

def left (O : Region d L) (a : Draw d L q p l) : Region d L :=
  snappedSurface p l O (shiftToSite a.1.1) a.1.2

def right (T : ℕ) (O : Region d L) (a : Draw d L q p l) : Region d L :=
  secondSurface p l T O (shiftToSite a.1.1) a.2

lemma snapped_eq (O : Region d L) (v : Sites d L) (a : PartSample d.toNat L p l) :
    snappedSurface p l O v a = snappedBoundary p l O v a := by
  unfold snappedSurface snapCells snappedBoundary snapRegion
  refine Finset.biUnion_congr rfl fun j _ => ?_
  ext x
  rw [mem_cell_iff, mem_partCell_iff]
  rfl

lemma placement_eq (hq : 2 ≤ q) (p l : ℕ) (O : Region d L) :
    placement p l (quarticIsBoundedShiftLaw d.toNat hq) O = Exterior.law hq p l O := by
  unfold placement Exterior.law section8Law
  have hs : (fun a : SurfaceSample d.toNat L q p l =>
      snappedSurface p l O (shiftToSite a.1) a.2) =
      (fun a => snappedBoundary p l O (shiftSite a.1) a.2) :=
    funext fun a => snapped_eq O _ _
  rw [hs]
  rfl

lemma mean_left (hq : 2 ≤ q) (p l : ℕ) (O : Region d L) (f : Region d L → ℝ) :
    (draws d L hq p l).mean (fun a => f (left O a)) = (Exterior.law hq p l O).mean f := by
  rw [← placement_eq, placement, Law.mean_image, draws, Law.mean_withUniform]
  simp only [left, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by positivity : (Fintype.card (PartSample d.toNat L p l) : ℝ) ≠ 0)]

lemma mean_right (hq : 2 ≤ q) (p l T : ℕ) (O : Region d L) (f : Region d L → ℝ) :
    (draws d L hq p l).mean (fun a => f (right T O a)) =
      (secondPlacement p l T (quarticIsBoundedShiftLaw d.toNat hq) O).mean f := by
  rw [secondPlacement, Law.mean_image, draws, Law.mean_withUniform, Law.mean_withUniform,
    Law.mean_withUniform]
  simp only [right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by positivity : (Fintype.card (PartSample d.toNat L p l) : ℝ) ≠ 0)]

lemma disjoint (hp : CellParams L p l) (hl : 2*l ≤ T+1)
    (O : Region d L) (a : Draw d L q p l) : Disjoint (left O a) (right T O a) :=
  disjoint_snappedSurface_secondSurface (validCellParams_iff_cellParams.mpr hp) hl O _ _ _

lemma separated {R w : ℝ} (hp : CellParams L p l) (hR : 0 < R)
    (hg : 8*w*R + 4*R + 4*l ≤ T + (3:ℝ))
    {O : Region d L} {a : Draw d L q p l}
    (hi : (left O a).Nonempty) (hj : (right T O a).Nonempty) :
    Separated R w (left O a) (right T O a) :=
  snapped_separated (validCellParams_iff_cellParams.mpr hp) O _ _ _ hi hj hR hg

lemma volume_split (R : ℝ) {I Y : Region d L} (h : Disjoint I Y) :
    vol d R I + vol d R Y + vol d R (layer I Y) =
      vol d R (Finset.univ : Region d L) := by
  have ht : I.card + Y.card + (layer I Y).card = (Finset.univ : Region d L).card := by
    rw [add_assoc, add_comm Y.card, ← Finset.card_union_of_disjoint
      (disjoint_right_layer I Y).symm, ← compl_left_eq_layer_union h]
    simp
  simp only [vol, ← add_div, ← Nat.cast_add, ht]

lemma outer_disjoint (T : ℕ) (O : Region d L) : Disjoint O (outerSet T O) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have h := (Finset.mem_filter.mp hy).2 x hx
  rw [Geometry.torusMaxDist_self] at h
  omega

/-- Removing the snapping by expectation gives the exact layer volume,
including for the empty and full input regions. -/
theorem mean_layer (hq : 2 ≤ q) (hp : CellParams L p l) (hl : 2*l ≤ T+1)
    (R : ℝ) (O : Region d L) :
    (draws d L hq p l).mean (fun a => vol d R (layer (left O a) (right T O a))) =
      vol d R (layer O (outerSet T O)) := by
  have he := congrArg (draws d L hq p l).mean (funext fun a : Draw d L q p l =>
    volume_split R (disjoint hp hl O a))
  have hv := validCellParams_iff_cellParams.mpr hp
  rw [Law.mean_add, Law.mean_add, mean_left, mean_right, Law.mean_const, ← placement_eq,
    secondPlacement_eq_placement_outerSet, placement_volume R hv, placement_volume R hv] at he
  exact add_left_cancel (he.trans (volume_split R (outer_disjoint T O)).symm)

end WeakExchange.GlueAverage
