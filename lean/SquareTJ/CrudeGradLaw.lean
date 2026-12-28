-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55Cut
public import SquareTJ.Crude55Prob
public import WeakExchange.CellSurfacePlacement
public import WeakExchange.CrudeApplyLaw
import Mathlib

/-!
# The law of the surface and the partition in the form of the path estimates (`CrudeGradLaw`)

The random partition `PartDraw` and the partition of the modules `CrudeApply*` are the same object.
So the probabilities of a layer and of a wall bond, the spacing of the walls and the sizes of the
cells carry over to `partCellOf` and `section8JointLaw2D`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

variable {L : ℕ} [NeZero L] {p l : ℕ} [NeZero p]

omit [NeZero L] [NeZero p] in
lemma valid (hp : CellParams L p l) : Geometry.ValidCellParams L p l :=
  validCellParams_iff_cellParams.mpr hp

omit [NeZero p] in
lemma mem_cell_iff' (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) (x : Sites .d2 L) :
    x ∈ Geometry.cell L p l P J ↔ x ∈ partCell P J := by
  rw [Geometry.mem_cell_iff, mem_partCell_iff]
  exact Iff.rfl

omit [NeZero p] in
lemma cell_eq' (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) :
    Geometry.cell L p l P J = partCell P J := Finset.ext fun x => mem_cell_iff' P J x

omit [NeZero p] in
lemma inside_eq {q : ℕ} (O : Region .d2 L) (s : Draw L q p l) :
    CrudeApply.inside (d := .d2) O s = surf p l O s := by
  refine Finset.ext fun x => ?_
  have hl : x ∈ CrudeApply.inside (d := .d2) O s ↔ ∃ J : CellIndex .d2 p,
      Geometry.cellCorner L p l s.2 J ∈ Geometry.shiftSet O (Geometry.shiftToSite s.1) ∧
        x ∈ Geometry.cell L p l s.2 J := by
    simp only [CrudeApply.inside, Geometry.snappedSurface, Geometry.snapCells, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and]
  have hr : x ∈ surf p l O s ↔ ∃ J : CellIndex .d2 p,
      partCorner s.2 J ∈ shiftRegion O (shiftSite s.1) ∧ x ∈ partCell s.2 J := by
    simp only [surf, snappedBoundary, snapRegion, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hl, hr]
  exact exists_congr fun J => and_congr Iff.rfl (mem_cell_iff' s.2 J x)

lemma box_eq (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l)
    (x : Sites .d2 L) :
    CrudeApply.boxAt (d := .d2) (valid hp) P x = partCell P (partCellOf P x) := by
  rw [← cell_eq']
  exact (CrudeApply.boxAt_eq (valid hp) P x _).mpr
    ((mem_cell_iff' P _ x).mpr (mem_partCell_partCellOf hp h2l P x))

lemma cellOf_eq (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l)
    (x y : Sites .d2 L) :
    partCellOf P x = partCellOf P y ↔
      CrudeApply.boxAt (d := .d2) (valid hp) P x = CrudeApply.boxAt (d := .d2) (valid hp) P y := by
  constructor
  · intro h
    rw [box_eq hp h2l, box_eq hp h2l, h]
  · intro h
    rw [box_eq hp h2l, box_eq hp h2l] at h
    have hx : x ∈ partCell P (partCellOf P y) := h ▸ mem_partCell_partCellOf hp h2l P x
    exact (partCellOf_eq_iff hp h2l P x _).mpr hx

lemma cross_iff' (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l)
    (x y : Sites .d2 L) :
    CrudeApply.cross (partCellOf P) x y ↔
      CrudeApply.cross (CrudeApply.boxAt (d := .d2) (valid hp) P) x y :=
  not_congr (cellOf_eq hp h2l P x y)

/-- The cells of a draw have the sizes that the path estimates need. -/
theorem partition (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l)
    (A : Finset (CellIndex .d2 p)) : Wall.IsCellPartition .d2 l (partCellOf P) A := by
  have h := CrudeApply.partition (d := .d2) (valid hp) P h2l Finset.univ
  have he (x : Sites .d2 L) : Wall.cellOf (partCellOf P) (partCellOf P x) =
      Wall.cellOf (CrudeApply.boxAt (d := .d2) (valid hp) P)
        (CrudeApply.boxAt (d := .d2) (valid hp) P x) := by
    ext y
    simp only [Wall.cellOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact cellOf_eq hp h2l P y x
  refine ⟨fun x _ => ?_, fun x _ => ?_, fun x y _ hxy => ?_⟩
  · rw [he]; exact h.card_lo x (Finset.mem_univ _)
  · rw [he]; exact h.card_hi x (Finset.mem_univ _)
  · exact h.diam_le x y (Finset.mem_univ _) ((cellOf_eq hp h2l P x y).mp hxy)

theorem spacing (hp : CellParams L p l) (h2l : 2 * l < L) (P : PartDraw .d2 L p l) :
    Paths.HasWallSpacing l (CrudeApply.cross (partCellOf P)) := by
  intro z z' j a b hab hb hw₁ hw₂
  exact CrudeApply.spacing (d := .d2) (valid hp) P h2l z z' j hab hb
    ((cross_iff' hp h2l.le P _ _).mp hw₁) ((cross_iff' hp h2l.le P _ _).mp hw₂)

/-- The sites outside of an adapted set are those of the exterior cells. -/
lemma mem_ext_iff (hp : CellParams L p l) (h2l : 2 * l ≤ L) {P : PartDraw .d2 L p l}
    {I : Region .d2 L} (hI : CellAdapted P I) (x : Sites .d2 L) :
    x ∈ Iᶜ ↔ partCellOf P x ∈ partExtCells P I := by
  have hx := mem_partCell_partCellOf hp h2l P x
  simp only [partExtCells, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact (hI _).resolve_left fun hsub => Finset.mem_compl.mp h (hsub hx)
  · exact fun h => h hx

/-- The probabilities of Section 8.1 of [J] for the joint law of Proposition 5.5. -/
theorem cell_law {R : ℝ} (hR : 0 < R) {q : ℕ} (hq : 2 ≤ q) (hp : CellParams L p l) (hqL : q ∣ L)
    (hlq : 8 * l ≤ q) {S_O : Finset (Sites .d2 L)} (hS : S_O ⊆ corners .d2 L q) :
    Crude.SurfaceCellLaw .d2 (section8JointLaw2D hq p l) (surf p l (S_O.biUnion (cube q)))
      (fun s => CrudeApply.cross (partCellOf s.2)) (CrudeApply.geoConst .d2 2)
      ((q : ℝ) / R) R l := by
  have hq0 : 0 < q := by omega
  have hqL' : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hqL
  have h2l : 2 * l ≤ L := by omega
  have h := CrudeApply.cell_law (d := .d2) (L := L) (m := p) (l := l) hR hq0 hqL' (valid hp)
    (Geometry.cornerPlaneGrid_hasMinGap hq0 hqL) (by omega : q ≤ 2 * q) hlq
    (Geometry.cornerPlaneGrid_isBoxUnion .d2 hq0 hqL hS) (quarticIsBoundedShiftLaw 2 hq)
  have hmean (g : Draw L q p l → ℝ) :
      (CrudeApply.draw (d := .d2) L p l (quarticIsBoundedShiftLaw 2 hq)).mean g =
        (section8JointLaw2D hq p l).mean g := rfl
  refine ⟨h.C_geo_nonneg, fun _ _ _ _ he => Ne.symm he, fun x r hr => ?_, fun x y ha r hr => ?_⟩
  · have ht := h.layer_prob x r hr
    rw [hmean] at ht
    simpa only [inside_eq] using ht
  · have ht := h.wall_prob x y ha r hr
    rw [hmean] at ht
    simp only [inside_eq] at ht
    refine le_trans (le_of_eq ?_) ht
    refine congrArg _ (funext fun s => ?_)
    exact if_congr (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      cross_iff' hp h2l s.2 x y) rfl rfl

end SquareTJ.CrudeGrad
