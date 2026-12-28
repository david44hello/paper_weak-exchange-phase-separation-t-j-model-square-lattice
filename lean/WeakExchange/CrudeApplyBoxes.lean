-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApply
public import WeakExchange.Placement
public import WeakExchange.JointSnapped
import Mathlib

/-! # The first snapped exterior, with cells indexed by their actual sets -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney WeakExchange.Geometry
open scoped ComplexConjugate

variable {d : Dim} {L kc l : ℕ} [NeZero L] {ς : ℝ} {I : Region d L}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]


variable {m q h : ℕ} (hp : ValidCellParams L m l)

lemma coord_cover (u : CoordSample L m l) (x : ZMod L) (hp : ValidCellParams L m l) :
    ∃ j, x ∈ coordCell L m l u j := by
  have hx : x ∈ Finset.univ.biUnion (coordCell L m l u) := by
    rw [biUnion_coordCell hp]; exact Finset.mem_univ _
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
  exact ⟨j,hj⟩

def idx (hp : ValidCellParams L m l) (u : CoordSample L m l) (x : ZMod L) :=
  (coord_cover u x hp).choose

lemma idx_eq (u : CoordSample L m l) (x : ZMod L) (j : Fin m) :
    idx hp u x = j ↔ x ∈ coordCell L m l u j := by
  have hx : x ∈ coordCell L m l u (idx hp u x) := (coord_cover u x hp).choose_spec
  refine ⟨fun he => he ▸ hx,fun hj => Classical.byContradiction fun hn => ?_⟩
  exact Finset.disjoint_left.mp (coordCell_pairwiseDisjoint hp u
    (Finset.mem_univ _) (Finset.mem_univ _) hn) hx hj

lemma cyclic (hL : 2*l < L) (u : CoordSample L m l) :
    Paths.IsCyclicIntervalPartition l (idx hp u) := by
  intro x y _
  let j := idx hp u x
  obtain ⟨hlo,hhi⟩ := coordLen_bounds hp u.1 j
  have hlen := hhi.trans_lt hL
  refine ⟨_,coordEnd L m l u j,hlo,hlen,fun z => ?_⟩
  rw [idx_eq, Paths.mem_interval1D_iff hlen.le, coordCell, mem_torusIco]

variable (u : PartSample d.toNat L m l)

def boxAt (hp : ValidCellParams L m l) (u : PartSample d.toNat L m l)
    (x : Sites d L) : Region d L :=
  Geometry.cell L m l u (fun i => idx hp (u i) (x i))

lemma boxAt_eq (x : Sites d L) (j : CellIdx d.toNat m) :
    boxAt hp u x = Geometry.cell L m l u j ↔ x ∈ Geometry.cell L m l u j := by
  constructor
  · intro he
    rw [← he]
    exact (mem_cell_iff ..).mpr fun i => (idx_eq hp _ _ _).mp rfl
  · intro hx
    have he : (fun i => idx hp (u i) (x i)) = j :=
      funext fun i => (idx_eq hp _ _ _).mpr ((mem_cell_iff ..).mp hx i)
    rw [boxAt, he]

lemma cellOf_boxAt (x : Sites d L) : Wall.cellOf (boxAt hp u) (boxAt hp u x) = boxAt hp u x := by
  ext y
  simp only [Wall.cellOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact boxAt_eq hp u y _

theorem spacing (hL : 2*l < L) : Paths.HasWallSpacing l (cross (boxAt hp u)) := by
  have ht := Paths.product_interval_hasWallSpacing (fun i => idx hp (u i))
    (fun i => cyclic hp hL (u i))
  intro x y i a b ha hb hm hn
  exact ht x y i ha hb (fun he => hm (congrArg (Geometry.cell L m l u) he))
    (fun he => hn (congrArg (Geometry.cell L m l u) he))

private lemma boxAt_cube (x : Sites d L) :
    boxAt hp u x ⊆ cube (2*l)
      (Geometry.cellCorner L m l u (fun i => idx hp (u i) (x i))) := by
  intro y hy
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => ?_⟩
  have h := (mem_cell_iff ..).mp hy i
  exact (mem_torusIco.mp h).trans_le (coordLen_bounds hp _ _).2

theorem partition (hL : 2*l ≤ L) (A : Finset (Region d L)) :
    IsCellPartition d l (boxAt hp u) A where
  card_lo x _ := by
    rw [cellOf_boxAt]; exact (card_cell_bounds hp u _).1
  card_hi x _ := by
    rw [cellOf_boxAt]; exact (card_cell_bounds hp u _).2
  diam_le x y _ he := by
    have hx : x ∈ boxAt hp u x := (boxAt_eq hp u x _).mp rfl
    have hy : y ∈ boxAt hp u x := (boxAt_eq hp u y _).mp he.symm
    exact (torusMaxDist_lt_of_mem_cube (by have := hp.l_pos; omega) hL
      (boxAt_cube hp u x hx) (boxAt_cube hp u x hy)).le

abbrev Sample (d : Dim) (L q m l : ℕ) := SurfaceSample d.toNat L q m l

variable (O : Region d L) (a : Sample d L q m l)

def inside (O : Region d L) (a : Sample d L q m l) : Region d L :=
  snappedSurface m l O (shiftToSite a.1) a.2

def boxes (O : Region d L) (a : Sample d L q m l) : Finset (Region d L) :=
  (Finset.univ.filter fun j => Geometry.cellCorner L m l a.2 j ∈ shiftSet Oᶜ (shiftToSite a.1)).image
    (Geometry.cell L m l a.2)

lemma exterior (x : Sites d L) :
    x ∈ (inside O a)ᶜ ↔ boxAt hp a.2 x ∈ boxes O a := by
  rw [inside, compl_snappedSurface hp]
  unfold snappedSurface snapCells boxes
  simp only [Finset.mem_biUnion, Finset.mem_image]
  exact exists_congr fun j => and_congr_right fun _ => (boxAt_eq hp a.2 x j).symm.trans eq_comm

lemma boxes_disjoint (hp : ValidCellParams L m l) :
    (boxes O a : Set (Region d L)).PairwiseDisjoint id := by
  intro D hD E hE hn
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hD
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hE
  exact cell_pairwiseDisjoint hp _ (Finset.mem_univ _) (Finset.mem_univ _)
    (fun he => hn (by rw [he]))

lemma boxes_size (hp : ValidCellParams L m l) :
    ∀ D ∈ boxes O a, l ^ d.toNat ≤ D.card := by
  intro D hD
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hD
  exact (card_cell_bounds hp _ j).1

lemma side_index (hi : (inside O a).Nonempty) (x : ↥(inside O a)ᶜ) :
    let B := JointState.ExteriorBoxes.snapped hp O (shiftToSite a.1) a.2 hi
    (B.index x).val = boxAt hp a.2 x.val := by
  intro B
  have hx := (B.covers x).choose_spec
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp
    (show (B.index x).val ∈ boxes O a from (B.index x).property)
  have hx' : x.val ∈ (B.index x).val := hx
  rw [← hj] at hx' ⊢
  exact ((boxAt_eq hp _ _ _).mpr hx').symm

end WeakExchange.CrudeApply
