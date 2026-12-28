-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted to translated rectangular partitions of variable side lengths.
module

public import WeakExchange.FlexMesh
public import HubbardPlane.Wall.Defs
import Mathlib

/-! # Coordinates on a translated rectangular mesh -/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31
open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt

variable [Mesh]

variable {L : ℕ} [NeZero L]

/-- The next cell in the direction `a`. -/
def nxtCell (l : ℕ) (I : T2 L) (a : Fin 2) : T2 L :=
  Function.update I a (if (I a).val + 1 < num l L then (((I a).val + 1 : ℕ) : ZMod L) else 0)

/-- The previous cell in the direction `a`. -/
def prvCell (l : ℕ) (I : T2 L) (a : Fin 2) : T2 L :=
  Function.update I a (if (I a).val = 0 then ((num l L - 1 : ℕ) : ZMod L) else (((I a).val - 1 : ℕ) : ZMod L))

/-- The coordinate of a site inside its cell. -/
def cellPos (l : ℕ) (v : T2 L) (a : Fin 2) (x : T2 L) : ℕ := (x a - v a).val - leftEnd l L a.val (cellIdx l v x a).val

/-- The site lies behind the plane in the middle of its cell. -/
def Behind (l : ℕ) (v : T2 L) (a : Fin 2) (x : T2 L) : Prop :=
  lenCell l L a.val (cellIdx l v x a).val / 2 < cellPos l v a x

open Classical in
/-- The cell on the left side of the wall that is nearest to `x` in the direction `a`. -/
def wallL (l : ℕ) (v : T2 L) (a : Fin 2) (x : T2 L) : T2 L :=
  if Behind l v a x then cellIdx l v x else prvCell l (cellIdx l v x) a

/-- The distance `ℓ` of the planes in the middle of the cell `I` and of the next one. -/
def gapLen (l : ℕ) (I : T2 L) (a : Fin 2) : ℕ :=
  lenCell l L a.val (I a).val - lenCell l L a.val (I a).val / 2 + lenCell l L a.val (nxtCell l I a a).val / 2

theorem lenCell_bounds (l L a i : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) :
    l ≤ lenCell l L a i ∧ lenCell l L a i ≤ 2*l :=
  Mesh.bound l L a i hl hL

theorem cellIdx_val_lt (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v x : T2 L) (a : Fin 2) :
    (cellIdx l v x a).val < num l L := by
  rw [idx_val l hl hL]
  exact Mesh.idx_lt l L _ _ hl hL (ZMod.val_lt _)

theorem cellPos_lt (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v x : T2 L) (a : Fin 2) :
    cellPos l v a x < lenCell l L a.val (cellIdx l v x a).val := by
  unfold cellPos
  have h := (Mesh.idx_iff l L a.val _ (x a - v a).val hl hL
    (cellIdx_val_lt l hl hL v x a) (ZMod.val_lt _)).mp (idx_val l hl hL v x a).symm
  omega

private lemma nat_step (l L a X : ℕ) (hl : 1 ≤ l) (hL : 2*l ≤ L) (hX : X < L) :
    let i := locate l L a X
    let j := locate l L a ((X+1)%L)
    (i = j ∧ (X+1)%L - leftEnd l L a j = X - leftEnd l L a i + 1) ∨
      (i ≠ j ∧ X - leftEnd l L a i + 1 = lenCell l L a i ∧
        (X+1)%L - leftEnd l L a j = 0 ∧
        j = (if i+1 < num l L then i+1 else 0) ∧
        i = (if j = 0 then num l L - 1 else j-1)) := by
  intro i j
  have hlL : l ≤ L := by omega
  have hi : i < num l L := Mesh.idx_lt l L a X hl hlL hX
  have hx := (Mesh.idx_iff l L a i X hl hlL hi hX).mp rfl
  have he := Mesh.end_le l L a i hi
  have h2 := Mesh.two l L hl hL
  by_cases hin : X+1 < leftEnd l L a i + lenCell l L a i
  · have hlt : X+1 < L := by omega
    have hij : j = i := by
      unfold j
      rw [Nat.mod_eq_of_lt hlt]
      exact (Mesh.idx_iff l L a i _ hl hlL hi hlt).mpr (by omega)
    left
    rw [Nat.mod_eq_of_lt hlt,hij]
    omega
  right
  split_ifs with h h0
  · have hs := Mesh.step l L a i h
    have hb := Mesh.bound l L a (i+1) hl hlL
    have he' := Mesh.end_le l L a (i+1) h
    have ht : X+1 < L := by omega
    have hj : j = i+1 := by
      unfold j
      rw [Nat.mod_eq_of_lt ht]
      exact (Mesh.idx_iff l L a (i+1) _ hl hlL h ht).mpr (by omega)
    omega
  · have hs := Mesh.step l L a i h
    have hb := Mesh.bound l L a (i+1) hl hlL
    have he' := Mesh.end_le l L a (i+1) h
    have ht : X+1 < L := by omega
    have hj : j = i+1 := by
      unfold j
      rw [Nat.mod_eq_of_lt ht]
      exact (Mesh.idx_iff l L a (i+1) _ hl hlL h ht).mpr (by omega)
    rw [Nat.mod_eq_of_lt ht,hj]
    omega
  · have hlast := Mesh.last l L a i (by omega)
    rw [show X+1 = L by omega,Nat.mod_self]
    omega
  · have hlast := Mesh.last l L a i (by omega)
    have hj : j = 0 := by
      unfold j
      rw [show X+1 = L by omega,Nat.mod_self]
      exact (Mesh.idx_iff l L a 0 0 hl hlL (by omega) (by omega)).mpr
        (by have := Mesh.bound l L a 0 hl hlL; rw [Mesh.zero]; omega)
    contradiction

private lemma natCast_val' (z : ZMod L) (n : ℕ) (h : z.val = n) : z = (n : ZMod L) := by
  rw [← h, ZMod.natCast_zmod_val]

/-- One step in the direction `a`: inside a cell, or across a wall. -/
theorem cell_step (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (a : Fin 2) (x : T2 L) :
    (cellIdx l v x = cellIdx l v (x + ee a) ∧ cellPos l v a (x + ee a) = cellPos l v a x + 1) ∨
      (cellIdx l v x ≠ cellIdx l v (x + ee a) ∧ cellPos l v a x + 1 = lenCell l L a.val (cellIdx l v x a).val ∧
        cellPos l v a (x + ee a) = 0 ∧ cellIdx l v (x + ee a) = nxtCell l (cellIdx l v x) a ∧
        cellIdx l v x = prvCell l (cellIdx l v (x + ee a)) a) := by
  have hL1 : l ≤ L := by omega
  have hstep : ((x + ee a : T2 L) a - v a).val = ((x a - v a).val + 1) % L := by
    have h1 : (x + ee a : T2 L) a - v a = (x a - v a) + 1 := by
      simp only [Pi.add_apply, Pi.single_eq_same]
      ring
    rw [h1, ZMod.val_add, ZMod.val_one'' (by omega)]
  have hother : ∀ j, j ≠ a → cellIdx l v (x + ee a) j = cellIdx l v x j := by
    intro j hj
    simp [cellIdx, Pi.single_eq_of_ne hj]
  have h0 := nat_step l L a.val (x a - v a).val hl hL (ZMod.val_lt _)
  have i1 := idx_val l hl hL1 v x a
  have i2 := idx_val l hl hL1 v (x + ee a) a
  rw [hstep] at i2
  unfold cellPos
  rw [hstep]
  dsimp only at h0
  rw [← i1, ← i2] at h0
  rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩
  · left
    refine ⟨?_, h2⟩
    funext j
    by_cases hj : j = a
    · subst hj
      exact ZMod.val_injective L h1
    · exact (hother j hj).symm
  · right
    refine ⟨fun h => h1 (by rw [h]), h2, h3, ?_, ?_⟩
    · funext j
      unfold nxtCell
      by_cases hj : j = a
      · subst hj
        rw [Function.update_self]
        split_ifs at h4 ⊢ with hc
        · exact natCast_val' _ _ h4
        · simpa using natCast_val' _ _ h4
      · rw [Function.update_of_ne hj, hother j hj]
    · funext j
      unfold prvCell
      by_cases hj : j = a
      · subst hj
        rw [Function.update_self]
        split_ifs at h5 ⊢ with hc
        · exact natCast_val' _ _ h5
        · exact natCast_val' _ _ h5
      · rw [Function.update_of_ne hj, hother j hj]

omit [NeZero L] in
private lemma cast_val_lt (l n : ℕ) (hl : 1 ≤ l) (hn : n < num l L) : ((n : ℕ) : ZMod L).val = n :=
  ZMod.val_cast_of_lt (hn.trans_le (num_le l L ‹1 ≤ l›))

theorem nxt_prv (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v x : T2 L) (a : Fin 2) :
    nxtCell l (prvCell l (cellIdx l v x) a) a = cellIdx l v x := by
  have hq : 2 ≤ num l L := Mesh.two l L hl hL
  have hi := cellIdx_val_lt l hl (by omega) v x a
  funext j
  unfold nxtCell prvCell
  by_cases hj : j = a
  · subst hj
    simp only [Function.update_self]
    by_cases h0 : (cellIdx l v x j).val = 0
    · rw [ite_eq_left h0, cast_val_lt l _ hl (by omega), ite_eq_right (by omega)]
      simpa using (natCast_val' _ _ h0).symm
    · rw [ite_eq_right h0, cast_val_lt l _ hl (by omega), ite_eq_left (by omega)]
      exact (natCast_val' _ _ (by omega)).symm
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]

/-- The next and the previous cell have a number less than `num l L`. -/
theorem nxt_prv_val_lt (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (I : T2 L) (a : Fin 2) (hI : (I a).val < num l L) :
    (nxtCell l I a a).val < num l L ∧ (prvCell l I a a).val < num l L := by
  unfold nxtCell prvCell
  simp only [Function.update_self]
  constructor
  · split_ifs with h
    · rw [cast_val_lt l _ hl h]
      exact h
    · rw [ZMod.val_zero]
      omega
  · split_ifs with h
    · rw [cast_val_lt l _ hl (by omega)]
      omega
    · rw [cast_val_lt l _ hl (by omega)]
      omega

/-- The distance of the planes in the middle of two consecutive cells is at least `l`. -/
theorem gapLen_ge (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (I : T2 L) (a : Fin 2) (hI : (I a).val < num l L) : l ≤ gapLen l I a := by
  have h1 := lenCell_bounds l L a.val (I a).val hl hL
  have h2 := lenCell_bounds l L a.val (nxtCell l I a a).val hl hL
  unfold gapLen
  omega

end SquareTJ.Large31
