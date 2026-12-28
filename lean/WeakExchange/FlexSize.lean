-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from HubbardDoping/Body/Cells.lean for rectangular meshes with variable lengths.
module

public import WeakExchange.FlexMesh
import Mathlib

/-! # Cardinality and diameter of rectangular cells -/

@[expose] public section
noncomputable section

namespace WeakExchange.Flex

open HubbardDoping.Body

variable [Mesh] {d L : ℕ} [NeZero L]

private lemma coordinate_cell_card (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L)
    (a k : ℕ) (hk : k < num l L) (v : ZMod L) :
    (Finset.univ.filter fun y : ZMod L => locate l L a (y - v).val = k).card =
      lenCell l L a k := by
  let start := leftEnd l L a k
  let stop := start + lenCell l L a k
  have hstop : stop ≤ L := Mesh.end_le l L a k hk
  trans (Finset.Ico start stop).card
  · refine Finset.card_bij (fun y _ => (y - v).val) ?_ ?_ ?_
    · intro y hy
      exact Finset.mem_Ico.mpr ((Mesh.idx_iff l L a k _ hl hL hk (ZMod.val_lt _)).mp
        (Finset.mem_filter.mp hy).2)
    · intro y _ z _ he
      have he' : y - v = z - v := ZMod.val_injective L he
      simpa using congrArg (fun w => w + v) he'
    · intro b hb
      have hbL := (Finset.mem_Ico.mp hb).2.trans_le hstop
      have hval : ((b : ZMod L) + v - v).val = b := by
        rw [add_sub_cancel_right, ZMod.val_natCast_of_lt hbL]
      refine ⟨(b : ZMod L) + v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hval⟩
      rw [hval]
      exact (Mesh.idx_iff l L a k b hl hL hk hbL).mpr (Finset.mem_Ico.mp hb)
  · simp [stop]

theorem card_fullCell (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v x : Tor d L) :
    l ^ d ≤ (fullCell l v (cellIdx l v x)).card ∧ (fullCell l v (cellIdx l v x)).card ≤ (2 * l) ^ d := by
  let k (j : Fin d) := locate l L j.val (x j - v j).val
  let s (j : Fin d) := Finset.univ.filter fun y : ZMod L => locate l L j.val (y - v j).val = k j
  have hcell : fullCell l v (cellIdx l v x) = Fintype.piFinset s := by
    ext y
    simp only [fullCell, Finset.mem_filter, Finset.mem_univ, true_and,
      Fintype.mem_piFinset, s, funext_iff]
    apply forall_congr'
    intro j
    rw [← (ZMod.val_injective L).eq_iff, idx_val l hl hL, idx_val l hl hL]
  have hs (j : Fin d) : l ≤ (s j).card ∧ (s j).card ≤ 2 * l := by
    have hk : k j < num l L := Mesh.idx_lt l L j.val _ hl hL (ZMod.val_lt _)
    dsimp only [s]
    rw [coordinate_cell_card l hl hL j.val (k j) hk (v j)]
    exact Mesh.bound l L j.val (k j) hl hL
  rw [hcell, Fintype.card_piFinset]
  constructor
  · calc
      l ^ d = ∏ _j : Fin d, l := by simp
      _ ≤ ∏ j : Fin d, (s j).card := Finset.prod_le_prod fun j _ => (hs j).1
  · calc
      (∏ j : Fin d, (s j).card) ≤ ∏ _j : Fin d, 2 * l := Finset.prod_le_prod fun j _ => (hs j).2
      _ = (2 * l) ^ d := by simp

theorem near_of_same_cell (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v x y : Tor d L) (h : cellIdx l v x = cellIdx l v y) :
    Near (2 * l) x y := by
  refine ⟨fun j => ((y j - v j).val : ℤ) - ((x j - v j).val : ℤ), ?_, ?_⟩
  · intro j
    have hij := congrArg (fun z : ZMod L => z.val) (congrFun h j)
    rw [idx_val l hl hL, idx_val l hl hL] at hij
    let k := locate l L j.val (y j - v j).val
    have hk : k < num l L := Mesh.idx_lt l L j.val _ hl hL (ZMod.val_lt _)
    have hx := (Mesh.idx_iff l L j.val k (x j - v j).val hl hL hk (ZMod.val_lt _)).mp hij
    have hy := (Mesh.idx_iff l L j.val k (y j - v j).val hl hL hk (ZMod.val_lt _)).mp rfl
    have hlen := (Mesh.bound l L j.val k hl hL).2
    dsimp only
    exact abs_le.mpr ⟨by omega, by omega⟩
  · funext j
    change y j = x j +
      ((((y j - v j).val : ℤ) - ((x j - v j).val : ℤ) : ℤ) : ZMod L)
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    abel

end WeakExchange.Flex
