-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardDoping.Body.Cells
import Mathlib

/-! # Rectangular partitions with arbitrary interval lengths -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

open HubbardDoping.Body

/-- Coordinate intervals before translating a partition. All axes have the same
number of intervals, but the positions of their ends may vary independently. -/
class Mesh where
  num : ℕ → ℕ → ℕ
  leftEnd : ℕ → ℕ → ℕ → ℕ → ℕ
  lenCell : ℕ → ℕ → ℕ → ℕ → ℕ
  locate : ℕ → ℕ → ℕ → ℕ → ℕ
  pos : ∀ l L, 1 ≤ l → l ≤ L → 1 ≤ num l L
  two : ∀ l L, 1 ≤ l → 2*l ≤ L → 2 ≤ num l L
  size : ∀ l L, num l L * l ≤ L
  bound : ∀ l L a i, 1 ≤ l → l ≤ L → l ≤ lenCell l L a i ∧ lenCell l L a i ≤ 2*l
  zero : ∀ l L a, leftEnd l L a 0 = 0
  step : ∀ l L a i, i+1 < num l L → leftEnd l L a i + lenCell l L a i = leftEnd l L a (i+1)
  last : ∀ l L a i, i+1 = num l L → leftEnd l L a i + lenCell l L a i = L
  end_le : ∀ l L a i, i < num l L → leftEnd l L a i + lenCell l L a i ≤ L
  idx_lt : ∀ l L a x, 1 ≤ l → l ≤ L → x < L → locate l L a x < num l L
  idx_iff : ∀ l L a i x, 1 ≤ l → l ≤ L → i < num l L → x < L →
    (locate l L a x = i ↔ leftEnd l L a i ≤ x ∧ x < leftEnd l L a i + lenCell l L a i)

export Mesh (num leftEnd lenCell locate)

variable [Mesh] {d L : ℕ} [NeZero L]

lemma num_le (l L : ℕ) (hl : 1 ≤ l) : num l L ≤ L :=
  (Nat.le_mul_of_pos_right _ hl).trans (Mesh.size l L)

def cellIdx (l : ℕ) (v x : Tor d L) : Tor d L :=
  fun j => (locate l L j.val (x j - v j).val : ZMod L)

def fullCell (l : ℕ) (v i : Tor d L) : Finset (Tor d L) :=
  Finset.univ.filter fun y => cellIdx l v y = i

omit [NeZero L] in
lemma idx_val (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v x : Tor d L) (j : Fin d) :
    (cellIdx l v x j).val = locate l L j.val (x j - v j).val := by
  haveI : NeZero L := ⟨by omega⟩
  exact ZMod.val_natCast_of_lt ((Mesh.idx_lt l L _ _ hl hL (ZMod.val_lt _)).trans_le (num_le l L hl))

end WeakExchange.Flex
