-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainMarked
public import SquareTJ.Large31FillOpen
public import SquareTJ.Large31JumpGeometry
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

variable [Mesh] {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (κ : ℝ)

local notation "CI" => cellIdx l v
def nearWallSite (r l : ℕ) (v : T2 L) (a : Fin 2) (x : T2 L) : Prop :=
  cellPos l v a x < r ∨ lenS l v a x ≤ cellPos l v a x + r

def WallQuiet (r l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (κ : ℝ) (J : T2 L) : Prop :=
  ∀ a : Fin 2, (((ω J).2.filter fun x => nearWallSite r l v a x).card : ℝ) ≤ κ * (l : ℝ)

def wildWall (r l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (κ : ℝ) :
    Finset (T2 L) := Finset.univ.filter fun z =>
  z ∈ Y ∨ κ^2 * (l:ℝ)^2 < ((ω (cellIdx l v z)).2.card : ℝ) ∨
    ¬WallQuiet r l v ω κ (cellIdx l v z)

lemma quiet_of_not_mem {z : T2 L} {r : ℕ} (hz : z ∉ wildWall r l v Y ω κ) :
    z ∉ Y ∧ ((ω (CI z)).2.card:ℝ) ≤ κ^2*(l:ℝ)^2 ∧ WallQuiet r l v ω κ (CI z) := by
  simpa [wildWall,not_or] using hz

end SquareTJ.Large31
