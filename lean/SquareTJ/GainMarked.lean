-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainWall
public import SquareTJ.Large31Coarse
public import SquareTJ.CrudeGradWeakBond
import all HubbardDoping.Body.Bonds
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

/-- Mark a cell if it contains a background hole or exceeds the flip threshold. -/
def wildArea : Finset (T2 L) :=
  Finset.univ.filter fun z => z ∈ Y ∨ κ^2 * (l:ℝ)^2 < ((ω (CI z)).2.card : ℝ)

def badArea (x : T2 L) : Prop :=
  Mean.BadAt l (κ^2*(l:ℝ)^2) κ (cellIdx (d := 2) l v) Y ω x

lemma weak_noFlip {x y : T2 L}
    (hw : Mean.WeakPair (κ^2*(l:ℝ)^2) κ (cellIdx (d := 2) l v) Y ω (CI x) (CI y)) :
    WeakWall κ l v (wildArea l v Y ω κ) (noFlip ω) (CI x) (CI y) := by
  refine ⟨?_,?_,?_,hw.2.2.2⟩
  · intro z hz
    rcases (Finset.mem_filter.mp hz).2 with h|h
    · exact hw.1 z h
    · constructor
      · intro he
        rw [he] at h
        exact (not_lt.mpr hw.2.1) h
      · intro he
        rw [he] at h
        exact (not_lt.mpr hw.2.2.1) h
  · simp only [noFlip, Finset.card_empty, Nat.cast_zero]; positivity
  · simp only [noFlip, Finset.card_empty, Nat.cast_zero]; positivity

lemma dropped_bad {a : Fin 2} {x : T2 L}
    (hd : DropB κ l v (wildArea l v Y ω κ) (noFlip ω) a x) :
    CI x ≠ CI (x+ee a) ∧
    ¬Mean.WeakPair (κ^2*(l:ℝ)^2) κ (cellIdx (d := 2) l v) Y ω (CI x) (CI (x+ee a)) := by
  have hn : CI x ≠ CI (x+ee a) := fun h =>
    hd.1 ⟨h,Finset.notMem_empty _,Finset.notMem_empty _⟩
  exact ⟨hn,fun h => hd.2 ⟨hn,Finset.notMem_empty _,Finset.notMem_empty _,
    weak_noFlip l v Y ω κ h⟩⟩

lemma pair_reverse {x y : T2 L}
    (hw : Mean.WeakPair (κ^2*(l:ℝ)^2) κ (cellIdx (d := 2) l v) Y ω (CI x) (CI y)) :
    Mean.WeakPair (κ^2*(l:ℝ)^2) κ (cellIdx (d := 2) l v) Y ω (CI y) (CI x) := by
  refine ⟨fun z hz => (hw.1 z hz).symm,hw.2.2.1,hw.2.1,?_⟩
  rw [angle_symm]
  exact hw.2.2.2

/-- Every site in the cell of a marked site witnesses a bad wall. -/
lemma marked_bad (hl : 1 ≤ l) (hL : l ≤ L) {x z : T2 L}
    (hx : Marked 1 κ l v (wildArea l v Y ω κ) (noFlip ω) x) (hz : CI z = CI x) :
    badArea l v Y ω κ z := by
  have hdist := (Mean.shape_mesh hl hL v).diam z x hz.symm
  obtain ⟨_,a,h|h⟩ := hx
  · exact ⟨x,x+ee a,hdist,CrudeGrad.step_dist a x,(dropped_bad l v Y ω κ h.1).2⟩
  · have hh := (dropped_bad l v Y ω κ h.1).2
    rw [sub_add_cancel] at hh
    refine ⟨x,x-ee a,hdist,?_,fun he => hh (pair_reverse l v Y ω κ he)⟩
    have h0 := CrudeGrad.step_dist a (x-ee a)
    rw [sub_add_cancel] at h0
    exact (Wall.torusMaxDist_comm (d := .d2) x (x-ee a)).le.trans h0

end SquareTJ.Large31
