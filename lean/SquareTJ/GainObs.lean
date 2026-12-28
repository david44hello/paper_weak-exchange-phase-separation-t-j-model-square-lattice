-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainPad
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

variable {L p l : ℕ} [NeZero L] [NeZero p]

/-- Re-evaluate an amplitude as the flip set of a single cell varies. -/
abbrev FlipAmp (L : ℕ) := Region .d2 L → Region .d2 L → Sites .d2 L → ℂ
abbrev CellForm (L : ℕ) := Region .d2 L → Region .d2 L → FlipAmp L → ℝ

def changeB {ι : Type} [DecidableEq ι] (ω : ι → Label (Sites .d2 L)) (J : ι)
    (B : Region .d2 L) : ι → Label (Sites .d2 L) :=
  Function.update ω J ((ω J).1,B)

omit [NeZero p] in
lemma changeB_self {ι : Type} [DecidableEq ι] (ω : ι → Label (Sites .d2 L)) (J : ι) :
    changeB ω J (ω J).2 = ω := by
  unfold changeB
  exact Function.update_eq_self ..

omit [NeZero p] in
lemma changeB_join {ι τ : Type} [DecidableEq ι] [DecidableEq τ] {e : ι → τ}
    (he : Function.Injective e) (ω : ι → Label (Sites .d2 L))
    (b : Pad.Extra e → Label (Sites .d2 L)) (J : ι) (B : Region .d2 L) :
    changeB (Pad.join he (ω,b)) (e J) B = Pad.join he (changeB ω J B,b) := by
  funext k
  unfold changeB
  by_cases hk : k ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hk
    rw [Pad.join_left, Pad.join_left]
    by_cases hi : i = J
    · subst i; simp
    · rw [Function.update_of_ne (he.ne hi),Function.update_of_ne hi,Pad.join_left]
  · have hn : k ≠ e J := fun h => hk ⟨J,h.symm⟩
    rw [Function.update_of_ne hn, Pad.join_right he ω b ⟨k,hk⟩, Pad.join_right he _ b ⟨k,hk⟩]

def compactAmp (P : PartDraw .d2 L p l) (χ : Sites .d2 L → ℝ) (φ : Wave .d2 L)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) (J : CellIndex .d2 p) : FlipAmp L :=
  fun B => partAmp P (waveToComplex φ) χ (changeB ω J B)

def fullAmp [Mesh] (l : ℕ) (v : T2 L) (F : Fam L) (ω : T2 L → Label (T2 L))
    (I : T2 L) : FlipAmp L :=
  fun B Y x => amplAt l v Y (F Y) (changeB ω I B) x

def compactObs (G : CellForm L) (P : PartDraw .d2 L p l) (χ : Sites .d2 L → ℝ)
    (φ : Wave .d2 L) (ω : CellIndex .d2 p → Label (Sites .d2 L)) : ℝ :=
  ∑ J, G (partCell P J) (ω J).2 (compactAmp P χ φ ω J)

def fullObs [Mesh] (G : CellForm L) (l : ℕ) (v : T2 L) (F : Fam L)
    (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ I : T2 L, G (fullCell l v I) (ω I).2 (fullAmp l v F ω I)

lemma full_name (hp : CellParams L p l) (hl : 2*l ≤ L) (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) :
    @fullCell (drawMesh hp P) 2 L _ l (drawV hp P) (cellPad p L J) = partCell P J := by
  ext y
  unfold fullCell
  erw [Finset.mem_filter, draw_cellIdx hp hl P]
  exact ⟨fun h => (partCellOf_eq_iff hp hl P y J).mp (cellPad_inj hp h.2),
    fun h => ⟨Finset.mem_univ _, congrArg (cellPad p L) ((partCellOf_eq_iff hp hl P y J).mpr h)⟩⟩

omit [NeZero p] in
lemma index_of_mem [Mesh] (l : ℕ) (v i x : T2 L) (h : x ∈ fullCell l v i) :
    cellIdx l v x = i := (Finset.mem_filter.mp h).2

lemma unused_name (hp : CellParams L p l) (hl : 2*l ≤ L) (P : PartDraw .d2 L p l)
    (I : Pad.Extra (cellPad p L)) :
    @fullCell (drawMesh hp P) 2 L _ l (drawV hp P) I.val = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  have he := @index_of_mem L _ (drawMesh hp P) l (drawV hp P) I.val x hx
  exact I.property ⟨partCellOf P x,(draw_cellIdx hp hl P x).symm.trans he⟩

end SquareTJ.Large31
