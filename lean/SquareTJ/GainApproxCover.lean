-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainLineRef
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

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (alpha0)

variable {L : ℕ} [NeZero L]


local notation "μ" => allMeasure (T2 L) (T2 L)
variable [Mesh] {b l K : ℕ} {θ κ : ℝ} {F : Fam L}


def twoEdges (b l K : ℕ) (θ κ : ℝ) (F : Fam L) (a : Fin 2) (r : Bool) : RowFn L :=
  fun v Y ω => edgeTotal b l K θ κ F v Y ω a r

def fillPart (b l K : ℕ) (θ : ℝ) (F : Fam L) (a : Fin 2) (r : Bool) : RowFn L :=
  fun v Y ω => fillingSum b l K θ F v Y ω a (edgePos l v a r)

def edgePart (b l K : ℕ) (θ κ : ℝ) (F : Fam L) (a : Fin 2) (r : Bool) : RowFn L :=
  fun v Y ω => edgeSum b l K θ κ F v Y ω a (edgePos l v a r)

def flipPart (b l : ℕ) (κ : ℝ) (F : Fam L) : RowFn L :=
  fun v Y ω => flipSum b l κ F v Y ω

def rowSum (p : RowFn L) : ℝ := ∑ v, ∑ Y, ∫ ω, p v Y ω ∂μ

omit [Mesh] in
lemma covers_of_mean {X : RowFn L} {A : ℝ}
    (hi : ∀ v Y, Integrable (X v Y) μ) (h : rowSum X ≤ (L:ℝ)^2 * A) :
    Covers X A := ⟨X,fun _ _ _ => le_rfl,hi,h⟩

lemma approx_combine {P Q H D : ℝ} (h : ManyLines b l K θ κ L) (hf : ∀ Y, IsHoleFamily Y (F Y))
    (hp : ∀ a r, rowSum (fillPart b l K θ F a r) ≤ (L:ℝ)^2 * P)
    (hq : ∀ a r, rowSum (edgePart b l K θ κ F a r) ≤ (L:ℝ)^2 * Q)
    (hh : rowSum (flipPart b l κ F) ≤ (L:ℝ)^2 * H)
    (hw : ∑ v, wallBudget l v κ (8*b+4) F ≤ (L:ℝ)^2 * D)
    {E : ℝ} (he : Covers (fun v Y ω => errPair (2*l) l v Y (F Y) ω) E) :
    Covers (amount (bothAt b l K θ κ F) Bill.error)
      (2 * (64*l * ((P+Q)+(P+Q)) + 2*(2/(l:ℝ)^2*E + H + D))) := by
  have h1 (a r) : Covers (twoEdges b l K θ κ F a r) (P+Q) :=
    (covers_of_mean (fun v Y => fillingSum_int b l K θ F v Y a (edgePos l v a r) (hf Y))
      (hp a r)).add (covers_of_mean (fun v Y =>
        edgeSum_int b l K θ κ F v Y a (edgePos l v a r) (hf Y)) (hq a r))
  have h2 := covers_of_mean (fun v Y => flipSum_int b l κ F v Y (hf Y)) hh
  have h3 := exception_cover h.big h.fits hf hw
  have hL : l ≤ L := by have := h.fits; omega
  have ht := (((he.scale (show 0 ≤ 2/(l:ℝ)^2 by positivity)).add h2).add h3).weaken
    (G := refError b l κ F) (fun v Y ω => ref_error b l κ F v Y ω h.big hL h.pos h.small) le_rfl
  have h4 (a : Fin 2) := (((h1 a false).add (h1 a true)).scale
    (show 0 ≤ 64*(l:ℝ) by positivity)).add (ht.scale (show (0:ℝ) ≤ 2 by norm_num))
  refine ((h4 0).add (h4 1)).weaken ?_ (le_of_eq (two_mul _).symm)
  intro v Y ω
  unfold amount bothAt Bill.both
  dsimp only
  rw [Fin.sum_univ_two]
  exact add_le_add (line_ref b l K θ κ F v Y ω 0 h) (line_ref b l K θ κ F v Y ω 1 h)

end SquareTJ.Large31
