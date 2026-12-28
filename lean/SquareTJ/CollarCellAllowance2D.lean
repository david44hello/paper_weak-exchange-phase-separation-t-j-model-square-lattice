-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CollarExceptionMapSpatial2D
public import SquareTJ.CollarForcedPrice2D
public import SquareTJ.CollarSparseKeepHot2D
public import SquareTJ.CollarEmptyBandExceptions2D
import Mathlib

/-! # Comparison of the available prices for a single active cell -/

@[expose] public section
noncomputable section
namespace SquareTJ.Collar2D.TruncatedPair
open WeakExchange WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open scoped BigOperators Classical

open ExceptionMap
open HubbardTexture (sq2)
variable {L q kc : ℕ} {μ ς ζ : ℝ} [NeZero L] {R w η : ℝ} {I O H : Region .d2 L}

def commonPrice : ℝ :=
  max (max regularFactor sparseFactor) (max forcedFactor EmptyBand.exceptionFactor)

def specialPrice (w ς ζ : ℝ) : ℝ :=
  max (badFactor w ς ζ) (EmptyBand.exceptionFactor*w^2)

lemma commonPrice_pos : 0 < commonPrice :=
  regularFactor_pos.trans_le ((le_max_left _ _).trans (le_max_left _ _))

lemma specialPrice_nonneg {w : ℝ} (hw : 0 ≤ w) (ς ζ : ℝ) : 0 ≤ specialPrice w ς ζ :=
  (badFactor_nonneg hw ς ζ).trans (le_max_left _ _)

variable (K : Cells .d2 L R w) (p : Pair .d2 L) (v : Sites .d2 L → Fin 3 → ℝ)
    (i : SpinGrid.Index w) (a : Sites .d2 L)

theorem allowance_bounds (hw : 1 ≤ w) (I H : Region .d2 L) (η ς ζ : ℝ) (q : ℕ) :
    let A := allowance K η q I H p v i commonPrice (specialPrice w ς ζ) a
    (a ∈ nearHotCells K q I H → commonPrice*w^1 ≤ A) ∧
    (a ∈ farTouching K η q I H p → specialPrice w ς ζ ≤ A) ∧
    (Whitney.cornerOf q a ∉ H → regularFactor ≤ A ∧
      sparseFactor * emptyCell K η p a + badFactor w ς ζ * badCell K η p a ≤ A) ∧
    (vecNorm (v a + SpinGrid.dir w i) ≤ 3/w → EmptyBand.exceptionFactor*w^2 ≤ A) := by
  intro A
  let C := commonPrice
  let B := specialPrice w ς ζ
  let x := if a ∈ nearHotCells K q I H then C*w^1 else 0
  let y := if a ∈ farTouching K η q I H p then B else 0
  let t := if Whitney.cornerOf q a ∈ H then 0 else C+B*badCell K η p a
  let e := C*emptyCell K η p a
  let z := C*oppositeCell w v i a
  have hc : 0 ≤ C := commonPrice_pos.le
  have hw0 := zero_lt_one.trans_le hw
  have hb : 0 ≤ B := specialPrice_nonneg hw0.le _ _
  have he : 0 ≤ e := mul_nonneg hc (emptyCell_nonneg hw0.le _ _ _ _)
  have hz : 0 ≤ z := mul_nonneg hc (oppositeCell_nonneg hw0.le _ _ _)
  have hx : 0 ≤ x := by unfold x; split <;> positivity
  have hy : 0 ≤ y := by unfold y; split <;> positivity
  have hbad := badCell_nonneg K η p a
  have ht : 0 ≤ t := by unfold t; split <;> positivity
  have heq : A = x+y+(t+e+z) := rfl
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have h₁ : x = commonPrice*w^1 := ite_eq_left h
    linarith only [h₁,heq,hy,ht,he,hz]
  · have h₁ : y = specialPrice w ς ζ := ite_eq_left h
    linarith only [h₁,heq,hx,ht,he,hz]
  · have h₁ : t = C+B*badCell K η p a := ite_eq_right h
    have hu : max regularFactor sparseFactor ≤ C := le_max_left _ _
    have h₁' := (max_le_iff.mp hu).1
    have h₂' : sparseFactor * emptyCell K η p a ≤ e :=
      mul_le_mul_of_nonneg_right (max_le_iff.mp hu).2 (emptyCell_nonneg hw0.le _ _ _ _)
    have h₃' : badFactor w ς ζ * badCell K η p a ≤ B*badCell K η p a :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hbad
    constructor
    · linarith only [heq,hx,hy,he,hz,h₁,h₁',mul_nonneg hb hbad]
    · linarith only [heq,hx,hy,hz,h₁,h₂',h₃',hc]
  · have h₁ : z = C*w^2 := by unfold z oppositeCell; rw [ite_eq_left h,mul_one]
    have h₂ : EmptyBand.exceptionFactor ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    linarith only [heq,h₁,mul_le_mul_of_nonneg_right h₂ (pow_nonneg hw0.le 2),hx,hy,ht,he]

end SquareTJ.Collar2D.TruncatedPair
