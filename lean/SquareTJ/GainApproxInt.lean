-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainBill
public import SquareTJ.Large31EndLines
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

variable [Mesh] (b l K : ℕ) (θ κ : ℝ) (F : Fam L)
  (v : T2 L) (Y : Finset (T2 L)) (ω : Labels L) (a : Fin 2)
  (p : T2 L → ℕ)

local notation "CI" => cellIdx l v
local notation "A" => amplAt l v Y (F Y)
local notation "M" => cellAvg31 l v Y (F Y)
local notation "G" => goodLines b l K θ v
local notation "Reg" => RegCell (8*b+4) l v Y

/- Use the decomposition over flip patterns only for the finite index sets.
The amplitudes inside each term keep all continuous label coordinates. -/
lemma by_flips (f : (T2 L → Finset (T2 L)) → Labels L → ℝ)
    (h : ∀ B, Integrable (f B) μ) :
    Integrable (fun η : Labels L => f (fun J => (η J).2) η) μ := by
  have e : (fun η : Labels L => f (fun J => (η J).2) η) =
      fun η => ∑ B : T2 L → Finset (T2 L),
        Set.indicator {w : Labels L | (fun J => (w J).2) = B} (f B) η := by
    funext η
    rw [Finset.sum_eq_single (fun J => (η J).2)]
    · exact (Set.indicator_of_mem
        (show η ∈ {w : Labels L | (fun J => (w J).2) = fun J => (η J).2} from rfl) _).symm
    · intro B _ hn
      exact Set.indicator_of_notMem
        (show η ∉ {w : Labels L | (fun J => (w J).2) = B} from fun h => hn (Eq.symm h)) _
    · exact fun hn => (hn (Finset.mem_univ _)).elim
  rw [e]
  exact integrable_finsetSum _ fun B _ => (h B).indicator (measurable_flips fun t => t = B)

def patternLabel (B : T2 L → Finset (T2 L)) : Labels L := fun J => (0,B J)

def fillDelta (s : T2 L) : ℝ :=
  ‖uFill31 b l K v Y (F Y) ω a s (p s) - A ω (Ln.stp a s (p s))‖^2

def edgeDelta (J s : T2 L) : ℝ :=
  ‖A ω (Ln.stp a s (p s)) - M ω J‖^2

def fillingSum : ℝ :=
  ∑ J, ∑ s ∈ G ω a J, fillDelta b l K F v Y ω a p s

def edgeSum : ℝ :=
  ∑ J, if Reg ω κ J then ∑ s ∈ G ω a J, edgeDelta l F v Y ω a p J s else 0

def flipSum : ℝ :=
  ∑ x, if Flipped l v ω x ∧ Reg ω κ (CI x) then ‖M ω (CI x)‖^2 else 0

def meanOf (B : T2 L → Finset (T2 L)) (J : T2 L) : ℂ :=
  (∑ y ∈ fullCell l v J \ B J, A ω y) / ((fullCell l v J \ B J).card : ℂ)

lemma meanOf_lp (hf : IsHoleFamily Y (F Y)) (B : T2 L → Finset (T2 L)) (J : T2 L) :
    MemLp (fun η => meanOf l F v Y η B J) 2 μ := by
  unfold meanOf
  simp only [div_eq_mul_inv,mul_comm _ (((fullCell l v J \ B J).card:ℂ)⁻¹)]
  exact (memLp_finsetSum _ fun y _ => memLp_amplAt l v Y (F Y) hf y).const_mul _

lemma fillingSum_int (hf : IsHoleFamily Y (F Y)) :
    Integrable (fun η => fillingSum b l K θ F v Y η a p) μ := by
  refine by_flips (fun B η => ∑ J, ∑ s ∈ G (patternLabel B) a J,
    ‖Fill.fill (lineBad l v a K (badSiteB b l v B) s) K
      (fun q => A η (onLine l v a s q)) (p s) - A η (Ln.stp a s (p s))‖^2) ?_
  intro B
  refine integrable_finsetSum _ fun J _ => integrable_finsetSum _ fun s _ => ?_
  have h := (memLp_fill (lineBad l v a K (badSiteB b l v B) s) K
    (fun q η => A η (onLine l v a s q)) (fun q => memLp_amplAt l v Y (F Y) hf _) (p s)).sub
      (memLp_amplAt l v Y (F Y) hf (Ln.stp a s (p s)))
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

lemma edgeSum_int (hf : IsHoleFamily Y (F Y)) :
    Integrable (fun η => edgeSum b l K θ κ F v Y η a p) μ := by
  refine by_flips (fun B η => ∑ J, if Reg (patternLabel B) κ J then
    ∑ s ∈ G (patternLabel B) a J, ‖A η (Ln.stp a s (p s)) - meanOf l F v Y η B J‖^2
    else 0) ?_
  intro B
  refine integrable_finsetSum _ fun J _ => ?_
  by_cases hr : Reg (patternLabel B) κ J
  · simp only [ite_eq_left hr]
    refine integrable_finsetSum _ fun s _ => ?_
    have h := (memLp_amplAt l v Y (F Y) hf (Ln.stp a s (p s))).sub (meanOf_lp l F v Y hf B J)
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  · simp only [ite_eq_right hr]
    exact integrable_zero _ _ _

lemma flipSum_int (hf : IsHoleFamily Y (F Y)) :
    Integrable (fun η => flipSum b l κ F v Y η) μ := by
  refine by_flips (fun B η => ∑ x,
    if Flipped l v (patternLabel B) x ∧ Reg (patternLabel B) κ (CI x)
    then ‖meanOf l F v Y η B (CI x)‖^2 else 0) ?_
  intro B
  refine integrable_finsetSum _ fun x _ => ?_
  by_cases hr : Flipped l v (patternLabel B) x ∧ Reg (patternLabel B) κ (CI x)
  · simp only [ite_eq_left hr]
    have h := meanOf_lp l F v Y hf B (CI x)
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  · simp only [ite_eq_right hr]
    exact integrable_zero _ _ _

end SquareTJ.Large31
