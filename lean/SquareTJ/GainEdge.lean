-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainSwitch
import all SquareTJ.Large31Hops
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
    (g : T2 L → Cfg (T2 L) → ℂ) (P : T2 L → ℕ → Prop)

local notation "Ω" => (T2 L → Label (T2 L))
local notation "μ" => allMeasure (T2 L) (T2 L)
local notation "A" => amplAt l v Y g
local notation "I" => cellIdx l v
local notation "fl" => Flipped l v

/-- The cells available for the dipole estimate. -/
def useCell (κ : ℝ) (J : T2 L) (n : ℕ) : Prop :=
  (Y ∩ fullCell l v J).card = 0 ∧ (n:ℝ) ≤ 4 * κ^2 * ((fullCell l v J).card:ℝ)

def paidEdge (κ : ℝ) (a : Fin 2) (x : T2 L) (ω : Ω) : ℝ :=
  if I x = I (x + ee a) ∧ (Y ∩ fullCell l v (I x)).card = 0 then
    1/2 * selected l v Y g (useCell l v Y κ) x (x+ee a) ω +
    1/2 * selected l v Y g (useCell l v Y κ) (x+ee a) x ω
  else 0

def crowdEdge (a : Fin 2) (x : T2 L) : ℝ :=
  if I x = I (x + ee a) ∧ (Y ∩ fullCell l v (I x)).card ≠ 0 then
    sqn (hopVec g a x) else 0

def restEdge (P : T2 L → ℕ → Prop) (a : Fin 2) (x : T2 L) (ω : Ω) : ℝ :=
  if I x = I (x + ee a) then restLink l v Y g P x (x + ee a) ω else 0

lemma rest_eq (ω : Ω) : restP l v Y P g ω = ∑ a, ∑ x, restEdge l v Y g P a x ω := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  unfold restEdge restLink payU payV freePair flipPair
  by_cases hc : I x = I (x + ee a)
  · have hf : freeBond l v ω a x ↔ ¬fl ω x ∧ ¬fl ω (x + ee a) := by
      unfold freeBond Flipped
      rw [← hc]
      simp
    rw [ite_eq_left hc, ite_eq_left hc]
    exact congrArg (· + _) (if_congr Iff.rfl rfl (if_congr hf rfl rfl))
  · have hf : ¬freeBond l v ω a x := fun h => hc h.1
    rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hf]
    simp

lemma rest_crowd (hg : IsHoleFamily Y g) (hL : 4 ≤ L) (κ : ℝ) (a : Fin 2) (x : T2 L)
    (hc : I x = I (x + ee a)) (hy : (Y ∩ fullCell l v (I x)).card ≠ 0) :
    (∫ ω, restLink l v Y g (useCell l v Y κ) x (x + ee a) ω ∂μ) = sqn (hopVec g a x) := by
  have h := hh_bond l v Y g hg x (x + ee a) (hh_step_ne hL x a) hc
  have he : restLink l v Y g (useCell l v Y κ) x (x + ee a) =
      fun ω => hU l v Y g x (x + ee a) ω + hV l v Y g x (x + ee a) ω := by
    funext ω
    simp only [restLink, payU, payV, Sec, Sec1, useCell, hy, false_and, ite_false]
    rfl
  rw [he, integral_add h.1 h.2.1]
  exact h.2.2.symm

end SquareTJ.Large31
