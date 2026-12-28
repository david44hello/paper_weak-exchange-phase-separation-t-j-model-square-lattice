-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainEdge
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

lemma edge_integral (hg : IsHoleFamily Y g) (hL : 4 ≤ L) (κ : ℝ) (a : Fin 2) (x : T2 L) :
    Integrable (paidEdge l v Y g κ a x) μ ∧
    Integrable (restEdge l v Y g (useCell l v Y κ) a x) μ ∧
    crowdEdge l v Y g a x + (∫ ω, paidEdge l v Y g κ a x ω ∂μ) =
      ∫ ω, restEdge l v Y g (useCell l v Y κ) a x ω ∂μ := by
  let Q := useCell l v Y κ
  by_cases hc : I x = I (x + ee a)
  · have hn := hh_step_ne hL x a
    obtain ⟨hi,hr,he⟩ := selected_integral l v Y g Q hg hc hn
    have her : restEdge l v Y g Q a x = restLink l v Y g Q x (x + ee a) :=
      funext fun _ => ite_eq_left hc
    rw [her]
    by_cases hy : (Y ∩ fullCell l v (I x)).card = 0
    · obtain ⟨hj,_,he'⟩ := selected_integral l v Y g Q hg hc.symm hn.symm
      rw [rest_symm l v Y g Q hc] at he'
      have hp : paidEdge l v Y g κ a x = fun ω =>
          1/2 * selected l v Y g Q x (x+ee a) ω +
          1/2 * selected l v Y g Q (x+ee a) x ω := funext fun _ => ite_eq_left ⟨hc,hy⟩
      rw [hp]
      refine ⟨(hi.const_mul _).add (hj.const_mul _),hr,?_⟩
      have hz : crowdEdge l v Y g a x = 0 := ite_eq_right fun h => h.2 hy
      rw [hz,zero_add,integral_add (hi.const_mul _) (hj.const_mul _),
        integral_const_mul,integral_const_mul,he,he']
      ring
    · have hp : paidEdge l v Y g κ a x = fun _ => 0 := funext fun _ => ite_eq_right fun h => hy h.2
      have hz : crowdEdge l v Y g a x = sqn (hopVec g a x) := ite_eq_left ⟨hc,hy⟩
      rw [hp,hz,integral_zero,add_zero]
      exact ⟨integrable_zero _ _ _,hr,(rest_crowd l v Y g hg hL κ a x hc hy).symm⟩
  · have hr : restEdge l v Y g Q a x = fun _ => 0 := funext fun _ => ite_eq_right hc
    have hp : paidEdge l v Y g κ a x = fun _ => 0 := funext fun _ => ite_eq_right fun h => hc h.1
    have hz : crowdEdge l v Y g a x = 0 := ite_eq_right fun h => hc h.1
    rw [hr,hp,hz,zero_add]
    exact ⟨integrable_zero _ _ _,integrable_zero _ _ _,rfl⟩

def paidSum (κ : ℝ) (ω : Ω) := ∑ a, ∑ x, paidEdge l v Y g κ a x ω

lemma paid_integral (hg : IsHoleFamily Y g) (hL : 4 ≤ L) (κ : ℝ) :
    Integrable (paidSum l v Y g κ) μ ∧
    (∑ a, ∑ x, crowdEdge l v Y g a x) + (∫ ω, paidSum l v Y g κ ω ∂μ) =
      ∫ ω, restP l v Y (useCell l v Y κ) g ω ∂μ := by
  have h := edge_integral l v Y g hg hL κ
  have i1 (a : Fin 2) := integrable_finsetSum Finset.univ fun x _ => (h a x).1
  have i2 (a : Fin 2) := integrable_finsetSum Finset.univ fun x _ => (h a x).2.1
  refine ⟨integrable_finsetSum Finset.univ fun a _ => i1 a,?_⟩
  unfold paidSum
  simp_rw [rest_eq]
  rw [integral_finsetSum _ fun a _ => i1 a,integral_finsetSum _ fun a _ => i2 a,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun x _ => (h a x).1,integral_finsetSum _ fun x _ => (h a x).2.1,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => (h a x).2.2

end SquareTJ.Large31
