-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointCollar
import Mathlib

/-! # Agreement of the weights in the kinetic formula and the price estimate -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

variable {d : Dim} {L : ℕ} {I : Region d L}

theorem depth_eq (h : I.Nonempty) (R : ℝ) (x : Sites d L) :
    depth R I x = GluePrice.rescaledDist R I x := by
  simp only [depth,Whitney.torusDist,GluePrice.rescaledDist,GluePrice.distSet,dite_eq_left h]

theorem retained_eq (h : I.Nonempty) (R w : ℝ) (N : Region d L) (x : Sites d L) :
    retained R w I (GluePrice.gWeight R N) x = GluePrice.keepWeight R w I N x := by
  rw [retained,depth_eq h]
  rfl

theorem oneSideSeaWeight_eq (h : I.Nonempty) (R w : ℝ) (p : Fin 3 → ℝ)
    (N : Region d L) (n : Sites d L → Fin 3 → ℝ) (x : Sites d L) :
    oneSideSeaWeight w (depth R I x) (GluePrice.gWeight R N x) (GluePrice.gpWeight w p n x) =
      GluePrice.seaWeightOne R w p I N n x := by
  rw [depth_eq h,oneSideSeaWeight,GluePrice.seaWeightOne,GluePrice.phi1Comp_eq_sqrt]
  split
  · rfl
  · next hn =>
      rw [GluePrice.ramp01,max_eq_right (sub_nonneg.mpr (le_of_not_ge hn))]

theorem seaWeightTwo_eq {J : Region d L} (hi : I.Nonempty) (hj : J.Nonempty) (R w : ℝ)
    (p : Fin 3 → ℝ) (N N' : Region d L) (n n' : Sites d L → Fin 3 → ℝ) (x : Sites d L) :
    oneSideSeaWeight w (depth R I x) (GluePrice.gWeight R N x) (GluePrice.gpWeight w p n x) *
      oneSideSeaWeight w (depth R J x) (GluePrice.gWeight R N' x) (GluePrice.gpWeight w p n' x) =
      GluePrice.seaWeightTwo R w p I N n J N' n' x := by
  rw [oneSideSeaWeight_eq hi,oneSideSeaWeight_eq hj]
  rfl

end WeakExchange.JointState
