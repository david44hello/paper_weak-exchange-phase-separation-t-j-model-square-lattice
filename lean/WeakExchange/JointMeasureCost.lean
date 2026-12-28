-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointSeparate
import Mathlib

/-! # Measurability of individual channel and interface costs -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω]
local instance instDecidableEqSitesCost {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {I J W : Region d L} {κ : Type} [Fintype κ]
    {F : Ω → κ → TJConf ↥W → Fock ↥Wᶜ}
    {ξ : Ω → Sites d L → Spinor}
    (mF : ∀ i a Y, Measurable (fun ω => F ω i a Y))
    (mξ : ∀ x s, Measurable (fun ω => ξ ω x s))

lemma measurable_ann {V : Type} [Fintype V] [DecidableEq V] {u : Ω → Fock V}
    (hu : ∀ Y, Measurable fun ω => u ω Y) (z : V) (Y : Finset V) :
    Measurable (fun ω => annihilate z (u ω) Y) := by
  simp only [annihilate_apply]
  by_cases h : z ∈ Y
  · simp only [ite_eq_left h]
    exact measurable_const
  · simp only [ite_eq_right h]
    exact measurable_const.mul (hu _)

include mF mξ in
theorem measurable_boundarySum : Measurable fun ω => boundarySum (F ω) (ξ ω) := by
  unfold boundarySum
  refine Finset.measurable_sum _ fun e he => ?_
  have hm := Finset.mem_product.mp (Finset.mem_filter.mp he).1
  simp only [dite_eq_left hm,boundaryEdgeCost]
  let x : ↥W := ⟨e.1,hm.1⟩
  let y : ↥Wᶜ := ⟨e.2,hm.2⟩
  refine Finset.measurable_sum _ fun a _ => ?_
  by_cases ha : a ⟨e.1,hm.1⟩ = none
  · simp only [ite_eq_left ha]
    refine Measurable.add (Finset.measurable_sum _ fun i _ => ?_)
      (Finset.measurable_sum _ fun i _ => ?_)
    · refine Finset.measurable_sum _ fun Y _ => ?_
      by_cases hY : (⟨e.2,hm.2⟩ : ↥Wᶜ) ∈ Y
      · simp only [ite_eq_left hY]
        exact (mF i a Y).norm.pow_const _
      · simp only [ite_eq_right hY]
        refine Finset.measurable_sum _ fun t _ => ?_
        exact ((measurable_const.mul (measurable_ann (mF i (Function.update a x (some t))) y Y)).sub
          ((mξ _ t).mul (measurable_const.mul (mF i a Y)))).norm.pow_const _
    · simp only [PiLp.norm_sq_eq_of_L2]
      exact Finset.measurable_sum _ fun Y _ => (measurable_ann (mF i a) y Y).norm.pow_const _
  · simp only [ite_eq_right ha]
    exact measurable_const

variable {T : Ω → Matrix ↥(layer I J) ↥Wᶜ ℂ} {φ : Ω → Sites d L → ℝ}
    (mφ : ∀ x, Measurable (fun ω => φ ω x))
    (mT : ∀ x y, Measurable (fun ω => T ω x y))

include mF mξ mφ mT in
omit [Fintype κ] in
lemma measurable_modTexVec (i : κ) (a : TJConf ↥W) (Y : Finset ↥Wᶜ)
    (z : ↥(layer I J)) (s : Fin 2) :
    Measurable fun ω => modTexVec (φ ω) (T ω) (ξ ω) (F ω i a) Y z s := by
  simp only [modTexVec,Pi.smul_apply,smul_eq_mul,Pi.star_apply,Complex.star_def]
  refine Measurable.mul (Measurable.mul
    (Complex.continuous_ofReal.measurable.comp (mφ _)) ?_)
    (Complex.continuous_conj.measurable.comp (mξ _ s))
  exact Finset.measurable_sum _ fun y _ => (mT z y).mul (measurable_ann (mF i a) y Y)

include mF mξ mφ mT in
lemma measurable_layer_channel :
    Measurable fun ω => layerPairs (channelPair (φ ω) (T ω) (ξ ω) (F ω)) := by
  unfold layerPairs
  refine Measurable.div_const (Finset.measurable_sum _ fun e he => ?_) _
  have hm := Finset.mem_product.mp (Finset.mem_filter.mp he).1
  simp only [dite_eq_left hm,channelPair,sq2,Pi.sub_apply]
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun Y _ => Finset.measurable_sum _ fun s _ => ?_
  exact ((measurable_modTexVec mF mξ mφ mT i a Y ⟨e.2,hm.2⟩ s).sub
    (measurable_modTexVec mF mξ mφ mT i a Y ⟨e.1,hm.1⟩ s)).norm.pow_const _

end WeakExchange.JointState
