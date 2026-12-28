-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointState
import Mathlib

/-! # Integrating the kinetic energy outside the retained regions -/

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

local instance instDecidableEqSitesKinInt {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {Ω : Type*} [MeasurableSpace Ω] {κ κ' : Type}
    [Fintype κ] [Fintype κ'] {μ : Measure Ω}
    {F : Ω → TJConf (Sites d L) → EuclideanSpace ℂ κ}
    {Ξ : TJConf (Sites d L) → EuclideanSpace ℂ κ'}
    (h : Resolves μ F Ξ)

include h

lemma Resolves.integrable_ordered (ηx ηy : Sites d L) :
    Integrable (fun ω => ordCost (stdSign _) ηx ηy (F ω)) μ := by
  have hInt := h.2.2.2.2.1
  have hterm : ∀ η : TJConf (Sites d L),
      Integrable (fun ω =>
        if η ηx = none then
          if η ηy = none then ‖F ω η‖ ^ 2
          else (1 / 2) * ‖F ω (swapAt ηx ηy η) - holeSign (stdSign _) ηx ηy η • F ω η‖ ^ 2
        else 0) μ := by
    intro η
    by_cases hx : η ηx = none
    · simp only [ite_eq_left hx]
      by_cases hy : η ηy = none
      · simp only [ite_eq_left hy]
        simpa [real_inner_self_eq_norm_sq] using integrable_inner_real_of_complex hInt η η
      · simp only [ite_eq_right hy]
        let c := holeSign (stdSign _) ηx ηy η
        have hi1 := integrable_inner_real_of_complex hInt (swapAt ηx ηy η) (swapAt ηx ηy η)
        have hi2 := (integrable_inner_real_of_complex hInt (swapAt ηx ηy η) η).const_mul (2 * c)
        have hi3 := (integrable_inner_real_of_complex hInt η η).const_mul (c ^ 2)
        refine (((hi1.sub hi2).add hi3).const_mul (1 / 2 : ℝ)).congr (ae_of_all _ fun ω => ?_)
        dsimp only [Pi.add_apply, Pi.sub_apply]
        symm
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        ring
    · simp only [ite_eq_right hx]
      exact integrable_zero _ _ _
  exact integrable_finsetSum _ fun η _ => hterm η

lemma Resolves.integrable_kinetic (Y : Region d L) :
    Integrable (fun ω => kinetic d Y (F ω)) μ :=
  integrable_finsetSum _ fun e _ => h.integrable_ordered e.1 e.2

theorem Resolves.kinetic_excess (I J : Region d L) :
    kinetic d Finset.univ Ξ - kinetic d I Ξ - kinetic d J Ξ =
      ∫ ω, kinetic d Finset.univ (F ω) - kinetic d I (F ω) - kinetic d J (F ω) ∂μ := by
  have hsub : Integrable (fun ω => kinetic d Finset.univ (F ω) - kinetic d I (F ω)) μ :=
    (h.integrable_kinetic Finset.univ).sub (h.integrable_kinetic I)
  rw [integral_sub hsub (h.integrable_kinetic J),integral_sub (h.integrable_kinetic Finset.univ)
    (h.integrable_kinetic I),h.1,h.1,h.1]

end WeakExchange.JointState
