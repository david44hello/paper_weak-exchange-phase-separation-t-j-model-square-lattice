-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointSlater
import Mathlib

/-! # Entrywise measurability of exterior powers, wedges, and the Slater mixture -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

variable {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma measurable_secondKet {V : Ω → Matrix β α ℂ}
    (h : ∀ i j, Measurable (fun ω => V ω i j)) (S : Finset α) (T : Finset β) :
    Measurable (fun ω => secondQuant (V ω) (fockKet S) T) := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
    simp only [fockKet_empty, secondQuant_fockVac]
    exact measurable_const
  | @insert a S ha ih =>
    have hcre (V : Matrix β α ℂ) : secondQuant V (fockKet (insert a S)) =
        (jwSign a S : ℂ) • rotCre (fun b => V b a) (secondQuant V (fockKet S)) := by
      have h1 := rotCre_secondQuant V a (fockKet S)
      rw [create_fockKet, ite_eq_right ha, map_smul] at h1
      have hsq : (jwSign a S : ℂ) * (jwSign a S : ℂ) = 1 := by
        exact_mod_cast jwSign_mul_self a S
      have hmul := congrArg ((jwSign a S : ℂ) • ·) h1
      simp only [smul_smul, hsq, one_smul] at hmul
      exact hmul.symm
    simp only [hcre, rotCre, LinearMap.sum_apply, LinearMap.smul_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
    refine measurable_const.mul (Finset.measurable_sum _ fun b _ => (h b a).mul ?_)
    simp only [create_apply]
    by_cases hb : b ∈ T
    · simp only [ite_eq_left hb]
      exact measurable_const.mul (ih _)
    · simp only [ite_eq_right hb]
      exact measurable_const

lemma measurable_secondQuant {V : Ω → Matrix β α ℂ} {u : Ω → Fock α}
    (h : ∀ i j, Measurable (fun ω => V ω i j)) (hu : ∀ S, Measurable (fun ω => u ω S))
    (T : Finset β) : Measurable (fun ω => secondQuant (V ω) (u ω) T) := by
  have he (ω : Ω) : secondQuant (V ω) (u ω) T =
      ∑ S, u ω S * secondQuant (V ω) (fockKet S) T := by
    conv_lhs => rw [fock_decomp (u ω)]
    simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
  simp_rw [he]
  exact Finset.measurable_sum _ fun S _ => (hu S).mul (measurable_secondKet h S T)

lemma measurable_wedge {u : Ω → Fock α} {v : Ω → Fock β}
    (hu : ∀ S, Measurable (fun ω => u ω S)) (hv : ∀ S, Measurable (fun ω => v ω S))
    (T : Finset (α ⊕ β)) : Measurable (fun ω => fockWedge (u ω) (v ω) T) := by
  have he (ω : Ω) : fockWedge (u ω) (v ω) T =
      ∑ S, u ω S * ∑ R, v ω R * fockWedge (fockKet S) (fockKet R) T := by
    conv_lhs => rw [fock_decomp (u ω),fock_decomp (v ω)]
    simp only [fockWedge_sum_left, fockWedge_smul_left]
    simp only [map_sum, map_smul,
      WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [he]
  exact Finset.measurable_sum _ fun S _ => (hu S).mul
    (Finset.measurable_sum _ fun R _ => (hv R).mul measurable_const)

lemma measurable_unwrap {u : Ω → Fock (α ⊕ β)}
    (hu : ∀ S, Measurable (fun ω => u ω S)) (A : Finset α) (B : Finset β) :
    Measurable (fun ω => unwrapWedge (u ω) A B) := by
  simp only [unwrapWedge,PiLp.inner_apply,RCLike.inner_apply]
  exact Finset.measurable_sum _ fun T _ => (hu T).mul measurable_const

lemma measurable_seaInput {γ : Ω → Matrix α α ℂ} (h : ∀ ω, (γ ω).PosSemidef)
    (h' : ∀ ω, (1 - γ ω).PosSemidef) (hm : ∀ i j, Measurable (fun ω => γ ω i j)) :
    Measurable (fun ω => seaInput (h ω) (h' ω)) :=
  (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => hm i j).subtype_mk

lemma measurable_seaWeight {a : Ω → SeaInput α} (h : Measurable a) (S : Finset α) :
    Measurable (fun ω => seaWeight (a ω) S) := by
  have hm (i : α) : Measurable fun ω => ((seaSpectrum (a ω)).2 i).val :=
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp (seaSpectrum_measurable.comp h).snd)
  exact (Finset.measurable_prod _ fun i _ => hm i).mul
    (Finset.measurable_prod _ fun i _ => measurable_const.sub (hm i))

lemma measurable_seaDet {a : Ω → SeaInput α} (h : Measurable a) (S T : Finset α) :
    Measurable (fun ω => seaDet (a ω) S T) := by
  apply measurable_secondKet (V := fun ω => frame (seaSpectrum (a ω))) _ S T
  intro i j
  exact measurable_subtype_coe.comp ((measurable_pi_apply j).comp
    ((measurable_pi_apply i).comp (seaSpectrum_measurable.comp h).fst))

end WeakExchange.JointState
