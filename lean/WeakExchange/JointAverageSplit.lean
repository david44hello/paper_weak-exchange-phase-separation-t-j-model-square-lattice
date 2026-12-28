-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointExtra
import Mathlib

/-! # Two independent marginal costs with an explicit bulk remainder -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory Whitney Reading
local instance instDecidableEqSitesJASplit {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

lemma average_split {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {ρ : Measure Y} [SFinite ν] [SFinite ρ]
    {m a : X → ℝ} {n b : Y → ℝ} {f g : X × Y → ℝ}
    (hm : Integrable m ν) (hn : Integrable n ρ)
    (h₁ : (∫ x, m x ∂ν) = 1) (h₂ : (∫ y, n y ∂ρ) = 1)
    (ha : Integrable a ν) (hb : Integrable b ρ)
    (hf : Integrable f (ν.prod ρ)) (hg : Integrable g (ν.prod ρ))
    (A B C D : ℝ)
    (h : ∀ ω : X × Y, f ω + (A*(m ω.1*n ω.2) - B*g ω)/C ≤
      n ω.2*a ω.1 + m ω.1*b ω.2 + D*(m ω.1*n ω.2)) :
    (∫ ω, f ω ∂ν.prod ρ) + (A - B*(∫ ω, g ω ∂ν.prod ρ))/C ≤
      (∫ x, a x ∂ν) + (∫ y, b y ∂ρ) + D := by
  have hw := hm.mul_prod hn
  have he : (∫ ω : X × Y, m ω.1*n ω.2 ∂ν.prod ρ) = 1 := by
    rw [integral_prod_mul,h₁,h₂,mul_one]
  obtain ⟨hp,hq,hep,heq⟩ := independent_marginals hm hn h₁ h₂ ha hb
  have hh := integral_mono (hf.add (((hw.const_mul A).sub (hg.const_mul B)).div_const C))
    ((hp.add hq).add (hw.const_mul D)) h
  have hd : Integrable (fun ω => A*(m ω.1*n ω.2)-B*g ω) (ν.prod ρ) :=
    (hw.const_mul A).sub (hg.const_mul B)
  have hy : Integrable (fun ω => n ω.2*a ω.1 + m ω.1*b ω.2) (ν.prod ρ) := hp.add hq
  simp only [Pi.add_apply,Pi.sub_apply] at hh
  rw [integral_add hf (hd.div_const C),
    integral_add hy (hw.const_mul D),integral_add hp hq,integral_div,
    integral_sub (hw.const_mul A) (hg.const_mul B),hep,heq] at hh
  simpa only [integral_const_mul,he,mul_one] using hh

variable {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}
namespace CollarData
variable (C : CollarData R w ς kc s r)

theorem average_spatial (hτ : 0 < τ) (h : Separated R w I J) (μ b : ℝ) :
    let ν := readMeasure I τ P ι
    let ρ := readMeasure J τ P' ι'
    (∫ ω, C.seaCost μ ω ∂ν.prod ρ) +
      (exchangeDensity d.toNat * (layer I J).card -
        b * (∫ ω, (C.glue μ).freeCount ω ∂ν.prod ρ)) / R^d.toNat ≤
      (∫ ω, s.extra R w ς μ b kc C.u C.N ω ∂ν) +
      (∫ ω, r.extra R w ς μ b kc C.u C.N' ω ∂ρ) +
        bulkError R μ I J := by
  intro ν ρ
  have := readMeasure_sigma I τ P ι
  have := readMeasure_sigma J τ P' ι'
  have hw : 0 < w := by linarith [C.hw]
  obtain ⟨hi,hei⟩ := s.normal hτ
  obtain ⟨hj,hej⟩ := r.normal hτ
  refine average_split hi hj hei hej
    (s.extra_integrable R w ς kc C.u C.N C.hN hτ hw C.hς C.hu μ b)
    (r.extra_integrable R w ς kc C.u C.N' C.hN' hτ hw C.hς C.hu μ b)
    (C.integrable_seaCost hτ μ) ((C.glue μ).integrable_freeCount hτ) _ _ _ _ ?_
  intro ω
  change s.mass ω.1 * r.mass ω.2 * C.profile.price μ ω +
    (exchangeDensity d.toNat * (layer I J).card * (s.mass ω.1*r.mass ω.2) -
      b*(s.mass ω.1*r.mass ω.2 * (C.region ω).card))/R^d.toNat ≤ _
  unfold Side.extra
  have he := mul_le_mul_of_nonneg_left (C.spatial_le h μ b ω)
    (mul_nonneg (nsqSide_nonneg (s.f ω.1)) (nsqSide_nonneg (r.f ω.2)))
  change s.mass ω.1 * r.mass ω.2 * _ ≤ s.mass ω.1 * r.mass ω.2 * _ at he
  linear_combination he

end CollarData
end WeakExchange.JointState
