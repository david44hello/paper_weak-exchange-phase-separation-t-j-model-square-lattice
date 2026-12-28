-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointNumberTrace
import Mathlib

/-! # Both input mixtures and the output mixture in Lemma 13.1 -/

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
open HubbardDoping.Spin (Label)
local instance instDecidableEqSitesMixture {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

variable {K H : Type} [Fintype H] {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}


section Number
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → TJConf (Sites d L) → EuclideanSpace ℂ κ}
    {Ξ : TJConf (Sites d L) → EuclideanSpace ℂ κ'}
    (hr : Resolves μ F Ξ) (hF : ∀ ω, SectorMixture (F ω))

include hr hF

lemma Resolves.number_inner (η ζ : TJConf (Sites d L)) :
    ⟪byNumber Ξ η,byNumber Ξ ζ⟫_ℂ = ⟪Ξ η,Ξ ζ⟫_ℂ := by
  rw [byNumber_inner]
  split
  · rfl
  · next h =>
    rw [hr.2.2.2.2.2]
    simp only [fun ω => (hF ω).inner h,integral_zero]

lemma Resolves.number_real (Y : Region d L) : SameReducedState Y (byNumber Ξ) Ξ := by
  funext a b
  simp only [reducedDensity,euclid_inner_real_eq_re,hr.number_inner hF]

theorem Resolves.number : Resolves μ F (byNumber Ξ) := by
  refine ⟨?_,?_,?_,?_,hr.2.2.2.2.1,?_⟩
  · exact fun Y => ((hr.number_real hF Y).kinetic_eq (Finset.Subset.refl Y)).trans (hr.1 Y)
  · exact fun Y => ((hr.number_real hF Y).occupation_eq (Finset.Subset.refl Y)).trans (hr.2.1 Y)
  · exact fun Y => ((hr.number_real hF Y).singlets_eq (Finset.Subset.refl Y)).trans (hr.2.2.1 Y)
  · exact fun b x y => (byNumber_ordCost Ξ b x y).trans (hr.2.2.2.1 b x y)
  · exact fun η ζ => (hr.number_inner hF η ζ).trans (hr.2.2.2.2.2 η ζ)
end Number

namespace Gluing
variable (G : Gluing R w ς kc s r K H)

/-- When both input waves are mixtures of fixed-count components, the
output also admits an explicit purification by total hole count. -/
theorem lemma_13_1_mixture (hτ : 0 < τ) (h₁ : SectorMixture s.wave) (h₂ : SectorMixture r.wave) :
    let μ := readMeasure I τ P ι
    let ν := readMeasure J τ P' ι'
    ∃ Ξ : TJConf (Sites d L) → EuclideanSpace ℂ (Fin (Fintype.card (Sites d L) + 1) × TJConf (Sites d L)),
      SectorMixture Ξ ∧
      Resolves (μ.prod ν) G.wave Ξ ∧ nsq Ξ = 1 ∧
      complexReduced I Ξ = complexReduced I s.wave ∧
      complexReduced J Ξ = complexReduced J r.wave ∧
      SameReducedState I Ξ s.wave ∧ SameReducedState J Ξ r.wave ∧
      occupation d Finset.univ Ξ = occupation d I s.wave + occupation d J r.wave +
        occupation d (layer I J) Ξ ∧
      Integrable (sideCount s I J R w ς kc) μ ∧
      Integrable (sideCount r I J R w ς kc) ν ∧ Integrable G.seaCount (μ.prod ν) ∧
      occupation d (layer I J) Ξ =
        (∫ ω, sideCount s I J R w ς kc ω ∂μ) +
        (∫ ω, sideCount r I J R w ς kc ω ∂ν) + (∫ ω, G.seaCount ω ∂μ.prod ν) ∧
      Integrable (s.charge R w ς kc) μ ∧
      Integrable (r.charge R w ς kc) ν ∧ Integrable G.seaEnergy (μ.prod ν) ∧
      kinetic d Finset.univ Ξ - kinetic d I Ξ - kinetic d J Ξ =
        (∫ ω, s.charge R w ς kc ω ∂μ) + (∫ ω, r.charge R w ς kc ω ∂ν) +
        (∫ ω, G.seaEnergy ω ∂μ.prod ν) := by
  intro μ ν
  obtain ⟨Ξ,hΞ,hn,hi,hj,hri,hrj,hall,ha,hb,hc,ho,hp,hq,he,ht⟩ :=
    G.lemma_13_1 hτ h₂
  have hF := G.mixture h₁ h₂
  have hreal := hΞ.number_real hF
  refine ⟨byNumber Ξ,byNumber_mixture Ξ,hΞ.number hF,(byNumber_nsq Ξ).trans hn,
    byNumber_preserves I h₁ hi,byNumber_preserves J h₂ hj,?_,?_,?_,ha,hb,hc,?_,hp,hq,he,?_⟩
  · exact Eq.trans (hreal I) hri
  · exact Eq.trans (hreal J) hrj
  · rw [(hreal Finset.univ).occupation_eq (Finset.Subset.refl _),
      (hreal (layer I J)).occupation_eq (Finset.Subset.refl _),hall]
  · exact ((hreal _).occupation_eq (Finset.Subset.refl _)).trans ho
  · rw [(hreal Finset.univ).kinetic_eq (Finset.Subset.refl _),
      (hreal I).kinetic_eq (Finset.Subset.refl _),(hreal J).kinetic_eq (Finset.Subset.refl _),ht]

end Gluing
end WeakExchange.JointState
