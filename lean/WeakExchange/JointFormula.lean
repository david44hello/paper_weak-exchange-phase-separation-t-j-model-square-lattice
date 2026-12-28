-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointGluingEnergy
public import WeakExchange.JointCount
import Mathlib

/-! # Lemma 13.1 for measurable spatial data on the two exteriors -/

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
local instance instDecidableEqSitesJointGluingEnergy {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

variable {K H : Type} [Fintype H] {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}

namespace Gluing
variable (G : Gluing R w ς kc s r K H)

/-- The two exterior exchange and coherent readings, the weighted Whitney
operators, and a patched Slater sea give one normalized purified wave.
The kinetic terms are the two full exterior sums with their interfaces
and the sea (expanded in seaEnergy_eq). The three hole counts and all
three energies are individually integrable. -/
theorem lemma_13_1 (hτ : 0 < τ) (hs : SectorMixture r.wave) :
    let μ := readMeasure I τ P ι
    let ν := readMeasure J τ P' ι'
    ∃ Ξ : TJConf (Sites d L) → EuclideanSpace ℂ (TJConf (Sites d L)),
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
  obtain ⟨Ξ,hΞ,hi,hj,hn,hi',hj',_,hall⟩ := G.exists_wave hτ hs
  obtain ⟨h₁,h₂,h₃,hc⟩ := G.count_integrals hτ hs hΞ
  exact ⟨Ξ,hΞ,hn,hi,hj,hi',hj',hall,h₁,h₂,h₃,hc,G.kinetic_integrals hτ hs hΞ⟩

end Gluing
end WeakExchange.JointState
