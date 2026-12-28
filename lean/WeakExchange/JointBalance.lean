-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointFreeExchange
public import WeakExchange.JointMixture
import Mathlib

/-! # A surface energy comparison on the common purification -/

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
local instance instDecidableEqSitesJointFreeExchange {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

variable {K H : Type} [Fintype H] {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}

namespace Gluing
variable (G : Gluing R w ς kc s r K H)

def sidePrice {P₁ : Finset (Region d L)} {ι₁ κ₁ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype κ₁] (u : Side W τ P₁ ι₁ κ₁) (I J : Region d L)
    (R w ς μ : ℝ) (kc : ℕ) (ω : ReadSpace W τ P₁ ι₁) : ℝ :=
  R^2 * u.charge R w ς kc ω - μ * sideCount u I J R w ς kc ω

def seaPrice (μ : ℝ) (ω : ReadPair I J τ P P' ι ι') : ℝ :=
  R^2 * G.seaEnergy ω - μ * G.seaCount ω

/-- The surface comparison before estimating the exterior and sea integrals.
The singlet assumption concerns the input spin state on the free cells only. -/
theorem surface_comparison (hτ : 0 < τ) (hL : 4 ≤ L)
    (h₁ : SectorMixture s.wave) (h₂ : SectorMixture r.wave)
    (μ b : ℝ) (hfree : ∀ ω, b * (G.free ω).card ≤
      freeRegionSinglets (G.free ω) (G.free ω) (G.state ω)) :
    let ν := readMeasure I τ P ι
    let ρ := readMeasure J τ P' ι'
    ∃ Ξ : TJConf (Sites d L) → EuclideanSpace ℂ (Fin (Fintype.card (Sites d L) + 1) × TJConf (Sites d L)),
      SectorMixture Ξ ∧ nsq Ξ = 1 ∧ Resolves (ν.prod ρ) G.wave Ξ ∧
      complexReduced I Ξ = complexReduced I s.wave ∧ complexReduced J Ξ = complexReduced J r.wave ∧
      surfaceEnergy d R μ Finset.univ Ξ ≤
        surfaceEnergy d R μ I s.wave + surfaceEnergy d R μ J r.wave +
        (∫ ω, sidePrice s I J R w ς μ kc ω ∂ν) +
        (∫ ω, sidePrice r I J R w ς μ kc ω ∂ρ) +
        (∫ ω, G.seaPrice μ ω ∂ν.prod ρ) +
        (exchangeDensity d.toNat * (layer I J).card - b * (∫ ω, G.freeCount ω ∂ν.prod ρ) +
          exchangeDensity d.toNat / (2*d.toReal) *
            ((boundary d L I).card + ((boundary d L J).card:ℝ))) / R^d.toNat := by
  intro ν ρ
  obtain ⟨Ξ,hsec,hres,hn,hi,hj,hri,hrj,hall,ha,hb,hc,ho,hp,hq,he,ht⟩ :=
    G.lemma_13_1_mixture hτ h₁ h₂
  refine ⟨Ξ,hsec,hn,hres,hi,hj,?_⟩
  have hex := G.exchange_bound hres hn hL hτ b hfree
  rw [← hri.surfaceEnergy_eq R μ (Finset.Subset.refl I),
    ← hrj.surfaceEnergy_eq R μ (Finset.Subset.refl J)]
  simp only [GluePrice.surfaceEnergy_eq_kin_occ_add_exchangeExcess,sidePrice,seaPrice]
  rw [integral_sub (hp.const_mul _) (ha.const_mul _),
    integral_sub (hq.const_mul _) (hb.const_mul _),
    integral_sub (he.const_mul _) (hc.const_mul _)]
  have hh : occupation d Finset.univ Ξ =
      occupation d I Ξ + occupation d J Ξ + occupation d (layer I J) Ξ :=
    occupation_univ_eq_add_layer G.hd Ξ
  simp only [integral_const_mul]
  rw [hh,ho]
  linear_combination hex + R^2 * ht

end Gluing
end WeakExchange.JointState
