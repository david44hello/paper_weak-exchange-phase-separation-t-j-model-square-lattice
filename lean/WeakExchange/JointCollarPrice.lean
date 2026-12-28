-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointSeaAverage
public import WeakExchange.JointVariation
import Mathlib

/-! # Surface comparison with actual collars, patches and free cells -/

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
local instance instDecidableEqSitesJCPrice {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

variable {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}
namespace CollarData
variable (C : CollarData R w ς kc s r)

abbrev glue (μ : ℝ) := C.profile.assemble μ

/-- The price comparison on the actual input waves, with the NN sea,
measurable non-full regions, and exchange gain charged on both bands.
Only the oscillation of the Whitney directions on the indicated sets
is needed for the angular condition. -/
theorem compare {l : ℕ} (hl : 1 ≤ l) (hL : 2*l+2 ≤ L)
    (hb : Boxes l P) (hb' : Boxes l P')
    (hτ : 0 < τ) (h₁ : SectorMixture s.wave) (h₂ : SectorMixture r.wave)
    {μ : ℝ} (hμ : 0 ≤ μ) (hRL : R ≤ L) (hw : 24 ≤ w) (hwR : 64 ≤ w*R) (hwL : w*R ≤ 32*L)
    (hv : ∀ᵐ ω ∂Gluing.productMeasure I J τ P P' ι ι',
      SlowOn R w I (C.N ω.1) (s.dir ς kc ω.1) ∧ SlowOn R w J (C.N' ω.2) (r.dir ς kc ω.2)) :
    let ν := readMeasure I τ P ι
    let ρ := readMeasure J τ P' ι'
    ∃ Ξ : TJConf (Sites d L) → EuclideanSpace ℂ (Fin (Fintype.card (Sites d L) + 1) × TJConf (Sites d L)),
      SectorMixture Ξ ∧ nsq Ξ = 1 ∧ Resolves (ν.prod ρ) (C.glue μ).wave Ξ ∧
      complexReduced I Ξ = complexReduced I s.wave ∧ complexReduced J Ξ = complexReduced J r.wave ∧
      surfaceEnergy d R μ Finset.univ Ξ ≤
        surfaceEnergy d R μ I s.wave + surfaceEnergy d R μ J r.wave +
        (∫ ω, Gluing.sidePrice C.left I J R w ς μ kc ω ∂ν) +
        (∫ ω, Gluing.sidePrice C.right I J R w ς μ kc ω ∂ρ) +
        (∫ ω, C.seaCost μ ω ∂ν.prod ρ) +
        (exchangeDensity d.toNat * (layer I J).card -
          freeRate d l * (∫ ω, (C.glue μ).freeCount ω ∂ν.prod ρ) +
          exchangeDensity d.toNat / (2*d.toReal) *
            ((boundary d L I).card + ((boundary d L J).card:ℝ))) / R^d.toNat := by
  intro ν ρ
  obtain ⟨Ξ,hsec,hn,hr,hi,hj,he⟩ := (C.glue μ).surface_comparison hτ (by omega) h₁ h₂
    μ (freeRate d l) (C.free_lower hl hL hb hb')
  have hs := C.average_sea hτ h₂ hμ hRL hwR hwL
    (hv.mono fun ω h => C.patch_variation hw hwR ω h.1 h.2)
  exact ⟨Ξ,hsec,hn,hr,hi,hj,he.trans (add_le_add (add_le_add le_rfl hs) le_rfl)⟩

end CollarData
end WeakExchange.JointState
