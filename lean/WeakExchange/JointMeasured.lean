-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointCollarPrice
public import WeakExchange.JointSlow
import Mathlib

/-! # Measured collars with all spatial choices made by the construction -/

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
local instance instDecidableEqSitesJMeasured {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

variable {ζ η : ℝ} {u : Spinor}
variable {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}

namespace SpinScales

variable (H : SpinScales d L R w ς ζ η kc) (K K' : Cells d L R w)
    (s : Side I τ P ι κ) (r : Side J τ P' ι' κ')
    (hu : sq2 u = 1) (hg : Wide R (2*w) I J)

/-- The non-full regions use the normalized one-particle matrices
of the actual exterior readings. Replaces both preliminary masks. -/
def collar : CollarData R w ς kc s r where
  hR := H.hR
  hw := by linarith [H.hw]
  hς := H.hς
  small := H.small
  divides := H.divides
  gap := hg
  u := u
  hu := hu
  N := s.nonfull K η
  N' := r.nonfull K' η
  hN := s.mNonfull K η
  hN' := r.mNonfull K' η

theorem variation (hwR : 64 ≤ w*R) (ω : ReadPair I J τ P P' ι ι') :
    (H.collar K K' s r hu hg).profile.smallVariation ω :=
  (H.collar K K' s r hu hg).patch_variation H.hw hwR ω (s.slow H K ω.1) (r.slow H K' ω.2)

/-- Comparison before estimating the separate collar integrals. The
assumptions contain no spin regularity, density or price bounds. -/
theorem measured_comparison {l : ℕ} (hl : 1 ≤ l) (hL : 2*l+2 ≤ L)
    (hb : Boxes l P) (hb' : Boxes l P')
    (hτ : 0 < τ) (h₁ : SectorMixture s.wave) (h₂ : SectorMixture r.wave)
    {μ : ℝ} (hμ : 0 ≤ μ) (hRL : R ≤ L) (hwR : 64 ≤ w*R) (hwL : w*R ≤ 32*L) :
    let C := H.collar K K' s r hu hg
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
            ((boundary d L I).card + ((boundary d L J).card:ℝ))) / R^d.toNat :=
  (H.collar K K' s r hu hg).compare hl hL hb hb' hτ h₁ h₂ hμ hRL H.hw hwR hwL
    (ae_of_all _ fun ω => ⟨s.slow H K ω.1,r.slow H K' ω.2⟩)

end SpinScales
end WeakExchange.JointState
