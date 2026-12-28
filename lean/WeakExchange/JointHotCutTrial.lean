-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutWave
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open HubbardTexture (sq2)
open MeasureTheory
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesTrial {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {w ς : ℝ} {kc : ℕ} {P' : Finset (Region d L)} {ι' κ' : Type}
    [Fintype ι'] [DecidableEq ι'] [Fintype κ'] {K H : Type} [Fintype H]
    {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}
    (G : Gluing R w ς kc s r K H) (S : Region d L) (σ : Fin 2)

set_option maxHeartbeats 1600000 in
/-- Purification after the change, with the removed first marginal and unchanged
second marginal. No measurability or integrability of the new wave is assumed. -/
theorem exists_trial (hτ : 0 < τ) (h₁ : SectorMixture s.wave) (h₂ : SectorMixture r.wave) :
    ∃ Ξ : Output d L, SectorMixture Ξ ∧ nsq Ξ = 1 ∧
      Resolves (Gluing.productMeasure I J τ P P' ι ι') (trial G S σ) Ξ ∧
      complexReduced I Ξ = complexReduced I (removed s R S σ).wave ∧
      complexReduced J Ξ = complexReduced J r.wave ∧
      SameReducedState I Ξ (removed s R S σ).wave ∧ SameReducedState J Ξ r.wave := by
  let a := removed s R S σ
  have h₀ : SectorMixture a.wave := h₁.remove (stdSign _) σ (thetaS d R S I)
  obtain ⟨Ξ,hres,hi,hj,hn,hi',hj',_⟩ :=
    joint_read_product G.hd hτ a.disjoint r.disjoint a.outside r.outside
      a.wave a.unit r.wave r.unit h₂ a.cell r.cell
      (fun ω => s.T (layer I J) ς kc ω.1)
      (fun ω => s.contraction (X := layer I J) Finset.inter_subset_left G.hς G.divides ω.1)
      (fun ω => r.T (layer I J) ς kc ω.2)
      (fun ω => r.contraction (X := layer I J) Finset.inter_subset_right G.hς G.divides ω.2)
      (fun ω => keep s R w S ω.1) (fun ω => r.keep R w ω.2)
      G.weight (fun ω z _ => budget G S ω z) G.gamma G.positive G.bounded
      G.free G.subset (vanish G S) G.state G.unit G.spin (fun ω z hz _ => G.norm ω z hz)
      (fun x y => (s.mT _ ς kc x y).comp measurable_fst)
      (fun x y => (r.mT _ ς kc x y).comp measurable_snd)
      (fun x => ((s.mKeep R w x).comp measurable_fst).mul
        (measurable_const (a := globalChiS R S x)))
      (fun x => (r.mKeep R w x).comp measurable_snd)
      G.mWeight G.mGamma G.mFree G.mState G.mSpin
  have hres' : Resolves (Gluing.productMeasure I J τ P P' ι ι') (trial G S σ) Ξ := hres
  have hF : ∀ ω, SectorMixture (trial G S σ ω) := fun ω =>
    jointWaveFixed_sectors G.hd (a.f ω.1) (r.f ω.2)
      (s.contraction (X := layer I J) Finset.inter_subset_left G.hς G.divides ω.1)
      (r.contraction (X := layer I J) Finset.inter_subset_right G.hς G.divides ω.2)
      (keep s R w S ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => budget G S ω z)
      (G.positive ω) (G.bounded ω) (G.free ω) (G.state ω) (G.spin ω)
      (readFock_mixture I a.cell a.wave h₀ ω.1) (readFock_mixture J r.cell r.wave h₂ ω.2)
  have hr := hres'.number_real hF
  exact ⟨byNumber Ξ,byNumber_mixture Ξ,(byNumber_nsq Ξ).trans hn,hres'.number hF,
    byNumber_preserves I h₀ hi,byNumber_preserves J h₂ hj,Eq.trans (hr I) hi',Eq.trans (hr J) hj'⟩

end WeakExchange.JointHotCut
