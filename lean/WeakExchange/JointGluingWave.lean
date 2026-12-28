-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointGluing
import Mathlib

/-! # The joint wave of the two readings and its three-term occupation -/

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
local instance instDecidableEqSitesJointGluing {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

variable {K H : Type} [Fintype H] {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}

namespace Gluing
variable (G : Gluing R w ς kc s r K H)

abbrev productMeasure (I J : Region d L) (τ : ℝ) (P P' : Finset (Region d L))
    (ι ι' : Type) [Fintype ι] [Fintype ι'] :=
  (readMeasure I τ P ι).prod (readMeasure J τ P' ι')

def wave (ω : ReadPair I J τ P P' ι ι') :=
  jointWaveFixed G.hd (s.f ω.1) (r.f ω.2)
    (s.contraction (X := layer I J) Finset.inter_subset_left G.hς G.divides ω.1)
    (r.contraction (X := layer I J) Finset.inter_subset_right G.hς G.divides ω.2)
    (s.keep R w ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => G.budget ω z)
    (G.positive ω) (G.bounded ω) (G.free ω) (G.state ω) (G.spin ω)

def channelCount {W : Region d L} {ι₁ κ₁ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype κ₁]
    {P₁ : Finset (Region d L)} (u : Side W τ P₁ ι₁ κ₁) (ω : ReadSpace W τ P₁ ι₁)
    (v : Sites d L → Spinor) (I J : Region d L) (R w ς : ℝ) (kc : ℕ) : ℝ :=
  ∑ z : ↥(layer I J), ∑ a, ∑ i, ∑ Y,
    sq2 (modTexVec (u.keep R w ω) (u.T (layer I J) ς kc ω) v (u.f ω i a) Y z)

def count (ω : ReadPair I J τ P P' ι ι') : ℝ :=
  r.mass ω.2 * channelCount s ω.1 (G.spin ω) I J R w ς kc +
  s.mass ω.1 * channelCount r ω.2 (G.spin ω) I J R w ς kc +
  (s.mass ω.1 * r.mass ω.2) * (∑ z : ↥(layer I J), (G.weight ω z.val)^2 * (G.gamma ω z z).re)

set_option maxHeartbeats 1600000 in
theorem exists_wave (hτ : 0 < τ)
    (hs : SectorMixture r.wave) :
    ∃ Ξ : TJConf (Sites d L) → EuclideanSpace ℂ (TJConf (Sites d L)),
      Resolves (productMeasure I J τ P P' ι ι') G.wave Ξ ∧
      complexReduced I Ξ = complexReduced I s.wave ∧
      complexReduced J Ξ = complexReduced J r.wave ∧ nsq Ξ = 1 ∧
      SameReducedState I Ξ s.wave ∧ SameReducedState J Ξ r.wave ∧
      (occupation d (layer I J) Ξ = ∫ ω, G.count ω ∂productMeasure I J τ P P' ι ι') ∧
      occupation d Finset.univ Ξ = occupation d I s.wave + occupation d J r.wave +
        occupation d (layer I J) Ξ := by
  obtain ⟨Ξ,hres,hi,hj,hn,hi',hj',_,_,_,_,hocc,hall⟩ :=
    joint_read_product G.hd hτ s.disjoint r.disjoint s.outside r.outside
      s.wave s.unit r.wave r.unit hs s.cell r.cell
      (fun ω => s.T (layer I J) ς kc ω.1)
      (fun ω => s.contraction Finset.inter_subset_left G.hς G.divides ω.1)
      (fun ω => r.T (layer I J) ς kc ω.2)
      (fun ω => r.contraction Finset.inter_subset_right G.hς G.divides ω.2)
      (fun ω => s.keep R w ω.1) (fun ω => r.keep R w ω.2)
      G.weight (fun ω z _ => G.budget ω z) G.gamma G.positive G.bounded
      G.free G.subset G.vanish G.state G.unit G.spin (fun ω z hz _ => G.norm ω z hz)
      (fun x y => (s.mT _ ς kc x y).comp measurable_fst)
      (fun x y => (r.mT _ ς kc x y).comp measurable_snd)
      (fun x => (s.mKeep R w x).comp measurable_fst)
      (fun x => (r.mKeep R w x).comp measurable_snd)
      G.mWeight G.mGamma G.mFree G.mState G.mSpin
  exact ⟨Ξ,hres,hi,hj,hn,hi',hj',hocc,hall⟩

end Gluing
end WeakExchange.JointState
