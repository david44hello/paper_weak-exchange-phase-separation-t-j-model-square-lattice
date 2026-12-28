-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointAverageSplit
public import WeakExchange.JointMeasured
import Mathlib

/-! # A surface bound in terms of the two one-sided expected costs -/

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
local instance instDecidableEqSitesJMarginal {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

def Side.cost (s : Side W τ P ι κ) (I J : Region d L) (R w ς μ b : ℝ) (kc : ℕ)
    (u : Spinor) (N : ReadSpace W τ P ι → Region d L)
    (hN : ∀ z, MeasurableSet {ω | z ∈ N ω}) (ω : ReadSpace W τ P ι) : ℝ :=
  Gluing.sidePrice (s.withCutoffs R w ς kc u N hN) I J R w ς μ kc ω +
    s.extra R w ς μ b kc u N ω

variable {ζ η : ℝ} {u : Spinor}

namespace SpinScales
variable (H : SpinScales d L R w ς ζ η kc) (K K' : Cells d L R w)
    (s : Side I τ P ι κ) (r : Side J τ P' ι' κ')
    (hu : sq2 u = 1)

omit [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] in
include s r in
lemma gap_of_separated (h : Separated R w I J) : Wide R (2*w) I J := by
  intro x
  rw [depth_eq s.nonempty,depth_eq r.nonempty]
  linarith [h x]

set_option maxHeartbeats 800000 in
/-- The same joined wave gives the two separate expectations. The
finite-volume error is the NN bulk defect times the layer volume. -/
theorem marginal_comparison {l : ℕ} (hl : 1 ≤ l) (hL : 2*l+2 ≤ L)
    (hb : Boxes l P) (hb' : Boxes l P')
    (hτ : 0 < τ) (h₁ : SectorMixture s.wave) (h₂ : SectorMixture r.wave)
    {μ : ℝ} (hμ : 0 ≤ μ) (hRL : R ≤ L) (hwR : 64 ≤ w*R) (hwL : w*R ≤ 32*L) (sep : Separated R w I J) :

    let C := H.collar K K' s r hu (gap_of_separated s r sep)
    let ν := readMeasure I τ P ι
    let ρ := readMeasure J τ P' ι'
    let F := s.cost I J R w ς μ (freeRate d l) kc C.u C.N C.hN
    let G := r.cost I J R w ς μ (freeRate d l) kc C.u C.N' C.hN'
    Integrable F ν ∧ Integrable G ρ ∧
    ∃ Ξ : TJConf (Sites d L) → EuclideanSpace ℂ (Fin (Fintype.card (Sites d L) + 1) × TJConf (Sites d L)),
      SectorMixture Ξ ∧ nsq Ξ = 1 ∧ Resolves (ν.prod ρ) (C.glue μ).wave Ξ ∧
      complexReduced I Ξ = complexReduced I s.wave ∧ complexReduced J Ξ = complexReduced J r.wave ∧
      surfaceEnergy d R μ Finset.univ Ξ ≤
        surfaceEnergy d R μ I s.wave + surfaceEnergy d R μ J r.wave +
        (∫ ω, F ω ∂ν) + (∫ ω, G ω ∂ρ) + bulkError R μ I J +
        (exchangeDensity d.toNat / (2*d.toReal) *
          ((boundary d L I).card + ((boundary d L J).card:ℝ))) / R^d.toNat := by
  intro C ν ρ F G
  obtain ⟨Ξ,hsec,hn,hres,hi,hj,he⟩ := H.measured_comparison K K' s r hu
    (gap_of_separated s r sep) hl hL hb hb' hτ h₁ h₂ hμ hRL hwR hwL
  obtain ⟨_,_,_,_,_,_,_,_,ha,hb,_,_,hp,hq,_,_⟩ := (C.glue μ).lemma_13_1 hτ h₂
  have ht : Integrable (Gluing.sidePrice C.left I J R w ς μ kc) ν :=
    (hp.const_mul _).sub (ha.const_mul _)
  have ht' : Integrable (Gluing.sidePrice C.right I J R w ς μ kc) ρ :=
    (hq.const_mul _).sub (hb.const_mul _)
  have hw : 0 < w := by linarith [H.hw]
  have hk := s.extra_integrable R w ς kc C.u C.N C.hN hτ hw H.hς C.hu μ (freeRate d l)
  have hk' := r.extra_integrable R w ς kc C.u C.N' C.hN' hτ hw H.hς C.hu μ (freeRate d l)
  refine ⟨ht.add hk,ht'.add hk',Ξ,hsec,hn,hres,hi,hj,he.trans ?_⟩
  unfold F G Side.cost
  unfold CollarData.left at ht
  unfold CollarData.right at ht'
  rw [integral_add ht hk, integral_add ht' hk', add_div]
  linarith only [C.average_spatial hτ sep μ (freeRate d l)]

end SpinScales
end WeakExchange.JointState
