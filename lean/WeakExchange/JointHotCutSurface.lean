-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCut
public import WeakExchange.JointHotCutBalance
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open HubbardTexture (sq2)
open MeasureTheory
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesSurface {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {w ς : ℝ} {kc : ℕ} {P' : Finset (Region d L)} {ι' κ' : Type}
    [Fintype ι'] [DecidableEq ι'] [Fintype κ']
    {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}
    (C : CollarData R w ς kc s r) (K : Cells d L R w) (q : ℕ) (H : Region d L)
    (μ : ℝ) (σ : Fin 2)

variable {ζ η : ℝ}

def leftCost (C : CollarData R w ς kc s r) (S : Region d L) (ζ μ b : ℝ) (ω : ReadSpace I τ P ι) :=
  leftPrice C.left J R w ς ζ μ kc S ω + s.extra R w ς μ b kc C.u C.N ω

def wallCost (R : ℝ) (I J : Region d L) :=
  (exchangeDensity d.toNat / (2*d.toReal) *
    ((boundary d L I).card + ((boundary d L J).card:ℝ))) / R^d.toNat

/-- Forcing additional non-full cells only shrinks the set on which control
of the direction field is needed. -/
lemma variation (A : SpinScales d L R w ς ζ η kc) (K' : Cells d L R w)
    (s : Side I τ P ι κ) (r : Side J τ P' ι' κ')
    {u : Spinor} (hu : sq2 u = 1) (hg : Wide R (2*w) I J) (hwR : 64 ≤ w*R)
    (ω : ReadPair I J τ P P' ι ι') :
    let C := A.collar K K' s r hu hg
    (forced C K q H).profile.smallVariation ω := by
  intro D
  refine (forced D K q H).patch_variation A.hw hwR ω ?_ (r.slow A K' ω.2)
  intro x y hx
  exact s.slow A K ω.1 x y (fun h => hx (Finset.mem_union_left _ h))

set_option maxHeartbeats 800000 in
/-- The analogue of the two marginal cost comparison for the modified trial.
The first-side strip is charged directly on the left of the gluing identity,
so it is excluded from the remaining first-side price. -/
theorem marginal {l : ℕ} (hl : 1 ≤ l) (hL : 2*l+2 ≤ L)
    (hb : Boxes l P) (hb' : Boxes l P') (hτ : 0 < τ) (hs : SectorMixture r.wave)
    (hz : 4*ζ+1/R ≤ 1) (hμ : 0 ≤ μ) (hRL : R ≤ L) (hwR : 64 ≤ w*R)
    (hwL : w*R ≤ 32*L) (sep : Separated R w I J)
    (hv : ∀ ω, (forced C K q H).profile.smallVariation ω)
    {old new : Output d L} (hm : Modification C K q H μ σ old new) :
    let D := forced C K q H
    let S := hotBoundary d R q I H
    let ν := readMeasure I τ P ι
    let ρ := readMeasure J τ P' ι'
    let F := leftCost D S ζ μ (freeRate d l)
    let G := r.cost I J R w ς μ (freeRate d l) kc C.u C.N' C.hN'
    Integrable F ν ∧ Integrable G ρ ∧
    surfaceEnergy d R μ Finset.univ new ≤
      interiorBoundary R μ ζ I new + surfaceEnergy d R μ J r.wave +
      (∫ ω, F ω ∂ν) + (∫ ω, G ω ∂ρ) + bulkError R μ I J + wallCost R I J := by
  intro D S ν ρ F G
  obtain ⟨hi,hj,_,he⟩ := balance (D.glue μ) S σ hz μ hτ hs hm.resolves
  have hw := zero_lt_one.trans_le D.hw
  have hk := s.extra_integrable R w ς kc D.u D.N D.hN hτ hw D.hς D.hu μ (freeRate d l)
  have hk' := r.extra_integrable R w ς kc D.u D.N' D.hN' hτ hw D.hς D.hu μ (freeRate d l)
  have hi' : Integrable (leftPrice D.left J R w ς ζ μ kc S) ν := hi
  have hj' : Integrable (Gluing.sidePrice D.right I J R w ς μ kc) ρ := hj
  have hex := exchange_bound (D.glue μ) S σ hm.resolves hm.unit (by omega) hτ
    (freeRate d l) (D.free_lower hl hL hb hb')
  have hsea := D.average_sea hτ hs hμ hRL hwR hwL (ae_of_all _ hv)
  have hsp := D.average_spatial hτ sep μ (freeRate d l)
  have hocc := occupation_univ_eq_add_layer (D.glue μ).hd new
  refine ⟨hi'.add hk,hj'.add hk',?_⟩
  change surfaceEnergy d R μ Finset.univ new ≤
    interiorBoundary R μ ζ I new + surfaceEnergy d R μ J r.wave +
    (∫ ω, leftPrice D.left J R w ς ζ μ kc S ω + s.extra R w ς μ (freeRate d l) kc D.u D.N ω ∂ν) +
    (∫ ω, Gluing.sidePrice D.right I J R w ς μ kc ω +
      r.extra R w ς μ (freeRate d l) kc D.u D.N' ω ∂ρ) + bulkError R μ I J + wallCost R I J
  rw [integral_add hi' hk,integral_add hj' hk',
    ← hm.realSecond.surfaceEnergy_eq R μ (Finset.Subset.refl J),interiorBoundary]
  rw [add_div] at hex
  simp only [GluePrice.surfaceEnergy_eq_kin_occ_add_exchangeExcess,hocc,wallCost]
  dsimp only [remainder] at he
  dsimp only at hsp
  linarith only [hex,he,hsea,hsp]

end WeakExchange.JointHotCut
