-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutCollar
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open HubbardTexture (sq2)
open MeasureTheory
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesComp {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {w ς : ℝ} {kc : ℕ} {P' : Finset (Region d L)} {ι' κ' : Type}
    [Fintype ι'] [DecidableEq ι'] [Fintype κ']
    {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}
    (C : CollarData R w ς kc s r) (K : Cells d L R w) (q : ℕ) (H : Region d L)
    (μ : ℝ) (σ : Fin 2)

/-- A comparison of the modified wave with the original physical joint wave. -/
structure Modification (old new : Output d L) : Prop where
  sectors : SectorMixture new
  unit : nsq new = 1
  resolves : Resolves (Gluing.productMeasure I J τ P P' ι ι') (hotTrial C K q H μ σ) new
  first : complexReduced I new =
    complexReduced I (removed s R (hotBoundary d R q I H) σ).wave
  second : complexReduced J new = complexReduced J r.wave
  realFirst : SameReducedState I new (removed s R (hotBoundary d R q I H) σ).wave
  realSecond : SameReducedState J new r.wave
  split : ∀ e ∈ boundary d L I,
    let S := hotBoundary d R q I H
    edge new e.1 e.2 ≤ 2 * edge old e.1 e.2 +
      2 * (globalChiS R S e.2 - globalChiS R S e.1)^2 * Exclusion.siteWt s.wave e.2
  zero : ∀ e ∈ boundary d L I, e.2 ∈ thicken d (9*R) (hotRegion q H) →
    edge new e.1 e.2 = 0

set_option maxHeartbeats 800000 in
theorem modify (hτ : 0 < τ) (h₁ : SectorMixture s.wave) (h₂ : SectorMixture r.wave)
    {old : Output d L}
    (ho : Resolves (Gluing.productMeasure I J τ P P' ι ι') (C.glue μ).wave old) :
    ∃ new : Output d L, Modification C K q H μ σ old new := by
  let G := (forced C K q H).glue μ
  let S := hotBoundary d R q I H
  obtain ⟨aux,haux,_⟩ := G.exists_wave hτ h₂
  obtain ⟨new,hs,hn,ht,hi,hj,hI,hJ⟩ := exists_trial G S σ hτ h₁ h₂
  refine ⟨new,hs,hn,ht,hi,hj,hI,hJ,?_,?_⟩
  · intro e he
    have h := resolved_le G S σ haux ht hτ he
    rw [resolved_forced C K q H μ ho haux he] at h
    exact h
  · intro e he hnear
    exact resolved_zero G S σ ht he (globalChiS_eq_zero_on_hot_boundary C.hR q I H he hnear)

theorem boundary_estimate {ζ : ℝ} (hq : 0 < q) (hd : q ∣ L) (hζR : 1 ≤ 5 * ζ * R)
    {O : Region d L}
    (hloc : ∀ z ∈ corners d L q,
      ((cube q z) ∩ thicken d (10 * w * R) (rim d I ∪ rim d Iᶜ)).Nonempty →
      z ∈ surfaceCubes d q O)
    (qCube BCube : Sites d L → ℝ)
    {old new : Output d L}
    (h : Modification C K q (hotCubes d q R O qCube BCube) μ σ old new) :
    (∑ e ∈ boundary d L I, edge new e.1 e.2) ≤
      ∑ z ∈ coldCubes d q R O qCube BCube, boundaryPrice R ζ I (cube q z) s.wave old := by
  refine interface_attenuated_sum_le hq hd C.hR (by linarith [C.hw] : 1 ≤ 10*w)
    hζR hloc qCube BCube (edge_nonneg old)
    (wt_E := Exclusion.siteWt s.wave) (edge_S := edge new) ?_ ?_ h.split
  · exact fun _ => Finset.sum_nonneg fun _ _ => by split <;> positivity
  · intro e he S hz
    let G := (forced C K q (hotCubes d q R O qCube BCube)).glue μ
    exact resolved_zero G _ σ h.resolves he hz

end WeakExchange.JointHotCut
