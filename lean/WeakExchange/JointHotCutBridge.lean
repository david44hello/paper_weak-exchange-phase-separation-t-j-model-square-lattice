-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutHotPrice
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open HubbardTexture (sq2)
open MeasureTheory
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesBridge {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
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

omit [Fintype ι'] [DecidableEq ι'] in
/-- Pointwise first-side price for a collar whose initial mask is the measured
non-full region. Neither the active boxes nor the input pair are re-selected
after forcing. This comparison is valid even for zero mass readings. -/
theorem forced_leftCost_le (l : ℕ) (hμ : 0 ≤ μ) (hw : 2 ≤ w) (hζ : 0 < ζ)
    (ω : ReadSpace I τ P ι) (hN : C.N ω = s.nonfull K η ω) :
    let D := forced C K q H
    let S := hotBoundary d R q I H
    leftCost D S ζ μ (freeRate d l) ω ≤
      s.mass ω * ∑ z ∈ activeBoxes K I,
        FullKeepMany.hotPrice K l q kc ς ζ η μ (seaCap d μ) C.u I H
          (s.pair ω) (s.dir ς kc ω) P z := by
  intro D S
  let N := hotNonFullRegion K q I (s.nonfull K η ω) H
  let φ := hotKeepWeight K q I (s.nonfull K η ω) H
  have hφ : keep D.left R w S ω = φ := by
    funext x
    rw [show keep D.left R w S ω x = _ from keep_eq C K q H ω x,hN]
  have hregion : D.N ω = N := by
    change hotNonFullRegion K q I (C.N ω) H = N
    rw [hN]
  have hp := leftPrice_le_deep (ς := ς) (ζ := ζ) D.left S kc ω hμ C.hR C.hw C.gap
  rw [hφ] at hp
  change leftPrice D.left J R w ς ζ μ kc S ω ≤
    s.measuredPrice ς kc ω (deepSites R w ζ I) φ R μ at hp
  rw [s.measured_active K ω] at hp
  rw [leftCost, Side.extra, hregion]
  change _ + s.mass ω * spatialTerm R w μ (freeRate d l) C.u I N P (s.dir ς kc ω) ≤ _
  rw [spatial_active C.hR hw C.hu s.nonempty N P (s.dir_unit C.hς kc ω) K,
    Finset.mul_sum,Finset.mul_sum]
  refine le_trans (add_le_add hp le_rfl) (le_of_eq ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => box_eq_hotPrice s l q kc C.hR hw hζ C.hς C.hu K H ω z

/-- The concrete forced collar in Lemma 14.2. The family of hot cubes can
be chosen from the original expected prices before the reading ω. -/
theorem leftCost_le_hotPrice (A : SpinScales d L R w ς ζ η kc)
    (K K' : Cells d L R w) (s : Side I τ P ι κ) (r : Side J τ P' ι' κ')
    {u : Spinor} (hu : sq2 u = 1) (hg : Wide R (2*w) I J)
    (l q : ℕ) (H : Region d L) {μ : ℝ} (hμ : 0 ≤ μ) (ω : ReadSpace I τ P ι) :
    let C := A.collar K K' s r hu hg
    let D := forced C K q H
    let S := hotBoundary d R q I H
    leftCost D S ζ μ (freeRate d l) ω ≤
      s.mass ω * ∑ z ∈ activeBoxes K I,
        FullKeepMany.hotPrice K l q kc ς ζ η μ (seaCap d μ) u I H
          (s.pair ω) (s.dir ς kc ω) P z :=
  forced_leftCost_le (A.collar K K' s r hu hg) K q H μ l hμ (by linarith [A.hw]) A.hζ ω rfl

/-- The marginal estimate and the pointwise box bound for precisely the same
forced collar. The first-side strip has already been isolated in interiorBoundary.
The unforced second-side price is the ordinary Side.cost. -/
theorem marginal_hotPrice (A : SpinScales d L R w ς ζ η kc)
    (K K' : Cells d L R w) (s : Side I τ P ι κ) (r : Side J τ P' ι' κ')
    {u : Spinor} (hu : sq2 u = 1) (hg : Wide R (2*w) I J)
    {l : ℕ} (hl : 1 ≤ l) (hL : 2*l+2 ≤ L) (hb : Boxes l P) (hb' : Boxes l P')
    (q : ℕ) (H : Region d L) (σ : Fin 2) (hτ : 0 < τ) (hs : SectorMixture r.wave)
    (hz : 4*ζ+1/R ≤ 1) {μ : ℝ} (hμ : 0 ≤ μ) (hRL : R ≤ L)
    (hwR : 64 ≤ w*R) (hwL : w*R ≤ 32*L) (sep : Separated R w I J)
    {old new : Output d L}
    (hm : Modification (A.collar K K' s r hu hg) K q H μ σ old new) :
    let C := A.collar K K' s r hu hg
    let D := forced C K q H
    let S := hotBoundary d R q I H
    let ν := readMeasure I τ P ι
    let ρ := readMeasure J τ P' ι'
    let F := leftCost D S ζ μ (freeRate d l)
    let G := r.cost I J R w ς μ (freeRate d l) kc C.u C.N' C.hN'
    Integrable F ν ∧ Integrable G ρ ∧
    (∀ ω, F ω ≤ s.mass ω * ∑ z ∈ activeBoxes K I,
      FullKeepMany.hotPrice K l q kc ς ζ η μ (seaCap d μ) u I H
        (s.pair ω) (s.dir ς kc ω) P z) ∧
    surfaceEnergy d R μ Finset.univ new ≤
      interiorBoundary R μ ζ I new + surfaceEnergy d R μ J r.wave +
      (∫ ω, F ω ∂ν) + (∫ ω, G ω ∂ρ) + bulkError R μ I J + wallCost R I J := by
  intro D₀ D S ν ρ F G
  have hv : ∀ ω, D.profile.smallVariation ω := variation K q H A K' s r hu hg hwR
  obtain ⟨hf,hg',he⟩ := marginal D₀ K q H μ σ hl hL hb hb' hτ hs hz hμ hRL hwR hwL sep hv hm
  exact ⟨hf,hg',leftCost_le_hotPrice A K K' s r hu hg l q H hμ,he⟩

end WeakExchange.JointHotCut
