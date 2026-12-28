-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutIntegral
public import WeakExchange.JointHotCutTrial
public import WeakExchange.JointMarginalCost
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open HubbardTexture (sq2)
open MeasureTheory
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesCollar {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {w ς : ℝ} {kc : ℕ} {P' : Finset (Region d L)} {ι' κ' : Type}
    [Fintype ι'] [DecidableEq ι'] [Fintype κ']
    {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}
    (C : CollarData R w ς kc s r) (K : Cells d L R w) (q : ℕ) (H : Region d L)
    (μ : ℝ) (σ : Fin 2)

/-- The prescribed enlargement is deterministic conditional on geometry and hot cubes.
The opposite collar and spin data are left untouched. -/
def forced : CollarData R w ς kc s r where
  hR := C.hR
  hw := C.hw
  hς := C.hς
  small := C.small
  divides := C.divides
  gap := C.gap
  u := C.u
  hu := C.hu
  N := fun ω => hotNonFullRegion K q I (C.N ω) H
  N' := C.N'
  hN := by
    intro z
    by_cases hz : z ∈ (hotForcedCells K q I H).biUnion K.box
    · simp [hotNonFullRegion,hz]
    · simpa only [hotNonFullRegion,Finset.mem_union,hz,or_false] using C.hN z
  hN' := C.hN'

def hotTrial := trial ((forced C K q H).glue μ) (hotBoundary d R q I H) σ

theorem nonfull_eq (s : Side I τ P ι κ) (S : Region d L) (σ : Fin 2)
    (η : ℝ) (K : Cells d L R w) :
    (removed s R S σ).nonfull K η = s.nonfull K η := by
  funext ω
  ext x
  simp only [Side.nonfull,Finset.mem_biUnion,Finset.mem_filter,pair_eq]

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
theorem keep_eq (ω : ReadSpace I τ P ι) (x : Sites d L) :
    keep (forced C K q H).left R w (hotBoundary d R q I H) ω x =
    hotKeepWeight K q I (C.N ω) H x := by
  exact congrArg (· * globalChiS R (hotBoundary d R q I H) x)
    (retained_eq s.nonempty R w (hotNonFullRegion K q I (C.N ω) H) x)

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
theorem keep_zero (ω : ReadSpace I τ P ι) {x : Sites d L}
    (hx : x ∉ I) (hnear : x ∈ thicken d R (hotRegion q H)) :
    keep (forced C K q H).left R w (hotBoundary d R q I H) ω x = 0 := by
  rw [keep_eq]
  exact hotKeepWeight_eq_zero_near_hot C.hR C.hw K q s.nonempty _ H hx hnear

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
theorem sea_eq (ω : ReadPair I J τ P P' ι ι') (x : Sites d L) :
    ((forced C K q H).glue μ).weight ω x =
    hotSeaWeightTwo K q (blochVec C.u) I (C.N ω.1) (s.dir ς kc ω.1)
      J (C.N' ω.2) (r.dir ς kc ω.2) H x := by
  exact congrArg₂ (· * ·)
    (oneSideSeaWeight_eq s.nonempty R w (blochVec C.u) (hotNonFullRegion K q I (C.N ω.1) H)
      (s.dir ς kc ω.1) x)
    (oneSideSeaWeight_eq r.nonempty R w (blochVec C.u) (C.N' ω.2) (r.dir ς kc ω.2) x)

set_option maxHeartbeats 500000 in
/-- Changing the free cells and masks alone has exactly zero effect on
the original interface. This identifies the reference cost before forcing. -/
theorem forced_edge (ω : ReadPair I J τ P P' ι ι') {e : Sites d L × Sites d L}
    (he : e ∈ boundary d L I) :
    edge (((forced C K q H).glue μ).wave ω) e.1 e.2 =
      edge ((C.glue μ).wave ω) e.1 e.2 := by
  rw [original_edge _ ω he,original_edge (C.glue μ) ω he]
  rfl

theorem resolved_forced {α β : Type} [Fintype α] [Fintype β]
    {old : TJConf (Sites d L) → EuclideanSpace ℂ α}
    {other : TJConf (Sites d L) → EuclideanSpace ℂ β}
    (ho : Resolves (Gluing.productMeasure I J τ P P' ι ι') (C.glue μ).wave old)
    (hf : Resolves (Gluing.productMeasure I J τ P P' ι ι')
      ((forced C K q H).glue μ).wave other)
    {e : Sites d L × Sites d L} (he : e ∈ boundary d L I) :
    edge other e.1 e.2 = edge old e.1 e.2 := by
  rw [← (edge_integral hf _ _).2,← (edge_integral ho _ _).2]
  exact integral_congr_ae (ae_of_all _ fun ω => forced_edge C K q H μ ω he)

end WeakExchange.JointHotCut
