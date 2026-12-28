-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideCells2D
public import WeakExchange.JointHotCutBridge
import Mathlib

/-!
# The trial state with hot cubes for the 2D wide window (`SquareTJ.WideHotWave2D`)

Wide-window versions of the trial state of Section 14.2. The holes of the first state are removed
from its interior near the hot cubes, the retained exterior amplitude is multiplied by the same
cutoff, and additional cells are treated as non-full. The two input states and all labels stay.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Hot

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.HotCubes
open WeakExchange.JointHotCut (removed keep Output edge hops nearHops)
open SquareTJ SquareTJ.Statements2D SquareTJ.WideJoin2D SquareTJ.WideCells2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesWideHotWave2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L] {R w ς ζ τ : ℝ} {kc : ℕ} {I J : Region .d2 L}
    {P P' : Finset (Region .d2 L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']
    {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}

section Trial

variable {K H : Type} [Fintype H] (G : WideGluing R w ς ζ kc s r K H) (S : Region .d2 L) (σ : Fin 2)

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
lemma budget (ω : ReadPair I J τ P P' ι ι') (z : Sites .d2 L) :
    (keep s R w S ω.1 z) ^ 2 + (G.weight ω z) ^ 2 + (r.keep R w ω.2 z) ^ 2 ≤ 1 := by
  refine le_trans (add_le_add (add_le_add ?_ le_rfl) le_rfl) (G.budget ω z)
  rw [keep, mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (globalChiS_mem_Icc R S z).1 (globalChiS_mem_Icc R S z).2)

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
lemma vanish (ω : ReadPair I J τ P P' ι ι') (z : Sites .d2 L) (hz : z ∈ G.free ω) :
    keep s R w S ω.1 z = 0 ∧ r.keep R w ω.2 z = 0 ∧ G.weight ω z = 0 := by
  obtain ⟨ha, hb⟩ := G.vanish ω z hz
  exact ⟨by rw [keep, ha, zero_mul], hb⟩

/-- The joined wave at fixed labels, with the holes removed near `S` on the first side. -/
def trial (ω : ReadPair I J τ P P' ι ι') :=
  jointWaveFixed G.hd ((removed s R S σ).f ω.1) (r.f ω.2)
    (sideWideT_contraction s (X := layer I J) Finset.inter_subset_left ς ζ R G.divides ω.1)
    (sideWideT_contraction r (X := layer I J) Finset.inter_subset_right ς ζ R G.divides ω.2)
    (keep s R w S ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => budget G S ω z)
    (G.positive ω) (G.bounded ω) (G.free ω) (G.state ω) (G.spin ω)

set_option maxHeartbeats 1600000 in
/-- Purification of the trial state, with the removed first marginal and the old second marginal. -/
theorem exists_trial (hτ : 0 < τ) (h₁ : SectorMixture s.wave) (h₂ : SectorMixture r.wave) :
    ∃ Ξ : Output .d2 L, SectorMixture Ξ ∧ nsq Ξ = 1 ∧
      Resolves (Gluing.productMeasure I J τ P P' ι ι') (trial G S σ) Ξ ∧
      complexReduced I Ξ = complexReduced I (removed s R S σ).wave ∧
      complexReduced J Ξ = complexReduced J r.wave ∧
      SameReducedState I Ξ (removed s R S σ).wave ∧ SameReducedState J Ξ r.wave := by
  let a := removed s R S σ
  have h₀ : SectorMixture a.wave := h₁.remove (stdSign _) σ (thetaS .d2 R S I)
  obtain ⟨Ξ, hres, hi, hj, hn, hi', hj', _⟩ :=
    joint_read_product G.hd hτ a.disjoint r.disjoint a.outside r.outside
      a.wave a.unit r.wave r.unit h₂ a.cell r.cell
      (fun ω => sideWideT s (layer I J) ς ζ R kc ω.1)
      (fun ω => sideWideT_contraction s (X := layer I J) Finset.inter_subset_left ς ζ R G.divides ω.1)
      (fun ω => sideWideT r (layer I J) ς ζ R kc ω.2)
      (fun ω => sideWideT_contraction r (X := layer I J) Finset.inter_subset_right ς ζ R G.divides ω.2)
      (fun ω => keep s R w S ω.1) (fun ω => r.keep R w ω.2)
      G.weight (fun ω z _ => budget G S ω z) G.gamma G.positive G.bounded
      G.free G.subset (vanish G S) G.state G.unit G.spin (fun ω z hz _ => G.norm ω z hz)
      (fun x y => (measurable_sideWideT s _ ς ζ R kc x y).comp measurable_fst)
      (fun x y => (measurable_sideWideT r _ ς ζ R kc x y).comp measurable_snd)
      (fun x => ((s.mKeep R w x).comp measurable_fst).mul
        (measurable_const (a := globalChiS R S x)))
      (fun x => (r.mKeep R w x).comp measurable_snd)
      G.mWeight G.mGamma G.mFree G.mState G.mSpin
  have hres' : Resolves (Gluing.productMeasure I J τ P P' ι ι') (trial G S σ) Ξ := hres
  have hF : ∀ ω, SectorMixture (trial G S σ ω) := fun ω =>
    jointWaveFixed_sectors G.hd (a.f ω.1) (r.f ω.2)
      (sideWideT_contraction s (X := layer I J) Finset.inter_subset_left ς ζ R G.divides ω.1)
      (sideWideT_contraction r (X := layer I J) Finset.inter_subset_right ς ζ R G.divides ω.2)
      (keep s R w S ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => budget G S ω z)
      (G.positive ω) (G.bounded ω) (G.free ω) (G.state ω) (G.spin ω)
      (readFock_mixture I a.cell a.wave h₀ ω.1) (readFock_mixture J r.cell r.wave h₂ ω.2)
  have hr := hres'.number_real hF
  exact ⟨byNumber Ξ, byNumber_mixture Ξ, (byNumber_nsq Ξ).trans hn, hres'.number hF,
    byNumber_preserves I h₀ hi, byNumber_preserves J h₂ hj, Eq.trans (hr I) hi',
    Eq.trans (hr J) hj'⟩

end Trial

section Collar

variable (C : WideCollarData R w ς ζ kc s r) (F F' : Finset (Region .d2 L)) (K : Cells .d2 L R w)
    (q : ℕ) (H : Region .d2 L) (μ : ℝ) (σ : Fin 2)

/-- Gluing data of a collar, with the free cells taken from the partitions `F` and `F'`. -/
abbrev glue : WideGluing R w ς ζ kc (WideCollarData.left C) (WideCollarData.right C)
    (Option (Sites .d2 L)) Unit := (C.profileFor F F').assemble μ

/-- The collar with the cells near the hot cubes added to the non-full region. -/
def forced : WideCollarData R w ς ζ kc s r where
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
    · simp [hotNonFullRegion, hz]
    · simpa only [hotNonFullRegion, Finset.mem_union, hz, or_false] using C.hN z
  hN' := C.hN'

/-- The trial state at fixed labels for the hot cubes `H`. -/
def hotTrial := trial (glue (forced C K q H) F F' μ) (hotBoundary .d2 R q I H) σ

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
theorem keep_eq (ω : ReadSpace I τ P ι) (x : Sites .d2 L) :
    keep (WideCollarData.left (forced C K q H)) R w (hotBoundary .d2 R q I H) ω x =
      hotKeepWeight K q I (C.N ω) H x :=
  congrArg (· * globalChiS R (hotBoundary .d2 R q I H) x)
    (retained_eq s.nonempty R w (hotNonFullRegion K q I (C.N ω) H) x)

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
theorem keep_zero (ω : ReadSpace I τ P ι) {x : Sites .d2 L}
    (hx : x ∉ I) (hnear : x ∈ thicken .d2 R (hotRegion q H)) :
    keep (WideCollarData.left (forced C K q H)) R w (hotBoundary .d2 R q I H) ω x = 0 := by
  rw [keep_eq]
  exact hotKeepWeight_eq_zero_near_hot C.hR C.hw K q s.nonempty _ H hx hnear

/-- A purified trial state with the hot cubes `H`. -/
structure Modification (new : Output .d2 L) : Prop where
  sectors : SectorMixture new
  unit : nsq new = 1
  resolves : Resolves (Gluing.productMeasure I J τ P P' ι ι') (hotTrial C F F' K q H μ σ) new
  first : complexReduced I new =
    complexReduced I (removed s R (hotBoundary .d2 R q I H) σ).wave
  second : complexReduced J new = complexReduced J r.wave
  realFirst : SameReducedState I new (removed s R (hotBoundary .d2 R q I H) σ).wave
  realSecond : SameReducedState J new r.wave

theorem modify (hτ : 0 < τ) (h₁ : SectorMixture s.wave) (h₂ : SectorMixture r.wave) :
    ∃ new : Output .d2 L, Modification C F F' K q H μ σ new := by
  obtain ⟨new, hs, hn, ht, hi, hj, hI, hJ⟩ :=
    exists_trial (glue (forced C K q H) F F' μ) (hotBoundary .d2 R q I H) σ hτ h₁ h₂
  exact ⟨new, hs, hn, ht, hi, hj, hI, hJ⟩

end Collar

end SquareTJ.Wide.Hot
