-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointSnapped
import Mathlib

/-! # Independent families for the spin readings and hole-free cells -/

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
local instance instDecidableEqSitesJInd {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

variable {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}
namespace CollarData
variable (C : CollarData R w ς kc s r)

section FreeChoice
omit [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

def regionFor (F F' : Finset (Region d L)) (ω : ReadPair I J τ P P' ι ι') :=
  freeBand R w I (C.N ω.1) F ∪ freeBand R w J (C.N' ω.2) F'

lemma mRegionFor (F F' : Finset (Region d L)) (z : Sites d L) : MeasurableSet {ω | z ∈ C.regionFor F F' ω} := by
  simp only [regionFor,Finset.mem_union]
  exact (measurable_fst (freeBand_meas C.hN R w I F z)).union
    (measurable_snd (freeBand_meas C.hN' R w J F' z))


def profileFor (F F' : Finset (Region d L)) : SeaProfile R w ς kc C.left C.right Unit where
  __ := C.profile
  free := C.regionFor F F'
  subset := by
    intro ω x hx
    rcases Finset.mem_union.mp hx with hi|hj
    · exact (freeBand_away s.nonempty C.gap C.hw C.hR hi).1
    · exact mem_layer.mpr (mem_layer.mp (freeBand_away r.nonempty C.gap.symm C.hw C.hR hj).1).symm
  away := by
    intro ω z hz
    rcases Finset.mem_union.mp hz with hi|hj
    · exact .inl (freeBand_away s.nonempty C.gap C.hw C.hR hi).2
    · exact .inr (freeBand_away r.nonempty C.gap.symm C.hw C.hR hj).2
  mFree := C.mRegionFor F F'
  state := fun ω => freeSpin (C.regionFor F F' ω)
  unit := fun _ => freeSpin_unit _
  mState := freeSpin_meas (C.mRegionFor F F')


lemma profileFor_same : C.profileFor P P' = C.profile := rfl

lemma boxes_lower {l : ℕ} (hl : 1 ≤ l) (hL : 2*l+2 ≤ L)
    (B : ExteriorBoxes l I) (B' : ExteriorBoxes l J) (ω : ReadPair I J τ P P' ι ι') :
    let A := C.profileFor B.family B'.family
    freeRate d l * (A.free ω).card ≤ freeRegionSinglets (A.free ω) (A.free ω) (A.state ω) :=
  freeBands_lower hl hL s.nonempty r.nonempty C.gap B.boxes B'.boxes B.disjoint B'.disjoint
    (C.N ω.1) (C.N' ω.2)

end FreeChoice

/-- The candidates come from B and B' even when there are no exchange
readings. The sea, masks and Whitney transfer stay unchanged. -/
theorem compare_with_boxes {l : ℕ} (hl : 1 ≤ l) (hL : 2*l+2 ≤ L)
    (B : ExteriorBoxes l I) (B' : ExteriorBoxes l J)
    (hτ : 0 < τ) (h₁ : SectorMixture s.wave) (h₂ : SectorMixture r.wave)
    {μ : ℝ} (hμ : 0 ≤ μ) (hRL : R ≤ L) (hw : 24 ≤ w) (hwR : 64 ≤ w*R) (hwL : w*R ≤ 32*L)
    (hv : ∀ᵐ ω ∂Gluing.productMeasure I J τ P P' ι ι',
      SlowOn R w I (C.N ω.1) (s.dir ς kc ω.1) ∧ SlowOn R w J (C.N' ω.2) (r.dir ς kc ω.2)) :
    let ν := readMeasure I τ P ι
    let ρ := readMeasure J τ P' ι'
    ∃ Ξ : TJConf (Sites d L) → EuclideanSpace ℂ (Fin (Fintype.card (Sites d L) + 1) × TJConf (Sites d L)),
      SectorMixture Ξ ∧ nsq Ξ = 1 ∧ Resolves (ν.prod ρ) ((C.profileFor B.family B'.family).assemble μ).wave Ξ ∧
      complexReduced I Ξ = complexReduced I s.wave ∧ complexReduced J Ξ = complexReduced J r.wave ∧
      surfaceEnergy d R μ Finset.univ Ξ ≤
        surfaceEnergy d R μ I s.wave + surfaceEnergy d R μ J r.wave +
        (∫ ω, Gluing.sidePrice C.left I J R w ς μ kc ω ∂ν) +
        (∫ ω, Gluing.sidePrice C.right I J R w ς μ kc ω ∂ρ) +
        (∫ ω, C.seaCost μ ω ∂ν.prod ρ) +
        (exchangeDensity d.toNat * (layer I J).card -
          freeRate d l * (∫ ω, ((C.profileFor B.family B'.family).assemble μ).freeCount ω ∂ν.prod ρ) +
          exchangeDensity d.toNat / (2*d.toReal) *
            ((boundary d L I).card + ((boundary d L J).card:ℝ))) / R^d.toNat := by
  intro ν ρ
  obtain ⟨Ξ,hsec,hn,hr,hi,hj,he⟩ := ((C.profileFor B.family B'.family).assemble μ).surface_comparison hτ (by omega) h₁ h₂
    μ (freeRate d l) (C.boxes_lower hl hL B B')
  have hs := C.average_sea hτ h₂ hμ hRL hwR hwL
    (hv.mono fun ω h => C.patch_variation hw hwR ω h.1 h.2)
  exact ⟨Ξ,hsec,hn,hr,hi,hj,he.trans (add_le_add (add_le_add le_rfl hs) le_rfl)⟩


end CollarData

namespace ExteriorBoxes
variable {l : ℕ} (B : ExteriorBoxes l W)

/-- An independent coherent label for each exterior box, and no
exchange-reading coordinates. -/
def noRead (τ : ℝ) {f : TJConf (Sites d L) → EuclideanSpace ℂ κ} (hf : nsq f = 1) :
    Side W τ ∅ ↥B.family κ where
  nonempty := B.nonempty
  outside := by simp
  disjoint := by simp
  cell := B.index
  wave := f
  unit := hf
  g := fun _ _ => 0
  gp := fun _ _ => 0
  bound := fun _ _ => ⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩
  meas := fun _ => ⟨measurable_const,measurable_const⟩


lemma noRead_fock (τ : ℝ) {f : TJConf (Sites d L) → EuclideanSpace ℂ κ} (hf : nsq f = 1)
    (ω : ReadSpace W τ ∅ ↥B.family) :
    (B.noRead τ hf).f ω = partialLabelFock W B.index ω.2 f := by
  change partialLabelFock W B.index ω.2 (readWave d τ ∅ ω.1 f) = _
  rw [readWave_empty]

omit [NeZero L] in
lemma noRead_card (d : Dim) (L : ℕ) (τ : ℝ) :
    Fintype.card (ReadOutcome d L τ ∅) = 1 := by
  simp [ReadOutcome]


end ExteriorBoxes

/-- The no-reading specialization keeps every exterior box as a candidate
for the free band. The transfer is still the single Whitney operator. -/
theorem no_reading_comparison {ζ η : ℝ} {l : ℕ}
    (H : SpinScales d L R w ς ζ η kc) (K K' : Cells d L R w) {u : Spinor} (hu : sq2 u = 1)
    (hl : 1 ≤ l) (hL : 2*l+2 ≤ L) (B : ExteriorBoxes l I) (B' : ExteriorBoxes l J)
    (gap : Wide R (2*w) I J) (hτ : 0 < τ)
    {f : TJConf (Sites d L) → EuclideanSpace ℂ κ} {g : TJConf (Sites d L) → EuclideanSpace ℂ κ'}
    (hf : nsq f = 1) (hg : nsq g = 1) (h₁ : SectorMixture f) (h₂ : SectorMixture g)
    {μ : ℝ} (hμ : 0 ≤ μ) (hRL : R ≤ L) (hwR : 64 ≤ w*R) (hwL : w*R ≤ 32*L) :
    let s := B.noRead τ hf
    let r := B'.noRead τ hg
    let C := H.collar K K' s r hu gap
    let A := C.profileFor B.family B'.family
    let ν := readMeasure I τ ∅ ↥B.family
    let ρ := readMeasure J τ ∅ ↥B'.family
    (∀ ω, A.free ω = freeBand R w I (s.nonfull K η ω.1) B.family ∪
      freeBand R w J (r.nonfull K' η ω.2) B'.family) ∧
    ∃ Ξ : TJConf (Sites d L) → EuclideanSpace ℂ (Fin (Fintype.card (Sites d L) + 1) × TJConf (Sites d L)),
      SectorMixture Ξ ∧ nsq Ξ = 1 ∧ Resolves (ν.prod ρ) (A.assemble μ).wave Ξ ∧
      complexReduced I Ξ = complexReduced I f ∧ complexReduced J Ξ = complexReduced J g ∧
      surfaceEnergy d R μ Finset.univ Ξ ≤
        surfaceEnergy d R μ I f + surfaceEnergy d R μ J g +
        (∫ ω, Gluing.sidePrice C.left I J R w ς μ kc ω ∂ν) +
        (∫ ω, Gluing.sidePrice C.right I J R w ς μ kc ω ∂ρ) +
        (∫ ω, C.seaCost μ ω ∂ν.prod ρ) +
        (exchangeDensity d.toNat * (layer I J).card -
          freeRate d l * (∫ ω, (A.assemble μ).freeCount ω ∂ν.prod ρ) +
          exchangeDensity d.toNat / (2*d.toReal) *
            ((boundary d L I).card + ((boundary d L J).card:ℝ))) / R^d.toNat := by
  intro s r C A ν ρ
  refine ⟨fun _ => rfl,?_⟩
  exact C.compare_with_boxes hl hL B B' hτ h₁ h₂ hμ hRL H.hw hwR hwL
    (ae_of_all _ fun ω => ⟨s.slow H K ω.1,r.slow H K' ω.2⟩)

end WeakExchange.JointState
