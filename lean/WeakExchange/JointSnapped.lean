-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointMeasured
import Mathlib

/-! # Exterior readings on the two snapped random partitions -/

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
local instance instDecidableEqSitesJSnap {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

open WeakExchange.Geometry

/-- A partition of the entire exterior by the small read cells. -/
structure ExteriorBoxes (l : ℕ) (W : Region d L) where
  nonempty : W.Nonempty
  family : Finset (Region d L)
  cover : family.biUnion id = Wᶜ
  disjoint : (family : Set (Region d L)).PairwiseDisjoint id
  boxes : Boxes l family

variable {l m T : ℕ}

namespace ExteriorBoxes
variable (B : ExteriorBoxes l W)

lemma outside (D : Region d L) (hD : D ∈ B.family) : D ⊆ Wᶜ := by
  rw [← B.cover]
  exact fun _ hx => Finset.mem_biUnion.mpr ⟨D,hD,hx⟩

lemma covers (x : ↥Wᶜ) : ∃ D : ↥B.family, x.val ∈ D.val := by
  obtain ⟨D,hD,hx⟩ := Finset.mem_biUnion.mp (B.cover.symm ▸ x.property : x.val ∈ B.family.biUnion id)
  exact ⟨⟨D,hD⟩,hx⟩

def index (x : ↥Wᶜ) : ↥B.family := (B.covers x).choose

lemma index_eq (x : ↥Wᶜ) (D : ↥B.family) : B.index x = D ↔ x.val ∈ D.val := by
  have hx : x.val ∈ (B.index x).val := (B.covers x).choose_spec
  refine ⟨fun he => he ▸ hx,fun h => Subtype.ext (Classical.byContradiction fun hn => ?_)⟩
  exact Finset.disjoint_left.mp (B.disjoint (B.index x).property D.property hn) hx h

/-- The spin label index of a point is its unique cell. The preliminary
constant masks are replaced by the measured cutoffs in SpinScales.collar. -/
def side (τ : ℝ) {f : TJConf (Sites d L) → EuclideanSpace ℂ κ} (hf : nsq f = 1) :
    Side W τ B.family ↥B.family κ where
  nonempty := B.nonempty
  outside := B.outside
  disjoint := B.disjoint
  cell := B.index
  wave := f
  unit := hf
  g := fun _ _ => 0
  gp := fun _ _ => 0
  bound := fun _ _ => ⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩
  meas := fun _ => ⟨measurable_const,measurable_const⟩

def snapped (hp : ValidCellParams L m l) (O : Region d L) (v : Sites d L)
    (ω : PartSample d.toNat L m l) (hi : (snappedSurface m l O v ω).Nonempty) :
    ExteriorBoxes l (snappedSurface m l O v ω) where
  nonempty := hi
  family := (Finset.univ.filter fun j => Geometry.cellCorner L m l ω j ∈ shiftSet Oᶜ v).image (cell L m l ω)
  cover := by
    rw [compl_snappedSurface hp]
    ext x
    simp only [snappedSurface,snapCells,Finset.mem_biUnion,Finset.mem_image,id_eq]
    constructor
    · rintro ⟨_,⟨j,hj,rfl⟩,hx⟩
      exact ⟨j,hj,hx⟩
    · rintro ⟨j,hj,hx⟩
      exact ⟨_,⟨j,hj,rfl⟩,hx⟩
  disjoint := by
    intro D hD F hF hn
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hF
    exact cell_pairwiseDisjoint hp ω (Finset.mem_univ _) (Finset.mem_univ _)
      (fun he => hn (by rw [he]))
  boxes := boxes_of_partition hp ω fun D hD => by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hD
    exact ⟨j,hj.symm⟩

end ExteriorBoxes


/-- Initial waves, the two random partitions and the active grids
determine the comparison, with no free cell, mask or spin input. -/
theorem snapped_comparison {ζ η : ℝ} (H : SpinScales d L R w ς ζ η kc)
    (K K' : Cells d L R w) {u : Spinor} (hu : sq2 u = 1)
    (hp : ValidCellParams L m l) (hL : 2*l+2 ≤ L)
    (O : Region d L) (v : Sites d L) (a b : PartSample d.toNat L m l)
    (hi : (snappedSurface m l O v a).Nonempty)
    (hj : (secondSurface m l T O v b).Nonempty)
    (hg : 8*w*R + 4*l ≤ T + (3:ℝ))
    (hτ : 0 < τ) {f : TJConf (Sites d L) → EuclideanSpace ℂ κ}
    {g : TJConf (Sites d L) → EuclideanSpace ℂ κ'}
    (hf : nsq f = 1) (hg' : nsq g = 1) (h₁ : SectorMixture f) (h₂ : SectorMixture g)
    {μ : ℝ} (hμ : 0 ≤ μ) (hRL : R ≤ L) (hwR : 64 ≤ w*R) (hwL : w*R ≤ 32*L) :
    let I := snappedSurface m l O v a
    let J := secondSurface m l T O v b
    let B := ExteriorBoxes.snapped hp O v a hi
    let B' := ExteriorBoxes.snapped hp (outerSet T O) v b hj
    let gap : Wide R (2*w) I J := snapped_wide hp O v a b hi hj
      (by linarith [H.hR]) (by linarith)
    let C := H.collar K K' (B.side τ hf) (B'.side τ hg') hu gap
    let ν := readMeasure I τ B.family ↥B.family
    let ρ := readMeasure J τ B'.family ↥B'.family
    ∃ Ξ : TJConf (Sites d L) → EuclideanSpace ℂ (Fin (Fintype.card (Sites d L) + 1) × TJConf (Sites d L)),
      SectorMixture Ξ ∧ nsq Ξ = 1 ∧ Resolves (ν.prod ρ) (C.glue μ).wave Ξ ∧
      complexReduced I Ξ = complexReduced I f ∧ complexReduced J Ξ = complexReduced J g ∧
      surfaceEnergy d R μ Finset.univ Ξ ≤
        surfaceEnergy d R μ I f + surfaceEnergy d R μ J g +
        (∫ ω, Gluing.sidePrice C.left I J R w ς μ kc ω ∂ν) +
        (∫ ω, Gluing.sidePrice C.right I J R w ς μ kc ω ∂ρ) +
        (∫ ω, C.seaCost μ ω ∂ν.prod ρ) +
        (exchangeDensity d.toNat * (layer I J).card -
          freeRate d l * (∫ ω, (C.glue μ).freeCount ω ∂ν.prod ρ) +
          exchangeDensity d.toNat / (2*d.toReal) *
            ((boundary d L I).card + ((boundary d L J).card:ℝ))) / R^d.toNat := by
  intro I J B B' gap C ν ρ
  exact H.measured_comparison K K' (B.side τ hf) (B'.side τ hg') hu gap hp.l_pos hL
    B.boxes B'.boxes hτ h₁ h₂ hμ hRL hwR hwL

end WeakExchange.JointState
