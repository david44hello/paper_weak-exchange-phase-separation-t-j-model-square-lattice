-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageFinite
public import WeakExchange.JointSnapped
import Mathlib

/-! # Applying the integrated two-marginal construction to real waves -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open MeasureTheory JointState Whitney Reading
open HubbardTexture (sq2)
open scoped InnerProductSpace

variable {d : Dim} {L l h k q p kc : ℕ} [NeZero L] {R J m w τ ς ζ η : ℝ}
    {I Y : Region d L} {f g : Wave d L} {u : Spinor}

/-- The purification space used by `SpinScales.marginal_comparison`. -/
abbrev Trial (d : Dim) (L : ℕ) [NeZero L] :=
  TJConf (Sites d L) → EuclideanSpace ℂ (Fin (Fintype.card (Sites d L) + 1) × TJConf (Sites d L))

/-- A real scalar wave as a one-coordinate complex wave. -/
def embed (f : Wave d L) (a : TJConf (Sites d L)) : EuclideanSpace ℂ Unit :=
  WithLp.toLp 2 fun _ => (f a : ℂ)

omit [NeZero L] in
lemma embed_inner (f : Wave d L) (a b : TJConf (Sites d L)) :
    ⟪embed f a, embed f b⟫_ℝ = ⟪f a, f b⟫_ℝ := by
  simp [PiLp.inner_apply, embed, Complex.inner, RCLike.inner_apply]

lemma embed_same (I : Region d L) (f : Wave d L) : SameReducedState I (embed f) f := by
  unfold SameReducedState
  funext a b
  simp only [reducedDensity,embed_inner]

lemma embed_unit (hf : nsq f = 1) : nsq (embed f) = 1 :=
  (embed_same Finset.univ f).nsq_eq.trans hf

lemma embed_mixture (hf : sector d L h f) : SectorMixture (embed f) := by
  intro i
  refine ⟨h,fun a ha => ?_⟩
  simp [embed,hf a ha]

/-- The integrals on the two separate read spaces. The two cutoffs are
the ones constructed by the same collar. -/
def costs (H : SpinScales d L R w ς ζ η kc) (K K' : Cells d L R w)
    (B : ExteriorBoxes l I) (B' : ExteriorBoxes l Y) (τ μ : ℝ)
    (hf : nsq f = 1) (hg : nsq g = 1) (hu : sq2 u = 1) (sep : Separated R w I Y) :
    ℝ × ℝ :=
  let s := B.side τ (embed_unit hf)
  let r := B'.side τ (embed_unit hg)
  let C := H.collar K K' s r hu (SpinScales.gap_of_separated s r sep)
  let ν := readMeasure I τ B.family ↥B.family
  let ρ := readMeasure Y τ B'.family ↥B'.family
  let F := s.cost I Y R w ς μ (freeRate d l) kc C.u C.N C.hN
  let G := r.cost I Y R w ς μ (freeRate d l) kc C.u C.N' C.hN'
  (∫ ω, F ω ∂ν, ∫ ω, G ω ∂ρ)

set_option maxHeartbeats 700000 in
theorem marginal_trial (H : SpinScales d L R w ς ζ η kc) (K K' : Cells d L R w)
    (B : ExteriorBoxes l I) (B' : ExteriorBoxes l Y)
    (hf : nsq f = 1) (hg : nsq g = 1) (hu : sq2 u = 1) (sep : Separated R w I Y)
    (hl : 1 ≤ l) (hsize : 2*l+2 ≤ L) (hτ : 0 < τ)
    (h₁ : sector d L h f) (h₂ : sector d L k g) {μ : ℝ} (hμ : 0 ≤ μ)
    (hRL : R ≤ L) (hwR : 64 ≤ w*R) (hwL : w*R ≤ 32*L) :
    let c := costs H K K' B B' τ μ hf hg hu sep
    ∃ Ξ : Trial d L, SectorMixture Ξ ∧ nsq Ξ = 1 ∧
      complexReduced I Ξ = complexReduced I (embed f) ∧
      complexReduced Y Ξ = complexReduced Y (embed g) ∧
      surfaceEnergy d R μ Finset.univ Ξ ≤ jointPrice R μ I Y f g c.1 c.2 := by
  intro c
  obtain ⟨_,_,Ξ,hsec,hn,_,hi,hy,he⟩ := H.marginal_comparison K K'
    (B.side τ (embed_unit hf)) (B'.side τ (embed_unit hg)) hu hl hsize B.boxes B'.boxes
    hτ (embed_mixture h₁) (embed_mixture h₂) hμ hRL hwR hwL sep
  refine ⟨Ξ,hsec,hn,hi,hy,?_⟩
  unfold jointPrice
  rw [← (embed_same I f).surfaceEnergy_eq R μ (Finset.Subset.refl I),
    ← (embed_same Y g).surfaceEnergy_eq R μ (Finset.Subset.refl Y)]
  exact he

/-- Actual marginal costs for one snapped draw. Directions may depend on
both the draw and the reference translation. -/
def snappedCosts (H : SpinScales d L R w ς ζ η kc) (K K' : Cells d L R w)
    (hp : CellSurface.CellParams L p l) (O : Region d L) (z : Draw d L q p l)
    (hi : (left O z).Nonempty) (hj : (right (gap R w) O z).Nonempty)
    (hgap : 8*w*R + 4*R + 4*l ≤ (gap R w:ℝ) + 3)
    (τ μ : ℝ) (hf : nsq f = 1) (hg : nsq g = 1) (hu : sq2 u = 1) : ℝ × ℝ :=
  let hv := CellSurface.validCellParams_iff_cellParams.mpr hp
  let v : Sites d L := Geometry.shiftToSite z.1.1
  let B := ExteriorBoxes.snapped hv O v z.1.2 hi
  let B' := ExteriorBoxes.snapped hv (Geometry.outerSet (gap R w) O) v z.2 hj
  costs H K K' B B' τ μ hf hg hu (separated hp (zero_lt_one.trans_le H.hR) hgap hi hj)

theorem snapped_marginal (H : SpinScales d L R w ς ζ η kc) (K K' : Cells d L R w)
    (hp : CellSurface.CellParams L p l) (O : Region d L) (z : Draw d L q p l)
    (hi : (left O z).Nonempty) (hj : (right (gap R w) O z).Nonempty)
    (hgap : 8*w*R + 4*R + 4*l ≤ (gap R w:ℝ) + 3)
    (hf : nsq f = 1) (hg : nsq g = 1) (hu : sq2 u = 1)
    (hL : IsEvenTorusSize L) (hJ : 0 < J) (hr : R = polaronR d (4/J))
    (hsize : 2*l+2 ≤ L) (hτ : 0 < τ)
    (h₁ : sector d L h f) (h₂ : sector d L k g) (hμ : 0 ≤ R^2*m)
    (hRL : R ≤ L) (hwR : 64 ≤ w*R) (hwL : w*R ≤ 32*L) :
    let c := snappedCosts H K K' hp O z hi hj hgap τ (R^2*m) hf hg hu
    (-pL d J m L) * vol d R (Finset.univ : Region d L) ≤
      jointPrice R (R^2*m) (left O z) (right (gap R w) O z) f g c.1 c.2 := by
  have hv := CellSurface.validCellParams_iff_cellParams.mpr hp
  let v : Sites d L := Geometry.shiftToSite z.1.1
  obtain ⟨Ξ,_,hn,_,_,he⟩ := marginal_trial H K K' (ExteriorBoxes.snapped hv O v z.1.2 hi)
    (ExteriorBoxes.snapped hv (Geometry.outerSet (gap R w) O) v z.2 hj)
    hf hg hu (separated hp (zero_lt_one.trans_le H.hR) hgap hi hj)
    hp.l_pos hsize hτ h₁ h₂ hμ hRL hwR hwL
  exact of_trial hL hJ hr hn he

end WeakExchange.GlueAverage
