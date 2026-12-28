-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SecondCrudeSide
public import WeakExchange.FixedWeak
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.SecondCrude

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open Crude Whitney Reading WeakExchange.Geometry CrudeApply
open GlueAverage CellSurface
open Filter Topology

variable {w Cang ς ζ τ : ℝ}

/-- The density bound in the translated reference estimate. -/
def referenceDensity := 4 + kappaConst .d3 + Dim.d3.toReal

lemma referenceDensity_pos : 0 < referenceDensity := by
  unfold referenceDensity
  linarith [Sec1.kappaConst_pos .d3, Sec1.dim_toReal_pos .d3]

/-- Uniform in the reading accuracy, collar width, torus and grid. -/
def referenceConstant (Cang ς : ℝ) := stripConstant 2 Cang ς referenceDensity

lemma referenceConstant_pos (ha : 0 ≤ Cang) (hς : 0 < ς) :
    0 < referenceConstant Cang ς := by
  have hgeo : 0 ≤ geometryConstant .d3 2 := by unfold geometryConstant; positivity
  exact mul_pos (crudeConst_pos .d3 (constants_valid .d3 hgeo ha 0) hς)
    (mul_pos referenceDensity_pos (by norm_num))

/-- Second-side counterpart of the primary hot-cube estimate. The radius
threshold precedes the grid, partition, wave, and choice of cube. The global
budget is the last conjunct supplied for every translation by
`GlueAverage.prepare`. Only the Section 11 charge occurs here. -/
theorem reference_strip (ha : 0 ≤ Cang) (hτ : 0 < τ)
    (hς : 0 < ς) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hζ : 0 < ζ) (hw : 4 ≤ w) (hzw : ζ < 1/w) :
    ∀ᶠ R : ℝ in atTop,
      let l := Exterior.side R
      let T := gap R w
      ∀ {L q m : ℕ} [NeZero L] {S : Region .d3 L} {z : Sites .d3 L} {g : Wave .d3 L}
        (hq : 2 ≤ q) (hp : CellParams L m l) (_hqL : q ∣ L)
        (_hS : S ⊆ corners .d3 L q) (_hz : z ∈ corners .d3 L q)
        (_hper : CorrectPeriod R (ς*ζ) q) (_hs : 1000*w ≤ (q:ℝ)/R)
        (hg : nsq g = 1),
        let O := S.biUnion (cube q)
        let s := (q:ℝ)/R
        let hv := validCellParams_iff_cellParams.mpr hp
        let π := draw L m l (quarticIsBoundedShiftLaw Dim.d3.toNat hq)
        (∀ t, R^2 * kinetic .d3 Finset.univ (shift t g) + occupation .d3 Finset.univ (shift t g) ≤
          referenceDensity * vol .d3 R (Finset.univ : Region .d3 L)) →
        (∀ t : Sites .d3 L, CrudeApply.AngleMean π (inside (outerSet T O))
          (fun a => boxAt hv a.2) (boxes (outerSet T O)) (boxes (outerSet T O))
          (cube q z) Cang ς ζ s R (dyadicCutoff ς ζ R) l τ (embed (shift t g))) →
        ∀ hj : ∀ a : Draw .d3 L q m l, (right T O a).Nonempty,
          avg hq (stripPrice hp T O z ς ζ R τ hg hj) ≤ referenceConstant Cang ς / w * s^2 := by
  filter_upwards [large_scales τ (by norm_num : (2:ℝ)/5 < 9/20)
    (by norm_num : (9:ℝ)/20 < 1/2) hς hζ hzw] with R h
  have hR : 3 ≤ R := h.1
  rw [← FixedWeak.side_eq_ceil_rpow (by linarith : 0 ≤ R)] at h
  obtain ⟨_,_,hl,h320,hcut,hlR,he⟩ := h
  intro l T L q m _ S z g hq hp hqL hS hz hper hs hg O s hv π hb hang hj
  exact mean_strip hq hp hqL hS hz hper hw hs ha hτ hς hpath hζ hzw
    hR hl h320 hcut hlR he referenceDensity_pos.le hg hb hang hj

variable {L m q l : ℕ} [NeZero L] {R D : ℝ} {O : Region .d3 L}

/-- Sum over exactly the surface cubes, with the same shift, partitions
and translation throughout each sum. -/
lemma sum_area (hq : 2 ≤ q)
    (F : Sites .d3 L → Draw .d3 L q m l → Sites .d3 L → ℝ)
    (hF : ∀ z ∈ surfaceCubes .d3 q O, avg hq (F z) ≤ D * ((q:ℝ)/R)^2) :
    avg hq (fun a t => ∑ z ∈ surfaceCubes .d3 q O, F z a t) ≤ D * area q R O := by
  let Y := surfaceCubes .d3 q O
  have hsum : avg hq (fun a t => ∑ z ∈ Y, F z a t) = ∑ z ∈ Y, avg hq (F z) := by
    unfold avg
    simp only [Law.mean_sum _ Y (fun z t => F z _ t)]
    exact Law.mean_sum _ Y (fun z a => (Outside.unifSiteLaw .d3 L).mean (F z a))
  refine hsum.trans_le ((Finset.sum_le_sum hF).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm, area]
  rfl

end WeakExchange.SecondCrude
