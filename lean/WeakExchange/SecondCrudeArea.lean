-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SecondCrudeReturn
public import WeakExchange.GlueAveragePrepare
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.SecondCrude

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open Crude Whitney Reading WeakExchange.Geometry CrudeApply
open GlueAverage CellSurface
open Filter Topology Absorb

variable {w Cang ς ζ τ : ℝ}

/-- For the reference sector the required global bound follows from the
energy comparison. This is also available directly from the preparation
of the reference wave. -/
lemma reference_load {R J b μ ε : ℝ} {L : ℕ} [NeZero L] {g : Wave .d3 L}
    (hL : 4 ≤ L) (hJ : 0 < J) (hr : R = polaronR .d3 (4/J))
    (hb : 0 < b) (hb' : b < 1/8) (hμ : R^2*μ ≤ kappaConst .d3 + 1)
    (hsec : WeakExchange.sector .d3 L (GlueAverage.count .d3 J b L) g)
    (hn : nsq g = 1) (hp : -1 ≤ pL .d3 J μ L) (hε : ε ≤ 1)
    (he : surfaceEnergy .d3 R (R^2*μ) Finset.univ g ≤
      (-pL .d3 J μ L + ε) * vol .d3 R (Finset.univ : Region .d3 L))
    (t : Sites .d3 L) :
    R^2 * kinetic .d3 Finset.univ (shift t g) + occupation .d3 Finset.univ (shift t g) ≤
      referenceDensity * vol .d3 R (Finset.univ : Region .d3 L) :=
  (translated_budget hL hJ hr hb hb' hμ hsec hn hp hε he t).2.2

/-- The whole Section 11 contribution to the reference price, on the outer
region used for gluing. The local hypothesis is required only on surface
cubes. The conclusion includes nonemptiness for every second-side reading
and the bound before summing. -/
theorem reference_area (ha : 0 ≤ Cang) (hτ : 0 < τ)
    (hς : 0 < ς) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hζ : 0 < ζ) (hw : 4 ≤ w) (hzw : ζ < 1/w) :
    ∀ᶠ R : ℝ in atTop,
      let l := Exterior.side R
      let T := gap R w
      ∀ {L q m : ℕ} [NeZero L] {g : Wave .d3 L}
        (hq : 2 ≤ q) (hp : CellParams L m l) (_hqL : q ∣ L)
        (_hper : CorrectPeriod R (ς*ζ) q) (_hs : 1000*w ≤ (q:ℝ)/R)
        (hg : nsq g = 1) (u : Sites .d3 L → Kind) (r : ℕ),
        let O := outerRegion .d3 L q u r
        let A := referenceConstant Cang ς / w
        O.Nonempty → (Oᶜ).Nonempty →
        (∀ t, R^2 * kinetic .d3 Finset.univ (shift t g) + occupation .d3 Finset.univ (shift t g) ≤
          referenceDensity * vol .d3 R (Finset.univ : Region .d3 L)) →
        (∀ z ∈ surfaceCubes .d3 q O, angles hq hp T O z Cang ς ζ R τ g) →
        ∃ hj : ∀ a : Draw .d3 L q m l, (right T O a).Nonempty,
          let Q := fun z => stripPrice hp T O z ς ζ R τ hg hj
          (∀ z ∈ surfaceCubes .d3 q O, avg hq (Q z) ≤ A * ((q:ℝ)/R)^2) ∧
          avg hq (fun a t => ∑ z ∈ surfaceCubes .d3 q O, Q z a t) ≤ A * area q R O := by
  filter_upwards [reference_strip ha hτ hς hpath hζ hw hzw, side_eventually,
    eventually_ge_atTop (1:ℝ)] with R hstrip hl hR
  intro l T L q m _ g hq hp hqL hper hs hg u r O A ho ho' hb hang
  have hS : outerCorners .d3 L q u r ⊆ corners .d3 L q := Finset.filter_subset _ _
  obtain ⟨ht,ht',_⟩ := gap_bounds hR hw hl hs
  have hj : ∀ a : Draw .d3 L q m l, (right T O a).Nonempty :=
    fun a => (both_nonempty hp hqL ht ht' hS ho ho' a).2
  have hqz (z) (hz : z ∈ surfaceCubes .d3 q O) :
      avg hq (stripPrice hp T O z ς ζ R τ hg hj) ≤ A * ((q:ℝ)/R)^2 :=
    hstrip hq hp hqL hS (Finset.mem_filter.mp hz).1 hper hs hg hb (hang z hz) hj
  exact ⟨hj,hqz,sum_area hq _ hqz⟩

end WeakExchange.SecondCrude
