-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SecondCrudeMean
public import WeakExchange.GlueAverageDirections
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.SecondCrude

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open Crude Whitney Reading WeakExchange.Geometry CrudeApply
open GlueAverage CellSurface
open JointState MeasureTheory

variable {L m q l T : ℕ} [NeZero L] {R w C Cang ς ζ τ : ℝ}
    {O S : Region .d3 L} {z : Sites .d3 L} {g : Wave .d3 L}

/-- The three terms of Section 11 on the right-hand read space of
`GlueAverage.snappedCosts`. The first partition is absent from the integrand. -/
def stripPrice (hp : CellParams L m l) (T : ℕ) (O : Region .d3 L) (z : Sites .d3 L)
    (ς ζ R τ : ℝ) (hg : nsq g = 1)
    (hj : ∀ a : Draw .d3 L q m l, (right T O a).Nonempty)
    (a : Draw .d3 L q m l) (t : Sites .d3 L) : ℝ :=
  let hv := validCellParams_iff_cellParams.mpr hp
  let B := ExteriorBoxes.snapped hv (outerSet T O) (shiftToSite a.1.1) a.2 (hj a)
  let r := B.side τ (embed_unit ((shift_nsq t g).trans hg))
  R^2 * ∫ ω, rowQ r (boxAt hv a.2) (cube q z) ς ζ R (dyadicCutoff ς ζ R) ω
    ∂readMeasure (right T O a) τ B.family ↥B.family

/-- Identify the integrated price before taking either finite average. -/
lemma stripPrice_eq (hp : CellParams L m l) (hg : nsq g = 1)
    (hj : ∀ a : Draw .d3 L q m l, (right T O a).Nonempty)
    (hl : 5 ≤ l) (hL : 2*l ≤ L) (hd : 2^dyadicCutoff ς ζ R ∣ L)
    (hς : 0 < ς) (hs : ς < 1) (z : Sites .d3 L) (τ : ℝ) :
    stripPrice hp T O z ς ζ R τ hg hj =
      fun a => charge (validCellParams_iff_cellParams.mpr hp) T O z ς ζ R τ g (sample a) := by
  let hv := validCellParams_iff_cellParams.mpr hp
  have hi : ∀ a : Sample .d3 L q m l, (inside (outerSet T O) a).Nonempty :=
    fun a => hj ((a.1,a.2),a.2)
  funext a t
  exact congrFun (sidePrice_eq hv (embed_unit ((shift_nsq t g).trans hg))
    hi hl hL hd hς hs z τ) (sample a)

/-- The exact angle estimate to be supplied for a grid cube. The placement
law is the marginal on the common shift and the second partition. -/
def angles (hq : 2 ≤ q) (hp : CellParams L m l) (T : ℕ) (O : Region .d3 L)
    (z : Sites .d3 L) (Cang ς ζ R τ : ℝ) (g : Wave .d3 L) : Prop :=
  let hv := validCellParams_iff_cellParams.mpr hp
  let π := draw L m l (quarticIsBoundedShiftLaw Dim.d3.toNat hq)
  ∀ t : Sites .d3 L, CrudeApply.AngleMean π (inside (outerSet T O))
    (fun a => boxAt hv a.2) (boxes (outerSet T O)) (boxes (outerSet T O))
    (cube q z) Cang ς ζ ((q:ℝ)/R) R (dyadicCutoff ς ζ R) l τ (embed (shift t g))

/-- Finite-scale strip bound for the joint law of Section 14.3. -/
theorem mean_strip (hq : 2 ≤ q) (hp : CellParams L m l) (hqL : q ∣ L)
    (hS : S ⊆ corners .d3 L q) (hz : z ∈ corners .d3 L q)
    (hper : CorrectPeriod R (ς*ζ) q)
    (hw : 4 ≤ w) (hs : 1000*w ≤ (q:ℝ)/R)
    (ha : 0 ≤ Cang) (hτ : 0 < τ) (hς : 0 < ς) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hζ : 0 < ζ) (hzw : ζ < 1/w)
    (hR : 3 ≤ R) (hl : 5 ≤ l) (h320 : 320*(l:ℝ) ≤ R) (hcut : 1 ≤ ς * ζ * R)
    (hlR : sigmaRadius .d3 * (l:ℝ) + 2 ≤ 1/2 * ζ * R)
    (he : errorTerm ζ R τ l ≤ 1/w) (hC : 0 ≤ C)
    (hg : nsq g = 1)
    (hbudget : ∀ t, R^2 * kinetic .d3 Finset.univ (shift t g) +
      occupation .d3 Finset.univ (shift t g) ≤ C * vol .d3 R (Finset.univ : Region .d3 L)) :
    let O := S.biUnion (cube q)
    let T := gap R w
    angles hq hp T O z Cang ς ζ R τ g →
    ∀ hj : ∀ a : Draw .d3 L q m l, (right T O a).Nonempty,
      avg hq (stripPrice hp T O z ς ζ R τ hg hj) ≤
        stripConstant 2 Cang ς C / w * ((q:ℝ)/R)^2 := by
  intro O T hang hj
  have hr : 0 < R := by linarith
  have hq0 : 0 < q := by omega
  have hq' := Nat.le_of_dvd (NeZero.pos L) hqL
  have hrq : R ≤ (q:ℝ) := by
    simpa using (le_div_iff₀ hr).mp (show 1 ≤ (q:ℝ)/R by linarith)
  have hlq : 320*l ≤ q := by exact_mod_cast h320.trans hrq
  have hL : 96 * (3*l) + 8*l + 6 < L := by omega
  have hs' : ς < 1 := by
    linarith [mul_le_mul_of_nonneg_right (three_le_pathConst .d3) hς.le]
  have hz' : ζ ≤ 1 := hzw.le.trans ((one_div_le_one_div_of_le zero_lt_one
    (show 1 ≤ w by linarith)).trans (by norm_num))
  have hzq := (mul_le_of_le_one_left hr.le hz').trans hrq
  have hd := cutoff_dvd hper hqL
  obtain ⟨ht,ht',_⟩ := gap_bounds (by linarith : 1 ≤ R) hw
    (by linarith [(Nat.cast_nonneg (α := ℝ) l)] : (l:ℝ) ≤ R) hs
  rw [stripPrice_eq hp hg hj hl (by omega) hd hς hs' z τ, avg_sample]
  exact translated (validCellParams_iff_cellParams.mpr hp)
    (cornerPlaneGrid_hasMinGap (d := Dim.d3.toNat) hq0 hqL) (by omega)
    (by omega) ht' (cornerPlaneGrid_isBoxUnion .d3 hq0 hqL hS)
    (quarticIsBoundedShiftLaw Dim.d3.toNat hq) ha hτ hq0 hqL hz hς hpath hζ hz' hzq
    hR hl hcut hd hlR hL he hC hbudget hang

end WeakExchange.SecondCrude
