-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideBase2D
public import WeakExchange.FullChargeSide
public import WeakExchange.ForcedFullAll
import Mathlib

/-!
# One-body factor and scale conditions of the wide window (`SquareTJ.WideCellBase2D`)

The one-body factor of the wide window replaces `FullKeepMany.factor`. The numerical constant of the
simple estimate on one cell is the one of the general library with `ς / 16` in place of `ς`, so all
budgets of the general library are used with this argument.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Cell

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.Whitney WeakExchange.Reading
open WeakExchange.GluePrice WeakExchange.HotCubes
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.WideJoin2D SquareTJ.WideCells2D
open SquareTJ.WideFull2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped BigOperators Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesWideCellBase2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L]

/-- Side without readings, with the lengths `R` and `ζ` of the wide window and the family `P` of the
free cells recorded in the type. -/
abbrev WSide (_R _ζ : ℝ) (W : Region .d2 L) (τ : ℝ) (_P : Finset (Region .d2 L)) (ι κ : Type)
    [Fintype κ] := JointState.Side W τ ∅ ι κ

/-- Labels of a side without readings. -/
abbrev ReadSpace (W : Region .d2 L) (τ : ℝ) (_P : Finset (Region .d2 L)) (ι : Type) :=
  JointState.ReadSpace W τ ∅ ι

/-- Measure of the labels of a side without readings. -/
abbrev readMeasure (W : Region .d2 L) (τ : ℝ) (_P : Finset (Region .d2 L)) (ι : Type) [Fintype ι] :
    Measure (JointState.ReadSpace W τ ∅ ι) := JointState.readMeasure W τ ∅ ι

section Interface

variable {R w ς ζ τ η μ b : ℝ} {kc : ℕ} {I J W : Region .d2 L} {P : Finset (Region .d2 L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

namespace WSide

variable (s : WSide R ζ W τ P ι κ)

abbrev spin (ς : ℝ) (_kc : ℕ) (ω : ReadSpace W τ P ι) : Sites .d2 L → Spinor :=
  sideWideSpin s ς ζ R ω

abbrev dir (ς : ℝ) (_kc : ℕ) (ω : ReadSpace W τ P ι) : Sites .d2 L → Fin 3 → ℝ :=
  sideWideDir s ς ζ R ω

abbrev T (X : Region .d2 L) (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) : Matrix ↥X ↥Wᶜ ℂ :=
  sideWideT s X ς ζ R kc ω

/-- Attenuated weight of a surface bond. -/
abbrev mult (ς : ℝ) (ω : ReadSpace W τ P ι) : Sites .d2 L → ℂ := sideWideMult s ς ζ R ω

abbrev turned (w ς : ℝ) (u : Spinor) (ω : ReadSpace W τ P ι) (x : Sites .d2 L) : Spinor :=
  sideWideTurned s R w ς ζ u ω x

abbrev withCutoffs (w ς : ℝ) (_kc : ℕ) (u : Spinor) (N : ReadSpace W τ P ι → Region .d2 L)
    (hN : ∀ z, MeasurableSet {ω | z ∈ N ω}) : WSide R ζ W τ P ι κ :=
  sideWideWithCutoffs s R w ς ζ u N hN

abbrev measuredMass (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (Y : Region .d2 L)
    (φ : Sites .d2 L → ℝ) : ℝ := sideWideMeasuredMass s ς ζ R kc ω Y φ

abbrev measuredGrad (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (Y : Region .d2 L)
    (φ : Sites .d2 L → ℝ) : ℝ := sideWideMeasuredGrad s ς ζ R kc ω Y φ

abbrev measuredPrice (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (Y : Region .d2 L)
    (φ : Sites .d2 L → ℝ) (μ : ℝ) : ℝ := sideWideMeasuredPrice s ς ζ R μ kc ω Y φ

abbrev strip (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) : ℝ := sideWideStrip s R ζ ς kc ω

abbrev extra (w ς μ b : ℝ) (_kc : ℕ) (u : Spinor) (N : ReadSpace W τ P ι → Region .d2 L)
    (ω : ReadSpace W τ P ι) : ℝ := sideWideExtra s R w ς ζ μ b u N P ω

abbrev cost (I J : Region .d2 L) (w ς μ b : ℝ) (kc : ℕ) (u : Spinor)
    (N : ReadSpace W τ P ι → Region .d2 L) (hN : ∀ z, MeasurableSet {ω | z ∈ N ω})
    (ω : ReadSpace W τ P ι) : ℝ := sideWideCost s I J R w ς ζ μ b kc u N hN P ω

abbrev localCost (ς μ η b : ℝ) (kc : ℕ) (u : Spinor) (K : Cells .d2 L R w)
    (ω : ReadSpace W τ P ι) (z : Sites .d2 L) : ℝ :=
  sideWideLocalCost s R w ς ζ μ b kc u K P η ω z

section Facts
omit [Fintype ι] [DecidableEq ι]

lemma spin_unit (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (x : Sites .d2 L) :
    sq2 (s.spin ς kc ω x) = 1 := sideWideSpin_unit s ς ζ R ω x

lemma dir_unit (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (x : Sites .d2 L) :
    vecNormSq (s.dir ς kc ω x) = 1 := sideWideDir_unit s ς ζ R ω x

lemma mSpin (ς : ℝ) (kc : ℕ) (z : Sites .d2 L) (i : Fin 2) :
    Measurable fun ω => s.spin ς kc ω z i := measurable_sideWideSpin s ς ζ R z i

lemma mDir (ς : ℝ) (kc : ℕ) (x : Sites .d2 L) : Measurable fun ω => s.dir ς kc ω x :=
  measurable_sideWideDir s ς ζ R x

lemma mMult (ς : ℝ) (x : Sites .d2 L) : Measurable fun ω => s.mult ς ω x :=
  measurable_sideWideMult s ς ζ R x

lemma mT (X : Region .d2 L) (ς : ℝ) (kc : ℕ) (x : ↥X) (y : ↥Wᶜ) :
    Measurable fun ω => s.T X ς kc ω x y := measurable_sideWideT s X ς ζ R kc x y

lemma contraction {X : Region .d2 L} (hX : X ⊆ Wᶜ) (ς : ℝ) (hL : 2 ^ kc ∣ L)
    (ω : ReadSpace W τ P ι) : (1 - s.T X ς kc ω * (s.T X ς kc ω)ᴴ).PosSemidef :=
  sideWideT_contraction s hX ς ζ R hL ω

end Facts

lemma cost_le {u : Spinor} (hμ : 0 ≤ μ) (hR : 1 ≤ R) (hw : 2 ≤ w) (hζ : 4 * ζ + 1 / R ≤ 1)
    (hς : 0 < ς) (hu : sq2 u = 1) (kc : ℕ) (hD : deepSites R w ζ W ⊆ layer I J)
    (he : layer I J ⊆ Wᶜ) (K : Cells .d2 L R w) (η b : ℝ) (ω : ReadSpace W τ P ι) :
    s.cost I J w ς μ b kc u (s.nonfull K η) (s.mNonfull K η) ω ≤
      R ^ 2 * s.strip ς kc ω + ∑ z ∈ activeBoxes K W, s.localCost ς μ η b kc u K ω z :=
  sideWideCost_le s hμ hR hw hζ hς hu kc hD he K P η b ω

omit [Fintype ι] [DecidableEq ι] in
lemma near_direction (H : SpinScales L R w ς ζ η kc) {ω : ReadSpace W τ P ι} {B : Region .d2 L}
    {p : Fin 3 → ℝ} (hp : euclidNorm3 p = 1)
    (h : (∑ z ∈ B ∩ Wᶜ, ∑ j, (s.original ω z j - p j) ^ 2) / R ^ 2 ≤ η)
    {x : Sites .d2 L} (hx : x ∈ away .d2 R Bᶜ) (hd : 3 * ζ ≤ rescaledDist R W x) :
    euclidNorm3 (s.dir ς kc ω x - p) ≤ 3 / w ^ 3 := sideWide_near_direction s H hp h hx hd

theorem slow (H : SpinScales L R w ς ζ η kc) (K : Cells .d2 L R w) (ω : ReadSpace W τ P ι) :
    SlowOn R w W (s.nonfull K η ω) (s.dir ς kc ω) := wide_slow_on_2d s H K ω

theorem box_cap (H : SpinScales L R w ς ζ η kc) (K : Cells .d2 L R w) (ω : ReadSpace W τ P ι)
    {u : Spinor} (hζ : 3 * ζ + 1 / R ≤ w) (hu : sq2 u = 1) (hb : 0 ≤ b) (μ : ℝ)
    (z : Sites .d2 L) :
    boxSpatial K μ b u W (s.nonfull K η ω) P (s.dir ς kc ω) z ≤ highPrice .d2 μ * w ^ 2 :=
  wide_box_cap_2d s H K ω hζ hu hb μ P z

end WSide

end Interface

/-- One-body factor of the wide window for a normalized pair `p` outside of `I`. -/
def factor (ς ζ R : ℝ) (kc : ℕ) (I : Region .d2 L) (p : Pair .d2 L) : Kernel .d2 L :=
  smoothedFactor .d2 ς kc Iᶜ (fun t => textureMatrix textureCutoff
    (wideBloch Iᶜ (wideRadius2D ς ζ R I) (fun y => blochVec (p.χ y)) t)) p.F

/-- Constant of the simple estimate on one cell, `4 (21 · 128 / (ς ζ))² + 4 Λ² + 26`. -/
def simpleConst (ς ζ : ℝ) : ℝ := hotSimpleConst .d2 (ς / 16) ζ 16

lemma simpleConst_eq (ς ζ : ℝ) :
    simpleConst ς ζ = 4 * (21 * (128 / (ς * ζ))) ^ 2 + 4 * hotKeepLipConst ^ 2 + 26 := by
  have h : (2 : ℝ) ^ (Dim.d2.toNat + 1) / (ς / 16 * ζ) = 128 / (ς * ζ) := by
    rw [show ς / 16 * ζ = (ς * ζ) / 16 by ring, div_div_eq_mul_div]
    norm_num [Dim.toNat]
  unfold simpleConst hotSimpleConst
  dsimp only
  rw [h]
  norm_num [Dim.toNat]

/-- Scalar conditions on a cutoff, shared by the ordinary retention and the one near hot cubes. -/
abbrev Cutoff (R w : ℝ) (I N : Region .d2 L) (φ : Sites .d2 L → ℝ) : Prop :=
  FullKeepMany.Cutoff R w I N φ

/-- The assumptions on `μ`, on the dyadic scale and on the radius of the wide window outside of `I`. -/
structure Scales (I : Region .d2 L) (R ς ζ μ : ℝ) (kc : ℕ) : Prop where
  hς : 0 < ς
  small : ς ≤ 1
  hζ : 0 < ζ
  narrow : ζ ≤ 1 / 200
  large : 2 / ζ ≤ R
  close : |μ - kappaConst .d2| ≤ 1
  divides : 2 ^ kc ∣ L
  lower : ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ)
  upper : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R
  hr4 : 4 ≤ ς * ζ * R
  hL_r : ς * ζ * R ≤ (L : ℝ)
  hϱ : (Nat.ceil ((R / ζ) ^ ((1 : ℝ) / 2)) : ℝ) ≤ ς * ζ * R
  nonempty : I.Nonempty

variable {R w ς ζ η μ τ : ℝ} {kc : ℕ} {I N₀ : Region .d2 L}

omit [NeZero L] in
theorem scales_of_spin (h : SpinScales L R w ς ζ η kc) (hI : I.Nonempty) (hw : ζ * w ≤ 1 / 100)
    (hR : 2 / ζ ≤ R) (hm : |μ - kappaConst .d2| ≤ 1) : Scales I R ς ζ μ kc :=
  ⟨h.hς, h.small.le, h.hζ, by linarith only [hw, mul_le_mul_of_nonneg_left h.hw h.hζ.le],
    hR, hm, h.divides, h.lower, h.upper, h.hr4, h.hL_r, h.hϱ, hI⟩

omit [NeZero L] in
lemma Scales.mu_le (s : Scales I R ς ζ μ kc) : |μ| ≤ 26 := by
  have h := abs_sub_abs_le_abs_sub μ (kappaConst .d2)
  rw [abs_of_pos (Sec1.kappaConst_pos .d2)] at h
  linarith only [s.close, h, kappaConst_le_twenty_five .d2]

variable {P : Finset (Region .d2 L)} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

lemma normalized_eq (s : WSide R ζ I τ P ι κ) (ς : ℝ) (kc : ℕ) (ω : ReadSpace I τ P ι) :
    sideWideNormalized s ς ζ R kc ω = factor ς ζ R kc I (s.pair ω) := rfl

/-- The measured price of a cell in terms of the one-body factor. -/
theorem measuredPrice_eq (s : WSide R ζ I τ P ι κ) (hR : 0 ≤ R) (ς μ : ℝ) (kc : ℕ)
    (ω : ReadSpace I τ P ι) (Y : Region .d2 L) (φ : Sites .d2 L → ℝ) :
    s.measuredPrice ς kc ω Y φ μ = s.mass ω *
      (smoothedGradEnergy .d2 R Y (scalarSiteDiag .d2 L φ * factor ς ζ R kc I (s.pair ω)) -
        μ * smoothedMass .d2 Y (scalarSiteDiag .d2 L φ * factor ς ζ R kc I (s.pair ω))) := by
  change sideWideMeasuredPrice s ς ζ R μ kc ω Y φ = _
  unfold sideWideMeasuredPrice
  rw [sideWideMeasuredGrad_eq s ς ζ R kc ω Y φ hR, sideWideMeasuredMass_eq s ς ζ R kc ω Y φ,
    mul_left_comm μ, ← mul_sub, normalized_eq]

/-- Restriction of the measured price to the deep sites loses nothing. -/
theorem measuredPrice_deepSites_eq (s : WSide R ζ I τ P ι κ) (hR : 1 ≤ R) (hw : 1 ≤ w)
    (hζ : 0 < ζ) (kc : ℕ) (K : Cells .d2 L R w) (ω : ReadSpace I τ P ι) (z : Sites .d2 L) :
    s.measuredPrice ς kc ω (K.box z ∩ deepSites R w ζ I) (s.retention K η ω) μ =
      s.mass ω * cellHoleExcess K ζ μ I (factor ς ζ R kc I (s.pair ω)) (s.retention K η ω) z := by
  have hR0 : 0 < R := by linarith
  have hw0 : 0 < w := by linarith
  let φ := s.retention K η ω
  let D₁ : Region .d2 L := K.box z ∩ deepSites R w ζ I
  let Y_K : Region .d2 L := K.box z ∩ away .d2 (4 * ζ * R) I
  have hD_sub_Y : D₁ ⊆ Y_K := by
    intro x hx
    obtain ⟨hxK, hxD⟩ := Finset.mem_inter.mp hx
    have haway := deep_away s.nonempty hR0 hxD
    rw [compl_compl] at haway
    exact Finset.mem_inter.mpr ⟨hxK, haway⟩
  have hvanish : ∀ x ∈ Y_K, x ∉ D₁ →
      φ x = 0 ∧ ∀ a : Fin Dim.d2.toNat, φ (x + Pi.single a 1) = 0 := by
    intro x hxY hxnotD
    obtain ⟨hxK, hxAway⟩ := Finset.mem_inter.mp hxY
    have hx_notW : x ∉ I := fun hxW => by
      have h := (Finset.mem_filter.mp hxAway).2 x hxW
      rw [torusMaxDist_self', Nat.cast_zero] at h
      nlinarith
    have hu4ζ : 4 * ζ ≤ rescaledDist R I x := by
      rw [rescaledDist, le_div_iff₀ hR0]
      obtain ⟨v, hvW, hveq⟩ := exists_mem_distSet_eq x s.nonempty
      rw [← hveq]
      exact (Finset.mem_filter.mp hxAway).2 v hvW
    have hdepth_eq : depth R I x = rescaledDist R I x := depth_eq s.nonempty R x
    have hu_gt5w : 5 * w < rescaledDist R I x := by
      by_contra hle
      push Not at hle
      apply hxnotD
      refine Finset.mem_inter.mpr ⟨hxK, Finset.mem_filter.mpr
        ⟨Finset.mem_compl.mpr hx_notW, ?_, ?_⟩⟩
      · rwa [hdepth_eq]
      · rwa [hdepth_eq]
    refine ⟨keepWeight_of_two_w_le hw0 _ (by linarith), fun a => ?_⟩
    let y := x + Pi.single a 1
    have hxy : torusMaxDist x y ≤ 1 := torusMaxDist_add_single_le_one x a
    have hdu := abs_rescaledDist_sub_le hR0 I y x
    rw [torusMaxDist_comm' y x] at hdu
    have h1R : (torusMaxDist x y : ℝ) / R ≤ 1 :=
      (div_le_one hR0).mpr ((show (torusMaxDist x y : ℝ) ≤ 1 by exact_mod_cast hxy).trans hR)
    have huy : 2 * w ≤ rescaledDist R I y := by linarith [(abs_le.mp hdu).1]
    exact keepWeight_of_two_w_le hw0 _ huy
  rw [measuredPrice_eq s hR0.le]
  unfold cellHoleExcess
  rw [HotRegular.smoothedGradEnergy_sub_smoothedMass_subset hD_sub_Y φ
    (factor ς ζ R kc I (s.pair ω)) hvanish]

/-- The local cost of one box as the mass times the collar excess with the wide factor. -/
theorem localCost_eq_mass_mul_cellCollarExcess (s : WSide R ζ I τ P ι κ) (l kc : ℕ) (hR : 1 ≤ R)
    (hw : 2 ≤ w) (hζ : 0 < ζ) {u : Spinor} (hu : sq2 u = 1) (K : Cells .d2 L R w)
    (ω : ReadSpace I τ P ι) (z : Sites .d2 L) :
    s.localCost ς μ η (freeRate .d2 l) kc u K ω z =
      s.mass ω * cellCollarExcess K l ζ μ 0 (seaCap .d2 μ) I (factor ς ζ R kc I (s.pair ω))
        (s.retention K η ω) (seaWeightOne R w (blochVec u) I (s.nonfull K η ω) (s.dir ς kc ω))
        (turnedDirOne R w u I (s.dir ς kc ω)) (antiferroCells R w I (s.nonfull K η ω) P) z := by
  change s.measuredPrice ς kc ω (K.box z ∩ deepSites R w ζ I) (s.retention K η ω) μ +
    s.mass ω * boxSpatial K μ (freeRate .d2 l) u I (s.nonfull K η ω) P (s.dir ς kc ω) z = _
  unfold cellCollarExcess
  rw [measuredPrice_deepSites_eq s hR (by linarith) hζ kc K ω z,
    HotRegular.boxSpatial_eq_cellSeaExcess_add_cellExchangeExcess hR hw K l μ hu I
      (s.nonfull K η ω) P (WSide.dir_unit s ς kc ω) z]
  ring

end SquareTJ.Wide.Cell
