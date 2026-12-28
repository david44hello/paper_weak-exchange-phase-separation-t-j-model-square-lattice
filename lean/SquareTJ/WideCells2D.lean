-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideJoin2D
public import WeakExchange.JointTurn
public import WeakExchange.JointBands
public import WeakExchange.JointVariation
public import WeakExchange.JointSeaAverage
public import WeakExchange.JointAverageSplit
public import WeakExchange.JointLocalize
public import WeakExchange.JointCharges
import Mathlib

/-!
# The wide window: sea, comparison with separate prices, and split into boxes (`SquareTJ.WideCells2D`)

Continues `SquareTJ.WideJoin2D` (the paper, Section 6). Proved here:
1. `WideSeaProfile.sea_price`: a bound for the energy of the patched sea.
2. `wide_marginal_comparison_2d`: the joined state has at most the energy of the two states plus one
   price for each side (`sideWideCost`), the term `bulkError` and a boundary term.
3. `sideWideCost_le`: `sideWideCost` is at most `R² * sideWideStrip` plus a sum of the local prices
   `sideWideLocalCost` over the active boxes.

Hypotheses of 2: the data in the structure `WideCollarData`, the separation of `I` and `J`, and
almost surely a slow variation of both directions.

Missing from Proposition 6.1: this file estimates neither the strip nor the local prices. The strip
is bounded by the energy of Proposition 5.5 in `SquareTJ.WideStrip2D`, and Proposition 5.5 is not
proved. Prices of full, empty and other cells are in `SquareTJ.WideFull2D`. The mean over the
surfaces is missing.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.WideCells2D

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.Whitney WeakExchange.Reading
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.WideJoin2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Spin (Label ip Cfg)
open HubbardTexture (sq2)
open scoped BigOperators Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesWideCells2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L]
variable {R w ς ζ τ : ℝ} {kc : ℕ} {I J W : Region .d2 L}
    {P P' : Finset (Region .d2 L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

/-! ### Part 1: Wide-window `WideSeaProfile` and sea energy bound -/

/-- Wide-window spatial input to the torus sea (matching `JointState.SeaProfile` with
`sideWideSpin` in place of `s.spin`). -/
structure WideSeaProfile (R w ς ζ : ℝ) (kc : ℕ) (s : Side I τ P ι κ) (r : Side J τ P' ι' κ')
    (H : Type) [Fintype H] where
  hR : 1 ≤ R
  hw : 1 ≤ w
  hς : 0 < ς
  small : ς < 1
  divides : 2 ^ kc ∣ L
  wide : Wide R w I J
  spin : ReadPair I J τ P P' ι ι' → Sites .d2 L → Spinor
  norm : ∀ ω, ∀ x ∈ layer I J, sq2 (spin ω x) = 1
  first : ∀ ω, ∀ x ∈ layer I J, depth R I x < 2 * w → spin ω x = sideWideSpin s ς ζ R ω.1 x
  second : ∀ ω, ∀ x ∈ layer I J, depth R J x < 2 * w → spin ω x = sideWideSpin r ς ζ R ω.2 x
  mSpin : ∀ x t, Measurable (fun ω => spin ω x t)
  free : ReadPair I J τ P P' ι ι' → Region .d2 L
  subset : ∀ ω, free ω ⊆ layer I J
  away : ∀ ω, ∀ z ∈ free ω,
    (s.g ω.1 z = 0 ∧ 2 ≤ depth R I z ∧ depth R I z ≤ 4 * w ∧ 2 * w ≤ depth R J z) ∨
    (r.g ω.2 z = 0 ∧ 2 ≤ depth R J z ∧ depth R J z ≤ 4 * w ∧ 2 * w ≤ depth R I z)
  mFree : ∀ z, MeasurableSet {ω | z ∈ free ω}
  state : ∀ ω, Cfg ↥(free ω) → EuclideanSpace ℂ H
  unit : ∀ ω, (∑ σ, ‖state ω σ‖ ^ 2) = 1
  mState : ∀ (σ : Cfg (Sites .d2 L)) k, Measurable (fun ω => state ω (fun z => σ z.val) k)

namespace WideSeaProfile

variable {H : Type} [Fintype H] {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}
  (A : WideSeaProfile R w ς ζ kc s r H)

section Helpers
omit [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

def mask (_A : WideSeaProfile R w ς ζ kc s r H) (ω : ReadPair I J τ P P' ι ι') (x : Sites .d2 L) : ℝ :=
  s.sea R w ω.1 x * r.sea R w ω.2 x

lemma mask_meas (x : Sites .d2 L) : Measurable (fun ω => A.mask ω x) :=
  ((s.mSea R w x).comp measurable_fst).mul ((r.mSea R w x).comp measurable_snd)

lemma mask_off (ω : ReadPair I J τ P P' ι ι') {x : Sites .d2 L} (hx : x ∉ layer I J) :
    A.mask ω x = 0 := by
  have hw : 0 < w := lt_of_lt_of_le zero_lt_one A.hw
  have he (W : Region .d2 L) (h : x ∈ W) : depth R W x ≤ w := by
    simp [depth, torusDist_eq_zero_of_mem h, hw.le]
  unfold mask Side.sea
  by_cases hi : x ∈ I
  · rw [oneSideSeaWeight_eq_zero_of_le_w hw (he I hi), zero_mul]
  · have hj : x ∈ J := Classical.byContradiction fun hj => hx (mem_layer.mpr ⟨hi, hj⟩)
    rw [oneSideSeaWeight_eq_zero_of_le_w hw (he J hj), mul_zero]

def active (ω : ReadPair I J τ P P' ι ι') (k : Option (Sites .d2 L)) : Region .d2 L :=
  Finset.univ.filter fun x => A.mask ω x * SeaProfile.patch R w I J k x ≠ 0

lemma active_mem (ω : ReadPair I J τ P P' ι ι') (k : Option (Sites .d2 L)) {x : Sites .d2 L}
    (hx : x ∈ A.active ω k) : x ∈ layer I J := by
  by_contra h
  exact (Finset.mem_filter.mp hx).2 (by rw [A.mask_off ω h, zero_mul])

lemma active_meas (k : Option (Sites .d2 L)) (x : Sites .d2 L) :
    MeasurableSet {ω | x ∈ A.active ω k} := by
  simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (measurableSet_eq_fun ((A.mask_meas x).mul measurable_const) measurable_const).compl

def phase (ω : ReadPair I J τ P P' ι ι') (k : Option (Sites .d2 L)) (x : Sites .d2 L) : ℂ :=
  align (anchor (A.active ω k) (A.spin ω)) (A.spin ω x)

lemma phase_unit (ω : ReadPair I J τ P P' ι ι') (k : Option (Sites .d2 L)) (x : Sites .d2 L) :
    ‖A.phase ω k x‖ = 1 := align_unit _ _

lemma phase_meas (k : Option (Sites .d2 L)) (x : Sites .d2 L) :
    Measurable (fun ω => A.phase ω k x) := by
  have hs (y) : Measurable (fun ω => A.spin ω y) := measurable_pi_iff.mpr (A.mSpin y)
  exact align_meas (measurable_anchor (A.active_meas k) hs) (hs x)

def assemble (μ : ℝ) : WideGluing R w ς ζ kc s r (Option (Sites .d2 L)) H where
  hR := A.hR
  hw := A.hw
  hς := A.hς
  small := A.small
  divides := A.divides
  wide := A.wide
  spin := A.spin
  norm := A.norm
  first := A.first
  second := A.second
  mSpin := A.mSpin
  patches := Finset.univ
  Γ := torusSeaR .d2 L (nnFermiModes .d2 L R μ)
  proj := nnFermiModes_isRealProjKernel .d2 L R μ
  θ := fun _ k x => SeaProfile.patch R w I J k x
  c := A.phase
  cover := fun ω x _ => by
    have he : ∀ k, (SeaProfile.patch R w I J k x) ^ 2 * ‖A.phase ω k x‖ ^ 2 =
        (SeaProfile.patch R w I J k x) ^ 2 := fun k => by rw [A.phase_unit, one_pow, mul_one]
    simp_rw [he]
    exact (GluePrice.sum_seaTheta_sq _ _ _ _ _ x).le
  mθ := fun _ _ => measurable_const
  mc := A.phase_meas
  free := A.free
  subset := A.subset
  away := A.away
  mFree := A.mFree
  state := A.state
  unit := A.unit
  mState := A.mState

def direction (ω : ReadPair I J τ P P' ι ι') (x : Sites .d2 L) := blochVec (A.spin ω x)

def patchSpin (ω : ReadPair I J τ P P' ι ι') (k : Option (Sites .d2 L)) (x : Sites .d2 L) :=
  A.phase ω k x • star (A.spin ω x)

def smallVariation (ω : ReadPair I J τ P P' ι ι') : Prop :=
  ∀ k, ∀ x ∈ A.active ω k, ∀ y ∈ A.active ω k,
    ∑ a, (A.direction ω x a - A.direction ω y a) ^ 2 ≤ 1

lemma patchSpin_unit (ω : ReadPair I J τ P P' ι ι') (k : Option (Sites .d2 L)) (x : Sites .d2 L)
    (hx : A.mask ω x * SeaProfile.patch R w I J k x ≠ 0) : sq2 (A.patchSpin ω k x) = 1 := by
  have hm : x ∈ A.active ω k := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  rw [patchSpin, sq2_smul, phase_unit, sq2_star, A.norm _ _ (A.active_mem ω k hm), one_pow, one_mul]

lemma patchSpin_diff {ω : ReadPair I J τ P P' ι ι'} (h : A.smallVariation ω)
    (k : Option (Sites .d2 L)) (x y : Sites .d2 L)
    (hx : A.mask ω x * SeaProfile.patch R w I J k x ≠ 0)
    (hy : A.mask ω y * SeaProfile.patch R w I J k y ≠ 0) :
    sq2 (A.patchSpin ω k y - A.patchSpin ω k x) ≤
      (1 / 3 : ℝ) * ∑ a, (A.direction ω y a - A.direction ω x a) ^ 2 :=
  aligned_patch (S := A.active ω k) (ξ := A.spin ω)
    (fun z hz => A.norm ω z (A.active_mem ω k hz)) (h k)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)

def price (μ : ℝ) (ω : ReadPair I J τ P P' ι ι') : ℝ :=
  fieldPrice R w μ I J (A.mask ω, A.direction ω)

end Helpers

lemma seaCount_eq (μ : ℝ) (ω : ReadPair I J τ P P' ι ι') :
    (A.assemble μ).seaCount ω = (s.mass ω.1 * r.mass ω.2) *
      (GluePrice.seaModeDensity .d2 L R μ * ∑ x, (A.mask ω x) ^ 2) :=
  congrArg (s.mass ω.1 * r.mass ω.2 * ·) (layer_sea_count (I := I) (J := J)
    Finset.univ (torusSeaR_diag .d2 L (nnFermiModes .d2 L R μ))
    (A.mask ω) (SeaProfile.patch R w I J) (A.phase ω) (GluePrice.sum_seaTheta_sq _ _ _ _ _)
    (A.phase_unit ω) (fun _ hx => A.mask_off ω hx))

set_option maxHeartbeats 800000 in
theorem sea_price {μ : ℝ} (hμ : 0 ≤ μ) (hRL : R ≤ L)
    (hwR : 64 ≤ w * R) (hwL : w * R ≤ 32 * L)
    (ω : ReadPair I J τ P P' ι ι') (hv : A.smallVariation ω) :
    (A.assemble μ).seaPrice μ ω ≤ (s.mass ω.1 * r.mass ω.2) * A.price μ ω := by
  have hm : 0 ≤ s.mass ω.1 * r.mass ω.2 :=
    mul_nonneg (nsqSide_nonneg _) (nsqSide_nonneg _)
  have h := GluePrice.section13_sea_energy_for_lift
    (lt_of_lt_of_le zero_lt_one A.hR) (lt_of_lt_of_le zero_lt_one A.hw)
    hRL hμ hwR hwL I J (A.direction ω) (A.mask ω) (A.patchSpin ω)
    (A.patchSpin_unit ω) (A.patchSpin_diff hv)
  have he := layer_sea_le_axis Finset.univ (nnFermiModes_isRealProjKernel .d2 L R μ)
    (A.mask ω) (SeaProfile.patch R w I J) (A.phase ω) (A.spin ω) (A.norm ω)
  unfold WideGluing.seaPrice WideGluing.seaEnergy
  rw [seaCount_eq, mul_left_comm (R ^ 2), mul_left_comm μ, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hm
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left he (sq_nonneg R)) le_rfl) h

end WideSeaProfile

/-! ### Part 2: Wide-window `WideCollarData` and `wide_marginal_comparison_2d` -/

section WideTurnHelpers
omit [Fintype ι] [DecidableEq ι]

/-- Wide-window turned spinor field, keeping `sideWideSpin` for `depth ≤ 2w`. -/
def sideWideTurned (s : Side W τ P ι κ) (R w ς ζ : ℝ) (u : Spinor)
    (ω : ReadSpace W τ P ι) (x : Sites .d2 L) : Spinor :=
  if depth R W x ≤ 2 * w then sideWideSpin s ς ζ R ω x
  else GluePrice.turnSpinor u (sideWideDir s ς ζ R ω x) (GluePrice.ramp01 (3 - depth R W x / w))

lemma sideWideTurned_unit (s : Side W τ P ι κ) (R w ς ζ : ℝ) {u : Spinor} (hu : sq2 u = 1)
    (ω : ReadSpace W τ P ι) (x : Sites .d2 L) : sq2 (sideWideTurned s R w ς ζ u ω x) = 1 := by
  unfold sideWideTurned
  split
  · exact sideWideSpin_unit s ς ζ R ω x
  · exact GluePrice.turnSpinor_sq2 hu (sideWideDir_unit s ς ζ R ω x) _

lemma measurable_sideWideDir (s : Side W τ P ι κ) (ς ζ R : ℝ) (x : Sites .d2 L) :
    Measurable fun ω => sideWideDir s ς ζ R ω x :=
  (continuous_pi fun i => continuous_blochVec_apply i).measurable.comp
    (measurable_pi_iff.mpr (measurable_sideWideSpin s ς ζ R x))

lemma measurable_sideWideTurned (s : Side W τ P ι κ) (R w ς ζ : ℝ) (u : Spinor) (x : Sites .d2 L) :
    Measurable fun ω => sideWideTurned s R w ς ζ u ω x := by
  by_cases h : depth R W x ≤ 2 * w
  · simp only [sideWideTurned, ite_eq_left h]
    exact measurable_pi_iff.mpr (measurable_sideWideSpin s ς ζ R x)
  · simp only [sideWideTurned, ite_eq_right h]
    exact (measurable_turn u _).comp (measurable_sideWideDir s ς ζ R x)

lemma sideWideTurned_dir (s : Side W τ P ι κ) (R : ℝ) {w : ℝ} (hw : 0 < w)
    (ς ζ : ℝ) {u : Spinor} (hu : sq2 u = 1) (ω : ReadSpace W τ P ι) (x : Sites .d2 L) :
    blochVec (sideWideTurned s R w ς ζ u ω x) =
      GluePrice.turnedDirOne R w u W (sideWideDir s ς ζ R ω) x := by
  rw [sideWideTurned, depth_eq s.nonempty]
  split
  · next h => exact (GluePrice.turnedDirOne_of_le_two_w hw hu (sideWideDir_unit s ς ζ R ω) h).symm
  · next h =>
      rw [GluePrice.turnedDirOne, ite_eq_right (fun ht => h ht.1)]
      rfl

/-- Side equipped with measured cutoffs `g = gWeight R (N ω)` and `gp = gpWeight w (blochVec u) (sideWideDir ...)`. -/
def sideWideWithCutoffs (s : Side W τ P ι κ) (R w ς ζ : ℝ) (u : Spinor)
    (N : ReadSpace W τ P ι → Region .d2 L) (hN : ∀ z, MeasurableSet {ω | z ∈ N ω}) :
    Side W τ P ι κ where
  nonempty := s.nonempty
  outside := s.outside
  disjoint := s.disjoint
  cell := s.cell
  wave := s.wave
  unit := s.unit
  g := fun ω => GluePrice.gWeight R (N ω)
  gp := fun ω => GluePrice.gpWeight w (blochVec u) (sideWideDir s ς ζ R ω)
  bound := fun _ _ => ⟨GluePrice.gWeight_mem_Icc .., GluePrice.gpWeight_mem_Icc ..⟩
  meas := by
    intro x
    refine ⟨measurable_region_eval hN (fun T => GluePrice.gWeight R T x), ?_⟩
    have hc : Continuous (fun y => GluePrice.ramp01 (w * GluePrice.vecNorm (y + blochVec u) - 1)) := by
      unfold GluePrice.ramp01 GluePrice.vecNorm GluePrice.vecNormSq
      simp only [Pi.add_apply]
      fun_prop
    exact hc.measurable.comp (measurable_sideWideDir s ς ζ R x)

end WideTurnHelpers

/-- One-sided spatial sea-plus-free-band extra cost using the wide-window Bloch direction. -/
def sideWideExtra (s : Side W τ P ι κ) (R w ς ζ μ b : ℝ) (u : Spinor)
    (N : ReadSpace W τ P ι → Region .d2 L) (F : Finset (Region .d2 L))
    (ω : ReadSpace W τ P ι) : ℝ :=
  s.mass ω * spatialTerm R w μ b u W (N ω) F (sideWideDir s ς ζ R ω)

/-- Complete one-sided cost for the wide-window joining state. -/
def sideWideCost (s : Side W τ P ι κ) (I J : Region .d2 L) (R w ς ζ μ b : ℝ) (kc : ℕ)
    (u : Spinor) (N : ReadSpace W τ P ι → Region .d2 L) (hN : ∀ z, MeasurableSet {ω | z ∈ N ω})
    (F : Finset (Region .d2 L)) (ω : ReadSpace W τ P ι) : ℝ :=
  sideWidePrice (sideWideWithCutoffs s R w ς ζ u N hN) I J R w ς ζ μ kc ω +
    sideWideExtra s R w ς ζ μ b u N F ω

lemma sideWideExtra_integrable (s : Side W τ P ι κ) (R w ς ζ μ b : ℝ)
    (u : Spinor) (N : ReadSpace W τ P ι → Region .d2 L)
    (hN : ∀ z, MeasurableSet {ω | z ∈ N ω}) (F : Finset (Region .d2 L))
    (hτ : 0 < τ) (hw : 0 < w) (hu : sq2 u = 1) :
    Integrable (sideWideExtra s R w ς ζ μ b u N F) (readMeasure W τ P ι) := by
  let fields (ω : ReadSpace W τ P ι) : SeaFields .d2 L × ℝ :=
    ((GluePrice.seaWeightOne R w (blochVec u) W (N ω) (sideWideDir s ς ζ R ω),
      GluePrice.turnedDirOne R w u W (sideWideDir s ς ζ R ω)),
      ((freeBand R w W (N ω) F).card : ℝ))
  have hm : Measurable fields := by
    refine Measurable.prodMk (Measurable.prodMk (measurable_pi_iff.mpr fun x => ?_)
      (measurable_pi_iff.mpr fun x => ?_)) (measurable_region_eval hN (fun T =>
        ((freeBand R w W T F).card : ℝ)))
    · simp_rw [← oneSideSeaWeight_eq s.nonempty]
      exact (sideWideWithCutoffs s R w ς ζ u N hN).mSea R w x
    · simp_rw [← sideWideTurned_dir s R hw ς ζ hu]
      exact (continuous_pi fun a => continuous_blochVec_apply a).measurable.comp
        (measurable_sideWideTurned s R w ς ζ u x)
  have hmem : ∀ ω, fields ω ∈ ((Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) ×ˢ
      Set.Icc (0 : ℝ) (Fintype.card (Sites .d2 L) : ℝ) : Set (SeaFields .d2 L × ℝ)) := fun ω => by
    refine ⟨⟨?_, ?_⟩, Nat.cast_nonneg _, Nat.cast_le.mpr (Finset.card_le_univ _)⟩
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro x
      obtain ⟨ha, hb⟩ := GluePrice.seaWeightOne_mem_Icc R w (blochVec u) W (N ω) (sideWideDir s ς ζ R ω) x
      change ‖GluePrice.seaWeightOne R w (blochVec u) W (N ω) (sideWideDir s ς ζ R ω) x‖ ≤ 1
      rwa [Real.norm_of_nonneg ha]
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro x
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
      exact (Finset.single_le_sum (f := fun a => (GluePrice.turnedDirOne R w u W (sideWideDir s ς ζ R ω) x a) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq
        (GluePrice.turnedDirOne_normSq R w hu W (sideWideDir_unit s ς ζ R ω) x)
  have hc : IsCompact ((Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) ×ˢ
      Set.Icc (0 : ℝ) (Fintype.card (Sites .d2 L) : ℝ) : Set (SeaFields .d2 L × ℝ)) :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod isCompact_Icc
  have hf := sideFieldPrice_continuous R w μ b W
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have hi := (s.normal hτ).1.bdd_mul (hf.measurable.comp hm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => hM _ (hmem ω))
  exact hi.congr (ae_of_all _ fun ω => mul_comm _ _)

/-- Wide-window collar data for two sides `s` and `r` with free-box families `F, F'`. -/
structure WideCollarData (R w ς ζ : ℝ) (kc : ℕ) (s : Side I τ P ι κ) (r : Side J τ P' ι' κ') where
  hR : 1 ≤ R
  hw : 1 ≤ w
  hς : 0 < ς
  small : ς < 1
  divides : 2 ^ kc ∣ L
  gap : Wide R (2 * w) I J
  u : Spinor
  hu : sq2 u = 1
  N : ReadSpace I τ P ι → Region .d2 L
  N' : ReadSpace J τ P' ι' → Region .d2 L
  hN : ∀ z, MeasurableSet {ω | z ∈ N ω}
  hN' : ∀ z, MeasurableSet {ω | z ∈ N' ω}

namespace WideCollarData

variable {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'} (C : WideCollarData R w ς ζ kc s r)

section CollarDefs
omit [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

abbrev left := sideWideWithCutoffs s R w ς ζ C.u C.N C.hN
abbrev right := sideWideWithCutoffs r R w ς ζ C.u C.N' C.hN'

def joined (ω : ReadPair I J τ P P' ι ι') (x : Sites .d2 L) : Spinor :=
  if depth R I x ≤ 4 * w + 2 then sideWideTurned s R w ς ζ C.u ω.1 x
  else sideWideTurned r R w ς ζ C.u ω.2 x

lemma joined_unit (ω : ReadPair I J τ P P' ι ι') (x : Sites .d2 L) : sq2 (C.joined ω x) = 1 := by
  unfold joined
  split
  · exact sideWideTurned_unit s R w ς ζ C.hu ω.1 x
  · exact sideWideTurned_unit r R w ς ζ C.hu ω.2 x

lemma mJoined (x : Sites .d2 L) : Measurable fun ω => C.joined ω x := by
  by_cases h : depth R I x ≤ 4 * w + 2
  · simp only [joined, ite_eq_left h]
    exact (measurable_sideWideTurned s R w ς ζ C.u x).comp measurable_fst
  · simp only [joined, ite_eq_right h]
    exact (measurable_sideWideTurned r R w ς ζ C.u x).comp measurable_snd

def regionFor (F F' : Finset (Region .d2 L)) (ω : ReadPair I J τ P P' ι ι') :=
  freeBand R w I (C.N ω.1) F ∪ freeBand R w J (C.N' ω.2) F'

lemma mRegionFor (F F' : Finset (Region .d2 L)) (z : Sites .d2 L) :
    MeasurableSet {ω | z ∈ C.regionFor F F' ω} := by
  simp only [regionFor, Finset.mem_union]
  exact (measurable_fst (freeBand_meas C.hN R w I F z)).union
    (measurable_snd (freeBand_meas C.hN' R w J F' z))

def profileFor (F F' : Finset (Region .d2 L)) :
    WideSeaProfile R w ς ζ kc C.left C.right Unit where
  hR := C.hR
  hw := C.hw
  hς := C.hς
  small := C.small
  divides := C.divides
  wide := fun z => by linarith [C.gap z, C.hw]
  spin := C.joined
  norm := fun ω x _ => C.joined_unit ω x
  first := by
    intro ω x _ hx
    rw [joined, ite_eq_left (by linarith [C.hw]), sideWideTurned, ite_eq_left hx.le]
    rfl
  second := by
    intro ω x _ hx
    rw [joined, ite_eq_right (by linarith [C.gap x, C.hw]), sideWideTurned, ite_eq_left hx.le]
    rfl
  mSpin := fun x i => (measurable_pi_apply i).comp (C.mJoined x)
  free := C.regionFor F F'
  subset := by
    intro ω x hx
    rcases Finset.mem_union.mp hx with hi | hj
    · exact (freeBand_away s.nonempty C.gap C.hw C.hR hi).1
    · exact mem_layer.mpr (mem_layer.mp (freeBand_away r.nonempty C.gap.symm C.hw C.hR hj).1).symm
  away := by
    intro ω z hz
    rcases Finset.mem_union.mp hz with hi | hj
    · exact .inl (freeBand_away s.nonempty C.gap C.hw C.hR hi).2
    · exact .inr (freeBand_away r.nonempty C.gap.symm C.hw C.hR hj).2
  mFree := C.mRegionFor F F'
  state := fun ω => freeSpin (C.regionFor F F' ω)
  unit := fun _ => freeSpin_unit _
  mState := freeSpin_meas (C.mRegionFor F F')

lemma direction_eq (F F' : Finset (Region .d2 L)) (ω : ReadPair I J τ P P' ι ι') (x : Sites .d2 L) :
    (C.profileFor F F').direction ω x =
      GluePrice.turnedDirTwo R w C.u I (sideWideDir s ς ζ R ω.1) J (sideWideDir r ς ζ R ω.2) x := by
  change blochVec (C.joined ω x) = _
  unfold joined GluePrice.turnedDirTwo
  rw [depth_eq s.nonempty]
  split
  · exact sideWideTurned_dir s R (by linarith [C.hw]) ς ζ C.hu ω.1 x
  · exact sideWideTurned_dir r R (by linarith [C.hw]) ς ζ C.hu ω.2 x

lemma mask_eq (F F' : Finset (Region .d2 L)) (ω : ReadPair I J τ P P' ι ι') (x : Sites .d2 L) :
    (C.profileFor F F').mask ω x = GluePrice.seaWeightTwo R w (blochVec C.u)
      I (C.N ω.1) (sideWideDir s ς ζ R ω.1) J (C.N' ω.2) (sideWideDir r ς ζ R ω.2) x :=
  seaWeightTwo_eq s.nonempty r.nonempty R w _ _ _ _ _ x

lemma patch_variation (F F' : Finset (Region .d2 L)) (hw : 24 ≤ w) (hwR : 64 ≤ w * R)
    (ω : ReadPair I J τ P P' ι ι')
    (hs : SlowOn R w I (C.N ω.1) (sideWideDir s ς ζ R ω.1))
    (hr : SlowOn R w J (C.N' ω.2) (sideWideDir r ς ζ R ω.2)) :
    (C.profileFor F F').smallVariation ω := by
  intro k x hx y hy
  have hR : 0 < R := by linarith [C.hR]
  have hw0 : 0 < w := by linarith
  have hgx : (C.profileFor F F').mask ω x ≠ 0 := left_ne_zero_of_mul (Finset.mem_filter.mp hx).2
  have hgy : (C.profileFor F F').mask ω y ≠ 0 := left_ne_zero_of_mul (Finset.mem_filter.mp hy).2
  rw [C.mask_eq] at hgx hgy
  rw [C.direction_eq, C.direction_eq]
  have hgap : ∀ z, 8 * w ≤ GluePrice.rescaledDist R I z + GluePrice.rescaledDist R J z := fun z => by
    have hz := C.gap z
    rw [depth_eq s.nonempty, depth_eq r.nonempty] at hz
    linarith
  cases k with
  | none =>
    have h1 := GluePrice.seaTheta_none_support ⌊w * R / 32⌋₊ hw0 (I := I) (I' := J) (x := x)
      (right_ne_zero_of_mul (Finset.mem_filter.mp hx).2)
    have h2 := GluePrice.seaTheta_none_support ⌊w * R / 32⌋₊ hw0 (I := I) (I' := J) (x := y)
      (right_ne_zero_of_mul (Finset.mem_filter.mp hy).2)
    have htx : GluePrice.turnedDirTwo R w C.u I (sideWideDir s ς ζ R ω.1) J (sideWideDir r ς ζ R ω.2) x =
        blochVec C.u := by
      unfold GluePrice.turnedDirTwo
      split
      · exact GluePrice.turnedDirOne_of_three_w_le hw0 C.hu (sideWideDir_unit s ς ζ R ω.1) (by linarith)
      · exact GluePrice.turnedDirOne_of_three_w_le hw0 C.hu (sideWideDir_unit r ς ζ R ω.2) (by linarith)
    have hty : GluePrice.turnedDirTwo R w C.u I (sideWideDir s ς ζ R ω.1) J (sideWideDir r ς ζ R ω.2) y =
        blochVec C.u := by
      unfold GluePrice.turnedDirTwo
      split
      · exact GluePrice.turnedDirOne_of_three_w_le hw0 C.hu (sideWideDir_unit s ς ζ R ω.1) (by linarith)
      · exact GluePrice.turnedDirOne_of_three_w_le hw0 C.hu (sideWideDir_unit r ς ζ R ω.2) (by linarith)
    rw [htx, hty]; simp
  | some a =>
    have hd := patch_diameter hR hwR (right_ne_zero_of_mul (Finset.mem_filter.mp hx).2)
      (right_ne_zero_of_mul (Finset.mem_filter.mp hy).2)
    have hv := two_variation hR hw C.hu (sideWideDir_unit s ς ζ R ω.1) hs
      (sideWideDir_unit r ς ζ R ω.2) hr hgap hgx hgy hd
    have hsq := pow_le_pow_left₀ (GluePrice.vecNorm_nonneg _) hv 2
    rw [GluePrice.sq_vecNorm, one_pow] at hsq
    exact hsq

end CollarDefs

set_option maxHeartbeats 1600000 in
/-- **2D Wide-Window Marginal Surface Comparison (`wide_marginal_comparison_2d`)**:
for any pair of separated regions `I, J` (`Separated R w I J`), any exterior box partitions
`B, B'`, and any two sector-mixed normalized states `Ψ, Φ`, produces a normalized sector-mixed
trial state `Ξ` with the separated one-sided wide-window costs and explicit `bulkError`. -/
theorem wide_marginal_comparison_2d {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l + 2 ≤ L)
    (B : ExteriorBoxes l I) (B' : ExteriorBoxes l J)
    (hτ : 0 < τ) (h₁ : SectorMixture s.wave) (h₂ : SectorMixture r.wave)
    {μ : ℝ} (hμ : 0 ≤ μ) (hRL : R ≤ L) (hw : 24 ≤ w) (hwR : 64 ≤ w * R) (hwL : w * R ≤ 32 * L)
    (sep : Separated R w I J)
    (hv : ∀ᵐ ω ∂Gluing.productMeasure I J τ P P' ι ι',
      SlowOn R w I (C.N ω.1) (sideWideDir s ς ζ R ω.1) ∧
      SlowOn R w J (C.N' ω.2) (sideWideDir r ς ζ R ω.2)) :
    let ν := readMeasure I τ P ι
    let ρ := readMeasure J τ P' ι'
    let F := sideWideCost s I J R w ς ζ μ (freeRate .d2 l) kc C.u C.N C.hN B.family
    let G := sideWideCost r I J R w ς ζ μ (freeRate .d2 l) kc C.u C.N' C.hN' B'.family
    Integrable F ν ∧ Integrable G ρ ∧
    ∃ Ξ : TJConf (Sites .d2 L) →
        EuclideanSpace ℂ (Fin (Fintype.card (Sites .d2 L) + 1) × TJConf (Sites .d2 L)),
      SectorMixture Ξ ∧ nsq Ξ = 1 ∧
      Resolves (ν.prod ρ) ((C.profileFor B.family B'.family).assemble μ).wave Ξ ∧
      complexReduced I Ξ = complexReduced I s.wave ∧ complexReduced J Ξ = complexReduced J r.wave ∧
      surfaceEnergy .d2 R μ Finset.univ Ξ ≤
        surfaceEnergy .d2 R μ I s.wave + surfaceEnergy .d2 R μ J r.wave +
        (∫ ω, F ω ∂ν) + (∫ ω, G ω ∂ρ) + bulkError R μ I J +
        (exchangeDensity 2 / (2 * Dim.d2.toReal) *
          ((boundary .d2 L I).card + ((boundary .d2 L J).card : ℝ))) / R ^ 2 := by
  intro ν ρ F G
  have := readMeasure_sigma I τ P ι
  have := readMeasure_sigma J τ P' ι'
  let A := C.profileFor B.family B'.family
  have hfree : ∀ ω, freeRate .d2 l * (A.free ω).card ≤
      freeRegionSinglets (A.free ω) (A.free ω) (A.state ω) := fun ω =>
    freeBands_lower hl hL s.nonempty r.nonempty C.gap B.boxes B'.boxes B.disjoint B'.disjoint
      (C.N ω.1) (C.N' ω.2)
  obtain ⟨hps, hpr, hpsea, Ξ, hsec, hn, hres, hi, hj, he⟩ :=
    (A.assemble μ).surface_comparison hτ (by omega) h₁ h₂ μ (freeRate .d2 l) hfree
  have hw0 : 0 < w := by linarith
  have hk := sideWideExtra_integrable s R w ς ζ μ (freeRate .d2 l) C.u C.N C.hN B.family hτ hw0 C.hu
  have hk' := sideWideExtra_integrable r R w ς ζ μ (freeRate .d2 l) C.u C.N' C.hN' B'.family hτ hw0 C.hu
  -- Integrability of `seaCost`:
  let seaCost (ω : ReadPair I J τ P P' ι ι') : ℝ := s.mass ω.1 * r.mass ω.2 * A.price μ ω
  have hseaCost_int : Integrable seaCost (ν.prod ρ) := by
    have hc : IsCompact (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1 : Set (SeaFields .d2 L)) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hf := fieldPrice_continuous R w μ I J
    obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
    have hm_fields : Measurable fun ω => (A.mask ω, A.direction ω) :=
      (measurable_pi_iff.mpr A.mask_meas).prodMk (measurable_pi_iff.mpr fun x =>
        measurable_pi_iff.mpr fun a => (continuous_blochVec_apply a).measurable.comp (C.mJoined x))
    have hmem : ∀ ω, (A.mask ω, A.direction ω) ∈
        (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1 : Set (SeaFields .d2 L)) := fun ω => by
      constructor
      · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro x
        change ‖A.mask ω x‖ ≤ 1
        rw [C.mask_eq]
        obtain ⟨h0, h1⟩ := GluePrice.seaWeightTwo_mem_Icc R w (blochVec C.u) I (C.N ω.1)
          (sideWideDir s ς ζ R ω.1) J (C.N' ω.2) (sideWideDir r ς ζ R ω.2) x
        rwa [Real.norm_of_nonneg h0]
      · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro x
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        change ‖blochVec (C.joined ω x) i‖ ≤ 1
        rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
        exact (Finset.single_le_sum (f := fun a => (blochVec (C.joined ω x) a) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq (spin_dir_unit (C.joined_unit ω x))
    have hi_sc := ((s.normal hτ).1.mul_prod (r.normal hτ).1).bdd_mul
      (hf.measurable.comp hm_fields).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => hM _ (hmem ω))
    exact hi_sc.congr (ae_of_all _ fun ω => mul_comm _ _)
  have hsea_le : (∫ ω, (A.assemble μ).seaPrice μ ω ∂ν.prod ρ) ≤ (∫ ω, seaCost ω ∂ν.prod ρ) :=
    integral_mono_ae hpsea hseaCost_int
      (hv.mono fun ω h => A.sea_price hμ hRL hwR hwL ω (C.patch_variation B.family B'.family hw hwR ω h.1 h.2))
  -- Split `seaCost` + free exchange into the two one-sided `sideWideExtra` integrals + `bulkError`:
  have hspatial_pt : ∀ ω, A.price μ ω +
      (exchangeDensity 2 * (layer I J).card - freeRate .d2 l * (A.free ω).card) / R ^ 2 ≤
      spatialTerm R w μ (freeRate .d2 l) C.u I (C.N ω.1) B.family (sideWideDir s ς ζ R ω.1) +
      spatialTerm R w μ (freeRate .d2 l) C.u J (C.N' ω.2) B'.family (sideWideDir r ς ζ R ω.2) +
      bulkError R μ I J := fun ω => by
    have hmask_le : ∑ x, (A.mask ω x) ^ 2 ≤ (layer I J).card := by
      have hsub : ∑ x ∈ layer I J, (A.mask ω x) ^ 2 = ∑ x, (A.mask ω x) ^ 2 :=
        Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by rw [A.mask_off ω hx]; norm_num
      rw [← hsub]
      refine le_trans (Finset.sum_le_sum fun x _ => ?_) (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
      rw [C.mask_eq]
      obtain ⟨h0, h1⟩ := GluePrice.seaWeightTwo_mem_Icc R w (blochVec C.u) I (C.N ω.1)
        (sideWideDir s ς ζ R ω.1) J (C.N' ω.2) (sideWideDir r ς ζ R ω.2) x
      exact pow_le_one₀ h0 h1
    have hmask_split : ((layer I J).card : ℝ) - ∑ x, (A.mask ω x) ^ 2 ≤
        missing I (GluePrice.seaWeightOne R w (blochVec C.u) I (C.N ω.1) (sideWideDir s ς ζ R ω.1)) +
        missing J (GluePrice.seaWeightOne R w (blochVec C.u) J (C.N' ω.2) (sideWideDir r ς ζ R ω.2)) := by
      have hsub : ∑ x ∈ layer I J, (A.mask ω x) ^ 2 = ∑ x, (A.mask ω x) ^ 2 :=
        Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by rw [A.mask_off ω hx]; norm_num
      rw [← hsub]
      have h1 : ((layer I J).card : ℝ) - ∑ x ∈ layer I J, (A.mask ω x) ^ 2 =
          ∑ x ∈ layer I J, (1 - (A.mask ω x) ^ 2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1]
      have hpt : ∀ x ∈ layer I J, 1 - (A.mask ω x) ^ 2 ≤
          (1 - (GluePrice.seaWeightOne R w (blochVec C.u) I (C.N ω.1) (sideWideDir s ς ζ R ω.1) x) ^ 2) +
          (1 - (GluePrice.seaWeightOne R w (blochVec C.u) J (C.N' ω.2) (sideWideDir r ς ζ R ω.2) x) ^ 2) := by
        intro x _
        rw [C.mask_eq, GluePrice.seaWeightTwo]
        obtain ⟨h0a, h1a⟩ := GluePrice.seaWeightOne_mem_Icc R w (blochVec C.u) I (C.N ω.1) (sideWideDir s ς ζ R ω.1) x
        obtain ⟨h0b, h1b⟩ := GluePrice.seaWeightOne_mem_Icc R w (blochVec C.u) J (C.N' ω.2) (sideWideDir r ς ζ R ω.2) x
        nlinarith [sq_nonneg (1 - GluePrice.seaWeightOne R w (blochVec C.u) I (C.N ω.1) (sideWideDir s ς ζ R ω.1) x ^ 2),
          mul_nonneg (sub_nonneg.mpr (pow_le_one₀ h0a h1a (n := 2)))
            (sub_nonneg.mpr (pow_le_one₀ h0b h1b (n := 2)))]
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [Finset.sum_add_distrib]
      exact add_le_add
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun x _ _ => by
          obtain ⟨h0, h1⟩ := GluePrice.seaWeightOne_mem_Icc R w (blochVec C.u) I (C.N ω.1) (sideWideDir s ς ζ R ω.1) x
          nlinarith)
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun x _ _ => by
          obtain ⟨h0, h1⟩ := GluePrice.seaWeightOne_mem_Icc R w (blochVec C.u) J (C.N' ω.2) (sideWideDir r ς ζ R ω.2) x
          nlinarith)
    have hgrad_split : (∑ a : Fin Dim.d2.toNat, ∑ x : Sites .d2 L,
        jointBond R w I J (A.mask ω) (A.direction ω) x (x + Pi.single a 1)) =
        (∑ a : Fin Dim.d2.toNat, ∑ x : Sites .d2 L,
          sideBond R w C.u I (C.N ω.1) (sideWideDir s ς ζ R ω.1) x (x + Pi.single a 1)) +
        (∑ a : Fin Dim.d2.toNat, ∑ x : Sites .d2 L,
          sideBond R w C.u J (C.N' ω.2) (sideWideDir r ς ζ R ω.2) x (x + Pi.single a 1)) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
      have heq := split_sea_bond sep C.hR hw0 C.hu (sideWideDir_unit s ς ζ R ω.1)
        (sideWideDir_unit r ς ζ R ω.2) (C.N ω.1) (C.N' ω.2)
        (GluePrice.torusMaxDist_add_single_le_one x a)
      have hm_eq : A.mask ω = GluePrice.seaWeightTwo R w (blochVec C.u) I (C.N ω.1)
          (sideWideDir s ς ζ R ω.1) J (C.N' ω.2) (sideWideDir r ς ζ R ω.2) :=
        funext (C.mask_eq B.family B'.family ω)
      have hd_eq : A.direction ω = GluePrice.turnedDirTwo R w C.u I
          (sideWideDir s ς ζ R ω.1) J (sideWideDir r ς ζ R ω.2) :=
        funext (C.direction_eq B.family B'.family ω)
      rw [hm_eq, hd_eq]
      exact heq
    have hrcard : ((A.free ω).card : ℝ) =
        (freeBand R w I (C.N ω.1) B.family).card + ((freeBand R w J (C.N' ω.2) B'.family).card : ℝ) := by
      change ((freeBand R w I (C.N ω.1) B.family ∪ freeBand R w J (C.N' ω.2) B'.family).card : ℝ) = _
      rw [Finset.card_union_of_disjoint (freeBand_disjoint s.nonempty r.nonempty C.gap), Nat.cast_add]
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmask_le (GluePrice.seaBulkDefect_nonneg .d2 L R μ)) (sq_nonneg R)
    have hprice_eq : A.price μ ω =
        ((-exchangeDensity 2 + GluePrice.seaBulkDefect .d2 L R μ) * ∑ x, (A.mask ω x) ^ 2) / R ^ 2 +
        seaCap .d2 μ * (∑ a : Fin Dim.d2.toNat, ∑ x : Sites .d2 L,
          jointBond R w I J (A.mask ω) (A.direction ω) x (x + Pi.single a 1)) / R ^ 2 := rfl
    rw [hprice_eq, hgrad_split, hrcard]
    unfold spatialTerm bulkError
    simp only [Dim.toNat]
    have h1 : (-exchangeDensity 2 + GluePrice.seaBulkDefect .d2 L R μ) * ∑ x, (A.mask ω x) ^ 2 =
        -exchangeDensity 2 * ∑ x, (A.mask ω x) ^ 2 +
        GluePrice.seaBulkDefect .d2 L R μ * ∑ x, (A.mask ω x) ^ 2 := add_mul _ _ _
    rw [h1, add_div]
    have h2 : (exchangeDensity 2 / R ^ 2) * (((layer I J).card : ℝ) - ∑ x, (A.mask ω x) ^ 2) ≤
        (exchangeDensity 2 / R ^ 2) *
          (missing I (GluePrice.seaWeightOne R w (blochVec C.u) I (C.N ω.1) (sideWideDir s ς ζ R ω.1)) +
           missing J (GluePrice.seaWeightOne R w (blochVec C.u) J (C.N' ω.2) (sideWideDir r ς ζ R ω.2))) :=
      mul_le_mul_of_nonneg_left hmask_split (div_nonneg (Sec1.exchangeDensity_pos .d2).le (sq_nonneg R))
    linear_combination hh + h2
  have havg_spatial :
      (∫ ω, seaCost ω ∂ν.prod ρ) +
        (exchangeDensity 2 * (layer I J).card -
          freeRate .d2 l * (∫ ω, (A.assemble μ).freeCount ω ∂ν.prod ρ)) / R ^ 2 ≤
      (∫ ω, sideWideExtra s R w ς ζ μ (freeRate .d2 l) C.u C.N B.family ω ∂ν) +
      (∫ ω, sideWideExtra r R w ς ζ μ (freeRate .d2 l) C.u C.N' B'.family ω ∂ρ) +
      bulkError R μ I J := by
    obtain ⟨hi_m, hei_m⟩ := s.normal hτ
    obtain ⟨hj_m, hej_m⟩ := r.normal hτ
    refine average_split hi_m hj_m hei_m hej_m hk hk' hseaCost_int
      ((A.assemble μ).integrable_freeCount hτ) _ _ _ _ fun ω => ?_
    have hpt := mul_le_mul_of_nonneg_left (hspatial_pt ω)
      (mul_nonneg (nsqSide_nonneg (s.f ω.1)) (nsqSide_nonneg (r.f ω.2)))
    change s.mass ω.1 * r.mass ω.2 * A.price μ ω +
      (exchangeDensity 2 * (layer I J).card * (s.mass ω.1 * r.mass ω.2) -
        freeRate .d2 l * (s.mass ω.1 * r.mass ω.2 * (A.free ω).card)) / R ^ 2 ≤
      r.mass ω.2 * (s.mass ω.1 * spatialTerm R w μ (freeRate .d2 l) C.u I (C.N ω.1) B.family (sideWideDir s ς ζ R ω.1)) +
      s.mass ω.1 * (r.mass ω.2 * spatialTerm R w μ (freeRate .d2 l) C.u J (C.N' ω.2) B'.family (sideWideDir r ς ζ R ω.2)) +
      bulkError R μ I J * (s.mass ω.1 * r.mass ω.2)
    linear_combination hpt
  refine ⟨hps.add hk, hpr.add hk', Ξ, hsec, hn, hres, hi, hj, ?_⟩
  unfold F G sideWideCost
  rw [integral_add hps hk, integral_add hpr hk']
  rw [add_div] at he
  have hwl : C.left.wave = s.wave := rfl
  have hwr : C.right.wave = r.wave := rfl
  rw [hwl, hwr] at he
  dsimp only [ν, ρ] at he hsea_le havg_spatial ⊢
  linarith only [he, hsea_le, havg_spatial]

end WideCollarData

/-! ### Part 3: Active-box localization of `sideWideCost` into `sideWideStrip` + deep active cells -/

section WideActiveLocalization

/-- Wide-window measured mass on `Y ⊆ Wᶜ`. -/
def sideWideMeasuredMass (s : Side W τ P ι κ) (ς ζ R : ℝ) (kc : ℕ)
    (ω : ReadSpace W τ P ι) (Y : Region .d2 L) (φ : Sites .d2 L → ℝ) : ℝ :=
  ∑ x ∈ Y, ∑ a, ∑ i, ∑ T,
    sq2 (wideWeightedG Wᶜ ς kc (wideRadius2D ς ζ R W) (labelSpinor Wᶜ s.cell ω.2) φ (s.f ω i a) T x)

/-- Wide-window measured gradient energy on `Y ⊆ Wᶜ`. -/
def sideWideMeasuredGrad (s : Side W τ P ι κ) (ς ζ R : ℝ) (kc : ℕ)
    (ω : ReadSpace W τ P ι) (Y : Region .d2 L) (φ : Sites .d2 L → ℝ) : ℝ :=
  R ^ 2 * ∑ a : Fin Dim.d2.toNat, ∑ x ∈ Y,
    wideExteriorPair W ς kc (wideRadius2D ς ζ R W) (labelSpinor Wᶜ s.cell ω.2) φ
      (s.f ω) x (x + Pi.single a 1)

def sideWideMeasuredPrice (s : Side W τ P ι κ) (ς ζ R μ : ℝ) (kc : ℕ)
    (ω : ReadSpace W τ P ι) (Y : Region .d2 L) (φ : Sites .d2 L → ℝ) : ℝ :=
  sideWideMeasuredGrad s ς ζ R kc ω Y φ - μ * sideWideMeasuredMass s ς ζ R kc ω Y φ

/-- Near-surface strip energy for wide-window joining: near-surface bonds `≤ 4 ζ R` plus
attenuated boundary hopping `scaledBoundarySum`. -/
def sideWideStrip (s : Side W τ P ι κ) (R ζ ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) : ℝ :=
  (∑ e ∈ Crude.nearSurfaceBonds .d2 L W Finset.univ (4 * ζ * R),
    wideExteriorPair W ς kc (wideRadius2D ς ζ R W) (labelSpinor Wᶜ s.cell ω.2)
      (fun _ => 1) (s.f ω) e.1 e.2) +
  scaledBoundarySum (s.f ω) (sideWideSpin s ς ζ R ω) (sideWideMult s ς ζ R ω)

/-- Active-box local cost for wide-window joining. -/
def sideWideLocalCost (s : Side W τ P ι κ) (R w ς ζ μ b : ℝ) (kc : ℕ) (u : Spinor)
    (K : Cells .d2 L R w) (F : Finset (Region .d2 L)) (η : ℝ)
    (ω : ReadSpace W τ P ι) (z : Sites .d2 L) : ℝ :=
  sideWideMeasuredPrice s ς ζ R μ kc ω (K.box z ∩ deepSites R w ζ W) (s.retention K η ω) +
    s.mass ω * boxSpatial K μ b u W (s.nonfull K η ω) F (sideWideDir s ς ζ R ω) z

/-- **Wide-window active-box cost split (`sideWideCost_le`)**:
exact wide-window analogue of `JointCharges.Side.cost_le`, splitting `sideWideCost` into
`R² * sideWideStrip + ∑ z ∈ activeBoxes K W, sideWideLocalCost`. -/
theorem sideWideCost_le (s : Side W τ P ι κ) {μ : ℝ} {u : Spinor}
    (hμ : 0 ≤ μ) (hR : 1 ≤ R) (hw : 2 ≤ w)
    (hζ : 4 * ζ + 1 / R ≤ 1) (_hς : 0 < ς) (hu : sq2 u = 1) (kc : ℕ)
    (hD : deepSites R w ζ W ⊆ layer I J) (he : layer I J ⊆ Wᶜ)
    (K : Cells .d2 L R w) (F : Finset (Region .d2 L)) (η b : ℝ) (ω : ReadSpace W τ P ι) :
    sideWideCost s I J R w ς ζ μ b kc u (s.nonfull K η) (s.mNonfull K η) F ω ≤
      R ^ 2 * sideWideStrip s R ζ ς kc ω +
        ∑ z ∈ activeBoxes K W, sideWideLocalCost s R w ς ζ μ b kc u K F η ω z := by
  let t := sideWideWithCutoffs s R w ς ζ u (s.nonfull K η) (s.mNonfull K η)
  have hf : t.keep R w ω = s.retention K η ω :=
    funext fun x => retained_eq s.nonempty R w _ x
  have hr : 0 < R := by linarith
  have hw1 : 1 ≤ w := by linarith
  -- Step 1: Split exterior bonds into near-surface strip (`≤ 4 ζ R`) + `deepSites`:
  let bnd : Sites .d2 L → Sites .d2 L → ℝ :=
    wideExteriorPair W ς kc (wideRadius2D ς ζ R W) (labelSpinor Wᶜ s.cell ω.2) (t.keep R w ω) (t.f ω)
  have hbnd_nn : ∀ x y, 0 ≤ bnd x y := fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
  have hbnd_symm : ∀ x y, bnd x y = bnd y x := fun x y =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun j _ => by
        rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev]
  have hdeep_or_zero : ∀ e ∈ bonds .d2 L Wᶜ,
      e.1 ∉ Crude.crudeLayer .d2 W Finset.univ (4 * ζ * R) →
      e.2 ∉ Crude.crudeLayer .d2 W Finset.univ (4 * ζ * R) →
      (e.1 ∈ deepSites R w ζ W ∧ e.2 ∈ deepSites R w ζ W) ∨ bnd e.1 e.2 = 0 := by
    intro e he_b hx hy
    obtain ⟨hm, ha⟩ := Finset.mem_filter.mp he_b
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hm
    have hh (x : Sites .d2 L) (hxc : x ∈ Wᶜ)
        (hnl : x ∉ Crude.crudeLayer .d2 W Finset.univ (4 * ζ * R)) : 4 * ζ ≤ depth R W x :=
      le_of_not_gt fun h0 => hnl (Crude.mem_crudeLayer_iff.mpr ⟨Finset.mem_univ _,
        Crude.one_le_torusDist_iff.mpr ⟨s.nonempty, hxc⟩, ((div_lt_iff₀ hr).mp h0).le⟩)
    by_cases h5 : depth R W e.1 ≤ 5 * w ∧ depth R W e.2 ≤ 5 * w
    · exact .inl ⟨Finset.mem_filter.mpr ⟨hi, hh _ hi hx, h5.1⟩,
        Finset.mem_filter.mpr ⟨hj, hh _ hj hy, h5.2⟩⟩
    have ht1 : 1 / R ≤ 1 := (div_le_one hr).mpr hR
    have h1 := depth_step (W := W) hr ha
    have h2 := depth_step (W := W) hr ha.symm
    have hz : 2 * w ≤ depth R W e.1 ∧ 2 * w ≤ depth R W e.2 := by
      rcases not_and_or.mp h5 with h | h <;> constructor <;> linarith
    have hx0 : t.keep R w ω e.1 = 0 := retained_zero (by linarith) _ hz.1
    have hy0 : t.keep R w ω e.2 = 0 := retained_zero (by linarith) _ hz.2
    right
    simp [bnd, wideExteriorPair, wideWeightedG, hx0, hy0, sq2]
  have hsplit := split_outer W (deepSites R w ζ W) (Crude.crudeLayer .d2 W Finset.univ (4 * ζ * R))
    bnd hbnd_nn hbnd_symm hdeep_or_zero
  -- Step 2: Near-surface bonds have `t.keep = 1`:
  have hstrip_eq : (∑ e ∈ Crude.nearSurfaceBonds .d2 L W Finset.univ (4 * ζ * R), bnd e.1 e.2) =
      ∑ e ∈ Crude.nearSurfaceBonds .d2 L W Finset.univ (4 * ζ * R),
        wideExteriorPair W ς kc (wideRadius2D ς ζ R W) (labelSpinor Wᶜ s.cell ω.2)
          (fun _ => 1) (s.f ω) e.1 e.2 := by
    refine Finset.sum_congr rfl fun e he_n => ?_
    obtain ⟨hm, ha⟩ := Finset.mem_filter.mp he_n
    have hx : depth R W e.1 ≤ 4 * ζ := (div_le_iff₀ hr).mpr (Crude.mem_crudeLayer_iff.mp ha).2.2
    have hy := depth_step (W := W) hr (Finset.mem_filter.mp hm).2.symm
    have h1 : t.keep R w ω e.1 = 1 := keepWeight_eq_one_of_le_one hw1
      (t.bound ω e.1).1.2 (by linarith [show 0 < 1 / R by positivity])
    have h2 : t.keep R w ω e.2 = 1 := keepWeight_eq_one_of_le_one hw1
      (t.bound ω e.2).1.2 (by linarith)
    simp only [bnd, wideExteriorPair, wideWeightedG, h1, h2]; rfl
  -- Step 3: Mass on `deepSites` is `≤ sideWideCount`:
  have hmass : sideWideMeasuredMass t ς ζ R kc ω (deepSites R w ζ W) (t.keep R w ω) ≤
      sideWideCount t I J R w ς ζ kc ω := by
    unfold sideWideMeasuredMass sideWideCount sideWideChannelCount
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hD fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _) ?_
    rw [← Finset.sum_coe_sort (layer I J)]
    refine le_of_eq (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun Y _ => ?_)
    exact congrArg sq2 (modTexVec_wide_eq_wideWeightedG he ς kc (wideRadius2D ς ζ R W)
      (labelSpinor Wᶜ t.cell ω.2) (t.keep R w ω) (fun _ _ _ => rfl) (t.f ω i a) Y x).symm
  -- Step 4: Combine into `sideWidePrice ≤ R² * sideWideStrip + sideWideMeasuredPrice (deepSites)`:
  have hprice_le : sideWidePrice t I J R w ς ζ μ kc ω ≤
      R ^ 2 * sideWideStrip s R ζ ς kc ω +
        sideWideMeasuredPrice s ς ζ R μ kc ω (deepSites R w ζ W) (s.retention K η ω) := by
    have h1 := mul_le_mul_of_nonneg_left hmass hμ
    have h2 : wideExteriorEnergy W ς kc (wideRadius2D ς ζ R W) (labelSpinor Wᶜ t.cell ω.2)
        (t.keep R w ω) (t.f ω) =
        (∑ e ∈ bonds .d2 L Wᶜ, bnd e.1 e.2) / 2 := rfl
    have h3 : R ^ 2 * ((∑ e ∈ bonds .d2 L Wᶜ, bnd e.1 e.2) / 2 +
          scaledBoundarySum (t.f ω) (sideWideSpin t ς ζ R ω) (sideWideMult t ς ζ R ω)) ≤
        R ^ 2 * ((∑ e ∈ Crude.nearSurfaceBonds .d2 L W Finset.univ (4 * ζ * R), bnd e.1 e.2) +
          (∑ a : Fin Dim.d2.toNat, ∑ x ∈ deepSites R w ζ W, bnd x (x + Pi.single a 1)) +
          scaledBoundarySum (t.f ω) (sideWideSpin t ς ζ R ω) (sideWideMult t ς ζ R ω)) :=
      mul_le_mul_of_nonneg_left (add_le_add hsplit le_rfl) (sq_nonneg R)
    rw [hstrip_eq] at h3
    have hgrad_eq : R ^ 2 * (∑ a : Fin Dim.d2.toNat, ∑ x ∈ deepSites R w ζ W, bnd x (x + Pi.single a 1)) =
        sideWideMeasuredGrad s ς ζ R kc ω (deepSites R w ζ W) (s.retention K η ω) := by
      unfold sideWideMeasuredGrad
      rw [← hf]; rfl
    have hmass_eq : sideWideMeasuredMass t ς ζ R kc ω (deepSites R w ζ W) (t.keep R w ω) =
        sideWideMeasuredMass s ς ζ R kc ω (deepSites R w ζ W) (s.retention K η ω) := by
      rw [← hf]; rfl
    have hstrip_rhs : R ^ 2 * sideWideStrip s R ζ ς kc ω =
        R ^ 2 * ((∑ e ∈ Crude.nearSurfaceBonds .d2 L W Finset.univ (4 * ζ * R),
          wideExteriorPair W ς kc (wideRadius2D ς ζ R W) (labelSpinor Wᶜ s.cell ω.2)
            (fun _ => 1) (s.f ω) e.1 e.2) +
          scaledBoundarySum (t.f ω) (sideWideSpin t ς ζ R ω) (sideWideMult t ς ζ R ω)) := rfl
    have hprice_lhs : sideWidePrice t I J R w ς ζ μ kc ω =
        R ^ 2 * ((∑ e ∈ bonds .d2 L Wᶜ, bnd e.1 e.2) / 2 +
          scaledBoundarySum (t.f ω) (sideWideSpin t ς ζ R ω) (sideWideMult t ς ζ R ω)) -
        μ * sideWideCount t I J R w ς ζ kc ω := by
      unfold sideWidePrice sideWideCharge; rw [h2]
    unfold sideWideMeasuredPrice
    rw [hprice_lhs, hstrip_rhs, ← hgrad_eq, ← hmass_eq]
    linear_combination h3 + h1
  -- Step 5: Localize `deepSites` and `spatialTerm` to `activeBoxes K W`:
  have hdeep_active : sideWideMeasuredPrice s ς ζ R μ kc ω (deepSites R w ζ W) (s.retention K η ω) =
      ∑ z ∈ activeBoxes K W,
        sideWideMeasuredPrice s ς ζ R μ kc ω (K.box z ∩ deepSites R w ζ W) (s.retention K η ω) := by
    have hsub := deep_subset s.nonempty R w ζ
    have ha (a : Fin Dim.d2.toNat) :
        (∑ x ∈ deepSites R w ζ W,
          wideExteriorPair W ς kc (wideRadius2D ς ζ R W) (labelSpinor Wᶜ s.cell ω.2)
            (s.retention K η ω) (s.f ω) x (x + Pi.single a 1)) =
        ∑ z ∈ activeBoxes K W, ∑ x ∈ K.box z ∩ deepSites R w ζ W,
          wideExteriorPair W ς kc (wideRadius2D ς ζ R W) (labelSpinor Wᶜ s.cell ω.2)
            (s.retention K η ω) (s.f ω) x (x + Pi.single a 1) :=
      active_sum W K _ hsub _
    unfold sideWideMeasuredPrice sideWideMeasuredGrad sideWideMeasuredMass
    rw [active_sum W K _ hsub]
    simp only [ha]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin Dim.d2.toNat)))]
    simp only [Finset.mul_sum, Finset.sum_sub_distrib]
  unfold sideWideCost sideWideExtra sideWideLocalCost
  rw [spatial_active hR hw hu s.nonempty _ _ (sideWideDir_unit s ς ζ R ω) K,
    Finset.mul_sum, Finset.sum_add_distrib, ← add_assoc]
  rw [hdeep_active] at hprice_le
  exact add_le_add hprice_le le_rfl

end WideActiveLocalization

end SquareTJ.WideCells2D
