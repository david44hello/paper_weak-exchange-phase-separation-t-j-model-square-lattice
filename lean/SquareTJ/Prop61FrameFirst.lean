-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Prop61FrameRef
public import SquareTJ.Joining2D
import Mathlib

/-!
# Mean charge of one cube on the first surface (`SquareTJ.Prop61FrameFirst`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.CellSurface
open WeakExchange.GlueAverage WeakExchange.Absorb
open SquareTJ SquareTJ.Statements2D SquareTJ.WideStrip2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

local instance instDecidableEqSitesFrameFirst {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L] {R w : ℝ} {p l q : ℕ} [NeZero p]

/-- Cap of the empty price per unit length. -/
def shellCap2D (A : ℝ) : ℝ := GluePrice.activeCellsConst .d2 * A

omit [NeZero p] in
lemma drawBad_nonneg (K : Cells .d2 L R w) (θ : ℝ) (P : PartDraw .d2 L p l) (I : Region .d2 L)
    (f : Wave .d2 L) (Q : Sites .d2 L) : 0 ≤ drawBad p l q K θ P I f Q := by
  unfold drawBad
  split_ifs
  · exact HotCubes.cubeB_nonneg _ (fun _ => nsqSide_nonneg _) _ _ _ _ _ _
  · exact le_rfl

omit [NeZero p] in
/-- The empty price of a draw never exceeds a multiple of the side of the cube. -/
lemma drawEmpty_le (hR : 2 ≤ R) (hw : 1 ≤ w) (hq : 1 ≤ q) (hL : 2 * q < L)
    (h6 : 6 * w * R ≤ (q : ℝ)) (K : Cells .d2 L R w) (θ : ℝ) (P : PartDraw .d2 L p l)
    {I : Region .d2 L} {A : ℝ} (hA : 0 ≤ A)
    (hpl : ∀ z : Sites .d2 L, ∀ j, ((planes .d2 I (cube q z) j).card : ℝ) ≤ A)
    (f : Wave .d2 L) (Q : Sites .d2 L) :
    drawEmpty p l q K θ P I f Q ≤ shellCap2D A * ((q : ℝ) / R) := by
  have hr : 0 < R := by linarith
  have hw0 : 0 < w := by linarith
  have hact := GluePrice.activeCellsConst_pos .d2
  have hH : 0 ≤ shellCap2D A * ((q : ℝ) / R) := by unfold shellCap2D; positivity
  have hc := GluePrice.card_activeCells_cube_le hq (by omega) hL hR hw h6 K hpl Q
  unfold drawEmpty
  split_ifs with h
  · have hs : ∀ r : Pair .d2 L, HotCubes.emptySample K θ q I r Q ≤ shellCap2D A * ((q : ℝ) / R) := by
      classical
      intro r
      unfold HotCubes.emptySample
      refine (mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card
        ((Finset.filter_subset _ _).trans
          (ReadingMatch.cubeEmptyShellCells_subset_cubeActiveCells hw K q I Q)))).trans hc)
        (by positivity)).trans_eq ?_
      simp only [Dim.toNat, shellCap2D]
      norm_num
      field_simp
    obtain ⟨hin, hunit⟩ := (drawSide P I f h).normal one_pos
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω =>
      mul_nonneg (nsqSide_nonneg _) (HotCubes.emptySample_nonneg hw0.le K θ q I _ Q))
      (hin.mul_const (shellCap2D A * ((q : ℝ) / R)))
      (Filter.Eventually.of_forall fun ω => mul_le_mul_of_nonneg_left (hs _)
        (nsqSide_nonneg _))).trans_eq ?_
    rw [integral_mul_const, hunit, one_mul]
  · exact hH

/-- Mean capped charge of one cube on the first surface, for general means. -/
theorem first_cube {O : Region .d2 L} (hq : 2 ≤ q) {ς ζ θ a c b A D F E G m β v X : ℝ} {kc : ℕ}
    (K : Cells .d2 L R w) (hR : 0 < R) (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hE : 0 ≤ E) (hm : 0 < m) (hv : 0 ≤ v) (hβ : 0 ≤ β) (hX : 0 ≤ X) {f : Wave .d2 L}
    {Q : Sites .d2 L}
    (hcap : ∀ t P, 0 < (shifts hq).weight t →
      drawEmpty p l q K θ P (snappedBoundary p l O (shiftSite t) P) f Q ≤ m * ((q : ℝ) / R))
    (hstrip : (section8JointLaw2D hq p l).mean (fun s => R ^ 2 * crudeQ2D ς ζ R kc s.2
      (snappedBoundary p l O (shiftSite s.1) s.2) (cube q Q) f) ≤
        A * ((q : ℝ) / R) + D / ((q : ℝ) / R) * X)
    (hbad : (∑ P : PartDraw .d2 L p l, (shifts hq).mean fun t =>
      drawBad p l q K θ P (snappedBoundary p l O (shiftSite t) P) f Q) /
        (Fintype.card (PartDraw .d2 L p l) : ℝ) ≤ F / ((q : ℝ) / R) * β)
    (hemp : (∑ P : PartDraw .d2 L p l, (shifts hq).mean fun t =>
      drawEmpty p l q K θ P (snappedBoundary p l O (shiftSite t) P) f Q) /
        (Fintype.card (PartDraw .d2 L p l) : ℝ) ≤
      E / ((q : ℝ) / R) * v + G / ((q : ℝ) / R) * β) :
    (section8JointLaw2D hq p l).mean (fun s => hotCharge ((q : ℝ) / R) w a c b
      (R ^ 2 * crudeQ2D ς ζ R kc s.2 (snappedBoundary p l O (shiftSite s.1) s.2) (cube q Q) f)
      (drawBad p l q K θ s.2 (snappedBoundary p l O (shiftSite s.1) s.2) f Q)
      (drawEmpty p l q K θ s.2 (snappedBoundary p l O (shiftSite s.1) s.2) f Q)) ≤
      areaCoeff a c w A * ((q : ℝ) / R) + c * E / ((q : ℝ) / R) * v +
        excessCoeff a c b D F G m / ((q : ℝ) / R) * min (β + X) (((q : ℝ) / R) ^ 2) := by
  have hq0 : (0 : ℝ) < (q : ℝ) / R := div_pos (Nat.cast_pos.mpr (by omega)) hR
  refine mean_hotCharge (section8JointLaw2D hq p l) hq0 ha hc hb hA hE hm hv hβ hX
    (fun s => mul_nonneg (sq_nonneg R) (crudeQ2D_nonneg ..)) (fun s => drawBad_nonneg K θ _ _ f Q)
    (fun s hs => hcap s.1 s.2 ?_) hstrip ?_ ?_
  · have hs' : 0 < (shifts hq).weight s.1 / (Fintype.card (PartDraw .d2 L p l) : ℝ) := hs
    exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos)).mp hs'
  · rw [mean_joint_eq]; exact hbad
  · rw [mean_joint_eq]; exact hemp

end SquareTJ.Prop61Frame
