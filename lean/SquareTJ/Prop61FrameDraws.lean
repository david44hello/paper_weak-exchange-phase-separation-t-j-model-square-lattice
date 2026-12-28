-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Prop61FrameLabels
public import SquareTJ.Prop61FrameMean
public import WeakExchange.SecondCrudeBVHit
import Mathlib

/-!
# Mean bad and empty charges on the two snapped surfaces (`SquareTJ.Prop61FrameDraws`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.CellSurface
open WeakExchange.GlueAverage
open SquareTJ SquareTJ.Statements2D SquareTJ.WideStrip2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

local instance instDecidableEqSitesFrameDraws {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L] {R w : ℝ} {p l q : ℕ} [NeZero p]

/-- The quartic law of the shift. -/
abbrev shifts (hq : 2 ≤ q) : Law (ShiftDraw .d2 q) :=
  shiftProdLaw (quarticShiftWeights_valid 2 hq)

lemma mean_sum_div {T B : Type} [Fintype T] [Fintype B] (π : Law T) (g : T → B → ℝ) (c : ℝ) :
    π.mean (fun t => (∑ b, g t b) / c) = (∑ b, π.mean (fun t => g t b)) / c := by
  simp only [Law.mean, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  exact Finset.sum_comm

omit [NeZero p] in
lemma mean_draws_first (hq : 2 ≤ q) (g : ShiftDraw .d2 q → PartDraw .d2 L p l → ℝ) :
    (draws .d2 L hq p l).mean (fun z => g z.1.1 z.1.2) =
      (∑ P : PartDraw .d2 L p l, (shifts hq).mean fun t => g t P) /
        (Fintype.card (PartDraw .d2 L p l) : ℝ) := by
  have hc : (Fintype.card (PartDraw .d2 L p l) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [draws, Law.mean_withUniform]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Law.mean_withUniform, ← mean_sum_div]
  refine congrArg (Law.mean _) (funext fun t => ?_)
  refine congrArg (· / _) (Finset.sum_congr rfl fun P _ => ?_)
  exact mul_div_cancel_left₀ _ hc

omit [NeZero p] in
lemma mean_draws_second (hq : 2 ≤ q) (g : ShiftDraw .d2 q → PartDraw .d2 L p l → ℝ) :
    (draws .d2 L hq p l).mean (fun z => g z.1.1 z.2) =
      (∑ P : PartDraw .d2 L p l, (shifts hq).mean fun t => g t P) /
        (Fintype.card (PartDraw .d2 L p l) : ℝ) := by
  have hc : (Fintype.card (PartDraw .d2 L p l) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [draws, Law.mean_withUniform, Law.mean_withUniform, ← mean_sum_div]
  refine congrArg (Law.mean _) (funext fun t => ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hc

omit [NeZero p] in
lemma mean_joint_eq (hq : 2 ≤ q) (g : ShiftDraw .d2 q × PartDraw .d2 L p l → ℝ) :
    (section8JointLaw2D hq p l).mean g =
      (∑ P : PartDraw .d2 L p l, (shifts hq).mean fun t => g (t, P)) /
        (Fintype.card (PartDraw .d2 L p l) : ℝ) := by
  exact (Law.mean_prodUniform (shiftProdLaw (quarticShiftWeights_valid 2 hq))
    (PartDraw .d2 L p l) g).trans (mean_sum_div (shifts hq) (fun t P => g (t, P)) _)

omit [NeZero p] in
lemma drawBad_of_not {K : Cells .d2 L R w} {θ : ℝ} {P : PartDraw .d2 L p l} {I : Region .d2 L}
    {f : Wave .d2 L} {Q : Sites .d2 L} (h : ¬ DrawOK p l P I f) : drawBad p l q K θ P I f Q = 0 := by
  unfold drawBad; exact dite_eq_right h

omit [NeZero p] in
lemma drawEmpty_of_not {K : Cells .d2 L R w} {θ : ℝ} {P : PartDraw .d2 L p l} {I : Region .d2 L}
    {f : Wave .d2 L} {Q : Sites .d2 L} (h : ¬ DrawOK p l P I f) :
    drawEmpty p l q K θ P I f Q = 0 := by
  unfold drawEmpty; exact dite_eq_right h

set_option maxHeartbeats 800000 in
/-- **Mean bad and empty charges on a snapped surface** from the comparison of the cell types and a
bound `Ph` for the probability that a cell is active at a fixed partition. -/
theorem mean_draw_labels (hT : LabelTypes2D) {θ η τ Ph : ℝ} (hw : 1 ≤ w) (hθ : 0 < θ)
    (hθ' : 2 * θ < rhoStarConst .d2) (hη : 0 < η) (hη' : 2 * η ≤ cellsEta0 .d2 w θ) (hτ : 0 < τ)
    (hR : 2 ≤ R) (hL : 80 * w * R ≤ (L : ℝ)) (h40 : 40 * w * R ≤ (q : ℝ)) (D : Grid .d2 L q)
    (hq : 2 ≤ q) (hp : CellParams L p l) (h2l : 2 * l ≤ L) (K : Cells .d2 L R w) (hkq : K.k ≤ q)
    {J : ShiftDraw .d2 q → PartDraw .d2 L p l → Region .d2 L}
    (hcells : ∀ t P (j : CellIndex .d2 p), partCell P j ⊆ J t P ∨ partCell P j ⊆ (J t P)ᶜ)
    (hthick : ∀ t P, 0 < (shifts hq).weight t → (J t P).Nonempty → ThickBoxes .d2 q (J t P)ᶜ)
    {Q : Sites .d2 L} (hQ : Q ∈ corners .d2 L q)
    (hhit : ∀ P z, (shifts hq).mean (fun t =>
      if (J t P).Nonempty ∧ z ∈ HotCubes.cubeActiveCells K q (J t P) Q then (1 : ℝ) else 0) ≤ Ph)
    {f : Wave .d2 L} (hf : nsq f = 1) :
    (∑ P : PartDraw .d2 L p l, (shifts hq).mean fun t => drawBad p l q K θ P (J t P) f Q) /
        (Fintype.card (PartDraw .d2 L p l) : ℝ) ≤
      cellsTypesConst .d2 w (2 * η) * Ph * betaNoRead2D p l q K τ η Finset.univ f Q ∧
    (∑ P : PartDraw .d2 L p l, (shifts hq).mean fun t => drawEmpty p l q K θ P (J t P) f Q) /
        (Fintype.card (PartDraw .d2 L p l) : ℝ) ≤
      128 / w * Ph * vEmptyNoRead2D p l q K τ η Finset.univ f Q +
        w * cellsTypesConst .d2 w (2 * η) * Ph * betaNoRead2D p l q K τ η Finset.univ f Q := by
  have hw0 : 0 < w := by linarith
  have hC : 0 ≤ cellsTypesConst .d2 w (2 * η) := (cellsTypesConst_pos .d2 hw0.le (by linarith)).le
  have hcard : 0 ≤ (Fintype.card (PartDraw .d2 L p l) : ℝ) := Nat.cast_nonneg _
  let Z := K.inside (enlarged .d2 L q Q)
  have hsub : ∀ t P, HotCubes.cubeActiveCells K q (J t P) Q ⊆ Z := fun t P =>
    ReadingMatch.cubeActiveCells_subset_inside_enlarged D K hkq (J t P) hQ
  have hstep : ∀ (P : PartDraw .d2 L p l) (h : Sites .d2 L → ℝ), (∀ z, 0 ≤ h z) →
      (shifts hq).mean (fun t => if (J t P).Nonempty then
        ∑ z ∈ HotCubes.cubeActiveCells K q (J t P) Q, h z else 0) ≤ Ph * ∑ z ∈ Z, h z :=
    fun P h hh => mean_hit (shifts hq) Z (fun t => HotCubes.cubeActiveCells K q (J t P) Q)
      (fun t => (J t P).Nonempty) h hh (fun t => hsub t P) (hhit P)
  have hbad : ∀ P : PartDraw .d2 L p l,
      ((shifts hq).mean fun t => drawBad p l q K θ P (J t P) f Q) ≤
        cellsTypesConst .d2 w (2 * η) * Ph * labelBad P K τ η f (enlarged .d2 L q Q) := by
    intro P
    refine ((shifts hq).mean_le (g := fun t => if (J t P).Nonempty then
      ∑ z ∈ HotCubes.cubeActiveCells K q (J t P) Q,
        cellsTypesConst .d2 w (2 * η) * labelBad P K τ η f (K.box z) else 0) fun t ht => ?_).trans ?_
    · by_cases hne : (J t P).Nonempty
      · rw [ite_eq_left hne, ← Finset.mul_sum]
        exact (hT w θ η τ R hw hθ hθ' hη hη' hτ hR L q p l hL h40 K P (J t P) f
          ⟨hp, h2l, hne, hcells t P, hf⟩ (hthick t P ht hne) Q).1
      · rw [ite_eq_right hne, drawBad_of_not fun h => hne h.2.2.1]
    · refine (hstep P _ fun z => mul_nonneg hC (labelBad_nonneg P K τ η f _)).trans_eq ?_
      rw [labelBad_eq_sum P K τ η f (enlarged .d2 L q Q), ← Finset.mul_sum]
      ring
  have hempty : ∀ P : PartDraw .d2 L p l,
      ((shifts hq).mean fun t => drawEmpty p l q K θ P (J t P) f Q) ≤
        128 / w * Ph * labelEmpty P K τ η f (enlarged .d2 L q Q) +
          w * cellsTypesConst .d2 w (2 * η) * Ph * labelBad P K τ η f (enlarged .d2 L q Q) := by
    intro P
    have hnn : ∀ z, 0 ≤ 128 / w * labelEmpty P K τ η f (K.box z) +
        w * cellsTypesConst .d2 w (2 * η) * labelBad P K τ η f (K.box z) := fun z =>
      add_nonneg (mul_nonneg (by positivity) (labelEmpty_nonneg P K τ η f _))
        (mul_nonneg (mul_nonneg hw0.le hC) (labelBad_nonneg P K τ η f _))
    refine ((shifts hq).mean_le (g := fun t => if (J t P).Nonempty then
      ∑ z ∈ HotCubes.cubeActiveCells K q (J t P) Q,
        (128 / w * labelEmpty P K τ η f (K.box z) +
          w * cellsTypesConst .d2 w (2 * η) * labelBad P K τ η f (K.box z)) else 0)
      fun t ht => ?_).trans ?_
    · by_cases hne : (J t P).Nonempty
      · rw [ite_eq_left hne]
        refine (hT w θ η τ R hw hθ hθ' hη hη' hτ hR L q p l hL h40 K P (J t P) f
          ⟨hp, h2l, hne, hcells t P, hf⟩ (hthick t P ht hne) Q).2.trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (ReadingMatch.cubeEmptyShellCells_subset_cubeActiveCells hw K q (J t P) Q)
          fun z _ _ => hnn z
      · rw [ite_eq_right hne, drawEmpty_of_not fun h => hne h.2.2.1]
    · refine (hstep P _ hnn).trans_eq ?_
      rw [labelBad_eq_sum P K τ η f (enlarged .d2 L q Q),
        labelEmpty_eq_sum P K τ η f (enlarged .d2 L q Q), Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      ring
  constructor
  · rw [beta_eq_mean, mul_div_assoc', Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun P _ => hbad P) hcard
  · rw [beta_eq_mean, vEmpty_eq_mean, mul_div_assoc', mul_div_assoc', ← add_div, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun P _ => hempty P) hcard

end SquareTJ.Prop61Frame
