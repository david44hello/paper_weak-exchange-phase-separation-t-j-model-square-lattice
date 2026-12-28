-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Prop61FrameCap
public import WeakExchange.ReadingMatchSurface
import Mathlib

/-!
# Bad and empty charges in the mean over the shifts (`SquareTJ.Prop61FrameLabels`)

* `labelBad`, `labelEmpty`: the charges of all labels for one partition.
* `LabelTypes2D`: the comparison of the exterior cell types with the types of all labels for one
  draw ([J] Lemma 12.1 without readings).
* `mean_draw_labels`: the mean over the shifts for any snapped surface with a hitting bound.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.GlueCov2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Body (allMeasure)
open HubbardDoping.Spin (Label)
open scoped BigOperators

local instance instDecidableEqSitesFrameLabels {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L] {R w : ℝ} {p l : ℕ} [NeZero p]

/-- Expected bad charge of all labels on the cells in `Y` for one partition. -/
def labelBad (P : PartDraw .d2 L p l) (K : Cells .d2 L R w) (τ η : ℝ) (f : Wave .d2 L)
    (Y : Region .d2 L) : ℝ :=
  ∫ ω, partSpinLabelWeight P (waveToComplex f) ω *
    Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
      (partRawPair P (waveToComplex f) ω) Y ∂(allMeasure (Sites .d2 L) (CellIndex .d2 p))

/-- Expected empty volume of all labels on the cells in `Y` for one partition. -/
def labelEmpty (P : PartDraw .d2 L p l) (K : Cells .d2 L R w) (τ η : ℝ) (f : Wave .d2 L)
    (Y : Region .d2 L) : ℝ :=
  ∫ ω, partSpinLabelWeight P (waveToComplex f) ω *
    Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
      (partRawPair P (waveToComplex f) ω) Y ∂(allMeasure (Sites .d2 L) (CellIndex .d2 p))

lemma untruncBadCharge_nonneg (K : Cells .d2 L R w) (η : ℝ) (Ω Y : Region .d2 L) (r : Pair .d2 L) :
    0 ≤ Outside.untruncBadCharge K η Ω r Y := by
  classical
  refine Finset.sum_nonneg fun z _ => ?_
  split_ifs
  · exact add_nonneg zero_le_one (Pair.localTrace_nonneg _ _)
  · exact le_rfl

omit [NeZero L] in
lemma vol_nonneg_d2 (Y : Region .d2 L) : 0 ≤ vol .d2 R Y := by
  unfold vol
  exact div_nonneg (Nat.cast_nonneg _) (by simp only [Dim.toNat]; positivity)

lemma untruncEmptyVolume_nonneg (K : Cells .d2 L R w) (η : ℝ) (Ω Y : Region .d2 L)
    (r : Pair .d2 L) : 0 ≤ Outside.untruncEmptyVolume K η Ω r Y := by
  classical
  refine Finset.sum_nonneg fun z _ => ?_
  split_ifs
  · exact vol_nonneg_d2 _
  · exact le_rfl

lemma labelBad_nonneg (P : PartDraw .d2 L p l) (K : Cells .d2 L R w) (τ η : ℝ) (f : Wave .d2 L)
    (Y : Region .d2 L) : 0 ≤ labelBad P K τ η f Y :=
  integral_nonneg fun ω => mul_nonneg (partSpinLabelWeight_nonneg P _ ω)
    (untruncBadCharge_nonneg K _ _ Y _)

lemma labelEmpty_nonneg (P : PartDraw .d2 L p l) (K : Cells .d2 L R w) (τ η : ℝ) (f : Wave .d2 L)
    (Y : Region .d2 L) : 0 ≤ labelEmpty P K τ η f Y :=
  integral_nonneg fun ω => mul_nonneg (partSpinLabelWeight_nonneg P _ ω)
    (untruncEmptyVolume_nonneg K _ _ Y _)

lemma untruncBadCharge_le (K : Cells .d2 L R w) (η : ℝ) (Ω Y : Region .d2 L) (r : Pair .d2 L) :
    Outside.untruncBadCharge K η Ω r Y ≤ (K.origins.card : ℝ) * (1 + (torusSites .d2 L : ℝ)) := by
  classical
  unfold Outside.untruncBadCharge
  refine (Finset.sum_le_sum (g := fun _ => 1 + (torusSites .d2 L : ℝ)) fun z _ => ?_).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => by positivity).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  split_ifs
  · have h1 := localTrace_le_card_2d r (K.large z)
    have h2 : (K.large z).card ≤ torusSites .d2 L := by
      simpa [Finset.card_univ, card_site, torusSites] using
        Finset.card_le_card (Finset.subset_univ (K.large z))
    have h3 : ((K.large z).card : ℝ) ≤ (torusSites .d2 L : ℝ) := Nat.cast_le.mpr h2
    linarith
  · positivity

lemma untruncEmptyVolume_le (K : Cells .d2 L R w) (η : ℝ) (Ω Y : Region .d2 L) (r : Pair .d2 L) :
    Outside.untruncEmptyVolume K η Ω r Y ≤
      (K.origins.card : ℝ) * vol .d2 R (Finset.univ : Region .d2 L) := by
  classical
  unfold Outside.untruncEmptyVolume
  refine (Finset.sum_le_sum (g := fun _ => vol .d2 R (Finset.univ : Region .d2 L))
    fun z _ => ?_).trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => vol_nonneg_d2 _).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  split_ifs
  · unfold vol
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ _)))
      (by simp only [Dim.toNat]; positivity)
  · exact vol_nonneg_d2 _

lemma labelBad_integrable (P : PartDraw .d2 L p l) (K : Cells .d2 L R w) (τ η : ℝ) (f : Wave .d2 L)
    (Y : Region .d2 L) :
    Integrable (fun ω => partSpinLabelWeight P (waveToComplex f) ω *
      Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
        (partRawPair P (waveToComplex f) ω) Y) (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
  refine integrable_part_by_region τ P Finset.univ (fun Ω₀ ω =>
    partSpinLabelWeight P (waveToComplex f) ω *
      Outside.untruncBadCharge K (2 * η) Ω₀ (partRawPair P (waveToComplex f) ω) Y) fun Ω₀ => ?_
  refine integrable_part_weighted_bounded P (waveToComplex f)
    (measurable_part_badCharge_and_empty K η P Ω₀ Y (waveToComplex f)).1
    (M := (K.origins.card : ℝ) * (1 + (torusSites .d2 L : ℝ))) fun ω => ?_
  rw [abs_of_nonneg (untruncBadCharge_nonneg K _ _ Y _)]
  exact untruncBadCharge_le K _ _ Y _

lemma labelEmpty_integrable (P : PartDraw .d2 L p l) (K : Cells .d2 L R w) (τ η : ℝ)
    (f : Wave .d2 L) (Y : Region .d2 L) :
    Integrable (fun ω => partSpinLabelWeight P (waveToComplex f) ω *
      Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
        (partRawPair P (waveToComplex f) ω) Y) (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
  refine integrable_part_by_region τ P Finset.univ (fun Ω₀ ω =>
    partSpinLabelWeight P (waveToComplex f) ω *
      Outside.untruncEmptyVolume K (2 * η) Ω₀ (partRawPair P (waveToComplex f) ω) Y) fun Ω₀ => ?_
  refine integrable_part_weighted_bounded P (waveToComplex f)
    (measurable_part_badCharge_and_empty K η P Ω₀ Y (waveToComplex f)).2.2.1
    (M := (K.origins.card : ℝ) * vol .d2 R (Finset.univ : Region .d2 L)) fun ω => ?_
  rw [abs_of_nonneg (untruncEmptyVolume_nonneg K _ _ Y _)]
  exact untruncEmptyVolume_le K _ _ Y _

/-- A box contains exactly one cell. -/
lemma inside_box (K : Cells .d2 L R w) {z : Sites .d2 L} (hz : z ∈ K.origins) :
    K.inside (K.box z) = {z} := by
  have hkL : K.k ≤ L := Nat.le_of_dvd (NeZero.pos L) K.divides
  ext y
  simp only [Cells.inside, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hy, hsub⟩
    by_contra hne
    have hd := cells_box_pairwiseDisjoint K hy hz hne
    have hmem : y ∈ K.box y := by
      unfold Cells.box
      exact mem_cube_self K.pos y
    exact Finset.disjoint_left.mp hd hmem (hsub hmem)
  · rintro rfl
    exact ⟨hz, Finset.Subset.refl _⟩

lemma labelBad_eq_sum (P : PartDraw .d2 L p l) (K : Cells .d2 L R w) (τ η : ℝ) (f : Wave .d2 L)
    (Y : Region .d2 L) :
    labelBad P K τ η f Y = ∑ z ∈ K.inside Y, labelBad P K τ η f (K.box z) := by
  unfold labelBad
  rw [← integral_finsetSum _ fun z _ => labelBad_integrable P K τ η f (K.box z)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [← Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun z hz => ?_)
  unfold Outside.untruncBadCharge
  rw [inside_box K (Finset.mem_filter.mp hz).1, Finset.sum_singleton]

lemma labelEmpty_eq_sum (P : PartDraw .d2 L p l) (K : Cells .d2 L R w) (τ η : ℝ) (f : Wave .d2 L)
    (Y : Region .d2 L) :
    labelEmpty P K τ η f Y = ∑ z ∈ K.inside Y, labelEmpty P K τ η f (K.box z) := by
  unfold labelEmpty
  rw [← integral_finsetSum _ fun z _ => labelEmpty_integrable P K τ η f (K.box z)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [← Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun z hz => ?_)
  unfold Outside.untruncEmptyVolume
  rw [inside_box K (Finset.mem_filter.mp hz).1, Finset.sum_singleton]

lemma beta_eq_mean (K : Cells .d2 L R w) (q : ℕ) (τ η : ℝ) (f : Wave .d2 L) (Q : Sites .d2 L) :
    betaNoRead2D p l q K τ η Finset.univ f Q =
      (∑ P : PartDraw .d2 L p l, labelBad P K τ η f (enlarged .d2 L q Q)) /
        (Fintype.card (PartDraw .d2 L p l) : ℝ) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [div_eq_inv_mul, ← one_div]
  rfl

lemma vEmpty_eq_mean (K : Cells .d2 L R w) (q : ℕ) (τ η : ℝ) (f : Wave .d2 L) (Q : Sites .d2 L) :
    vEmptyNoRead2D p l q K τ η Finset.univ f Q =
      (∑ P : PartDraw .d2 L p l, labelEmpty P K τ η f (enlarged .d2 L q Q)) /
        (Fintype.card (PartDraw .d2 L p l) : ℝ) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [div_eq_inv_mul, ← one_div]
  rfl

/-- **Comparison of the cell types for one draw** ([J] Lemma 12.1 without readings). The types of
the exterior labels at the threshold `θ` are controlled by the types of all labels at `2 η`. -/
def LabelTypes2D : Prop :=
  ∀ (w θ η τ R : ℝ), 1 ≤ w → 0 < θ → 2 * θ < rhoStarConst .d2 → 0 < η →
    2 * η ≤ cellsEta0 .d2 w θ → 0 < τ → 2 ≤ R →
  ∀ (L : ℕ) [NeZero L] (q p l : ℕ) [NeZero p], 80 * w * R ≤ (L : ℝ) → 40 * w * R ≤ (q : ℝ) →
  ∀ (K : Cells .d2 L R w) (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L),
    DrawOK p l P I f → ThickBoxes .d2 q Iᶜ → ∀ Q : Sites .d2 L,
    drawBad p l q K θ P I f Q ≤ cellsTypesConst .d2 w (2 * η) *
      ∑ z ∈ HotCubes.cubeActiveCells K q I Q, labelBad P K τ η f (K.box z) ∧
    drawEmpty p l q K θ P I f Q ≤ ∑ z ∈ HotCubes.cubeEmptyShellCells K q I Q,
      (128 / w * labelEmpty P K τ η f (K.box z) +
        w * cellsTypesConst .d2 w (2 * η) * labelBad P K τ η f (K.box z))

omit [NeZero L] in
/-- Summing a nonnegative cell charge over the cells that a random surface makes active. -/
lemma mean_hit {T : Type} [Fintype T] (π : Law T) (Z : Region .d2 L) (A : T → Region .d2 L)
    (good : T → Prop) [DecidablePred good] {Ph : ℝ} (h : Sites .d2 L → ℝ) (hh : ∀ z, 0 ≤ h z)
    (hsub : ∀ t, A t ⊆ Z)
    (hhit : ∀ z, π.mean (fun t => if good t ∧ z ∈ A t then (1 : ℝ) else 0) ≤ Ph) :
    π.mean (fun t => if good t then ∑ z ∈ A t, h z else 0) ≤ Ph * ∑ z ∈ Z, h z := by
  have hpt : ∀ t, (if good t then ∑ z ∈ A t, h z else 0) =
      ∑ z ∈ Z, h z * (if good t ∧ z ∈ A t then (1 : ℝ) else 0) := by
    intro t
    by_cases hg : good t
    · simp only [hg, ite_true, true_and, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext z
      simp only [Finset.mem_filter]
      exact ⟨fun hz => ⟨hsub t hz, hz⟩, fun hz => hz.2⟩
    · simp [hg]
  rw [show (fun t => if good t then ∑ z ∈ A t, h z else 0) =
    fun t => ∑ z ∈ Z, h z * (if good t ∧ z ∈ A t then (1 : ℝ) else 0) from funext hpt,
    Law.mean_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [Law.mean_scale, mul_comm Ph]
  exact mul_le_mul_of_nonneg_left (hhit z) (hh z)

end SquareTJ.Prop61Frame
