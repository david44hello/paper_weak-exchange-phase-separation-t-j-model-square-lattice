-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradLongCellFull
import Mathlib

/-!
# The differences of `F` with the labels of all cells (`CrudeGradLongCellDraw`)

`fullDiff P f x y` has the labels of all cells and no surface. `diffAt_eq_fullDiff` says that it is
`diffAt P I f x y` for every surface `I` with `x, y` outside of `I`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Spin HubbardDoping.Body
open scoped ComplexConjugate BigOperators

variable {L : ℕ} [NeZero L] {p l : ℕ} [NeZero p]

/-- The component `j` of `F_ω(Y; x)` for the labels of all cells. -/
def fullField (P : PartDraw .d2 L p l) (Y : Region .d2 L) (g : CrudeApply.Sector .d2 L)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) (x : Sites .d2 L) (j : Fin 2) : ℂ :=
  conj (dirVec (ω (partCellOf P x)).1 j) * ampl (partCellOf P) (insert x Y) ω (g x)

/-- The sum over the other holes and all labels of `‖F(x) - F(y)‖²`. -/
def fullDiff (P : PartDraw .d2 L p l) (f : Wave .d2 L) (x y : Sites .d2 L) : ℝ :=
  ∑ Y : Region .d2 L, ∫ ω, ∑ j : Fin 2,
    ‖fullField P Y (CrudeApply.sector (waveToComplex f) Y) ω x j -
      fullField P Y (CrudeApply.sector (waveToComplex f) Y) ω y j‖ ^ 2
    ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)

lemma fullDiff_nonneg (P : PartDraw .d2 L p l) (f : Wave .d2 L) (x y : Sites .d2 L) :
    0 ≤ fullDiff P f x y :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma norm_dir_le (z : Dir) (j : Fin 2) : ‖dirVec z j‖ ≤ 1 := by
  have h := Wall.dirVec_norm_sq_sum z
  have h1 : ‖dirVec z j‖ ^ 2 ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun j => ‖dirVec z j‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
  nlinarith [norm_nonneg (dirVec z j)]

lemma measurable_fullField (P : PartDraw .d2 L p l) (Y : Region .d2 L)
    (g : CrudeApply.Sector .d2 L) (x : Sites .d2 L) (j : Fin 2) :
    Measurable fun ω => fullField P Y g ω x j := by
  have h1 : Measurable fun ω : CellIndex .d2 p → Label (Sites .d2 L) =>
      dirVec (ω (partCellOf P x)).1 j :=
    (measurable_pi_apply j).comp (measurable_dirVec.comp
      (measurable_fst.comp (measurable_pi_apply (partCellOf P x))))
  have h2 : Measurable fun ω : CellIndex .d2 p → Label (Sites .d2 L) =>
      ampl (partCellOf P) (insert x Y) ω (g x) := by
    unfold ampl
    refine Finset.measurable_sum _ fun σ _ => ?_
    refine (Complex.continuous_conj.measurable.comp ?_).mul_const _
    exact Finset.measurable_prod _ fun i _ =>
      (HubbardTexture.measurable_cellVec_label _ σ).comp (measurable_pi_apply i)
  exact (Complex.continuous_conj.measurable.comp h1).mul h2

lemma integrable_fullDiff (P : PartDraw .d2 L p l) (Y : Region .d2 L)
    {g : CrudeApply.Sector .d2 L} (hg : IsHoleFamily Y g) (x y : Sites .d2 L) :
    Integrable (fun ω => ∑ j : Fin 2, ‖fullField P Y g ω x j - fullField P Y g ω y j‖ ^ 2)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
  have h1 := (integral_ampl (partCellOf P) (insert x Y) (g x) (hg.2 x)).1
  have h2 := (integral_ampl (partCellOf P) (insert y Y) (g y) (hg.2 y)).1
  refine integrable_finsetSum _ fun j _ => ?_
  refine ((h1.const_mul 2).add (h2.const_mul 2)).mono'
    (((measurable_fullField P Y g x j).sub
      (measurable_fullField P Y g y j)).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hb : ∀ z, ‖fullField P Y g ω z j‖ ≤ ‖ampl (partCellOf P) (insert z Y) ω (g z)‖ := by
    intro z
    unfold fullField
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_dir_le _ j)
  have h3 := (norm_sub_le (fullField P Y g ω x j) (fullField P Y g ω y j)).trans
    (add_le_add (hb x) (hb y))
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖ampl (partCellOf P) (insert x Y) ω (g x)‖ -
    ‖ampl (partCellOf P) (insert y Y) ω (g y)‖)]

/-- **The surface does not occur**: for two sites outside of `I` the labels of the cells in `I`
resolve the identity. -/
theorem diffAt_eq_fullDiff (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L)
    {x y : Sites .d2 L} (hx : partCellOf P x ∈ partExtCells P I)
    (hy : partCellOf P y ∈ partExtCells P I) :
    diffAt P I f x y = fullDiff P f x y := by
  unfold diffAt CrudeApply.total fullDiff
  rw [Finset.univ_unique, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun Y _ => ?_
  set g := CrudeApply.sector (waveToComplex f) Y with hg
  have hfam : IsHoleFamily Y g := CrudeApply.sector_valid _ Y
  have hmain := Full.integral_diff (partCellOf P) (partExtCells P I) hx hy Y (hfam.2 x) (hfam.2 y)
    (J := Fin 2) (fun j a => conj (dirVec (a ⟨partCellOf P x, hx⟩).1 j))
    (fun j a => conj (dirVec (a ⟨partCellOf P y, hy⟩).1 j)) (integrable_fullDiff P Y hfam x y)
  refine Eq.trans ?_ hmain.symm
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  dsimp only
  change ‖CrudeApply.field (partCellOf P) (partExtCells P I) Y g a x -
    CrudeApply.field (partCellOf P) (partExtCells P I) Y g a y‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  unfold sqn
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [CrudeApply.field, PiLp.sub_apply, Wall.extSpinorVec, dite_eq_left hx,
    dite_eq_left hy]

end SquareTJ.CrudeGrad
