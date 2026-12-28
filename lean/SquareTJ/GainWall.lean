-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainSharpSum
public import SquareTJ.GainMesh
public import WeakExchange.FlexSize
import all HubbardDoping.Body.Bonds
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31.Mean

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

variable {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]


open scoped Classical
open Flex
open HubbardPlane (T2)

lemma shape_mesh [Mesh] {l : ℕ} (hl : 1 ≤ l) (hL : l ≤ L) (v : T2 L) :
    CellShape l (Flex.cellIdx (d := 2) l v) := by
  constructor
  · intro x
    have h := (Flex.card_fullCell l hl hL v x).1
    unfold Flex.fullCell at h
    convert h
    · rfl
    · rename_i he
      exact congrArg (Flex.cellIdx l v) (eq_of_heq he)
  · intro x z h
    exact (Wall.near_iff_torusMaxDist_le (d := .d2) (2*l) x z).mp
      (Flex.near_of_same_cell l hl hL v x z h.symm)

/-- The weight of cells or adjacent walls failing the area and angle tests. -/
def badMesh [Mesh] (l : ℕ) (κ : ℝ) (v : T2 L) (F : Fam L) : ℝ :=
  ∑ Y : Finset (T2 L), ∑ x, ∫ ω, (if BadAt l (κ^2 * (l:ℝ)^2) κ (Flex.cellIdx (d := 2) l v) Y ω x
    then ‖Flex.amplAt l v Y (F Y) ω x‖^2 else 0) ∂allMeasure (T2 L) (T2 L)

lemma bad_cut [Mesh] (l : ℕ) (κ : ℝ) (v : T2 L) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) :
    badMesh l κ v (CrudeGrad.cutSector χ f) =
      badWt l (κ^2*(l:ℝ)^2) κ (Flex.cellIdx (d := 2) l v) χ f := by
  refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have he : Flex.amplAt l v Y (CrudeGrad.cutSector χ f Y) ω x =
      (χ x:ℂ) * ampl (Flex.cellIdx (d := 2) l v) (insert x Y) ω (holeAmp f Y x) := by
    simp only [Flex.amplAt, CrudeGrad.cutSector, CrudeApply.sector, holeAmp,
      ampl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact mul_left_comm _ (χ x : ℂ) (holeAmp f Y x σ)
  dsimp only
  rw [he, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  split_ifs <;> first | rfl | exact (mul_zero _).symm

/-- The physical state pays for possible bad walls of the cut-off family.
The error from the total hole weight is proportional to l⁻⁴. -/
theorem mesh_bad : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (l L : ℕ) [NeZero L], 3 ≤ l → 4000*l ≤ L →
    ∀ (v : T2 L) (κ : ℝ), 0 < κ → κ ≤ 1/4 →
    ∀ (χ : Sites .d2 L → ℝ), (∀ x, χ x ∈ Set.Icc (0:ℝ) 1) →
    ∀ K : ℝ, 0 ≤ K → (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ K) →
    ∀ f : Wave .d2 L,
      let F := CrudeGrad.cutSector χ f
      badMesh l κ v F ≤ C / κ^4 *
        ((l:ℝ)^2 * kinG F + holeG F / (l:ℝ)^4 + K^2 * (l:ℝ)^2 *
          occupation .d2 (thicken .d2 (200*(l:ℝ)) (Finset.univ.filter fun x => χ x ≠ 0)) f) := by
  obtain ⟨A,hA,ha⟩ := sharp_sum
  obtain ⟨B,hB,hb⟩ := closeBound
  refine ⟨A+B, by positivity, ?_⟩
  intro _ l L _ hl hL v κ hk hk1 χ hχ K hK hLip f F
  have h1 := ha l L hl hL (T2 L) (Flex.cellIdx (d := 2) l v)
    (shape_mesh (by omega) (by omega) v) κ hk hk1 χ f
  have h2 := hb l L (by omega) hL χ hχ K hK hLip f
  have hkin : kinG F = kinWt χ f := CrudeGrad.kinG_cut (by omega) χ f
  have hocc : holeG F = occWt χ f := CrudeGrad.holeG_cut χ f
  rw [hkin,hocc]
  unfold F
  rw [bad_cut]
  refine (h1.trans (add_le_add h2 le_rfl)).trans ?_
  let U := occupation .d2 (thicken .d2 (200*(l:ℝ)) (Finset.univ.filter fun x => χ x ≠ 0)) f
  let r := (l:ℝ)^2 * kinWt χ f
  let n := occWt χ f / (l:ℝ)^4
  let w := K^2 * (l:ℝ)^2 * U
  have hr : 0 ≤ r := mul_nonneg (sq_nonneg _) (kinWt_nonneg χ f)
  have hn : 0 ≤ n := div_nonneg (hocc ▸ holeG_nonneg F) (by positivity)
  have hw : 0 ≤ w := mul_nonneg (by positivity) (Crude.occupation_nonneg ..)
  have hB' : B ≤ B / κ^4 := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right hB.le (pow_le_one₀ hk.le (by linarith))
  have hcost : B * (l:ℝ)^2 * (kinWt χ f + K^2 * U) = B * (r + w) := by unfold r w; ring
  rw [hcost,add_div]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right hB' (add_nonneg hr hw)) le_rfl) ?_
  change B/κ^4 * (r+w) + A/κ^4 * (r+n) ≤ (A/κ^4+B/κ^4)*(r+n+w)
  linarith only [show 0 ≤ B/κ^4*n by positivity, show 0 ≤ A/κ^4*w by positivity]

end SquareTJ.Large31.Mean
