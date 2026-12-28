-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Statements2D
public import SquareTJ.FixedShift2D
import Mathlib

/-!
# The bounded form of the measured pair on a random partition (`SquareTJ.Large31Form`)

`qbar_part` writes the form `qbar` in `D_chi` as the form `torQbar` of [III], for the one-hole amplitudes with the cut-off `χ`. It is the
counterpart of `FixedShift2D.qbar_eq_2D` for the partitions `PartDraw`, at `α = 0.466`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open WeakExchange WeakExchange.Outside WeakExchange.TruncatedPair WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.FixedShift2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open HubbardPlane (torQbar torQ formXY)
open scoped Matrix ComplexOrder BigOperators ComplexConjugate

local instance instDecidableEqSitesForm {L : ℕ} : DecidableEq (Sites .d2 L) :=
  inferInstanceAs (DecidableEq (Fin 2 → ZMod L))

variable {L p l : ℕ} [NeZero L] [NeZero p]

/-- The one-hole amplitude with the cut-off. -/
def partBeta (P : PartDraw .d2 L p l) (φ : TJConf (Sites .d2 L) → ℂ) (χ : Sites .d2 L → ℝ)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) (Y : Finset (Sites .d2 L)) (x : Sites .d2 L) : ℂ :=
  (χ x : ℂ) * partNormOneHoleAmp P φ ω Y x

lemma partRawPair_Γ (P : PartDraw .d2 L p l) (φ : TJConf (Sites .d2 L) → ℂ)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) : (partRawPair P φ ω).Γ = partRawDensityMatrix P φ ω :=
  posSemidefFactor_mul_conjTranspose (partRawDensityMatrix_posSemidef P φ ω)

lemma part_factor (P : PartDraw .d2 L p l) (φ : TJConf (Sites .d2 L) → ℂ) (χ : Sites .d2 L → ℝ)
    (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    (scalePair (partRawPair P φ ω) χ hχ).Γ =
      tensor2D (scalePair (partRawPair P φ ω) χ hχ).χ (partBeta P φ χ ω) *
        (tensor2D (scalePair (partRawPair P φ ω) χ hχ).χ (partBeta P φ χ ω))ᴴ := by
  ext a b
  have he : (scalePair (partRawPair P φ ω) χ hχ).χ = partLabelSpinor P ω := rfl
  rw [he, scalePair_Γ_apply, partRawPair_Γ]
  simp only [partRawDensityMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, tensor2D, partBeta,
    Finset.mul_sum, Finset.sum_mul, star_mul', RCLike.star_def, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **The form of the measured pair on a random partition.** -/
theorem qbar_part (W : Window) (hα : W.α = alphaMin2D) (R : ℝ) (P : PartDraw .d2 L p l) (φ : TJConf (Sites .d2 L) → ℂ)
    (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    (scalePair (partRawPair P φ ω) χ hχ).qbar W R Finset.univ =
      R ^ 2 * ∑ Y : Finset (Sites .d2 L), torQbar W.δ W.n W.s (partLabelSpinor P ω)
        (fun x i => partLabelSpinor P ω x i * partBeta P φ χ ω Y x) := by
  rw [pair_qbar_eq_kernelQbar, part_factor P φ χ hχ ω, ← factorQbar_eq_kernelQbar]
  exact factor_average_2D W hα _ rfl R _

lemma sq2_mul (c : ℂ) (v : Fin 2 → ℂ) : HubbardPlane.sq2 (fun i => c * v i) = ‖c‖ ^ 2 * HubbardPlane.sq2 v := by
  unfold HubbardPlane.sq2
  simp only [norm_mul, mul_pow, Fin.sum_univ_two]
  ring

lemma formXY_mul (δ : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (v : Fin 2 → ℂ) :
    formXY δ A B (fun i => c * v i) = ‖c‖ ^ 2 * formXY δ A B v := by
  have h : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M *ᵥ (fun i => c * v i) = fun i => c * (M *ᵥ v) i := by
    intro M
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  unfold formXY
  rw [h, h, sq2_mul, sq2_mul, sq2_mul]
  split_ifs <;> ring

/-- The form is quadratic. -/
lemma torQbar_mul (δ : ℝ) (n₀ s₀ : ℕ) (χ F : HubbardPlane.T2 L → Fin 2 → ℂ) (c : ℂ) :
    torQbar δ n₀ s₀ χ (fun x i => c * F x i) = ‖c‖ ^ 2 * torQbar δ n₀ s₀ χ F := by
  have h : ∀ a : Fin 2, torQ δ χ (fun x i => c * F x i) a = fun s => ‖c‖ ^ 2 * torQ δ χ F a s := by
    intro a
    funext s
    unfold torQ
    have e : ∀ x : HubbardPlane.T2 L, formXY δ (HubbardPlane.chiP (χ x)) (HubbardPlane.chiP (χ (x + Pi.single a (s : ZMod L))))
        ((fun i => c * F (x + Pi.single a (s : ZMod L)) i) - fun i => c * F x i) =
        ‖c‖ ^ 2 * formXY δ (HubbardPlane.chiP (χ x)) (HubbardPlane.chiP (χ (x + Pi.single a (s : ZMod L))))
          (F (x + Pi.single a (s : ZMod L)) - F x) := by
      intro x
      rw [← formXY_mul]
      congr 1
      funext i
      simp only [Pi.sub_apply]
      ring
    simp only [e, ← Finset.mul_sum]
    ring
  unfold torQbar
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h a]
  unfold HubbardPlane.scaleAvg
  simp only [← Finset.mul_sum]
  simp only [mul_left_comm _ (‖c‖ ^ 2), ← Finset.mul_sum]

/-- The one-hole amplitude with the cut-off, not normalized. -/
def partAmp (P : PartDraw .d2 L p l) (φ : TJConf (Sites .d2 L) → ℂ) (χ : Sites .d2 L → ℝ)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) (Y : Finset (Sites .d2 L)) (x : Sites .d2 L) : ℂ :=
  (χ x : ℂ) * amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P φ ω) Y x

lemma amp_zero_of_weight (P : PartDraw .d2 L p l) (φ : TJConf (Sites .d2 L) → ℂ)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) (h : partSpinLabelWeight P φ ω = 0) (Y : Finset (Sites .d2 L)) (x : Sites .d2 L) :
    amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P φ ω) Y x = 0 := by
  have h1 : ∀ X, partLabelAmp P φ ω X = 0 := by
    intro X
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun X _ => sq_nonneg ‖partLabelAmp P φ ω X‖).1 h X (Finset.mem_univ X)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  unfold amp
  split_ifs
  · rfl
  · rw [h1, smul_zero]

/-- **The integrand of the mean of `qbar` in `D_chi`**, with the weight of the label. -/
theorem weight_qbar_part (W : Window) (hα : W.α = alphaMin2D) (R : ℝ) (P : PartDraw .d2 L p l) (φ : TJConf (Sites .d2 L) → ℂ)
    (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    partSpinLabelWeight P φ ω * (scalePair (partRawPair P φ ω) χ hχ).qbar W R Finset.univ =
      R ^ 2 * ∑ Y : Finset (Sites .d2 L), torQbar W.δ W.n W.s (partLabelSpinor P ω)
        (fun x i => partLabelSpinor P ω x i * partAmp P φ χ ω Y x) := by
  rw [qbar_part W hα R P φ χ hχ ω, mul_left_comm, Finset.mul_sum]
  refine congrArg (R ^ 2 * ·) (Finset.sum_congr rfl fun Y _ => ?_)
  by_cases h : partSpinLabelWeight P φ ω = 0
  · have e : (fun x i => partLabelSpinor P ω x i * partAmp P φ χ ω Y x) = fun x i => (0 : ℂ) * partLabelSpinor P ω x i := by
      funext x i
      unfold partAmp
      rw [amp_zero_of_weight P φ ω h]; ring
    rw [h, zero_mul]
    exact ((congrArg (torQbar W.δ W.n W.s (partLabelSpinor P ω)) e).trans
      ((torQbar_mul W.δ W.n W.s _ _ 0).trans (by simp))).symm
  · have h0 : 0 < partSpinLabelWeight P φ ω := lt_of_le_of_ne (partSpinLabelWeight_nonneg P φ ω) (Ne.symm h)
    set c : ℂ := ((1 / Real.sqrt (partSpinLabelWeight P φ ω) : ℝ) : ℂ) with hc
    have e : (fun x i => partLabelSpinor P ω x i * partBeta P φ χ ω Y x) =
        fun x i => c * (partLabelSpinor P ω x i * partAmp P φ χ ω Y x) := by
      funext x i
      unfold partBeta partAmp partNormOneHoleAmp
      rw [ite_eq_right h]
      have hr : ∀ A B : ℂ, A = B → partLabelSpinor P ω x i * ((χ x : ℂ) * (c * A)) =
          c * (partLabelSpinor P ω x i * ((χ x : ℂ) * B)) := by
        intro A B hAB
        rw [hAB]; ring
      exact hr _ _ rfl
    have hn : partSpinLabelWeight P φ ω * ‖c‖ ^ 2 = 1 := by
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow, Real.sq_sqrt h0.le]
      field_simp
    have t := (congrArg (torQbar W.δ W.n W.s (partLabelSpinor P ω)) e).trans (torQbar_mul W.δ W.n W.s _ _ c)
    refine (congrArg (partSpinLabelWeight P φ ω * ·) t).trans ?_
    beta_reduce
    rw [← mul_assoc, hn, one_mul]
    rfl

end SquareTJ.Large31
