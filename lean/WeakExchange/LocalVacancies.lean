-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.LocalCompression
import Mathlib

/-! # The negative spectral defect controls unoccupied low modes -/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails
open HubbardCoexistence HubbardFerro HubbardFerro.Holes MeasureTheory
open scoped Matrix ComplexConjugate ENNReal

variable {d : Dim} {R μ : ℝ} {n s : ℕ} {Ω : Finset (Lattice d)}
  {χ : Lattice d → Fin 2 → ℂ} {ι : Type*} [Fintype ι]

def negPartSqrtOp (d : Dim) (R μ : ℝ) (n s : ℕ) : LatticeL2 d →L[ℂ] LatticeL2 d :=
  scalarFourierMultiplier d (fun t => (Real.sqrt (R ^ 2 * negPartE d n s μ t) : ℂ))

lemma negPart_kernel (hR : 0 < R) (μ : ℝ) (n s : ℕ) (x y : Lattice d) :
    operatorKernel (negPartSqrtOp d R μ n s) x y =
      (R : ℂ) * star (spectralKernel (negPartE d n s μ) (x-y)) := by
  have hc : Continuous (negPartE d n s μ) :=
    continuous_const.max (continuous_const.sub (continuous_multiW d n s))
  have hm : MemLp (fun t => (Real.sqrt (R ^ 2 * negPartE d n s μ t) : ℂ)) ∞
      (TorusHaar d) :=
    memLp_top_torus_of_continuous
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.mul hc)))
  unfold negPartSqrtOp
  rw [operatorKernel_scalarFourierMultiplier d hm]
  unfold UnitAddTorus.mFourierCoeff spectralKernel
  rw [Complex.star_def, ← integral_conj, ← integral_const_mul, ← torusHaar_eq_volume d]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [smul_eq_mul, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le,
    Complex.ofReal_mul, map_mul, Complex.conj_ofReal, ← UnitAddTorus.mFourier_neg,
    neg_sub]
  ring

lemma negPart_column_square (hR : 0 < R) (μ : ℝ) (n s : ℕ)
    (B : Matrix (↥Ω × Fin 2) ι ℂ) (x : Lattice d) :
    ∑ i, ‖negPartSqrtOp d R μ n s (column B i) x‖ ^ 2 =
      R ^ 2 * localMomTrace (negPartE d n s μ) Ω (B * Bᴴ) x := by
  rw [Fintype.sum_prod_type, localMomTrace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← column_square B a (fun y => spectralKernel (negPartE d n s μ) (x-y.val)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [op_column]
  simp only [negPart_kernel hR, smul_eq_mul, mul_left_comm _ (R : ℂ), ← Finset.mul_sum,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_pow]

variable {Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ}

lemma negPart_column_le (hR : 0 < R) (μ : ℝ) (n s : ℕ)
    (B : Matrix (↥Ω × Fin 2) ι ℂ) (hΓ : IsAdmissibleGamma Ω χ Γ)
    (hb : B * Bᴴ = projMat Ω χ - Γ) (x : Lattice d) :
    ∑ i, ‖negPartSqrtOp d R μ n s (column B i) x‖ ^ 2 ≤
      localDefect d R μ n s Ω χ Γ x / R ^ d.toNat := by
  rw [negPart_column_square hR, hb, le_div_iff₀ (by positivity), localDefect,
    mul_comm _ (R ^ d.toNat), ← mul_assoc]
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (localMomTrace_nonneg (posPartE d n s μ) Ω hΓ.1 x))
      (by positivity)) (localOscillation_nonneg d hR.le _ _ _)

/-- Rows of the operator restricted to the observation box and input sites. -/
def kernelRows (A Ω : Finset (Lattice d)) (T : LatticeL2 d →L[ℂ] LatticeL2 d) :
    Matrix (↥A × Fin 2) (↥Ω × Fin 2) ℂ :=
  Matrix.of fun x y => if y.2 = x.2 then operatorKernel T x.1.val y.1.val else 0

omit [Fintype ι] in
lemma localFactor_eq_mul (A : Finset (Lattice d)) (T : LatticeL2 d →L[ℂ] LatticeL2 d)
    (B : Matrix (↥Ω × Fin 2) ι ℂ) :
    localFactor A T B = kernelRows A Ω T * B := by
  ext x k
  simp only [localFactor, kernelRows, Matrix.of_apply, op_column, Matrix.mul_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, smul_eq_mul, mul_comm]

def compress (A : Finset (Lattice d)) (T : LatticeL2 d →L[ℂ] LatticeL2 d)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) : Matrix (↥A × Fin 2) (↥A × Fin 2) ℂ :=
  kernelRows A Ω T * Γ * (kernelRows A Ω T)ᴴ

lemma compress_gram (A : Finset (Lattice d)) (T : LatticeL2 d →L[ℂ] LatticeL2 d)
    (B : Matrix (↥Ω × Fin 2) ι ℂ) :
    compress A T (B * Bᴴ) = localFactor A T B * (localFactor A T B)ᴴ := by
  simp only [compress,localFactor_eq_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]

lemma gram_trace_le {m : Type*} [Fintype m] [DecidableEq m] (F : Matrix m ι ℂ) :
    matTraceNorm (F * Fᴴ) ≤ matHSSq F := by
  refine (matTraceNorm_mul_le_hs F Fᴴ).trans_eq ?_
  rw [WeakExchange.matHS_conjTranspose', ← pow_two, matHS, Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem fill_low {C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    {T : LatticeL2 d →L[ℂ] LatticeL2 d} (ht : TailBound R C T)
    (μ : ℝ) (n s : ℕ) (hΓ : IsAdmissibleGamma Ω χ Γ) (A : Finset (Lattice d)) :
    let L := T.comp (negPartSqrtOp d R μ n s)
    matTraceNorm (compress A L (projMat Ω χ) - compress A L Γ) ≤
      (C * 2 ^ (2*d.toNat+1)) ^ 2 * weightedDefect R μ n s A Ω χ Γ := by
  intro L
  let B := posSemidefFactor hΓ.2
  have hb : B * Bᴴ = projMat Ω χ - Γ := posSemidefFactor_mul_conjTranspose _
  have hs := hasSum_localDefect d R μ n s Ω χ Γ
  have h := ht.columns hR hC A (fun i => negPartSqrtOp d R μ n s (column B i))
    hs.summable (negPart_column_le hR μ n s B hΓ hb)
  have he : compress A L (projMat Ω χ) - compress A L Γ = compress A L (B * Bᴴ) := by
    rw [hb]
    simp only [compress, Matrix.mul_sub, Matrix.sub_mul]
  rw [he,compress_gram]
  refine (gram_trace_le _).trans ?_
  rw [localFactor_sq]
  simpa only [← mul_div_assoc, tsum_div_const, weightedDefect, L, ContinuousLinearMap.comp_apply] using h

end WeakExchange.Tails
