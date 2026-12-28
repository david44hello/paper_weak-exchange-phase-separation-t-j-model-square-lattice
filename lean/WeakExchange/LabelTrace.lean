-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Interior
public import WeakExchange.CellMask
public import WeakExchange.CellBudgetCells
public import HubbardSurface.Sec7Palm
import Mathlib

/-!
# Trace-norm, ball-kernel and localized cell-type estimates

This module develops the finite-dimensional matrix trace-norm inequalities,
the positivity and trace-norm properties of `Pair.ballKernel`, the geometry
of enlarged cells intersected with a thick exterior region `E`, and the
deterministic comparison between untruncated and support-restricted cell types.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface
open HubbardTexture (Mom)
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-! ## Section 1: Trace-norm inequalities and polar duality -/

section TraceNorm

lemma matHSSq_nonneg' {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ Holes.matHSSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma matHS_nonneg' {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ Holes.matHS A :=
  Real.sqrt_nonneg _

lemma matHSSq_conjTranspose' {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    Holes.matHSSq Aᴴ = Holes.matHSSq A := by
  unfold Holes.matHSSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply]

lemma matHS_conjTranspose' {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    Holes.matHS Aᴴ = Holes.matHS A := by
  unfold Holes.matHS
  rw [matHSSq_conjTranspose']

lemma matTraceNorm_nonneg {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    0 ≤ Holes.matTraceNorm A :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

@[simp]
lemma matTraceNorm_zero {n : Type*} [Fintype n] [DecidableEq n] :
    Holes.matTraceNorm (0 : Matrix n n ℂ) = 0 := by
  have h0 : (0 : Matrix n n ℂ).PosSemidef := Matrix.PosSemidef.zero
  rw [Holes.matTraceNorm_of_posSemidef h0]
  simp

private lemma posSemidef_of_herm_idem {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hPh : Pᴴ = P) (hPp : P * P = P) :
    (1 - P).PosSemidef := by
  have h1 : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPp]
    abel
  rw [← h1]
  exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)

private lemma diag_real_conjTranspose {n : Type*} [DecidableEq n] (d : n → ℝ) :
    (Matrix.diagonal (fun i => (d i : ℂ)))ᴴ = Matrix.diagonal (fun i => (d i : ℂ)) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.conjTranspose_apply, h, eq_comm]

private lemma unitary_conj_mul {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : Wᴴ * W = 1) (A B : Matrix n n ℂ) :
    (W * A * Wᴴ) * (W * B * Wᴴ) = W * (A * B) * Wᴴ := by
  calc
    (W * A * Wᴴ) * (W * B * Wᴴ) = W * A * ((Wᴴ * W) * B) * Wᴴ := by
      simp only [Matrix.mul_assoc]
    _ = W * (A * B) * Wᴴ := by
      rw [hW, Matrix.one_mul]
      simp only [Matrix.mul_assoc]

/-- Hermitian square root of a positive semidefinite matrix. -/
lemma posSemidef_exists_herm_sqrt' {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ S : Matrix n n ℂ, Sᴴ = S ∧ S * S = A := by
  let U := hA.isHermitian.eigenvectorUnitary
  let d := hA.isHermitian.eigenvalues
  let Ds : Matrix n n ℂ := Matrix.diagonal fun i => (Real.sqrt (d i) : ℂ)
  let S : Matrix n n ℂ := (U : Matrix n n ℂ) * Ds * (U : Matrix n n ℂ)ᴴ
  refine ⟨S, ?_, ?_⟩
  · dsimp [S]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      diag_real_conjTranspose, Matrix.mul_assoc]
  · have hU_mul : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
      Unitary.coe_star_mul_self U
    have hDs2 : Ds * Ds = Matrix.diagonal (RCLike.ofReal ∘ d) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
    calc
      S * S = (U : Matrix n n ℂ) * (Ds * Ds) * (U : Matrix n n ℂ)ᴴ :=
        unitary_conj_mul hU_mul Ds Ds
      _ = A := by
        rw [hDs2]
        simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          hA.isHermitian.spectral_theorem.symm

/-- Polar contraction attaining `Holes.matTraceNorm A = (U * A).trace.re`. -/
lemma exists_polar_contraction' {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    ∃ U : Matrix n n ℂ, (1 - U * Uᴴ).PosSemidef ∧ (1 - Uᴴ * U).PosSemidef ∧
      (U * A).trace.re = Holes.matTraceNorm A := by
  let hAA := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  let W := hAA.eigenvectorUnitary
  let Wm : Matrix n n ℂ := (W : Matrix n n ℂ)
  let lam := hAA.eigenvalues
  let s : n → ℝ := fun j => Real.sqrt (lam j)
  let Ds : Matrix n n ℂ := Matrix.diagonal fun j => (s j : ℂ)
  let Dinv : Matrix n n ℂ := Matrix.diagonal fun j =>
    ((if s j = 0 then (0 : ℝ) else (s j)⁻¹ : ℝ) : ℂ)
  let Dp : Matrix n n ℂ := Matrix.diagonal fun j =>
    ((if s j = 0 then (0 : ℝ) else 1 : ℝ) : ℂ)
  let Aabs : Matrix n n ℂ := Wm * Ds * Wmᴴ
  let Apinv : Matrix n n ℂ := Wm * Dinv * Wmᴴ
  let P : Matrix n n ℂ := Wm * Dp * Wmᴴ
  let U : Matrix n n ℂ := Apinv * Aᴴ
  have hW_mul : Wmᴴ * Wm = 1 := Unitary.coe_star_mul_self W
  have hlam_nn : ∀ j, 0 ≤ lam j := (Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg
  have hDs2 : Ds * Ds = Matrix.diagonal (RCLike.ofReal ∘ lam) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext j
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, s]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_nn j)]
  have hAA_eq : Aᴴ * A = Aabs * Aabs := by
    calc
      Aᴴ * A = Wm * Matrix.diagonal (RCLike.ofReal ∘ lam) * Wmᴴ := by
        simpa [Wm, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          hAA.spectral_theorem
      _ = Wm * (Ds * Ds) * Wmᴴ := by rw [hDs2]
      _ = Aabs * Aabs := (unitary_conj_mul hW_mul Ds Ds).symm
  have hDinv_Ds : Dinv * Ds = Dp := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j
    by_cases hs : s j = 0 <;> simp [hs]
  have hDs_Dinv : Ds * Dinv = Dp := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j
    by_cases hs : s j = 0 <;> simp [hs]
  have hDp_Ds : Dp * Ds = Ds := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j
    by_cases hs : s j = 0 <;> simp [hs]
  have hDp_Apinv_d : Dp * Dinv = Dinv := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j
    by_cases hs : s j = 0 <;> simp [hs]
  have hDp_Dp : Dp * Dp = Dp := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j
    by_cases hs : s j = 0 <;> simp [hs]
  have hApinv_Aabs : Apinv * Aabs = P := by
    rw [unitary_conj_mul hW_mul Dinv Ds, hDinv_Ds]
  have hAabs_Apinv : Aabs * Apinv = P := by
    rw [unitary_conj_mul hW_mul Ds Dinv, hDs_Dinv]
  have hP_Aabs : P * Aabs = Aabs := by
    rw [unitary_conj_mul hW_mul Dp Ds, hDp_Ds]
  have hP_Apinv : P * Apinv = Apinv := by
    rw [unitary_conj_mul hW_mul Dp Dinv, hDp_Apinv_d]
  have hP_P : P * P = P := by
    rw [unitary_conj_mul hW_mul Dp Dp, hDp_Dp]
  have hApinv_h : Apinvᴴ = Apinv := by
    dsimp [Apinv]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      diag_real_conjTranspose, Matrix.mul_assoc]
  have hP_h : Pᴴ = P := by
    dsimp [P]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      diag_real_conjTranspose, Matrix.mul_assoc]
  have hUUh : U * Uᴴ = P := by
    calc
      U * Uᴴ = Apinv * (Aᴴ * A) * Apinvᴴ := by
        simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (Apinv * Aabs) * (Aabs * Apinv) := by
        rw [hAA_eq, hApinv_h]; simp only [Matrix.mul_assoc]
      _ = P := by rw [hApinv_Aabs, hAabs_Apinv, hP_P]
  have hUhU_h : (Uᴴ * U)ᴴ = Uᴴ * U := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hUhU_p : (Uᴴ * U) * (Uᴴ * U) = Uᴴ * U := by
    calc
      (Uᴴ * U) * (Uᴴ * U) = Uᴴ * (U * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (P * Apinv * Aᴴ) := by rw [hUUh]; simp only [U, Matrix.mul_assoc]
      _ = Uᴴ * U := by rw [hP_Apinv]
  have hUA : U * A = Aabs := by
    calc
      U * A = Apinv * (Aᴴ * A) := by simp only [U, Matrix.mul_assoc]
      _ = (Apinv * Aabs) * Aabs := by rw [hAA_eq]; simp only [Matrix.mul_assoc]
      _ = Aabs := by rw [hApinv_Aabs, hP_Aabs]
  refine ⟨U, ?_, ?_, ?_⟩
  · rw [hUUh]
    exact posSemidef_of_herm_idem hP_h hP_P
  · exact posSemidef_of_herm_idem hUhU_h hUhU_p
  · rw [hUA]
    have htr : Aabs.trace = ∑ j : n, (s j : ℂ) := by
      dsimp [Aabs]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW_mul, Matrix.one_mul, Matrix.trace_diagonal]
    rw [htr, Complex.re_sum]
    simp [Holes.matTraceNorm, s, lam]

/-- Trace duality `Re Tr(U B) ≤ ‖B‖₁` for every contraction `U` (`U Uᴴ ≤ 1`). -/
lemma re_trace_mul_le_matTraceNorm' {n : Type*} [Fintype n] [DecidableEq n]
    (U B : Matrix n n ℂ) (hU : (1 - U * Uᴴ).PosSemidef) :
    (U * B).trace.re ≤ Holes.matTraceNorm B := by
  let hBB := (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian
  let V := hBB.eigenvectorUnitary
  let Vm : Matrix n n ℂ := (V : Matrix n n ℂ)
  have hV_mul_r : Vm * Vmᴴ = 1 := Unitary.coe_mul_star_self V
  have htr : (U * B).trace = ∑ j : n, (Vmᴴ * U * B * Vm) j j := by
    have h1 : (U * B).trace = (Vmᴴ * U * B * Vm).trace := by
      calc
        (U * B).trace = (U * B * 1).trace := by rw [Matrix.mul_one]
        _ = ((U * B * Vm) * Vmᴴ).trace := by rw [← hV_mul_r]; simp only [Matrix.mul_assoc]
        _ = (Vmᴴ * (U * B * Vm)).trace := Matrix.trace_mul_comm _ _
        _ = (Vmᴴ * U * B * Vm).trace := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace]
    rfl
  rw [htr, Complex.re_sum]
  unfold Holes.matTraceNorm
  refine Finset.sum_le_sum fun j _ => ?_
  let v : n → ℂ := fun i => Vm i j
  let x : n → ℂ := Uᴴ *ᵥ v
  let y : n → ℂ := B *ᵥ v
  have hentry : (Vmᴴ * U * B * Vm) j j = star x ⬝ᵥ y := by
    have h1 : Vmᴴ * U * B * Vm = (Vmᴴ * U) * (B * Vm) := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp only [x, v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
      Pi.star_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hcs : ‖star x ⬝ᵥ y‖ ≤ Real.sqrt (∑ k : n, ‖x k‖ ^ 2) * Real.sqrt (∑ k : n, ‖y k‖ ^ 2) := by
    have h1 : ‖star x ⬝ᵥ y‖ ≤ ∑ k : n, ‖x k‖ * ‖y k‖ := by
      calc
        ‖∑ k : n, star (x k) * y k‖ ≤ ∑ k : n, ‖star (x k) * y k‖ := norm_sum_le _ _
        _ = ∑ k : n, ‖x k‖ * ‖y k‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_star]
    have h2 : (∑ k : n, ‖x k‖ * ‖y k‖) ^ 2 ≤
        (∑ k : n, ‖x k‖ ^ 2) * (∑ k : n, ‖y k‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖x k‖) (fun k => ‖y k‖)
    have h3 : ∑ k : n, ‖x k‖ * ‖y k‖ ≤
        Real.sqrt (∑ k : n, ‖x k‖ ^ 2) * Real.sqrt (∑ k : n, ‖y k‖ ^ 2) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le h2
    exact h1.trans h3
  have hV_mul_l : Vmᴴ * Vm = 1 := Unitary.coe_star_mul_self V
  have hv_norm : (star v ⬝ᵥ v).re = 1 := by
    have hvv : star v ⬝ᵥ v = (Vmᴴ * Vm) j j := by
      simp [v, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hvv, hV_mul_l, Matrix.one_apply_eq, Complex.one_re]
  have hx_le : ∑ k : n, ‖x k‖ ^ 2 ≤ 1 := by
    have hx_eq : ∑ k : n, ‖x k‖ ^ 2 = (star v ⬝ᵥ (U * Uᴴ) *ᵥ v).re := by
      have hxx : (star x ⬝ᵥ x).re = ∑ k : n, ‖x k‖ ^ 2 := by
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [← hxx]
      congr 1
      simp only [x]
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
    have hnn := hU.re_dotProduct_nonneg v
    simp only [RCLike.re_to_complex, Matrix.sub_mulVec, Matrix.one_mulVec,
      dotProduct_sub, Complex.sub_re] at hnn
    rw [hx_eq]
    linarith
  have hy_eq : ∑ k : n, ‖y k‖ ^ 2 = hBB.eigenvalues j := by
    have hyy : (star y ⬝ᵥ y).re = ∑ k : n, ‖y k‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [← hyy]
    have h1 : star y ⬝ᵥ y = (Vmᴴ * (Bᴴ * B) * Vm) j j := by
      have h2 : star y ⬝ᵥ y = star v ⬝ᵥ (Bᴴ * B) *ᵥ v := by
        simp only [y]
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          Matrix.dotProduct_mulVec]
      rw [h2]
      have h3 : (Vmᴴ * (Bᴴ * B) * Vm) j j = (Vmᴴ * ((Bᴴ * B) * Vm)) j j := by
        rw [Matrix.mul_assoc]
      rw [h3, Matrix.mul_apply, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct]
    have hdiag : Vmᴴ * (Bᴴ * B) * Vm = Matrix.diagonal (RCLike.ofReal ∘ hBB.eigenvalues) := by
      have hspec := hBB.conjStarAlgAut_star_eigenvectorUnitary
      simpa [Vm, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using hspec
    rw [h1, hdiag, Matrix.diagonal_apply_eq]
    simp
  calc
    ((Vmᴴ * U * B * Vm) j j).re ≤ ‖(Vmᴴ * U * B * Vm) j j‖ := Complex.re_le_norm _
    _ = ‖star x ⬝ᵥ y‖ := by rw [hentry]
    _ ≤ Real.sqrt (∑ k : n, ‖x k‖ ^ 2) * Real.sqrt (∑ k : n, ‖y k‖ ^ 2) := hcs
    _ ≤ 1 * Real.sqrt (hBB.eigenvalues j) := by
      rw [hy_eq]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      calc
        Real.sqrt (∑ k : n, ‖x k‖ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hx_le
        _ = 1 := Real.sqrt_one
    _ = Real.sqrt (hBB.eigenvalues j) := one_mul _

lemma abs_re_trace_le_matTraceNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : |A.trace.re| ≤ Holes.matTraceNorm A := by
  rw [abs_le]
  have h1 : (1 - (1 : Matrix n n ℂ) * (1 : Matrix n n ℂ)ᴴ).PosSemidef := by
    simp [Matrix.PosSemidef.zero]
  have hm1 : (1 - (-1 : Matrix n n ℂ) * (-1 : Matrix n n ℂ)ᴴ).PosSemidef := by
    simp [Matrix.PosSemidef.zero]
  have hpos := re_trace_mul_le_matTraceNorm' 1 A h1
  have hneg := re_trace_mul_le_matTraceNorm' (-1) A hm1
  simp only [Matrix.one_mul, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re] at hpos hneg
  exact ⟨by linarith, hpos⟩

@[simp]
lemma matTraceNorm_neg {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    Holes.matTraceNorm (-A) = Holes.matTraceNorm A := by
  obtain ⟨U, hU1, _, htr⟩ := exists_polar_contraction' (-A)
  obtain ⟨V, hV1, _, htrV⟩ := exists_polar_contraction' A
  have hUneg : (1 - (-U) * (-U)ᴴ).PosSemidef := by simpa using hU1
  have hVneg : (1 - (-V) * (-V)ᴴ).PosSemidef := by simpa using hV1
  have h1 := re_trace_mul_le_matTraceNorm' (-U) A hUneg
  have h2 := re_trace_mul_le_matTraceNorm' (-V) (-A) hVneg
  have he1 : ((-U) * A).trace.re = (U * (-A)).trace.re := by
    rw [Matrix.neg_mul, Matrix.mul_neg]
  have he2 : ((-V) * (-A)).trace.re = (V * A).trace.re := by
    rw [neg_mul_neg]
  linarith

lemma matTraceNorm_smul {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (A : Matrix n n ℂ) :
    Holes.matTraceNorm (c • A) = ‖c‖ * Holes.matTraceNorm A := by
  by_cases hc : c = 0
  · subst hc; simp
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let u : ℂ := c / (‖c‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hcn.le, div_self hcn.ne']
  have huu : u * star u = 1 := by
    rw [mul_comm, RCLike.star_def, Complex.conj_mul', hu]
    norm_num
  have huc : c = (‖c‖ : ℂ) * u := by
    dsimp [u]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hcn.ne')]
  refine le_antisymm ?_ ?_
  · obtain ⟨U, hU1, _, htr⟩ := exists_polar_contraction' (c • A)
    have hUu : (1 - (u • U) * (u • U)ᴴ).PosSemidef := by
      rw [Matrix.conjTranspose_smul, smul_mul_smul_comm, huu, one_smul]
      exact hU1
    have hle := re_trace_mul_le_matTraceNorm' (u • U) A hUu
    have heq : (U * (c • A)).trace.re = ‖c‖ * ((u • U) * A).trace.re := by
      conv_lhs => rw [huc]
      rw [mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [← htr, heq]
    exact mul_le_mul_of_nonneg_left hle hcn.le
  · obtain ⟨U, hU1, _, htr⟩ := exists_polar_contraction' A
    have hUu : (1 - (star u • U) * (star u • U)ᴴ).PosSemidef := by
      rw [Matrix.conjTranspose_smul, star_star, smul_mul_smul_comm, mul_comm, huu, one_smul]
      exact hU1
    have hle := re_trace_mul_le_matTraceNorm' (star u • U) (c • A) hUu
    have heq : ((star u • U) * (c • A)).trace.re = ‖c‖ * (U * A).trace.re := by
      have hsc : star u * c = (‖c‖ : ℂ) := by
        calc
          star u * c = star u * ((‖c‖ : ℂ) * u) := by conv_lhs => rw [huc]
          _ = (‖c‖ : ℂ) * (u * star u) := by ring
          _ = (‖c‖ : ℂ) := by rw [huu, mul_one]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsc, Matrix.trace_smul,
        smul_eq_mul, Complex.re_ofReal_mul]
    rw [← htr]
    rwa [heq] at hle

lemma matTraceNorm_real_smul {n : Type*} [Fintype n] [DecidableEq n]
    (r : ℝ) (A : Matrix n n ℂ) :
    Holes.matTraceNorm (r • A) = |r| * Holes.matTraceNorm A := by
  have h : (r • A) = ((r : ℂ) • A) := by ext i j; simp
  rw [h, matTraceNorm_smul, Complex.norm_real, Real.norm_eq_abs]

lemma matTraceNorm_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    Holes.matTraceNorm (A - B) ≤ Holes.matTraceNorm A + Holes.matTraceNorm B := by
  rw [sub_eq_add_neg, ← matTraceNorm_neg B]
  exact Holes.matTraceNorm_add_le A (-B)

lemma matTraceNorm_sum_le {ι n : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (f : ι → Matrix n n ℂ) :
    Holes.matTraceNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Holes.matTraceNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Holes.matTraceNorm_add_le _ _).trans (add_le_add le_rfl ih)

lemma matTraceNorm_le_card_mul_hs {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    Holes.matTraceNorm A ≤ Real.sqrt (Fintype.card n) * Holes.matHS A := by
  have h := Holes.matTraceNorm_mul_le_hs (1 : Matrix n n ℂ) A
  rw [Matrix.one_mul] at h
  have h1 : Holes.matHS (1 : Matrix n n ℂ) = Real.sqrt (Fintype.card n) := by
    unfold Holes.matHS Holes.matHSSq
    congr 1
    have hrow : ∀ i : n, (∑ j : n, ‖(1 : Matrix n n ℂ) i j‖ ^ 2) = 1 := fun i => by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp [hrow]
  rwa [h1] at h

lemma matTraceNorm_le_card_mul_sum_norm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    Holes.matTraceNorm A ≤ Real.sqrt (Fintype.card n) * ∑ i : n, ∑ j : n, ‖A i j‖ := by
  refine (matTraceNorm_le_card_mul_hs A).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  unfold Holes.matHS Holes.matHSSq
  have hsum_nn : 0 ≤ ∑ i : n, ∑ j : n, ‖A i j‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [← Real.sqrt_sq hsum_nn]
  refine Real.sqrt_le_sqrt ?_
  calc
    (∑ i : n, ∑ j : n, ‖A i j‖ ^ 2)
      ≤ ∑ i : n, (∑ j : n, ‖A i j‖) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg _
    _ ≤ (∑ i : n, ∑ j : n, ‖A i j‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => norm_nonneg _

private lemma continuous_matTraceNorm_pi {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (fun M : n → n → ℂ => Holes.matTraceNorm (Matrix.of M)) := by
  rw [Metric.continuous_iff]
  intro A ε hε
  let C : ℝ := Real.sqrt (Fintype.card n) * (Fintype.card n : ℝ) ^ 2
  by_cases hne : IsEmpty n
  · refine ⟨1, zero_lt_one, fun B _ => ?_⟩
    have hAB : B = A := funext fun i => isEmptyElim i
    rw [hAB, dist_self]; exact hε
  have hcard : 0 < Fintype.card n := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hne)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨ε / (2 * C), by positivity, fun B hBA => ?_⟩
  rw [Real.dist_eq]
  let Am : Matrix n n ℂ := Matrix.of A
  let Bm : Matrix n n ℂ := Matrix.of B
  have h1 : Holes.matTraceNorm Bm ≤ Holes.matTraceNorm Am + Holes.matTraceNorm (Bm - Am) := by
    have := Holes.matTraceNorm_add_le Am (Bm - Am)
    rwa [add_sub_cancel] at this
  have h2 : Holes.matTraceNorm Am ≤ Holes.matTraceNorm Bm + Holes.matTraceNorm (Bm - Am) := by
    have := Holes.matTraceNorm_add_le Bm (Am - Bm)
    rw [add_sub_cancel] at this
    have hneg : (Am - Bm : Matrix n n ℂ) = -(Bm - Am) := by abel
    rwa [hneg, matTraceNorm_neg] at this
  have habs : |Holes.matTraceNorm Bm - Holes.matTraceNorm Am| ≤ Holes.matTraceNorm (Bm - Am) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hle : ∀ i j : n, ‖(Bm - Am) i j‖ ≤ dist B A := fun i j => by
    change ‖B i j - A i j‖ ≤ dist B A
    rw [← dist_eq_norm]
    exact (dist_le_pi_dist (B i) (A i) j).trans (dist_le_pi_dist B A i)
  have htot : Holes.matTraceNorm (Bm - Am) ≤ C * dist B A := by
    calc
      Holes.matTraceNorm (Bm - Am) ≤
          Real.sqrt (Fintype.card n) * ∑ i : n, ∑ j : n, ‖(Bm - Am) i j‖ :=
        matTraceNorm_le_card_mul_sum_norm (Bm - Am)
      _ ≤ Real.sqrt (Fintype.card n) * ∑ _i : n, ∑ _j : n, dist B A :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j)
          (Real.sqrt_nonneg _)
      _ = C * dist B A := by
        dsimp [C]; simp [Finset.sum_const, nsmul_eq_mul, sq]; ring
  have hlt : C * dist B A < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hBA hC
  have hhalf : C * (ε / (2 * C)) = ε / 2 := by field_simp
  change |Holes.matTraceNorm Bm - Holes.matTraceNorm Am| < ε
  linarith

lemma continuous_matTraceNorm {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (Holes.matTraceNorm : Matrix n n ℂ → ℝ) := by
  have hproj : Continuous (fun (A : Matrix n n ℂ) (i : n) (j : n) => A i j) :=
    continuous_pi fun i => continuous_pi fun j => Continuous.matrix_elem continuous_id i j
  exact continuous_matTraceNorm_pi.comp hproj

/-- Entrywise integral of a family of finite complex matrices. -/
def matrixIntegral {Ω m n : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : Ω → Matrix m n ℂ) : Matrix m n ℂ :=
  Matrix.of fun i j => ∫ ω, M ω i j ∂μ

lemma integrable_matTraceNorm_of_entries {Ω n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype n] [DecidableEq n] {M : Ω → Matrix n n ℂ}
    (hM : ∀ i j : n, Integrable (fun ω => M ω i j) μ) :
    Integrable (fun ω => Holes.matTraceNorm (M ω)) μ := by
  let e : n → n → ℂ → (n → n → ℂ) :=
    fun i j z i' j' => if i' = i ∧ j' = j then z else 0
  have he_cont : ∀ i j : n, Continuous (e i j) := fun i j =>
    continuous_pi fun i' => continuous_pi fun j' => by
      dsimp [e]; split_ifs <;> fun_prop
  have hsum_meas : ∀ (s : Finset (n × n)),
      AEStronglyMeasurable (fun ω => ∑ p ∈ s, e p.1 p.2 (M ω p.1 p.2)) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Ω => (0 : n → n → ℂ)) μ)
    | @insert p s hp ih =>
      simp_rw [Finset.sum_insert hp]
      exact ((he_cont p.1 p.2).comp_aestronglyMeasurable (hM p.1 p.2).aestronglyMeasurable).add ih
  have hmeas_pi : AEStronglyMeasurable (fun ω (i : n) (j : n) => M ω i j) μ := by
    refine (hsum_meas Finset.univ).congr (Filter.Eventually.of_forall fun ω => ?_)
    funext i' j'
    dsimp only
    have h1 : (∑ p : n × n, e p.1 p.2 (M ω p.1 p.2)) i' j' =
        ∑ p : n × n, e p.1 p.2 (M ω p.1 p.2) i' j' := by
      simp [Finset.sum_apply]
    rw [h1, Finset.sum_eq_single (i', j')]
    · simp [e]
    · intro p _ hp
      have hne : ¬(i' = p.1 ∧ j' = p.2) := fun h => hp (Prod.ext h.1.symm h.2.symm)
      simp [e, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmeas : AEStronglyMeasurable (fun ω => Holes.matTraceNorm (M ω)) μ :=
    continuous_matTraceNorm_pi.comp_aestronglyMeasurable hmeas_pi
  have hdom : Integrable (fun ω => Real.sqrt (Fintype.card n) *
      ∑ i : n, ∑ j : n, ‖M ω i j‖) μ :=
    (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hM i j).norm).const_mul _
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (matTraceNorm_nonneg _)]
  exact matTraceNorm_le_card_mul_sum_norm (M ω)

/-- Triangle / Jensen inequality for `Holes.matTraceNorm` of an entrywise matrix integral. -/
lemma matTraceNorm_matrixIntegral_le {Ω n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype n] [DecidableEq n] {M : Ω → Matrix n n ℂ}
    (hM : ∀ i j : n, Integrable (fun ω => M ω i j) μ) :
    Holes.matTraceNorm (matrixIntegral μ M) ≤ ∫ ω, Holes.matTraceNorm (M ω) ∂μ := by
  obtain ⟨U, hU1, _, htr⟩ := exists_polar_contraction' (matrixIntegral μ M)
  have hint_tr : ∀ i k : n, Integrable (fun ω => (U i k * M ω k i).re) μ := fun i k =>
    Complex.reCLM.integrable_comp ((hM k i).const_mul (U i k))
  have hint_sum : Integrable (fun ω => (U * M ω).trace.re) μ := by
    have h1 : Integrable (fun ω => ∑ i : n, ∑ k : n, (U i k * M ω k i).re) μ :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint_tr i k
    refine h1.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  have hlin : (U * matrixIntegral μ M).trace.re = ∫ ω, (U * M ω).trace.re ∂μ := by
    rw [Matrix.trace, Complex.re_sum]
    calc
      (∑ i : n, ((U * matrixIntegral μ M).diag i).re) =
          ∑ i : n, ∑ k : n, ∫ ω, (U i k * M ω k i).re ∂μ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [matrixIntegral, Matrix.of_apply]
        rw [← integral_const_mul]
        exact (Complex.reCLM.integral_comp_comm ((hM k i).const_mul (U i k))).symm
      _ = ∑ i : n, ∫ ω, (∑ k : n, (U i k * M ω k i).re) ∂μ :=
        Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun k _ => hint_tr i k).symm
      _ = ∫ ω, (∑ i : n, ∑ k : n, (U i k * M ω k i).re) ∂μ :=
        (integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint_tr i k).symm
      _ = ∫ ω, (U * M ω).trace.re ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  rw [← htr, hlin]
  exact integral_mono hint_sum (integrable_matTraceNorm_of_entries hM) fun ω =>
    re_trace_mul_le_matTraceNorm' U (M ω) hU1

/-- Coordinate block projection is contractive in `Holes.matTraceNorm`. -/
lemma matTraceNorm_block_le {d : Dim} {L : ℕ} [NeZero L] {B' B : Region d L}
    (hsub : B' ⊆ B) (A : Kernel d L) :
    Holes.matTraceNorm (Pair.block B' A) ≤ Holes.matTraceNorm (Pair.block B A) := by
  let D : Kernel d L := Matrix.diagonal fun i => if i.1 ∈ B' then (1 : ℂ) else 0
  have hDh : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : i.1 ∈ B' <;> simp [D, hi]
    · simp [D, Matrix.conjTranspose_apply, hij, eq_comm]
  have hDp : D * D = D := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; by_cases hi : i.1 ∈ B' <;> simp [hi]
  have h1D : (1 - D).PosSemidef := posSemidef_of_herm_idem hDh hDp
  have hblk : Pair.block B' A = D * Pair.block B A * D := by
    ext i j
    simp only [D, Pair.block, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
    by_cases hi' : i.1 ∈ B' <;> by_cases hj' : j.1 ∈ B'
    · simp [hi', hj', hsub hi', hsub hj']
    · simp [hi', hj']
    · simp [hi', hj']
    · simp [hi', hj']
  obtain ⟨U, hU1, _, htr⟩ := exists_polar_contraction' (Pair.block B' A)
  let V : Kernel d L := D * U * D
  have hV_tr : (U * Pair.block B' A).trace = (V * Pair.block B A).trace := by
    rw [hblk]
    calc
      (U * (D * Pair.block B A * D)).trace = ((U * (D * Pair.block B A)) * D).trace := by
        simp only [Matrix.mul_assoc]
      _ = (D * (U * (D * Pair.block B A))).trace := Matrix.trace_mul_comm _ _
      _ = (V * Pair.block B A).trace := by simp only [V, Matrix.mul_assoc]
  have hV_contr : (1 - V * Vᴴ).PosSemidef := by
    have hsplit : 1 - V * Vᴴ = (1 - D) + D * (1 - U * Uᴴ) * Dᴴ +
        (D * U) * (1 - D) * (D * U)ᴴ := by
      simp only [V, Matrix.conjTranspose_mul, hDh]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      have hDD : ∀ X : Kernel d L, D * (D * X) = D * X := fun X => by
        rw [← Matrix.mul_assoc, hDp]
      simp only [hDD, hDp]
      abel
    rw [hsplit]
    exact (h1D.add (hU1.mul_mul_conjTranspose_same D)).add
      (h1D.mul_mul_conjTranspose_same (D * U))
  rw [← htr, congrArg Complex.re hV_tr]
  exact re_trace_mul_le_matTraceNorm' V (Pair.block B A) hV_contr

end TraceNorm

/-! ## Section 2: Lattice lifts and `Pair.ballKernel` positivity and trace norm -/

section BallKernel

/-- A region `B` admits a common integer lattice lift if `windowCoord (x a - y a)`
equals `z x a - z y a` for all `x, y ∈ B` and all coordinates `a`. -/
def HasLatticeLift {d : Dim} {L : ℕ} (B : Region d L) : Prop :=
  ∃ z : Sites d L → Fin d.toNat → ℤ,
    ∀ x ∈ B, ∀ y ∈ B, ∀ a : Fin d.toNat, windowCoord (x a - y a) = z x a - z y a

lemma HasLatticeLift.mono {d : Dim} {L : ℕ} {B' B : Region d L}
    (hsub : B' ⊆ B) (hB : HasLatticeLift B) : HasLatticeLift B' := by
  obtain ⟨z, hz⟩ := hB
  exact ⟨z, fun x hx y hy a => hz x (hsub hx) y (hsub hy) a⟩

lemma cube_hasLatticeLift {d : Dim} {L : ℕ} [NeZero L] (a : Sites d L) {b : ℕ}
    (hb : 2 * b ≤ L) : HasLatticeLift (cube b a) := by
  refine ⟨fun x j => ((x j - a j).val : ℤ), fun x hx y hy j => ?_⟩
  have hxj : (x j - a j).val < b := (Finset.mem_filter.mp hx).2 j
  have hyj : (y j - a j).val < b := (Finset.mem_filter.mp hy).2 j
  let diff : ℤ := ((x j - a j).val : ℤ) - ((y j - a j).val : ℤ)
  have hcast : (diff : ZMod L) = x j - y j := by
    dsimp [diff]
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, sub_sub_sub_cancel_right]
  rw [← hcast]
  exact Sec7.windowCoord_eq_of_bounds (by omega) (by omega)

lemma Cells.large_hasLatticeLift {d : Dim} {L : ℕ} [NeZero L] {R w : ℝ}
    (K : Cells d L R w) (z : Sites d L) (hL : 80 * w * R ≤ (L : ℝ)) :
    HasLatticeLift (K.large z) := by
  classical
  let mOf (x : Sites d L) (j : Fin d.toNat) : ℤ :=
    if hx : x ∈ K.large z then Classical.choose ((Finset.mem_filter.mp hx).2 j) else 0
  refine ⟨mOf, fun x hx y hy j => ?_⟩
  have hmx := Classical.choose_spec ((Finset.mem_filter.mp hx).2 j)
  have hmy := Classical.choose_spec ((Finset.mem_filter.mp hy).2 j)
  have hzx : mOf x j = Classical.choose ((Finset.mem_filter.mp hx).2 j) := dite_eq_left hx
  have hzy : mOf y j = Classical.choose ((Finset.mem_filter.mp hy).2 j) := dite_eq_left hy
  rw [hzx, hzy]
  set mx := Classical.choose ((Finset.mem_filter.mp hx).2 j)
  set my := Classical.choose ((Finset.mem_filter.mp hy).2 j)
  have hcast : ((mx - my : ℤ) : ZMod L) = x j - y j := by
    rw [Int.cast_sub, hmx.1, hmy.1, sub_sub_sub_cancel_right]
  have hloR : -(L : ℝ) < 2 * ((mx - my : ℤ) : ℝ) := by
    push_cast; linarith [hmx.2.1, hmy.2.2, hL]
  have hhiR : 2 * ((mx - my : ℤ) : ℝ) < (L : ℝ) := by
    push_cast; linarith [hmx.2.2, hmy.2.1, hL]
  have hlo : -(L : ℤ) ≤ 2 * (mx - my) := le_of_lt (by exact_mod_cast hloR)
  have hhi : 2 * (mx - my) < (L : ℤ) := by exact_mod_cast hhiR
  rw [← hcast]
  exact Sec7.windowCoord_eq_of_bounds hlo hhi

private lemma fermiIntegrand_integrable' (d : Dim) (m : ℝ) (z : Fin d.toNat → ℝ) :
    Integrable (fun p : Mom d.toNat =>
      if ‖p‖ ^ 2 < m then Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * z j : ℝ) : ℂ)) else 0)
      (HubbardPlane.momMeasure d.toNat) := by
  have hs : MeasurableSet {p : Mom d.toNat | ‖p‖ ^ 2 < m} :=
    (isOpen_Iio.preimage (continuous_norm.pow 2)).measurableSet
  have hcont : Continuous fun p : Mom d.toNat =>
      Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * z j : ℝ) : ℂ)) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_finsetSum Finset.univ fun j _ =>
          ((EuclideanSpace.proj j).continuous).mul continuous_const)))
  have hmeas : AEStronglyMeasurable (fun p : Mom d.toNat =>
      if ‖p‖ ^ 2 < m then Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * z j : ℝ) : ℂ)) else 0)
      (HubbardPlane.momMeasure d.toNat) := by
    change AEStronglyMeasurable (Set.indicator {p : Mom d.toNat | ‖p‖ ^ 2 < m} _) _
    exact (hcont.measurable.indicator hs).aestronglyMeasurable
  let B := Metric.closedBall (0 : Mom d.toNat) (Real.sqrt (max m 0))
  have hBint : Integrable (B.indicator fun _ => (1 : ℝ)) (HubbardPlane.momMeasure d.toNat) := by
    have hvol : (volume : Measure (Mom d.toNat)) B < ⊤ :=
      (isCompact_closedBall (0 : Mom d.toNat) (Real.sqrt (max m 0))).measure_lt_top
    have h1 : IntegrableOn (fun _ : Mom d.toNat => (1 : ℝ)) B volume :=
      integrableOn_const hvol.ne
    exact (h1.integrable_indicator Metric.isClosed_closedBall.measurableSet).smul_measure
      ENNReal.ofReal_ne_top
  refine hBint.mono' hmeas (Filter.Eventually.of_forall fun p => ?_)
  by_cases hp : ‖p‖ ^ 2 < m
  · simp only [hp, ↓reduceIte, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, Real.exp_zero]
    have hmem : p ∈ B := by
      rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg p)]
      exact Real.sqrt_le_sqrt (le_trans hp.le (le_max_left _ _))
    rw [Set.indicator_of_mem hmem]
  · simp only [hp, ↓reduceIte, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) p

/-- Scalar Fermi ball matrix on `Sites d L` localized to `B`. -/
def scalarBallMatrix (d : Dim) (L : ℕ) [NeZero L] (R : ℝ) (B : Region d L) :
    Matrix (Sites d L) (Sites d L) ℂ :=
  Matrix.of fun x y =>
    if x ∈ B ∧ y ∈ B then
      fermiKernel d (kappaConst d) (fun a => (windowCoord (x a - y a) : ℝ) / R) /
        (R : ℂ) ^ d.toNat
    else 0

lemma scalarBallMatrix_posSemidef {d : Dim} {L : ℕ} [NeZero L] {R : ℝ} {B : Region d L}
    (hB : HasLatticeLift B) (hR : 0 < R) :
    (scalarBallMatrix d L R B).PosSemidef := by
  obtain ⟨z, hz⟩ := hB
  let u : Sites d L → Fin d.toNat → ℝ := fun x a => (z x a : ℝ) / R
  have hker_eq : ∀ x ∈ B, ∀ y ∈ B,
      (fun a : Fin d.toNat => (windowCoord (x a - y a) : ℝ) / R) =
        fun a => u x a - u y a := by
    intro x hx y hy
    funext a
    rw [hz x hx y hy a, Int.cast_sub, sub_div]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext x y
    simp only [scalarBallMatrix, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hxy : y ∈ B ∧ x ∈ B
    · rw [ite_eq_left hxy, ite_eq_left ⟨hxy.2, hxy.1⟩,
        hker_eq y hxy.1 x hxy.2, hker_eq x hxy.2 y hxy.1]
      have hR_real : star ((R : ℂ) ^ d.toNat) = (R : ℂ) ^ d.toNat := by
        rw [star_pow, RCLike.star_def, Complex.conj_ofReal]
      rw [star_div₀, hR_real]
      congr 1
      unfold fermiKernel
      rw [Complex.star_def, ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      by_cases hp : ‖p‖ ^ 2 < kappaConst d
      · simp only [hp, ↓reduceIte, ← Complex.exp_conj]
        congr 1
        have hneg : (∑ j : Fin d.toNat, p j * (u y j - u x j) : ℝ) =
            -(∑ j : Fin d.toNat, p j * (u x j - u y j)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hneg]
        simp [Complex.conj_I]
      · simp [hp]
    · have hyx : ¬(x ∈ B ∧ y ∈ B) := fun h => hxy ⟨h.2, h.1⟩
      simp [hxy, hyx]
  · intro c
    let cB : Sites d L → ℂ := fun x => if x ∈ B then c x else 0
    have hquad : star c ⬝ᵥ scalarBallMatrix d L R B *ᵥ c =
        (((R ^ d.toNat)⁻¹ : ℝ) : ℂ) *
          ∑ x : Sites d L, ∑ y : Sites d L,
            star (cB x) * cB y *
              fermiKernel d (kappaConst d) (fun a => u x a - u y a) := by
      simp only [dotProduct, Matrix.mulVec, scalarBallMatrix, Matrix.of_apply, Pi.star_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : x ∈ B ∧ y ∈ B
      · simp only [cB, hxy.1, hxy.2, and_self, ↓reduceIte, hker_eq x hxy.1 y hxy.2]
        push_cast
        rw [div_eq_mul_inv]
        ring
      · rcases not_and_or.mp hxy with hx | hy
        · simp [cB, hx]
        · simp [cB, hy]
    have hterm : ∀ x y : Sites d L,
        star (cB x) * cB y * fermiKernel d (kappaConst d) (fun a => u x a - u y a) =
          ∫ p : Mom d.toNat,
            (if ‖p‖ ^ 2 < kappaConst d then
              star (cB x) * cB y *
                Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * (u x j - u y j) : ℝ) : ℂ))
            else 0) ∂(HubbardPlane.momMeasure d.toNat) := fun x y => by
      unfold fermiKernel
      rw [← integral_const_mul]
      congr 1; funext p; split_ifs <;> ring
    have hint : ∀ x y : Sites d L,
        Integrable (fun p : Mom d.toNat =>
          if ‖p‖ ^ 2 < kappaConst d then
            star (cB x) * cB y *
              Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * (u x j - u y j) : ℝ) : ℂ))
          else 0) (HubbardPlane.momMeasure d.toNat) := fun x y => by
      refine ((fermiIntegrand_integrable' d (kappaConst d)
        (fun a => u x a - u y a)).const_mul (star (cB x) * cB y)).congr
        (Filter.Eventually.of_forall fun p => ?_)
      dsimp only; split_ifs <;> simp
    have hsum_int :
        (∑ x : Sites d L, ∑ y : Sites d L,
          star (cB x) * cB y * fermiKernel d (kappaConst d) (fun a => u x a - u y a)) =
        ((∫ p : Mom d.toNat,
          (if ‖p‖ ^ 2 < kappaConst d then
            ‖∑ y : Sites d L, cB y *
              Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, p j * u y j : ℝ) : ℂ)))‖ ^ 2
          else 0) ∂(HubbardPlane.momMeasure d.toNat) : ℝ) : ℂ) := by
      calc
        _ = ∑ x : Sites d L, ∫ p : Mom d.toNat,
              (∑ y : Sites d L,
                if ‖p‖ ^ 2 < kappaConst d then
                  star (cB x) * cB y *
                    Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * (u x j - u y j) : ℝ) : ℂ))
                else 0) ∂(HubbardPlane.momMeasure d.toNat) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp_rw [hterm x]
          exact (integral_finsetSum _ fun y _ => hint x y).symm
        _ = ∫ p : Mom d.toNat,
              (∑ x : Sites d L, ∑ y : Sites d L,
                if ‖p‖ ^ 2 < kappaConst d then
                  star (cB x) * cB y *
                    Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * (u x j - u y j) : ℝ) : ℂ))
                else 0) ∂(HubbardPlane.momMeasure d.toNat) :=
          (integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hint x y).symm
        _ = _ := by
          refine (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)).trans
            integral_ofReal
          by_cases hp : ‖p‖ ^ 2 < kappaConst d
          · simp only [hp, ↓reduceIte]
            let S : ℂ := ∑ y : Sites d L,
              cB y * Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, p j * u y j : ℝ) : ℂ)))
            have hns : star S * S = ((‖S‖ ^ 2 : ℝ) : ℂ) := by
              rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                Complex.ofReal_pow]
            have hst : star S = ∑ x : Sites d L,
                star (cB x) *
                  Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * u x j : ℝ) : ℂ)) := by
              simp only [S, map_sum, map_mul, Complex.star_def, ← Complex.exp_conj]
              refine Finset.sum_congr rfl fun x _ => ?_
              congr 2; simp [Complex.conj_I]
            have hprod :
                (∑ x : Sites d L, ∑ y : Sites d L,
                  star (cB x) * cB y *
                    Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * (u x j - u y j) : ℝ) : ℂ))) =
                star S * S := by
              rw [hst, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => ?_
              dsimp only [S]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              have hsub : (∑ j : Fin d.toNat, p j * (u x j - u y j) : ℝ) =
                  (∑ j : Fin d.toNat, p j * u x j) - (∑ j : Fin d.toNat, p j * u y j) := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun j _ => by ring
              rw [hsub, Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add]
              ring
            exact hprod.trans hns
          · simp [hp]
    let val : ℝ := (R ^ d.toNat)⁻¹ * ∫ p : Mom d.toNat,
        (if ‖p‖ ^ 2 < kappaConst d then
          ‖∑ y : Sites d L, cB y *
            Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, p j * u y j : ℝ) : ℂ)))‖ ^ 2
        else 0) ∂(HubbardPlane.momMeasure d.toNat)
    have hval_eq : star c ⬝ᵥ scalarBallMatrix d L R B *ᵥ c = (val : ℂ) := by
      rw [hquad, hsum_int, ← Complex.ofReal_mul]
    have hval_nn : 0 ≤ val :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg hR.le _))
        (integral_nonneg fun p => by split_ifs <;> positivity)
    rw [hval_eq]
    exact Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; exact hval_nn, Complex.ofReal_im val⟩

lemma scalarBallMatrix_trace {d : Dim} {L : ℕ} [NeZero L] (R : ℝ) (B : Region d L) :
    (scalarBallMatrix d L R B).trace.re = rhoStarConst d * vol d R B := by
  have hw0 : windowCoord (0 : ZMod L) = 0 := by simp [windowCoord, NeZero.pos L]
  rw [Matrix.trace, Complex.re_sum]
  have hdiag : ∀ x : Sites d L,
      ((scalarBallMatrix d L R B).diag x).re =
        if x ∈ B then rhoStarConst d / R ^ d.toNat else 0 := fun x => by
    simp only [Matrix.diag_apply, scalarBallMatrix, Matrix.of_apply, and_self]
    by_cases hx : x ∈ B
    · simp only [hx, ↓reduceIte]
      have hz0 : (fun a : Fin d.toNat => (windowCoord (x a - x a) : ℝ) / R) = 0 := by
        funext a; simp [hw0]
      rw [hz0, Sec7Palm.fermiKernel_zero_eq_rhoStar d]
      have hc : (((rhoStarConst d : ℝ) : ℂ) / (R : ℂ) ^ d.toNat) =
          (((rhoStarConst d / R ^ d.toNat : ℝ)) : ℂ) := by push_cast; rfl
      rw [hc, Complex.ofReal_re]
    · simp [hx]
  simp_rw [hdiag]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, vol]
  ring

private def spinBallFactor {d : Dim} {L : ℕ}
    (S : Matrix (Sites d L) (Sites d L) ℂ) (ψ : Spinor) :
    Matrix (Orb d L) (Sites d L) ℂ :=
  Matrix.of fun i z => ψ i.2 * S i.1 z

private lemma spinBallFactor_mul_conjTranspose {d : Dim} {L : ℕ} [NeZero L] {R : ℝ}
    {B : Region d L} {S : Matrix (Sites d L) (Sites d L) ℂ}
    (hSh : Sᴴ = S) (hSS : S * S = scalarBallMatrix d L R B) (ψ φ : Spinor) :
    spinBallFactor S ψ * (spinBallFactor S φ)ᴴ =
      Matrix.of fun i j => (ψ i.2 * star (φ j.2)) * scalarBallMatrix d L R B i.1 j.1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply]
  have hsum : (∑ z : Sites d L, spinBallFactor S ψ i z * (spinBallFactor S φ)ᴴ z j) =
      (ψ i.2 * star (φ j.2)) * (S * Sᴴ) i.1 j.1 := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [spinBallFactor, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul']
    ring
  rw [hsum, hSh, hSS]

private lemma matHSSq_spinBallFactor {d : Dim} {L : ℕ} [NeZero L] {R : ℝ}
    {B : Region d L} {S : Matrix (Sites d L) (Sites d L) ℂ}
    (hSh : Sᴴ = S) (hSS : S * S = scalarBallMatrix d L R B) (ψ : Spinor) :
    Holes.matHSSq (spinBallFactor S ψ) =
      (∑ i : Fin 2, ‖ψ i‖ ^ 2) * (rhoStarConst d * vol d R B) := by
  unfold Holes.matHSSq
  rw [Fintype.sum_prod_type]
  have hS_sq : (∑ x : Sites d L, ∑ z : Sites d L, ‖S x z‖ ^ 2) =
      (scalarBallMatrix d L R B).trace.re := by
    have h1 : (scalarBallMatrix d L R B).trace.re =
        ∑ x : Sites d L, ∑ z : Sites d L, ‖S z x‖ ^ 2 := by
      have hSSh : scalarBallMatrix d L R B = Sᴴ * S := by rw [hSh, hSS]
      rw [hSSh, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change ((Sᴴ * S) x x).re = _
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hentry : Sᴴ x z * S z x = ((‖S z x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      rw [hentry, Complex.ofReal_re]
    rw [h1, Finset.sum_comm]
  calc
    (∑ x : Sites d L, ∑ i : Fin 2, ∑ z : Sites d L, ‖spinBallFactor S ψ (x, i) z‖ ^ 2) =
        (∑ i : Fin 2, ‖ψ i‖ ^ 2) * (∑ x : Sites d L, ∑ z : Sites d L, ‖S x z‖ ^ 2) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp [spinBallFactor, mul_pow]
    _ = (∑ i : Fin 2, ‖ψ i‖ ^ 2) * (rhoStarConst d * vol d R B) := by
      rw [hS_sq, scalarBallMatrix_trace R B]

/-- `Pair.block B (Pair.ballKernel d L R χ)` is positive semidefinite on any lifted box `B`. -/
theorem block_ballKernel_posSemidef {d : Dim} {L : ℕ} [NeZero L] {R : ℝ}
    {B : Region d L} (hB : HasLatticeLift B) (hR : 0 < R) (χ : Spinor) :
    (Pair.block B (Pair.ballKernel d L R χ)).PosSemidef := by
  obtain ⟨S, hSh, hSS⟩ := posSemidef_exists_herm_sqrt' (scalarBallMatrix_posSemidef hB hR)
  have heq : Pair.block B (Pair.ballKernel d L R χ) =
      spinBallFactor S χ * (spinBallFactor S χ)ᴴ := by
    rw [spinBallFactor_mul_conjTranspose hSh hSS]
    ext i j
    simp only [Pair.block, Pair.ballKernel, scalarBallMatrix, rankOneProj, Matrix.of_apply]
    by_cases hij : i.1 ∈ B ∧ j.1 ∈ B
    · simp [hij, mul_div_assoc]
    · simp [hij]
  rw [heq]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Exact trace of `Pair.block B (Pair.ballKernel d L R χ)` for a unit spinor `χ`. -/
theorem block_ballKernel_trace {d : Dim} {L : ℕ} [NeZero L] (R : ℝ)
    (B : Region d L) {χ : Spinor} (hχ : ∑ i, ‖χ i‖ ^ 2 = 1) :
    (Pair.block B (Pair.ballKernel d L R χ)).trace.re = rhoStarConst d * vol d R B := by
  let A := Pair.block B (Pair.ballKernel d L R χ)
  have htr_expand : A.trace.re = ∑ x : Sites d L, ∑ i : Fin 2, (A (x, i) (x, i)).re := by
    rw [Matrix.trace, Complex.re_sum]
    change (∑ p : Sites d L × Fin 2, (A p p).re) = _
    rw [Fintype.sum_prod_type]
  have htr : A.trace.re =
      (∑ i : Fin 2, ‖χ i‖ ^ 2) * (scalarBallMatrix d L R B).trace.re := by
    rw [htr_expand, Matrix.trace, Complex.re_sum, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A, Matrix.diag_apply, Pair.block, Pair.ballKernel, scalarBallMatrix, rankOneProj,
      Matrix.of_apply, and_self]
    by_cases hx : x ∈ B
    · rw [ite_eq_left hx, ite_eq_left hx]
      have hreal : χ i * star (χ i) = ((‖χ i‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      rw [hreal, mul_div_assoc, Complex.re_ofReal_mul]
    · simp [hx]
  rw [htr, hχ, one_mul, scalarBallMatrix_trace R B]

/-- Exact trace norm `‖block B (ballKernel d L R χ)‖₁ = ρ_* vol(B)` on any lifted box `B`. -/
theorem matTraceNorm_block_ballKernel {d : Dim} {L : ℕ} [NeZero L] {R : ℝ}
    {B : Region d L} (hB : HasLatticeLift B) (hR : 0 < R)
    {χ : Spinor} (hχ : ∑ i, ‖χ i‖ ^ 2 = 1) :
    Holes.matTraceNorm (Pair.block B (Pair.ballKernel d L R χ)) =
      rhoStarConst d * vol d R B := by
  rw [Holes.matTraceNorm_of_posSemidef (block_ballKernel_posSemidef hB hR χ),
    block_ballKernel_trace R B hχ]

/-- Trace-norm Lipschitz sensitivity of `Pair.ballKernel` with respect to the Bloch direction. -/
theorem matTraceNorm_block_ballKernel_sub_le {d : Dim} {L : ℕ} [NeZero L] {R : ℝ}
    {B : Region d L} (hB : HasLatticeLift B) (hR : 0 < R)
    {χ₁ χ₂ : Spinor} (hχ₁ : ∑ i, ‖χ₁ i‖ ^ 2 = 1) (hχ₂ : ∑ i, ‖χ₂ i‖ ^ 2 = 1) :
    Holes.matTraceNorm (Pair.block B (Pair.ballKernel d L R χ₁ - Pair.ballKernel d L R χ₂)) ≤
      Real.sqrt 2 * Real.sqrt (∑ j : Fin 3, (blochVec χ₁ j - blochVec χ₂ j) ^ 2) *
        (rhoStarConst d * vol d R B) := by
  obtain ⟨u, v, hu, _, _, huv, h1v⟩ := Holes.gauge_phase_bound χ₂ χ₁ hχ₂ hχ₁
  obtain ⟨S, hSh, hSS⟩ := posSemidef_exists_herm_sqrt' (scalarBallMatrix_posSemidef hB hR)
  let ψ : Spinor := u • χ₁
  have hψ_unit : ∑ i : Fin 2, ‖ψ i‖ ^ 2 = 1 := by
    simp only [ψ, Pi.smul_apply, smul_eq_mul, norm_mul, hu, one_mul, hχ₁]
  have hψ_proj : rankOneProj ψ = rankOneProj χ₁ := by
    ext i j
    have huu : u * star u = 1 := by
      rw [mul_comm, RCLike.star_def, Complex.conj_mul', hu]
      norm_num
    simp only [ψ, rankOneProj, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, star_mul']
    calc
      (u * χ₁ i) * (star u * star (χ₁ j)) = (u * star u) * (χ₁ i * star (χ₁ j)) := by ring
      _ = χ₁ i * star (χ₁ j) := by rw [huu, one_mul]
  have hdiff_sq : (∑ i : Fin 2, ‖(ψ - χ₂) i‖ ^ 2) = 2 * (1 - v) := by
    have hip : (star χ₂ ⬝ᵥ ψ).re = v := by
      have h1 : star χ₂ ⬝ᵥ ψ = u * (star χ₂ ⬝ᵥ χ₁) := by
        simp only [ψ, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]; ring
      rw [h1, huv, Complex.ofReal_re]
    have hre : ∀ z w : ℂ, ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (star w * z).re := fun z w => by
      simp only [Complex.sq_norm, Complex.normSq_apply, RCLike.star_def, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    calc
      (∑ i : Fin 2, ‖(ψ - χ₂) i‖ ^ 2) =
          (∑ i : Fin 2, ‖ψ i‖ ^ 2) + (∑ i : Fin 2, ‖χ₂ i‖ ^ 2) - 2 * (star χ₂ ⬝ᵥ ψ).re := by
        simp only [Fin.sum_univ_two, Pi.sub_apply, hre, dotProduct, Pi.star_apply, Complex.add_re]
        ring
      _ = 2 * (1 - v) := by rw [hψ_unit, hχ₂, hip]; ring
  have hdecomp : Pair.block B (Pair.ballKernel d L R χ₁ - Pair.ballKernel d L R χ₂) =
      spinBallFactor S (ψ - χ₂) * (spinBallFactor S ψ)ᴴ +
        spinBallFactor S χ₂ * (spinBallFactor S (ψ - χ₂))ᴴ := by
    rw [spinBallFactor_mul_conjTranspose hSh hSS, spinBallFactor_mul_conjTranspose hSh hSS]
    ext i j
    have hproj_sub : rankOneProj χ₁ i.2 j.2 - rankOneProj χ₂ i.2 j.2 =
        (ψ - χ₂) i.2 * star (ψ j.2) + χ₂ i.2 * star ((ψ - χ₂) j.2) := by
      rw [← hψ_proj]
      simp only [rankOneProj, Matrix.of_apply, Pi.sub_apply, star_sub]
      ring
    simp only [Pair.block, Pair.ballKernel, scalarBallMatrix, Matrix.sub_apply, Matrix.add_apply,
      Matrix.of_apply]
    by_cases hij : i.1 ∈ B ∧ j.1 ∈ B
    · simp only [hij, and_self, ↓reduceIte]
      rw [← sub_div, ← sub_mul, hproj_sub]
      ring
    · simp [hij]
  let M : ℝ := rhoStarConst d * vol d R B
  have hM_nn : 0 ≤ M := by
    have := Sec1.rhoStarConst_pos d
    dsimp [M, vol]; positivity
  have hHS_ψ : Holes.matHS (spinBallFactor S ψ) = Real.sqrt M := by
    unfold Holes.matHS
    rw [matHSSq_spinBallFactor hSh hSS ψ, hψ_unit, one_mul]
  have hHS_χ₂ : Holes.matHS (spinBallFactor S χ₂) = Real.sqrt M := by
    unfold Holes.matHS
    rw [matHSSq_spinBallFactor hSh hSS χ₂, hχ₂, one_mul]
  have hHS_diff : Holes.matHS (spinBallFactor S (ψ - χ₂)) =
      Real.sqrt (2 * (1 - v)) * Real.sqrt M := by
    unfold Holes.matHS
    rw [matHSSq_spinBallFactor hSh hSS (ψ - χ₂), hdiff_sq,
      Real.sqrt_mul (by linarith [show ∑ i : Fin 2, ‖(ψ - χ₂) i‖ ^ 2 ≥ 0 from
        Finset.sum_nonneg fun _ _ => sq_nonneg _])]
  rw [hdecomp]
  calc
    Holes.matTraceNorm (spinBallFactor S (ψ - χ₂) * (spinBallFactor S ψ)ᴴ +
        spinBallFactor S χ₂ * (spinBallFactor S (ψ - χ₂))ᴴ)
      ≤ Holes.matTraceNorm (spinBallFactor S (ψ - χ₂) * (spinBallFactor S ψ)ᴴ) +
          Holes.matTraceNorm (spinBallFactor S χ₂ * (spinBallFactor S (ψ - χ₂))ᴴ) :=
        Holes.matTraceNorm_add_le _ _
    _ ≤ Holes.matHS (spinBallFactor S (ψ - χ₂)) * Holes.matHS (spinBallFactor S ψ)ᴴ +
          Holes.matHS (spinBallFactor S χ₂) * Holes.matHS (spinBallFactor S (ψ - χ₂))ᴴ :=
        add_le_add (Holes.matTraceNorm_mul_le_hs _ _) (Holes.matTraceNorm_mul_le_hs _ _)
    _ = 2 * Real.sqrt (2 * (1 - v)) * M := by
        rw [matHS_conjTranspose', matHS_conjTranspose', hHS_ψ, hHS_χ₂, hHS_diff]
        have hsq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM_nn
        calc
          Real.sqrt (2 * (1 - v)) * Real.sqrt M * Real.sqrt M +
              Real.sqrt M * (Real.sqrt (2 * (1 - v)) * Real.sqrt M) =
            2 * Real.sqrt (2 * (1 - v)) * (Real.sqrt M * Real.sqrt M) := by ring
          _ = 2 * Real.sqrt (2 * (1 - v)) * M := by rw [hsq]
    _ ≤ Real.sqrt 2 * Real.sqrt (∑ j : Fin 3, (blochVec χ₁ j - blochVec χ₂ j) ^ 2) * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM_nn
        have h4 : (2 * Real.sqrt (2 * (1 - v))) ^ 2 ≤
            (Real.sqrt 2 * Real.sqrt (∑ j : Fin 3, (blochVec χ₁ j - blochVec χ₂ j) ^ 2)) ^ 2 := by
          have hnn1 : 0 ≤ 2 * (1 - v) := by
            rw [← hdiff_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hnn2 : 0 ≤ ∑ j : Fin 3, (blochVec χ₁ j - blochVec χ₂ j) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          rw [mul_pow, mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
            Real.sq_sqrt hnn2]
          linarith
        exact le_of_sq_le_sq h4 (by positivity)

end BallKernel

/-! ## Section 3: Cell types on `Pair`, `E`-localized cell types, and Section 4.3 truncation -/

namespace Pair

section CellTypes

variable {d : Dim} {L : ℕ} [NeZero L] (p : Pair d L)

/-- `E`-full cell predicate of Section 12.2 on `B' = B ∩ E`. -/
def eFull (R η' : ℝ) (E B : Region d L) : Prop :=
  ∃ χ : Spinor, (∑ i, ‖χ i‖ ^ 2) = 1 ∧
    (∑ x ∈ B ∩ E, ∑ j : Fin 3, (blochVec (p.χ x) j - blochVec χ j) ^ 2) / R ^ d.toNat ≤ η' ∧
    Holes.matTraceNorm (block (d := d) (B ∩ E) (p.Γ - ballKernel d L R χ)) ≤ η'

/-- `E`-empty cell predicate of Section 12.2 on `B' = B ∩ E`. -/
def eEmpty (η' : ℝ) (E B : Region d L) : Prop :=
  p.localTrace (B ∩ E) ≤ η'

/-- `E`-bad cell predicate of Section 12.2 on `B' = B ∩ E`. -/
def eBad (R η' : ℝ) (E B : Region d L) : Prop :=
  ¬p.eFull R η' E B ∧ ¬p.eEmpty η' E B

/-- When `B ∩ E ⊆ p.Ω` (in particular when `p` is localized to `p.Ω = E`) and `0 ≤ η'`,
`p.eFull R η' E B` is equivalent to `p.full R η' (B ∩ E)` from `WeakExchange.OneBody`. -/
lemma eFull_iff_full {R η' : ℝ} {E B : Region d L}
    (hΩ : B ∩ E ⊆ p.Ω) (hη' : 0 ≤ η') :
    p.eFull R η' E B ↔ p.full R η' (B ∩ E) := by
  unfold eFull full
  have hemp : (B ∩ E) \ p.Ω = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hΩ
  simp [hemp, hη']

lemma diag_re_nonneg (x : Sites d L) (i : Fin 2) : 0 ≤ (p.Γ (x, i) (x, i)).re :=
  (Complex.nonneg_iff.mp (p.positive.diag_nonneg (i := (x, i)))).1

lemma localTrace_add_sdiff (B Ω : Region d L) :
    p.localTrace (B ∩ Ω) + p.localTrace (B \ Ω) = p.localTrace B := by
  unfold localTrace
  have hd : Disjoint (B ∩ Ω) (B \ Ω) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hu : B ∩ Ω ∪ B \ Ω = B := by
    ext x; by_cases hx : x ∈ Ω <;> simp [hx]
  rw [← Finset.sum_union hd, hu]

lemma localTrace_eq_re_trace_block (Y : Region d L) :
    p.localTrace Y = (block (d := d) Y p.Γ).trace.re := by
  let A := block (d := d) Y p.Γ
  have h1 : A.trace.re = ∑ x : Sites d L, ∑ i : Fin 2, (A (x, i) (x, i)).re := by
    rw [Matrix.trace, Complex.re_sum]
    change (∑ q : Sites d L × Fin 2, (A q q).re) = _
    rw [Fintype.sum_prod_type]
  rw [h1]
  have h2 : ∀ x : Sites d L,
      (∑ i : Fin 2, (A (x, i) (x, i)).re) =
        if x ∈ Y then ∑ i : Fin 2, (p.Γ (x, i) (x, i)).re else 0 := fun x => by
    by_cases hx : x ∈ Y <;> simp [A, block, hx]
  simp_rw [h2]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  rfl

lemma block_posSemidef (Y : Region d L) : (block (d := d) Y p.Γ).PosSemidef := by
  let D : Kernel d L := Matrix.diagonal fun i => if i.1 ∈ Y then (1 : ℂ) else 0
  have hDh : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : i.1 ∈ Y <;> simp [D, hi]
    · simp [D, Matrix.conjTranspose_apply, hij, eq_comm]
  have heq : block (d := d) Y p.Γ = D * p.Γ * Dᴴ := by
    rw [hDh]
    ext i j
    simp only [D, block, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
    by_cases hi : i.1 ∈ Y <;> by_cases hj : j.1 ∈ Y <;> simp [hi, hj]
  rw [heq]
  exact p.positive.mul_mul_conjTranspose_same D

lemma matTraceNorm_block_gamma (Y : Region d L) :
    Holes.matTraceNorm (block (d := d) Y p.Γ) = p.localTrace Y := by
  rw [Holes.matTraceNorm_of_posSemidef (p.block_posSemidef Y), p.localTrace_eq_re_trace_block]

/-- On every non-bad (full or empty) cell, `localTrace B ≤ ρ_* vol(B) + 1` when `η ≤ 1`. -/
lemma localTrace_le_of_not_badAt {Ω B : Region d L} {R η : ℝ}
    (hR : 0 < R) (hη : η ≤ 1)
    (hnb : ¬p.badAt Ω R η B) :
    p.localTrace B ≤ rhoStarConst d * vol d R B + 1 := by
  have hfe : p.fullAt Ω R η B ∨ p.emptyAt Ω R η B := by
    unfold badAt at hnb; tauto
  have hρ_nn : 0 ≤ rhoStarConst d * vol d R B := by
    have := Sec1.rhoStarConst_pos d
    unfold vol; positivity
  rcases hfe with ⟨_, χ, hχ, _, htn⟩ | ⟨_, htr⟩
  · have hdiff : (block (d := d) B (p.Γ - ballKernel d L R χ)).trace.re =
        p.localTrace B - rhoStarConst d * vol d R B := by
      have hsub : block (d := d) B (p.Γ - ballKernel d L R χ) =
          block (d := d) B p.Γ - block (d := d) B (ballKernel d L R χ) := by
        ext i j; simp only [block, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp
      rw [hsub, Matrix.trace_sub, Complex.sub_re, ← p.localTrace_eq_re_trace_block,
        block_ballKernel_trace R B hχ]
    have habs := (abs_le.mp ((abs_re_trace_le_matTraceNorm _).trans htn)).2
    rw [hdiff] at habs
    linarith
  · linarith

/-- An `E`-full cell cannot also be `E`-empty when `vol(B ∩ E) ≥ 1` and `2 η' < ρ_*`. -/
theorem not_eFull_and_eEmpty {R η' : ℝ} {E B : Region d L}
    (hvol : 1 ≤ vol d R (B ∩ E)) (hη' : 2 * η' < rhoStarConst d) :
    ¬(p.eFull R η' E B ∧ p.eEmpty η' E B) := by
  rintro ⟨⟨χ, hχ, _, htn⟩, hemp⟩
  unfold eEmpty at hemp
  have hsub : block (d := d) (B ∩ E) (p.Γ - ballKernel d L R χ) =
      block (d := d) (B ∩ E) p.Γ - block (d := d) (B ∩ E) (ballKernel d L R χ) := by
    ext i j; simp only [block, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp
  have htr_diff : (block (d := d) (B ∩ E) (p.Γ - ballKernel d L R χ)).trace.re =
      p.localTrace (B ∩ E) - rhoStarConst d * vol d R (B ∩ E) := by
    rw [hsub, Matrix.trace_sub, Complex.sub_re, ← p.localTrace_eq_re_trace_block,
      block_ballKernel_trace R (B ∩ E) hχ]
  have hlo := (abs_le.mp ((abs_re_trace_le_matTraceNorm _).trans htn)).1
  rw [htr_diff] at hlo
  have hρ := Sec1.rhoStarConst_pos d
  have hv : rhoStarConst d ≤ rhoStarConst d * vol d R (B ∩ E) :=
    le_mul_of_one_le_right hρ.le hvol
  linarith

/-- Two cells whose `E`-enlarged regions intersect in rescaled volume at least `1` cannot
simultaneously have one `E`-full and the other `E`-empty (Section 12.2, lines 955--957). -/
theorem not_eFull_and_eEmpty_of_inter {R η' : ℝ} {E B₁ B₂ : Region d L}
    (hvol : 1 ≤ vol d R (B₁ ∩ B₂ ∩ E)) (hη' : 2 * η' < rhoStarConst d) :
    ¬(p.eFull R η' E B₁ ∧ p.eEmpty η' E B₂) := by
  rintro ⟨⟨χ, hχ, _, htn⟩, hemp⟩
  unfold eEmpty at hemp
  let B₁₂ := B₁ ∩ B₂ ∩ E
  have hsub₁ : B₁₂ ⊆ B₁ ∩ E := fun x hx => by
    simp only [B₁₂, Finset.mem_inter] at hx ⊢; exact ⟨hx.1.1, hx.2⟩
  have hsub₂ : B₁₂ ⊆ B₂ ∩ E := fun x hx => by
    simp only [B₁₂, Finset.mem_inter] at hx ⊢; exact ⟨hx.1.2, hx.2⟩
  have htn₁₂ : Holes.matTraceNorm (block (d := d) B₁₂ (p.Γ - ballKernel d L R χ)) ≤ η' :=
    (matTraceNorm_block_le hsub₁ _).trans htn
  have htr₁₂ : p.localTrace B₁₂ ≤ η' := (p.localTrace_mono hsub₂).trans hemp
  have hsub : block (d := d) B₁₂ (p.Γ - ballKernel d L R χ) =
      block (d := d) B₁₂ p.Γ - block (d := d) B₁₂ (ballKernel d L R χ) := by
    ext i j; simp only [block, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp
  have htr_diff : (block (d := d) B₁₂ (p.Γ - ballKernel d L R χ)).trace.re =
      p.localTrace B₁₂ - rhoStarConst d * vol d R B₁₂ := by
    rw [hsub, Matrix.trace_sub, Complex.sub_re, ← p.localTrace_eq_re_trace_block,
      block_ballKernel_trace R B₁₂ hχ]
  have hlo := (abs_le.mp ((abs_re_trace_le_matTraceNorm _).trans htn₁₂)).1
  rw [htr_diff] at hlo
  have hρ := Sec1.rhoStarConst_pos d
  have hv : rhoStarConst d ≤ rhoStarConst d * vol d R B₁₂ :=
    le_mul_of_one_le_right hρ.le hvol
  linarith

/-- Support restriction of a `Pair` to `Ω`, producing `1_Ω Γ 1_Ω` as a `Pair` (Section 4.3). -/
def restrictSupport (Ω : Region d L) : Pair d L :=
  p.truncate (fun x => if x ∈ Ω then (1 : ℝ) else 0) (fun x => by
    by_cases hx : x ∈ Ω <;> simp [hx])

lemma restrictSupport_Ω {Ω : Region d L} (hΩ : Ω ⊆ p.Ω) :
    (p.restrictSupport Ω).Ω = Ω := by
  ext x
  simp only [restrictSupport, truncate, Finset.mem_filter]
  by_cases hx : x ∈ Ω
  · simp [hx, hΩ hx]
  · simp [hx]

lemma restrictSupport_χ (Ω : Region d L) :
    (p.restrictSupport Ω).χ = p.χ := rfl

lemma restrictSupport_Γ (Ω : Region d L) :
    (p.restrictSupport Ω).Γ = block (d := d) Ω p.Γ := by
  ext i j
  rw [restrictSupport, p.truncate_kernel]
  simp only [block, Matrix.of_apply]
  by_cases hi : i.1 ∈ Ω <;> by_cases hj : j.1 ∈ Ω <;> simp [hi, hj]

lemma restrictSupport_localTrace (Ω B : Region d L) :
    (p.restrictSupport Ω).localTrace B = p.localTrace (B ∩ Ω) := by
  unfold localTrace
  rw [p.restrictSupport_Γ Ω]
  have h1 : ∀ x : Sites d L,
      (∑ i : Fin 2, (block (d := d) Ω p.Γ (x, i) (x, i)).re) =
        if x ∈ Ω then ∑ i : Fin 2, (p.Γ (x, i) (x, i)).re else 0 := fun x => by
    by_cases hx : x ∈ Ω <;> simp [block, hx]
  simp_rw [h1]
  rw [Finset.sum_ite_mem]

/-- Trace-norm bound `‖1_B (Γ - 1_Ω Γ 1_Ω) 1_B‖₁ ≤ 2 √(Tr 1_B Γ) √(Tr 1_{B \ Ω} Γ) + Tr 1_{B \ Ω} Γ`
of Section 4.3 (line 458). -/
theorem matTraceNorm_sub_restrictSupport_le (Ω B : Region d L) :
    let t := p.localTrace (B \ Ω)
    Holes.matTraceNorm (block (d := d) B (p.Γ - (p.restrictSupport Ω).Γ)) ≤
      2 * Real.sqrt (p.localTrace B) * Real.sqrt t + t := by
  intro t
  let S : Finset (Orb d L) := (Finset.univ : Finset (Orb d L)).filter fun i => i.1 ∈ Ω
  let A := block (d := d) B p.Γ
  have hbound := Holes.traceNorm_sub_restrict_le A (p.block_posSemidef B) S
  have hmat : block (d := d) B (p.Γ - (p.restrictSupport Ω).Γ) =
      A - Matrix.of (fun i j : Orb d L => if i ∈ S ∧ j ∈ S then A i j else 0) := by
    rw [p.restrictSupport_Γ Ω]
    ext i j
    simp only [A, S, block, Matrix.of_apply, Matrix.sub_apply, Finset.mem_filter, Finset.mem_univ,
      true_and]
    by_cases hiB : i.1 ∈ B <;> by_cases hjB : j.1 ∈ B <;>
      by_cases hiΩ : i.1 ∈ Ω <;> by_cases hjΩ : j.1 ∈ Ω <;>
      simp [hiB, hjB, hiΩ, hjΩ]
  have htr_B : A.trace.re = p.localTrace B := (p.localTrace_eq_re_trace_block B).symm
  have htr_out : (∑ i ∈ Sᶜ, (A i i).re) = t := by
    dsimp [t]
    unfold localTrace
    let f : Orb d L → ℝ := fun i => (A i i).re
    have h1 : (∑ i ∈ Sᶜ, f i) =
        ∑ x : Sites d L, ∑ j : Fin 2,
          if (x, j) ∈ Sᶜ then f (x, j) else 0 := by
      have hu : Finset.univ ∩ Sᶜ = Sᶜ := Finset.univ_inter Sᶜ
      conv_lhs => rw [← hu, ← Finset.sum_ite_mem Finset.univ Sᶜ f]
      exact Fintype.sum_prod_type fun i => if i ∈ Sᶜ then f i else 0
    refine h1.trans ?_
    have h2 : ∀ x : Sites d L,
        (∑ j : Fin 2, if (x, j) ∈ Sᶜ then f (x, j) else 0) =
          if x ∈ B \ Ω then ∑ j : Fin 2, (p.Γ (x, j) (x, j)).re else 0 := fun x => by
      by_cases hxB : x ∈ B <;> by_cases hxΩ : x ∈ Ω <;>
        simp [f, A, S, block, Finset.mem_sdiff, hxB, hxΩ]
    simp_rw [h2, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hmat]
  simpa only [htr_B, htr_out] using hbound

/-- Explicit constant in the Section 4.3 cell-type comparison between untruncated `p.badAt Ω R η B`
and support-restricted `(p.restrictSupport Ω).bad R (η / 2) B`. -/
def truncBadConst (d : Dim) {L : ℕ} (R η : ℝ) (B : Region d L) : ℝ :=
  let CB := rhoStarConst d * vol d R B + 1
  let t₀ := min (η / 12) (η ^ 2 / (64 * CB))
  (1 + CB) / t₀ + 1

/-- Section 4.3 cell-type comparison (lines 456--462): compares `badAt` for `Γ_σ` at threshold `η`
with `Pair.bad` from `WeakExchange.OneBody` for `1_{Ω_σ} Γ_σ 1_{Ω_σ}` at threshold `η / 2`,
including the `1 + localTrace` particle-count weight. -/
theorem badAt_compare_restrictSupport {Ω B : Region d L} {R η : ℝ}
    (hΩ : Ω ⊆ p.Ω) (hR : 0 < R) (hη₀ : 0 < η) (hη₁ : η ≤ 1) :
    open Classical in
    (if p.badAt Ω R η B then 1 + p.localTrace B else 0) ≤
      (if (p.restrictSupport Ω).bad R (η / 2) B then
        1 + (p.restrictSupport Ω).localTrace B else 0) +
      truncBadConst d R η B * p.localTrace (B \ Ω) := by
  classical
  let p₀ := p.restrictSupport Ω
  let t := p.localTrace (B \ Ω)
  let CB := rhoStarConst d * vol d R B + 1
  let t₀ := min (η / 12) (η ^ 2 / (64 * CB))
  have ht_nn : 0 ≤ t := p.localTrace_nonneg (B \ Ω)
  have hCB_pos : 1 ≤ CB := by
    have := Sec1.rhoStarConst_pos d
    dsimp [CB, vol]; linarith [show 0 ≤ rhoStarConst d * ((B.card : ℝ) / R ^ d.toNat) by positivity]
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
  have hC_ge_one : 1 ≤ truncBadConst d R η B := by
    unfold truncBadConst
    dsimp only
    have : 0 ≤ (1 + CB) / t₀ := by positivity
    linarith
  have htr_split : p.localTrace B = p₀.localTrace B + t := by
    dsimp [p₀, t]
    rw [p.restrictSupport_localTrace Ω B, p.localTrace_add_sdiff B Ω]
  by_cases hbad₀ : p₀.bad R (η / 2) B
  · rw [ite_eq_left hbad₀]
    by_cases hbad : p.badAt Ω R η B
    · rw [ite_eq_left hbad, htr_split]
      nlinarith [mul_le_mul_of_nonneg_right hC_ge_one ht_nn]
    · rw [ite_eq_right hbad]
      have : 0 ≤ p₀.localTrace B := p₀.localTrace_nonneg B
      nlinarith
  · rw [ite_eq_right hbad₀, zero_add]
    by_cases hbad : p.badAt Ω R η B
    swap
    · rw [ite_eq_right hbad]; positivity
    rw [ite_eq_left hbad]
    have hp₀_Ω : p₀.Ω = Ω := p.restrictSupport_Ω hΩ
    have hnb₀ : ¬p₀.badAt Ω R (η / 2) B := by
      rw [← hp₀_Ω, badAt_self]; exact hbad₀
    have htr₀_le : p₀.localTrace B ≤ CB :=
      p₀.localTrace_le_of_not_badAt hR (by linarith) hnb₀
    have ht_lower : t₀ ≤ t := by
      have hfe₀ : p₀.full R (η / 2) B ∨ p₀.empty R (η / 2) B := by
        unfold bad at hbad₀; tauto
      rcases hfe₀ with ⟨hvol_out, χ, hχ, hdir, htn₀⟩ | ⟨hvol_in, htr₀⟩
      · rw [hp₀_Ω] at hvol_out
        have hnot_full : ¬p.fullAt Ω R η B := hbad.1
        have htn_gt : η < Holes.matTraceNorm (block (d := d) B (p.Γ - ballKernel d L R χ)) := by
          by_contra hle
          push Not at hle
          exact hnot_full ⟨hvol_out.trans (by linarith), χ, hχ,
            by simpa [p₀, restrictSupport_χ] using hdir.trans (by linarith), hle⟩
        have htri : Holes.matTraceNorm (block (d := d) B (p.Γ - ballKernel d L R χ)) ≤
            Holes.matTraceNorm (block (d := d) B (p.Γ - p₀.Γ)) +
              Holes.matTraceNorm (block (d := d) B (p₀.Γ - ballKernel d L R χ)) := by
          have hsplit : block (d := d) B (p.Γ - ballKernel d L R χ) =
              block (d := d) B (p.Γ - p₀.Γ) + block (d := d) B (p₀.Γ - ballKernel d L R χ) := by
            ext i j; simp only [block, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply]
            split_ifs <;> abel
          rw [hsplit]
          exact Holes.matTraceNorm_add_le _ _
        have hdiff_gt : η / 2 < Holes.matTraceNorm (block (d := d) B (p.Γ - p₀.Γ)) := by linarith
        have hdiff_le := p.matTraceNorm_sub_restrictSupport_le Ω B
        change Holes.matTraceNorm (block (d := d) B (p.Γ - p₀.Γ)) ≤
          2 * Real.sqrt (p.localTrace B) * Real.sqrt t + t at hdiff_le
        have hsqrt_sum : Real.sqrt (p.localTrace B) ≤ Real.sqrt CB + Real.sqrt t := by
          have hsum_nn : 0 ≤ Real.sqrt CB + Real.sqrt t :=
            add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          rw [htr_split, ← Real.sqrt_sq hsum_nn]
          refine Real.sqrt_le_sqrt ?_
          have := mul_nonneg (Real.sqrt_nonneg CB) (Real.sqrt_nonneg t)
          rw [add_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt ht_nn]
          linarith
        have hineq : η / 2 < 2 * Real.sqrt CB * Real.sqrt t + 3 * t := by
          have h1 : 2 * Real.sqrt (p.localTrace B) * Real.sqrt t + t ≤
              2 * (Real.sqrt CB + Real.sqrt t) * Real.sqrt t + t := by
            gcongr
          have h2 : 2 * (Real.sqrt CB + Real.sqrt t) * Real.sqrt t + t =
              2 * Real.sqrt CB * Real.sqrt t + 3 * t := by
            calc
              2 * (Real.sqrt CB + Real.sqrt t) * Real.sqrt t + t =
                  2 * Real.sqrt CB * Real.sqrt t + 2 * (Real.sqrt t * Real.sqrt t) + t := by ring
              _ = 2 * Real.sqrt CB * Real.sqrt t + 3 * t := by
                  rw [Real.mul_self_sqrt ht_nn]; ring
          linarith
        by_cases h3t : η / 4 ≤ 3 * t
        · exact (min_le_left _ _).trans (by linarith)
        · push Not at h3t
          have h2 : η / 4 < 2 * Real.sqrt CB * Real.sqrt t := by linarith
          have hsq := sq_lt_sq' (by linarith [mul_nonneg (Real.sqrt_nonneg CB) (Real.sqrt_nonneg t)]) h2
          rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt ht_nn] at hsq
          have ht_ge : η ^ 2 / (64 * CB) ≤ t := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          exact (min_le_right _ _).trans ht_ge
      · rw [hp₀_Ω] at hvol_in
        have hnot_emp : ¬p.emptyAt Ω R η B := hbad.2
        have htr_gt : η < p.localTrace B := by
          by_contra hle
          push Not at hle
          exact hnot_emp ⟨hvol_in.trans (by linarith), hle⟩
        have ht_half : η / 2 < t := by linarith [htr_split, htr₀]
        exact (min_le_left _ _).trans (by linarith)
    rw [htr_split]
    unfold truncBadConst
    dsimp only
    rw [add_mul, div_mul_eq_mul_div]
    have h1 : 1 + CB ≤ (1 + CB) * t / t₀ := by
      rw [le_div_iff₀ ht₀_pos]
      exact mul_le_mul_of_nonneg_left ht_lower (by linarith)
    linarith

end CellTypes

end Pair

/-! ## Section 4: Geometric volume bounds for `Cells` and `ThickBoxes` -/

namespace Cells

section Geometry

variable {d : Dim} {L : ℕ} [NeZero L] {R w : ℝ} (K : Cells d L R w)

/-- Every half-open periodic cube `cube m c` with `m ≤ L` has cardinality `m ^ d`. -/
lemma card_cube_eq {m : ℕ} (hm : m ≤ L) (c : Sites d L) :
    (cube m c).card = m ^ d.toNat := by
  have h1d : ∀ a : ZMod L, ((Finset.univ : Finset (ZMod L)).filter fun y => (y - a).val < m).card = m := by
    intro a
    refine (Finset.card_bij (fun y _ => (y - a).val)
      (fun y hy => Finset.mem_range.mpr (Finset.mem_filter.mp hy).2)
      (fun y₁ _ y₂ _ h => sub_left_injective (ZMod.val_injective L h)) ?_).trans (Finset.card_range m)
    intro k hk
    have hk_lt : k < L := lt_of_lt_of_le (Finset.mem_range.mp hk) hm
    refine ⟨a + (k : ZMod L), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hk_lt]
      exact Finset.mem_range.mp hk
    · rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hk_lt]
  have hpi : cube m c = Fintype.piFinset (fun j => Finset.univ.filter fun y : ZMod L => (y - c j).val < m) := by
    ext y
    simp [cube, Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset]
  simp [h1d]

/-- Upper bound `vol(B_K) ≤ (41 w)^d` on the rescaled volume of an enlarged cell for `w, R ≥ 1`. -/
theorem vol_large_le (hw : 1 ≤ w) (hR : 1 ≤ R) (z : Sites d L) :
    vol d R (K.large z) ≤ (41 * w) ^ d.toNat := by
  classical
  let lo : ℤ := ⌈-(20 * w * R) + ((K.k : ℝ) - 1) / 2⌉
  let span : ℕ := ⌈40 * w * R⌉₊
  let I : Finset ℤ := Finset.Ico lo (lo + (span : ℤ))
  let F : (Fin d.toNat → ℤ) → Sites d L := fun m j => z j + (m j : ZMod L)
  have hsub : K.large z ⊆ (Fintype.piFinset fun _ : Fin d.toNat => I).image F := by
    intro x hx
    have hmem := (Finset.mem_filter.mp hx).2
    choose m hm using hmem
    refine Finset.mem_image.mpr ⟨m, Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
    · refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
      · exact Int.ceil_le.mpr (by linarith [(hm j).2.1])
      · have hlo_ge : -(20 * w * R) + ((K.k : ℝ) - 1) / 2 ≤ (lo : ℝ) := Int.le_ceil _
        have hsp_ge : 40 * w * R ≤ (span : ℝ) := Nat.le_ceil _
        have hltR : (m j : ℝ) < ((lo + (span : ℤ) : ℤ) : ℝ) := by
          push_cast; linarith [(hm j).2.2, hlo_ge, hsp_ge]
        exact_mod_cast hltR
    · funext j
      simp only [F, hm j |>.1, add_sub_cancel]
  have hcard_I : (I.card : ℝ) ≤ 41 * w * R := by
    have hc : I.card = span := by
      dsimp [I]; rw [Int.card_Ico]; omega
    rw [hc]
    have hsp : (span : ℝ) < 40 * w * R + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : 1 ≤ w * R := one_le_mul_of_one_le_of_one_le hw hR
    linarith
  have hcard : ((K.large z).card : ℝ) ≤ (41 * w * R) ^ d.toNat := by
    calc
      ((K.large z).card : ℝ) ≤ (((Fintype.piFinset fun _ : Fin d.toNat => I).image F).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ ((Fintype.piFinset fun _ : Fin d.toNat => I).card : ℝ) :=
        Nat.cast_le.mpr Finset.card_image_le
      _ = (I.card : ℝ) ^ d.toNat := by simp
      _ ≤ (41 * w * R) ^ d.toNat := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_I _
  unfold vol
  rw [div_le_iff₀ (by positivity)]
  calc
    ((K.large z).card : ℝ) ≤ (41 * w * R) ^ d.toNat := hcard
    _ = (41 * w) ^ d.toNat * R ^ d.toNat := by rw [mul_pow]

/-- Lemma 8.1(a) consequence used in Section 12.2 (lines 911--913): if `E` is a union of thick
boxes of side at least `q / 4` (`40 w R ≤ q`) and `K.box z` meets `E`, then `K.large z ∩ E`
contains a cube of side at least `10 w` in rescaled units, so `vol(B_K ∩ E) ≥ (10 w)^d ≥ 1`. -/
theorem ten_w_pow_le_vol_large_inter_of_thickBoxes {q : ℕ} {E : Region d L}
    (hw : 1 ≤ w) (hR : 1 ≤ R) (hq : 40 * w * R ≤ (q : ℝ))
    (hE : ThickBoxes d q E) {z : Sites d L} (hmeet : (K.box z ∩ E).Nonempty) :
    (10 * w) ^ d.toNat ≤ vol d R (K.large z ∩ E) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hmeet
  obtain ⟨hx₀K, hx₀E⟩ := Finset.mem_inter.mp hx₀
  obtain ⟨a, b, hqb, hbL, hx₀b, hbE⟩ := hE x₀ hx₀E
  have h10b : 10 * w * R ≤ (b : ℝ) := by
    have h4 : 40 * w * R ≤ 4 * (b : ℝ) := hq.trans (by exact_mod_cast hqb)
    linarith
  let m : ℕ := ⌈10 * w * R⌉₊
  have hm_pos : 1 ≤ m := by
    have : (1 : ℝ) ≤ 10 * w * R := by nlinarith
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hm_le_b : m ≤ b := Nat.ceil_le.mpr h10b
  have hm_le_L : m ≤ L := hm_le_b.trans hbL
  have hm_lt : (m : ℝ) < 10 * w * R + 1 := Nat.ceil_lt_add_one (by positivity)
  let u : Fin d.toNat → ℕ := fun j => min (x₀ j - a j).val (b - m)
  let c : Sites d L := fun j => a j + (u j : ZMod L)
  have hsub : cube m c ⊆ K.large z ∩ E := by
    intro y hy
    have hyc := (Finset.mem_filter.mp hy).2
    have hyb : y ∈ cube b a := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      let sj := (y j - c j).val
      have hsj : sj < m := hyc j
      have huj_le : u j ≤ b - m := min_le_right _ _
      have hus_lt_b : u j + sj < b := by omega
      have hus_lt_L : u j + sj < L := lt_of_lt_of_le hus_lt_b hbL
      have heq : y j - a j = ((u j + sj : ℕ) : ZMod L) := by
        dsimp [c, sj]
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
        abel
      rw [heq, ZMod.val_natCast_of_lt hus_lt_L]
      exact hus_lt_b
    refine Finset.mem_inter.mpr ⟨?_, hbE hyb⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    let rj : ℕ := (x₀ j - z j).val
    let tj : ℕ := (x₀ j - a j).val
    let sj : ℕ := (y j - c j).val
    have hrj : rj < K.k := (Finset.mem_filter.mp hx₀K).2 j
    have htj : tj < b := (Finset.mem_filter.mp hx₀b).2 j
    have hsj : sj < m := hyc j
    have huj_le_t : u j ≤ tj := min_le_left _ _
    have ht_lt_um : tj < u j + m := by
      dsimp [u]
      by_cases h : tj ≤ b - m
      · rw [min_eq_left h]; omega
      · rw [min_eq_right (by omega)]; omega
    let nj : ℤ := (rj : ℤ) + (u j : ℤ) + (sj : ℤ) - (tj : ℤ)
    refine ⟨nj, ?_, ?_, ?_⟩
    · have hcast_r : ((rj : ℤ) : ZMod L) = x₀ j - z j := by
        dsimp [rj]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hcast_t : ((tj : ℤ) : ZMod L) = x₀ j - a j := by
        dsimp [tj]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hcast_s : ((sj : ℤ) : ZMod L) = y j - (a j + (u j : ZMod L)) := by
        dsimp [sj, c]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      dsimp [nj]
      rw [Int.cast_sub, Int.cast_add, Int.cast_add, hcast_r, hcast_t, hcast_s, Int.cast_natCast]
      abel
    · have h1 : -((m : ℤ) - 1) ≤ (u j : ℤ) + (sj : ℤ) - (tj : ℤ) := by omega
      have h1R : -((m : ℝ) - 1) ≤ (u j : ℝ) + (sj : ℝ) - (tj : ℝ) := by exact_mod_cast h1
      have hrR : (0 : ℝ) ≤ (rj : ℝ) := Nat.cast_nonneg _
      have hk_hi : (K.k : ℝ) ≤ w * R / 4 := K.size.2
      have hwR : 1 ≤ w * R := one_le_mul_of_one_le_of_one_le hw hR
      dsimp [nj]; push_cast
      linarith
    · have h2 : (u j : ℤ) + (sj : ℤ) - (tj : ℤ) ≤ (m : ℤ) - 1 := by omega
      have h2R : (u j : ℝ) + (sj : ℝ) - (tj : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast h2
      have hrR : (rj : ℝ) ≤ (K.k : ℝ) - 1 := by
        have : rj + 1 ≤ K.k := hrj
        have : (rj : ℝ) + 1 ≤ (K.k : ℝ) := by exact_mod_cast this
        linarith
      have hk_hi : (K.k : ℝ) ≤ w * R / 4 := K.size.2
      dsimp [nj]; push_cast
      linarith
  have hcard : (m : ℝ) ^ d.toNat ≤ ((K.large z ∩ E).card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    rw [card_cube_eq hm_le_L c] at h1
    exact_mod_cast h1
  have hm_ge : 10 * w * R ≤ (m : ℝ) := Nat.le_ceil _
  unfold vol
  rw [le_div_iff₀ (by positivity), ← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hm_ge _).trans hcard

theorem one_le_vol_large_inter_of_thickBoxes {q : ℕ} {E : Region d L}
    (hw : 1 ≤ w) (hR : 1 ≤ R) (hq : 40 * w * R ≤ (q : ℝ))
    (hE : ThickBoxes d q E) {z : Sites d L} (hmeet : (K.box z ∩ E).Nonempty) :
    1 ≤ vol d R (K.large z ∩ E) := by
  have h1 : (1 : ℝ) ≤ (10 * w) ^ d.toNat :=
    one_le_pow₀ (by linarith)
  exact h1.trans (K.ten_w_pow_le_vol_large_inter_of_thickBoxes hw hR hq hE hmeet)

/-- Two cells `K₁, K₂` that meet `E` and have distance at most `5 w` share a cube of side `w`
inside `B'_{K₁} ∩ B'_{K₂}` (Section 12.2, lines 955--957). -/
theorem w_pow_le_vol_large_inter_large_of_thickBoxes {q : ℕ} {E : Region d L}
    (hw : 1 ≤ w) (hR : 1 ≤ R) (hq : 40 * w * R ≤ (q : ℝ))
    (hE : ThickBoxes d q E) {z₁ z₂ : Sites d L}
    (hmeet : (K.box z₁ ∩ E).Nonempty)
    (hdist : ∃ x₁ ∈ K.box z₁, ∃ x₂ ∈ K.box z₂, (torusMaxDist x₁ x₂ : ℝ) ≤ 5 * w * R) :
    w ^ d.toNat ≤ vol d R (K.large z₁ ∩ K.large z₂ ∩ E) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hmeet
  obtain ⟨hx₀K, hx₀E⟩ := Finset.mem_inter.mp hx₀
  obtain ⟨x₁, hx₁K, x₂, hx₂K, hd₁₂⟩ := hdist
  obtain ⟨a, b, hqb, hbL, hx₀b, hbE⟩ := hE x₀ hx₀E
  have hwb : w * R ≤ (b : ℝ) := by
    have h4 : 40 * w * R ≤ 4 * (b : ℝ) := hq.trans (by exact_mod_cast hqb)
    have : 0 ≤ w * R := by positivity
    linarith
  let m : ℕ := ⌈w * R⌉₊
  have hm_pos : 1 ≤ m := by
    have : (1 : ℝ) ≤ w * R := one_le_mul_of_one_le_of_one_le hw hR
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hm_le_b : m ≤ b := Nat.ceil_le.mpr hwb
  have hm_le_L : m ≤ L := hm_le_b.trans hbL
  have hm_lt : (m : ℝ) < w * R + 1 := Nat.ceil_lt_add_one (by positivity)
  let u : Fin d.toNat → ℕ := fun j => min (x₀ j - a j).val (b - m)
  let c : Sites d L := fun j => a j + (u j : ZMod L)
  have hsub : cube m c ⊆ K.large z₁ ∩ K.large z₂ ∩ E := by
    intro y hy
    have hyc := (Finset.mem_filter.mp hy).2
    have hyb : y ∈ cube b a := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      let sj := (y j - c j).val
      have hsj : sj < m := hyc j
      have huj_le : u j ≤ b - m := min_le_right _ _
      have hus_lt_b : u j + sj < b := by omega
      have hus_lt_L : u j + sj < L := lt_of_lt_of_le hus_lt_b hbL
      have heq : y j - a j = ((u j + sj : ℕ) : ZMod L) := by
        dsimp [c, sj]; rw [Nat.cast_add, ZMod.natCast_zmod_val]; abel
      rw [heq, ZMod.val_natCast_of_lt hus_lt_L]
      exact hus_lt_b
    have coord_diff : ∀ j : Fin d.toNat, ∃ dj : ℤ,
        (dj : ZMod L) = z₁ j - z₂ j ∧ |(dj : ℝ)| ≤ 5.5 * w * R := fun j => by
      let d12 : ℤ := windowCoord (x₁ j - x₂ j)
      have hwc_cast (v : ZMod L) : ((windowCoord v : ℤ) : ZMod L) = v := by
        unfold windowCoord
        split_ifs <;> simp [Int.cast_sub]
      have hd12_abs : |(d12 : ℝ)| ≤ 5 * w * R := by
        have he (v : ZMod L) : |windowCoord v| = ((min v.val (L - v.val) : ℕ) : ℤ) := by
          have hv := ZMod.val_lt v
          unfold windowCoord
          split_ifs
          · rw [abs_of_nonneg (by omega)]; omega
          · rw [abs_of_nonpos (by omega)]; omega
        have hle : min (x₁ j - x₂ j).val (L - (x₁ j - x₂ j).val) ≤ torusMaxDist x₁ x₂ :=
          Finset.le_sup (f := fun i => min (x₁ i - x₂ i).val (L - (x₁ i - x₂ i).val))
            (Finset.mem_univ j)
        have hcast : |(d12 : ℝ)| ≤ (torusMaxDist x₁ x₂ : ℝ) := by
          rw [← Int.cast_abs, he, Int.cast_natCast]
          exact_mod_cast hle
        exact hcast.trans hd₁₂
      let r1 : ℕ := (x₁ j - z₁ j).val
      let r2 : ℕ := (x₂ j - z₂ j).val
      have hr1 : r1 < K.k := (Finset.mem_filter.mp hx₁K).2 j
      have hr2 : r2 < K.k := (Finset.mem_filter.mp hx₂K).2 j
      let dj : ℤ := d12 + (r2 : ℤ) - (r1 : ℤ)
      refine ⟨dj, ?_, ?_⟩
      · dsimp [dj, d12, r1, r2]
        rw [Int.cast_sub, Int.cast_add, hwc_cast, Int.cast_natCast,
          Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        abel
      · have hk_hi : (K.k : ℝ) ≤ w * R / 4 := K.size.2
        have hr1R : (0 : ℝ) ≤ r1 ∧ (r1 : ℝ) ≤ K.k := ⟨Nat.cast_nonneg _, by exact_mod_cast hr1.le⟩
        have hr2R : (0 : ℝ) ≤ r2 ∧ (r2 : ℝ) ≤ K.k := ⟨Nat.cast_nonneg _, by exact_mod_cast hr2.le⟩
        rw [abs_le] at hd12_abs ⊢
        dsimp [dj]; push_cast
        constructor <;> linarith
    refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨?_, ?_⟩, hbE hyb⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      let rj : ℕ := (x₀ j - z₁ j).val
      let tj : ℕ := (x₀ j - a j).val
      let sj : ℕ := (y j - c j).val
      have hrj : rj < K.k := (Finset.mem_filter.mp hx₀K).2 j
      have htj : tj < b := (Finset.mem_filter.mp hx₀b).2 j
      have hsj : sj < m := hyc j
      have huj_le_t : u j ≤ tj := min_le_left _ _
      have ht_lt_um : tj < u j + m := by
        dsimp [u]
        by_cases h : tj ≤ b - m
        · rw [min_eq_left h]; omega
        · rw [min_eq_right (by omega)]; omega
      let nj : ℤ := (rj : ℤ) + (u j : ℤ) + (sj : ℤ) - (tj : ℤ)
      refine ⟨nj, ?_, ?_, ?_⟩
      · have hcast_r : ((rj : ℤ) : ZMod L) = x₀ j - z₁ j := by
          dsimp [rj]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        have hcast_t : ((tj : ℤ) : ZMod L) = x₀ j - a j := by
          dsimp [tj]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        have hcast_s : ((sj : ℤ) : ZMod L) = y j - (a j + (u j : ZMod L)) := by
          dsimp [sj, c]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        dsimp [nj]
        rw [Int.cast_sub, Int.cast_add, Int.cast_add, hcast_r, hcast_t, hcast_s, Int.cast_natCast]
        abel
      · have h1 : -((m : ℤ) - 1) ≤ (u j : ℤ) + (sj : ℤ) - (tj : ℤ) := by omega
        have h1R : -((m : ℝ) - 1) ≤ (u j : ℝ) + (sj : ℝ) - (tj : ℝ) := by exact_mod_cast h1
        have hrR : (0 : ℝ) ≤ (rj : ℝ) := Nat.cast_nonneg _
        have hk_hi : (K.k : ℝ) ≤ w * R / 4 := K.size.2
        have hwR : 1 ≤ w * R := one_le_mul_of_one_le_of_one_le hw hR
        dsimp [nj]; push_cast; linarith
      · have h2 : (u j : ℤ) + (sj : ℤ) - (tj : ℤ) ≤ (m : ℤ) - 1 := by omega
        have h2R : (u j : ℝ) + (sj : ℝ) - (tj : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast h2
        have hrR : (rj : ℝ) ≤ (K.k : ℝ) - 1 := by
          have : (rj : ℝ) + 1 ≤ (K.k : ℝ) := by exact_mod_cast (show rj + 1 ≤ K.k from hrj)
          linarith
        have hk_hi : (K.k : ℝ) ≤ w * R / 4 := K.size.2
        dsimp [nj]; push_cast; linarith
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      obtain ⟨dj, hdj_cast, hdj_abs⟩ := coord_diff j
      rw [abs_le] at hdj_abs
      let rj : ℕ := (x₀ j - z₁ j).val
      let tj : ℕ := (x₀ j - a j).val
      let sj : ℕ := (y j - c j).val
      have hrj : rj < K.k := (Finset.mem_filter.mp hx₀K).2 j
      have htj : tj < b := (Finset.mem_filter.mp hx₀b).2 j
      have hsj : sj < m := hyc j
      have huj_le_t : u j ≤ tj := min_le_left _ _
      have ht_lt_um : tj < u j + m := by
        dsimp [u]
        by_cases h : tj ≤ b - m
        · rw [min_eq_left h]; omega
        · rw [min_eq_right (by omega)]; omega
      let nj : ℤ := (rj : ℤ) + (u j : ℤ) + (sj : ℤ) - (tj : ℤ) + dj
      refine ⟨nj, ?_, ?_, ?_⟩
      · have hcast_r : ((rj : ℤ) : ZMod L) = x₀ j - z₁ j := by
          dsimp [rj]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        have hcast_t : ((tj : ℤ) : ZMod L) = x₀ j - a j := by
          dsimp [tj]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        have hcast_s : ((sj : ℤ) : ZMod L) = y j - (a j + (u j : ZMod L)) := by
          dsimp [sj, c]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        dsimp [nj]
        rw [Int.cast_add, Int.cast_sub, Int.cast_add, Int.cast_add, hcast_r, hcast_t,
          hcast_s, Int.cast_natCast, hdj_cast]
        abel
      · have h1 : -((m : ℤ) - 1) ≤ (u j : ℤ) + (sj : ℤ) - (tj : ℤ) := by omega
        have h1R : -((m : ℝ) - 1) ≤ (u j : ℝ) + (sj : ℝ) - (tj : ℝ) := by exact_mod_cast h1
        have hrR : (0 : ℝ) ≤ (rj : ℝ) := Nat.cast_nonneg _
        have hk_hi : (K.k : ℝ) ≤ w * R / 4 := K.size.2
        have hwR : 1 ≤ w * R := one_le_mul_of_one_le_of_one_le hw hR
        dsimp [nj]; push_cast; linarith
      · have h2 : (u j : ℤ) + (sj : ℤ) - (tj : ℤ) ≤ (m : ℤ) - 1 := by omega
        have h2R : (u j : ℝ) + (sj : ℝ) - (tj : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast h2
        have hrR : (rj : ℝ) ≤ (K.k : ℝ) - 1 := by
          have : (rj : ℝ) + 1 ≤ (K.k : ℝ) := by exact_mod_cast (show rj + 1 ≤ K.k from hrj)
          linarith
        have hk_hi : (K.k : ℝ) ≤ w * R / 4 := K.size.2
        dsimp [nj]; push_cast; linarith
  have hcard : (m : ℝ) ^ d.toNat ≤ ((K.large z₁ ∩ K.large z₂ ∩ E).card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    rw [card_cube_eq hm_le_L c] at h1
    exact_mod_cast h1
  have hm_ge : w * R ≤ (m : ℝ) := Nat.le_ceil _
  unfold vol
  rw [le_div_iff₀ (by positivity), ← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hm_ge _).trans hcard

end Geometry

end Cells
end WeakExchange
