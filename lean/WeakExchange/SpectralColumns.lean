-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.WeightedTail
public import WeakExchange.SingleSpin
import Mathlib

/-! # Spectral columns and the local kinetic defect -/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails
open HubbardCoexistence HubbardFerro MeasureTheory
open scoped Matrix ComplexConjugate ENNReal

variable {d : Dim} {R μ : ℝ} {n s : ℕ} {Ω : Finset (Lattice d)}
  {χ : Lattice d → Fin 2 → ℂ} {ι : Type*} [Fintype ι]

/-- Extension by zero of a spin component of a factor of the particle density. -/
def column (B : Matrix (↥Ω × Fin 2) ι ℂ) (i : Fin 2 × ι) : LatticeL2 d :=
  ∑ y : ↥Ω, B (y,i.1) i.2 • lp.single 2 y.val (1 : ℂ)

omit [Fintype ι] in
lemma op_column {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : Matrix (↥Ω × Fin 2) ι ℂ) (i : Fin 2 × ι)
    (T : LatticeL2 d →L[ℂ] VectorLatticeL2 d E) (x : Lattice d) :
    T (column B i) x = ∑ y : ↥Ω, B (y,i.1) i.2 • operatorKernel T x y.val := by
  simp only [column, map_sum, map_smul, lp_finset_sum_apply, lp.coeFn_smul,
    Pi.smul_apply, operatorKernel]

lemma column_square (B : Matrix (↥Ω × Fin 2) ι ℂ) (a : Fin 2) (v : ↥Ω → ℂ) :
    ∑ k, ‖∑ y : ↥Ω, B (y,a) k * star (v y)‖ ^ 2 =
      (∑ y : ↥Ω, ∑ z : ↥Ω, star (v y) * (B * Bᴴ) (y,a) (z,a) * v z).re := by
  have h : ∀ c : ℂ, ‖c‖ ^ 2 = (c * star c).re := by
    intro c
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [h]
  rw [← Complex.re_sum]
  congr 1
  simp only [star_sum, star_mul', star_star, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun k _ => by ring

lemma posPart_kernel (hR : 0 < R) (μ : ℝ) (n s : ℕ) (x y : Lattice d) :
    operatorKernel (posPartSqrtOp d R μ n s) x y =
      (R : ℂ) * star (spectralKernel (posPartE d n s μ) (x-y)) := by
  have hc : Continuous (posPartE d n s μ) :=
    continuous_const.max ((continuous_multiW d n s).sub continuous_const)
  have hm : MemLp (fun t => (Real.sqrt (R ^ 2 * posPartE d n s μ t) : ℂ)) ∞
      (TorusHaar d) :=
    memLp_top_torus_of_continuous
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.mul hc)))
  unfold posPartSqrtOp
  rw [operatorKernel_scalarFourierMultiplier d hm]
  unfold UnitAddTorus.mFourierCoeff spectralKernel
  rw [Complex.star_def, ← integral_conj, ← integral_const_mul, ← torusHaar_eq_volume d]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [smul_eq_mul, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le,
    Complex.ofReal_mul, map_mul, Complex.conj_ofReal, ← UnitAddTorus.mFourier_neg,
    neg_sub]
  ring

lemma posPart_column_square (hR : 0 < R) (μ : ℝ) (n s : ℕ)
    (B : Matrix (↥Ω × Fin 2) ι ℂ) (x : Lattice d) :
    ∑ i, ‖posPartSqrtOp d R μ n s (column B i) x‖ ^ 2 =
      R ^ 2 * localMomTrace (posPartE d n s μ) Ω (B * Bᴴ) x := by
  rw [Fintype.sum_prod_type, localMomTrace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← column_square B a (fun y => spectralKernel (posPartE d n s μ) (x-y.val)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [op_column]
  simp only [posPart_kernel hR, smul_eq_mul, mul_left_comm _ (R : ℂ), ← Finset.mul_sum,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_pow]

lemma posPart_column_le (hR : 0 < R) (μ : ℝ) (n s : ℕ)
    (B : Matrix (↥Ω × Fin 2) ι ℂ) (hΓ : IsAdmissibleGamma Ω χ (B * Bᴴ))
    (x : Lattice d) :
    ∑ i, ‖posPartSqrtOp d R μ n s (column B i) x‖ ^ 2 ≤
      localDefect d R μ n s Ω χ (B * Bᴴ) x / R ^ d.toNat := by
  rw [posPart_column_square hR, le_div_iff₀ (by positivity), localDefect,
    mul_comm _ (R ^ d.toNat), ← mul_assoc]
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (localMomTrace_nonneg (negPartE d n s μ) Ω hΓ.2 x))
      (by positivity)) (localOscillation_nonneg d hR.le _ _ _)

theorem high_columns {C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : LatticeL2 d →L[ℂ] VectorLatticeL2 d E} (ht : TailBound R C T)
    (μ : ℝ) (n s : ℕ) (B : Matrix (↥Ω × Fin 2) ι ℂ)
    (hΓ : IsAdmissibleGamma Ω χ (B * Bᴴ)) (A : Finset (Lattice d)) :
    ∑ i, ∑ x ∈ A, ‖T (posPartSqrtOp d R μ n s (column B i)) x‖ ^ 2 ≤
      (C * 2 ^ (2*d.toNat+1)) ^ 2 *
        ((∑' x, latWeight R A x * localDefect d R μ n s Ω χ (B * Bᴴ) x) / R ^ d.toNat) := by
  have hs := hasSum_localDefect d R μ n s Ω χ (B * Bᴴ)
  have h := ht.columns hR hC A (fun i => posPartSqrtOp d R μ n s (column B i))
    hs.summable (posPart_column_le hR μ n s B hΓ)
  simpa only [← mul_div_assoc, tsum_div_const] using h

lemma column_le_free (B : Matrix (↥Ω × Fin 2) ι ℂ)
    (hΓ : IsAdmissibleGamma Ω χ (B * Bᴴ)) (hχ : ∀ x ∈ Ω, ∑ i, ‖χ x i‖ ^ 2 = 1)
    (a : Fin 2) (v : ↥Ω → ℂ) :
    ∑ k, ‖∑ y : ↥Ω, B (y,a) k * v y‖ ^ 2 ≤ ∑ y, ‖v y‖ ^ 2 := by
  let w : ↥Ω × Fin 2 → ℂ := fun p => if p.2 = a then star (v p.1) else 0
  have eval (G : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
      star w ⬝ᵥ G *ᵥ w = ∑ y : ↥Ω, ∑ z : ↥Ω, v y * G (y,a) (z,a) * star (v z) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, w, Pi.star_apply,
      apply_ite star, star_star, star_zero, ite_mul, mul_ite, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum, mul_assoc]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    simp
  have hh := hΓ.2.re_dotProduct_nonneg w
  rw [RCLike.re_to_complex, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg,
    eval, eval] at hh
  have hb := column_square B a (fun y => star (v y))
  simp only [star_star] at hb
  rw [hb]
  refine hh.trans ?_
  rw [Complex.re_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.sum_eq_single y]
  · simp only [projMat, Matrix.of_apply, ↓reduceIte, rankOneProj]
    have hv := Finset.single_le_sum (s := Finset.univ)
      (fun i _ => sq_nonneg ‖χ y.val i‖) (Finset.mem_univ a)
    rw [hχ _ y.property] at hv
    rw [show v y * (χ y.val a * star (χ y.val a)) * star (v y) =
      (v y * star (v y)) * (χ y.val a * star (χ y.val a)) by ring,
      Complex.star_def, Complex.mul_conj, Complex.mul_conj,
      ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    exact mul_le_of_le_one_right (sq_nonneg _) hv
  · intro z _ hzy
    simp [projMat, Ne.symm hzy]
  · exact fun h => (h (Finset.mem_univ y)).elim

lemma column_le_free_vector {κ : Type*} [Fintype κ]
    (B : Matrix (↥Ω × Fin 2) ι ℂ)
    (hΓ : IsAdmissibleGamma Ω χ (B * Bᴴ)) (hχ : ∀ x ∈ Ω, ∑ i, ‖χ x i‖ ^ 2 = 1)
    (T : LatticeL2 d →L[ℂ] VectorLatticeL2 d (EuclideanSpace ℂ κ)) (x : Lattice d) :
    ∑ i, ‖T (column B i) x‖ ^ 2 ≤ 2 * ∑ y : ↥Ω, ‖operatorKernel T x y.val‖ ^ 2 := by
  classical
  rw [Fintype.sum_prod_type]
  have aux (a : Fin 2) :
      ∑ k, ‖T (column B (a,k)) x‖ ^ 2 ≤ ∑ y : ↥Ω, ‖operatorKernel T x y.val‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset ↥Ω))]
    refine Finset.sum_le_sum fun p _ => ?_
    have h := column_le_free B hΓ hχ a (fun y => operatorKernel T x y.val p)
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [op_column]
    have hmap := map_sum (EuclideanSpace.proj p : EuclideanSpace ℂ κ →L[ℂ] ℂ)
      (fun y : ↥Ω => B (y,a) k • operatorKernel T x y.val) Finset.univ
    simp only [map_smul, smul_eq_mul] at hmap
    exact
      congrArg (fun c : ℂ => ‖c‖ ^ 2) hmap
  simpa [two_mul, Fin.sum_univ_two] using add_le_add (aux 0) (aux 1)

end WeakExchange.Tails
