-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Defs
public import HubbardSurface.Sec1Constants
public import HubbardFerro.Hooks
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Section 7: Reduced Palm Determinantal Point Process (Shirai–Takahashi)

Proves directly from Lean's standard axioms (with no external citations):
1. `fermiKernel_zero_eq_rhoStar`: `F_∞(0) = ρ_*`.
2. `palmKernel_schur_det`: the Schur-complement identity relating the `n × n` reduced Palm
   determinant `det[palmKernel(y_a, y_b)]` to `ρ_*⁻¹ det[F_∞(z_a - z_b)]` with `z = (0, y)`.
3. `reducedPalmMeasure` & `reducedPalmMeasure_isPalm`: explicit construction of the reduced Palm
   probability measure on `PointConfig d ℓ` from the stationary Fermi DPP on `Cube d (ℓ + 2)`
   (from `HubbardFerro.Hooks.hook_D7_dpp_exists_unique`), and proof of `IsPalmDeterminantalProcess d ℓ`.
4. `reducedPalmMeasure_campbell_mecke`: exact Campbell–Mecke identity for factorial sums.
5. `tendsto_palm_of_factorialMoments` & `palm_dpp_exists_unique`: weak convergence from
   factorial-moment convergence and uniqueness of the reduced Palm DPP.
-/

@[expose] public section

noncomputable section

namespace HubbardSurface.Sec7Palm

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface
open HubbardSurface.Sec1
open HubbardTexture (Mom)
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder ENNReal NNReal BoundedContinuousFunction

/-! ## Part 1: `F_∞(0) = ρ_*`, Schur complement, and determinant bounds -/

private lemma complex_integral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) :
    ∫ a, ((f a : ℝ) : ℂ) ∂μ = ((∫ a, f a ∂μ : ℝ) : ℂ) := by
  exact integral_ofReal

private lemma momMeasure_indicator_closedBall_integrable (d : Dim) (r : ℝ) :
    Integrable (Set.indicator (Metric.closedBall (0 : Mom d.toNat) r) (fun _ => (1 : ℝ)))
      (HubbardPlane.momMeasure d.toNat) := by
  have h1 : IntegrableOn (fun _ : Mom d.toNat => (1 : ℝ))
      (Metric.closedBall (0 : Mom d.toNat) r) volume :=
    continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
  exact (h1.integrable_indicator Metric.isClosed_closedBall.measurableSet).smul_measure ENNReal.ofReal_ne_top

private lemma momMeasure_ball_eq_fermiDensity (d : Dim) (m : ℝ) (hm : 0 < m) :
    (HubbardPlane.momMeasure d.toNat (Metric.ball (0 : Mom d.toNat) (Real.sqrt m))).toReal =
      fermiDensity d m := by
  unfold HubbardPlane.momMeasure fermiDensity
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  have hsqrt_nn : 0 ≤ Real.sqrt m := Real.sqrt_nonneg m
  cases d with
  | d2 =>
    simp only [Dim.toNat, Dim.toReal, unitBallVol]
    have hvol : (volume : Measure (Mom 2)) (Metric.ball (0 : Mom 2) (Real.sqrt m)) =
        ENNReal.ofReal (Real.sqrt m) ^ 2 * ENNReal.ofReal Real.pi :=
      EuclideanSpace.volume_ball_fin_two (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt m)
    erw [hvol]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hsqrt_nn, ENNReal.toReal_ofReal Real.pi_pos.le, Real.sq_sqrt hm.le,
      show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    ring
  | d3 =>
    simp only [Dim.toNat, Dim.toReal, unitBallVol]
    have hvol : (volume : Measure (Mom 3)) (Metric.ball (0 : Mom 3) (Real.sqrt m)) =
        ENNReal.ofReal (Real.sqrt m) ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) :=
      EuclideanSpace.volume_ball_fin_three (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt m)
    erw [hvol]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hsqrt_nn, ENNReal.toReal_ofReal (by positivity)]
    have hpow : Real.sqrt m ^ 3 = m ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hm.le]
      norm_num
    rw [hpow]
    ring

/-- Exact evaluation `F_∞(0) = fermiDensity d m` for `m > 0`. -/
theorem fermiKernel_zero_eq_fermiDensity (d : Dim) (m : ℝ) (hm : 0 < m) :
    fermiKernel d m 0 = ((fermiDensity d m : ℝ) : ℂ) := by
  unfold fermiKernel
  have heq : (fun p : Mom d.toNat =>
      if ‖p‖ ^ 2 < m then Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * (0 : Fin d.toNat → ℝ) j : ℝ) : ℂ))
      else 0) =
      fun p => (((Metric.ball (0 : Mom d.toNat) (Real.sqrt m)).indicator (fun _ => (1 : ℝ)) p : ℝ) : ℂ) := by
    funext p
    have hiff : ‖p‖ ^ 2 < m ↔ p ∈ Metric.ball (0 : Mom d.toNat) (Real.sqrt m) := by
      rw [Metric.mem_ball, dist_zero_right]
      constructor
      · intro h
        rw [← Real.sqrt_sq (norm_nonneg p)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) h
      · intro h
        have := sq_lt_sq' (by linarith [norm_nonneg p, Real.sqrt_nonneg m]) h
        rwa [Real.sq_sqrt hm.le] at this
    by_cases hp : ‖p‖ ^ 2 < m
    · rw [if_pos hp, Set.indicator_of_mem (hiff.mp hp)]
      simp
    · rw [if_neg hp, Set.indicator_of_notMem (mt hiff.mpr hp)]
      simp
  rw [heq, complex_integral_ofReal]
  congr 1
  rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
  exact momMeasure_ball_eq_fermiDensity d m hm

/-- Exact diagonal value `F_∞(0) = ρ_*` at `m = κ_d`. -/
theorem fermiKernel_zero_eq_rhoStar (d : Dim) :
    fermiKernel d (kappaConst d) 0 = ((rhoStarConst d : ℝ) : ℂ) :=
  fermiKernel_zero_eq_fermiDensity d (kappaConst d) (kappaConst_pos d)

/-- **Schur-complement identity for the reduced Palm kernel:**
`det[palmKernel(y_a, y_b)] = ρ_*⁻¹ det[F_∞(z_a - z_b)]` where `z = Fin.cons 0 y`. -/
theorem palmKernel_schur_det (d : Dim) (n : ℕ) (y : Fin n → Fin d.toNat → ℝ) :
    (Matrix.of fun a b : Fin n => palmKernel d (y a) (y b)).det =
      ((rhoStarConst d : ℝ) : ℂ)⁻¹ *
        (Matrix.of fun a b : Fin (n + 1) =>
          fermiKernel d (kappaConst d)
            (fun j => (Fin.cons (α := fun _ => Fin d.toNat → ℝ) 0 y a) j -
              (Fin.cons (α := fun _ => Fin d.toNat → ℝ) 0 y b) j)).det := by
  set ρ : ℂ := ((rhoStarConst d : ℝ) : ℂ)
  have hρ_ne : ρ ≠ 0 := Complex.ofReal_ne_zero.mpr (rhoStarConst_pos d).ne'
  let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => ρ
  let Ainv : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => ρ⁻¹
  let B : Matrix (Fin 1) (Fin n) ℂ :=
    Matrix.of fun _ b => fermiKernel d (kappaConst d) (fun j => -(y b j))
  let C : Matrix (Fin n) (Fin 1) ℂ :=
    Matrix.of fun a _ => fermiKernel d (kappaConst d) (y a)
  let D : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun a b => fermiKernel d (kappaConst d) (fun j => y a j - y b j)
  have hAAinv : A * Ainv = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [A, Ainv, Matrix.mul_apply, hρ_ne]
  have hAinvA : Ainv * A = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [A, Ainv, Matrix.mul_apply, hρ_ne]
  letI : Invertible A := ⟨Ainv, hAinvA, hAAinv⟩
  have hschur := Matrix.det_fromBlocks₁₁ A B C D
  have hAdet : A.det = ρ := by
    simp [A]
  have hDsub : D - C * ⅟A * B = Matrix.of fun a b : Fin n => palmKernel d (y a) (y b) := by
    ext a b
    simp only [D, C, B, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    have hinv : (⅟A) 0 0 = ρ⁻¹ := rfl
    rw [hinv]
    unfold palmKernel
    ring
  let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
    (finSumFinEquiv).trans (finCongr (Nat.add_comm 1 n))
  have he0 : e.symm (0 : Fin (n + 1)) = Sum.inl 0 :=
    e.symm_apply_eq.mpr (Fin.ext (by simp [e, finSumFinEquiv]))
  have hesucc : ∀ a' : Fin n, e.symm a'.succ = Sum.inr a' := fun a' =>
    e.symm_apply_eq.mpr (Fin.ext (by simp [e, finSumFinEquiv]))
  have hreindex : Matrix.reindex e e (Matrix.fromBlocks A B C D) =
      Matrix.of fun a b : Fin (n + 1) =>
        fermiKernel d (kappaConst d)
          (fun j => (Fin.cons (α := fun _ => Fin d.toNat → ℝ) 0 y a) j -
            (Fin.cons (α := fun _ => Fin d.toNat → ℝ) 0 y b) j) := by
    ext a b
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
    · rw [he0, Matrix.fromBlocks_apply₁₁]
      simp only [A, Matrix.of_apply, Fin.cons_zero, Pi.zero_apply, sub_self, ρ]
      exact (fermiKernel_zero_eq_rhoStar d).symm
    · rw [he0, hesucc b', Matrix.fromBlocks_apply₁₂]
      simp [B]
    · rw [hesucc a', he0, Matrix.fromBlocks_apply₂₁]
      simp [C]
    · rw [hesucc a', hesucc b', Matrix.fromBlocks_apply₂₂]
      simp [D]
  have hdet_eq : (Matrix.of fun a b : Fin (n + 1) =>
      fermiKernel d (kappaConst d)
        (fun j => (Fin.cons (α := fun _ => Fin d.toNat → ℝ) 0 y a) j -
          (Fin.cons (α := fun _ => Fin d.toNat → ℝ) 0 y b) j)).det =
      ρ * (Matrix.of fun a b : Fin n => palmKernel d (y a) (y b)).det := by
    rw [← hreindex, Matrix.det_reindex_self, hschur, hAdet, hDsub]
  rw [hdet_eq, ← mul_assoc, inv_mul_cancel₀ hρ_ne, one_mul]

/-! ### Continuity, positive semidefiniteness, and Hadamard bounds -/

private lemma mom_coord_continuous (d : ℕ) (j : Fin d) :
    Continuous fun p : Mom d => p j :=
  (EuclideanSpace.proj j).continuous

private lemma fermiIntegrand_integrable (d : Dim) (m : ℝ) (z : Fin d.toNat → ℝ) :
    Integrable (fun p : Mom d.toNat =>
      if ‖p‖ ^ 2 < m then Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * z j : ℝ) : ℂ)) else 0)
      (HubbardPlane.momMeasure d.toNat) := by
  have hs : MeasurableSet {p : Mom d.toNat | ‖p‖ ^ 2 < m} :=
    (isOpen_Iio.preimage (continuous_norm.pow 2)).measurableSet
  have hcont : Continuous fun p : Mom d.toNat =>
      Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * z j : ℝ) : ℂ)) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_finset_sum Finset.univ fun j _ =>
          (mom_coord_continuous d.toNat j).mul continuous_const)))
  have hmeas : AEStronglyMeasurable (fun p : Mom d.toNat =>
      if ‖p‖ ^ 2 < m then Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * z j : ℝ) : ℂ)) else 0)
      (HubbardPlane.momMeasure d.toNat) := by
    change AEStronglyMeasurable (Set.indicator {p : Mom d.toNat | ‖p‖ ^ 2 < m} _) _
    exact (hcont.measurable.indicator hs).aestronglyMeasurable
  refine (momMeasure_indicator_closedBall_integrable d (Real.sqrt (max m 0))).mono' hmeas
    (Filter.Eventually.of_forall fun p => ?_)
  by_cases hp : ‖p‖ ^ 2 < m
  · simp only [hp, ↓reduceIte, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, Real.exp_zero]
    have hmem : p ∈ Metric.closedBall (0 : Mom d.toNat) (Real.sqrt (max m 0)) := by
      rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg p)]
      exact Real.sqrt_le_sqrt (le_trans hp.le (le_max_left _ _))
    rw [Set.indicator_of_mem hmem]
  · simp only [hp, ↓reduceIte, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) p

private lemma fermiKernel_continuous (d : Dim) (m : ℝ) :
    Continuous fun z : Fin d.toNat → ℝ => fermiKernel d m z := by
  refine continuous_of_dominated (F := fun (z : Fin d.toNat → ℝ) (p : Mom d.toNat) =>
      if ‖p‖ ^ 2 < m then Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * z j : ℝ) : ℂ)) else 0)
    (bound := Set.indicator (Metric.closedBall (0 : Mom d.toNat) (Real.sqrt (max m 0))) (fun _ => (1 : ℝ)))
    ?_ ?_ (momMeasure_indicator_closedBall_integrable d (Real.sqrt (max m 0))) ?_
  · intro z
    exact (fermiIntegrand_integrable d m z).aestronglyMeasurable
  · intro z
    refine Filter.Eventually.of_forall fun p => ?_
    by_cases hp : ‖p‖ ^ 2 < m
    · simp only [hp, ↓reduceIte, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
        zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, Real.exp_zero]
      have hmem : p ∈ Metric.closedBall (0 : Mom d.toNat) (Real.sqrt (max m 0)) := by
        rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg p)]
        exact Real.sqrt_le_sqrt (le_trans hp.le (le_max_left _ _))
      rw [Set.indicator_of_mem hmem]
    · simp only [hp, ↓reduceIte, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) p
  · refine Filter.Eventually.of_forall fun p => ?_
    by_cases hp : ‖p‖ ^ 2 < m
    · simp only [hp, ↓reduceIte]
      exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_finset_sum Finset.univ fun j _ =>
            continuous_const.mul (continuous_apply j))))
    · simp only [hp, ↓reduceIte]; exact continuous_const

private lemma palmKernel_continuous (d : Dim) :
    Continuous fun p : (Fin d.toNat → ℝ) × (Fin d.toNat → ℝ) => palmKernel d p.1 p.2 := by
  unfold palmKernel
  have hfc := fermiKernel_continuous d (kappaConst d)
  refine (hfc.comp (continuous_pi fun j =>
    ((continuous_apply j).comp continuous_fst).sub ((continuous_apply j).comp continuous_snd))).sub ?_
  refine (continuous_const.mul (hfc.comp continuous_fst)).mul ?_
  exact hfc.comp (continuous_pi fun j => ((continuous_apply j).comp continuous_snd).neg)

private lemma palmKernel_det_continuous (d : Dim) (ℓ : ℝ) (n : ℕ) :
    Continuous fun y : Fin n → Cube d.toNat ℓ =>
      (Matrix.of fun a b : Fin n => palmKernel d (y a).1 (y b).1).det := by
  have hmat : Continuous fun y : Fin n → Cube d.toNat ℓ =>
      Matrix.of fun a b : Fin n => palmKernel d (y a).1 (y b).1 :=
    continuous_pi fun a => continuous_pi fun b =>
      (palmKernel_continuous d).comp
        ((continuous_subtype_val.comp (continuous_apply a)).prodMk
          (continuous_subtype_val.comp (continuous_apply b)))
  exact hmat.matrix_det

private lemma fermiKernel_quad_eq_raw (d : Dim) (m : ℝ) {n : ℕ}
    (z : Fin n → Fin d.toNat → ℝ) (c : Fin n → ℂ) :
    star c ⬝ᵥ (Matrix.of fun a b : Fin n => fermiKernel d m (fun j => z a j - z b j)) *ᵥ c =
      ((∫ p : Mom d.toNat,
        (if ‖p‖ ^ 2 < m then
          ‖∑ b : Fin n, c b * Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, p j * z b j : ℝ) : ℂ)))‖ ^ 2
        else 0) ∂(HubbardPlane.momMeasure d.toNat) : ℝ) : ℂ) := by
  have hterm : ∀ a b : Fin n,
      star (c a) * (fermiKernel d m (fun j => z a j - z b j) * c b) =
        ∫ p : Mom d.toNat,
          (if ‖p‖ ^ 2 < m then
            star (c a) * c b *
              Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * (z a j - z b j) : ℝ) : ℂ))
          else 0) ∂(HubbardPlane.momMeasure d.toNat) := by
    intro a b
    unfold fermiKernel
    have hmul : star (c a) * ((∫ p : Mom d.toNat,
        (if ‖p‖ ^ 2 < m then
          Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * (z a j - z b j) : ℝ) : ℂ))
        else 0) ∂(HubbardPlane.momMeasure d.toNat)) * c b) =
        (star (c a) * c b) * ∫ p : Mom d.toNat,
          (if ‖p‖ ^ 2 < m then
            Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * (z a j - z b j) : ℝ) : ℂ))
          else 0) ∂(HubbardPlane.momMeasure d.toNat) := by ring
    rw [hmul, ← integral_const_mul]
    congr 1; funext p; split_ifs <;> ring
  have hint : ∀ a b : Fin n,
      Integrable (fun p : Mom d.toNat =>
        if ‖p‖ ^ 2 < m then
          star (c a) * c b *
            Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * (z a j - z b j) : ℝ) : ℂ))
        else 0) (HubbardPlane.momMeasure d.toNat) := by
    intro a b
    have h1 := (fermiIntegrand_integrable d m (fun j => z a j - z b j)).const_mul (star (c a) * c b)
    refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    split_ifs <;> simp
  calc star c ⬝ᵥ (Matrix.of fun a b : Fin n => fermiKernel d m (fun j => z a j - z b j)) *ᵥ c
      = ∑ a : Fin n, ∑ b : Fin n,
          star (c a) * (fermiKernel d m (fun j => z a j - z b j) * c b) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
    _ = ∑ a : Fin n, ∑ b : Fin n,
          ∫ p : Mom d.toNat,
            (if ‖p‖ ^ 2 < m then
              star (c a) * c b *
                Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * (z a j - z b j) : ℝ) : ℂ))
            else 0) ∂(HubbardPlane.momMeasure d.toNat) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b
    _ = ∑ a : Fin n, ∫ p : Mom d.toNat,
          (∑ b : Fin n,
            if ‖p‖ ^ 2 < m then
              star (c a) * c b *
                Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * (z a j - z b j) : ℝ) : ℂ))
            else 0) ∂(HubbardPlane.momMeasure d.toNat) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact (integral_finset_sum _ fun b _ => hint a b).symm
    _ = ∫ p : Mom d.toNat,
          (∑ a : Fin n, ∑ b : Fin n,
            if ‖p‖ ^ 2 < m then
              star (c a) * c b *
                Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * (z a j - z b j) : ℝ) : ℂ))
            else 0) ∂(HubbardPlane.momMeasure d.toNat) := by
        exact (integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => hint a b).symm
    _ = ((∫ p : Mom d.toNat,
          (if ‖p‖ ^ 2 < m then
            ‖∑ b : Fin n, c b * Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, p j * z b j : ℝ) : ℂ)))‖ ^ 2
          else 0) ∂(HubbardPlane.momMeasure d.toNat) : ℝ) : ℂ) := by
        rw [← complex_integral_ofReal]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        by_cases hp : ‖p‖ ^ 2 < m
        · simp only [hp, ↓reduceIte]
          set S : ℂ := ∑ b : Fin n,
            c b * Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, p j * z b j : ℝ) : ℂ)))
          have hnorm_sq : ((‖S‖ ^ 2 : ℝ) : ℂ) = star S * S := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          rw [hnorm_sq]
          have hstarS : star S = ∑ a : Fin n,
              star (c a) * Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * z a j : ℝ) : ℂ)) := by
            simp only [S, map_sum, map_mul, Complex.star_def, ← Complex.exp_conj]
            refine Finset.sum_congr rfl fun a _ => ?_
            congr 2
            simp [Complex.conj_I]
          rw [hstarS, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hsum_sub : (∑ j : Fin d.toNat, p j * (z a j - z b j) : ℝ) =
              (∑ j : Fin d.toNat, p j * z a j) - (∑ j : Fin d.toNat, p j * z b j) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hsum_sub, Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add]
          ring
        · simp [hp]

private lemma fermiKernel_matrix_posSemidef_raw (d : Dim) (m : ℝ) {n : ℕ}
    (z : Fin n → Fin d.toNat → ℝ) :
    (Matrix.of fun a b : Fin n => fermiKernel d m (fun j => z a j - z b j)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    unfold fermiKernel
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : ‖p‖ ^ 2 < m
    · simp only [hp, ↓reduceIte, ← Complex.exp_conj]
      congr 1
      have hneg : (∑ j : Fin d.toNat, p j * (z b j - z a j) : ℝ) =
          -(∑ j : Fin d.toNat, p j * (z a j - z b j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hneg]
      simp [Complex.conj_I]
    · simp [hp]
  · intro c
    rw [fermiKernel_quad_eq_raw]
    have hnn : 0 ≤ ∫ p : Mom d.toNat,
        (if ‖p‖ ^ 2 < m then
          ‖∑ b : Fin n, c b * Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, p j * z b j : ℝ) : ℂ)))‖ ^ 2
        else 0) ∂(HubbardPlane.momMeasure d.toNat) :=
      integral_nonneg fun p => by split_ifs <;> positivity
    exact Complex.le_def.mpr ⟨by simpa using hnn, by simp⟩

private lemma posSemidef_eigenvalues_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℂ} (hK : K.PosSemidef) (i : n) :
    0 ≤ hK.isHermitian.eigenvalues i := by
  let hH := hK.isHermitian
  have hnorm : star (⇑(hH.eigenvectorBasis i)) ⬝ᵥ ⇑(hH.eigenvectorBasis i) = 1 := by
    have h1 : ⟪hH.eigenvectorBasis i, hH.eigenvectorBasis i⟫_ℂ = 1 := by
      rw [orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i i]; simp
    rw [← h1, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [RCLike.inner_apply]; simp [mul_comm]
  have hv0 := hK.dotProduct_mulVec_nonneg (⇑(hH.eigenvectorBasis i))
  rw [hH.mulVec_eigenvectorBasis i, dotProduct_smul, hnorm, Complex.real_smul, mul_one] at hv0
  simpa using (Complex.le_def.mp hv0).1

private lemma fermiKernel_det_bounds_raw (d : Dim) (m : ℝ) (hm : 0 < m) {n : ℕ}
    (z : Fin n → Fin d.toNat → ℝ) :
    let K := Matrix.of fun a b : Fin n => fermiKernel d m (fun j => z a j - z b j)
    0 ≤ K.det.re ∧ K.det.im = 0 ∧ ‖K.det‖ ≤ (fermiDensity d m) ^ n := by
  intro K
  have hK : K.PosSemidef := fermiKernel_matrix_posSemidef_raw d m z
  have hH : K.IsHermitian := hK.isHermitian
  have hlam : ∀ i : Fin n, 0 ≤ hH.eigenvalues i := posSemidef_eigenvalues_nonneg hK
  have hdet : K.det = ((∏ i : Fin n, hH.eigenvalues i : ℝ) : ℂ) := by
    rw [hH.det_eq_prod_eigenvalues, Complex.ofReal_prod]; rfl
  have hdet_nn : 0 ≤ ∏ i : Fin n, hH.eigenvalues i := Finset.prod_nonneg fun i _ => hlam i
  have hre : K.det.re = ∏ i : Fin n, hH.eigenvalues i := by rw [hdet, Complex.ofReal_re]
  have him : K.det.im = 0 := by rw [hdet, Complex.ofReal_im]
  have hnorm : ‖K.det‖ = ∏ i : Fin n, hH.eigenvalues i := by
    rw [hdet, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdet_nn]
  refine ⟨hre ▸ hdet_nn, him, ?_⟩
  rw [hnorm]
  set ρ₀ : ℝ := fermiDensity d m
  have hρ₀_pos : 0 < ρ₀ := by
    unfold ρ₀ fermiDensity
    have hv := unitBallVol_pos d
    positivity
  have hsum_eig : ∑ i : Fin n, hH.eigenvalues i = (n : ℝ) * ρ₀ := by
    have htr : K.trace = ∑ i : Fin n, (hH.eigenvalues i : ℂ) := hH.trace_eq_sum_eigenvalues
    have htr2 : K.trace = (n : ℂ) * ((ρ₀ : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, K, Matrix.of_apply]
      have hdiag : ∀ a : Fin n,
          fermiKernel d m (fun j => z a j - z a j) = ((ρ₀ : ℝ) : ℂ) := fun a => by
        have h0 : (fun j : Fin d.toNat => z a j - z a j) = 0 := funext fun j => sub_self _
        rw [h0]; exact fermiKernel_zero_eq_fermiDensity d m hm
      simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hre_tr := congrArg Complex.re (htr.symm.trans htr2)
    rw [← Complex.ofReal_sum, Complex.ofReal_re] at hre_tr
    simpa using hre_tr
  have hprod_le : ∏ i : Fin n, (hH.eigenvalues i / ρ₀) ≤ 1 := by
    have hstep : ∀ s : Finset (Fin n),
        ∏ i ∈ s, (hH.eigenvalues i / ρ₀) ≤ ∏ i ∈ s, Real.exp (hH.eigenvalues i / ρ₀ - 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (by linarith [Real.add_one_le_exp (hH.eigenvalues a / ρ₀ - 1)]) ih
          (Finset.prod_nonneg fun i _ => div_nonneg (hlam i) hρ₀_pos.le) (Real.exp_pos _).le
    calc ∏ i : Fin n, (hH.eigenvalues i / ρ₀)
        ≤ ∏ i : Fin n, Real.exp (hH.eigenvalues i / ρ₀ - 1) := hstep Finset.univ
      _ = Real.exp (∑ i : Fin n, (hH.eigenvalues i / ρ₀ - 1)) := (Real.exp_sum _ _).symm
      _ = Real.exp 0 := by
          congr 1
          rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum_eig, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_div_cancel_right₀ _ hρ₀_pos.ne',
            sub_self]
      _ = 1 := Real.exp_zero
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    div_le_one (pow_pos hρ₀_pos n)] at hprod_le
  exact hprod_le

/-- Positivity, reality, and Hadamard bound `‖det palmKernel‖ ≤ ρ_*^n`. -/
theorem palmKernel_det_bounds (d : Dim) {n : ℕ} (y : Fin n → Fin d.toNat → ℝ) :
    let P := Matrix.of fun a b : Fin n => palmKernel d (y a) (y b)
    0 ≤ P.det.re ∧ P.det.im = 0 ∧ ‖P.det‖ ≤ (rhoStarConst d) ^ n := by
  intro P
  have hschur := palmKernel_schur_det d n y
  have hfb := fermiKernel_det_bounds_raw d (kappaConst d) (kappaConst_pos d)
    (Fin.cons (α := fun _ => Fin d.toNat → ℝ) 0 y)
  have hρ_pos : 0 < rhoStarConst d := rhoStarConst_pos d
  set Fdet : ℂ := (Matrix.of fun a b : Fin (n + 1) =>
    fermiKernel d (kappaConst d)
      (fun j => (Fin.cons (α := fun _ => Fin d.toNat → ℝ) 0 y a) j -
        (Fin.cons (α := fun _ => Fin d.toNat → ℝ) 0 y b) j)).det
  have hPeq : P.det = (((rhoStarConst d)⁻¹ : ℝ) : ℂ) * Fdet := by
    simpa [P, Fdet, Complex.ofReal_inv] using hschur
  have hre : P.det.re = (rhoStarConst d)⁻¹ * Fdet.re := by
    rw [hPeq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have him : P.det.im = 0 := by
    rw [hPeq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hfb.2.1, mul_zero]
  refine ⟨by rw [hre]; exact mul_nonneg (inv_nonneg.mpr hρ_pos.le) hfb.1, him, ?_⟩
  rw [hPeq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
  calc (rhoStarConst d)⁻¹ * ‖Fdet‖
      ≤ (rhoStarConst d)⁻¹ * (rhoStarConst d) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left hfb.2.2 (inv_nonneg.mpr hρ_pos.le)
    _ = (rhoStarConst d) ^ n := by
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hρ_pos.ne', one_mul]

/-! ## Part 2: Cube measure helpers, Campbell–Mecke map, and reduced Palm measure -/

private lemma isClosed_cube_carrier (d : ℕ) (ℓ : ℝ) :
    IsClosed {y : Fin d → ℝ | ∀ j : Fin d, |y j| ≤ ℓ / 2} := by
  have heq : {y : Fin d → ℝ | ∀ j : Fin d, |y j| ≤ ℓ / 2} =
      ⋂ j : Fin d, {y : Fin d → ℝ | |y j| ≤ ℓ / 2} := by
    ext y; simp
  rw [heq]
  exact isClosed_iInter fun j => isClosed_le (continuous_abs.comp (continuous_apply j)) continuous_const

private lemma cubeMeasure_apply {d : ℕ} {ℓ : ℝ} (s : Set (Cube d ℓ)) (hs : MeasurableSet s) :
    cubeMeasure d ℓ s = volume ((Subtype.val : Cube d ℓ → Fin d → ℝ) '' s) := by
  unfold cubeMeasure
  exact Measure.comap_apply Subtype.val Subtype.val_injective
    (fun t ht => (MeasurableEmbedding.subtype_coe (isClosed_cube_carrier d ℓ).measurableSet).measurableSet_image.mpr ht) _ hs

private lemma cube_subtype_image_univ (d : ℕ) (ℓ : ℝ) :
    (Subtype.val : Cube d ℓ → Fin d → ℝ) '' Set.univ =
      Set.univ.pi fun _ : Fin d => Set.Icc (-(ℓ / 2)) (ℓ / 2) := by
  ext y
  simp only [Set.image_univ, Set.mem_range, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  constructor
  · rintro ⟨⟨y', hy'⟩, rfl⟩ j; exact abs_le.mp (hy' j)
  · intro hy; exact ⟨⟨y, fun j => abs_le.mpr (hy j)⟩, rfl⟩

private lemma cubeMeasure_univ (d : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    cubeMeasure d ℓ Set.univ = ENNReal.ofReal (ℓ ^ d) := by
  rw [cubeMeasure_apply Set.univ MeasurableSet.univ]
  have himg : Subtype.val '' (Set.univ : Set (Cube d ℓ)) =
      Set.pi Set.univ fun _ : Fin d => Set.Icc (-(ℓ / 2)) (ℓ / 2) := by
    ext y
    simp only [Set.mem_image, Set.mem_pi, Set.mem_Icc]
    constructor
    · rintro ⟨⟨y', hy'⟩, _, rfl⟩ j _
      exact abs_le.mp (hy' j)
    · intro hy
      exact ⟨⟨y, fun j => abs_le.mpr (hy j (Set.mem_univ j))⟩, Set.mem_univ _, rfl⟩
  rw [himg, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, add_halves, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact (ENNReal.ofReal_pow hℓ d).symm

private lemma isFiniteMeasure_cubeMeasure (d : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    IsFiniteMeasure (cubeMeasure d ℓ) :=
  ⟨by rw [cubeMeasure_univ d hℓ]; exact ENNReal.ofReal_lt_top⟩

private lemma borelSpace_cube (d : ℕ) (ℓ : ℝ) : BorelSpace (Cube d ℓ) :=
  inferInstanceAs (BorelSpace {y : Fin d → ℝ // ∀ j : Fin d, |y j| ≤ ℓ / 2})

private lemma secondCountableTopology_cube (d : ℕ) (ℓ : ℝ) : SecondCountableTopology (Cube d ℓ) :=
  inferInstanceAs (SecondCountableTopology {y : Fin d → ℝ // ∀ j : Fin d, |y j| ≤ ℓ / 2})

private lemma measurableEmbedding_cube_val (d : ℕ) (ℓ : ℝ) :
    MeasurableEmbedding (Subtype.val : Cube d ℓ → Fin d → ℝ) :=
  MeasurableEmbedding.subtype_coe (isClosed_cube_carrier d ℓ).measurableSet

private lemma cubeMeasure_eq_comap_restrict (d : ℕ) (ℓ : ℝ) :
    cubeMeasure d ℓ = Measure.comap Subtype.val (volume : Measure (Fin d → ℝ)) := rfl

/-- Membership in the half-open unit cube `[-1/2, 1/2)^d`. -/
def inUnitHalfOpen {d : ℕ} (u : Fin d → ℝ) : Prop :=
  ∀ j : Fin d, -(1 / 2 : ℝ) ≤ u j ∧ u j < 1 / 2

instance {d : ℕ} (u : Fin d → ℝ) : Decidable (inUnitHalfOpen u) := by
  unfold inUnitHalfOpen; infer_instance

/-- Membership of `u - u₀` in the half-open cube `[-ℓ/2, ℓ/2)^d`. -/
def inShiftedHalfOpen {d : ℕ} (ℓ : ℝ) (u₀ u : Fin d → ℝ) : Prop :=
  ∀ j : Fin d, -(ℓ / 2) ≤ u j - u₀ j ∧ u j - u₀ j < ℓ / 2

instance {d : ℕ} (ℓ : ℝ) (u₀ u : Fin d → ℝ) : Decidable (inShiftedHalfOpen ℓ u₀ u) := by
  unfold inShiftedHalfOpen; infer_instance

/-- Sub-configuration `((ξ \ {x_{i₀}}) - x_{i₀}) ∩ [-ℓ/2, ℓ/2)^d` inside `PointConfig d ℓ`. -/
def shiftedSubConfig {d k : ℕ} (ℓ : ℝ) (x : Fin k → Cube d (ℓ + 2)) (i₀ : Fin k) :
    PointConfig d ℓ :=
  let S := (Finset.univ : Finset (Fin k)).filter fun i =>
    i ≠ i₀ ∧ inShiftedHalfOpen ℓ (x i₀).1 (x i).1
  let e := S.equivFin.symm
  ⟨S.card, Quotient.mk (symSetoid (Cube d ℓ) S.card) fun m =>
    ⟨fun j => (x (e m).1).1 j - (x i₀).1 j, fun j => by
      have hbd := ((Finset.mem_filter.mp (e m).2).2).2 j
      rw [abs_le]
      exact ⟨hbd.1, le_of_lt hbd.2⟩⟩⟩

private lemma shiftedSubConfig_comp_perm {d k : ℕ} (ℓ : ℝ)
    (x : Fin k → Cube d (ℓ + 2)) (σ : Equiv.Perm (Fin k)) (i₀ : Fin k) :
    shiftedSubConfig ℓ (x ∘ σ) i₀ = shiftedSubConfig ℓ x (σ i₀) := by
  unfold shiftedSubConfig
  dsimp only [Function.comp_apply]
  set S₁ := (Finset.univ : Finset (Fin k)).filter fun i =>
    i ≠ i₀ ∧ inShiftedHalfOpen ℓ (x (σ i₀)).1 (x (σ i)).1
  set S₂ := (Finset.univ : Finset (Fin k)).filter fun i =>
    i ≠ σ i₀ ∧ inShiftedHalfOpen ℓ (x (σ i₀)).1 (x i).1
  let hbij : ↥S₁ ≃ ↥S₂ :=
    { toFun := fun p => ⟨σ p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => (Finset.mem_filter.mp p.2).2.1 (σ.injective h),
        (Finset.mem_filter.mp p.2).2.2⟩⟩
      invFun := fun q => ⟨σ.symm q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => (Finset.mem_filter.mp q.2).2.1 (by rw [← h, σ.apply_symm_apply]),
        by simpa [σ.apply_symm_apply] using (Finset.mem_filter.mp q.2).2.2⟩⟩
      left_inv := fun p => Subtype.ext (σ.symm_apply_apply p.1)
      right_inv := fun q => Subtype.ext (σ.apply_symm_apply q.1) }
  have hcard : S₁.card = S₂.card := by
    simpa [Fintype.card_coe] using Fintype.card_congr hbij
  refine Sigma.ext hcard ?_
  have heq_cast : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (f₁ : Fin n₁ → Cube d ℓ) (f₂ : Fin n₂ → Cube d ℓ),
      (∃ τ : Fin n₁ ≃ Fin n₂, ∀ m, f₂ (τ m) = f₁ m) →
      HEq (Quotient.mk (symSetoid (Cube d ℓ) n₁) f₁) (Quotient.mk (symSetoid (Cube d ℓ) n₂) f₂) := by
    rintro n _ rfl f₁ f₂ ⟨τ, hτ⟩
    rw [heq_eq_eq]
    apply Quotient.sound
    exact ⟨τ.symm, funext fun m => by simpa using (hτ (τ.symm m)).symm⟩
  refine heq_cast S₁.card S₂.card hcard _ _ ?_
  refine ⟨S₁.equivFin.symm.trans (hbij.trans S₂.equivFin), fun m => ?_⟩
  apply Subtype.ext; funext j
  dsimp only [Equiv.trans_apply]
  rw [S₂.equivFin.symm_apply_apply]
  rfl

/-- Campbell–Mecke sum `∑_{u ∈ ξ ∩ [-1/2, 1/2)^d} Φ(((ξ \ {u}) - u) ∩ [-ℓ/2, ℓ/2)^d)`
for a complex-valued function `Φ : PointConfig d ℓ → ℂ`. -/
def campbellMeckeSumC {d : ℕ} (ℓ : ℝ) (Φ : PointConfig d ℓ → ℂ)
    (ξ : PointConfig d (ℓ + 2)) : ℂ :=
  Quotient.liftOn ξ.2
    (fun x : Fin ξ.1 → Cube d (ℓ + 2) =>
      ∑ i₀ : Fin ξ.1, if inUnitHalfOpen (x i₀).1 then Φ (shiftedSubConfig ℓ x i₀) else 0)
    (by
      intro x y ⟨σ, hσ⟩
      subst hσ
      refine (Equiv.sum_comp σ (fun i =>
        if inUnitHalfOpen (x i).1 then Φ (shiftedSubConfig ℓ x i) else 0)).symm.trans ?_
      refine Finset.sum_congr rfl fun i₀ _ => ?_
      dsimp only [Function.comp_apply]
      rw [shiftedSubConfig_comp_perm ℓ x σ i₀])

/-- Nonnegative `ℝ≥0∞`-valued Campbell–Mecke sum for measure construction. -/
def campbellMeckeSumENN {d : ℕ} (ℓ : ℝ) (g : PointConfig d ℓ → ℝ≥0∞)
    (ξ : PointConfig d (ℓ + 2)) : ℝ≥0∞ :=
  Quotient.liftOn ξ.2
    (fun x : Fin ξ.1 → Cube d (ℓ + 2) =>
      ∑ i₀ : Fin ξ.1, if inUnitHalfOpen (x i₀).1 then g (shiftedSubConfig ℓ x i₀) else 0)
    (by
      intro x y ⟨σ, hσ⟩
      subst hσ
      refine (Equiv.sum_comp σ (fun i =>
        if inUnitHalfOpen (x i).1 then g (shiftedSubConfig ℓ x i) else 0)).symm.trans ?_
      refine Finset.sum_congr rfl fun i₀ _ => ?_
      dsimp only [Function.comp_apply]
      rw [shiftedSubConfig_comp_perm ℓ x σ i₀])

lemma clampCoord_mem {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (t : ℝ) :
    |max (-(ℓ / 2)) (min (ℓ / 2) t)| ≤ ℓ / 2 := by
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

/-- Continuous clamp `ℝ^d → Cube d ℓ` agreeing with the identity on `[-ℓ/2, ℓ/2]^d`. -/
def clampCube {d : ℕ} (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (u : Fin d → ℝ) : Cube d ℓ :=
  ⟨fun j => max (-(ℓ / 2)) (min (ℓ / 2) (u j)), fun j => clampCoord_mem hℓ (u j)⟩

private lemma clampCube_continuous {d : ℕ} (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    Continuous (clampCube (d := d) ℓ hℓ) :=
  Continuous.subtype_mk
    (continuous_pi fun j => continuous_const.max (continuous_const.min (continuous_apply j))) _

private lemma clampCube_eq_of_mem {d : ℕ} (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (u : Fin d → ℝ)
    (hu : ∀ j : Fin d, |u j| ≤ ℓ / 2) :
    (clampCube ℓ hℓ u).1 = u := by
  funext j
  have h := abs_le.mp (hu j)
  simp only [clampCube, min_eq_right h.2, max_eq_right h.1]

private lemma measurable_inUnitHalfOpen {d : ℕ} {ℓ : ℝ} :
    MeasurableSet {y : Cube d (ℓ + 2) | inUnitHalfOpen y.1} := by
  have h : {y : Cube d (ℓ + 2) | inUnitHalfOpen y.1} =
      ⋂ j : Fin d, {y : Cube d (ℓ + 2) | -(1 / 2 : ℝ) ≤ y.1 j} ∩
        {y : Cube d (ℓ + 2) | y.1 j < 1 / 2} := by
    ext y; simp [inUnitHalfOpen]
  rw [h]
  refine MeasurableSet.iInter fun j => MeasurableSet.inter ?_ ?_
  · exact isClosed_le continuous_const ((continuous_apply j).comp continuous_subtype_val) |>.measurableSet
  · exact isOpen_lt ((continuous_apply j).comp continuous_subtype_val) continuous_const |>.measurableSet

private lemma measurable_inShiftedHalfOpen {d k : ℕ} (ℓ : ℝ) (i₀ i : Fin k) :
    MeasurableSet {x : Fin k → Cube d (ℓ + 2) | inShiftedHalfOpen ℓ (x i₀).1 (x i).1} := by
  haveI : BorelSpace (Cube d (ℓ + 2)) := borelSpace_cube d (ℓ + 2)
  haveI : SecondCountableTopology (Cube d (ℓ + 2)) := secondCountableTopology_cube d (ℓ + 2)
  haveI : BorelSpace (Fin k → Cube d (ℓ + 2)) := Pi.borelSpace
  have h : {x : Fin k → Cube d (ℓ + 2) | inShiftedHalfOpen ℓ (x i₀).1 (x i).1} =
      ⋂ j : Fin d,
        {x : Fin k → Cube d (ℓ + 2) | -(ℓ / 2) ≤ (x i).1 j - (x i₀).1 j} ∩
        {x : Fin k → Cube d (ℓ + 2) | (x i).1 j - (x i₀).1 j < ℓ / 2} := by
    ext x; simp [inShiftedHalfOpen]
  rw [h]
  refine MeasurableSet.iInter fun j => MeasurableSet.inter ?_ ?_
  · have hc : Continuous fun x : Fin k → Cube d (ℓ + 2) => (x i).1 j - (x i₀).1 j :=
      Continuous.sub ((continuous_apply j).comp (continuous_subtype_val.comp (continuous_apply i)))
        ((continuous_apply j).comp (continuous_subtype_val.comp (continuous_apply i₀)))
    exact (isClosed_le continuous_const hc).measurableSet
  · have hc : Continuous fun x : Fin k → Cube d (ℓ + 2) => (x i).1 j - (x i₀).1 j :=
      Continuous.sub ((continuous_apply j).comp (continuous_subtype_val.comp (continuous_apply i)))
        ((continuous_apply j).comp (continuous_subtype_val.comp (continuous_apply i₀)))
    exact (isOpen_lt hc continuous_const).measurableSet

private lemma measurable_shiftedSubConfig {d k : ℕ} (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (i₀ : Fin k) :
    Measurable fun x : Fin k → Cube d (ℓ + 2) => shiftedSubConfig ℓ x i₀ := by
  haveI : BorelSpace (Cube d (ℓ + 2)) := borelSpace_cube d (ℓ + 2)
  haveI : SecondCountableTopology (Cube d (ℓ + 2)) := secondCountableTopology_cube d (ℓ + 2)
  haveI : BorelSpace (Fin k → Cube d (ℓ + 2)) := Pi.borelSpace
  intro A hA
  let region : Finset (Fin k) → Set (Fin k → Cube d (ℓ + 2)) := fun S =>
    {x | (Finset.univ.filter fun i => i ≠ i₀ ∧ inShiftedHalfOpen ℓ (x i₀).1 (x i).1) = S}
  have hreg_meas : ∀ S : Finset (Fin k), MeasurableSet (region S) := by
    intro S
    have heq : region S =
        (⋂ i ∈ S, {x | i ≠ i₀ ∧ inShiftedHalfOpen ℓ (x i₀).1 (x i).1}) ∩
        (⋂ i ∈ Sᶜ, {x | ¬(i ≠ i₀ ∧ inShiftedHalfOpen ℓ (x i₀).1 (x i).1)}) := by
      ext x
      simp only [region, Set.mem_setOf_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl]
      constructor
      · intro h; exact ⟨fun i hi => (h i).mpr hi, fun i hi => mt (h i).mp hi⟩
      · rintro ⟨h1, h2⟩ i; exact ⟨fun h => by_contra fun hnot => h2 i hnot h, h1 i⟩
    rw [heq]
    refine MeasurableSet.inter ?_ ?_
    · refine Finset.measurableSet_biInter S fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi; simp
      · have : {x : Fin k → Cube d (ℓ + 2) | i ≠ i₀ ∧ inShiftedHalfOpen ℓ (x i₀).1 (x i).1} =
            {x | inShiftedHalfOpen ℓ (x i₀).1 (x i).1} := by ext x; simp [hi]
        rw [this]; exact measurable_inShiftedHalfOpen ℓ i₀ i
    · refine Finset.measurableSet_biInter Sᶜ fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi; simp
      · have : {x : Fin k → Cube d (ℓ + 2) | ¬(i ≠ i₀ ∧ inShiftedHalfOpen ℓ (x i₀).1 (x i).1)} =
            {x | inShiftedHalfOpen ℓ (x i₀).1 (x i).1}ᶜ := by ext x; simp [hi]
        rw [this]; exact (measurable_inShiftedHalfOpen ℓ i₀ i).compl
  have hclamp_eq : ∀ (x : Fin k → Cube d (ℓ + 2)) (S : Finset (Fin k)),
      (Finset.univ.filter fun i => i ≠ i₀ ∧ inShiftedHalfOpen ℓ (x i₀).1 (x i).1) = S →
      shiftedSubConfig ℓ x i₀ =
        (⟨S.card, Quotient.mk (symSetoid (Cube d ℓ) S.card) fun m =>
          clampCube ℓ hℓ (fun j => (x (S.equivFin.symm m).1).1 j - (x i₀).1 j)⟩ :
          PointConfig d ℓ) := by
    intro x S hS
    unfold shiftedSubConfig
    subst hS
    refine Sigma.ext rfl (heq_of_eq ?_)
    refine congrArg (Quotient.mk (symSetoid (Cube d ℓ) _)) (funext fun m => ?_)
    apply Subtype.ext
    have hbd : ∀ j' : Fin d,
        |(x ((Finset.univ.filter fun i =>
          i ≠ i₀ ∧ inShiftedHalfOpen ℓ (x i₀).1 (x i).1).equivFin.symm m).1).1 j' - (x i₀).1 j'| ≤ ℓ / 2 := fun j' => by
      have h' := ((Finset.mem_filter.mp ((Finset.univ.filter fun i =>
        i ≠ i₀ ∧ inShiftedHalfOpen ℓ (x i₀).1 (x i).1).equivFin.symm m).2).2).2 j'
      rw [abs_le]; exact ⟨h'.1, le_of_lt h'.2⟩
    exact (clampCube_eq_of_mem ℓ hℓ _ hbd).symm
  have hpre : (fun x : Fin k → Cube d (ℓ + 2) => shiftedSubConfig ℓ x i₀) ⁻¹' A =
      ⋃ S : Finset (Fin k), region S ∩
        ((fun x : Fin k → Cube d (ℓ + 2) =>
          (⟨S.card, Quotient.mk (symSetoid (Cube d ℓ) S.card) fun m =>
            clampCube ℓ hℓ (fun j => (x (S.equivFin.symm m).1).1 j - (x i₀).1 j)⟩ :
            PointConfig d ℓ)) ⁻¹' A) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      refine ⟨Finset.univ.filter fun i => i ≠ i₀ ∧ inShiftedHalfOpen ℓ (x i₀).1 (x i).1, rfl, ?_⟩
      rwa [← hclamp_eq x _ rfl]
    · rintro ⟨S, hS, hx⟩
      rwa [hclamp_eq x S hS]
  rw [hpre]
  refine MeasurableSet.iUnion fun S => (hreg_meas S).inter ?_
  have hcont : Continuous fun x : Fin k → Cube d (ℓ + 2) =>
      (⟨S.card, Quotient.mk (symSetoid (Cube d ℓ) S.card) fun m =>
        clampCube ℓ hℓ (fun j => (x (S.equivFin.symm m).1).1 j - (x i₀).1 j)⟩ :
        PointConfig d ℓ) := by
    refine continuous_sigmaMk.comp (continuous_quotient_mk'.comp (continuous_pi fun m => ?_))
    exact (clampCube_continuous ℓ hℓ).comp (continuous_pi fun j =>
      Continuous.sub
        ((continuous_apply j).comp (continuous_subtype_val.comp (continuous_apply (S.equivFin.symm m).1)))
        ((continuous_apply j).comp (continuous_subtype_val.comp (continuous_apply i₀))))
  exact hcont.measurable hA

private lemma isFsigma_of_isOpen {X : Type*} [PseudoMetricSpace X] {U : Set X} (hU : IsOpen U) :
    ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ U = ⋃ n, F n := by
  by_cases hUc : Uᶜ = ∅
  · have hUu : U = Set.univ := by
      ext x; simp only [Set.mem_univ, iff_true]
      by_contra hx; exact Set.eq_empty_iff_forall_notMem.mp hUc x hx
    exact ⟨fun _ => Set.univ, fun _ => isClosed_univ, by rw [hUu, Set.iUnion_const]⟩
  · have hne : Uᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hUc
    refine ⟨fun n => {x : X | (1 : ℝ) / ((n : ℝ) + 1) ≤ Metric.infDist x Uᶜ},
      fun n => isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ), ?_⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · intro hx
      have hpos : 0 < Metric.infDist x Uᶜ := by
        rw [← hU.isClosed_compl.notMem_iff_infDist_pos hne]
        exact fun h => h hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact ⟨n, hn.le⟩
    · rintro ⟨n, hn⟩
      have hpos : 0 < Metric.infDist x Uᶜ := lt_of_lt_of_le (by positivity) hn
      have hnot : x ∉ Uᶜ := (hU.isClosed_compl.notMem_iff_infDist_pos hne).mpr hpos
      exact not_not.mp hnot

private lemma isFsigma_inter {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ A = ⋃ n, F n)
    (hB : ∃ G : ℕ → Set X, (∀ n, IsClosed (G n)) ∧ B = ⋃ n, G n) :
    ∃ H : ℕ → Set X, (∀ n, IsClosed (H n)) ∧ A ∩ B = ⋃ n, H n := by
  rcases hA with ⟨F, hFc, rfl⟩
  rcases hB with ⟨G, hGc, rfl⟩
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  refine ⟨fun n => F (e n).1 ∩ G (e n).2, fun n => (hFc _).inter (hGc _), ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨e.symm (a, b), by simpa using ha, by simpa using hb⟩
  · rintro ⟨n, ha, hb⟩
    exact ⟨⟨(e n).1, ha⟩, ⟨(e n).2, hb⟩⟩

private lemma isFsigma_union {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ A = ⋃ n, F n)
    (hB : ∃ G : ℕ → Set X, (∀ n, IsClosed (G n)) ∧ B = ⋃ n, G n) :
    ∃ H : ℕ → Set X, (∀ n, IsClosed (H n)) ∧ A ∪ B = ⋃ n, H n := by
  rcases hA with ⟨F, hFc, rfl⟩
  rcases hB with ⟨G, hGc, rfl⟩
  refine ⟨fun n => if n % 2 = 0 then F (n / 2) else G (n / 2), fun n => by
    dsimp only; split_ifs; exact hFc _; exact hGc _, ?_⟩
  ext x
  simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
    · exact ⟨2 * a, by simp [ha]⟩
    · refine ⟨2 * b + 1, ?_⟩
      have h1 : (2 * b + 1) % 2 ≠ 0 := by omega
      have h2 : (2 * b + 1) / 2 = b := by omega
      simp [h1, h2, hb]
  · rintro ⟨n, hn⟩
    by_cases h : n % 2 = 0
    · rw [if_pos h] at hn; exact Or.inl ⟨n / 2, hn⟩
    · rw [if_neg h] at hn; exact Or.inr ⟨n / 2, hn⟩

private lemma isFsigma_finset_biInter {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (A : ι → Set X)
    (hA : ∀ i ∈ s, ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ A i = ⋃ n, F n) :
    ∃ H : ℕ → Set X, (∀ n, IsClosed (H n)) ∧ (⋂ i ∈ s, A i) = ⋃ n, H n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Set.univ, fun _ => isClosed_univ, by simp [Set.iUnion_const]⟩
  | insert a s ha ih =>
    have h1 := hA a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have heq : (⋂ i ∈ insert a s, A i) = A a ∩ (⋂ i ∈ s, A i) := by
      ext x; simp
    rw [heq]
    exact isFsigma_inter h1 h2

private lemma isFsigma_finset_biUnion {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (A : ι → Set X)
    (hA : ∀ i ∈ s, ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ A i = ⋃ n, F n) :
    ∃ H : ℕ → Set X, (∀ n, IsClosed (H n)) ∧ (⋃ i ∈ s, A i) = ⋃ n, H n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, fun _ => isClosed_empty, by simp⟩
  | insert a s ha ih =>
    have h1 := hA a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have heq : (⋃ i ∈ insert a s, A i) = A a ∪ (⋃ i ∈ s, A i) := by
      ext x; simp
    rw [heq]
    exact isFsigma_union h1 h2

private lemma isFsigma_of_isClosed {X : Type*} [TopologicalSpace X] {F : Set X} (hF : IsClosed F) :
    ∃ G : ℕ → Set X, (∀ n, IsClosed (G n)) ∧ F = ⋃ n, G n :=
  ⟨fun _ => F, fun _ => hF, (Set.iUnion_const F).symm⟩

private lemma monotone_eq_of_perm {α : Type*} [LinearOrder α] {k : ℕ}
    {f g : Fin k → α} (hf : Monotone f) (hg : Monotone g) (σ : Equiv.Perm (Fin k))
    (h : f ∘ σ = g) : f = g := by
  funext i
  have hcard_lt : ∀ (a : α),
      (Finset.univ.filter fun j : Fin k => f j < a).card =
      (Finset.univ.filter fun j : Fin k => g j < a).card := fun a => by
    refine Finset.card_bij (fun j _ => σ.symm j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have : g (σ.symm j) = f j := by
        have := congrFun h (σ.symm j)
        simpa using this.symm
      rwa [this]
    · intro j₁ _ j₂ _ heq; exact σ.symm.injective heq
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨σ j, ?_, σ.symm_apply_apply j⟩
      have hj' : f (σ j) = g j := congrFun h j
      rwa [hj']
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub1 : (Finset.univ.filter fun j : Fin k => j ≤ i) ⊆
        (Finset.univ.filter fun j : Fin k => f j < g i) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_of_le_of_lt (hf hj) hlt
    have hsub2 : (Finset.univ.filter fun j : Fin k => g j < g i) ⊆
        (Finset.univ.filter fun j : Fin k => j < i) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      exact not_lt_of_ge (hg (le_of_not_gt hge)) hj
    have hc1 : i.val + 1 ≤ (Finset.univ.filter fun j : Fin k => f j < g i).card := by
      calc i.val + 1 = (Finset.univ.filter fun j : Fin k => j ≤ i).card := by
            rw [show (Finset.univ.filter fun j : Fin k => j ≤ i) = Finset.Iic i by ext j; simp,
              Fin.card_Iic]
        _ ≤ _ := Finset.card_le_card hsub1
    have hc2 : (Finset.univ.filter fun j : Fin k => g j < g i).card ≤ i.val := by
      calc _ ≤ (Finset.univ.filter fun j : Fin k => j < i).card := Finset.card_le_card hsub2
        _ = i.val := by
            rw [show (Finset.univ.filter fun j : Fin k => j < i) = Finset.Iio i by ext j; simp,
              Fin.card_Iio]
    rw [hcard_lt (g i)] at hc1
    omega
  · have hsub1 : (Finset.univ.filter fun j : Fin k => j ≤ i) ⊆
        (Finset.univ.filter fun j : Fin k => g j < f i) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_of_le_of_lt (hg hj) hgt
    have hsub2 : (Finset.univ.filter fun j : Fin k => f j < f i) ⊆
        (Finset.univ.filter fun j : Fin k => j < i) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      exact not_lt_of_ge (hf (le_of_not_gt hge)) hj
    have hc1 : i.val + 1 ≤ (Finset.univ.filter fun j : Fin k => g j < f i).card := by
      calc i.val + 1 = (Finset.univ.filter fun j : Fin k => j ≤ i).card := by
            rw [show (Finset.univ.filter fun j : Fin k => j ≤ i) = Finset.Iic i by ext j; simp,
              Fin.card_Iic]
        _ ≤ _ := Finset.card_le_card hsub1
    have hc2 : (Finset.univ.filter fun j : Fin k => f j < f i).card ≤ i.val := by
      calc _ ≤ (Finset.univ.filter fun j : Fin k => j < i).card := Finset.card_le_card hsub2
        _ = i.val := by
            rw [show (Finset.univ.filter fun j : Fin k => j < i) = Finset.Iio i by ext j; simp,
              Fin.card_Iio]
    rw [← hcard_lt (f i)] at hc1
    omega

private lemma isClosed_quotient_image {d k : ℕ} {ℓ : ℝ} {F : Set (Fin k → Cube d ℓ)}
    (hF : IsClosed F) :
    IsClosed (Quotient.mk (symSetoid (Cube d ℓ) k) '' F) := by
  letI : Setoid (Fin k → Cube d ℓ) := symSetoid (Cube d ℓ) k
  rw [← isOpen_compl_iff, isOpen_coinduced]
  rw [Set.preimage_compl, isOpen_compl_iff]
  have heq : Quotient.mk' ⁻¹' (Quotient.mk (symSetoid (Cube d ℓ) k) '' F) =
      ⋃ σ : Equiv.Perm (Fin k), (fun x : Fin k → Cube d ℓ => x ∘ σ) ⁻¹' F := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨σ, hσ⟩ := Quotient.exact hxy
      exact ⟨σ.symm, by
        have : x ∘ σ.symm = y := by
          rw [← hσ, Function.comp_assoc, Equiv.self_comp_symm]; rfl
        rwa [this]⟩
    · rintro ⟨σ, hσ⟩
      exact ⟨x ∘ σ, hσ, Quotient.sound ⟨σ.symm, by rw [Function.comp_assoc, Equiv.self_comp_symm]; rfl⟩⟩
  rw [heq]
  refine isClosed_iUnion_of_finite fun σ => ?_
  have hcont : Continuous fun x : Fin k → Cube d ℓ => x ∘ σ :=
    continuous_pi fun i => continuous_apply (σ i)
  exact hF.preimage hcont

private lemma measurable_of_quotient_lift {d : ℕ} {ℓ : ℝ} {β : Type*} [MeasurableSpace β]
    (f : PointConfig d ℓ → β)
    (hf : ∀ k : ℕ, Measurable fun x : Fin k → Cube d ℓ =>
      f ⟨k, Quotient.mk (symSetoid (Cube d ℓ) k) x⟩) :
    Measurable f := by
  haveI : BorelSpace (Cube d ℓ) := borelSpace_cube d ℓ
  haveI : SecondCountableTopology (Cube d ℓ) := secondCountableTopology_cube d ℓ
  letI : PseudoMetricSpace (Cube d ℓ) :=
    inferInstanceAs (PseudoMetricSpace {y : Fin d → ℝ // ∀ j : Fin d, |y j| ≤ ℓ / 2})
  intro A hA
  have hdecomp : f ⁻¹' A =
      ⋃ k : ℕ, (Sigma.mk (β := fun k => Quotient (symSetoid (Cube d ℓ) k)) k) ''
        {q : Quotient (symSetoid (Cube d ℓ) k) | f ⟨k, q⟩ ∈ A} := by
    ext ⟨k, q⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · intro h; exact ⟨k, q, h, rfl⟩
    · rintro ⟨k', q', hq', hmk⟩
      cases hmk
      exact hq'
  rw [hdecomp]
  refine MeasurableSet.iUnion fun k => ?_
  let D : Set (Fin k → Cube d ℓ) :=
    {x | Monotone fun i : Fin k => toLex (x i).1}
  have hD_fsigma : ∃ F : ℕ → Set (Fin k → Cube d ℓ), (∀ n, IsClosed (F n)) ∧ D = ⋃ n, F n := by
    let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 ≤ p.2
    have hD_eq : D = ⋂ p ∈ pairs,
        {x : Fin k → Cube d ℓ | toLex (x p.1).1 ≤ toLex (x p.2).1} := by
      ext x
      simp only [D, Set.mem_setOf_eq, Set.mem_iInter, pairs, Finset.mem_filter, Finset.mem_univ,
        true_and, Monotone]
      exact ⟨fun h p hp => h hp, fun h a b hab => h (a, b) hab⟩
    rw [hD_eq]
    refine isFsigma_finset_biInter pairs _ fun p _ => ?_
    have hlex : {x : Fin k → Cube d ℓ | toLex (x p.1).1 ≤ toLex (x p.2).1} =
        {x : Fin k → Cube d ℓ | (x p.1).1 = (x p.2).1} ∪
        ⋃ j₀ ∈ (Finset.univ : Finset (Fin d)),
          ((⋂ j ∈ (Finset.univ.filter fun j : Fin d => j < j₀),
              {x : Fin k → Cube d ℓ | (x p.1).1 j = (x p.2).1 j}) ∩
            {x : Fin k → Cube d ℓ | (x p.1).1 j₀ < (x p.2).1 j₀}) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_iInter, Finset.mem_univ, Finset.mem_filter, true_and, exists_prop]
      rw [le_iff_eq_or_lt]
      change (toLex (x p.1).1 = toLex (x p.2).1 ∨
          ∃ j₀, (∀ j < j₀, (x p.1).1 j = (x p.2).1 j) ∧ (x p.1).1 j₀ < (x p.2).1 j₀) ↔ _
      constructor
      · rintro (heq | ⟨j₀, hlt, hgt⟩)
        · exact Or.inl (congrArg ofLex heq)
        · exact Or.inr ⟨j₀, fun j hj => hlt j hj, hgt⟩
      · rintro (heq | ⟨j₀, hlt, hgt⟩)
        · exact Or.inl (congrArg toLex heq)
        · exact Or.inr ⟨j₀, fun j hj => hlt j hj, hgt⟩
    rw [hlex]
    refine isFsigma_union ?_ ?_
    · refine isFsigma_of_isClosed (isClosed_eq ?_ ?_)
      · exact continuous_subtype_val.comp (continuous_apply p.1)
      · exact continuous_subtype_val.comp (continuous_apply p.2)
    · refine isFsigma_finset_biUnion Finset.univ _ fun j₀ _ => ?_
      refine isFsigma_inter ?_ ?_
      · refine isFsigma_finset_biInter _ _ fun j _ => ?_
        refine isFsigma_of_isClosed (isClosed_eq ?_ ?_)
        · exact (continuous_apply j).comp (continuous_subtype_val.comp (continuous_apply p.1))
        · exact (continuous_apply j).comp (continuous_subtype_val.comp (continuous_apply p.2))
      · refine isFsigma_of_isOpen (isOpen_lt ?_ ?_)
        · exact (continuous_apply j₀).comp (continuous_subtype_val.comp (continuous_apply p.1))
        · exact (continuous_apply j₀).comp (continuous_subtype_val.comp (continuous_apply p.2))
  have hsurj : ∀ q : Quotient (symSetoid (Cube d ℓ) k),
      ∃ x ∈ D, Quotient.mk (symSetoid (Cube d ℓ) k) x = q := by
    intro q
    refine Quotient.inductionOn q fun x => ?_
    let σ := Tuple.sort (fun i : Fin k => toLex (x i).1)
    refine ⟨x ∘ σ, ?_, ?_⟩
    · exact Tuple.monotone_sort (fun i : Fin k => toLex (x i).1)
    · exact Quotient.sound ⟨σ.symm, by rw [Function.comp_assoc, Equiv.self_comp_symm]; rfl⟩
  let sortRep : Quotient (symSetoid (Cube d ℓ) k) → (Fin k → Cube d ℓ) :=
    fun q => Classical.choose (hsurj q)
  have hsort_mem : ∀ q, sortRep q ∈ D := fun q => (Classical.choose_spec (hsurj q)).1
  have hsort_mk : ∀ q, Quotient.mk (symSetoid (Cube d ℓ) k) (sortRep q) = q :=
    fun q => (Classical.choose_spec (hsurj q)).2
  have hsort_uniq : ∀ x ∈ D, sortRep (Quotient.mk (symSetoid (Cube d ℓ) k) x) = x := by
    intro x hx
    have hq := hsort_mk (Quotient.mk (symSetoid (Cube d ℓ) k) x)
    obtain ⟨σ, hσ⟩ := Quotient.exact hq
    have hlex_eq : (fun i => toLex (sortRep (Quotient.mk (symSetoid (Cube d ℓ) k) x) i).1) =
        (fun i => toLex (x i).1) :=
      monotone_eq_of_perm (hsort_mem _) hx σ
        (funext fun i => congrArg (fun c : Cube d ℓ => toLex c.1) (congrFun hσ i))
    funext i
    apply Subtype.ext
    exact congrFun hlex_eq i
  have hsort_meas : @Measurable (Quotient (symSetoid (Cube d ℓ) k)) (Fin k → Cube d ℓ)
      (borel _) inferInstance sortRep := by
    haveI : BorelSpace (Fin k → Cube d ℓ) := Pi.borelSpace
    letI : MeasurableSpace (Quotient (symSetoid (Cube d ℓ) k)) := borel _
    haveI : BorelSpace (Quotient (symSetoid (Cube d ℓ) k)) := ⟨rfl⟩
    refine measurable_of_isOpen fun U hU => ?_
    have hpre_eq : sortRep ⁻¹' U = Quotient.mk (symSetoid (Cube d ℓ) k) '' (D ∩ U) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff]
      constructor
      · intro hq; exact ⟨sortRep q, ⟨hsort_mem q, hq⟩, hsort_mk q⟩
      · rintro ⟨x, ⟨hxD, hxU⟩, rfl⟩; rwa [hsort_uniq x hxD]
    rw [hpre_eq]
    obtain ⟨G, hGc, hGeq⟩ := isFsigma_inter hD_fsigma (isFsigma_of_isOpen hU)
    rw [hGeq, Set.image_iUnion]
    exact MeasurableSet.iUnion fun n => (isClosed_quotient_image (hGc n)).measurableSet
  have hslice_meas : @MeasurableSet (Quotient (symSetoid (Cube d ℓ) k)) (borel _)
      {q : Quotient (symSetoid (Cube d ℓ) k) | f ⟨k, q⟩ ∈ A} := by
    have heq : {q : Quotient (symSetoid (Cube d ℓ) k) | f ⟨k, q⟩ ∈ A} =
        sortRep ⁻¹' ((fun x : Fin k → Cube d ℓ =>
          f ⟨k, Quotient.mk (symSetoid (Cube d ℓ) k) x⟩) ⁻¹' A) := by
      ext q; simp only [Set.mem_setOf_eq, Set.mem_preimage, hsort_mk]
    rw [heq]
    exact hsort_meas (hf k hA)
  letI : MeasurableSpace (Quotient (symSetoid (Cube d ℓ) k)) := borel _
  haveI : BorelSpace (Quotient (symSetoid (Cube d ℓ) k)) := ⟨rfl⟩
  have hmk_emb : MeasurableEmbedding
      (Sigma.mk (β := fun k => Quotient (symSetoid (Cube d ℓ) k)) k) :=
    (Topology.IsOpenEmbedding.sigmaMk (σ := fun k => Quotient (symSetoid (Cube d ℓ) k))).measurableEmbedding
  exact hmk_emb.measurableSet_image.mpr hslice_meas

/-! ## Part 3: Reduced Palm measure, Campbell–Mecke, and Shirai–Takahashi theorem -/

private lemma measurable_campbellMeckeSumENN {d : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {g : PointConfig d ℓ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (campbellMeckeSumENN ℓ g) := by
  haveI : BorelSpace (Cube d (ℓ + 2)) := borelSpace_cube d (ℓ + 2)
  haveI : SecondCountableTopology (Cube d (ℓ + 2)) := secondCountableTopology_cube d (ℓ + 2)
  haveI : BorelSpace (Fin 0 → Cube d (ℓ + 2)) := Pi.borelSpace
  refine measurable_of_quotient_lift _ fun k => ?_
  haveI : BorelSpace (Fin k → Cube d (ℓ + 2)) := Pi.borelSpace
  change Measurable fun x : Fin k → Cube d (ℓ + 2) =>
    ∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then g (shiftedSubConfig ℓ x i₀) else 0
  refine Finset.measurable_sum Finset.univ fun i₀ _ => ?_
  have hset : MeasurableSet {x : Fin k → Cube d (ℓ + 2) | inUnitHalfOpen (x i₀).1} :=
    measurable_inUnitHalfOpen.preimage (measurable_pi_apply i₀)
  exact Measurable.ite hset (hg.comp (measurable_shiftedSubConfig ℓ hℓ i₀)) measurable_const

private lemma measurable_campbellMeckeSumC {d : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {Φ : PointConfig d ℓ → ℂ} (hΦ : Measurable Φ) :
    Measurable (campbellMeckeSumC ℓ Φ) := by
  haveI : BorelSpace (Cube d (ℓ + 2)) := borelSpace_cube d (ℓ + 2)
  haveI : SecondCountableTopology (Cube d (ℓ + 2)) := secondCountableTopology_cube d (ℓ + 2)
  refine measurable_of_quotient_lift _ fun k => ?_
  haveI : BorelSpace (Fin k → Cube d (ℓ + 2)) := Pi.borelSpace
  change Measurable fun x : Fin k → Cube d (ℓ + 2) =>
    ∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then Φ (shiftedSubConfig ℓ x i₀) else 0
  refine Finset.measurable_sum Finset.univ fun i₀ _ => ?_
  have hset : MeasurableSet {x : Fin k → Cube d (ℓ + 2) | inUnitHalfOpen (x i₀).1} :=
    measurable_inUnitHalfOpen.preimage (measurable_pi_apply i₀)
  exact Measurable.ite hset (hΦ.comp (measurable_shiftedSubConfig ℓ hℓ i₀)) measurable_const

/-- The stationary Fermi DPP `μ_Xi` on `Cube d (ℓ + 2)` from `HubbardFerro.Hooks.hook_D7_dpp_exists_unique`. -/
def fermiDPP (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ProbabilityMeasure (PointConfig d.toNat (ℓ + 2)) :=
  Classical.choose (HubbardFerro.Hooks.hook_D7_dpp_exists_unique d (kappaConst d) (ℓ + 2) (kappaConst_pos d) (by linarith))

lemma fermiDPP_isDPP (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    IsDeterminantalProcess d (kappaConst d) (ℓ + 2) (fermiDPP d ℓ hℓ) :=
  (Classical.choose_spec
    (HubbardFerro.Hooks.hook_D7_dpp_exists_unique d (kappaConst d) (ℓ + 2) (kappaConst_pos d) (by linarith))).1

/-- Raw reduced Palm measure `μ_palm(A) = ρ_*⁻¹ ∫ ∑_{u ∈ ξ ∩ [-1/2, 1/2)^d} 1_A((ξ \ {u}) - u) dμ_Xi`. -/
def reducedPalmRawMeasure (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    Measure (PointConfig d.toNat ℓ) :=
  Measure.ofMeasurable
    (fun A _ => ENNReal.ofReal (rhoStarConst d)⁻¹ *
      ∫⁻ ξ, campbellMeckeSumENN ℓ (Set.indicator A 1) ξ
        ∂(fermiDPP d ℓ hℓ : Measure (PointConfig d.toNat (ℓ + 2))))
    (by
      have h0 : ∀ ξ, campbellMeckeSumENN ℓ (Set.indicator (∅ : Set (PointConfig d.toNat ℓ)) 1) ξ = 0 := by
        intro ⟨k, q⟩
        refine Quotient.inductionOn q fun x => ?_
        change (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then
          Set.indicator ∅ (1 : PointConfig d.toNat ℓ → ℝ≥0∞) (shiftedSubConfig ℓ x i₀) else 0) = 0
        simp
      simp_rw [h0]
      simp)
    (by
      intro f hf hdisj
      have hsum_eq : ∀ ξ : PointConfig d.toNat (ℓ + 2),
          campbellMeckeSumENN ℓ (Set.indicator (⋃ n, f n) 1) ξ =
            ∑' n : ℕ, campbellMeckeSumENN ℓ (Set.indicator (f n) 1) ξ := by
        intro ⟨k, q⟩
        refine Quotient.inductionOn q fun x => ?_
        change (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then
            Set.indicator (⋃ n, f n) (1 : PointConfig d.toNat ℓ → ℝ≥0∞) (shiftedSubConfig ℓ x i₀) else 0) =
          ∑' n : ℕ, ∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then
            Set.indicator (f n) (1 : PointConfig d.toNat ℓ → ℝ≥0∞) (shiftedSubConfig ℓ x i₀) else 0
        have htsum_fin : ∀ (t : Finset (Fin k)) (F : ℕ → Fin k → ℝ≥0∞),
            (∑ i ∈ t, ∑' n, F n i) = ∑' n, ∑ i ∈ t, F n i := by
          intro t F
          induction t using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            simp_rw [Finset.sum_insert ha]
            rw [ih, ENNReal.tsum_add]
        rw [← htsum_fin]
        refine Finset.sum_congr rfl fun i₀ _ => ?_
        by_cases hiu : inUnitHalfOpen (x i₀).1
        · simp only [hiu, ↓reduceIte]
          by_cases hmem : shiftedSubConfig ℓ x i₀ ∈ ⋃ n, f n
          · rw [Set.indicator_of_mem hmem]
            obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hmem
            rw [tsum_eq_single n₀]
            · simp [Set.indicator_of_mem hn₀]
            · intro n hne
              have hnot : shiftedSubConfig ℓ x i₀ ∉ f n :=
                Set.disjoint_left.mp (hdisj hne.symm) hn₀
              simp [Set.indicator_of_notMem hnot]
          · rw [Set.indicator_of_notMem hmem]
            symm
            refine ENNReal.tsum_eq_zero.mpr fun n => ?_
            have hnot : shiftedSubConfig ℓ x i₀ ∉ f n := fun hm => hmem (Set.mem_iUnion.mpr ⟨n, hm⟩)
            simp [Set.indicator_of_notMem hnot]
        · simp [hiu]
      simp_rw [hsum_eq]
      rw [lintegral_tsum (f := fun n ξ => campbellMeckeSumENN ℓ (Set.indicator (f n) 1) ξ)
        (fun n => (measurable_campbellMeckeSumENN hℓ.le (measurable_const.indicator (hf n))).aemeasurable),
        ENNReal.tsum_mul_left])

private lemma lintegral_reducedPalmRawMeasure (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ)
    {g : PointConfig d.toNat ℓ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ζ, g ζ ∂(reducedPalmRawMeasure d ℓ hℓ) =
      ENNReal.ofReal (rhoStarConst d)⁻¹ *
        ∫⁻ ξ, campbellMeckeSumENN ℓ g ξ
          ∂(fermiDPP d ℓ hℓ : Measure (PointConfig d.toNat (ℓ + 2))) := by
  have hsf : ∀ s : SimpleFunc (PointConfig d.toNat ℓ) ℝ≥0∞,
      ∫⁻ ζ, s ζ ∂(reducedPalmRawMeasure d ℓ hℓ) =
        ENNReal.ofReal (rhoStarConst d)⁻¹ *
          ∫⁻ ξ, campbellMeckeSumENN ℓ s ξ
            ∂(fermiDPP d ℓ hℓ : Measure (PointConfig d.toNat (ℓ + 2))) := by
    intro s
    refine SimpleFunc.induction (motive := fun s =>
      ∫⁻ ζ, s ζ ∂(reducedPalmRawMeasure d ℓ hℓ) =
        ENNReal.ofReal (rhoStarConst d)⁻¹ *
          ∫⁻ ξ, campbellMeckeSumENN ℓ s ξ
            ∂(fermiDPP d ℓ hℓ : Measure (PointConfig d.toNat (ℓ + 2)))) ?_ ?_ s
    · intro c A hA
      have hpt : (fun ζ : PointConfig d.toNat ℓ =>
          (SimpleFunc.piecewise A hA (SimpleFunc.const (PointConfig d.toNat ℓ) c)
            (SimpleFunc.const (PointConfig d.toNat ℓ) 0)) ζ) =
          Set.indicator A (fun _ => c) := by
        funext ζ
        by_cases hζ : ζ ∈ A <;> simp [SimpleFunc.piecewise_apply, hζ]
      have hconst : ∀ ξ, campbellMeckeSumENN ℓ
            ⇑(SimpleFunc.piecewise A hA (SimpleFunc.const (PointConfig d.toNat ℓ) c)
              (SimpleFunc.const (PointConfig d.toNat ℓ) 0)) ξ =
          c * campbellMeckeSumENN ℓ (Set.indicator A (fun _ => 1)) ξ := by
        intro ⟨k, q⟩
        refine Quotient.inductionOn q fun x => ?_
        change (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then
            (SimpleFunc.piecewise A hA (SimpleFunc.const (PointConfig d.toNat ℓ) c)
              (SimpleFunc.const (PointConfig d.toNat ℓ) 0)) (shiftedSubConfig ℓ x i₀) else 0) =
          c * ∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then
            Set.indicator A (fun _ : PointConfig d.toNat ℓ => (1 : ℝ≥0∞)) (shiftedSubConfig ℓ x i₀) else 0
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₀ _ => ?_
        by_cases hiu : inUnitHalfOpen (x i₀).1
        · by_cases hm : shiftedSubConfig ℓ x i₀ ∈ A <;>
            simp [hiu, hm, SimpleFunc.piecewise_apply, Set.indicator_of_mem, Set.indicator_of_notMem]
        · simp [hiu]
      have hlhs : ∫⁻ ζ, (SimpleFunc.piecewise A hA (SimpleFunc.const (PointConfig d.toNat ℓ) c)
            (SimpleFunc.const (PointConfig d.toNat ℓ) 0)) ζ
          ∂(reducedPalmRawMeasure d ℓ hℓ) = c * reducedPalmRawMeasure d ℓ hℓ A := by
        rw [hpt, lintegral_indicator hA, setLIntegral_const]
      have hrhs : ∫⁻ ξ, campbellMeckeSumENN ℓ
            ⇑(SimpleFunc.piecewise A hA (SimpleFunc.const (PointConfig d.toNat ℓ) c)
              (SimpleFunc.const (PointConfig d.toNat ℓ) 0)) ξ
          ∂(fermiDPP d ℓ hℓ : Measure (PointConfig d.toNat (ℓ + 2))) =
        c * ∫⁻ ξ, campbellMeckeSumENN ℓ (Set.indicator A (fun _ => 1)) ξ
          ∂(fermiDPP d ℓ hℓ : Measure (PointConfig d.toNat (ℓ + 2))) := by
        rw [lintegral_congr hconst,
          lintegral_const_mul c (measurable_campbellMeckeSumENN hℓ.le (measurable_const.indicator hA))]
      rw [hlhs, hrhs]
      unfold reducedPalmRawMeasure
      rw [Measure.ofMeasurable_apply _ hA]
      change c * (ENNReal.ofReal (rhoStarConst d)⁻¹ *
          ∫⁻ ξ, campbellMeckeSumENN ℓ (Set.indicator A (fun _ => 1)) ξ ∂_) =
        ENNReal.ofReal (rhoStarConst d)⁻¹ *
          (c * ∫⁻ ξ, campbellMeckeSumENN ℓ (Set.indicator A (fun _ => 1)) ξ ∂_)
      ring
    · intro f₁ f₂ _ h₁ h₂
      have hadd : campbellMeckeSumENN ℓ (⇑(f₁ + f₂)) =
          fun ξ => campbellMeckeSumENN ℓ f₁ ξ + campbellMeckeSumENN ℓ f₂ ξ := by
        funext ⟨k, q⟩
        refine Quotient.inductionOn q fun x => ?_
        change (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then
            f₁ (shiftedSubConfig ℓ x i₀) + f₂ (shiftedSubConfig ℓ x i₀) else 0) =
          (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then f₁ (shiftedSubConfig ℓ x i₀) else 0) +
          (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then f₂ (shiftedSubConfig ℓ x i₀) else 0)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i₀ _ => by split_ifs <;> simp
      have hlhs : ∫⁻ ζ, (f₁ + f₂) ζ ∂(reducedPalmRawMeasure d ℓ hℓ) =
          (∫⁻ ζ, f₁ ζ ∂(reducedPalmRawMeasure d ℓ hℓ)) +
          (∫⁻ ζ, f₂ ζ ∂(reducedPalmRawMeasure d ℓ hℓ)) :=
        lintegral_add_left f₁.measurable _
      rw [hlhs, h₁, h₂, hadd,
        lintegral_add_left (measurable_campbellMeckeSumENN hℓ.le f₁.measurable), mul_add]
  have hlim : g = fun ζ => ⨆ n : ℕ, SimpleFunc.eapprox g n ζ := by
    funext ζ; exact (SimpleFunc.iSup_eapprox_apply hg ζ).symm
  have hmono : Monotone (SimpleFunc.eapprox g) := SimpleFunc.monotone_eapprox g
  conv_lhs => rw [hlim]
  rw [lintegral_iSup (fun n => (SimpleFunc.eapprox g n).measurable) (fun i j hij ζ => hmono hij ζ)]
  have hcm_sup : campbellMeckeSumENN ℓ g =
      fun ξ => ⨆ n : ℕ, campbellMeckeSumENN ℓ (SimpleFunc.eapprox g n) ξ := by
    funext ⟨k, q⟩
    refine Quotient.inductionOn q fun x => ?_
    change (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then g (shiftedSubConfig ℓ x i₀) else 0) =
      ⨆ n : ℕ, ∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then
        SimpleFunc.eapprox g n (shiftedSubConfig ℓ x i₀) else 0
    have hsum_iSup : ∀ (s : Finset (Fin k)) (F : Fin k → ℕ → ℝ≥0∞),
        (∀ i, Monotone (F i)) →
        ∑ i ∈ s, ⨆ n, F i n = ⨆ n, ∑ i ∈ s, F i n := by
      intro s F hF
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih]
        simp_rw [Finset.sum_insert ha]
        apply le_antisymm
        · rw [ENNReal.add_iSup]
          refine iSup_le fun n₂ => ?_
          rw [ENNReal.iSup_add]
          refine iSup_le fun n₁ => ?_
          refine le_iSup_of_le (max n₁ n₂) ?_
          exact add_le_add (hF a (le_max_left _ _))
            (Finset.sum_le_sum fun i _ => hF i (le_max_right _ _))
        · refine iSup_le fun n => add_le_add (le_iSup (F a) n)
            (le_iSup (fun m => ∑ i ∈ s, F i m) n)
    have hpt : ∀ i₀ : Fin k,
        (if inUnitHalfOpen (x i₀).1 then g (shiftedSubConfig ℓ x i₀) else 0) =
          ⨆ n : ℕ, if inUnitHalfOpen (x i₀).1 then
            SimpleFunc.eapprox g n (shiftedSubConfig ℓ x i₀) else 0 := fun i₀ => by
      by_cases hiu : inUnitHalfOpen (x i₀).1
      · simp only [hiu, ↓reduceIte]; exact (SimpleFunc.iSup_eapprox_apply hg _).symm
      · simp [hiu]
    simp_rw [hpt]
    refine hsum_iSup Finset.univ _ fun i₀ m n hmn => ?_
    by_cases hiu : inUnitHalfOpen (x i₀).1
    · simp only [hiu, ↓reduceIte]; exact hmono hmn _
    · simp [hiu]
  rw [hcm_sup, lintegral_iSup
    (fun n => measurable_campbellMeckeSumENN hℓ.le (SimpleFunc.eapprox g n).measurable)
    (fun m n hmn ⟨k, q⟩ => Quotient.inductionOn q fun x => by
      change (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then
          SimpleFunc.eapprox g m (shiftedSubConfig ℓ x i₀) else 0) ≤
        ∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then
          SimpleFunc.eapprox g n (shiftedSubConfig ℓ x i₀) else 0
      refine Finset.sum_le_sum fun i₀ _ => ?_
      split_ifs
      · exact hmono hmn _
      · exact le_rfl),
    ENNReal.mul_iSup]
  refine iSup_congr fun n => hsf (SimpleFunc.eapprox g n)

/-- Real-valued Campbell–Mecke sum. -/
def campbellMeckeSumR {d : ℕ} (ℓ : ℝ) (f : PointConfig d ℓ → ℝ)
    (ξ : PointConfig d (ℓ + 2)) : ℝ :=
  Quotient.liftOn ξ.2
    (fun x : Fin ξ.1 → Cube d (ℓ + 2) =>
      ∑ i₀ : Fin ξ.1, if inUnitHalfOpen (x i₀).1 then f (shiftedSubConfig ℓ x i₀) else 0)
    (by
      intro x y ⟨σ, hσ⟩
      subst hσ
      refine (Equiv.sum_comp σ (fun i =>
        if inUnitHalfOpen (x i).1 then f (shiftedSubConfig ℓ x i) else 0)).symm.trans ?_
      refine Finset.sum_congr rfl fun i₀ _ => ?_
      dsimp only [Function.comp_apply]
      rw [shiftedSubConfig_comp_perm ℓ x σ i₀])

private lemma measurable_campbellMeckeSumR {d : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {f : PointConfig d ℓ → ℝ} (hf : Measurable f) :
    Measurable (campbellMeckeSumR ℓ f) := by
  haveI : BorelSpace (Cube d (ℓ + 2)) := borelSpace_cube d (ℓ + 2)
  haveI : SecondCountableTopology (Cube d (ℓ + 2)) := secondCountableTopology_cube d (ℓ + 2)
  refine measurable_of_quotient_lift _ fun k => ?_
  haveI : BorelSpace (Fin k → Cube d (ℓ + 2)) := Pi.borelSpace
  change Measurable fun x : Fin k → Cube d (ℓ + 2) =>
    ∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then f (shiftedSubConfig ℓ x i₀) else 0
  refine Finset.measurable_sum Finset.univ fun i₀ _ => ?_
  have hset : MeasurableSet {x : Fin k → Cube d (ℓ + 2) | inUnitHalfOpen (x i₀).1} :=
    measurable_inUnitHalfOpen.preimage (measurable_pi_apply i₀)
  exact Measurable.ite hset (hf.comp (measurable_shiftedSubConfig ℓ hℓ i₀)) measurable_const

private lemma integral_reducedPalmRawMeasure_nonneg (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ)
    {f : PointConfig d.toNat ℓ → ℝ} (hf : Measurable f) (hf_nn : ∀ ζ, 0 ≤ f ζ)
    (hfin : ∫⁻ ξ, campbellMeckeSumENN ℓ (fun ζ => ENNReal.ofReal (f ζ)) ξ
        ∂(fermiDPP d ℓ hℓ : Measure (PointConfig d.toNat (ℓ + 2))) < ⊤) :
    Integrable f (reducedPalmRawMeasure d ℓ hℓ) ∧
    Integrable (campbellMeckeSumR ℓ f)
      (fermiDPP d ℓ hℓ : Measure (PointConfig d.toNat (ℓ + 2))) ∧
    ∫ ζ, f ζ ∂(reducedPalmRawMeasure d ℓ hℓ) =
      (rhoStarConst d)⁻¹ *
        ∫ ξ, campbellMeckeSumR ℓ f ξ
          ∂(fermiDPP d ℓ hℓ : Measure (PointConfig d.toNat (ℓ + 2))) := by
  have hcm_eq : ∀ ξ : PointConfig d.toNat (ℓ + 2),
      ENNReal.ofReal (campbellMeckeSumR ℓ f ξ) =
        campbellMeckeSumENN ℓ (fun ζ => ENNReal.ofReal (f ζ)) ξ := by
    intro ⟨k, q⟩
    refine Quotient.inductionOn q fun x => ?_
    change ENNReal.ofReal (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then f (shiftedSubConfig ℓ x i₀) else 0) =
      ∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then ENNReal.ofReal (f (shiftedSubConfig ℓ x i₀)) else 0
    rw [ENNReal.ofReal_sum_of_nonneg (fun i₀ _ => by split_ifs; exact hf_nn _; exact le_rfl)]
    refine Finset.sum_congr rfl fun i₀ _ => by split_ifs <;> simp
  have hcm_nn : ∀ ξ, 0 ≤ campbellMeckeSumR ℓ f ξ := fun ⟨k, q⟩ =>
    Quotient.inductionOn q fun x =>
      Finset.sum_nonneg fun i₀ _ => by split_ifs; exact hf_nn _; exact le_rfl
  have hint_f : Integrable f (reducedPalmRawMeasure d ℓ hℓ) := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nn),
      lintegral_reducedPalmRawMeasure d ℓ hℓ (g := fun ζ => ENNReal.ofReal (f ζ))
        (ENNReal.measurable_ofReal.comp hf)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  have hint_cm : Integrable (campbellMeckeSumR ℓ f)
      (fermiDPP d ℓ hℓ : Measure (PointConfig d.toNat (ℓ + 2))) := by
    refine ⟨(measurable_campbellMeckeSumR hℓ.le hf).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hcm_nn)]
    simpa [hcm_eq] using hfin
  refine ⟨hint_f, hint_cm, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nn) hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hcm_nn)
      (measurable_campbellMeckeSumR hℓ.le hf).aestronglyMeasurable,
    lintegral_reducedPalmRawMeasure d ℓ hℓ (g := fun ζ => ENNReal.ofReal (f ζ))
      (ENNReal.measurable_ofReal.comp hf)]
  simp_rw [hcm_eq]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (rhoStarConst_pos d).le)]

private lemma integral_reducedPalmRawMeasure (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ)
    {Φ : PointConfig d.toNat ℓ → ℂ} (hΦ : Measurable Φ)
    (hfin : ∫⁻ ξ, campbellMeckeSumENN ℓ (fun ζ => ‖Φ ζ‖ₑ) ξ
        ∂(fermiDPP d ℓ hℓ : Measure (PointConfig d.toNat (ℓ + 2))) < ⊤) :
    Integrable Φ (reducedPalmRawMeasure d ℓ hℓ) ∧
    Integrable (campbellMeckeSumC ℓ Φ)
      (fermiDPP d ℓ hℓ : Measure (PointConfig d.toNat (ℓ + 2))) ∧
    ∫ ζ, Φ ζ ∂(reducedPalmRawMeasure d ℓ hℓ) =
      ((rhoStarConst d : ℝ) : ℂ)⁻¹ *
        ∫ ξ, campbellMeckeSumC ℓ Φ ξ
          ∂(fermiDPP d ℓ hℓ : Measure (PointConfig d.toNat (ℓ + 2))) := by
  have hpart : ∀ (f : PointConfig d.toNat ℓ → ℝ), Measurable f →
      (∀ ζ, 0 ≤ f ζ) → (∀ ζ, f ζ ≤ ‖Φ ζ‖) →
      Integrable f (reducedPalmRawMeasure d ℓ hℓ) ∧
      Integrable (campbellMeckeSumR ℓ f)
        (fermiDPP d ℓ hℓ : Measure (PointConfig d.toNat (ℓ + 2))) ∧
      ∫ ζ, f ζ ∂(reducedPalmRawMeasure d ℓ hℓ) =
        (rhoStarConst d)⁻¹ *
          ∫ ξ, campbellMeckeSumR ℓ f ξ
            ∂(fermiDPP d ℓ hℓ : Measure (PointConfig d.toNat (ℓ + 2))) := by
    intro f hf hf_nn hf_le
    refine integral_reducedPalmRawMeasure_nonneg d ℓ hℓ hf hf_nn ?_
    refine lt_of_le_of_lt (lintegral_mono fun ⟨k, q⟩ => Quotient.inductionOn q fun x => ?_) hfin
    change (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then ENNReal.ofReal (f (shiftedSubConfig ℓ x i₀)) else 0) ≤
      ∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then ‖Φ (shiftedSubConfig ℓ x i₀)‖ₑ else 0
    refine Finset.sum_le_sum fun i₀ _ => ?_
    split_ifs
    · rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (hf_le _)
    · exact le_rfl
  let rp : PointConfig d.toNat ℓ → ℝ := fun ζ => max 0 (Φ ζ).re
  let rm : PointConfig d.toNat ℓ → ℝ := fun ζ => max 0 (-(Φ ζ).re)
  let ip : PointConfig d.toNat ℓ → ℝ := fun ζ => max 0 (Φ ζ).im
  let im : PointConfig d.toNat ℓ → ℝ := fun ζ => max 0 (-(Φ ζ).im)
  have hrp := hpart rp (measurable_const.max (Complex.continuous_re.measurable.comp hΦ))
    (fun _ => le_max_left _ _) (fun ζ => max_le (norm_nonneg _) (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)))
  have hrm := hpart rm (measurable_const.max (Complex.continuous_re.measurable.comp hΦ).neg)
    (fun _ => le_max_left _ _) (fun ζ => max_le (norm_nonneg _) (le_trans (neg_le_abs _) (Complex.abs_re_le_norm _)))
  have hip := hpart ip (measurable_const.max (Complex.continuous_im.measurable.comp hΦ))
    (fun _ => le_max_left _ _) (fun ζ => max_le (norm_nonneg _) (le_trans (le_abs_self _) (Complex.abs_im_le_norm _)))
  have him := hpart im (measurable_const.max (Complex.continuous_im.measurable.comp hΦ).neg)
    (fun _ => le_max_left _ _) (fun ζ => max_le (norm_nonneg _) (le_trans (neg_le_abs _) (Complex.abs_im_le_norm _)))
  have hdecomp : ∀ ζ, Φ ζ =
      (((rp ζ : ℝ) : ℂ) - ((rm ζ : ℝ) : ℂ)) +
        Complex.I * (((ip ζ : ℝ) : ℂ) - ((im ζ : ℝ) : ℂ)) := fun ζ => by
    apply Complex.ext
    · simp only [rp, rm, ip, im, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.sub_im, Complex.ofReal_im, sub_self, mul_zero, zero_mul,
        sub_zero, add_zero]
      rcases le_total 0 (Φ ζ).re with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · simp only [rp, rm, ip, im, Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.sub_re, Complex.ofReal_re, sub_self, zero_mul, one_mul,
        zero_add, add_zero]
      rcases le_total 0 (Φ ζ).im with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hcm_decomp : ∀ ξ, campbellMeckeSumC ℓ Φ ξ =
      (((campbellMeckeSumR ℓ rp ξ : ℝ) : ℂ) - ((campbellMeckeSumR ℓ rm ξ : ℝ) : ℂ)) +
        Complex.I * (((campbellMeckeSumR ℓ ip ξ : ℝ) : ℂ) - ((campbellMeckeSumR ℓ im ξ : ℝ) : ℂ)) := by
    intro ⟨k, q⟩
    refine Quotient.inductionOn q fun x => ?_
    change (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then Φ (shiftedSubConfig ℓ x i₀) else 0) = _
    simp_rw [hdecomp]
    change (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then
        ((((rp (shiftedSubConfig ℓ x i₀) : ℝ) : ℂ) - ((rm (shiftedSubConfig ℓ x i₀) : ℝ) : ℂ)) +
          Complex.I * (((ip (shiftedSubConfig ℓ x i₀) : ℝ) : ℂ) - ((im (shiftedSubConfig ℓ x i₀) : ℝ) : ℂ))) else 0) =
      (((∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then rp (shiftedSubConfig ℓ x i₀) else 0 : ℝ) : ℂ) -
       ((∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then rm (shiftedSubConfig ℓ x i₀) else 0 : ℝ) : ℂ)) +
      Complex.I *
      (((∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then ip (shiftedSubConfig ℓ x i₀) else 0 : ℝ) : ℂ) -
       ((∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then im (shiftedSubConfig ℓ x i₀) else 0 : ℝ) : ℂ))
    simp only [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i₀ _ => by split_ifs <;> simp <;> ring
  have hintΦ : Integrable Φ (reducedPalmRawMeasure d ℓ hℓ) := by
    have h1 := (hrp.1.ofReal.sub hrm.1.ofReal).add ((hip.1.ofReal.sub him.1.ofReal).const_mul Complex.I)
    exact h1.congr (Filter.Eventually.of_forall fun ζ => (hdecomp ζ).symm)
  have hintCM : Integrable (campbellMeckeSumC ℓ Φ)
      (fermiDPP d ℓ hℓ : Measure (PointConfig d.toNat (ℓ + 2))) := by
    have h1 := (hrp.2.1.ofReal.sub hrm.2.1.ofReal).add ((hip.2.1.ofReal.sub him.2.1.ofReal).const_mul Complex.I)
    exact h1.congr (Filter.Eventually.of_forall fun ξ => (hcm_decomp ξ).symm)
  refine ⟨hintΦ, hintCM, ?_⟩
  have hL : ∫ ζ, Φ ζ ∂(reducedPalmRawMeasure d ℓ hℓ) =
      (((∫ ζ, rp ζ ∂(reducedPalmRawMeasure d ℓ hℓ) : ℝ) : ℂ) -
       ((∫ ζ, rm ζ ∂(reducedPalmRawMeasure d ℓ hℓ) : ℝ) : ℂ)) +
      Complex.I *
      (((∫ ζ, ip ζ ∂(reducedPalmRawMeasure d ℓ hℓ) : ℝ) : ℂ) -
       ((∫ ζ, im ζ ∂(reducedPalmRawMeasure d ℓ hℓ) : ℝ) : ℂ)) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hdecomp),
      integral_add (f := fun ζ => ((rp ζ : ℝ) : ℂ) - ((rm ζ : ℝ) : ℂ))
        (g := fun ζ => Complex.I * (((ip ζ : ℝ) : ℂ) - ((im ζ : ℝ) : ℂ)))
        (hrp.1.ofReal.sub hrm.1.ofReal) ((hip.1.ofReal.sub him.1.ofReal).const_mul Complex.I),
      integral_sub hrp.1.ofReal hrm.1.ofReal,
      integral_const_mul, integral_sub hip.1.ofReal him.1.ofReal,
      complex_integral_ofReal, complex_integral_ofReal, complex_integral_ofReal, complex_integral_ofReal]
  have hR : ∫ ξ, campbellMeckeSumC ℓ Φ ξ
        ∂(fermiDPP d ℓ hℓ : Measure (PointConfig d.toNat (ℓ + 2))) =
      (((∫ ξ, campbellMeckeSumR ℓ rp ξ ∂(fermiDPP d ℓ hℓ : Measure _) : ℝ) : ℂ) -
       ((∫ ξ, campbellMeckeSumR ℓ rm ξ ∂(fermiDPP d ℓ hℓ : Measure _) : ℝ) : ℂ)) +
      Complex.I *
      (((∫ ξ, campbellMeckeSumR ℓ ip ξ ∂(fermiDPP d ℓ hℓ : Measure _) : ℝ) : ℂ) -
       ((∫ ξ, campbellMeckeSumR ℓ im ξ ∂(fermiDPP d ℓ hℓ : Measure _) : ℝ) : ℂ)) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hcm_decomp),
      integral_add (f := fun ξ => ((campbellMeckeSumR ℓ rp ξ : ℝ) : ℂ) - ((campbellMeckeSumR ℓ rm ξ : ℝ) : ℂ))
        (g := fun ξ => Complex.I * (((campbellMeckeSumR ℓ ip ξ : ℝ) : ℂ) - ((campbellMeckeSumR ℓ im ξ : ℝ) : ℂ)))
        (hrp.2.1.ofReal.sub hrm.2.1.ofReal) ((hip.2.1.ofReal.sub him.2.1.ofReal).const_mul Complex.I),
      integral_sub hrp.2.1.ofReal hrm.2.1.ofReal,
      integral_const_mul, integral_sub hip.2.1.ofReal him.2.1.ofReal,
      complex_integral_ofReal, complex_integral_ofReal, complex_integral_ofReal, complex_integral_ofReal]
  rw [hL, hR, hrp.2.2, hrm.2.2, hip.2.2, him.2.2]
  push_cast
  ring

/-! ### Continuous 1D ramp functions for indicator approximation -/

/-- Continuous lower ramp `0 ≤ rampBelow a ε t ≤ 1_{[-a, a)}(t)`. -/
def rampBelow (a ε t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t + a) / ε) ((a - t) / ε)))

/-- Continuous upper ramp `1_{[-a, a)}(t) ≤ rampAbove a ε t ≤ 1`. -/
def rampAbove (a ε t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t + a + ε) / ε) ((a + ε - t) / ε)))

private lemma rampBelow_continuous (a ε : ℝ) : Continuous (rampBelow a ε) := by
  unfold rampBelow
  exact continuous_const.max (continuous_const.min
    (((continuous_id.add continuous_const).div_const ε).min
      ((continuous_const.sub continuous_id).div_const ε)))

private lemma rampAbove_continuous (a ε : ℝ) : Continuous (rampAbove a ε) := by
  unfold rampAbove
  exact continuous_const.max (continuous_const.min
    ((((continuous_id.add continuous_const).add continuous_const).div_const ε).min
      ((continuous_const.sub continuous_id).div_const ε)))

private lemma rampBelow_bounds (a : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ rampBelow a ε t ∧ rampBelow a ε t ≤ (if -a ≤ t ∧ t < a then (1 : ℝ) else 0) := by
  unfold rampBelow
  refine ⟨le_max_left _ _, ?_⟩
  by_cases ht : -a ≤ t ∧ t < a
  · rw [if_pos ht]; exact max_le zero_le_one (min_le_left _ _)
  · rw [if_neg ht]
    refine max_le le_rfl ?_
    refine le_trans (min_le_right _ _) ?_
    by_cases h1 : t < -a
    · exact le_trans (min_le_left _ _) (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
    · have h2 : a ≤ t := by
        push_neg at ht h1; exact ht h1
      exact le_trans (min_le_right _ _) (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

private lemma rampAbove_bounds (a : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    (if -a ≤ t ∧ t < a then (1 : ℝ) else 0) ≤ rampAbove a ε t ∧ rampAbove a ε t ≤ 1 := by
  unfold rampAbove
  refine ⟨?_, max_le zero_le_one (min_le_left _ _)⟩
  by_cases ht : -a ≤ t ∧ t < a
  · rw [if_pos ht]
    refine le_trans ?_ (le_max_right _ _)
    refine le_min le_rfl (le_min ?_ ?_)
    · rw [le_div_iff₀ hε]; linarith [ht.1]
    · rw [le_div_iff₀ hε]; linarith [ht.2]
  · rw [if_neg ht]; exact le_max_left _ _

private lemma rampBelow_eq_ind_of_small {a ε t : ℝ} (hε : 0 < ε)
    (h1 : ε ≤ |t + a|) (h2 : ε ≤ |t - a|) :
    rampBelow a ε t = if -a ≤ t ∧ t < a then 1 else 0 := by
  have hb := rampBelow_bounds a hε t
  by_cases ht : -a ≤ t ∧ t < a
  · rw [if_pos ht]
    apply le_antisymm (by simpa [ht] using hb.2)
    unfold rampBelow
    refine le_trans ?_ (le_max_right _ _)
    have hta : 0 ≤ t + a := by linarith [ht.1]
    have hat : 0 ≤ a - t := by linarith [ht.2]
    rw [abs_of_nonneg hta] at h1
    rw [show |t - a| = a - t by rw [abs_sub_comm, abs_of_nonneg hat]] at h2
    exact le_min le_rfl (le_min ((le_div_iff₀ hε).mpr (by linarith)) ((le_div_iff₀ hε).mpr (by linarith)))
  · rw [if_neg ht]
    exact le_antisymm (by simpa [ht] using hb.2) hb.1

private lemma rampAbove_eq_ind_of_small {a ε t : ℝ} (hε : 0 < ε)
    (h1 : ε ≤ |t + a|) (h2 : ε ≤ |t - a|) :
    rampAbove a ε t = if -a ≤ t ∧ t < a then 1 else 0 := by
  have ha := rampAbove_bounds a hε t
  by_cases ht : -a ≤ t ∧ t < a
  · rw [if_pos ht]; exact le_antisymm ha.2 (by simpa [ht] using ha.1)
  · rw [if_neg ht]
    apply le_antisymm _ (le_max_left _ _)
    refine max_le le_rfl (le_trans (min_le_right _ _) ?_)
    by_cases hlt : t < -a
    · have habs : |t + a| = -(t + a) := abs_of_neg (by linarith)
      rw [habs] at h1
      exact le_trans (min_le_left _ _) (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
    · have hge : a ≤ t := by push_neg at ht hlt; exact ht hlt
      have habs : |t - a| = t - a := abs_of_nonneg (by linarith)
      rw [habs] at h2
      exact le_trans (min_le_right _ _) (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

/-! ### Cube-to-Euclidean measure transfer and Shirai–Takahashi theorem -/

private def cubeBoxSet (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ : Fin d => Set.Icc (-(L / 2)) (L / 2)

private lemma cubeBoxSet_measurableSet (d : ℕ) (L : ℝ) : MeasurableSet (cubeBoxSet d L) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

private lemma rampAbove_nonneg (a : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ rampAbove a ε t := le_max_left _ _

private lemma rampBelow_le_one (a : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    rampBelow a ε t ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma map_cube_val_eq_restrict (d : ℕ) (L : ℝ) :
    Measure.map (fun y : Cube d L => y.1) (cubeMeasure d L) =
      (volume : Measure (Fin d → ℝ)).restrict (cubeBoxSet d L) := by
  have hm_val : Measurable (fun y : Cube d L => y.1) :=
    (measurableEmbedding_cube_val d L).measurable
  ext A hA
  rw [Measure.map_apply hm_val hA, Measure.restrict_apply hA,
    cubeMeasure_apply _ (hm_val hA)]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, cubeBoxSet, Set.mem_pi,
    Set.mem_univ, true_implies, Set.mem_Icc]
  constructor
  · rintro ⟨⟨y', hy'⟩, hyA, rfl⟩
    exact ⟨hyA, fun j => abs_le.mp (hy' j)⟩
  · rintro ⟨hyA, hyK⟩
    exact ⟨⟨y, fun j => abs_le.mpr (hyK j)⟩, hyA, rfl⟩

private lemma isFiniteMeasure_volume_cubeBoxSet (d : ℕ) (L : ℝ) :
    IsFiniteMeasure ((volume : Measure (Fin d → ℝ)).restrict (cubeBoxSet d L)) := by
  constructor
  rw [Measure.restrict_apply_univ, cubeBoxSet, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, add_halves, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hsg hs0 (le_trans ha0 hag)

private lemma prod_le_one_of_bounds {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma map_pi_cube_val_eq_restrict (d k : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    Measure.map (fun z : Fin k → Cube d L => fun a => (z a).1)
        (Measure.pi fun _ : Fin k => cubeMeasure d L) =
      (volume : Measure (Fin k → Fin d → ℝ)).restrict
        (Set.pi Set.univ fun _ : Fin k => cubeBoxSet d L) := by
  haveI : SigmaFinite (cubeMeasure d L) := (isFiniteMeasure_cubeMeasure d hL).toSigmaFinite
  haveI : SigmaFinite (Measure.map (fun y : Cube d L => y.1) (cubeMeasure d L)) := by
    rw [map_cube_val_eq_restrict]; exact (isFiniteMeasure_volume_cubeBoxSet d L).toSigmaFinite
  haveI : SigmaFinite ((volume : Measure (Fin d → ℝ)).restrict (cubeBoxSet d L)) :=
    (isFiniteMeasure_volume_cubeBoxSet d L).toSigmaFinite
  have hm_val : Measurable (fun y : Cube d L => y.1) :=
    (measurableEmbedding_cube_val d L).measurable
  have hpi : Measure.map (fun z : Fin k → Cube d L => fun a => (z a).1)
      (Measure.pi fun _ : Fin k => cubeMeasure d L) =
      Measure.pi fun _ : Fin k => Measure.map (fun y : Cube d L => y.1) (cubeMeasure d L) :=
    Measure.pi_map_pi (fun _ : Fin k => hm_val.aemeasurable)
  rw [hpi]
  simp_rw [map_cube_val_eq_restrict]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs)]
  have hinter : Set.univ.pi s ∩ Set.univ.pi (fun _ : Fin k => cubeBoxSet d L) =
      Set.univ.pi fun i => s i ∩ cubeBoxSet d L := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies]
    exact forall_and.symm
  rw [hinter]
  have hvol_pi : (volume : Measure (Fin k → Fin d → ℝ)) (Set.univ.pi fun i => s i ∩ cubeBoxSet d L) =
      ∏ i : Fin k, (volume : Measure (Fin d → ℝ)) (s i ∩ cubeBoxSet d L) :=
    Measure.pi_pi (fun _ : Fin k => (volume : Measure (Fin d → ℝ))) _
  rw [hvol_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (Measure.restrict_apply (hs i)).symm

private lemma integral_pi_cube_eq_setIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d k : ℕ) (L : ℝ) (hL : 0 ≤ L) (F : (Fin k → Fin d → ℝ) → E) :
    ∫ z : Fin k → Cube d L, F (fun a => (z a).1) ∂(Measure.pi fun _ : Fin k => cubeMeasure d L) =
      ∫ x in Set.pi Set.univ (fun _ : Fin k => cubeBoxSet d L), F x ∂volume := by
  haveI : BorelSpace (Cube d L) := borelSpace_cube d L
  haveI : SecondCountableTopology (Cube d L) := secondCountableTopology_cube d L
  haveI : BorelSpace (Fin k → Cube d L) := Pi.borelSpace
  have hemb : MeasurableEmbedding (fun z : Fin k → Cube d L => fun a => (z a).1) := by
    refine ⟨fun z₁ z₂ h => funext fun a => Subtype.ext (congrFun h a),
      measurable_pi_iff.mpr fun a =>
        (measurableEmbedding_cube_val d L).measurable.comp (measurable_pi_apply a),
      fun s hs => ?_⟩
    have himg : (fun z : Fin k → Cube d L => fun a => (z a).1) '' s =
        (Set.pi Set.univ fun _ : Fin k => cubeBoxSet d L) ∩
          (fun x : Fin k → Fin d → ℝ => fun a => clampCube L hL (x a)) ⁻¹' s := by
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨fun a _ j _ => abs_le.mp ((z a).2 j), ?_⟩
        have hcl : (fun a => clampCube L hL (z a).1) = z :=
          funext fun a => Subtype.ext (clampCube_eq_of_mem L hL (z a).1 (z a).2)
        rwa [hcl]
      · rintro ⟨hyB, hyS⟩
        refine ⟨fun a => clampCube L hL (y a), hyS, funext fun a => ?_⟩
        exact clampCube_eq_of_mem L hL (y a) (fun j => abs_le.mpr (hyB a (Set.mem_univ a) j (Set.mem_univ j)))
    rw [himg]
    refine (MeasurableSet.univ_pi fun _ => cubeBoxSet_measurableSet d L).inter ?_
    have hcont : Continuous (fun x : Fin k → Fin d → ℝ => fun a => clampCube L hL (x a)) :=
      continuous_pi fun a => (clampCube_continuous L hL).comp (continuous_apply a)
    exact hcont.measurable hs
  rw [← hemb.integral_map, map_pi_cube_val_eq_restrict d k L hL]

private lemma volume_coord_eq_zero (d : ℕ) (j : Fin d) (c : ℝ) :
    (volume : Measure (Fin d → ℝ)) {u : Fin d → ℝ | u j = c} = 0 := by
  haveI : Nonempty (Fin d) := ⟨j⟩
  have hsub : {u : Fin d → ℝ | u j = c} ⊆
      ⋃ R : ℕ, Set.pi Set.univ (Function.update (fun _ : Fin d => Set.Icc (-(R : ℝ)) (R : ℝ)) j {c}) := by
    intro u hu
    obtain ⟨R, hR⟩ := exists_nat_gt (Finset.univ.sup' Finset.univ_nonempty fun i : Fin d => |u i|)
    refine Set.mem_iUnion.mpr ⟨R, fun i _ => ?_⟩
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self, Set.mem_singleton_iff]
      exact hu
    · simp only [Function.update, hi, ↓reduceDIte, Set.mem_Icc]
      have hle : |u i| ≤ (R : ℝ) :=
        le_trans (Finset.le_sup' (fun i : Fin d => |u i|) (Finset.mem_univ i)) hR.le
      exact abs_le.mp hle
  refine measure_mono_null hsub (measure_iUnion_null fun R => ?_)
  rw [MeasureTheory.volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp [Function.update]

private lemma cubeMeasure_coord_eq_zero (d : ℕ) (L : ℝ) (j : Fin d) (c : ℝ) :
    cubeMeasure d L {y : Cube d L | y.1 j = c} = 0 := by
  have hm : MeasurableSet {y : Cube d L | y.1 j = c} :=
    (isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const).measurableSet
  rw [cubeMeasure_apply _ hm]
  refine measure_mono_null ?_ (volume_coord_eq_zero d j c)
  rintro _ ⟨y, hy, rfl⟩
  exact hy

lemma reducedPalmRawMeasure_univ (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    reducedPalmRawMeasure d ℓ hℓ Set.univ = 1 := by
  unfold reducedPalmRawMeasure
  rw [Measure.ofMeasurable_apply _ MeasurableSet.univ]
  have hρ_pos : 0 < rhoStarConst d := rhoStarConst_pos d
  -- Evaluate `∫⁻ ξ, campbellMeckeSumENN ℓ 1 ξ ∂μ_Xi = ENNReal.ofReal (rhoStarConst d)` via 1D ramps!
  let μ_Xi := fermiDPP d ℓ hℓ
  have hDPP : IsDeterminantalProcess d (kappaConst d) (ℓ + 2) μ_Xi := fermiDPP_isDPP d ℓ hℓ
  haveI : IsFiniteMeasure (cubeMeasure d.toNat (ℓ + 2)) :=
    isFiniteMeasure_cubeMeasure d.toNat (by linarith)
  haveI : BorelSpace (Cube d.toNat (ℓ + 2)) := borelSpace_cube d.toNat (ℓ + 2)
  haveI : SecondCountableTopology (Cube d.toNat (ℓ + 2)) :=
    secondCountableTopology_cube d.toNat (ℓ + 2)
  -- Helper `countUnit ξ = campbellMeckeSumR ℓ 1 ξ`
  let countUnit : PointConfig d.toNat (ℓ + 2) → ℝ := campbellMeckeSumR ℓ (fun _ => (1 : ℝ))
  have hcount_nn : ∀ ξ, 0 ≤ countUnit ξ := fun ⟨k, q⟩ =>
    Quotient.inductionOn q fun x =>
      Finset.sum_nonneg fun i₀ _ => by split_ifs <;> norm_num
  have hcount_enn : ∀ ξ,
      campbellMeckeSumENN ℓ (Set.indicator Set.univ 1) ξ = ENNReal.ofReal (countUnit ξ) := by
    intro ⟨k, q⟩
    refine Quotient.inductionOn q fun x => ?_
    change (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then
        Set.indicator Set.univ (1 : PointConfig d.toNat ℓ → ℝ≥0∞) (shiftedSubConfig ℓ x i₀) else 0) =
      ENNReal.ofReal (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then (1 : ℝ) else 0)
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split_ifs <;> norm_num)]
    refine Finset.sum_congr rfl fun i₀ _ => by split_ifs <;> simp
  have hcount_le_one : ∀ ξ, countUnit ξ ≤ (factorialSum (fun _ : Fin 1 → Cube d.toNat (ℓ + 2) => (1 : ℂ)) ξ).re := by
    intro ⟨k, q⟩
    refine Quotient.inductionOn q fun x => ?_
    change (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then (1 : ℝ) else 0) ≤
      (∑ f : Fin 1 ↪ Fin k, (1 : ℂ)).re
    rw [Complex.re_sum]
    have hcard : (∑ _f : Fin 1 ↪ Fin k, ((1 : ℂ)).re) = (k : ℝ) := by
      simp [Fintype.card_embedding_eq, Nat.descFactorial_one]
    rw [hcard]
    calc (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then (1 : ℝ) else 0)
        ≤ ∑ _i₀ : Fin k, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = (k : ℝ) := by simp
  have hint_one := (hDPP 1 le_rfl (fun _ : Fin 1 → Cube d.toNat (ℓ + 2) => (1 : ℂ)) continuous_const).1
  have hcount_int : Integrable countUnit (μ_Xi : Measure (PointConfig d.toNat (ℓ + 2))) := by
    refine (Complex.reCLM.integrable_comp hint_one).mono'
      (measurable_campbellMeckeSumR hℓ.le measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hcount_nn ξ)]
    exact hcount_le_one ξ
  -- Continuous lower and upper ramps for `inUnitHalfOpen (y 0).1`
  let εSeq : ℕ → ℝ := fun m => (1 : ℝ) / (4 * ((m : ℝ) + 1))
  have hε_pos : ∀ m, 0 < εSeq m := fun m => by dsimp only [εSeq]; positivity
  let χLo : ℕ → (Fin 1 → Cube d.toNat (ℓ + 2)) → ℝ := fun m y =>
    ∏ j : Fin d.toNat, rampBelow (1 / 2) (εSeq m) ((y 0).1 j)
  let χHi : ℕ → (Fin 1 → Cube d.toNat (ℓ + 2)) → ℝ := fun m y =>
    ∏ j : Fin d.toNat, rampAbove (1 / 2) (εSeq m) ((y 0).1 j)
  have hχLo_cont : ∀ m, Continuous fun y : Fin 1 → Cube d.toNat (ℓ + 2) => ((χLo m y : ℝ) : ℂ) := fun m =>
    Complex.continuous_ofReal.comp (continuous_finset_prod Finset.univ fun j _ =>
      (rampBelow_continuous (1 / 2) (εSeq m)).comp
        ((continuous_apply j).comp (continuous_subtype_val.comp (continuous_apply 0))))
  have hχHi_cont : ∀ m, Continuous fun y : Fin 1 → Cube d.toNat (ℓ + 2) => ((χHi m y : ℝ) : ℂ) := fun m =>
    Complex.continuous_ofReal.comp (continuous_finset_prod Finset.univ fun j _ =>
      (rampAbove_continuous (1 / 2) (εSeq m)).comp
        ((continuous_apply j).comp (continuous_subtype_val.comp (continuous_apply 0))))
  have hχ_sand : ∀ m (y : Fin 1 → Cube d.toNat (ℓ + 2)),
      0 ≤ χLo m y ∧ χLo m y ≤ (if inUnitHalfOpen (y 0).1 then (1 : ℝ) else 0) ∧
      (if inUnitHalfOpen (y 0).1 then (1 : ℝ) else 0) ≤ χHi m y ∧ χHi m y ≤ 1 := by
    intro m y
    have hlo_nn : 0 ≤ χLo m y :=
      Finset.prod_nonneg fun j _ => (rampBelow_bounds (1 / 2) (hε_pos m) _).1
    have hhi_le : χHi m y ≤ 1 :=
      prod_le_one_of_bounds Finset.univ _ (fun j _ => rampAbove_nonneg (1 / 2) (hε_pos m) _)
        (fun j _ => (rampAbove_bounds (1 / 2) (hε_pos m) _).2)
    refine ⟨hlo_nn, ?_, ?_, hhi_le⟩
    · by_cases hiu : inUnitHalfOpen (y 0).1
      · rw [if_pos hiu]
        exact prod_le_one_of_bounds Finset.univ _ (fun j _ => (rampBelow_bounds (1 / 2) (hε_pos m) _).1)
          (fun j _ => rampBelow_le_one (1 / 2) (hε_pos m) _)
      · rw [if_neg hiu]
        unfold inUnitHalfOpen at hiu
        push_neg at hiu
        obtain ⟨j₀, hj₀⟩ := hiu
        have hzero : rampBelow (1 / 2) (εSeq m) ((y 0).1 j₀) = 0 := by
          have hb := rampBelow_bounds (1 / 2) (hε_pos m) ((y 0).1 j₀)
          have hnot : ¬(-(1 / 2 : ℝ) ≤ (y 0).1 j₀ ∧ (y 0).1 j₀ < 1 / 2) := fun h =>
            not_lt_of_ge (hj₀ h.1) h.2
          rw [if_neg hnot] at hb
          exact le_antisymm hb.2 hb.1
        dsimp only [χLo]
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hzero]
    · by_cases hiu : inUnitHalfOpen (y 0).1
      · rw [if_pos hiu]
        have h1 : ∀ j : Fin d.toNat, (1 : ℝ) ≤ rampAbove (1 / 2) (εSeq m) ((y 0).1 j) := fun j => by
          have ha := rampAbove_bounds (1 / 2) (hε_pos m) ((y 0).1 j)
          rw [if_pos (hiu j)] at ha; exact ha.1
        calc (1 : ℝ) = ∏ _j : Fin d.toNat, (1 : ℝ) := by simp
          _ ≤ χHi m y := finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ => zero_le_one) (fun j _ => h1 j)
      · rw [if_neg hiu]
        exact Finset.prod_nonneg fun j _ => rampAbove_nonneg (1 / 2) (hε_pos m) _
  -- Pointwise sandwich on `PointConfig`
  have hfac_sand : ∀ m ξ,
      (factorialSum (fun y => ((χLo m y : ℝ) : ℂ)) ξ).re ≤ countUnit ξ ∧
      countUnit ξ ≤ (factorialSum (fun y => ((χHi m y : ℝ) : ℂ)) ξ).re := by
    intro m ⟨k, q⟩
    refine Quotient.inductionOn q fun x => ?_
    change (∑ f : Fin 1 ↪ Fin k, ((χLo m (x ∘ f) : ℝ) : ℂ)).re ≤
        (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then (1 : ℝ) else 0) ∧
      (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then (1 : ℝ) else 0) ≤
        (∑ f : Fin 1 ↪ Fin k, ((χHi m (x ∘ f) : ℝ) : ℂ)).re
    rw [Complex.re_sum, Complex.re_sum]
    simp only [Complex.ofReal_re]
    let e1 : (Fin 1 ↪ Fin k) ≃ Fin k :=
      { toFun := fun f => f 0
        invFun := fun i₀ => ⟨fun _ => i₀, fun a b _ => Subsingleton.elim a b⟩
        left_inv := fun f => by ext a; exact congrArg Fin.val (congrArg f (Subsingleton.elim 0 a))
        right_inv := fun _ => rfl }
    have hlo_sum : (∑ f : Fin 1 ↪ Fin k, χLo m (x ∘ f)) = ∑ i₀ : Fin k, χLo m (fun _ => x i₀) :=
      Finset.sum_bij (fun f _ => f 0) (fun _ _ => Finset.mem_univ _)
        (fun f₁ _ f₂ _ h => by ext a; rw [Subsingleton.elim a 0]; exact congrArg Fin.val h)
        (fun i₀ _ => ⟨e1.symm i₀, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hhi_sum : (∑ f : Fin 1 ↪ Fin k, χHi m (x ∘ f)) = ∑ i₀ : Fin k, χHi m (fun _ => x i₀) :=
      Finset.sum_bij (fun f _ => f 0) (fun _ _ => Finset.mem_univ _)
        (fun f₁ _ f₂ _ h => by ext a; rw [Subsingleton.elim a 0]; exact congrArg Fin.val h)
        (fun i₀ _ => ⟨e1.symm i₀, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hlo_sum, hhi_sum]
    exact ⟨Finset.sum_le_sum fun i₀ _ => (hχ_sand m (fun _ => x i₀)).2.1,
      Finset.sum_le_sum fun i₀ _ => (hχ_sand m (fun _ => x i₀)).2.2.1⟩
  -- Express DPP integrals of `χLo m` and `χHi m`
  have hdpp_eval : ∀ (χ : (Fin 1 → Cube d.toNat (ℓ + 2)) → ℝ),
      Continuous (fun y => ((χ y : ℝ) : ℂ)) →
      (∫ ξ, (factorialSum (fun y => ((χ y : ℝ) : ℂ)) ξ).re ∂(μ_Xi : Measure _)) =
        rhoStarConst d * ∫ y : Fin 1 → Cube d.toNat (ℓ + 2), χ y
          ∂(Measure.pi fun _ : Fin 1 => cubeMeasure d.toNat (ℓ + 2)) := by
    intro χ hχc
    obtain ⟨hint, heq⟩ := hDPP 1 le_rfl (fun y => ((χ y : ℝ) : ℂ)) hχc
    change (∫ ξ, Complex.reCLM (factorialSum (fun y => ((χ y : ℝ) : ℂ)) ξ) ∂(μ_Xi : Measure _)) = _
    rw [Complex.reCLM.integral_comp_comm hint, heq]
    have hdet1 : ∀ y : Fin 1 → Cube d.toNat (ℓ + 2),
        (Matrix.of fun a b : Fin 1 =>
          fermiKernel d (kappaConst d) (fun j => (y a).1 j - (y b).1 j)).det =
          ((rhoStarConst d : ℝ) : ℂ) := fun y => by
      rw [Matrix.det_fin_one]
      simp only [Matrix.of_apply]
      have h0 : (fun j : Fin d.toNat => (y 0).1 j - (y 0).1 j) = 0 := funext fun _ => sub_self _
      rw [h0, fermiKernel_zero_eq_rhoStar d]
    simp_rw [hdet1, ← Complex.ofReal_mul, complex_integral_ofReal, Complex.reCLM_apply,
      Complex.ofReal_re, mul_comm _ (rhoStarConst d), integral_const_mul]
  have hineq : ∀ m : ℕ,
      rhoStarConst d * (∫ y : Fin 1 → Cube d.toNat (ℓ + 2), χLo m y
          ∂(Measure.pi fun _ : Fin 1 => cubeMeasure d.toNat (ℓ + 2))) ≤
        ∫ ξ, countUnit ξ ∂(μ_Xi : Measure _) ∧
      ∫ ξ, countUnit ξ ∂(μ_Xi : Measure _) ≤
      rhoStarConst d * (∫ y : Fin 1 → Cube d.toNat (ℓ + 2), χHi m y
          ∂(Measure.pi fun _ : Fin 1 => cubeMeasure d.toNat (ℓ + 2))) := by
    intro m
    have hiLo := Complex.reCLM.integrable_comp (hDPP 1 le_rfl _ (hχLo_cont m)).1
    have hiHi := Complex.reCLM.integrable_comp (hDPP 1 le_rfl _ (hχHi_cont m)).1
    rw [← hdpp_eval (χLo m) (hχLo_cont m), ← hdpp_eval (χHi m) (hχHi_cont m)]
    exact ⟨integral_mono hiLo hcount_int fun ξ => (hfac_sand m ξ).1,
      integral_mono hcount_int hiHi fun ξ => (hfac_sand m ξ).2⟩
  -- Evaluate `∫ χLo m` and `∫ χHi m` by transferring to `Fin d.toNat → ℝ` with Lebesgue `volume`
  have hχ_trans : ∀ (g : (Fin d.toNat → ℝ) → ℝ),
      ∫ y : Fin 1 → Cube d.toNat (ℓ + 2), g (y 0).1
        ∂(Measure.pi fun _ : Fin 1 => cubeMeasure d.toNat (ℓ + 2)) =
      ∫ u in cubeBoxSet d.toNat (ℓ + 2), g u ∂volume := by
    intro g
    rw [integral_pi_cube_eq_setIntegral d.toNat 1 (ℓ + 2) (by linarith) (fun x => g (x 0))]
    have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (Fin d.toNat → ℝ))
        (volume : Measure (Fin 1 → Fin d.toNat → ℝ)) (volume : Measure (Fin d.toNat → ℝ)) :=
      MeasureTheory.volume_preserving_funUnique (Fin 1) (Fin d.toNat → ℝ)
    have hset : (Set.pi Set.univ fun _ : Fin 1 => cubeBoxSet d.toNat (ℓ + 2)) =
        (MeasurableEquiv.funUnique (Fin 1) (Fin d.toNat → ℝ)) ⁻¹' (cubeBoxSet d.toNat (ℓ + 2)) := by
      ext x; simp [MeasurableEquiv.funUnique, Fin.forall_fin_one]
    rw [hset, ← hmp.setIntegral_preimage_emb (MeasurableEquiv.funUnique _ _).measurableEmbedding]
    rfl
  let gLo : ℕ → (Fin d.toNat → ℝ) → ℝ := fun m u =>
    ∏ j : Fin d.toNat, rampBelow (1 / 2) (εSeq m) (u j)
  let gHi : ℕ → (Fin d.toNat → ℝ) → ℝ := fun m u =>
    ∏ j : Fin d.toNat, rampAbove (1 / 2) (εSeq m) (u j)
  let gLim : (Fin d.toNat → ℝ) → ℝ := fun u => if inUnitHalfOpen u then 1 else 0
  have hfin_box : IsFiniteMeasure ((volume : Measure (Fin d.toNat → ℝ)).restrict (cubeBoxSet d.toNat (ℓ + 2))) := by
    constructor
    rw [Measure.restrict_apply_univ, cubeBoxSet, MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, add_halves, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  have hae_nonbd : ∀ᵐ u ∂((volume : Measure (Fin d.toNat → ℝ)).restrict (cubeBoxSet d.toNat (ℓ + 2))),
      ∀ j : Fin d.toNat, u j ≠ -(1 / 2 : ℝ) ∧ u j ≠ 1 / 2 := by
    refine ae_restrict_of_ae ?_
    rw [ae_all_iff]
    intro j
    rw [ae_iff]
    have hbad : {u : Fin d.toNat → ℝ | ¬(u j ≠ -(1 / 2 : ℝ) ∧ u j ≠ 1 / 2)} =
        {u | u j = -(1 / 2 : ℝ)} ∪ {u | u j = 1 / 2} := by
      ext u; simp only [Set.mem_setOf_eq, Set.mem_union, ne_eq, not_and_or, not_not]
    rw [hbad]
    exact measure_union_null (volume_coord_eq_zero d.toNat j _) (volume_coord_eq_zero d.toNat j _)
  have hε_tend : Tendsto εSeq atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : εSeq = fun m : ℕ => (1 / 4 : ℝ) * (1 / ((m : ℝ) + 1)) := by
      funext m; dsimp only [εSeq]; field_simp
    rw [h2]
    simpa using h1.const_mul (1 / 4 : ℝ)
  have htend_Lo : Tendsto (fun m => ∫ u in cubeBoxSet d.toNat (ℓ + 2), gLo m u ∂volume)
      atTop (𝓝 (∫ u in cubeBoxSet d.toNat (ℓ + 2), gLim u ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun m => (continuous_finset_prod Finset.univ fun j _ =>
        (rampBelow_continuous (1 / 2) (εSeq m)).comp (continuous_apply j)).aestronglyMeasurable)
      (integrable_const 1)
      (fun m => Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ =>
          (rampBelow_bounds (1 / 2) (hε_pos m) (u j)).1)]
        exact prod_le_one_of_bounds Finset.univ _ (fun j _ => (rampBelow_bounds (1 / 2) (hε_pos m) (u j)).1)
          (fun j _ => rampBelow_le_one (1 / 2) (hε_pos m) (u j)))
      ?_
    filter_upwards [hae_nonbd] with u hu
    have hev : ∀ᶠ m in atTop, gLo m u = gLim u := by
      haveI : Nonempty (Fin d.toNat) := ⟨⟨0, by cases d <;> decide⟩⟩
      have hmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty
          (fun j : Fin d.toNat => min |u j + 1 / 2| |u j - 1 / 2|) := by
        rw [Finset.lt_inf'_iff]
        intro j _
        exact lt_min (abs_pos.mpr (by intro h; exact (hu j).1 (by linarith)))
          (abs_pos.mpr (by intro h; exact (hu j).2 (by linarith)))
      filter_upwards [hε_tend.eventually (Iio_mem_nhds hmin_pos)] with m hm
      dsimp only [gLo, gLim]
      have hterm : ∀ j : Fin d.toNat,
          rampBelow (1 / 2) (εSeq m) (u j) = if -(1 / 2 : ℝ) ≤ u j ∧ u j < 1 / 2 then 1 else 0 := fun j => by
        have hle := le_trans hm.le (Finset.inf'_le (fun j : Fin d.toNat => min |u j + 1 / 2| |u j - 1 / 2|) (Finset.mem_univ j))
        exact rampBelow_eq_ind_of_small (hε_pos m) (le_trans hle (min_le_left _ _)) (le_trans hle (min_le_right _ _))
      simp_rw [hterm]
      by_cases hiu : inUnitHalfOpen u
      · rw [if_pos hiu]
        exact Finset.prod_eq_one fun j _ => if_pos (hiu j)
      · rw [if_neg hiu]
        unfold inUnitHalfOpen at hiu; push_neg at hiu
        obtain ⟨j₀, hj₀⟩ := hiu
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        exact if_neg fun h => not_lt_of_ge (hj₀ h.1) h.2
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have htend_Hi : Tendsto (fun m => ∫ u in cubeBoxSet d.toNat (ℓ + 2), gHi m u ∂volume)
      atTop (𝓝 (∫ u in cubeBoxSet d.toNat (ℓ + 2), gLim u ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun m => (continuous_finset_prod Finset.univ fun j _ =>
        (rampAbove_continuous (1 / 2) (εSeq m)).comp (continuous_apply j)).aestronglyMeasurable)
      (integrable_const 1)
      (fun m => Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ =>
          rampAbove_nonneg (1 / 2) (hε_pos m) (u j))]
        exact prod_le_one_of_bounds Finset.univ _ (fun j _ => rampAbove_nonneg (1 / 2) (hε_pos m) (u j))
          (fun j _ => (rampAbove_bounds (1 / 2) (hε_pos m) (u j)).2))
      ?_
    filter_upwards [hae_nonbd] with u hu
    have hev : ∀ᶠ m in atTop, gHi m u = gLim u := by
      haveI : Nonempty (Fin d.toNat) := ⟨⟨0, by cases d <;> decide⟩⟩
      have hmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty
          (fun j : Fin d.toNat => min |u j + 1 / 2| |u j - 1 / 2|) := by
        rw [Finset.lt_inf'_iff]
        intro j _
        exact lt_min (abs_pos.mpr (by intro h; exact (hu j).1 (by linarith)))
          (abs_pos.mpr (by intro h; exact (hu j).2 (by linarith)))
      filter_upwards [hε_tend.eventually (Iio_mem_nhds hmin_pos)] with m hm
      dsimp only [gHi, gLim]
      have hterm : ∀ j : Fin d.toNat,
          rampAbove (1 / 2) (εSeq m) (u j) = if -(1 / 2 : ℝ) ≤ u j ∧ u j < 1 / 2 then 1 else 0 := fun j => by
        have hle := le_trans hm.le (Finset.inf'_le (fun j : Fin d.toNat => min |u j + 1 / 2| |u j - 1 / 2|) (Finset.mem_univ j))
        exact rampAbove_eq_ind_of_small (hε_pos m) (le_trans hle (min_le_left _ _)) (le_trans hle (min_le_right _ _))
      simp_rw [hterm]
      by_cases hiu : inUnitHalfOpen u
      · rw [if_pos hiu]
        exact Finset.prod_eq_one fun j _ => if_pos (hiu j)
      · rw [if_neg hiu]
        unfold inUnitHalfOpen at hiu; push_neg at hiu
        obtain ⟨j₀, hj₀⟩ := hiu
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        exact if_neg fun h => not_lt_of_ge (hj₀ h.1) h.2
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hlim_one : ∫ u in cubeBoxSet d.toNat (ℓ + 2), gLim u ∂volume = 1 := by
    let Ubox : Set (Fin d.toNat → ℝ) := Set.pi Set.univ fun _ : Fin d.toNat => Set.Ico (-(1 / 2 : ℝ)) (1 / 2)
    have hsub : Ubox ⊆ cubeBoxSet d.toNat (ℓ + 2) := by
      intro u hu j _
      have hj := hu j (Set.mem_univ j)
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    have hge_eq : gLim = Set.indicator Ubox (fun _ => (1 : ℝ)) := by
      funext u
      by_cases hu : inUnitHalfOpen u
      · have hmem : u ∈ Ubox := fun j _ => hu j
        rw [Set.indicator_of_mem hmem]; exact if_pos hu
      · have hnot : u ∉ Ubox := fun hm => hu fun j => hm j (Set.mem_univ j)
        rw [Set.indicator_of_notMem hnot]; exact if_neg hu
    rw [hge_eq, integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ico),
      Measure.restrict_restrict (MeasurableSet.univ_pi fun _ => measurableSet_Ico),
      Set.inter_eq_left.mpr hsub, setIntegral_const, smul_eq_mul, mul_one]
    change (volume Ubox).toReal = 1
    rw [MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Ico, sub_neg_eq_add, add_halves, ENNReal.ofReal_one, Finset.prod_const_one,
      ENNReal.toReal_one]
  have hcount_eq : ∫ ξ, countUnit ξ ∂(μ_Xi : Measure _) = rhoStarConst d := by
    have hLo_lim : Tendsto (fun m => rhoStarConst d * ∫ y : Fin 1 → Cube d.toNat (ℓ + 2), χLo m y
        ∂(Measure.pi fun _ : Fin 1 => cubeMeasure d.toNat (ℓ + 2))) atTop (𝓝 (rhoStarConst d)) := by
      have h := (htend_Lo.const_mul (rhoStarConst d))
      rw [hlim_one, mul_one] at h
      exact h.congr fun m => by rw [← hχ_trans (gLo m)]
    have hHi_lim : Tendsto (fun m => rhoStarConst d * ∫ y : Fin 1 → Cube d.toNat (ℓ + 2), χHi m y
        ∂(Measure.pi fun _ : Fin 1 => cubeMeasure d.toNat (ℓ + 2))) atTop (𝓝 (rhoStarConst d)) := by
      have h := (htend_Hi.const_mul (rhoStarConst d))
      rw [hlim_one, mul_one] at h
      exact h.congr fun m => by rw [← hχ_trans (gHi m)]
    have hle1 : rhoStarConst d ≤ ∫ ξ, countUnit ξ ∂(μ_Xi : Measure _) :=
      le_of_tendsto hLo_lim (Filter.Eventually.of_forall fun m => (hineq m).1)
    have hle2 : ∫ ξ, countUnit ξ ∂(μ_Xi : Measure _) ≤ rhoStarConst d :=
      ge_of_tendsto hHi_lim (Filter.Eventually.of_forall fun m => (hineq m).2)
    linarith
  have hlint_eq : ∫⁻ ξ, campbellMeckeSumENN ℓ (Set.indicator Set.univ 1) ξ
        ∂(μ_Xi : Measure (PointConfig d.toNat (ℓ + 2))) =
      ENNReal.ofReal (rhoStarConst d) := by
    simp_rw [hcount_enn]
    rw [← ofReal_integral_eq_lintegral_ofReal hcount_int (Filter.Eventually.of_forall hcount_nn),
      hcount_eq]
  rw [hlint_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hρ_pos.le), inv_mul_cancel₀ hρ_pos.ne',
    ENNReal.ofReal_one]

/-- The reduced Palm probability measure `μ_palm` on `PointConfig d ℓ`. -/
def reducedPalmMeasure (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ProbabilityMeasure (PointConfig d.toNat ℓ) :=
  ⟨reducedPalmRawMeasure d ℓ hℓ, ⟨reducedPalmRawMeasure_univ d ℓ hℓ⟩⟩

/-! ### Factorial-sum Campbell–Mecke evaluation and Shirai–Takahashi theorem -/

private def palmLiftIntegrand (d : Dim) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) {n : ℕ}
    (φ : (Fin n → Cube d.toNat ℓ) → ℂ) (z : Fin (n + 1) → Cube d.toNat (ℓ + 2)) : ℂ :=
  if inUnitHalfOpen (z 0).1 ∧ ∀ a : Fin n, inShiftedHalfOpen ℓ (z 0).1 (z a.succ).1 then
    φ (fun a => clampCube ℓ hℓ (fun j => (z a.succ).1 j - (z 0).1 j))
  else 0

private lemma campbellMeckeSumC_factorialSum (d : Dim) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) {n : ℕ}
    (φ : (Fin n → Cube d.toNat ℓ) → ℂ) (ξ : PointConfig d.toNat (ℓ + 2)) :
    campbellMeckeSumC ℓ (factorialSum φ) ξ =
      factorialSum (palmLiftIntegrand d ℓ hℓ φ) ξ := by
  rcases ξ with ⟨k, q⟩
  refine Quotient.inductionOn q fun x => ?_
  change (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then
      factorialSum φ (shiftedSubConfig ℓ x i₀) else 0) =
    ∑ g : Fin (n + 1) ↪ Fin k, palmLiftIntegrand d ℓ hℓ φ (x ∘ g)
  let S : Fin k → Finset (Fin k) := fun i₀ =>
    Finset.univ.filter fun i => i ≠ i₀ ∧ inShiftedHalfOpen ℓ (x i₀).1 (x i).1
  have hLHS : (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then
        factorialSum φ (shiftedSubConfig ℓ x i₀) else 0) =
      ∑ p ∈ (Finset.univ.filter fun i₀ : Fin k => inUnitHalfOpen (x i₀).1).sigma
        (fun i₀ => (Finset.univ : Finset (Fin n ↪ Fin (S i₀).card))),
        φ (fun a => clampCube ℓ hℓ (fun j => (x ((S p.1).equivFin.symm (p.2 a)).1).1 j - (x p.1).1 j)) := by
    rw [Finset.sum_sigma, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    change (∑ f : Fin n ↪ Fin (S i₀).card,
        φ (fun a => ⟨fun j => (x ((S i₀).equivFin.symm (f a)).1).1 j - (x i₀).1 j, _⟩)) = _
    refine Finset.sum_congr rfl fun f _ => ?_
    congr 1
    funext a
    apply Subtype.ext
    have hbd : ∀ j : Fin d.toNat,
        |(x ((S i₀).equivFin.symm (f a)).1).1 j - (x i₀).1 j| ≤ ℓ / 2 := fun j => by
      have hm := ((Finset.mem_filter.mp ((S i₀).equivFin.symm (f a)).2).2).2 j
      rw [abs_le]; exact ⟨hm.1, le_of_lt hm.2⟩
    exact (clampCube_eq_of_mem ℓ hℓ _ hbd).symm
  have hRHS : (∑ g : Fin (n + 1) ↪ Fin k, palmLiftIntegrand d ℓ hℓ φ (x ∘ g)) =
      ∑ g ∈ Finset.univ.filter (fun g : Fin (n + 1) ↪ Fin k =>
          inUnitHalfOpen (x (g 0)).1 ∧ ∀ a : Fin n, inShiftedHalfOpen ℓ (x (g 0)).1 (x (g a.succ)).1),
        φ (fun a => clampCube ℓ hℓ (fun j => (x (g a.succ)).1 j - (x (g 0)).1 j)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => rfl
  rw [hLHS, hRHS]
  let mkEmb : (p : Σ i₀ : Fin k, Fin n ↪ Fin (S i₀).card) → (Fin (n + 1) ↪ Fin k) := fun p =>
    ⟨Fin.cons (α := fun _ => Fin k) p.1 (fun a => ((S p.1).equivFin.symm (p.2 a)).1), by
      intro a b
      refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro hab
      · rfl
      · simp only [Fin.cons_zero, Fin.cons_succ] at hab
        have hne := (Finset.mem_filter.mp ((S p.1).equivFin.symm (p.2 b')).2).2.1
        exact absurd hab.symm hne
      · simp only [Fin.cons_zero, Fin.cons_succ] at hab
        have hne := (Finset.mem_filter.mp ((S p.1).equivFin.symm (p.2 a')).2).2.1
        exact absurd hab hne
      · simp only [Fin.cons_succ] at hab
        have hsub : (S p.1).equivFin.symm (p.2 a') = (S p.1).equivFin.symm (p.2 b') := Subtype.ext hab
        exact congrArg Fin.succ (p.2.injective ((S p.1).equivFin.symm.injective hsub))⟩
  have hmkEmb_zero : ∀ p, mkEmb p 0 = p.1 := fun _ => rfl
  have hmkEmb_succ : ∀ p (a : Fin n), mkEmb p a.succ = ((S p.1).equivFin.symm (p.2 a)).1 := fun _ _ => rfl
  refine Finset.sum_bij (fun p _ => mkEmb p) ?_ ?_ ?_ ?_
  · intro p hp
    have hp1 : inUnitHalfOpen (x p.1).1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun a => ?_⟩
    · rwa [hmkEmb_zero]
    · rw [hmkEmb_zero, hmkEmb_succ]
      exact (Finset.mem_filter.mp ((S p.1).equivFin.symm (p.2 a)).2).2.2
  · intro p₁ _ p₂ _ heq
    have h0 : p₁.1 = p₂.1 := by
      have h0' := congrFun (congrArg DFunLike.coe heq) 0
      rwa [hmkEmb_zero, hmkEmb_zero] at h0'
    rcases p₁ with ⟨i₁, f₁⟩; rcases p₂ with ⟨i₂, f₂⟩
    dsimp only at h0
    subst h0
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext a
    have ha := congrFun (congrArg DFunLike.coe heq) a.succ
    rw [hmkEmb_succ, hmkEmb_succ] at ha
    have hsub : (S i₁).equivFin.symm (f₁ a) = (S i₁).equivFin.symm (f₂ a) := Subtype.ext ha
    exact congrArg Fin.val ((S i₁).equivFin.symm.injective hsub)
  · intro g hg
    have hcond := (Finset.mem_filter.mp hg).2
    let f : Fin n ↪ Fin (S (g 0)).card :=
      ⟨fun a => (S (g 0)).equivFin ⟨g a.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => Fin.succ_ne_zero a (g.injective h), hcond.2 a⟩⟩,
        fun a b hab => by
          have h1 := (S (g 0)).equivFin.injective hab
          have h2 : g a.succ = g b.succ := congrArg Subtype.val h1
          exact Fin.succ_injective _ (g.injective h2)⟩
    refine ⟨⟨g 0, f⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.1⟩,
      Finset.mem_univ _⟩, ?_⟩
    refine Function.Embedding.ext fun a => ?_
    refine Fin.cases ?_ (fun a' => ?_) a
    · exact hmkEmb_zero ⟨g 0, f⟩
    · rw [hmkEmb_succ]
      change ((S (g 0)).equivFin.symm ((S (g 0)).equivFin _)).1 = g a'.succ
      rw [Equiv.symm_apply_apply]
  · intro p _; rfl

private lemma volume_diff_coord_eq_zero (d n : ℕ) (a : Fin n) (j : Fin d) (c : ℝ) :
    (volume : Measure (Fin (n + 1) → Fin d → ℝ))
      {z : Fin (n + 1) → Fin d → ℝ | z a.succ j - z 0 j = c} = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin d → ℝ) 0
  have hmp : MeasurePreserving e (volume : Measure (Fin (n + 1) → Fin d → ℝ))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin n → Fin d → ℝ))) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Fin d → ℝ) 0
  have hpre : {z : Fin (n + 1) → Fin d → ℝ | z a.succ j - z 0 j = c} =
      e ⁻¹' {p : (Fin d → ℝ) × (Fin n → Fin d → ℝ) | p.2 a j - p.1 j = c} := by
    ext z; simp [e, Fin.tail]
  rw [hpre, hmp.measure_preimage]
  · rw [Measure.prod_apply]
    · have hzero : ∀ z₀ : Fin d → ℝ,
          (volume : Measure (Fin n → Fin d → ℝ))
            (Prod.mk z₀ ⁻¹' {p : (Fin d → ℝ) × (Fin n → Fin d → ℝ) | p.2 a j - p.1 j = c}) = 0 := by
        intro z₀
        have hsub : Prod.mk z₀ ⁻¹' {p : (Fin d → ℝ) × (Fin n → Fin d → ℝ) | p.2 a j - p.1 j = c} =
            (fun y : Fin n → Fin d → ℝ => y a) ⁻¹' {u : Fin d → ℝ | u j = z₀ j + c} := by
          ext y; simp [sub_eq_iff_eq_add']
        rw [hsub]
        cases n with
        | zero => exact Fin.elim0 a
        | succ n' =>
          have hpre2 : (fun y : Fin (n' + 1) → Fin d → ℝ => y a) ⁻¹'
              {u : Fin d → ℝ | u j = z₀ j + c} =
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) => Fin d → ℝ) a) ⁻¹'
                ({u : Fin d → ℝ | u j = z₀ j + c} ×ˢ Set.univ) := by
            ext y; simp
          rw [hpre2, (MeasureTheory.volume_preserving_piFinSuccAbove
            (fun _ : Fin (n' + 1) => Fin d → ℝ) a).measure_preimage]
          · rw [Measure.volume_eq_prod, Measure.prod_prod, volume_coord_eq_zero d j (z₀ j + c), zero_mul]
          · exact ((isClosed_eq (continuous_apply j) continuous_const).measurableSet.prod
              MeasurableSet.univ).nullMeasurableSet
      simp_rw [hzero, lintegral_zero]
    · exact (isClosed_eq
        (Continuous.sub ((continuous_apply j).comp ((continuous_apply a).comp continuous_snd))
          ((continuous_apply j).comp continuous_fst))
        continuous_const).measurableSet
  · exact (isClosed_eq
      (Continuous.sub ((continuous_apply j).comp ((continuous_apply a).comp continuous_snd))
        ((continuous_apply j).comp continuous_fst))
      continuous_const).measurableSet.nullMeasurableSet

set_option maxHeartbeats 800000 in
/-- Evaluation of the Campbell–Mecke integral of `factorialSum φ` against ANY stationary Fermi DPP
`μ_Xi` on `Cube d (ℓ + 2)` via continuous ramp approximation, Fubini, translation invariance, and
`palmKernel_schur_det`. -/
theorem campbellMecke_factorialSum_eq (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (μ_Xi : ProbabilityMeasure (PointConfig d.toNat (ℓ + 2)))
    (hXi : IsDeterminantalProcess d (kappaConst d) (ℓ + 2) μ_Xi)
    (n : ℕ) (hn : 1 ≤ n) (φ : (Fin n → Cube d.toNat ℓ) → ℂ) (hφ : Continuous φ) :
    Integrable (campbellMeckeSumC ℓ (factorialSum φ))
      (μ_Xi : Measure (PointConfig d.toNat (ℓ + 2))) ∧
    ∫⁻ ξ, campbellMeckeSumENN ℓ (fun ζ => ‖factorialSum φ ζ‖ₑ) ξ
      ∂(μ_Xi : Measure (PointConfig d.toNat (ℓ + 2))) < ⊤ ∧
    ((rhoStarConst d : ℝ) : ℂ)⁻¹ *
      ∫ ξ, campbellMeckeSumC ℓ (factorialSum φ) ξ
        ∂(μ_Xi : Measure (PointConfig d.toNat (ℓ + 2))) =
      ∫ y : Fin n → Cube d.toNat ℓ,
        φ y * (Matrix.of fun a b : Fin n => palmKernel d (y a).1 (y b).1).det
        ∂(Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ) := by
  haveI : IsFiniteMeasure (cubeMeasure d.toNat (ℓ + 2)) :=
    isFiniteMeasure_cubeMeasure d.toNat (by linarith)
  haveI : IsFiniteMeasure (cubeMeasure d.toNat ℓ) :=
    isFiniteMeasure_cubeMeasure d.toNat hℓ.le
  haveI : BorelSpace (Cube d.toNat (ℓ + 2)) := borelSpace_cube d.toNat (ℓ + 2)
  haveI : SecondCountableTopology (Cube d.toNat (ℓ + 2)) :=
    secondCountableTopology_cube d.toNat (ℓ + 2)
  haveI : CompactSpace (Cube d.toNat (ℓ + 2)) := by
    have hcomp : IsCompact {y : Fin d.toNat → ℝ | ∀ j : Fin d.toNat, |y j| ≤ (ℓ + 2) / 2} := by
      have heq : {y : Fin d.toNat → ℝ | ∀ j : Fin d.toNat, |y j| ≤ (ℓ + 2) / 2} =
          cubeBoxSet d.toNat (ℓ + 2) := by
        ext y
        simp only [Set.mem_setOf_eq, cubeBoxSet, Set.mem_pi, Set.mem_univ, true_implies,
          Set.mem_Icc, abs_le]
      rw [heq]; exact isCompact_univ_pi fun _ => isCompact_Icc
    exact isCompact_iff_compactSpace.mp hcomp
  haveI : CompactSpace (Cube d.toNat ℓ) := by
    have hcomp : IsCompact {y : Fin d.toNat → ℝ | ∀ j : Fin d.toNat, |y j| ≤ ℓ / 2} := by
      have heq : {y : Fin d.toNat → ℝ | ∀ j : Fin d.toNat, |y j| ≤ ℓ / 2} =
          cubeBoxSet d.toNat ℓ := by
        ext y
        simp only [Set.mem_setOf_eq, cubeBoxSet, Set.mem_pi, Set.mem_univ, true_implies,
          Set.mem_Icc, abs_le]
      rw [heq]; exact isCompact_univ_pi fun _ => isCompact_Icc
    exact isCompact_iff_compactSpace.mp hcomp
  -- Continuous extension `Φext` on `Fin (n + 1) → Cube d (ℓ + 2)` and uniform bound `M_φ`
  let Φext : (Fin (n + 1) → Cube d.toNat (ℓ + 2)) → ℂ := fun z =>
    φ (fun a => clampCube ℓ hℓ.le (fun j => (z a.succ).1 j - (z 0).1 j))
  have hΦext_cont : Continuous Φext :=
    hφ.comp (continuous_pi fun a => (clampCube_continuous ℓ hℓ.le).comp (continuous_pi fun j =>
      Continuous.sub
        ((continuous_apply j).comp (continuous_subtype_val.comp (continuous_apply a.succ)))
        ((continuous_apply j).comp (continuous_subtype_val.comp (continuous_apply 0)))))
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  set M_φ : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M_φ := le_max_right _ _
  have hφ_bd : ∀ y : Fin n → Cube d.toNat ℓ, ‖φ y‖ ≤ M_φ := fun y =>
    le_trans (hM₀ y (Set.mem_univ _)) (le_max_left _ _)
  -- Measurability of `factorialSum φ` on `PointConfig d ℓ`
  have hfac_cont : Continuous (factorialSum φ) := by
    rw [continuous_sigma_iff]
    intro k
    unfold factorialSum
    refine continuous_coinduced_dom.mpr ?_
    change Continuous (fun x : Fin k → Cube d.toNat ℓ => ∑ f : Fin n ↪ Fin k, φ (x ∘ f))
    exact continuous_finset_sum (Finset.univ : Finset (Fin n ↪ Fin k)) fun f _ =>
      hφ.comp (continuous_pi fun a => continuous_apply (f a))
  -- Integrability and finite `lintegral` via domination by `M_φ * factorialSum 1` at order `n + 1`
  have hint_one_np1 := (hXi (n + 1) (Nat.succ_pos n) (fun _ => (1 : ℂ)) continuous_const).1
  have hcm_norm_le : ∀ ξ : PointConfig d.toNat (ℓ + 2),
      campbellMeckeSumENN ℓ (fun ζ => ‖factorialSum φ ζ‖ₑ) ξ ≤
        ENNReal.ofReal (M_φ * (factorialSum (fun _ : Fin (n + 1) → Cube d.toNat (ℓ + 2) => (1 : ℂ)) ξ).re) := by
    intro ⟨k, q⟩
    refine Quotient.inductionOn q fun x => ?_
    have hre1 : (factorialSum (fun _ : Fin (n + 1) → Cube d.toNat (ℓ + 2) => (1 : ℂ))
        ⟨k, Quotient.mk (symSetoid _ k) x⟩).re = (Fintype.card (Fin (n + 1) ↪ Fin k) : ℝ) := by
      change (∑ _g : Fin (n + 1) ↪ Fin k, (1 : ℂ)).re = _
      rw [Complex.re_sum]; simp
    have hsum_bd : ∑ i₀ : Fin k, (if inUnitHalfOpen (x i₀).1 then
          ‖factorialSum φ (shiftedSubConfig ℓ x i₀)‖ else 0) ≤
        M_φ * (Fintype.card (Fin (n + 1) ↪ Fin k) : ℝ) := by
      have h1 : ∀ i₀ : Fin k, ‖factorialSum φ (shiftedSubConfig ℓ x i₀)‖ ≤
          M_φ * (Fintype.card (Fin n ↪ Fin ((Finset.univ.filter fun i =>
            i ≠ i₀ ∧ inShiftedHalfOpen ℓ (x i₀).1 (x i).1).card)) : ℝ) := fun i₀ => by
        change ‖∑ f : Fin n ↪ Fin _, φ _‖ ≤ _
        calc ‖∑ f : Fin n ↪ Fin _, φ _‖
            ≤ ∑ _f : Fin n ↪ Fin _, M_φ := le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => hφ_bd _)
          _ = M_φ * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]; rfl
      have hcard_le : ∀ i₀ : Fin k,
          Fintype.card (Fin n ↪ Fin ((Finset.univ.filter fun i =>
            i ≠ i₀ ∧ inShiftedHalfOpen ℓ (x i₀).1 (x i).1).card)) ≤
          Nat.descFactorial (k - 1) n := fun i₀ => by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
        have hsub : (Finset.univ.filter fun i => i ≠ i₀ ∧ inShiftedHalfOpen ℓ (x i₀).1 (x i).1) ⊆
            Finset.univ.erase i₀ := fun i hi =>
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2.1, Finset.mem_univ i⟩
        have hc : (Finset.univ.filter fun i => i ≠ i₀ ∧ inShiftedHalfOpen ℓ (x i₀).1 (x i).1).card ≤ k - 1 := by
          calc _ ≤ (Finset.univ.erase i₀).card := Finset.card_le_card hsub
            _ = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        have hmono : ∀ (a b m : ℕ), a ≤ b → Nat.descFactorial a m ≤ Nat.descFactorial b m := by
          intro a b m hab
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
            exact Nat.mul_le_mul (Nat.sub_le_sub_right hab m) ih
        exact hmono _ _ n hc
      calc (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then ‖factorialSum φ (shiftedSubConfig ℓ x i₀)‖ else 0)
          ≤ ∑ i₀ : Fin k, M_φ * (Nat.descFactorial (k - 1) n : ℝ) :=
            Finset.sum_le_sum fun i₀ _ => by
              split_ifs
              · exact le_trans (h1 i₀) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hcard_le i₀)) hM_nn)
              · positivity
        _ = M_φ * ((k * Nat.descFactorial (k - 1) n : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
        _ = M_φ * (Fintype.card (Fin (n + 1) ↪ Fin k) : ℝ) := by
            congr 2
            rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
            cases k with
            | zero => simp [Nat.descFactorial_succ]
            | succ k' =>
              simp only [Nat.add_sub_cancel]
              exact (Nat.succ_descFactorial_succ k' n).symm
    change (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then ‖factorialSum φ (shiftedSubConfig ℓ x i₀)‖ₑ else 0) ≤ _
    rw [hre1]
    have hlhs_eq : (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then ‖factorialSum φ (shiftedSubConfig ℓ x i₀)‖ₑ else 0) =
        ENNReal.ofReal (∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then ‖factorialSum φ (shiftedSubConfig ℓ x i₀)‖ else 0) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split_ifs; exact norm_nonneg _; exact le_rfl)]
      refine Finset.sum_congr rfl fun i₀ _ => by
        split_ifs
        · exact (ofReal_norm_eq_enorm _).symm
        · simp
    rw [hlhs_eq]
    exact ENNReal.ofReal_le_ofReal hsum_bd
  have hfin_enn : ∫⁻ ξ, campbellMeckeSumENN ℓ (fun ζ => ‖factorialSum φ ζ‖ₑ) ξ
      ∂(μ_Xi : Measure (PointConfig d.toNat (ℓ + 2))) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono hcm_norm_le) ?_
    have hintR : Integrable (fun ξ => M_φ *
        (factorialSum (fun _ : Fin (n + 1) → Cube d.toNat (ℓ + 2) => (1 : ℂ)) ξ).re)
        (μ_Xi : Measure _) := (Complex.reCLM.integrable_comp hint_one_np1).const_mul M_φ
    have hnnR : ∀ ξ, 0 ≤ M_φ *
        (factorialSum (fun _ : Fin (n + 1) → Cube d.toNat (ℓ + 2) => (1 : ℂ)) ξ).re := fun ⟨k, q⟩ =>
      Quotient.inductionOn q fun x => by
        change 0 ≤ M_φ * (∑ _g : Fin (n + 1) ↪ Fin k, (1 : ℂ)).re
        rw [Complex.re_sum]
        simp only [Complex.one_re, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact mul_nonneg hM_nn (Nat.cast_nonneg _)
    rw [← hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnnR)]
    exact hintR.hasFiniteIntegral
  have hint_cm : Integrable (campbellMeckeSumC ℓ (factorialSum φ)) (μ_Xi : Measure _) := by
    refine ⟨(measurable_campbellMeckeSumC hℓ.le hfac_cont.measurable).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun ⟨k, q⟩ => Quotient.inductionOn q fun x => ?_) hfin_enn
    change ‖∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then factorialSum φ (shiftedSubConfig ℓ x i₀) else 0‖ₑ ≤
      ∑ i₀ : Fin k, if inUnitHalfOpen (x i₀).1 then ‖factorialSum φ (shiftedSubConfig ℓ x i₀)‖ₑ else 0
    refine le_trans (enorm_sum_le _ _) (Finset.sum_le_sum fun i₀ _ => by split_ifs <;> simp)
  refine ⟨hint_cm, hfin_enn, ?_⟩
  -- Step 1: Ramp approximation gives `∫ campbellMeckeSumC ℓ (factorialSum φ) ∂μ_Xi = ∫ palmLiftIntegrand * det F_∞`
  let εSeq : ℕ → ℝ := fun m => min (1 / 4 : ℝ) (ℓ / 4) / ((m : ℝ) + 1)
  have hε_pos : ∀ m, 0 < εSeq m := fun m => by
    dsimp only [εSeq]; exact div_pos (lt_min (by norm_num) (by linarith)) (by positivity)
  have hε_tend : Tendsto εSeq atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : εSeq = fun m : ℕ => min (1 / 4 : ℝ) (ℓ / 4) * (1 / ((m : ℝ) + 1)) := by
      funext m; dsimp only [εSeq]; field_simp
    rw [h2]; simpa using h1.const_mul (min (1 / 4 : ℝ) (ℓ / 4))
  let rLo : ℕ → (Fin (n + 1) → Fin d.toNat → ℝ) → ℝ := fun m z =>
    (∏ j : Fin d.toNat, rampBelow (1 / 2) (εSeq m) (z 0 j)) *
    ∏ a : Fin n, ∏ j : Fin d.toNat, rampBelow (ℓ / 2) (εSeq m) (z a.succ j - z 0 j)
  let rHi : ℕ → (Fin (n + 1) → Fin d.toNat → ℝ) → ℝ := fun m z =>
    (∏ j : Fin d.toNat, rampAbove (1 / 2) (εSeq m) (z 0 j)) *
    ∏ a : Fin n, ∏ j : Fin d.toNat, rampAbove (ℓ / 2) (εSeq m) (z a.succ j - z 0 j)
  let indE : (Fin (n + 1) → Fin d.toNat → ℝ) → ℝ := fun z =>
    if inUnitHalfOpen (z 0) ∧ ∀ a : Fin n, inShiftedHalfOpen ℓ (z 0) (z a.succ) then 1 else 0
  have hrLo_cont : ∀ m, Continuous (rLo m) := fun m =>
    (continuous_finset_prod Finset.univ fun j _ =>
      (rampBelow_continuous (1 / 2) (εSeq m)).comp ((continuous_apply j).comp (continuous_apply 0))).mul
    (continuous_finset_prod Finset.univ fun a _ =>
      continuous_finset_prod Finset.univ fun j _ =>
        (rampBelow_continuous (ℓ / 2) (εSeq m)).comp
          (Continuous.sub ((continuous_apply j).comp (continuous_apply a.succ))
            ((continuous_apply j).comp (continuous_apply 0))))
  have hrHi_cont : ∀ m, Continuous (rHi m) := fun m =>
    (continuous_finset_prod Finset.univ fun j _ =>
      (rampAbove_continuous (1 / 2) (εSeq m)).comp ((continuous_apply j).comp (continuous_apply 0))).mul
    (continuous_finset_prod Finset.univ fun a _ =>
      continuous_finset_prod Finset.univ fun j _ =>
        (rampAbove_continuous (ℓ / 2) (εSeq m)).comp
          (Continuous.sub ((continuous_apply j).comp (continuous_apply a.succ))
            ((continuous_apply j).comp (continuous_apply 0))))
  have hr_sand : ∀ m z, 0 ≤ rLo m z ∧ rLo m z ≤ indE z ∧ indE z ≤ rHi m z ∧ rHi m z ≤ 1 := by
    intro m z
    have hlo_nn : 0 ≤ rLo m z :=
      mul_nonneg (Finset.prod_nonneg fun j _ => (rampBelow_bounds (1 / 2) (hε_pos m) _).1)
        (Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun j _ => (rampBelow_bounds (ℓ / 2) (hε_pos m) _).1)
    have hhi_le : rHi m z ≤ 1 := by
      have h1 : ∏ j : Fin d.toNat, rampAbove (1 / 2) (εSeq m) (z 0 j) ≤ 1 :=
        prod_le_one_of_bounds Finset.univ _ (fun j _ => rampAbove_nonneg (1 / 2) (hε_pos m) _)
          (fun j _ => (rampAbove_bounds (1 / 2) (hε_pos m) _).2)
      have h2_nn : 0 ≤ ∏ a : Fin n, ∏ j : Fin d.toNat, rampAbove (ℓ / 2) (εSeq m) (z a.succ j - z 0 j) :=
        Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun j _ => rampAbove_nonneg (ℓ / 2) (hε_pos m) _
      have h2 : ∏ a : Fin n, ∏ j : Fin d.toNat, rampAbove (ℓ / 2) (εSeq m) (z a.succ j - z 0 j) ≤ 1 :=
        prod_le_one_of_bounds Finset.univ _
          (fun a _ => Finset.prod_nonneg fun j _ => rampAbove_nonneg (ℓ / 2) (hε_pos m) _)
          (fun a _ => prod_le_one_of_bounds Finset.univ _
            (fun j _ => rampAbove_nonneg (ℓ / 2) (hε_pos m) _)
            (fun j _ => (rampAbove_bounds (ℓ / 2) (hε_pos m) _).2))
      have h1_nn : 0 ≤ ∏ j : Fin d.toNat, rampAbove (1 / 2) (εSeq m) (z 0 j) :=
        Finset.prod_nonneg fun j _ => rampAbove_nonneg (1 / 2) (hε_pos m) _
      dsimp only [rHi]; nlinarith
    refine ⟨hlo_nn, ?_, ?_, hhi_le⟩
    · by_cases hE : inUnitHalfOpen (z 0) ∧ ∀ a : Fin n, inShiftedHalfOpen ℓ (z 0) (z a.succ)
      · dsimp only [indE]; rw [if_pos hE]
        have h1_nn : 0 ≤ ∏ j : Fin d.toNat, rampBelow (1 / 2) (εSeq m) (z 0 j) :=
          Finset.prod_nonneg fun j _ => (rampBelow_bounds (1 / 2) (hε_pos m) _).1
        have h1 : ∏ j : Fin d.toNat, rampBelow (1 / 2) (εSeq m) (z 0 j) ≤ 1 :=
          prod_le_one_of_bounds Finset.univ _
            (fun j _ => (rampBelow_bounds (1 / 2) (hε_pos m) _).1)
            (fun j _ => rampBelow_le_one (1 / 2) (hε_pos m) _)
        have h2_nn : 0 ≤ ∏ a : Fin n, ∏ j : Fin d.toNat, rampBelow (ℓ / 2) (εSeq m) (z a.succ j - z 0 j) :=
          Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun j _ => (rampBelow_bounds (ℓ / 2) (hε_pos m) _).1
        have h2 : ∏ a : Fin n, ∏ j : Fin d.toNat, rampBelow (ℓ / 2) (εSeq m) (z a.succ j - z 0 j) ≤ 1 :=
          prod_le_one_of_bounds Finset.univ _
            (fun a _ => Finset.prod_nonneg fun j _ => (rampBelow_bounds (ℓ / 2) (hε_pos m) _).1)
            (fun a _ => prod_le_one_of_bounds Finset.univ _
              (fun j _ => (rampBelow_bounds (ℓ / 2) (hε_pos m) _).1)
              (fun j _ => rampBelow_le_one (ℓ / 2) (hε_pos m) _))
        dsimp only [rLo]; nlinarith
      · dsimp only [indE]; rw [if_neg hE]
        rw [not_and_or] at hE
        rcases hE with h0 | h1
        · unfold inUnitHalfOpen at h0; push_neg at h0; obtain ⟨j₀, hj₀⟩ := h0
          have hz0 : rampBelow (1 / 2) (εSeq m) (z 0 j₀) = 0 := by
            have hb := rampBelow_bounds (1 / 2) (hε_pos m) (z 0 j₀)
            rw [if_neg (fun h => not_lt_of_ge (hj₀ h.1) h.2)] at hb
            exact le_antisymm hb.2 hb.1
          dsimp only [rLo]
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hz0, zero_mul]
        · push_neg at h1; obtain ⟨a₀, ha₀⟩ := h1
          unfold inShiftedHalfOpen at ha₀; push_neg at ha₀; obtain ⟨j₀, hj₀⟩ := ha₀
          have hz0 : rampBelow (ℓ / 2) (εSeq m) (z a₀.succ j₀ - z 0 j₀) = 0 := by
            have hb := rampBelow_bounds (ℓ / 2) (hε_pos m) (z a₀.succ j₀ - z 0 j₀)
            rw [if_neg (fun h => not_lt_of_ge (hj₀ h.1) h.2)] at hb
            exact le_antisymm hb.2 hb.1
          dsimp only [rLo]
          rw [Finset.prod_eq_zero (Finset.mem_univ a₀) (Finset.prod_eq_zero (Finset.mem_univ j₀) hz0), mul_zero]
    · by_cases hE : inUnitHalfOpen (z 0) ∧ ∀ a : Fin n, inShiftedHalfOpen ℓ (z 0) (z a.succ)
      · dsimp only [indE]; rw [if_pos hE]
        have h1 : (1 : ℝ) ≤ ∏ j : Fin d.toNat, rampAbove (1 / 2) (εSeq m) (z 0 j) := by
          calc (1 : ℝ) = ∏ _j : Fin d.toNat, (1 : ℝ) := by simp
            _ ≤ _ := finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ => zero_le_one) fun j _ => by
                have ha := rampAbove_bounds (1 / 2) (hε_pos m) (z 0 j)
                rw [if_pos (hE.1 j)] at ha; exact ha.1
        have h2 : (1 : ℝ) ≤ ∏ a : Fin n, ∏ j : Fin d.toNat, rampAbove (ℓ / 2) (εSeq m) (z a.succ j - z 0 j) := by
          calc (1 : ℝ) = ∏ _a : Fin n, (1 : ℝ) := by simp
            _ ≤ _ := finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ => zero_le_one) fun a _ => by
                calc (1 : ℝ) = ∏ _j : Fin d.toNat, (1 : ℝ) := by simp
                  _ ≤ _ := finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ => zero_le_one) fun j _ => by
                      have ha := rampAbove_bounds (ℓ / 2) (hε_pos m) (z a.succ j - z 0 j)
                      rw [if_pos (hE.2 a j)] at ha; exact ha.1
        dsimp only [rHi]; nlinarith
      · dsimp only [indE]; rw [if_neg hE]
        exact mul_nonneg
          (Finset.prod_nonneg fun j _ => le_trans (by split_ifs <;> norm_num) (rampAbove_bounds (1 / 2) (hε_pos m) _).1)
          (Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun j _ =>
            le_trans (by split_ifs <;> norm_num) (rampAbove_bounds (ℓ / 2) (hε_pos m) _).1)
  -- Pointwise norm bound on `Fin (n + 1) → Cube d (ℓ + 2)`
  let ψLo : ℕ → (Fin (n + 1) → Cube d.toNat (ℓ + 2)) → ℂ := fun m z =>
    ((rLo m (fun a => (z a).1) : ℝ) : ℂ) * Φext z
  let errF : ℕ → (Fin (n + 1) → Cube d.toNat (ℓ + 2)) → ℂ := fun m z =>
    ((M_φ * (rHi m (fun a => (z a).1) - rLo m (fun a => (z a).1)) : ℝ) : ℂ)
  have hψLo_cont : ∀ m, Continuous (ψLo m) := fun m =>
    (Complex.continuous_ofReal.comp ((hrLo_cont m).comp
      (continuous_pi fun a => continuous_subtype_val.comp (continuous_apply a)))).mul hΦext_cont
  have herrF_cont : ∀ m, Continuous (errF m) := fun m =>
    Complex.continuous_ofReal.comp (continuous_const.mul
      (((hrHi_cont m).comp (continuous_pi fun a => continuous_subtype_val.comp (continuous_apply a))).sub
        ((hrLo_cont m).comp (continuous_pi fun a => continuous_subtype_val.comp (continuous_apply a)))))
  have hdiff_pt : ∀ m (z : Fin (n + 1) → Cube d.toNat (ℓ + 2)),
      ‖palmLiftIntegrand d ℓ hℓ.le φ z - ψLo m z‖ ≤
        M_φ * (rHi m (fun a => (z a).1) - rLo m (fun a => (z a).1)) := by
    intro m z
    have hs := hr_sand m (fun a => (z a).1)
    have hEq : palmLiftIntegrand d ℓ hℓ.le φ z - ψLo m z =
        (((indE (fun a => (z a).1) - rLo m (fun a => (z a).1) : ℝ) : ℂ)) * Φext z := by
      unfold palmLiftIntegrand
      dsimp only [ψLo, indE, Φext]
      split_ifs <;> push_cast <;> ring
    rw [hEq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2.1])]
    calc (indE (fun a => (z a).1) - rLo m (fun a => (z a).1)) * ‖Φext z‖
        ≤ (indE (fun a => (z a).1) - rLo m (fun a => (z a).1)) * M_φ :=
          mul_le_mul_of_nonneg_left (hφ_bd _) (by linarith [hs.2.1])
      _ ≤ (rHi m (fun a => (z a).1) - rLo m (fun a => (z a).1)) * M_φ :=
          mul_le_mul_of_nonneg_right (by linarith [hs.2.2.1]) hM_nn
      _ = M_φ * (rHi m (fun a => (z a).1) - rLo m (fun a => (z a).1)) := mul_comm _ _
  have hdiff_ξ : ∀ m (ξ : PointConfig d.toNat (ℓ + 2)),
      ‖campbellMeckeSumC ℓ (factorialSum φ) ξ - factorialSum (ψLo m) ξ‖ ≤
        (factorialSum (errF m) ξ).re := by
    intro m ξ
    rw [campbellMeckeSumC_factorialSum d ℓ hℓ.le φ ξ]
    rcases ξ with ⟨k, q⟩
    refine Quotient.inductionOn q fun x => ?_
    change ‖(∑ g : Fin (n + 1) ↪ Fin k, palmLiftIntegrand d ℓ hℓ.le φ (x ∘ g)) -
        (∑ g : Fin (n + 1) ↪ Fin k, ψLo m (x ∘ g))‖ ≤
      (∑ g : Fin (n + 1) ↪ Fin k, errF m (x ∘ g)).re
    rw [← Finset.sum_sub_distrib, Complex.re_sum]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun g _ => ?_)
    simpa [errF] using hdiff_pt m (x ∘ g)
  -- Express DPP integrals and pass to limit `m → ∞`
  let Fdet : (Fin (n + 1) → Fin d.toNat → ℝ) → ℂ := fun z =>
    (Matrix.of fun a b : Fin (n + 1) => fermiKernel d (kappaConst d) (fun j => z a j - z b j)).det
  have hFdet_cont : Continuous Fdet := by
    have hmat : Continuous fun z : Fin (n + 1) → Fin d.toNat → ℝ =>
        Matrix.of fun a b : Fin (n + 1) => fermiKernel d (kappaConst d) (fun j => z a j - z b j) :=
      continuous_pi fun a => continuous_pi fun b =>
        (fermiKernel_continuous d (kappaConst d)).comp (continuous_pi fun j =>
          Continuous.sub ((continuous_apply j).comp (continuous_apply a))
            ((continuous_apply j).comp (continuous_apply b)))
    exact hmat.matrix_det
  have hFdet_bd : ∀ z, ‖Fdet z‖ ≤ (rhoStarConst d) ^ (n + 1) := fun z =>
    (fermiKernel_det_bounds_raw d (kappaConst d) (kappaConst_pos d) z).2.2
  have hdiff_int : ∀ m : ℕ,
      ‖(∫ ξ, campbellMeckeSumC ℓ (factorialSum φ) ξ ∂(μ_Xi : Measure _)) -
        (∫ z : Fin (n + 1) → Cube d.toNat (ℓ + 2), ψLo m z * Fdet (fun a => (z a).1)
          ∂(Measure.pi fun _ : Fin (n + 1) => cubeMeasure d.toNat (ℓ + 2)))‖ ≤
        M_φ * (rhoStarConst d) ^ (n + 1) *
          ∫ z in Set.pi Set.univ (fun _ : Fin (n + 1) => cubeBoxSet d.toNat (ℓ + 2)),
            (rHi m z - rLo m z) ∂volume := by
    intro m
    obtain ⟨hiLo, heqLo⟩ := hXi (n + 1) (Nat.succ_pos n) (ψLo m) (hψLo_cont m)
    obtain ⟨hiErr, heqErr⟩ := hXi (n + 1) (Nat.succ_pos n) (errF m) (herrF_cont m)
    rw [← heqLo, ← integral_sub hint_cm hiLo]
    calc ‖∫ ξ, (campbellMeckeSumC ℓ (factorialSum φ) ξ - factorialSum (ψLo m) ξ) ∂(μ_Xi : Measure _)‖
        ≤ ∫ ξ, ‖campbellMeckeSumC ℓ (factorialSum φ) ξ - factorialSum (ψLo m) ξ‖ ∂(μ_Xi : Measure _) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ξ, (factorialSum (errF m) ξ).re ∂(μ_Xi : Measure _) :=
          integral_mono (hint_cm.sub hiLo).norm (Complex.reCLM.integrable_comp hiErr) (hdiff_ξ m)
      _ = (∫ ξ, factorialSum (errF m) ξ ∂(μ_Xi : Measure _)).re :=
          Complex.reCLM.integral_comp_comm hiErr
      _ = (∫ z : Fin (n + 1) → Cube d.toNat (ℓ + 2), errF m z * Fdet (fun a => (z a).1)
            ∂(Measure.pi fun _ : Fin (n + 1) => cubeMeasure d.toNat (ℓ + 2))).re := by
          rw [heqErr]
      _ ≤ ‖∫ z : Fin (n + 1) → Cube d.toNat (ℓ + 2), errF m z * Fdet (fun a => (z a).1)
            ∂(Measure.pi fun _ : Fin (n + 1) => cubeMeasure d.toNat (ℓ + 2))‖ :=
          le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
      _ ≤ ∫ z : Fin (n + 1) → Cube d.toNat (ℓ + 2), ‖errF m z * Fdet (fun a => (z a).1)‖
            ∂(Measure.pi fun _ : Fin (n + 1) => cubeMeasure d.toNat (ℓ + 2)) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z : Fin (n + 1) → Cube d.toNat (ℓ + 2),
            M_φ * (rhoStarConst d) ^ (n + 1) * (rHi m (fun a => (z a).1) - rLo m (fun a => (z a).1))
            ∂(Measure.pi fun _ : Fin (n + 1) => cubeMeasure d.toNat (ℓ + 2)) := by
          have hintL : Integrable (fun z : Fin (n + 1) → Cube d.toNat (ℓ + 2) =>
              ‖errF m z * Fdet (fun a => (z a).1)‖)
              (Measure.pi fun _ : Fin (n + 1) => cubeMeasure d.toNat (ℓ + 2)) := by
            have hc := ((herrF_cont m).mul (hFdet_cont.comp (continuous_pi fun a =>
              continuous_subtype_val.comp (continuous_apply a)))).norm
            refine (integrable_const (M_φ * (rhoStarConst d) ^ (n + 1))).mono'
              hc.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
            have hs := hr_sand m (fun a => (z a).1)
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul]
            have herr_norm : ‖errF m z‖ ≤ M_φ := by
              dsimp only [errF]
              rw [Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg hM_nn (by linarith [hs.2.1, hs.2.2.1]))]
              have hle1 : rHi m (fun a => (z a).1) - rLo m (fun a => (z a).1) ≤ 1 := by
                linarith [hs.1, hs.2.2.2]
              calc M_φ * (rHi m (fun a => (z a).1) - rLo m (fun a => (z a).1))
                  ≤ M_φ * 1 := mul_le_mul_of_nonneg_left hle1 hM_nn
                _ = M_φ := mul_one _
            exact mul_le_mul herr_norm (hFdet_bd _) (norm_nonneg _) hM_nn
          have hintR : Integrable (fun z : Fin (n + 1) → Cube d.toNat (ℓ + 2) =>
              M_φ * (rhoStarConst d) ^ (n + 1) * (rHi m (fun a => (z a).1) - rLo m (fun a => (z a).1)))
              (Measure.pi fun _ : Fin (n + 1) => cubeMeasure d.toNat (ℓ + 2)) := by
            have hc : Continuous fun z : Fin (n + 1) → Cube d.toNat (ℓ + 2) =>
                M_φ * (rhoStarConst d) ^ (n + 1) * (rHi m (fun a => (z a).1) - rLo m (fun a => (z a).1)) :=
              continuous_const.mul (((hrHi_cont m).sub (hrLo_cont m)).comp
                (continuous_pi fun a => continuous_subtype_val.comp (continuous_apply a)))
            refine (integrable_const (M_φ * (rhoStarConst d) ^ (n + 1))).mono'
              hc.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
            have hs := hr_sand m (fun a => (z a).1)
            have hdiff_nn : 0 ≤ rHi m (fun a => (z a).1) - rLo m (fun a => (z a).1) := by
              linarith [hs.2.1, hs.2.2.1]
            have hdiff_le1 : rHi m (fun a => (z a).1) - rLo m (fun a => (z a).1) ≤ 1 := by
              linarith [hs.1, hs.2.2.2]
            have hCnn : 0 ≤ M_φ * (rhoStarConst d) ^ (n + 1) :=
              mul_nonneg hM_nn (pow_nonneg (rhoStarConst_pos d).le _)
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hCnn hdiff_nn)]
            calc M_φ * (rhoStarConst d) ^ (n + 1) * (rHi m (fun a => (z a).1) - rLo m (fun a => (z a).1))
                ≤ M_φ * (rhoStarConst d) ^ (n + 1) * 1 := mul_le_mul_of_nonneg_left hdiff_le1 hCnn
              _ = M_φ * (rhoStarConst d) ^ (n + 1) := mul_one _
          refine integral_mono hintL hintR fun z => ?_
          have hs := hr_sand m (fun a => (z a).1)
          rw [norm_mul]
          have herr_norm : ‖errF m z‖ = M_φ * (rHi m (fun a => (z a).1) - rLo m (fun a => (z a).1)) := by
            dsimp only [errF]
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg hM_nn (by linarith [hs.2.1, hs.2.2.1]))]
          rw [herr_norm]
          calc M_φ * (rHi m (fun a => (z a).1) - rLo m (fun a => (z a).1)) * ‖Fdet (fun a => (z a).1)‖
              ≤ M_φ * (rHi m (fun a => (z a).1) - rLo m (fun a => (z a).1)) * (rhoStarConst d) ^ (n + 1) :=
                mul_le_mul_of_nonneg_left (hFdet_bd _) (mul_nonneg hM_nn (by linarith [hs.2.1, hs.2.2.1]))
            _ = M_φ * (rhoStarConst d) ^ (n + 1) * (rHi m (fun a => (z a).1) - rLo m (fun a => (z a).1)) := by ring
      _ = M_φ * (rhoStarConst d) ^ (n + 1) *
            ∫ z in Set.pi Set.univ (fun _ : Fin (n + 1) => cubeBoxSet d.toNat (ℓ + 2)),
              (rHi m z - rLo m z) ∂volume := by
          rw [integral_const_mul,
            integral_pi_cube_eq_setIntegral d.toNat (n + 1) (ℓ + 2) (by linarith)
              (fun z => rHi m z - rLo m z)]
  -- A.e. non-boundary on `Fin (n + 1) → Fin d.toNat → ℝ`
  have hae_nonbd : ∀ᵐ z : Fin (n + 1) → Fin d.toNat → ℝ
      ∂((volume : Measure (Fin (n + 1) → Fin d.toNat → ℝ)).restrict
        (Set.pi Set.univ fun _ : Fin (n + 1) => cubeBoxSet d.toNat (ℓ + 2))),
      (∀ j : Fin d.toNat, z 0 j ≠ -(1 / 2 : ℝ) ∧ z 0 j ≠ 1 / 2) ∧
      (∀ (a : Fin n) (j : Fin d.toNat),
        z a.succ j - z 0 j ≠ -(ℓ / 2) ∧ z a.succ j - z 0 j ≠ ℓ / 2) := by
    refine ae_restrict_of_ae ?_
    refine Eventually.and ?_ ?_
    · rw [ae_all_iff]; intro j
      have h0 : ∀ c : ℝ, (volume : Measure (Fin (n + 1) → Fin d.toNat → ℝ))
          {z : Fin (n + 1) → Fin d.toNat → ℝ | z 0 j = c} = 0 := fun c => by
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin d.toNat → ℝ) 0
        have hpre : {z : Fin (n + 1) → Fin d.toNat → ℝ | z 0 j = c} =
            e ⁻¹' ({u : Fin d.toNat → ℝ | u j = c} ×ˢ Set.univ) := by ext z; simp [e]
        rw [hpre, (MeasureTheory.volume_preserving_piFinSuccAbove _ 0).measure_preimage]
        · rw [Measure.volume_eq_prod, Measure.prod_prod, volume_coord_eq_zero d.toNat j c, zero_mul]
        · exact ((isClosed_eq (continuous_apply j) continuous_const).measurableSet.prod
            MeasurableSet.univ).nullMeasurableSet
      rw [ae_iff]
      have hbad : {z : Fin (n + 1) → Fin d.toNat → ℝ | ¬(z 0 j ≠ -(1 / 2 : ℝ) ∧ z 0 j ≠ 1 / 2)} =
          {z | z 0 j = -(1 / 2 : ℝ)} ∪ {z | z 0 j = 1 / 2} := by
        ext z; simp only [Set.mem_setOf_eq, Set.mem_union, ne_eq, not_and_or, not_not]
      rw [hbad]; exact measure_union_null (h0 _) (h0 _)
    · rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro j
      rw [ae_iff]
      have hbad : {z : Fin (n + 1) → Fin d.toNat → ℝ |
            ¬(z a.succ j - z 0 j ≠ -(ℓ / 2) ∧ z a.succ j - z 0 j ≠ ℓ / 2)} =
          {z | z a.succ j - z 0 j = -(ℓ / 2)} ∪ {z | z a.succ j - z 0 j = ℓ / 2} := by
        ext z; simp only [Set.mem_setOf_eq, Set.mem_union, ne_eq, not_and_or, not_not]
      rw [hbad]
      exact measure_union_null (volume_diff_coord_eq_zero d.toNat n a j _)
        (volume_diff_coord_eq_zero d.toNat n a j _)
  have hr_pt_tend : ∀ z : Fin (n + 1) → Fin d.toNat → ℝ,
      (∀ j : Fin d.toNat, z 0 j ≠ -(1 / 2 : ℝ) ∧ z 0 j ≠ 1 / 2) →
      (∀ (a : Fin n) (j : Fin d.toNat),
        z a.succ j - z 0 j ≠ -(ℓ / 2) ∧ z a.succ j - z 0 j ≠ ℓ / 2) →
      ∀ᶠ m in atTop, rLo m z = indE z ∧ rHi m z = indE z := by
    intro z h0 h1
    haveI : Nonempty (Fin d.toNat) := ⟨⟨0, by cases d <;> decide⟩⟩
    have hpos0 : 0 < Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin d.toNat => min |z 0 j + 1 / 2| |z 0 j - 1 / 2|) := by
      rw [Finset.lt_inf'_iff]; intro j _
      exact lt_min (abs_pos.mpr (by intro h; exact (h0 j).1 (by linarith)))
        (abs_pos.mpr (by intro h; exact (h0 j).2 (by linarith)))
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hpos1 : 0 < Finset.univ.inf' Finset.univ_nonempty
        (fun p : Fin n × Fin d.toNat => min |z p.1.succ p.2 - z 0 p.2 + ℓ / 2| |z p.1.succ p.2 - z 0 p.2 - ℓ / 2|) := by
      rw [Finset.lt_inf'_iff]; intro p _
      exact lt_min (abs_pos.mpr (by intro h; exact (h1 p.1 p.2).1 (by linarith)))
        (abs_pos.mpr (by intro h; exact (h1 p.1 p.2).2 (by linarith)))
    filter_upwards [hε_tend.eventually (Iio_mem_nhds (lt_min hpos0 hpos1))] with m hm
    have hε0 : ∀ j : Fin d.toNat,
        εSeq m ≤ |z 0 j + 1 / 2| ∧ εSeq m ≤ |z 0 j - 1 / 2| := fun j => by
      have hle := le_trans (le_trans hm.le (min_le_left _ _))
        (Finset.inf'_le (fun j : Fin d.toNat => min |z 0 j + 1 / 2| |z 0 j - 1 / 2|) (Finset.mem_univ j))
      exact ⟨le_trans hle (min_le_left _ _), le_trans hle (min_le_right _ _)⟩
    have hε1 : ∀ (a : Fin n) (j : Fin d.toNat),
        εSeq m ≤ |z a.succ j - z 0 j + ℓ / 2| ∧ εSeq m ≤ |z a.succ j - z 0 j - ℓ / 2| := fun a j => by
      have hle := le_trans (le_trans hm.le (min_le_right _ _))
        (Finset.inf'_le (fun p : Fin n × Fin d.toNat =>
          min |z p.1.succ p.2 - z 0 p.2 + ℓ / 2| |z p.1.succ p.2 - z 0 p.2 - ℓ / 2|) (Finset.mem_univ (a, j)))
      exact ⟨le_trans hle (min_le_left _ _), le_trans hle (min_le_right _ _)⟩
    have hprod_ind : ((∏ j : Fin d.toNat, if -(1 / 2 : ℝ) ≤ z 0 j ∧ z 0 j < 1 / 2 then (1 : ℝ) else 0) *
        ∏ a : Fin n, ∏ j : Fin d.toNat,
          if -(ℓ / 2) ≤ z a.succ j - z 0 j ∧ z a.succ j - z 0 j < ℓ / 2 then (1 : ℝ) else 0) = indE z := by
      by_cases hE : inUnitHalfOpen (z 0) ∧ ∀ a : Fin n, inShiftedHalfOpen ℓ (z 0) (z a.succ)
      · dsimp only [indE]; rw [if_pos hE]
        rw [Finset.prod_eq_one (fun j _ => if_pos (hE.1 j)),
          Finset.prod_eq_one (fun a _ => Finset.prod_eq_one fun j _ => if_pos (hE.2 a j)), mul_one]
      · dsimp only [indE]; rw [if_neg hE]
        rw [not_and_or] at hE
        rcases hE with h0' | h1'
        · unfold inUnitHalfOpen at h0'; push_neg at h0'; obtain ⟨j₀, hj₀⟩ := h0'
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg fun h => not_lt_of_ge (hj₀ h.1) h.2), zero_mul]
        · push_neg at h1'; obtain ⟨a₀, ha₀⟩ := h1'
          unfold inShiftedHalfOpen at ha₀; push_neg at ha₀; obtain ⟨j₀, hj₀⟩ := ha₀
          rw [Finset.prod_eq_zero (Finset.mem_univ a₀)
            (Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg fun h => not_lt_of_ge (hj₀ h.1) h.2)), mul_zero]
    constructor
    · dsimp only [rLo]
      simp_rw [fun j => rampBelow_eq_ind_of_small (hε_pos m) (hε0 j).1 (hε0 j).2,
        fun a j => rampBelow_eq_ind_of_small (hε_pos m) (hε1 a j).1 (hε1 a j).2]
      exact hprod_ind
    · dsimp only [rHi]
      simp_rw [fun j => rampAbove_eq_ind_of_small (hε_pos m) (hε0 j).1 (hε0 j).2,
        fun a j => rampAbove_eq_ind_of_small (hε_pos m) (hε1 a j).1 (hε1 a j).2]
      exact hprod_ind
  -- Finite measure on the big product box
  haveI : IsFiniteMeasure ((volume : Measure (Fin (n + 1) → Fin d.toNat → ℝ)).restrict
      (Set.pi Set.univ fun _ : Fin (n + 1) => cubeBoxSet d.toNat (ℓ + 2))) := by
    constructor
    rw [Measure.restrict_apply_univ]
    have hvol : (volume : Measure (Fin (n + 1) → Fin d.toNat → ℝ))
        (Set.pi Set.univ fun _ : Fin (n + 1) => cubeBoxSet d.toNat (ℓ + 2)) =
        ∏ _ : Fin (n + 1), (volume : Measure (Fin d.toNat → ℝ)) (cubeBoxSet d.toNat (ℓ + 2)) :=
      Measure.pi_pi _ _
    rw [hvol, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : (volume : Measure (Fin d.toNat → ℝ)) (cubeBoxSet d.toNat (ℓ + 2)) < ⊤ := by
      haveI := isFiniteMeasure_volume_cubeBoxSet d.toNat (ℓ + 2)
      rw [← Measure.restrict_apply_univ]; exact measure_lt_top _ _
    exact ENNReal.pow_lt_top h1
  -- Dominated convergence for error → 0 and main → `∫ indE * Φext_raw * Fdet`
  let Φext_raw : (Fin (n + 1) → Fin d.toNat → ℝ) → ℂ := fun z =>
    φ (fun a => clampCube ℓ hℓ.le (fun j => z a.succ j - z 0 j))
  have hΦext_raw_cont : Continuous Φext_raw :=
    hφ.comp (continuous_pi fun a => (clampCube_continuous ℓ hℓ.le).comp (continuous_pi fun j =>
      Continuous.sub ((continuous_apply j).comp (continuous_apply a.succ))
        ((continuous_apply j).comp (continuous_apply 0))))
  have herr_tend : Tendsto (fun m =>
      M_φ * (rhoStarConst d) ^ (n + 1) *
        ∫ z in Set.pi Set.univ (fun _ : Fin (n + 1) => cubeBoxSet d.toNat (ℓ + 2)),
          (rHi m z - rLo m z) ∂volume) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m =>
        ∫ z in Set.pi Set.univ (fun _ : Fin (n + 1) => cubeBoxSet d.toNat (ℓ + 2)),
          (rHi m z - rLo m z) ∂volume) atTop
        (𝓝 (∫ z in Set.pi Set.univ (fun _ : Fin (n + 1) => cubeBoxSet d.toNat (ℓ + 2)),
          (0 : ℝ) ∂volume)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun m => ((hrHi_cont m).sub (hrLo_cont m)).aestronglyMeasurable)
        (integrable_const 1)
        (fun m => Filter.Eventually.of_forall fun z => by
          have hs := hr_sand m z
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2.1, hs.2.2.1])]
          linarith [hs.1, hs.2.2.2])
        ?_
      filter_upwards [hae_nonbd] with z hz
      have hev := hr_pt_tend z hz.1 hz.2
      exact tendsto_const_nhds.congr' (hev.mono fun m hm => by dsimp only; rw [hm.1, hm.2, sub_self])
    rw [integral_zero] at h0
    simpa using h0.const_mul (M_φ * (rhoStarConst d) ^ (n + 1))
  have hmain_tend : Tendsto (fun m =>
      ∫ z : Fin (n + 1) → Cube d.toNat (ℓ + 2), ψLo m z * Fdet (fun a => (z a).1)
        ∂(Measure.pi fun _ : Fin (n + 1) => cubeMeasure d.toNat (ℓ + 2))) atTop
      (𝓝 (∫ z in Set.pi Set.univ (fun _ : Fin (n + 1) => cubeBoxSet d.toNat (ℓ + 2)),
        ((indE z : ℝ) : ℂ) * Φext_raw z * Fdet z ∂volume)) := by
    have hrew : ∀ m,
        (∫ z : Fin (n + 1) → Cube d.toNat (ℓ + 2), ψLo m z * Fdet (fun a => (z a).1)
          ∂(Measure.pi fun _ : Fin (n + 1) => cubeMeasure d.toNat (ℓ + 2))) =
        ∫ z in Set.pi Set.univ (fun _ : Fin (n + 1) => cubeBoxSet d.toNat (ℓ + 2)),
          ((rLo m z : ℝ) : ℂ) * Φext_raw z * Fdet z ∂volume := fun m =>
      integral_pi_cube_eq_setIntegral d.toNat (n + 1) (ℓ + 2) (by linarith)
        (fun z => ((rLo m z : ℝ) : ℂ) * Φext_raw z * Fdet z)
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun _ => M_φ * (rhoStarConst d) ^ (n + 1))
      (fun m => (((Complex.continuous_ofReal.comp (hrLo_cont m)).mul hΦext_raw_cont).mul hFdet_cont).aestronglyMeasurable)
      (integrable_const _)
      (fun m => Filter.Eventually.of_forall fun z => by
        have hs := hr_sand m z
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
        have hr1 : rLo m z ≤ 1 := le_trans hs.2.1 (le_trans hs.2.2.1 hs.2.2.2)
        calc rLo m z * ‖Φext_raw z‖ * ‖Fdet z‖
            ≤ 1 * M_φ * (rhoStarConst d) ^ (n + 1) := by
              refine mul_le_mul (mul_le_mul hr1 (hφ_bd _) (norm_nonneg _) zero_le_one) (hFdet_bd z)
                (norm_nonneg _) (by positivity)
          _ = M_φ * (rhoStarConst d) ^ (n + 1) := by ring)
      ?_
    filter_upwards [hae_nonbd] with z hz
    have hev := hr_pt_tend z hz.1 hz.2
    exact tendsto_const_nhds.congr' (hev.mono fun m hm => by dsimp only; rw [hm.1])
  have hcm_eq_setInt :
      ∫ ξ, campbellMeckeSumC ℓ (factorialSum φ) ξ ∂(μ_Xi : Measure _) =
        ∫ z in Set.pi Set.univ (fun _ : Fin (n + 1) => cubeBoxSet d.toNat (ℓ + 2)),
          ((indE z : ℝ) : ℂ) * Φext_raw z * Fdet z ∂volume := by
    have hdist : Tendsto (fun m =>
        dist (∫ z : Fin (n + 1) → Cube d.toNat (ℓ + 2), ψLo m z * Fdet (fun a => (z a).1)
            ∂(Measure.pi fun _ : Fin (n + 1) => cubeMeasure d.toNat (ℓ + 2)))
          (∫ ξ, campbellMeckeSumC ℓ (factorialSum φ) ξ ∂(μ_Xi : Measure _))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) herr_tend
      rw [dist_comm, dist_eq_norm]
      exact hdiff_int m
    exact tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.mpr hdist) hmain_tend
  -- Step 2: Drop the outer box restriction (since `indE z ≠ 0` implies `z` lies in the big box!),
  -- then apply Fubini + translation invariance `z' = y + z₀` + `palmKernel_schur_det`!
  have hdrop : (∫ z in Set.pi Set.univ (fun _ : Fin (n + 1) => cubeBoxSet d.toNat (ℓ + 2)),
        ((indE z : ℝ) : ℂ) * Φext_raw z * Fdet z ∂volume) =
      ∫ z : Fin (n + 1) → Fin d.toNat → ℝ, ((indE z : ℝ) : ℂ) * Φext_raw z * Fdet z ∂volume := by
    rw [← integral_indicator (MeasurableSet.univ_pi fun _ => cubeBoxSet_measurableSet d.toNat (ℓ + 2))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ Set.pi Set.univ (fun _ : Fin (n + 1) => cubeBoxSet d.toNat (ℓ + 2))
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      have hnotE : ¬(inUnitHalfOpen (z 0) ∧ ∀ a : Fin n, inShiftedHalfOpen ℓ (z 0) (z a.succ)) := by
        intro hE
        apply hz
        intro b _ j _
        refine Fin.cases ?_ (fun a => ?_) b
        · have h0 := hE.1 j; exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
        · have h0 := hE.1 j; have ha := hE.2 a j; exact ⟨by linarith [h0.1, ha.1], by linarith [h0.2, ha.2]⟩
      simp [indE, hnotE]
  rw [hcm_eq_setInt, hdrop]
  -- Fubini via `volume_preserving_piFinSuccAbove 0`
  let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin d.toNat → ℝ) 0
  have hmp0 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Fin d.toNat → ℝ) 0
  have hFub_int : Integrable (fun z : Fin (n + 1) → Fin d.toNat → ℝ =>
      ((indE z : ℝ) : ℂ) * Φext_raw z * Fdet z) volume := by
    let Bbig := Set.pi Set.univ (fun _ : Fin (n + 1) => cubeBoxSet d.toNat (ℓ + 2))
    have hmeas : AEStronglyMeasurable (fun z => ((indE z : ℝ) : ℂ) * Φext_raw z * Fdet z) volume := by
      have hind_meas : Measurable indE := by
        have hset : MeasurableSet {z : Fin (n + 1) → Fin d.toNat → ℝ |
            inUnitHalfOpen (z 0) ∧ ∀ a : Fin n, inShiftedHalfOpen ℓ (z 0) (z a.succ)} := by
          have heq0 : {z : Fin (n + 1) → Fin d.toNat → ℝ |
              inUnitHalfOpen (z 0) ∧ ∀ a : Fin n, inShiftedHalfOpen ℓ (z 0) (z a.succ)} =
              {z | inUnitHalfOpen (z 0)} ∩ ⋂ a : Fin n, {z | inShiftedHalfOpen ℓ (z 0) (z a.succ)} := by
            ext z; simp
          rw [heq0]
          refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun a => ?_)
          · have h0set : {z : Fin (n + 1) → Fin d.toNat → ℝ | inUnitHalfOpen (z 0)} =
                (fun z : Fin (n + 1) → Fin d.toNat → ℝ => z 0) ⁻¹'
                  (Set.pi Set.univ fun _ : Fin d.toNat => Set.Ico (-(1 / 2 : ℝ)) (1 / 2)) := by
              ext z; simp [inUnitHalfOpen]
            rw [h0set]
            exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage (measurable_pi_apply (0 : Fin (n + 1)))
          · have heq : {z : Fin (n + 1) → Fin d.toNat → ℝ | inShiftedHalfOpen ℓ (z 0) (z a.succ)} =
                ⋂ j : Fin d.toNat,
                  {z | -(ℓ / 2) ≤ z a.succ j - z 0 j} ∩ {z | z a.succ j - z 0 j < ℓ / 2} := by
              ext z; simp [inShiftedHalfOpen]
            rw [heq]
            refine MeasurableSet.iInter fun j => MeasurableSet.inter ?_ ?_
            · exact (isClosed_le continuous_const (Continuous.sub
                ((continuous_apply j).comp (continuous_apply a.succ : Continuous fun z : Fin (n + 1) → Fin d.toNat → ℝ => z a.succ))
                ((continuous_apply j).comp (continuous_apply (0 : Fin (n + 1)) : Continuous fun z : Fin (n + 1) → Fin d.toNat → ℝ => z 0)))).measurableSet
            · exact (isOpen_lt (Continuous.sub
                ((continuous_apply j).comp (continuous_apply a.succ : Continuous fun z : Fin (n + 1) → Fin d.toNat → ℝ => z a.succ))
                ((continuous_apply j).comp (continuous_apply (0 : Fin (n + 1)) : Continuous fun z : Fin (n + 1) → Fin d.toNat → ℝ => z 0))) continuous_const).measurableSet
        exact Measurable.ite hset measurable_const measurable_const
      exact (((Complex.continuous_ofReal.measurable.comp hind_meas).mul hΦext_raw_cont.measurable).mul
        hFdet_cont.measurable).aestronglyMeasurable
    have hBbig_fin : (volume : Measure (Fin (n + 1) → Fin d.toNat → ℝ)) Bbig < ⊤ := by
      have h1 : (volume : Measure (Fin (n + 1) → Fin d.toNat → ℝ)).restrict Bbig Set.univ < ⊤ :=
        measure_lt_top _ _
      rwa [Measure.restrict_apply_univ] at h1
    refine ((integrableOn_const (hs := hBbig_fin.ne) (C := M_φ * (rhoStarConst d) ^ (n + 1))).integrable_indicator
      (MeasurableSet.univ_pi fun _ => cubeBoxSet_measurableSet d.toNat (ℓ + 2))).mono'
      hmeas (Filter.Eventually.of_forall fun z => ?_)
    by_cases hE : inUnitHalfOpen (z 0) ∧ ∀ a : Fin n, inShiftedHalfOpen ℓ (z 0) (z a.succ)
    · have hzB : z ∈ Bbig := fun b _ j _ => Fin.cases
        ⟨by linarith [(hE.1 j).1], by linarith [(hE.1 j).2]⟩
        (fun a => ⟨by linarith [(hE.1 j).1, (hE.2 a j).1], by linarith [(hE.1 j).2, (hE.2 a j).2]⟩) b
      rw [Set.indicator_of_mem hzB]
      dsimp only [indE]; rw [if_pos hE, Complex.ofReal_one, one_mul, norm_mul]
      exact mul_le_mul (hφ_bd _) (hFdet_bd z) (norm_nonneg _) hM_nn
    · dsimp only [indE]; rw [if_neg hE, Complex.ofReal_zero, zero_mul, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => mul_nonneg hM_nn (pow_nonneg (rhoStarConst_pos d).le _)) z
  let G : (Fin d.toNat → ℝ) × (Fin n → Fin d.toNat → ℝ) → ℂ := fun p =>
    ((indE (e0.symm p) : ℝ) : ℂ) * Φext_raw (e0.symm p) * Fdet (e0.symm p)
  have hcomp_eq : (fun z => ((indE z : ℝ) : ℂ) * Φext_raw z * Fdet z) = G ∘ e0 := by
    funext z; simp [G]
  have hG_int : Integrable G volume := by
    have hmp0' : MeasurePreserving e0 volume (volume : Measure ((Fin d.toNat → ℝ) × (Fin n → Fin d.toNat → ℝ))) := by
      rw [Measure.volume_eq_prod]; exact hmp0
    rw [← hmp0'.integrable_comp_emb e0.measurableEmbedding]
    simpa [hcomp_eq] using hFub_int
  have hsplit : (∫ z : Fin (n + 1) → Fin d.toNat → ℝ, ((indE z : ℝ) : ℂ) * Φext_raw z * Fdet z ∂volume) =
      ∫ z₀ : Fin d.toNat → ℝ, ∫ z' : Fin n → Fin d.toNat → ℝ, G (z₀, z') ∂volume ∂volume := by
    have hmp0' : MeasurePreserving e0 volume (volume : Measure ((Fin d.toNat → ℝ) × (Fin n → Fin d.toNat → ℝ))) := by
      rw [Measure.volume_eq_prod]; exact hmp0
    rw [hcomp_eq]; change ∫ z, G (e0 z) ∂volume = _; rw [hmp0'.integral_comp e0.measurableEmbedding G, Measure.volume_eq_prod,
      MeasureTheory.integral_prod G (by rwa [← Measure.volume_eq_prod])]
  rw [hsplit]
  -- Translation invariance `z' ↦ fun a => y a + z₀` on the inner integral!
  let innerVal : ℂ :=
    ∫ y : Fin n → Fin d.toNat → ℝ,
      (if ∀ (a : Fin n) (j : Fin d.toNat), -(ℓ / 2) ≤ y a j ∧ y a j < ℓ / 2 then
        φ (fun a => clampCube ℓ hℓ.le (y a)) *
          Fdet (Fin.cons (α := fun _ => Fin d.toNat → ℝ) 0 y)
      else 0) ∂volume
  have hinner : ∀ z₀ : Fin d.toNat → ℝ,
      (∫ z' : Fin n → Fin d.toNat → ℝ, G (z₀, z') ∂volume) =
        if inUnitHalfOpen z₀ then innerVal else 0 := by
    intro z₀
    by_cases hz₀ : inUnitHalfOpen z₀
    · rw [if_pos hz₀]
      have htrans := MeasureTheory.integral_add_right_eq_self
        (μ := (volume : Measure (Fin n → Fin d.toNat → ℝ)))
        (fun y : Fin n → Fin d.toNat → ℝ => G (z₀, y)) (fun _ : Fin n => z₀)
      rw [← htrans]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      have he_eq : e0.symm (z₀, y + fun _ => z₀) =
          Fin.cons (α := fun _ => Fin d.toNat → ℝ) z₀ (fun a => y a + z₀) := by
        funext b
        refine Fin.cases ?_ (fun a => ?_) b <;> simp [e0]
      dsimp only [G]
      rw [he_eq]
      have hdiff_eq : ∀ a b : Fin (n + 1),
          (fun j : Fin d.toNat =>
            (Fin.cons (α := fun _ => Fin d.toNat → ℝ) z₀ (fun a => y a + z₀) a) j -
            (Fin.cons (α := fun _ => Fin d.toNat → ℝ) z₀ (fun a => y a + z₀) b) j) =
          (fun j : Fin d.toNat =>
            (Fin.cons (α := fun _ => Fin d.toNat → ℝ) 0 y a) j -
            (Fin.cons (α := fun _ => Fin d.toNat → ℝ) 0 y b) j) := by
        intro a b; funext j
        refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;>
          simp [Pi.add_apply]
      have hFdet_eq : Fdet (Fin.cons (α := fun _ => Fin d.toNat → ℝ) z₀ (fun a => y a + z₀)) =
          Fdet (Fin.cons (α := fun _ => Fin d.toNat → ℝ) 0 y) := by
        dsimp only [Fdet]; congr 1; ext a b; exact congrArg (fermiKernel d (kappaConst d)) (hdiff_eq a b)
      have hΦ_eq : Φext_raw (Fin.cons (α := fun _ => Fin d.toNat → ℝ) z₀ (fun a => y a + z₀)) =
          φ (fun a => clampCube ℓ hℓ.le (y a)) := by
        dsimp only [Φext_raw]; congr 1; funext a; congr 1; funext j; simp
      have hcond_eq : (inUnitHalfOpen (Fin.cons (α := fun _ => Fin d.toNat → ℝ) z₀ (fun a => y a + z₀) 0) ∧
          ∀ a : Fin n, inShiftedHalfOpen ℓ
            (Fin.cons (α := fun _ => Fin d.toNat → ℝ) z₀ (fun a => y a + z₀) 0)
            (Fin.cons (α := fun _ => Fin d.toNat → ℝ) z₀ (fun a => y a + z₀) a.succ)) ↔
          (∀ (a : Fin n) (j : Fin d.toNat), -(ℓ / 2) ≤ y a j ∧ y a j < ℓ / 2) := by
        simp [inShiftedHalfOpen, hz₀]
      rw [hFdet_eq, hΦ_eq]
      dsimp only [indE]
      by_cases hy : ∀ (a : Fin n) (j : Fin d.toNat), -(ℓ / 2) ≤ y a j ∧ y a j < ℓ / 2
      · rw [if_pos (hcond_eq.mpr hy), if_pos hy, Complex.ofReal_one, one_mul]
      · rw [if_neg (mt hcond_eq.mp hy), if_neg hy, Complex.ofReal_zero, zero_mul, zero_mul]
    · rw [if_neg hz₀]
      have hzero : ∀ z' : Fin n → Fin d.toNat → ℝ, G (z₀, z') = 0 := fun z' => by
        dsimp only [G, indE]
        have h0 : (e0.symm (z₀, z')) 0 = z₀ := by simp [e0]
        rw [h0, if_neg (fun h => hz₀ h.1), Complex.ofReal_zero, zero_mul, zero_mul]
      simp_rw [hzero, integral_zero]
  simp_rw [hinner]
  -- Outer integral over `z₀ ∈ [-1/2, 1/2)^d` multiplies by `volume([-1/2, 1/2)^d) = 1`!
  have houter : (∫ z₀ : Fin d.toNat → ℝ, if inUnitHalfOpen z₀ then innerVal else 0 ∂volume) = innerVal := by
    let Ubox : Set (Fin d.toNat → ℝ) := Set.pi Set.univ fun _ : Fin d.toNat => Set.Ico (-(1 / 2 : ℝ)) (1 / 2)
    have heq : (fun z₀ : Fin d.toNat → ℝ => if inUnitHalfOpen z₀ then innerVal else 0) =
        Set.indicator Ubox (fun _ => innerVal) := by
      funext z₀
      by_cases h : inUnitHalfOpen z₀
      · have hmem : z₀ ∈ Ubox := fun j _ => h j
        rw [if_pos h, Set.indicator_of_mem hmem]
      · have hnot : z₀ ∉ Ubox := fun hm => h fun j => hm j (Set.mem_univ j)
        rw [if_neg h, Set.indicator_of_notMem hnot]
    rw [heq, integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ico),
      setIntegral_const, Complex.real_smul]
    have hvol : (volume Ubox).toReal = 1 := by
      rw [MeasureTheory.volume_pi_pi]
      simp only [Real.volume_Ico, sub_neg_eq_add, add_halves, ENNReal.ofReal_one, Finset.prod_const_one,
        ENNReal.toReal_one]
    change (((volume Ubox).toReal : ℝ) : ℂ) * innerVal = innerVal
    rw [hvol, Complex.ofReal_one, one_mul]
  rw [houter]
  -- Finally, replace `Ico` by `Icc` (a.e. equal), transfer back to `Cube d ℓ`, and apply `palmKernel_schur_det`!
  have hinner_eq : innerVal =
      ∫ y in Set.pi Set.univ (fun _ : Fin n => cubeBoxSet d.toNat ℓ),
        φ (fun a => clampCube ℓ hℓ.le (y a)) *
          Fdet (Fin.cons (α := fun _ => Fin d.toNat → ℝ) 0 y) ∂volume := by
    rw [← integral_indicator (MeasurableSet.univ_pi fun _ => cubeBoxSet_measurableSet d.toNat ℓ)]
    refine integral_congr_ae ?_
    -- Agree outside the boundary `{y | ∃ a j, y a j = ℓ / 2}` of measure zero!
    have hnull : ∀ᵐ y : Fin n → Fin d.toNat → ℝ ∂volume,
        ∀ (a : Fin n) (j : Fin d.toNat), y a j ≠ ℓ / 2 := by
      rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro j; rw [ae_iff]
      simp only [not_not]
      cases n with
      | zero => exact Fin.elim0 a
      | succ n' =>
        let ea := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) => Fin d.toNat → ℝ) a
        have hpre : {y : Fin (n' + 1) → Fin d.toNat → ℝ | y a j = ℓ / 2} =
            ea ⁻¹' ({u : Fin d.toNat → ℝ | u j = ℓ / 2} ×ˢ Set.univ) := by ext y; simp [ea]
        rw [hpre, (MeasureTheory.volume_preserving_piFinSuccAbove _ a).measure_preimage]
        · rw [Measure.volume_eq_prod, Measure.prod_prod, volume_coord_eq_zero d.toNat j (ℓ / 2), zero_mul]
        · exact ((isClosed_eq (continuous_apply j) continuous_const).measurableSet.prod
            MeasurableSet.univ).nullMeasurableSet
    filter_upwards [hnull] with y hy
    by_cases hIcc : y ∈ Set.pi Set.univ (fun _ : Fin n => cubeBoxSet d.toNat ℓ)
    · have hIco : ∀ (a : Fin n) (j : Fin d.toNat), -(ℓ / 2) ≤ y a j ∧ y a j < ℓ / 2 := fun a j =>
        ⟨(hIcc a (Set.mem_univ a) j (Set.mem_univ j)).1,
          lt_of_le_of_ne (hIcc a (Set.mem_univ a) j (Set.mem_univ j)).2 (hy a j)⟩
      rw [if_pos hIco, Set.indicator_of_mem hIcc]
    · have hnotIco : ¬∀ (a : Fin n) (j : Fin d.toNat), -(ℓ / 2) ≤ y a j ∧ y a j < ℓ / 2 := by
        intro h; apply hIcc; intro a _ j _; exact ⟨(h a j).1, (h a j).2.le⟩
      rw [if_neg hnotIco, Set.indicator_of_notMem hIcc]
  rw [hinner_eq, ← integral_pi_cube_eq_setIntegral d.toNat n ℓ hℓ.le
    (fun y => φ (fun a => clampCube ℓ hℓ.le (y a)) *
      Fdet (Fin.cons (α := fun _ => Fin d.toNat → ℝ) 0 y)),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  have hclamp : (fun a : Fin n => clampCube ℓ hℓ.le (y a).1) = y := by
    funext a; apply Subtype.ext; exact clampCube_eq_of_mem ℓ hℓ.le (y a).1 (y a).2
  rw [hclamp, ← mul_left_comm, ← palmKernel_schur_det d n (fun a => (y a).1)]

/-- **Shirai–Takahashi Theorem:** `reducedPalmMeasure d ℓ hℓ` is the reduced Palm determinantal
point process with kernel (1.5). -/
theorem reducedPalmMeasure_isPalm (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    IsPalmDeterminantalProcess d ℓ (reducedPalmMeasure d ℓ hℓ) := by
  intro n hn φ hφ
  have hcm := campbellMecke_factorialSum_eq d ℓ hℓ (fermiDPP d ℓ hℓ) (fermiDPP_isDPP d ℓ hℓ) n hn φ hφ
  have hfac_cont : Continuous (factorialSum φ) := by
    rw [continuous_sigma_iff]
    intro k
    unfold factorialSum
    refine continuous_coinduced_dom.mpr ?_
    change Continuous (fun x : Fin k → Cube d.toNat ℓ => ∑ f : Fin n ↪ Fin k, φ (x ∘ f))
    exact continuous_finset_sum (Finset.univ : Finset (Fin n ↪ Fin k)) fun f _ =>
      hφ.comp (continuous_pi fun a => continuous_apply (f a))
  have hint := integral_reducedPalmRawMeasure d ℓ hℓ hfac_cont.measurable hcm.2.1
  exact ⟨hint.1, hint.2.2.trans hcm.2.2⟩

/-- **Campbell–Mecke Identity:** For any stationary Fermi DPP `μ_Xi` on `Cube d (ℓ + 2)` and any
`n ≥ 1`, continuous `φ : (Fin n → Cube d ℓ) → ℂ`, the `n`-point factorial moment of
`reducedPalmMeasure d ℓ hℓ` equals `ρ_*⁻¹` times the Campbell–Mecke integral of `factorialSum φ`
against `μ_Xi`. -/
theorem reducedPalmMeasure_campbell_mecke (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (μ_Xi : ProbabilityMeasure (PointConfig d.toNat (ℓ + 2)))
    (hXi : IsDeterminantalProcess d (kappaConst d) (ℓ + 2) μ_Xi)
    (n : ℕ) (hn : 1 ≤ n) (φ : (Fin n → Cube d.toNat ℓ) → ℂ) (hφ : Continuous φ) :
    Integrable (campbellMeckeSumC ℓ (factorialSum φ))
      (μ_Xi : Measure (PointConfig d.toNat (ℓ + 2))) ∧
    ∫ ζ, factorialSum φ ζ ∂(reducedPalmMeasure d ℓ hℓ : Measure (PointConfig d.toNat ℓ)) =
      ((rhoStarConst d : ℝ) : ℂ)⁻¹ *
        ∫ ξ, campbellMeckeSumC ℓ (factorialSum φ) ξ
          ∂(μ_Xi : Measure (PointConfig d.toNat (ℓ + 2))) := by
  have hcm := campbellMecke_factorialSum_eq d ℓ hℓ μ_Xi hXi n hn φ hφ
  have hpalm := reducedPalmMeasure_isPalm d ℓ hℓ n hn φ hφ
  exact ⟨hcm.1, hpalm.2.trans hcm.2.2.symm⟩

/-! ## Part 4: Moment uniqueness and weak convergence for the reduced Palm DPP -/

private lemma finset_prod_le_one_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ} (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using finset_prod_le_prod_of_nonneg s hf0 hf1

private lemma compactSpace_cube (d : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : CompactSpace (Cube d ℓ) := by
  have hset : {y : Fin d → ℝ | ∀ j : Fin d, |y j| ≤ ℓ / 2} =
      Set.pi Set.univ fun _ : Fin d => Set.Icc (-(ℓ / 2)) (ℓ / 2) := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, abs_le]
  have hc : IsCompact {y : Fin d → ℝ | ∀ j : Fin d, |y j| ≤ ℓ / 2} := by
    rw [hset]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  exact isCompact_iff_compactSpace.mp hc

private lemma compactSpace_symCube (d k : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    CompactSpace (Quotient (symSetoid (Cube d ℓ) k)) := by
  haveI : CompactSpace (Cube d ℓ) := compactSpace_cube d hℓ
  rw [← isCompact_univ_iff]
  have hsurj : Set.range (Quotient.mk (symSetoid (Cube d ℓ) k)) = Set.univ :=
    Set.range_eq_univ.mpr Quotient.exists_rep
  rw [← hsurj]
  exact isCompact_range continuous_quotient_mk'

private lemma isClopen_le_slice (d M : ℕ) (ℓ : ℝ) :
    IsClopen {ξ : PointConfig d ℓ | ξ.1 ≤ M} := by
  have hcont : Continuous (Sigma.fst : PointConfig d ℓ → ℕ) :=
    continuous_sigma_iff.mpr fun _ => continuous_const
  exact (isClopen_discrete {k : ℕ | k ≤ M}).preimage hcont

private lemma isCompact_le_slice (d M : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    IsCompact {ξ : PointConfig d ℓ | ξ.1 ≤ M} := by
  have hunion : {ξ : PointConfig d ℓ | ξ.1 ≤ M} =
      ⋃ k ∈ Finset.range (M + 1), Set.range (Sigma.mk k) := by
    ext ⟨k, q⟩
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_range]
    constructor
    · intro hk
      exact ⟨k, Nat.lt_succ_of_le hk, q, rfl⟩
    · rintro ⟨k', hk', q', h⟩
      cases h
      exact Nat.lt_succ_iff.mp hk'
  rw [hunion]
  refine (Finset.range (M + 1)).isCompact_biUnion fun k _ => ?_
  haveI : CompactSpace (Quotient (symSetoid (Cube d ℓ) k)) := compactSpace_symCube d k hℓ
  exact isCompact_range continuous_sigmaMk

private lemma factorialSum_continuous {d n : ℕ} {ℓ : ℝ}
    (φ : (Fin n → Cube d ℓ) → ℂ) (hφ : Continuous φ) :
    Continuous (factorialSum φ) := by
  rw [continuous_sigma_iff]
  intro k
  unfold factorialSum
  refine continuous_coinduced_dom.mpr ?_
  change Continuous (fun x : Fin k → Cube d ℓ => ∑ f : Fin n ↪ Fin k, φ (x ∘ f))
  exact continuous_finset_sum (Finset.univ : Finset (Fin n ↪ Fin k)) fun f _ =>
    hφ.comp (continuous_pi fun a => continuous_apply (f a))

private lemma card_embedding_image_eq {n k : ℕ} (S : Finset (Fin k)) (hS : S.card = n) :
    (Finset.univ.filter (fun f : Fin n ↪ Fin k => Finset.univ.image f = S)).card =
      n.factorial := by
  rw [← Fintype.card_subtype]
  let e1 : {f : Fin n ↪ Fin k // Finset.univ.image f = S} ≃ (Fin n ≃ ↥S) :=
    { toFun := fun ⟨f, hf⟩ =>
        Equiv.ofBijective (fun a => ⟨f a, hf ▸ Finset.mem_image_of_mem f (Finset.mem_univ a)⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun a b hab => f.injective (congrArg Subtype.val hab), by simp [hS]⟩)
      invFun := fun e =>
        ⟨⟨fun a => (e a).1, fun a b hab => e.injective (Subtype.ext hab)⟩, by
          ext y
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, rfl⟩; exact (e a).2
          · intro hy
            refine ⟨e.symm ⟨y, hy⟩, ?_⟩
            change (e (e.symm ⟨y, hy⟩)).1 = y
            rw [e.apply_symm_apply]⟩
      left_inv := fun ⟨f, hf⟩ => by
        ext a
        rfl
      right_inv := fun e => by
        ext a
        rfl }
  have e2 : (Fin n ≃ ↥S) ≃ Equiv.Perm (Fin n) :=
    Equiv.equivCongr (Equiv.refl (Fin n)) (Fintype.equivFinOfCardEq (by simp [hS]))
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_perm, Fintype.card_fin]

private lemma prod_one_add_eq_sum_factorialSum {d : ℕ} {ℓ : ℝ}
    (h : Cube d ℓ → ℂ) (ξ : PointConfig d ℓ) :
    Quotient.liftOn ξ.2 (fun x : Fin ξ.1 → Cube d ℓ => ∏ i : Fin ξ.1, (1 + h (x i)))
      (by
        intro x y ⟨σ, hσ⟩
        refine (Equiv.prod_comp σ (fun i => 1 + h (x i))).symm.trans ?_
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← hσ]; rfl) =
      ∑ n ∈ Finset.range (ξ.1 + 1),
        ((n.factorial : ℂ)⁻¹) *
          factorialSum (fun y : Fin n → Cube d ℓ => ∏ a : Fin n, h (y a)) ξ := by
  rcases ξ with ⟨k, q⟩
  refine Quotient.inductionOn q fun x => ?_
  change ∏ i : Fin k, (1 + h (x i)) =
    ∑ n ∈ Finset.range (k + 1),
      ((n.factorial : ℂ)⁻¹) * ∑ f : Fin n ↪ Fin k, ∏ a : Fin n, h (x (f a))
  rw [Finset.prod_one_add, Finset.powerset_univ]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (k + 1))
    (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hfib : ∑ f : Fin n ↪ Fin k, ∏ a : Fin n, h (x (f a)) =
      (n.factorial : ℂ) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = n), ∏ i ∈ S, h (x i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin n ↪ Fin k => Finset.univ.image f)
      (t := Finset.univ.filter (fun S : Finset (Fin k) => S.card = n))
      (fun f _ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin])]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hinner : ∀ f ∈ Finset.univ.filter (fun f : Fin n ↪ Fin k => Finset.univ.image f = S),
        (∏ a : Fin n, h (x (f a))) = ∏ i ∈ S, h (x i) := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rw [← hf, Finset.prod_image (fun a _ b _ hab => f.injective hab)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, card_embedding_image_eq S hS]
  rw [hfib, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

private lemma power_series_eq_zero {c : ℕ → ℝ} (hsum : Summable (fun k => |c k|))
    (hzero : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∑' k : ℕ, z ^ k * c k = 0) :
    ∀ k : ℕ, c k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hle : ∀ z : ℝ, 0 < z → z ≤ 1 → |c k| ≤ z * ∑' m : ℕ, |c m| := by
      intro z hz0 hz1
      have hzs : Summable (fun n => z ^ n * c n) := by
        refine Summable.of_norm_bounded (g := fun n => |c n|) hsum fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz0.le hz1)
      have hz_zero : ∑' n : ℕ, z ^ n * c n = 0 := hzero z hz0.le hz1
      rw [← hzs.sum_add_tsum_nat_add k] at hz_zero
      have hhead : ∑ j ∈ Finset.range k, z ^ j * c j = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [ih j (Finset.mem_range.mp hj), mul_zero]
      rw [hhead, zero_add] at hz_zero
      have htail : ∑' m : ℕ, z ^ (m + k) * c (m + k) =
          z ^ k * ∑' m : ℕ, z ^ m * c (m + k) := by
        rw [← tsum_mul_left]
        congr 1
        funext m
        rw [pow_add]
        ring
      rw [htail] at hz_zero
      have hshift : ∑' m : ℕ, z ^ m * c (m + k) = 0 :=
        (mul_eq_zero.mp hz_zero).resolve_left (pow_ne_zero k hz0.ne')
      have hshiftsum : Summable (fun m => z ^ m * c (m + k)) := by
        refine Summable.of_norm_bounded (g := fun m => |c (m + k)|)
          ((summable_nat_add_iff k).mpr hsum) fun m => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz0.le hz1)
      rw [hshiftsum.tsum_eq_zero_add] at hshift
      simp only [pow_zero, one_mul, zero_add] at hshift
      have hck : c k = -∑' m : ℕ, z ^ (m + 1) * c (m + 1 + k) := eq_neg_of_add_eq_zero_left hshift
      have htailSumNorm : Summable (fun m => ‖z ^ (m + 1) * c (m + 1 + k)‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
          ((summable_nat_add_iff (k + 1)).mpr hsum)
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
        have hidx : m + 1 + k = m + (k + 1) := by omega
        rw [hidx]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz0.le hz1)
      have hbound1 : |c k| ≤ ∑' m : ℕ, ‖z ^ (m + 1) * c (m + 1 + k)‖ := by
        rw [hck, abs_neg, ← Real.norm_eq_abs]
        exact norm_tsum_le_tsum_norm htailSumNorm
      have hbound2 : ∑' m : ℕ, ‖z ^ (m + 1) * c (m + 1 + k)‖ ≤
          ∑' m : ℕ, z * |c (m + (k + 1))| := by
        refine Summable.tsum_le_tsum (fun m => ?_) htailSumNorm
          (((summable_nat_add_iff (k + 1)).mpr hsum).mul_left z)
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0, pow_succ']
        have hidx : m + 1 + k = m + (k + 1) := by omega
        rw [hidx, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz0.le hz1)) hz0.le
      have hbound3 : ∑' m : ℕ, |c (m + (k + 1))| ≤ ∑' m : ℕ, |c m| := by
        rw [← hsum.sum_add_tsum_nat_add (k + 1)]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => abs_nonneg _)
      calc |c k| ≤ ∑' m : ℕ, ‖z ^ (m + 1) * c (m + 1 + k)‖ := hbound1
        _ ≤ ∑' m : ℕ, z * |c (m + (k + 1))| := hbound2
        _ = z * ∑' m : ℕ, |c (m + (k + 1))| := tsum_mul_left
        _ ≤ z * ∑' m : ℕ, |c m| := mul_le_mul_of_nonneg_left hbound3 hz0.le
    by_contra hne
    have hpos : 0 < |c k| := abs_pos.mpr hne
    set S : ℝ := ∑' m : ℕ, |c m|
    have hS0 : 0 ≤ S := tsum_nonneg fun _ => abs_nonneg _
    have hSpos : 0 < S := by
      have h1 := hle 1 zero_lt_one le_rfl
      linarith
    set z : ℝ := min 1 (|c k| / (2 * S))
    have hz0 : 0 < z := lt_min zero_lt_one (div_pos hpos (by linarith))
    have hz1 : z ≤ 1 := min_le_left _ _
    have hstep := hle z hz0 hz1
    have hz2 : z * S ≤ |c k| / 2 := by
      have hzle : z ≤ |c k| / (2 * S) := min_le_right _ _
      calc z * S ≤ (|c k| / (2 * S)) * S := mul_le_mul_of_nonneg_right hzle hS0
        _ = |c k| / 2 := by field_simp [hSpos.ne']
    linarith

private lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X] [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x => s.inf' hs (fun i => f i x) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    by_cases hse : s = ∅
    · subst hse
      exact (hf a (Finset.mem_insert_self a ∅)).congr fun x => by simp
    · have hs' : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hse
      have hcont : Continuous fun x => min (f a x) (s.inf' hs' (fun i => f i x)) :=
        (hf a (Finset.mem_insert_self a s)).min
          (ih hs' fun i hi => hf i (Finset.mem_insert_of_mem hi))
      refine hcont.congr fun x => le_antisymm ?_ ?_
      · rw [Finset.le_inf'_iff]
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact min_le_left _ _
        · refine le_trans (min_le_right _ _) ?_
          rw [Finset.inf'_le_iff]
          exact ⟨i, hi', le_rfl⟩
      · refine le_min ?_ ?_
        · rw [Finset.inf'_le_iff]
          exact ⟨a, Finset.mem_insert_self a s, le_rfl⟩
        · rw [Finset.le_inf'_iff]
          intro i hi
          rw [Finset.inf'_le_iff]
          exact ⟨i, Finset.mem_insert_of_mem hi, le_rfl⟩

private def rawSymDist {d k : ℕ} {ℓ : ℝ} (x y : Fin k → Cube d ℓ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin k) =>
    ∑ i : Fin k, dist (x (σ i)).1 (y i).1

private lemma rawSymDist_nonneg {d k : ℕ} {ℓ : ℝ} (x y : Fin k → Cube d ℓ) :
    0 ≤ rawSymDist x y := by
  unfold rawSymDist
  rw [Finset.le_inf'_iff]
  intro _ _
  exact Finset.sum_nonneg fun _ _ => dist_nonneg

private lemma rawSymDist_eq_zero_iff {d k : ℕ} {ℓ : ℝ} (x y : Fin k → Cube d ℓ) :
    rawSymDist x y = 0 ↔ ∃ σ : Equiv.Perm (Fin k), x ∘ σ = y := by
  constructor
  · intro h0
    have hle : rawSymDist x y ≤ 0 := h0.le
    rw [rawSymDist, Finset.inf'_le_iff] at hle
    rcases hle with ⟨σ, _, hσ⟩
    have hsum : ∑ i : Fin k, dist (x (σ i)).1 (y i).1 = 0 :=
      le_antisymm hσ (Finset.sum_nonneg fun _ _ => dist_nonneg)
    refine ⟨σ, funext fun i => Subtype.ext ?_⟩
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => dist_nonneg)).mp
      hsum i (Finset.mem_univ i)
    exact dist_eq_zero.mp hi
  · rintro ⟨σ, hσ⟩
    refine le_antisymm ?_ (rawSymDist_nonneg x y)
    rw [rawSymDist, Finset.inf'_le_iff]
    refine ⟨σ, Finset.mem_univ σ, ?_⟩
    have hzero : ∑ i : Fin k, dist (x (σ i)).1 (y i).1 = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [show x (σ i) = y i from congrFun hσ i, dist_self]
    exact hzero.le

private lemma rawSymDist_comp_left {d k : ℕ} {ℓ : ℝ} (x y : Fin k → Cube d ℓ)
    (τ : Equiv.Perm (Fin k)) :
    rawSymDist (x ∘ τ) y = rawSymDist x y := by
  refine le_antisymm ?_ ?_
  · conv_rhs => unfold rawSymDist
    rw [Finset.le_inf'_iff]
    intro σ _
    rw [rawSymDist, Finset.inf'_le_iff]
    refine ⟨τ.symm * σ, Finset.mem_univ _, ?_⟩
    simp [Equiv.Perm.mul_apply, Function.comp_apply]
  · conv_rhs => unfold rawSymDist
    rw [Finset.le_inf'_iff]
    intro σ _
    rw [rawSymDist, Finset.inf'_le_iff]
    refine ⟨τ * σ, Finset.mem_univ _, ?_⟩
    simp [Equiv.Perm.mul_apply, Function.comp_apply]

private lemma rawSymDist_comp_right {d k : ℕ} {ℓ : ℝ} (x y : Fin k → Cube d ℓ)
    (τ : Equiv.Perm (Fin k)) :
    rawSymDist x (y ∘ τ) = rawSymDist x y := by
  have hle : ∀ (u v : Fin k → Cube d ℓ) (ρ : Equiv.Perm (Fin k)),
      rawSymDist u (v ∘ ρ) ≤ rawSymDist u v := by
    intro u v ρ
    conv_rhs => unfold rawSymDist
    rw [Finset.le_inf'_iff]
    intro σ _
    rw [rawSymDist, Finset.inf'_le_iff]
    refine ⟨σ * ρ, Finset.mem_univ _, ?_⟩
    have hsum : ∑ i : Fin k, dist (u ((σ * ρ) i)).1 ((v ∘ ρ) i).1 =
        ∑ i : Fin k, dist (u (σ i)).1 (v i).1 := by
      simpa [Equiv.Perm.mul_apply, Function.comp_apply] using
        Equiv.sum_comp ρ (fun i => dist (u (σ i)).1 (v i).1)
    exact hsum.le
  refine le_antisymm (hle x y τ) ?_
  have h := hle x (y ∘ τ) τ.symm
  have hy : (y ∘ τ) ∘ τ.symm = y := by funext i; simp
  rwa [hy] at h

private def symDist {d k : ℕ} {ℓ : ℝ}
    (q₁ q₂ : Quotient (symSetoid (Cube d ℓ) k)) : ℝ :=
  Quotient.liftOn₂ q₁ q₂ rawSymDist (by
    intro x₁ y₁ x₂ y₂ ⟨σ, hσ⟩ ⟨τ, hτ⟩
    rw [← hσ, ← hτ, rawSymDist_comp_left, rawSymDist_comp_right])

private lemma symDist_nonneg {d k : ℕ} {ℓ : ℝ}
    (q₁ q₂ : Quotient (symSetoid (Cube d ℓ) k)) :
    0 ≤ symDist q₁ q₂ := by
  rcases Quotient.exists_rep q₁ with ⟨x, rfl⟩
  rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
  exact rawSymDist_nonneg x y

private lemma symDist_eq_zero_iff {d k : ℕ} {ℓ : ℝ}
    (q₁ q₂ : Quotient (symSetoid (Cube d ℓ) k)) :
    symDist q₁ q₂ = 0 ↔ q₁ = q₂ := by
  rcases Quotient.exists_rep q₁ with ⟨x, rfl⟩
  rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
  change rawSymDist x y = 0 ↔ _
  rw [rawSymDist_eq_zero_iff]
  exact ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

private lemma symDist_continuous_left {d k : ℕ} {ℓ : ℝ}
    (q₂ : Quotient (symSetoid (Cube d ℓ) k)) :
    Continuous fun q₁ : Quotient (symSetoid (Cube d ℓ) k) => symDist q₁ q₂ := by
  rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
  refine continuous_coinduced_dom.mpr ?_
  change Continuous fun x : Fin k → Cube d ℓ => rawSymDist x y
  unfold rawSymDist
  refine continuous_finset_inf' Finset.univ Finset.univ_nonempty _ fun σ _ => ?_
  exact continuous_finset_sum Finset.univ fun i _ =>
    (continuous_subtype_val.comp (continuous_apply (σ i))).dist continuous_const

private lemma t2Space_symCube (d k : ℕ) (ℓ : ℝ) :
    T2Space (Quotient (symSetoid (Cube d ℓ) k)) := by
  refine ⟨fun q₁ q₂ hne => ?_⟩
  have hpos : 0 < symDist q₁ q₂ := by
    refine lt_of_le_of_ne (symDist_nonneg q₁ q₂) ?_
    intro h0
    exact hne ((symDist_eq_zero_iff q₁ q₂).mp h0.symm)
  set r : ℝ := symDist q₁ q₂ / 2
  have hcont : Continuous fun q => symDist q q₂ := symDist_continuous_left q₂
  refine ⟨(fun q => symDist q q₂) ⁻¹' Set.Ioi r, (fun q => symDist q q₂) ⁻¹' Set.Iio r,
    isOpen_Ioi.preimage hcont, isOpen_Iio.preimage hcont, ?_, ?_, ?_⟩
  · show r < symDist q₁ q₂
    dsimp only [r]; linarith
  · show symDist q₂ q₂ < r
    rw [(symDist_eq_zero_iff q₂ q₂).mpr rfl]
    dsimp only [r]; linarith
  · rw [Set.disjoint_left]
    intro q h1 h2
    have h1' : r < symDist q q₂ := h1
    have h2' : symDist q q₂ < r := h2
    linarith

private def prodSym {d k : ℕ} {ℓ : ℝ} (f : Cube d ℓ → ℝ)
    (q : Quotient (symSetoid (Cube d ℓ) k)) : ℝ :=
  Quotient.liftOn q (fun x : Fin k → Cube d ℓ => ∏ i : Fin k, f (x i)) (by
    intro x y ⟨σ, hσ⟩
    refine (Equiv.prod_comp σ (fun i => f (x i))).symm.trans ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hσ]; rfl)

private lemma prodSym_continuous {d k : ℕ} {ℓ : ℝ} {f : Cube d ℓ → ℝ} (hf : Continuous f) :
    Continuous (prodSym (k := k) f) := by
  unfold prodSym
  refine continuous_coinduced_dom.mpr ?_
  change Continuous (fun x : Fin k → Cube d ℓ => ∏ i : Fin k, f (x i))
  exact continuous_finset_prod Finset.univ fun i _ => hf.comp (continuous_apply i)

private lemma prodSym_mul {d k : ℕ} {ℓ : ℝ} (f g : Cube d ℓ → ℝ)
    (q : Quotient (symSetoid (Cube d ℓ) k)) :
    prodSym (fun y => f y * g y) q = prodSym f q * prodSym g q := by
  rcases Quotient.exists_rep q with ⟨x, rfl⟩
  exact Finset.prod_mul_distrib

private lemma prodSym_one {d k : ℕ} {ℓ : ℝ}
    (q : Quotient (symSetoid (Cube d ℓ) k)) :
    prodSym (fun _ => (1 : ℝ)) q = 1 := by
  rcases Quotient.exists_rep q with ⟨x, rfl⟩
  exact Finset.prod_const_one

private lemma prodSym_separatesPoints {d k : ℕ} {ℓ : ℝ}
    {q₁ q₂ : Quotient (symSetoid (Cube d ℓ) k)} (hne : q₁ ≠ q₂) :
    ∃ f : Cube d ℓ → ℝ, Continuous f ∧ (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧
      prodSym f q₁ ≠ prodSym f q₂ := by
  classical
  rcases Quotient.exists_rep q₁ with ⟨x, rfl⟩
  rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
  have hex : ∃ p : Cube d ℓ,
      (Finset.univ.filter fun i : Fin k => x i = p).card ≠
        (Finset.univ.filter fun i : Fin k => y i = p).card := by
    by_contra hall
    push_neg at hall
    let e : ∀ p : Cube d ℓ, {i : Fin k // x i = p} ≃ {j : Fin k // y j = p} := fun p =>
      Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype, Fintype.card_subtype]
        exact hall p)
    have he_val : ∀ (p₁ p₂ : Cube d ℓ) (hp : p₁ = p₂) (a : {i : Fin k // x i = p₁}),
        (e p₁ a).1 = (e p₂ ⟨a.1, hp ▸ a.2⟩).1 := by
      intro p₁ p₂ hp a
      subst hp
      rfl
    have he_symm_val : ∀ (p₁ p₂ : Cube d ℓ) (hp : p₁ = p₂) (b : {j : Fin k // y j = p₁}),
        ((e p₁).symm b).1 = ((e p₂).symm ⟨b.1, hp ▸ b.2⟩).1 := by
      intro p₁ p₂ hp b
      subst hp
      rfl
    let σ : Equiv.Perm (Fin k) :=
      { toFun := fun j => ((e (y j)).symm ⟨j, rfl⟩).1
        invFun := fun i => (e (x i) ⟨i, rfl⟩).1
        left_inv := fun j => by
          dsimp only
          set a := (e (y j)).symm ⟨j, rfl⟩
          have h := he_val (x a.1) (y j) a.2 ⟨a.1, rfl⟩
          rw [h]
          change (e (y j) a).1 = j
          simp [a]
        right_inv := fun i => by
          dsimp only
          set b := e (x i) ⟨i, rfl⟩
          have h := he_symm_val (y b.1) (x i) b.2 ⟨b.1, rfl⟩
          rw [h]
          change ((e (x i)).symm b).1 = i
          simp [b] }
    exact hne (Quotient.sound ⟨σ, funext fun j => ((e (y j)).symm ⟨j, rfl⟩).2⟩)
  rcases hex with ⟨p, hp⟩
  let S : Finset (Cube d ℓ) := (Finset.univ.image x ∪ Finset.univ.image y).erase p
  let r : ℝ := if hS : S.Nonempty then S.inf' hS (fun q => dist q.1 p.1) else 1
  have hr_pos : 0 < r := by
    dsimp only [r]
    split_ifs with hS
    · rw [Finset.lt_inf'_iff]
      intro q hq
      have hne' : q ≠ p := (Finset.mem_erase.mp hq).1
      exact dist_pos.mpr (fun h => hne' (Subtype.ext h))
    · exact zero_lt_one
  have hr_le : ∀ q ∈ S, r ≤ dist q.1 p.1 := by
    intro q hq
    have hS : S.Nonempty := ⟨q, hq⟩
    dsimp only [r]
    rw [dif_pos hS, Finset.inf'_le_iff]
    exact ⟨q, hq, le_rfl⟩
  let f : Cube d ℓ → ℝ := fun q => max (1 / 2 : ℝ) (1 - dist q.1 p.1 / (2 * r))
  have hf_cont : Continuous f :=
    continuous_const.max
      (continuous_const.sub ((continuous_subtype_val.dist continuous_const).div_const (2 * r)))
  have hf_bounds : ∀ q : Cube d ℓ, 0 ≤ f q ∧ f q ≤ 1 := by
    intro q
    dsimp only [f]
    constructor
    · exact le_trans (by norm_num) (le_max_left _ _)
    · refine max_le (by norm_num) ?_
      have hdiv : 0 ≤ dist q.1 p.1 / (2 * r) := div_nonneg dist_nonneg (by positivity)
      linarith
  have hfp : f p = 1 := by
    dsimp only [f]
    rw [dist_self, zero_div, sub_zero]
    norm_num
  have hfS : ∀ q ∈ S, f q = 1 / 2 := by
    intro q hq
    dsimp only [f]
    refine max_eq_left ?_
    have hle : r ≤ dist q.1 p.1 := hr_le q hq
    have hdiv : (1 / 2 : ℝ) ≤ dist q.1 p.1 / (2 * r) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    linarith
  have hprod : ∀ z : Fin k → Cube d ℓ, (∀ i : Fin k, z i ≠ p → z i ∈ S) →
      ∏ i : Fin k, f (z i) =
        (1 / 2 : ℝ) ^ (k - (Finset.univ.filter fun i : Fin k => z i = p).card) := by
    intro z hz
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k => z i = p)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin k => z i = p), f (z i) = 1 :=
      Finset.prod_eq_one fun i hi => by rw [(Finset.mem_filter.mp hi).2]; exact hfp
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin k => ¬ z i = p), f (z i) =
        (1 / 2 : ℝ) ^ (Finset.univ.filter (fun i : Fin k => ¬ z i = p)).card := by
      rw [Finset.prod_congr rfl fun i hi => hfS (z i) (hz i (Finset.mem_filter.mp hi).2),
        Finset.prod_const]
    have hcard : (Finset.univ.filter (fun i : Fin k => ¬ z i = p)).card =
        k - (Finset.univ.filter (fun i : Fin k => z i = p)).card := by
      have hadd : (Finset.univ.filter (fun i : Fin k => z i = p)).card +
          (Finset.univ.filter (fun i : Fin k => ¬ z i = p)).card = k := by
        rw [← Finset.card_union_of_disjoint]
        · have hunion : Finset.univ.filter (fun i : Fin k => z i = p) ∪
              Finset.univ.filter (fun i : Fin k => ¬ z i = p) = Finset.univ := by
            ext i
            simp [em]
          rw [hunion, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.disjoint_left]
          intro i h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      omega
    rw [h1, one_mul, h2, hcard]
  have hxS : ∀ i : Fin k, x i ≠ p → x i ∈ S := fun i hi =>
    Finset.mem_erase.mpr ⟨hi, Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ i))⟩
  have hyS : ∀ i : Fin k, y i ≠ p → y i ∈ S := fun i hi =>
    Finset.mem_erase.mpr ⟨hi, Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ i))⟩
  refine ⟨f, hf_cont, hf_bounds, ?_⟩
  change (∏ i : Fin k, f (x i)) ≠ (∏ i : Fin k, f (y i))
  rw [hprod x hxS, hprod y hyS]
  intro heq
  have h2 : (2 : ℝ) ^ (k - (Finset.univ.filter fun i : Fin k => x i = p).card) =
      (2 : ℝ) ^ (k - (Finset.univ.filter fun i : Fin k => y i = p).card) := by
    have h1 : ((2 : ℝ) ^ (k - (Finset.univ.filter fun i : Fin k => x i = p).card))⁻¹ =
        ((2 : ℝ) ^ (k - (Finset.univ.filter fun i : Fin k => y i = p).card))⁻¹ := by
      simpa [one_div, inv_pow] using heq
    exact inv_injective h1
  have hnat : (2 : ℕ) ^ (k - (Finset.univ.filter fun i : Fin k => x i = p).card) =
      (2 : ℕ) ^ (k - (Finset.univ.filter fun i : Fin k => y i = p).card) := by
    exact_mod_cast h2
  have hpow_mono : ∀ {a b : ℕ}, a < b → (2 : ℕ) ^ a < (2 : ℕ) ^ b := by
    intro a b h
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases hab : a = b
      · subst hab
        rw [pow_succ]
        have : 0 < 2 ^ a := Nat.pos_of_ne_zero (by positivity)
        omega
      · have := ih (by omega)
        rw [pow_succ]
        omega
  have hsub : k - (Finset.univ.filter fun i : Fin k => x i = p).card =
      k - (Finset.univ.filter fun i : Fin k => y i = p).card := by
    by_contra hne_sub
    rcases lt_or_gt_of_ne hne_sub with hlt | hgt
    · exact (hpow_mono hlt).ne hnat
    · exact (hpow_mono hgt).ne hnat.symm
  have hcx : (Finset.univ.filter fun i : Fin k => x i = p).card ≤ k :=
    le_trans (Finset.card_filter_le _ _) (by simp)
  have hcy : (Finset.univ.filter fun i : Fin k => y i = p).card ≤ k :=
    le_trans (Finset.card_filter_le _ _) (by simp)
  exact hp (by omega)

private lemma rawSymDist_symm {d k : ℕ} {ℓ : ℝ} (x y : Fin k → Cube d ℓ) :
    rawSymDist x y = rawSymDist y x := by
  have hle : ∀ u v : Fin k → Cube d ℓ, rawSymDist u v ≤ rawSymDist v u := by
    intro u v
    conv_rhs => unfold rawSymDist
    rw [Finset.le_inf'_iff]
    intro σ _
    rw [rawSymDist, Finset.inf'_le_iff]
    refine ⟨σ.symm, Finset.mem_univ _, ?_⟩
    have hsum : ∑ i : Fin k, dist (u (σ.symm i)).1 (v i).1 =
        ∑ j : Fin k, dist (v (σ j)).1 (u j).1 := by
      refine (Equiv.sum_comp σ (fun i => dist (u (σ.symm i)).1 (v i).1)).symm.trans ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Equiv.symm_apply_apply, dist_comm]
    exact hsum.le
  exact le_antisymm (hle x y) (hle y x)

private lemma rawSymDist_triangle {d k : ℕ} {ℓ : ℝ} (x y z : Fin k → Cube d ℓ) :
    rawSymDist x z ≤ rawSymDist x y + rawSymDist y z := by
  rw [← sub_le_iff_le_add']
  conv_rhs => unfold rawSymDist
  rw [Finset.le_inf'_iff]
  intro τ _
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
  conv_rhs => unfold rawSymDist
  rw [Finset.le_inf'_iff]
  intro σ _
  rw [sub_le_iff_le_add, rawSymDist, Finset.inf'_le_iff]
  refine ⟨σ * τ, Finset.mem_univ _, ?_⟩
  calc ∑ i : Fin k, dist (x ((σ * τ) i)).1 (z i).1
      ≤ ∑ i : Fin k, (dist (x (σ (τ i))).1 (y (τ i)).1 + dist (y (τ i)).1 (z i).1) :=
        Finset.sum_le_sum fun i _ => by rw [Equiv.Perm.mul_apply]; exact dist_triangle _ _ _
    _ = (∑ i : Fin k, dist (x (σ (τ i))).1 (y (τ i)).1) +
        (∑ i : Fin k, dist (y (τ i)).1 (z i).1) := Finset.sum_add_distrib
    _ = (∑ j : Fin k, dist (x (σ j)).1 (y j).1) +
        (∑ i : Fin k, dist (y (τ i)).1 (z i).1) := by
        congr 1
        exact Equiv.sum_comp τ (fun j => dist (x (σ j)).1 (y j).1)

private lemma symDist_symm {d k : ℕ} {ℓ : ℝ}
    (q₁ q₂ : Quotient (symSetoid (Cube d ℓ) k)) :
    symDist q₁ q₂ = symDist q₂ q₁ := by
  rcases Quotient.exists_rep q₁ with ⟨x, rfl⟩
  rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
  exact rawSymDist_symm x y

private lemma symDist_triangle {d k : ℕ} {ℓ : ℝ}
    (q₁ q₂ q₃ : Quotient (symSetoid (Cube d ℓ) k)) :
    symDist q₁ q₃ ≤ symDist q₁ q₂ + symDist q₂ q₃ := by
  rcases Quotient.exists_rep q₁ with ⟨x, rfl⟩
  rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
  rcases Quotient.exists_rep q₃ with ⟨z, rfl⟩
  exact rawSymDist_triangle x y z

private lemma pointConfig_measure_eq_of_forall_integral_eq {d : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {μ₁ μ₂ : Measure (PointConfig d ℓ)} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ F : PointConfig d ℓ →ᵇ ℝ, ∫ ξ, F ξ ∂μ₁ = ∫ ξ, F ξ ∂μ₂) :
    μ₁ = μ₂ := by
  classical
  have hclosed : ∀ F : Set (PointConfig d ℓ), IsClosed F → μ₁ F = μ₂ F := by
    intro F hF
    let Fk : ∀ k : ℕ, Set (Quotient (symSetoid (Cube d ℓ) k)) :=
      fun k => (fun q : Quotient (symSetoid (Cube d ℓ) k) => (⟨k, q⟩ : PointConfig d ℓ)) ⁻¹' F
    have hFk : ∀ k : ℕ, IsClosed (Fk k) := fun k => hF.preimage continuous_sigmaMk
    let distToFk : ∀ k : ℕ, Quotient (symSetoid (Cube d ℓ) k) → ℝ :=
      fun k q => sInf ((fun q' => symDist q q') '' Fk k)
    have hbdd : ∀ (k : ℕ) (q : Quotient (symSetoid (Cube d ℓ) k)),
        BddBelow ((fun q' => symDist q q') '' Fk k) := fun k q =>
      ⟨0, by rintro _ ⟨q', _, rfl⟩; exact symDist_nonneg q q'⟩
    have hnonneg : ∀ (k : ℕ), (Fk k).Nonempty →
        ∀ q, 0 ≤ distToFk k q := fun k hne q =>
      le_csInf (hne.image _) (by rintro _ ⟨q', _, rfl⟩; exact symDist_nonneg q q')
    have hLip : ∀ (k : ℕ), (Fk k).Nonempty →
        ∀ q₁ q₂, |distToFk k q₁ - distToFk k q₂| ≤ symDist q₁ q₂ := by
      intro k hne q₁ q₂
      have hsub : ∀ a b, distToFk k a - distToFk k b ≤ symDist a b := by
        intro a b
        rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
        refine le_csInf (hne.image _) ?_
        rintro _ ⟨q', hq', rfl⟩
        have h1 : distToFk k a ≤ symDist a q' := csInf_le (hbdd k a) ⟨q', hq', rfl⟩
        have h2 : symDist a q' ≤ symDist a b + symDist b q' := symDist_triangle a b q'
        linarith
      refine abs_le.mpr ⟨?_, hsub q₁ q₂⟩
      have h2 := hsub q₂ q₁
      rw [symDist_symm] at h2
      linarith
    have hcont_dist : ∀ (k : ℕ), (Fk k).Nonempty → Continuous (distToFk k) := by
      intro k hne
      rw [continuous_iff_continuousAt]
      intro q₀
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hopen : IsOpen {q | symDist q q₀ < ε} := isOpen_Iio.preimage (symDist_continuous_left q₀)
      have hmem : q₀ ∈ {q | symDist q q₀ < ε} := by
        change symDist q₀ q₀ < ε
        rwa [(symDist_eq_zero_iff q₀ q₀).mpr rfl]
      refine Filter.mem_of_superset (hopen.mem_nhds hmem) fun q hq => ?_
      change dist (distToFk k q) (distToFk k q₀) < ε
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hLip k hne q q₀) (show symDist q q₀ < ε from hq)
    have hzero_iff : ∀ (k : ℕ), (Fk k).Nonempty →
        ∀ q, distToFk k q = 0 ↔ q ∈ Fk k := by
      intro k hne q
      constructor
      · intro h0
        haveI : CompactSpace (Quotient (symSetoid (Cube d ℓ) k)) := compactSpace_symCube d k hℓ
        have hcont_q : Continuous fun q' => symDist q q' :=
          (symDist_continuous_left q).congr fun r => symDist_symm r q
        obtain ⟨q', hq', hmin⟩ := (hFk k).isCompact.exists_isMinOn hne hcont_q.continuousOn
        have hle : symDist q q' ≤ distToFk k q :=
          le_csInf (hne.image _) (by rintro _ ⟨r, hr, rfl⟩; exact hmin hr)
        have h0' : symDist q q' = 0 := le_antisymm (by linarith) (symDist_nonneg q q')
        rwa [(symDist_eq_zero_iff q q').mp h0']
      · intro hq
        refine le_antisymm ?_ (hnonneg k hne q)
        exact le_trans (csInf_le (hbdd k q) ⟨q, hq, rfl⟩) ((symDist_eq_zero_iff q q).mpr rfl).le
    let φFun : ℕ → PointConfig d ℓ → ℝ := fun n ξ =>
      if (Fk ξ.1).Nonempty then max 0 (1 - ((n + 1 : ℕ) : ℝ) * distToFk ξ.1 ξ.2) else 0
    have hφ_cont : ∀ n, Continuous (φFun n) := by
      intro n
      rw [continuous_sigma_iff]
      intro k
      by_cases hne : (Fk k).Nonempty
      · have heq : (fun q => φFun n ⟨k, q⟩) =
            fun q => max 0 (1 - ((n + 1 : ℕ) : ℝ) * distToFk k q) := by
          funext q; simp [φFun, hne]
        rw [heq]
        exact continuous_const.max
          (continuous_const.sub (continuous_const.mul (hcont_dist k hne)))
      · have heq : (fun q => φFun n ⟨k, q⟩) = fun _ => (0 : ℝ) := by
          funext q; simp [φFun, hne]
        rw [heq]
        exact continuous_const
    have hφ_bd : ∀ n ξ, 0 ≤ φFun n ξ ∧ φFun n ξ ≤ 1 := by
      intro n ξ
      dsimp only [φFun]
      split_ifs with hne
      · constructor
        · exact le_max_left _ _
        · refine max_le zero_le_one ?_
          have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) * distToFk ξ.1 ξ.2 :=
            mul_nonneg (Nat.cast_nonneg _) (hnonneg ξ.1 hne ξ.2)
          linarith
      · exact ⟨le_rfl, zero_le_one⟩
    let φ : ℕ → PointConfig d ℓ →ᵇ ℝ := fun n =>
      ⟨⟨φFun n, hφ_cont n⟩, 1, fun ξ₁ ξ₂ => by
        rw [Real.dist_eq, abs_le]
        have h1 := hφ_bd n ξ₁
        have h2 := hφ_bd n ξ₂
        constructor <;> linarith⟩
    have hlim : ∀ ξ : PointConfig d ℓ,
        Tendsto (fun n => φ n ξ) atTop (𝓝 (F.indicator (fun _ => (1 : ℝ)) ξ)) := by
      intro ξ
      by_cases hξ : ξ ∈ F
      · have hne : (Fk ξ.1).Nonempty := ⟨ξ.2, hξ⟩
        have h0 : distToFk ξ.1 ξ.2 = 0 := (hzero_iff ξ.1 hne ξ.2).mpr hξ
        have hconst : ∀ n, φ n ξ = 1 := fun n => by
          change φFun n ξ = 1
          simp [φFun, hne, h0]
        simp_rw [hconst, Set.indicator_of_mem hξ]
        exact tendsto_const_nhds
      · rw [Set.indicator_of_notMem hξ]
        by_cases hne : (Fk ξ.1).Nonempty
        · have hdpos : 0 < distToFk ξ.1 ξ.2 :=
            lt_of_le_of_ne (hnonneg ξ.1 hne ξ.2)
              (fun heq => hξ ((hzero_iff ξ.1 hne ξ.2).mp heq.symm))
          refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (1 / distToFk ξ.1 ξ.2)) ?_
          intro n hn
          change φFun n ξ = 0
          simp only [φFun, hne, ↓reduceIte]
          refine max_eq_left ?_
          have hge : 1 / distToFk ξ.1 ξ.2 ≤ ((n + 1 : ℕ) : ℝ) := by
            have h1 : 1 / distToFk ξ.1 ξ.2 ≤ (Nat.ceil (1 / distToFk ξ.1 ξ.2) : ℝ) := Nat.le_ceil _
            have h2 : (Nat.ceil (1 / distToFk ξ.1 ξ.2) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            push_cast
            linarith
          have hmul : 1 ≤ ((n + 1 : ℕ) : ℝ) * distToFk ξ.1 ξ.2 :=
            (div_le_iff₀ hdpos).mp hge
          linarith
        · have hconst : ∀ n, φ n ξ = 0 := fun n => by
            change φFun n ξ = 0
            simp [φFun, hne]
          simp_rw [hconst]
          exact tendsto_const_nhds
    have hT₁ : Tendsto (fun n => ∫ ξ, φ n ξ ∂μ₁) atTop (𝓝 (μ₁ F).toReal) := by
      have hind : ∫ ξ, F.indicator (fun _ => (1 : ℝ)) ξ ∂μ₁ = (μ₁ F).toReal := by
        rw [integral_indicator hF.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
        rfl
      rw [← hind]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (φ n).continuous.aestronglyMeasurable) (integrable_const (1 : ℝ))
        (fun n => Filter.Eventually.of_forall fun ξ => by
          change ‖φFun n ξ‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ_bd n ξ).1]
          exact (hφ_bd n ξ).2)
        (Filter.Eventually.of_forall hlim)
    have hT₂ : Tendsto (fun n => ∫ ξ, φ n ξ ∂μ₂) atTop (𝓝 (μ₂ F).toReal) := by
      have hind : ∫ ξ, F.indicator (fun _ => (1 : ℝ)) ξ ∂μ₂ = (μ₂ F).toReal := by
        rw [integral_indicator hF.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
        rfl
      rw [← hind]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (φ n).continuous.aestronglyMeasurable) (integrable_const (1 : ℝ))
        (fun n => Filter.Eventually.of_forall fun ξ => by
          change ‖φFun n ξ‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ_bd n ξ).1]
          exact (hφ_bd n ξ).2)
        (Filter.Eventually.of_forall hlim)
    simp_rw [h] at hT₁
    have htoReal : (μ₁ F).toReal = (μ₂ F).toReal := tendsto_nhds_unique hT₁ hT₂
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ F) (measure_ne_top μ₂ F)).mp htoReal
  refine Measure.ext fun s hs => ?_
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ => μ₁ t = μ₂ t)
    (s := {F : Set (PointConfig d ℓ) | IsClosed F})
    (by rw [BorelSpace.measurable_eq (α := PointConfig d ℓ), borel_eq_generateFrom_isClosed])
    isPiSystem_isClosed ?_ ?_ ?_ ?_ s hs
  · simp
  · exact fun F hF => hclosed F hF
  · intro t ht hteq
    rw [measure_compl ht (measure_ne_top μ₁ t), measure_compl ht (measure_ne_top μ₂ t),
      hclosed Set.univ isClosed_univ, hteq]
  · intro f hdisj hf hfeq
    rw [measure_iUnion hdisj hf, measure_iUnion hdisj hf]
    exact tsum_congr hfeq

private def sliceSet (d : ℕ) (ℓ : ℝ) (k : ℕ) : Set (PointConfig d ℓ) :=
  {ξ | ξ.1 = k}

private lemma isClopen_sliceSet (d : ℕ) (ℓ : ℝ) (k : ℕ) : IsClopen (sliceSet d ℓ k) := by
  have hcont : Continuous (Sigma.fst : PointConfig d ℓ → ℕ) :=
    continuous_sigma_iff.mpr fun _ => continuous_const
  exact (isClopen_discrete {k}).preimage hcont

private lemma integral_eq_tsum_sliceSet {d : ℕ} {ℓ : ℝ}
    (μ : Measure (PointConfig d ℓ)) [IsFiniteMeasure μ]
    (F : PointConfig d ℓ → ℝ) (hF_meas : AEStronglyMeasurable F μ)
    {M : ℝ} (hM : 0 ≤ M) (hF_bound : ∀ ξ, |F ξ| ≤ M) :
    Summable (fun k : ℕ => |∫ ξ in sliceSet d ℓ k, F ξ ∂μ|) ∧
    (∑' k : ℕ, |∫ ξ in sliceSet d ℓ k, F ξ ∂μ|) ≤ M * (μ Set.univ).toReal ∧
    ∫ ξ, F ξ ∂μ = ∑' k : ℕ, ∫ ξ in sliceSet d ℓ k, F ξ ∂μ := by
  have hF_int : Integrable F μ :=
    (integrable_const M).mono' hF_meas (Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs]; exact hF_bound ξ)
  have hrange : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (μ (sliceSet d ℓ k)).toReal ≤ (μ Set.univ).toReal := by
    intro N
    rw [← ENNReal.toReal_sum (fun k _ => measure_ne_top μ _)]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) (sliceSet d ℓ) := by
      intro i _ j _ hij
      exact Set.disjoint_left.mpr fun ξ h1 h2 => hij (h1.symm.trans h2)
    rw [← measure_biUnion_finset hdisj (fun k _ => (isClopen_sliceSet d ℓ k).1.measurableSet)]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.subset_univ _))
  have hmeas_sum : Summable (fun k : ℕ => (μ (sliceSet d ℓ k)).toReal) :=
    summable_of_sum_range_le (fun _ => ENNReal.toReal_nonneg) hrange
  have hmeas_le : ∑' k : ℕ, (μ (sliceSet d ℓ k)).toReal ≤ (μ Set.univ).toReal :=
    le_of_tendsto hmeas_sum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hrange)
  have hterm_le : ∀ k : ℕ, |∫ ξ in sliceSet d ℓ k, F ξ ∂μ| ≤ M * (μ (sliceSet d ℓ k)).toReal := by
    intro k
    rw [← Real.norm_eq_abs]
    calc ‖∫ ξ in sliceSet d ℓ k, F ξ ∂μ‖
        ≤ ∫ ξ in sliceSet d ℓ k, ‖F ξ‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in sliceSet d ℓ k, M ∂μ :=
          integral_mono hF_int.integrableOn.norm (integrable_const M) fun ξ => by
            rw [Real.norm_eq_abs]; exact hF_bound ξ
      _ = M * (μ (sliceSet d ℓ k)).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
          rfl
  have hsum_abs : Summable (fun k : ℕ => |∫ ξ in sliceSet d ℓ k, F ξ ∂μ|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le (hmeas_sum.mul_left M)
  have hle_total : (∑' k : ℕ, |∫ ξ in sliceSet d ℓ k, F ξ ∂μ|) ≤ M * (μ Set.univ).toReal := by
    calc ∑' k : ℕ, |∫ ξ in sliceSet d ℓ k, F ξ ∂μ|
        ≤ ∑' k : ℕ, M * (μ (sliceSet d ℓ k)).toReal :=
          Summable.tsum_le_tsum hterm_le hsum_abs (hmeas_sum.mul_left M)
      _ = M * ∑' k : ℕ, (μ (sliceSet d ℓ k)).toReal := tsum_mul_left
      _ ≤ M * (μ Set.univ).toReal := mul_le_mul_of_nonneg_left hmeas_le hM
  have hsum_raw : Summable (fun k : ℕ => ∫ ξ in sliceSet d ℓ k, F ξ ∂μ) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hsum_abs)
  let G : ℕ → PointConfig d ℓ → ℝ := fun N ξ =>
    ∑ k ∈ Finset.range N, (sliceSet d ℓ k).indicator F ξ
  have hG_int : ∀ N, ∫ ξ, G N ξ ∂μ = ∑ k ∈ Finset.range N, ∫ ξ in sliceSet d ℓ k, F ξ ∂μ := by
    intro N
    change ∫ ξ, ∑ k ∈ Finset.range N, (sliceSet d ℓ k).indicator F ξ ∂μ = _
    rw [integral_finset_sum _ fun k _ => hF_int.indicator (isClopen_sliceSet d ℓ k).1.measurableSet]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact integral_indicator (isClopen_sliceSet d ℓ k).1.measurableSet
  have hG_val : ∀ N ξ, G N ξ = if ξ.1 < N then F ξ else 0 := by
    intro N ξ
    by_cases hlt : ξ.1 < N
    · rw [if_pos hlt]
      dsimp only [G]
      rw [Finset.sum_eq_single ξ.1]
      · exact Set.indicator_of_mem (show ξ ∈ sliceSet d ℓ ξ.1 from rfl) F
      · intro k _ hne
        exact Set.indicator_of_notMem (show ξ ∉ sliceSet d ℓ k from fun h => hne h.symm) F
      · intro h
        exact absurd (Finset.mem_range.mpr hlt) h
    · rw [if_neg hlt]
      dsimp only [G]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne : ξ.1 ≠ k := by
        have hklt := Finset.mem_range.mp hk
        omega
      exact Set.indicator_of_notMem (show ξ ∉ sliceSet d ℓ k from hne) F
  have hT_dom : Tendsto (fun N => ∫ ξ, G N ξ ∂μ) atTop (𝓝 (∫ ξ, F ξ ∂μ)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => M) ?_
      (integrable_const M) ?_ ?_
    · intro N
      exact (integrable_finset_sum (Finset.range N) fun k _ =>
        hF_int.indicator (isClopen_sliceSet d ℓ k).1.measurableSet).aestronglyMeasurable
    · intro N
      refine Filter.Eventually.of_forall fun ξ => ?_
      rw [hG_val N ξ]
      split_ifs
      · rw [Real.norm_eq_abs]; exact hF_bound ξ
      · simp [hM]
    · refine Filter.Eventually.of_forall fun ξ => ?_
      refine tendsto_atTop_of_eventually_const (i₀ := ξ.1 + 1) fun N hN => ?_
      rw [hG_val N ξ, if_pos (by omega)]
  simp_rw [hG_int] at hT_dom
  exact ⟨hsum_abs, hle_total, tendsto_nhds_unique hT_dom hsum_raw.hasSum.tendsto_sum_nat⟩

private lemma exists_prodSym_lincomb_approx {d k : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (g : C(Quotient (symSetoid (Cube d ℓ) k), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (f : Fin m → Cube d ℓ → ℝ),
      (∀ i, Continuous (f i)) ∧ (∀ i y, 0 ≤ f i y ∧ f i y ≤ 1) ∧
      ∀ q, |g q - ∑ i : Fin m, c i * prodSym (f i) q| < ε := by
  haveI : CompactSpace (Quotient (symSetoid (Cube d ℓ) k)) := compactSpace_symCube d k hℓ
  let A : Subalgebra ℝ C(Quotient (symSetoid (Cube d ℓ) k), ℝ) :=
    { carrier := {h | ∃ (m : ℕ) (c : Fin m → ℝ) (f : Fin m → Cube d ℓ → ℝ),
        (∀ i, Continuous (f i)) ∧ (∀ i y, 0 ≤ f i y ∧ f i y ≤ 1) ∧
        ∀ q, h q = ∑ i : Fin m, c i * prodSym (f i) q}
      one_mem' := ⟨1, fun _ => 1, fun _ _ => 1, fun _ => continuous_const,
        fun _ _ => ⟨zero_le_one, le_rfl⟩, fun q => by simp [prodSym_one]⟩
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun q => by simp⟩
      algebraMap_mem' := fun r => ⟨1, fun _ => r, fun _ _ => 1, fun _ => continuous_const,
        fun _ _ => ⟨zero_le_one, le_rfl⟩, fun q => by simp [prodSym_one]⟩
      add_mem' := by
        rintro h₁ h₂ ⟨m₁, c₁, f₁, hf₁, hbd₁, hh₁⟩ ⟨m₂, c₂, f₂, hf₂, hbd₂, hh₂⟩
        refine ⟨m₁ + m₂, Fin.addCases c₁ c₂, Fin.addCases f₁ f₂, ?_, ?_, ?_⟩
        · intro i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simpa using hf₁ a
          · simpa using hf₂ b
        · intro i y
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simpa using hbd₁ a y
          · simpa using hbd₂ b y
        · intro q
          change h₁ q + h₂ q = _
          rw [Fin.sum_univ_add, hh₁ q, hh₂ q]
          simp
      mul_mem' := by
        rintro h₁ h₂ ⟨m₁, c₁, f₁, hf₁, hbd₁, hh₁⟩ ⟨m₂, c₂, f₂, hf₂, hbd₂, hh₂⟩
        let e : Fin m₁ × Fin m₂ ≃ Fin (m₁ * m₂) := finProdFinEquiv
        refine ⟨m₁ * m₂,
          fun p => c₁ (e.symm p).1 * c₂ (e.symm p).2,
          fun p y => f₁ (e.symm p).1 y * f₂ (e.symm p).2 y, ?_, ?_, ?_⟩
        · intro p
          exact (hf₁ (e.symm p).1).mul (hf₂ (e.symm p).2)
        · intro p y
          have h1 := hbd₁ (e.symm p).1 y
          have h2 := hbd₂ (e.symm p).2 y
          constructor <;> nlinarith
        · intro q
          change h₁ q * h₂ q = _
          rw [hh₁ q, hh₂ q, Finset.sum_mul_sum]
          symm
          refine (Equiv.sum_comp e (fun p =>
            (c₁ (e.symm p).1 * c₂ (e.symm p).2) *
              prodSym (fun y => f₁ (e.symm p).1 y * f₂ (e.symm p).2 y) q)).symm.trans ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp only [Equiv.symm_apply_apply, prodSym_mul]
          ring }
  have hsep : A.SeparatesPoints := by
    intro q₁ q₂ hne
    obtain ⟨f, hf, hbd, hneq⟩ := prodSym_separatesPoints hne
    refine ⟨prodSym f, ⟨⟨prodSym f, prodSym_continuous hf⟩, ?_, rfl⟩, hneq⟩
    exact ⟨1, fun _ => 1, fun _ => f, fun _ => hf, fun _ => hbd, fun q => by simp⟩
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hmem : g ∈ closure (A : Set C(Quotient (symSetoid (Cube d ℓ) k), ℝ)) := by
    change g ∈ A.topologicalClosure
    rw [htop]
    trivial
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨h, ⟨m, c, f, hf, hbd, hh⟩, hdist⟩ := hmem ε hε
  refine ⟨m, c, f, hf, hbd, fun q => ?_⟩
  calc |g q - ∑ i : Fin m, c i * prodSym (f i) q|
      = |g q - h q| := by rw [hh q]
    _ = ‖(g - h) q‖ := by rw [Real.norm_eq_abs]; rfl
    _ ≤ ‖g - h‖ := ContinuousMap.norm_coe_le_norm (g - h) q
    _ = dist g h := (dist_eq_norm g h).symm
    _ < ε := hdist

private def elemSym {k : ℕ} (u : Fin k → ℝ) (n : ℕ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = n), ∏ i ∈ S, u i

private lemma elemSym_zero {k : ℕ} (u : Fin k → ℝ) : elemSym u 0 = 1 := by
  unfold elemSym
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro S hS hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero] at hS
    exact absurd hS hne
  · intro h
    exact absurd (by simp) h

private lemma elemSym_fin_zero (u : Fin 0 → ℝ) {n : ℕ} (hn : 1 ≤ n) : elemSym u n = 0 := by
  unfold elemSym
  refine Finset.sum_eq_zero fun S hS => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  have h0 : S.card = 0 := by
    have hle := S.card_le_univ
    simp at hle
    simp [hle]
  omega

private lemma elemSym_succ {k : ℕ} (u : Fin (k + 1) → ℝ) (n : ℕ) :
    elemSym u (n + 1) = elemSym (u ∘ Fin.succ) (n + 1) + u 0 * elemSym (u ∘ Fin.succ) n := by
  unfold elemSym
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun S : Finset (Fin (k + 1)) => (0 : Fin (k + 1)) ∉ S)]
  congr 1
  · symm
    refine Finset.sum_bij (fun T _ => T.map ⟨Fin.succ, Fin.succ_injective k⟩) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_map, Finset.mem_map,
        Function.Embedding.coeFn_mk, not_exists, not_and] at hT ⊢
      exact ⟨hT, fun i _ => Fin.succ_ne_zero i⟩
    · intro T₁ _ T₂ _ heq
      ext i
      have := Finset.ext_iff.mp heq i.succ
      simpa using this
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      let T : Finset (Fin k) := Finset.univ.filter fun i : Fin k => i.succ ∈ S
      have hmap : T.map ⟨Fin.succ, Fin.succ_injective k⟩ = S := by
        ext x
        refine Fin.cases ?_ ?_ x
        · simp [hS.2]
        · intro i
          simp [T]
      refine ⟨T, ?_, hmap⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← Finset.card_map ⟨Fin.succ, Fin.succ_injective k⟩, hmap, hS.1]
    · intro T _
      rw [Finset.prod_map]
      rfl
  · symm
    rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun T _ => insert (0 : Fin (k + 1)) (T.map ⟨Fin.succ, Fin.succ_injective k⟩)) ?_ ?_ ?_ ?_
    · intro T hT
      have h0 : (0 : Fin (k + 1)) ∉ T.map ⟨Fin.succ, Fin.succ_injective k⟩ := by
        simp [Fin.succ_ne_zero]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hT ⊢
      exact ⟨by simp [h0, hT], Finset.mem_insert_self _ _⟩
    · intro T₁ _ T₂ _ heq
      ext i
      have := Finset.ext_iff.mp heq i.succ
      simpa [Fin.succ_ne_zero] using this
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hS
      let T : Finset (Fin k) := Finset.univ.filter fun i : Fin k => i.succ ∈ S
      have h0 : (0 : Fin (k + 1)) ∉ T.map ⟨Fin.succ, Fin.succ_injective k⟩ := by
        simp [Fin.succ_ne_zero]
      have hmap : insert (0 : Fin (k + 1)) (T.map ⟨Fin.succ, Fin.succ_injective k⟩) = S := by
        ext x
        refine Fin.cases ?_ ?_ x
        · simp [hS.2]
        · intro i
          simp [T, Fin.succ_ne_zero]
      refine ⟨T, ?_, hmap⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hc : (insert (0 : Fin (k + 1)) (T.map ⟨Fin.succ, Fin.succ_injective k⟩)).card = n + 1 := by
        rw [hmap, hS.1]
      simp only [h0, not_false_eq_true, Finset.card_insert_of_notMem, Finset.card_map] at hc
      omega
    · intro T _
      have h0 : (0 : Fin (k + 1)) ∉ T.map ⟨Fin.succ, Fin.succ_injective k⟩ := by
        simp [Fin.succ_ne_zero]
      rw [Finset.prod_insert h0, Finset.prod_map]
      rfl

private def bonfRem (N : ℕ) {k : ℕ} (u : Fin k → ℝ) : ℝ :=
  (-1 : ℝ) ^ N * (∏ i : Fin k, (1 - u i) - ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * elemSym u n)

private lemma bonfRem_bounds : ∀ {k : ℕ} (u : Fin k → ℝ),
    (∀ i, 0 ≤ u i ∧ u i ≤ 1) → ∀ N : ℕ, 0 ≤ bonfRem N u ∧ bonfRem N u ≤ elemSym u N
  | 0, u, _, 0 => by
      simp [bonfRem, elemSym_zero]
  | 0, u, _, N + 1 => by
      have hsum : ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ n * elemSym u n = 1 := by
        rw [Finset.sum_range_succ']
        have htail : ∑ m ∈ Finset.range N, (-1 : ℝ) ^ (m + 1) * elemSym u (m + 1) = 0 :=
          Finset.sum_eq_zero fun m _ => by rw [elemSym_fin_zero u (Nat.succ_pos m), mul_zero]
        rw [htail, zero_add, pow_zero, one_mul, elemSym_zero]
      simp [bonfRem, hsum, elemSym_fin_zero u (Nat.succ_pos N)]
  | k + 1, u, hu, 0 => by
      simp only [bonfRem, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, sub_zero,
        elemSym_zero]
      exact ⟨Finset.prod_nonneg fun i _ => by linarith [(hu i).2],
        finset_prod_le_one_of_nonneg _ (fun i _ => by linarith [(hu i).2])
          (fun i _ => by linarith [(hu i).1])⟩
  | k + 1, u, hu, N + 1 => by
      set u' : Fin k → ℝ := u ∘ Fin.succ
      have hu' : ∀ i : Fin k, 0 ≤ u' i ∧ u' i ≤ 1 := fun i => hu i.succ
      have hrec : bonfRem (N + 1) u = bonfRem (N + 1) u' + u 0 * bonfRem N u' := by
        have hprod : ∏ i : Fin (k + 1), (1 - u i) = (1 - u 0) * ∏ j : Fin k, (1 - u' j) :=
          Fin.prod_univ_succ (fun i => 1 - u i)
        have hsum : ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ n * elemSym u n =
            (∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ n * elemSym u' n) -
              u 0 * (∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * elemSym u' m) := by
          rw [Finset.sum_range_succ' (fun n => (-1 : ℝ) ^ n * elemSym u n),
            Finset.sum_range_succ' (fun n => (-1 : ℝ) ^ n * elemSym u' n)]
          simp only [pow_zero, one_mul, elemSym_zero, elemSym_succ]
          have hsplit : ∑ m ∈ Finset.range N,
                (-1 : ℝ) ^ (m + 1) * (elemSym u' (m + 1) + u 0 * elemSym u' m) =
              (∑ m ∈ Finset.range N, (-1 : ℝ) ^ (m + 1) * elemSym u' (m + 1)) -
                u 0 * ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * elemSym u' m := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [pow_succ']
            ring
          rw [hsplit]
          ring
        unfold bonfRem
        rw [hprod, hsum, pow_succ']
        ring
      have ih1 := bonfRem_bounds u' hu' (N + 1)
      have ih2 := bonfRem_bounds u' hu' N
      rw [hrec, elemSym_succ]
      constructor
      · nlinarith [(hu 0).1, ih1.1, ih2.1]
      · nlinarith [(hu 0).1, ih1.2, ih2.2]

private lemma factorialSum_one_eq_descFactorial {d n : ℕ} {ℓ : ℝ} (ξ : PointConfig d ℓ) :
    factorialSum (fun _ : Fin n → Cube d ℓ => (1 : ℂ)) ξ =
      ((Nat.descFactorial ξ.1 n : ℝ) : ℂ) := by
  rcases ξ with ⟨k, q⟩
  refine Quotient.inductionOn q fun x => ?_
  change (∑ _f : Fin n ↪ Fin k, (1 : ℂ)) = ((Nat.descFactorial k n : ℝ) : ℂ)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin]
  norm_cast

private lemma abs_prod_sub_factorialSum_le {d : ℕ} {ℓ : ℝ}
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (f : Cube d ℓ → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (N : ℕ) (ξ : PointConfig d ℓ) :
    |z ^ ξ.1 * prodSym f ξ.2 -
      ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
        (factorialSum (fun y : Fin n → Cube d ℓ =>
          ∏ a : Fin n, ((z * f (y a) - 1 : ℝ) : ℂ)) ξ).re| ≤
      (N.factorial : ℝ)⁻¹ * (Nat.descFactorial ξ.1 N : ℝ) := by
  rcases ξ with ⟨k, q⟩
  refine Quotient.inductionOn q fun x => ?_
  let u : Fin k → ℝ := fun i => 1 - z * f (x i)
  have hu : ∀ i : Fin k, 0 ≤ u i ∧ u i ≤ 1 := fun i => by
    have h1 := hf (x i)
    dsimp only [u]
    constructor <;> nlinarith
  have hprod : z ^ k * prodSym f ⟦x⟧ = ∏ i : Fin k, (1 - u i) := by
    change z ^ k * (∏ i : Fin k, f (x i)) = ∏ i : Fin k, (1 - (1 - z * f (x i)))
    have hconst : z ^ k = ∏ _i : Fin k, z := by simp
    rw [hconst, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  have hterm : ∀ n : ℕ,
      (n.factorial : ℝ)⁻¹ *
        (factorialSum (fun y : Fin n → Cube d ℓ =>
          ∏ a : Fin n, ((z * f (y a) - 1 : ℝ) : ℂ)) ⟨k, ⟦x⟧⟩).re =
      (-1 : ℝ) ^ n * elemSym u n := by
    intro n
    have hre : (factorialSum (fun y : Fin n → Cube d ℓ =>
        ∏ a : Fin n, ((z * f (y a) - 1 : ℝ) : ℂ)) ⟨k, ⟦x⟧⟩).re =
        ∑ g : Fin n ↪ Fin k, ∏ a : Fin n, (-u (g a)) := by
      change (∑ g : Fin n ↪ Fin k, ∏ a : Fin n, ((z * f (x (g a)) - 1 : ℝ) : ℂ)).re = _
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Complex.ofReal_prod, Complex.ofReal_re]
      refine Finset.prod_congr rfl fun a _ => by dsimp only [u]; ring
    rw [hre]
    have hfib : ∑ g : Fin n ↪ Fin k, ∏ a : Fin n, (-u (g a)) =
        (n.factorial : ℝ) * ((-1 : ℝ) ^ n * elemSym u n) := by
      have hneg : ∀ g : Fin n ↪ Fin k,
          (∏ a : Fin n, (-u (g a))) = (-1 : ℝ) ^ n * ∏ a : Fin n, u (g a) := fun g => by
        rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      simp_rw [hneg, ← Finset.mul_sum]
      rw [mul_left_comm]
      congr 1
      unfold elemSym
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : Fin n ↪ Fin k => Finset.univ.image g)
        (t := Finset.univ.filter (fun S : Finset (Fin k) => S.card = n))
        (fun g _ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Finset.card_image_of_injective _ g.injective, Finset.card_fin])]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      have hinner : ∀ g ∈ Finset.univ.filter (fun g : Fin n ↪ Fin k => Finset.univ.image g = S),
          (∏ a : Fin n, u (g a)) = ∏ i ∈ S, u i := by
        intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        rw [← hg, Finset.prod_image (fun a _ b _ hab => g.injective hab)]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, card_embedding_image_eq S hS]
    rw [hfib, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
  simp_rw [hterm]
  rw [hprod]
  have hbd := bonfRem_bounds u hu N
  have habs : |∏ i : Fin k, (1 - u i) - ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * elemSym u n| =
      bonfRem N u := by
    have h1 : |bonfRem N u| =
        |∏ i : Fin k, (1 - u i) - ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * elemSym u n| := by
      unfold bonfRem
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← h1, abs_of_nonneg hbd.1]
  rw [habs]
  refine le_trans hbd.2 ?_
  have helem_le : elemSym u N ≤ elemSym (fun _ => (1 : ℝ)) N :=
    Finset.sum_le_sum fun S _ =>
      finset_prod_le_prod_of_nonneg S (fun i _ => (hu i).1) (fun i _ => (hu i).2)
  refine le_trans helem_le ?_
  have hcard_eq : (N.factorial : ℝ) * elemSym (fun _ : Fin k => (1 : ℝ)) N =
      (Nat.descFactorial k N : ℝ) := by
    unfold elemSym
    have hfib : (∑ _g : Fin N ↪ Fin k, (1 : ℝ)) =
        (N.factorial : ℝ) *
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = N), ∏ _i ∈ S, (1 : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : Fin N ↪ Fin k => Finset.univ.image g)
        (t := Finset.univ.filter (fun S : Finset (Fin k) => S.card = N))
        (fun g _ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Finset.card_image_of_injective _ g.injective, Finset.card_fin])]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [Finset.sum_const, nsmul_eq_mul, card_embedding_image_eq S hS, Finset.prod_const_one,
        mul_one]
    rw [← hfib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [← hcard_eq, ← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul]

private lemma tendsto_pow_div_factorial_zero (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun n : ℕ => C ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
  set N₀ : ℕ := Nat.ceil (2 * C) + 1
  have hN₀_pos : 0 < (N₀ : ℝ) := by positivity
  have hratio : ∀ m : ℕ, C / ((N₀ + m + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    intro m
    have hceil : 2 * C ≤ (N₀ : ℝ) := by
      have := Nat.le_ceil (2 * C)
      dsimp only [N₀]; push_cast; linarith
    have hge : 2 * C ≤ ((N₀ + m + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have htail : ∀ m : ℕ,
      C ^ (N₀ + m) / ((N₀ + m).factorial : ℝ) ≤
        (C ^ N₀ / (N₀.factorial : ℝ)) * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hfac : ((N₀ + (m + 1)).factorial : ℝ) =
          ((N₀ + m + 1 : ℕ) : ℝ) * ((N₀ + m).factorial : ℝ) := by
        have : N₀ + (m + 1) = (N₀ + m) + 1 := by omega
        rw [this, Nat.factorial_succ]
        push_cast
        ring
      have hpow : C ^ (N₀ + (m + 1)) = C * C ^ (N₀ + m) := by
        have : N₀ + (m + 1) = (N₀ + m) + 1 := by omega
        rw [this, pow_succ']
      rw [hfac, hpow, mul_div_mul_comm, pow_succ]
      calc (C / ((N₀ + m + 1 : ℕ) : ℝ)) * (C ^ (N₀ + m) / ((N₀ + m).factorial : ℝ))
          ≤ (1 / 2 : ℝ) * ((C ^ N₀ / (N₀.factorial : ℝ)) * (1 / 2 : ℝ) ^ m) :=
            mul_le_mul (hratio m) ih (by positivity) (by norm_num)
        _ = (C ^ N₀ / (N₀.factorial : ℝ)) * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ)) := by ring
  have hshift : Tendsto (fun m : ℕ => C ^ (N₀ + m) / ((N₀ + m).factorial : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun m => by positivity) htail ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (C ^ N₀ / (N₀.factorial : ℝ))
  exact (tendsto_add_atTop_iff_nat N₀).mp (by simpa [Nat.add_comm] using hshift)


private lemma cube_val_continuous (d : ℕ) (ℓ : ℝ) :
    Continuous (Subtype.val : Cube d ℓ → Fin d → ℝ) :=
  continuous_subtype_val

private lemma momMeasure_indicator_ball_integrable (d : Dim) (m : ℝ) :
    Integrable (Set.indicator (Metric.closedBall (0 : Mom d.toNat) (Real.sqrt m)) (fun _ => (1 : ℝ)))
      (HubbardPlane.momMeasure d.toNat) :=
  momMeasure_indicator_closedBall_integrable d (Real.sqrt m)


private lemma palm_descFactorial_bound (d : Dim) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (μ : ProbabilityMeasure (PointConfig d.toNat ℓ))
    (hμ : IsPalmDeterminantalProcess d ℓ μ) (n : ℕ) (hn : 1 ≤ n) :
    Integrable (fun ξ => (Nat.descFactorial ξ.1 n : ℝ)) (μ : Measure (PointConfig d.toNat ℓ)) ∧
    ∫ ξ, (Nat.descFactorial ξ.1 n : ℝ) ∂(μ : Measure (PointConfig d.toNat ℓ)) ≤
      (rhoStarConst d * ℓ ^ d.toNat) ^ n := by
  haveI : IsFiniteMeasure (cubeMeasure d.toNat ℓ) := isFiniteMeasure_cubeMeasure d.toNat hℓ
  haveI : BorelSpace (Cube d.toNat ℓ) := borelSpace_cube d.toNat ℓ
  haveI : SecondCountableTopology (Cube d.toNat ℓ) := secondCountableTopology_cube d.toNat ℓ
  obtain ⟨hintC, heqC⟩ := hμ n hn (fun _ => (1 : ℂ)) continuous_const
  have hint : Integrable (fun ξ => (Nat.descFactorial ξ.1 n : ℝ))
      (μ : Measure (PointConfig d.toNat ℓ)) := by
    have hre := Complex.reCLM.integrable_comp hintC
    refine hre.congr (Filter.Eventually.of_forall fun ξ => ?_)
    change (factorialSum (fun _ : Fin n → Cube d.toNat ℓ => (1 : ℂ)) ξ).re = _
    rw [factorialSum_one_eq_descFactorial, Complex.ofReal_re]
  refine ⟨hint, ?_⟩
  have h1 : ∫ ξ, (Nat.descFactorial ξ.1 n : ℝ) ∂(μ : Measure (PointConfig d.toNat ℓ)) =
      (∫ ξ, factorialSum (fun _ : Fin n → Cube d.toNat ℓ => (1 : ℂ)) ξ
        ∂(μ : Measure (PointConfig d.toNat ℓ))).re := by
    rw [show (fun ξ => factorialSum (fun _ : Fin n → Cube d.toNat ℓ => (1 : ℂ)) ξ) =
        (fun ξ => ((Nat.descFactorial ξ.1 n : ℝ) : ℂ)) from
        funext fun ξ => factorialSum_one_eq_descFactorial ξ,
      complex_integral_ofReal, Complex.ofReal_re]
  rw [h1, heqC]
  set ν := Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ
  set ρ₀ := rhoStarConst d
  have hρ₀ : 0 ≤ ρ₀ := (rhoStarConst_pos d).le
  have hcont_det : Continuous fun y : Fin n → Cube d.toNat ℓ =>
      (Matrix.of fun a b : Fin n => palmKernel d (y a).1 (y b).1).det :=
    palmKernel_det_continuous d ℓ n
  have hint_det : Integrable (fun y : Fin n → Cube d.toNat ℓ =>
      (Matrix.of fun a b : Fin n => palmKernel d (y a).1 (y b).1).det) ν :=
    (integrable_const (ρ₀ ^ n)).mono' hcont_det.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => (palmKernel_det_bounds d (fun a => (y a).1)).2.2)
  have hν_univ : (ν Set.univ).toReal = (ℓ ^ d.toNat) ^ n := by
    have hu : ν Set.univ = ENNReal.ofReal ((ℓ ^ d.toNat) ^ n) := by
      have hpi : (Set.univ : Set (Fin n → Cube d.toNat ℓ)) = Set.univ.pi (fun _ => Set.univ) := by
        ext; simp
      rw [hpi, Measure.pi_pi]
      simp only [cubeMeasure_univ d.toNat hℓ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (ENNReal.ofReal_pow (pow_nonneg hℓ d.toNat) n).symm
    rw [hu, ENNReal.toReal_ofReal (pow_nonneg (pow_nonneg hℓ d.toNat) n)]
  calc (∫ y : Fin n → Cube d.toNat ℓ,
          (1 : ℂ) * (Matrix.of fun a b : Fin n => palmKernel d (y a).1 (y b).1).det ∂ν).re
      ≤ ‖∫ y : Fin n → Cube d.toNat ℓ,
          (Matrix.of fun a b : Fin n => palmKernel d (y a).1 (y b).1).det ∂ν‖ := by
        simp only [one_mul]
        exact Complex.re_le_norm _
    _ ≤ ∫ y : Fin n → Cube d.toNat ℓ,
          ‖(Matrix.of fun a b : Fin n => palmKernel d (y a).1 (y b).1).det‖ ∂ν :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _y : Fin n → Cube d.toNat ℓ, ρ₀ ^ n ∂ν :=
        integral_mono hint_det.norm (integrable_const (ρ₀ ^ n)) fun y =>
          (palmKernel_det_bounds d (fun a => (y a).1)).2.2
    _ = (ρ₀ * ℓ ^ d.toNat) ^ n := by
        rw [integral_const, smul_eq_mul, show ν.real Set.univ = (ν Set.univ).toReal from rfl,
          hν_univ, mul_pow, mul_comm]

/-- **Hook D-7: Correlation-function uniqueness on `PointConfig d ℓ`.**
Any two probability measures on `PointConfig d ℓ` satisfying `IsPalmDeterminantalProcess d ℓ`
are equal (via the exponential generating function / inclusion-exclusion recovery of Janossy
densities on every `k`-slice, which converges absolutely since `∑_n (ρ_0 ℓ^d)^n / n! < ∞`!). -/
theorem palm_dpp_unique (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (μ₁ μ₂ : ProbabilityMeasure (PointConfig d.toNat ℓ))
    (h₁ : IsPalmDeterminantalProcess d ℓ μ₁) (h₂ : IsPalmDeterminantalProcess d ℓ μ₂) :
    μ₁ = μ₂ := by
  set C : ℝ := rhoStarConst d * ℓ ^ d.toNat
  have hC : 0 ≤ C := mul_nonneg (rhoStarConst_pos d).le (pow_nonneg hℓ.le d.toNat)
  have hgen : ∀ (z : ℝ), 0 ≤ z → z ≤ 1 →
      ∀ (f : Cube d.toNat ℓ → ℝ), Continuous f → (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
      ∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) =
      ∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ₂ : Measure (PointConfig d.toNat ℓ)) := by
    intro z hz0 hz1 f hf hbd
    have hcont_lhs : Continuous fun ξ : PointConfig d.toNat ℓ => z ^ ξ.1 * prodSym f ξ.2 := by
      rw [continuous_sigma_iff]
      intro k
      dsimp only
      exact continuous_const.mul (prodSym_continuous hf)
    have hbd_lhs : ∀ ξ : PointConfig d.toNat ℓ, |z ^ ξ.1 * prodSym f ξ.2| ≤ 1 := by
      intro ⟨k, q⟩
      refine Quotient.inductionOn q fun x => ?_
      change |z ^ k * ∏ i : Fin k, f (x i)| ≤ 1
      rw [abs_mul, abs_pow, abs_of_nonneg hz0,
        abs_of_nonneg (Finset.prod_nonneg fun i _ => (hbd (x i)).1)]
      exact mul_le_one₀ (pow_le_one₀ hz0 hz1)
        (Finset.prod_nonneg fun i _ => (hbd (x i)).1)
        (finset_prod_le_one_of_nonneg _ (fun i _ => (hbd (x i)).1) (fun i _ => (hbd (x i)).2))
    have hint_lhs : ∀ μ : ProbabilityMeasure (PointConfig d.toNat ℓ),
        Integrable (fun ξ => z ^ ξ.1 * prodSym f ξ.2)
          (μ : Measure (PointConfig d.toNat ℓ)) := fun μ =>
      (integrable_const (1 : ℝ)).mono' hcont_lhs.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hbd_lhs ξ)
    let φ : ∀ n : ℕ, (Fin n → Cube d.toNat ℓ) → ℂ :=
      fun n y => ∏ a : Fin n, ((z * f (y a) - 1 : ℝ) : ℂ)
    have hφ_cont : ∀ n : ℕ, Continuous (φ n) := fun n =>
      continuous_finset_prod Finset.univ fun a _ =>
        Complex.continuous_ofReal.comp
          ((continuous_const.mul (hf.comp (continuous_apply a))).sub continuous_const)
    have hterm_eq : ∀ n : ℕ,
        ∫ ξ, (factorialSum (φ n) ξ).re ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) =
        ∫ ξ, (factorialSum (φ n) ξ).re ∂(μ₂ : Measure (PointConfig d.toNat ℓ)) := by
      intro n
      cases n with
      | zero =>
        have h1 : ∀ ξ : PointConfig d.toNat ℓ, (factorialSum (φ 0) ξ).re = 1 := fun ⟨k, q⟩ =>
          Quotient.inductionOn q fun x => by
            change (∑ _g : Fin 0 ↪ Fin k, (1 : ℂ)).re = 1
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
            simp
        simp_rw [h1]
        simp [integral_const]
      | succ n' =>
        have hn : 1 ≤ n' + 1 := Nat.succ_pos n'
        obtain ⟨hi1, he1⟩ := h₁ (n' + 1) hn (φ (n' + 1)) (hφ_cont (n' + 1))
        obtain ⟨hi2, he2⟩ := h₂ (n' + 1) hn (φ (n' + 1)) (hφ_cont (n' + 1))
        have hr1 : ∫ ξ, (factorialSum (φ (n' + 1)) ξ).re ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) =
            (∫ ξ, factorialSum (φ (n' + 1)) ξ ∂(μ₁ : Measure (PointConfig d.toNat ℓ))).re :=
          Complex.reCLM.integral_comp_comm hi1
        have hr2 : ∫ ξ, (factorialSum (φ (n' + 1)) ξ).re ∂(μ₂ : Measure (PointConfig d.toNat ℓ)) =
            (∫ ξ, factorialSum (φ (n' + 1)) ξ ∂(μ₂ : Measure (PointConfig d.toNat ℓ))).re :=
          Complex.reCLM.integral_comp_comm hi2
        rw [hr1, hr2, he1, he2]
    have happrox : ∀ (μ : ProbabilityMeasure (PointConfig d.toNat ℓ)),
        IsPalmDeterminantalProcess d ℓ μ → ∀ N : ℕ, 1 ≤ N →
        |∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ : Measure (PointConfig d.toNat ℓ)) -
          ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
            ∫ ξ, (factorialSum (φ n) ξ).re ∂(μ : Measure (PointConfig d.toNat ℓ))| ≤
          C ^ N / (N.factorial : ℝ) := by
      intro μ hμ N hN
      have hint_term : ∀ n : ℕ,
          Integrable (fun ξ => (n.factorial : ℝ)⁻¹ * (factorialSum (φ n) ξ).re)
            (μ : Measure (PointConfig d.toNat ℓ)) := by
        intro n
        cases n with
        | zero =>
          have h0 : (fun ξ : PointConfig d.toNat ℓ =>
              ((0 : ℕ).factorial : ℝ)⁻¹ * (factorialSum (φ 0) ξ).re) = fun _ => (1 : ℝ) := by
            funext ⟨k, q⟩
            refine Quotient.inductionOn q fun x => ?_
            change ((0 : ℕ).factorial : ℝ)⁻¹ * (∑ _g : Fin 0 ↪ Fin k, (1 : ℂ)).re = 1
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
            simp
          rw [h0]
          exact integrable_const 1
        | succ n' =>
          have hi := (hμ (n' + 1) (Nat.succ_pos n') (φ (n' + 1)) (hφ_cont (n' + 1))).1
          exact (Complex.reCLM.integrable_comp hi).const_mul _
      have hint_sum : Integrable (fun ξ => ∑ n ∈ Finset.range N,
          (n.factorial : ℝ)⁻¹ * (factorialSum (φ n) ξ).re)
            (μ : Measure (PointConfig d.toNat ℓ)) :=
        integrable_finset_sum _ fun n _ => hint_term n
      have hsub_int : ∫ ξ, (z ^ ξ.1 * prodSym f ξ.2 -
          ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ * (factorialSum (φ n) ξ).re)
            ∂(μ : Measure (PointConfig d.toNat ℓ)) =
          ∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ : Measure (PointConfig d.toNat ℓ)) -
            ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
              ∫ ξ, (factorialSum (φ n) ξ).re ∂(μ : Measure (PointConfig d.toNat ℓ)) := by
        rw [integral_sub (hint_lhs μ) hint_sum,
          integral_finset_sum _ fun n _ => hint_term n]
        congr 1
        refine Finset.sum_congr rfl fun n _ => integral_const_mul _ _
      obtain ⟨hintN, hbdN⟩ := palm_descFactorial_bound d ℓ hℓ.le μ hμ N hN
      rw [← hsub_int, ← Real.norm_eq_abs]
      calc ‖∫ ξ, (z ^ ξ.1 * prodSym f ξ.2 -
              ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ * (factorialSum (φ n) ξ).re)
                ∂(μ : Measure (PointConfig d.toNat ℓ))‖
          ≤ ∫ ξ, ‖z ^ ξ.1 * prodSym f ξ.2 -
              ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ * (factorialSum (φ n) ξ).re‖
                ∂(μ : Measure (PointConfig d.toNat ℓ)) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ξ, (N.factorial : ℝ)⁻¹ * (Nat.descFactorial ξ.1 N : ℝ)
              ∂(μ : Measure (PointConfig d.toNat ℓ)) :=
            integral_mono ((hint_lhs μ).sub hint_sum).norm (hintN.const_mul _) fun ξ => by
              rw [Real.norm_eq_abs]
              exact abs_prod_sub_factorialSum_le z hz0 hz1 f hbd N ξ
        _ = (N.factorial : ℝ)⁻¹ * ∫ ξ, (Nat.descFactorial ξ.1 N : ℝ)
              ∂(μ : Measure (PointConfig d.toNat ℓ)) :=
            integral_const_mul _ _
        _ ≤ (N.factorial : ℝ)⁻¹ * C ^ N :=
            mul_le_mul_of_nonneg_left hbdN (by positivity)
        _ = C ^ N / (N.factorial : ℝ) := by rw [div_eq_inv_mul]
    have hdiff_le : ∀ N : ℕ, 1 ≤ N →
        |∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) -
          ∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ₂ : Measure (PointConfig d.toNat ℓ))| ≤
          2 * (C ^ N / (N.factorial : ℝ)) := by
      intro N hN
      have h1N := happrox μ₁ h₁ N hN
      have h2N := happrox μ₂ h₂ N hN
      have hsum_eq : ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
            ∫ ξ, (factorialSum (φ n) ξ).re ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) =
          ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
            ∫ ξ, (factorialSum (φ n) ξ).re ∂(μ₂ : Measure (PointConfig d.toNat ℓ)) :=
        Finset.sum_congr rfl fun n _ => by rw [hterm_eq n]
      rw [hsum_eq] at h1N
      have htri := abs_sub_le
        (∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ₁ : Measure (PointConfig d.toNat ℓ)))
        (∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
          ∫ ξ, (factorialSum (φ n) ξ).re ∂(μ₂ : Measure (PointConfig d.toNat ℓ)))
        (∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ₂ : Measure (PointConfig d.toNat ℓ)))
      rw [abs_sub_comm (∑ n ∈ Finset.range N, _)] at htri
      linarith
    have hdiff_le0 : |∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) -
        ∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ₂ : Measure (PointConfig d.toNat ℓ))| ≤ 0 := by
      have hT : Tendsto (fun N : ℕ => 2 * (C ^ N / (N.factorial : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_pow_div_factorial_zero C hC).const_mul 2
      exact ge_of_tendsto hT (Filter.eventually_atTop.mpr ⟨1, hdiff_le⟩)
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hdiff_le0 (abs_nonneg _)))
  have hslice_prod : ∀ (k : ℕ) (f : Cube d.toNat ℓ → ℝ), Continuous f → (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
      ∫ ξ in sliceSet d.toNat ℓ k, prodSym f ξ.2 ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) =
      ∫ ξ in sliceSet d.toNat ℓ k, prodSym f ξ.2 ∂(μ₂ : Measure (PointConfig d.toNat ℓ)) := by
    intro k f hf hbd
    have hbd_prod : ∀ ξ : PointConfig d.toNat ℓ, |prodSym f ξ.2| ≤ 1 := by
      intro ⟨j, q⟩
      refine Quotient.inductionOn q fun x => ?_
      change |∏ i : Fin j, f (x i)| ≤ 1
      rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (hbd (x i)).1)]
      exact finset_prod_le_one_of_nonneg _ (fun i _ => (hbd (x i)).1) (fun i _ => (hbd (x i)).2)
    have hcont_prod : Continuous fun ξ : PointConfig d.toNat ℓ => prodSym f ξ.2 := by
      rw [continuous_sigma_iff]
      intro j
      dsimp only
      exact prodSym_continuous hf
    have hs1 := integral_eq_tsum_sliceSet (μ₁ : Measure (PointConfig d.toNat ℓ))
      (fun ξ => prodSym f ξ.2) hcont_prod.aestronglyMeasurable zero_le_one hbd_prod
    have hs2 := integral_eq_tsum_sliceSet (μ₂ : Measure (PointConfig d.toNat ℓ))
      (fun ξ => prodSym f ξ.2) hcont_prod.aestronglyMeasurable zero_le_one hbd_prod
    let c : ℕ → ℝ := fun j =>
      ∫ ξ in sliceSet d.toNat ℓ j, prodSym f ξ.2 ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) -
      ∫ ξ in sliceSet d.toNat ℓ j, prodSym f ξ.2 ∂(μ₂ : Measure (PointConfig d.toNat ℓ))
    have hcsum : Summable (fun j => |c j|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
        (fun j => abs_sub _ _) (hs1.1.add hs2.1)
    have hczero : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∑' j : ℕ, z ^ j * c j = 0 := by
      intro z hz0 hz1
      have hcont_z : Continuous fun ξ : PointConfig d.toNat ℓ => z ^ ξ.1 * prodSym f ξ.2 := by
        rw [continuous_sigma_iff]
        intro j
        dsimp only
        exact continuous_const.mul (prodSym_continuous hf)
      have hbd_z : ∀ ξ : PointConfig d.toNat ℓ, |z ^ ξ.1 * prodSym f ξ.2| ≤ 1 := fun ξ => by
        rw [abs_mul, abs_pow, abs_of_nonneg hz0]
        exact mul_le_one₀ (pow_le_one₀ hz0 hz1) (abs_nonneg _) (hbd_prod ξ)
      have hz1_tsum := (integral_eq_tsum_sliceSet (μ₁ : Measure (PointConfig d.toNat ℓ))
        (fun ξ => z ^ ξ.1 * prodSym f ξ.2) hcont_z.aestronglyMeasurable zero_le_one hbd_z).2.2
      have hz2_tsum := (integral_eq_tsum_sliceSet (μ₂ : Measure (PointConfig d.toNat ℓ))
        (fun ξ => z ^ ξ.1 * prodSym f ξ.2) hcont_z.aestronglyMeasurable zero_le_one hbd_z).2.2
      have hpull : ∀ (μ : Measure (PointConfig d.toNat ℓ)) (j : ℕ),
          ∫ ξ in sliceSet d.toNat ℓ j, z ^ ξ.1 * prodSym f ξ.2 ∂μ =
          z ^ j * ∫ ξ in sliceSet d.toNat ℓ j, prodSym f ξ.2 ∂μ := by
        intro μ j
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (isClopen_sliceSet d.toNat ℓ j).1.measurableSet fun ξ hξ => ?_
        congr 1
        exact congrArg (z ^ ·) hξ
      simp_rw [hpull] at hz1_tsum hz2_tsum
      have hsum1 : Summable (fun j : ℕ =>
          z ^ j * ∫ ξ in sliceSet d.toNat ℓ j, prodSym f ξ.2 ∂(μ₁ : Measure (PointConfig d.toNat ℓ))) :=
        Summable.of_norm_bounded hs1.1 fun j => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hz0]
          exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz0 hz1)
      have hsum2 : Summable (fun j : ℕ =>
          z ^ j * ∫ ξ in sliceSet d.toNat ℓ j, prodSym f ξ.2 ∂(μ₂ : Measure (PointConfig d.toNat ℓ))) :=
        Summable.of_norm_bounded hs2.1 fun j => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hz0]
          exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz0 hz1)
      have heq_sub : (fun j : ℕ => z ^ j * c j) =
          fun j : ℕ =>
            (z ^ j * ∫ ξ in sliceSet d.toNat ℓ j, prodSym f ξ.2 ∂(μ₁ : Measure (PointConfig d.toNat ℓ))) -
            (z ^ j * ∫ ξ in sliceSet d.toNat ℓ j, prodSym f ξ.2 ∂(μ₂ : Measure (PointConfig d.toNat ℓ))) := by
        funext j; dsimp only [c]; ring
      rw [heq_sub, hsum1.tsum_sub hsum2, ← hz1_tsum, ← hz2_tsum, hgen z hz0 hz1 f hf hbd, sub_self]
    exact sub_eq_zero.mp (power_series_eq_zero hcsum hczero k)
  have hslice_all : ∀ (k : ℕ) (F : PointConfig d.toNat ℓ →ᵇ ℝ),
      ∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) =
      ∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ₂ : Measure (PointConfig d.toNat ℓ)) := by
    intro k F
    let g : C(Quotient (symSetoid (Cube d.toNat ℓ) k), ℝ) :=
      ⟨fun q => F ⟨k, q⟩, F.continuous.comp continuous_sigmaMk⟩
    have hdiff_lt : ∀ ε : ℝ, 0 < ε →
        |∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) -
          ∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ₂ : Measure (PointConfig d.toNat ℓ))| ≤ 2 * ε := by
      intro ε hε
      obtain ⟨r, c, f, hf, hbd, happrox⟩ := exists_prodSym_lincomb_approx hℓ.le g hε
      let P : PointConfig d.toNat ℓ → ℝ := fun ξ => ∑ i : Fin r, c i * prodSym (f i) ξ.2
      have hP_int : ∀ μ : ProbabilityMeasure (PointConfig d.toNat ℓ),
          Integrable P ((μ : Measure (PointConfig d.toNat ℓ)).restrict (sliceSet d.toNat ℓ k)) := by
        intro μ
        refine integrable_finset_sum Finset.univ fun i _ => ?_
        have hcont_i : Continuous fun ξ : PointConfig d.toNat ℓ => prodSym (f i) ξ.2 := by
          rw [continuous_sigma_iff]; intro j; dsimp only; exact prodSym_continuous (hf i)
        have hbd_i : ∀ ξ : PointConfig d.toNat ℓ, |prodSym (f i) ξ.2| ≤ 1 := by
          intro ⟨j, q⟩
          refine Quotient.inductionOn q fun x => ?_
          change |∏ a : Fin j, f i (x a)| ≤ 1
          rw [abs_of_nonneg (Finset.prod_nonneg fun a _ => (hbd i (x a)).1)]
          exact finset_prod_le_one_of_nonneg _
            (fun a _ => (hbd i (x a)).1) (fun a _ => (hbd i (x a)).2)
        exact (((integrable_const (1 : ℝ)).mono' hcont_i.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hbd_i ξ)).const_mul
          (c i)).integrableOn
      have hP_eq : ∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) =
          ∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(μ₂ : Measure (PointConfig d.toNat ℓ)) := by
        have hlin : ∀ μ : ProbabilityMeasure (PointConfig d.toNat ℓ),
            ∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(μ : Measure (PointConfig d.toNat ℓ)) =
            ∑ i : Fin r, c i *
              ∫ ξ in sliceSet d.toNat ℓ k, prodSym (f i) ξ.2 ∂(μ : Measure (PointConfig d.toNat ℓ)) := by
          intro μ
          dsimp only [P]
          rw [integral_finset_sum Finset.univ fun i _ => ?_]
          · refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
          · have hcont_i : Continuous fun ξ : PointConfig d.toNat ℓ => prodSym (f i) ξ.2 := by
              rw [continuous_sigma_iff]; intro j; dsimp only; exact prodSym_continuous (hf i)
            have hbd_i : ∀ ξ : PointConfig d.toNat ℓ, |prodSym (f i) ξ.2| ≤ 1 := by
              intro ⟨j, q⟩
              refine Quotient.inductionOn q fun x => ?_
              change |∏ a : Fin j, f i (x a)| ≤ 1
              rw [abs_of_nonneg (Finset.prod_nonneg fun a _ => (hbd i (x a)).1)]
              exact finset_prod_le_one_of_nonneg _
                (fun a _ => (hbd i (x a)).1) (fun a _ => (hbd i (x a)).2)
            exact (((integrable_const (1 : ℝ)).mono' hcont_i.aestronglyMeasurable
              (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hbd_i ξ)).const_mul
              (c i)).integrableOn
        rw [hlin μ₁, hlin μ₂]
        refine Finset.sum_congr rfl fun i _ => by rw [hslice_prod k (f i) (hf i) (hbd i)]
      have herr : ∀ μ : ProbabilityMeasure (PointConfig d.toNat ℓ),
          |∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ : Measure (PointConfig d.toNat ℓ)) -
            ∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(μ : Measure (PointConfig d.toNat ℓ))| ≤ ε := by
        intro μ
        have hF_int : Integrable (fun ξ => F ξ)
            ((μ : Measure (PointConfig d.toNat ℓ)).restrict (sliceSet d.toNat ℓ k)) :=
          ((integrable_const ‖F‖).mono' F.continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ξ => F.norm_coe_le_norm ξ)).integrableOn
        rw [← integral_sub hF_int (hP_int μ), ← Real.norm_eq_abs]
        have hle_ep : ∀ ξ ∈ sliceSet d.toNat ℓ k, ‖F ξ - P ξ‖ ≤ ε := by
          rintro ⟨j, q⟩ hj
          have hjk : j = k := hj
          subst hjk
          rw [Real.norm_eq_abs]
          exact (happrox q).le
        calc ‖∫ ξ in sliceSet d.toNat ℓ k, (F ξ - P ξ) ∂(μ : Measure (PointConfig d.toNat ℓ))‖
            ≤ ∫ ξ in sliceSet d.toNat ℓ k, ‖F ξ - P ξ‖ ∂(μ : Measure (PointConfig d.toNat ℓ)) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ξ in sliceSet d.toNat ℓ k, ε ∂(μ : Measure (PointConfig d.toNat ℓ)) :=
              integral_mono_ae (hF_int.sub (hP_int μ)).norm (integrable_const ε)
                ((ae_restrict_iff' (isClopen_sliceSet d.toNat ℓ k).1.measurableSet).mpr
                  (Filter.Eventually.of_forall hle_ep))
          _ = ((μ : Measure (PointConfig d.toNat ℓ)) (sliceSet d.toNat ℓ k)).toReal * ε := by
              rw [setIntegral_const, smul_eq_mul]; rfl
          _ ≤ 1 * ε := by
              refine mul_le_mul_of_nonneg_right ?_ hε.le
              have hle1 : ((μ : Measure (PointConfig d.toNat ℓ)) (sliceSet d.toNat ℓ k)).toReal ≤
                  ((μ : Measure (PointConfig d.toNat ℓ)) Set.univ).toReal :=
                ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
              simpa [measure_univ] using hle1
          _ = ε := one_mul ε
      have h1e := herr μ₁
      have h2e := herr μ₂
      rw [hP_eq] at h1e
      have htri := abs_sub_le
        (∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ₁ : Measure (PointConfig d.toNat ℓ)))
        (∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(μ₂ : Measure (PointConfig d.toNat ℓ)))
        (∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ₂ : Measure (PointConfig d.toNat ℓ)))
      rw [abs_sub_comm (∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(μ₂ : Measure (PointConfig d.toNat ℓ)))] at htri
      linarith [h1e, h2e, htri, hε]
    by_contra hne
    have hpos : 0 < |∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) -
        ∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ₂ : Measure (PointConfig d.toNat ℓ))| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    have hlt := hdiff_lt
      (|∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) -
        ∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ₂ : Measure (PointConfig d.toNat ℓ))| / 3) (by linarith)
    linarith
  have hall : ∀ F : PointConfig d.toNat ℓ →ᵇ ℝ,
      ∫ ξ, F ξ ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) =
      ∫ ξ, F ξ ∂(μ₂ : Measure (PointConfig d.toNat ℓ)) := by
    intro F
    have ht1 := (integral_eq_tsum_sliceSet (μ₁ : Measure (PointConfig d.toNat ℓ)) (fun ξ => F ξ)
      F.continuous.aestronglyMeasurable (norm_nonneg F)
      (fun ξ => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm ξ)).2.2
    have ht2 := (integral_eq_tsum_sliceSet (μ₂ : Measure (PointConfig d.toNat ℓ)) (fun ξ => F ξ)
      F.continuous.aestronglyMeasurable (norm_nonneg F)
      (fun ξ => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm ξ)).2.2
    rw [ht1, ht2]
    congr 1
    funext k
    exact hslice_all k F
  exact ProbabilityMeasure.toMeasure_injective
    (pointConfig_measure_eq_of_forall_integral_eq hℓ.le hall)

/-! ### Existence of the determinantal point process via Slater states and Prokhorov compactness -/


private lemma fermiKernel_det_axis_pos (d : Dim) (m ℓ : ℝ) (hm : 0 < m) (hℓ : 0 < ℓ)
    (n : ℕ) (hn : 1 ≤ n) :
    let j₀ : Fin d.toNat := ⟨0, by cases d <;> simp [Dim.toNat]⟩
    let t : Fin n → ℝ := fun a => (a : ℝ) * (ℓ / (4 * (n : ℝ)))
    let z₀ : Fin n → Fin d.toNat → ℝ := fun a j => if j = j₀ then t a else 0
    0 < (Matrix.of fun a b : Fin n => fermiKernel d m (fun j => z₀ a j - z₀ b j)).det.re := by
  have hd_pos : 0 < d.toNat := by cases d <;> simp [Dim.toNat]
  let j₀ : Fin d.toNat := ⟨0, hd_pos⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let t : Fin n → ℝ := fun a => (a : ℝ) * (ℓ / (4 * (n : ℝ)))
  have ht_bd : ∀ a : Fin n, 0 ≤ t a ∧ t a ≤ ℓ / 4 := by
    intro a
    dsimp only [t]
    constructor
    · positivity
    · have ha : (a : ℝ) ≤ (n : ℝ) := le_of_lt (Nat.cast_lt.mpr a.2)
      calc (a : ℝ) * (ℓ / (4 * (n : ℝ)))
          ≤ (n : ℝ) * (ℓ / (4 * (n : ℝ))) := mul_le_mul_of_nonneg_right ha (by positivity)
        _ = ℓ / 4 := by field_simp [hn_pos.ne']
  let y₀ : Fin n → Cube d.toNat ℓ := fun a =>
    ⟨fun j => if j = j₀ then t a else 0, fun j => by
      dsimp only
      split_ifs
      · rw [abs_of_nonneg (ht_bd a).1]; linarith [(ht_bd a).2]
      · rw [abs_zero]; linarith⟩
  let K : (Fin n → Cube d.toNat ℓ) → Matrix (Fin n) (Fin n) ℂ := fun y =>
    Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)
  have hKy₀_pos : 0 < (K y₀).det.re := by
    have hK : (K y₀).PosSemidef := fermiKernel_matrix_posSemidef_raw d m (fun a => (y₀ a).1)
    have hH : (K y₀).IsHermitian := hK.isHermitian
    have hdet : (K y₀).det.re = ∏ i : Fin n, hH.eigenvalues i := by
      have hd : (K y₀).det = ((∏ i : Fin n, hH.eigenvalues i : ℝ) : ℂ) := by
        rw [hH.det_eq_prod_eigenvalues, Complex.ofReal_prod]
        rfl
      rw [hd, Complex.ofReal_re]
    rw [hdet]
    refine Finset.prod_pos fun i _ => ?_
    have hnn := posSemidef_eigenvalues_nonneg hK i
    refine lt_of_le_of_ne hnn ?_
    intro h0
    set c : Fin n → ℂ := ⇑(hH.eigenvectorBasis i)
    have hnorm : star c ⬝ᵥ c = 1 := by
      have h1 : ⟪hH.eigenvectorBasis i, hH.eigenvectorBasis i⟫_ℂ = 1 := by
        rw [orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i i]
        simp
      rw [← h1, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [RCLike.inner_apply]
      simp [c, mul_comm]
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, dotProduct_zero] at hnorm
      exact zero_ne_one hnorm
    have hquad0 : star c ⬝ᵥ (K y₀ *ᵥ c) = 0 := by
      dsimp only [c]
      rw [hH.mulVec_eigenvectorBasis i, ← h0, zero_smul, dotProduct_zero]
    dsimp only [K] at hquad0
    rw [fermiKernel_quad_eq_raw] at hquad0
    have hint0 : ∫ p : Mom d.toNat,
        (if ‖p‖ ^ 2 < m then
          ‖∑ b : Fin n, c b * Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, p j * (y₀ b).1 j : ℝ) : ℂ)))‖ ^ 2
        else 0) ∂(HubbardPlane.momMeasure d.toNat) = 0 := by
      have := congrArg Complex.re hquad0
      simpa using this
    let S : Mom d.toNat → ℂ := fun p =>
      ∑ b : Fin n, c b * Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, p j * (y₀ b).1 j : ℝ) : ℂ)))
    have hS_cont : Continuous S :=
      continuous_finset_sum Finset.univ fun b _ =>
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_finset_sum Finset.univ fun j _ =>
              (mom_coord_continuous d.toNat j).mul continuous_const))).neg)
    have hS_int : Integrable (fun p : Mom d.toNat => if ‖p‖ ^ 2 < m then ‖S p‖ ^ 2 else 0)
        (HubbardPlane.momMeasure d.toNat) := by
      have hs : MeasurableSet {p : Mom d.toNat | ‖p‖ ^ 2 < m} :=
        (isOpen_Iio.preimage (continuous_norm.pow 2)).measurableSet
      have hmeas : AEStronglyMeasurable (fun p : Mom d.toNat => if ‖p‖ ^ 2 < m then ‖S p‖ ^ 2 else 0)
          (HubbardPlane.momMeasure d.toNat) := by
        change AEStronglyMeasurable (Set.indicator {p : Mom d.toNat | ‖p‖ ^ 2 < m} _) _
        exact ((hS_cont.norm.pow 2).measurable.indicator hs).aestronglyMeasurable
      set M_c : ℝ := ∑ b : Fin n, ‖c b‖
      have hS_bd : ∀ p : Mom d.toNat, ‖S p‖ ≤ M_c := fun p => by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ => ?_)
        rw [norm_mul, Complex.norm_exp]
        simp
      refine ((momMeasure_indicator_ball_integrable d m).const_mul (M_c ^ 2)).mono' hmeas
        (Filter.Eventually.of_forall fun p => ?_)
      by_cases hp : ‖p‖ ^ 2 < m
      · simp only [hp, ↓reduceIte, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖S p‖)]
        have hmem : p ∈ Metric.closedBall (0 : Mom d.toNat) (Real.sqrt m) := by
          rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg p)]
          exact Real.sqrt_le_sqrt hp.le
        rw [Set.indicator_of_mem hmem, mul_one]
        exact pow_le_pow_left₀ (norm_nonneg _) (hS_bd p) 2
      · simp only [hp, ↓reduceIte, norm_zero]
        exact mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) p)
    have hS_zero : ∀ p : Mom d.toNat, ‖p‖ ^ 2 < m → S p = 0 := by
      intro p₀ hp₀
      by_contra hne
      have hpos : 0 < ‖S p₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      set η : ℝ := ‖S p₀‖ ^ 2 / 2
      have hη : 0 < η := by positivity
      let W : Set (Mom d.toNat) := {p | ‖p‖ ^ 2 < m ∧ η < ‖S p‖ ^ 2}
      have hW_open : IsOpen W :=
        (isOpen_Iio.preimage (continuous_norm.pow 2)).inter
          (isOpen_Ioi.preimage (hS_cont.norm.pow 2))
      have hp₀W : p₀ ∈ W := ⟨hp₀, by dsimp only [η]; linarith⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW_open p₀ hp₀W
      have hvol_pos : 0 < volume (Metric.ball p₀ r) :=
        Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)
      have hvol_lt : volume (Metric.ball p₀ r) < ⊤ :=
        lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall p₀ r).measure_lt_top
      have hmom_pos : 0 < HubbardPlane.momMeasure d.toNat (Metric.ball p₀ r) := by
        unfold HubbardPlane.momMeasure
        rw [Measure.smul_apply, smul_eq_mul]
        refine ENNReal.mul_pos ?_ hvol_pos.ne'
        exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos (by positivity) _))).ne'
      have hmom_lt : HubbardPlane.momMeasure d.toNat (Metric.ball p₀ r) < ⊤ := by
        unfold HubbardPlane.momMeasure
        rw [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_lt
      have htoReal_pos : 0 < (HubbardPlane.momMeasure d.toNat (Metric.ball p₀ r)).toReal :=
        ENNReal.toReal_pos hmom_pos.ne' hmom_lt.ne
      have hind_int : Integrable ((Metric.ball p₀ r).indicator (fun _ => η))
          (HubbardPlane.momMeasure d.toNat) := by
        have h1 : IntegrableOn (fun _ : Mom d.toNat => η) (Metric.ball p₀ r) volume :=
          (continuousOn_const.integrableOn_compact (isCompact_closedBall p₀ r)).mono_set
            Metric.ball_subset_closedBall
        exact (h1.integrable_indicator Metric.isOpen_ball.measurableSet).smul_measure
          ENNReal.ofReal_ne_top
      have hle_int : ∫ p : Mom d.toNat, (Metric.ball p₀ r).indicator (fun _ => η) p
          ∂(HubbardPlane.momMeasure d.toNat) ≤
          ∫ p : Mom d.toNat, (if ‖p‖ ^ 2 < m then ‖S p‖ ^ 2 else 0)
          ∂(HubbardPlane.momMeasure d.toNat) := by
        refine integral_mono hind_int hS_int fun p => ?_
        by_cases hpb : p ∈ Metric.ball p₀ r
        · have hpW := hball hpb
          rw [Set.indicator_of_mem hpb, if_pos hpW.1]
          exact hpW.2.le
        · rw [Set.indicator_of_notMem hpb]
          split_ifs <;> positivity
      have hlhs : ∫ p : Mom d.toNat, (Metric.ball p₀ r).indicator (fun _ => η) p
          ∂(HubbardPlane.momMeasure d.toNat) =
          (HubbardPlane.momMeasure d.toNat (Metric.ball p₀ r)).toReal * η := by
        rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul]
        rfl
      rw [hlhs, hint0] at hle_int
      linarith [mul_pos htoReal_pos hη]
    set δ : ℝ := min (Real.sqrt m / (2 * (n : ℝ))) (1 / (ℓ + 1))
    have hδ_pos : 0 < δ := lt_min (div_pos (Real.sqrt_pos.mpr hm) (by positivity)) (by positivity)
    let ω : Fin n → ℂ := fun a => Complex.exp (-(Complex.I * ((δ * t a : ℝ) : ℂ)))
    have hω_inj : Function.Injective ω := by
      intro a b hab
      dsimp only [ω] at hab
      obtain ⟨z, hz⟩ := Complex.exp_eq_exp_iff_exists_int.mp hab
      have him := congrArg Complex.im hz
      simp at him
      have hdiff : (z : ℝ) * (2 * Real.pi) = δ * (t b - t a) := by
        ring_nf at him ⊢
        linarith
      have hδℓ : δ * (ℓ / 4) < 1 / 4 := by
        have h1 : δ ≤ 1 / (ℓ + 1) := min_le_right _ _
        have h2 : (1 / (ℓ + 1)) * (ℓ / 4) < 1 / 4 := by
          rw [div_mul_div_comm, one_mul, div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
      have hbd_diff : |δ * (t b - t a)| < 1 / 2 := by
        rw [abs_lt]
        have ha := ht_bd a
        have hb := ht_bd b
        constructor <;> nlinarith
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hz_abs : |(z : ℝ)| < 1 := by
        have h1 : |(z : ℝ)| * (2 * Real.pi) < 1 / 2 := by
          rw [← abs_of_pos (show (0 : ℝ) < 2 * Real.pi by linarith), ← abs_mul, hdiff]
          exact hbd_diff
        nlinarith [abs_nonneg (z : ℝ)]
      have hz0 : z = 0 := by
        rw [← Int.cast_abs] at hz_abs
        have h1 : |z| < 1 := by exact_mod_cast hz_abs
        have h2 := abs_lt.mp h1
        omega
      rw [hz0, Int.cast_zero, zero_mul] at hdiff
      have ht_eq : t a = t b := by
        have := (mul_eq_zero.mp hdiff.symm).resolve_left hδ_pos.ne'
        linarith
      have hcoef : 0 < ℓ / (4 * (n : ℝ)) := by positivity
      have ha_eq : (a : ℝ) = (b : ℝ) := mul_right_cancel₀ hcoef.ne' ht_eq
      exact Fin.ext (by exact_mod_cast ha_eq)
    have hVm_mul : (Matrix.vandermonde ω)ᵀ *ᵥ c = 0 := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
        Pi.zero_apply]
      let pk : Mom d.toNat := WithLp.toLp 2 fun j => if j = j₀ then (k : ℝ) * δ else 0
      have hpk_norm : ‖pk‖ ^ 2 < m := by
        have hsq : ‖pk‖ ^ 2 = ((k : ℝ) * δ) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.sum_eq_single j₀]
          · change ⟪(if j₀ = j₀ then (k : ℝ) * δ else 0),
                (if j₀ = j₀ then (k : ℝ) * δ else 0)⟫_ℝ = ((k : ℝ) * δ) ^ 2
            simp [RCLike.inner_apply, sq, abs_of_pos hδ_pos]
          · intro j _ hne
            change ⟪(if j = j₀ then (k : ℝ) * δ else 0),
                (if j = j₀ then (k : ℝ) * δ else 0)⟫_ℝ = 0
            simp [RCLike.inner_apply, hne]
          · intro h
            exact absurd (Finset.mem_univ j₀) h
        rw [hsq]
        have hklt : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k.2
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg (k : ℕ)
        have hδm : δ ≤ Real.sqrt m / (2 * (n : ℝ)) := min_le_left _ _
        have hlt1 : (k : ℝ) * δ < Real.sqrt m / 2 := by
          calc (k : ℝ) * δ < (n : ℝ) * δ := mul_lt_mul_of_pos_right hklt hδ_pos
            _ ≤ (n : ℝ) * (Real.sqrt m / (2 * (n : ℝ))) :=
                mul_le_mul_of_nonneg_left hδm hn_pos.le
            _ = Real.sqrt m / 2 := by field_simp [hn_pos.ne']
        have hlt2 : ((k : ℝ) * δ) ^ 2 < (Real.sqrt m / 2) ^ 2 := by
          nlinarith [mul_nonneg hk0 hδ_pos.le, Real.sqrt_nonneg m]
        have hsq_m : (Real.sqrt m / 2) ^ 2 = m / 4 := by
          rw [div_pow, Real.sq_sqrt hm.le]; norm_num
        linarith
      have hSpk := hS_zero pk hpk_norm
      have hsum_eq : ∑ a : Fin n, ω a ^ (k : ℕ) * c a = S pk := by
        dsimp only [S]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_comm]
        congr 1
        have hdot : ∑ j : Fin d.toNat, pk j * (y₀ a).1 j = (k : ℝ) * (δ * t a) := by
          rw [Finset.sum_eq_single j₀]
          · change (if j₀ = j₀ then (k : ℝ) * δ else 0) * (if j₀ = j₀ then t a else 0) = _
            simp [mul_assoc]
          · intro j _ hne
            change (if j = j₀ then (k : ℝ) * δ else 0) * (if j = j₀ then t a else 0) = 0
            simp [hne]
          · intro h
            exact absurd (Finset.mem_univ j₀) h
        rw [hdot]
        dsimp only [ω]
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hsum_eq, hSpk]
    have hdet_ne : ((Matrix.vandermonde ω)ᵀ).det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr fun b hb => ?_
      have hne : b ≠ a := ne_of_gt (Finset.mem_Ioi.mp hb)
      exact sub_ne_zero.mpr (fun heq => hne (hω_inj heq))
    have hc0 : c = 0 := by
      have hinv := Matrix.nonsing_inv_mul (Matrix.vandermonde ω)ᵀ (isUnit_iff_ne_zero.mpr hdet_ne)
      calc c = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ c := (Matrix.one_mulVec c).symm
        _ = (((Matrix.vandermonde ω)ᵀ)⁻¹ * (Matrix.vandermonde ω)ᵀ) *ᵥ c := by rw [hinv]
        _ = ((Matrix.vandermonde ω)ᵀ)⁻¹ *ᵥ ((Matrix.vandermonde ω)ᵀ *ᵥ c) := by
            simp [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hVm_mul, Matrix.mulVec_zero]
    exact hc_ne hc0
  exact hKy₀_pos

private lemma palmKernel_det_integral_pos (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (n : ℕ) (hn : 1 ≤ n) :
    0 < ∫ y : Fin n → Cube d.toNat ℓ,
      (Matrix.of fun a b : Fin n => palmKernel d (y a).1 (y b).1).det.re
      ∂(Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ) := by
  haveI : IsFiniteMeasure (cubeMeasure d.toNat ℓ) := isFiniteMeasure_cubeMeasure d.toNat hℓ.le
  haveI : BorelSpace (Cube d.toNat ℓ) := borelSpace_cube d.toNat ℓ
  haveI : SecondCountableTopology (Cube d.toNat ℓ) := secondCountableTopology_cube d.toNat ℓ
  have hd_pos : 0 < d.toNat := by cases d <;> simp [Dim.toNat]
  let j₀ : Fin d.toNat := ⟨0, hd_pos⟩
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  let t : Fin n → ℝ := fun a => ((a.succ : ℕ) : ℝ) * (ℓ / (4 * ((n + 1 : ℕ) : ℝ)))
  have ht_bd : ∀ a : Fin n, 0 ≤ t a ∧ t a ≤ ℓ / 4 := by
    intro a
    dsimp only [t]
    constructor
    · positivity
    · have ha : ((a.succ : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast le_of_lt a.succ.2
      calc ((a.succ : ℕ) : ℝ) * (ℓ / (4 * ((n + 1 : ℕ) : ℝ)))
          ≤ ((n + 1 : ℕ) : ℝ) * (ℓ / (4 * ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right ha (by positivity)
        _ = ℓ / 4 := by field_simp [hn1_pos.ne']
  let y₀ : Fin n → Cube d.toNat ℓ := fun a =>
    ⟨fun j => if j = j₀ then t a else 0, fun j => by
      dsimp only
      split_ifs
      · rw [abs_of_nonneg (ht_bd a).1]; linarith [(ht_bd a).2]
      · rw [abs_zero]; linarith⟩
  let K : (Fin n → Cube d.toNat ℓ) → Matrix (Fin n) (Fin n) ℂ := fun y =>
    Matrix.of fun a b : Fin n => palmKernel d (y a).1 (y b).1
  have hKy₀_pos : 0 < (K y₀).det.re := by
    have haxis := fermiKernel_det_axis_pos d (kappaConst d) ℓ (kappaConst_pos d) hℓ (n + 1) (Nat.succ_pos n)
    have hcons : Fin.cons (α := fun _ => Fin d.toNat → ℝ) 0 (fun a => (y₀ a).1) =
        fun (k : Fin (n + 1)) (j : Fin d.toNat) =>
          if j = j₀ then (k : ℝ) * (ℓ / (4 * ((n + 1 : ℕ) : ℝ))) else 0 := by
      funext k j
      refine Fin.cases ?_ (fun a => ?_) k
      · simp
      · simp [y₀, t]
    have hschur := palmKernel_schur_det d n (fun a => (y₀ a).1)
    change 0 < (Matrix.of fun a b : Fin n => palmKernel d (y₀ a).1 (y₀ b).1).det.re
    rw [hschur, hcons]
    have hre : ((((rhoStarConst d : ℝ) : ℂ)⁻¹ *
        (Matrix.of fun a b : Fin (n + 1) =>
          fermiKernel d (kappaConst d)
            (fun j => (if j = j₀ then (a : ℝ) * (ℓ / (4 * ((n + 1 : ℕ) : ℝ))) else 0) -
              (if j = j₀ then (b : ℝ) * (ℓ / (4 * ((n + 1 : ℕ) : ℝ))) else 0))).det)).re =
        (rhoStarConst d)⁻¹ *
        (Matrix.of fun a b : Fin (n + 1) =>
          fermiKernel d (kappaConst d)
            (fun j => (if j = j₀ then (a : ℝ) * (ℓ / (4 * ((n + 1 : ℕ) : ℝ))) else 0) -
              (if j = j₀ then (b : ℝ) * (ℓ / (4 * ((n + 1 : ℕ) : ℝ))) else 0))).det.re := by
      rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre]
    exact mul_pos (inv_pos.mpr (rhoStarConst_pos d)) haxis
  set ν := Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ
  set c₀ : ℝ := (K y₀).det.re / 2
  have hc₀ : 0 < c₀ := by positivity
  have hcont_re : Continuous fun y : Fin n → Cube d.toNat ℓ => (K y).det.re :=
    Complex.continuous_re.comp (palmKernel_det_continuous d ℓ n)
  have hU_open : IsOpen {y : Fin n → Cube d.toNat ℓ | c₀ < (K y).det.re} :=
    isOpen_Ioi.preimage hcont_re
  have hy₀_U : y₀ ∈ {y : Fin n → Cube d.toNat ℓ | c₀ < (K y).det.re} := by
    change c₀ < (K y₀).det.re
    dsimp only [c₀]; linarith
  have hmem_pi : {y : Fin n → Cube d.toNat ℓ | c₀ < (K y).det.re} ∈ Filter.pi fun a => 𝓝 (y₀ a) := by
    rw [← nhds_pi]
    exact hU_open.mem_nhds hy₀_U
  obtain ⟨I, _, U, hU_nhds, hU_sub⟩ := Filter.mem_pi.mp hmem_pi
  have hbox : ∀ a : Fin n, ∃ r : ℝ, 0 < r ∧ r ≤ ℓ / 8 ∧
      (Subtype.val ⁻¹' (Set.univ.pi fun j : Fin d.toNat =>
        Set.Icc ((y₀ a).1 j - r / 2) ((y₀ a).1 j + r / 2)) : Set (Cube d.toNat ℓ)) ⊆ U a := by
    intro a
    have hUa : U a ∈ Filter.comap (Subtype.val : Cube d.toNat ℓ → Fin d.toNat → ℝ) (𝓝 (y₀ a).1) := by
      have hnh : 𝓝 (y₀ a) =
          Filter.comap (Subtype.val : Cube d.toNat ℓ → Fin d.toNat → ℝ) (𝓝 (y₀ a).1) :=
        nhds_induced (Subtype.val : Cube d.toNat ℓ → Fin d.toNat → ℝ) (y₀ a)
      rw [← hnh]
      exact hU_nhds a
    obtain ⟨V, hV_nhds, hV_sub⟩ := Filter.mem_comap.mp hUa
    obtain ⟨r₀, hr₀, hball_sub⟩ := Metric.mem_nhds_iff.mp hV_nhds
    set r : ℝ := min r₀ (ℓ / 8)
    have hr_pos : 0 < r := lt_min hr₀ (by positivity)
    refine ⟨r, hr_pos, min_le_right _ _, fun x hx => hV_sub (hball_sub ?_)⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hr₀]
    intro j
    have hxj := hx j (Set.mem_univ j)
    rw [Real.dist_eq, abs_lt]
    have hr_le : r ≤ r₀ := min_le_left _ _
    constructor <;> linarith [hxj.1, hxj.2]
  choose r hr_pos hr_le hB_sub using hbox
  let B : Fin n → Set (Fin d.toNat → ℝ) := fun a =>
    Set.univ.pi fun j : Fin d.toNat => Set.Icc ((y₀ a).1 j - r a / 2) ((y₀ a).1 j + r a / 2)
  let E : Set (Fin n → Cube d.toNat ℓ) := Set.univ.pi fun a => Subtype.val ⁻¹' (B a)
  have hE_meas : MeasurableSet E :=
    MeasurableSet.univ_pi fun a =>
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage
        (cube_val_continuous d.toNat ℓ).measurable
  have hE_sub : E ⊆ {y : Fin n → Cube d.toNat ℓ | c₀ < (K y).det.re} := by
    intro y hy
    refine hU_sub fun a _ => hB_sub a (hy a (Set.mem_univ a))
  have hB_cube : ∀ a : Fin n, B a ⊆ {x : Fin d.toNat → ℝ | ∀ j, |x j| ≤ ℓ / 2} := by
    intro a x hx j
    have hxj := hx j (Set.mem_univ j)
    have hy₀_bd : |(y₀ a).1 j| ≤ ℓ / 4 := by
      dsimp only [y₀]
      split_ifs
      · rw [abs_of_nonneg (ht_bd a).1]; exact (ht_bd a).2
      · simp; linarith
    have hyj := abs_le.mp hy₀_bd
    rw [abs_le]
    constructor <;> linarith [hxj.1, hxj.2, hr_le a]
  have hE_pos : 0 < ν E := by
    dsimp only [ν, E]
    rw [Measure.pi_pi]
    refine lt_of_le_of_ne zero_le (Ne.symm (Finset.prod_ne_zero_iff.mpr fun a _ => ?_))
    have hmeas_a : MeasurableSet (Subtype.val ⁻¹' B a : Set (Cube d.toNat ℓ)) :=
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage
        (cube_val_continuous d.toNat ℓ).measurable
    rw [cubeMeasure_apply _ hmeas_a]
    have himg : Subtype.val '' (Subtype.val ⁻¹' B a : Set (Cube d.toNat ℓ)) = B a := by
      ext x
      constructor
      · rintro ⟨⟨x', _⟩, hx', rfl⟩; exact hx'
      · intro hx; exact ⟨⟨x, hB_cube a hx⟩, hx, rfl⟩
    rw [himg]
    dsimp only [B]
    rw [MeasureTheory.volume_pi_pi]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    rw [Real.volume_Icc]
    have hlen : (y₀ a).1 j + r a / 2 - ((y₀ a).1 j - r a / 2) = r a := by ring
    rw [hlen]
    exact (ENNReal.ofReal_pos.mpr (hr_pos a)).ne'
  have hE_toReal_pos : 0 < (ν E).toReal := ENNReal.toReal_pos hE_pos.ne' (measure_ne_top ν E)
  set ρ₀ : ℝ := rhoStarConst d
  have hint_re : Integrable (fun y : Fin n → Cube d.toNat ℓ => (K y).det.re) ν :=
    (integrable_const (ρ₀ ^ n)).mono' hcont_re.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        have hbd := palmKernel_det_bounds d (fun a => (y a).1)
        rw [Real.norm_eq_abs, abs_of_nonneg hbd.1]
        exact le_trans (Complex.re_le_norm _) hbd.2.2)
  have hind_int : Integrable (E.indicator (fun _ => c₀)) ν :=
    (integrable_const c₀).indicator hE_meas
  have hle : ∫ y, E.indicator (fun _ => c₀) y ∂ν ≤ ∫ y, (K y).det.re ∂ν := by
    refine integral_mono hind_int hint_re fun y => ?_
    by_cases hy : y ∈ E
    · rw [Set.indicator_of_mem hy]
      exact (hE_sub hy).le
    · rw [Set.indicator_of_notMem hy]
      exact (palmKernel_det_bounds d (fun a => (y a).1)).1
  have hlhs : ∫ y, E.indicator (fun _ => c₀) y ∂ν = (ν E).toReal * c₀ := by
    rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul]
    rfl
  rw [hlhs] at hle
  linarith [mul_pos hE_toReal_pos hc₀]


private lemma power_series_tendsto_coeff
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (ha_sum : ∀ j, Summable (fun k => |a j k|))
    (ha_bound : ∀ j, ∑' k, |a j k| ≤ 1)
    (hb_sum : Summable (fun k => |b k|))
    (hb_bound : ∑' k, |b k| ≤ 1)
    (htend : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      Tendsto (fun j => ∑' k, z ^ k * a j k) atTop (𝓝 (∑' k, z ^ k * b k))) :
    ∀ k : ℕ, Tendsto (fun j => a j k) atTop (𝓝 (b k)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [Metric.tendsto_atTop]
    intro ε hε
    set z : ℝ := min 1 (ε / 6)
    have hz0 : 0 < z := lt_min zero_lt_one (by linarith)
    have hz1 : z ≤ 1 := min_le_left _ _
    have hz_eps : 2 * z ≤ ε / 3 := by
      have : z ≤ ε / 6 := min_le_right _ _
      linarith
    have hzk_pos : 0 < z ^ k := pow_pos hz0 k
    have h1 : ∀ᶠ j in atTop,
        |(∑' m : ℕ, z ^ m * a j m) - (∑' m : ℕ, z ^ m * b m)| < z ^ k * (ε / 3) := by
      have ht := (Metric.tendsto_atTop.mp (htend z hz0.le hz1)) (z ^ k * (ε / 3)) (by positivity)
      refine Filter.eventually_atTop.mpr ?_
      obtain ⟨J, hJ⟩ := ht
      exact ⟨J, fun j hj => by simpa [Real.dist_eq] using hJ j hj⟩
    have h2 : ∀ᶠ j in atTop,
        |∑ m ∈ Finset.range k, z ^ m * (a j m - b m)| < z ^ k * (ε / 3) := by
      have ht_sum : Tendsto (fun j => ∑ m ∈ Finset.range k, z ^ m * (a j m - b m)) atTop (𝓝 0) := by
        have hzero : (0 : ℝ) = ∑ m ∈ Finset.range k, z ^ m * (b m - b m) := by simp
        rw [hzero]
        refine tendsto_finset_sum (Finset.range k) fun m hm => ?_
        exact ((ih m (Finset.mem_range.mp hm)).sub tendsto_const_nhds).const_mul (z ^ m)
      have ht := (Metric.tendsto_atTop.mp ht_sum) (z ^ k * (ε / 3)) (by positivity)
      refine Filter.eventually_atTop.mpr ?_
      obtain ⟨J, hJ⟩ := ht
      exact ⟨J, fun j hj => by simpa [Real.dist_eq] using hJ j hj⟩
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (h1.and h2)
    refine ⟨J, fun j hj => ?_⟩
    rw [Real.dist_eq]
    have ⟨hj1, hj2⟩ := hJ j hj
    let d : ℕ → ℝ := fun m => a j m - b m
    have hd_abs : Summable (fun m => |d m|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
        (fun m => abs_sub _ _) ((ha_sum j).add hb_sum)
    have hd_sum_le : ∑' m, |d m| ≤ 2 := by
      calc ∑' m, |d m| ≤ ∑' m, (|a j m| + |b m|) :=
            Summable.tsum_le_tsum (fun m => abs_sub _ _) hd_abs ((ha_sum j).add hb_sum)
        _ = (∑' m, |a j m|) + ∑' m, |b m| := (ha_sum j).tsum_add hb_sum
        _ ≤ 1 + 1 := add_le_add (ha_bound j) hb_bound
        _ = 2 := by norm_num
    have hza : Summable (fun m => z ^ m * a j m) :=
      Summable.of_norm_bounded (ha_sum j) fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz0.le hz1)
    have hzb : Summable (fun m => z ^ m * b m) :=
      Summable.of_norm_bounded hb_sum fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz0.le hz1)
    have hzd : Summable (fun m => z ^ m * d m) :=
      Summable.of_norm_bounded hd_abs fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz0.le hz1)
    have hdiff_tsum : ∑' m, z ^ m * d m = (∑' m, z ^ m * a j m) - ∑' m, z ^ m * b m := by
      have heq : (fun m => z ^ m * d m) = fun m => z ^ m * a j m - z ^ m * b m := by
        funext m; dsimp only [d]; ring
      rw [heq, hza.tsum_sub hzb]
    have hsplit1 : ∑' m, z ^ m * d m =
        (∑ m ∈ Finset.range k, z ^ m * d m) + ∑' m, z ^ (m + k) * d (m + k) :=
      (hzd.sum_add_tsum_nat_add k).symm
    have hshift : Summable (fun m => z ^ (m + k) * d (m + k)) :=
      (summable_nat_add_iff k).mpr hzd
    have hsplit2 : ∑' m, z ^ (m + k) * d (m + k) =
        z ^ k * d k + ∑' m, z ^ (m + 1 + k) * d (m + 1 + k) := by
      simpa [zero_add] using hshift.tsum_eq_zero_add
    have hdk_eq : z ^ k * d k =
        ((∑' m, z ^ m * a j m) - ∑' m, z ^ m * b m) -
          (∑ m ∈ Finset.range k, z ^ m * d m) -
          ∑' m, z ^ (m + 1 + k) * d (m + 1 + k) := by
      linarith [hdiff_tsum, hsplit1, hsplit2]
    have htail_norm : Summable (fun m => ‖z ^ (m + 1 + k) * d (m + 1 + k)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
        (((summable_nat_add_iff (k + 1)).mpr hd_abs).mul_left (z ^ k * z))
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
      have hidx : m + 1 + k = m + (k + 1) := by omega
      have hpow : z ^ (m + 1 + k) = (z ^ k * z) * z ^ m := by
        rw [pow_add, pow_add, pow_one]; ring
      rw [hpow, hidx, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz0.le hz1)) (by positivity)
    have htail_le : |∑' m, z ^ (m + 1 + k) * d (m + 1 + k)| ≤ z ^ k * z * 2 := by
      calc |∑' m, z ^ (m + 1 + k) * d (m + 1 + k)|
          = ‖∑' m, z ^ (m + 1 + k) * d (m + 1 + k)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' m, ‖z ^ (m + 1 + k) * d (m + 1 + k)‖ := norm_tsum_le_tsum_norm htail_norm
        _ ≤ ∑' m, (z ^ k * z) * |d (m + (k + 1))| := by
            refine Summable.tsum_le_tsum (fun m => ?_) htail_norm
              (((summable_nat_add_iff (k + 1)).mpr hd_abs).mul_left (z ^ k * z))
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
            have hidx : m + 1 + k = m + (k + 1) := by omega
            have hpow : z ^ (m + 1 + k) = (z ^ k * z) * z ^ m := by
              rw [pow_add, pow_add, pow_one]; ring
            rw [hpow, hidx, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz0.le hz1)) (by positivity)
        _ = (z ^ k * z) * ∑' m, |d (m + (k + 1))| := tsum_mul_left
        _ ≤ (z ^ k * z) * ∑' m, |d m| := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← hd_abs.sum_add_tsum_nat_add (k + 1)]
            exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        _ ≤ (z ^ k * z) * 2 := mul_le_mul_of_nonneg_left hd_sum_le (by positivity)
    have hzk_dk : z ^ k * |d k| < z ^ k * ε := by
      have h1' : z ^ k * |d k| = |z ^ k * d k| := by rw [abs_mul, abs_of_pos hzk_pos]
      rw [h1', hdk_eq]
      have hj2' : |∑ m ∈ Finset.range k, z ^ m * d m| < z ^ k * (ε / 3) := hj2
      have htri1 := abs_sub ((∑' m, z ^ m * a j m) - ∑' m, z ^ m * b m -
        ∑ m ∈ Finset.range k, z ^ m * d m) (∑' m, z ^ (m + 1 + k) * d (m + 1 + k))
      have htri2 := abs_sub ((∑' m, z ^ m * a j m) - ∑' m, z ^ m * b m)
        (∑ m ∈ Finset.range k, z ^ m * d m)
      have h3' : z ^ k * z * 2 ≤ z ^ k * (ε / 3) := by
        calc z ^ k * z * 2 = z ^ k * (2 * z) := by ring
          _ ≤ z ^ k * (ε / 3) := mul_le_mul_of_nonneg_left hz_eps hzk_pos.le
      linarith
    exact lt_of_mul_lt_mul_left hzk_dk hzk_pos.le

/-- **Convergence in law on `PointConfig d ℓ` from convergence of all `n`-point factorial moments
with uniform factorial-moment growth bound.** -/
theorem tendsto_palm_of_factorialMoments (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (μs : ℕ → ProbabilityMeasure (PointConfig d.toNat ℓ))
    (μ : ProbabilityMeasure (PointConfig d.toNat ℓ))
    (hμ : IsPalmDeterminantalProcess d ℓ μ)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k n : ℕ), 1 ≤ n →
      ∫ ξ, (Nat.descFactorial ξ.1 n : ℝ) ∂(μs k : Measure (PointConfig d.toNat ℓ)) ≤ C ^ n)
    (hmom : ∀ (n : ℕ), 1 ≤ n → ∀ (φ : (Fin n → Cube d.toNat ℓ) → ℂ), Continuous φ →
      Tendsto (fun k => ∫ ξ, factorialSum φ ξ ∂(μs k : Measure (PointConfig d.toNat ℓ)))
        atTop (𝓝 (∫ ξ, factorialSum φ ξ ∂(μ : Measure (PointConfig d.toNat ℓ))))) :
    Tendsto μs atTop (𝓝 μ) := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := hbound
  set C_μ : ℝ := rhoStarConst d * ℓ ^ d.toNat
  set C : ℝ := max C₀ C_μ
  have hC_nn : 0 ≤ C := le_trans hC₀_nn (le_max_left _ _)
  have hC_ge0 : C₀ ≤ C := le_max_left _ _
  have hC_geμ : C_μ ≤ C := le_max_right _ _
  have hevent_int : ∀ n : ℕ, 1 ≤ n →
      ∃ K : ℕ, ∀ j ≥ K, Integrable (fun ξ => (Nat.descFactorial ξ.1 n : ℝ))
        (μs j : Measure (PointConfig d.toNat ℓ)) := by
    intro n hn
    have hpos_lim : 0 < (∫ ξ, factorialSum (fun _ : Fin n → Cube d.toNat ℓ => (1 : ℂ)) ξ
        ∂(μ : Measure (PointConfig d.toNat ℓ))).re := by
      haveI : IsFiniteMeasure (cubeMeasure d.toNat ℓ) := isFiniteMeasure_cubeMeasure d.toNat hℓ.le
      haveI : BorelSpace (Cube d.toNat ℓ) := borelSpace_cube d.toNat ℓ
      haveI : SecondCountableTopology (Cube d.toNat ℓ) := secondCountableTopology_cube d.toNat ℓ
      rw [(hμ n hn (fun _ => (1 : ℂ)) continuous_const).2]
      have hcont_det : Continuous fun y : Fin n → Cube d.toNat ℓ =>
          (Matrix.of fun a b : Fin n => palmKernel d (y a).1 (y b).1).det :=
        palmKernel_det_continuous d ℓ n
      have hint_det : Integrable (fun y : Fin n → Cube d.toNat ℓ =>
          (1 : ℂ) * (Matrix.of fun a b : Fin n => palmKernel d (y a).1 (y b).1).det)
          (Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ) := by
        simp only [one_mul]
        exact (integrable_const ((rhoStarConst d) ^ n)).mono'
          hcont_det.aestronglyMeasurable
          (Filter.Eventually.of_forall fun y => (palmKernel_det_bounds d (fun a => (y a).1)).2.2)
      have hre_det : (∫ y : Fin n → Cube d.toNat ℓ,
          (1 : ℂ) * (Matrix.of fun a b : Fin n => palmKernel d (y a).1 (y b).1).det
          ∂(Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ)).re =
          ∫ y : Fin n → Cube d.toNat ℓ,
            ((1 : ℂ) * (Matrix.of fun a b : Fin n => palmKernel d (y a).1 (y b).1).det).re
          ∂(Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ) :=
        (Complex.reCLM.integral_comp_comm hint_det).symm
      rw [hre_det]
      simpa using palmKernel_det_integral_pos d ℓ hℓ n hn
    have hre_tend : Tendsto (fun j => ∫ ξ, (Nat.descFactorial ξ.1 n : ℝ)
          ∂(μs j : Measure (PointConfig d.toNat ℓ)))
        atTop (𝓝 (∫ ξ, factorialSum (fun _ : Fin n → Cube d.toNat ℓ => (1 : ℂ)) ξ
          ∂(μ : Measure (PointConfig d.toNat ℓ))).re) := by
      have h1 := (Complex.continuous_re.tendsto _).comp (hmom n hn (fun _ => (1 : ℂ)) continuous_const)
      refine h1.congr fun j => ?_
      change (∫ ξ, factorialSum (fun _ : Fin n → Cube d.toNat ℓ => (1 : ℂ)) ξ
        ∂(μs j : Measure (PointConfig d.toNat ℓ))).re = _
      simp_rw [factorialSum_one_eq_descFactorial, complex_integral_ofReal, Complex.ofReal_re]
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      (hre_tend.eventually (Ioi_mem_nhds hpos_lim))
    refine ⟨K, fun j hj => ?_⟩
    by_contra hnot
    have h0 : ∫ ξ, (Nat.descFactorial ξ.1 n : ℝ) ∂(μs j : Measure (PointConfig d.toNat ℓ)) = 0 :=
      integral_undef hnot
    linarith [hK j hj]
  have hevent_int_upto : ∀ N : ℕ, ∃ K : ℕ, ∀ j ≥ K, ∀ n : ℕ, 1 ≤ n → n ≤ N →
      Integrable (fun ξ => (Nat.descFactorial ξ.1 n : ℝ))
        (μs j : Measure (PointConfig d.toNat ℓ)) := by
    intro N
    induction N with
    | zero => exact ⟨0, fun _ _ n hn1 hn0 => by omega⟩
    | succ N ih =>
      obtain ⟨K1, hK1⟩ := ih
      obtain ⟨K2, hK2⟩ := hevent_int (N + 1) (Nat.succ_pos N)
      refine ⟨max K1 K2, fun j hj n hn1 hnle => ?_⟩
      by_cases hne : n = N + 1
      · subst hne; exact hK2 j (le_trans (le_max_right _ _) hj)
      · exact hK1 j (le_trans (le_max_left _ _) hj) n hn1 (by omega)
  have hgen_tend : ∀ (z : ℝ), 0 ≤ z → z ≤ 1 →
      ∀ (f : Cube d.toNat ℓ → ℝ), Continuous f → (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
      Tendsto (fun j => ∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μs j : Measure (PointConfig d.toNat ℓ)))
        atTop (𝓝 (∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ : Measure (PointConfig d.toNat ℓ)))) := by
    intro z hz0 hz1 f hf hbd
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont_lhs : Continuous fun ξ : PointConfig d.toNat ℓ => z ^ ξ.1 * prodSym f ξ.2 := by
      rw [continuous_sigma_iff]; intro k; dsimp only; exact continuous_const.mul (prodSym_continuous hf)
    have hbd_lhs : ∀ ξ : PointConfig d.toNat ℓ, |z ^ ξ.1 * prodSym f ξ.2| ≤ 1 := by
      intro ⟨k, q⟩
      refine Quotient.inductionOn q fun x => ?_
      change |z ^ k * ∏ i : Fin k, f (x i)| ≤ 1
      rw [abs_mul, abs_pow, abs_of_nonneg hz0,
        abs_of_nonneg (Finset.prod_nonneg fun i _ => (hbd (x i)).1)]
      exact mul_le_one₀ (pow_le_one₀ hz0 hz1)
        (Finset.prod_nonneg fun i _ => (hbd (x i)).1)
        (finset_prod_le_one_of_nonneg _ (fun i _ => (hbd (x i)).1) (fun i _ => (hbd (x i)).2))
    have hint_lhs : ∀ ν : ProbabilityMeasure (PointConfig d.toNat ℓ),
        Integrable (fun ξ => z ^ ξ.1 * prodSym f ξ.2)
          (ν : Measure (PointConfig d.toNat ℓ)) := fun ν =>
      (integrable_const (1 : ℝ)).mono' hcont_lhs.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hbd_lhs ξ)
    let φ : ∀ n : ℕ, (Fin n → Cube d.toNat ℓ) → ℂ :=
      fun n y => ∏ a : Fin n, ((z * f (y a) - 1 : ℝ) : ℂ)
    have hφ_cont : ∀ n : ℕ, Continuous (φ n) := fun n =>
      continuous_finset_prod Finset.univ fun a _ =>
        Complex.continuous_ofReal.comp
          ((continuous_const.mul (hf.comp (continuous_apply a))).sub continuous_const)
    have hφ_bd : ∀ (n : ℕ) (y : Fin n → Cube d.toNat ℓ), ‖φ n y‖ ≤ 1 := fun n y => by
      dsimp only [φ]
      rw [norm_prod]
      refine finset_prod_le_one_of_nonneg _ (fun a _ => norm_nonneg _) fun a _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      have h1 := hbd (y a)
      constructor <;> nlinarith
    have hfac_bd : ∀ (n : ℕ) (ξ : PointConfig d.toNat ℓ),
        ‖factorialSum (φ n) ξ‖ ≤ (Nat.descFactorial ξ.1 n : ℝ) := fun n ⟨k, q⟩ =>
      Quotient.inductionOn q fun x => by
        change ‖∑ g : Fin n ↪ Fin k, φ n (x ∘ g)‖ ≤ (Nat.descFactorial k n : ℝ)
        calc ‖∑ g : Fin n ↪ Fin k, φ n (x ∘ g)‖
            ≤ ∑ g : Fin n ↪ Fin k, ‖φ n (x ∘ g)‖ := norm_sum_le _ _
          _ ≤ ∑ _g : Fin n ↪ Fin k, (1 : ℝ) := Finset.sum_le_sum fun g _ => hφ_bd n (x ∘ g)
          _ = (Nat.descFactorial k n : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_pow_div_factorial_zero C hC_nn).eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 3 by linarith)))
    set N : ℕ := max 1 N₀
    have hN1 : 1 ≤ N := le_max_left _ _
    have hN_eps : C ^ N / (N.factorial : ℝ) < ε / 3 := hN₀ N (le_max_right _ _)
    obtain ⟨K₁, hK₁⟩ := hevent_int_upto N
    have happrox_gen : ∀ (ν : ProbabilityMeasure (PointConfig d.toNat ℓ)),
        (∀ n : ℕ, 1 ≤ n → n ≤ N → Integrable (fun ξ => (Nat.descFactorial ξ.1 n : ℝ))
          (ν : Measure (PointConfig d.toNat ℓ))) →
        ∫ ξ, (Nat.descFactorial ξ.1 N : ℝ) ∂(ν : Measure (PointConfig d.toNat ℓ)) ≤ C ^ N →
        |∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(ν : Measure (PointConfig d.toNat ℓ)) -
          ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
            (∫ ξ, factorialSum (φ n) ξ ∂(ν : Measure (PointConfig d.toNat ℓ))).re| ≤
          C ^ N / (N.factorial : ℝ) := by
      intro ν hν_int hν_bd
      have hint_phi : ∀ n ∈ Finset.range N,
          Integrable (factorialSum (φ n)) (ν : Measure (PointConfig d.toNat ℓ)) := by
        intro n hn
        cases n with
        | zero =>
          have h0 : factorialSum (φ 0) = fun _ => (1 : ℂ) := by
            funext ⟨k, q⟩
            refine Quotient.inductionOn q fun x => ?_
            change (∑ _g : Fin 0 ↪ Fin k, (1 : ℂ)) = 1
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
            simp
          rw [h0]
          exact integrable_const 1
        | succ n' =>
          have hle : n' + 1 ≤ N := le_of_lt (Finset.mem_range.mp hn)
          exact (hν_int (n' + 1) (Nat.succ_pos n') hle).mono'
            (factorialSum_continuous (φ (n' + 1)) (hφ_cont (n' + 1))).aestronglyMeasurable
            (Filter.Eventually.of_forall fun ξ => hfac_bd (n' + 1) ξ)
      have hint_term : ∀ n ∈ Finset.range N,
          Integrable (fun ξ => (n.factorial : ℝ)⁻¹ * (factorialSum (φ n) ξ).re)
            (ν : Measure (PointConfig d.toNat ℓ)) :=
        fun n hn => (Complex.reCLM.integrable_comp (hint_phi n hn)).const_mul _
      have hint_sum : Integrable (fun ξ => ∑ n ∈ Finset.range N,
          (n.factorial : ℝ)⁻¹ * (factorialSum (φ n) ξ).re)
            (ν : Measure (PointConfig d.toNat ℓ)) :=
        integrable_finset_sum _ hint_term
      have hsub_int : ∫ ξ, (z ^ ξ.1 * prodSym f ξ.2 -
          ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ * (factorialSum (φ n) ξ).re)
            ∂(ν : Measure (PointConfig d.toNat ℓ)) =
          ∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(ν : Measure (PointConfig d.toNat ℓ)) -
            ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
              (∫ ξ, factorialSum (φ n) ξ ∂(ν : Measure (PointConfig d.toNat ℓ))).re := by
        rw [integral_sub (hint_lhs ν) hint_sum, integral_finset_sum _ hint_term]
        congr 1
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [integral_const_mul]
        congr 1
        exact Complex.reCLM.integral_comp_comm (hint_phi n hn)
      rw [← hsub_int, ← Real.norm_eq_abs]
      calc ‖∫ ξ, (z ^ ξ.1 * prodSym f ξ.2 -
              ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ * (factorialSum (φ n) ξ).re)
                ∂(ν : Measure (PointConfig d.toNat ℓ))‖
          ≤ ∫ ξ, ‖z ^ ξ.1 * prodSym f ξ.2 -
              ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ * (factorialSum (φ n) ξ).re‖
                ∂(ν : Measure (PointConfig d.toNat ℓ)) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ξ, (N.factorial : ℝ)⁻¹ * (Nat.descFactorial ξ.1 N : ℝ)
              ∂(ν : Measure (PointConfig d.toNat ℓ)) :=
            integral_mono ((hint_lhs ν).sub hint_sum).norm
              ((hν_int N hN1 le_rfl).const_mul _) fun ξ => by
                rw [Real.norm_eq_abs]
                exact abs_prod_sub_factorialSum_le z hz0 hz1 f hbd N ξ
        _ = (N.factorial : ℝ)⁻¹ * ∫ ξ, (Nat.descFactorial ξ.1 N : ℝ)
              ∂(ν : Measure (PointConfig d.toNat ℓ)) :=
            integral_const_mul _ _
        _ ≤ (N.factorial : ℝ)⁻¹ * C ^ N := mul_le_mul_of_nonneg_left hν_bd (by positivity)
        _ = C ^ N / (N.factorial : ℝ) := by rw [div_eq_inv_mul]
    have hsum_tend : Tendsto (fun j => ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
          (∫ ξ, factorialSum (φ n) ξ ∂(μs j : Measure (PointConfig d.toNat ℓ))).re)
        atTop (𝓝 (∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
          (∫ ξ, factorialSum (φ n) ξ ∂(μ : Measure (PointConfig d.toNat ℓ))).re)) := by
      refine tendsto_finset_sum (Finset.range N) fun n _ => ?_
      refine Tendsto.const_mul _ ?_
      cases n with
      | zero =>
        have h0 : ∀ ν : ProbabilityMeasure (PointConfig d.toNat ℓ),
            (∫ ξ, factorialSum (φ 0) ξ ∂(ν : Measure (PointConfig d.toNat ℓ))).re = 1 := fun ν => by
          have hc : factorialSum (φ 0) = fun _ => (1 : ℂ) := by
            funext ⟨k, q⟩
            refine Quotient.inductionOn q fun x => ?_
            change (∑ _g : Fin 0 ↪ Fin k, (1 : ℂ)) = 1
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
            simp
          rw [hc, integral_const,
            show ((ν : Measure (PointConfig d.toNat ℓ)).real Set.univ) =
              ((ν : Measure (PointConfig d.toNat ℓ)) Set.univ).toReal from rfl,
            measure_univ]
          simp
        simp_rw [h0]
        exact tendsto_const_nhds
      | succ n' =>
        exact (Complex.continuous_re.tendsto _).comp
          (hmom (n' + 1) (Nat.succ_pos n') (φ (n' + 1)) (hφ_cont (n' + 1)))
    obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hsum_tend) (ε / 3) (by linarith)
    refine ⟨max K₁ K₂, fun j hj => ?_⟩
    rw [Real.dist_eq]
    have hj1 : |∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μs j : Measure (PointConfig d.toNat ℓ)) -
        ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
          (∫ ξ, factorialSum (φ n) ξ ∂(μs j : Measure (PointConfig d.toNat ℓ))).re| ≤
        C ^ N / (N.factorial : ℝ) :=
      happrox_gen (μs j) (hK₁ j (le_trans (le_max_left _ _) hj))
        (le_trans (hC₀ j N hN1) (pow_le_pow_left₀ hC₀_nn hC_ge0 N))
    have hjμ : |∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ : Measure (PointConfig d.toNat ℓ)) -
        ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
          (∫ ξ, factorialSum (φ n) ξ ∂(μ : Measure (PointConfig d.toNat ℓ))).re| ≤
        C ^ N / (N.factorial : ℝ) :=
      happrox_gen μ (fun n hn _ => (palm_descFactorial_bound d ℓ hℓ.le μ hμ n hn).1)
        (le_trans (palm_descFactorial_bound d ℓ hℓ.le μ hμ N hN1).2
          (pow_le_pow_left₀ (mul_nonneg ((rhoStarConst_pos d).le) (pow_nonneg hℓ.le d.toNat))
            hC_geμ N))
    have hjs := hK₂ j (le_trans (le_max_right _ _) hj)
    rw [Real.dist_eq] at hjs
    have htri1 := abs_sub_le
      (∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μs j : Measure (PointConfig d.toNat ℓ)))
      (∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
        (∫ ξ, factorialSum (φ n) ξ ∂(μs j : Measure (PointConfig d.toNat ℓ))).re)
      (∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ : Measure (PointConfig d.toNat ℓ)))
    have htri2 := abs_sub_le
      (∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
        (∫ ξ, factorialSum (φ n) ξ ∂(μs j : Measure (PointConfig d.toNat ℓ))).re)
      (∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
        (∫ ξ, factorialSum (φ n) ξ ∂(μ : Measure (PointConfig d.toNat ℓ))).re)
      (∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ : Measure (PointConfig d.toNat ℓ)))
    rw [abs_sub_comm (∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
      (∫ ξ, factorialSum (φ n) ξ ∂(μ : Measure (PointConfig d.toNat ℓ))).re)] at htri2
    linarith
  have hslice_prod_tend : ∀ (k : ℕ) (f : Cube d.toNat ℓ → ℝ), Continuous f → (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
      Tendsto (fun j => ∫ ξ in sliceSet d.toNat ℓ k, prodSym f ξ.2
          ∂(μs j : Measure (PointConfig d.toNat ℓ)))
        atTop (𝓝 (∫ ξ in sliceSet d.toNat ℓ k, prodSym f ξ.2
          ∂(μ : Measure (PointConfig d.toNat ℓ)))) := by
    intro k f hf hbd
    have hcont_prod : Continuous fun ξ : PointConfig d.toNat ℓ => prodSym f ξ.2 := by
      rw [continuous_sigma_iff]; intro n; dsimp only; exact prodSym_continuous hf
    have hbd_prod : ∀ ξ : PointConfig d.toNat ℓ, |prodSym f ξ.2| ≤ 1 := fun ⟨n, q⟩ =>
      Quotient.inductionOn q fun x => by
        change |∏ i : Fin n, f (x i)| ≤ 1
        rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (hbd (x i)).1)]
        exact finset_prod_le_one_of_nonneg _ (fun i _ => (hbd (x i)).1) (fun i _ => (hbd (x i)).2)
    let a : ℕ → ℕ → ℝ := fun j n =>
      ∫ ξ in sliceSet d.toNat ℓ n, prodSym f ξ.2 ∂(μs j : Measure (PointConfig d.toNat ℓ))
    let b : ℕ → ℝ := fun n =>
      ∫ ξ in sliceSet d.toNat ℓ n, prodSym f ξ.2 ∂(μ : Measure (PointConfig d.toNat ℓ))
    have ha_props : ∀ j, Summable (fun n => |a j n|) ∧ (∑' n, |a j n|) ≤ 1 := fun j => by
      have hs := integral_eq_tsum_sliceSet (μs j : Measure (PointConfig d.toNat ℓ))
        (fun ξ => prodSym f ξ.2) hcont_prod.aestronglyMeasurable zero_le_one hbd_prod
      exact ⟨hs.1, by simpa [measure_univ] using hs.2.1⟩
    have hb_props : Summable (fun n => |b n|) ∧ (∑' n, |b n|) ≤ 1 := by
      have hs := integral_eq_tsum_sliceSet (μ : Measure (PointConfig d.toNat ℓ))
        (fun ξ => prodSym f ξ.2) hcont_prod.aestronglyMeasurable zero_le_one hbd_prod
      exact ⟨hs.1, by simpa [measure_univ] using hs.2.1⟩
    have hps_tend : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
        Tendsto (fun j => ∑' n, z ^ n * a j n) atTop (𝓝 (∑' n, z ^ n * b n)) := by
      intro z hz0 hz1
      have hcont_z : Continuous fun ξ : PointConfig d.toNat ℓ => z ^ ξ.1 * prodSym f ξ.2 := by
        rw [continuous_sigma_iff]; intro n; dsimp only; exact continuous_const.mul (prodSym_continuous hf)
      have hbd_z : ∀ ξ : PointConfig d.toNat ℓ, |z ^ ξ.1 * prodSym f ξ.2| ≤ 1 := fun ξ => by
        rw [abs_mul, abs_pow, abs_of_nonneg hz0]
        exact mul_le_one₀ (pow_le_one₀ hz0 hz1) (abs_nonneg _) (hbd_prod ξ)
      have hpull : ∀ (ν : ProbabilityMeasure (PointConfig d.toNat ℓ)),
          ∑' n, z ^ n * ∫ ξ in sliceSet d.toNat ℓ n, prodSym f ξ.2
            ∂(ν : Measure (PointConfig d.toNat ℓ)) =
          ∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(ν : Measure (PointConfig d.toNat ℓ)) := fun ν => by
        have ht := (integral_eq_tsum_sliceSet (ν : Measure (PointConfig d.toNat ℓ))
          (fun ξ => z ^ ξ.1 * prodSym f ξ.2) hcont_z.aestronglyMeasurable zero_le_one hbd_z).2.2
        rw [ht]
        congr 1
        funext n
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (isClopen_sliceSet d.toNat ℓ n).1.measurableSet fun ξ hξ => ?_
        congr 1
        exact congrArg (z ^ ·) hξ.symm
      simp_rw [a, b, hpull]
      exact hgen_tend z hz0 hz1 f hf hbd
    exact power_series_tendsto_coeff a b (fun j => (ha_props j).1) (fun j => (ha_props j).2)
      hb_props.1 hb_props.2 hps_tend k
  have hslice_all_tend : ∀ (k : ℕ) (F : PointConfig d.toNat ℓ →ᵇ ℝ),
      Tendsto (fun j => ∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μs j : Measure (PointConfig d.toNat ℓ)))
        atTop (𝓝 (∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ : Measure (PointConfig d.toNat ℓ)))) := by
    intro k F
    rw [Metric.tendsto_atTop]
    intro ε hε
    let g : C(Quotient (symSetoid (Cube d.toNat ℓ) k), ℝ) :=
      ⟨fun q => F ⟨k, q⟩, F.continuous.comp continuous_sigmaMk⟩
    obtain ⟨r, c, f, hf, hbd, happrox⟩ := exists_prodSym_lincomb_approx hℓ.le g (by linarith : 0 < ε / 3)
    let P : PointConfig d.toNat ℓ → ℝ := fun ξ => ∑ i : Fin r, c i * prodSym (f i) ξ.2
    have hP_lin : ∀ ν : ProbabilityMeasure (PointConfig d.toNat ℓ),
        ∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(ν : Measure (PointConfig d.toNat ℓ)) =
        ∑ i : Fin r, c i *
          ∫ ξ in sliceSet d.toNat ℓ k, prodSym (f i) ξ.2 ∂(ν : Measure (PointConfig d.toNat ℓ)) := by
      intro ν
      dsimp only [P]
      have hint_i : ∀ i : Fin r,
          Integrable (fun ξ => c i * prodSym (f i) ξ.2)
            ((ν : Measure (PointConfig d.toNat ℓ)).restrict (sliceSet d.toNat ℓ k)) := fun i => by
        have hcont_i : Continuous fun ξ : PointConfig d.toNat ℓ => prodSym (f i) ξ.2 := by
          rw [continuous_sigma_iff]; intro n; dsimp only; exact prodSym_continuous (hf i)
        have hbd_i : ∀ ξ : PointConfig d.toNat ℓ, |prodSym (f i) ξ.2| ≤ 1 := fun ⟨n, q⟩ =>
          Quotient.inductionOn q fun x => by
            change |∏ a : Fin n, f i (x a)| ≤ 1
            rw [abs_of_nonneg (Finset.prod_nonneg fun a _ => (hbd i (x a)).1)]
            exact finset_prod_le_one_of_nonneg _
              (fun a _ => (hbd i (x a)).1) (fun a _ => (hbd i (x a)).2)
        exact (((integrable_const (1 : ℝ)).mono' hcont_i.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hbd_i ξ)).const_mul
          (c i)).integrableOn
      rw [integral_finset_sum Finset.univ fun i _ => hint_i i]
      refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    have hP_int : ∀ ν : ProbabilityMeasure (PointConfig d.toNat ℓ),
        Integrable P ((ν : Measure (PointConfig d.toNat ℓ)).restrict (sliceSet d.toNat ℓ k)) := fun ν => by
      refine integrable_finset_sum Finset.univ fun i _ => ?_
      have hcont_i : Continuous fun ξ : PointConfig d.toNat ℓ => prodSym (f i) ξ.2 := by
        rw [continuous_sigma_iff]; intro n; dsimp only; exact prodSym_continuous (hf i)
      have hbd_i : ∀ ξ : PointConfig d.toNat ℓ, |prodSym (f i) ξ.2| ≤ 1 := fun ⟨n, q⟩ =>
        Quotient.inductionOn q fun x => by
          change |∏ a : Fin n, f i (x a)| ≤ 1
          rw [abs_of_nonneg (Finset.prod_nonneg fun a _ => (hbd i (x a)).1)]
          exact finset_prod_le_one_of_nonneg _
            (fun a _ => (hbd i (x a)).1) (fun a _ => (hbd i (x a)).2)
      exact (((integrable_const (1 : ℝ)).mono' hcont_i.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hbd_i ξ)).const_mul
        (c i)).integrableOn
    have herr : ∀ ν : ProbabilityMeasure (PointConfig d.toNat ℓ),
        |∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(ν : Measure (PointConfig d.toNat ℓ)) -
          ∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(ν : Measure (PointConfig d.toNat ℓ))| ≤ ε / 3 := by
      intro ν
      have hF_int : Integrable (fun ξ => F ξ)
          ((ν : Measure (PointConfig d.toNat ℓ)).restrict (sliceSet d.toNat ℓ k)) :=
        ((integrable_const ‖F‖).mono' F.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ => F.norm_coe_le_norm ξ)).integrableOn
      rw [← integral_sub hF_int (hP_int ν), ← Real.norm_eq_abs]
      have hle_ep : ∀ ξ ∈ sliceSet d.toNat ℓ k, ‖F ξ - P ξ‖ ≤ ε / 3 := by
        rintro ⟨n, q⟩ hn
        have hnk : n = k := hn
        subst hnk
        rw [Real.norm_eq_abs]
        exact (happrox q).le
      calc ‖∫ ξ in sliceSet d.toNat ℓ k, (F ξ - P ξ) ∂(ν : Measure (PointConfig d.toNat ℓ))‖
          ≤ ∫ ξ in sliceSet d.toNat ℓ k, ‖F ξ - P ξ‖ ∂(ν : Measure (PointConfig d.toNat ℓ)) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ξ in sliceSet d.toNat ℓ k, (ε / 3) ∂(ν : Measure (PointConfig d.toNat ℓ)) :=
            integral_mono_ae (hF_int.sub (hP_int ν)).norm (integrable_const (ε / 3))
              ((ae_restrict_iff' (isClopen_sliceSet d.toNat ℓ k).1.measurableSet).mpr
                (Filter.Eventually.of_forall hle_ep))
        _ = ((ν : Measure (PointConfig d.toNat ℓ)) (sliceSet d.toNat ℓ k)).toReal * (ε / 3) := by
            rw [setIntegral_const, smul_eq_mul]; rfl
        _ ≤ 1 * (ε / 3) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            have hle1 : ((ν : Measure (PointConfig d.toNat ℓ)) (sliceSet d.toNat ℓ k)).toReal ≤
                ((ν : Measure (PointConfig d.toNat ℓ)) Set.univ).toReal :=
              ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
            simpa [measure_univ] using hle1
        _ = ε / 3 := one_mul _
    have hP_tend : Tendsto (fun j => ∫ ξ in sliceSet d.toNat ℓ k, P ξ
          ∂(μs j : Measure (PointConfig d.toNat ℓ)))
        atTop (𝓝 (∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(μ : Measure (PointConfig d.toNat ℓ)))) := by
      simp_rw [hP_lin]
      exact tendsto_finset_sum Finset.univ fun i _ =>
        (hslice_prod_tend k (f i) (hf i) (hbd i)).const_mul (c i)
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hP_tend) (ε / 3) (by linarith)
    refine ⟨J, fun j hj => ?_⟩
    rw [Real.dist_eq]
    have hPj := hJ j hj
    rw [Real.dist_eq] at hPj
    have htri1 := abs_sub_le
      (∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μs j : Measure (PointConfig d.toNat ℓ)))
      (∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(μs j : Measure (PointConfig d.toNat ℓ)))
      (∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ : Measure (PointConfig d.toNat ℓ)))
    have htri2 := abs_sub_le
      (∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(μs j : Measure (PointConfig d.toNat ℓ)))
      (∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(μ : Measure (PointConfig d.toNat ℓ)))
      (∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ : Measure (PointConfig d.toNat ℓ)))
    rw [abs_sub_comm (∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(μ : Measure (PointConfig d.toNat ℓ)))] at htri2
    linarith [herr (μs j), herr μ, hPj, htri1, htri2]
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro F
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := hevent_int 1 le_rfl
  set M : ℕ := Nat.ceil (3 * (‖F‖ + 1) * (C + 1) / ε) + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_eps : ‖F‖ * (C / (M : ℝ)) < ε / 3 := by
    have h1 : 3 * (‖F‖ + 1) * (C + 1) / ε < (M : ℝ) := by
      have := Nat.le_ceil (3 * (‖F‖ + 1) * (C + 1) / ε)
      dsimp only [M]; push_cast; linarith
    have h2 : 3 * (‖F‖ + 1) * (C + 1) < (M : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    have h3 : ‖F‖ * C < (‖F‖ + 1) * (C + 1) := by nlinarith [norm_nonneg F, hC_nn]
    rw [mul_div_assoc', div_lt_iff₀ hM_pos]
    nlinarith
  have htail_bound : ∀ (ν : ProbabilityMeasure (PointConfig d.toNat ℓ)),
      Integrable (fun ξ => (Nat.descFactorial ξ.1 1 : ℝ)) (ν : Measure (PointConfig d.toNat ℓ)) →
      ∫ ξ, (Nat.descFactorial ξ.1 1 : ℝ) ∂(ν : Measure (PointConfig d.toNat ℓ)) ≤ C →
      |∫ ξ, F ξ ∂(ν : Measure (PointConfig d.toNat ℓ)) -
        ∑ k ∈ Finset.range M, ∫ ξ in sliceSet d.toNat ℓ k, F ξ
          ∂(ν : Measure (PointConfig d.toNat ℓ))| ≤
        ‖F‖ * (C / (M : ℝ)) := by
    intro ν hν_int hν_bd
    have hF_int : Integrable (fun ξ => F ξ) (ν : Measure (PointConfig d.toNat ℓ)) :=
      (integrable_const ‖F‖).mono' F.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => F.norm_coe_le_norm ξ)
    have htail_set : MeasurableSet {ξ : PointConfig d.toNat ℓ | M ≤ ξ.1} := by
      have hcont : Continuous (Sigma.fst : PointConfig d.toNat ℓ → ℕ) :=
        continuous_sigma_iff.mpr fun _ => continuous_const
      exact ((isClopen_discrete {k : ℕ | M ≤ k}).preimage hcont).1.measurableSet
    have hdecomp : ∫ ξ, F ξ ∂(ν : Measure (PointConfig d.toNat ℓ)) -
        ∑ k ∈ Finset.range M, ∫ ξ in sliceSet d.toNat ℓ k, F ξ
          ∂(ν : Measure (PointConfig d.toNat ℓ)) =
        ∫ ξ, ({ξ : PointConfig d.toNat ℓ | M ≤ ξ.1}).indicator (fun ξ => F ξ) ξ
          ∂(ν : Measure (PointConfig d.toNat ℓ)) := by
      have hsum_eq : ∑ k ∈ Finset.range M, ∫ ξ in sliceSet d.toNat ℓ k, F ξ
            ∂(ν : Measure (PointConfig d.toNat ℓ)) =
          ∫ ξ, (∑ k ∈ Finset.range M, (sliceSet d.toNat ℓ k).indicator (fun ξ => F ξ) ξ)
            ∂(ν : Measure (PointConfig d.toNat ℓ)) := by
        rw [integral_finset_sum _ fun k _ =>
          hF_int.indicator (isClopen_sliceSet d.toNat ℓ k).1.measurableSet]
        refine Finset.sum_congr rfl fun k _ =>
          (integral_indicator (isClopen_sliceSet d.toNat ℓ k).1.measurableSet).symm
      rw [hsum_eq, ← integral_sub hF_int
        (integrable_finset_sum _ fun k _ =>
          hF_int.indicator (isClopen_sliceSet d.toNat ℓ k).1.measurableSet)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      by_cases hlt : ξ.1 < M
      · have hnot : ξ ∉ {ξ : PointConfig d.toNat ℓ | M ≤ ξ.1} := by
          change ¬ M ≤ ξ.1; omega
        rw [Set.indicator_of_notMem hnot, Finset.sum_eq_single ξ.1]
        · rw [Set.indicator_of_mem (show ξ ∈ sliceSet d.toNat ℓ ξ.1 from rfl), sub_self]
        · intro k _ hne
          exact Set.indicator_of_notMem (show ξ ∉ sliceSet d.toNat ℓ k from fun h => hne h.symm) _
        · intro h
          exact absurd (Finset.mem_range.mpr hlt) h
      · have hmem : ξ ∈ {ξ : PointConfig d.toNat ℓ | M ≤ ξ.1} := by
          change M ≤ ξ.1; omega
        rw [Set.indicator_of_mem hmem]
        have hzero : ∑ k ∈ Finset.range M, (sliceSet d.toNat ℓ k).indicator (fun ξ => F ξ) ξ = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hklt := Finset.mem_range.mp hk
            exact Set.indicator_of_notMem (show ξ ∉ sliceSet d.toNat ℓ k from by change ξ.1 ≠ k; omega) _
        rw [hzero, sub_zero]
    rw [hdecomp, ← Real.norm_eq_abs]
    have hdesc1 : ∀ k : ℕ, (Nat.descFactorial k 1 : ℝ) = (k : ℝ) := fun k => by
      simp [Nat.descFactorial_one]
    calc ‖∫ ξ, ({ξ : PointConfig d.toNat ℓ | M ≤ ξ.1}).indicator (fun ξ => F ξ) ξ
            ∂(ν : Measure (PointConfig d.toNat ℓ))‖
        ≤ ∫ ξ, ‖({ξ : PointConfig d.toNat ℓ | M ≤ ξ.1}).indicator (fun ξ => F ξ) ξ‖
            ∂(ν : Measure (PointConfig d.toNat ℓ)) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ξ, (‖F‖ / (M : ℝ)) * (Nat.descFactorial ξ.1 1 : ℝ)
            ∂(ν : Measure (PointConfig d.toNat ℓ)) := by
          refine integral_mono (hF_int.indicator htail_set).norm (hν_int.const_mul _) fun ξ => ?_
          dsimp only
          rw [hdesc1]
          by_cases hmem : ξ ∈ {ξ : PointConfig d.toNat ℓ | M ≤ ξ.1}
          · rw [Set.indicator_of_mem hmem]
            have hleM : M ≤ ξ.1 := hmem
            have hle1 : (1 : ℝ) ≤ (ξ.1 : ℝ) / (M : ℝ) :=
              (one_le_div hM_pos).mpr (Nat.cast_le.mpr hleM)
            calc ‖F ξ‖ ≤ ‖F‖ := F.norm_coe_le_norm ξ
              _ = ‖F‖ * 1 := (mul_one _).symm
              _ ≤ ‖F‖ * ((ξ.1 : ℝ) / (M : ℝ)) := mul_le_mul_of_nonneg_left hle1 (norm_nonneg F)
              _ = (‖F‖ / (M : ℝ)) * (ξ.1 : ℝ) := by ring
          · rw [Set.indicator_of_notMem hmem, norm_zero]
            positivity
      _ = (‖F‖ / (M : ℝ)) * ∫ ξ, (Nat.descFactorial ξ.1 1 : ℝ)
            ∂(ν : Measure (PointConfig d.toNat ℓ)) :=
          integral_const_mul _ _
      _ ≤ (‖F‖ / (M : ℝ)) * C := mul_le_mul_of_nonneg_left hν_bd (by positivity)
      _ = ‖F‖ * (C / (M : ℝ)) := by ring
  have hhead_tend : Tendsto (fun j => ∑ k ∈ Finset.range M,
        ∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μs j : Measure (PointConfig d.toNat ℓ)))
      atTop (𝓝 (∑ k ∈ Finset.range M, ∫ ξ in sliceSet d.toNat ℓ k, F ξ
        ∂(μ : Measure (PointConfig d.toNat ℓ)))) :=
    tendsto_finset_sum (Finset.range M) fun k _ => hslice_all_tend k F
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hhead_tend) (ε / 3) (by linarith)
  refine ⟨max K₁ K₂, fun j hj => ?_⟩
  rw [Real.dist_eq]
  have ht1 := htail_bound (μs j) (hK₁ j (le_trans (le_max_left _ _) hj))
    (le_trans (by simpa using hC₀ j 1 le_rfl) hC_ge0)
  have htμ := htail_bound μ (palm_descFactorial_bound d ℓ hℓ.le μ hμ 1 le_rfl).1
    (le_trans (by simpa using (palm_descFactorial_bound d ℓ hℓ.le μ hμ 1 le_rfl).2) hC_geμ)
  have hh := hK₂ j (le_trans (le_max_right _ _) hj)
  rw [Real.dist_eq] at hh
  have htri1 := abs_sub_le
    (∫ ξ, F ξ ∂(μs j : Measure (PointConfig d.toNat ℓ)))
    (∑ k ∈ Finset.range M, ∫ ξ in sliceSet d.toNat ℓ k, F ξ
      ∂(μs j : Measure (PointConfig d.toNat ℓ)))
    (∫ ξ, F ξ ∂(μ : Measure (PointConfig d.toNat ℓ)))
  have htri2 := abs_sub_le
    (∑ k ∈ Finset.range M, ∫ ξ in sliceSet d.toNat ℓ k, F ξ
      ∂(μs j : Measure (PointConfig d.toNat ℓ)))
    (∑ k ∈ Finset.range M, ∫ ξ in sliceSet d.toNat ℓ k, F ξ
      ∂(μ : Measure (PointConfig d.toNat ℓ)))
    (∫ ξ, F ξ ∂(μ : Measure (PointConfig d.toNat ℓ)))
  rw [abs_sub_comm (∑ k ∈ Finset.range M, ∫ ξ in sliceSet d.toNat ℓ k, F ξ
    ∂(μ : Measure (PointConfig d.toNat ℓ)))] at htri2
  linarith

/-- **Existence and uniqueness of the reduced Palm determinantal point process** with kernel (1.5). -/
theorem palm_dpp_exists_unique (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∃! μ : ProbabilityMeasure (PointConfig d.toNat ℓ),
      IsPalmDeterminantalProcess d ℓ μ :=
  ⟨reducedPalmMeasure d ℓ hℓ, reducedPalmMeasure_isPalm d ℓ hℓ,
    fun ν hν => palm_dpp_unique d ℓ hℓ ν (reducedPalmMeasure d ℓ hℓ) hν (reducedPalmMeasure_isPalm d ℓ hℓ)⟩

end HubbardSurface.Sec7Palm
