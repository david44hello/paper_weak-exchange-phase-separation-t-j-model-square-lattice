-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.OneBody
import Mathlib

/-!
# Smooth Bloch cutoff, contraction matrix M(N), and universal Lipschitz bounds

This module constructs the finite-dimensional spinor-matrix primitives of
Section 10 on `ℂ²` and `ℝ³`:

* an explicit `C^∞` scalar radial cutoff `textureCutoff : ℝ → ℝ` supported in
  `(1/2, ∞)` and equal to `1` on `[3/4, ∞)`, with universal Lipschitz constant `16`,
  together with the general predicate `IsTextureCutoff ϑ Lϑ`;
* Bloch-direction algebra linking `HubbardFerro.blochVec`, `HubbardFerro.rankOneProj`,
  and `HubbardDoping.Spin.{ip, angle}`, including the exact Hopf right-inverse
  `spinorOfDir` and `‖blochDir χ - blochDir χ'‖² = 4 * angle χ χ'`;
* the `2 × 2` contraction matrix `M(N)` in both the conjugated convention of
  Section 10 (`textureMat`, `textureM`) and the direct convention matching
  `WeakExchange.OneBody.Pair` (`directBlochMat`, `directTextureM`), proved to agree
  with `ϑ(‖N‖) |ξ̄⟩⟨ξ̄|` (respectively `ϑ(‖N‖) |ξ⟩⟨ξ|`) for every admissible unit
  spinor `ξ` of direction `N / ‖N‖` where `‖N‖ > 1/2`, to vanish near the origin
  `‖N‖ ≤ 1/2`, to be `C^∞` on all of `ℝ³`, to satisfy `0 ≤ M(N) ≤ 1` and exact
  `ℓ²` contraction with constant `1`, and to satisfy global scale-free Lipschitz
  bounds in Hilbert-Schmidt and `ℓ²` operator norms on all of `ℝ³`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence HubbardFerro HubbardFerro.Holes
open scoped BigOperators Matrix ComplexConjugate ComplexOrder InnerProductSpace

/-- Three-dimensional Euclidean space `ℝ³` equipped with the `ℓ²` norm, storing
Bloch directions `n(x)` and their Whitney averages `N(x) = (𝒮 n)(x)`. -/
abbrev BlochDir : Type := EuclideanSpace ℝ (Fin 3)

/-- Two-component vector in `ℂ² ⊗ H` equipped with the `ℓ²` norm across the two
spinor components: `‖v‖² = ‖v 0‖² + ‖v 1‖²`. For `H = ℂ` this is `EuclideanSpace ℂ (Fin 2)`. -/
abbrev SpinorVec (H : Type*) : Type _ := PiLp 2 (fun _ : Fin 2 => H)

/-! ## Section 1: Smooth radial scalar cutoff `ϑ` near the origin -/

/-- Specification of a scalar cutoff `ϑ : ℝ → ℝ` for Section 10 with Lipschitz constant `Lϑ`:
`0 ≤ ϑ ≤ 1`, `ϑ(u) = 0` for `u ≤ 1/2`, `ϑ(u) = 1` for `u ≥ 3/4`, and `Lϑ`-Lipschitz. -/
structure IsTextureCutoff (ϑ : ℝ → ℝ) (Lϑ : ℝ) : Prop where
  lip_nonneg : 0 ≤ Lϑ
  nonneg : ∀ u : ℝ, 0 ≤ ϑ u
  le_one : ∀ u : ℝ, ϑ u ≤ 1
  eq_zero : ∀ u : ℝ, u ≤ 1 / 2 → ϑ u = 0
  eq_one : ∀ u : ℝ, 3 / 4 ≤ u → ϑ u = 1
  lipschitz : ∀ u v : ℝ, |ϑ u - ϑ v| ≤ Lϑ * |u - v|

lemma IsTextureCutoff.at_zero {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ) :
    ϑ 0 = 0 :=
  hϑ.eq_zero 0 (by norm_num)

lemma IsTextureCutoff.at_one {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ) :
    ϑ 1 = 1 :=
  hϑ.eq_one 1 (by norm_num)

private lemma hasDerivAt_expNegInvGlue (x : ℝ) :
    HasDerivAt expNegInvGlue ((x⁻¹) ^ 2 * expNegInvGlue x) x := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) x
  simpa using h

private lemma expNegInvGlue_deriv_le_of_le_half {y : ℝ} (hy : y ≤ 1 / 2) :
    (y⁻¹) ^ 2 * expNegInvGlue y ≤ 4 * Real.exp (-2) := by
  rcases le_or_gt y 0 with hy0 | hy0
  · rw [expNegInvGlue.zero_of_nonpos hy0, mul_zero]
    positivity
  · have hu : 2 ≤ y⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hy0]
      linarith
    have hexp1 : y⁻¹ / 2 ≤ Real.exp ((y⁻¹ - 2) / 2) := by
      have h1 := Real.add_one_le_exp ((y⁻¹ - 2) / 2)
      linarith
    have hsq : (y⁻¹ / 2) ^ 2 ≤ Real.exp (y⁻¹ - 2) := by
      calc
        (y⁻¹ / 2) ^ 2 ≤ (Real.exp ((y⁻¹ - 2) / 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hexp1 2
        _ = Real.exp ((y⁻¹ - 2) / 2 + (y⁻¹ - 2) / 2) := by
          rw [sq, ← Real.exp_add]
        _ = Real.exp (y⁻¹ - 2) := by ring_nf
    have hglue : expNegInvGlue y = Real.exp (-y⁻¹) := by
      simp [expNegInvGlue, not_le.mpr hy0]
    rw [hglue]
    have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-y⁻¹)).le
    rw [← Real.exp_add] at hmul
    have hsum : y⁻¹ - 2 + -y⁻¹ = -2 := by ring
    rw [hsum] at hmul
    linarith

private lemma hasDerivAt_smoothTransition_explicit (x : ℝ) :
    HasDerivAt Real.smoothTransition
      ((((x⁻¹) ^ 2 * expNegInvGlue x) * expNegInvGlue (1 - x) +
        expNegInvGlue x * (((1 - x)⁻¹) ^ 2 * expNegInvGlue (1 - x))) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x := by
  have hg1 : HasDerivAt expNegInvGlue ((x⁻¹) ^ 2 * expNegInvGlue x) x :=
    hasDerivAt_expNegInvGlue x
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa only [zero_sub] using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
  have hg2 : HasDerivAt (fun t : ℝ => expNegInvGlue (1 - t))
      (-(((1 - x)⁻¹) ^ 2 * expNegInvGlue (1 - x))) x := by
    have hc := HasDerivAt.comp x (hasDerivAt_expNegInvGlue (1 - x)) hsub
    simpa only [Function.comp_def, mul_neg, mul_one] using hc
  have hden_ne : expNegInvGlue x + expNegInvGlue (1 - x) ≠ 0 :=
    (Real.smoothTransition.pos_denom x).ne'
  have hdiv : HasDerivAt (fun t : ℝ => expNegInvGlue t / (expNegInvGlue t + expNegInvGlue (1 - t)))
      (((x⁻¹) ^ 2 * expNegInvGlue x * (expNegInvGlue x + expNegInvGlue (1 - x)) -
        expNegInvGlue x * ((x⁻¹) ^ 2 * expNegInvGlue x +
          -(((1 - x)⁻¹) ^ 2 * expNegInvGlue (1 - x)))) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x :=
    hg1.div (hg1.add hg2) hden_ne
  change HasDerivAt (fun t : ℝ => expNegInvGlue t / (expNegInvGlue t + expNegInvGlue (1 - t))) _ x
  refine hdiv.congr_deriv ?_
  field_simp [hden_ne]
  ring

private lemma smoothTransition_deriv_bounds (x : ℝ) :
    0 ≤ (((x⁻¹) ^ 2 * expNegInvGlue x) * expNegInvGlue (1 - x) +
        expNegInvGlue x * (((1 - x)⁻¹) ^ 2 * expNegInvGlue (1 - x))) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2 ∧
      (((x⁻¹) ^ 2 * expNegInvGlue x) * expNegInvGlue (1 - x) +
        expNegInvGlue x * (((1 - x)⁻¹) ^ 2 * expNegInvGlue (1 - x))) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2 ≤ 4 := by
  set gx := expNegInvGlue x
  set gy := expNegInvGlue (1 - x)
  have hgx0 : 0 ≤ gx := expNegInvGlue.nonneg x
  have hgy0 : 0 ≤ gy := expNegInvGlue.nonneg (1 - x)
  have hden : 0 < gx + gy := Real.smoothTransition.pos_denom x
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hden)]
  rcases le_total (1 / 2 : ℝ) x with hx | hx
  · have hx0 : 0 < x := by linarith
    have hxinv : x⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hx0 (by norm_num)]
      linarith
    have hxsq : (x⁻¹) ^ 2 ≤ 4 := by
      have h0 : 0 ≤ x⁻¹ := by positivity
      nlinarith
    have hy_half : 1 - x ≤ 1 / 2 := by linarith
    have hy_deriv : ((1 - x)⁻¹) ^ 2 * gy ≤ 4 * gx := by
      refine (expNegInvGlue_deriv_le_of_le_half hy_half).trans ?_
      have hhalf : Real.exp (-2) = expNegInvGlue (1 / 2) := by
        simp [expNegInvGlue]
      rw [hhalf]
      exact mul_le_mul_of_nonneg_left (expNegInvGlue.monotone hx) (by norm_num)
    have h1 : ((x⁻¹) ^ 2 * gx) * gy ≤ 4 * gx * gy := by
      have h1a : (x⁻¹) ^ 2 * gx ≤ 4 * gx := mul_le_mul_of_nonneg_right hxsq hgx0
      exact mul_le_mul_of_nonneg_right h1a hgy0
    have h2 : gx * (((1 - x)⁻¹) ^ 2 * gy) ≤ gx * (4 * gx) :=
      mul_le_mul_of_nonneg_left hy_deriv hgx0
    nlinarith [sq_nonneg gy]
  · have hy : 1 / 2 ≤ 1 - x := by linarith
    have hy0 : 0 < 1 - x := by linarith
    have hyinv : (1 - x)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hy0 (by norm_num)]
      linarith
    have hysq : ((1 - x)⁻¹) ^ 2 ≤ 4 := by
      have h0 : 0 ≤ (1 - x)⁻¹ := by positivity
      nlinarith
    have hx_deriv : (x⁻¹) ^ 2 * gx ≤ 4 * gy := by
      refine (expNegInvGlue_deriv_le_of_le_half hx).trans ?_
      have hhalf : Real.exp (-2) = expNegInvGlue (1 / 2) := by
        simp [expNegInvGlue]
      rw [hhalf]
      exact mul_le_mul_of_nonneg_left (expNegInvGlue.monotone hy) (by norm_num)
    have h1 : ((x⁻¹) ^ 2 * gx) * gy ≤ (4 * gy) * gy :=
      mul_le_mul_of_nonneg_right hx_deriv hgy0
    have h2 : gx * (((1 - x)⁻¹) ^ 2 * gy) ≤ 4 * gx * gy := by
      have h2a : ((1 - x)⁻¹) ^ 2 * gy ≤ 4 * gy := mul_le_mul_of_nonneg_right hysq hgy0
      have h2b := mul_le_mul_of_nonneg_left h2a hgx0
      linarith
    nlinarith [sq_nonneg gx]

/-- Universal `4`-Lipschitz bound for `Real.smoothTransition` on `ℝ`. -/
theorem abs_smoothTransition_sub_le (x y : ℝ) :
    |Real.smoothTransition x - Real.smoothTransition y| ≤ 4 * |x - y| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.smoothTransition)
    (f' := fun t => (((t⁻¹) ^ 2 * expNegInvGlue t) * expNegInvGlue (1 - t) +
      expNegInvGlue t * (((1 - t)⁻¹) ^ 2 * expNegInvGlue (1 - t))) /
      (expNegInvGlue t + expNegInvGlue (1 - t)) ^ 2)
    (C := 4)
    (fun t _ => (hasDerivAt_smoothTransition_explicit t).hasDerivWithinAt)
    (fun t _ => by
      rcases smoothTransition_deriv_bounds t with ⟨h0, h4⟩
      rw [Real.norm_of_nonneg h0]
      exact h4)
    (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using h

/-- Canonical `C^∞` scalar cutoff `ϑ(u) = smoothTransition(4u - 2)` of Section 10:
`0 ≤ ϑ ≤ 1`, `ϑ(u) = 0` for `u ≤ 1/2`, and `ϑ(u) = 1` for `u ≥ 3/4`. -/
def textureCutoff (u : ℝ) : ℝ :=
  Real.smoothTransition (4 * u - 2)

theorem textureCutoff_contDiff {n : ℕ∞} : ContDiff ℝ n textureCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem textureCutoff_nonneg (u : ℝ) : 0 ≤ textureCutoff u :=
  Real.smoothTransition.nonneg _

theorem textureCutoff_le_one (u : ℝ) : textureCutoff u ≤ 1 :=
  Real.smoothTransition.le_one _

theorem textureCutoff_mem_Icc (u : ℝ) : textureCutoff u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨textureCutoff_nonneg u, textureCutoff_le_one u⟩

theorem textureCutoff_eq_zero {u : ℝ} (hu : u ≤ 1 / 2) : textureCutoff u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem textureCutoff_eq_one {u : ℝ} (hu : 3 / 4 ≤ u) : textureCutoff u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem textureCutoff_monotone : Monotone textureCutoff :=
  fun _ _ h => Real.smoothTransition.monotone (by linarith)

theorem abs_textureCutoff_sub_le (u v : ℝ) :
    |textureCutoff u - textureCutoff v| ≤ 16 * |u - v| := by
  unfold textureCutoff
  calc
    |Real.smoothTransition (4 * u - 2) - Real.smoothTransition (4 * v - 2)|
      ≤ 4 * |(4 * u - 2) - (4 * v - 2)| := abs_smoothTransition_sub_le _ _
    _ = 4 * |(4 : ℝ) * (u - v)| := by ring_nf
    _ = 16 * |u - v| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      ring

theorem isTextureCutoff_textureCutoff : IsTextureCutoff textureCutoff 16 where
  lip_nonneg := by norm_num
  nonneg := textureCutoff_nonneg
  le_one := textureCutoff_le_one
  eq_zero _ := textureCutoff_eq_zero
  eq_one _ := textureCutoff_eq_one
  lipschitz := abs_textureCutoff_sub_le

/-! ## Section 2: Bloch vector geometry, Hopf spinor section, and spinor-angle identity -/

/-- Embedding of `HubbardFerro.blochVec χ` into `BlochDir = EuclideanSpace ℝ (Fin 3)`. -/
def blochDir (χ : Spinor) : BlochDir :=
  WithLp.toLp 2 (blochVec χ)

@[simp]
lemma blochDir_apply (χ : Spinor) (a : Fin 3) : blochDir χ a = blochVec χ a := rfl

lemma texture_blochVec_eq_nvec (χ : Spinor) : blochVec χ = HubbardDoping.Spin.nvec χ := rfl

lemma blochVec_zero (χ : Spinor) :
    blochVec χ 0 = 2 * (conj (χ 0) * χ 1).re := by
  simp [blochVec, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

lemma blochVec_one (χ : Spinor) :
    blochVec χ 1 = 2 * (conj (χ 0) * χ 1).im := by
  simp [blochVec, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

lemma blochVec_two (χ : Spinor) :
    blochVec χ 2 = ‖χ 0‖ ^ 2 - ‖χ 1‖ ^ 2 := by
  simp [blochVec, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Complex.sq_norm, Complex.normSq_apply]
  ring

lemma spin_ip_eq_one_of_unit {χ : Spinor} (hχ : ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1) :
    HubbardDoping.Spin.ip χ χ = 1 := by
  apply Complex.ext
  · simp only [HubbardDoping.Spin.ip, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.one_re]
    simp only [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply] at hχ
    linarith
  · simp only [HubbardDoping.Spin.ip, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      Complex.star_def, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.one_im]
    ring

lemma star_spinor_unit {χ : Spinor} (hχ : ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1) :
    ∑ i : Fin 2, ‖(star χ) i‖ ^ 2 = 1 := by
  simpa only [Pi.star_apply, norm_star] using hχ

theorem sum_blochVec_sq_of_unit {χ : Spinor} (hχ : ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1) :
    ∑ a : Fin 3, (blochVec χ a) ^ 2 = 1 := by
  have hip := spin_ip_eq_one_of_unit hχ
  have h0 := HubbardDoping.Spin.angle_eq_nvec χ χ hip hip
  have hang : HubbardDoping.Spin.angle χ χ = 0 := by
    simp [HubbardDoping.Spin.angle, hip]
  rw [hang] at h0
  simp_rw [← texture_blochVec_eq_nvec] at h0
  have hsum : ∑ a : Fin 3, blochVec χ a * blochVec χ a = ∑ a : Fin 3, (blochVec χ a) ^ 2 :=
    Finset.sum_congr rfl fun a _ => (sq (blochVec χ a)).symm
  rw [hsum] at h0
  linarith

theorem norm_blochDir_of_unit {χ : Spinor} (hχ : ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1) :
    ‖blochDir χ‖ = 1 := by
  have hsq : ‖blochDir χ‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa only [blochDir_apply, Real.norm_eq_abs, sq_abs] using sum_blochVec_sq_of_unit hχ
  nlinarith [norm_nonneg (blochDir χ)]

/-- Exact identity `|n(χ) - n(χ')|² = 4 t(χ, χ')` for unit spinors `χ, χ' ∈ ℂ²`,
where `n = blochVec` and `t(χ, χ') = 1 - |⟨χ, χ'⟩|² = HubbardDoping.Spin.angle χ χ'`. -/
theorem sum_blochVec_sub_sq_eq_four_mul_angle {χ χ' : Spinor}
    (hχ : ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1) (hχ' : ∑ i : Fin 2, ‖χ' i‖ ^ 2 = 1) :
    ∑ a : Fin 3, (blochVec χ a - blochVec χ' a) ^ 2 =
      4 * HubbardDoping.Spin.angle χ χ' := by
  have hip := spin_ip_eq_one_of_unit hχ
  have hip' := spin_ip_eq_one_of_unit hχ'
  have hang := HubbardDoping.Spin.angle_eq_nvec χ χ' hip hip'
  simp_rw [← texture_blochVec_eq_nvec] at hang
  have hu := sum_blochVec_sq_of_unit hχ
  have hu' := sum_blochVec_sq_of_unit hχ'
  have hexp : ∑ a : Fin 3, (blochVec χ a - blochVec χ' a) ^ 2 =
      (∑ a : Fin 3, (blochVec χ a) ^ 2) + (∑ a : Fin 3, (blochVec χ' a) ^ 2) -
        2 * ∑ a : Fin 3, blochVec χ a * blochVec χ' a := by
    calc
      ∑ a : Fin 3, (blochVec χ a - blochVec χ' a) ^ 2
        = ∑ a : Fin 3, ((blochVec χ a) ^ 2 + (blochVec χ' a) ^ 2 -
            2 * (blochVec χ a * blochVec χ' a)) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, hu, hu', hang]
  ring

theorem norm_blochDir_sub_sq_eq_four_mul_angle {χ χ' : Spinor}
    (hχ : ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1) (hχ' : ∑ i : Fin 2, ‖χ' i‖ ^ 2 = 1) :
    ‖blochDir χ - blochDir χ'‖ ^ 2 = 4 * HubbardDoping.Spin.angle χ χ' := by
  rw [PiLp.norm_sq_eq_of_L2]
  simpa only [PiLp.sub_apply, blochDir_apply, Real.norm_eq_abs, sq_abs] using
    sum_blochVec_sub_sq_eq_four_mul_angle hχ hχ'

/-- Explicit Hopf right-inverse returning a unit spinor `ξ ∈ ℂ²` for any `u : Fin 3 → ℝ`,
with `blochVec (spinorOfDir u) = u` whenever `∑ a, (u a)^2 = 1`. -/
def spinorOfDir (u : Fin 3 → ℝ) : Spinor :=
  if ∑ a : Fin 3, (u a) ^ 2 = 1 then
    if 0 ≤ u 2 then
      ![((Real.sqrt ((1 + u 2) / 2) : ℝ) : ℂ),
        ((u 0 : ℂ) + Complex.I * (u 1 : ℂ)) / ((Real.sqrt (2 * (1 + u 2)) : ℝ) : ℂ)]
    else
      ![((u 0 : ℂ) - Complex.I * (u 1 : ℂ)) / ((Real.sqrt (2 * (1 - u 2)) : ℝ) : ℂ),
        ((Real.sqrt ((1 - u 2) / 2) : ℝ) : ℂ)]
  else ![1, 0]

theorem spinorOfDir_unit (u : Fin 3 → ℝ) : ∑ i : Fin 2, ‖spinorOfDir u i‖ ^ 2 = 1 := by
  unfold spinorOfDir
  by_cases hu : ∑ a : Fin 3, (u a) ^ 2 = 1
  · rw [ite_eq_left hu]
    have hu_exp : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
      simpa [Fin.sum_univ_three, add_assoc] using hu
    by_cases h2 : 0 ≤ u 2
    · rw [ite_eq_left h2, Fin.sum_univ_two]
      have hpos1 : 0 ≤ (1 + u 2) / 2 := by linarith
      have hpos : 0 < 1 + u 2 := by linarith
      have hpos2 : 0 < 2 * (1 + u 2) := by linarith
      have hn0 : ‖((Real.sqrt ((1 + u 2) / 2) : ℝ) : ℂ)‖ ^ 2 = (1 + u 2) / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hpos1]
      have hnum : ‖(u 0 : ℂ) + Complex.I * (u 1 : ℂ)‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp
        ring
      have hden : ‖((Real.sqrt (2 * (1 + u 2)) : ℝ) : ℂ)‖ ^ 2 = 2 * (1 + u 2) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hpos2.le]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_div, div_pow,
        hn0, hnum, hden]
      field_simp [hpos.ne', hpos2.ne']
      nlinarith [hu_exp]
    · rw [ite_eq_right h2, Fin.sum_univ_two]
      have hpos1 : 0 ≤ (1 - u 2) / 2 := by linarith
      have hpos : 0 < 1 - u 2 := by linarith
      have hpos2 : 0 < 2 * (1 - u 2) := by linarith
      have hn1 : ‖((Real.sqrt ((1 - u 2) / 2) : ℝ) : ℂ)‖ ^ 2 = (1 - u 2) / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hpos1]
      have hnum : ‖(u 0 : ℂ) - Complex.I * (u 1 : ℂ)‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp
        ring
      have hden : ‖((Real.sqrt (2 * (1 - u 2)) : ℝ) : ℂ)‖ ^ 2 = 2 * (1 - u 2) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hpos2.le]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_div, div_pow,
        hn1, hnum, hden]
      field_simp [hpos.ne', hpos2.ne']
      nlinarith [hu_exp]
  · rw [ite_eq_right hu, Fin.sum_univ_two]
    simp

theorem blochVec_spinorOfDir {u : Fin 3 → ℝ} (hu : ∑ a : Fin 3, (u a) ^ 2 = 1) :
    blochVec (spinorOfDir u) = u := by
  have hu_exp : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hu
  let χ := spinorOfDir u
  change blochVec χ = u
  have hχ : χ = spinorOfDir u := rfl
  unfold spinorOfDir at hχ
  rw [ite_eq_left hu] at hχ
  by_cases h2 : 0 ≤ u 2
  · rw [ite_eq_left h2] at hχ
    have hpos : 0 < 1 + u 2 := by linarith
    have hpos2 : 0 < 2 * (1 + u 2) := by linarith
    have hden_pos : 0 < Real.sqrt (2 * (1 + u 2)) := Real.sqrt_pos.mpr hpos2
    have hrad : Real.sqrt (2 * (1 + u 2)) = 2 * Real.sqrt ((1 + u 2) / 2) := by
      calc
        Real.sqrt (2 * (1 + u 2)) = Real.sqrt (4 * ((1 + u 2) / 2)) := by congr 1; ring
        _ = Real.sqrt 4 * Real.sqrt ((1 + u 2) / 2) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt ((1 + u 2) / 2) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hχ0 : χ 0 = ((Real.sqrt ((1 + u 2) / 2) : ℝ) : ℂ) := by rw [hχ]; rfl
    have hχ1 : χ 1 = ((u 0 : ℂ) + Complex.I * (u 1 : ℂ)) /
        ((Real.sqrt (2 * (1 + u 2)) : ℝ) : ℂ) := by rw [hχ]; rfl
    have hnorm0 : ‖χ 0‖ ^ 2 = (1 + u 2) / 2 := by
      rw [hχ0, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
    have hnorm1 : ‖χ 1‖ ^ 2 = (u 0 ^ 2 + u 1 ^ 2) / (2 * (1 + u 2)) := by
      rw [hχ1, norm_div, div_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hpos2.le,
        Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    funext a
    fin_cases a
    · change blochVec χ 0 = u 0
      rw [blochVec_zero, hχ0, hχ1, Complex.conj_ofReal]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.div_ofReal_re, Complex.add_re, Complex.I_re, Complex.I_im, one_mul]
      field_simp [hden_pos.ne']
      rw [hrad]
      ring
    · change blochVec χ 1 = u 1
      rw [blochVec_one, hχ0, hχ1, Complex.conj_ofReal]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.div_ofReal_im, Complex.add_im, Complex.I_re, Complex.I_im, one_mul, zero_add]
      field_simp [hden_pos.ne']
      rw [hrad]
      ring
    · change blochVec χ 2 = u 2
      rw [blochVec_two, hnorm0, hnorm1]
      field_simp [hpos.ne', hpos2.ne']
      nlinarith [hu_exp]
  · rw [ite_eq_right h2] at hχ
    have hpos : 0 < 1 - u 2 := by linarith
    have hpos2 : 0 < 2 * (1 - u 2) := by linarith
    have hden_pos : 0 < Real.sqrt (2 * (1 - u 2)) := Real.sqrt_pos.mpr hpos2
    have hrad : Real.sqrt (2 * (1 - u 2)) = 2 * Real.sqrt ((1 - u 2) / 2) := by
      calc
        Real.sqrt (2 * (1 - u 2)) = Real.sqrt (4 * ((1 - u 2) / 2)) := by congr 1; ring
        _ = Real.sqrt 4 * Real.sqrt ((1 - u 2) / 2) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt ((1 - u 2) / 2) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hχ0 : χ 0 = ((u 0 : ℂ) - Complex.I * (u 1 : ℂ)) /
        ((Real.sqrt (2 * (1 - u 2)) : ℝ) : ℂ) := by rw [hχ]; rfl
    have hχ1 : χ 1 = ((Real.sqrt ((1 - u 2) / 2) : ℝ) : ℂ) := by rw [hχ]; rfl
    have hnorm0 : ‖χ 0‖ ^ 2 = (u 0 ^ 2 + u 1 ^ 2) / (2 * (1 - u 2)) := by
      rw [hχ0, norm_div, div_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hpos2.le,
        Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    have hnorm1 : ‖χ 1‖ ^ 2 = (1 - u 2) / 2 := by
      rw [hχ1, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
    funext a
    fin_cases a
    · change blochVec χ 0 = u 0
      rw [blochVec_zero, hχ0, hχ1]
      simp only [map_div₀, Complex.conj_ofReal, map_sub, map_mul, Complex.conj_I, neg_mul,
        sub_neg_eq_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.div_ofReal_re, Complex.add_re, Complex.I_re, Complex.I_im]
      field_simp [hden_pos.ne']
      rw [hrad]
      ring
    · change blochVec χ 1 = u 1
      rw [blochVec_one, hχ0, hχ1]
      simp only [map_div₀, Complex.conj_ofReal, map_sub, map_mul, Complex.conj_I, neg_mul,
        sub_neg_eq_add, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        Complex.div_ofReal_im, Complex.add_im, Complex.I_re, Complex.I_im, one_mul, zero_add]
      field_simp [hden_pos.ne']
      rw [hrad]
      ring
    · change blochVec χ 2 = u 2
      rw [blochVec_two, hnorm0, hnorm1]
      field_simp [hpos.ne', hpos2.ne']
      nlinarith [hu_exp]

theorem blochDir_spinorOfDir {u : BlochDir} (hu : ‖u‖ = 1) :
    blochDir (spinorOfDir u.ofLp) = u := by
  have hsq : ∑ a : Fin 3, (u a) ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    rw [PiLp.norm_sq_eq_of_L2] at h1
    simpa only [Real.norm_eq_abs, sq_abs] using h1
  ext a
  change blochVec (spinorOfDir u.ofLp) a = u a
  rw [blochVec_spinorOfDir hsq]

/-- Pauli expansion `|χ⟩⟨χ| = ½ (I + n(χ) · σ)` of a unit spinor projection. -/
theorem rankOneProj_eq_pauli_sum {χ : Spinor} (hχ : ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1) :
    rankOneProj χ =
      ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ∑ a : Fin 3, ((blochVec χ a / 2 : ℝ) : ℂ) • pauli a := by
  have hsum : (χ 0).re * (χ 0).re +
      ((χ 0).im * (χ 0).im + ((χ 1).re * (χ 1).re + (χ 1).im * (χ 1).im)) = 1 := by
    simpa [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply, add_assoc] using hχ
  ext i j
  rw [Fin.sum_univ_three, blochVec_zero, blochVec_one, blochVec_two]
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [rankOneProj, pauli, Complex.sq_norm, Complex.normSq_apply] <;>
    nlinarith [hsum]

lemma rankOneProj_map_star (χ : Spinor) :
    (rankOneProj χ).map star = rankOneProj (star χ) := by
  ext i j
  simp [rankOneProj]

lemma rankOneProj_conjTranspose_self (χ : Spinor) :
    (rankOneProj χ)ᴴ = rankOneProj χ := by
  ext i j
  simp [rankOneProj, mul_comm]

lemma rankOneProj_mul_self_of_unit {χ : Spinor} (hχ : ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1) :
    rankOneProj χ * rankOneProj χ = rankOneProj χ := by
  have htr : ∑ k : Fin 2, star (χ k) * χ k = 1 := by
    have hre : ∑ k : Fin 2, star (χ k) * χ k = ∑ k : Fin 2, ((‖χ k‖ ^ 2 : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun k _ => by
        rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hre, ← Complex.ofReal_sum, hχ, Complex.ofReal_one]
  ext i j
  simp only [Matrix.mul_apply, rankOneProj, Matrix.of_apply]
  calc
    ∑ k : Fin 2, χ i * star (χ k) * (χ k * star (χ j))
      = χ i * (∑ k : Fin 2, star (χ k) * χ k) * star (χ j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ = χ i * star (χ j) := by rw [htr, mul_one]

/-! ## Section 3: The contraction matrix `M(N)` and its properties -/

/-- Entrywise complex conjugates `σ̄_a` of the three Pauli matrices. -/
def conjPauli (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (pauli a).map star

/-- Direct Bloch contraction matrix `ϑ(|N|) ½ (I + |N|⁻¹ N · σ)` on `ℂ²`
(matching `WeakExchange.OneBody.Pair`, whose row spinors already include conjugation). -/
def directBlochMat (ϑ : ℝ → ℝ) (N : BlochDir) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((ϑ ‖N‖ / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    ∑ a : Fin 3, ((ϑ ‖N‖ * (N a / (2 * ‖N‖)) : ℝ) : ℂ) • pauli a

/-- Section 10 conjugated contraction matrix `M(N) = (ϑ(|N|) ½ (I + |N|⁻¹ N · σ))̄`. -/
def textureMat (ϑ : ℝ → ℝ) (N : BlochDir) : Matrix (Fin 2) (Fin 2) ℂ :=
  (directBlochMat ϑ N).map star

/-- Canonical direct contraction matrix using `textureCutoff`. -/
def directTextureM (N : BlochDir) : Matrix (Fin 2) (Fin 2) ℂ :=
  directBlochMat textureCutoff N

/-- Canonical Section 10 contraction matrix `M(N)` using `textureCutoff`. -/
def textureM (N : BlochDir) : Matrix (Fin 2) (Fin 2) ℂ :=
  textureMat textureCutoff N

lemma textureMat_eq_conjPauli_sum (ϑ : ℝ → ℝ) (N : BlochDir) :
    textureMat ϑ N =
      ((ϑ ‖N‖ / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ∑ a : Fin 3, ((ϑ ‖N‖ * (N a / (2 * ‖N‖)) : ℝ) : ℂ) • conjPauli a := by
  ext i j
  simp only [textureMat, directBlochMat, conjPauli, Matrix.map_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply, smul_eq_mul, map_add, map_sum,
    map_mul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  by_cases hij : i = j <;> simp [hij]

/-- Near the origin (`‖N‖ ≤ 1/2`), the scalar cutoff makes `directBlochMat` identically zero. -/
theorem directBlochMat_eq_zero_of_norm_le_half {ϑ : ℝ → ℝ} {Lϑ : ℝ}
    (hϑ : IsTextureCutoff ϑ Lϑ) {N : BlochDir} (hN : ‖N‖ ≤ 1 / 2) :
    directBlochMat ϑ N = 0 := by
  have hz : ϑ ‖N‖ = 0 := hϑ.eq_zero ‖N‖ hN
  simp [directBlochMat, hz]

/-- Near the origin (`‖N‖ ≤ 1/2`), the scalar cutoff makes `textureMat` identically zero. -/
theorem textureMat_eq_zero_of_norm_le_half {ϑ : ℝ → ℝ} {Lϑ : ℝ}
    (hϑ : IsTextureCutoff ϑ Lϑ) {N : BlochDir} (hN : ‖N‖ ≤ 1 / 2) :
    textureMat ϑ N = 0 := by
  rw [textureMat, directBlochMat_eq_zero_of_norm_le_half hϑ hN]
  ext i j
  simp

/-- Canonical unit spinor associated to `N ∈ ℝ³` via `spinorOfDir (‖N‖⁻¹ • N)` when `N ≠ 0`. -/
def canonicalDirSpinor (N : BlochDir) : Spinor :=
  if N = 0 then ![1, 0] else spinorOfDir ((‖N‖⁻¹ • N).ofLp)

theorem canonicalDirSpinor_unit (N : BlochDir) :
    ∑ i : Fin 2, ‖canonicalDirSpinor N i‖ ^ 2 = 1 := by
  unfold canonicalDirSpinor
  split_ifs
  · simp [Fin.sum_univ_two]
  · exact spinorOfDir_unit _

theorem blochDir_canonicalDirSpinor {N : BlochDir} (hN : N ≠ 0) :
    blochDir (canonicalDirSpinor N) = ‖N‖⁻¹ • N := by
  unfold canonicalDirSpinor
  rw [ite_eq_right hN]
  apply blochDir_spinorOfDir
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg N)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hN)]

/-- Representation of `directBlochMat ϑ N` as `ϑ(‖N‖) • rankOneProj (canonicalDirSpinor N)`. -/
theorem directBlochMat_eq_smul_rankOneProj {ϑ : ℝ → ℝ} (hϑ0 : ϑ 0 = 0) (N : BlochDir) :
    directBlochMat ϑ N = ((ϑ ‖N‖ : ℝ) : ℂ) • rankOneProj (canonicalDirSpinor N) := by
  by_cases hN : N = 0
  · subst hN
    simp [directBlochMat, hϑ0]
  · have hunit := canonicalDirSpinor_unit N
    have hdir := blochDir_canonicalDirSpinor hN
    rw [rankOneProj_eq_pauli_sum hunit, smul_add, smul_smul, Finset.smul_sum]
    unfold directBlochMat
    congr 1
    · congr 1; push_cast; ring
    · refine Finset.sum_congr rfl fun a _ => ?_
      have ha : blochVec (canonicalDirSpinor N) a = ‖N‖⁻¹ * N a := by
        simpa [blochDir_apply] using congrArg (fun v : BlochDir => v a) hdir
      rw [ha, smul_smul]
      congr 1
      push_cast
      ring

/-- Representation of `textureMat ϑ N` as `ϑ(‖N‖) • rankOneProj (star (canonicalDirSpinor N))`. -/
theorem textureMat_eq_smul_rankOneProj_star {ϑ : ℝ → ℝ} (hϑ0 : ϑ 0 = 0) (N : BlochDir) :
    textureMat ϑ N = ((ϑ ‖N‖ : ℝ) : ℂ) • rankOneProj (star (canonicalDirSpinor N)) := by
  rw [textureMat, directBlochMat_eq_smul_rankOneProj hϑ0 N]
  ext i j
  simp [rankOneProj]

/-- **Spinor-independence of `M(N)`**: For *every* unit spinor `ξ ∈ ℂ²` whose Bloch
direction equals `N / ‖N‖` when `‖N‖ > 1/2` (and arbitrary when `‖N‖ ≤ 1/2`),
`ϑ(‖N‖) |ξ̄⟩⟨ξ̄|` equals `textureMat ϑ N` and `ϑ(‖N‖) |ξ⟩⟨ξ|` equals `directBlochMat ϑ N`. -/
theorem directBlochMat_eq_of_spinor {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    (N : BlochDir) {ξ : Spinor} (hξ : ∑ i : Fin 2, ‖ξ i‖ ^ 2 = 1)
    (hdir : 1 / 2 < ‖N‖ → blochDir ξ = ‖N‖⁻¹ • N) :
    ((ϑ ‖N‖ : ℝ) : ℂ) • rankOneProj ξ = directBlochMat ϑ N := by
  rcases le_or_gt ‖N‖ (1 / 2 : ℝ) with hle | hgt
  · rw [hϑ.eq_zero ‖N‖ hle, Complex.ofReal_zero, zero_smul,
      directBlochMat_eq_zero_of_norm_le_half hϑ hle]
  · rw [rankOneProj_eq_pauli_sum hξ, smul_add, smul_smul, Finset.smul_sum]
    unfold directBlochMat
    congr 1
    · congr 1; push_cast; ring
    · refine Finset.sum_congr rfl fun a _ => ?_
      have ha : blochVec ξ a = ‖N‖⁻¹ * N a := by
        simpa [blochDir_apply] using congrArg (fun v : BlochDir => v a) (hdir hgt)
      rw [ha, smul_smul]
      congr 1
      push_cast
      ring

theorem textureMat_eq_of_spinor {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    (N : BlochDir) {ξ : Spinor} (hξ : ∑ i : Fin 2, ‖ξ i‖ ^ 2 = 1)
    (hdir : 1 / 2 < ‖N‖ → blochDir ξ = ‖N‖⁻¹ • N) :
    ((ϑ ‖N‖ : ℝ) : ℂ) • rankOneProj (star ξ) = textureMat ϑ N := by
  rw [textureMat, ← directBlochMat_eq_of_spinor hϑ N hξ hdir]
  ext i j
  simp [rankOneProj]

/-- At `N = blochDir χ` for a unit spinor `χ`, `directBlochMat ϑ N = |χ⟩⟨χ|`. -/
theorem directBlochMat_blochDir {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    {χ : Spinor} (hχ : ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1) :
    directBlochMat ϑ (blochDir χ) = rankOneProj χ := by
  have hn := norm_blochDir_of_unit hχ
  have h1 : ϑ ‖blochDir χ‖ = 1 := by rw [hn]; exact hϑ.at_one
  have heq := directBlochMat_eq_of_spinor hϑ (blochDir χ) hχ (fun _ => by simp [hn])
  simpa [h1] using heq.symm

/-- At `N = blochDir χ` for a unit spinor `χ`, `textureMat ϑ N = |χ̄⟩⟨χ̄|`. -/
theorem textureMat_blochDir {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    {χ : Spinor} (hχ : ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1) :
    textureMat ϑ (blochDir χ) = rankOneProj (star χ) := by
  rw [textureMat, directBlochMat_blochDir hϑ hχ, rankOneProj_map_star]

/-! ### Hermiticity, Loewner positivity `0 ≤ M(N) ≤ 1`, and `ℓ²` contraction -/

private lemma rankOneProj_posSemidef (η : Spinor) : (rankOneProj η).PosSemidef := by
  let A : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ => η i
  have hAA : rankOneProj η = A * Aᴴ := by
    ext i j
    simp [rankOneProj, A, Matrix.mul_apply]
  rw [hAA]
  exact Matrix.posSemidef_self_mul_conjTranspose A

private lemma one_sub_rankOneProj_posSemidef {η : Spinor}
    (hη : ∑ i : Fin 2, ‖η i‖ ^ 2 = 1) :
    (1 - rankOneProj η).PosSemidef := by
  have hsq : (1 - rankOneProj η)ᴴ * (1 - rankOneProj η) = 1 - rankOneProj η := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, rankOneProj_conjTranspose_self η,
      sub_mul, one_mul, mul_sub, mul_one, rankOneProj_mul_self_of_unit hη, sub_self, sub_zero]
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma smul_rankOneProj_loewner {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {η : Spinor} (hη : ∑ i : Fin 2, ‖η i‖ ^ 2 = 1) :
    (((c : ℂ) • rankOneProj η).PosSemidef) ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (c : ℂ) • rankOneProj η).PosSemidef := by
  have hc0' : (0 : ℂ) ≤ (c : ℂ) := Complex.nonneg_iff.mpr ⟨by simpa using hc0, by simp⟩
  have hc1' : (0 : ℂ) ≤ ((1 - c : ℝ) : ℂ) :=
    Complex.nonneg_iff.mpr ⟨by simpa using sub_nonneg.mpr hc1, by simp⟩
  refine ⟨(rankOneProj_posSemidef η).smul hc0', ?_⟩
  have hdecomp : (1 : Matrix (Fin 2) (Fin 2) ℂ) - (c : ℂ) • rankOneProj η =
      ((1 - c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (c : ℂ) • (1 - rankOneProj η) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hdecomp]
  exact (Matrix.PosSemidef.one.smul hc1').add
    ((one_sub_rankOneProj_posSemidef hη).smul hc0')

theorem directBlochMat_loewner {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ) (N : BlochDir) :
    (directBlochMat ϑ N).PosSemidef ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) - directBlochMat ϑ N).PosSemidef := by
  rw [directBlochMat_eq_smul_rankOneProj hϑ.at_zero N]
  exact smul_rankOneProj_loewner (hϑ.nonneg _) (hϑ.le_one _) (canonicalDirSpinor_unit N)

theorem textureMat_loewner {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ) (N : BlochDir) :
    (textureMat ϑ N).PosSemidef ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) - textureMat ϑ N).PosSemidef := by
  rw [textureMat_eq_smul_rankOneProj_star hϑ.at_zero N]
  exact smul_rankOneProj_loewner (hϑ.nonneg _) (hϑ.le_one _)
    (star_spinor_unit (canonicalDirSpinor_unit N))

theorem directBlochMat_isHermitian {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    (N : BlochDir) : (directBlochMat ϑ N).IsHermitian :=
  (directBlochMat_loewner hϑ N).1.isHermitian

theorem textureMat_isHermitian {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    (N : BlochDir) : (textureMat ϑ N).IsHermitian :=
  (textureMat_loewner hϑ N).1.isHermitian

/-- Action of a `2 × 2` complex matrix on `SpinorVec H = PiLp 2 (Fin 2 → H)` for any
complex normed space `H`. -/
def matActSpinor {H : Type*} [AddCommMonoid H] [Module ℂ H]
    (A : Matrix (Fin 2) (Fin 2) ℂ) (v : SpinorVec H) : SpinorVec H :=
  WithLp.toLp 2 fun i : Fin 2 => ∑ j : Fin 2, A i j • v j

@[simp]
lemma matActSpinor_apply {H : Type*} [AddCommMonoid H] [Module ℂ H]
    (A : Matrix (Fin 2) (Fin 2) ℂ) (v : SpinorVec H) (i : Fin 2) :
    matActSpinor A v i = ∑ j : Fin 2, A i j • v j := rfl

lemma matActSpinor_add_left {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (v : SpinorVec H) :
    matActSpinor (A + B) v = matActSpinor A v + matActSpinor B v := by
  ext i
  simp [matActSpinor_apply, add_smul, Finset.sum_add_distrib]

lemma matActSpinor_sub_left {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (v : SpinorVec H) :
    matActSpinor (A - B) v = matActSpinor A v - matActSpinor B v := by
  ext i
  simp [matActSpinor_apply, sub_smul, Finset.sum_sub_distrib]

lemma matActSpinor_add_right {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : Matrix (Fin 2) (Fin 2) ℂ) (u v : SpinorVec H) :
    matActSpinor A (u + v) = matActSpinor A u + matActSpinor A v := by
  ext i
  simp [matActSpinor_apply, smul_add, Finset.sum_add_distrib]

lemma matActSpinor_sub_right {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : Matrix (Fin 2) (Fin 2) ℂ) (u v : SpinorVec H) :
    matActSpinor A (u - v) = matActSpinor A u - matActSpinor A v := by
  ext i
  simp [matActSpinor_apply, smul_sub, Finset.sum_sub_distrib]

/-- Hilbert-Schmidt operator bound `‖A · v‖² ≤ ‖A‖_HS² ‖v‖²` on `SpinorVec H`. -/
theorem norm_matActSpinor_sq_le_matHSSq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : Matrix (Fin 2) (Fin 2) ℂ) (v : SpinorVec H) :
    ‖matActSpinor A v‖ ^ 2 ≤ matHSSq A * ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  unfold matHSSq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [matActSpinor_apply, Fin.sum_univ_two]
  have h1 : ‖A i 0 • v 0 + A i 1 • v 1‖ ≤ ‖A i 0‖ * ‖v 0‖ + ‖A i 1‖ * ‖v 1‖ := by
    simpa only [norm_smul] using norm_add_le (A i 0 • v 0) (A i 1 • v 1)
  have hsq : ‖A i 0 • v 0 + A i 1 • v 1‖ ^ 2 ≤ (‖A i 0‖ * ‖v 0‖ + ‖A i 1‖ * ‖v 1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine hsq.trans ?_
  have hcs : 0 ≤ (‖A i 0‖ * ‖v 1‖ - ‖A i 1‖ * ‖v 0‖) ^ 2 := sq_nonneg _
  nlinarith

theorem norm_matActSpinor_le_matHS {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : Matrix (Fin 2) (Fin 2) ℂ) (v : SpinorVec H) :
    ‖matActSpinor A v‖ ≤ matHS A * ‖v‖ := by
  have hsq := norm_matActSpinor_sq_le_matHSSq A v
  have h0 : 0 ≤ matHSSq A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrhs : (matHS A * ‖v‖) ^ 2 = matHSSq A * ‖v‖ ^ 2 := by
    unfold matHS
    rw [mul_pow, Real.sq_sqrt h0]
  rw [← hrhs] at hsq
  have hpos : 0 ≤ matHS A * ‖v‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (matActSpinor A v)]

private lemma norm_smul_rankOneProj_act_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {c : ℝ} (hc0 : 0 ≤ c) {η : Spinor} (hη : ∑ i : Fin 2, ‖η i‖ ^ 2 = 1)
    (v : SpinorVec H) :
    ‖matActSpinor ((c : ℂ) • rankOneProj η) v‖ ≤ c * ‖v‖ := by
  have hsq : ‖matActSpinor ((c : ℂ) • rankOneProj η) v‖ ^ 2 ≤ (c * ‖v‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    set w : H := ∑ j : Fin 2, star (η j) • v j
    have hrow : ∀ i : Fin 2, matActSpinor ((c : ℂ) • rankOneProj η) v i = ((c : ℂ) * η i) • w := by
      intro i
      dsimp only [w]
      rw [matActSpinor_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.smul_apply, rankOneProj, Matrix.of_apply, smul_eq_mul]
      rw [smul_smul, mul_assoc]
    have hsum : ∑ i : Fin 2, ‖matActSpinor ((c : ℂ) • rankOneProj η) v i‖ ^ 2 =
        c ^ 2 * (∑ i : Fin 2, ‖η i‖ ^ 2) * ‖w‖ ^ 2 := by
      simp only [hrow, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0, mul_pow]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsum, hη, mul_one]
    have hw : ‖w‖ ^ 2 ≤ (∑ j : Fin 2, ‖η j‖ ^ 2) * (∑ j : Fin 2, ‖v j‖ ^ 2) := by
      dsimp only [w]
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have h1 : ‖star (η 0) • v 0 + star (η 1) • v 1‖ ≤ ‖η 0‖ * ‖v 0‖ + ‖η 1‖ * ‖v 1‖ := by
        simpa only [norm_smul, norm_star] using norm_add_le (star (η 0) • v 0) (star (η 1) • v 1)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      refine h2.trans ?_
      nlinarith [sq_nonneg (‖η 0‖ * ‖v 1‖ - ‖η 1‖ * ‖v 0‖)]
    rw [hη, one_mul] at hw
    exact mul_le_mul_of_nonneg_left hw (sq_nonneg c)
  have hpos : 0 ≤ c * ‖v‖ := mul_nonneg hc0 (norm_nonneg v)
  nlinarith [norm_nonneg (matActSpinor ((c : ℂ) • rankOneProj η) v)]

/-- Exact `ℓ²` contraction of `directBlochMat ϑ N` on `SpinorVec H`: `‖M(N) v‖ ≤ ‖v‖`. -/
theorem norm_directBlochMat_act_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ) (N : BlochDir) (v : SpinorVec H) :
    ‖matActSpinor (directBlochMat ϑ N) v‖ ≤ ‖v‖ := by
  rw [directBlochMat_eq_smul_rankOneProj hϑ.at_zero N]
  refine (norm_smul_rankOneProj_act_le (hϑ.nonneg _) (canonicalDirSpinor_unit N) v).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg v) (hϑ.le_one _)

/-- Exact `ℓ²` contraction of `textureMat ϑ N` on `SpinorVec H`: `‖M(N) v‖ ≤ ‖v‖`. -/
theorem norm_textureMat_act_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ) (N : BlochDir) (v : SpinorVec H) :
    ‖matActSpinor (textureMat ϑ N) v‖ ≤ ‖v‖ := by
  rw [textureMat_eq_smul_rankOneProj_star hϑ.at_zero N]
  refine (norm_smul_rankOneProj_act_le (hϑ.nonneg _)
    (star_spinor_unit (canonicalDirSpinor_unit N)) v).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg v) (hϑ.le_one _)

/-- Spectral `ℓ² → ℓ²` operator norm contraction `‖M(N)‖ ≤ 1` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem opNorm_textureMat_le_one {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    (N : BlochDir) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (textureMat ϑ N)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  have heq : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (textureMat ϑ N) v =
      matActSpinor (textureMat ϑ N) v := by
    ext i
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, matActSpinor]
  rw [heq]
  exact norm_textureMat_act_le hϑ N v

theorem opNorm_directBlochMat_le_one {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    (N : BlochDir) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (directBlochMat ϑ N)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  have heq : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (directBlochMat ϑ N) v =
      matActSpinor (directBlochMat ϑ N) v := by
    ext i
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, matActSpinor]
  rw [heq]
  exact norm_directBlochMat_act_le hϑ N v

/-! ## Section 4: `C^∞` smoothness on `ℝ³` and universal scale-free Lipschitz bounds -/

/-- Entrywise `C^∞` smoothness of `directTextureM` on all of `ℝ³` (`BlochDir`),
made possible near `N = 0` by `textureCutoff` vanishing identically on `‖N‖ ≤ 1/2`. -/
theorem directTextureM_contDiff (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun N : BlochDir => directTextureM N i j) := by
  rw [contDiff_iff_contDiffAt]
  intro N₀
  by_cases h0 : N₀ = 0
  · subst h0
    refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : BlochDir) (by norm_num : (0 : ℝ) < 1 / 2)] with N hN
    have hle : ‖N‖ ≤ 1 / 2 := (mem_ball_zero_iff.mp hN).le
    rw [directTextureM, directBlochMat_eq_zero_of_norm_le_half isTextureCutoff_textureCutoff hle,
      Matrix.zero_apply]
  · have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun N : BlochDir => ‖N‖) N₀ :=
      contDiffAt_norm ℝ h0
    have hϑ : ContDiffAt ℝ (⊤ : ℕ∞) (fun N : BlochDir => textureCutoff ‖N‖) N₀ :=
      textureCutoff_contDiff.contDiffAt.comp N₀ hnorm
    have h2norm_ne : 2 * ‖N₀‖ ≠ 0 := mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr h0)
    have hcoord : ∀ a : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun N : BlochDir => N a) :=
      fun a => (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff
    have hreal_to_complex : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => (r : ℂ)) :=
      Complex.ofRealCLM.contDiff
    unfold directTextureM directBlochMat
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine ContDiffAt.add ?_ ?_
    · exact (hreal_to_complex.contDiffAt.comp N₀ (hϑ.div_const 2)).mul contDiffAt_const
    · refine ContDiffAt.sum fun a _ => ?_
      have hcoef : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun N : BlochDir => textureCutoff ‖N‖ * (N a / (2 * ‖N‖))) N₀ :=
        hϑ.mul ((hcoord a).contDiffAt.div (contDiffAt_const.mul hnorm) h2norm_ne)
      exact (hreal_to_complex.contDiffAt.comp N₀ hcoef).mul contDiffAt_const

/-- Entrywise `C^∞` smoothness of `textureM` on all of `ℝ³` (`BlochDir`). -/
theorem textureM_contDiff (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun N : BlochDir => textureM N i j) := by
  have hconj : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => star z) :=
    Complex.conjCLE.contDiff
  exact hconj.comp (directTextureM_contDiff i j)

private lemma matHSSq_pauli_real (α : ℝ) (β : Fin 3 → ℝ) :
    matHSSq (((α : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
      ∑ a : Fin 3, ((β a : ℝ) : ℂ) • pauli a) =
      2 * α ^ 2 + 2 * ∑ a : Fin 3, (β a) ^ 2 := by
  unfold matHSSq
  simp [Fin.sum_univ_two, Fin.sum_univ_three, pauli, Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma matHSSq_map_star {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    matHSSq (A.map star) = matHSSq A := by
  unfold matHSSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp

private lemma norm_unit_sub_unit_le {u v : BlochDir}
    (hu : 1 / 2 < ‖u‖) (hv : 1 / 2 < ‖v‖) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 2 * ‖u - v‖ := by
  have hu0 : 0 < ‖u‖ := by linarith
  have hv0 : 0 < ‖v‖ := by linarith
  have hu_unit : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne']
  have hv_unit : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv0.le), inv_mul_cancel₀ hv0.ne']
  have hinner_diff : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 :=
    norm_sub_sq_real u v
  have hinner_unit : ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ^ 2 =
      2 - 2 * (‖u‖⁻¹ * ‖v‖⁻¹ * ⟪u, v⟫_ℝ) := by
    rw [norm_sub_sq_real, hu_unit, hv_unit, real_inner_smul_left, real_inner_smul_right]
    ring
  have hident : ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ^ 2 =
      (‖u - v‖ ^ 2 - (‖u‖ - ‖v‖) ^ 2) / (‖u‖ * ‖v‖) := by
    rw [hinner_unit, hinner_diff]
    field_simp [hu0.ne', hv0.ne']
    ring
  have hprod : (1 / 4 : ℝ) < ‖u‖ * ‖v‖ := by nlinarith
  have hsq_le : ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ^ 2 ≤ 4 * ‖u - v‖ ^ 2 := by
    rw [hident, div_le_iff₀ (mul_pos hu0 hv0)]
    nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg ‖u - v‖]
  have hrhs : 4 * ‖u - v‖ ^ 2 = (2 * ‖u - v‖) ^ 2 := by ring
  rw [hrhs] at hsq_le
  nlinarith [norm_nonneg (‖u‖⁻¹ • u - ‖v‖⁻¹ • v), norm_nonneg (u - v)]

private lemma blochVecPart_lipschitz {ϑ : ℝ → ℝ} {Lϑ : ℝ}
    (hϑ : IsTextureCutoff ϑ Lϑ) (N₁ N₂ : BlochDir) :
    ‖(ϑ ‖N₁‖ / (2 * ‖N₁‖)) • N₁ - (ϑ ‖N₂‖ / (2 * ‖N₂‖)) • N₂‖ ≤
      ((Lϑ + 2) / 2) * ‖N₁ - N₂‖ := by
  have hL0 := hϑ.lip_nonneg
  have haux : ∀ u v : BlochDir, ‖u‖ ≤ ‖v‖ →
      ‖(ϑ ‖u‖ / (2 * ‖u‖)) • u - (ϑ ‖v‖ / (2 * ‖v‖)) • v‖ ≤
        ((Lϑ + 2) / 2) * ‖u - v‖ := by
    intro u v huv
    have hrev_uv : |‖u‖ - ‖v‖| ≤ ‖u - v‖ := abs_norm_sub_norm_le u v
    rcases le_or_gt ‖v‖ (1 / 2 : ℝ) with hv_half | hv_half
    · have hu_half : ‖u‖ ≤ 1 / 2 := huv.trans hv_half
      rw [hϑ.eq_zero ‖u‖ hu_half, hϑ.eq_zero ‖v‖ hv_half]
      simp only [zero_div, zero_smul, sub_self, norm_zero]
      exact mul_nonneg (by linarith) (norm_nonneg _)
    · rcases le_or_gt ‖u‖ (1 / 2 : ℝ) with hu_half | hu_half
      · rw [hϑ.eq_zero ‖u‖ hu_half, zero_div, zero_smul, zero_sub, norm_neg, norm_smul]
        have hv0 : 0 < ‖v‖ := by linarith
        have hpos_c : 0 ≤ ϑ ‖v‖ / (2 * ‖v‖) := div_nonneg (hϑ.nonneg _) (by positivity)
        rw [Real.norm_of_nonneg hpos_c]
        have hcancel : ϑ ‖v‖ / (2 * ‖v‖) * ‖v‖ = ϑ ‖v‖ / 2 := by
          field_simp [hv0.ne']
        rw [hcancel]
        have hϑv : ϑ ‖v‖ ≤ Lϑ * ‖u - v‖ := by
          have h1 : |ϑ ‖v‖ - ϑ ‖u‖| ≤ Lϑ * |‖v‖ - ‖u‖| := hϑ.lipschitz ‖v‖ ‖u‖
          rw [hϑ.eq_zero ‖u‖ hu_half, sub_zero, abs_of_nonneg (hϑ.nonneg _),
            abs_sub_comm] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hrev_uv hL0)
        linarith [norm_nonneg (u - v)]
      · have hu0 : 0 < ‖u‖ := by linarith
        have hv0 : 0 < ‖v‖ := by linarith
        have hsplit : (ϑ ‖u‖ / (2 * ‖u‖)) • u - (ϑ ‖v‖ / (2 * ‖v‖)) • v =
            ((ϑ ‖u‖ - ϑ ‖v‖) / 2) • (‖u‖⁻¹ • u) +
              (ϑ ‖v‖ / 2) • (‖u‖⁻¹ • u - ‖v‖⁻¹ • v) := by
          ext a
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hu0.ne', hv0.ne']
          ring
        rw [hsplit]
        have hu_unit : ‖‖u‖⁻¹ • u‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne']
        have hterm1 : ‖((ϑ ‖u‖ - ϑ ‖v‖) / 2) • (‖u‖⁻¹ • u)‖ ≤ (Lϑ / 2) * ‖u - v‖ := by
          rw [norm_smul, hu_unit, mul_one, Real.norm_eq_abs, abs_div,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have h1 := (hϑ.lipschitz ‖u‖ ‖v‖).trans (mul_le_mul_of_nonneg_left hrev_uv hL0)
          linarith
        have hterm2 : ‖(ϑ ‖v‖ / 2) • (‖u‖⁻¹ • u - ‖v‖⁻¹ • v)‖ ≤ ‖u - v‖ := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hϑ.nonneg _) zero_le_two)]
          have hunit_diff := norm_unit_sub_unit_le hu_half hv_half
          have hϑ1 := hϑ.le_one ‖v‖
          nlinarith [norm_nonneg (‖u‖⁻¹ • u - ‖v‖⁻¹ • v)]
        calc
          ‖((ϑ ‖u‖ - ϑ ‖v‖) / 2) • (‖u‖⁻¹ • u) + (ϑ ‖v‖ / 2) • (‖u‖⁻¹ • u - ‖v‖⁻¹ • v)‖
            ≤ ‖((ϑ ‖u‖ - ϑ ‖v‖) / 2) • (‖u‖⁻¹ • u)‖ +
                ‖(ϑ ‖v‖ / 2) • (‖u‖⁻¹ • u - ‖v‖⁻¹ • v)‖ := norm_add_le _ _
          _ ≤ (Lϑ / 2) * ‖u - v‖ + ‖u - v‖ := add_le_add hterm1 hterm2
          _ = ((Lϑ + 2) / 2) * ‖u - v‖ := by ring
  rcases le_total ‖N₁‖ ‖N₂‖ with h12 | h21
  · exact haux N₁ N₂ h12
  · rw [norm_sub_rev, norm_sub_rev N₁ N₂]
    exact haux N₂ N₁ h21

/-- Universal Hilbert-Schmidt squared Lipschitz bound for `directBlochMat ϑ` on all of `ℝ³`. -/
theorem matHSSq_directBlochMat_sub_le {ϑ : ℝ → ℝ} {Lϑ : ℝ}
    (hϑ : IsTextureCutoff ϑ Lϑ) (N₁ N₂ : BlochDir) :
    matHSSq (directBlochMat ϑ N₁ - directBlochMat ϑ N₂) ≤
      (Lϑ + 2) ^ 2 * ‖N₁ - N₂‖ ^ 2 := by
  have hdiff : directBlochMat ϑ N₁ - directBlochMat ϑ N₂ =
      (((ϑ ‖N₁‖ - ϑ ‖N₂‖) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ∑ a : Fin 3,
          (((ϑ ‖N₁‖ * (N₁ a / (2 * ‖N₁‖)) - ϑ ‖N₂‖ * (N₂ a / (2 * ‖N₂‖))) : ℝ) : ℂ) • pauli a := by
    ext i j
    simp only [directBlochMat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_three, smul_eq_mul]
    push_cast
    ring
  rw [hdiff, matHSSq_pauli_real]
  have hα : |(ϑ ‖N₁‖ - ϑ ‖N₂‖) / 2| ≤ (Lϑ / 2) * ‖N₁ - N₂‖ := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 := (hϑ.lipschitz ‖N₁‖ ‖N₂‖).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le N₁ N₂) hϑ.lip_nonneg)
    linarith
  have hα_sq : ((ϑ ‖N₁‖ - ϑ ‖N₂‖) / 2) ^ 2 ≤ ((Lϑ / 2) * ‖N₁ - N₂‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hα 2
  set βvec : BlochDir := (ϑ ‖N₁‖ / (2 * ‖N₁‖)) • N₁ - (ϑ ‖N₂‖ / (2 * ‖N₂‖)) • N₂
  have hβ_sum : ∑ a : Fin 3,
      (ϑ ‖N₁‖ * (N₁ a / (2 * ‖N₁‖)) - ϑ ‖N₂‖ * (N₂ a / (2 * ‖N₂‖))) ^ 2 = ‖βvec‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [βvec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    ring
  have hβ_sq : ‖βvec‖ ^ 2 ≤ (((Lϑ + 2) / 2) * ‖N₁ - N₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (blochVecPart_lipschitz hϑ N₁ N₂) 2
  rw [hβ_sum]
  have hL0 := hϑ.lip_nonneg
  calc
    2 * ((ϑ ‖N₁‖ - ϑ ‖N₂‖) / 2) ^ 2 + 2 * ‖βvec‖ ^ 2
      ≤ 2 * ((Lϑ / 2) * ‖N₁ - N₂‖) ^ 2 + 2 * (((Lϑ + 2) / 2) * ‖N₁ - N₂‖) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hα_sq zero_le_two)
          (mul_le_mul_of_nonneg_left hβ_sq zero_le_two)
    _ = ((Lϑ ^ 2 + (Lϑ + 2) ^ 2) / 2) * ‖N₁ - N₂‖ ^ 2 := by ring
    _ ≤ (Lϑ + 2) ^ 2 * ‖N₁ - N₂‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        nlinarith

/-- Universal Hilbert-Schmidt squared Lipschitz bound for `textureMat ϑ` on all of `ℝ³`. -/
theorem matHSSq_textureMat_sub_le {ϑ : ℝ → ℝ} {Lϑ : ℝ}
    (hϑ : IsTextureCutoff ϑ Lϑ) (N₁ N₂ : BlochDir) :
    matHSSq (textureMat ϑ N₁ - textureMat ϑ N₂) ≤
      (Lϑ + 2) ^ 2 * ‖N₁ - N₂‖ ^ 2 := by
  have hmap : textureMat ϑ N₁ - textureMat ϑ N₂ =
      (directBlochMat ϑ N₁ - directBlochMat ϑ N₂).map star := by
    ext i j
    simp [textureMat]
  rw [hmap, matHSSq_map_star]
  exact matHSSq_directBlochMat_sub_le hϑ N₁ N₂

theorem matHS_directBlochMat_sub_le {ϑ : ℝ → ℝ} {Lϑ : ℝ}
    (hϑ : IsTextureCutoff ϑ Lϑ) (N₁ N₂ : BlochDir) :
    matHS (directBlochMat ϑ N₁ - directBlochMat ϑ N₂) ≤
      (Lϑ + 2) * ‖N₁ - N₂‖ := by
  unfold matHS
  have hpos : 0 ≤ (Lϑ + 2) * ‖N₁ - N₂‖ :=
    mul_nonneg (by linarith [hϑ.lip_nonneg]) (norm_nonneg _)
  rw [← Real.sqrt_sq hpos]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow]
  exact matHSSq_directBlochMat_sub_le hϑ N₁ N₂

theorem matHS_textureMat_sub_le {ϑ : ℝ → ℝ} {Lϑ : ℝ}
    (hϑ : IsTextureCutoff ϑ Lϑ) (N₁ N₂ : BlochDir) :
    matHS (textureMat ϑ N₁ - textureMat ϑ N₂) ≤
      (Lϑ + 2) * ‖N₁ - N₂‖ := by
  unfold matHS
  have hpos : 0 ≤ (Lϑ + 2) * ‖N₁ - N₂‖ :=
    mul_nonneg (by linarith [hϑ.lip_nonneg]) (norm_nonneg _)
  rw [← Real.sqrt_sq hpos]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow]
  exact matHSSq_textureMat_sub_le hϑ N₁ N₂

theorem norm_textureMat_sub_act_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    (N₁ N₂ : BlochDir) (v : SpinorVec H) :
    ‖matActSpinor (textureMat ϑ N₁ - textureMat ϑ N₂) v‖ ≤
      (Lϑ + 2) * ‖N₁ - N₂‖ * ‖v‖ :=
  (norm_matActSpinor_le_matHS _ v).trans
    (mul_le_mul_of_nonneg_right (matHS_textureMat_sub_le hϑ N₁ N₂) (norm_nonneg v))

theorem norm_directBlochMat_sub_act_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    (N₁ N₂ : BlochDir) (v : SpinorVec H) :
    ‖matActSpinor (directBlochMat ϑ N₁ - directBlochMat ϑ N₂) v‖ ≤
      (Lϑ + 2) * ‖N₁ - N₂‖ * ‖v‖ :=
  (norm_matActSpinor_le_matHS _ v).trans
    (mul_le_mul_of_nonneg_right (matHS_directBlochMat_sub_le hϑ N₁ N₂) (norm_nonneg v))

/-- Spectral `ℓ² → ℓ²` operator norm Lipschitz bound `‖M(N₁) - M(N₂)‖ ≤ (Lϑ + 2) ‖N₁ - N₂‖`
on `EuclideanSpace ℂ (Fin 2)` for all `N₁, N₂ ∈ ℝ³`. -/
theorem opNorm_textureMat_sub_le {ϑ : ℝ → ℝ} {Lϑ : ℝ}
    (hϑ : IsTextureCutoff ϑ Lϑ) (N₁ N₂ : BlochDir) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (textureMat ϑ N₁ - textureMat ϑ N₂)‖ ≤
      (Lϑ + 2) * ‖N₁ - N₂‖ := by
  have hpos : 0 ≤ (Lϑ + 2) * ‖N₁ - N₂‖ :=
    mul_nonneg (by linarith [hϑ.lip_nonneg]) (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hpos fun v => ?_
  have heq : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (textureMat ϑ N₁ - textureMat ϑ N₂) v =
      matActSpinor (textureMat ϑ N₁ - textureMat ϑ N₂) v := by
    ext i
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, matActSpinor]
    ring
  rw [heq]
  exact norm_textureMat_sub_act_le hϑ N₁ N₂ v

theorem opNorm_directBlochMat_sub_le {ϑ : ℝ → ℝ} {Lϑ : ℝ}
    (hϑ : IsTextureCutoff ϑ Lϑ) (N₁ N₂ : BlochDir) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (directBlochMat ϑ N₁ - directBlochMat ϑ N₂)‖ ≤
      (Lϑ + 2) * ‖N₁ - N₂‖ := by
  have hpos : 0 ≤ (Lϑ + 2) * ‖N₁ - N₂‖ :=
    mul_nonneg (by linarith [hϑ.lip_nonneg]) (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hpos fun v => ?_
  have heq : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (directBlochMat ϑ N₁ - directBlochMat ϑ N₂) v =
      matActSpinor (directBlochMat ϑ N₁ - directBlochMat ϑ N₂) v := by
    ext i
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, matActSpinor]
    ring
  rw [heq]
  exact norm_directBlochMat_sub_act_le hϑ N₁ N₂ v

/-- Canonical universal Lipschitz bound `‖textureM N₁ - textureM N₂‖_op ≤ 18 ‖N₁ - N₂‖`. -/
theorem opNorm_textureM_sub_le (N₁ N₂ : BlochDir) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (textureM N₁ - textureM N₂)‖ ≤
      18 * ‖N₁ - N₂‖ := by
  simpa only [textureM, (by norm_num : (16 : ℝ) + 2 = 18)] using
    opNorm_textureMat_sub_le isTextureCutoff_textureCutoff N₁ N₂

/-- Canonical universal Hilbert-Schmidt Lipschitz bound `matHS (textureM N₁ - textureM N₂) ≤ 18 ‖N₁ - N₂‖`. -/
theorem matHS_textureM_sub_le (N₁ N₂ : BlochDir) :
    matHS (textureM N₁ - textureM N₂) ≤ 18 * ‖N₁ - N₂‖ := by
  simpa only [textureM, (by norm_num : (16 : ℝ) + 2 = 18)] using
    matHS_textureMat_sub_le isTextureCutoff_textureCutoff N₁ N₂

end WeakExchange
