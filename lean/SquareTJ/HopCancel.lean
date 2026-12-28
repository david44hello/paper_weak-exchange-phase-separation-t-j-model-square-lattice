-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardDoping.Spin.Algebra
public import HubbardTexture.Line.Defs
import Mathlib

/-!
# Lemma 5.4 (`h:lem:hop`): four algebraic steps for vectors in `ℂ²` and real weights

Proved here, without further hypotheses, are four algebraic steps of the proof of Lemma 5.4.
Missing is the lemma itself: no state of many spins, no label and no operator `T_ω` occurs here.
The bound for spin states is `SurfaceHop.lemma_5_4_sector_bound`, which is also only a part.
1. `delta_cancel_bound`: Equation `(5.4)` — expanding `Φ` in the orthonormal basis `(ξ, ξ⊥)`
   cancels the single-cell direction `χ_D` up to `(ϑ(|N|) - 1)`, leaving only
   `C ‖⟨ξ⊥, Φ⟩‖² + C · 1(|N| < 3/4) ‖Φ‖²`.
2. `perp_proj_le_linear_N`: for any unit spinor `ξ` with Bloch vector `N / |N|` (`|N| ≥ 3/4`),
   `‖⟨ξ⊥, Φ⟩‖² ≤ ⟨Φ, ((1 + |N|²)/2 - N · σ) Φ⟩`, and for all `N ∈ ℝ³` the right-hand side is
   nonnegative (`≥ (1/2) (1 - |N|)² ‖Φ‖²`).
3. `first_order_e_cancel`: the exact cancellation of first-order terms in `e_{D'} = 1 / (j_{D'} + 1)`
   showing that the window-averaged spin-direction uncertainty is
   `≤ (1/2) (∑ w_i e_i)² + ∑ w_i² e_i + 2 w_bad` (its size in terms of `l` and `ϱ` is not estimated here).
4. `one_sub_norm_sq_eq_angle`: `1 - |∑ w_i n_i|² = 2 ∑_{i,j} w_i w_j t(χ_i, χ_j)`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.HopCancel

open HubbardDoping.Spin
open HubbardTexture (sq2)
open scoped BigOperators Matrix ComplexConjugate

private lemma sq2_nn (v : Fin 2 → ℂ) : 0 ≤ sq2 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma sigma_quad_re (v : Fin 2 → ℂ) :
    (star v ⬝ᵥ sigma 0 *ᵥ v).re = 2 * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) ∧
    (star v ⬝ᵥ sigma 1 *ᵥ v).re = 2 * ((v 0).re * (v 1).im - (v 0).im * (v 1).re) ∧
    (star v ⬝ᵥ sigma 2 *ᵥ v).re =
      ((v 0).re * (v 0).re + (v 0).im * (v 0).im) -
      ((v 1).re * (v 1).re + (v 1).im * (v 1).im) := by
  have h0 : star v ⬝ᵥ sigma 0 *ᵥ v = conj (v 0) * v 1 + conj (v 1) * v 0 := by
    simp [dotProduct, Matrix.mulVec, sigma, Fin.sum_univ_two]
  have h1 : star v ⬝ᵥ sigma 1 *ᵥ v = (-Complex.I) * (conj (v 0) * v 1) + Complex.I * (conj (v 1) * v 0) := by
    simp [dotProduct, Matrix.mulVec, sigma, Fin.sum_univ_two]; ring
  have h2 : star v ⬝ᵥ sigma 2 *ᵥ v = conj (v 0) * v 0 - conj (v 1) * v 1 := by
    simp [dotProduct, Matrix.mulVec, sigma, Fin.sum_univ_two]; ring
  rw [h0, h1, h2]
  refine ⟨?_, ?_, ?_⟩ <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

private lemma sq2_expand (v : Fin 2 → ℂ) :
    sq2 v = ((v 0).re * (v 0).re + (v 0).im * (v 0).im) +
      ((v 1).re * (v 1).re + (v 1).im * (v 1).im) := by
  simp only [sq2, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]

/-- Orthonormal basis expansion in `ℂ²`: if `sq2 ξ = 1`, then `Φ = ip ξ Φ • ξ + ip (perp ξ) Φ • perp ξ`
and `sq2 Φ = ‖ip ξ Φ‖² + ‖ip (perp ξ) Φ‖²`. -/
lemma spinor_ortho_decomp {ξ : Fin 2 → ℂ} (hξ : sq2 ξ = 1) (Φ : Fin 2 → ℂ) :
    Φ = ip ξ Φ • ξ + ip (perp ξ) Φ • perp ξ := by
  have hsq : ((ξ 0).re * (ξ 0).re + (ξ 0).im * (ξ 0).im) +
      ((ξ 1).re * (ξ 1).re + (ξ 1).im * (ξ 1).im) = 1 := by
    rw [← sq2_expand]; exact hξ
  have h1 : conj (ξ 0) * ξ 0 + conj (ξ 1) * ξ 1 = 1 := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re]
      linarith
    · simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_im]
      ring
  funext i
  fin_cases i
  · change Φ 0 = (ip ξ Φ • ξ + ip (perp ξ) Φ • perp ξ) 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ip, dotProduct, perp,
      Fin.sum_univ_two, Pi.star_apply, Complex.star_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_neg, starRingEnd_self_apply]
    linear_combination -(Φ 0 * h1)
  · change Φ 1 = (ip ξ Φ • ξ + ip (perp ξ) Φ • perp ξ) 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ip, dotProduct, perp,
      Fin.sum_univ_two, Pi.star_apply, Complex.star_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_neg, starRingEnd_self_apply]
    linear_combination -(Φ 1 * h1)

/-- Cauchy-Schwarz for `ℂ²`: `‖ip χ Φ‖ ≤ ‖χ‖ * ‖Φ‖`, squared as `‖ip χ Φ‖² ≤ sq2 χ * sq2 Φ`. -/
lemma norm_ip_sq_le (χ Φ : Fin 2 → ℂ) : ‖ip χ Φ‖ ^ 2 ≤ sq2 χ * sq2 Φ := by
  have h : sq2 χ * sq2 Φ - ‖ip χ Φ‖ ^ 2 = ‖χ 0 * Φ 1 - χ 1 * Φ 0‖ ^ 2 := by
    simp only [sq2, ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
      Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  linarith [sq_nonneg ‖χ 0 * Φ 1 - χ 1 * Φ 0‖]

/-- **Equation `(5.4)` (`delta_cancel_bound`)**:
for unit spinors `χ_D, ξ`, cutoff `ϑ ∈ [0, 1]` with `ϑ = 1` when `normN ≥ 3/4`, and `Φ : ℂ²`:
`sq2 ((ϑ : ℂ) • (ip χ_D ξ • Φ) - ip χ_D Φ • ξ) ≤ 8 * ‖ip (perp ξ) Φ‖² + 2 * (if normN < 3/4 then sq2 Φ else 0)`. -/
theorem delta_cancel_bound {χD ξ : Fin 2 → ℂ} (hχD : sq2 χD = 1) (hξ : sq2 ξ = 1)
    {ϑ normN : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) (hϑ_eq : 3 / 4 ≤ normN → ϑ = 1)
    (Φ : Fin 2 → ℂ) :
    let Δ := ((ϑ : ℂ) * ip χD ξ) • Φ - ip χD Φ • ξ
    sq2 Δ ≤ 8 * ‖ip (perp ξ) Φ‖ ^ 2 + 2 * (if normN < 3 / 4 then sq2 Φ else 0) := by
  intro Δ
  have hΦ := spinor_ortho_decomp hξ Φ
  have hip_Φ : ip χD Φ = ip ξ Φ * ip χD ξ + ip (perp ξ) Φ * ip χD (perp ξ) := by
    conv_lhs => rw [hΦ]
    simp only [ip, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    ring
  have hΔ_eq : Δ = (((ϑ : ℂ) - 1) * ip χD ξ * ip ξ Φ) • ξ +
      ((ϑ : ℂ) * ip χD ξ * ip (perp ξ) Φ) • perp ξ -
      (ip (perp ξ) Φ * ip χD (perp ξ)) • ξ := by
    dsimp only [Δ]
    rw [hip_Φ]
    conv_lhs => arg 1; arg 2; rw [hΦ]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hperp_sq2 : sq2 (perp ξ) = 1 := by
    simp only [sq2, perp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_neg, Complex.norm_conj]
    have := hξ; simp only [sq2, Fin.sum_univ_two] at this; linarith
  have hchi_xi : ‖ip χD ξ‖ ^ 2 ≤ 1 := by
    have := norm_ip_sq_le χD ξ; rw [hχD, hξ, mul_one] at this; exact this
  have hchi_perp : ‖ip χD (perp ξ)‖ ^ 2 ≤ 1 := by
    have := norm_ip_sq_le χD (perp ξ); rw [hχD, hperp_sq2, mul_one] at this; exact this
  have hxi_Φ : ‖ip ξ Φ‖ ^ 2 ≤ sq2 Φ := by
    have := norm_ip_sq_le ξ Φ; rw [hξ, one_mul] at this; exact this
  have hperp_Φ_nn : 0 ≤ ‖ip (perp ξ) Φ‖ ^ 2 := sq_nonneg _
  have hΦ_nn : 0 ≤ sq2 Φ := sq2_nn Φ
  -- Orthogonality of `ξ` and `perp ξ`: `sq2 (a • ξ + b • perp ξ) = ‖a‖² + ‖b‖²`
  have hortho : ∀ a b : ℂ, sq2 (a • ξ + b • perp ξ) = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    intro a b
    have hdot : conj (ξ 0) * perp ξ 0 + conj (ξ 1) * perp ξ 1 = 0 := by
      simp [perp]; ring
    have h1 : sq2 (a • ξ + b • perp ξ) =
        ‖a‖ ^ 2 * sq2 ξ + ‖b‖ ^ 2 * sq2 (perp ξ) +
        2 * (conj a * b * (conj (ξ 0) * perp ξ 0 + conj (ξ 1) * perp ξ 1)).re := by
      simp only [sq2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [h1, hξ, hperp_sq2, hdot, mul_zero, Complex.zero_re]
    ring
  have hΔ_ortho : Δ = (((ϑ : ℂ) - 1) * ip χD ξ * ip ξ Φ - ip (perp ξ) Φ * ip χD (perp ξ)) • ξ +
      ((ϑ : ℂ) * ip χD ξ * ip (perp ξ) Φ) • perp ξ := by
    rw [hΔ_eq]; funext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hΔ_ortho, hortho]
  have hterm2 : ‖(ϑ : ℂ) * ip χD ξ * ip (perp ξ) Φ‖ ^ 2 ≤ ‖ip (perp ξ) Φ‖ ^ 2 := by
    rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_of_nonneg hϑ0]
    have hϑsq : ϑ ^ 2 ≤ 1 := by nlinarith
    have hprod : ϑ ^ 2 * ‖ip χD ξ‖ ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg ‖ip χD ξ‖]
    nlinarith
  by_cases hlt : normN < 3 / 4
  · simp only [hlt, ite_true]
    have hsub_le : ‖((ϑ : ℂ) - 1) * ip χD ξ * ip ξ Φ - ip (perp ξ) Φ * ip χD (perp ξ)‖ ^ 2 ≤
        2 * ‖((ϑ : ℂ) - 1) * ip χD ξ * ip ξ Φ‖ ^ 2 + 2 * ‖ip (perp ξ) Φ * ip χD (perp ξ)‖ ^ 2 := by
      have htri : ‖((ϑ : ℂ) - 1) * ip χD ξ * ip ξ Φ - ip (perp ξ) Φ * ip χD (perp ξ)‖ ≤
          ‖((ϑ : ℂ) - 1) * ip χD ξ * ip ξ Φ‖ + ‖ip (perp ξ) Φ * ip χD (perp ξ)‖ :=
        norm_sub_le _ _
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
        sq_nonneg (‖((ϑ : ℂ) - 1) * ip χD ξ * ip ξ Φ‖ - ‖ip (perp ξ) Φ * ip χD (perp ξ)‖)]
    have ha1 : ‖((ϑ : ℂ) - 1) * ip χD ξ * ip ξ Φ‖ ^ 2 ≤ sq2 Φ := by
      rw [norm_mul, norm_mul, mul_pow, mul_pow]
      have hϑm : ‖(ϑ : ℂ) - 1‖ ^ 2 ≤ 1 := by
        rw [show (ϑ : ℂ) - 1 = ((ϑ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
        nlinarith
      have h1 : ‖(ϑ : ℂ) - 1‖ ^ 2 * ‖ip χD ξ‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖ip χD ξ‖]
      nlinarith
    have ha2 : ‖ip (perp ξ) Φ * ip χD (perp ξ)‖ ^ 2 ≤ ‖ip (perp ξ) Φ‖ ^ 2 := by
      rw [norm_mul, mul_pow]; nlinarith
    linarith
  · simp only [hlt, ite_false, mul_zero, add_zero]
    have hge : 3 / 4 ≤ normN := not_lt.mp hlt
    have hϑ1_eq : ϑ = 1 := hϑ_eq hge
    have hterm1 : ‖((ϑ : ℂ) - 1) * ip χD ξ * ip ξ Φ - ip (perp ξ) Φ * ip χD (perp ξ)‖ ^ 2 ≤
        ‖ip (perp ξ) Φ‖ ^ 2 := by
      rw [hϑ1_eq, Complex.ofReal_one, sub_self, zero_mul, zero_mul, zero_sub, norm_neg,
        norm_mul, mul_pow]
      nlinarith
    linarith

/-- **Operator positivity and upper bound for `‖⟨ξ⊥, Φ⟩‖²`**:
for any vector `N : Fin 3 → ℝ` with `r = √(∑ a, (N a)²)` and any `Φ : ℂ²`:
1. `(1/2) (1 - r)² sq2 Φ ≤ ((1 + r²) / 2) sq2 Φ - ∑ a, N a * (star Φ ⬝ᵥ sigma a *ᵥ Φ).re` (for ALL `N`).
2. If `r ≥ 3/4` and `ξ` is a unit spinor with Bloch vector `nvec ξ = r⁻¹ • N`, then
   `‖ip (perp ξ) Φ‖² ≤ ((1 + r²) / 2) sq2 Φ - ∑ a, N a * (star Φ ⬝ᵥ sigma a *ᵥ Φ).re`. -/
theorem perp_proj_le_linear_N (N : Fin 3 → ℝ) (Φ : Fin 2 → ℂ) :
    let r2 := ∑ a : Fin 3, (N a) ^ 2
    let r := Real.sqrt r2
    let dotN := ∑ a : Fin 3, N a * (star Φ ⬝ᵥ sigma a *ᵥ Φ).re
    (1 / 2 : ℝ) * (1 - r) ^ 2 * sq2 Φ ≤ ((1 + r2) / 2) * sq2 Φ - dotN ∧
    (∀ ξ : Fin 2 → ℂ, sq2 ξ = 1 → (3 / 4 : ℝ) ≤ r → (∀ a : Fin 3, nvec ξ a = N a / r) →
      ‖ip (perp ξ) Φ‖ ^ 2 ≤ ((1 + r2) / 2) * sq2 Φ - dotN) := by
  intro r2 r dotN
  have hr2_nn : 0 ≤ r2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr_sq : r ^ 2 = r2 := Real.sq_sqrt hr2_nn
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg r2
  have hΦ_nn : 0 ≤ sq2 Φ := sq2_nn Φ
  -- By Cauchy-Schwarz, `|dotN| ≤ r * sq2 Φ` because `∑ a, (nvec Φ a)² = (sq2 Φ)²`
  have hbloch_Φ : ∑ a : Fin 3, ((star Φ ⬝ᵥ sigma a *ᵥ Φ).re) ^ 2 = (sq2 Φ) ^ 2 := by
    obtain ⟨h0, h1, h2⟩ := sigma_quad_re Φ
    rw [Fin.sum_univ_three, h0, h1, h2, sq2_expand]
    ring
  have hcs : dotN ^ 2 ≤ r2 * (sq2 Φ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
      N (fun a => (star Φ ⬝ᵥ sigma a *ᵥ Φ).re)
    rwa [hbloch_Φ] at h
  have hdot_le : dotN ≤ r * sq2 Φ := by
    have hsq : dotN ^ 2 ≤ (r * sq2 Φ) ^ 2 := by rw [mul_pow, hr_sq]; exact hcs
    have hprod_nn : 0 ≤ r * sq2 Φ := mul_nonneg hr_nn hΦ_nn
    nlinarith [sq_nonneg (r * sq2 Φ - dotN), sq_nonneg (r * sq2 Φ + dotN)]
  constructor
  · have : ((1 + r2) / 2) * sq2 Φ - r * sq2 Φ = (1 / 2 : ℝ) * (1 - r) ^ 2 * sq2 Φ := by
      rw [← hr_sq]; ring
    linarith
  · intro ξ hξ hr34 hnvec
    have hr_pos : 0 < r := by linarith
    -- Exact identity: `‖ip (perp ξ) Φ‖² = (1/2) (sq2 Φ - ∑ a, nvec ξ a * (star Φ ⬝ᵥ sigma a *ᵥ Φ).re)`
    have hperp_id : ‖ip (perp ξ) Φ‖ ^ 2 =
        (1 / 2 : ℝ) * (sq2 Φ - ∑ a : Fin 3, nvec ξ a * (star Φ ⬝ᵥ sigma a *ᵥ Φ).re) := by
      have hξr : ((ξ 0).re * (ξ 0).re + (ξ 0).im * (ξ 0).im) +
          ((ξ 1).re * (ξ 1).re + (ξ 1).im * (ξ 1).im) = 1 := by
        rw [← sq2_expand]; exact hξ
      obtain ⟨hξ0, hξ1, hξ2⟩ := sigma_quad_re ξ
      obtain ⟨hΦ0, hΦ1, hΦ2⟩ := sigma_quad_re Φ
      have hnv : ∑ a : Fin 3, nvec ξ a * (star Φ ⬝ᵥ sigma a *ᵥ Φ).re =
          (star ξ ⬝ᵥ sigma 0 *ᵥ ξ).re * (star Φ ⬝ᵥ sigma 0 *ᵥ Φ).re +
          (star ξ ⬝ᵥ sigma 1 *ᵥ ξ).re * (star Φ ⬝ᵥ sigma 1 *ᵥ Φ).re +
          (star ξ ⬝ᵥ sigma 2 *ᵥ ξ).re * (star Φ ⬝ᵥ sigma 2 *ᵥ Φ).re := by
        rw [Fin.sum_univ_three]; rfl
      rw [hnv, hξ0, hξ1, hξ2, hΦ0, hΦ1, hΦ2, sq2_expand]
      have hip_val : ‖ip (perp ξ) Φ‖ ^ 2 =
          ‖(-(ξ 1) * Φ 0 + ξ 0 * Φ 1)‖ ^ 2 := by
        congr 1
        simp only [ip, perp, dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
          Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, starRingEnd_self_apply]
      rw [hip_val]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im]
      linear_combination (1 / 2 : ℝ) * (((Φ 0).re * (Φ 0).re + (Φ 0).im * (Φ 0).im) +
        ((Φ 1).re * (Φ 1).re + (Φ 1).im * (Φ 1).im)) * hξr
    have hsum_eq : ∑ a : Fin 3, nvec ξ a * (star Φ ⬝ᵥ sigma a *ᵥ Φ).re = dotN / r := by
      dsimp only [dotN]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => by rw [hnvec a]; ring
    rw [hperp_id, hsum_eq]
    have h1 : (1 / 2 : ℝ) * (sq2 Φ - dotN / r) ≤ r * sq2 Φ - dotN := by
      have hfac : 0 ≤ r * sq2 Φ - dotN := sub_nonneg.mpr hdot_le
      have hrewrite : (1 / 2 : ℝ) * (sq2 Φ - dotN / r) =
          (1 / (2 * r)) * (r * sq2 Φ - dotN) := by field_simp [hr_pos.ne']
      rw [hrewrite]
      have hinv : 1 / (2 * r) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith
    have h2 : r * sq2 Φ - dotN ≤ ((1 + r2) / 2) * sq2 Φ - dotN := by
      nlinarith [sq_nonneg (r - 1), hr_sq]
    linarith

/-- **Exact First-Order `e_{D'}` Cancellation (Lemma 5.4 heart)**:
for any finite index set `ι`, weights `w : ι → ℝ` with `w ≥ 0` and `∑ w = 1`, `e : ι → ℝ` with
`0 ≤ e ≤ 1`, and good subset `G : Finset ι` with `w_bad = ∑_{i ∉ G} w i`:
`(1/2)(1 + ∑ w_i² + (1 - ∑ w_i e_i)² - ∑ w_i² (1 - e_i)²) - ∑_{i ∈ G} w_i (1 - e_i) + w_bad ≤ (1/2)(∑ w_i e_i)² + ∑ w_i² e_i + 2 w_bad`. -/
theorem first_order_e_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w e : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (he0 : ∀ i, 0 ≤ e i) (he1 : ∀ i, e i ≤ 1) (G : Finset ι) :
    let w_bad := ∑ i ∈ Finset.univ \ G, w i
    (1 / 2 : ℝ) * (1 + (∑ i, (w i) ^ 2) + (1 - ∑ i, w i * e i) ^ 2 -
        ∑ i, (w i) ^ 2 * (1 - e i) ^ 2) -
      (∑ i ∈ G, w i * (1 - e i)) + w_bad ≤
    (1 / 2 : ℝ) * (∑ i, w i * e i) ^ 2 + (∑ i, (w i) ^ 2 * e i) + 2 * w_bad := by
  intro w_bad
  have hsplit : ∑ i : ι, w i * (1 - e i) =
      (∑ i ∈ G, w i * (1 - e i)) + (∑ i ∈ Finset.univ \ G, w i * (1 - e i)) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ G)]
  have hbad_le : ∑ i ∈ Finset.univ \ G, w i * (1 - e i) ≤ w_bad := by
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [hw i, he0 i]
  have htot : ∑ i : ι, w i * (1 - e i) = 1 - ∑ i, w i * e i := by
    have : ∑ i : ι, w i * (1 - e i) = (∑ i, w i) - ∑ i, w i * e i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hw1]
  have hsq_id : (∑ i, (w i) ^ 2) - (∑ i, (w i) ^ 2 * (1 - e i) ^ 2) =
      2 * (∑ i, (w i) ^ 2 * e i) - ∑ i, (w i) ^ 2 * (e i) ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hneg_nn : 0 ≤ ∑ i, (w i) ^ 2 * (e i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

/-- **Second-term angle identity in Lemma 5.4**:
if `w ≥ 0`, `∑ w = 1`, `sq2 (χ i) = 1` for all `i`, and `N a = ∑ i, w i * nvec (χ i) a`, then
`1 - ∑ a, (N a)² = 2 * ∑ i, ∑ j, w i * w j * angle (χ i) (χ j)`. -/
theorem one_sub_norm_sq_eq_angle {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw1 : ∑ i, w i = 1) (χ : ι → Fin 2 → ℂ) (hχ : ∀ i, sq2 (χ i) = 1) :
    1 - ∑ a : Fin 3, (∑ i, w i * nvec (χ i) a) ^ 2 =
      2 * ∑ i, ∑ j, w i * w j * angle (χ i) (χ j) := by
  -- For unit spinors χ, χ', `∑ a, nvec χ a * nvec χ' a = 1 - 2 * angle χ χ'`
  have hdot_angle : ∀ u v : Fin 2 → ℂ, sq2 u = 1 → sq2 v = 1 →
      ∑ a : Fin 3, nvec u a * nvec v a = 1 - 2 * angle u v := by
    intro u v hu hv
    have hu' : ((u 0).re * (u 0).re + (u 0).im * (u 0).im) +
        ((u 1).re * (u 1).re + (u 1).im * (u 1).im) = 1 := by
      rw [← sq2_expand]; exact hu
    have hv' : ((v 0).re * (v 0).re + (v 0).im * (v 0).im) +
        ((v 1).re * (v 1).re + (v 1).im * (v 1).im) = 1 := by
      rw [← sq2_expand]; exact hv
    obtain ⟨hu0, hu1, hu2⟩ := sigma_quad_re u
    obtain ⟨hv0, hv1, hv2⟩ := sigma_quad_re v
    rw [Fin.sum_univ_three]
    change (star u ⬝ᵥ sigma 0 *ᵥ u).re * (star v ⬝ᵥ sigma 0 *ᵥ v).re +
        (star u ⬝ᵥ sigma 1 *ᵥ u).re * (star v ⬝ᵥ sigma 1 *ᵥ v).re +
        (star u ⬝ᵥ sigma 2 *ᵥ u).re * (star v ⬝ᵥ sigma 2 *ᵥ v).re = 1 - 2 * angle u v
    rw [hu0, hu1, hu2, hv0, hv1, hv2]
    unfold angle
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
      Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    have huv : (((u 0).re * (u 0).re + (u 0).im * (u 0).im) +
        ((u 1).re * (u 1).re + (u 1).im * (u 1).im)) *
        (((v 0).re * (v 0).re + (v 0).im * (v 0).im) +
        ((v 1).re * (v 1).re + (v 1).im * (v 1).im)) = 1 := by
      rw [hu', hv', mul_one]
    linear_combination -huv
  have hN2 : ∑ a : Fin 3, (∑ i, w i * nvec (χ i) a) ^ 2 =
      ∑ i, ∑ j, w i * w j * (∑ a : Fin 3, nvec (χ i) a * nvec (χ j) a) := by
    have h1 : ∀ a : Fin 3, (∑ i, w i * nvec (χ i) a) ^ 2 =
        ∑ i, ∑ j, w i * w j * (nvec (χ i) a * nvec (χ j) a) := fun a => by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
  rw [hN2]
  have h2 : ∑ i, ∑ j, w i * w j * (∑ a : Fin 3, nvec (χ i) a * nvec (χ j) a) =
      (∑ i, ∑ j, w i * w j) - 2 * ∑ i, ∑ j, w i * w j * angle (χ i) (χ j) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, hdot_angle (χ i) (χ j) (hχ i) (hχ j)]
    ring
  have hsum_w : ∑ i, ∑ j, w i * w j = 1 := by
    simp_rw [← Finset.mul_sum, hw1, mul_one, hw1]
  rw [h2, hsum_w]
  ring

end SquareTJ.HopCancel
