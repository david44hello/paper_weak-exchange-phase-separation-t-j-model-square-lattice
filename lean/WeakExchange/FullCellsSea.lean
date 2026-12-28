-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullCellsTrace
import Mathlib

/-!
# Reference smoothed Fermi-ball evaluation and uniform-in-`R` sea energy bound

Establishes:
* public rescaled mass, gradient energy, and target continuum functional definitions
  (`smoothedMass`, `smoothedGradEnergy`, `targetBulkEnergy`);
* constructive properties of the discrete Fourier symbol `convSymbol` of `whitneyConvKernel`:
  `0 ≤ convSymbol ≤ 1` and `1 - convSymbol² ≤ (a_c / R)² ‖p‖²`;
* exact evaluation of the continuum Fermi-ball excess integral
  `∫_{‖p‖² < κ_d} (κ_d - ‖p‖²) dμ_mom = exchangeDensity d.toNat`;
* exact Fourier integral evaluation of diagonal and nearest-neighbor entries of
  `refSmoothedMatrix` on deep-interior sites (when `4 * 2^kc ≤ L`, uniformly in `R`);
* uniform-in-`R` modulated energy bound for `refSmoothedMatrix` on `Y`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface
open HubbardTexture (Mom sq2)
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-! ### Rescaled mass, gradient energy, and target functional on a region `Y` -/

section EnergyDefs

/-- Rescaled mass `∫_Y ‖H‖_*² dx = ∑_{x ∈ Y} ∑_{s, k} ‖H((x, s), k)‖²` (the site volume `R⁻ᵈ`
cancels the `Rᵈ` density factor in `‖·‖_*²`). -/
def smoothedMass (d : Dim) {L : ℕ} {α : Type*} [Fintype α]
    (Y : Region d L) (H : Matrix (Orb d L) α ℂ) : ℝ :=
  ∑ x ∈ Y, ∑ s : Fin 2, ∑ k : α, ‖H (x, s) k‖ ^ 2

/-- Rescaled gradient energy `∫_Y ‖∇ H‖_*² dx = R² ∑_a ∑_{x ∈ Y} ∑_{s, k} ‖H(x + e_a, s, k) - H(x, s, k)‖²`. -/
def smoothedGradEnergy (d : Dim) {L : ℕ} [NeZero L] {α : Type*} [Fintype α]
    (R : ℝ) (Y : Region d L) (H : Matrix (Orb d L) α ℂ) : ℝ :=
  R ^ 2 * ∑ a : Fin d.toNat, ∑ x ∈ Y, ∑ s : Fin 2, ∑ k : α,
    ‖H (x + Pi.single a 1, s) k - H (x, s) k‖ ^ 2

/-- Target continuum bulk + modulation gradient energy
`∫_Y (-a φ² + ρ_F |∇ φ|²) dx = R⁻ᵈ ∑_{x ∈ Y} (-a φ(x)² + ρ_* ∑_a (R (φ(x + e_a) - φ(x)))²)`
on the right-hand side of Lemma 12.3. -/
def targetBulkEnergy (d : Dim) {L : ℕ} [NeZero L]
    (R : ℝ) (φ : Sites d L → ℝ) (Y : Region d L) : ℝ :=
  (∑ x ∈ Y, (-exchangeDensity d.toNat * (φ x) ^ 2 +
    rhoStarConst d * ∑ a : Fin d.toNat, (R * (φ (x + Pi.single a 1) - φ x)) ^ 2)) / R ^ d.toNat

lemma smoothedMass_modulated_eq {d : Dim} {L : ℕ} [NeZero L] {α : Type*} [Fintype α]
    (Y : Region d L) (φ : Sites d L → ℝ) (G : Matrix (Orb d L) α ℂ) :
    smoothedMass d Y (scalarSiteDiag d L φ * G) =
      ∑ x ∈ Y, (φ x) ^ 2 * ∑ s : Fin 2, ((G * Gᴴ) (x, s) (x, s)).re := by
  unfold smoothedMass
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp_rw [scalarSiteDiag, Matrix.diagonal_mul]
  rw [Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1
  rw [mul_comm (G (x, s) k), RCLike.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]

lemma smoothedGradEnergy_modulated_eq {d : Dim} {L : ℕ} [NeZero L] {α : Type*} [Fintype α]
    {R : ℝ} (hR : 0 ≤ R) (Y : Region d L) (φ : Sites d L → ℝ) (G : Matrix (Orb d L) α ℂ) :
    smoothedGradEnergy d R Y (scalarSiteDiag d L φ * G) =
      ∑ a : Fin d.toNat, ∑ x ∈ Y, ∑ s : Fin 2,
        let Dφ := scaledDiffMat d L a R * scalarSiteDiag d L φ
        (((Dφ * G) * (Dφ * G)ᴴ) (x, s) (x, s)).re := by
  unfold smoothedGradEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  let Dφ := scaledDiffMat d L a R * scalarSiteDiag d L φ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  conv_rhs => simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hentry : (Dφ * G) (x, s) k =
      (R : ℂ) * ((scalarSiteDiag d L φ * G) (x + Pi.single a 1, s) k -
        (scalarSiteDiag d L φ * G) (x, s) k) := by
    dsimp only [Dφ]
    rw [Matrix.mul_assoc]
    exact scaledDiffMat_mul_apply a R (scalarSiteDiag d L φ * G) (x, s) k
  change R ^ 2 * ‖_‖ ^ 2 = ((Dφ * G) (x, s) k * star ((Dφ * G) (x, s) k)).re
  rw [mul_comm ((Dφ * G) (x, s) k), RCLike.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re, hentry, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hR, mul_pow]

end EnergyDefs

/-! ### Discrete Fourier symbol of `whitneyConvKernel` -/

section ConvSymbol

/-- Elementary cosine bound `2 (1 - cos θ) ≤ θ²`. -/
lemma two_mul_one_sub_cos_le_sq (θ : ℝ) : 2 * (1 - Real.cos θ) ≤ θ ^ 2 := by
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.sin_sq (θ / 2)
    have h3 : 2 * (θ / 2) = θ := by ring
    rw [h3] at h1
    linarith
  have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith

/-- One-dimensional discrete box-convolution Fourier symbol
`a_c⁻² |∑_{r = 0}^{a_c - 1} e^{i r u}|²`. -/
def boxSymbol1D (ac : ℕ) (u : ℝ) : ℝ :=
  ((ac : ℝ)⁻¹) ^ 2 *
    ‖∑ r ∈ Finset.range ac, Complex.exp (Complex.I * (((r : ℝ) * u : ℝ) : ℂ))‖ ^ 2

/-- `d`-dimensional Fourier symbol `g_{a_c, R}(p) = ∏_{j=1}^d boxSymbol1D a_c (p_j / R)`
of `whitneyConvKernel`. -/
def convSymbol (d : Dim) (ac : ℕ) (R : ℝ) (p : Mom d.toNat) : ℝ :=
  ∏ j : Fin d.toNat, boxSymbol1D ac (p j / R)

private lemma norm_exp_I_mul_real (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

lemma boxSymbol1D_nonneg (ac : ℕ) (u : ℝ) : 0 ≤ boxSymbol1D ac u := by
  unfold boxSymbol1D
  positivity

lemma boxSymbol1D_le_one (ac : ℕ) (u : ℝ) : boxSymbol1D ac u ≤ 1 := by
  unfold boxSymbol1D
  by_cases hac : ac = 0
  · subst hac; simp
  · have hac_pos : (0 : ℝ) < (ac : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hac)
    have hsum : ‖∑ r ∈ Finset.range ac, Complex.exp (Complex.I * (((r : ℝ) * u : ℝ) : ℂ))‖ ≤
        (ac : ℝ) := by
      calc ‖∑ r ∈ Finset.range ac, Complex.exp (Complex.I * (((r : ℝ) * u : ℝ) : ℂ))‖
          ≤ ∑ r ∈ Finset.range ac, ‖Complex.exp (Complex.I * (((r : ℝ) * u : ℝ) : ℂ))‖ :=
            norm_sum_le _ _
        _ = ∑ _r ∈ Finset.range ac, (1 : ℝ) :=
            Finset.sum_congr rfl fun r _ => norm_exp_I_mul_real ((r : ℝ) * u)
        _ = (ac : ℝ) := by simp
    calc ((ac : ℝ)⁻¹) ^ 2 *
          ‖∑ r ∈ Finset.range ac, Complex.exp (Complex.I * (((r : ℝ) * u : ℝ) : ℂ))‖ ^ 2
        ≤ ((ac : ℝ)⁻¹) ^ 2 * (ac : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsum 2) (sq_nonneg _)
      _ = 1 := by field_simp

lemma one_sub_boxSymbol1D_le {ac : ℕ} (hac : 1 ≤ ac) (u : ℝ) :
    1 - boxSymbol1D ac u ≤ (1 / 2 : ℝ) * ((ac : ℝ) * u) ^ 2 := by
  have hac_pos : (0 : ℝ) < (ac : ℝ) := by exact_mod_cast hac
  have hac_ne : (ac : ℝ) ≠ 0 := hac_pos.ne'
  let z (r : ℕ) : ℂ := Complex.exp (Complex.I * (((r : ℝ) * u : ℝ) : ℂ))
  have hnorm_sq : ‖∑ r ∈ Finset.range ac, z r‖ ^ 2 =
      ∑ r₁ ∈ Finset.range ac, ∑ r₂ ∈ Finset.range ac,
        Real.cos (((r₂ : ℝ) - (r₁ : ℝ)) * u) := by
    have h1 : ‖∑ r ∈ Finset.range ac, z r‖ ^ 2 =
        (conj (∑ r₁ ∈ Finset.range ac, z r₁) * (∑ r₂ ∈ Finset.range ac, z r₂)).re := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h1, map_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    dsimp only [z]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have harg : conj (Complex.I * (((r₁ : ℝ) * u : ℝ) : ℂ)) +
        Complex.I * (((r₂ : ℝ) * u : ℝ) : ℂ) =
        ((((r₂ : ℝ) - (r₁ : ℝ)) * u : ℝ) : ℂ) * Complex.I := by
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_mul,
        Complex.ofReal_sub]
      ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have hones : (ac : ℝ) ^ 2 =
      ∑ _r₁ ∈ Finset.range ac, ∑ _r₂ ∈ Finset.range ac, (1 : ℝ) := by
    simp [sq]
  have hid : 1 - boxSymbol1D ac u =
      ((ac : ℝ)⁻¹) ^ 2 *
        ∑ r₁ ∈ Finset.range ac, ∑ r₂ ∈ Finset.range ac,
          (1 - Real.cos (((r₂ : ℝ) - (r₁ : ℝ)) * u)) := by
    unfold boxSymbol1D
    change 1 - ((ac : ℝ)⁻¹) ^ 2 * ‖∑ r ∈ Finset.range ac, z r‖ ^ 2 = _
    rw [hnorm_sq]
    have hsub : (∑ r₁ ∈ Finset.range ac, ∑ r₂ ∈ Finset.range ac,
          (1 - Real.cos (((r₂ : ℝ) - (r₁ : ℝ)) * u))) =
        (ac : ℝ) ^ 2 -
          ∑ r₁ ∈ Finset.range ac, ∑ r₂ ∈ Finset.range ac,
            Real.cos (((r₂ : ℝ) - (r₁ : ℝ)) * u) := by
      simp_rw [Finset.sum_sub_distrib]
      rw [← hones]
    rw [hsub]
    set Scos := ∑ r₁ ∈ Finset.range ac, ∑ r₂ ∈ Finset.range ac,
      Real.cos (((r₂ : ℝ) - (r₁ : ℝ)) * u)
    field_simp
  rw [hid]
  have hterm : ∀ r₁ ∈ Finset.range ac, ∀ r₂ ∈ Finset.range ac,
      1 - Real.cos (((r₂ : ℝ) - (r₁ : ℝ)) * u) ≤ (1 / 2 : ℝ) * ((ac : ℝ) * u) ^ 2 := by
    intro r₁ hr₁ r₂ hr₂
    have hr₁_lt : (r₁ : ℝ) < (ac : ℝ) := by exact_mod_cast Finset.mem_range.mp hr₁
    have hr₂_lt : (r₂ : ℝ) < (ac : ℝ) := by exact_mod_cast Finset.mem_range.mp hr₂
    have hr₁_nn : (0 : ℝ) ≤ (r₁ : ℝ) := Nat.cast_nonneg _
    have hr₂_nn : (0 : ℝ) ≤ (r₂ : ℝ) := Nat.cast_nonneg _
    have habs : |(r₂ : ℝ) - (r₁ : ℝ)| ≤ (ac : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq_le : (((r₂ : ℝ) - (r₁ : ℝ)) * u) ^ 2 ≤ ((ac : ℝ) * u) ^ 2 := by
      rw [mul_pow, mul_pow, ← sq_abs ((r₂ : ℝ) - (r₁ : ℝ))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs 2) (sq_nonneg u)
    have hcos := two_mul_one_sub_cos_le_sq (((r₂ : ℝ) - (r₁ : ℝ)) * u)
    linarith
  calc ((ac : ℝ)⁻¹) ^ 2 *
        ∑ r₁ ∈ Finset.range ac, ∑ r₂ ∈ Finset.range ac,
          (1 - Real.cos (((r₂ : ℝ) - (r₁ : ℝ)) * u))
      ≤ ((ac : ℝ)⁻¹) ^ 2 *
          ∑ _r₁ ∈ Finset.range ac, ∑ _r₂ ∈ Finset.range ac,
            ((1 / 2 : ℝ) * ((ac : ℝ) * u) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₂ hr₂ => hterm r₁ hr₁ r₂ hr₂)
          (sq_nonneg _)
    _ = (1 / 2 : ℝ) * ((ac : ℝ) * u) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

private lemma prod_le_one_local {ι : Type*} (S : Finset ι) (b : ι → ℝ)
    (hb0 : ∀ i ∈ S, 0 ≤ b i) (hb1 : ∀ i ∈ S, b i ≤ 1) :
    ∏ i ∈ S, b i ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := ih (fun i hi => hb0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb1 i (Finset.mem_insert_of_mem hi))
    have h0 : 0 ≤ ∏ i ∈ s, b i :=
      Finset.prod_nonneg fun i hi => hb0 i (Finset.mem_insert_of_mem hi)
    calc b a * ∏ i ∈ s, b i ≤ 1 * 1 :=
          mul_le_mul (hb1 a (Finset.mem_insert_self a s)) h1 h0 zero_le_one
      _ = 1 := one_mul 1

lemma convSymbol_nonneg (d : Dim) (ac : ℕ) (R : ℝ) (p : Mom d.toNat) :
    0 ≤ convSymbol d ac R p :=
  Finset.prod_nonneg fun j _ => boxSymbol1D_nonneg ac (p j / R)

lemma convSymbol_le_one (d : Dim) (ac : ℕ) (R : ℝ) (p : Mom d.toNat) :
    convSymbol d ac R p ≤ 1 :=
  prod_le_one_local Finset.univ (fun j => boxSymbol1D ac (p j / R))
    (fun j _ => boxSymbol1D_nonneg ac (p j / R))
    (fun j _ => boxSymbol1D_le_one ac (p j / R))

private lemma one_sub_prod_le_sum {ι : Type*} (S : Finset ι) (b : ι → ℝ)
    (hb0 : ∀ i ∈ S, 0 ≤ b i) (hb1 : ∀ i ∈ S, b i ≤ 1) :
    1 - ∏ i ∈ S, b i ≤ ∑ i ∈ S, (1 - b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ b a := hb0 a (Finset.mem_insert_self a s)
    have ha1 : b a ≤ 1 := hb1 a (Finset.mem_insert_self a s)
    have hp1 : ∏ i ∈ s, b i ≤ 1 :=
      prod_le_one_local s b (fun i hi => hb0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hb1 i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => hb0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb1 i (Finset.mem_insert_of_mem hi))
    have hid : 1 - b a * ∏ i ∈ s, b i = (1 - b a) + b a * (1 - ∏ i ∈ s, b i) := by ring
    have hmul : b a * (1 - ∏ i ∈ s, b i) ≤ 1 * (1 - ∏ i ∈ s, b i) :=
      mul_le_mul_of_nonneg_right ha1 (by linarith)
    linarith

/-- Quadratic upper bound `1 - g_{a_c, R}(p)² ≤ (a_c / R)² ‖p‖²` on `Mom d.toNat`. -/
theorem one_sub_convSymbol_sq_le (d : Dim) {ac : ℕ} (hac : 1 ≤ ac) {R : ℝ} (hR : 0 < R)
    (p : Mom d.toNat) :
    1 - (convSymbol d ac R p) ^ 2 ≤ ((ac : ℝ) / R) ^ 2 * ‖p‖ ^ 2 := by
  have hg0 : 0 ≤ convSymbol d ac R p := convSymbol_nonneg d ac R p
  have hg1 : convSymbol d ac R p ≤ 1 := convSymbol_le_one d ac R p
  have hsq : 1 - (convSymbol d ac R p) ^ 2 ≤ 2 * (1 - convSymbol d ac R p) := by nlinarith
  have hprod : 1 - convSymbol d ac R p ≤ ∑ j : Fin d.toNat, (1 - boxSymbol1D ac (p j / R)) :=
    one_sub_prod_le_sum Finset.univ (fun j => boxSymbol1D ac (p j / R))
      (fun j _ => boxSymbol1D_nonneg ac (p j / R))
      (fun j _ => boxSymbol1D_le_one ac (p j / R))
  have hnorm_p : ‖p‖ ^ 2 = ∑ j : Fin d.toNat, (p j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => Real.norm_eq_abs (p j) ▸ sq_abs (p j)
  calc 1 - (convSymbol d ac R p) ^ 2
      ≤ 2 * ∑ j : Fin d.toNat, (1 - boxSymbol1D ac (p j / R)) := by linarith
    _ ≤ 2 * ∑ j : Fin d.toNat, ((1 / 2 : ℝ) * ((ac : ℝ) * (p j / R)) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => one_sub_boxSymbol1D_le hac (p j / R))
          (by norm_num)
    _ = ((ac : ℝ) / R) ^ 2 * ∑ j : Fin d.toNat, (p j) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hR0 : R ≠ 0 := hR.ne'
        field_simp
    _ = ((ac : ℝ) / R) ^ 2 * ‖p‖ ^ 2 := by rw [hnorm_p]

lemma convSymbol_continuous (d : Dim) (ac : ℕ) (R : ℝ) :
    Continuous (convSymbol d ac R) := by
  unfold convSymbol boxSymbol1D
  refine continuous_finsetProd Finset.univ fun j _ => ?_
  refine continuous_const.mul ((continuous_norm.comp ?_).pow 2)
  refine continuous_finsetSum (Finset.range ac) fun r _ => ?_
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (((EuclideanSpace.proj j).continuous).div_const R))))

/-- Exact double-box exponential sum formula: summing `e^{i p · (u₁ + u₂) / R}` over
`(u₁, u₂) ∈ boxNonneg d ac × boxNonpos d ac` yields `a_c^{2d} convSymbol d ac R p`. -/
theorem double_box_exp_eq_convSymbol (d : Dim) (ac : ℕ) (R : ℝ) (p : Mom d.toNat) :
    ((((ac : ℝ) ^ (2 * d.toNat))⁻¹ : ℝ) : ℂ) *
      (∑ u₁ ∈ Whitney.boxNonneg d ac, ∑ u₂ ∈ Whitney.boxNonpos d ac,
        Complex.exp (Complex.I *
          ((∑ j : Fin d.toNat, p j * (((u₁ j + u₂ j : ℤ) : ℝ) / R) : ℝ) : ℂ))) =
      ((convSymbol d ac R p : ℝ) : ℂ) := by
  have h1D_pos : ∀ u : ℝ,
      (∑ m ∈ Finset.Ico (0 : ℤ) (ac : ℤ),
        Complex.exp (Complex.I * (((m : ℝ) * u : ℝ) : ℂ))) =
      ∑ r ∈ Finset.range ac, Complex.exp (Complex.I * (((r : ℝ) * u : ℝ) : ℂ)) := by
    intro u
    symm
    refine Finset.sum_bij (fun (r : ℕ) _ => (r : ℤ))
      (fun r hr => Finset.mem_Ico.mpr ⟨Nat.cast_nonneg r, by exact_mod_cast Finset.mem_range.mp hr⟩)
      (fun _ _ _ _ h => Int.ofNat.inj h)
      (fun m hm => by
        rcases Finset.mem_Ico.mp hm with ⟨hm0, hmlt⟩
        refine ⟨m.toNat, Finset.mem_range.mpr ?_, Int.toNat_of_nonneg hm0⟩
        have : ((m.toNat : ℕ) : ℤ) < (ac : ℤ) := by rwa [Int.toNat_of_nonneg hm0]
        exact_mod_cast this)
      (fun r _ => by simp)
  have h1D_neg : ∀ u : ℝ,
      (∑ m ∈ Finset.Ioc (-(ac : ℤ)) 0,
        Complex.exp (Complex.I * (((m : ℝ) * u : ℝ) : ℂ))) =
      conj (∑ r ∈ Finset.range ac, Complex.exp (Complex.I * (((r : ℝ) * u : ℝ) : ℂ))) := by
    intro u
    rw [map_sum]
    symm
    refine Finset.sum_bij (fun (r : ℕ) _ => -(r : ℤ))
      (fun r hr => Finset.mem_Ioc.mpr
        ⟨neg_lt_neg (by exact_mod_cast Finset.mem_range.mp hr),
          neg_nonpos.mpr (Nat.cast_nonneg r)⟩)
      (fun _ _ _ _ h => Int.ofNat.inj (neg_inj.mp h))
      (fun m hm => by
        rcases Finset.mem_Ioc.mp hm with ⟨hmlo, hmhi⟩
        have hnn : 0 ≤ -m := by omega
        refine ⟨(-m).toNat, Finset.mem_range.mpr ?_, ?_⟩
        · have : (((-m).toNat : ℕ) : ℤ) < (ac : ℤ) := by
            rw [Int.toNat_of_nonneg hnn]; omega
          exact_mod_cast this
        · have : (((-m).toNat : ℕ) : ℤ) = -m := Int.toNat_of_nonneg hnn
          omega)
      (fun r _ => by
        rw [← Complex.exp_conj]
        congr 1
        simp [Complex.conj_I])
  have hexp_split' : ∀ (u₁ u₂ : Fin d.toNat → ℤ),
      Complex.exp (Complex.I *
        ((∑ j : Fin d.toNat, p j * (((u₁ j + u₂ j : ℤ) : ℝ) / R) : ℝ) : ℂ)) =
      (∏ j : Fin d.toNat, Complex.exp (Complex.I * ((((u₁ j : ℝ) * (p j / R)) : ℝ) : ℂ))) *
        (∏ j : Fin d.toNat, Complex.exp (Complex.I * ((((u₂ j : ℝ) * (p j / R)) : ℝ) : ℂ))) := by
    intro u₁ u₂
    rw [← Finset.prod_mul_distrib]
    have hprod_add : (∏ j : Fin d.toNat,
        (Complex.exp (Complex.I * ((((u₁ j : ℝ) * (p j / R)) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((((u₂ j : ℝ) * (p j / R)) : ℝ) : ℂ)))) =
        ∏ j : Fin d.toNat,
          Complex.exp (Complex.I * ((p j * (((u₁ j + u₂ j : ℤ) : ℝ) / R) : ℝ) : ℂ)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hprod_add, ← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
  simp_rw [hexp_split']
  have hfact : (∑ u₁ ∈ Whitney.boxNonneg d ac, ∑ u₂ ∈ Whitney.boxNonpos d ac,
        (∏ j : Fin d.toNat, Complex.exp (Complex.I * ((((u₁ j : ℝ) * (p j / R)) : ℝ) : ℂ))) *
          (∏ j : Fin d.toNat, Complex.exp (Complex.I * ((((u₂ j : ℝ) * (p j / R)) : ℝ) : ℂ)))) =
      (∑ u₁ ∈ Whitney.boxNonneg d ac,
          ∏ j : Fin d.toNat, Complex.exp (Complex.I * ((((u₁ j : ℝ) * (p j / R)) : ℝ) : ℂ))) *
        (∑ u₂ ∈ Whitney.boxNonpos d ac,
          ∏ j : Fin d.toNat, Complex.exp (Complex.I * ((((u₂ j : ℝ) * (p j / R)) : ℝ) : ℂ))) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun u₁ _ => (Finset.mul_sum _ _ _).symm
  rw [hfact]
  unfold Whitney.boxNonneg Whitney.boxNonpos
  rw [Finset.sum_prod_piFinset (Finset.Ico (0 : ℤ) (ac : ℤ))
      (fun j (m : ℤ) => Complex.exp (Complex.I * ((((m : ℝ) * (p j / R)) : ℝ) : ℂ))),
    Finset.sum_prod_piFinset (Finset.Ioc (-(ac : ℤ)) 0)
      (fun j (m : ℤ) => Complex.exp (Complex.I * ((((m : ℝ) * (p j / R)) : ℝ) : ℂ)))]
  simp_rw [h1D_pos, h1D_neg]
  rw [← Finset.prod_mul_distrib]
  have hinv_prod : ((((ac : ℝ) ^ (2 * d.toNat))⁻¹ : ℝ) : ℂ) =
      ∏ _j : Fin d.toNat, ((((ac : ℝ)⁻¹) ^ 2 : ℝ) : ℂ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rw [← inv_pow, ← pow_mul]
  rw [hinv_prod, ← Finset.prod_mul_distrib]
  unfold convSymbol boxSymbol1D
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_comm (∑ r ∈ Finset.range ac, _), Complex.conj_mul']
  push_cast
  ring

theorem double_box_exp_neg_eq_convSymbol (d : Dim) (ac : ℕ) (R : ℝ) (p : Mom d.toNat) :
    ((((ac : ℝ) ^ (2 * d.toNat))⁻¹ : ℝ) : ℂ) *
      (∑ u₁ ∈ Whitney.boxNonneg d ac, ∑ u₂ ∈ Whitney.boxNonpos d ac,
        Complex.exp (-Complex.I *
          ((∑ j : Fin d.toNat, p j * (((u₁ j + u₂ j : ℤ) : ℝ) / R) : ℝ) : ℂ))) =
      ((convSymbol d ac R p : ℝ) : ℂ) := by
  have h := congrArg conj (double_box_exp_eq_convSymbol d ac R p)
  rw [Complex.conj_ofReal, map_mul, Complex.conj_ofReal, map_sum] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun u₂ _ => ?_
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_I]

end ConvSymbol

/-! ### Exact continuum Fermi-ball excess integral -/

section FermiBallExcess

/-- Exact evaluation `∫_{‖p‖² < κ_d} (κ_d - ‖p‖²) dμ_mom(p) = exchangeDensity d.toNat` (`= a`). -/
theorem fermi_ball_excess_integral (d : Dim) :
    ∫ p : Mom d.toNat,
      (if ‖p‖ ^ 2 < kappaConst d then kappaConst d - ‖p‖ ^ 2 else 0)
      ∂(HubbardPlane.momMeasure d.toNat) =
    exchangeDensity d.toNat := by
  have hrad : ∀ (κ : ℝ), 0 < κ → ∀ m : ℕ,
      ∫ y in Set.Ioi (0 : ℝ), y ^ m • max 0 (κ - y ^ 2) =
        κ * (Real.sqrt κ ^ (m + 1) / ((m : ℝ) + 1)) -
          Real.sqrt κ ^ (m + 3) / ((m : ℝ) + 3) := by
    intro κ hκ m
    let s := Real.sqrt κ
    have hs : 0 < s := Real.sqrt_pos.mpr hκ
    have hs2 : s ^ 2 = κ := Real.sq_sqrt hκ.le
    have h1 : ∫ y in Set.Ioi (0 : ℝ), y ^ m • max 0 (κ - y ^ 2) =
        ∫ y in Set.Ioc (0 : ℝ) s, y ^ m • max 0 (κ - y ^ 2) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun y hy => hy.1) (fun y hy => ?_)
      have hy0 : 0 < y := hy.1
      have hys : s < y := lt_of_not_ge fun hle => hy.2 ⟨hy0, hle⟩
      have hy2 : κ ≤ y ^ 2 := by
        rw [← hs2]
        exact pow_le_pow_left₀ hs.le hys.le 2
      rw [max_eq_left (by linarith), smul_zero]
    have h2 : ∫ y in Set.Ioc (0 : ℝ) s, y ^ m • max 0 (κ - y ^ 2) =
        ∫ y in Set.Ioc (0 : ℝ) s, (κ * y ^ m - y ^ (m + 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
      have hy2 : y ^ 2 ≤ κ := by
        rw [← hs2]
        exact pow_le_pow_left₀ hy.1.le hy.2 2
      change y ^ m * max 0 (κ - y ^ 2) = _
      rw [max_eq_right (by linarith)]
      ring
    rw [h1, h2, ← intervalIntegral.integral_of_le hs.le,
      intervalIntegral.integral_sub
        (((continuous_pow m).const_mul κ).intervalIntegrable 0 s)
        ((continuous_pow (m + 2)).intervalIntegrable 0 s),
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hm3 : m + 2 + 1 ≠ 0 := Nat.succ_ne_zero (m + 2)
    simp only [zero_pow hm1, zero_pow hm3, sub_zero]
    push_cast
    ring
  rw [← Sec1.L_one_mul_kappa_rpow_eq_a d]
  cases d with
  | d2 =>
    let κ := kappaConst .d2
    have hκ : 0 < κ := Sec1.kappaConst_pos .d2
    have hs2 : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
    change ∫ p : Mom 2, (if ‖p‖ ^ 2 < κ then κ - ‖p‖ ^ 2 else 0)
        ∂(HubbardPlane.momMeasure 2) =
      fermiL1 .d2 * κ ^ (1 + (2 : ℝ) / 2)
    have hite_eq : (fun p : Mom 2 => if ‖p‖ ^ 2 < κ then κ - ‖p‖ ^ 2 else 0) =
        fun p : Mom 2 => max 0 (κ - ‖p‖ ^ 2) := by
      funext p
      by_cases hp : ‖p‖ ^ 2 < κ
      · simp only [hp, ↓reduceIte]; exact (max_eq_right (by linarith)).symm
      · simp only [hp, ↓reduceIte]; exact (max_eq_left (by linarith)).symm
    rw [hite_eq]
    unfold HubbardPlane.momMeasure
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      MeasureTheory.integral_fun_norm_addHaar (volume : Measure (Mom 2))
        (fun y : ℝ => max 0 (κ - y ^ 2)), finrank_euclideanSpace_fin]
    change ((2 * Real.pi) ^ 2)⁻¹ *
      ((2 : ℕ) • volume.real (Metric.ball (0 : Mom 2) 1) •
        ∫ y in Set.Ioi (0 : ℝ), y ^ 1 • max 0 (κ - y ^ 2)) = _
    rw [hrad κ hκ 1]
    have hball : volume.real (Metric.ball (0 : Mom 2) 1) = Real.pi := by
      rw [measureReal_def, EuclideanSpace.volume_ball_fin_two (0 : Mom 2) 1]
      simp [ENNReal.toReal_ofReal Real.pi_pos.le]
    rw [hball]
    unfold fermiL1 unitBallVol Dim.toNat Dim.toReal
    have hκpow : κ ^ (1 + (2 : ℝ) / 2) = κ ^ 2 := by
      rw [show (1 + (2 : ℝ) / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hs4 : Real.sqrt κ ^ (1 + 3) = κ ^ 2 := by
      rw [show 1 + 3 = 2 * 2 by rfl, pow_mul, hs2]
    rw [hκpow, show 1 + 1 = 2 by rfl, hs2, hs4]
    simp only [nsmul_eq_mul, smul_eq_mul]
    ring
  | d3 =>
    let κ := kappaConst .d3
    have hκ : 0 < κ := Sec1.kappaConst_pos .d3
    have hs2 : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
    change ∫ p : Mom 3, (if ‖p‖ ^ 2 < κ then κ - ‖p‖ ^ 2 else 0)
        ∂(HubbardPlane.momMeasure 3) =
      fermiL1 .d3 * κ ^ (1 + (3 : ℝ) / 2)
    have hite_eq : (fun p : Mom 3 => if ‖p‖ ^ 2 < κ then κ - ‖p‖ ^ 2 else 0) =
        fun p : Mom 3 => max 0 (κ - ‖p‖ ^ 2) := by
      funext p
      by_cases hp : ‖p‖ ^ 2 < κ
      · simp only [hp, ↓reduceIte]; exact (max_eq_right (by linarith)).symm
      · simp only [hp, ↓reduceIte]; exact (max_eq_left (by linarith)).symm
    rw [hite_eq]
    unfold HubbardPlane.momMeasure
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      MeasureTheory.integral_fun_norm_addHaar (volume : Measure (Mom 3))
        (fun y : ℝ => max 0 (κ - y ^ 2)), finrank_euclideanSpace_fin]
    change ((2 * Real.pi) ^ 3)⁻¹ *
      ((3 : ℕ) • volume.real (Metric.ball (0 : Mom 3) 1) •
        ∫ y in Set.Ioi (0 : ℝ), y ^ 2 • max 0 (κ - y ^ 2)) = _
    rw [hrad κ hκ 2]
    have hball : volume.real (Metric.ball (0 : Mom 3) 1) = 4 * Real.pi / 3 := by
      rw [measureReal_def, EuclideanSpace.volume_ball_fin_three (0 : Mom 3) 1]
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
        ENNReal.toReal_ofReal (by positivity)]
      ring
    rw [hball]
    unfold fermiL1 unitBallVol Dim.toNat Dim.toReal
    have hκpow : κ ^ (1 + (3 : ℝ) / 2) = κ * Real.sqrt κ ^ 3 := by
      rw [Real.rpow_add hκ, Real.rpow_one]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hκ.le]
      norm_num
    have hs5 : Real.sqrt κ ^ (2 + 3) = κ * Real.sqrt κ ^ 3 := by
      rw [pow_add, hs2]
    rw [hκpow, show 2 + 1 = 3 by rfl, hs5]
    simp only [nsmul_eq_mul, smul_eq_mul]
    ring

end FermiBallExcess

/-! ### Exact Fourier evaluation of `refSmoothedMatrix` and modulated sea energy bound -/

section RefSmoothedEval
variable {d : Dim} {L : ℕ} [NeZero L]

private lemma sum_whitneyConvKernel_mul_eq (kc : ℕ)
    (x : Sites d L) (g : Sites d L → ℂ) :
    (∑ y : Sites d L, (Whitney.whitneyConvKernel d L kc (x - y) : ℂ) * g y) =
      ((((2 ^ kc : ℕ) : ℝ) ^ (2 * d.toNat))⁻¹ : ℂ) *
        ∑ u₁ ∈ Whitney.boxNonneg d (2 ^ kc), ∑ u₂ ∈ Whitney.boxNonpos d (2 ^ kc),
          g (x - Whitney.shiftSite (L := L) (u₁ + u₂)) := by
  unfold Whitney.whitneyConvKernel
  let P := Whitney.boxNonneg d (2 ^ kc) ×ˢ Whitney.boxNonpos d (2 ^ kc)
  have hfiber : (∑ y : Sites d L,
      (((((2 ^ kc : ℕ) : ℝ) ^ (2 * d.toNat))⁻¹ *
        ((P.filter fun p => Whitney.shiftSite (L := L) (p.1 + p.2) = x - y).card : ℝ) : ℝ) : ℂ) *
          g y) =
      ((((2 ^ kc : ℕ) : ℝ) ^ (2 * d.toNat))⁻¹ : ℂ) *
        ∑ y : Sites d L, ∑ p ∈ P.filter (fun p => x - Whitney.shiftSite (L := L) (p.1 + p.2) = y),
          g (x - Whitney.shiftSite (L := L) (p.1 + p.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hfeq : P.filter (fun p => Whitney.shiftSite (L := L) (p.1 + p.2) = x - y) =
        P.filter (fun p => x - Whitney.shiftSite (L := L) (p.1 + p.2) = y) := by
      ext p
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      constructor <;> intro h <;> linear_combination -h
    rw [hfeq]
    have hinner : ∑ p ∈ P.filter (fun p => x - Whitney.shiftSite (L := L) (p.1 + p.2) = y),
        g (x - Whitney.shiftSite (L := L) (p.1 + p.2)) =
        ∑ _p ∈ P.filter (fun p => x - Whitney.shiftSite (L := L) (p.1 + p.2) = y), g y :=
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [hinner, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  rw [hfiber, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _), Finset.sum_product]

private lemma rankOneProj_triple_apply {χ₀ : Spinor}
    (hχ₀ : ∑ i : Fin 2, ‖χ₀ i‖ ^ 2 = 1) (s₁ s₂ : Fin 2) :
    (∑ t₁ : Fin 2, ∑ t₂ : Fin 2,
      rankOneProj χ₀ s₁ t₁ * rankOneProj χ₀ t₁ t₂ * rankOneProj χ₀ t₂ s₂) =
    rankOneProj χ₀ s₁ s₂ := by
  have h1 : (∑ i : Fin 2, conj (χ₀ i) * χ₀ i) = 1 := by
    have hc : (∑ i : Fin 2, conj (χ₀ i) * χ₀ i) = ((∑ i : Fin 2, ‖χ₀ i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [hc, hχ₀, Complex.ofReal_one]
  have hlhs : (∑ t₁ : Fin 2, ∑ t₂ : Fin 2,
      rankOneProj χ₀ s₁ t₁ * rankOneProj χ₀ t₁ t₂ * rankOneProj χ₀ t₂ s₂) =
      rankOneProj χ₀ s₁ s₂ * (∑ i : Fin 2, conj (χ₀ i) * χ₀ i) *
        (∑ j : Fin 2, conj (χ₀ j) * χ₀ j) := by
    simp only [rankOneProj, Matrix.of_apply, RCLike.star_def, Fin.sum_univ_two]
    ring
  rw [hlhs, h1, mul_one, mul_one]

private lemma torusMaxDist_sub_shiftSite_lt {kc : ℕ}
    (x : Sites d L) {u₁ u₂ : Fin d.toNat → ℤ}
    (hu₁ : u₁ ∈ Whitney.boxNonneg d (2 ^ kc))
    (hu₂ : u₂ ∈ Whitney.boxNonpos d (2 ^ kc)) :
    torusMaxDist x (x - Whitney.shiftSite (L := L) (u₁ + u₂)) < 2 ^ kc := by
  have hpos : 0 < 2 ^ kc := by positivity
  rw [Whitney.torusMaxDist_eq_sup_coordDist]
  refine (Finset.sup_lt_iff hpos).mpr fun j _ => ?_
  have hj1 := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hu₁) j)
  have hj2 := Finset.mem_Ioc.mp ((Fintype.mem_piFinset.mp hu₂) j)
  have hcd : Whitney.coordDist (x j) ((x - Whitney.shiftSite (L := L) (u₁ + u₂)) j) =
      Whitney.coordDist (((u₁ j + u₂ j : ℤ) : ZMod L)) 0 := by
    unfold Whitney.coordDist
    have hsub : x j - (x - Whitney.shiftSite (L := L) (u₁ + u₂)) j =
        ((u₁ j + u₂ j : ℤ) : ZMod L) - 0 := by
      simp [Whitney.shiftSite]
    rw [hsub]
  rw [hcd]
  refine (coordDist_intCast_zero_le (u₁ j + u₂ j)).trans_lt ?_
  have habs : (u₁ j + u₂ j).natAbs < 2 ^ kc := by omega
  exact habs

/-- Exact Fourier representation of `refSmoothedMatrix` at `(x, s₁)` and
`(x + shiftSite dvec, s₂)` for any integer displacement `dvec` with `|dvec_j| ≤ 1`,
whenever `x` and `x + shiftSite dvec` lie at distance at least `2^kc` from `Bᶜ` and `Eᶜ`
and `4 * 2^kc ≤ L`. -/
theorem refSmoothedMatrix_apply_of_away {R : ℝ} (_hR : 0 < R) {kc : ℕ}
    (hL4 : 4 * (2 ^ kc) ≤ L)
    {B E : Region d L} {χ₀ : Spinor} (hχ₀ : ∑ i : Fin 2, ‖χ₀ i‖ ^ 2 = 1)
    {x : Sites d L} {dvec : Fin d.toNat → ℤ} (hdvec : ∀ j : Fin d.toNat, |dvec j| ≤ 1)
    (hx₁B : x ∈ away d ((2 ^ kc : ℕ) : ℝ) Bᶜ)
    (hx₁E : x ∈ away d ((2 ^ kc : ℕ) : ℝ) Eᶜ)
    (hx₂B : x + Whitney.shiftSite (L := L) dvec ∈ away d ((2 ^ kc : ℕ) : ℝ) Bᶜ)
    (hx₂E : x + Whitney.shiftSite (L := L) dvec ∈ away d ((2 ^ kc : ℕ) : ℝ) Eᶜ)
    (s₁ s₂ : Fin 2) :
    refSmoothedMatrix d L R kc B E χ₀ (x, s₁)
        (x + Whitney.shiftSite (L := L) dvec, s₂) =
      rankOneProj χ₀ s₁ s₂ * (((R ^ d.toNat)⁻¹ : ℝ) : ℂ) *
        ∫ p : Mom d.toNat,
          (if ‖p‖ ^ 2 < kappaConst d then
            ((convSymbol d (2 ^ kc) R p ^ 2 : ℝ) : ℂ) *
              Complex.exp (-Complex.I *
                ((∑ j : Fin d.toNat, p j * ((dvec j : ℝ) / R) : ℝ) : ℂ))
          else 0) ∂(HubbardPlane.momMeasure d.toNat) := by
  let x₂ := x + Whitney.shiftSite (L := L) dvec
  let P_op := spinBlockDiag d L (fun _ => rankOneProj χ₀)
  let K_op := torusConvMatrix d L (Whitney.whitneyConvKernel d L kc)
  let Γ₀ := Pair.block (d := d) (B ∩ E) (Pair.ballKernel d L R χ₀)
  have hPK : ∀ (z y : Sites d L) (a b : Fin 2),
      (P_op * K_op) (z, a) (y, b) =
        rankOneProj χ₀ a b * (Whitney.whitneyConvKernel d L kc (z - y) : ℂ) := by
    intro z y a b
    dsimp only [P_op, K_op]
    rw [spinBlockDiag_mul_apply, Finset.sum_eq_single b]
    · simp [torusConvMatrix]
    · intro s _ hs; simp [torusConvMatrix, hs]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hPKh : ∀ (y z : Sites d L) (b a : Fin 2),
      (P_op * K_op)ᴴ (y, b) (z, a) =
        rankOneProj χ₀ b a * (Whitney.whitneyConvKernel d L kc (z - y) : ℂ) := by
    intro y z b a
    rw [Matrix.conjTranspose_apply, hPK, star_mul']
    have hp : star (rankOneProj χ₀ a b) = rankOneProj χ₀ b a := by
      simp [rankOneProj, mul_comm]
    rw [hp, RCLike.star_def, Complex.conj_ofReal]
  have hexpand : refSmoothedMatrix d L R kc B E χ₀ (x, s₁) (x₂, s₂) =
      rankOneProj χ₀ s₁ s₂ * (((R ^ d.toNat)⁻¹ : ℝ) : ℂ) *
        ∑ y₁ : Sites d L, (Whitney.whitneyConvKernel d L kc (x - y₁) : ℂ) *
          ∑ y₂ : Sites d L, (Whitney.whitneyConvKernel d L kc (x₂ - y₂) : ℂ) *
            (if y₁ ∈ B ∩ E ∧ y₂ ∈ B ∩ E then
              fermiKernel d (kappaConst d)
                (fun a => (windowCoord (y₁ a - y₂ a) : ℝ) / R)
            else 0) := by
    change ((P_op * K_op) * Γ₀ * (P_op * K_op)ᴴ) (x, s₁) (x₂, s₂) = _
    have hPKG : ∀ j : Orb d L,
        ((P_op * K_op) * Γ₀) (x, s₁) j =
          ∑ y₁ : Sites d L, ∑ t₁ : Fin 2,
            (rankOneProj χ₀ s₁ t₁ * (Whitney.whitneyConvKernel d L kc (x - y₁) : ℂ)) *
              Γ₀ (y₁, t₁) j := by
      intro j
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [hPK]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [hPKG, hPKh]
    have hswap : (∑ y₂ : Sites d L, ∑ t₂ : Fin 2,
          (∑ y₁ : Sites d L, ∑ t₁ : Fin 2,
            (rankOneProj χ₀ s₁ t₁ * (Whitney.whitneyConvKernel d L kc (x - y₁) : ℂ)) *
              Γ₀ (y₁, t₁) (y₂, t₂)) *
            (rankOneProj χ₀ t₂ s₂ * (Whitney.whitneyConvKernel d L kc (x₂ - y₂) : ℂ))) =
        ∑ y₁ : Sites d L, ∑ y₂ : Sites d L,
          (Whitney.whitneyConvKernel d L kc (x - y₁) : ℂ) *
            (Whitney.whitneyConvKernel d L kc (x₂ - y₂) : ℂ) *
              (∑ t₁ : Fin 2, ∑ t₂ : Fin 2,
                rankOneProj χ₀ s₁ t₁ * Γ₀ (y₁, t₁) (y₂, t₂) * rankOneProj χ₀ t₂ s₂) := by
      simp_rw [Finset.sum_mul]
      calc (∑ y₂ : Sites d L, ∑ t₂ : Fin 2, ∑ y₁ : Sites d L, ∑ t₁ : Fin 2,
              (rankOneProj χ₀ s₁ t₁ * (Whitney.whitneyConvKernel d L kc (x - y₁) : ℂ)) *
                Γ₀ (y₁, t₁) (y₂, t₂) *
              (rankOneProj χ₀ t₂ s₂ * (Whitney.whitneyConvKernel d L kc (x₂ - y₂) : ℂ)))
          = ∑ y₂ : Sites d L, ∑ y₁ : Sites d L, ∑ t₂ : Fin 2, ∑ t₁ : Fin 2,
              (rankOneProj χ₀ s₁ t₁ * (Whitney.whitneyConvKernel d L kc (x - y₁) : ℂ)) *
                Γ₀ (y₁, t₁) (y₂, t₂) *
              (rankOneProj χ₀ t₂ s₂ * (Whitney.whitneyConvKernel d L kc (x₂ - y₂) : ℂ)) :=
            Finset.sum_congr rfl fun y₂ _ => Finset.sum_comm
        _ = ∑ y₁ : Sites d L, ∑ y₂ : Sites d L, ∑ t₂ : Fin 2, ∑ t₁ : Fin 2,
              (rankOneProj χ₀ s₁ t₁ * (Whitney.whitneyConvKernel d L kc (x - y₁) : ℂ)) *
                Γ₀ (y₁, t₁) (y₂, t₂) *
              (rankOneProj χ₀ t₂ s₂ * (Whitney.whitneyConvKernel d L kc (x₂ - y₂) : ℂ)) :=
            Finset.sum_comm
        _ = ∑ y₁ : Sites d L, ∑ y₂ : Sites d L,
              (Whitney.whitneyConvKernel d L kc (x - y₁) : ℂ) *
                (Whitney.whitneyConvKernel d L kc (x₂ - y₂) : ℂ) *
                  (∑ t₁ : Fin 2, ∑ t₂ : Fin 2,
                    rankOneProj χ₀ s₁ t₁ * Γ₀ (y₁, t₁) (y₂, t₂) * rankOneProj χ₀ t₂ s₂) := by
            refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t₁ _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun t₂ _ => by ring
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    by_cases hmem : y₁ ∈ B ∩ E ∧ y₂ ∈ B ∩ E
    · rcases hmem with ⟨hy₁, hy₂⟩
      simp only [Γ₀, Pair.block, Pair.ballKernel, Matrix.of_apply, hy₁, hy₂, and_self, ↓reduceIte]
      have hspin : (∑ t₁ : Fin 2, ∑ t₂ : Fin 2,
          rankOneProj χ₀ s₁ t₁ *
            (rankOneProj χ₀ t₁ t₂ *
              fermiKernel d (kappaConst d) (fun a => (windowCoord (y₁ a - y₂ a) : ℝ) / R) /
              (R : ℂ) ^ d.toNat) *
            rankOneProj χ₀ t₂ s₂) =
          rankOneProj χ₀ s₁ s₂ * (((R ^ d.toNat)⁻¹ : ℝ) : ℂ) *
            fermiKernel d (kappaConst d) (fun a => (windowCoord (y₁ a - y₂ a) : ℝ) / R) := by
        rw [← rankOneProj_triple_apply hχ₀ s₁ s₂]
        simp_rw [Finset.sum_mul, Complex.ofReal_inv, Complex.ofReal_pow, div_eq_mul_inv]
        exact Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => by ring
      rw [hspin]
      ring
    · have hzero : ∀ t₁ t₂ : Fin 2, Γ₀ (y₁, t₁) (y₂, t₂) = 0 := by
        intro t₁ t₂
        simp only [Γ₀, Pair.block, Matrix.of_apply, hmem, ↓reduceIte]
      simp only [hzero, hmem, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
  rw [hexpand]
  congr 1
  rw [sum_whitneyConvKernel_mul_eq]
  simp_rw [sum_whitneyConvKernel_mul_eq]
  let c_inv : ℂ := ((((2 ^ kc : ℕ) : ℝ) ^ (2 * d.toNat))⁻¹ : ℂ)
  let Bpos := Whitney.boxNonneg d (2 ^ kc)
  let Bneg := Whitney.boxNonpos d (2 ^ kc)
  have hmem_wc : ∀ u₁ ∈ Bpos, ∀ u₂ ∈ Bneg, ∀ v₁ ∈ Bpos, ∀ v₂ ∈ Bneg,
      (if (x - Whitney.shiftSite (L := L) (u₁ + u₂)) ∈ B ∩ E ∧
          (x₂ - Whitney.shiftSite (L := L) (v₁ + v₂)) ∈ B ∩ E then
        fermiKernel d (kappaConst d)
          (fun a => (windowCoord ((x - Whitney.shiftSite (L := L) (u₁ + u₂)) a -
            (x₂ - Whitney.shiftSite (L := L) (v₁ + v₂)) a) : ℝ) / R)
      else 0) =
      fermiKernel d (kappaConst d)
        (fun a => ((((v₁ a + v₂ a) - (u₁ a + u₂ a) - dvec a : ℤ) : ℝ) / R)) := by
    intro u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂
    set y₁ := x - Whitney.shiftSite (L := L) (u₁ + u₂)
    set y₂ := x₂ - Whitney.shiftSite (L := L) (v₁ + v₂)
    have hd₁ : (torusMaxDist x y₁ : ℝ) < ((2 ^ kc : ℕ) : ℝ) := by
      exact_mod_cast torusMaxDist_sub_shiftSite_lt x hu₁ hu₂
    have hd₂ : (torusMaxDist x₂ y₂ : ℝ) < ((2 ^ kc : ℕ) : ℝ) := by
      exact_mod_cast torusMaxDist_sub_shiftSite_lt x₂ hv₁ hv₂
    have hy₁BE : y₁ ∈ B ∩ E := Finset.mem_inter.mpr
      ⟨mem_of_away_compl_of_dist_lt hx₁B hd₁, mem_of_away_compl_of_dist_lt hx₁E hd₁⟩
    have hy₂BE : y₂ ∈ B ∩ E := Finset.mem_inter.mpr
      ⟨mem_of_away_compl_of_dist_lt hx₂B hd₂, mem_of_away_compl_of_dist_lt hx₂E hd₂⟩
    simp only [hy₁BE, hy₂BE, and_self, ↓reduceIte]
    congr 1
    funext a
    congr 1
    congr 1
    apply windowCoord_eq_of_cast
    · simp only [y₁, y₂, x₂, Whitney.shiftSite, Pi.sub_apply, Pi.add_apply]
      push_cast
      ring
    · have hu₁a := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hu₁) a)
      have hu₂a := Finset.mem_Ioc.mp ((Fintype.mem_piFinset.mp hu₂) a)
      have hv₁a := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hv₁) a)
      have hv₂a := Finset.mem_Ioc.mp ((Fintype.mem_piFinset.mp hv₂) a)
      have hda := abs_le.mp (hdvec a)
      have hL_int : 4 * ((2 ^ kc : ℕ) : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL4
      omega
    · have hu₁a := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hu₁) a)
      have hu₂a := Finset.mem_Ioc.mp ((Fintype.mem_piFinset.mp hu₂) a)
      have hv₁a := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hv₁) a)
      have hv₂a := Finset.mem_Ioc.mp ((Fintype.mem_piFinset.mp hv₂) a)
      have hda := abs_le.mp (hdvec a)
      have hL_int : 4 * ((2 ^ kc : ℕ) : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL4
      omega
  have hcongr : c_inv * (∑ u₁ ∈ Bpos, ∑ u₂ ∈ Bneg,
      c_inv * ∑ v₁ ∈ Bpos, ∑ v₂ ∈ Bneg,
        if (x - Whitney.shiftSite (L := L) (u₁ + u₂)) ∈ B ∩ E ∧
            (x₂ - Whitney.shiftSite (L := L) (v₁ + v₂)) ∈ B ∩ E then
          fermiKernel d (kappaConst d)
            (fun a => (windowCoord ((x - Whitney.shiftSite (L := L) (u₁ + u₂)) a -
              (x₂ - Whitney.shiftSite (L := L) (v₁ + v₂)) a) : ℝ) / R)
        else 0) =
      (c_inv * c_inv) * ∑ q ∈ (Bpos ×ˢ Bneg) ×ˢ (Bpos ×ˢ Bneg),
        fermiKernel d (kappaConst d)
          (fun a => ((((q.2.1 a + q.2.2 a) - (q.1.1 a + q.1.2 a) - dvec a : ℤ) : ℝ) / R)) := by
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₁ hu₁ => Finset.sum_congr rfl fun u₂ hu₂ =>
      Finset.sum_congr rfl fun v₁ hv₁ => Finset.sum_congr rfl fun v₂ hv₂ => ?_
    rw [hmem_wc u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂]
    ring
  change c_inv * _ = _
  rw [hcongr]
  let Q := (Bpos ×ˢ Bneg) ×ˢ (Bpos ×ˢ Bneg)
  let fq (q : ((Fin d.toNat → ℤ) × (Fin d.toNat → ℤ)) × ((Fin d.toNat → ℤ) × (Fin d.toNat → ℤ)))
      (p : Mom d.toNat) : ℂ :=
    if ‖p‖ ^ 2 < kappaConst d then
      Complex.exp (Complex.I *
        ((∑ j : Fin d.toNat, p j *
          ((((q.2.1 j + q.2.2 j) - (q.1.1 j + q.1.2 j) - dvec j : ℤ) : ℝ) / R) : ℝ) : ℂ))
    else 0
  have hfq_int : ∀ q ∈ Q, Integrable (fq q) (HubbardPlane.momMeasure d.toNat) := by
    intro q _
    have hs : MeasurableSet {p : Mom d.toNat | ‖p‖ ^ 2 < kappaConst d} :=
      (isOpen_Iio.preimage (continuous_norm.pow 2)).measurableSet
    have hcont : Continuous fun p : Mom d.toNat =>
        Complex.exp (Complex.I *
          ((∑ j : Fin d.toNat, p j *
            ((((q.2.1 j + q.2.2 j) - (q.1.1 j + q.1.2 j) - dvec j : ℤ) : ℝ) / R) : ℝ) : ℂ)) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_finsetSum Finset.univ fun j _ =>
            ((EuclideanSpace.proj j).continuous).mul continuous_const)))
    have hmeas : AEStronglyMeasurable (fq q) (HubbardPlane.momMeasure d.toNat) := by
      change AEStronglyMeasurable (Set.indicator {p : Mom d.toNat | ‖p‖ ^ 2 < kappaConst d} _) _
      exact (hcont.measurable.indicator hs).aestronglyMeasurable
    have hdom : Integrable
        (Set.indicator (Metric.closedBall (0 : Mom d.toNat) (Real.sqrt (kappaConst d)))
          (fun _ => (1 : ℝ))) (HubbardPlane.momMeasure d.toNat) := by
      have h1 : IntegrableOn (fun _ : Mom d.toNat => (1 : ℝ))
          (Metric.closedBall (0 : Mom d.toNat) (Real.sqrt (kappaConst d))) volume :=
        continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
      exact (h1.integrable_indicator Metric.isClosed_closedBall.measurableSet).smul_measure
        ENNReal.ofReal_ne_top
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [fq]
    by_cases hp : ‖p‖ ^ 2 < kappaConst d
    · simp only [hp, ↓reduceIte, norm_exp_I_mul_real]
      have hmem : p ∈ Metric.closedBall (0 : Mom d.toNat) (Real.sqrt (kappaConst d)) := by
        rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg p)]
        exact Real.sqrt_le_sqrt hp.le
      rw [Set.indicator_of_mem hmem]
    · simp only [hp, ↓reduceIte, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) p
  change (c_inv * c_inv) * ∑ q ∈ Q, ∫ p : Mom d.toNat, fq q p ∂(HubbardPlane.momMeasure d.toNat) = _
  rw [← integral_finsetSum Q hfq_int, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only [fq]
  by_cases hp : ‖p‖ ^ 2 < kappaConst d
  · simp only [hp, ↓reduceIte]
    have hsplit : ∀ q : ((Fin d.toNat → ℤ) × (Fin d.toNat → ℤ)) ×
        ((Fin d.toNat → ℤ) × (Fin d.toNat → ℤ)),
        Complex.exp (Complex.I *
          ((∑ j : Fin d.toNat, p j *
            ((((q.2.1 j + q.2.2 j) - (q.1.1 j + q.1.2 j) - dvec j : ℤ) : ℝ) / R) : ℝ) : ℂ)) =
        Complex.exp (-Complex.I *
            ((∑ j : Fin d.toNat, p j * (((q.1.1 j + q.1.2 j : ℤ) : ℝ) / R) : ℝ) : ℂ)) *
          Complex.exp (Complex.I *
            ((∑ j : Fin d.toNat, p j * (((q.2.1 j + q.2.2 j : ℤ) : ℝ) / R) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I *
            ((∑ j : Fin d.toNat, p j * ((dvec j : ℝ) / R) : ℝ) : ℂ)) := by
      intro q
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    simp_rw [hsplit]
    dsimp only [Q]
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product]
    let E1 (u₁ u₂ : Fin d.toNat → ℤ) : ℂ :=
      Complex.exp (-Complex.I *
        ((∑ j : Fin d.toNat, p j * (((u₁ j + u₂ j : ℤ) : ℝ) / R) : ℝ) : ℂ))
    let E2 (v₁ v₂ : Fin d.toNat → ℤ) : ℂ :=
      Complex.exp (Complex.I *
        ((∑ j : Fin d.toNat, p j * (((v₁ j + v₂ j : ℤ) : ℝ) / R) : ℝ) : ℂ))
    let ed : ℂ := Complex.exp (-Complex.I *
      ((∑ j : Fin d.toNat, p j * ((dvec j : ℝ) / R) : ℝ) : ℂ))
    let S_u : ℂ := ∑ u₁ ∈ Bpos, ∑ u₂ ∈ Bneg, E1 u₁ u₂
    let S_v : ℂ := ∑ v₁ ∈ Bpos, ∑ v₂ ∈ Bneg, E2 v₁ v₂
    have h_inner : ∀ u₁ u₂,
        (∑ v₁ ∈ Bpos, ∑ v₂ ∈ Bneg, E1 u₁ u₂ * E2 v₁ v₂ * ed) = E1 u₁ u₂ * (S_v * ed) := by
      intro u₁ u₂
      dsimp only [S_v]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v₂ _ => by ring
    have h_outer : (∑ u₁ ∈ Bpos, ∑ u₂ ∈ Bneg, E1 u₁ u₂ * (S_v * ed)) = S_u * (S_v * ed) :=
      (Finset.sum_congr rfl fun u₁ _ => (Finset.sum_mul Bneg (E1 u₁) (S_v * ed)).symm).trans
        (Finset.sum_mul Bpos (fun u₁ => ∑ u₂ ∈ Bneg, E1 u₁ u₂) (S_v * ed)).symm
    have hpull : (c_inv * c_inv) *
        (∑ u₁ ∈ Bpos, ∑ u₂ ∈ Bneg, ∑ v₁ ∈ Bpos, ∑ v₂ ∈ Bneg,
          E1 u₁ u₂ * E2 v₁ v₂ * ed) =
        (c_inv * S_u) * (c_inv * S_v) * ed := by
      simp_rw [h_inner]
      rw [h_outer]
      ring
    change (c_inv * c_inv) *
        (∑ u₁ ∈ Bpos, ∑ u₂ ∈ Bneg, ∑ v₁ ∈ Bpos, ∑ v₂ ∈ Bneg,
          E1 u₁ u₂ * E2 v₁ v₂ * ed) = _
    rw [hpull]
    dsimp only [S_u, S_v, E1, E2, ed]
    have hc_eq : c_inv = (((((2 ^ kc : ℕ) : ℝ) ^ (2 * d.toNat))⁻¹ : ℝ) : ℂ) := by
      dsimp only [c_inv]; push_cast; rfl
    rw [hc_eq, double_box_exp_neg_eq_convSymbol d (2 ^ kc) R p,
      double_box_exp_eq_convSymbol d (2 ^ kc) R p, Complex.ofReal_pow, sq]
  · simp [hp]

private lemma isHermitian_conj {n : Type*} [Fintype n]
    (A G : Matrix n n ℂ) (hG : G.IsHermitian) : (A * G * Aᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul, hG.eq, ← Matrix.mul_assoc]

/-- Under `CommonLift (B ∩ E)`, `refSmoothedMatrix` is Hermitian. -/
lemma refSmoothedMatrix_isHermitian {R : ℝ} (hR : 0 < R) (kc : ℕ)
    {B E : Region d L} (hlift : CommonLift (B ∩ E)) (χ₀ : Spinor) :
    (refSmoothedMatrix d L R kc B E χ₀).IsHermitian :=
  isHermitian_conj _ _ (ballKernel_block_posSemidef hR χ₀ hlift).isHermitian

/-- Uniform-in-`R` upper bound on the modulated kinetic minus `μ`-mass energy of
`refSmoothedMatrix` on any region `Y` whose `1`-neighborhood lies at distance at least `2^kc`
from `Bᶜ` and `Eᶜ`, provided `4 * 2^kc ≤ L`. -/
theorem refSmoothedMatrix_modulated_energy_le {R μ Cφ : ℝ}
    (hR : 0 < R) (hCφ : 0 ≤ Cφ) {kc : ℕ} (hL4 : 4 * (2 ^ kc) ≤ L)
    {B E Y : Region d L} (hlift : CommonLift (B ∩ E))
    (hYB : Y ⊆ away d (((2 ^ kc : ℕ) : ℝ) + 1) Bᶜ)
    (hYE : Y ⊆ away d (((2 ^ kc : ℕ) : ℝ) + 1) Eᶜ)
    {χ₀ : Spinor} (hχ₀ : ∑ i : Fin 2, ‖χ₀ i‖ ^ 2 = 1)
    {φ : Sites d L → ℝ}
    (hφ_bd : ∀ x ∈ Y, |φ x| ≤ 1)
    (hφ_lip : ∀ a : Fin d.toNat, ∀ x ∈ Y, |R * (φ (x + Pi.single a 1) - φ x)| ≤ Cφ) :
    let Γref := refSmoothedMatrix d L R kc B E χ₀
    (∑ a : Fin d.toNat, ∑ x ∈ Y, ∑ s : Fin 2,
        let Dφ := scaledDiffMat d L a R * scalarSiteDiag d L φ
        ((Dφ * Γref * Dφᴴ) (x, s) (x, s)).re) -
      μ * (∑ x ∈ Y, (φ x) ^ 2 * ∑ s : Fin 2, (Γref (x, s) (x, s)).re) ≤
    targetBulkEnergy d R φ Y +
      (kappaConst d ^ 2 * rhoStarConst d * (((2 ^ kc : ℕ) : ℝ) / R) ^ 2 +
        |μ - kappaConst d| * rhoStarConst d +
        Cφ * kappaConst d * rhoStarConst d / R) * vol d R Y := by
  intro Γref
  have hherm : Γrefᴴ = Γref := refSmoothedMatrix_isHermitian hR kc hlift χ₀
  let g2 (p : Mom d.toNat) : ℝ := convSymbol d (2 ^ kc) R p ^ 2
  let ρ₀ : ℝ := ∫ p : Mom d.toNat,
    (if ‖p‖ ^ 2 < kappaConst d then g2 p else 0) ∂(HubbardPlane.momMeasure d.toNat)
  let ρ₁ (a : Fin d.toNat) : ℝ := ∫ p : Mom d.toNat,
    (if ‖p‖ ^ 2 < kappaConst d then g2 p * Real.cos (p a / R) else 0)
      ∂(HubbardPlane.momMeasure d.toNat)
  have hproj_tr : ∑ s : Fin 2, (rankOneProj χ₀ s s).re = 1 := by
    rw [← hχ₀]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [rankOneProj, Matrix.of_apply]
    rw [mul_comm, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hshift0 : Whitney.shiftSite (L := L) (0 : Fin d.toNat → ℤ) = 0 := by
    ext j; simp [Whitney.shiftSite]
  have hshift1 : ∀ a : Fin d.toNat,
      Whitney.shiftSite (L := L) (Pi.single a (1 : ℤ)) = Pi.single a 1 := by
    intro a; ext j
    by_cases hja : j = a
    · subst hja; simp [Whitney.shiftSite]
    · simp [Whitney.shiftSite, Pi.single_eq_of_ne hja]
  have hdiag_eval : ∀ z : Sites d L,
      z ∈ away d ((2 ^ kc : ℕ) : ℝ) Bᶜ →
      z ∈ away d ((2 ^ kc : ℕ) : ℝ) Eᶜ →
      ∑ s : Fin 2, (Γref (z, s) (z, s)).re = ρ₀ / R ^ d.toNat := by
    intro z hzB hzE
    have hev : ∀ s : Fin 2, Γref (z, s) (z, s) =
        rankOneProj χ₀ s s * (((R ^ d.toNat)⁻¹ : ℝ) : ℂ) * ((ρ₀ : ℝ) : ℂ) := by
      intro s
      have h := refSmoothedMatrix_apply_of_away hR hL4 hχ₀
        (dvec := 0) (fun _ => by simp)
        hzB hzE (by simpa [hshift0] using hzB) (by simpa [hshift0] using hzE) s s
      rw [hshift0, add_zero] at h
      change refSmoothedMatrix d L R kc B E χ₀ (z, s) (z, s) = _
      rw [h]
      congr 1
      have hfn : (fun p : Mom d.toNat =>
          if ‖p‖ ^ 2 < kappaConst d then
            ((convSymbol d (2 ^ kc) R p ^ 2 : ℝ) : ℂ) *
              Complex.exp (-Complex.I *
                ((∑ j : Fin d.toNat, p j * (((0 : Fin d.toNat → ℤ) j : ℝ) / R) : ℝ) : ℂ))
          else 0) =
          fun p : Mom d.toNat =>
            (((if ‖p‖ ^ 2 < kappaConst d then g2 p else 0) : ℝ) : ℂ) := by
        funext p
        by_cases hp : ‖p‖ ^ 2 < kappaConst d <;> simp [hp, g2]
      rw [hfn, integral_complex_ofReal]
    simp_rw [hev]
    have hre : ∀ s : Fin 2,
        (rankOneProj χ₀ s s * (((R ^ d.toNat)⁻¹ : ℝ) : ℂ) * ((ρ₀ : ℝ) : ℂ)).re =
          (rankOneProj χ₀ s s).re * (ρ₀ / R ^ d.toNat) := by
      intro s
      have hc : rankOneProj χ₀ s s * (((R ^ d.toNat)⁻¹ : ℝ) : ℂ) * ((ρ₀ : ℝ) : ℂ) =
          rankOneProj χ₀ s s * (((ρ₀ / R ^ d.toNat : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hc, mul_comm (rankOneProj χ₀ s s), Complex.re_ofReal_mul, mul_comm]
    simp_rw [hre, ← Finset.sum_mul, hproj_tr, one_mul]
  have hoff_eval : ∀ (a : Fin d.toNat) (x : Sites d L), x ∈ Y →
      ∑ s : Fin 2, (Γref (x, s) (x + Pi.single a 1, s)).re = ρ₁ a / R ^ d.toNat := by
    intro a x hx
    have hxB : x ∈ away d ((2 ^ kc : ℕ) : ℝ) Bᶜ := away_mono_dist (by linarith) Bᶜ (hYB hx)
    have hxE : x ∈ away d ((2 ^ kc : ℕ) : ℝ) Eᶜ := away_mono_dist (by linarith) Eᶜ (hYE hx)
    have hxaB : x + Pi.single a 1 ∈ away d ((2 ^ kc : ℕ) : ℝ) Bᶜ := by
      simpa using step_mem_away_of_away (hYB hx) a
    have hxaE : x + Pi.single a 1 ∈ away d ((2 ^ kc : ℕ) : ℝ) Eᶜ := by
      simpa using step_mem_away_of_away (hYE hx) a
    have hdvec : ∀ j : Fin d.toNat, |(Pi.single a (1 : ℤ) : Fin d.toNat → ℤ) j| ≤ 1 := by
      intro j
      by_cases hja : j = a
      · subst hja; simp
      · simp [Pi.single_eq_of_ne hja]
    have hproj_real : ∀ s : Fin 2, rankOneProj χ₀ s s = (((‖χ₀ s‖ ^ 2 : ℝ) : ℂ)) := by
      intro s
      simp only [rankOneProj, Matrix.of_apply]
      rw [mul_comm, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hev : ∀ s : Fin 2, (Γref (x, s) (x + Pi.single a 1, s)).re =
        ‖χ₀ s‖ ^ 2 * (ρ₁ a / R ^ d.toNat) := by
      intro s
      have h := refSmoothedMatrix_apply_of_away hR hL4 hχ₀ hdvec
        hxB hxE (by rwa [hshift1]) (by rwa [hshift1]) s s
      rw [hshift1] at h
      change (refSmoothedMatrix d L R kc B E χ₀ (x, s) (x + Pi.single a 1, s)).re = _
      rw [h, hproj_real s]
      have hsum_single : ∀ p : Mom d.toNat,
          (∑ j : Fin d.toNat, p j * (((Pi.single a (1 : ℤ) : Fin d.toNat → ℤ) j : ℝ) / R)) =
            p a / R := by
        intro p
        rw [Finset.sum_eq_single a]
        · simp [div_eq_mul_inv]
        · intro j _ hja; simp [Pi.single_eq_of_ne hja]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      simp_rw [hsum_single]
      have hint_re : (∫ p : Mom d.toNat,
            (if ‖p‖ ^ 2 < kappaConst d then
              ((g2 p : ℝ) : ℂ) * Complex.exp (-Complex.I * (((p a / R : ℝ) : ℂ)))
            else 0) ∂(HubbardPlane.momMeasure d.toNat)).re = ρ₁ a := by
        have hint_int : Integrable (fun p : Mom d.toNat =>
            if ‖p‖ ^ 2 < kappaConst d then
              ((g2 p : ℝ) : ℂ) * Complex.exp (-Complex.I * (((p a / R : ℝ) : ℂ)))
            else 0) (HubbardPlane.momMeasure d.toNat) := by
          have hs : MeasurableSet {p : Mom d.toNat | ‖p‖ ^ 2 < kappaConst d} :=
            (isOpen_Iio.preimage (continuous_norm.pow 2)).measurableSet
          have hcont : Continuous fun p : Mom d.toNat =>
              ((g2 p : ℝ) : ℂ) * Complex.exp (-Complex.I * (((p a / R : ℝ) : ℂ))) :=
            (Complex.continuous_ofReal.comp ((convSymbol_continuous d (2 ^ kc) R).pow 2)).mul
              (Complex.continuous_exp.comp
                (continuous_const.mul (Complex.continuous_ofReal.comp
                  (((EuclideanSpace.proj a).continuous).div_const R))))
          have hmeas : AEStronglyMeasurable
              (fun p : Mom d.toNat =>
                if ‖p‖ ^ 2 < kappaConst d then
                  ((g2 p : ℝ) : ℂ) * Complex.exp (-Complex.I * (((p a / R : ℝ) : ℂ)))
                else 0)
              (HubbardPlane.momMeasure d.toNat) := by
            change AEStronglyMeasurable (Set.indicator {p : Mom d.toNat | ‖p‖ ^ 2 < kappaConst d} _) _
            exact (hcont.measurable.indicator hs).aestronglyMeasurable
          have hdom : Integrable
              (Set.indicator (Metric.closedBall (0 : Mom d.toNat) (Real.sqrt (kappaConst d)))
                (fun _ => (1 : ℝ))) (HubbardPlane.momMeasure d.toNat) := by
            have h1 : IntegrableOn (fun _ : Mom d.toNat => (1 : ℝ))
                (Metric.closedBall (0 : Mom d.toNat) (Real.sqrt (kappaConst d))) volume :=
              continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
            exact (h1.integrable_indicator Metric.isClosed_closedBall.measurableSet).smul_measure
              ENNReal.ofReal_ne_top
          refine hdom.mono' hmeas (Filter.Eventually.of_forall fun p => ?_)
          by_cases hp : ‖p‖ ^ 2 < kappaConst d
          · simp only [hp, ↓reduceIte, norm_mul, Complex.norm_real]
            have hg_le : ‖g2 p‖ ≤ 1 := by
              dsimp only [g2]
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              nlinarith [convSymbol_nonneg d (2 ^ kc) R p, convSymbol_le_one d (2 ^ kc) R p]
            have hexp1 : ‖Complex.exp (-Complex.I * (((p a / R : ℝ) : ℂ)))‖ = 1 := by
              have : -Complex.I * (((p a / R : ℝ) : ℂ)) =
                  Complex.I * (((-(p a / R) : ℝ) : ℂ)) := by push_cast; ring
              rw [this, norm_exp_I_mul_real]
            have hmem : p ∈ Metric.closedBall (0 : Mom d.toNat) (Real.sqrt (kappaConst d)) := by
              rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg p)]
              exact Real.sqrt_le_sqrt hp.le
            rw [hexp1, mul_one, Set.indicator_of_mem hmem]
            exact hg_le
          · simp only [hp, ↓reduceIte, norm_zero]
            exact Set.indicator_nonneg (fun _ _ => zero_le_one) p
        change RCLike.re (K := ℂ) (∫ p : Mom d.toNat,
          (if ‖p‖ ^ 2 < kappaConst d then
            ((g2 p : ℝ) : ℂ) * Complex.exp (-Complex.I * (((p a / R : ℝ) : ℂ)))
          else 0) ∂(HubbardPlane.momMeasure d.toNat)) = ρ₁ a
        rw [← integral_re hint_int]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        by_cases hp : ‖p‖ ^ 2 < kappaConst d
        · simp only [hp, ↓reduceIte, RCLike.re_to_complex, Complex.re_ofReal_mul]
          congr 1
          have harg : -Complex.I * (((p a / R : ℝ) : ℂ)) =
              (((-(p a / R) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
          rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
        · simp [hp]
      have hmul_re : ∀ z : ℂ,
          ((((‖χ₀ s‖ ^ 2 : ℝ) : ℂ) * (((R ^ d.toNat)⁻¹ : ℝ) : ℂ) * z)).re =
            ‖χ₀ s‖ ^ 2 * (z.re / R ^ d.toNat) := by
        intro z
        have hc : (((‖χ₀ s‖ ^ 2 : ℝ) : ℂ) * (((R ^ d.toNat)⁻¹ : ℝ) : ℂ) * z) =
            (((‖χ₀ s‖ ^ 2 * (R ^ d.toNat)⁻¹ : ℝ) : ℂ)) * z := by push_cast; ring
        rw [hc, Complex.re_ofReal_mul]
        ring
      rw [hmul_re]
      dsimp only [g2] at hint_re
      rw [hint_re]
    simp_rw [hev, ← Finset.sum_mul, hχ₀, one_mul]
  have hDφ_site : ∀ (a : Fin d.toNat) (x : Sites d L), x ∈ Y →
      (∑ s : Fin 2,
          let Dφ := scaledDiffMat d L a R * scalarSiteDiag d L φ
          ((Dφ * Γref * Dφᴴ) (x, s) (x, s)).re) =
        ((R * (φ (x + Pi.single a 1) - φ x)) ^ 2 * ρ₀ +
          φ x * φ (x + Pi.single a 1) * (R ^ 2 * 2 * (ρ₀ - ρ₁ a))) / R ^ d.toNat := by
    intro a x hx
    let Dφ := scaledDiffMat d L a R * scalarSiteDiag d L φ
    let x' := x + Pi.single a 1
    have hxB : x ∈ away d ((2 ^ kc : ℕ) : ℝ) Bᶜ := away_mono_dist (by linarith) Bᶜ (hYB hx)
    have hxE : x ∈ away d ((2 ^ kc : ℕ) : ℝ) Eᶜ := away_mono_dist (by linarith) Eᶜ (hYE hx)
    have hx'B : x' ∈ away d ((2 ^ kc : ℕ) : ℝ) Bᶜ := by
      simpa [x'] using step_mem_away_of_away (hYB hx) a
    have hx'E : x' ∈ away d ((2 ^ kc : ℕ) : ℝ) Eᶜ := by
      simpa [x'] using step_mem_away_of_away (hYE hx) a
    have hpt_s : ∀ s : Fin 2,
        ((Dφ * Γref * Dφᴴ) (x, s) (x, s)).re =
          R ^ 2 * ((φ x') ^ 2 * (Γref (x', s) (x', s)).re +
            (φ x) ^ 2 * (Γref (x, s) (x, s)).re -
            2 * φ x * φ x' * (Γref (x, s) (x', s)).re) := by
      intro s
      have hleft : ∀ j : Orb d L,
          (Dφ * Γref) (x, s) j =
            (R : ℂ) * ((φ x' : ℂ) * Γref (x', s) j - (φ x : ℂ) * Γref (x, s) j) := by
        intro j
        dsimp only [Dφ]
        rw [Matrix.mul_assoc, scaledDiffMat_mul_apply, scalarSiteDiag,
          Matrix.diagonal_mul, Matrix.diagonal_mul]
      have hright : ((Dφ * Γref) * Dφᴴ) (x, s) (x, s) =
          star ((Dφ * (Dφ * Γref)ᴴ) (x, s) (x, s)) := by
        have h1 : (Dφ * (Dφ * Γref)ᴴ)ᴴ = (Dφ * Γref) * Dφᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [← h1, Matrix.conjTranspose_apply]
      have hinner : (Dφ * (Dφ * Γref)ᴴ) (x, s) (x, s) =
          (R : ℂ) * ((φ x' : ℂ) * (Dφ * Γref)ᴴ (x', s) (x, s) -
            (φ x : ℂ) * (Dφ * Γref)ᴴ (x, s) (x, s)) := by
        dsimp only [Dφ]
        rw [Matrix.mul_assoc, scaledDiffMat_mul_apply, scalarSiteDiag,
          Matrix.diagonal_mul, Matrix.diagonal_mul]
      rw [hright, hinner, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
        hleft (x', s), hleft (x, s)]
      have hsym : (Γref (x', s) (x, s)).re = (Γref (x, s) (x', s)).re ∧
          (Γref (x', s) (x, s)).im = -(Γref (x, s) (x', s)).im := by
        have hh : star (Γref (x, s) (x', s)) = Γref (x', s) (x, s) := by
          rw [← Matrix.conjTranspose_apply, hherm]
        rw [← hh, RCLike.star_def]
        exact ⟨Complex.conj_re _, Complex.conj_im _⟩
      simp only [RCLike.star_def, map_mul, map_sub, Complex.conj_ofReal,
        RingHomCompTriple.comp_apply, RingHom.id_apply,
        Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
        hsym.1]
      ring
    change (∑ s : Fin 2, ((Dφ * Γref * Dφᴴ) (x, s) (x, s)).re) = _
    rw [Finset.sum_congr rfl fun s _ => hpt_s s, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      hdiag_eval x hxB hxE, hdiag_eval x' hx'B hx'E, hoff_eval a x hx]
    dsimp only [x']
    ring
  -- Integrability helpers on the Fermi ball for bounding `ρ₀` and `∑_a R² * 2 * (ρ₀ - ρ₁ a)`:
  have hind_int : ∀ (f : Mom d.toNat → ℝ) (C : ℝ),
      0 ≤ C → Continuous f →
      (∀ p : Mom d.toNat, ‖p‖ ^ 2 < kappaConst d → |f p| ≤ C) →
      Integrable (fun p : Mom d.toNat => if ‖p‖ ^ 2 < kappaConst d then f p else 0)
        (HubbardPlane.momMeasure d.toNat) := by
    intro f C hC hf hbd
    have hs : MeasurableSet {p : Mom d.toNat | ‖p‖ ^ 2 < kappaConst d} :=
      (isOpen_Iio.preimage (continuous_norm.pow 2)).measurableSet
    have hmeas : AEStronglyMeasurable
        (fun p : Mom d.toNat => if ‖p‖ ^ 2 < kappaConst d then f p else 0)
        (HubbardPlane.momMeasure d.toNat) := by
      change AEStronglyMeasurable (Set.indicator {p : Mom d.toNat | ‖p‖ ^ 2 < kappaConst d} f) _
      exact (hf.measurable.indicator hs).aestronglyMeasurable
    have hdom : Integrable
        (Set.indicator (Metric.closedBall (0 : Mom d.toNat) (Real.sqrt (kappaConst d)))
          (fun _ => C)) (HubbardPlane.momMeasure d.toNat) := by
      have h1 : IntegrableOn (fun _ : Mom d.toNat => C)
          (Metric.closedBall (0 : Mom d.toNat) (Real.sqrt (kappaConst d))) volume :=
        continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
      exact (h1.integrable_indicator Metric.isClosed_closedBall.measurableSet).smul_measure
        ENNReal.ofReal_ne_top
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : ‖p‖ ^ 2 < kappaConst d
    · simp only [hp, ↓reduceIte, Real.norm_eq_abs]
      have hmem : p ∈ Metric.closedBall (0 : Mom d.toNat) (Real.sqrt (kappaConst d)) := by
        rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg p)]
        exact Real.sqrt_le_sqrt hp.le
      rw [Set.indicator_of_mem hmem]
      exact hbd p hp
    · simp only [hp, ↓reduceIte, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hC) p
  have hint_one_eq : ∫ p : Mom d.toNat,
      (if ‖p‖ ^ 2 < kappaConst d then (1 : ℝ) else 0) ∂(HubbardPlane.momMeasure d.toNat) =
      rhoStarConst d := by
    have h := congrArg Complex.re (Sec7Palm.fermiKernel_zero_eq_rhoStar d)
    rw [Complex.ofReal_re] at h
    rw [← h]
    unfold fermiKernel
    have heq : (fun p : Mom d.toNat =>
        if ‖p‖ ^ 2 < kappaConst d then
          Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * (0 : Fin d.toNat → ℝ) j : ℝ) : ℂ))
        else 0) =
        fun p : Mom d.toNat => (((if ‖p‖ ^ 2 < kappaConst d then (1 : ℝ) else 0) : ℝ) : ℂ) := by
      funext p
      by_cases hp : ‖p‖ ^ 2 < kappaConst d <;> simp [hp]
    rw [heq, integral_complex_ofReal, Complex.ofReal_re]
  have hint_one : Integrable
      (fun p : Mom d.toNat => if ‖p‖ ^ 2 < kappaConst d then (1 : ℝ) else 0)
      (HubbardPlane.momMeasure d.toNat) :=
    hind_int (fun _ => 1) 1 zero_le_one continuous_const (fun _ _ => by simp)
  have hint_g2 : Integrable
      (fun p : Mom d.toNat => if ‖p‖ ^ 2 < kappaConst d then g2 p else 0)
      (HubbardPlane.momMeasure d.toNat) :=
    hind_int g2 1 zero_le_one ((convSymbol_continuous d (2 ^ kc) R).pow 2) fun p _ => by
      dsimp only [g2]
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [convSymbol_nonneg d (2 ^ kc) R p, convSymbol_le_one d (2 ^ kc) R p]
  have hint_g2_cos : ∀ a : Fin d.toNat, Integrable
      (fun p : Mom d.toNat =>
        if ‖p‖ ^ 2 < kappaConst d then g2 p * Real.cos (p a / R) else 0)
      (HubbardPlane.momMeasure d.toNat) := by
    intro a
    refine hind_int _ 1 zero_le_one
      (((convSymbol_continuous d (2 ^ kc) R).pow 2).mul
        (Real.continuous_cos.comp (((EuclideanSpace.proj a).continuous).div_const R)))
      fun p _ => ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hg : g2 p ≤ 1 := by
      dsimp only [g2]
      nlinarith [convSymbol_nonneg d (2 ^ kc) R p, convSymbol_le_one d (2 ^ kc) R p]
    exact (mul_le_mul hg (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hρ₀_nn : 0 ≤ ρ₀ :=
    integral_nonneg fun p => by dsimp [g2]; split_ifs <;> positivity
  have hρ₀_le : ρ₀ ≤ rhoStarConst d := by
    rw [← hint_one_eq]
    refine integral_mono hint_g2 hint_one fun p => ?_
    by_cases hp : ‖p‖ ^ 2 < kappaConst d
    · simp only [hp, ↓reduceIte, g2]
      nlinarith [convSymbol_nonneg d (2 ^ kc) R p, convSymbol_le_one d (2 ^ kc) R p]
    · simp [hp]
  have hdiff_a_eq : ∀ a : Fin d.toNat,
      R ^ 2 * 2 * (ρ₀ - ρ₁ a) =
        ∫ p : Mom d.toNat,
          (if ‖p‖ ^ 2 < kappaConst d then g2 p * (R ^ 2 * (2 * (1 - Real.cos (p a / R)))) else 0)
          ∂(HubbardPlane.momMeasure d.toNat) := by
    intro a
    dsimp only [ρ₀, ρ₁]
    rw [← integral_sub hint_g2 (hint_g2_cos a), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : ‖p‖ ^ 2 < kappaConst d
    · simp [hp]; ring
    · simp [hp]
  have hdiff_a_nn : ∀ a : Fin d.toNat, 0 ≤ R ^ 2 * 2 * (ρ₀ - ρ₁ a) := by
    intro a
    rw [hdiff_a_eq a]
    refine integral_nonneg fun p => ?_
    by_cases hp : ‖p‖ ^ 2 < kappaConst d
    · simp only [hp, ↓reduceIte]
      exact mul_nonneg (sq_nonneg _)
        (mul_nonneg (sq_nonneg R) (by linarith [Real.cos_le_one (p a / R)]))
    · simp [hp]
  have hdiff_a_le : ∀ a : Fin d.toNat,
      R ^ 2 * 2 * (ρ₀ - ρ₁ a) ≤
        ∫ p : Mom d.toNat,
          (if ‖p‖ ^ 2 < kappaConst d then g2 p * (p a) ^ 2 else 0)
          ∂(HubbardPlane.momMeasure d.toNat) := by
    intro a
    rw [hdiff_a_eq a]
    have hint_lhs : Integrable
        (fun p : Mom d.toNat =>
          if ‖p‖ ^ 2 < kappaConst d then g2 p * (R ^ 2 * (2 * (1 - Real.cos (p a / R)))) else 0)
        (HubbardPlane.momMeasure d.toNat) := by
      have h := (hint_g2.sub (hint_g2_cos a)).const_mul (R ^ 2 * 2)
      refine h.congr (Filter.Eventually.of_forall fun p => ?_)
      by_cases hp : ‖p‖ ^ 2 < kappaConst d
      · simp [hp]; ring
      · simp [hp]
    have hint_rhs : Integrable
        (fun p : Mom d.toNat => if ‖p‖ ^ 2 < kappaConst d then g2 p * (p a) ^ 2 else 0)
        (HubbardPlane.momMeasure d.toNat) := by
      refine hind_int _ (kappaConst d) (Sec1.kappaConst_pos d).le
        (((convSymbol_continuous d (2 ^ kc) R).pow 2).mul
          (((EuclideanSpace.proj a).continuous).pow 2)) fun p hp => ?_
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hg : g2 p ≤ 1 := by
        dsimp only [g2]
        nlinarith [convSymbol_nonneg d (2 ^ kc) R p, convSymbol_le_one d (2 ^ kc) R p]
      have hpa : (p a) ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have heq : (p a) ^ 2 = ‖p a‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
        rw [heq]
        exact Finset.single_le_sum (f := fun j => ‖p j‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      nlinarith
    refine integral_mono hint_lhs hint_rhs fun p => ?_
    by_cases hp : ‖p‖ ^ 2 < kappaConst d
    · simp only [hp, ↓reduceIte]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hcos := two_mul_one_sub_cos_le_sq (p a / R)
      have hmul := mul_le_mul_of_nonneg_left hcos (sq_nonneg R)
      have hR0 : R ≠ 0 := hR.ne'
      have hrew : R ^ 2 * (p a / R) ^ 2 = (p a) ^ 2 := by field_simp
      rwa [hrew] at hmul
    · simp [hp]
  have hsum_diff_le_kin : (∑ a : Fin d.toNat, R ^ 2 * 2 * (ρ₀ - ρ₁ a)) ≤
      ∫ p : Mom d.toNat,
        (if ‖p‖ ^ 2 < kappaConst d then g2 p * ‖p‖ ^ 2 else 0)
        ∂(HubbardPlane.momMeasure d.toNat) := by
    have hint_pa : ∀ a : Fin d.toNat, Integrable
        (fun p : Mom d.toNat => if ‖p‖ ^ 2 < kappaConst d then g2 p * (p a) ^ 2 else 0)
        (HubbardPlane.momMeasure d.toNat) := by
      intro a
      refine hind_int _ (kappaConst d) (Sec1.kappaConst_pos d).le
        (((convSymbol_continuous d (2 ^ kc) R).pow 2).mul
          (((EuclideanSpace.proj a).continuous).pow 2)) fun p hp => ?_
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hg : g2 p ≤ 1 := by
        dsimp only [g2]
        nlinarith [convSymbol_nonneg d (2 ^ kc) R p, convSymbol_le_one d (2 ^ kc) R p]
      have hpa : (p a) ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have heq : (p a) ^ 2 = ‖p a‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
        rw [heq]
        exact Finset.single_le_sum (f := fun j => ‖p j‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      nlinarith
    calc (∑ a : Fin d.toNat, R ^ 2 * 2 * (ρ₀ - ρ₁ a))
        ≤ ∑ a : Fin d.toNat, ∫ p : Mom d.toNat,
            (if ‖p‖ ^ 2 < kappaConst d then g2 p * (p a) ^ 2 else 0)
            ∂(HubbardPlane.momMeasure d.toNat) :=
          Finset.sum_le_sum fun a _ => hdiff_a_le a
      _ = ∫ p : Mom d.toNat,
            (∑ a : Fin d.toNat, if ‖p‖ ^ 2 < kappaConst d then g2 p * (p a) ^ 2 else 0)
            ∂(HubbardPlane.momMeasure d.toNat) :=
          (integral_finsetSum Finset.univ fun a _ => hint_pa a).symm
      _ = ∫ p : Mom d.toNat,
            (if ‖p‖ ^ 2 < kappaConst d then g2 p * ‖p‖ ^ 2 else 0)
            ∂(HubbardPlane.momMeasure d.toNat) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
          by_cases hp : ‖p‖ ^ 2 < kappaConst d
          · simp only [hp, ↓reduceIte, ← Finset.mul_sum]
            congr 1
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, sq_abs]
          · simp [hp]
  have hsum_diff_le_κρ : (∑ a : Fin d.toNat, R ^ 2 * 2 * (ρ₀ - ρ₁ a)) ≤
      kappaConst d * rhoStarConst d := by
    have hint_g2p : Integrable
        (fun p : Mom d.toNat => if ‖p‖ ^ 2 < kappaConst d then g2 p * ‖p‖ ^ 2 else 0)
        (HubbardPlane.momMeasure d.toNat) :=
      hind_int _ (kappaConst d) (Sec1.kappaConst_pos d).le
        (((convSymbol_continuous d (2 ^ kc) R).pow 2).mul (continuous_norm.pow 2)) fun p hp => by
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hg : g2 p ≤ 1 := by
          dsimp only [g2]
          nlinarith [convSymbol_nonneg d (2 ^ kc) R p, convSymbol_le_one d (2 ^ kc) R p]
        nlinarith [sq_nonneg ‖p‖]
    refine hsum_diff_le_kin.trans ?_
    have h1 : ∫ p : Mom d.toNat,
        (if ‖p‖ ^ 2 < kappaConst d then g2 p * ‖p‖ ^ 2 else 0)
        ∂(HubbardPlane.momMeasure d.toNat) ≤
        ∫ p : Mom d.toNat,
          (kappaConst d * if ‖p‖ ^ 2 < kappaConst d then (1 : ℝ) else 0)
          ∂(HubbardPlane.momMeasure d.toNat) := by
      refine integral_mono hint_g2p (hint_one.const_mul (kappaConst d)) fun p => ?_
      by_cases hp : ‖p‖ ^ 2 < kappaConst d
      · simp only [hp, ↓reduceIte, mul_one]
        have hg : g2 p ≤ 1 := by
          dsimp only [g2]
          nlinarith [convSymbol_nonneg d (2 ^ kc) R p, convSymbol_le_one d (2 ^ kc) R p]
        nlinarith [sq_nonneg ‖p‖]
      · simp [hp]
    rwa [integral_const_mul, hint_one_eq] at h1
  have hbulk_rate : (∑ a : Fin d.toNat, R ^ 2 * 2 * (ρ₀ - ρ₁ a)) - kappaConst d * ρ₀ ≤
      -exchangeDensity d.toNat +
        kappaConst d ^ 2 * rhoStarConst d * (((2 ^ kc : ℕ) : ℝ) / R) ^ 2 := by
    have hint_g2p : Integrable
        (fun p : Mom d.toNat => if ‖p‖ ^ 2 < kappaConst d then g2 p * ‖p‖ ^ 2 else 0)
        (HubbardPlane.momMeasure d.toNat) :=
      hind_int _ (kappaConst d) (Sec1.kappaConst_pos d).le
        (((convSymbol_continuous d (2 ^ kc) R).pow 2).mul (continuous_norm.pow 2)) fun p hp => by
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hg : g2 p ≤ 1 := by
          dsimp only [g2]
          nlinarith [convSymbol_nonneg d (2 ^ kc) R p, convSymbol_le_one d (2 ^ kc) R p]
        nlinarith [sq_nonneg ‖p‖]
    have hint_exc : Integrable
        (fun p : Mom d.toNat => if ‖p‖ ^ 2 < kappaConst d then kappaConst d - ‖p‖ ^ 2 else 0)
        (HubbardPlane.momMeasure d.toNat) :=
      hind_int _ (kappaConst d) (Sec1.kappaConst_pos d).le
        (continuous_const.sub (continuous_norm.pow 2)) fun p hp => by
        rw [abs_of_nonneg (by linarith)]
        linarith [sq_nonneg ‖p‖]
    have hac1 : 1 ≤ 2 ^ kc := Nat.one_le_two_pow
    calc (∑ a : Fin d.toNat, R ^ 2 * 2 * (ρ₀ - ρ₁ a)) - kappaConst d * ρ₀
        ≤ (∫ p : Mom d.toNat,
            (if ‖p‖ ^ 2 < kappaConst d then g2 p * ‖p‖ ^ 2 else 0)
            ∂(HubbardPlane.momMeasure d.toNat)) -
          kappaConst d * ρ₀ := sub_le_sub_right hsum_diff_le_kin _
      _ = ∫ p : Mom d.toNat,
            (if ‖p‖ ^ 2 < kappaConst d then g2 p * (‖p‖ ^ 2 - kappaConst d) else 0)
            ∂(HubbardPlane.momMeasure d.toNat) := by
          dsimp only [ρ₀]
          rw [← integral_const_mul, ← integral_sub hint_g2p (hint_g2.const_mul (kappaConst d))]
          refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
          by_cases hp : ‖p‖ ^ 2 < kappaConst d
          · simp [hp]; ring
          · simp [hp]
      _ ≤ ∫ p : Mom d.toNat,
            ((-(if ‖p‖ ^ 2 < kappaConst d then kappaConst d - ‖p‖ ^ 2 else 0)) +
              (kappaConst d ^ 2 * (((2 ^ kc : ℕ) : ℝ) / R) ^ 2) *
                (if ‖p‖ ^ 2 < kappaConst d then (1 : ℝ) else 0))
            ∂(HubbardPlane.momMeasure d.toNat) := by
          have hint_sub : Integrable
              (fun p : Mom d.toNat =>
                if ‖p‖ ^ 2 < kappaConst d then g2 p * (‖p‖ ^ 2 - kappaConst d) else 0)
              (HubbardPlane.momMeasure d.toNat) := by
            have h := hint_g2p.sub (hint_g2.const_mul (kappaConst d))
            refine h.congr (Filter.Eventually.of_forall fun p => ?_)
            by_cases hp : ‖p‖ ^ 2 < kappaConst d
            · simp [hp]; ring
            · simp [hp]
          refine integral_mono hint_sub
            (hint_exc.neg.add (hint_one.const_mul _)) fun p => ?_
          by_cases hp : ‖p‖ ^ 2 < kappaConst d
          · simp only [hp, ↓reduceIte, mul_one]
            have h1sub := one_sub_convSymbol_sq_le d hac1 hR p
            change 1 - g2 p ≤ (((2 ^ kc : ℕ) : ℝ) / R) ^ 2 * ‖p‖ ^ 2 at h1sub
            have h1sub_κ : 1 - g2 p ≤ (((2 ^ kc : ℕ) : ℝ) / R) ^ 2 * kappaConst d :=
              h1sub.trans (mul_le_mul_of_nonneg_left hp.le (sq_nonneg _))
            have hid : g2 p * (‖p‖ ^ 2 - kappaConst d) =
                -(kappaConst d - ‖p‖ ^ 2) + (1 - g2 p) * (kappaConst d - ‖p‖ ^ 2) := by ring
            rw [hid]
            have hrem : (1 - g2 p) * (kappaConst d - ‖p‖ ^ 2) ≤
                ((((2 ^ kc : ℕ) : ℝ) / R) ^ 2 * kappaConst d) * kappaConst d :=
              mul_le_mul h1sub_κ (by linarith [sq_nonneg ‖p‖]) (by linarith)
                (mul_nonneg (sq_nonneg _) (Sec1.kappaConst_pos d).le)
            linarith
          · simp [hp]
      _ = -exchangeDensity d.toNat +
            kappaConst d ^ 2 * rhoStarConst d * (((2 ^ kc : ℕ) : ℝ) / R) ^ 2 := by
          have hadd := integral_add
            (f := fun p : Mom d.toNat =>
              -(if ‖p‖ ^ 2 < kappaConst d then kappaConst d - ‖p‖ ^ 2 else 0))
            (g := fun p : Mom d.toNat =>
              (kappaConst d ^ 2 * (((2 ^ kc : ℕ) : ℝ) / R) ^ 2) *
                (if ‖p‖ ^ 2 < kappaConst d then (1 : ℝ) else 0))
            hint_exc.neg (hint_one.const_mul _)
          rw [hadd, integral_neg, fermi_ball_excess_integral d, integral_const_mul, hint_one_eq]
          ring
  -- Combine site-by-site across `x ∈ Y`:
  have hlhs_eq : (∑ a : Fin d.toNat, ∑ x ∈ Y, ∑ s : Fin 2,
        let Dφ := scaledDiffMat d L a R * scalarSiteDiag d L φ
        ((Dφ * Γref * Dφᴴ) (x, s) (x, s)).re) -
      μ * (∑ x ∈ Y, (φ x) ^ 2 * ∑ s : Fin 2, (Γref (x, s) (x, s)).re) =
      (∑ x ∈ Y,
        ((∑ a : Fin d.toNat,
            ((R * (φ (x + Pi.single a 1) - φ x)) ^ 2 * ρ₀ +
              φ x * φ (x + Pi.single a 1) * (R ^ 2 * 2 * (ρ₀ - ρ₁ a)))) -
          μ * (φ x) ^ 2 * ρ₀)) / R ^ d.toNat := by
    rw [Finset.sum_comm]
    have h1 : (∑ x ∈ Y, ∑ a : Fin d.toNat, ∑ s : Fin 2,
          let Dφ := scaledDiffMat d L a R * scalarSiteDiag d L φ
          ((Dφ * Γref * Dφᴴ) (x, s) (x, s)).re) =
        (∑ x ∈ Y, ∑ a : Fin d.toNat,
          ((R * (φ (x + Pi.single a 1) - φ x)) ^ 2 * ρ₀ +
            φ x * φ (x + Pi.single a 1) * (R ^ 2 * 2 * (ρ₀ - ρ₁ a)))) / R ^ d.toNat := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => hDφ_site a x hx
    have h2 : (∑ x ∈ Y, (φ x) ^ 2 * ∑ s : Fin 2, (Γref (x, s) (x, s)).re) =
        (∑ x ∈ Y, (φ x) ^ 2 * ρ₀) / R ^ d.toNat := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hdiag_eval x (away_mono_dist (by linarith) Bᶜ (hYB hx))
        (away_mono_dist (by linarith) Eᶜ (hYE hx)), mul_div_assoc]
    rw [h1, h2, ← mul_div_assoc, ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hlhs_eq]
  let errSite : ℝ :=
    kappaConst d ^ 2 * rhoStarConst d * (((2 ^ kc : ℕ) : ℝ) / R) ^ 2 +
      |μ - kappaConst d| * rhoStarConst d +
      Cφ * kappaConst d * rhoStarConst d / R
  have hrhs_eq : targetBulkEnergy d R φ Y + errSite * vol d R Y =
      (∑ x ∈ Y, (-exchangeDensity d.toNat * (φ x) ^ 2 +
        rhoStarConst d * (∑ a : Fin d.toNat, (R * (φ (x + Pi.single a 1) - φ x)) ^ 2) +
        errSite)) / R ^ d.toNat := by
    unfold targetBulkEnergy vol
    have hsplit_sum : (∑ x ∈ Y, (-exchangeDensity d.toNat * (φ x) ^ 2 +
          rhoStarConst d * (∑ a : Fin d.toNat, (R * (φ (x + Pi.single a 1) - φ x)) ^ 2) +
          errSite)) =
        (∑ x ∈ Y, (-exchangeDensity d.toNat * (φ x) ^ 2 +
          rhoStarConst d * (∑ a : Fin d.toNat, (R * (φ (x + Pi.single a 1) - φ x)) ^ 2))) +
        (Y.card : ℝ) * errSite := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsplit_sum, add_div]
    ring
  rw [hrhs_eq]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx => ?_) (pow_nonneg hR.le _)
  have hφ_sq_le : (φ x) ^ 2 ≤ 1 := by
    rw [← sq_abs (φ x)]
    nlinarith [abs_nonneg (φ x), hφ_bd x hx]
  have hgrad_part : (∑ a : Fin d.toNat, (R * (φ (x + Pi.single a 1) - φ x)) ^ 2 * ρ₀) ≤
      rhoStarConst d * ∑ a : Fin d.toNat, (R * (φ (x + Pi.single a 1) - φ x)) ^ 2 := by
    rw [← Finset.sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hρ₀_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsplit_a : (∑ a : Fin d.toNat,
        ((R * (φ (x + Pi.single a 1) - φ x)) ^ 2 * ρ₀ +
          φ x * φ (x + Pi.single a 1) * (R ^ 2 * 2 * (ρ₀ - ρ₁ a)))) -
      μ * (φ x) ^ 2 * ρ₀ =
      (∑ a : Fin d.toNat, (R * (φ (x + Pi.single a 1) - φ x)) ^ 2 * ρ₀) +
        (φ x) ^ 2 * ((∑ a : Fin d.toNat, R ^ 2 * 2 * (ρ₀ - ρ₁ a)) - kappaConst d * ρ₀) +
        (φ x) ^ 2 * ((kappaConst d - μ) * ρ₀) +
        ∑ a : Fin d.toNat,
          (φ x * (φ (x + Pi.single a 1) - φ x)) * (R ^ 2 * 2 * (ρ₀ - ρ₁ a)) := by
    have hprod_id : ∀ a : Fin d.toNat,
        φ x * φ (x + Pi.single a 1) * (R ^ 2 * 2 * (ρ₀ - ρ₁ a)) =
          (φ x) ^ 2 * (R ^ 2 * 2 * (ρ₀ - ρ₁ a)) +
            (φ x * (φ (x + Pi.single a 1) - φ x)) * (R ^ 2 * 2 * (ρ₀ - ρ₁ a)) :=
      fun _ => by ring
    simp_rw [hprod_id, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hbulk_part : (φ x) ^ 2 *
      ((∑ a : Fin d.toNat, R ^ 2 * 2 * (ρ₀ - ρ₁ a)) - kappaConst d * ρ₀) ≤
      -exchangeDensity d.toNat * (φ x) ^ 2 +
        kappaConst d ^ 2 * rhoStarConst d * (((2 ^ kc : ℕ) : ℝ) / R) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hbulk_rate (sq_nonneg (φ x))
    have h2 : (φ x) ^ 2 * (kappaConst d ^ 2 * rhoStarConst d * (((2 ^ kc : ℕ) : ℝ) / R) ^ 2) ≤
        1 * (kappaConst d ^ 2 * rhoStarConst d * (((2 ^ kc : ℕ) : ℝ) / R) ^ 2) :=
      mul_le_mul_of_nonneg_right hφ_sq_le
        (mul_nonneg (mul_nonneg (sq_nonneg _) (Sec1.rhoStarConst_pos d).le) (sq_nonneg _))
    linarith
  have hμ_part : (φ x) ^ 2 * ((kappaConst d - μ) * ρ₀) ≤
      |μ - kappaConst d| * rhoStarConst d := by
    have h1 : (kappaConst d - μ) * ρ₀ ≤ |μ - kappaConst d| * rhoStarConst d := by
      calc (kappaConst d - μ) * ρ₀
          ≤ |kappaConst d - μ| * ρ₀ := mul_le_mul_of_nonneg_right (le_abs_self _) hρ₀_nn
        _ = |μ - kappaConst d| * ρ₀ := by rw [abs_sub_comm]
        _ ≤ |μ - kappaConst d| * rhoStarConst d :=
            mul_le_mul_of_nonneg_left hρ₀_le (abs_nonneg _)
    calc (φ x) ^ 2 * ((kappaConst d - μ) * ρ₀)
        ≤ (φ x) ^ 2 * (|μ - kappaConst d| * rhoStarConst d) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ ≤ 1 * (|μ - kappaConst d| * rhoStarConst d) :=
          mul_le_mul_of_nonneg_right hφ_sq_le
            (mul_nonneg (abs_nonneg _) (Sec1.rhoStarConst_pos d).le)
      _ = |μ - kappaConst d| * rhoStarConst d := one_mul _
  have hshift_part : (∑ a : Fin d.toNat,
      (φ x * (φ (x + Pi.single a 1) - φ x)) * (R ^ 2 * 2 * (ρ₀ - ρ₁ a))) ≤
      Cφ * kappaConst d * rhoStarConst d / R := by
    have hpt_a : ∀ a : Fin d.toNat,
        (φ x * (φ (x + Pi.single a 1) - φ x)) * (R ^ 2 * 2 * (ρ₀ - ρ₁ a)) ≤
          (Cφ / R) * (R ^ 2 * 2 * (ρ₀ - ρ₁ a)) := by
      intro a
      refine mul_le_mul_of_nonneg_right ?_ (hdiff_a_nn a)
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      have hdiff_φ : |φ (x + Pi.single a 1) - φ x| ≤ Cφ / R := by
        rw [le_div_iff₀ hR, mul_comm, ← abs_of_pos hR, ← abs_mul]
        exact hφ_lip a x hx
      calc |φ x| * |φ (x + Pi.single a 1) - φ x|
          ≤ 1 * (Cφ / R) := mul_le_mul (hφ_bd x hx) hdiff_φ (abs_nonneg _) zero_le_one
        _ = Cφ / R := one_mul _
    calc (∑ a : Fin d.toNat,
          (φ x * (φ (x + Pi.single a 1) - φ x)) * (R ^ 2 * 2 * (ρ₀ - ρ₁ a)))
        ≤ ∑ a : Fin d.toNat, (Cφ / R) * (R ^ 2 * 2 * (ρ₀ - ρ₁ a)) :=
          Finset.sum_le_sum fun a _ => hpt_a a
      _ = (Cφ / R) * ∑ a : Fin d.toNat, (R ^ 2 * 2 * (ρ₀ - ρ₁ a)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (Cφ / R) * (kappaConst d * rhoStarConst d) :=
          mul_le_mul_of_nonneg_left hsum_diff_le_κρ (div_nonneg hCφ hR.le)
      _ = Cφ * kappaConst d * rhoStarConst d / R := by ring
  rw [hsplit_a]
  dsimp only [errSite]
  linarith

end RefSmoothedEval
end WeakExchange
