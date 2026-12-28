-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Ellipticity
public import WeakExchange.Cut
import Mathlib

/-!
# Local spinor lift and Fermi-sea quadratic-form calculation

This module connects the spinor and Bloch-vector conventions of
`HubbardDoping.Spin` and `HubbardFerro`, constructs local normalized complex
2-spinors with prescribed Bloch directions on patches of diameter at most `1`
via the spectral projector `(1 + n · σ) / 2`, and establishes the lattice
Fermi-sea quadratic-form identity and partition-of-unity gradient bound needed
for the collar sea energy estimate.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence HubbardFerro HubbardSurface
open HubbardDoping.Spin (sigma nvec ip)
open HubbardTexture (sq2 IsProj)
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-! ## Section 1: Spinor coordinates and Bloch vectors -/

/-- The Pauli matrices of `HubbardDoping.Spin` coincide with `HubbardCoexistence.pauli`. -/
lemma sigma_eq_pauli : sigma = pauli := rfl

/-- The Bloch vector `HubbardFerro.blochVec` coincides with `HubbardDoping.Spin.nvec`. -/
lemma blochVec_eq_nvec (χ : Spinor) : blochVec χ = nvec χ := rfl

lemma blochVec_apply_eq_nvec (χ : Spinor) (a : Fin 3) : blochVec χ a = nvec χ a := rfl

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma sq2_eq_re_im (χ : Spinor) :
    sq2 χ = ((χ 0).re ^ 2 + (χ 0).im ^ 2) + ((χ 1).re ^ 2 + (χ 1).im ^ 2) := by
  simp only [sq2, Fin.sum_univ_two, complex_norm_sq_eq]

lemma sq2_eq_sum_norm_sq (χ : Spinor) : sq2 χ = ∑ i : Fin 2, ‖χ i‖ ^ 2 := rfl

lemma ip_self_eq_sq2 (χ : Spinor) : ip χ χ = (sq2 χ : ℂ) := by
  apply Complex.ext
  · simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
      sq2_eq_re_im, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re]
    ring
  · simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
      Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    ring

lemma sq2_eq_one_iff_ip (χ : Spinor) : sq2 χ = 1 ↔ ip χ χ = 1 := by
  rw [ip_self_eq_sq2]
  exact ⟨fun h => by rw [h, Complex.ofReal_one], fun h => by exact_mod_cast h⟩

lemma sq2_smul (c : ℂ) (χ : Spinor) : sq2 (c • χ) = ‖c‖ ^ 2 * sq2 χ := by
  simp only [sq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

lemma sq2_star (χ : Spinor) : sq2 (star χ) = sq2 χ := by
  simp only [sq2, Pi.star_apply, norm_star]

lemma sq2_star_sub (χ χ' : Spinor) : sq2 (star χ - star χ') = sq2 (χ - χ') := by
  simp only [sq2, Pi.sub_apply, Pi.star_apply, ← star_sub, norm_star]

lemma sq2_eq_zero_iff (χ : Spinor) : sq2 χ = 0 ↔ χ = 0 := by
  constructor
  · intro h
    funext i
    have hi : ‖χ i‖ ^ 2 ≤ sq2 χ :=
      Finset.single_le_sum (f := fun j => ‖χ j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h0 : ‖χ i‖ = 0 := by nlinarith [norm_nonneg (χ i)]
    exact norm_eq_zero.mp h0
  · rintro rfl
    simp [sq2]

private lemma blochVec_zero (χ : Spinor) :
    blochVec χ 0 = 2 * ((χ 0).re * (χ 1).re + (χ 0).im * (χ 1).im) := by
  simp [blochVec, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

private lemma blochVec_one (χ : Spinor) :
    blochVec χ 1 = 2 * ((χ 0).re * (χ 1).im - (χ 0).im * (χ 1).re) := by
  simp [blochVec, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

private lemma blochVec_two (χ : Spinor) :
    blochVec χ 2 = ((χ 0).re ^ 2 + (χ 0).im ^ 2) - ((χ 1).re ^ 2 + (χ 1).im ^ 2) := by
  simp [blochVec, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- For every spinor `χ`, `|blochVec χ| = ‖χ‖²`, so `∑ a, (blochVec χ a)² = (sq2 χ)²`. -/
lemma blochVec_norm_sq (χ : Spinor) :
    ∑ a : Fin 3, (blochVec χ a) ^ 2 = (sq2 χ) ^ 2 := by
  rw [Fin.sum_univ_three, blochVec_zero, blochVec_one, blochVec_two, sq2_eq_re_im]
  ring

lemma blochVec_smul (c : ℂ) (χ : Spinor) (a : Fin 3) :
    blochVec (c • χ) a = ‖c‖ ^ 2 * blochVec χ a := by
  fin_cases a
  · simp only [Fin.zero_eta, blochVec_zero, Pi.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, complex_norm_sq_eq]
    ring
  · simp only [Fin.mk_one, blochVec_one, Pi.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, complex_norm_sq_eq]
    ring
  · simp only [Fin.reduceFinMk, blochVec_two, Pi.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, complex_norm_sq_eq]
    ring

lemma sq2_real_sub (r' r : ℝ) (u' u : Spinor) :
    sq2 ((r' : ℂ) • u' - (r : ℂ) • u) =
      r' ^ 2 * sq2 u' + r ^ 2 * sq2 u - 2 * r' * r * (ip u u').re := by
  simp only [sq2_eq_re_im, ip, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply,
    Pi.star_apply, RCLike.star_def, smul_eq_mul, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

lemma sq2_sub_eq (u' u : Spinor) :
    sq2 (u' - u) = sq2 u' + sq2 u - 2 * (ip u u').re := by
  simpa using sq2_real_sub 1 1 u' u

/-- Modulation identity for spinors normalized on the support of the scalar weights. -/
lemma sq2_real_sub_of_unit {r' r : ℝ} {u' u : Spinor}
    (hu' : r' ≠ 0 → sq2 u' = 1) (hu : r ≠ 0 → sq2 u = 1) :
    sq2 ((r' : ℂ) • u' - (r : ℂ) • u) = (r' - r) ^ 2 + r' * r * sq2 (u' - u) := by
  rw [sq2_real_sub]
  by_cases hr' : r' = 0
  · subst hr'
    by_cases hr : r = 0
    · subst hr; ring
    · rw [hu hr]; ring
  · by_cases hr : r = 0
    · subst hr; rw [hu' hr']; ring
    · rw [sq2_sub_eq, hu' hr', hu hr]; ring

/-! ## Section 2: The spectral projector `(1 + n · σ) / 2` and rank-one spin projections -/

/-- Linear combination `n · σ = ∑ a, n_a σ_a` of the Pauli matrices. -/
def pauliVec (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ a : Fin 3, (n a : ℂ) • sigma a

/-- The spectral projector `(1 + n · σ) / 2` on `ℂ²` for `n ∈ ℝ³`. -/
def blochProj (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliVec n)

lemma pauliVec_conjTranspose (n : Fin 3 → ℝ) : (pauliVec n)ᴴ = pauliVec n := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliVec, sigma, Fin.sum_univ_three, Complex.conj_ofReal]

lemma pauliVec_sq (n : Fin 3 → ℝ) :
    pauliVec n * pauliVec n =
      ((∑ a : Fin 3, n a ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;>
      simp [pauliVec, sigma, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
        -Complex.ofReal_pow] <;>
      ring)

lemma pauliVec_anticomm (n : Fin 3 → ℝ) (a : Fin 3) :
    pauliVec n * sigma a + sigma a * pauliVec n =
      (2 * (n a : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  fin_cases a <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;>
        (simp [pauliVec, sigma, Fin.sum_univ_three]; try ring)))

lemma blochProj_conjTranspose (n : Fin 3 → ℝ) : (blochProj n)ᴴ = blochProj n := by
  simp [blochProj, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, pauliVec_conjTranspose]

lemma blochProj_isHermitian (n : Fin 3 → ℝ) : (blochProj n).IsHermitian :=
  blochProj_conjTranspose n

lemma blochProj_trace (n : Fin 3 → ℝ) : (blochProj n).trace = 1 := by
  simp [blochProj, pauliVec, sigma, Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_three]
  ring

lemma blochProj_mul_self {n : Fin 3 → ℝ} (hn : ∑ a : Fin 3, n a ^ 2 = 1) :
    blochProj n * blochProj n = blochProj n := by
  unfold blochProj
  have hsq : pauliVec n * pauliVec n = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [pauliVec_sq, hn, Complex.ofReal_one, one_smul]
  have hexp : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliVec n) *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliVec n) =
      (2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliVec n) := by
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hsq]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [smul_mul_smul_comm, hexp, smul_smul]
  congr 1
  norm_num

lemma blochProj_isProj {n : Fin 3 → ℝ} (hn : ∑ a : Fin 3, n a ^ 2 = 1) :
    IsProj (blochProj n) :=
  ⟨blochProj_conjTranspose n, blochProj_mul_self hn⟩

lemma blochProj_posSemidef {n : Fin 3 → ℝ} (hn : ∑ a : Fin 3, n a ^ 2 = 1) :
    (blochProj n).PosSemidef := by
  have h : blochProj n = (blochProj n)ᴴ * blochProj n := by
    rw [blochProj_conjTranspose, blochProj_mul_self hn]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Decomposition of `|χ⟩⟨χ|` into the identity and Pauli matrices. -/
lemma rankOneProj_eq_half_sq2_add_pauliVec (χ : Spinor) :
    rankOneProj χ =
      (1 / 2 : ℂ) • ((sq2 χ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliVec (blochVec χ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;>
      simp [rankOneProj, pauliVec, sigma, sq2_eq_re_im, blochVec_zero, blochVec_one, blochVec_two,
        Fin.sum_univ_three, -Complex.ofReal_pow] <;>
      ring)

/-- For any normalized spinor `χ`, `|χ⟩⟨χ| = (1 + blochVec χ · σ) / 2`. -/
lemma rankOneProj_eq_blochProj {χ : Spinor} (hχ : sq2 χ = 1) :
    rankOneProj χ = blochProj (blochVec χ) := by
  rw [rankOneProj_eq_half_sq2_add_pauliVec, hχ, Complex.ofReal_one, one_smul, blochProj]

lemma rankOneProj_mulVec (χ v : Spinor) :
    rankOneProj χ *ᵥ v = (ip χ v) • χ := by
  funext i
  simp only [rankOneProj, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
    ip, Pi.star_apply, RCLike.star_def, Pi.smul_apply, smul_eq_mul]
  ring

/-- Sandwich identity `P(n) σ_a P(n) = n_a P(n)` for a unit vector `n ∈ ℝ³`. -/
lemma blochProj_sigma_blochProj {n : Fin 3 → ℝ} (hn : ∑ a : Fin 3, n a ^ 2 = 1) (a : Fin 3) :
    blochProj n * sigma a * blochProj n = (n a : ℂ) • blochProj n := by
  have hsq : pauliVec n * pauliVec n = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [pauliVec_sq, hn, Complex.ofReal_one, one_smul]
  have hanti : sigma a * pauliVec n =
      (2 * (n a : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - pauliVec n * sigma a :=
    eq_sub_of_add_eq' (pauliVec_anticomm n a)
  have hcore : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliVec n) * sigma a *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliVec n) =
      (2 * (n a : ℂ)) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliVec n) := by
    calc ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliVec n) * sigma a *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliVec n)
        = ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliVec n) *
            (sigma a + sigma a * pauliVec n) := by
          rw [Matrix.mul_assoc, mul_add, mul_one]
      _ = ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliVec n) *
            ((2 * (n a : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
              ((1 : Matrix (Fin 2) (Fin 2) ℂ) - pauliVec n) * sigma a) := by
          congr 1
          rw [hanti, sub_mul, one_mul]
          abel
      _ = (2 * (n a : ℂ)) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliVec n) +
            (((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliVec n) *
              ((1 : Matrix (Fin 2) (Fin 2) ℂ) - pauliVec n)) * sigma a := by
          rw [mul_add, Matrix.mul_smul, mul_one, Matrix.mul_assoc]
      _ = (2 * (n a : ℂ)) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliVec n) := by
          have hzero : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliVec n) *
              ((1 : Matrix (Fin 2) (Fin 2) ℂ) - pauliVec n) = 0 := by
            rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hsq]
            abel
          rw [hzero, zero_mul, add_zero]
  calc blochProj n * sigma a * blochProj n
      = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) •
          (((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliVec n) * sigma a *
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliVec n)) := by
        unfold blochProj
        rw [smul_mul_assoc, smul_mul_assoc, Matrix.mul_smul, smul_smul]
    _ = ((n a : ℂ) * (1 / 2 : ℂ)) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliVec n) := by
        rw [hcore, smul_smul]
        congr 1
        ring
    _ = (n a : ℂ) • blochProj n := by
        unfold blochProj
        rw [smul_smul]

private lemma star_mulVec_eq (M : Matrix (Fin 2) (Fin 2) ℂ) (u v : Spinor) :
    star (M *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (Mᴴ *ᵥ v) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

/-- Squared norm of the projected spinor `P(n) v` for a unit direction `n ∈ ℝ³`. -/
lemma sq2_blochProj_mulVec {n : Fin 3 → ℝ} (hn : ∑ a : Fin 3, n a ^ 2 = 1) (v : Spinor) :
    sq2 (blochProj n *ᵥ v) = (sq2 v + ∑ a : Fin 3, n a * blochVec v a) / 2 := by
  have hip := congrArg Complex.re (ip_self_eq_sq2 (blochProj n *ᵥ v))
  simp only [Complex.ofReal_re] at hip
  rw [← hip]
  unfold ip
  rw [star_mulVec_eq, Matrix.mulVec_mulVec, blochProj_conjTranspose, blochProj_mul_self hn]
  unfold blochProj pauliVec
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec,
    dotProduct_smul, dotProduct_add, dotProduct_sum, smul_eq_mul]
  have hv : (star v ⬝ᵥ v).re = sq2 v := by
    have h := congrArg Complex.re (ip_self_eq_sq2 v)
    simpa [ip] using h
  have hsum : (∑ a : Fin 3, (n a : ℂ) * (star v ⬝ᵥ sigma a *ᵥ v)).re =
      ∑ a : Fin 3, n a * blochVec v a := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [blochVec, sigma_eq_pauli]
  have hhalf : ((1 / 2 : ℂ) * (star v ⬝ᵥ v + ∑ a : Fin 3, (n a : ℂ) * (star v ⬝ᵥ sigma a *ᵥ v))).re =
      (1 / 2 : ℝ) * ((star v ⬝ᵥ v).re + (∑ a : Fin 3, (n a : ℂ) * (star v ⬝ᵥ sigma a *ᵥ v)).re) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
  rw [hhalf, hv, hsum]
  ring

/-- For unit `χ₀` and unit `n`, `‖P(n) χ₀‖² = 1 - |n - blochVec χ₀|² / 4`. -/
lemma sq2_blochProj_mulVec_unit {n : Fin 3 → ℝ} {χ₀ : Spinor}
    (hn : ∑ a : Fin 3, n a ^ 2 = 1) (hχ₀ : sq2 χ₀ = 1) :
    sq2 (blochProj n *ᵥ χ₀) =
      1 - (1 / 4 : ℝ) * ∑ a : Fin 3, (n a - blochVec χ₀ a) ^ 2 := by
  have hb : ∑ a : Fin 3, (blochVec χ₀ a) ^ 2 = 1 := by
    rw [blochVec_norm_sq, hχ₀, one_pow]
  have hdot : ∑ a : Fin 3, (n a - blochVec χ₀ a) ^ 2 =
      2 - 2 * ∑ a : Fin 3, n a * blochVec χ₀ a := by
    calc ∑ a : Fin 3, (n a - blochVec χ₀ a) ^ 2
        = ∑ a : Fin 3, (n a ^ 2 + (blochVec χ₀ a) ^ 2 - 2 * (n a * blochVec χ₀ a)) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = 2 - 2 * ∑ a : Fin 3, n a * blochVec χ₀ a := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hn, hb]
          ring
  rw [sq2_blochProj_mulVec hn χ₀, hχ₀, hdot]
  ring

/-- Bloch vector of the unnormalized projected spinor `P(n) v`. -/
lemma blochVec_blochProj_mulVec {n : Fin 3 → ℝ} (hn : ∑ a : Fin 3, n a ^ 2 = 1)
    (v : Spinor) (a : Fin 3) :
    blochVec (blochProj n *ᵥ v) a = sq2 (blochProj n *ᵥ v) * n a := by
  have h1 : blochVec (blochProj n *ᵥ v) a =
      (star v ⬝ᵥ ((blochProj n * sigma a * blochProj n) *ᵥ v)).re := by
    unfold blochVec
    rw [← sigma_eq_pauli, star_mulVec_eq, blochProj_conjTranspose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have h2 : (star v ⬝ᵥ blochProj n *ᵥ v).re = sq2 (blochProj n *ᵥ v) := by
    have hip := congrArg Complex.re (ip_self_eq_sq2 (blochProj n *ᵥ v))
    simp only [Complex.ofReal_re] at hip
    rw [← hip]
    unfold ip
    rw [star_mulVec_eq, Matrix.mulVec_mulVec, blochProj_conjTranspose, blochProj_mul_self hn]
  rw [h1, blochProj_sigma_blochProj hn a, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h2, mul_comm]

/-- Exact difference identity `‖P(n) v - P(n') v‖² = (1 / 4) |n - n'|² ‖v‖²`. -/
lemma sq2_blochProj_sub_mulVec (n n' : Fin 3 → ℝ) (v : Spinor) :
    sq2 (blochProj n *ᵥ v - blochProj n' *ᵥ v) =
      (1 / 4 : ℝ) * (∑ a : Fin 3, (n a - n' a) ^ 2) * sq2 v := by
  have hsub : blochProj n - blochProj n' = (1 / 2 : ℂ) • pauliVec (fun a => n a - n' a) := by
    ext i j
    simp only [blochProj, pauliVec, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, Complex.ofReal_sub, Fin.sum_univ_three]
    ring
  have hip := congrArg Complex.re (ip_self_eq_sq2 (blochProj n *ᵥ v - blochProj n' *ᵥ v))
  simp only [Complex.ofReal_re] at hip
  rw [← hip, ← Matrix.sub_mulVec, hsub]
  unfold ip
  rw [star_mulVec_eq, Matrix.mulVec_mulVec, Matrix.conjTranspose_smul,
    pauliVec_conjTranspose, smul_mul_smul_comm, pauliVec_sq]
  have hv : (star v ⬝ᵥ v).re = sq2 v := by
    have h := congrArg Complex.re (ip_self_eq_sq2 v)
    simpa [ip] using h
  have hstar : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  rw [hstar, smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    show (1 / 2 : ℂ) * (1 / 2 : ℂ) * ((∑ a : Fin 3, (n a - n' a) ^ 2 : ℝ) : ℂ) =
      (((1 / 4 : ℝ) * ∑ a : Fin 3, (n a - n' a) ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hv]

/-- Every unit vector `n ∈ ℝ³` is the Bloch vector of some normalized complex 2-spinor. -/
theorem exists_unit_spinor_blochVec {n : Fin 3 → ℝ} (hn : ∑ a : Fin 3, n a ^ 2 = 1) :
    ∃ χ : Spinor, sq2 χ = 1 ∧ blochVec χ = n := by
  by_cases h2 : 0 ≤ n 2
  · let e₀ : Spinor := ![1, 0]
    let w : Spinor := blochProj n *ᵥ e₀
    have he₀ : sq2 e₀ = 1 := by simp [e₀, sq2, Fin.sum_univ_two]
    have hb₀ : blochVec e₀ = ![0, 0, 1] := by
      funext a
      fin_cases a <;> simp [e₀, blochVec_zero, blochVec_one, blochVec_two]
    have hw_sq : sq2 w = (1 + n 2) / 2 := by
      rw [sq2_blochProj_mulVec hn e₀, he₀, hb₀, Fin.sum_univ_three]
      simp
    have hw_pos : 0 < sq2 w := by linarith
    let r : ℝ := (Real.sqrt (sq2 w))⁻¹
    refine ⟨(r : ℂ) • w, ?_, ?_⟩
    · rw [sq2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      dsimp only [r]
      rw [inv_pow, Real.sq_sqrt hw_pos.le, inv_mul_cancel₀ hw_pos.ne']
    · funext a
      rw [blochVec_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      dsimp only [r]
      rw [inv_pow, Real.sq_sqrt hw_pos.le, blochVec_blochProj_mulVec hn e₀ a,
        inv_mul_cancel_left₀ hw_pos.ne']
  · push Not at h2
    let e₁ : Spinor := ![0, 1]
    let w : Spinor := blochProj n *ᵥ e₁
    have he₁ : sq2 e₁ = 1 := by simp [e₁, sq2, Fin.sum_univ_two]
    have hb₁ : blochVec e₁ = ![0, 0, -1] := by
      funext a
      fin_cases a <;> simp [e₁, blochVec_zero, blochVec_one, blochVec_two]
    have hw_sq : sq2 w = (1 - n 2) / 2 := by
      rw [sq2_blochProj_mulVec hn e₁, he₁, hb₁, Fin.sum_univ_three]
      simp
      ring
    have hw_pos : 0 < sq2 w := by linarith
    let r : ℝ := (Real.sqrt (sq2 w))⁻¹
    refine ⟨(r : ℂ) • w, ?_, ?_⟩
    · rw [sq2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      dsimp only [r]
      rw [inv_pow, Real.sq_sqrt hw_pos.le, inv_mul_cancel₀ hw_pos.ne']
    · funext a
      rw [blochVec_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      dsimp only [r]
      rw [inv_pow, Real.sq_sqrt hw_pos.le, blochVec_blochProj_mulVec hn e₁ a,
        inv_mul_cancel_left₀ hw_pos.ne']

/-- Two normalized spinors with the same Bloch vector differ by a unit complex phase. -/
theorem eq_phase_of_blochVec_eq {χ ξ : Spinor}
    (hχ : sq2 χ = 1) (hξ : sq2 ξ = 1) (hb : blochVec χ = blochVec ξ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ χ = c • ξ := by
  have hproj : rankOneProj χ = rankOneProj ξ := by
    rw [rankOneProj_eq_blochProj hχ, rankOneProj_eq_blochProj hξ, hb]
  have hself : rankOneProj χ *ᵥ χ = χ := by
    rw [rankOneProj_mulVec, (sq2_eq_one_iff_ip χ).mp hχ, one_smul]
  have hrel : χ = (ip ξ χ) • ξ := by
    calc χ = rankOneProj χ *ᵥ χ := hself.symm
      _ = rankOneProj ξ *ᵥ χ := by rw [hproj]
      _ = (ip ξ χ) • ξ := rankOneProj_mulVec ξ χ
  have hnorm_sq : ‖ip ξ χ‖ ^ 2 = 1 := by
    have h1 := congrArg sq2 hrel
    rw [hχ, sq2_smul, hξ, mul_one] at h1
    exact h1.symm
  have hnorm : ‖ip ξ χ‖ = 1 := by
    nlinarith [norm_nonneg (ip ξ χ)]
  exact ⟨ip ξ χ, hnorm, hrel⟩

/-! ## Section 3: Normalization and the local spectral-projector spinor lift -/

/-- Normalization `w / ‖w‖` of a 2-spinor. -/
def normSpinor (w : Spinor) : Spinor :=
  (((Real.sqrt (sq2 w))⁻¹ : ℝ) : ℂ) • w

/-- Spectral-projector spinor lift: apply `(1 + n · σ) / 2` to a base spinor `χ₀` and normalize. -/
def projLift (χ₀ : Spinor) (n : Fin 3 → ℝ) : Spinor :=
  normSpinor (blochProj n *ᵥ χ₀)

lemma normSpinor_sq2 {w : Spinor} (hw : 0 < sq2 w) : sq2 (normSpinor w) = 1 := by
  unfold normSpinor
  rw [sq2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt hw.le, inv_mul_cancel₀ hw.ne']

lemma normSpinor_eq_self {w : Spinor} (hw : sq2 w = 1) : normSpinor w = w := by
  unfold normSpinor
  rw [hw, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul]

/-- Sharp difference bound for normalized spinors in `ℂ²`:
`‖u / ‖u‖ - v / ‖v‖‖² ≤ ‖u - v‖² / (‖u‖ ‖v‖)`. -/
lemma sq2_normSpinor_sub_le {u v : Spinor} (hu : 0 < sq2 u) (hv : 0 < sq2 v) :
    sq2 (normSpinor u - normSpinor v) ≤
      sq2 (u - v) / (Real.sqrt (sq2 u) * Real.sqrt (sq2 v)) := by
  let A := Real.sqrt (sq2 u)
  let B := Real.sqrt (sq2 v)
  have hA : 0 < A := Real.sqrt_pos.mpr hu
  have hB : 0 < B := Real.sqrt_pos.mpr hv
  have hAB : 0 < A * B := mul_pos hA hB
  have hA2 : A ^ 2 = sq2 u := Real.sq_sqrt hu.le
  have hB2 : B ^ 2 = sq2 v := Real.sq_sqrt hv.le
  have hexp : sq2 (normSpinor u - normSpinor v) =
      2 - 2 * A⁻¹ * B⁻¹ * (ip v u).re := by
    unfold normSpinor
    rw [sq2_real_sub]
    have h1 : (A⁻¹) ^ 2 * sq2 u = 1 := by
      rw [inv_pow, ← hA2, inv_mul_cancel₀ (pow_ne_zero 2 hA.ne')]
    have h2 : (B⁻¹) ^ 2 * sq2 v = 1 := by
      rw [inv_pow, ← hB2, inv_mul_cancel₀ (pow_ne_zero 2 hB.ne')]
    change (A⁻¹) ^ 2 * sq2 u + (B⁻¹) ^ 2 * sq2 v - 2 * A⁻¹ * B⁻¹ * (ip v u).re = _
    linarith
  have hip : 2 * (ip v u).re = A ^ 2 + B ^ 2 - sq2 (u - v) := by
    have h := sq2_sub_eq u v
    linarith
  rw [le_div_iff₀ hAB]
  have hprod : sq2 (normSpinor u - normSpinor v) * (A * B) =
      sq2 (u - v) - (A - B) ^ 2 := by
    rw [hexp]
    have hcancel : 2 * A⁻¹ * B⁻¹ * (ip v u).re * (A * B) = 2 * (ip v u).re := by
      calc 2 * A⁻¹ * B⁻¹ * (ip v u).re * (A * B)
          = 2 * (ip v u).re * (A⁻¹ * A) * (B⁻¹ * B) := by ring
        _ = 2 * (ip v u).re := by
          rw [inv_mul_cancel₀ hA.ne', inv_mul_cancel₀ hB.ne', mul_one, mul_one]
    calc (2 - 2 * A⁻¹ * B⁻¹ * (ip v u).re) * (A * B)
        = 2 * (A * B) - 2 * A⁻¹ * B⁻¹ * (ip v u).re * (A * B) := by ring
      _ = 2 * (A * B) - 2 * (ip v u).re := by rw [hcancel]
      _ = sq2 (u - v) - (A - B) ^ 2 := by rw [hip]; ring
  nlinarith [sq_nonneg (A - B)]

lemma sq2_blochProj_ge_three_fourths {χ₀ : Spinor} {n : Fin 3 → ℝ}
    (hχ₀ : sq2 χ₀ = 1) (hn : ∑ a : Fin 3, n a ^ 2 = 1)
    (hd : ∑ a : Fin 3, (n a - blochVec χ₀ a) ^ 2 ≤ 1) :
    (3 / 4 : ℝ) ≤ sq2 (blochProj n *ᵥ χ₀) := by
  rw [sq2_blochProj_mulVec_unit hn hχ₀]
  linarith

lemma projLift_sq2 {χ₀ : Spinor} {n : Fin 3 → ℝ}
    (hχ₀ : sq2 χ₀ = 1) (hn : ∑ a : Fin 3, n a ^ 2 = 1)
    (hd : ∑ a : Fin 3, (n a - blochVec χ₀ a) ^ 2 ≤ 1) :
    sq2 (projLift χ₀ n) = 1 := by
  have hge := sq2_blochProj_ge_three_fourths hχ₀ hn hd
  exact normSpinor_sq2 (by linarith)

lemma projLift_blochVec {χ₀ : Spinor} {n : Fin 3 → ℝ}
    (hχ₀ : sq2 χ₀ = 1) (hn : ∑ a : Fin 3, n a ^ 2 = 1)
    (hd : ∑ a : Fin 3, (n a - blochVec χ₀ a) ^ 2 ≤ 1) :
    blochVec (projLift χ₀ n) = n := by
  have hge := sq2_blochProj_ge_three_fourths hχ₀ hn hd
  have hpos : 0 < sq2 (blochProj n *ᵥ χ₀) := by linarith
  funext a
  unfold projLift normSpinor
  rw [blochVec_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt hpos.le, blochVec_blochProj_mulVec hn χ₀ a,
    inv_mul_cancel_left₀ hpos.ne']

lemma projLift_nvec {χ₀ : Spinor} {n : Fin 3 → ℝ}
    (hχ₀ : sq2 χ₀ = 1) (hn : ∑ a : Fin 3, n a ^ 2 = 1)
    (hd : ∑ a : Fin 3, (n a - blochVec χ₀ a) ^ 2 ≤ 1) :
    nvec (projLift χ₀ n) = n := by
  rw [← blochVec_eq_nvec]
  exact projLift_blochVec hχ₀ hn hd

lemma projLift_rankOneProj {χ₀ : Spinor} {n : Fin 3 → ℝ}
    (hχ₀ : sq2 χ₀ = 1) (hn : ∑ a : Fin 3, n a ^ 2 = 1)
    (hd : ∑ a : Fin 3, (n a - blochVec χ₀ a) ^ 2 ≤ 1) :
    rankOneProj (projLift χ₀ n) = blochProj n := by
  rw [rankOneProj_eq_blochProj (projLift_sq2 hχ₀ hn hd), projLift_blochVec hχ₀ hn hd]

lemma projLift_base {χ₀ : Spinor} (hχ₀ : sq2 χ₀ = 1) :
    projLift χ₀ (blochVec χ₀) = χ₀ := by
  unfold projLift
  rw [← rankOneProj_eq_blochProj hχ₀, rankOneProj_mulVec,
    (sq2_eq_one_iff_ip χ₀).mp hχ₀, one_smul, normSpinor_eq_self hχ₀]

/-- Sharp Lipschitz bound for the spectral-projector spinor lift on the ball `|n - n₀| ≤ 1`:
`‖projLift χ₀ n - projLift χ₀ n'‖² ≤ (1 / 3) |n - n'|²`. -/
theorem projLift_sq2_sub_le {χ₀ : Spinor} {n n' : Fin 3 → ℝ}
    (hχ₀ : sq2 χ₀ = 1)
    (hn : ∑ a : Fin 3, n a ^ 2 = 1) (hn' : ∑ a : Fin 3, n' a ^ 2 = 1)
    (hd : ∑ a : Fin 3, (n a - blochVec χ₀ a) ^ 2 ≤ 1)
    (hd' : ∑ a : Fin 3, (n' a - blochVec χ₀ a) ^ 2 ≤ 1) :
    sq2 (projLift χ₀ n - projLift χ₀ n') ≤
      (1 / 3 : ℝ) * ∑ a : Fin 3, (n a - n' a) ^ 2 := by
  let u := blochProj n *ᵥ χ₀
  let v := blochProj n' *ᵥ χ₀
  have hu : (3 / 4 : ℝ) ≤ sq2 u := sq2_blochProj_ge_three_fourths hχ₀ hn hd
  have hv : (3 / 4 : ℝ) ≤ sq2 v := sq2_blochProj_ge_three_fourths hχ₀ hn' hd'
  have hu0 : 0 < sq2 u := by linarith
  have hv0 : 0 < sq2 v := by linarith
  have hnorm := sq2_normSpinor_sub_le hu0 hv0
  have hprod_ge : (3 / 4 : ℝ) ≤ Real.sqrt (sq2 u) * Real.sqrt (sq2 v) := by
    have hnn : 0 ≤ Real.sqrt (sq2 u) * Real.sqrt (sq2 v) := by positivity
    have hsq : (Real.sqrt (sq2 u) * Real.sqrt (sq2 v)) ^ 2 = sq2 u * sq2 v := by
      rw [mul_pow, Real.sq_sqrt hu0.le, Real.sq_sqrt hv0.le]
    nlinarith
  have huv_nn : 0 ≤ sq2 (u - v) := by unfold sq2; positivity
  have hstep : sq2 (u - v) / (Real.sqrt (sq2 u) * Real.sqrt (sq2 v)) ≤
      sq2 (u - v) / (3 / 4 : ℝ) :=
    div_le_div_of_nonneg_left huv_nn (by norm_num) hprod_ge
  have hdiff : sq2 (u - v) = (1 / 4 : ℝ) * ∑ a : Fin 3, (n a - n' a) ^ 2 := by
    dsimp only [u, v]
    rw [sq2_blochProj_sub_mulVec, hχ₀, mul_one]
  calc sq2 (projLift χ₀ n - projLift χ₀ n')
      ≤ sq2 (u - v) / (Real.sqrt (sq2 u) * Real.sqrt (sq2 v)) := hnorm
    _ ≤ sq2 (u - v) / (3 / 4 : ℝ) := hstep
    _ = (1 / 3 : ℝ) * ∑ a : Fin 3, (n a - n' a) ^ 2 := by rw [hdiff]; ring

/-- Local spinor lift on a finite patch where the unit vectors `n(x) ∈ ℝ³` vary by at most `1`:
choosing a base point `x₀ ∈ S`, taking a unit spinor `χ₀` with `blochVec χ₀ = n x₀`, and applying
`projLift χ₀ (n x) = normSpinor (((1 + n(x) · σ) / 2) *ᵥ χ₀)` yields normalized 2-spinors with
the prescribed Bloch vectors and differences bounded by `(1 / √3) |n(x) - n(y)| ≤ |n(x) - n(y)|`. -/
theorem local_spinor_lift {α : Type*} (S : Finset α) (n : α → Fin 3 → ℝ)
    (hn : ∀ x ∈ S, ∑ a : Fin 3, (n x a) ^ 2 = 1)
    (hvar : ∀ x ∈ S, ∀ y ∈ S, ∑ a : Fin 3, (n x a - n y a) ^ 2 ≤ 1) :
    ∃ χ : α → Spinor,
      (∀ x ∈ S, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) ∧
      (∀ x ∈ S, blochVec (χ x) = n x) ∧
      (∀ x ∈ S, nvec (χ x) = n x) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ∑ i : Fin 2, ‖χ x i - χ y i‖ ^ 2 ≤
          (1 / 3 : ℝ) * ∑ a : Fin 3, (n x a - n y a) ^ 2) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        Real.sqrt (∑ i : Fin 2, ‖χ x i - χ y i‖ ^ 2) ≤
          Real.sqrt (∑ a : Fin 3, (n x a - n y a) ^ 2)) := by
  by_cases hS : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hS
    obtain ⟨χ₀, hχ₀_unit, hχ₀_bloch⟩ := exists_unit_spinor_blochVec (hn x₀ hx₀)
    refine ⟨fun x => projLift χ₀ (n x), ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hd : ∑ a : Fin 3, (n x a - blochVec χ₀ a) ^ 2 ≤ 1 := by
        rw [hχ₀_bloch]; exact hvar x hx x₀ hx₀
      exact projLift_sq2 hχ₀_unit (hn x hx) hd
    · intro x hx
      have hd : ∑ a : Fin 3, (n x a - blochVec χ₀ a) ^ 2 ≤ 1 := by
        rw [hχ₀_bloch]; exact hvar x hx x₀ hx₀
      exact projLift_blochVec hχ₀_unit (hn x hx) hd
    · intro x hx
      have hd : ∑ a : Fin 3, (n x a - blochVec χ₀ a) ^ 2 ≤ 1 := by
        rw [hχ₀_bloch]; exact hvar x hx x₀ hx₀
      exact projLift_nvec hχ₀_unit (hn x hx) hd
    · intro x hx y hy
      have hdx : ∑ a : Fin 3, (n x a - blochVec χ₀ a) ^ 2 ≤ 1 := by
        rw [hχ₀_bloch]; exact hvar x hx x₀ hx₀
      have hdy : ∑ a : Fin 3, (n y a - blochVec χ₀ a) ^ 2 ≤ 1 := by
        rw [hχ₀_bloch]; exact hvar y hy x₀ hx₀
      exact projLift_sq2_sub_le hχ₀_unit (hn x hx) (hn y hy) hdx hdy
    · intro x hx y hy
      have hdx : ∑ a : Fin 3, (n x a - blochVec χ₀ a) ^ 2 ≤ 1 := by
        rw [hχ₀_bloch]; exact hvar x hx x₀ hx₀
      have hdy : ∑ a : Fin 3, (n y a - blochVec χ₀ a) ^ 2 ≤ 1 := by
        rw [hχ₀_bloch]; exact hvar y hy x₀ hx₀
      have hsq := projLift_sq2_sub_le hχ₀_unit (hn x hx) (hn y hy) hdx hdy
      have hnn : 0 ≤ ∑ a : Fin 3, (n x a - n y a) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact Real.sqrt_le_sqrt (hsq.trans (by linarith))
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    exact ⟨fun _ => ![1, 0], by simp, by simp, by simp, by simp, by simp⟩

/-- Phase-factor form of the local spinor lift: given any normalized spinors `ξ(x)` on `S` with
Bloch vectors `n(x)` varying by at most `1`, there exist unit complex phases `c(x)` (`‖c(x)‖ = 1`)
such that both `c(x) • ξ(x)` and its complex conjugate `conj (c(x)) • star (ξ(x))` satisfy the
`(1 / 3) |n(x) - n(y)|²` difference bound. -/
theorem local_spinor_lift_phase {α : Type*} (S : Finset α)
    (n : α → Fin 3 → ℝ) (ξ : α → Spinor)
    (hξ : ∀ x ∈ S, ∑ i : Fin 2, ‖ξ x i‖ ^ 2 = 1)
    (hdir : ∀ x ∈ S, blochVec (ξ x) = n x)
    (hvar : ∀ x ∈ S, ∀ y ∈ S, ∑ a : Fin 3, (n x a - n y a) ^ 2 ≤ 1) :
    ∃ c : α → ℂ,
      (∀ x ∈ S, ‖c x‖ = 1) ∧
      (∀ x ∈ S, ∑ i : Fin 2, ‖(c x • ξ x) i‖ ^ 2 = 1) ∧
      (∀ x ∈ S, blochVec (c x • ξ x) = n x) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ∑ i : Fin 2, ‖(c x • ξ x) i - (c y • ξ y) i‖ ^ 2 ≤
          (1 / 3 : ℝ) * ∑ a : Fin 3, (n x a - n y a) ^ 2) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ∑ i : Fin 2, ‖(conj (c x) • star (ξ x)) i - (conj (c y) • star (ξ y)) i‖ ^ 2 ≤
          (1 / 3 : ℝ) * ∑ a : Fin 3, (n x a - n y a) ^ 2) := by
  classical
  have hn : ∀ x ∈ S, ∑ a : Fin 3, (n x a) ^ 2 = 1 := by
    intro x hx
    rw [← hdir x hx, blochVec_norm_sq, show sq2 (ξ x) = 1 from hξ x hx, one_pow]
  obtain ⟨χ, hχ_unit, hχ_bloch, _, hχ_diff, _⟩ := local_spinor_lift S n hn hvar
  have hphase : ∀ x : α, ∃ z : ℂ, x ∈ S → ‖z‖ = 1 ∧ χ x = z • ξ x := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨z, hz1, hzeq⟩ := eq_phase_of_blochVec_eq (hχ_unit x hx) (hξ x hx)
        ((hχ_bloch x hx).trans (hdir x hx).symm)
      exact ⟨z, fun _ => ⟨hz1, hzeq⟩⟩
    · exact ⟨1, fun h => (hx h).elim⟩
  choose c hc using hphase
  refine ⟨c, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; exact (hc x hx).1
  · intro x hx; rw [← (hc x hx).2]; exact hχ_unit x hx
  · intro x hx; rw [← (hc x hx).2]; exact hχ_bloch x hx
  · intro x hx y hy
    rw [← (hc x hx).2, ← (hc y hy).2]
    exact hχ_diff x hx y hy
  · intro x hx y hy
    have hst : ∀ z : α, conj (c z) • star (ξ z) = star (c z • ξ z) := by
      intro z; funext i; simp [Pi.smul_apply, Pi.star_apply]
    rw [hst x, hst y]
    change sq2 (star (c x • ξ x) - star (c y • ξ y)) ≤ _
    rw [sq2_star_sub, ← (hc x hx).2, ← (hc y hy).2]
    exact hχ_diff x hx y hy

/-! ## Section 4: Real projection kernels, the sea quadratic-form identity, and patched modulation -/

/-- A real orthogonal projection kernel on a finite set of sites `V`: symmetric and idempotent. -/
def IsRealProjKernel {V : Type*} [Fintype V] (G : Matrix V V ℝ) : Prop :=
  G.transpose = G ∧ G * G = G

namespace IsRealProjKernel

variable {V : Type*} [Fintype V] {G : Matrix V V ℝ}

lemma symm (hG : IsRealProjKernel G) (x y : V) : G x y = G y x := by
  have h := congrFun (congrFun hG.1 y) x
  simpa [Matrix.transpose_apply] using h

lemma sum_mul (hG : IsRealProjKernel G) (x y : V) :
    ∑ z : V, G x z * G y z = G x y := by
  calc ∑ z : V, G x z * G y z
      = ∑ z : V, G x z * G z y :=
        Finset.sum_congr rfl fun z _ => by rw [hG.symm y z]
    _ = (G * G) x y := rfl
    _ = G x y := by rw [hG.2]

lemma diag_eq_sum_sq (hG : IsRealProjKernel G) (x : V) :
    G x x = ∑ z : V, (G x z) ^ 2 := by
  rw [← hG.sum_mul x x]
  exact Finset.sum_congr rfl fun z _ => (sq (G x z)).symm

lemma diag_nonneg (hG : IsRealProjKernel G) (x : V) : 0 ≤ G x x := by
  rw [hG.diag_eq_sum_sq x]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma one_sub [DecidableEq V] (hG : IsRealProjKernel G) : IsRealProjKernel (1 - G) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_one, hG.1]
  · rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hG.2]
    abel

lemma diag_le_one [DecidableEq V] (hG : IsRealProjKernel G) (x : V) : G x x ≤ 1 := by
  have h := (hG.one_sub).diag_nonneg x
  simp only [Matrix.sub_apply, Matrix.one_apply_eq] at h
  linarith

lemma abs_entry_le_avg (hG : IsRealProjKernel G) (x y : V) :
    |G x y| ≤ (G x x + G y y) / 2 := by
  have hminus : 0 ≤ G x x + G y y - 2 * G x y := by
    have heq : G x x + G y y - 2 * G x y = ∑ z : V, (G x z - G y z) ^ 2 := by
      rw [hG.diag_eq_sum_sq x, hG.diag_eq_sum_sq y, ← hG.sum_mul x y,
        ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [heq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hplus : 0 ≤ G x x + G y y + 2 * G x y := by
    have heq : G x x + G y y + 2 * G x y = ∑ z : V, (G x z + G y z) ^ 2 := by
      rw [hG.diag_eq_sum_sq x, hG.diag_eq_sum_sq y, ← hG.sum_mul x y,
        ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [heq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

lemma entry_le_avg (hG : IsRealProjKernel G) (x y : V) :
    G x y ≤ (G x x + G y y) / 2 :=
  (le_abs_self _).trans (hG.abs_entry_le_avg x y)

end IsRealProjKernel

/-- The Fermi-sea quadratic-form identity for any real projection kernel `G`:
`∑ z, ‖v(y) G(y, z) - v(x) G(x, z)‖² = ‖v(y) - v(x)‖² G(x, y) + ‖v(x)‖² (G(x, x) - G(x, y)) + ‖v(y)‖² (G(y, y) - G(x, y))`. -/
theorem lattice_sea_pair_identity {V : Type*} [Fintype V] {G : Matrix V V ℝ}
    (hG : IsRealProjKernel G) (v : V → Spinor) (x y : V) :
    (∑ z : V, sq2 ((G y z : ℂ) • v y - (G x z : ℂ) • v x)) =
      sq2 (v y - v x) * G x y + sq2 (v x) * (G x x - G x y) +
        sq2 (v y) * (G y y - G x y) := by
  have hexp : ∀ z : V,
      sq2 ((G y z : ℂ) • v y - (G x z : ℂ) • v x) =
        (G y z) ^ 2 * sq2 (v y) + (G x z) ^ 2 * sq2 (v x) -
          (G x z * G y z) * (2 * (ip (v x) (v y)).re) := by
    intro z
    rw [sq2_real_sub]
    ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← hG.diag_eq_sum_sq y, ← hG.diag_eq_sum_sq x, hG.sum_mul x y]
  have hip : 2 * (ip (v x) (v y)).re = sq2 (v y) + sq2 (v x) - sq2 (v y - v x) := by
    linarith [sq2_sub_eq (v y) (v x)]
  rw [hip]
  ring

/-- Constant-density Fermi-sea quadratic-form identity (`g:eq:latticesea`):
when `G(z, z) = ρ` for all `z`,
`∑ z, ‖v(y) G(y, z) - v(x) G(x, z)‖² = ‖v(y) - v(x)‖² G(x, y) + (‖v(x)‖² + ‖v(y)‖²) (ρ - G(x, y))`. -/
theorem lattice_sea_identity {V : Type*} [Fintype V] {G : Matrix V V ℝ} {ρ : ℝ}
    (hG : IsRealProjKernel G) (hdiag : ∀ z : V, G z z = ρ) (v : V → Spinor) (x y : V) :
    (∑ z : V, sq2 ((G y z : ℂ) • v y - (G x z : ℂ) • v x)) =
      sq2 (v y - v x) * G x y + (sq2 (v x) + sq2 (v y)) * (ρ - G x y) := by
  rw [lattice_sea_pair_identity hG v x y, hdiag x, hdiag y]
  ring

/-- Spinor weight `v_k(x) = (ψ(x) θ_k(x)) • χ_k(x)` of patch `k` in the modulated Fermi sea. -/
def seaModVec {V ι : Type*} (ψ : V → ℝ) (θ : ι → V → ℝ) (χ : ι → V → Spinor)
    (k : ι) (x : V) : Spinor :=
  ((ψ x * θ k x : ℝ) : ℂ) • χ k x

lemma sum_sq2_seaModVec {V ι : Type*} (K : Finset ι)
    (ψ : V → ℝ) (θ : ι → V → ℝ) (χ : ι → V → Spinor) (x : V)
    (hθ : ψ x ≠ 0 → ∑ k ∈ K, (θ k x) ^ 2 = 1)
    (hχ : ∀ k ∈ K, ψ x * θ k x ≠ 0 → sq2 (χ k x) = 1) :
    (∑ k ∈ K, sq2 (seaModVec ψ θ χ k x)) = (ψ x) ^ 2 := by
  by_cases hψ : ψ x = 0
  · simp [seaModVec, hψ, sq2]
  · calc (∑ k ∈ K, sq2 (seaModVec ψ θ χ k x))
        = ∑ k ∈ K, (ψ x) ^ 2 * (θ k x) ^ 2 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          unfold seaModVec
          rw [sq2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          by_cases hkt : θ k x = 0
          · simp [hkt]
          · rw [hχ k hk (mul_ne_zero hψ hkt), mul_one, mul_pow]
      _ = (ψ x) ^ 2 * ∑ k ∈ K, (θ k x) ^ 2 := (Finset.mul_sum K _ _).symm
      _ = (ψ x) ^ 2 := by rw [hθ hψ, mul_one]

/-- Exact discrete partition-of-unity identity for `∑_{k ∈ K} ‖v_k(y) - v_k(x)‖²`. -/
theorem sum_sq2_seaModVec_sub_eq {V ι : Type*} (K : Finset ι)
    (ψ : V → ℝ) (θ : ι → V → ℝ) (χ : ι → V → Spinor)
    (hθ : ∀ z : V, ψ z ≠ 0 → ∑ k ∈ K, (θ k z) ^ 2 = 1)
    (hχ : ∀ k ∈ K, ∀ z : V, ψ z * θ k z ≠ 0 → sq2 (χ k z) = 1)
    (x y : V) :
    (∑ k ∈ K, sq2 (seaModVec ψ θ χ k y - seaModVec ψ θ χ k x)) =
      (ψ y - ψ x) ^ 2 +
      ψ x * ψ y * (∑ k ∈ K, (θ k y - θ k x) ^ 2) +
      ψ x * ψ y * (∑ k ∈ K, θ k x * θ k y * sq2 (χ k y - χ k x)) := by
  have hterm : ∀ k ∈ K,
      sq2 (seaModVec ψ θ χ k y - seaModVec ψ θ χ k x) =
        (ψ y * θ k y - ψ x * θ k x) ^ 2 +
          ψ x * ψ y * (θ k x * θ k y * sq2 (χ k y - χ k x)) := by
    intro k hk
    unfold seaModVec
    rw [sq2_real_sub_of_unit (hχ k hk y) (hχ k hk x)]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  suffices hscalar : (∑ k ∈ K, (ψ y * θ k y - ψ x * θ k x) ^ 2) =
      (ψ y - ψ x) ^ 2 + ψ x * ψ y * (∑ k ∈ K, (θ k y - θ k x) ^ 2) by
    rw [hscalar, add_assoc]
  by_cases hy : ψ y = 0
  · by_cases hx : ψ x = 0
    · simp [hy, hx]
    · simp only [hy, zero_mul, mul_zero, zero_sub, neg_sq, add_zero]
      calc (∑ k ∈ K, (ψ x * θ k x) ^ 2)
          = (ψ x) ^ 2 * ∑ k ∈ K, (θ k x) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ = (ψ x) ^ 2 := by rw [hθ x hx, mul_one]
  · by_cases hx : ψ x = 0
    · simp only [hx, zero_mul, sub_zero, add_zero]
      calc (∑ k ∈ K, (ψ y * θ k y) ^ 2)
          = (ψ y) ^ 2 * ∑ k ∈ K, (θ k y) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ = (ψ y) ^ 2 := by rw [hθ y hy, mul_one]
    · have hθy := hθ y hy
      have hθx := hθ x hx
      have hcross : (∑ k ∈ K, (θ k y - θ k x) ^ 2) =
          2 - 2 * ∑ k ∈ K, θ k y * θ k x := by
        calc (∑ k ∈ K, (θ k y - θ k x) ^ 2)
            = ∑ k ∈ K, ((θ k y) ^ 2 + (θ k x) ^ 2 - 2 * (θ k y * θ k x)) :=
              Finset.sum_congr rfl fun k _ => by ring
          _ = 2 - 2 * ∑ k ∈ K, θ k y * θ k x := by
              simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                hθy, hθx]
              ring
      have hexp : (∑ k ∈ K, (ψ y * θ k y - ψ x * θ k x) ^ 2) =
          (ψ y) ^ 2 + (ψ x) ^ 2 - 2 * (ψ y * ψ x) * ∑ k ∈ K, θ k y * θ k x := by
        calc (∑ k ∈ K, (ψ y * θ k y - ψ x * θ k x) ^ 2)
            = ∑ k ∈ K, ((ψ y) ^ 2 * (θ k y) ^ 2 + (ψ x) ^ 2 * (θ k x) ^ 2 -
                2 * (ψ y * ψ x) * (θ k y * θ k x)) :=
              Finset.sum_congr rfl fun k _ => by ring
          _ = (ψ y) ^ 2 + (ψ x) ^ 2 - 2 * (ψ y * ψ x) * ∑ k ∈ K, θ k y * θ k x := by
              simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                hθy, hθx]
              ring
      rw [hexp, hcross]
      ring

/-- Partition-of-unity gradient bound for `∑_{k ∈ K} ‖v_k(y) - v_k(x)‖²` when each patch spinor
`χ_k` satisfies `‖χ_k(w) - χ_k(u)‖² ≤ C_χ |n(w) - n(u)|²` on `{z | ψ z * θ_k z ≠ 0}`. -/
theorem sum_sq2_seaModVec_sub_le {V ι : Type*} (K : Finset ι)
    (ψ : V → ℝ) (θ : ι → V → ℝ) (χ : ι → V → Spinor) (n : V → Fin 3 → ℝ)
    {C_χ : ℝ} (hC : 0 ≤ C_χ)
    (hθ : ∀ z : V, ψ z ≠ 0 → ∑ k ∈ K, (θ k z) ^ 2 = 1)
    (hχ_unit : ∀ k ∈ K, ∀ z : V, ψ z * θ k z ≠ 0 → sq2 (χ k z) = 1)
    (hχ_lip : ∀ k ∈ K, ∀ u w : V, ψ u * θ k u ≠ 0 → ψ w * θ k w ≠ 0 →
      sq2 (χ k w - χ k u) ≤ C_χ * ∑ a : Fin 3, (n w a - n u a) ^ 2)
    (x y : V) :
    (∑ k ∈ K, sq2 (seaModVec ψ θ χ k y - seaModVec ψ θ χ k x)) ≤
      (ψ y - ψ x) ^ 2 +
      (C_χ / 2) * (ψ x ^ 2 + ψ y ^ 2) * (∑ a : Fin 3, (n y a - n x a) ^ 2) +
      (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (∑ k ∈ K, (θ k y - θ k x) ^ 2) := by
  rw [sum_sq2_seaModVec_sub_eq K ψ θ χ hθ hχ_unit x y]
  have hθ_nn : 0 ≤ ∑ k ∈ K, (θ k y - θ k x) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn_nn : 0 ≤ ∑ a : Fin 3, (n y a - n x a) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ψ x * ψ y * (∑ k ∈ K, (θ k y - θ k x) ^ 2) ≤
      (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (∑ k ∈ K, (θ k y - θ k x) ^ 2) := by
    have ham : ψ x * ψ y ≤ (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) := by
      nlinarith [sq_nonneg (ψ x - ψ y)]
    exact mul_le_mul_of_nonneg_right ham hθ_nn
  have hsum_wt : ∀ z : V, (∑ k ∈ K, (ψ z * θ k z) ^ 2) = (ψ z) ^ 2 := by
    intro z
    by_cases hz : ψ z = 0
    · simp [hz]
    · calc (∑ k ∈ K, (ψ z * θ k z) ^ 2)
          = (ψ z) ^ 2 * ∑ k ∈ K, (θ k z) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = (ψ z) ^ 2 := by rw [hθ z hz, mul_one]
  have h2 : ψ x * ψ y * (∑ k ∈ K, θ k x * θ k y * sq2 (χ k y - χ k x)) ≤
      (C_χ / 2) * (ψ x ^ 2 + ψ y ^ 2) * (∑ a : Fin 3, (n y a - n x a) ^ 2) := by
    calc ψ x * ψ y * (∑ k ∈ K, θ k x * θ k y * sq2 (χ k y - χ k x))
        = ∑ k ∈ K, (ψ x * θ k x) * (ψ y * θ k y) * sq2 (χ k y - χ k x) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ k ∈ K, (C_χ / 2) * ((ψ x * θ k x) ^ 2 + (ψ y * θ k y) ^ 2) *
            (∑ a : Fin 3, (n y a - n x a) ^ 2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          by_cases hkx : ψ x * θ k x = 0
          · rw [hkx, zero_mul, zero_mul]
            positivity
          · by_cases hky : ψ y * θ k y = 0
            · rw [hky, mul_zero, zero_mul]
              positivity
            · have ham : (ψ x * θ k x) * (ψ y * θ k y) ≤
                  ((ψ x * θ k x) ^ 2 + (ψ y * θ k y) ^ 2) / 2 := by
                nlinarith [sq_nonneg (ψ x * θ k x - ψ y * θ k y)]
              have hsq_nn : 0 ≤ sq2 (χ k y - χ k x) := by unfold sq2; positivity
              have hlip := hχ_lip k hk x y hkx hky
              calc (ψ x * θ k x) * (ψ y * θ k y) * sq2 (χ k y - χ k x)
                  ≤ (((ψ x * θ k x) ^ 2 + (ψ y * θ k y) ^ 2) / 2) * sq2 (χ k y - χ k x) :=
                    mul_le_mul_of_nonneg_right ham hsq_nn
                _ ≤ (((ψ x * θ k x) ^ 2 + (ψ y * θ k y) ^ 2) / 2) *
                      (C_χ * ∑ a : Fin 3, (n y a - n x a) ^ 2) :=
                    mul_le_mul_of_nonneg_left hlip (by positivity)
                _ = (C_χ / 2) * ((ψ x * θ k x) ^ 2 + (ψ y * θ k y) ^ 2) *
                      (∑ a : Fin 3, (n y a - n x a) ^ 2) := by ring
      _ = (C_χ / 2) * (ψ x ^ 2 + ψ y ^ 2) * (∑ a : Fin 3, (n y a - n x a) ^ 2) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, hsum_wt x, hsum_wt y]
  linarith

/-- Pointwise pair bound combining `(g:eq:latticesea)` and the partition-of-unity spinor-lift
estimate for any constant-diagonal real projection kernel `G`. -/
theorem lattice_sea_modulated_bound {V ι : Type*} [Fintype V] (K : Finset ι)
    {G : Matrix V V ℝ} {ρ C_χ : ℝ}
    (hG : IsRealProjKernel G) (hdiag : ∀ z : V, G z z = ρ)
    (ψ : V → ℝ) (θ : ι → V → ℝ) (χ : ι → V → Spinor) (n : V → Fin 3 → ℝ)
    (hC : 0 ≤ C_χ)
    (hθ : ∀ z : V, ψ z ≠ 0 → ∑ k ∈ K, (θ k z) ^ 2 = 1)
    (hχ_unit : ∀ k ∈ K, ∀ z : V, ψ z * θ k z ≠ 0 → sq2 (χ k z) = 1)
    (hχ_lip : ∀ k ∈ K, ∀ u w : V, ψ u * θ k u ≠ 0 → ψ w * θ k w ≠ 0 →
      sq2 (χ k w - χ k u) ≤ C_χ * ∑ a : Fin 3, (n w a - n u a) ^ 2)
    (x y : V) :
    (∑ k ∈ K, ∑ z : V,
      sq2 ((G y z : ℂ) • seaModVec ψ θ χ k y - (G x z : ℂ) • seaModVec ψ θ χ k x)) ≤
      (ψ x ^ 2 + ψ y ^ 2) * (ρ - G x y) +
      ρ * ((ψ y - ψ x) ^ 2 +
        (C_χ / 2) * (ψ x ^ 2 + ψ y ^ 2) * (∑ a : Fin 3, (n y a - n x a) ^ 2) +
        (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (∑ k ∈ K, (θ k y - θ k x) ^ 2)) := by
  have hid : (∑ k ∈ K, ∑ z : V,
      sq2 ((G y z : ℂ) • seaModVec ψ θ χ k y - (G x z : ℂ) • seaModVec ψ θ χ k x)) =
      (∑ k ∈ K, sq2 (seaModVec ψ θ χ k y - seaModVec ψ θ χ k x)) * G x y +
        (ψ x ^ 2 + ψ y ^ 2) * (ρ - G x y) := by
    simp_rw [lattice_sea_identity hG hdiag _ x y]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      Finset.sum_add_distrib,
      sum_sq2_seaModVec K ψ θ χ x (hθ x) (fun k hk => hχ_unit k hk x),
      sum_sq2_seaModVec K ψ θ χ y (hθ y) (fun k hk => hχ_unit k hk y)]
  rw [hid]
  have hG_le : G x y ≤ ρ := by
    have h := hG.entry_le_avg x y
    rw [hdiag x, hdiag y] at h
    linarith
  have hρ_nn : 0 ≤ ρ := by
    rw [← hdiag x]
    exact hG.diag_nonneg x
  have hsum_nn : 0 ≤ ∑ k ∈ K, sq2 (seaModVec ψ θ χ k y - seaModVec ψ θ χ k x) :=
    Finset.sum_nonneg fun _ _ => by unfold sq2; positivity
  have hmod := sum_sq2_seaModVec_sub_le K ψ θ χ n hC hθ hχ_unit hχ_lip x y
  have hstep1 : (∑ k ∈ K, sq2 (seaModVec ψ θ χ k y - seaModVec ψ θ χ k x)) * G x y ≤
      ρ * (∑ k ∈ K, sq2 (seaModVec ψ θ χ k y - seaModVec ψ θ χ k x)) := by
    rw [mul_comm ρ]
    exact mul_le_mul_of_nonneg_left hG_le hsum_nn
  have hstep2 : ρ * (∑ k ∈ K, sq2 (seaModVec ψ θ χ k y - seaModVec ψ θ χ k x)) ≤
      ρ * ((ψ y - ψ x) ^ 2 +
        (C_χ / 2) * (ψ x ^ 2 + ψ y ^ 2) * (∑ a : Fin 3, (n y a - n x a) ^ 2) +
        (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (∑ k ∈ K, (θ k y - θ k x) ^ 2)) :=
    mul_le_mul_of_nonneg_left hmod hρ_nn
  linarith

/-- The patched Fermi-sea one-particle density matrix `∑_{k ∈ K} v_k G v_k*` on `V × Fin 2`. -/
def patchedSeaKernel {V ι : Type*} (K : Finset ι) (G : Matrix V V ℝ) (v : ι → V → Spinor) :
    Matrix (V × Fin 2) (V × Fin 2) ℂ :=
  Matrix.of fun p q => ∑ k ∈ K, v k p.1 p.2 * (G p.1 q.1 : ℂ) * star (v k q.1 q.2)

/-- Block-diagonal rank-one spin projection on `V × Fin 2` supported on `Ω`. -/
def siteSpinProjection {V : Type*} [DecidableEq V] (Ω : Finset V) (ξ : V → Spinor) :
    Matrix (V × Fin 2) (V × Fin 2) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.1 ∈ Ω then rankOneProj (ξ p.1) p.2 q.2 else 0

private def singlePatchFactor {V : Type*} (G : Matrix V V ℝ) (w : V → Spinor) :
    Matrix (V × Fin 2) V ℂ :=
  Matrix.of fun p z => w p.1 p.2 * (G p.1 z : ℂ)

private lemma patchedSeaKernel_eq_sum_factor {V ι : Type*} [Fintype V]
    (K : Finset ι) {G : Matrix V V ℝ} (hG : IsRealProjKernel G) (v : ι → V → Spinor) :
    patchedSeaKernel K G v =
      ∑ k ∈ K, singlePatchFactor G (v k) * (singlePatchFactor G (v k))ᴴ := by
  ext p q
  simp only [patchedSeaKernel, singlePatchFactor, Matrix.of_apply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul, Complex.star_def,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc v k p.1 p.2 * (G p.1 q.1 : ℂ) * conj (v k q.1 q.2)
      = v k p.1 p.2 * ((∑ z : V, G p.1 z * G q.1 z : ℝ) : ℂ) * conj (v k q.1 q.2) := by
        rw [hG.sum_mul p.1 q.1]
    _ = ∑ z : V, v k p.1 p.2 * (G p.1 z : ℂ) * ((G q.1 z : ℂ) * conj (v k q.1 q.2)) := by
        push_cast
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring

private lemma posSemidef_finset_sum {ι m : Type*} [Fintype m]
    (s : Finset ι) (A : ι → Matrix m m ℂ) (hA : ∀ k ∈ s, (A k).PosSemidef) :
    (∑ k ∈ s, A k).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hA k (Finset.mem_insert_of_mem hk))

/-- Every patched Fermi-sea density matrix built from a real projection kernel is positive
semidefinite. -/
theorem patchedSeaKernel_posSemidef {V ι : Type*} [Fintype V]
    (K : Finset ι) {G : Matrix V V ℝ} (hG : IsRealProjKernel G) (v : ι → V → Spinor) :
    (patchedSeaKernel K G v).PosSemidef := by
  rw [patchedSeaKernel_eq_sum_factor K hG v]
  exact posSemidef_finset_sum K _ fun k _ => Matrix.posSemidef_self_mul_conjTranspose _

/-- Loewner cap `patchedSeaKernel ≤ siteSpinProjection Ω ξ` whenever `ψ² ≤ 1`, `supp ψ ⊆ Ω`,
`∑_{k ∈ K} θ_k² = 1` on `supp ψ`, and each active patch spinor `χ_k(x)` spans the line of `ξ(x)`. -/
theorem patchedSeaKernel_cap {V ι : Type*} [Fintype V] [DecidableEq V]
    (K : Finset ι) {G : Matrix V V ℝ} (hG : IsRealProjKernel G)
    (Ω : Finset V) (ξ : V → Spinor)
    (ψ : V → ℝ) (θ : ι → V → ℝ) (χ : ι → V → Spinor)
    (hsupp : ∀ x : V, ψ x ≠ 0 → x ∈ Ω)
    (hψ : ∀ x : V, (ψ x) ^ 2 ≤ 1)
    (hθ : ∀ x : V, ψ x ≠ 0 → ∑ k ∈ K, (θ k x) ^ 2 = 1)
    (halign : ∀ k ∈ K, ∀ x : V, ψ x * θ k x ≠ 0 → rankOneProj (χ k x) = rankOneProj (ξ x)) :
    (siteSpinProjection Ω ξ -
      patchedSeaKernel K G (seaModVec ψ θ χ)).PosSemidef := by
  let v := seaModVec ψ θ χ
  let D : Matrix (V × Fin 2) V ℂ := Matrix.of fun p z =>
    if p.1 = z ∧ p.1 ∈ Ω then ((Real.sqrt (1 - (ψ p.1) ^ 2) : ℝ) : ℂ) * ξ p.1 p.2 else 0
  have hdecomp : siteSpinProjection Ω ξ - patchedSeaKernel K G v =
      D * Dᴴ + patchedSeaKernel K (1 - G) v := by
    ext p q
    have hDD : (D * Dᴴ) p q =
        if p.1 = q.1 ∧ p.1 ∈ Ω then
          ((1 - (ψ p.1) ^ 2 : ℝ) : ℂ) * rankOneProj (ξ p.1) p.2 q.2
        else 0 := by
      simp only [D, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
      by_cases hpq : p.1 = q.1 ∧ p.1 ∈ Ω
      · rw [ite_eq_left hpq, Finset.sum_eq_single p.1]
        · have h1 : q.1 = p.1 ∧ q.1 ∈ Ω := ⟨hpq.1.symm, hpq.1 ▸ hpq.2⟩
          rw [ite_eq_left ⟨rfl, hpq.2⟩, ite_eq_left h1, star_mul, Complex.star_def,
            Complex.conj_ofReal]
          have hnn : 0 ≤ 1 - (ψ p.1) ^ 2 := sub_nonneg.mpr (hψ p.1)
          have hsq : ((Real.sqrt (1 - (ψ p.1) ^ 2) : ℝ) : ℂ) *
              ((Real.sqrt (1 - (ψ p.1) ^ 2) : ℝ) : ℂ) = ((1 - (ψ p.1) ^ 2 : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hnn]
          simp only [rankOneProj, Matrix.of_apply, Complex.star_def]
          calc ((Real.sqrt (1 - (ψ p.1) ^ 2) : ℝ) : ℂ) * ξ p.1 p.2 *
                (conj (ξ q.1 q.2) * ((Real.sqrt (1 - (ψ q.1) ^ 2) : ℝ) : ℂ))
              = (((Real.sqrt (1 - (ψ p.1) ^ 2) : ℝ) : ℂ) *
                  ((Real.sqrt (1 - (ψ p.1) ^ 2) : ℝ) : ℂ)) * (ξ p.1 p.2 * conj (ξ q.1 q.2)) := by
                rw [← hpq.1]; ring
            _ = ((1 - (ψ p.1) ^ 2 : ℝ) : ℂ) * (ξ p.1 p.2 * conj (ξ p.1 q.2)) := by
                rw [hsq, ← hpq.1]
        · intro z _ hzp
          rw [ite_eq_right (fun h => hzp h.1.symm), zero_mul]
        · intro hmem; exact (hmem (Finset.mem_univ p.1)).elim
      · rw [ite_eq_right hpq]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hpz : p.1 = z ∧ p.1 ∈ Ω
        · have hqz : ¬(q.1 = z ∧ q.1 ∈ Ω) := by
            rintro ⟨hqz, _⟩
            exact hpq ⟨hpz.1.trans hqz.symm, hpz.2⟩
          rw [ite_eq_right hqz, star_zero, mul_zero]
        · rw [ite_eq_right hpz, zero_mul]
    have hone : patchedSeaKernel K (1 : Matrix V V ℝ) v p q =
        if p.1 = q.1 ∧ p.1 ∈ Ω then
          (((ψ p.1) ^ 2 : ℝ) : ℂ) * rankOneProj (ξ p.1) p.2 q.2
        else 0 := by
      simp only [patchedSeaKernel, Matrix.of_apply, Matrix.one_apply]
      by_cases hpq : p.1 = q.1
      · rw [ite_eq_left hpq]
        by_cases hψ0 : ψ p.1 = 0
        · have hzero : (∑ k ∈ K, v k p.1 p.2 * (1 : ℝ) * star (v k q.1 q.2)) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            simp [v, seaModVec, hψ0]
          rw [hzero]
          split_ifs <;> simp [hψ0]
        · have hpΩ : p.1 ∈ Ω := hsupp p.1 hψ0
          rw [ite_eq_left ⟨hpq, hpΩ⟩]
          calc (∑ k ∈ K, v k p.1 p.2 * ((1 : ℝ) : ℂ) * star (v k q.1 q.2))
              = ∑ k ∈ K, (((ψ p.1 * θ k p.1) ^ 2 : ℝ) : ℂ) * rankOneProj (ξ p.1) p.2 q.2 := by
                refine Finset.sum_congr rfl fun k hk => ?_
                rw [← hpq]
                by_cases hkt : θ k p.1 = 0
                · simp [v, seaModVec, hkt]
                · have hne : ψ p.1 * θ k p.1 ≠ 0 := mul_ne_zero hψ0 hkt
                  have hal := congrFun (congrFun (halign k hk p.1 hne) p.2) q.2
                  simp only [v, seaModVec, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one,
                    mul_one, star_mul, Complex.star_def, Complex.conj_ofReal,
                    rankOneProj, Matrix.of_apply] at hal ⊢
                  rw [← hal]
                  push_cast
                  ring
            _ = (((ψ p.1) ^ 2 : ℝ) : ℂ) * rankOneProj (ξ p.1) p.2 q.2 := by
                rw [← Finset.sum_mul]
                congr 1
                push_cast
                calc (∑ k ∈ K, ((ψ p.1 : ℂ) * (θ k p.1 : ℂ)) ^ 2)
                    = (ψ p.1 : ℂ) ^ 2 * ∑ k ∈ K, (θ k p.1 : ℂ) ^ 2 := by
                      rw [Finset.mul_sum]
                      exact Finset.sum_congr rfl fun _ _ => by ring
                  _ = (ψ p.1 : ℂ) ^ 2 := by
                      have hθC : (∑ k ∈ K, (θ k p.1 : ℂ) ^ 2) = 1 := by
                        exact_mod_cast hθ p.1 hψ0
                      rw [hθC, mul_one]
      · rw [ite_eq_right hpq, ite_eq_right (fun h => hpq h.1)]
        simp
    have hsplit : patchedSeaKernel K G v p q + patchedSeaKernel K (1 - G) v p q =
        patchedSeaKernel K (1 : Matrix V V ℝ) v p q := by
      simp only [patchedSeaKernel, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply,
        Complex.ofReal_sub, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp only [Matrix.sub_apply, Matrix.add_apply, hDD]
    rw [eq_sub_of_add_eq' hsplit, hone]
    simp only [siteSpinProjection, Matrix.of_apply]
    split_ifs <;> push_cast <;> ring
  rw [hdecomp]
  exact (Matrix.posSemidef_self_mul_conjTranspose D).add
    (patchedSeaKernel_posSemidef K hG.one_sub v)

/-- Site trace of `patchedSeaKernel`: `∑ i, (Γ_sea (x, i) (x, i)).re = ψ(x)² G(x, x)`. -/
lemma patchedSeaKernel_siteTrace {V ι : Type*} (K : Finset ι) (G : Matrix V V ℝ)
    (ψ : V → ℝ) (θ : ι → V → ℝ) (χ : ι → V → Spinor) (x : V)
    (hθ : ψ x ≠ 0 → ∑ k ∈ K, (θ k x) ^ 2 = 1)
    (hχ : ∀ k ∈ K, ψ x * θ k x ≠ 0 → sq2 (χ k x) = 1) :
    (∑ i : Fin 2, (patchedSeaKernel K G (seaModVec ψ θ χ) (x, i) (x, i)).re) =
      (ψ x) ^ 2 * G x x := by
  calc (∑ i : Fin 2, (patchedSeaKernel K G (seaModVec ψ θ χ) (x, i) (x, i)).re)
      = ∑ i : Fin 2, ∑ k ∈ K, ‖seaModVec ψ θ χ k x i‖ ^ 2 * G x x := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [patchedSeaKernel, Matrix.of_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hmul : seaModVec ψ θ χ k x i * (G x x : ℂ) * star (seaModVec ψ θ χ k x i) =
            ((‖seaModVec ψ θ χ k x i‖ ^ 2 * G x x : ℝ) : ℂ) := by
          rw [mul_right_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_mul,
            Complex.ofReal_pow]
        rw [hmul, Complex.ofReal_re]
    _ = (∑ k ∈ K, sq2 (seaModVec ψ θ χ k x)) * G x x := by
        rw [Finset.sum_comm, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    _ = (ψ x) ^ 2 * G x x := by
        rw [sum_sq2_seaModVec K ψ θ χ x hθ hχ]

/-- For any rectangular factor `F` with `F * Fᴴ = Γ`, the column-difference norm squared between
sites `y` and `x` depends only on `Γ`. -/
lemma sum_sq2_factor_sub {V κ : Type*} [Fintype κ]
    (F : Matrix (V × Fin 2) κ ℂ) (x y : V) :
    (∑ m : κ, sq2 (fun j : Fin 2 => F (y, j) m - F (x, j) m)) =
      ∑ j : Fin 2,
        ((F * Fᴴ) (y, j) (y, j) + (F * Fᴴ) (x, j) (x, j) -
          (F * Fᴴ) (y, j) (x, j) - (F * Fᴴ) (x, j) (y, j)).re := by
  unfold sq2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.sub_re, Complex.add_re,
    Complex.re_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [complex_norm_sq_eq, RCLike.star_def, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The two-site density-matrix difference functional of `patchedSeaKernel K G v` coincides with
the sum of `(g:eq:latticesea)` left-hand sides over `k ∈ K`. -/
lemma patchedSeaKernel_diff_trace {V ι : Type*} [Fintype V] (K : Finset ι)
    {G : Matrix V V ℝ} (hG : IsRealProjKernel G) (v : ι → V → Spinor) (x y : V) :
    (∑ j : Fin 2,
      (patchedSeaKernel K G v (y, j) (y, j) +
        patchedSeaKernel K G v (x, j) (x, j) -
        patchedSeaKernel K G v (y, j) (x, j) -
        patchedSeaKernel K G v (x, j) (y, j)).re) =
      ∑ k ∈ K, ∑ z : V, sq2 ((G y z : ℂ) • v k y - (G x z : ℂ) • v k x) := by
  rw [patchedSeaKernel_eq_sum_factor K hG v]
  calc (∑ j : Fin 2,
        ((∑ k ∈ K, singlePatchFactor G (v k) * (singlePatchFactor G (v k))ᴴ) (y, j) (y, j) +
          (∑ k ∈ K, singlePatchFactor G (v k) * (singlePatchFactor G (v k))ᴴ) (x, j) (x, j) -
          (∑ k ∈ K, singlePatchFactor G (v k) * (singlePatchFactor G (v k))ᴴ) (y, j) (x, j) -
          (∑ k ∈ K, singlePatchFactor G (v k) * (singlePatchFactor G (v k))ᴴ) (x, j) (y, j)).re)
      = ∑ k ∈ K, ∑ j : Fin 2,
          ((singlePatchFactor G (v k) * (singlePatchFactor G (v k))ᴴ) (y, j) (y, j) +
            (singlePatchFactor G (v k) * (singlePatchFactor G (v k))ᴴ) (x, j) (x, j) -
            (singlePatchFactor G (v k) * (singlePatchFactor G (v k))ᴴ) (y, j) (x, j) -
            (singlePatchFactor G (v k) * (singlePatchFactor G (v k))ᴴ) (x, j) (y, j)).re := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.sum_apply, Complex.sub_re, Complex.add_re, Complex.re_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    _ = ∑ k ∈ K, ∑ z : V, sq2 ((G y z : ℂ) • v k y - (G x z : ℂ) • v k x) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← sum_sq2_factor_sub (singlePatchFactor G (v k)) x y]
        refine Finset.sum_congr rfl fun z _ => ?_
        congr 1
        funext j
        simp [singlePatchFactor, mul_comm]

/-! ## Section 5: Torus Fermi-sea projection and the sea energy price (`g:eq:seaprice`) -/

/-- Canonical square factor `F` of a positive semidefinite matrix `A` satisfying `F * Fᴴ = A`. -/
def posSemidefFactor {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) : Matrix m m ℂ :=
  (hA.1.eigenvectorUnitary : Matrix m m ℂ) *
    Matrix.diagonal (fun i => ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ))

lemma posSemidefFactor_mul_conjTranspose {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    posSemidefFactor hA * (posSemidefFactor hA)ᴴ = A := by
  let U : Matrix m m ℂ := (hA.1.eigenvectorUnitary : Matrix m m ℂ)
  let D : Matrix m m ℂ := Matrix.diagonal (fun i => ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ))
  have hDh : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  have hDD : D * Dᴴ = Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) := by
    rw [hDh, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, ← sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (hA.eigenvalues_nonneg i)]
  change (U * D) * (U * D)ᴴ = A
  rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U D Dᴴ, hDD]
  have hspec := hA.1.spectral_theorem
  simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec.symm

/-- Discrete Fourier character `(k, z) ↦ ∏_a exp(2π i k_a z_a / L)` on `Sites d L`. -/
def torusChar (d : Dim) (L : ℕ) [NeZero L] (k z : Sites d L) : ℂ :=
  ∏ a : Fin d.toNat, (AddChar.zmod L (k a) (z a) : ℂ)

lemma frequency_eq_toAddCircle (d : Dim) (L : ℕ) [NeZero L] (k : Sites d L)
    (a : Fin d.toNat) : Pair.frequency d L k a = ZMod.toAddCircle (k a) := by
  unfold Pair.frequency
  exact (ZMod.toAddCircle_apply (k a)).symm

lemma frequency_neg (d : Dim) (L : ℕ) [NeZero L] (k : Sites d L) :
    Pair.frequency d L (-k) = -Pair.frequency d L k := by
  funext a
  simp [frequency_eq_toAddCircle]

lemma multiW_neg (d : Dim) (n s : ℕ) (t : HubbardTexture.TorMom d.toNat) :
    multiW d n s (-t) = multiW d n s t := by
  unfold multiW
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  funext m
  have hm : (UnitAddTorus.mFourier (Pi.single a (m : ℤ)) (-t) : ℂ) =
      conj (UnitAddTorus.mFourier (Pi.single a (m : ℤ)) t : ℂ) := by
    let v : Fin d.toNat → ℤ := Pi.single a (m : ℤ)
    rw [← UnitAddTorus.mFourier_neg]
    change (∏ b : Fin d.toNat, (fourier (v b) (-t b) : ℂ)) =
      ∏ b : Fin d.toNat, (fourier ((-v) b) (t b) : ℂ)
    refine Finset.prod_congr rfl fun b _ => ?_
    simp [fourier_apply]
  have hnorm : ‖conj (UnitAddTorus.mFourier (Pi.single a (m : ℤ)) t : ℂ) - 1‖ =
      ‖(UnitAddTorus.mFourier (Pi.single a (m : ℤ)) t : ℂ) - 1‖ := by
    conv_lhs => rw [← map_one (starRingEnd ℂ), ← map_sub, RCLike.norm_conj]
  rw [hm, hnorm]

private lemma fourier_frequency_eq_zmod (d : Dim) (L : ℕ) [NeZero L]
    (k : Sites d L) (a : Fin d.toNat) (m : ℤ) :
    (fourier m (Pair.frequency d L k a) : ℂ) =
      (AddChar.zmod L (k a) (m : ZMod L) : ℂ) := by
  have hu : k a = (((k a).val : ℤ) : ZMod L) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  conv_rhs => rw [hu]
  rw [AddChar.zmod_intCast, Circle.coe_exp]
  unfold Pair.frequency
  rw [fourier_coe_apply]
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  congr 1
  push_cast
  field_simp

lemma mFourier_frequency_eq_torusChar (d : Dim) (L : ℕ) [NeZero L]
    (m : Fin d.toNat → ℤ) (k : Sites d L) :
    (UnitAddTorus.mFourier m (Pair.frequency d L k) : ℂ) =
      torusChar d L k (fun a => (m a : ZMod L)) := by
  change (∏ a : Fin d.toNat, (fourier (m a) (Pair.frequency d L k a) : ℂ)) = _
  unfold torusChar
  exact Finset.prod_congr rfl fun a _ => fourier_frequency_eq_zmod d L k a (m a)

lemma torusChar_zero_right (d : Dim) (L : ℕ) [NeZero L] (k : Sites d L) :
    torusChar d L k 0 = 1 := by
  unfold torusChar
  simp

lemma torusChar_zero_left (d : Dim) (L : ℕ) [NeZero L] (z : Sites d L) :
    torusChar d L 0 z = 1 := by
  unfold torusChar
  simp

lemma torusChar_add_right (d : Dim) (L : ℕ) [NeZero L] (k z₁ z₂ : Sites d L) :
    torusChar d L k (z₁ + z₂) = torusChar d L k z₁ * torusChar d L k z₂ := by
  unfold torusChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp [AddChar.map_add_eq_mul]

lemma torusChar_add_left (d : Dim) (L : ℕ) [NeZero L] (k₁ k₂ z : Sites d L) :
    torusChar d L (k₁ + k₂) z = torusChar d L k₁ z * torusChar d L k₂ z := by
  unfold torusChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp [AddChar.zmod_add]

lemma torusChar_norm (d : Dim) (L : ℕ) [NeZero L] (k z : Sites d L) :
    ‖torusChar d L k z‖ = 1 := by
  unfold torusChar
  rw [norm_prod]
  simp [Circle.norm_coe]

lemma torusChar_neg_left (d : Dim) (L : ℕ) [NeZero L] (k z : Sites d L) :
    torusChar d L (-k) z = conj (torusChar d L k z) := by
  have h1 : torusChar d L k z * torusChar d L (-k) z = 1 := by
    rw [← torusChar_add_left, add_neg_cancel, torusChar_zero_left]
  have h2 : torusChar d L k z * conj (torusChar d L k z) = 1 := by
    rw [Complex.mul_conj', torusChar_norm]
    norm_num
  calc torusChar d L (-k) z
      = torusChar d L (-k) z * (torusChar d L k z * conj (torusChar d L k z)) := by
        rw [h2, mul_one]
    _ = (torusChar d L k z * torusChar d L (-k) z) * conj (torusChar d L k z) := by ring
    _ = conj (torusChar d L k z) := by rw [h1, one_mul]

lemma torusChar_neg_right (d : Dim) (L : ℕ) [NeZero L] (k z : Sites d L) :
    torusChar d L k (-z) = conj (torusChar d L k z) := by
  have h1 : torusChar d L k z * torusChar d L k (-z) = 1 := by
    rw [← torusChar_add_right, add_neg_cancel, torusChar_zero_right]
  have h2 : torusChar d L k z * conj (torusChar d L k z) = 1 := by
    rw [Complex.mul_conj', torusChar_norm]
    norm_num
  calc torusChar d L k (-z)
      = torusChar d L k (-z) * (torusChar d L k z * conj (torusChar d L k z)) := by
        rw [h2, mul_one]
    _ = (torusChar d L k z * torusChar d L k (-z)) * conj (torusChar d L k z) := by ring
    _ = conj (torusChar d L k z) := by rw [h1, one_mul]

lemma sum_torusChar (d : Dim) (L : ℕ) [NeZero L] (k : Sites d L) :
    (∑ z : Sites d L, torusChar d L k z) = if k = 0 then (torusSites d L : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [torusChar_zero_left, Sites, Site, torusSites, ZMod.card]
  · rw [ite_eq_right hk]
    have hex : ∃ a : Fin d.toNat, k a ≠ 0 := by
      by_contra h
      push Not at h
      exact hk (funext h)
    obtain ⟨a, ha⟩ := hex
    have hchar : AddChar.zmod L (k a) ≠ AddChar.zmod L 0 :=
      fun h => ha (AddChar.zmod_inj.mp h)
    have hne1 : ∃ w : ZMod L, AddChar.zmod L (k a) w ≠ 1 := by
      by_contra h
      push Not at h
      apply hchar
      ext w
      simp [h w]
    obtain ⟨w, hw⟩ := hne1
    let z₀ : Sites d L := Pi.single a w
    have hz₀ : torusChar d L k z₀ ≠ 1 := by
      have hprod : torusChar d L k z₀ = (AddChar.zmod L (k a) w : ℂ) := by
        unfold torusChar
        rw [Finset.prod_eq_single a]
        · simp [z₀]
        · intro b _ hba
          simp [z₀, Pi.single_eq_of_ne hba]
        · intro hmem; exact (hmem (Finset.mem_univ a)).elim
      rw [hprod]
      intro hc
      exact hw (Subtype.ext hc)
    have hshift : torusChar d L k z₀ * (∑ z : Sites d L, torusChar d L k z) =
        ∑ z : Sites d L, torusChar d L k z := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.addLeft z₀) _ _
        (fun z => (torusChar_add_right d L k z₀ z).symm)
    have hzero : (torusChar d L k z₀ - 1) * (∑ z : Sites d L, torusChar d L k z) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hz₀)

/-- Complex torus Fourier projection kernel onto a momentum set `M ⊆ Sites d L`. -/
def torusSeaC (d : Dim) (L : ℕ) [NeZero L] (M : Finset (Sites d L)) :
    Matrix (Sites d L) (Sites d L) ℂ :=
  Matrix.of fun x y =>
    (∑ k ∈ M, (UnitAddTorus.mFourier
      (fun a => ((x a).val : ℤ) - (y a).val) (Pair.frequency d L k) : ℂ)) /
      (torusSites d L : ℂ)

/-- Real torus Fourier projection kernel onto a momentum set `M ⊆ Sites d L`. -/
def torusSeaR (d : Dim) (L : ℕ) [NeZero L] (M : Finset (Sites d L)) :
    Matrix (Sites d L) (Sites d L) ℝ :=
  Matrix.of fun x y => (torusSeaC d L M x y).re

lemma torusSeaC_eq_char (d : Dim) (L : ℕ) [NeZero L] (M : Finset (Sites d L))
    (x y : Sites d L) :
    torusSeaC d L M x y = (∑ k ∈ M, torusChar d L k (x - y)) / (torusSites d L : ℂ) := by
  unfold torusSeaC
  simp only [Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mFourier_frequency_eq_torusChar]
  congr 1
  funext a
  simp

lemma torusSeaC_conj_eq (d : Dim) (L : ℕ) [NeZero L] {M : Finset (Sites d L)}
    (hM : ∀ k ∈ M, -k ∈ M) (x y : Sites d L) :
    conj (torusSeaC d L M x y) = torusSeaC d L M x y := by
  rw [torusSeaC_eq_char, map_div₀, map_natCast, map_sum]
  congr 1
  have hrew : (∑ k ∈ M, conj (torusChar d L k (x - y))) =
      ∑ k ∈ M, torusChar d L (-k) (x - y) :=
    Finset.sum_congr rfl fun k _ => (torusChar_neg_left d L k (x - y)).symm
  rw [hrew]
  exact Finset.sum_bij (fun k _ => -k) (fun k hk => hM k hk)
    (fun _ _ _ _ h => neg_inj.mp h)
    (fun k hk => ⟨-k, hM k hk, neg_neg k⟩)
    (fun _ _ => rfl)

lemma torusSeaC_eq_ofReal (d : Dim) (L : ℕ) [NeZero L] {M : Finset (Sites d L)}
    (hM : ∀ k ∈ M, -k ∈ M) (x y : Sites d L) :
    torusSeaC d L M x y = (torusSeaR d L M x y : ℂ) := by
  have hc := torusSeaC_conj_eq d L hM x y
  unfold torusSeaR
  simp only [Matrix.of_apply]
  apply Complex.ext
  · simp
  · have him := congrArg Complex.im hc
    simp only [Complex.conj_im, Complex.ofReal_im] at him ⊢
    linarith

lemma torusSeaR_translate (d : Dim) (L : ℕ) [NeZero L] (M : Finset (Sites d L))
    (x y z : Sites d L) :
    torusSeaR d L M (x + z) (y + z) = torusSeaR d L M x y := by
  unfold torusSeaR
  simp only [Matrix.of_apply, torusSeaC_eq_char, add_sub_add_right_eq_sub]

lemma torusSeaR_diag (d : Dim) (L : ℕ) [NeZero L] (M : Finset (Sites d L)) (x : Sites d L) :
    torusSeaR d L M x x = (M.card : ℝ) / (torusSites d L : ℝ) := by
  unfold torusSeaR
  simp only [Matrix.of_apply, torusSeaC_eq_char, sub_self, torusChar_zero_right,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    Complex.ofReal_re]

/-- Any inversion-symmetric momentum set `M ⊆ Sites d L` defines a real orthogonal projection
kernel `torusSeaR d L M` on `Sites d L`. -/
theorem torusSeaR_isRealProjKernel (d : Dim) (L : ℕ) [NeZero L] {M : Finset (Sites d L)}
    (hM : ∀ k ∈ M, -k ∈ M) :
    IsRealProjKernel (torusSeaR d L M) := by
  have hN_pos : 0 < torusSites d L := by
    unfold torusSites
    exact pow_pos (NeZero.pos L) d.toNat
  have hNC : (torusSites d L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  refine ⟨?_, ?_⟩
  · ext x y
    simp only [Matrix.transpose_apply]
    have hsym : torusSeaC d L M y x = conj (torusSeaC d L M x y) := by
      rw [torusSeaC_eq_char, torusSeaC_eq_char, map_div₀, map_natCast, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← torusChar_neg_right, neg_sub]
    rw [torusSeaC_conj_eq d L hM x y] at hsym
    unfold torusSeaR
    simp only [Matrix.of_apply, hsym]
  · ext x y
    apply Complex.ofReal_injective
    rw [← torusSeaC_eq_ofReal d L hM x y]
    simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      ← torusSeaC_eq_ofReal d L hM]
    simp only [torusSeaC_eq_char]
    calc (∑ z : Sites d L,
          ((∑ k₁ ∈ M, torusChar d L k₁ (x - z)) / (torusSites d L : ℂ)) *
            ((∑ k₂ ∈ M, torusChar d L k₂ (z - y)) / (torusSites d L : ℂ)))
        = (1 / ((torusSites d L : ℂ) * (torusSites d L : ℂ))) *
            ∑ k₁ ∈ M, ∑ k₂ ∈ M, ∑ z : Sites d L,
              torusChar d L k₁ (x - z) * torusChar d L k₂ (z - y) := by
          simp_rw [div_mul_div_comm]
          rw [← Finset.sum_div, one_div_mul_eq_div]
          congr 1
          calc (∑ z : Sites d L, (∑ k₁ ∈ M, torusChar d L k₁ (x - z)) *
                (∑ k₂ ∈ M, torusChar d L k₂ (z - y)))
              = ∑ z : Sites d L, ∑ k₁ ∈ M, ∑ k₂ ∈ M,
                  torusChar d L k₁ (x - z) * torusChar d L k₂ (z - y) := by
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
            _ = ∑ k₁ ∈ M, ∑ k₂ ∈ M, ∑ z : Sites d L,
                  torusChar d L k₁ (x - z) * torusChar d L k₂ (z - y) := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = (1 / ((torusSites d L : ℂ) * (torusSites d L : ℂ))) *
            ∑ k₁ ∈ M, (torusSites d L : ℂ) * torusChar d L k₁ (x - y) := by
          congr 1
          refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
          have dinner : ∀ k₂ ∈ M,
              (∑ z : Sites d L, torusChar d L k₁ (x - z) * torusChar d L k₂ (z - y)) =
                if k₂ = k₁ then (torusSites d L : ℂ) * torusChar d L k₁ (x - y) else 0 := by
            intro k₂ _
            have hsub : (∑ z : Sites d L, torusChar d L k₁ (x - z) * torusChar d L k₂ (z - y)) =
                torusChar d L k₁ (x - y) * ∑ w : Sites d L, torusChar d L (k₂ - k₁) w := by
              rw [Finset.mul_sum]
              refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun z => ?_
              have hxz : x - z = (x - y) + -(z - y) := by abel
              have hk : k₂ - k₁ = -k₁ + k₂ := by abel
              change torusChar d L k₁ (x - z) * torusChar d L k₂ (z - y) =
                torusChar d L k₁ (x - y) * torusChar d L (k₂ - k₁) (z - y)
              rw [hxz, hk, torusChar_add_right, torusChar_add_left,
                torusChar_neg_right, torusChar_neg_left]
              ring
            rw [hsub, sum_torusChar]
            by_cases hk12 : k₂ = k₁
            · subst hk12; simp [mul_comm]
            · simp [hk12, sub_ne_zero.mpr hk12]
          rw [Finset.sum_congr rfl dinner, Finset.sum_ite_eq' M k₁, ite_eq_left hk₁]
      _ = (∑ k₁ ∈ M, torusChar d L k₁ (x - y)) / (torusSites d L : ℂ) := by
          rw [← Finset.mul_sum]
          field_simp [hNC]

lemma torusSeaR_step_diff (d : Dim) (L : ℕ) [NeZero L] (M : Finset (Sites d L))
    (z : Sites d L) :
    2 * ((M.card : ℝ) / (torusSites d L : ℝ) - torusSeaR d L M 0 z) =
      (∑ k ∈ M, ‖torusChar d L k z - 1‖ ^ 2) / (torusSites d L : ℝ) := by
  have hnorm_sub : ∀ k : Sites d L,
      ‖torusChar d L k z - 1‖ ^ 2 = 2 - 2 * (torusChar d L k z).re := by
    intro k
    have hn : (torusChar d L k z).re ^ 2 + (torusChar d L k z).im ^ 2 = 1 := by
      have h1 := torusChar_norm d L k z
      have h2 : ‖torusChar d L k z‖ ^ 2 = 1 := by rw [h1, one_pow]
      rwa [complex_norm_sq_eq] at h2
    rw [complex_norm_sq_eq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    linarith
  have h0z : torusSeaR d L M 0 z =
      (∑ k ∈ M, (torusChar d L k z).re) / (torusSites d L : ℝ) := by
    unfold torusSeaR
    simp only [Matrix.of_apply, torusSeaC_eq_char, zero_sub, torusChar_neg_right]
    rw [show (torusSites d L : ℂ) = ((torusSites d L : ℝ) : ℂ) by simp,
      div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.re_sum]
    simp only [Complex.conj_re, div_eq_mul_inv]
  rw [h0z]
  simp_rw [hnorm_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- The multiscale Fermi-sea momentum set `{k ∈ Sites d L | multiW(k) < μ}`. -/
def fermiModes (d : Dim) (L : ℕ) [NeZero L] (W : Window) (μ : ℝ) : Finset (Sites d L) :=
  Finset.univ.filter fun k => multiW d W.n W.s (Pair.frequency d L k) < μ

lemma fermiModes_neg (d : Dim) (L : ℕ) [NeZero L] (W : Window) (μ : ℝ) :
    ∀ k ∈ fermiModes d L W μ, -k ∈ fermiModes d L W μ := by
  intro k hk
  simp only [fermiModes, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  rwa [frequency_neg, multiW_neg]

lemma fermiModes_isRealProjKernel (d : Dim) (L : ℕ) [NeZero L] (W : Window) (μ : ℝ) :
    IsRealProjKernel (torusSeaR d L (fermiModes d L W μ)) :=
  torusSeaR_isRealProjKernel d L (fermiModes_neg d L W μ)

/-- `Pair.periodicSea` is the tensor product of `rankOneProj χ` with the real orthogonal projection
kernel `torusSeaR d L (fermiModes d L W μ)`. -/
theorem periodicSea_eq_torusSeaR (d : Dim) (L : ℕ) [NeZero L] (W : Window) (μ : ℝ) (χ : Spinor) :
    Pair.periodicSea d L W μ χ =
      Matrix.of fun i j =>
        rankOneProj χ i.2 j.2 * (torusSeaR d L (fermiModes d L W μ) i.1 j.1 : ℂ) := by
  ext i j
  unfold Pair.periodicSea
  simp only [Matrix.of_apply, ← torusSeaC_eq_ofReal d L (fermiModes_neg d L W μ)]
  unfold torusSeaC fermiModes
  simp only [Matrix.of_apply, Finset.sum_filter, mul_div_assoc]

private lemma scaleAvg_const_mul (n₀ s₀ : ℕ) (c : ℝ) (φ : ℕ → ℝ) :
    scaleAvg n₀ s₀ (fun t => c * φ t) = c * scaleAvg n₀ s₀ φ := by
  unfold scaleAvg
  simp_rw [← Finset.mul_sum, mul_left_comm _ c]
  rw [← Finset.mul_sum, mul_left_comm _ c]

private lemma scaleAvg_mul_const (n₀ s₀ : ℕ) (c : ℝ) (φ : ℕ → ℝ) :
    scaleAvg n₀ s₀ (fun t => φ t * c) = scaleAvg n₀ s₀ φ * c := by
  simp_rw [mul_comm _ c, scaleAvg_const_mul]

private lemma scaleAvg_add_distrib (n₀ s₀ : ℕ) (φ₁ φ₂ : ℕ → ℝ) :
    scaleAvg n₀ s₀ (fun t => φ₁ t + φ₂ t) = scaleAvg n₀ s₀ φ₁ + scaleAvg n₀ s₀ φ₂ := by
  unfold scaleAvg
  simp only [Finset.sum_add_distrib, mul_add]

private lemma scaleAvg_mono_le (n₀ s₀ : ℕ) {φ₁ φ₂ : ℕ → ℝ} (hle : ∀ t, φ₁ t ≤ φ₂ t) :
    scaleAvg n₀ s₀ φ₁ ≤ scaleAvg n₀ s₀ φ₂ := by
  unfold scaleAvg
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun t _ => hle t) (by positivity))
    (by positivity)

/-- Exact bulk kinetic-minus-chemical-potential identity for `torusSeaR d L (fermiModes d L W μ)`
on the finite torus. -/
theorem torusSeaR_fermiModes_bulk (d : Dim) (L : ℕ) [NeZero L] (W : Window) (R μ : ℝ) :
    let M := fermiModes d L W μ
    let G := torusSeaR d L M
    let ρ := (M.card : ℝ) / (torusSites d L : ℝ)
    (∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
      (R / (t : ℝ)) ^ 2 * (2 * (ρ - G 0 (Pi.single a (t : ZMod L))))) - R ^ 2 * μ * ρ =
      -R ^ 2 * (∑ k : Sites d L, negPartE d W.n W.s μ (Pair.frequency d L k)) /
        (torusSites d L : ℝ) := by
  intro M G ρ
  have hstep : ∀ (a : Fin d.toNat) (t : ℕ),
      (R / (t : ℝ)) ^ 2 * (2 * (ρ - G 0 (Pi.single a (t : ZMod L)))) =
        R ^ 2 / (torusSites d L : ℝ) *
          ∑ k ∈ M, ‖(UnitAddTorus.mFourier (Pi.single a (t : ℤ))
            (Pair.frequency d L k) : ℂ) - 1‖ ^ 2 / (t : ℝ) ^ 2 := by
    intro a t
    dsimp only [ρ, G]
    rw [torusSeaR_step_diff]
    have hchar : ∀ k : Sites d L,
        torusChar d L k (Pi.single a (t : ZMod L)) =
          (UnitAddTorus.mFourier (Pi.single a (t : ℤ)) (Pair.frequency d L k) : ℂ) := by
      intro k
      rw [mFourier_frequency_eq_torusChar]
      congr 1
      funext b
      by_cases hb : b = a <;> simp [hb]
    simp_rw [hchar]
    rw [div_pow, ← Finset.sum_div]
    ring
  have hsum_avg : ∀ (n₀ s₀ : ℕ) (f : Sites d L → ℕ → ℝ),
      scaleAvg n₀ s₀ (fun t => ∑ k ∈ M, f k t) = ∑ k ∈ M, scaleAvg n₀ s₀ (f k) := by
    intro n₀ s₀ f
    unfold scaleAvg
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  simp_rw [hstep, scaleAvg_const_mul, ← Finset.mul_sum, hsum_avg]
  rw [Finset.sum_comm]
  have hmw : (∑ k ∈ M, ∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
      ‖(UnitAddTorus.mFourier (Pi.single a (t : ℤ)) (Pair.frequency d L k) : ℂ) - 1‖ ^ 2 /
        (t : ℝ) ^ 2) =
      ∑ k ∈ M, multiW d W.n W.s (Pair.frequency d L k) := rfl
  rw [hmw]
  have hneg : (∑ k : Sites d L, negPartE d W.n W.s μ (Pair.frequency d L k)) =
      (M.card : ℝ) * μ - ∑ k ∈ M, multiW d W.n W.s (Pair.frequency d L k) := by
    have hsplit : (∑ k : Sites d L, negPartE d W.n W.s μ (Pair.frequency d L k)) =
        ∑ k ∈ M, (μ - multiW d W.n W.s (Pair.frequency d L k)) := by
      unfold M fermiModes negPartE
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hlt : multiW d W.n W.s (Pair.frequency d L k) < μ
      · rw [ite_eq_left hlt, max_eq_right (by linarith)]
      · rw [ite_eq_right hlt, max_eq_left (by linarith)]
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  dsimp only [ρ]
  rw [hneg]
  ring

private lemma sum_shifted_le {α : Type*} [Fintype α] [AddGroup α]
    (ψ g F : α → ℝ) (c ρ : ℝ) (s : α)
    (hF : ∀ x : α, F x ≤ ((ψ x) ^ 2 + (ψ (x + s)) ^ 2) * c + ρ * g x) :
    (∑ x : α, F x) ≤ 2 * c * (∑ x : α, (ψ x) ^ 2) + ρ * (∑ x : α, g x) := by
  have hshift : (∑ x : α, (ψ (x + s)) ^ 2) = ∑ x : α, (ψ x) ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight s) _ _ (fun _ => rfl)
  calc (∑ x : α, F x)
      ≤ ∑ x : α, (((ψ x) ^ 2 + (ψ (x + s)) ^ 2) * c + ρ * g x) :=
        Finset.sum_le_sum fun x _ => hF x
    _ = ((∑ x : α, (ψ x) ^ 2) + (∑ x : α, (ψ (x + s)) ^ 2)) * c + ρ * (∑ x : α, g x) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 2 * c * (∑ x : α, (ψ x) ^ 2) + ρ * (∑ x : α, g x) := by
        rw [hshift]; ring

/-- General one-body `Pair d L` construction for a patched Fermi sea with any real orthogonal
projection kernel `G` of constant diagonal `ρ`, yielding both the exact local trace `ρ ∑_{x ∈ Y} ψ²`
and the pointwise two-site column-difference bound for all `x, y ∈ Sites d L`. -/
theorem exists_patchedSea_pair {d : Dim} {L : ℕ} [NeZero L] {ι : Type*}
    {G : Matrix (Sites d L) (Sites d L) ℝ} {ρ : ℝ}
    (hG : IsRealProjKernel G) (hdiag : ∀ z : Sites d L, G z z = ρ)
    (K : Finset ι)
    (Ω : Finset (Sites d L)) (ξ : Sites d L → Spinor)
    (hξ : ∀ x : Sites d L, ∑ i : Fin 2, ‖ξ x i‖ ^ 2 = 1)
    (ψ : Sites d L → ℝ) (θ : ι → Sites d L → ℝ)
    (hsupp : ∀ x : Sites d L, ψ x ≠ 0 → x ∈ Ω)
    (hψ : ∀ x : Sites d L, (ψ x) ^ 2 ≤ 1)
    (hθ : ∀ x : Sites d L, ψ x ≠ 0 → ∑ k ∈ K, (θ k x) ^ 2 = 1)
    (hvar : ∀ k ∈ K, ∀ x y : Sites d L, ψ x * θ k x ≠ 0 → ψ y * θ k y ≠ 0 →
      ∑ a : Fin 3, (blochVec (ξ x) a - blochVec (ξ y) a) ^ 2 ≤ 1) :
    ∃ p : Pair d L,
      p.Ω = Ω ∧
      p.χ = ξ ∧
      (∀ Y : Finset (Sites d L), p.localTrace Y = ρ * ∑ x ∈ Y, (ψ x) ^ 2) ∧
      (∀ x y : Sites d L,
        (∑ m : Orb d L, sq2 (p.deltaColumn x y m)) ≤
          (ψ x ^ 2 + ψ y ^ 2) * (ρ - G x y) +
            ρ * ((ψ y - ψ x) ^ 2 +
              (1 / 6 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) *
                (∑ b : Fin 3, (blochVec (ξ y) b - blochVec (ξ x) b) ^ 2) +
              (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) *
                (∑ k ∈ K, (θ k y - θ k x) ^ 2))) := by
  classical
  have hlift : ∀ k : ι, ∃ χk : Sites d L → Spinor,
      k ∈ K →
        (∀ x : Sites d L, ψ x * θ k x ≠ 0 → sq2 (χk x) = 1) ∧
        (∀ x : Sites d L, ψ x * θ k x ≠ 0 → rankOneProj (χk x) = rankOneProj (ξ x)) ∧
        (∀ x y : Sites d L, ψ x * θ k x ≠ 0 → ψ y * θ k y ≠ 0 →
          sq2 (χk y - χk x) ≤
            (1 / 3 : ℝ) * ∑ b : Fin 3, (blochVec (ξ y) b - blochVec (ξ x) b) ^ 2) := by
    intro k
    by_cases hk : k ∈ K
    · let S : Finset (Sites d L) := Finset.univ.filter fun x => ψ x * θ k x ≠ 0
      obtain ⟨c, _, hc_unit, hc_bloch, hc_lip, _⟩ :=
        local_spinor_lift_phase S (fun x => blochVec (ξ x)) ξ
          (fun x _ => hξ x)
          (fun _ _ => rfl)
          (fun x hx y hy =>
            hvar k hk x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
      refine ⟨fun x => c x • ξ x, fun _ => ⟨?_, ?_, ?_⟩⟩
      · intro x hx
        exact hc_unit x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
      · intro x hx
        have hmem : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
        rw [rankOneProj_eq_blochProj (hc_unit x hmem), rankOneProj_eq_blochProj (hξ x),
          hc_bloch x hmem]
      · intro x y hx hy
        exact hc_lip y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
          x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
    · exact ⟨fun _ => ![1, 0], fun h => (hk h).elim⟩
  choose χ hχ_props using hlift
  have hχ_unit : ∀ k ∈ K, ∀ z : Sites d L, ψ z * θ k z ≠ 0 → sq2 (χ k z) = 1 :=
    fun k hk => (hχ_props k hk).1
  have halign : ∀ k ∈ K, ∀ z : Sites d L, ψ z * θ k z ≠ 0 →
      rankOneProj (χ k z) = rankOneProj (ξ z) :=
    fun k hk => (hχ_props k hk).2.1
  have hχ_lip : ∀ k ∈ K, ∀ u w : Sites d L, ψ u * θ k u ≠ 0 → ψ w * θ k w ≠ 0 →
      sq2 (χ k w - χ k u) ≤
        (1 / 3 : ℝ) * ∑ b : Fin 3, (blochVec (ξ w) b - blochVec (ξ u) b) ^ 2 :=
    fun k hk => (hχ_props k hk).2.2
  have hΓ_psd : (patchedSeaKernel K G (seaModVec ψ θ χ)).PosSemidef :=
    patchedSeaKernel_posSemidef K hG (seaModVec ψ θ χ)
  have hcap : (spinProjection (d := d) Ω ξ -
      posSemidefFactor hΓ_psd * (posSemidefFactor hΓ_psd)ᴴ).PosSemidef := by
    rw [posSemidefFactor_mul_conjTranspose hΓ_psd]
    exact patchedSeaKernel_cap K hG Ω ξ ψ θ χ hsupp hψ hθ halign
  refine ⟨{ Ω := Ω, χ := ξ, unit := hξ, F := posSemidefFactor hΓ_psd, cap := hcap },
    rfl, rfl, ?_, ?_⟩
  · intro Y
    unfold Pair.localTrace Pair.Γ
    dsimp only
    simp_rw [posSemidefFactor_mul_conjTranspose hΓ_psd]
    calc (∑ x ∈ Y, ∑ i : Fin 2, (patchedSeaKernel K G (seaModVec ψ θ χ) (x, i) (x, i)).re)
        = ∑ x ∈ Y, (ψ x) ^ 2 * ρ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [patchedSeaKernel_siteTrace K G ψ θ χ x (hθ x) (fun k hk => hχ_unit k hk x),
            hdiag x]
      _ = ρ * ∑ x ∈ Y, (ψ x) ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
  · intro x y
    unfold Pair.deltaColumn
    dsimp only
    rw [sum_sq2_factor_sub (posSemidefFactor hΓ_psd) x y,
      posSemidefFactor_mul_conjTranspose hΓ_psd,
      patchedSeaKernel_diff_trace K hG (seaModVec ψ θ χ) x y]
    have hbd := lattice_sea_modulated_bound K hG hdiag ψ θ χ (fun z => blochVec (ξ z))
      (show (0 : ℝ) ≤ 1 / 3 by norm_num) hθ hχ_unit hχ_lip x y
    exact hbd.trans (le_of_eq (by ring))

/-- End-to-end one-body Fermi-sea collar construction and energy bound (`g:eq:seaprice`):
given spinor directions `ξ` supported on `Ω`, a weight `ψ` with `supp ψ ⊆ Ω` and `ψ² ≤ 1`, and a
partition of unity `∑_{k ∈ K} θ_k² = 1` on `supp ψ` such that `blochVec (ξ x)` varies by at most
`1` on each active patch `{x | ψ x * θ_k x ≠ 0}`, the spectral-projector lift produces an
admissible one-body `Pair d L` whose density is `ρ_R ψ²` and whose multiscale energy satisfies the
`g:eq:seaprice` bound. -/
theorem sea_price_pair {d : Dim} {L : ℕ} [NeZero L] {ι : Type*}
    (W : Window) (R μ : ℝ) (K : Finset ι)
    (Ω : Finset (Sites d L)) (ξ : Sites d L → Spinor)
    (hξ : ∀ x : Sites d L, ∑ i : Fin 2, ‖ξ x i‖ ^ 2 = 1)
    (ψ : Sites d L → ℝ) (θ : ι → Sites d L → ℝ)
    (hsupp : ∀ x : Sites d L, ψ x ≠ 0 → x ∈ Ω)
    (hψ : ∀ x : Sites d L, (ψ x) ^ 2 ≤ 1)
    (hθ : ∀ x : Sites d L, ψ x ≠ 0 → ∑ k ∈ K, (θ k x) ^ 2 = 1)
    (hvar : ∀ k ∈ K, ∀ x y : Sites d L, ψ x * θ k x ≠ 0 → ψ y * θ k y ≠ 0 →
      ∑ a : Fin 3, (blochVec (ξ x) a - blochVec (ξ y) a) ^ 2 ≤ 1) :
    let M := fermiModes d L W μ
    let ρ := (M.card : ℝ) / (torusSites d L : ℝ)
    ∃ p : Pair d L,
      p.Ω = Ω ∧
      p.χ = ξ ∧
      (∀ Y : Finset (Sites d L), p.localTrace Y = ρ * ∑ x ∈ Y, (ψ x) ^ 2) ∧
      p.qbar W R Finset.univ - R ^ 2 * μ * p.localTrace Finset.univ ≤
        -(R ^ 2 * (∑ k : Sites d L, negPartE d W.n W.s μ (Pair.frequency d L k)) /
            (torusSites d L : ℝ)) * (∑ x : Sites d L, (ψ x) ^ 2) +
          ρ * ∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
            (R / (t : ℝ)) ^ 2 * ∑ x : Sites d L,
              let y := x + Pi.single a (t : ZMod L)
              ((ψ y - ψ x) ^ 2 +
                (1 / 6 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) *
                  (∑ b : Fin 3, (blochVec (ξ y) b - blochVec (ξ x) b) ^ 2) +
                (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) *
                  (∑ k ∈ K, (θ k y - θ k x) ^ 2)) := by
  intro M ρ
  obtain ⟨p, hpΩ, hpχ, htrace, hpair⟩ :=
    exists_patchedSea_pair (fermiModes_isRealProjKernel d L W μ)
      (torusSeaR_diag d L M) K Ω ξ hξ ψ θ hsupp hψ hθ hvar
  refine ⟨p, hpΩ, hpχ, htrace, ?_⟩
  have hqbar_le : p.qbar W R Finset.univ ≤ p.q W R Finset.univ :=
    (p.qbar_bounds W R Finset.univ).2
  have hq_le : p.q W R Finset.univ ≤
      (∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
        (R / (t : ℝ)) ^ 2 * (2 * (ρ - torusSeaR d L M 0 (Pi.single a (t : ZMod L))))) *
          (∑ x : Sites d L, (ψ x) ^ 2) +
        ρ * ∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
          (R / (t : ℝ)) ^ 2 * ∑ x : Sites d L,
            let y := x + Pi.single a (t : ZMod L)
            ((ψ y - ψ x) ^ 2 +
              (1 / 6 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) *
                (∑ b : Fin 3, (blochVec (ξ y) b - blochVec (ξ x) b) ^ 2) +
              (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (∑ k ∈ K, (θ k y - θ k x) ^ 2)) := by
    unfold Pair.q
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← scaleAvg_mul_const, ← scaleAvg_const_mul, ← scaleAvg_add_distrib]
    refine scaleAvg_mono_le W.n W.s fun t => ?_
    unfold Pair.shifted
    have hsum_x := sum_shifted_le ψ
      (fun x : Sites d L =>
        let y := x + Pi.single a (t : ZMod L)
        (ψ y - ψ x) ^ 2 +
          (1 / 6 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) *
            (∑ b : Fin 3, (blochVec (ξ y) b - blochVec (ξ x) b) ^ 2) +
          (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (∑ k ∈ K, (θ k y - θ k x) ^ 2))
      (fun x : Sites d L =>
        if x + Pi.single a (t : ZMod L) ∈ (Finset.univ : Finset (Sites d L)) then
          ∑ m : Orb d L, sq2 (p.deltaColumn x (x + Pi.single a (t : ZMod L)) m)
        else 0)
      (ρ - torusSeaR d L M 0 (Pi.single a (t : ZMod L))) ρ (Pi.single a (t : ZMod L))
      (fun x => by
        rw [ite_eq_left (Finset.mem_univ _)]
        have hxy : torusSeaR d L M x (x + Pi.single a (t : ZMod L)) =
            torusSeaR d L M 0 (Pi.single a (t : ZMod L)) := by
          have h1 := torusSeaR_translate d L M 0 (Pi.single a (t : ZMod L)) x
          simpa only [zero_add, add_comm (Pi.single a (t : ZMod L)) x] using h1
        have hbd := hpair x (x + Pi.single a (t : ZMod L))
        rwa [hxy] at hbd)
    have hm := mul_le_mul_of_nonneg_left hsum_x (sq_nonneg (R / (t : ℝ)))
    rw [mul_add, ← mul_assoc ((R / (t : ℝ)) ^ 2), mul_left_comm ((R / (t : ℝ)) ^ 2) ρ] at hm
    exact hm
  have hbulk := torusSeaR_fermiModes_bulk d L W R μ
  dsimp only [M, ρ] at hbulk ⊢
  rw [htrace Finset.univ]
  have hsub_le : p.qbar W R Finset.univ - R ^ 2 * μ * (ρ * ∑ x : Sites d L, (ψ x) ^ 2) ≤
      p.q W R Finset.univ - R ^ 2 * μ * (ρ * ∑ x : Sites d L, (ψ x) ^ 2) :=
    sub_le_sub_right hqbar_le _
  refine hsub_le.trans ((sub_le_sub_right hq_le _).trans (le_of_eq ?_))
  rw [add_sub_right_comm]
  congr 1
  calc (∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
        (R / (t : ℝ)) ^ 2 * (2 * (ρ - torusSeaR d L M 0 (Pi.single a (t : ZMod L))))) *
          (∑ x : Sites d L, (ψ x) ^ 2) -
        R ^ 2 * μ * (ρ * ∑ x : Sites d L, (ψ x) ^ 2)
      = ((∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
          (R / (t : ℝ)) ^ 2 * (2 * (ρ - torusSeaR d L M 0 (Pi.single a (t : ZMod L))))) -
            R ^ 2 * μ * ρ) * (∑ x : Sites d L, (ψ x) ^ 2) := by
        rw [← mul_assoc (R ^ 2 * μ) ρ, ← sub_mul]
    _ = -(R ^ 2 * (∑ k : Sites d L, negPartE d W.n W.s μ (Pair.frequency d L k)) /
          (torusSites d L : ℝ)) * (∑ x : Sites d L, (ψ x) ^ 2) := by
        rw [hbulk, neg_mul, neg_div]

/-- Nearest-neighbor Fermi-sea momentum set `{k ∈ Sites d L | ∑_a 2 R² (1 - cos(2π k_a / L)) < κ}`
of Section 13 (with `κ` in rescaled units `R⁻²`, so `multiW d 1 1 < κ / R²`). -/
def nnFermiModes (d : Dim) (L : ℕ) [NeZero L] (R κ : ℝ) : Finset (Sites d L) :=
  Finset.univ.filter fun k => R ^ 2 * multiW d 1 1 (Pair.frequency d L k) < κ

lemma nnFermiModes_neg (d : Dim) (L : ℕ) [NeZero L] (R κ : ℝ) :
    ∀ k ∈ nnFermiModes d L R κ, -k ∈ nnFermiModes d L R κ := by
  intro k hk
  simp only [nnFermiModes, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  rwa [frequency_neg, multiW_neg]

lemma nnFermiModes_isRealProjKernel (d : Dim) (L : ℕ) [NeZero L] (R κ : ℝ) :
    IsRealProjKernel (torusSeaR d L (nnFermiModes d L R κ)) :=
  torusSeaR_isRealProjKernel d L (nnFermiModes_neg d L R κ)

/-- For a prescribed family of spinors the price proof requires only
unit norms on the active patches and a difference bound there. In
particular the spinors may be conjugated lifts of the chosen directions. -/
theorem nn_sea_price_for_lift {d : Dim} {L : ℕ} [NeZero L] {ι : Type*}
    {R κ : ℝ} (hR : 0 < R) (K : Finset ι)
    (n : Sites d L → Fin 3 → ℝ)
    (ψ : Sites d L → ℝ) (θ : ι → Sites d L → ℝ)
    (hθ : ∀ x : Sites d L, ψ x ≠ 0 → ∑ k ∈ K, (θ k x) ^ 2 = 1)
    (χ : ι → Sites d L → Spinor)
    (hχ_unit : ∀ k ∈ K, ∀ z, ψ z * θ k z ≠ 0 → sq2 (χ k z) = 1)
    (hχ_lip : ∀ k ∈ K, ∀ u w, ψ u * θ k u ≠ 0 → ψ w * θ k w ≠ 0 →
      sq2 (χ k w - χ k u) ≤ (1 / 3 : ℝ) * ∑ b : Fin 3, (n w b - n u b) ^ 2) :
    let M := nnFermiModes d L R κ
    let G := torusSeaR d L M
    let ρ := (M.card : ℝ) / (torusSites d L : ℝ)
    (R ^ 2 * ∑ a : Fin d.toNat, ∑ x : Sites d L, ∑ k ∈ K, ∑ z : Sites d L,
        sq2 ((G (x + Pi.single a 1) z : ℂ) • seaModVec ψ θ χ k (x + Pi.single a 1) -
          (G x z : ℂ) • seaModVec ψ θ χ k x)) -
      κ * (ρ * ∑ x : Sites d L, (ψ x) ^ 2) ≤
      -((∑ k : Sites d L, max 0 (κ - R ^ 2 * multiW d 1 1 (Pair.frequency d L k))) /
          (torusSites d L : ℝ)) * (∑ x : Sites d L, (ψ x) ^ 2) +
        ρ * R ^ 2 * ∑ a : Fin d.toNat, ∑ x : Sites d L,
          let y := x + Pi.single a 1
          ((ψ y - ψ x) ^ 2 +
            (1 / 6 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (∑ b : Fin 3, (n y b - n x b) ^ 2) +
            (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (∑ k ∈ K, (θ k y - θ k x) ^ 2)) := by
  classical
  intro M G ρ
  have hG : IsRealProjKernel G := nnFermiModes_isRealProjKernel d L R κ
  have hdiag : ∀ z : Sites d L, G z z = ρ := torusSeaR_diag d L M
  let W₁ : Window :=
    { n := 1
      s := 1
      blocks := le_rfl
      first := le_rfl
      α := 1
      elliptic := zero_lt_one
      upper := le_rfl
      δ := 1 / 16
      threshold := by norm_num
      small := by norm_num }
  have hM_eq : M = fermiModes d L W₁ (κ / R ^ 2) := by
    ext k
    simp only [M, nnFermiModes, fermiModes, W₁, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [lt_div_iff₀ (pow_pos hR 2), mul_comm]
  have havg1 : ∀ φ : ℕ → ℝ, scaleAvg 1 1 φ = φ 1 := by
    intro φ
    unfold scaleAvg
    norm_num
  have hbulk1 : (R ^ 2 * ∑ a : Fin d.toNat, 2 * (ρ - G 0 (Pi.single a 1))) - κ * ρ =
      -(∑ k : Sites d L, max 0 (κ - R ^ 2 * multiW d 1 1 (Pair.frequency d L k))) /
        (torusSites d L : ℝ) := by
    have hb := torusSeaR_fermiModes_bulk d L W₁ R (κ / R ^ 2)
    dsimp only [W₁] at hb
    simp_rw [havg1, Nat.cast_one, div_one] at hb
    rw [← hM_eq, ← Finset.mul_sum, mul_div_cancel₀ κ (pow_ne_zero 2 hR.ne')] at hb
    have hneg_eq : R ^ 2 * (∑ k : Sites d L, negPartE d 1 1 (κ / R ^ 2) (Pair.frequency d L k)) =
        ∑ k : Sites d L, max 0 (κ - R ^ 2 * multiW d 1 1 (Pair.frequency d L k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold negPartE
      rw [mul_max_of_nonneg _ _ (sq_nonneg R), mul_zero, mul_sub,
        mul_div_cancel₀ κ (pow_ne_zero 2 hR.ne')]
    change (R ^ 2 * ∑ a : Fin d.toNat, 2 * (ρ - G 0 (Pi.single a (1 : ZMod L)))) - κ * ρ = _ at hb ⊢
    rw [hb, neg_mul, hneg_eq, neg_div]
  have hsum_le : (∑ a : Fin d.toNat, ∑ x : Sites d L, ∑ k ∈ K, ∑ z : Sites d L,
      sq2 ((G (x + Pi.single a 1) z : ℂ) • seaModVec ψ θ χ k (x + Pi.single a 1) -
        (G x z : ℂ) • seaModVec ψ θ χ k x)) ≤
      (∑ a : Fin d.toNat, 2 * (ρ - G 0 (Pi.single a 1))) * (∑ x : Sites d L, (ψ x) ^ 2) +
        ρ * ∑ a : Fin d.toNat, ∑ x : Sites d L,
          let y := x + Pi.single a 1
          ((ψ y - ψ x) ^ 2 +
            (1 / 6 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (∑ b : Fin 3, (n y b - n x b) ^ 2) +
            (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (∑ k ∈ K, (θ k y - θ k x) ^ 2)) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have hshift_psi : (∑ x : Sites d L, ((ψ x) ^ 2 + (ψ (x + Pi.single a 1)) ^ 2)) =
        2 * ∑ x : Sites d L, (ψ x) ^ 2 := by
      rw [Finset.sum_add_distrib]
      have heq : (∑ x : Sites d L, (ψ (x + Pi.single a 1)) ^ 2) = ∑ x : Sites d L, (ψ x) ^ 2 :=
        Fintype.sum_equiv (Equiv.addRight (Pi.single a 1)) _ _ (fun _ => rfl)
      rw [heq]
      ring
    calc (∑ x : Sites d L, ∑ k ∈ K, ∑ z : Sites d L,
          sq2 ((G (x + Pi.single a 1) z : ℂ) • seaModVec ψ θ χ k (x + Pi.single a 1) -
            (G x z : ℂ) • seaModVec ψ θ χ k x))
        ≤ ∑ x : Sites d L,
            (((ψ x) ^ 2 + (ψ (x + Pi.single a 1)) ^ 2) * (ρ - G 0 (Pi.single a 1)) +
              ρ * (let y := x + Pi.single a 1
                (ψ y - ψ x) ^ 2 +
                  (1 / 6 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (∑ b : Fin 3, (n y b - n x b) ^ 2) +
                  (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (∑ k ∈ K, (θ k y - θ k x) ^ 2))) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hxy : G x (x + Pi.single a 1) = G 0 (Pi.single a 1) := by
            have h1 := torusSeaR_translate d L M 0 (Pi.single a 1) x
            simpa only [zero_add, add_comm (Pi.single a 1) x] using h1
          have hbd := lattice_sea_modulated_bound K hG hdiag ψ θ χ n
            (show (0 : ℝ) ≤ 1 / 3 by norm_num) hθ hχ_unit hχ_lip x (x + Pi.single a 1)
          rw [hxy] at hbd
          exact hbd.trans (le_of_eq (by ring))
      _ = 2 * (ρ - G 0 (Pi.single a 1)) * (∑ x : Sites d L, (ψ x) ^ 2) +
            ρ * ∑ x : Sites d L,
              let y := x + Pi.single a 1
              ((ψ y - ψ x) ^ 2 +
                (1 / 6 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (∑ b : Fin 3, (n y b - n x b) ^ 2) +
                (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (∑ k ∈ K, (θ k y - θ k x) ^ 2)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hshift_psi]
          ring
  have hm := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg R)
  have hcomb : R ^ 2 * ((∑ a : Fin d.toNat, 2 * (ρ - G 0 (Pi.single a 1))) *
        (∑ x : Sites d L, (ψ x) ^ 2)) - κ * (ρ * ∑ x : Sites d L, (ψ x) ^ 2) =
      -((∑ k : Sites d L, max 0 (κ - R ^ 2 * multiW d 1 1 (Pair.frequency d L k))) /
          (torusSites d L : ℝ)) * (∑ x : Sites d L, (ψ x) ^ 2) := by
    calc R ^ 2 * ((∑ a : Fin d.toNat, 2 * (ρ - G 0 (Pi.single a 1))) *
          (∑ x : Sites d L, (ψ x) ^ 2)) - κ * (ρ * ∑ x : Sites d L, (ψ x) ^ 2)
        = ((R ^ 2 * ∑ a : Fin d.toNat, 2 * (ρ - G 0 (Pi.single a 1))) - κ * ρ) *
            (∑ x : Sites d L, (ψ x) ^ 2) := by ring
      _ = -((∑ k : Sites d L, max 0 (κ - R ^ 2 * multiW d 1 1 (Pair.frequency d L k))) /
            (torusSites d L : ℝ)) * (∑ x : Sites d L, (ψ x) ^ 2) := by
          rw [hbulk1, neg_div]
  linarith [hm, hcomb]

/-- Nearest-neighbor Section 13 Fermi-sea energy bound (`g:eq:seaprice`) on `(ℤ / Lℤ)^d`:
summing `R² ‖v_k(x + e_a) G(x + e_a, ·) - v_k(x) G(x, ·)‖²` over all patches `k ∈ K`, axes `a`,
and sites `x`, minus `κ` times the total sea occupation `ρ_R ∑_x ψ(x)²`, is bounded by the bulk
negative-energy sum plus the discrete gradient price in `∇ψ`, `ψ ∇n`, and `ψ ∇θ_k`. -/
theorem nn_sea_price_torus {d : Dim} {L : ℕ} [NeZero L] {ι : Type*}
    {R κ : ℝ} (hR : 0 < R) (K : Finset ι)
    (n : Sites d L → Fin 3 → ℝ)
    (hn : ∀ x : Sites d L, ∑ b : Fin 3, (n x b) ^ 2 = 1)
    (ψ : Sites d L → ℝ) (θ : ι → Sites d L → ℝ)
    (hθ : ∀ x : Sites d L, ψ x ≠ 0 → ∑ k ∈ K, (θ k x) ^ 2 = 1)
    (hvar : ∀ k ∈ K, ∀ x y : Sites d L, ψ x * θ k x ≠ 0 → ψ y * θ k y ≠ 0 →
      ∑ b : Fin 3, (n x b - n y b) ^ 2 ≤ 1) :
    let M := nnFermiModes d L R κ
    let G := torusSeaR d L M
    let ρ := (M.card : ℝ) / (torusSites d L : ℝ)
    ∃ χ : ι → Sites d L → Spinor,
      (∀ k ∈ K, ∀ x : Sites d L, ψ x * θ k x ≠ 0 → ∑ i : Fin 2, ‖χ k x i‖ ^ 2 = 1) ∧
      (∀ k ∈ K, ∀ x : Sites d L, ψ x * θ k x ≠ 0 → blochVec (χ k x) = n x) ∧
      (R ^ 2 * ∑ a : Fin d.toNat, ∑ x : Sites d L, ∑ k ∈ K, ∑ z : Sites d L,
          sq2 ((G (x + Pi.single a 1) z : ℂ) • seaModVec ψ θ χ k (x + Pi.single a 1) -
            (G x z : ℂ) • seaModVec ψ θ χ k x)) -
        κ * (ρ * ∑ x : Sites d L, (ψ x) ^ 2) ≤
        -((∑ k : Sites d L, max 0 (κ - R ^ 2 * multiW d 1 1 (Pair.frequency d L k))) /
            (torusSites d L : ℝ)) * (∑ x : Sites d L, (ψ x) ^ 2) +
          ρ * R ^ 2 * ∑ a : Fin d.toNat, ∑ x : Sites d L,
            let y := x + Pi.single a 1
            ((ψ y - ψ x) ^ 2 +
              (1 / 6 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (∑ b : Fin 3, (n y b - n x b) ^ 2) +
              (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (∑ k ∈ K, (θ k y - θ k x) ^ 2)) := by
  classical
  intro M G ρ
  have hlift : ∀ k : ι, ∃ χk : Sites d L → Spinor,
      k ∈ K →
        (∀ x : Sites d L, ψ x * θ k x ≠ 0 → sq2 (χk x) = 1) ∧
        (∀ x : Sites d L, ψ x * θ k x ≠ 0 → blochVec (χk x) = n x) ∧
        (∀ x y : Sites d L, ψ x * θ k x ≠ 0 → ψ y * θ k y ≠ 0 →
          sq2 (χk y - χk x) ≤ (1 / 3 : ℝ) * ∑ b : Fin 3, (n y b - n x b) ^ 2) := by
    intro k
    by_cases hk : k ∈ K
    · let S : Finset (Sites d L) := Finset.univ.filter fun x => ψ x * θ k x ≠ 0
      obtain ⟨χk, hunit, hbloch, _, hlip, _⟩ :=
        local_spinor_lift S n
          (fun x _ => hn x)
          (fun x hx y hy =>
            hvar k hk x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
      refine ⟨χk, fun _ => ⟨?_, ?_, ?_⟩⟩
      · intro x hx; exact hunit x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
      · intro x hx; exact hbloch x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
      · intro x y hx hy
        exact hlip y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
          x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
    · exact ⟨fun _ => ![1, 0], fun h => (hk h).elim⟩
  choose χ hχ_props using hlift
  have hχ_unit : ∀ k ∈ K, ∀ z : Sites d L, ψ z * θ k z ≠ 0 → sq2 (χ k z) = 1 :=
    fun k hk => (hχ_props k hk).1
  have hχ_bloch : ∀ k ∈ K, ∀ z : Sites d L, ψ z * θ k z ≠ 0 → blochVec (χ k z) = n z :=
    fun k hk => (hχ_props k hk).2.1
  have hχ_lip : ∀ k ∈ K, ∀ u w : Sites d L, ψ u * θ k u ≠ 0 → ψ w * θ k w ≠ 0 →
      sq2 (χ k w - χ k u) ≤ (1 / 3 : ℝ) * ∑ b : Fin 3, (n w b - n u b) ^ 2 :=
    fun k hk => (hχ_props k hk).2.2
  refine ⟨χ, hχ_unit, hχ_bloch, ?_⟩
  exact nn_sea_price_for_lift (κ := κ) hR K n ψ θ hθ χ hχ_unit hχ_lip

/-! ## Section 6: Constant-sea agreement, telescoping steps, and the infinite-torus bulk limit -/

/-- Agreement of the patched Fermi sea with `Pair.periodicSea d L W μ χ₀` at any pair of sites
`(x, y)` where `ψ = 1`, a single partition function `θ k₀` equals `1`, and `χ k₀` equals `χ₀`. -/
theorem patchedSeaKernel_eq_periodicSea_at {d : Dim} {L : ℕ} [NeZero L] {ι : Type*} [DecidableEq ι]
    (W : Window) (μ : ℝ) (K : Finset ι) {k₀ : ι} (hk₀ : k₀ ∈ K)
    (ψ : Sites d L → ℝ) (θ : ι → Sites d L → ℝ) (χ : ι → Sites d L → Spinor)
    (χ₀ : Spinor) {x y : Sites d L}
    (hψx : ψ x = 1) (hψy : ψ y = 1)
    (hθ₀x : θ k₀ x = 1) (hθ₀y : θ k₀ y = 1)
    (hθx : ∑ k ∈ K, (θ k x) ^ 2 = 1)
    (hχx : χ k₀ x = χ₀) (hχy : χ k₀ y = χ₀)
    (i j : Fin 2) :
    patchedSeaKernel K (torusSeaR d L (fermiModes d L W μ)) (seaModVec ψ θ χ) (x, i) (y, j) =
      Pair.periodicSea d L W μ χ₀ (x, i) (y, j) := by
  have hzero_x : ∀ k ∈ K, k ≠ k₀ → θ k x = 0 := by
    intro k hk hne
    have hsplit := Finset.add_sum_erase K (fun m => (θ m x) ^ 2) hk₀
    rw [hθx, hθ₀x, one_pow] at hsplit
    have herase0 : ∑ m ∈ K.erase k₀, (θ m x) ^ 2 = 0 := by linarith
    have hle : (θ k x) ^ 2 ≤ ∑ m ∈ K.erase k₀, (θ m x) ^ 2 :=
      Finset.single_le_sum (f := fun m => (θ m x) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hne, hk⟩)
    nlinarith [sq_nonneg (θ k x)]
  rw [periodicSea_eq_torusSeaR]
  simp only [patchedSeaKernel, Matrix.of_apply]
  rw [Finset.sum_eq_single k₀]
  · simp [seaModVec, hψx, hψy, hθ₀x, hθ₀y, hχx, hχy, rankOneProj]
    ring
  · intro k hk hne
    simp [seaModVec, hzero_x k hk hne]
  · intro hmem; exact (hmem hk₀).elim

/-- Multi-step to nearest-neighbor telescoping bound for scalar functions on `Sites d L`. -/
lemma sq_telescoping_step {d : Dim} {L : ℕ} [NeZero L]
    (f : Sites d L → ℝ) (a : Fin d.toNat) (x : Sites d L) {t : ℕ} (ht : 1 ≤ t) :
    (f (x + Pi.single a (t : ZMod L)) - f x) ^ 2 / (t : ℝ) ^ 2 ≤
      (1 / (t : ℝ)) * ∑ j ∈ Finset.range t,
        (f (x + Pi.single a (((j + 1 : ℕ) : ZMod L))) -
          f (x + Pi.single a (j : ZMod L))) ^ 2 := by
  have htel : ∀ m : ℕ,
      f (x + Pi.single a (m : ZMod L)) - f x =
        ∑ j ∈ Finset.range m,
          (f (x + Pi.single a (((j + 1 : ℕ) : ZMod L))) -
            f (x + Pi.single a (j : ZMod L))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t)
    (fun j => f (x + Pi.single a (((j + 1 : ℕ) : ZMod L))) - f (x + Pi.single a (j : ZMod L)))
    (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hcs
  rw [← htel t] at hcs
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  rw [div_le_iff₀ (pow_pos ht_pos 2)]
  calc (f (x + Pi.single a (t : ZMod L)) - f x) ^ 2
      ≤ (∑ j ∈ Finset.range t,
          (f (x + Pi.single a (((j + 1 : ℕ) : ZMod L))) -
            f (x + Pi.single a (j : ZMod L))) ^ 2) * (t : ℝ) := hcs
    _ = (1 / (t : ℝ)) * (∑ j ∈ Finset.range t,
          (f (x + Pi.single a (((j + 1 : ℕ) : ZMod L))) -
            f (x + Pi.single a (j : ZMod L))) ^ 2) * (t : ℝ) ^ 2 := by
        field_simp [ht_pos.ne']

/-- Multi-step to nearest-neighbor telescoping bound for spinor fields on `Sites d L`. -/
lemma sq2_telescoping_step {d : Dim} {L : ℕ} [NeZero L]
    (F : Sites d L → Spinor) (a : Fin d.toNat) (x : Sites d L) {t : ℕ} (ht : 1 ≤ t) :
    sq2 (F (x + Pi.single a (t : ZMod L)) - F x) / (t : ℝ) ^ 2 ≤
      (1 / (t : ℝ)) * ∑ j ∈ Finset.range t,
        sq2 (F (x + Pi.single a (((j + 1 : ℕ) : ZMod L))) -
          F (x + Pi.single a (j : ZMod L))) := by
  have hre0 := sq_telescoping_step (fun z => (F z 0).re) a x ht
  have him0 := sq_telescoping_step (fun z => (F z 0).im) a x ht
  have hre1 := sq_telescoping_step (fun z => (F z 1).re) a x ht
  have him1 := sq_telescoping_step (fun z => (F z 1).im) a x ht
  have hrew : ∀ u v : Spinor,
      sq2 (u - v) =
        ((u 0).re - (v 0).re) ^ 2 + ((u 0).im - (v 0).im) ^ 2 +
          ((u 1).re - (v 1).re) ^ 2 + ((u 1).im - (v 1).im) ^ 2 := by
    intro u v
    simp only [sq2_eq_re_im, Pi.sub_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [hrew]
  simp_rw [hrew, Finset.sum_add_distrib]
  simp only [add_div, mul_add]
  linarith

private lemma torusChar_comm (d : Dim) (L : ℕ) [NeZero L] (k z : Sites d L) :
    torusChar d L k z = torusChar d L z k := by
  unfold torusChar
  refine Finset.prod_congr rfl fun a _ => ?_
  have hk : k a = (((k a).val : ℤ) : ZMod L) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hz : z a = (((z a).val : ℤ) : ZMod L) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hk, hz, AddChar.zmod_intCast, AddChar.zmod_intCast, Circle.coe_exp, Circle.coe_exp]
  congr 1
  push_cast
  ring

private lemma torMom_volume_eq (d : Dim) :
    (MeasureTheory.volume : MeasureTheory.Measure (HubbardTexture.TorMom d.toNat)) =
      MeasureTheory.Measure.pi
        (fun _ : Fin d.toNat => (AddCircle.haarAddCircle : MeasureTheory.Measure UnitAddCircle)) := by
  have hv : (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle) =
      AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  change MeasureTheory.Measure.pi
    (fun _ : Fin d.toNat => (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle)) = _
  rw [hv]

private lemma torMom_isProb (d : Dim) :
    MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (HubbardTexture.TorMom d.toNat)) := by
  rw [torMom_volume_eq]
  infer_instance

private lemma mFourier_integral_eq (d : Dim) (m : Fin d.toNat → ℤ) :
    (∫ p : HubbardTexture.TorMom d.toNat, (UnitAddTorus.mFourier m p : ℂ)) =
      if m = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp
    (UnitAddTorus.orthonormal_mFourier (d := Fin d.toNat))) 0 m
  simp only [MeasureTheory.ContinuousMap.inner_toLp, UnitAddTorus.mFourier_zero,
    ContinuousMap.one_apply, map_one, mul_one] at h
  rw [torMom_volume_eq]
  refine Eq.trans h ?_
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm, Ne.symm hm]

private def torusAvgC (d : Dim) (L : ℕ) (g : C(HubbardTexture.TorMom d.toNat, ℂ)) : ℂ :=
  if hL : L = 0 then 0
  else
    have : NeZero L := ⟨hL⟩
    (∑ k : Sites d L, g (Pair.frequency d L k)) / (torusSites d L : ℂ)

private lemma torusAvgC_sub_norm_le (d : Dim) {L : ℕ} (hL : L ≠ 0)
    (g₁ g₂ : C(HubbardTexture.TorMom d.toNat, ℂ)) :
    ‖torusAvgC d L g₁ - torusAvgC d L g₂‖ ≤ ‖g₁ - g₂‖ := by
  have : NeZero L := ⟨hL⟩
  have hN_pos : (0 : ℝ) < (torusSites d L : ℝ) := by
    unfold torusSites
    exact_mod_cast pow_pos (NeZero.pos L) d.toNat
  unfold torusAvgC
  rw [dite_eq_right hL, dite_eq_right hL, ← sub_div, ← Finset.sum_sub_distrib, norm_div,
    RCLike.norm_natCast]
  rw [div_le_iff₀ hN_pos]
  calc ‖∑ k : Sites d L, (g₁ (Pair.frequency d L k) - g₂ (Pair.frequency d L k))‖
      ≤ ∑ k : Sites d L, ‖(g₁ - g₂) (Pair.frequency d L k)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k : Sites d L, ‖g₁ - g₂‖ :=
        Finset.sum_le_sum fun k _ => (g₁ - g₂).norm_coe_le_norm _
    _ = ‖g₁ - g₂‖ * (torusSites d L : ℝ) := by
        simp [Sites, Site, torusSites, ZMod.card, mul_comm]

private lemma tendsto_torusAvgC (d : Dim) (g : C(HubbardTexture.TorMom d.toNat, ℂ)) :
    Filter.Tendsto (fun L : ℕ => torusAvgC d L g) Filter.atTop
      (nhds (∫ p : HubbardTexture.TorMom d.toNat, g p)) := by
  have := torMom_isProb d
  have hspan : ∀ h ∈ Submodule.span ℂ
      (Set.range (UnitAddTorus.mFourier (d := Fin d.toNat))),
      Filter.Tendsto (fun L : ℕ => torusAvgC d L h) Filter.atTop
        (nhds (∫ p : HubbardTexture.TorMom d.toNat, h p)) := by
    intro h hh
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨m, rfl⟩
      rw [mFourier_integral_eq]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (∑ a : Fin d.toNat, (m a).natAbs)] with L hL
      have hL0 : L ≠ 0 := by omega
      have : NeZero L := ⟨hL0⟩
      have hNC : (torusSites d L : ℂ) ≠ 0 := by
        unfold torusSites
        exact Nat.cast_ne_zero.mpr (pow_ne_zero _ hL0)
      simp only [torusAvgC, dite_eq_right hL0]
      have hsum : (∑ k : Sites d L, (UnitAddTorus.mFourier m (Pair.frequency d L k) : ℂ)) =
          if (fun a => (m a : ZMod L)) = 0 then (torusSites d L : ℂ) else 0 := by
        calc (∑ k : Sites d L, (UnitAddTorus.mFourier m (Pair.frequency d L k) : ℂ))
            = ∑ k : Sites d L, torusChar d L (fun a => (m a : ZMod L)) k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [mFourier_frequency_eq_torusChar, torusChar_comm]
          _ = if (fun a => (m a : ZMod L)) = 0 then (torusSites d L : ℂ) else 0 :=
              sum_torusChar d L _
      rw [hsum]
      by_cases hm : m = 0
      · subst hm
        have h0 : (fun a : Fin d.toNat => (((0 : Fin d.toNat → ℤ) a : ℤ) : ZMod L)) = 0 := by
          ext; simp
        rw [ite_eq_left (rfl : (0 : Fin d.toNat → ℤ) = 0), ite_eq_left h0, div_self hNC]
      · have hne : (fun a => (m a : ZMod L)) ≠ 0 := by
          have hex : ∃ a : Fin d.toNat, m a ≠ 0 := by
            by_contra hc; push Not at hc; exact hm (funext hc)
          obtain ⟨a, ha⟩ := hex
          intro hz
          have hza : (m a : ZMod L) = 0 := congrFun hz a
          obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (m a) L).mp hza
          have hlt_a : (m a).natAbs < L :=
            lt_of_le_of_lt
              (Finset.single_le_sum (f := fun b => (m b).natAbs)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
              hL
          have habs_lt : |(m a : ℤ)| < (L : ℤ) := by
            have h1 : ((m a).natAbs : ℤ) < (L : ℤ) := by exact_mod_cast hlt_a
            simpa [Int.natCast_natAbs] using h1
          have hq0 : q ≠ 0 := by
            rintro rfl; simp at hq; exact ha hq
          rcases abs_lt.mp habs_lt with ⟨hlo, hhi⟩
          rcases lt_trichotomy q 0 with hqneg | rfl | hqpos
          · have hqle : q ≤ -1 := by omega
            nlinarith
          · exact (hq0 rfl).elim
          · have hqge : 1 ≤ q := by omega
            nlinarith
        simp [hm, hne]
    · simp only [ContinuousMap.coe_zero, Pi.zero_apply, MeasureTheory.integral_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ne_atTop 0] with L hL
      simp [torusAvgC, hL]
    · intro f₁ f₂ _ _ hf₁ hf₂
      have hi₁ : MeasureTheory.Integrable (fun p => f₁ p) :=
        f₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi₂ : MeasureTheory.Integrable (fun p => f₂ p) :=
        f₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp only [ContinuousMap.coe_add, Pi.add_apply]
      rw [MeasureTheory.integral_add hi₁ hi₂]
      refine (hf₁.add hf₂).congr' ?_
      filter_upwards [Filter.eventually_ne_atTop 0] with L hL
      simp [torusAvgC, hL, Finset.sum_add_distrib, add_div]
    · intro c f₁ _ hf₁
      simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
        MeasureTheory.integral_const_mul]
      refine (hf₁.const_mul c).congr' ?_
      filter_upwards [Filter.eventually_ne_atTop 0] with L hL
      simp [torusAvgC, hL, ← Finset.mul_sum, mul_div_assoc]
  have hdense : Dense ((Submodule.span ℂ
      (Set.range (UnitAddTorus.mFourier (d := Fin d.toNat))) :
      Submodule ℂ C(HubbardTexture.TorMom d.toNat, ℂ)) :
      Set C(HubbardTexture.TorMom d.toNat, ℂ)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (UnitAddTorus.span_mFourier_closure_eq_top (d := Fin d.toNat))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g₀, hg₀_mem, hg₀_dist⟩ := hdense.exists_dist_lt g (by positivity : 0 < ε / 3)
  rw [dist_eq_norm] at hg₀_dist
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hspan g₀ hg₀_mem)) (ε / 3) (by positivity)
  refine ⟨max N 1, fun L hL => ?_⟩
  have hLN : N ≤ L := (le_max_left N 1).trans hL
  have hL1 : 1 ≤ L := (le_max_right N 1).trans hL
  have hL0 : L ≠ 0 := by omega
  have h1 : ‖torusAvgC d L g - torusAvgC d L g₀‖ ≤ ‖g - g₀‖ :=
    torusAvgC_sub_norm_le d hL0 g g₀
  have h2 : dist (torusAvgC d L g₀) (∫ p, g₀ p) < ε / 3 := hN L hLN
  rw [dist_eq_norm] at h2 ⊢
  have hi_g : MeasureTheory.Integrable (fun p => g p) :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_g₀ : MeasureTheory.Integrable (fun p => g₀ p) :=
    g₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h3 : ‖(∫ p, g₀ p) - (∫ p, g p)‖ ≤ ‖g - g₀‖ := by
    rw [← MeasureTheory.integral_sub hi_g₀ hi_g]
    have hbd := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := (MeasureTheory.volume : MeasureTheory.Measure (HubbardTexture.TorMom d.toNat)))
      (C := ‖g - g₀‖)
      (Filter.Eventually.of_forall fun p =>
        (norm_sub_rev (g₀ p) (g p)).trans_le ((g - g₀).norm_coe_le_norm p))
    simpa using hbd
  calc ‖torusAvgC d L g - ∫ p, g p‖
      = ‖(torusAvgC d L g - torusAvgC d L g₀) +
          (torusAvgC d L g₀ - ∫ p, g₀ p) +
          ((∫ p, g₀ p) - ∫ p, g p)‖ := by congr 1; ring
    _ ≤ ‖torusAvgC d L g - torusAvgC d L g₀‖ +
          ‖torusAvgC d L g₀ - ∫ p, g₀ p‖ +
          ‖(∫ p, g₀ p) - ∫ p, g p‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by linarith

/-- Riemann-sum convergence on `TorMom d.toNat`: for every continuous `f : TorMom d.toNat → ℝ` and
every sequence `L n → ∞` of positive torus side lengths, the discrete average over `Pair.frequency`
converges to the Haar integral `∫ p, f p`. -/
theorem tendsto_torus_riemann_sum (d : Dim) {f : HubbardTexture.TorMom d.toNat → ℝ}
    (hf : Continuous f) (L : ℕ → ℕ) [∀ n, NeZero (L n)]
    (hL : Filter.Tendsto L Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n : ℕ =>
        (∑ k : Sites d (L n), f (Pair.frequency d (L n) k)) / (torusSites d (L n) : ℝ))
      Filter.atTop
      (nhds (∫ p : HubbardTexture.TorMom d.toNat, f p)) := by
  let g : C(HubbardTexture.TorMom d.toNat, ℂ) :=
    ⟨fun p => (f p : ℂ), Complex.continuous_ofReal.comp hf⟩
  have hconv := (Complex.continuous_re.continuousAt.tendsto.comp (tendsto_torusAvgC d g)).comp hL
  have hint_re : (∫ p : HubbardTexture.TorMom d.toNat, g p).re =
      ∫ p : HubbardTexture.TorMom d.toNat, f p := by
    change (∫ p : HubbardTexture.TorMom d.toNat, (f p : ℂ)).re = _
    rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [Function.comp_def] at hconv
  rw [← hint_re]
  refine hconv.congr fun n => ?_
  have hLn : L n ≠ 0 := NeZero.ne (L n)
  simp only [Function.comp_apply, torusAvgC, dite_eq_right hLn, g, ContinuousMap.coe_mk]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Large-torus convergence of the balanced finite-torus sea bulk energy density in
`sea_price_pair` to `exchangeDensity d.toNat / R ^ d.toNat` (`a / R^d` per site). -/
theorem tendsto_torus_sea_bulk (d : Dim) (W : Window) {R μ : ℝ}
    (hb : balanced d R μ W.n W.s) (L : ℕ → ℕ) [∀ n, NeZero (L n)]
    (hL : Filter.Tendsto L Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n : ℕ =>
        R ^ 2 * (∑ k : Sites d (L n), negPartE d W.n W.s μ (Pair.frequency d (L n) k)) /
          (torusSites d (L n) : ℝ))
      Filter.atTop
      (nhds (exchangeDensity d.toNat / R ^ d.toNat)) := by
  have hcont : Continuous (negPartE d W.n W.s μ) := by
    unfold negPartE
    exact continuous_const.max (continuous_const.sub (multiW_continuous d W.n W.s))
  have hriem := (tendsto_torus_riemann_sum d hcont L hL).const_mul (R ^ 2)
  rw [hb] at hriem
  refine hriem.congr fun n => ?_
  ring

end WeakExchange
