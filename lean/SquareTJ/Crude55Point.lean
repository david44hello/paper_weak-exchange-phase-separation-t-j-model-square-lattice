-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55Labels
public import WeakExchange.TextureMatrix
import all HubbardDoping.Spin.Angle
import Mathlib

/-!
# The pointwise estimate in Lemma 5.4 (`SquareTJ.Crude55Point`)

For one label, the error `ϑ(|N|) ⟨χ, ξ⟩ Φ - ξ ⊗ ⟨χ| Φ` is bounded by the expectation of
`(1 + |N|²) / 2 - N·σ_s` in `Φ`. The direction `χ` of the single cell drops out.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Crude55

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open WeakExchange
open scoped BigOperators Matrix ComplexConjugate

/-- The squared norm of a vector in `ℂ²`. -/
def nsqv (v : Fin 2 → ℂ) : ℝ := ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2

/-- The component of `v` on `χ`. -/
def comp (χ v : Fin 2 → ℂ) : ℂ := conj (χ 0) * v 0 + conj (χ 1) * v 1

/-- The product of the two Bloch vectors. -/
def dotn (χ v : Fin 2 → ℂ) : ℝ := ∑ a : Fin 3, nvec χ a * nvec v a

lemma nsqv_nonneg (v : Fin 2 → ℂ) : 0 ≤ nsqv v := by unfold nsqv; positivity

lemma normsq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

lemma comp_perp_sq (χ v : Fin 2 → ℂ) (h : ip χ χ = 1) :
    ‖comp (perp χ) v‖ ^ 2 = 1 / 2 * (nsqv v - dotn χ v) := by
  obtain ⟨a0, a1, a2⟩ := nvec_formula χ
  obtain ⟨b0, b1, b2⟩ := nvec_formula v
  have u := unit_formula χ h
  unfold comp nsqv dotn
  rw [Fin.sum_univ_three, a0, a1, a2, b0, b1, b2]
  simp only [normsq_re_im, perp, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, map_neg,
    Complex.conj_conj, Complex.neg_re, Complex.neg_im]
  linear_combination (1 / 2 * ((v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2)) * u

lemma comp_sq (χ v : Fin 2 → ℂ) (h : ip χ χ = 1) :
    ‖comp χ v‖ ^ 2 = 1 / 2 * (nsqv v + dotn χ v) := by
  obtain ⟨a0, a1, a2⟩ := nvec_formula χ
  obtain ⟨b0, b1, b2⟩ := nvec_formula v
  have u := unit_formula χ h
  unfold comp nsqv dotn
  rw [Fin.sum_univ_three, a0, a1, a2, b0, b1, b2]
  simp only [normsq_re_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  linear_combination (1 / 2 * ((v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2)) * u

lemma unit_nsqv {χ : Fin 2 → ℂ} (h : ip χ χ = 1) : nsqv χ = 1 := by
  have u := unit_formula χ h
  unfold nsqv
  rw [normsq_re_im, normsq_re_im]
  linarith

lemma dotn_bounds (χ v : Fin 2 → ℂ) (h : ip χ χ = 1) :
    -nsqv v ≤ dotn χ v ∧ dotn χ v ≤ nsqv v := by
  have h1 := comp_perp_sq χ v h
  have h2 := comp_sq χ v h
  constructor
  · linarith [sq_nonneg ‖comp χ v‖]
  · linarith [sq_nonneg ‖comp (perp χ) v‖]

lemma comp_sq_le (χ v : Fin 2 → ℂ) (h : ip χ χ = 1) : ‖comp χ v‖ ^ 2 ≤ nsqv v := by
  rw [comp_sq χ v h]
  linarith [(dotn_bounds χ v h).2]

/-- The direction of the cell drops out. -/
lemma cross_eq (χ ξ v : Fin 2 → ℂ) (h : ip χ χ = 1) :
    ‖comp χ ξ * v 0 - ξ 0 * comp χ v‖ ^ 2 + ‖comp χ ξ * v 1 - ξ 1 * comp χ v‖ ^ 2 =
      ‖comp (perp ξ) v‖ ^ 2 := by
  have h0 : comp χ ξ * v 0 - ξ 0 * comp χ v = -(conj (χ 1) * comp (perp ξ) v) := by
    simp only [comp, perp, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, Complex.conj_conj]
    ring
  have h1 : comp χ ξ * v 1 - ξ 1 * comp χ v = conj (χ 0) * comp (perp ξ) v := by
    simp only [comp, perp, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, Complex.conj_conj]
    ring
  have hu := unit_nsqv h
  unfold nsqv at hu
  rw [h0, h1, norm_neg, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, mul_pow, mul_pow,
    ← add_mul, add_comm, hu, one_mul]

section Window
variable {ι : Type*} [Fintype ι]

/-- The window direction. -/
def winN (w : ι → ℝ) (χ : ι → Fin 2 → ℂ) : BlochDir := ∑ i, w i • blochDir (χ i)

lemma winN_apply (w : ι → ℝ) (χ : ι → Fin 2 → ℂ) (a : Fin 3) :
    winN w χ a = ∑ i, w i * nvec (χ i) a := by
  unfold winN
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

/-- The expectation of `(1 + |N|²) / 2 - N·σ` in a vector of `ℂ²`, written with the cells. -/
def winE (w : ι → ℝ) (χ : ι → Fin 2 → ℂ) (v : Fin 2 → ℂ) : ℝ :=
  2 * ∑ i, w i * ‖comp (perp (χ i)) v‖ ^ 2 - ∑ i, ∑ j, w i * w j * (angle (χ i) (χ j) * nsqv v)

lemma winE_eq {w : ι → ℝ} (hw1 : ∑ i, w i = 1) {χ : ι → Fin 2 → ℂ}
    (hχ : ∀ i, ip (χ i) (χ i) = 1) (v : Fin 2 → ℂ) :
    winE w χ v = 1 / 2 * (1 + ‖winN w χ‖ ^ 2) * nsqv v - ∑ a : Fin 3, winN w χ a * nvec v a := by
  have h1 : 2 * ∑ i, w i * ‖comp (perp (χ i)) v‖ ^ 2 =
      nsqv v - ∑ a : Fin 3, winN w χ a * nvec v a := by
    simp_rw [comp_perp_sq _ v (hχ _), winN_apply, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    have h2 : ∀ i, 2 * (w i * (1 / 2 * (nsqv v - dotn (χ i) v))) =
        nsqv v * w i - ∑ a : Fin 3, w i * nvec (χ i) a * nvec v a := by
      intro i
      unfold dotn
      rw [show 2 * (w i * (1 / 2 * (nsqv v - ∑ a : Fin 3, nvec (χ i) a * nvec v a))) =
        nsqv v * w i - w i * ∑ a : Fin 3, nvec (χ i) a * nvec v a by ring, Finset.mul_sum]
      simp only [mul_assoc]
    simp_rw [h2]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, mul_one]
  have h2 : ‖winN w χ‖ ^ 2 = ∑ i, ∑ j, w i * w j * ∑ a : Fin 3, nvec (χ i) a * nvec (χ j) a := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, winN_apply, sq, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
  have h3 : ∑ i, ∑ j, w i * w j * (angle (χ i) (χ j) * nsqv v) =
      1 / 2 * (1 - ‖winN w χ‖ ^ 2) * nsqv v := by
    have h4 : ∀ i j, w i * w j * (angle (χ i) (χ j) * nsqv v) =
        1 / 2 * nsqv v * (w i * w j) -
          1 / 2 * nsqv v * (w i * w j * ∑ a : Fin 3, nvec (χ i) a * nvec (χ j) a) := by
      intro i j
      rw [angle_eq_nvec _ _ (hχ i) (hχ j)]
      ring
    simp_rw [h4, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1]
    rw [← h2]
    simp only [mul_one, hw1]
    ring
  unfold winE
  rw [h1, h3]
  ring

/-- **The pointwise estimate in `ℂ²`.** -/
theorem point_le {w : ι → ℝ} (hw1 : ∑ i, w i = 1) {χ : ι → Fin 2 → ℂ}
    (hχ : ∀ i, ip (χ i) (χ i) = 1) (χ₀ : Fin 2 → ℂ) (hχ₀ : ip χ₀ χ₀ = 1) (v : Fin 2 → ℂ) :
    let N := winN w χ
    let ξ := canonicalDirSpinor N
    let θ : ℂ := (textureCutoff ‖N‖ : ℝ)
    ‖θ * comp χ₀ ξ * v 0 - ξ 0 * comp χ₀ v‖ ^ 2 +
        ‖θ * comp χ₀ ξ * v 1 - ξ 1 * comp χ₀ v‖ ^ 2 ≤ 128 * winE w χ v := by
  intro N ξ θ
  have hξu : ip ξ ξ = 1 := by
    have h := canonicalDirSpinor_unit N
    have h2 : ip ξ ξ = ((∑ i : Fin 2, ‖ξ i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
        Complex.conj_mul']
      push_cast
      ring
    rw [h2, h, Complex.ofReal_one]
  have hE := winE_eq hw1 hχ v
  set β := nsqv v
  have hβ : 0 ≤ β := nsqv_nonneg v
  set r := ‖N‖
  have hr : 0 ≤ r := norm_nonneg N
  -- the crude bound
  have hcrude : ‖θ * comp χ₀ ξ * v 0 - ξ 0 * comp χ₀ v‖ ^ 2 +
      ‖θ * comp χ₀ ξ * v 1 - ξ 1 * comp χ₀ v‖ ^ 2 ≤ 4 * β := by
    have hθ : ‖θ‖ ≤ 1 := by
      change ‖((textureCutoff ‖N‖ : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_of_nonneg (textureCutoff_nonneg _)]
      exact textureCutoff_le_one _
    have hc : ‖comp χ₀ ξ‖ ^ 2 ≤ 1 := (comp_sq_le χ₀ ξ hχ₀).trans (unit_nsqv hξu).le
    have hd : ‖comp χ₀ v‖ ^ 2 ≤ β := comp_sq_le χ₀ v hχ₀
    have hξ1 : ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 = 1 := unit_nsqv hξu
    have hθc : ‖θ * comp χ₀ ξ‖ ^ 2 ≤ 1 := by
      rw [norm_mul, mul_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hθ)).trans hc
    have hterm : ∀ j : Fin 2, ‖θ * comp χ₀ ξ * v j - ξ j * comp χ₀ v‖ ^ 2 ≤
        2 * ‖v j‖ ^ 2 + 2 * (‖ξ j‖ ^ 2 * β) := by
      intro j
      have h1 := norm_sub_le (θ * comp χ₀ ξ * v j) (ξ j * comp χ₀ v)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : ‖θ * comp χ₀ ξ * v j‖ ^ 2 ≤ ‖v j‖ ^ 2 := by
        rw [norm_mul, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) hθc
      have h4 : ‖ξ j * comp χ₀ v‖ ^ 2 ≤ ‖ξ j‖ ^ 2 * β := by
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)
      nlinarith [sq_nonneg (‖θ * comp χ₀ ξ * v j‖ - ‖ξ j * comp χ₀ v‖)]
    have hsum := add_le_add (hterm 0) (hterm 1)
    have h5 : 2 * ‖v 0‖ ^ 2 + 2 * (‖ξ 0‖ ^ 2 * β) + (2 * ‖v 1‖ ^ 2 + 2 * (‖ξ 1‖ ^ 2 * β)) =
        2 * β + 2 * ((‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2) * β) := by
      change _ = 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) + _
      ring
    rw [h5, hξ1] at hsum
    linarith
  by_cases hN : N = 0
  · have h1 : winE w χ v = 1 / 2 * β := by
      have h0 : winN w χ = 0 := hN
      have hr00 : r = 0 := by
        change ‖N‖ = 0
        rw [hN, norm_zero]
      rw [hE, h0, hr00]
      simp
    rw [h1]
    linarith
  · have hdir : ∑ a : Fin 3, N a * nvec v a = r * dotn ξ v := by
      have hb := blochDir_canonicalDirSpinor hN
      have hr0 : r ≠ 0 := norm_ne_zero_iff.mpr hN
      unfold dotn
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have ha : nvec ξ a = r⁻¹ * N a := by
        have h := congrArg (fun u : BlochDir => u a) hb
        exact h
      rw [ha]
      field_simp
    have hbd := dotn_bounds ξ v hξu
    have hE' : winE w χ v = 1 / 2 * (1 + r ^ 2) * β - r * dotn ξ v := by
      rw [hE]
      change _ - ∑ a : Fin 3, N a * nvec v a = _
      rw [hdir]
    by_cases h34 : 3 / 4 ≤ r
    · have hθ1 : θ = 1 := by
        change ((textureCutoff ‖N‖ : ℝ) : ℂ) = 1
        rw [textureCutoff_eq_one h34, Complex.ofReal_one]
      rw [hθ1, one_mul, cross_eq χ₀ ξ v hχ₀, comp_perp_sq ξ v hξu, hE']
      have h1 : 0 ≤ β - dotn ξ v := by linarith [hbd.2]
      have h2 : r * (β - dotn ξ v) ≤ 1 / 2 * (1 + r ^ 2) * β - r * dotn ξ v := by
        nlinarith [mul_nonneg (sq_nonneg (1 - r)) hβ]
      have h3 : 3 / 4 * (β - dotn ξ v) ≤ r * (β - dotn ξ v) :=
        mul_le_mul_of_nonneg_right h34 h1
      change 1 / 2 * (β - dotn ξ v) ≤ _
      linarith
    · have h1 : 1 / 32 * β ≤ winE w χ v := by
        rw [hE']
        have h2 : r * dotn ξ v ≤ r * β := mul_le_mul_of_nonneg_left hbd.2 hr
        have h3 : 1 / 16 ≤ (1 - r) ^ 2 := by nlinarith [not_le.mp h34]
        nlinarith [mul_le_mul_of_nonneg_right h3 hβ]
      linarith

end Window

/-! ### Sum over the configurations -/

section Sites
variable {V : Type} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι]

/-- The two components of a vector for the spin at `s`. -/
def atSite (s : V) (Φ : Cfg V → ℂ) (τ : Cfg V) : Fin 2 → ℂ := fun j => Φ (Function.update τ s j)

lemma oppW_eq (s : V) (χ : Fin 2 → ℂ) (Φ : Cfg V → ℂ) :
    oppW s χ Φ = ∑ τ : Cfg V, if τ s = 0 then ‖comp (perp χ) (atSite s Φ τ)‖ ^ 2 else 0 := by
  unfold oppW
  rw [partNorm_site]
  rfl

lemma sqn_eq (s : V) (Φ : Cfg V → ℂ) :
    sqn Φ = ∑ τ : Cfg V, if τ s = 0 then nsqv (atSite s Φ τ) else 0 := by
  unfold sqn
  rw [sum_site_split s fun σ => ‖Φ σ‖ ^ 2]
  rfl

/-- The expectation of `(1 + |N|²) / 2 - N·σ_s` in `Φ`. -/
def labelE (s : V) (w : ι → ℝ) (χ : ι → Fin 2 → ℂ) (Φ : Cfg V → ℂ) : ℝ :=
  2 * ∑ i, w i * oppW s (χ i) Φ - ∑ i, ∑ j, w i * w j * (angle (χ i) (χ j) * sqn Φ)

lemma labelE_eq (s : V) (w : ι → ℝ) (χ : ι → Fin 2 → ℂ) (Φ : Cfg V → ℂ) :
    labelE s w χ Φ = ∑ τ : Cfg V, if τ s = 0 then winE w χ (atSite s Φ τ) else 0 := by
  unfold labelE
  simp_rw [oppW_eq, sqn_eq s Φ, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∑ i, ∑ j, ∑ τ : Cfg V, w i * w j * (angle (χ i) (χ j) *
        (if τ s = 0 then nsqv (atSite s Φ τ) else 0)) =
      ∑ τ : Cfg V, ∑ i, ∑ j, w i * w j * (angle (χ i) (χ j) *
        (if τ s = 0 then nsqv (atSite s Φ τ) else 0)) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    exact Finset.sum_comm
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  unfold winE
  split_ifs
  · rw [Finset.mul_sum]
  · simp

/-- **The pointwise estimate**, summed over all configurations. -/
theorem labelE_ge (s : V) {w : ι → ℝ} (hw1 : ∑ i, w i = 1) {χ : ι → Fin 2 → ℂ}
    (hχ : ∀ i, ip (χ i) (χ i) = 1) (χ₀ : Fin 2 → ℂ) (hχ₀ : ip χ₀ χ₀ = 1) (Φ : Cfg V → ℂ) :
    let N := winN w χ
    let ξ := canonicalDirSpinor N
    ∑ τ : Cfg V, ‖((textureCutoff ‖N‖ : ℝ) : ℂ) * comp χ₀ ξ * Φ τ -
      ξ (τ s) * comp χ₀ (atSite s Φ τ)‖ ^ 2 ≤ 128 * labelE s w χ Φ := by
  intro N ξ
  rw [labelE_eq, Finset.mul_sum, sum_site_split s fun τ =>
    ‖((textureCutoff ‖N‖ : ℝ) : ℂ) * comp χ₀ ξ * Φ τ - ξ (τ s) * comp χ₀ (atSite s Φ τ)‖ ^ 2]
  refine Finset.sum_le_sum fun τ _ => ?_
  split_ifs
  · have hup : ∀ j : Fin 2, atSite s Φ (Function.update τ s j) = atSite s Φ τ := by
      intro j
      funext k
      unfold atSite
      rw [Function.update_idem]
    rw [hup, hup, Function.update_self, Function.update_self]
    exact point_le hw1 hχ χ₀ hχ₀ (atSite s Φ τ)
  · simp

end Sites

end SquareTJ.Crude55
