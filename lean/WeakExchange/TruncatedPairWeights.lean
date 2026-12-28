-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TruncatedPairCollar
public import WeakExchange.GluePriceWeights
import Mathlib

/-!
# Section 15.3 interior cutoff `qbar` inequality and concrete collar datum

Develops two analytical and algebraic pillars of Section 15.3 on `(ℤ / Lℤ)^d`:
1. **Interior `qbar` / `excess` cutoff differential inequality (Equation (15.1))**:
   proves the sharp trigonometric and spinor-projection bound for `(truncateKeep p (cos ∘ ϑ)).bondForm`
   directly on `p.F` and `p.qbar` (retaining `p.Ω ∩ I` and `p.χ` everywhere on `I`),
   yielding
   `(truncateKeep p (cos ∘ ϑ)).excess W R μ I - p.excess W R μ I`
   `≤ -(W.α / 2) * interiorSinSqQ p W R I ϑ + 2 * interiorGradThetaCost p W R I ϑ`
   `  + R² μ ∑_{x ∈ I} sin²(ϑ(x)) siteMass(p, x)`,
   together with the concrete cubic hot-boundary angle `interiorAngle` and cutoff `interiorCutoff`
   equal to `1` on `I ∩ away d (4 * R) Iᶜ` and `0` within distance `3 * R` of `S_hot`.
2. **Concrete Section 13.2 / 15.3 collar profiles and `CollarDatum` instantiation**:
   constructs the explicit collar weights `φ`, `ψ` (`0 ≤ φ`, `0 ≤ ψ`, `ψ = 0` on `I`,
   `φ² + ψ² ≤ 1`, `φ = 0` for `u ≥ 2 w`, `ψ = 1` for `u ≥ 4 w + 1`), shortest-arc spin
   turning field `ñ` and spinor field `ξ_E`, exterior support `Ω_E`, and patched Fermi-sea
   partition of unity with constant exterior patch `k₀ = none` on `u ≥ 4 w`, discharging every
   field of `CollarDatum` unconditionally.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace TruncatedPair

open HubbardCoexistence HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-! ## Section 1: Trigonometric and spinor cutoff inequalities for `qbar` (Equation (15.1)) -/

section CutoffInequality

/-- Clamp a real number to `[0, 1]`. -/
def clampUnit (u : ℝ) : ℝ :=
  min 1 (max 0 u)

lemma clampUnit_nonneg (u : ℝ) : 0 ≤ clampUnit u :=
  le_min zero_le_one (le_max_left 0 u)

lemma clampUnit_le_one (u : ℝ) : clampUnit u ≤ 1 :=
  min_le_left 1 (max 0 u)

lemma clampUnit_mem_Icc (u : ℝ) : clampUnit u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨clampUnit_nonneg u, clampUnit_le_one u⟩

lemma clampUnit_of_nonpos {u : ℝ} (hu : u ≤ 0) : clampUnit u = 0 := by
  unfold clampUnit
  rw [max_eq_left hu, min_eq_right zero_le_one]

lemma clampUnit_of_one_le {u : ℝ} (hu : 1 ≤ u) : clampUnit u = 1 := by
  unfold clampUnit
  rw [max_eq_right (zero_le_one.trans hu), min_eq_left hu]

lemma abs_clampUnit_sub_le (u v : ℝ) : |clampUnit u - clampUnit v| ≤ |u - v| := by
  have h1 : ∀ a b : ℝ, clampUnit a - clampUnit b ≤ |a - b| := by
    intro a b
    have hm : max 0 a ≤ max 0 b + |a - b| :=
      max_le (by linarith [le_max_left (0 : ℝ) b, abs_nonneg (a - b)])
        (by linarith [le_max_right (0 : ℝ) b, le_abs_self (a - b)])
    unfold clampUnit
    rcases le_total (1 : ℝ) (max 0 b) with hb | hb
    · rw [min_eq_left hb]
      linarith [min_le_left (1 : ℝ) (max 0 a), abs_nonneg (a - b)]
    · rw [min_eq_right hb]
      linarith [(min_le_right (1 : ℝ) (max 0 a)).trans hm]
  rw [abs_le]
  refine ⟨?_, h1 u v⟩
  have h2 := h1 v u
  rw [abs_sub_comm] at h2
  linarith

/-- Sharp cosine increment bound on `[0, π / 2]`: for `0 ≤ a ≤ b ≤ π / 2`,
`0 ≤ cos a - cos b ≤ sin b * (b - a)`. -/
lemma cos_sub_cos_le_sin_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2) :
    0 ≤ Real.cos a - Real.cos b ∧ Real.cos a - Real.cos b ≤ Real.sin b * (b - a) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hid : Real.cos a - Real.cos b =
      2 * Real.sin ((a + b) / 2) * Real.sin ((b - a) / 2) := by
    rw [Real.cos_sub_cos, show (a - b) / 2 = -((b - a) / 2) by ring, Real.sin_neg]
    ring
  have hs1_nn : 0 ≤ Real.sin ((a + b) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs1_le : Real.sin ((a + b) / 2) ≤ Real.sin b :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hb (by linarith)
  have hs2_nn : 0 ≤ Real.sin ((b - a) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs2_le : Real.sin ((b - a) / 2) ≤ (b - a) / 2 :=
    Real.sin_le (by linarith)
  have hsb_nn : 0 ≤ Real.sin b :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [hid]
  exact ⟨by positivity, by nlinarith⟩

/-- Core complex/spinor kinetic cutoff inequality of Lemma 14.1 / Equation (15.1):
when `0 ≤ ϑ_y ≤ ϑ_x ≤ π / 2`,
`‖cos(ϑ_y) v₁ - cos(ϑ_x) v₂‖² ≤ (1 - (1/2) sin²(ϑ_x)) ‖v₁ - v₂‖² + 2 (ϑ_x - ϑ_y)² ‖v₁‖²`. -/
theorem sq2_cos_sub_le_ordered {ϑ_x ϑ_y : ℝ}
    (hy0 : 0 ≤ ϑ_y) (hyx : ϑ_y ≤ ϑ_x) (hx1 : ϑ_x ≤ Real.pi / 2)
    (v₁ v₂ : Spinor) :
    sq2 ((Real.cos ϑ_y : ℂ) • v₁ - (Real.cos ϑ_x : ℂ) • v₂) ≤
      (1 - (1 / 2 : ℝ) * (Real.sin ϑ_x) ^ 2) * sq2 (v₁ - v₂) +
        2 * (ϑ_x - ϑ_y) ^ 2 * sq2 v₁ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set c : ℝ := Real.cos ϑ_x
  set s : ℝ := Real.sin ϑ_x
  set δ : ℝ := Real.cos ϑ_y - Real.cos ϑ_x
  set Δ : ℝ := ϑ_x - ϑ_y
  have hc_nn : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hx1⟩
  have hs_nn : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq ϑ_x
  obtain ⟨hδ_nn, hδ_le⟩ := cos_sub_cos_le_sin_mul hy0 hyx hx1
  have hδ_nn' : 0 ≤ δ := hδ_nn
  have hδ_le' : δ ≤ s * Δ := hδ_le
  have h1d : ∀ z₁ z₂ : ℂ,
      ‖(Real.cos ϑ_y : ℂ) * z₁ - (Real.cos ϑ_x : ℂ) * z₂‖ ^ 2 ≤
        (1 - (1 / 2 : ℝ) * s ^ 2) * ‖z₁ - z₂‖ ^ 2 + 2 * Δ ^ 2 * ‖z₁‖ ^ 2 := by
    intro z₁ z₂
    set u := z₁ - z₂
    have hrew : (Real.cos ϑ_y : ℂ) * z₁ - (Real.cos ϑ_x : ℂ) * z₂ =
        (c : ℂ) * u + (δ : ℂ) * z₁ := by
      dsimp only [c, δ, u]
      push_cast
      ring
    rw [hrew]
    have htri : ‖(c : ℂ) * u + (δ : ℂ) * z₁‖ ≤ c * ‖u‖ + δ * ‖z₁‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hc_nn, Real.norm_of_nonneg hδ_nn']
    have htri_sq : ‖(c : ℂ) * u + (δ : ℂ) * z₁‖ ^ 2 ≤ (c * ‖u‖ + δ * ‖z₁‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    refine htri_sq.trans ?_
    by_cases hs0 : s = 0
    · have hδ0 : δ = 0 := by
        have hle0 : δ ≤ 0 := by
          have h0 : s * Δ = 0 := by rw [hs0, zero_mul]
          linarith [hδ_le', h0]
        linarith [hδ_nn', hle0]
      have hc1 : c ^ 2 = 1 := by nlinarith
      rw [hs0, hδ0]
      nlinarith [sq_nonneg Δ, sq_nonneg ‖z₁‖]
    · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
      have hratio : δ / s ≤ Δ := (div_le_iff₀ hs_pos).mpr (by linarith [hδ_le'])
      have hratio_nn : 0 ≤ δ / s := div_nonneg hδ_nn' hs_pos.le
      have hratio_sq : (δ / s) ^ 2 ≤ Δ ^ 2 := by nlinarith
      have hδ_sq : δ ^ 2 ≤ s ^ 2 * Δ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hratio_sq (sq_nonneg s)
        have hcancel : s ^ 2 * (δ / s) ^ 2 = δ ^ 2 := by
          field_simp [hs_pos.ne']
        rwa [hcancel] at hm
      have hquad : 2 * c * δ * ‖u‖ * ‖z₁‖ ≤
          (1 / 2 : ℝ) * s ^ 2 * ‖u‖ ^ 2 + 2 * c ^ 2 * (δ / s) ^ 2 * ‖z₁‖ ^ 2 := by
        have hsq : 0 ≤ (s * ‖u‖ - 2 * c * (δ / s) * ‖z₁‖) ^ 2 := sq_nonneg _
        have hs_div : s * (δ / s) = δ := mul_div_cancel₀ δ hs_pos.ne'
        have hexp : (s * ‖u‖ - 2 * c * (δ / s) * ‖z₁‖) ^ 2 =
            s ^ 2 * ‖u‖ ^ 2 - 4 * c * δ * ‖u‖ * ‖z₁‖ +
              4 * c ^ 2 * (δ / s) ^ 2 * ‖z₁‖ ^ 2 := by
          calc (s * ‖u‖ - 2 * c * (δ / s) * ‖z₁‖) ^ 2
              = s ^ 2 * ‖u‖ ^ 2 - 4 * c * (s * (δ / s)) * ‖u‖ * ‖z₁‖ +
                  4 * c ^ 2 * (δ / s) ^ 2 * ‖z₁‖ ^ 2 := by ring
            _ = s ^ 2 * ‖u‖ ^ 2 - 4 * c * δ * ‖u‖ * ‖z₁‖ +
                  4 * c ^ 2 * (δ / s) ^ 2 * ‖z₁‖ ^ 2 := by rw [hs_div]
        linarith
      have h2c : 2 * c ^ 2 * (δ / s) ^ 2 + δ ^ 2 ≤ 2 * Δ ^ 2 := by
        have h1 : 2 * c ^ 2 * (δ / s) ^ 2 ≤ 2 * c ^ 2 * Δ ^ 2 :=
          mul_le_mul_of_nonneg_left hratio_sq (by positivity)
        nlinarith [hcs_sq, hδ_sq, sq_nonneg s, sq_nonneg Δ]
      have hcoef_z : (2 * c ^ 2 * (δ / s) ^ 2 + δ ^ 2) * ‖z₁‖ ^ 2 ≤ 2 * Δ ^ 2 * ‖z₁‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h2c (sq_nonneg ‖z₁‖)
      nlinarith [hcs_sq, hquad, hcoef_z]
  unfold sq2
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  linarith [h1d (v₁ 0) (v₂ 0), h1d (v₁ 1) (v₂ 1)]

/-- Symmetric two-site `bondForm` cutoff inequality for `truncateKeep p (cos ∘ ϑ)`:
holds for both `d = .d2` (thresholded) and `d = .d3` (projected) spin forms without losing `W.α`. -/
theorem bondForm_truncateKeep_cos_le {d : Dim} {L : ℕ} [NeZero L]
    (p : Pair d L) (W : Window)
    (ϑ : Sites d L → ℝ) (hϑ : ∀ z, ϑ z ∈ Set.Icc (0 : ℝ) (Real.pi / 2))
    (hu : ∀ z, Real.cos (ϑ z) ∈ Set.Icc (0 : ℝ) 1)
    (x y : Sites d L) (k : Orb d L) :
    p.bondForm W x y ((truncateKeep p (fun z => Real.cos (ϑ z)) hu).deltaColumn x y k) ≤
      (1 - (1 / 2 : ℝ) * max ((Real.sin (ϑ x)) ^ 2) ((Real.sin (ϑ y)) ^ 2)) *
        p.bondForm W x y (p.deltaColumn x y k) +
      2 * (ϑ x - ϑ y) ^ 2 *
        (if ϑ y ≤ ϑ x then sq2 (fun i => p.F (y, i) k)
         else sq2 (fun i => p.F (x, i) k)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let row (z : Sites d L) : Spinor := fun i => p.F (z, i) k
  have hlin_bound : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ)
      (hMc : ∀ w : Spinor, sq2 (M *ᵥ w) ≤ sq2 w),
      sq2 (M *ᵥ (truncateKeep p (fun z => Real.cos (ϑ z)) hu).deltaColumn x y k) ≤
        (1 - (1 / 2 : ℝ) * max ((Real.sin (ϑ x)) ^ 2) ((Real.sin (ϑ y)) ^ 2)) *
          sq2 (M *ᵥ p.deltaColumn x y k) +
        2 * (ϑ x - ϑ y) ^ 2 *
          (if ϑ y ≤ ϑ x then sq2 (row y) else sq2 (row x)) := by
    intro M hMc
    have hM_delta : M *ᵥ (truncateKeep p (fun z => Real.cos (ϑ z)) hu).deltaColumn x y k =
        (Real.cos (ϑ y) : ℂ) • (M *ᵥ row y) - (Real.cos (ϑ x) : ℂ) • (M *ᵥ row x) := by
      have heq : (truncateKeep p (fun z => Real.cos (ϑ z)) hu).deltaColumn x y k =
          (Real.cos (ϑ y) : ℂ) • row y - (Real.cos (ϑ x) : ℂ) • row x := by
        funext j
        simp [Pair.deltaColumn, truncateKeep_F_apply, row]
      rw [heq, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have hM_orig : M *ᵥ p.deltaColumn x y k = (M *ᵥ row y) - (M *ᵥ row x) := by
      have heq : p.deltaColumn x y k = row y - row x := rfl
      rw [heq, Matrix.mulVec_sub]
    rw [hM_delta, hM_orig]
    by_cases hyx : ϑ y ≤ ϑ x
    · simp only [hyx, ↓reduceIte]
      have hsin_le : Real.sin (ϑ y) ≤ Real.sin (ϑ x) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [(hϑ y).1]) (hϑ x).2 hyx
      have hsin_nn : 0 ≤ Real.sin (ϑ y) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (hϑ y).1 (by linarith [(hϑ y).2])
      have hmax : max ((Real.sin (ϑ x)) ^ 2) ((Real.sin (ϑ y)) ^ 2) = (Real.sin (ϑ x)) ^ 2 :=
        max_eq_left (pow_le_pow_left₀ hsin_nn hsin_le 2)
      rw [hmax]
      refine (sq2_cos_sub_le_ordered (hϑ y).1 hyx (hϑ x).2 (M *ᵥ row y) (M *ᵥ row x)).trans ?_
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hMc (row y)) (mul_nonneg zero_le_two (sq_nonneg _)))
    · simp only [hyx, ↓reduceIte]
      have hxy : ϑ x ≤ ϑ y := le_of_not_ge hyx
      have hsin_le : Real.sin (ϑ x) ≤ Real.sin (ϑ y) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [(hϑ x).1]) (hϑ y).2 hxy
      have hsin_nn : 0 ≤ Real.sin (ϑ x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (hϑ x).1 (by linarith [(hϑ x).2])
      have hmax : max ((Real.sin (ϑ x)) ^ 2) ((Real.sin (ϑ y)) ^ 2) = (Real.sin (ϑ y)) ^ 2 :=
        max_eq_right (pow_le_pow_left₀ hsin_nn hsin_le 2)
      rw [hmax]
      have hswap1 : sq2 ((Real.cos (ϑ y) : ℂ) • (M *ᵥ row y) -
          (Real.cos (ϑ x) : ℂ) • (M *ᵥ row x)) =
          sq2 ((Real.cos (ϑ x) : ℂ) • (M *ᵥ row x) -
            (Real.cos (ϑ y) : ℂ) • (M *ᵥ row y)) := by
        unfold sq2
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.sub_apply, norm_sub_rev]
      have hswap2 : sq2 ((M *ᵥ row y) - (M *ᵥ row x)) =
          sq2 ((M *ᵥ row x) - (M *ᵥ row y)) := by
        unfold sq2
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.sub_apply, norm_sub_rev]
      rw [hswap1, hswap2, show (ϑ x - ϑ y) ^ 2 = (ϑ y - ϑ x) ^ 2 by ring]
      refine (sq2_cos_sub_le_ordered (hϑ x).1 hxy (hϑ y).2 (M *ᵥ row x) (M *ᵥ row y)).trans ?_
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hMc (row x)) (mul_nonneg zero_le_two (sq_nonneg _)))
  have h1 := hlin_bound 1 (fun w => by simp)
  simp only [Matrix.one_mulVec] at h1
  have hx := hlin_bound (p.line x) (p.line_contracts x)
  have hy := hlin_bound (p.line y) (p.line_contracts y)
  have hα0 : 0 ≤ W.α := W.elliptic.le
  have hα1 : 0 ≤ (1 - W.α) / 2 := by linarith [W.upper]
  unfold Pair.bondForm
  split
  · exact h1
  · nlinarith [mul_le_mul_of_nonneg_left h1 hα0,
      mul_le_mul_of_nonneg_left hx hα1,
      mul_le_mul_of_nonneg_left hy hα1]

/-- Weighted interior multiscale difference energy `∫_I max(sin² ϑ(x), sin² ϑ(y)) dq_I`. -/
def interiorSinSqQ {d : Dim} {L : ℕ} [NeZero L]
    (p : Pair d L) (W : Window) (R : ℝ) (I : Region d L) (ϑ : Sites d L → ℝ) : ℝ :=
  ∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
    (R / (t : ℝ)) ^ 2 * ∑ x ∈ I,
      let y := x + Pi.single a (t : ZMod L)
      if y ∈ I then
        max ((Real.sin (ϑ x)) ^ 2) ((Real.sin (ϑ y)) ^ 2) *
          ∑ k : Orb d L, sq2 (p.deltaColumn x y k)
      else 0

/-- Shifted angle-gradient occupation cost `∫_I |∇_{R,s} ϑ|² ρ_Γ` in Equation (15.1),
charged to whichever endpoint has the smaller `ϑ`. -/
def interiorGradThetaCost {d : Dim} {L : ℕ} [NeZero L]
    (p : Pair d L) (W : Window) (R : ℝ) (I : Region d L) (ϑ : Sites d L → ℝ) : ℝ :=
  ∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
    (R / (t : ℝ)) ^ 2 * ∑ x ∈ I,
      let y := x + Pi.single a (t : ZMod L)
      if y ∈ I then
        (ϑ x - ϑ y) ^ 2 *
          (if ϑ y ≤ ϑ x then ∑ i : Fin 2, (p.Γ (y, i) (y, i)).re
           else ∑ i : Fin 2, (p.Γ (x, i) (x, i)).re)
      else 0

/-- **Equation (15.1) One-Body Interior Cutoff Excess Differential Inequality**:
for every `ϑ : Sites d L → [0, π/2]`, `u = cos ∘ ϑ`, region `I`, and `μ : ℝ` (no sign needed on `μ`!),
`(truncateKeep p u hu).excess W R μ I - p.excess W R μ I`
`≤ -(W.α / 2) * interiorSinSqQ p W R I ϑ + 2 * interiorGradThetaCost p W R I ϑ`
`  + R² μ ∑_{x ∈ I} sin²(ϑ(x)) siteMass(p, x)`. -/
theorem truncateKeep_cos_excess_sub_le {d : Dim} {L : ℕ} [NeZero L]
    (p : Pair d L) (W : Window) (R μ : ℝ) (I : Region d L)
    (ϑ : Sites d L → ℝ) (hϑ : ∀ z, ϑ z ∈ Set.Icc (0 : ℝ) (Real.pi / 2))
    (hu : ∀ z, Real.cos (ϑ z) ∈ Set.Icc (0 : ℝ) 1) :
    (truncateKeep p (fun z => Real.cos (ϑ z)) hu).excess W R μ I - p.excess W R μ I ≤
      -(W.α / 2) * interiorSinSqQ p W R I ϑ +
      2 * interiorGradThetaCost p W R I ϑ +
      R ^ 2 * μ * ∑ x ∈ I, (Real.sin (ϑ x)) ^ 2 * (∑ i : Fin 2, (p.Γ (x, i) (x, i)).re) := by
  let p' := truncateKeep p (fun z => Real.cos (ϑ z)) hu
  -- 1. Multiscale `qbar` difference bound
  have hqbar : p'.qbar W R I - p.qbar W R I ≤
      -(W.α / 2) * interiorSinSqQ p W R I ϑ + 2 * interiorGradThetaCost p W R I ϑ := by
    have hqbar_le : p'.qbar W R I ≤
        p.qbar W R I - (W.α / 2) * interiorSinSqQ p W R I ϑ +
          2 * interiorGradThetaCost p W R I ϑ := by
      unfold Pair.qbar interiorSinSqQ interiorGradThetaCost
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      have hneg : ∀ (c : ℝ) (f g : ℕ → ℝ),
          scaleAvg W.n W.s f - c * scaleAvg W.n W.s g =
            scaleAvg W.n W.s (fun t => f t - c * g t) := by
        intro c f g
        rw [sub_eq_add_neg, ← neg_mul, ← scaleAvg_const_mul, ← scaleAvg_add]
        congr 1
        funext t
        ring
      rw [hneg, ← scaleAvg_const_mul, ← scaleAvg_add]
      refine scaleAvg_mono_all W.n W.s fun t => ?_
      unfold Pair.shifted
      have hpull : (R / (t : ℝ)) ^ 2 * (∑ x ∈ I,
            if x + Pi.single a (t : ZMod L) ∈ I then
              ∑ k : Orb d L, p.bondForm W x (x + Pi.single a (t : ZMod L))
                (p.deltaColumn x (x + Pi.single a (t : ZMod L)) k)
            else 0) -
          W.α / 2 * ((R / (t : ℝ)) ^ 2 * ∑ x ∈ I,
            if x + Pi.single a (t : ZMod L) ∈ I then
              max ((Real.sin (ϑ x)) ^ 2) ((Real.sin (ϑ (x + Pi.single a (t : ZMod L)))) ^ 2) *
                ∑ k : Orb d L, sq2 (p.deltaColumn x (x + Pi.single a (t : ZMod L)) k)
            else 0) +
          2 * ((R / (t : ℝ)) ^ 2 * ∑ x ∈ I,
            if x + Pi.single a (t : ZMod L) ∈ I then
              (ϑ x - ϑ (x + Pi.single a (t : ZMod L))) ^ 2 *
                (if ϑ (x + Pi.single a (t : ZMod L)) ≤ ϑ x then
                   ∑ i : Fin 2, (p.Γ (x + Pi.single a (t : ZMod L), i)
                     (x + Pi.single a (t : ZMod L), i)).re
                 else ∑ i : Fin 2, (p.Γ (x, i) (x, i)).re)
            else 0) =
          (R / (t : ℝ)) ^ 2 * ∑ x ∈ I,
            ((if x + Pi.single a (t : ZMod L) ∈ I then
                ∑ k : Orb d L, p.bondForm W x (x + Pi.single a (t : ZMod L))
                  (p.deltaColumn x (x + Pi.single a (t : ZMod L)) k)
              else 0) -
             (W.α / 2) * (if x + Pi.single a (t : ZMod L) ∈ I then
                max ((Real.sin (ϑ x)) ^ 2) ((Real.sin (ϑ (x + Pi.single a (t : ZMod L)))) ^ 2) *
                  ∑ k : Orb d L, sq2 (p.deltaColumn x (x + Pi.single a (t : ZMod L)) k)
              else 0) +
             2 * (if x + Pi.single a (t : ZMod L) ∈ I then
                (ϑ x - ϑ (x + Pi.single a (t : ZMod L))) ^ 2 *
                  (if ϑ (x + Pi.single a (t : ZMod L)) ≤ ϑ x then
                     ∑ i : Fin 2, (p.Γ (x + Pi.single a (t : ZMod L), i)
                       (x + Pi.single a (t : ZMod L), i)).re
                   else ∑ i : Fin 2, (p.Γ (x, i) (x, i)).re)
              else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
      rw [hpull]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg _)
      dsimp only
      set y := x + Pi.single a (t : ZMod L)
      set LHS := ∑ k : Orb d L, p'.bondForm W x y (p'.deltaColumn x y k)
      set B := ∑ k : Orb d L, p.bondForm W x y (p.deltaColumn x y k)
      set M := max ((Real.sin (ϑ x)) ^ 2) ((Real.sin (ϑ y)) ^ 2)
      set S := ∑ k : Orb d L, sq2 (p.deltaColumn x y k)
      set G := (ϑ x - ϑ y) ^ 2 *
        (if ϑ y ≤ ϑ x then ∑ i : Fin 2, (p.Γ (y, i) (y, i)).re
         else ∑ i : Fin 2, (p.Γ (x, i) (x, i)).re)
      by_cases hy : y ∈ I
      · have hL : (if y ∈ I then LHS else 0) = LHS := ite_eq_left hy
        have hR1 : (if y ∈ I then B else 0) = B := ite_eq_left hy
        have hR2 : (W.α / 2) * (if y ∈ I then M * S else 0) = (W.α / 2) * (M * S) :=
          congrArg ((W.α / 2) * ·) (ite_eq_left hy)
        have hR3 : (if y ∈ I then G else 0) = G := ite_eq_left hy
        have hsum_k := Finset.sum_le_sum (s := (Finset.univ : Finset (Orb d L)))
          fun k _ => bondForm_truncateKeep_cos_le p W ϑ hϑ hu x y k
        have hp'bond : LHS = ∑ k : Orb d L, p.bondForm W x y (p'.deltaColumn x y k) :=
          Finset.sum_congr rfl fun k _ => truncateKeep_bondForm p _ hu W x y _
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_k
        have hrow_eq : (∑ k : Orb d L,
              if ϑ y ≤ ϑ x then sq2 (fun i => p.F (y, i) k)
              else sq2 (fun i => p.F (x, i) k)) =
            if ϑ y ≤ ϑ x then ∑ i : Fin 2, (p.Γ (y, i) (y, i)).re
            else ∑ i : Fin 2, (p.Γ (x, i) (x, i)).re := by
          by_cases hcmp : ϑ y ≤ ϑ x
          · simp only [hcmp, ↓reduceIte, p.row_identity y]
          · simp only [hcmp, ↓reduceIte, p.row_identity x]
        rw [hrow_eq] at hsum_k
        have hsum_k' : LHS ≤ (1 - (1 / 2 : ℝ) * M) * B + 2 * G := by
          rw [hp'bond]
          refine hsum_k.trans (le_of_eq ?_)
          dsimp only [M, B, G]
          ring
        have hexpand : (1 - (1 / 2 : ℝ) * M) * B = B - (1 / 2 : ℝ) * (M * B) := by ring
        have hell : W.α * S ≤ B := by
          dsimp only [S, B]
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun k _ => (p.bond_bounds W x y _).1
        have hloss : (W.α / 2) * (M * S) ≤ (1 / 2 : ℝ) * (M * B) := by
          have hm := mul_le_mul_of_nonneg_left hell (show 0 ≤ (1 / 2 : ℝ) * M by positivity)
          have hl : (1 / 2 : ℝ) * M * (W.α * S) = (W.α / 2) * (M * S) := by ring
          have hr : (1 / 2 : ℝ) * M * B = (1 / 2 : ℝ) * (M * B) := by ring
          linarith
        linarith [hL, hR1, hR2, hR3, hsum_k', hexpand, hloss]
      · have hL : (if y ∈ I then LHS else 0) = 0 := ite_eq_right hy
        have hR1 : (if y ∈ I then B else 0) = 0 := ite_eq_right hy
        have hR2 : (W.α / 2) * (if y ∈ I then M * S else 0) = 0 :=
          (congrArg ((W.α / 2) * ·) (ite_eq_right hy)).trans (mul_zero _)
        have hR3 : (if y ∈ I then G else 0) = 0 := ite_eq_right hy
        linarith [hL, hR1, hR2, hR3]
    linarith
  -- 2. Exact trace difference `p.localTrace I - p'.localTrace I = ∑_{x ∈ I} sin²(ϑ(x)) siteMass`
  have htrace : p.localTrace I - p'.localTrace I =
      ∑ x ∈ I, (Real.sin (ϑ x)) ^ 2 * (∑ i : Fin 2, (p.Γ (x, i) (x, i)).re) := by
    dsimp only [p']
    rw [truncateKeep_localTrace]
    unfold Pair.localTrace
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcs := Real.cos_sq_add_sin_sq (ϑ x)
    linarith [congrArg (· * ∑ i : Fin 2, (p.Γ (x, i) (x, i)).re) hcs]
  -- 3. Combine with exact `p'.Ω = p.Ω` volume cancellation
  have hex : p'.excess W R μ I - p.excess W R μ I =
      (p'.qbar W R I - p.qbar W R I) + R ^ 2 * μ * (p.localTrace I - p'.localTrace I) := by
    dsimp only [p', Pair.excess, truncateKeep_Ω]
    ring
  rw [hex, htrace]
  linarith

/-! ### Concrete cubic hot-boundary angle `interiorAngle` and amplitude `interiorCutoff` -/

/-- Scaled distance `v(x) = dist(x, S_hot) / R` (defaulting to `4` when `S_hot = ∅`). -/
def scaledHotDist {d : Dim} {L : ℕ} [NeZero L]
    (R : ℝ) (S_hot : Finset (Sites d L)) (x : Sites d L) : ℝ :=
  if S_hot.Nonempty then (Whitney.torusDist S_hot x : ℝ) / R else 4

/-- Section 14.1 / 15.3 cubic angle `ϑ_S(x) = (π / 2) * clampUnit(4 - v(x))³`. -/
def interiorAngle {d : Dim} {L : ℕ} [NeZero L]
    (R : ℝ) (S_hot : Finset (Sites d L)) (x : Sites d L) : ℝ :=
  (Real.pi / 2) * (clampUnit (4 - scaledHotDist R S_hot x)) ^ 3

/-- Section 14.1 / 15.3 hole-retention cutoff `χ_S(x) = cos(ϑ_S(x))`. -/
def interiorCutoff {d : Dim} {L : ℕ} [NeZero L]
    (R : ℝ) (S_hot : Finset (Sites d L)) (x : Sites d L) : ℝ :=
  Real.cos (interiorAngle R S_hot x)

lemma interiorAngle_mem_Icc {d : Dim} {L : ℕ} [NeZero L]
    (R : ℝ) (S_hot : Finset (Sites d L)) (x : Sites d L) :
    interiorAngle R S_hot x ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc0 := clampUnit_nonneg (4 - scaledHotDist R S_hot x)
  have hc1 := clampUnit_le_one (4 - scaledHotDist R S_hot x)
  have hpow0 : 0 ≤ (clampUnit (4 - scaledHotDist R S_hot x)) ^ 3 := pow_nonneg hc0 3
  have hpow1 : (clampUnit (4 - scaledHotDist R S_hot x)) ^ 3 ≤ 1 := by
    simpa using pow_le_pow_left₀ hc0 hc1 3
  unfold interiorAngle
  exact ⟨by positivity, by nlinarith⟩

lemma interiorCutoff_mem_Icc {d : Dim} {L : ℕ} [NeZero L]
    (R : ℝ) (S_hot : Finset (Sites d L)) (x : Sites d L) :
    interiorCutoff R S_hot x ∈ Set.Icc (0 : ℝ) 1 := by
  have h := interiorAngle_mem_Icc R S_hot x
  unfold interiorCutoff
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, h.1], h.2⟩, Real.cos_le_one _⟩

lemma interiorCutoff_eq_zero_of_dist_le_three {d : Dim} {L : ℕ} [NeZero L]
    {R : ℝ} (hR : 0 < R) {S_hot : Finset (Sites d L)} (hS : S_hot.Nonempty)
    {x : Sites d L} (hx : (Whitney.torusDist S_hot x : ℝ) ≤ 3 * R) :
    interiorCutoff R S_hot x = 0 := by
  have hv : scaledHotDist R S_hot x ≤ 3 := by
    unfold scaledHotDist
    rw [ite_eq_left hS, div_le_iff₀ hR]
    exact hx
  unfold interiorCutoff interiorAngle
  rw [clampUnit_of_one_le (by linarith), one_pow, mul_one, Real.cos_pi_div_two]

lemma interiorCutoff_eq_one_of_away {d : Dim} {L : ℕ} [NeZero L]
    {R : ℝ} (hR : 0 < R) {I : Region d L} {S_hot : Finset (Sites d L)} (hsub : S_hot ⊆ Iᶜ)
    {x : Sites d L} (_hxI : x ∈ I) (haway : x ∈ away d (4 * R) Iᶜ) :
    interiorCutoff R S_hot x = 1 := by
  have hv : 4 ≤ scaledHotDist R S_hot x := by
    unfold scaledHotDist
    by_cases hS : S_hot.Nonempty
    · rw [ite_eq_left hS, le_div_iff₀ hR]
      obtain ⟨z, hzS, hzeq⟩ := Whitney.exists_mem_torusDist hS x
      rw [hzeq]
      exact (Finset.mem_filter.mp haway).2 z (hsub hzS)
    · rw [ite_eq_right hS]
  unfold interiorCutoff interiorAngle
  rw [clampUnit_of_nonpos (by linarith), zero_pow (by norm_num), mul_zero, Real.cos_zero]

end CutoffInequality

/-! ## Section 2: Concrete Section 13.2 / 15.3 collar profiles and `CollarDatum` instantiation -/

section ConcreteCollar

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Scaled distance `u(x) = dist(x, I) / R` to `I` (`5 * w + 2` if `I = ∅`). -/
def scaledIntDist (R w : ℝ) (I : Region d L) (x : Sites d L) : ℝ :=
  if I.Nonempty then (Whitney.torusDist I x : ℝ) / R else 5 * w + 2

/-- Scaled distance `dist(x, N_cells) / R` to the non-full cell union `N_cells` (`2` if `∅`). -/
def scaledNonfullDist (R : ℝ) (N_cells : Region d L) (x : Sites d L) : ℝ :=
  if N_cells.Nonempty then (Whitney.torusDist N_cells x : ℝ) / R else 2

/-- Section 13.2 transition angle `(π / 2) * clampUnit(u / w - 1)`. -/
def collarPhiAngle (w u : ℝ) : ℝ :=
  (Real.pi / 2) * clampUnit (u / w - 1)

/-- Section 13.2 hole retention radial profile `φ₁(u) = cos((π / 2) * clampUnit(u / w - 1))`. -/
def collarPhi1 (w u : ℝ) : ℝ :=
  Real.cos (collarPhiAngle w u)

/-- Section 13.2 boundary bridge `j(u) = clampUnit(2 - u)`. -/
def collarJ (u : ℝ) : ℝ :=
  clampUnit (2 - u)

/-- Section 13.2 non-full cell cutoff `g(x) = clampUnit(dist(x, N_cells) / R - 1)`. -/
def collarG (R : ℝ) (N_cells : Region d L) (x : Sites d L) : ℝ :=
  clampUnit (scaledNonfullDist R N_cells x - 1)

/-- Local texture unit direction `n'(x)` on `Iᶜ`: `N(x) / |N(x)|` when `|N(x)| > 1/2`,
and `blochVec χ₀` otherwise. -/
def collarTexDir (I : Region d L) (S : Sites d L → Sites d L → ℝ)
    (p : Pair d L) (χ₀ : Spinor) (x : Sites d L) : Fin 3 → ℝ :=
  let N := smoothedBloch Iᶜ S p.χ x
  if 1 / 2 < euclidNorm3 N then (euclidNorm3 N)⁻¹ • N else blochVec χ₀

lemma collarTexDir_norm_sq (I : Region d L) (S : Sites d L → Sites d L → ℝ)
    (p : Pair d L) {χ₀ : Spinor} (hχ₀ : sq2 χ₀ = 1) (x : Sites d L) :
    ∑ a : Fin 3, (collarTexDir I S p χ₀ x a) ^ 2 = 1 := by
  unfold collarTexDir
  by_cases h : 1 / 2 < euclidNorm3 (smoothedBloch Iᶜ S p.χ x)
  · simp only [h, ↓reduceIte]
    exact unitVec3_norm_sq (by linarith)
  · simp only [h, ↓reduceIte]
    rw [blochVec_norm_sq, hχ₀, one_pow]

/-- Antipodal avoidance cutoff `g_p(x) = clampUnit(w * |n'(x) + p_dir| - 1)`. -/
def collarGp (w : ℝ) (I : Region d L) (S : Sites d L → Sites d L → ℝ)
    (p : Pair d L) (χ₀ : Spinor) (x : Sites d L) : ℝ :=
  clampUnit (w * euclidNorm3 (collarTexDir I S p χ₀ x + blochVec χ₀) - 1)

/-- Section 13.2 / 15.3 exterior hole weight `φ(x)` (supported on `Iᶜ`). -/
def collarPhi (R w : ℝ) (I N_cells : Region d L) (x : Sites d L) : ℝ :=
  if x ∈ Iᶜ then
    let u := scaledIntDist R w I x
    collarPhi1 w u * max (collarG R N_cells x) (collarJ u)
  else 0

/-- Section 13.2 / 15.3 exterior sea weight `ψ(x)` (supported on `Iᶜ`). -/
def collarPsi (R w : ℝ) (I N_cells : Region d L) (S : Sites d L → Sites d L → ℝ)
    (p : Pair d L) (χ₀ : Spinor) (x : Sites d L) : ℝ :=
  if x ∈ Iᶜ then
    let u := scaledIntDist R w I x
    let ggp := collarG R N_cells x * collarGp w I S p χ₀ x
    if u ≤ 4 * w then
      Real.sin (collarPhiAngle w u) * ggp
    else
      max ggp (clampUnit (u - 4 * w))
  else 0

lemma collarPhi_nonneg (R w : ℝ) (I N_cells : Region d L) (x : Sites d L) :
    0 ≤ collarPhi R w I N_cells x := by
  unfold collarPhi
  by_cases hx : x ∈ Iᶜ
  · simp only [hx, ↓reduceIte]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hang0 : 0 ≤ collarPhiAngle w (scaledIntDist R w I x) := by
      unfold collarPhiAngle
      exact mul_nonneg (by positivity) (clampUnit_nonneg _)
    have hang1 : collarPhiAngle w (scaledIntDist R w I x) ≤ Real.pi / 2 := by
      unfold collarPhiAngle
      nlinarith [clampUnit_le_one (scaledIntDist R w I x / w - 1)]
    have hcos : 0 ≤ collarPhi1 w (scaledIntDist R w I x) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, hang1⟩
    have hmax : 0 ≤ max (collarG R N_cells x) (collarJ (scaledIntDist R w I x)) :=
      le_max_of_le_left (clampUnit_nonneg _)
    exact mul_nonneg hcos hmax
  · simp [hx]

lemma collarPsi_nonneg (R w : ℝ) (I N_cells : Region d L) (S : Sites d L → Sites d L → ℝ)
    (p : Pair d L) (χ₀ : Spinor) (x : Sites d L) :
    0 ≤ collarPsi R w I N_cells S p χ₀ x := by
  unfold collarPsi
  by_cases hx : x ∈ Iᶜ
  · simp only [hx, ↓reduceIte]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hang0 : 0 ≤ collarPhiAngle w (scaledIntDist R w I x) := by
      unfold collarPhiAngle
      exact mul_nonneg (by positivity) (clampUnit_nonneg _)
    have hang1 : collarPhiAngle w (scaledIntDist R w I x) ≤ Real.pi / 2 := by
      unfold collarPhiAngle
      nlinarith [clampUnit_le_one (scaledIntDist R w I x / w - 1)]
    have hsin : 0 ≤ Real.sin (collarPhiAngle w (scaledIntDist R w I x)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hang0 (by linarith)
    have hggp : 0 ≤ collarG R N_cells x * collarGp w I S p χ₀ x :=
      mul_nonneg (clampUnit_nonneg _) (clampUnit_nonneg _)
    by_cases hu : scaledIntDist R w I x ≤ 4 * w
    · simp only [hu, ↓reduceIte]
      exact mul_nonneg hsin hggp
    · simp only [hu, ↓reduceIte]
      exact le_max_of_le_left hggp
  · simp [hx]

lemma collarPsi_eq_zero_of_mem_interior (R w : ℝ) (I N_cells : Region d L)
    (S : Sites d L → Sites d L → ℝ) (p : Pair d L) (χ₀ : Spinor)
    {x : Sites d L} (hx : x ∈ I) :
    collarPsi R w I N_cells S p χ₀ x = 0 := by
  have hxE : x ∉ Iᶜ := fun h => (Finset.mem_compl.mp h) hx
  simp [collarPsi, hxE]

lemma collarPhi_eq_zero_of_two_mul_le {R w : ℝ} (hw : 1 ≤ w)
    (I N_cells : Region d L) {x : Sites d L} (hu : 2 * w ≤ scaledIntDist R w I x) :
    collarPhi R w I N_cells x = 0 := by
  unfold collarPhi
  by_cases hx : x ∈ Iᶜ
  · simp only [hx, ↓reduceIte]
    have hw0 : 0 < w := by linarith
    have h1 : 1 ≤ scaledIntDist R w I x / w - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hw0]
      linarith
    have hc : collarPhi1 w (scaledIntDist R w I x) = 0 := by
      unfold collarPhi1 collarPhiAngle
      rw [clampUnit_of_one_le h1, mul_one, Real.cos_pi_div_two]
    rw [hc, zero_mul]
  · simp [hx]

lemma collarPsi_eq_one_of_four_mul_add_one_le {R w : ℝ} (_hw : 1 ≤ w)
    (I N_cells : Region d L) (S : Sites d L → Sites d L → ℝ)
    (p : Pair d L) (χ₀ : Spinor)
    {x : Sites d L} (hx : x ∈ Iᶜ) (hu : 4 * w + 1 ≤ scaledIntDist R w I x) :
    collarPsi R w I N_cells S p χ₀ x = 1 := by
  unfold collarPsi
  have hnot_le : ¬(scaledIntDist R w I x ≤ 4 * w) := by linarith
  simp only [hx, hnot_le, ↓reduceIte]
  have hcl : clampUnit (scaledIntDist R w I x - 4 * w) = 1 :=
    clampUnit_of_one_le (by linarith)
  have hg0 : 0 ≤ collarG R N_cells x := clampUnit_nonneg _
  have hg1 : collarG R N_cells x ≤ 1 := clampUnit_le_one _
  have hgp0 : 0 ≤ collarGp w I S p χ₀ x := clampUnit_nonneg _
  have hgp1 : collarGp w I S p χ₀ x ≤ 1 := clampUnit_le_one _
  have hggp_le : collarG R N_cells x * collarGp w I S p χ₀ x ≤ 1 := by nlinarith
  rw [hcl, max_eq_right hggp_le]

/-- Fundamental partition inequality `φ(x)² + ψ(x)² ≤ 1` for all `x ∈ Iᶜ` (when `w ≥ 2`). -/
theorem collarPhi_sq_add_collarPsi_sq_le_one {R w : ℝ} (hw : 2 ≤ w)
    (I N_cells : Region d L) (S : Sites d L → Sites d L → ℝ)
    (p : Pair d L) (χ₀ : Spinor) {x : Sites d L} (hx : x ∈ Iᶜ) :
    (collarPhi R w I N_cells x) ^ 2 + (collarPsi R w I N_cells S p χ₀ x) ^ 2 ≤ 1 := by
  set u := scaledIntDist R w I x
  have hg0 : 0 ≤ collarG R N_cells x := clampUnit_nonneg _
  have hg1 : collarG R N_cells x ≤ 1 := clampUnit_le_one _
  have hgp0 : 0 ≤ collarGp w I S p χ₀ x := clampUnit_nonneg _
  have hgp1 : collarGp w I S p χ₀ x ≤ 1 := clampUnit_le_one _
  have hggp_nn : 0 ≤ collarG R N_cells x * collarGp w I S p χ₀ x := mul_nonneg hg0 hgp0
  have hggp_le : collarG R N_cells x * collarGp w I S p χ₀ x ≤ 1 := by nlinarith
  by_cases hu2 : 2 * w ≤ u
  · rw [collarPhi_eq_zero_of_two_mul_le (by linarith) I N_cells hu2, zero_pow (by norm_num),
      zero_add]
    have hψ0 := collarPsi_nonneg R w I N_cells S p χ₀ x
    have hψ1 : collarPsi R w I N_cells S p χ₀ x ≤ 1 := by
      unfold collarPsi
      simp only [hx, ↓reduceIte]
      by_cases hu4 : u ≤ 4 * w
      · simp only [u, hu4, ↓reduceIte]
        have hs1 := Real.sin_le_one (collarPhiAngle w u)
        nlinarith
      · simp only [u, hu4, ↓reduceIte]
        exact max_le hggp_le (clampUnit_le_one _)
    nlinarith
  · push Not at hu2
    have hu4 : u ≤ 4 * w := by linarith
    by_cases huw : u ≤ w
    · have hangle0 : collarPhiAngle w u = 0 := by
        unfold collarPhiAngle
        have hle0 : u / w - 1 ≤ 0 := by
          have hw0 : 0 < w := by linarith
          rw [sub_nonpos, div_le_one hw0]
          exact huw
        rw [clampUnit_of_nonpos hle0, mul_zero]
      have hψ0 : collarPsi R w I N_cells S p χ₀ x = 0 := by
        unfold collarPsi
        simp only [hx, ↓reduceIte]
        change (if u ≤ 4 * w then Real.sin (collarPhiAngle w u) * _ else _) = 0
        simp only [hu4, ↓reduceIte, hangle0, Real.sin_zero, zero_mul]
      have hφ0 := collarPhi_nonneg R w I N_cells x
      have hφ1 : collarPhi R w I N_cells x ≤ 1 := by
        unfold collarPhi
        simp only [hx, ↓reduceIte]
        have hc1 := Real.cos_le_one (collarPhiAngle w (scaledIntDist R w I x))
        have hm0 : 0 ≤ max (collarG R N_cells x) (collarJ (scaledIntDist R w I x)) :=
          le_max_of_le_left hg0
        have hm1 : max (collarG R N_cells x) (collarJ (scaledIntDist R w I x)) ≤ 1 :=
          max_le hg1 (clampUnit_le_one _)
        unfold collarPhi1
        nlinarith
      rw [hψ0, zero_pow (by norm_num), add_zero]
      nlinarith
    · push Not at huw
      have hj0 : collarJ u = 0 := clampUnit_of_nonpos (by linarith)
      have hmax_g : max (collarG R N_cells x) (collarJ u) = collarG R N_cells x := by
        rw [hj0]
        exact max_eq_left hg0
      have hφ_eq : collarPhi R w I N_cells x =
          Real.cos (collarPhiAngle w u) * collarG R N_cells x := by
        unfold collarPhi
        simp only [hx, ↓reduceIte]
        change collarPhi1 w u * max (collarG R N_cells x) (collarJ u) = _
        rw [hmax_g]
        rfl
      have hψ_eq : collarPsi R w I N_cells S p χ₀ x =
          Real.sin (collarPhiAngle w u) * (collarG R N_cells x * collarGp w I S p χ₀ x) := by
        unfold collarPsi
        rw [ite_eq_left hx]
        exact ite_eq_left hu4
      rw [hφ_eq, hψ_eq]
      have hggp_sq : (collarG R N_cells x * collarGp w I S p χ₀ x) ^ 2 ≤
          (collarG R N_cells x) ^ 2 := by
        have hgp_sq : (collarGp w I S p χ₀ x) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (collarG R N_cells x)]
      have hg_sq : (collarG R N_cells x) ^ 2 ≤ 1 := by nlinarith
      have htrig := Real.cos_sq_add_sin_sq (collarPhiAngle w u)
      nlinarith [sq_nonneg (Real.sin (collarPhiAngle w u))]

/-- The physical spin follows the shortest arc toward the exterior pole
between depths 2w and 3w. At the antipode the vanishing sea permits the
fallback of turnArc. -/
def collarTurnDir (R w : ℝ) (I : Region d L) (S : Sites d L → Sites d L → ℝ)
    (p : Pair d L) (χ₀ : Spinor) (x : Sites d L) : Fin 3 → ℝ :=
  let u := scaledIntDist R w I x
  let ny := collarTexDir I S p χ₀ x
  if u ≤ 2 * w then ny
  else if 3 * w ≤ u then blochVec χ₀
  else GluePrice.turnArc χ₀ ny (clampUnit (3 - u / w))

lemma collarTurnDir_norm_sq (R w : ℝ) (I : Region d L) (S : Sites d L → Sites d L → ℝ)
    (p : Pair d L) {χ₀ : Spinor} (hχ₀ : sq2 χ₀ = 1) (x : Sites d L) :
    ∑ a : Fin 3, (collarTurnDir R w I S p χ₀ x a) ^ 2 = 1 := by
  unfold collarTurnDir
  split
  · exact collarTexDir_norm_sq I S p hχ₀ x
  split
  · rw [blochVec_norm_sq,hχ₀,one_pow]
  · exact GluePrice.turnArc_normSq hχ₀ (collarTexDir_norm_sq I S p hχ₀ x) _

/-- Canonical exterior spinor field `ξ_E(x)`: equals `χ₀` when `u > 2 w` and `u ≥ 3 w`
(matching the periodic exterior sea spinor identically!) and a unit spinor with Bloch direction
`collarTurnDir` elsewhere. -/
def collarSpinorE (R w : ℝ) (I : Region d L) (S : Sites d L → Sites d L → ℝ)
    (p : Pair d L) {χ₀ : Spinor} (hχ₀ : sq2 χ₀ = 1) (x : Sites d L) : Spinor :=
  let u := scaledIntDist R w I x
  if ¬(u ≤ 2 * w) ∧ 3 * w ≤ u then χ₀
  else (exists_unit_spinor_blochVec (collarTurnDir_norm_sq R w I S p hχ₀ x)).choose

lemma collarSpinorE_unit (R w : ℝ) (I : Region d L) (S : Sites d L → Sites d L → ℝ)
    (p : Pair d L) {χ₀ : Spinor} (hχ₀ : sq2 χ₀ = 1) (x : Sites d L) :
    ∑ i : Fin 2, ‖collarSpinorE R w I S p hχ₀ x i‖ ^ 2 = 1 := by
  by_cases h : ¬(scaledIntDist R w I x ≤ 2 * w) ∧ 3 * w ≤ scaledIntDist R w I x
  · have hsp : collarSpinorE R w I S p hχ₀ x = χ₀ := by
      unfold collarSpinorE
      exact ite_eq_left h
    rw [hsp]
    exact hχ₀
  · have hsp : collarSpinorE R w I S p hχ₀ x =
        (exists_unit_spinor_blochVec (collarTurnDir_norm_sq R w I S p hχ₀ x)).choose := by
      unfold collarSpinorE
      exact ite_eq_right h
    rw [hsp]
    exact (exists_unit_spinor_blochVec (collarTurnDir_norm_sq R w I S p hχ₀ x)).choose_spec.1

lemma collarSpinorE_blochVec (R w : ℝ) (I : Region d L) (S : Sites d L → Sites d L → ℝ)
    (p : Pair d L) {χ₀ : Spinor} (hχ₀ : sq2 χ₀ = 1) (x : Sites d L) :
    blochVec (collarSpinorE R w I S p hχ₀ x) = collarTurnDir R w I S p χ₀ x := by
  by_cases h : ¬(scaledIntDist R w I x ≤ 2 * w) ∧ 3 * w ≤ scaledIntDist R w I x
  · have hsp : collarSpinorE R w I S p hχ₀ x = χ₀ := by
      unfold collarSpinorE
      exact ite_eq_left h
    rw [hsp]
    unfold collarTurnDir
    dsimp only
    rw [ite_eq_right h.1, ite_eq_left h.2]
  · have hsp : collarSpinorE R w I S p hχ₀ x =
        (exists_unit_spinor_blochVec (collarTurnDir_norm_sq R w I S p hχ₀ x)).choose := by
      unfold collarSpinorE
      exact ite_eq_right h
    rw [hsp]
    exact (exists_unit_spinor_blochVec (collarTurnDir_norm_sq R w I S p hχ₀ x)).choose_spec.2

lemma collarSpinorE_eq_base {R w : ℝ} (hw : 0 < w)
    (I : Region d L) (S : Sites d L → Sites d L → ℝ)
    (p : Pair d L) {χ₀ : Spinor} (hχ₀ : sq2 χ₀ = 1)
    {x : Sites d L} (hu : 3 * w ≤ scaledIntDist R w I x) :
    collarSpinorE R w I S p hχ₀ x = χ₀ := by
  have h : ¬(scaledIntDist R w I x ≤ 2 * w) ∧ 3 * w ≤ scaledIntDist R w I x :=
    ⟨by linarith, hu⟩
  unfold collarSpinorE
  exact ite_eq_left h

/-- Section 15.3 exterior support `Ω_E = Iᶜ \ (N_cells ∩ {3 ≤ u ≤ 4 w})`, excluding the
vacant non-full interior where both `φ` and `ψ` vanish (no antiferromagnet needed). -/
def collarOmegaE (R w : ℝ) (I N_cells : Region d L) : Region d L :=
  Iᶜ.filter fun x =>
    ¬(x ∈ N_cells ∧ 3 ≤ scaledIntDist R w I x ∧ scaledIntDist R w I x ≤ 4 * w)

lemma collarOmegaE_subset_compl (R w : ℝ) (I N_cells : Region d L) :
    collarOmegaE R w I N_cells ⊆ Iᶜ :=
  Finset.filter_subset _ _

lemma scaledIntDist_ge_five_w_of_away {R w : ℝ} (hR : 0 < R) (hw : 1 ≤ w)
    (I : Region d L) {x : Sites d L} (hx : x ∈ away d (5 * w * R) I) :
    x ∈ Iᶜ ∧ 5 * w ≤ scaledIntDist R w I x := by
  have hxE : x ∈ Iᶜ := by
    rw [Finset.mem_compl]
    intro hxI
    have hd := (Finset.mem_filter.mp hx).2 x hxI
    rw [Whitney.torusMaxDist_self, Nat.cast_zero] at hd
    nlinarith
  refine ⟨hxE, ?_⟩
  unfold scaledIntDist
  by_cases hI : I.Nonempty
  · rw [ite_eq_left hI, le_div_iff₀ hR]
    obtain ⟨z, hzI, hzeq⟩ := Whitney.exists_mem_torusDist hI x
    rw [hzeq]
    exact (Finset.mem_filter.mp hx).2 z hzI
  · rw [ite_eq_right hI]
    linarith

omit [NeZero L] in
lemma collarG_eq_zero_of_mem (R : ℝ) {N_cells : Region d L} {x : Sites d L}
    (hx : x ∈ N_cells) :
    collarG R N_cells x = 0 := by
  have hne : N_cells.Nonempty := ⟨x, hx⟩
  have hd0 : Whitney.torusDist N_cells x = 0 := Whitney.torusDist_eq_zero_of_mem hx
  unfold collarG scaledNonfullDist
  rw [ite_eq_left hne, hd0, Nat.cast_zero, zero_div]
  exact clampUnit_of_nonpos (by norm_num)

lemma mem_collarOmegaE_of_phi_ne_zero (R w : ℝ) (I N_cells : Region d L)
    {x : Sites d L} (hxE : x ∈ Iᶜ) (hφ : collarPhi R w I N_cells x ≠ 0) :
    x ∈ collarOmegaE R w I N_cells := by
  refine Finset.mem_filter.mpr ⟨hxE, ?_⟩
  rintro ⟨hxN, h3, _⟩
  apply hφ
  unfold collarPhi
  rw [ite_eq_left hxE]
  change collarPhi1 w (scaledIntDist R w I x) *
    max (collarG R N_cells x) (collarJ (scaledIntDist R w I x)) = 0
  have hj0 : collarJ (scaledIntDist R w I x) = 0 :=
    clampUnit_of_nonpos (by linarith)
  rw [collarG_eq_zero_of_mem R hxN, hj0, max_self, mul_zero]

lemma mem_collarOmegaE_of_psi_ne_zero (R w : ℝ) (I N_cells : Region d L)
    (S : Sites d L → Sites d L → ℝ) (p : Pair d L) (χ₀ : Spinor)
    {x : Sites d L} (hψ : collarPsi R w I N_cells S p χ₀ x ≠ 0) :
    x ∈ collarOmegaE R w I N_cells := by
  have hxE : x ∈ Iᶜ := by
    by_contra hnot
    exact hψ (by simp [collarPsi, hnot])
  refine Finset.mem_filter.mpr ⟨hxE, ?_⟩
  rintro ⟨hxN, _, hu4⟩
  apply hψ
  unfold collarPsi
  rw [ite_eq_left hxE]
  change (if scaledIntDist R w I x ≤ 4 * w then _ else _) = 0
  rw [ite_eq_left hu4, collarG_eq_zero_of_mem R hxN, zero_mul, mul_zero]

/-- Deep-patch amplitude. The sine and its complementary cosine make
the transition over the entire interval of depths from 3w to 4w. -/
def seaExtTheta (R w : ℝ) (I : Region d L) (x : Sites d L) : ℝ :=
  Real.sin (Real.pi / 2 * clampUnit ((scaledIntDist R w I x - 3*w)/w))

omit [NeZero L] in
lemma seaExtTheta_zero {R w : ℝ} (hw : 0 < w) {I : Region d L} {x : Sites d L}
    (hx : scaledIntDist R w I x ≤ 3*w) : seaExtTheta R w I x = 0 := by
  rw [seaExtTheta,clampUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le),
    mul_zero,Real.sin_zero]

omit [NeZero L] in
lemma seaExtTheta_one {R w : ℝ} (hw : 0 < w) {I : Region d L} {x : Sites d L}
    (hx : 4*w ≤ scaledIntDist R w I x) : seaExtTheta R w I x = 1 := by
  rw [seaExtTheta,clampUnit_of_one_le ((one_le_div hw).mpr (by linarith)),
    mul_one,Real.sin_pi_div_two]

/-- Combined square partition of unity `θ : Option ι₀ → Sites d L → ℝ` adding the deep-exterior
constant patch `none` (`η_ext`) to an inner collar partition `(K_inner, τ_inner)`. -/
def seaCombinedTheta {ι₀ : Type*} (R w : ℝ) (I : Region d L)
    (τ_inner : ι₀ → Sites d L → ℝ) : Option ι₀ → Sites d L → ℝ
  | none, x => seaExtTheta R w I x
  | some k, x => Real.sqrt (1 - (seaExtTheta R w I x) ^ 2) * τ_inner k x

omit [NeZero L] in
lemma sum_seaCombinedTheta_sq {ι₀ : Type*} [DecidableEq ι₀]
    (R w : ℝ) (I : Region d L)
    (K_inner : Finset ι₀) (τ_inner : ι₀ → Sites d L → ℝ)
    {x : Sites d L}
    (hτ : seaExtTheta R w I x < 1 → ∑ k ∈ K_inner, (τ_inner k x) ^ 2 = 1) :
    (∑ m ∈ insert (none : Option ι₀) (K_inner.image some),
      (seaCombinedTheta R w I τ_inner m x) ^ 2) = 1 := by
  have hnot_mem : (none : Option ι₀) ∉ K_inner.image some := by simp
  rw [Finset.sum_insert hnot_mem, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  dsimp only [seaCombinedTheta]
  have hη1 : seaExtTheta R w I x ≤ 1 := Real.sin_le_one _
  have h1_nn : 0 ≤ 1 - (seaExtTheta R w I x) ^ 2 := by
    have hb : |seaExtTheta R w I x| ≤ 1 := Real.abs_sin_le_one _
    rw [← sq_abs]
    exact sub_nonneg.mpr (pow_le_one₀ (abs_nonneg _) hb)
  have hsum_in : (∑ k ∈ K_inner,
      (Real.sqrt (1 - (seaExtTheta R w I x) ^ 2) * τ_inner k x) ^ 2) =
      (1 - (seaExtTheta R w I x) ^ 2) * ∑ k ∈ K_inner, (τ_inner k x) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, Real.sq_sqrt h1_nn]
  rw [hsum_in]
  rcases lt_or_eq_of_le (show seaExtTheta R w I x ≤ 1 from hη1) with hlt | heq
  · rw [hτ hlt, mul_one]
    ring
  · rw [heq]
    ring

/-- **Concrete Section 15.3 `CollarDatum` Constructor**:
given any inner collar partition `(K_inner, τ_inner)` on `{u < 4 w}` where `ñ` varies by at
most `1` on each active inner patch, produces a fully verified `CollarDatum` with exact interior
cutoff `interiorCutoff R S_hot`, weights `collarPhi` and `collarPsi`, exterior support
`collarOmegaE`, spinor field `collarSpinorE`, and lifted sea spinors `χ_patch` matching `χ₀`
identically on the deep-exterior patch `none`. -/
def mkConcreteCollarDatum {ι₀ : Type*} [DecidableEq ι₀]
    {R w : ℝ} (hR : 0 < R) (hw : 2 ≤ w)
    (I N_cells : Region d L)
    {S_hot : Finset (Sites d L)} (hShot : S_hot ⊆ Iᶜ)
    (ϑ : ℝ → ℝ) (S : Sites d L → Sites d L → ℝ)
    (p : Pair d L) {χ₀ : Spinor} (hχ₀ : sq2 χ₀ = 1)
    (K_inner : Finset ι₀) (τ_inner : ι₀ → Sites d L → ℝ)
    (hτ_part : ∀ x, collarPsi R w I N_cells S p χ₀ x ≠ 0 →
      seaExtTheta R w I x < 1 → ∑ k ∈ K_inner, (τ_inner k x) ^ 2 = 1)
    (hτ_var : ∀ k ∈ K_inner, ∀ x y : Sites d L,
      collarPsi R w I N_cells S p χ₀ x *
        seaCombinedTheta R w I τ_inner (some k) x ≠ 0 →
      collarPsi R w I N_cells S p χ₀ y *
        seaCombinedTheta R w I τ_inner (some k) y ≠ 0 →
      ∑ a : Fin 3,
        (collarTurnDir R w I S p χ₀ x a - collarTurnDir R w I S p χ₀ y a) ^ 2 ≤ 1) :
    CollarDatum (ι := Option ι₀) d L R w I ϑ S p := by
  classical
  let ψ := collarPsi R w I N_cells S p χ₀
  let ξ_E := collarSpinorE R w I S p hχ₀
  let θ := seaCombinedTheta R w I τ_inner
  let K_patch : Finset (Option ι₀) := insert none (K_inner.image some)
  have hlift_inner : ∀ k : ι₀, ∃ χk : Sites d L → Spinor,
      k ∈ K_inner →
        (∀ x, ψ x * θ (some k) x ≠ 0 → sq2 (χk x) = 1) ∧
        (∀ x, ψ x * θ (some k) x ≠ 0 → rankOneProj (χk x) = rankOneProj (ξ_E x)) ∧
        (∀ x y, ψ x * θ (some k) x ≠ 0 → ψ y * θ (some k) y ≠ 0 →
          sq2 (χk y - χk x) ≤
            (1 / 3 : ℝ) * ∑ b : Fin 3, (blochVec (ξ_E y) b - blochVec (ξ_E x) b) ^ 2) := by
    intro k
    by_cases hk : k ∈ K_inner
    · let S_k : Finset (Sites d L) := Finset.univ.filter fun x => ψ x * θ (some k) x ≠ 0
      obtain ⟨c, _, hc_unit, hc_bloch, hc_lip, _⟩ :=
        local_spinor_lift_phase S_k (fun x => blochVec (ξ_E x)) ξ_E
          (fun x _ => collarSpinorE_unit R w I S p hχ₀ x)
          (fun _ _ => rfl)
          (fun x hx y hy => by
            dsimp only [ξ_E]
            rw [collarSpinorE_blochVec, collarSpinorE_blochVec]
            exact hτ_var k hk x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
      refine ⟨fun x => c x • ξ_E x, fun _ => ⟨?_, ?_, ?_⟩⟩
      · intro x hx
        exact hc_unit x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
      · intro x hx
        have hm : x ∈ S_k := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
        rw [rankOneProj_eq_blochProj (hc_unit x hm),
          rankOneProj_eq_blochProj (collarSpinorE_unit R w I S p hχ₀ x),
          hc_bloch x hm]
      · intro x y hx hy
        exact hc_lip y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
          x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
    · exact ⟨fun _ => χ₀, fun h => (hk h).elim⟩
  let χ_patch : Option ι₀ → Sites d L → Spinor
    | none => fun _ => χ₀
    | some k => (hlift_inner k).choose
  refine
    { χ_S := interiorCutoff R S_hot
      hχ_S := interiorCutoff_mem_Icc R S_hot
      hχ_S_away := fun x hxI haway => interiorCutoff_eq_one_of_away hR hShot hxI haway
      φ := collarPhi R w I N_cells
      ψ := ψ
      hφ_nonneg := collarPhi_nonneg R w I N_cells
      hψ_nonneg := collarPsi_nonneg R w I N_cells S p χ₀
      hψ_interior := fun x hx => collarPsi_eq_zero_of_mem_interior R w I N_cells S p χ₀ hx
      hpart_le := fun x hx => collarPhi_sq_add_collarPsi_sq_le_one hw I N_cells S p χ₀ hx
      Ω_E := collarOmegaE R w I N_cells
      hΩ_E_sub := collarOmegaE_subset_compl R w I N_cells
      hφ_supp := fun x hxE hne =>
        mem_collarOmegaE_of_phi_ne_zero R w I N_cells hxE
          (fun h0 => hne (by rw [h0, mul_zero, zero_mul]))
      hψ_supp := fun x hne => mem_collarOmegaE_of_psi_ne_zero R w I N_cells S p χ₀ hne
      ξ_E := ξ_E
      hξ_E_unit := collarSpinorE_unit R w I S p hχ₀
      hξ_E_dir := fun x _ hχφ hN => by
        dsimp only [ξ_E]
        rw [collarSpinorE_blochVec]
        have hφ_ne : collarPhi R w I N_cells x ≠ 0 := fun h0 => hχφ (by rw [h0, mul_zero])
        have hu2 : scaledIntDist R w I x ≤ 2 * w := by
          by_contra hgt
          exact hφ_ne (collarPhi_eq_zero_of_two_mul_le (by linarith) I N_cells (by linarith))
        unfold collarTurnDir
        dsimp only
        rw [ite_eq_left hu2]
        unfold collarTexDir
        exact ite_eq_left hN
      K_patch := K_patch
      θ := θ
      χ_patch := χ_patch
      hθ_part := fun x hψ_ne =>
        sum_seaCombinedTheta_sq R w I K_inner τ_inner (hτ_part x hψ_ne)
      hχ_patch_unit := fun m hm x hne => by
        cases m with
        | none => exact hχ₀
        | some k =>
          have hk : k ∈ K_inner := by simpa [K_patch] using hm
          exact ((hlift_inner k).choose_spec hk).1 x hne
      hχ_patch_align := fun m hm x hne => by
        cases m with
        | none =>
          have hθ_ne : seaExtTheta R w I x ≠ 0 := fun h0 => hne (by simp [θ, seaCombinedTheta, h0])
          have hu3 : 3 * w ≤ scaledIntDist R w I x := by
            by_contra hlt
            apply hθ_ne
            exact seaExtTheta_zero (by linarith) (by linarith)
          dsimp only [χ_patch, ξ_E]
          rw [collarSpinorE_eq_base (by linarith) I S p hχ₀ hu3]
        | some k =>
          have hk : k ∈ K_inner := by simpa [K_patch] using hm
          exact ((hlift_inner k).choose_spec hk).2.1 x hne
      hχ_patch_lip := fun m hm x y hx hy => by
        cases m with
        | none =>
          dsimp only [χ_patch]
          rw [sub_self, (sq2_eq_zero_iff 0).mpr rfl]
          exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        | some k =>
          have hk : k ∈ K_inner := by simpa [K_patch] using hm
          exact ((hlift_inner k).choose_spec hk).2.2 x y hx hy
      χ₀ := χ₀
      hχ₀_unit := hχ₀
      k₀ := none
      hk₀_mem := Finset.mem_insert_self none _
      hsea_Ω := fun x hx => by
        obtain ⟨hxE, hu5⟩ := scaledIntDist_ge_five_w_of_away hR (by linarith) I hx
        refine Finset.mem_filter.mpr ⟨hxE, ?_⟩
        rintro ⟨_, _, hu4⟩
        linarith
      hsea_proj := fun x hx => by
        obtain ⟨_, hu5⟩ := scaledIntDist_ge_five_w_of_away hR (by linarith) I hx
        dsimp only [ξ_E]
        rw [collarSpinorE_eq_base (by linarith) I S p hχ₀ (by linarith)]
      hsea_φ := fun x hx => by
        obtain ⟨_, hu5⟩ := scaledIntDist_ge_five_w_of_away hR (by linarith) I hx
        exact collarPhi_eq_zero_of_two_mul_le (by linarith) I N_cells (by linarith)
      hsea_ψ := fun x hx => by
        obtain ⟨hxE, hu5⟩ := scaledIntDist_ge_five_w_of_away hR (by linarith) I hx
        exact collarPsi_eq_one_of_four_mul_add_one_le (by linarith) I N_cells S p χ₀ hxE
          (by linarith)
      hsea_θ₀ := fun x hx => by
        obtain ⟨_, hu5⟩ := scaledIntDist_ge_five_w_of_away hR (by linarith) I hx
        dsimp only [θ, seaCombinedTheta]
        exact seaExtTheta_one (by linarith) (by linarith)
      hsea_χ₀ := fun _ _ => rfl }

/-- Unconditional site-singleton instance of `mkConcreteCollarDatum`, showing that for every
`R > 0`, `w ≥ 2`, surface `I`, non-full union `N_cells`, hot boundary `S_hot ⊆ Iᶜ`, kernel `S`,
input pair `p`, and unit spinor `χ₀`, a valid `CollarDatum` producing a genuine `Pair d L` with
`Pair.preserves` and `Pair.joinsSea` always exists unconditionally. -/
def defaultCollarDatum {R w : ℝ} (hR : 0 < R) (hw : 2 ≤ w)
    (I N_cells : Region d L)
    {S_hot : Finset (Sites d L)} (hShot : S_hot ⊆ Iᶜ)
    (ϑ : ℝ → ℝ) (S : Sites d L → Sites d L → ℝ)
    (p : Pair d L) {χ₀ : Spinor} (hχ₀ : sq2 χ₀ = 1) :
    CollarDatum (ι := Option (Sites d L)) d L R w I ϑ S p :=
  mkConcreteCollarDatum hR hw I N_cells hShot ϑ S p hχ₀
    Finset.univ (fun z x => if x = z then 1 else 0)
    (fun x _ _ => by
      rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hzx; simp [Ne.symm hzx]
      · intro hm; exact (hm (Finset.mem_univ x)).elim)
    (fun z _ x y hx hy => by
      have hxz : x = z := by
        by_contra hne
        simp [seaCombinedTheta, hne] at hx
      have hyz : y = z := by
        by_contra hne
        simp [seaCombinedTheta, hne] at hy
      subst hxz; subst hyz
      simp)

end ConcreteCollar

end TruncatedPair
end WeakExchange
