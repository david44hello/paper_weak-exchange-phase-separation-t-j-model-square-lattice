-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Local
public import WeakExchange.Ellipticity
import Mathlib

/-!
# Explicit discrete cutoff profile and vector kinetic inequalities

Pointwise trigonometric bounds and vector inequalities for the cubic radial
cutoff profile of Section 14.1 and its one-body counterpart in Section 15.3.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence HubbardTexture
open scoped InnerProductSpace

/-! ### Clamping and the Section 14.1 cutoff profile -/

/-- Clamp a real number to `[0, 1]`. -/
def clamp01 (u : ℝ) : ℝ := min 1 (max 0 u)

lemma clamp01_nonneg (u : ℝ) : 0 ≤ clamp01 u :=
  le_min zero_le_one (le_max_left 0 u)

lemma clamp01_le_one (u : ℝ) : clamp01 u ≤ 1 :=
  min_le_left 1 (max 0 u)

lemma clamp01_mem_Icc (u : ℝ) : clamp01 u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨clamp01_nonneg u, clamp01_le_one u⟩

lemma clamp01_mono : Monotone clamp01 :=
  fun _ _ h => min_le_min_left 1 (max_le_max_left 0 h)

lemma clamp01_of_nonpos {u : ℝ} (hu : u ≤ 0) : clamp01 u = 0 := by
  rw [clamp01, max_eq_left hu, min_eq_right zero_le_one]

lemma clamp01_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : clamp01 u = u := by
  rw [clamp01, max_eq_right hu0, min_eq_right hu1]

lemma clamp01_of_one_le {u : ℝ} (hu : 1 ≤ u) : clamp01 u = 1 := by
  rw [clamp01, max_eq_right (zero_le_one.trans hu), min_eq_left hu]

lemma abs_clamp01_sub_le (u v : ℝ) : |clamp01 u - clamp01 v| ≤ |u - v| := by
  have h1 : ∀ a b : ℝ, clamp01 a - clamp01 b ≤ |a - b| := by
    intro a b
    have hab : a ≤ b + |a - b| := by linarith [le_abs_self (a - b)]
    have hm : max 0 a ≤ max 0 b + |a - b| := by
      refine max_le ?_ ?_
      · linarith [le_max_left (0 : ℝ) b, abs_nonneg (a - b)]
      · linarith [le_max_right (0 : ℝ) b]
    have hmin : clamp01 a ≤ clamp01 b + |a - b| := by
      unfold clamp01
      rcases le_total (1 : ℝ) (max (0 : ℝ) b) with hb | hb
      · rw [min_eq_left hb]
        linarith [min_le_left (1 : ℝ) (max (0 : ℝ) a), abs_nonneg (a - b)]
      · rw [min_eq_right hb]
        exact (min_le_right (1 : ℝ) (max (0 : ℝ) a)).trans hm
    linarith
  rw [abs_le]
  refine ⟨?_, h1 u v⟩
  have h2 := h1 v u
  rw [abs_sub_comm] at h2
  linarith

/-- The angle profile `ϑ_S` of Section 14.1 as a function of the scaled distance `v`. -/
def cutoffProfile (v : ℝ) : ℝ :=
  (Real.pi / 2) * (clamp01 (4 - v)) ^ 3

/-- The retained hole amplitude `χ_S = cos ϑ_S` of Section 14.1. -/
def cutoffAmp (v : ℝ) : ℝ :=
  Real.cos (cutoffProfile v)

lemma cutoffProfile_of_le_three {v : ℝ} (hv : v ≤ 3) :
    cutoffProfile v = Real.pi / 2 := by
  rw [cutoffProfile, clamp01_of_one_le (by linarith), one_pow, mul_one]

lemma cutoffProfile_of_Icc {v : ℝ} (hv3 : 3 ≤ v) (hv4 : v ≤ 4) :
    cutoffProfile v = (Real.pi / 2) * (4 - v) ^ 3 := by
  rw [cutoffProfile, clamp01_of_mem_Icc (by linarith) (by linarith)]

lemma cutoffProfile_of_four_le {v : ℝ} (hv : 4 ≤ v) :
    cutoffProfile v = 0 := by
  rw [cutoffProfile, clamp01_of_nonpos (by linarith)]
  ring

lemma cutoffProfile_nonneg (v : ℝ) : 0 ≤ cutoffProfile v := by
  have hc := clamp01_nonneg (4 - v)
  have hp := Real.pi_pos
  unfold cutoffProfile
  positivity

lemma cutoffProfile_le_pi_div_two (v : ℝ) : cutoffProfile v ≤ Real.pi / 2 := by
  have hc0 := clamp01_nonneg (4 - v)
  have hc1 := clamp01_le_one (4 - v)
  have hpow : (clamp01 (4 - v)) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hc0 hc1 3
  rw [one_pow] at hpow
  unfold cutoffProfile
  nlinarith [Real.pi_pos]

lemma cutoffProfile_antitone : Antitone cutoffProfile := by
  intro v₁ v₂ hv
  unfold cutoffProfile
  have h1 : clamp01 (4 - v₂) ≤ clamp01 (4 - v₁) := clamp01_mono (by linarith)
  have h2 : (clamp01 (4 - v₂)) ^ 3 ≤ (clamp01 (4 - v₁)) ^ 3 :=
    pow_le_pow_left₀ (clamp01_nonneg _) h1 3
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

lemma cutoffAmp_of_le_three {v : ℝ} (hv : v ≤ 3) : cutoffAmp v = 0 := by
  rw [cutoffAmp, cutoffProfile_of_le_three hv, Real.cos_pi_div_two]

lemma cutoffAmp_of_four_le {v : ℝ} (hv : 4 ≤ v) : cutoffAmp v = 1 := by
  rw [cutoffAmp, cutoffProfile_of_four_le hv, Real.cos_zero]

lemma cutoffAmp_nonneg (v : ℝ) : 0 ≤ cutoffAmp v :=
  Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [cutoffProfile_nonneg v, Real.pi_pos], cutoffProfile_le_pi_div_two v⟩

lemma cutoffAmp_le_one (v : ℝ) : cutoffAmp v ≤ 1 :=
  Real.cos_le_one _

lemma sin_cutoffProfile_nonneg (v : ℝ) : 0 ≤ Real.sin (cutoffProfile v) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (cutoffProfile_nonneg v)
    ((cutoffProfile_le_pi_div_two v).trans (by linarith [Real.pi_pos]))

lemma clamp01_pow_six_le_sin_sq (v : ℝ) :
    (clamp01 (4 - v)) ^ 6 ≤ Real.sin (cutoffProfile v) ^ 2 := by
  have hc0 := clamp01_nonneg (4 - v)
  have hc1 := clamp01_le_one (4 - v)
  have h3_0 : 0 ≤ (clamp01 (4 - v)) ^ 3 := pow_nonneg hc0 3
  have h3_1 : (clamp01 (4 - v)) ^ 3 ≤ 1 := by
    simpa using pow_le_pow_left₀ hc0 hc1 3
  have hsin : (clamp01 (4 - v)) ^ 3 ≤ Real.sin (cutoffProfile v) :=
    Real.le_sin_mul h3_0 h3_1
  have hsq := pow_le_pow_left₀ h3_0 hsin 2
  simpa [← pow_mul] using hsq

lemma sin_sq_cutoffProfile_le (v : ℝ) :
    Real.sin (cutoffProfile v) ^ 2 ≤ (Real.pi / 2) ^ 2 * (clamp01 (4 - v)) ^ 6 := by
  have hs0 := sin_cutoffProfile_nonneg v
  have hs1 : Real.sin (cutoffProfile v) ≤ cutoffProfile v :=
    Real.sin_le (cutoffProfile_nonneg v)
  have hsq := pow_le_pow_left₀ hs0 hs1 2
  unfold cutoffProfile at hsq
  calc Real.sin (cutoffProfile v) ^ 2
      ≤ ((Real.pi / 2) * (clamp01 (4 - v)) ^ 3) ^ 2 := hsq
    _ = (Real.pi / 2) ^ 2 * (clamp01 (4 - v)) ^ 6 := by ring

lemma sin_sq_cutoffProfile_le_pow_four (v : ℝ) :
    Real.sin (cutoffProfile v) ^ 2 ≤ (Real.pi / 2) ^ 2 * (clamp01 (4 - v)) ^ 4 := by
  have hc0 := clamp01_nonneg (4 - v)
  have hc1 := clamp01_le_one (4 - v)
  have h64 : (clamp01 (4 - v)) ^ 6 ≤ (clamp01 (4 - v)) ^ 4 := by
    have h2 : (clamp01 (4 - v)) ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hc0 hc1 2
    nlinarith [pow_nonneg hc0 4]
  exact (sin_sq_cutoffProfile_le v).trans
    (mul_le_mul_of_nonneg_left h64 (sq_nonneg _))

lemma abs_cutoffProfile_sub_le (v₁ v₂ : ℝ) :
    |cutoffProfile v₁ - cutoffProfile v₂| ≤
      (3 * Real.pi / 2) * (max (clamp01 (4 - v₁)) (clamp01 (4 - v₂))) ^ 2 * |v₁ - v₂| := by
  let a := clamp01 (4 - v₁)
  let b := clamp01 (4 - v₂)
  let M := max a b
  have ha0 : 0 ≤ a := clamp01_nonneg _
  have hb0 : 0 ≤ b := clamp01_nonneg _
  have haM : a ≤ M := le_max_left a b
  have hbM : b ≤ M := le_max_right a b
  have hfactor : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  have hquad : a ^ 2 + a * b + b ^ 2 ≤ 3 * M ^ 2 := by
    have h1 : a ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ ha0 haM 2
    have h2 : b ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hb0 hbM 2
    have h3 : a * b ≤ M ^ 2 := by
      calc a * b ≤ M * M := mul_le_mul haM hbM hb0 (ha0.trans haM)
        _ = M ^ 2 := (sq M).symm
    linarith
  have hquad0 : 0 ≤ a ^ 2 + a * b + b ^ 2 := by positivity
  have hab : |a - b| ≤ |v₁ - v₂| := by
    have h := abs_clamp01_sub_le (4 - v₁) (4 - v₂)
    have heq : (4 - v₁) - (4 - v₂) = -(v₁ - v₂) := by ring
    rwa [heq, abs_neg] at h
  unfold cutoffProfile
  change |(Real.pi / 2) * a ^ 3 - (Real.pi / 2) * b ^ 3| ≤
    (3 * Real.pi / 2) * M ^ 2 * |v₁ - v₂|
  rw [← mul_sub, hfactor, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2),
    abs_of_nonneg hquad0]
  calc (Real.pi / 2) * (|a - b| * (a ^ 2 + a * b + b ^ 2))
      ≤ (Real.pi / 2) * (|v₁ - v₂| * (3 * M ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hab hquad hquad0 (abs_nonneg _)
    _ = (3 * Real.pi / 2) * M ^ 2 * |v₁ - v₂| := by ring

lemma abs_cutoffProfile_sub_le_of_dist {v₁ v₂ δ : ℝ} (h : |v₁ - v₂| ≤ δ) :
    |cutoffProfile v₁ - cutoffProfile v₂| ≤
      (3 * Real.pi / 2) * (min 1 (clamp01 (4 - v₁) + δ)) ^ 2 * |v₁ - v₂| := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h
  have hmax : max (clamp01 (4 - v₁)) (clamp01 (4 - v₂)) ≤ min 1 (clamp01 (4 - v₁) + δ) := by
    refine max_le ?_ ?_
    · exact le_min (clamp01_le_one _) (by linarith)
    · refine le_min (clamp01_le_one _) ?_
      have hc := abs_clamp01_sub_le (4 - v₂) (4 - v₁)
      have heq : (4 - v₂) - (4 - v₁) = v₁ - v₂ := by ring
      rw [heq] at hc
      linarith [(abs_le.mp (hc.trans h)).2]
  have h0 : 0 ≤ max (clamp01 (4 - v₁)) (clamp01 (4 - v₂)) :=
    (clamp01_nonneg _).trans (le_max_left _ _)
  refine (abs_cutoffProfile_sub_le v₁ v₂).trans ?_
  have hsq : (max (clamp01 (4 - v₁)) (clamp01 (4 - v₂))) ^ 2 ≤
      (min 1 (clamp01 (4 - v₁) + δ)) ^ 2 := pow_le_pow_left₀ h0 hmax 2
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq (by positivity)) (abs_nonneg _)

/-! ### Trigonometric and real Hilbert-space vector inequalities -/

/-- For `0 ≤ u ≤ t ≤ π/2`, `0 ≤ cos u - cos t ≤ sin t * (t - u)`. -/
theorem cos_sub_cos_le_sin_mul {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ Real.pi / 2) :
    0 ≤ Real.cos u - Real.cos t ∧ Real.cos u - Real.cos t ≤ Real.sin t * (t - u) := by
  have hId : Real.cos u - Real.cos t = 2 * Real.sin ((t + u) / 2) * Real.sin ((t - u) / 2) := by
    have h := Real.cos_sub_cos u t
    have hneg : (u - t) / 2 = -((t - u) / 2) := by ring
    have hadd : (u + t) / 2 = (t + u) / 2 := by ring
    rw [h, hadd, hneg, Real.sin_neg]
    ring
  have h1_0 : 0 ≤ (t + u) / 2 := by linarith
  have h1_le : (t + u) / 2 ≤ t := by linarith
  have h2_0 : 0 ≤ (t - u) / 2 := by linarith
  have hs1_0 : 0 ≤ Real.sin ((t + u) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h1_0 ((h1_le.trans ht).trans (by linarith [Real.pi_pos]))
  have hs2_0 : 0 ≤ Real.sin ((t - u) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h2_0 (by linarith [Real.pi_pos])
  have hs1 : Real.sin ((t + u) / 2) ≤ Real.sin t :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) ht h1_le
  have hs2 : Real.sin ((t - u) / 2) ≤ (t - u) / 2 := Real.sin_le h2_0
  rw [hId]
  refine ⟨by positivity, ?_⟩
  calc 2 * Real.sin ((t + u) / 2) * Real.sin ((t - u) / 2)
      = 2 * (Real.sin ((t + u) / 2) * Real.sin ((t - u) / 2)) := by ring
    _ ≤ 2 * (Real.sin t * ((t - u) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hs1 hs2 hs2_0 (hs1_0.trans hs1)) (by norm_num)
    _ = Real.sin t * (t - u) := by ring

theorem abs_cos_sub_cos_le_sin_mul {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ Real.pi / 2) :
    |Real.cos u - Real.cos t| ≤ Real.sin t * |t - u| := by
  obtain ⟨h0, hle⟩ := cos_sub_cos_le_sin_mul hu hut ht
  rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hut)]
  exact hle

section VectorInequality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Sharp discrete cutoff vector inequality for `0 ≤ u ≤ t ≤ π/2`:
`‖cos u • a₁ - cos t • a₂‖² ≤ (1 - ½ sin² t) ‖a₁ - a₂‖² + 2 (t - u)² ‖a₁‖²`. -/
theorem cutoff_vec_sq_le {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ Real.pi / 2)
    (a₁ a₂ : H) :
    ‖Real.cos u • a₁ - Real.cos t • a₂‖ ^ 2 ≤
      (1 - 1 / 2 * Real.sin t ^ 2) * ‖a₁ - a₂‖ ^ 2 + 2 * (t - u) ^ 2 * ‖a₁‖ ^ 2 := by
  obtain ⟨hd0, hd⟩ := cos_sub_cos_le_sin_mul hu hut ht
  set cx := Real.cos t
  set sx := Real.sin t
  set δ := Real.cos u - Real.cos t
  have hcx0 : 0 ≤ cx := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ht⟩
  have hsx0 : 0 ≤ sx := Real.sin_nonneg_of_nonneg_of_le_pi (hu.trans hut)
    (ht.trans (by linarith [Real.pi_pos]))
  have hcs : cx ^ 2 + sx ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have hcx1 : cx ^ 2 ≤ 1 := by nlinarith [sq_nonneg sx]
  have hδsq : δ ^ 2 ≤ sx ^ 2 * (t - u) ^ 2 := by
    have h := pow_le_pow_left₀ hd0 hd 2
    simpa [mul_pow] using h
  have hsplit : Real.cos u • a₁ - Real.cos t • a₂ = cx • (a₁ - a₂) + δ • a₁ := by
    dsimp only [cx, δ]
    rw [smul_sub, sub_smul]
    abel
  have hnorm : ‖cx • (a₁ - a₂) + δ • a₁‖ ^ 2 =
      cx ^ 2 * ‖a₁ - a₂‖ ^ 2 + 2 * (cx * δ * ⟪a₁ - a₂, a₁⟫_ℝ) + δ ^ 2 * ‖a₁‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg hcx0, Real.norm_of_nonneg hd0, mul_pow, mul_pow]
    ring
  have hinner : cx * δ * ⟪a₁ - a₂, a₁⟫_ℝ ≤
      cx * sx * (t - u) * ‖a₁ - a₂‖ * ‖a₁‖ := by
    have h1 : ⟪a₁ - a₂, a₁⟫_ℝ ≤ ‖a₁ - a₂‖ * ‖a₁‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm (a₁ - a₂) a₁)
    have h2 : cx * δ * ⟪a₁ - a₂, a₁⟫_ℝ ≤ cx * δ * (‖a₁ - a₂‖ * ‖a₁‖) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hcx0 hd0)
    have h3 : cx * δ * (‖a₁ - a₂‖ * ‖a₁‖) ≤ cx * (sx * (t - u)) * (‖a₁ - a₂‖ * ‖a₁‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hcx0) (by positivity)
    linarith [show cx * (sx * (t - u)) * (‖a₁ - a₂‖ * ‖a₁‖) =
      cx * sx * (t - u) * ‖a₁ - a₂‖ * ‖a₁‖ by ring]
  have hamgm : 2 * (cx * sx * (t - u) * ‖a₁ - a₂‖ * ‖a₁‖) ≤
      1 / 2 * sx ^ 2 * ‖a₁ - a₂‖ ^ 2 + 2 * cx ^ 2 * (t - u) ^ 2 * ‖a₁‖ ^ 2 := by
    nlinarith [sq_nonneg (sx * ‖a₁ - a₂‖ - 2 * cx * (t - u) * ‖a₁‖)]
  rw [hsplit, hnorm]
  have h1 : 2 * (cx * δ * ⟪a₁ - a₂, a₁⟫_ℝ) ≤
      1 / 2 * sx ^ 2 * ‖a₁ - a₂‖ ^ 2 + 2 * cx ^ 2 * (t - u) ^ 2 * ‖a₁‖ ^ 2 := by
    linarith [hinner, hamgm]
  have h2 : δ ^ 2 * ‖a₁‖ ^ 2 ≤ sx ^ 2 * (t - u) ^ 2 * ‖a₁‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hδsq (sq_nonneg ‖a₁‖)
  have h3 : (2 * cx ^ 2 + sx ^ 2) * ((t - u) ^ 2 * ‖a₁‖ ^ 2) ≤
      2 * ((t - u) ^ 2 * ‖a₁‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith [hcs, hcx1]) (by positivity)
  have h4 : (cx ^ 2 + 1 / 2 * sx ^ 2) * ‖a₁ - a₂‖ ^ 2 =
      (1 - 1 / 2 * sx ^ 2) * ‖a₁ - a₂‖ ^ 2 := by
    congr 1; linarith [hcs]
  linarith [h1, h2, h3, h4]

/-- Section 14.1 form with coefficient `3` on the gradient term. -/
theorem cutoff_vec_sq_le_three {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ Real.pi / 2)
    (a₁ a₂ : H) :
    ‖Real.cos u • a₁ - Real.cos t • a₂‖ ^ 2 ≤
      (1 - 1 / 2 * Real.sin t ^ 2) * ‖a₁ - a₂‖ ^ 2 + 3 * (t - u) ^ 2 * ‖a₁‖ ^ 2 :=
  (cutoff_vec_sq_le hu hut ht a₁ a₂).trans
    (by nlinarith [sq_nonneg (t - u), sq_nonneg ‖a₁‖])

/-- Symmetric bond version for arbitrary `u, t ∈ [0, π/2]`. -/
theorem cutoff_vec_sq_le_symm {u t : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 2) (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 2)
    (a₁ a₂ : H) :
    ‖Real.cos u • a₁ - Real.cos t • a₂‖ ^ 2 ≤
      (1 - 1 / 2 * max (Real.sin u ^ 2) (Real.sin t ^ 2)) * ‖a₁ - a₂‖ ^ 2 +
        2 * (t - u) ^ 2 * (if u ≤ t then ‖a₁‖ ^ 2 else ‖a₂‖ ^ 2) := by
  by_cases hut : u ≤ t
  · rw [ite_eq_left hut]
    have hmax : max (Real.sin u ^ 2) (Real.sin t ^ 2) = Real.sin t ^ 2 := by
      apply max_eq_right
      have hs0 : 0 ≤ Real.sin u :=
        Real.sin_nonneg_of_nonneg_of_le_pi hu0 (hu1.trans (by linarith [Real.pi_pos]))
      have hs : Real.sin u ≤ Real.sin t :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) ht1 hut
      exact pow_le_pow_left₀ hs0 hs 2
    rw [hmax]
    exact cutoff_vec_sq_le hu0 hut ht1 a₁ a₂
  · rw [ite_eq_right hut]
    have htu : t ≤ u := le_of_not_ge hut
    have hmax : max (Real.sin u ^ 2) (Real.sin t ^ 2) = Real.sin u ^ 2 := by
      apply max_eq_left
      have hs0 : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_nonneg_of_le_pi ht0 (ht1.trans (by linarith [Real.pi_pos]))
      have hs : Real.sin t ≤ Real.sin u :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu1 htu
      exact pow_le_pow_left₀ hs0 hs 2
    rw [hmax, norm_sub_rev (Real.cos u • a₁) (Real.cos t • a₂),
      norm_sub_rev a₁ a₂, show (t - u) ^ 2 = (u - t) ^ 2 by ring]
    exact cutoff_vec_sq_le ht0 htu hu1 a₂ a₁

end VectorInequality

/-! ### Complex two-spinor versions for Section 15 -/

/-- Complex 2-spinor cutoff inequality for `HubbardTexture.sq2`, `0 ≤ u ≤ t ≤ π/2`. -/
theorem cutoff_sq2_le {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ Real.pi / 2)
    (a₁ a₂ : Spinor) :
    sq2 (fun j => (Real.cos u : ℂ) * a₁ j - (Real.cos t : ℂ) * a₂ j) ≤
      (1 - 1 / 2 * Real.sin t ^ 2) * sq2 (fun j => a₁ j - a₂ j) +
        2 * (t - u) ^ 2 * sq2 a₁ := by
  have hreal (j : Fin 2) :
      ‖(Real.cos u : ℂ) * a₁ j - (Real.cos t : ℂ) * a₂ j‖ ^ 2 ≤
        (1 - 1 / 2 * Real.sin t ^ 2) * ‖a₁ j - a₂ j‖ ^ 2 +
          2 * (t - u) ^ 2 * ‖a₁ j‖ ^ 2 := by
    simpa [Complex.real_smul] using cutoff_vec_sq_le hu hut ht (a₁ j) (a₂ j)
  unfold sq2
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) fun j _ => hreal j
  simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using hs

/-- Symmetric complex 2-spinor cutoff inequality for `u, t ∈ [0, π/2]`. -/
theorem cutoff_sq2_le_symm {u t : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 2) (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 2)
    (a₁ a₂ : Spinor) :
    sq2 (fun j => (Real.cos u : ℂ) * a₁ j - (Real.cos t : ℂ) * a₂ j) ≤
      (1 - 1 / 2 * max (Real.sin u ^ 2) (Real.sin t ^ 2)) * sq2 (fun j => a₁ j - a₂ j) +
        2 * (t - u) ^ 2 * (if u ≤ t then sq2 a₁ else sq2 a₂) := by
  by_cases hut : u ≤ t
  · rw [ite_eq_left hut]
    have hmax : max (Real.sin u ^ 2) (Real.sin t ^ 2) = Real.sin t ^ 2 := by
      apply max_eq_right
      have hs0 : 0 ≤ Real.sin u :=
        Real.sin_nonneg_of_nonneg_of_le_pi hu0 (hu1.trans (by linarith [Real.pi_pos]))
      have hs : Real.sin u ≤ Real.sin t :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) ht1 hut
      exact pow_le_pow_left₀ hs0 hs 2
    rw [hmax]
    exact cutoff_sq2_le hu0 hut ht1 a₁ a₂
  · rw [ite_eq_right hut]
    have htu : t ≤ u := le_of_not_ge hut
    have hmax : max (Real.sin u ^ 2) (Real.sin t ^ 2) = Real.sin u ^ 2 := by
      apply max_eq_left
      have hs0 : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_nonneg_of_le_pi ht0 (ht1.trans (by linarith [Real.pi_pos]))
      have hs : Real.sin t ≤ Real.sin u :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu1 htu
      exact pow_le_pow_left₀ hs0 hs 2
    have hrev1 : sq2 (fun j => (Real.cos u : ℂ) * a₁ j - (Real.cos t : ℂ) * a₂ j) =
        sq2 (fun j => (Real.cos t : ℂ) * a₂ j - (Real.cos u : ℂ) * a₁ j) := by
      unfold sq2
      exact Finset.sum_congr rfl fun j _ => by rw [norm_sub_rev]
    have hrev2 : sq2 (fun j => a₁ j - a₂ j) = sq2 (fun j => a₂ j - a₁ j) := by
      unfold sq2
      exact Finset.sum_congr rfl fun j _ => by rw [norm_sub_rev]
    rw [hmax, hrev1, hrev2, show (t - u) ^ 2 = (u - t) ^ 2 by ring]
    exact cutoff_sq2_le ht0 htu hu1 a₂ a₁

end WeakExchange
