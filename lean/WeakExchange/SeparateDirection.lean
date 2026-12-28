-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.WhitneyTexture
import Mathlib

/-! # Spin textures with a direction independent of the amplitude kernel

The field may come from a wider averaging window, even on boundary sites.
No symmetry or normalization of a direction kernel is used here. -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardFerro HubbardSurface HubbardDoping.Spin
open scoped Matrix

variable {d : Dim} {L : ℕ} {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ}
  {ϑ : ℝ → ℝ} {K : ℝ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

def directionG (ϑ : ℝ → ℝ) (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (N : Sites d L → BlochDir) (F : Sites d L → SpinorVec H) (x : Sites d L) : SpinorVec H :=
  matActSpinor (textureMat ϑ (N x)) (avgOp E S F x)

def directionT (ϑ : ℝ → ℝ) (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (N : Sites d L → BlochDir) (χ ξ : Sites d L → Spinor) (g : Sites d L → H)
    (x : Sites d L) : H :=
  (ϑ ‖N x‖ : ℂ) • spinorInner (star (ξ x)) (avgOp E S (embedConjSpinor χ g) x)

theorem direction_factor (hϑ : IsTextureCutoff ϑ K) (N : Sites d L → BlochDir)
    (χ ξ : Sites d L → Spinor) (g : Sites d L → H) (x : Sites d L)
    (hξ : ∑ i, ‖ξ x i‖ ^ 2 = 1)
    (hd : 1/2 < ‖N x‖ → blochDir (ξ x) = ‖N x‖⁻¹ • N x) :
    directionG ϑ E S N (embedConjSpinor χ g) x =
      embedSpinor (star (ξ x)) (directionT ϑ E S N χ ξ g x) := by
  unfold directionG directionT embedSpinor spinorInner
  rw [← textureMat_eq_of_spinor hϑ (N x) hξ hd]
  ext i
  simp only [matActSpinor_apply, Matrix.smul_apply, rankOneProj, Matrix.of_apply, smul_eq_mul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  ring

theorem direction_contraction (hϑ : IsTextureCutoff ϑ K) (hS : IsAveragingKernel E S)
    (N : Sites d L → BlochDir) (χ ξ : Sites d L → Spinor)
    (hχ : ∀ x ∈ E, ∑ i, ‖χ x i‖ ^ 2 = 1) (hξ : ∀ x ∈ E, ∑ i, ‖ξ x i‖ ^ 2 = 1)
    (hd : ∀ x ∈ E, 1/2 < ‖N x‖ → blochDir (ξ x) = ‖N x‖⁻¹ • N x)
    (g : Sites d L → H) :
    ∑ x ∈ E, ‖directionT ϑ E S N χ ξ g x‖ ^ 2 ≤ ∑ x ∈ E, ‖g x‖ ^ 2 := by
  refine le_trans ?_ ((avgOp_l2_le hS (embedConjSpinor χ g)).trans_eq ?_)
  · refine Finset.sum_le_sum fun x hx => ?_
    rw [← norm_embedSpinor_sq (star_spinor_unit (hξ x hx)),
      ← direction_factor hϑ N χ ξ g x (hξ x hx) (hd x hx)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_textureMat_act_le hϑ (N x) _) _
  · exact Finset.sum_congr rfl fun x hx => norm_embedSpinor_sq (star_spinor_unit (hχ x hx)) (g x)

/-- Exact boundary factor even if the smoothed direction differs from the cell spin. -/
theorem direction_boundary [DecidableEq (Sites d L)] (ϑ : ℝ → ℝ)
    (N : Sites d L → BlochDir) (χ ξ : Sites d L → Spinor) (g : Sites d L → H)
    {x : Sites d L} (hid : IsIdentityAt E S x) :
    directionT ϑ E S N χ ξ g x = (ϑ ‖N x‖ : ℂ) • (ip (χ x) (ξ x) • g x) := by
  unfold directionT spinorInner ip dotProduct
  rw [avgOp_eq_self_of_isIdentityAt hid, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [embedConjSpinor, embedSpinor, Pi.star_apply, star_star, smul_smul, mul_comm]

/-- Lemma 10.1 on any chosen bonds, with no averaging hypothesis on the direction field. -/
theorem direction_gradient (hϑ : IsTextureCutoff ϑ K) (hS : IsAveragingKernel E S)
    (N : Sites d L → BlochDir) (F : Sites d L → SpinorVec H) (B : Finset (Sites d L × Sites d L)) :
    ∑ e ∈ B, ‖directionG ϑ E S N F e.1 - directionG ϑ E S N F e.2‖ ^ 2 ≤
      2 * (∑ e ∈ B, ‖avgOp E S F e.1 - avgOp E S F e.2‖ ^ 2) +
        (2 * (K+2) ^ 2) * ∑ e ∈ B, ‖N e.1 - N e.2‖ ^ 2 *
          avgOp E S (fun z => ‖F z‖ ^ 2) e.1 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ⟨x,y⟩ _ => ?_
  let M := fun z => textureMat ϑ (N z)
  let G := avgOp E S F
  have he : directionG ϑ E S N F x - directionG ϑ E S N F y =
      matActSpinor (M y) (G x - G y) + matActSpinor (M x - M y) (G x) := by
    rw [matActSpinor_sub_right, matActSpinor_sub_left]
    unfold directionG M G
    abel
  dsimp only
  rw [he]
  have hn := (norm_add_le _ _).trans (add_le_add
    (norm_textureMat_act_le hϑ (N y) (G x - G y))
    (norm_textureMat_sub_act_le hϑ (N x) (N y) (G x)))
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  have ha := norm_avgOp_sq_le hS F x
  have hb := mul_le_mul_of_nonneg_left ha
    (show 0 ≤ ((K+2) * ‖N x - N y‖)^2 by positivity)
  dsimp only [G] at *
  nlinarith only [hb, sq_nonneg (‖avgOp E S F x - avgOp E S F y‖ -
    (K+2) * ‖N x - N y‖ * ‖avgOp E S F x‖)]

end WeakExchange
