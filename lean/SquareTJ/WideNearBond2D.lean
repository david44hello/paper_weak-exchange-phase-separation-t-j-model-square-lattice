-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutBond
public import WeakExchange.JointHotCutDensity
import Mathlib

/-!
# A hop through the surface with an attenuated exterior weight and two cutoffs
(`SquareTJ.WideNearBond2D`)

The transfer of the wide window multiplies the exterior amplitude next to the surface by a complex
number of modulus at most one. The hot cutoff multiplies the interior amplitude by `c` and the
exterior one by `r`. The resulting quadratic form is bounded by twice the original one and the
square of `r - c`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Near

open WeakExchange WeakExchange.JointState WeakExchange.HotCubes
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped InnerProductSpace ComplexConjugate

section Algebra

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (u : TJConf B → Fock E)

lemma outer_real_smul (y : E) (r : ℝ) (t : ℂ) :
    outerWeight y ((r : ℂ) * t) u = r ^ 2 * outerWeight y t u := by
  simp only [outerWeight, Finset.mul_sum, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, mul_assoc]

lemma cross_real_smul (v : Spinor) (x : B) (y : E) (r : ℝ) (t : ℂ) :
    sideCross v ((r : ℂ) * t) x y u = r * sideCross v t x y u := by
  unfold sideCross
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_smul, inner_smul_left, Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul]
  · rw [mul_zero]

lemma outer_le_one (y : E) {t : ℂ} (ht : ‖t‖ ≤ 1) : outerWeight y t u ≤ outerWeight y 1 u := by
  unfold outerWeight
  refine Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [norm_smul, one_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) ht

/-- The form with the interior multiplier `c` and the exterior multiplier `r * t`. -/
def cutBond (v : Spinor) (t : ℂ) (x : B) (y : E) (c r : ℝ) : ℝ :=
  c ^ 2 * sideWeight x u + r ^ 2 * outerWeight y t u - 2 * c * r * sideCross v t x y u

lemma cutBond_nonneg (v : Spinor) (hv : sq2 v = 1) (t : ℂ) (x : B) (y : E) (c r : ℝ) :
    0 ≤ cutBond u v t x y c r := by
  by_cases h : c = 0
  · simp only [cutBond, h, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, mul_zero, sub_zero]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have he : cutBond u v t x y c r = c ^ 2 * crossCost v (((r / c : ℝ) : ℂ) * t) x y u := by
    rw [cutBond, crossCost, outer_real_smul, cross_real_smul]
    field_simp
  rw [he]
  exact mul_nonneg (sq_nonneg _) (JointHotCut.cross_nonneg u v hv x y _)

/-- The cutoffs cost twice the original form and the square of their difference. -/
lemma cutBond_le (v : Spinor) (hv : sq2 v = 1) {t : ℂ} (ht : ‖t‖ ≤ 1) (x : B) (y : E) {c : ℝ}
    (hc : c ^ 2 ≤ 1) (r : ℝ) :
    cutBond u v t x y c r ≤
      2 * crossCost v t x y u + 2 * (r - c) ^ 2 * outerWeight y 1 u := by
  have h := cutBond_nonneg u v hv t x y c (2 * c - r)
  have hk := mul_le_mul_of_nonneg_right hc (JointHotCut.cross_nonneg u v hv x y t)
  have ho := mul_le_mul_of_nonneg_left (outer_le_one u y ht) (by positivity : 0 ≤ 2 * (r - c) ^ 2)
  unfold cutBond at h ⊢
  unfold crossCost at hk ⊢
  linarith only [h, hk, ho]

lemma cutBond_zero (v : Spinor) (t : ℂ) (x : B) (y : E) : cutBond u v t x y 0 0 = 0 := by
  simp [cutBond]

theorem sum_cut_cross {p : Finset B → ℝ} (hp : ∀ A, p A * p A = 1) (σ : Fin 2) (θ : B → ℝ)
    (v : Spinor) (t : ℂ) (x : B) (y : E) (r : ℝ) :
    ∑ A, crossCost v ((r : ℂ) * t) x y (JointHotCut.cut p σ θ u A) =
      cutBond u v t x y (Real.cos (θ x)) r := by
  simp only [crossCost, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [JointHotCut.inside_cut hp, JointHotCut.outer_cut hp, JointHotCut.cross_cut hp,
    outer_real_smul, cross_real_smul, cutBond]
  ring

end Algebra

section Side

variable {d : Dim} {L : ℕ} [NeZero L] {I : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The crossing energy of the modified side at one bond is the form with both cutoffs. -/
theorem sum_removed_cross (s : Side I τ P ι κ) (R : ℝ) (S : Region d L) (σ : Fin 2)
    (ω : ReadSpace I τ P ι) (v : Spinor) (t : ℂ) (x : ↥I) (y : ↥Iᶜ) (r : ℝ) :
    (∑ j, crossCost v ((r : ℂ) * t) x y ((JointHotCut.removed s R S σ).f ω j)) =
      ∑ i, cutBond (s.f ω i) v t x y (globalChiS R S x.val) r := by
  rw [JointHotCut.sum_removed s R S σ ω (crossCost v ((r : ℂ) * t) x y)
    (by simp [crossCost, sideWeight, outerWeight, sideCross])]
  have he : Real.cos (JointHotCut.insideAngle I R S x) = globalChiS R S x.val :=
    chiS_eq_globalChiS_of_mem_I R S I x.property
  simp_rw [sum_cut_cross _ (JointHotCut.auxSign_sq I), he]

end Side

end SquareTJ.Wide.Near
