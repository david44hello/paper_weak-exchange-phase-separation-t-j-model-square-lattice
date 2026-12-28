-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutCross
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open HubbardTexture (sq2)
open scoped InnerProductSpace ComplexConjugate
variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {p : Finset B → ℝ} (hp : ∀ A, p A * p A = 1)
    (σ : Fin 2) (θ : B → ℝ) (u : TJConf B → Fock E)

lemma outer_scale (y : E) (t : ℝ) :
    outerWeight y (t:ℂ) u = t^2 * outerWeight y 1 u := by
  simp only [outerWeight,Finset.mul_sum,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,norm_one,one_mul]

lemma cross_scale (v : Spinor) (x : B) (y : E) (t : ℝ) :
    sideCross v (t:ℂ) x y u = t * sideCross v 1 x y u := by
  unfold sideCross
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [one_smul,inner_smul_left,Complex.conj_ofReal,mul_left_comm]
    simp
  · rw [mul_zero]

lemma cross_nonneg (v : Spinor) (hv : sq2 v = 1) (x : B) (y : E) (t : ℂ) :
    0 ≤ crossCost v t x y u := by
  rw [crossCost_eq v hv]
  refine Finset.sum_nonneg fun a _ => ?_
  split
  · refine add_nonneg ?_ (sq_nonneg _)
    exact Finset.sum_nonneg fun Y _ => by
      split
      · apply sq_nonneg
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

/-- The quadratic form with separate multipliers at both ends of the hop. -/
def bond (v : Spinor) (x : B) (y : E) (u : TJConf B → Fock E) (c t : ℝ) : ℝ :=
  c^2 * sideWeight x u + t^2 * outerWeight y 1 u - 2 * c * t * sideCross v 1 x y u

lemma bond_nonneg (v : Spinor) (hv : sq2 v = 1) (x : B) (y : E) (c t : ℝ) :
    0 ≤ bond v x y u c t := by
  by_cases h : c = 0
  · simp only [bond,h,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add,mul_zero,sub_zero]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have he : bond v x y u c t = c^2 * crossCost v ((t/c:ℝ):ℂ) x y u := by
    rw [bond,crossCost,outer_scale,cross_scale]
    field_simp
  rw [he]
  exact mul_nonneg (sq_nonneg _) (cross_nonneg u v hv x y _)

/-- No interior density enters the error term. The discarded square uses
the reflected exterior multiplier. -/
lemma bond_le (v : Spinor) (hv : sq2 v = 1) (x : B) (y : E) {c : ℝ} (hc : c^2 ≤ 1) (t : ℝ) :
    bond v x y u c t ≤ 2 * crossCost v 1 x y u + 2 * (t-c)^2 * outerWeight y 1 u := by
  have h := bond_nonneg u v hv x y c (2*c-t)
  have hk := mul_le_mul_of_nonneg_right hc (cross_nonneg u v hv x y 1)
  unfold bond at h ⊢
  unfold crossCost at hk ⊢
  linarith only [h,hk]

include hp in
theorem bond_eq (v : Spinor) (x : B) (y : E) (t : ℝ) :
    ∑ A, crossCost v (t:ℂ) x y (cut p σ θ u A) =
      bond v x y u (Real.cos (θ x)) t := by
  simp only [crossCost,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [inside_cut hp,outer_cut hp,cross_cut hp,outer_scale,cross_scale,bond]
  ring

end WeakExchange.JointHotCut
