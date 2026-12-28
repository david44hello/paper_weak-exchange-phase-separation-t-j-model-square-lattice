-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardCoexistence.Phys.Gauge
public import HubbardCoexistence.Phys.Localize.Moves
import Mathlib

/-!
# Lemma 3.1. Labels in a binary tree

Each node reads only the set of vacancies. The Hilbert space allows a
purifying factor. The diagonal shift is arbitrary, since it includes
the volume and chemical-potential terms at fixed hole number.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence.Phys
open scoped InnerProductSpace

/-- A finite adaptive sequence of binary angle measurements. -/
inductive LabelTree (X : Type*) where
  | leaf
  | fork (β : X → ℝ) (left right : LabelTree X)

namespace LabelTree

variable {X : Type*}

/-- Sum over leaves, multiplying by the cosine or sine on the path to each. -/
def leaves (F : (X → ℝ) → ℝ) : LabelTree X → (X → ℝ) → ℝ
  | leaf, θ => F θ
  | fork β a b, θ =>
    leaves F a (fun x => Real.cos (β x) * θ x) +
    leaves F b (fun x => Real.sin (β x) * θ x)

/-- Sum over internal nodes. Each term sees the angle and the product
of the factors strictly above this node. -/
def nodes (F : (X → ℝ) → (X → ℝ) → ℝ) : LabelTree X → (X → ℝ) → ℝ
  | leaf, _ => 0
  | fork β a b, θ =>
    F β θ + nodes F a (fun x => Real.cos (β x) * θ x) +
      nodes F b (fun x => Real.sin (β x) * θ x)

lemma partition (T : LabelTree X) (x : X) (θ : X → ℝ) :
    leaves (fun w => w x ^ 2) T θ = θ x ^ 2 := by
  induction T generalizing θ with
  | leaf => rfl
  | fork β a b ha hb =>
    rw [leaves, ha, hb, mul_pow, mul_pow, ← add_mul, Real.cos_sq_add_sin_sq, one_mul]

/-- Iterating the single-read estimate adds the cost at each node only
with the mass that reaches it. -/
lemma iterate (T : LabelTree X) (G : (X → ℝ) → ℝ)
    (P : (X → ℝ) → (X → ℝ) → ℝ)
    (split : ∀ β θ : X → ℝ,
      G (fun x => Real.cos (β x) * θ x) + G (fun x => Real.sin (β x) * θ x) ≤
        G θ + P β θ) (θ : X → ℝ) :
    leaves G T θ ≤ G θ + nodes P T θ := by
  induction T generalizing θ with
  | leaf => simp [leaves, nodes]
  | fork β a b ha hb =>
    rw [leaves, nodes]
    refine (add_le_add (ha _) (hb _)).trans ?_
    linarith only [split β θ]

end LabelTree

section Form
variable {X : Type*} [Fintype X] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The trigonometric error in a single matrix element. -/
private lemma angle_error (a u v : ℝ) (p q : H) :
    a * ⟪Real.cos u • p, Real.cos v • q⟫_ℝ +
      a * ⟪Real.sin u • p, Real.sin v • q⟫_ℝ ≤
    a * ⟪p, q⟫_ℝ + (‖p‖ ^ 2 + ‖q‖ ^ 2) * (|a| * (u - v) ^ 2) / 4 := by
  have hb : |⟪p, q⟫_ℝ| ≤ (‖p‖ ^ 2 + ‖q‖ ^ 2) / 2 :=
    (abs_real_inner_le_norm p q).trans (by nlinarith [sq_nonneg (‖p‖ - ‖q‖)])
  have he : |1 - Real.cos (u - v)| ≤ (u - v) ^ 2 / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith [Real.one_sub_sq_div_two_le_cos (x := u - v)]
  have h := (le_abs_self (-(a * ⟪p, q⟫_ℝ * (1 - Real.cos (u - v)))))
  rw [abs_neg, abs_mul, abs_mul] at h
  have h' := h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hb (abs_nonneg a)) he
    (abs_nonneg _) (by positivity))
  rw [Real.cos_sub] at h'
  simp only [real_inner_smul_left, real_inner_smul_right]
  linarith only [h']

def weigh (w : X → ℝ) (f : X → H) : X → H := fun x => w x • f x

lemma norm_split (β : X → ℝ) (f : X → H) :
    nsq (weigh (Real.cos ∘ β) f) + nsq (weigh (Real.sin ∘ β) f) = nsq f := by
  unfold nsq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [weigh, Function.comp_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← add_mul, Real.cos_sq_add_sin_sq, one_mul]

/-- The form estimate for any symmetric real matrix. -/
theorem form_split (A : X → X → ℝ) (hA : ∀ x y, A x y = A y x) (β : X → ℝ) (f : X → H) :
    qf A (weigh (Real.cos ∘ β) f) + qf A (weigh (Real.sin ∘ β) f) ≤ qf A f +
      (∑ y, ‖f y‖ ^ 2 * ∑ x, |A x y| * (β x - β y) ^ 2) / 2 := by
  let c := fun x y => |A x y| * (β x - β y) ^ 2
  have hc : ∀ x y, c x y = c y x := by
    intro x y
    unfold c
    rw [hA x y, sub_sq_comm]
  have hsym : (∑ x, ∑ y, ‖f x‖ ^ 2 * c x y) = ∑ x, ∑ y, ‖f y‖ ^ 2 * c x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [hc x y]
  have herr : (∑ y, ‖f y‖ ^ 2 * ∑ x, c x y) / 2 =
      ∑ x, ∑ y, (‖f x‖ ^ 2 + ‖f y‖ ^ 2) * c x y / 4 := by
    simp_rw [Finset.mul_sum, add_mul, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [hsym, Finset.sum_comm (f := fun y x => ‖f y‖ ^ 2 * c x y)]
    ring
  rw [herr]
  unfold qf
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun y _ => angle_error _ _ _ _ _

end Form

end WeakExchange
