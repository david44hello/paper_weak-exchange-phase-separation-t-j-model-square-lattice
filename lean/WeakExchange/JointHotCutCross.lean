-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutTrace
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open scoped InnerProductSpace ComplexConjugate
variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {p : Finset B → ℝ} (hp : ∀ A, p A * p A = 1)
    (σ : Fin 2) (θ : B → ℝ) (u : TJConf B → Fock E)

/-- The shared trigonometric product at all sites other than the hopping site. -/
def restWeight (θ : B → ℝ) (A : Finset B) (x : B) (a : TJConf B) : ℝ :=
  (∏ z ∈ A, Real.sin (θ z)) * ∏ w ∈ (holes a).erase x, Real.cos (θ w)

lemma sum_rest (x : B) (F : TJConf B → ℝ) :
    (∑ A, ∑ a : TJConf B, if ValidRemoval σ A a then
      (if a x = none then (restWeight θ A x a)^2 * F (unfillHoles A a) else 0)
       else 0) = ∑ a, if a x = none then F a else 0 := by
  simp_rw [sum_validRemoval_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a x = none
  · have hf : (Finset.univ.filter fun A : Finset B =>
        A ⊆ holes a ∧ fillHoles σ A a x = none) = ((holes a).erase x).powerset := by
      ext A
      by_cases hx : x ∈ A <;> simp [fillHoles,hx,h,Finset.mem_powerset,Finset.subset_erase]
    rw [ite_eq_left h,← Finset.sum_filter,← Finset.sum_filter,Finset.filter_filter,hf]
    refine Eq.trans ?_ ((congrArg (· * F a) (sum_powerset_sin_cos_sq θ ((holes a).erase x))).trans
      (one_mul _))
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun A hA => ?_
    obtain ⟨hs,_⟩ := Finset.subset_erase.mp (Finset.mem_powerset.mp hA)
    rw [unfillHoles_fillHoles σ hs,restWeight,holes_fillHoles,
      show (holes a \ A).erase x = (holes a).erase x \ A by ext; simp; tauto]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun A _ => ?_
    by_cases hx : x ∈ A <;> simp [fillHoles,hx,h]

lemma signs (A : Finset B) {a : TJConf B} (hv : ValidRemoval σ A a)
    (x : B) (hx : a x = none) (s : Fin 2) :
    let b := Function.update a x (some s)
    crossSign x a * (remSign (stdSign B) A b * remWeight θ A b * (-1)^A.card) *
      (remSign (stdSign B) A a * remWeight θ A a) =
    Real.cos (θ x) * (restWeight θ A x a)^2 * crossSign x (unfillHoles A a) := by
  intro b
  have hxm := Exclusion.mem_holes.mpr hx
  have hd := (disjoint_holes_of_validRemoval hv).symm
  have hxa := Finset.disjoint_left.mp hd hxm
  have heb : holes b = (holes a).erase x := holes_fill a x s
  have hsign : remSign (stdSign B) A a =
      (∏ z ∈ A, (stdSign B).sgn z x) * remSign (stdSign B) A b := by
    rw [remSign,remSign,heb,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun z _ => (Finset.mul_prod_erase _ _ hxm).symm
  have hw : remWeight θ A a = Real.cos (θ x) * restWeight θ A x a := by
    unfold remWeight restWeight
    rw [← Finset.mul_prod_erase _ (fun z => Real.cos (θ z)) hxm]
    ring
  have hw' : remWeight θ A b = restWeight θ A x a := by rw [remWeight,heb]; rfl
  have hcross : crossSign x (unfillHoles A a) = crossSign x a * (-1)^A.card *
      (∏ z ∈ A, (stdSign B).sgn z x) := by
    have he : (holes (unfillHoles A a)).erase x = (holes a).erase x ∪ A := by
      rw [holes_unfillHoles]
      ext z
      by_cases h : z = x <;> simp [h,hxa]
    have hdis := hd.mono_left (Finset.erase_subset x _)
    rw [crossSign,he,Finset.card_union_of_disjoint hdis,pow_add,crossSign,
        jwSign_eq_prod_stdSign,jwSign_eq_prod_stdSign,Finset.prod_union hdis]
    ring
  rw [hsign,hw,hw',hcross]
  linear_combination (crossSign x a * (-1)^A.card * (∏ z ∈ A, (stdSign B).sgn z x) *
    Real.cos (θ x) * (restWeight θ A x a)^2) * remSign_sq_eq_one (stdSign B) A b

def crossTerm (v : Spinor) (t : ℂ) (x : B) (y : E) (u : TJConf B → Fock E)
    (a : TJConf B) (s : Fin 2) :=
  ((crossSign x a : ℂ) * v s *
    ⟪t • annihilate y (u (Function.update a x (some s))), u a⟫_ℂ).re

include hp in
lemma cross_term_cut (v : Spinor) (t : ℂ) (x : B) (y : E) (A : Finset B)
    (a : TJConf B) (hv : ValidRemoval σ A a) (hx : a x = none) (s : Fin 2) :
    crossTerm v t x y (cut p σ θ u A) a s =
      (restWeight θ A x a)^2 * (Real.cos (θ x) * crossTerm v t x y u (unfillHoles A a) s) := by
  have hxa := Finset.disjoint_left.mp (disjoint_holes_of_validRemoval hv).symm
    (Exclusion.mem_holes.mpr hx)
  have hb : ValidRemoval σ A (Function.update a x (some s)) := by
    intro z hz
    rw [Function.update_of_ne (show z ≠ x from fun h => hxa (h ▸ hz)),hv z hz]
  have hu : unfillHoles A (Function.update a x (some s)) =
      Function.update (unfillHoles A a) x (some s) := by
    funext z
    by_cases he : z = x <;> simp [unfillHoles,he,hxa]
  have hsg := signs σ θ A hv x hx s
  dsimp only at hsg
  have hre (r : ℝ) (z : ℂ) : ((r:ℂ)*z).re = r*z.re := by simp
  unfold crossTerm
  rw [cut,ite_eq_left hb,cut,ite_eq_left hv,hu,annihilate_scaled_twist,
    ← Complex.coe_smul (remSign (stdSign B) A a * remWeight θ A a),
    inner_smul_left,inner_smul_left,inner_smul_right,twist_inner (hp A),Complex.conj_ofReal,
    inner_smul_left,← hre,← hre]
  apply congrArg Complex.re
  have hc := congrArg Complex.ofReal hsg
  push_cast at hc ⊢
  linear_combination (v s * conj t *
    ⟪annihilate y (u (Function.update (unfillHoles A a) x (some s))),u (unfillHoles A a)⟫_ℂ) * hc

include hp in
theorem cross_cut (v : Spinor) (t : ℂ) (x : B) (y : E) :
    ∑ A, sideCross v t x y (cut p σ θ u A) = Real.cos (θ x) * sideCross v t x y u := by
  refine Eq.trans ?_ ((sum_rest σ θ x (fun a => Real.cos (θ x) *
    ∑ s, crossTerm v t x y u a s)).trans ?_)
  · refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : ValidRemoval σ A a
    · rw [ite_eq_left ha]
      split
      · next hx =>
          rw [Finset.mul_sum,Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => cross_term_cut hp σ θ u v t x y A a ha hx s
      · rfl
    · have hz : cut p σ θ u A a = 0 := ite_eq_right ha
      simp only [ite_eq_right ha,hz,inner_zero_right,mul_zero,Complex.zero_re,
        Finset.sum_const_zero,ite_self]
  · unfold sideCross
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split <;> simp [crossTerm]

end WeakExchange.JointHotCut
