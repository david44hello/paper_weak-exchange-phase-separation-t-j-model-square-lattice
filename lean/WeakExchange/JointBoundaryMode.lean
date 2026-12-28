-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointInterfaceTrace
import Mathlib

/-! # Matched boundary modes after the wedge and the defect isometry -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

variable {B E E' V D : Type} [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

theorem annihilate_scaled_mode {A : Matrix V D ℂ} (hA : Aᴴ * A = 1)
    {y : V} {z : D} {t : ℂ} (hrow : ∀ j, A y j = if j = z then t else 0)
    (u : Fock D) :
    annihilate y (secondQuant A u) = secondQuant A (t • annihilate z u) := by
  rw [annihilate_secondQuant hA]
  simp only [hrow,ite_smul,zero_smul,Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

section Both
variable {A : Matrix (V ⊕ D) ((E ⊕ E') ⊕ V) ℂ}
    (hA : Aᴴ * A = 1) {y : V} {t : ℂ} {F : Fock V} (hF : ‖F‖ = 1)

include hA hF in
omit [Fintype B] in
theorem matches_first (x : B) (n : ℕ) (u : TJConf B → Fock E) (v : Fock E')
    {z : E} (hrow : ∀ j, A (Sum.inl y) j = if j = Sum.inl (Sum.inl z) then t else 0) :
    Matches x y z ((-1:ℝ)^n) (‖v‖^2) t u (fun a =>
      secondQuant A (fockWedge (fockWedge (parityPow n (u a)) v) F)) := by
  constructor
  · intro a
    rw [secondQuant_norm hA,fockWedge_norm,hF,mul_one,fockWedge_norm,parityPow_norm,
      mul_pow,mul_comm]
  · intro a
    rw [annihilate_scaled_mode hA hrow,secondQuant_norm hA,norm_smul,
      annihilate_inl_fockWedge,annihilate_inl_fockWedge,annihilate_parityPow,
      fockWedge_norm,fockWedge_norm,norm_smul,norm_pow,norm_neg,norm_one,one_pow,
      one_mul,parityPow_norm,hF,mul_one,norm_smul]
    ring
  · intro a _ s
    rw [annihilate_scaled_mode hA hrow,secondQuant_inner hA,inner_smul_left,
      annihilate_inl_fockWedge,annihilate_inl_fockWedge,annihilate_parityPow,
      fockWedge_inner,fockWedge_inner,inner_smul_left,parityPow_inner,
      inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,hF,inner_smul_left]
    have hsq : ((-1:ℂ)^n) * (-1:ℂ)^n = 1 := by rw [← mul_pow]; simp
    simp only [map_pow,map_neg,map_one,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,
      RCLike.ofReal_eq_complex_ofReal,one_pow,mul_one]
    linear_combination (conj t * ⟪annihilate z (u (Function.update a x (some s))),u a⟫_ℂ *
      (‖v‖:ℂ)^2) * hsq

include hA hF in
theorem matches_second (x : B) (u : Fock E) (v : TJConf B → Fock E')
    {z : E'} (hrow : ∀ j, A (Sum.inl y) j = if j = Sum.inl (Sum.inr z) then t else 0) :
    Matches x y z 1 (‖u‖^2) t v (fun b =>
      secondQuant A (fockWedge (fockWedge (parityPow (holes b).card u) (v b)) F)) := by
  constructor
  · intro b
    rw [secondQuant_norm hA,fockWedge_norm,hF,mul_one,fockWedge_norm,parityPow_norm,mul_pow]
  · intro b
    rw [annihilate_scaled_mode hA hrow,secondQuant_norm hA,norm_smul,
      annihilate_inl_fockWedge,annihilate_inr_fockWedge,fockWedge_norm,fockWedge_norm,
      parityPow_norm,parityPow_norm,hF,mul_one,norm_smul]
    ring
  · intro b hb s
    have hc : 1 + (holes (Function.update b x (some s))).card = (holes b).card := by
      rw [holes_fill,add_comm,Finset.card_erase_add_one (Exclusion.mem_holes.mpr hb)]
    rw [annihilate_scaled_mode hA hrow,secondQuant_inner hA,inner_smul_left,
      annihilate_inl_fockWedge,annihilate_inr_fockWedge,← parityPow_add,hc,
      fockWedge_inner,fockWedge_inner,parityPow_inner,inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K,hF,inner_smul_left]
    simp only [RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_pow,Complex.ofReal_one]
    ring

end Both
end WeakExchange.JointState
