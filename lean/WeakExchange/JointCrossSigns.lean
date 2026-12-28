-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointInterfaceTrace
import Mathlib

/-! # Interface signs for the actual three-region ordering -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

section Generic
variable {V B D : Type} [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]

lemma edgeHop_comm (s : SignRule V) (f : TJConf V → ℂ) (x y : V) :
    Exclusion.edgeHop s f y x = Exclusion.edgeHop s f x y := by
  unfold Exclusion.edgeHop
  conv_lhs => rw [← (Exclusion.swapEquiv x y).sum_comp]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [Exclusion.swapEquiv,Equiv.coe_fn_mk,Exclusion.swapAt_left,
    Exclusion.swapAt_right]
  split
  · next h =>
      rw [holeSign_swapAt s h.1 h.2,show swapAt y x = swapAt x y from
        by funext ζ; simp [swapAt,Equiv.swap_comm y x],Exclusion.swapAt_swapAt,real_inner_comm]
  · rfl

def emptySign (s : SignRule V) (x y : V) (η : TJConf V) : ℝ :=
  ∏ z ∈ ((holes η).erase y).erase x, s.sgn z x * s.sgn z y

def emptyBond (s : SignRule V) (x y : V) (f : TJConf V → ℂ) (η : TJConf V) : ℝ :=
  (if η x = none then ‖f η‖^2 else 0) + (if η y = none then ‖f η‖^2 else 0) -
    2 * (if η x = none ∧ η y = none then
      ∑ t : Fin 2, emptySign s x y η * ⟪f (Function.update η x (some t)),
        f (Function.update η y (some t))⟫_ℝ else 0)

lemma bond_empty (s : SignRule V) (f : TJConf V → ℂ) {x y : V} (hxy : x ≠ y) :
    ordCost s x y f + ordCost s y x f = ∑ η, emptyBond s x y f η := by
  rw [bond_cost_expand,edgeHop_comm s f x y,sub_sub,← two_mul,add_comm]
  unfold Exclusion.siteWt Exclusion.edgeHop
  rw [sum_moves hxy (fun η ζ => holeSign s x y η * ⟪f ζ,f η⟫_ℝ),
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  simp only [emptyBond,emptySign,holeSign,holes_fill]

omit [Fintype V] [Fintype B] [Fintype D] in
omit [DecidableEq D] in
lemma update_left (e : B ⊕ D ≃ V) (a : TJConf B) (b : TJConf D) (x : B) (t : Fin 2) :
    Function.update (Tensor.joinT e a b) (e (Sum.inl x)) (some t) =
      Tensor.joinT e (Function.update a x (some t)) b := by
  refine Tensor.funext_split e (fun i => ?_) (fun j => ?_)
  · by_cases hi : i = x <;> simp [hi]
  · simp

omit [Fintype V] [Fintype B] [Fintype D] in
omit [DecidableEq B] in
lemma update_right (e : B ⊕ D ≃ V) (a : TJConf B) (b : TJConf D) (x : D) (t : Fin 2) :
    Function.update (Tensor.joinT e a b) (e (Sum.inr x)) (some t) =
      Tensor.joinT e a (Function.update b x (some t)) := by
  refine Tensor.funext_split e (fun i => ?_) (fun j => ?_)
  · simp
  · by_cases hj : j = x <;> simp [hj]

lemma emptySign_two (e : B ⊕ D ≃ V) (s : SignRule B) (r : SignRule D)
    (a : TJConf B) (b : TJConf D) (x : B) (y : D) :
    emptySign (Tensor.glue e s r) (e (Sum.inl x)) (e (Sum.inr y)) (Tensor.joinT e a b) =
      (-1:ℝ)^((holes a).erase x).card * (∏ z ∈ (holes a).erase x, s.sgn z x) *
        (∏ z ∈ (holes b).erase y, r.sgn z y) := by
  rw [emptySign,Tensor.holes_joinT,Tensor.erase_right,Tensor.erase_left,Tensor.prod_joinS]
  simp only [Tensor.glue_ll,Tensor.glue_lr,Tensor.glue_rl,Tensor.glue_rr,one_mul,
    Finset.prod_mul_distrib, Finset.prod_const]
  ring

end Generic

local instance instDecidableEqSitesCrossSign {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {I J : Region d L} (hd : Disjoint I J)
  (a : TJConf ↥I) (b : TJConf ↥J) (η : TJConf ↥(layer I J))

lemma emptySign_first (x : ↥I) (y : ↥(layer I J)) :
    emptySign (triSign hd) x.val y.val (triJoinT hd a b η) =
      (-1:ℝ)^(holes b).card * crossSign x a * jwSign y ((holes η).erase y) := by
  refine Eq.trans (emptySign_two (triEquiv hd)
    (Tensor.glue (Equiv.refl _) (stdSign ↥I) (stdSign ↥J)) (stdSign _)
    (Tensor.joinT (Equiv.refl _) a b) η ((Equiv.refl _) (Sum.inl x)) y) ?_
  rw [Tensor.holes_joinT]
  simp only [Tensor.erase_left,Tensor.card_joinS,Tensor.prod_joinS,Tensor.glue_ll,Tensor.glue_rl,
    Finset.prod_const_one, mul_one,pow_add,crossSign,jwSign_eq_prod_stdSign]
  ring

lemma emptySign_second (x : ↥J) (y : ↥(layer I J)) :
    emptySign (triSign hd) x.val y.val (triJoinT hd a b η) =
      1 * crossSign x b * jwSign y ((holes η).erase y) := by
  refine Eq.trans (emptySign_two (triEquiv hd)
    (Tensor.glue (Equiv.refl _) (stdSign ↥I) (stdSign ↥J)) (stdSign _)
    (Tensor.joinT (Equiv.refl _) a b) η ((Equiv.refl _) (Sum.inr x)) y) ?_
  rw [Tensor.holes_joinT]
  simp only [Tensor.erase_right,Tensor.card_joinS,Tensor.prod_joinS,Tensor.glue_lr,Tensor.glue_rr,
    Finset.prod_const, pow_add, crossSign,jwSign_eq_prod_stdSign]
  have hsq : (-1:ℝ)^(holes a).card * (-1:ℝ)^(holes a).card = 1 := by rw [← mul_pow]; simp
  linear_combination ((-1:ℝ)^((holes b).erase x).card *
    (∏ z ∈ (holes b).erase x, (stdSign ↥J).sgn z x) *
    (∏ z ∈ (holes η).erase y, (stdSign ↥(layer I J)).sgn z y)) * hsq

end WeakExchange.JointState
