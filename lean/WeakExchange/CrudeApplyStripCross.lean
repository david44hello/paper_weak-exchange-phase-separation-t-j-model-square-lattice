-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyStripSum
public import WeakExchange.JointMove
import Mathlib

/-! # Equality with the physical crossing cost, including both two-hole cases -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply.Strip

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney JointState Reading
open scoped ComplexConjugate Matrix

open HubbardTexture (sq2)

section Cross
variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

/-- Local crossing energy in the coordinates where x has yet to be filled. -/
def crossTerm (v : Spinor) (x : B) (y : E) (F : TJConf B → Fock E)
    (a : TJConf B) (T : Finset E) : ℝ :=
  ‖(-1:ℂ)^(holes a).card * annihilate y (F a) T -
    (if a x = none then 0 else v ((a x).getD 0) *
      ((jwSign x (holes a):ℂ) * F (Function.update a x none) T))‖^2

omit [DecidableEq B] in
private lemma norm_sign (x : B) (S : Finset B) : ‖(jwSign x S:ℂ)‖^2 = 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,sq,jwSign_mul_self]

lemma sum_crossTerm (v : Spinor) (hv : sq2 v = 1) (x : B) (y : E)
    (F : TJConf B → Fock E) :
    (∑ a, ∑ T, crossTerm v x y F a T) = crossCost v 1 x y F := by
  rw [crossCost_eq _ hv, sum_vacancy_parts x]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a x = none
  case neg => simp [ha]
  rw [ite_eq_left ha, ite_eq_left ha,add_comm,one_smul]
  congr 1
  · rw [Finset.sum_comm]
    unfold crossSquares
    refine Finset.sum_congr rfl fun T _ => ?_
    have hr : Function.update a x none = a := by rw [← ha,Function.update_eq_self]
    simp only [crossTerm,holes_fill,Function.update_self,reduceCtorEq,ite_false,
      Option.getD_some, Function.update_idem,hr,one_smul]
    by_cases hy : y ∈ T
    · have hz (u : Fock E) : annihilate y u T = 0 := by
        rw [annihilate_apply_eq_amp]; simp [amp,hy]
      simp only [ite_eq_left hy,hz,mul_zero,zero_sub,norm_neg,norm_mul,mul_pow,
        norm_sign,one_mul,← Finset.sum_mul]
      change sq2 v * _ = _
      rw [hv,one_mul]
    · rw [ite_eq_right hy]
  · rw [PiLp.norm_sq_eq_of_L2]
    simp only [crossTerm,ite_eq_left ha,sub_zero,norm_mul,parity_unit,one_mul]

end Cross

variable {d : Dim} {L : ℕ} [NeZero L] {W : Region d L}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {c : Sites d L → ι} {A : Finset ι} {u : ↥Wᶜ → ↥A}
  (hc : ∀ y : ↥Wᶜ, (u y).val = c y.val)
  (hE : ∀ x, x ∈ Wᶜ ↔ c x ∈ A)

variable (ω : ↥A → Label ↥Wᶜ) (ψ : State d L κ) (i : κ)

include hE in
lemma tensor_zero (X : Region d L) (x : ↥W) (v : Spinor) (ρ : Cfg (Sites d L))
    (hn : ∃ z ∈ Wᶜ ∪ X, ρ z ≠ 0) :
    tensorSpinAt x.val v (active c A W ω ψ i X x.val) ρ = 0 := by
  by_cases hx : x.val ∈ X
  · have he := (sector_valid (fun η => ψ η i) X).1 x.val hx
    simp [active,tensorSpinAt,he,partAmpl_zero]
  obtain ⟨z,hz,hn⟩ := hn
  have hne : z ≠ x.val := by
    rintro rfl
    exact (Finset.mem_union.mp hz).elim (fun h => Finset.mem_compl.mp h x.property) hx
  rw [tensorSpinAt,active_zero hE ω ψ i _ _ _ ⟨z,hz,by rwa [Function.update_of_ne hne]⟩,
    mul_zero]

include hc hE in
theorem cross_sum (x : ↥W) (y : ↥Wᶜ) (v : Spinor) (hv : sq2 v = 1) :
    (∑ X : Region d L, sqn (fun ρ =>
      active c A W ω ψ i X y.val ρ -
        tensorSpinAt x.val v (active c A W ω ψ i X x.val) ρ)) =
      crossCost v 1 x y (partialLabelFock W u ω ψ i) := by
  rw [← sum_crossTerm _ hv]
  unfold sqn
  refine sum_sectors W _ _ ?_ ?_
  · intro X ρ hn
    dsimp only
    rw [active_zero hE ω ψ i _ _ _ hn,tensor_zero hE ω ψ i X x v ρ hn]
    simp
  · intro S T σ hs
    rw [← phase_norm W (whole W S T),mul_sub,active_right hc hE ω ψ i S T σ hs y,
      tensor_active hc hE ω ψ i S T σ hs x v]
    simp only [crossTerm,holes_mkConf]

include hc hE in
theorem edge_sum (x : ↥W) (y : ↥Wᶜ) (ξ : Sites d L → Spinor) (hv : sq2 (ξ y.val) = 1) :
    (∑ i : κ, ∑ X : Region d L, sqn (fun ρ =>
      active c A W ω ψ i X y.val ρ -
        tensorSpinAt x.val (ξ y.val) (active c A W ω ψ i X x.val) ρ)) =
      boundaryEdgeCost (partialLabelFock W u ω ψ) ξ x.val y.val x.property y.property := by
  rw [boundaryEdgeCost_eq _ _ _ _ hv]
  exact Finset.sum_congr rfl fun i _ => cross_sum hc hE ω ψ i x y _ hv

end WeakExchange.CrudeApply.Strip
