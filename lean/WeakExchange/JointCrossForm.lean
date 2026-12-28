-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointSpinLift
import Mathlib

/-! # The interface form with a possibly attenuated boundary mode -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

lemma sum_vacancy_parts {β : Type*} [AddCommMonoid β] (x : B) (f : TJConf B → β) :
    ∑ η, f η = ∑ η, if η x = none then
      f η + ∑ t : Fin 2, f (Function.update η x (some t)) else 0 := by
  have hp : (∑ η : TJConf B, if η x ≠ none then f η else 0) =
      ∑ η, if η x = none then ∑ t : Fin 2, f (Function.update η x (some t)) else 0 := by
    rw [← Finset.sum_filter,← Finset.sum_filter,← Finset.sum_product']
    refine Finset.sum_nbij' (fun η => (Function.update η x none,(η x).getD 0))
      (fun p => Function.update p.1 x (some p.2)) (by simp) (by simp) ?_ ?_ ?_
    · intro η h
      obtain ⟨t,ht⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp h).2
      simp only [ht,Option.getD_some,Function.update_idem]
      rw [← ht,Function.update_eq_self]
    · rintro ⟨η,t⟩ h
      have hx : η x = none := (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
      simp only [Function.update_idem,Function.update_self,Option.getD_some]
      rw [show Function.update η x none = η by rw [← hx,Function.update_eq_self]]
    · intro η h
      obtain ⟨t,ht⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp h).2
      simp only [ht,Option.getD_some,Function.update_idem]
      rw [← ht,Function.update_eq_self]
  rw [show (∑ η, f η) = (∑ η, if η x = none then f η else 0) +
    ∑ η, if η x ≠ none then f η else 0 from by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun η _ => by
        by_cases he : η x = none <;> simp [he],hp,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun η _ => by split <;> simp

/-- Sign for passing the other interior vacancies after freeing x. -/
def crossSign (x : B) (a : TJConf B) : ℝ :=
  (-1 : ℝ)^((holes a).erase x).card * jwSign x ((holes a).erase x)

def sideCross (v : Spinor) (t : ℂ) (x : B) (y : E)
    (u : TJConf B → Fock E) : ℝ :=
  ∑ a : TJConf B, if a x = none then ∑ s : Fin 2,
    ((crossSign x a : ℂ) * v s *
      ⟪t • annihilate y (u (Function.update a x (some s))), u a⟫_ℂ).re else 0

def sideWeight (x : B) (u : TJConf B → Fock E) : ℝ :=
  ∑ a, if a x = none then ‖u a‖^2 else 0

def outerWeight (y : E) (t : ℂ) (u : TJConf B → Fock E) : ℝ :=
  ∑ a, ‖t • annihilate y (u a)‖^2

/-- An interface with exterior transfer multiplier t. Unit transfer is
the case of Section 11, sum (ii). -/
def crossCost (v : Spinor) (t : ℂ) (x : B) (y : E)
    (u : TJConf B → Fock E) : ℝ :=
  sideWeight x u + outerWeight y t u - 2 * sideCross v t x y u

lemma spin_square_expand (v : Spinor) (hv : sq2 v = 1) (d r : ℝ)
    (hd : d*d = 1) (hr : r*r = 1) (a : ℂ) (b : Fin 2 → ℂ) :
    (∑ s, ‖(d:ℂ) * b s - v s * ((r:ℂ) * a)‖^2) =
      ‖a‖^2 + ∑ s, (‖b s‖^2 -
        2 * (((d*r:ℝ):ℂ) * v s * (a * conj (b s))).re) := by
  have hsum : ‖a‖^2 = ∑ s, ‖v s‖^2 * ‖a‖^2 := by
    rw [← Finset.sum_mul, show ∑ s, ‖v s‖^2 = 1 from hv, one_mul]
  rw [hsum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he (u w : ℂ) : ⟪u,w⟫_ℝ = (conj u * w).re := by
    simp [Complex.inner,Complex.mul_re,mul_comm]
  rw [norm_sub_sq_real,he,norm_mul,norm_mul,norm_mul,mul_pow,mul_pow,mul_pow,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
    sq d,sq r,hd,hr, map_mul,Complex.conj_ofReal]
  rw [show (d:ℂ) * conj (b s) * (v s * ((r:ℂ)*a)) =
      ((d*r:ℝ):ℂ) * v s * (a * conj (b s)) by push_cast; ring]
  ring

def crossSquares (v : Spinor) (t : ℂ) (x : B) (y : E) (u : TJConf B → Fock E)
    (a : TJConf B) : ℝ :=
  let X := (holes a).erase x
  ∑ Y : Finset E, if y ∈ Y then ‖u a Y‖ ^ 2 else
    ∑ s : Fin 2, ‖((-1:ℂ)^X.card) *
      (t • annihilate y (u (Function.update a x (some s)))) Y -
      v s * ((jwSign x X:ℂ) * u a Y)‖^2

lemma crossSquares_expand (v : Spinor) (hv : sq2 v = 1) (t : ℂ) (x : B) (y : E)
    (u : TJConf B → Fock E) (a : TJConf B) :
    crossSquares v t x y u a =
      ‖u a‖^2 + ∑ s : Fin 2,
        (‖t • annihilate y (u (Function.update a x (some s)))‖^2 -
        2 * ((crossSign x a : ℂ) * v s *
        ⟪t • annihilate y (u (Function.update a x (some s))),u a⟫_ℂ).re) := by
  let X := (holes a).erase x
  have hd : (-1:ℝ)^X.card * (-1:ℝ)^X.card = 1 := by rw [← mul_pow]; simp
  simp only [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, RCLike.inner_apply,
    Finset.mul_sum,Complex.re_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2))),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_
  by_cases hy : y ∈ Y
  · simp [hy,annihilate_apply]
  rw [ite_eq_right hy]
  have he := spin_square_expand v hv _ _ hd (jwSign_mul_self x X) (u a Y)
    (fun s => (t • annihilate y (u (Function.update a x (some s)))) Y)
  rw [Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one] at he
  exact he

theorem crossCost_eq (v : Spinor) (hv : sq2 v = 1) (t : ℂ) (x : B) (y : E)
    (u : TJConf B → Fock E) :
    crossCost v t x y u =
      ∑ a : TJConf B, if a x = none then crossSquares v t x y u a + ‖t • annihilate y (u a)‖^2 else 0 := by
  unfold crossCost sideWeight outerWeight sideCross
  rw [sum_vacancy_parts x (fun a => ‖t • annihilate y (u a)‖^2),Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a x = none
  · simp only [ite_eq_left ha,crossSquares_expand v hv,Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    ring
  · simp [ha]

/-- When the transfer is attenuated, the two-hole diagonal at y
is bounded above by the unattenuated one. -/
theorem crossCost_le (v : Spinor) (hv : sq2 v = 1) {t : ℂ} (ht : ‖t‖ ≤ 1)
    (x : B) (y : E) (u : TJConf B → Fock E) :
    crossCost v t x y u ≤
      ∑ a : TJConf B, if a x = none then crossSquares v t x y u a + ‖annihilate y (u a)‖^2 else 0 := by
  rw [crossCost_eq v hv]
  refine Finset.sum_le_sum fun a _ => ?_
  split
  · refine add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) ht
  · exact le_rfl

local instance instDecidableEqSitesCross {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]

/-- At unit transfer the interface expression is precisely Section 11 (ii). -/
theorem boundaryEdgeCost_eq {W : Region d L} {κ : Type} [Fintype κ]
    (u : κ → TJConf ↥W → Fock ↥Wᶜ) (ξ : Sites d L → Spinor)
    {x y : Sites d L} (hx : x ∈ W) (hy : y ∈ Wᶜ) (hv : sq2 (ξ y) = 1) :
    boundaryEdgeCost u ξ x y hx hy =
      ∑ i, crossCost (ξ y) 1 ⟨x,hx⟩ ⟨y,hy⟩ (u i) := by
  simp_rw [crossCost_eq _ hv]
  rw [Finset.sum_comm]
  unfold boundaryEdgeCost
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ⟨x,hx⟩ = none
  · simp only [ite_eq_left ha,Finset.sum_add_distrib, crossSquares,one_smul]
  · simp [ha]

end WeakExchange.JointState
