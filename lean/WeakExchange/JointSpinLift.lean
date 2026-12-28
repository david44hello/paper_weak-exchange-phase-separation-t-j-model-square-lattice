-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointMove
import Mathlib

/-! # Attaching occupied spinors and an independent state on the hole-free sites -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesSpinLift {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {I J A : Region d L} (hA : A ⊆ layer I J)
    {ξ : Sites d L → Spinor} (g : Cfg ↥A → ℂ)

/-- The spin amplitude, including a possibly entangled component on A. -/
def spinAmp (ξ : Sites d L → Spinor) (η : TJConf ↥(layer I J)) : ℂ :=
  layerSpinFactor A ξ η * g (fun z => (η ⟨z.val,hA z.property⟩).getD 0)

def spinLift (ξ : Sites d L → Spinor) (u : Finset ↥(layer I J) → ℂ)
    (η : TJConf ↥(layer I J)) : ℂ :=
  u (holes η) * spinAmp hA g ξ η

/-- A coefficient supported away from vacant sites in A may be summed
after eliminating all spin indices except those of A. -/
lemma sum_spinAmp (hξ : ∀ z ∈ layer I J, z ∉ A → sq2 (ξ z) = 1)
    (u : Finset ↥(layer I J) → ℝ)
    (hu : ∀ X, (¬∀ z ∈ X, z.val ∉ A) → u X = 0) :
    ∑ η, u (holes η) * ‖spinAmp hA g ξ η‖^2 =
      (∑ X, u X) * (∑ τ, ‖g τ‖^2) := by
  rw [Finset.sum_mul]
  have he (X : Finset ↥(layer I J)) :
      u X * (∑ τ, ‖g τ‖^2) =
        ∑ η : TJConf ↥(layer I J), if holes η = X then
          u X * ‖spinAmp hA g ξ η‖^2 else 0 := by
    by_cases hx : ∀ z ∈ X, z.val ∉ A
    · rw [← sum_layer_conf_spin hA hξ hx (fun τ => ‖g τ‖^2),Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ => ?_
      split
      · rw [spinAmp,norm_mul,mul_pow,mul_comm (‖layerSpinFactor A ξ η‖^2)]
      · rw [mul_zero]
    · simp [hu X hx]
  simp_rw [he]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset ↥(layer I J))))]
  simp

lemma spinAmp_fill (ξ : Sites d L → Spinor) {x : ↥(layer I J)} (hxA : x.val ∉ A)
    {η : TJConf ↥(layer I J)} (hx : η x = none) (t : Fin 2) :
    spinAmp hA g ξ (Function.update η x (some t)) =
      ξ x.val t * spinAmp hA g ξ η := by
  have hg : (fun z : ↥A => (Function.update η x (some t) ⟨z.val,hA z.property⟩).getD 0) =
      fun z : ↥A => (η ⟨z.val,hA z.property⟩).getD 0 := by
    funext z
    have hn : (⟨z.val,hA z.property⟩ : ↥(layer I J)) ≠ x :=
      fun e => hxA ((congrArg Subtype.val e : z.val = x.val) ▸ z.property)
    rw [Function.update_of_ne hn]
  unfold spinAmp
  rw [hg, ← mul_assoc]
  refine congrArg (· * _) ?_
  unfold layerSpinFactor
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase _ (fun z : ↥(layer I J) =>
      if z.1 ∈ A ∨ η z = none then (1:ℂ) else ξ z.1 ((η z).getD 0)) (Finset.mem_univ x)]
  simp only [Function.update_self, hxA, hx, reduceCtorEq, or_self, or_true, ↓reduceIte,
    Option.getD_some, one_mul]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun z hz => ?_)
  rw [Function.update_of_ne (Finset.mem_erase.mp hz).1]

lemma spinLift_siteWt (hξ : ∀ z ∈ layer I J, z ∉ A → sq2 (ξ z) = 1)
    {u : Finset ↥(layer I J) → ℂ} (hu : ∀ X, (¬∀ z ∈ X, z.val ∉ A) → u X = 0)
    (x : ↥(layer I J)) :
    Exclusion.siteWt (spinLift hA g ξ u) x =
      (∑ Y, ‖amp (stdSign _).sgn u Y x‖^2) * ∑ τ, ‖g τ‖^2 := by
  have he := sum_spinAmp hA g hξ (fun X => if x ∈ X then ‖u X‖^2 else 0)
    (fun X hx => by simp [hu X hx])
  simp only [ite_mul, zero_mul,Exclusion.mem_holes] at he
  unfold Exclusion.siteWt
  simp only [spinLift, norm_mul,mul_pow]
  rw [he,← sum_insert_flip x]
  refine congrArg (· * _) (Finset.sum_congr rfl fun Y _ => ?_)
  by_cases hx : x ∈ Y
  · simp [amp,hx]
  · rw [amp,ite_eq_right hx,ite_eq_right hx,smul_eq_mul,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,← jwSign_eq_prod_stdSign,sq (jwSign x Y),jwSign_mul_self,one_mul]

/-- Spin trace for one hop. The physical spin vector is not conjugated
in the wave amplitude. It is conjugated on the left of the overlap. -/
lemma spin_move_sum (a b s : ℂ) (r : ℝ) (v w : Spinor) :
    (∑ t, r * ⟪b * (v t * s), a * (w t * s)⟫_ℝ) =
      (ip v w * (r : ℂ) * a * conj b).re * ‖s‖^2 := by
  have hreal (x y : ℂ) : ⟪x,y⟫_ℝ = (conj x * y).re := by
    simp [Complex.inner,Complex.mul_re,mul_comm]
  have hm (u : ℝ) (z : ℂ) : u * z.re = ((u:ℂ) * z).re := by simp
  rw [mul_comm _ (‖s‖^2),hm,Complex.ofReal_pow,← Complex.conj_mul']
  simp only [ip,dotProduct,Finset.sum_mul, Finset.mul_sum, Complex.re_sum, Pi.star_apply,
    Complex.star_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hreal,hm,map_mul,map_mul]
  exact congrArg Complex.re (by ring)

section Coefficient

variable {V : Type} [Fintype V] [DecidableEq V]

def moveCoeff (v : V → Spinor) (u : Finset V → ℂ) (x y : V) (X : Finset V) : ℝ :=
  let r := ∏ z ∈ (X.erase y).erase x, (stdSign V).sgn z x * (stdSign V).sgn z y
  (ip (v x) (v y) * (r:ℂ) * u (X.erase y) * conj (u (X.erase x))).re

lemma moveCoeff_sum (v : V → Spinor) (u : Finset V → ℂ) {x y : V} (hxy : x ≠ y) :
    (∑ X, if x ∈ X ∧ y ∈ X then moveCoeff v u x y X else 0) =
      (ip (v x) (v y) * ∑ Y, amp (stdSign V).sgn u Y x * conj (amp (stdSign V).sgn u Y y)).re := by
  rw [sum_both_holes hxy, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  by_cases hx : x ∈ Y
  · simp [hx,amp]
  by_cases hy : y ∈ Y
  · simp [hy,amp]
  have he : (insert x (insert y Y)).erase y = insert x Y := by
    rw [Finset.insert_comm, Finset.erase_insert (by simp [hxy.symm,hy])]
  simp only [hx,hy, or_self, ↓reduceIte, moveCoeff,he,Finset.erase_insert hx,
    Finset.erase_insert (show x ∉ insert y Y by simp [hxy,hx]),Finset.prod_mul_distrib,
    Complex.ofReal_mul, amp,smul_eq_mul,map_mul,Complex.conj_ofReal]
  exact congrArg Complex.re (by ring)

end Coefficient

lemma spinLift_edgeHop (hξ : ∀ z ∈ layer I J, z ∉ A → sq2 (ξ z) = 1)
    {u : Finset ↥(layer I J) → ℂ} (hu : ∀ X, (¬∀ z ∈ X, z.val ∉ A) → u X = 0)
    {x y : ↥(layer I J)} (hxy : x ≠ y) :
    Exclusion.edgeHop (stdSign _) (spinLift hA g ξ u) x y =
      (ip (ξ x.val) (ξ y.val) *
        ∑ Y, amp (stdSign _).sgn u Y x * conj (amp (stdSign _).sgn u Y y)).re *
        ∑ τ, ‖g τ‖^2 := by
  let v := fun z : ↥(layer I J) => ξ z.val
  have hz (X : Finset ↥(layer I J)) (hX : ¬∀ z ∈ X, z.val ∉ A) :
      u (X.erase y) = 0 ∨ u (X.erase x) = 0 := by
    push Not at hX
    obtain ⟨z,hz,hA'⟩ := hX
    by_cases he : z = y
    · subst z
      exact .inr (hu _ fun h => h y (Finset.mem_erase.mpr ⟨hxy.symm,hz⟩) hA')
    · exact .inl (hu _ fun h => h z (Finset.mem_erase.mpr ⟨he,hz⟩) hA')
  have hf (X : Finset ↥(layer I J)) (hX : ¬∀ z ∈ X, z.val ∉ A) :
      (if x ∈ X ∧ y ∈ X then moveCoeff v u x y X else 0) = 0 := by
    rcases hz X hX with h|h <;> simp [moveCoeff,h]
  let f := spinLift hA g ξ u
  unfold Exclusion.edgeHop
  rw [sum_moves hxy (fun η η' => holeSign (stdSign _) x y η * ⟪f η',f η⟫_ℝ),
    ← moveCoeff_sum v u hxy,← sum_spinAmp hA g hξ _ hf]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [Exclusion.mem_holes]
  by_cases h : η x = none ∧ η y = none
  · rw [ite_eq_left h,ite_eq_left h]
    by_cases hX : ∀ z ∈ holes η, z.val ∉ A
    · have hx := hX x (Exclusion.mem_holes.mpr h.1)
      have hy := hX y (Exclusion.mem_holes.mpr h.2)
      simp only [f,spinLift,holes_fill,spinAmp_fill hA g ξ hx h.1,spinAmp_fill hA g ξ hy h.2,
        holeSign]
      exact spin_move_sum _ _ _ _ _ _
    · rcases hz _ hX with e|e <;> simp [f,spinLift,holes_fill,e,moveCoeff]
  · rw [ite_eq_right h,ite_eq_right h,zero_mul]

/-- The two physical oriented costs give precisely the spin-weighted
one-particle form, even if a bond meets the hole-free region. -/
theorem spinLift_bond (hξ : ∀ z ∈ layer I J, z ∉ A → sq2 (ξ z) = 1)
    {u : Finset ↥(layer I J) → ℂ} (hu : ∀ X, (¬∀ z ∈ X, z.val ∉ A) → u X = 0)
    {x y : ↥(layer I J)} (hxy : x ≠ y) :
    let f := spinLift hA g ξ u
    ordCost (stdSign _) x y f + ordCost (stdSign _) y x f =
      hopForm (fun z => ξ z.val) x y (fun z w =>
        ∑ Y, amp (stdSign _).sgn u Y z * conj (amp (stdSign _).sgn u Y w)) *
        ∑ τ, ‖g τ‖^2 := by
  intro f
  rw [bond_cost_expand]
  unfold f
  rw [spinLift_siteWt hA g hξ hu, spinLift_siteWt hA g hξ hu,
    spinLift_edgeHop hA g hξ hu hxy.symm, spinLift_edgeHop hA g hξ hu hxy]
  have hd (z : ↥(layer I J)) :
      (∑ Y, amp (stdSign _).sgn u Y z * conj (amp (stdSign _).sgn u Y z)).re =
        ∑ Y, ‖amp (stdSign _).sgn u Y z‖^2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [mul_comm,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
  simp only [hopForm, Complex.sub_re, Complex.add_re, hd, sub_mul, add_mul]

end WeakExchange.JointState
