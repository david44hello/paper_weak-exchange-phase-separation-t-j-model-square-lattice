-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointLiftedBond
public import WeakExchange.JointCrossForm
import Mathlib

/-! # Spin trace of a hop across an interface -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

variable {B V : Type} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V]

/-- Cross term with a single spin inserted at the vacant exterior site. -/
def rowLink (r : ℝ) (y : V) (s : Fin 2) (u w : TJConf V → ℂ) : ℝ :=
  ∑ η : TJConf V, if η y = none then
    r * jwSign y ((holes η).erase y) * ⟪w η,u (Function.update η y (some s))⟫_ℝ else 0

def rowBond (p : ℝ) (x : B) (y : V) (f : TJConf B → TJConf V → ℂ) : ℝ :=
  ∑ a : TJConf B, ((if a x = none then nsq (f a) else 0) + Exclusion.siteWt (f a) y -
    2 * (if a x = none then
      ∑ s : Fin 2, rowLink (p * crossSign x a) y s (f a) (f (Function.update a x (some s)))
    else 0))

lemma spin_link_scalar (r e : ℝ) (u w v z : ℂ) :
    r * e * ⟪w * z, u * (v * z)⟫_ℝ =
      ((r:ℂ)*v*(u * conj ((e:ℂ) * w))).re * ‖z‖^2 := by
  have he (a b : ℂ) : ⟪a,b⟫_ℝ = (conj a * b).re := by
    simp [Complex.inner,Complex.mul_re,mul_comm]
  have hm (a : ℝ) (b : ℂ) : a * b.re = ((a:ℂ)*b).re := by simp
  rw [he,hm,mul_comm _ (‖z‖^2),hm,Complex.ofReal_pow,← Complex.conj_mul',
    map_mul,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  exact congrArg Complex.re (by ring)

local instance instDecidableEqSitesIT {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {I J A : Region d L} (hA : A ⊆ layer I J)
    {ξ : Sites d L → Spinor} (g : Cfg ↥A → ℂ)
    (hξ : ∀ z ∈ layer I J, z ∉ A → sq2 (ξ z) = 1)

include hξ in
lemma spinLift_nsq {u : Finset ↥(layer I J) → ℂ}
    (hu : ∀ X, (¬∀ z ∈ X, z.val ∉ A) → u X = 0) :
    nsq (spinLift hA g ξ u) = (∑ X, ‖u X‖^2) * ∑ τ, ‖g τ‖^2 := by
  simp only [nsq,spinLift,norm_mul,mul_pow]
  exact sum_spinAmp hA g hξ (fun X => ‖u X‖^2) (fun X hx => by simp [hu X hx])

include hξ in
lemma spinLift_rowLink {u w : Finset ↥(layer I J) → ℂ}
    (hw : ∀ X, (¬∀ z ∈ X, z.val ∉ A) → w X = 0)
    {y : ↥(layer I J)} (hy : y.val ∉ A) (r : ℝ) (s : Fin 2) :
    rowLink r y s (spinLift hA g ξ u) (spinLift hA g ξ w) =
      ((r:ℂ)*ξ y.val s * (∑ Y, u Y * conj (amp (stdSign _).sgn w Y y))).re *
        ∑ τ, ‖g τ‖^2 := by
  let f := fun X : Finset ↥(layer I J) =>
    ((r:ℂ)*ξ y.val s * (u (X.erase y) * conj ((jwSign y (X.erase y):ℂ) * w X))).re
  have he := sum_spinAmp hA g hξ (fun X => if y ∈ X then f X else 0)
    (fun X hX => by simp [f,hw X hX])
  refine Eq.trans (b := (∑ X, if y ∈ X then f X else 0) * ∑ τ, ‖g τ‖^2) ?_ ?_
  · rw [← he]
    unfold rowLink
    refine Finset.sum_congr rfl fun η _ => ?_
    simp only [Exclusion.mem_holes]
    by_cases hη : η y = none
    · rw [ite_eq_left hη,ite_eq_left hη,spinLift,spinLift,spinAmp_fill hA g ξ hy hη,holes_fill]
      exact spin_link_scalar _ _ _ _ _ _
    · rw [ite_eq_right hη,ite_eq_right hη,zero_mul]
  · refine congrArg (· * _) ?_
    rw [← sum_insert_flip y,Finset.mul_sum,Complex.re_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases hY : y ∈ Y
    · simp [hY,amp]
    · simp only [f,amp,hY,↓reduceIte,Finset.erase_insert hY,jwSign_eq_prod_stdSign,smul_eq_mul]

section Trace
variable {D : Type} [Fintype D] [DecidableEq D]

lemma sum_scaledRow {q : ℝ} (hq : 0 ≤ q) (U W : Fock (V ⊕ D)) :
    (∑ Z, ∑ Y, scaledRow q U Z Y * conj (scaledRow q W Z Y)) = (q:ℂ) * ⟪W,U⟫_ℂ := by
  rw [Finset.sum_comm,← sum_unwrapWedge_conj_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  unfold scaledRow
  rw [map_mul,Complex.conj_ofReal]
  have hs : (Real.sqrt q : ℂ)^2 = q := by exact_mod_cast Real.sq_sqrt hq
  conv_rhs => rw [← hs]
  ring

lemma norm_scaledRow {q : ℝ} (hq : 0 ≤ q) (U : Fock (V ⊕ D)) :
    (∑ Z, ∑ Y, ‖scaledRow q U Z Y‖^2) = q * ‖U‖^2 := by
  rw [Finset.sum_comm,← sum_unwrapWedge_norm_sq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [scaledRow,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt hq]

def spinRow (h : A ⊆ layer I J) (ξ : Sites d L → Spinor) {κ : Type}
    (g : Cfg ↥A → EuclideanSpace ℂ κ) (q : ℝ) (U : Fock (↥(layer I J) ⊕ D))
    (Z : Finset D) (k : κ) :=
  spinLift h (fun τ => g τ k) ξ (scaledRow q U Z)

def Avoids (A : Region d L) {I J : Region d L} (U : Fock (↥(layer I J) ⊕ D)) : Prop :=
  ∀ X, (¬∀ z ∈ X, z.val ∉ A) → ∀ Z, unwrapWedge U X Z = 0

lemma Avoids.scaled {U : Fock (↥(layer I J) ⊕ D)} (hU : Avoids A U) (q : ℝ)
    (Z : Finset D) (X : Finset ↥(layer I J)) (hX : ¬∀ z ∈ X, z.val ∉ A) :
    scaledRow q U Z X = 0 := by
  rw [scaledRow,hU X hX Z,mul_zero]

variable {κ : Type} [Fintype κ] {gA : Cfg ↥A → EuclideanSpace ℂ κ}
    (hg : (∑ τ, ‖gA τ‖^2) = 1)

include hg in
omit [NeZero L] in
lemma free_sum_norm : (∑ k, ∑ τ, ‖gA τ k‖^2) = 1 := by
  rw [Finset.sum_comm,← hg]
  exact Finset.sum_congr rfl fun τ _ => (PiLp.norm_sq_eq_of_L2 _ _).symm

include hg hξ in
lemma trace_spinRow_nsq {q : ℝ} (hq : 0 ≤ q)
    {U : Fock (↥(layer I J) ⊕ D)} (hU : Avoids A U) :
    (∑ Z, ∑ k, nsq (spinRow hA ξ gA q U Z k)) = q * ‖U‖^2 := by
  rw [← norm_scaledRow hq]
  refine Finset.sum_congr rfl fun Z _ => ?_
  unfold spinRow
  simp_rw [spinLift_nsq hA _ hξ (hU.scaled q Z),← Finset.mul_sum,free_sum_norm hg,mul_one]

include hg hξ in
lemma trace_spinRow_site {q : ℝ} (hq : 0 ≤ q)
    {U : Fock (↥(layer I J) ⊕ D)} (hU : Avoids A U) (y : ↥(layer I J)) :
    (∑ Z, ∑ k, Exclusion.siteWt (spinRow hA ξ gA q U Z k) y) =
      q * ‖annihilate (Sum.inl y) U‖^2 := by
  rw [← norm_scaledRow hq]
  refine Finset.sum_congr rfl fun Z _ => ?_
  unfold spinRow
  simp_rw [spinLift_siteWt hA _ hξ (hU.scaled q Z),← Finset.mul_sum,
    free_sum_norm hg,mul_one,amp_scaledRow]
  rfl

include hg hξ in
lemma trace_spinRow_link {q : ℝ} (hq : 0 ≤ q)
    (U : Fock (↥(layer I J) ⊕ D)) {W : Fock (↥(layer I J) ⊕ D)} (hW : Avoids A W)
    {y : ↥(layer I J)} (hy : y.val ∉ A) (r : ℝ) (s : Fin 2) :
    (∑ Z, ∑ k, rowLink r y s (spinRow hA ξ gA q U Z k) (spinRow hA ξ gA q W Z k)) =
      q * ((r:ℂ)*ξ y.val s * ⟪annihilate (Sum.inl y) W, U⟫_ℂ).re := by
  have hm (a : ℝ) (b : ℂ) : a * b.re = ((a:ℂ)*b).re := by simp
  rw [hm, mul_left_comm (q:ℂ),← sum_scaledRow hq,Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  unfold spinRow
  simp_rw [spinLift_rowLink hA _ hξ (hW.scaled q Z) hy,← Finset.mul_sum,free_sum_norm hg,
    mul_one,amp_scaledRow]
  rfl

end Trace

lemma sum_inside {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] (f : X → Y → Z → ℝ) :
    (∑ x, ∑ y, ∑ z, f x y z) = ∑ z, ∑ x, ∑ y, f x y z := by
  conv_lhs => enter [2,x]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- The interface depends only on a norm, a single annihilated norm and
a cross entry. The parity p accounts for an intervening block. -/
structure Matches {E D : Type} [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D]
    (x : B) (y : V) (z : E) (p b : ℝ) (t : ℂ)
    (u : TJConf B → Fock E) (U : TJConf B → Fock (V ⊕ D)) : Prop where
  norm : ∀ a, ‖U a‖^2 = b * ‖u a‖^2
  outer : ∀ a, ‖annihilate (Sum.inl y) (U a)‖^2 = b * ‖t • annihilate z (u a)‖^2
  link : ∀ a, a x = none → ∀ s : Fin 2,
    (p:ℂ) * ⟪annihilate (Sum.inl y) (U (Function.update a x (some s))),U a⟫_ℂ =
    (b:ℂ) * ⟪t • annihilate z (u (Function.update a x (some s))),u a⟫_ℂ

include hξ in
theorem trace_rowBond {E D κ : Type} [Fintype E] [DecidableEq E] [Fintype D]
    [DecidableEq D] [Fintype κ] {gA : Cfg ↥A → EuclideanSpace ℂ κ}
    (hg : (∑ τ, ‖gA τ‖^2) = 1) {q : ℝ} (hq : 0 ≤ q)
    {U : TJConf B → Fock (↥(layer I J) ⊕ D)} (hU : ∀ a, Avoids A (U a))
    {x : B} {y : ↥(layer I J)} (hy : y.val ∉ A)
    {z : E} {p b : ℝ} {t : ℂ} {u : TJConf B → Fock E}
    (h : Matches x y z p b t u U) :
    (∑ Z, ∑ k, rowBond p x y (fun a => spinRow hA ξ gA q (U a) Z k)) =
      q * b * crossCost (ξ y.val) t x z u := by
  unfold rowBond crossCost sideWeight outerWeight sideCross
  rw [sum_inside, Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a x = none
  · simp only [ite_eq_left ha, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [trace_spinRow_nsq hA hξ hg hq (hU a),trace_spinRow_site hA hξ hg hq (hU a),
      h.norm,h.outer]
    simp only [← Finset.mul_sum]
    rw [sum_inside]
    have he (s : Fin 2) :
        (∑ Z, ∑ k, rowLink (p * crossSign x a) y s (spinRow hA ξ gA q (U a) Z k)
          (spinRow hA ξ gA q (U (Function.update a x (some s))) Z k)) =
        q * b * ((crossSign x a:ℂ) * ξ y.val s *
          ⟪t • annihilate z (u (Function.update a x (some s))),u a⟫_ℂ).re := by
      rw [trace_spinRow_link hA hξ hg hq _ (hU _) hy, mul_assoc q b]
      refine congrArg (q * ·) ?_
      have hm (a : ℝ) (w : ℂ) : a * w.re = ((a:ℂ)*w).re := by simp
      rw [hm,Complex.ofReal_mul]
      apply congrArg Complex.re
      linear_combination (crossSign x a : ℂ) * ξ y.val s * h.link a ha s
    rw [Finset.sum_congr rfl fun s _ => he s, ← Finset.mul_sum]
    ring
  · simp only [ite_eq_right ha, zero_add,mul_zero,sub_zero]
    rw [trace_spinRow_site hA hξ hg hq (hU a),h.outer,mul_assoc]

end WeakExchange.JointState
