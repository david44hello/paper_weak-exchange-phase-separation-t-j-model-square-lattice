-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointSpinLift
import Mathlib

/-! # Physical ordered hopping on the layer in the three-block gauge -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesLifted {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]

variable {I J A : Region d L}

/-- The physical wave in the three-block order, with the two
interior configurations and a purification coordinate fixed. -/
def layerRow (hd : Disjoint I J) {κ : Type} [Fintype κ]
    (F : TJConf (Sites d L) → EuclideanSpace ℂ κ) (a : TJConf ↥I) (b : TJConf ↥J)
    (k : κ) (η : TJConf ↥(layer I J)) : ℂ :=
  let ζ := triJoinT hd a b η
  (triGauge hd ζ : ℂ) * F ζ k

theorem ordCost_layerRow (hd : Disjoint I J) {κ : Type} [Fintype κ]
    (F : TJConf (Sites d L) → EuclideanSpace ℂ κ) (x y : ↥(layer I J)) :
    ordCost (stdSign _) x.val y.val F =
      ∑ a, ∑ b, ∑ k, ordCost (stdSign _) x y (layerRow hd F a b k) := by
  rw [← ordCost_pairGauge (triSign hd) (stdSign _) x.val y.val F]
  let G := fun ζ => triGauge hd ζ • F ζ
  refine Eq.trans (b := ∑ a, ∑ b, ordCost (stdSign _) x y (fun η => G (triJoinT hd a b η))) ?_ ?_
  · unfold ordCost
    rw [sum_triJoinT hd]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun η _ => ?_
    have hs : swapAt x.val y.val (triJoinT hd a b η) = triJoinT hd a b (swapAt x y η) :=
      Tensor.swapAt_right (triEquiv hd) x y _ η
    have hh : holeSign (triSign hd) x.val y.val (triJoinT hd a b η) =
        holeSign (stdSign _) x y η :=
      Tensor.holeSign_right (triEquiv hd) _ _ x y _ η
    rw [hs,hh,triJoinT_of_mem_layer hd a b η x.property,
      triJoinT_of_mem_layer hd a b η y.property]
    rfl
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [ordCost_euclid]
    refine Finset.sum_congr rfl fun k _ => congrArg (ordCost (stdSign _) x y) ?_
    funext η
    change triGauge hd (triJoinT hd a b η) • F (triJoinT hd a b η) k = _
    rw [Complex.real_smul]
    rfl

section Auxiliary

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

def scaledRow (w : ℝ) (U : Fock (V ⊕ D)) (Z : Finset D) (X : Finset V) : ℂ :=
  (Real.sqrt w : ℂ) * unwrapWedge U X Z

lemma amp_scaledRow (w : ℝ) (U : Fock (V ⊕ D)) (Z : Finset D) (Y : Finset V) (x : V) :
    amp (stdSign _).sgn (scaledRow w U Z) Y x =
      (Real.sqrt w : ℂ) * unwrapWedge (annihilate (Sum.inl x) U) Y Z := by
  rw [unwrapWedge_annihilate_inl]
  by_cases hx : x ∈ Y <;> simp [amp,hx,scaledRow,mul_left_comm]

lemma scaledRow_density {w : ℝ} (hw : 0 ≤ w) (U : Fock (V ⊕ D)) (x y : V) :
    (∑ Z, ∑ Y,
      amp (stdSign _).sgn (scaledRow w U Z) Y x *
        conj (amp (stdSign _).sgn (scaledRow w U Z) Y y)) =
      (w : ℂ) * ⟪annihilate (Sum.inl y) U, annihilate (Sum.inl x) U⟫_ℂ := by
  rw [Finset.sum_comm,← sum_unwrapWedge_conj_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [amp_scaledRow,amp_scaledRow,map_mul,Complex.conj_ofReal]
  have hs : (Real.sqrt w : ℂ)^2 = w := by exact_mod_cast Real.sq_sqrt hw
  conv_rhs => rw [← hs]
  ring

end Auxiliary

theorem lifted_bond {D κ : Type} [Fintype D] [DecidableEq D] [Fintype κ]
    (hA : A ⊆ layer I J) {ξ : Sites d L → Spinor}
    (hξ : ∀ z ∈ layer I J, z ∉ A → sq2 (ξ z) = 1)
    {g : Cfg ↥A → EuclideanSpace ℂ κ} (hg : (∑ τ, ‖g τ‖^2) = 1)
    {w : ℝ} (hw : 0 ≤ w) (U : Fock (↥(layer I J) ⊕ D))
    (hU : ∀ X, (¬∀ z ∈ X, z.val ∉ A) → ∀ Z, unwrapWedge U X Z = 0)
    {x y : ↥(layer I J)} (hxy : x ≠ y) :
    let f := fun Z k => spinLift hA (fun τ => g τ k) ξ (scaledRow w U Z)
    (∑ Z, ∑ k, (ordCost (stdSign _) x y (f Z k) + ordCost (stdSign _) y x (f Z k))) =
      hopForm (fun z => ξ z.val) x y (fun z r =>
        (w:ℂ) * ⟪annihilate (Sum.inl r) U, annihilate (Sum.inl z) U⟫_ℂ) := by
  intro f
  let M := fun (Z : Finset D) (z r : ↥(layer I J)) =>
    ∑ Y, amp (stdSign _).sgn (scaledRow w U Z) Y z *
      conj (amp (stdSign _).sgn (scaledRow w U Z) Y r)
  have he : (fun z r => (w:ℂ) * ⟪annihilate (Sum.inl r) U, annihilate (Sum.inl z) U⟫_ℂ) =
      fun z r => ∑ Z, M Z z r := funext fun z => funext fun r => (scaledRow_density hw U z r).symm
  rw [he, hopForm_sum _ _ _ _ M]
  refine Finset.sum_congr rfl fun Z _ => ?_
  have hu (X) (hX : ¬∀ z ∈ X, z.val ∉ A) : scaledRow w U Z X = 0 := by
    rw [scaledRow, hU X hX Z, mul_zero]
  have hsum : (∑ k, ∑ τ, ‖g τ k‖^2) = 1 := by
    rw [Finset.sum_comm,← hg]
    exact Finset.sum_congr rfl fun τ _ => (PiLp.norm_sq_eq_of_L2 _ _).symm
  unfold f
  simp_rw [spinLift_bond hA _ hξ hu hxy,← Finset.mul_sum,hsum,mul_one]
  rfl

end WeakExchange.JointState
