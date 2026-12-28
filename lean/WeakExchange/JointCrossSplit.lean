-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointCrossSigns
public import WeakExchange.JointLiftedBond
import Mathlib

/-! # Boundary hopping on a slice with the other interior fixed -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

/-- Restrict the expansion to slices of an arbitrary site decomposition
whose vacancy sign is known on the moving bond. -/
lemma rowBond_join {V B D : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
    [Fintype D] [DecidableEq D] (s : SignRule V) (x y : V) (i : B) (j : D)
    (p : ℝ) (f : TJConf V → ℂ) (J : TJConf B → TJConf D → TJConf V)
    (hx : ∀ a η, J a η x = a i) (hy : ∀ a η, J a η y = η j)
    (hix : ∀ a η t, Function.update (J a η) x (some t) = J (Function.update a i (some t)) η)
    (hjy : ∀ a η t, Function.update (J a η) y (some t) = J a (Function.update η j (some t)))
    (he : ∀ a η, emptySign s x y (J a η) = p * crossSign i a * jwSign j ((holes η).erase j)) :
    (∑ a, ∑ η, emptyBond s x y f (J a η)) = rowBond p i j (fun a η => f (J a η)) := by
  unfold rowBond
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold emptyBond nsq Exclusion.siteWt rowLink
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [hx,hy,hix,hjy,he]
  by_cases ha : a i = none
  · simp only [↓reduceIte,true_and,ha]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))]
    simp only [Finset.sum_ite_irrel,Finset.sum_const_zero]
  · simp [ha]

local instance instDecidableEqSitesCrossSplit {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {I J : Region d L} (hd : Disjoint I J)
    {κ : Type} [Fintype κ] (F : TJConf (Sites d L) → EuclideanSpace ℂ κ)

lemma emptyBond_coordinates {x y : Sites d L} (hxy : x ≠ y) :
    ordCost (stdSign _) x y F + ordCost (stdSign _) y x F =
      ∑ k, ∑ a, ∑ b, ∑ η, emptyBond (triSign hd) x y
        (fun ζ => (triGauge hd ζ:ℂ) * F ζ k) (triJoinT hd a b η) := by
  rw [ordCost_euclid,ordCost_euclid,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← ordCost_pairGauge (triSign hd) (stdSign _) x y,
    ← ordCost_pairGauge (triSign hd) (stdSign _) y x,bond_empty _ _ hxy,sum_triJoinT hd]
  simp only [Complex.real_smul, triGauge]

theorem physical_first (x : ↥I) (y : ↥(layer I J)) :
    ordCost (stdSign _) x.val y.val F + ordCost (stdSign _) y.val x.val F =
      ∑ b, ∑ k, rowBond ((-1:ℝ)^(holes b).card) x y (fun a => layerRow hd F a b k) := by
  have hxy : x.val ≠ y.val := fun e =>
    Finset.disjoint_left.mp (disjoint_left_layer I J) x.property (e.symm ▸ y.property)
  rw [emptyBond_coordinates hd F hxy,Finset.sum_comm (s := (Finset.univ : Finset (TJConf ↥J)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine rowBond_join (triSign hd) x.val y.val x y ((-1:ℝ)^(holes b).card)
    (fun ζ => (triGauge hd ζ:ℂ) * F ζ k) (fun a η => triJoinT hd a b η) ?_ ?_ ?_ ?_
    (fun a η => emptySign_first hd a b η x y)
  · intro a η
    exact Tensor.joinT_inl (triEquiv hd) _ η (Sum.inl x)
  · intro a η
    exact Tensor.joinT_inr (triEquiv hd) _ η y
  · intro a η t
    refine Eq.trans (update_left (triEquiv hd) _ η (Sum.inl x) t) ?_
    exact congrArg (fun r => Tensor.joinT (triEquiv hd) r η)
      (update_left (Equiv.refl _) a b x t)
  · intro a η t
    exact update_right (triEquiv hd) _ η y t

theorem physical_second (x : ↥J) (y : ↥(layer I J)) :
    ordCost (stdSign _) x.val y.val F + ordCost (stdSign _) y.val x.val F =
      ∑ a, ∑ k, rowBond 1 x y (fun b => layerRow hd F a b k) := by
  have hxy : x.val ≠ y.val := fun e =>
    Finset.disjoint_left.mp (disjoint_right_layer I J) x.property (e.symm ▸ y.property)
  rw [emptyBond_coordinates hd F hxy,Finset.sum_comm (s := (Finset.univ : Finset (TJConf ↥I)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  refine rowBond_join (triSign hd) x.val y.val x y 1
    (fun ζ => (triGauge hd ζ:ℂ) * F ζ k) (fun b η => triJoinT hd a b η) ?_ ?_ ?_ ?_
    (fun b η => emptySign_second hd a b η x y)
  · intro b η
    exact Tensor.joinT_inl (triEquiv hd) _ η (Sum.inr x)
  · intro b η
    exact Tensor.joinT_inr (triEquiv hd) _ η y
  · intro b η t
    refine Eq.trans (update_left (triEquiv hd) _ η (Sum.inr x) t) ?_
    exact congrArg (fun r => Tensor.joinT (triEquiv hd) r η)
      (update_right (Equiv.refl _) a b x t)
  · intro b η t
    exact update_right (triEquiv hd) _ η y t

end WeakExchange.JointState
