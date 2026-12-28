-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointLayerBond
public import HubbardCoexistence.Phys.Exclusion.Sos
import Mathlib

/-! # Reindexing one hop by its two empty sites -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

variable {V : Type} [Fintype V] [DecidableEq V]

lemma bond_cost_expand {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s : SignRule V) (f : TJConf V → H) (x y : V) :
    ordCost s x y f + ordCost s y x f =
      Exclusion.siteWt f y + Exclusion.siteWt f x -
        Exclusion.edgeHop s f y x - Exclusion.edgeHop s f x y := by
  rw [Exclusion.ordCost_expand, Exclusion.ordCost_expand]
  ring

omit [Fintype V] in
lemma swap_fill {x y : V} (hxy : x ≠ y) {η : TJConf V}
    (hx : η x = none) (hy : η y = none) (t : Fin 2) :
    swapAt x y (Function.update η y (some t)) = Function.update η x (some t) := by
  funext z
  by_cases zx : z = x
  · simp [zx, swapAt]
  by_cases zy : z = y
  · simp [zy, swapAt, hx, hy, hxy, hxy.symm]
  simp [swapAt, Equiv.swap_apply_of_ne_of_ne zx zy, zx, zy]

lemma holes_fill (η : TJConf V) (z : V) (t : Fin 2) :
    holes (Function.update η z (some t)) = (holes η).erase z := by
  ext w
  by_cases hw : w = z <;> simp [holes, hw]

/-- Insert the transported spin at either end of a bond with both endpoints vacant. -/
lemma sum_moves {β : Type*} [AddCommMonoid β] {x y : V} (hxy : x ≠ y)
    (F : TJConf V → TJConf V → β) :
    (∑ η : TJConf V, if η x = none ∧ η y ≠ none then F η (swapAt x y η) else 0) =
      ∑ η : TJConf V, if η x = none ∧ η y = none then
        ∑ t : Fin 2, F (Function.update η y (some t)) (Function.update η x (some t))
        else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun η => (Function.update η y none, (η y).getD 0))
    (fun p => Function.update p.1 y (some p.2)) ?_ ?_ ?_ ?_ ?_
  · intro η h
    have hx := (Finset.mem_filter.mp h).2.1
    simp [hxy,hx]
  · rintro ⟨η,t⟩ h
    have hx : η x = none := (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2.1
    simp [hxy,hx]
  · intro η h
    obtain ⟨t,ht⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp h).2.2
    simp only [ht, Option.getD_some, Function.update_idem]
    rw [← ht, Function.update_eq_self]
  · rintro ⟨η,t⟩ h
    have hy := (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2.2
    simp only [Function.update_idem, Function.update_self, Option.getD_some]
    rw [show Function.update η y none = η by rw [← hy, Function.update_eq_self]]
  · intro η h
    obtain ⟨hx,hy⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨t,ht⟩ := Option.ne_none_iff_exists'.mp hy
    have hr : Function.update (Function.update η y none) y (some t) = η := by
      rw [Function.update_idem, ← ht, Function.update_eq_self]
    have hs := swap_fill hxy (η := Function.update η y none)
      (by simp [hxy,hx]) (by simp) t
    rw [hr] at hs
    simp only [ht, Option.getD_some, hr, hs]

lemma sum_both_holes {β : Type*} [AddCommMonoid β] {x y : V} (hxy : x ≠ y)
    (f : Finset V → β) :
    (∑ X : Finset V, if x ∈ X ∧ y ∈ X then f X else 0) =
      ∑ Y : Finset V, if x ∈ Y ∨ y ∈ Y then 0 else f (insert x (insert y Y)) := by
  have hx := sum_insert_flip x (fun X => if y ∈ X then f X else 0)
  have hy := sum_insert_flip y (fun X => if x ∈ X then 0 else f (insert x X))
  simp only [← ite_and] at hx
  rw [← hx]
  refine Eq.trans ?_ (hy.symm.trans ?_)
  · refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases hxY : x ∈ Y <;> by_cases hyY : y ∈ Y <;> simp [hxy.symm, hxY, hyY]
  refine Finset.sum_congr rfl fun Y _ => ?_
  by_cases hxY : x ∈ Y <;> by_cases hyY : y ∈ Y <;> simp [hxy, hxY, hyY]

end WeakExchange.JointState
