-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PathCharge
public import WeakExchange.LeafLaw
import Mathlib

/-! # Node sums as expectations of the path price -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

lemma sum_get_list {α : Type*} (l : List α) (F : α → ℝ) :
    (l.map F).sum = ∑ i, F (l.get i) := by
  rw [← Fin.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map l F).symm

variable {d : Dim} {L q : ℕ} [NeZero L]

namespace Grid
variable (D : Grid d L q)

def entries (J b : ℝ) (M k : ℕ) : List (PathEntry d L) :=
  (D.planTree J b M k).leavesOf (fun _ => 1)

lemma entries_partition (J b : ℝ) (M k : ℕ) (X : Finset (Sites d L)) :
    ∑ i, ((D.entries J b M k).get i).1 X ^ 2 = 1 := by
  have h := (D.planTree J b M k).partition_leavesOf X (fun _ => 1)
  rw [sum_get_list, one_pow] at h
  exact h

/-- Charge against the squared amplitude of the input *after* labeling. -/
def leafCost (f : Wave d L) (e : PathEntry d L) : ℝ :=
  ∑ η, ‖labelState f e.1 η‖ ^ 2 * (pathHops e (holes η) / 2)

lemma node_cost_eq (J b : ℝ) (M k : ℕ) (f : Wave d L) :
    LabelTree.nodes (fun β θ => readCost (torusGraph d.toNat L) 1 β (labelState f θ))
      (D.planTree J b M k).toLabelTree (fun _ => 1) =
      ∑ i, leafCost f ((D.entries J b M k).get i) := by
  let G := torusGraph d.toNat L
  let K := fun β (η : TJConf (Sites d L)) => (‖f η‖ ^ 2 / 2) * hopPrice G β (holes η)
  have he : (fun β θ => readCost G 1 β (labelState f θ)) =
      (fun β θ => ∑ η, θ (holes η) ^ 2 * K β η) := by
    funext β θ
    rw [readCost, Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    simp only [labelState, weigh, Function.comp_apply, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, K]
    ring
  rw [he, PlanTree.nodes_eq_sum_leavesOf, sum_get_list]
  refine Finset.sum_congr rfl fun i _ => ?_
  let e := (D.entries J b M k).get i
  change (∑ η, e.1 (holes η) ^ 2 * (e.2.2.map fun p => K p.2 η).sum) = leafCost f e
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [labelState, weigh, Function.comp_apply, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, K, List.sum_map_mul_left, pathHops, G]
  ring

/-- Lemma 3.1 with the actual indexing of the adaptive tree. -/
theorem tree_charge (J b m : ℝ) (M k h : ℕ) (f : Wave d L) :
    let e := (D.entries J b M k).get
    (∑ i, torusGrand d L J m h (labelState f (e i).1)) -
      (∑ i, leafCost f (e i)) ≤ torusGrand d L J m h f := by
  intro e
  have ht := lemma_3_1 (stdSign _) (torusGraph d.toNat L) 1 J
    (2 * d.toReal * h - torusF d L (4/J) 0 - m*h) f (D.planTree J b M k).toLabelTree
  rw [D.node_cost_eq, ← PlanTree.sum_leavesOf, sum_get_list] at ht
  exact ht

end Grid
end WeakExchange
