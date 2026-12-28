-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointFreeExchange
import Mathlib

/-! # Exchange maximum on a union of disjoint free cells -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open ExDensity
local instance instDecidableEqSitesFreeMax {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]

def spinMax (A : Region d L) : ℝ :=
  exMax (subGraph (torusGraph d.toNat L) (· ∈ A))

omit [NeZero L] in
lemma spinMax_filter (A : Region d L) (p : Sites d L → Prop) [DecidablePred p] :
    exMax (subGraph (subGraph (torusGraph d.toNat L) (· ∈ A)) (fun x => p x.val)) =
      spinMax (A.filter p) := by
  refine exMax_congr
    { toFun := fun x => ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, x.2⟩⟩
      invFun := fun x => ⟨⟨x.1, (Finset.mem_filter.mp x.2).1⟩, (Finset.mem_filter.mp x.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } fun _ _ => Iff.rfl

omit [NeZero L] in
lemma spinMax_split (A : Region d L) (p : Sites d L → Prop) [DecidablePred p] :
    spinMax (A.filter p) + spinMax (A.filter (fun x => ¬p x)) ≤ spinMax A := by
  rw [← spinMax_filter A p,← spinMax_filter A (fun x => ¬p x)]
  exact exMax_sub_add_le (subGraph (torusGraph d.toNat L) (· ∈ A)) fun x => p x.val

omit [NeZero L] in
lemma spinMax_cells (C : Finset (Region d L)) (hd : Set.PairwiseDisjoint (C : Set (Region d L)) id)
    (A : Region d L) (hC : ∀ D ∈ C, D ⊆ A) :
    (∑ D ∈ C, spinMax D) ≤ spinMax A := by
  induction C using Finset.induction_on generalizing A with
  | empty =>
    rw [Finset.sum_empty]
    exact exMax_nonneg _
  | @insert D C hD ih =>
    have he := spinMax_split A (· ∈ D)
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hC _ (Finset.mem_insert_self _ _))] at he
    rw [Finset.sum_insert hD]
    refine le_trans (add_le_add le_rfl (ih ?_ _ ?_)) he
    · intro i hi j hj hn
      exact hd (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hn
    · intro B hB x hx
      have hB' : B ∈ insert D C := Finset.mem_insert_of_mem hB
      have hb : B ≠ D := fun h => hD (h ▸ hB)
      exact Finset.mem_filter.mpr ⟨hC B hB' hx,
        Finset.disjoint_left.mp (hd hB' (Finset.mem_insert_self _ _) hb) hx⟩

lemma spinMax_free_lower (C : Finset (Region d L))
    (hd : Set.PairwiseDisjoint (C : Set (Region d L)) id)
    (b : ℝ) (h : ∀ D ∈ C, ∃ ψ : Wave d L, nsq ψ = 1 ∧ b * D.card ≤ singlets d D ψ) :
    b * (C.biUnion id).card ≤ spinMax (C.biUnion id) := by
  have hc : (C.biUnion id).card = ∑ D ∈ C, D.card := Finset.card_biUnion hd
  rw [hc,Nat.cast_sum,Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) (spinMax_cells C hd _
    (fun D hD x hx => Finset.mem_biUnion.mpr ⟨D,hD,hx⟩))
  intro D hD
  obtain ⟨ψ,hψ,hb⟩ := h D hD
  exact hb.trans (singlets_le_exMax_of_unit d D hψ)

end WeakExchange.JointState
