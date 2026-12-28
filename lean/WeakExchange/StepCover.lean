-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ActiveCost
public import WeakExchange.PlanPay
import Mathlib

/-! # Covering the positive-cost reads on a single path -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

section Sums
variable {α β : Type*} [DecidableEq α] {f : α → ℝ}

/-- Charging all occurrences in a cover is an upper bound even when
several parts contain the same read. -/
lemma charge_union (hf : ∀ a, 0 ≤ f a) (S T : Finset α) :
    ∑ a ∈ S ∪ T, f a ≤ (∑ a ∈ S, f a) + ∑ a ∈ T, f a := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hf i)

lemma charge_cover (hf : ∀ a, 0 ≤ f a) (S : Finset β) (T : β → Finset α) :
    ∑ a ∈ S.biUnion T, f a ≤ ∑ b ∈ S, ∑ a ∈ T b, f a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert b S hb ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hb]
    exact (charge_union hf _ _).trans (add_le_add_right ih _)

lemma charge_support (hf : ∀ a, 0 ≤ f a) {S T : Finset α}
    (hST : ∀ a ∈ S, f a ≠ 0 → a ∈ T) :
    ∑ a ∈ S, f a ≤ ∑ a ∈ T, f a := by
  calc
    _ = ∑ a ∈ S ∩ T, f a := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left ?_
      exact fun a ha hn => by_contra fun he => hn (Finset.mem_inter.mpr ⟨ha,hST a ha he⟩)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun a _ _ => hf a)

end Sums

variable {d : Dim} {L q M k : ℕ} [NeZero L] {J b : ℝ}

def baseSteps (a : Sites d L) : Finset (ReadStep d L) :=
  {.block 0 a, .mix a, .occ a, .high a}

def collarSteps (q M : ℕ) (u : Sites d L → Kind) : Finset (ReadStep d L) :=
  (neighborsOfActive d L q M u).biUnion (baseSteps (d := d))

def topSteps (d : Dim) (L q k : ℕ) [NeZero L] : Finset (ReadStep d L) :=
  (corners d L (blockSide q k)).image (ReadStep.block k)

namespace PlanState

def opening (st : PlanState d L) (q j : ℕ) (b : ℝ) : Finset (Sites d L) :=
  open Classical in
  (corners d L (blockSide q (j+1))).filter fun p =>
    st.bState (j+1) p ≠ .unread ∧ ¬ st.isDeep q b (j+1) p

def lowerSteps (st : PlanState d L) (q k : ℕ) (b : ℝ) : Finset (ReadStep d L) :=
  (Finset.range k).biUnion fun j => (st.opening q j b).biUnion fun p =>
    (childBlocks d L q j p).image (ReadStep.block j)

def cover (st : PlanState d L) (q M k : ℕ) (b : ℝ) : Finset (ReadStep d L) :=
  topSteps d L q k ∪ st.lowerSteps q k b ∪ collarSteps (d := d) q M st.u

lemma cover_top (st : PlanState d L) {j : ℕ} (hjk : j = k) {a : Sites d L}
    (ha : a ∈ corners d L (blockSide q j)) : ReadStep.block j a ∈ st.cover q M k b := by
  subst k
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))

lemma cover_open (st : PlanState d L) {j : ℕ} (hjk : j < k) {a : Sites d L}
    (he : ∃ p ∈ corners d L (blockSide q (j + 1)), a ∈ childBlocks d L q j p ∧
      st.bState (j+1) p ≠ .unread ∧ ¬ st.isDeep q b (j+1) p) :
    ReadStep.block j a ∈ st.cover q M k b := by
  classical
  obtain ⟨p,hp,ha,hr⟩ := he
  refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_range.mpr hjk, Finset.mem_biUnion.mpr ⟨p,?_,Finset.mem_image_of_mem _ ha⟩⟩))
  exact Finset.mem_filter.mpr ⟨hp,hr⟩

lemma cover_base (st : PlanState d L) {a : Sites d L} {t : ReadStep d L}
    (ha : a ∈ neighborsOfActive d L q M st.u) (ht : t ∈ baseSteps a) :
    t ∈ st.cover q M k b :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,ha,ht⟩)

theorem cover_step (hL : q ∣ L) (h2q : 2*q ≤ L) (hq : 4 ≤ q)
    {st : PlanState d L} {X : Finset (Sites d L)}
    (hfit : (symGrid d L q hL h2q).stateFits J b k st X) (hm : 1 ≤ M)
    (t : ReadStep d L) (hv : st.ValidStep q M k b t)
    (hc : (symGrid d L q hL h2q).stepCost J b X t ≠ 0) :
    t ∈ st.cover q M k b := by
  let D := symGrid d L q hL h2q
  have hf {a : Sites d L} (ha : a ∈ corners d L q) (hn : ¬ (st.u a).rich)
      (g : ℝ → ℝ) {z : ReadStep d L}
      (he : D.stepAngle J b z = fun Y => g (blockCount (gridCutoff d L q a) Y))
      (hz : D.stepCost J b X z ≠ 0) :
      a ∈ neighborsOfActive d L q M st.u := by
    apply priced_near_active hL h2q hq ha hn hfit.1 g _ hm
    intro hp
    apply hz
    rw [Grid.stepCost, he, hp, mul_zero]
  let B := rhoStarConst d * width d J q ^ d.toNat
  cases t with
  | block j a =>
    cases j with
    | succ j =>
      obtain ⟨hle,ha,_,ht⟩ := hv
      by_cases h : j + 1 = k
      · exact st.cover_top h ha
      · exact st.cover_open (lt_of_le_of_ne hle h) (ht.resolve_left h)
    | zero =>
      obtain ⟨ha,_,ht⟩ := hv
      by_cases hk : k = 0
      · exact st.cover_top hk.symm (by simpa using ha)
      rcases ht.resolve_left hk with hp|hne
      · exact st.cover_open (Nat.pos_of_ne_zero hk) hp
      refine st.cover_base (a := a) ?_ (by simp [baseSteps])
      by_cases hr : (st.u a).rich
      · obtain ⟨c,hc',hn,hd⟩ := hne
        exact active_in_neighbors (Finset.mem_filter.mpr ⟨ha, by
          intro he; simp [he, Kind.rich] at hr, c,hc',hn, by
          rw [torusMaxDist_comm]; exact hd⟩)
      · refine hf ha hr (fun n => blockAngle b 0 (n/B)) (z := .block 0 a) ?_ hc
        funext Y
        rw [Grid.stepAngle, D.blockOcc_zero J ha]
        rfl
  | mix a =>
    obtain ⟨ha, hn⟩ := hv
    exact st.cover_base (hf ha hn (fun n => mixAngle b (n/B)) (z := .mix a) rfl hc)
      (by simp [baseSteps])
  | occ a =>
    obtain ⟨ha, hs⟩ := hv
    have hn : ¬ (st.u a).rich := by cases he : st.u a <;> simp [he, Kind.sparse, Kind.rich] at hs ⊢
    exact st.cover_base (hf ha hn occAngle (z := .occ a) rfl hc) (by simp [baseSteps])
  | high a =>
    obtain ⟨ha, hs⟩ := hv
    have hn : ¬ (st.u a).rich := by cases he : st.u a <;> simp [he, Kind.mixed, Kind.rich] at hs ⊢
    exact st.cover_base (hf ha hn (fun n => highAngle (n/B)) (z := .high a) rfl hc)
      (by simp [baseSteps])

end PlanState
end WeakExchange
