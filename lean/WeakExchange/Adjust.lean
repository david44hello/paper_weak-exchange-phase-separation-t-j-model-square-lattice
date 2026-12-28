-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Tiling
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

/-! # Correcting the number of particles after packing -/

variable {ι V : Type} [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- Keep a collection whose particle count is below the prescribed number
and falls short of the attainable minimum by at most one box. -/
lemma choose_packing (I : Finset ι) (n : ι → ℕ) (B : ℕ) (hn : ∀ i ∈ I, n i ≤ B) (m : ℕ) :
    ∃ T ⊆ I, (∑ i ∈ T, n i) ≤ m ∧ min (∑ i ∈ I, n i) m ≤ (∑ i ∈ T, n i) + B := by
  induction I using Finset.induction_on generalizing m with
  | empty => exact ⟨∅, Finset.Subset.refl _, by simp⟩
  | @insert i I hi ih =>
    by_cases h : n i ≤ m
    · obtain ⟨T, ht, hm, hmax⟩ := ih
        (fun j hj => hn j (Finset.mem_insert_of_mem hj)) (m - n i)
      have hni : i ∉ T := fun hit => hi (ht hit)
      refine ⟨insert i T, Finset.insert_subset_insert i ht, ?_⟩
      rw [Finset.sum_insert hni, Finset.sum_insert hi]
      omega
    · have hb := hn i (Finset.mem_insert_self _ _)
      refine ⟨∅, Finset.empty_subset _, ?_⟩
      rw [Finset.sum_empty]
      omega

variable {G : SimpleGraph V} [DecidableRel G.Adj] {J : ℝ} {Δ : ℕ}

omit [DecidableEq ι] in
lemma drop_bound (hj : 0 ≤ J) (hG : DegLe G Δ)
    (S : ι → Finset V) (n : ι → ℕ) {I T : Finset ι} (ht : T ⊆ I)
    (hn : ∀ i ∈ I, n i ≤ (S i).card) :
    ∑ i ∈ T, partF G J (S i) (n i) ≤
      (∑ i ∈ I, partF G J (S i) (n i)) +
        (1 + J) * Δ * ((∑ i ∈ I, (n i : ℝ)) - ∑ i ∈ T, (n i : ℝ)) := by
  let D := (1 + J) * Δ
  let g := fun i => partF G J (S i) (n i) + D * n i
  have hg (i : ι) (hi : i ∈ I) : 0 ≤ g i := by
    have hc : Fintype.card ↥(S i) = (S i).card := Fintype.card_coe _
    have hd : DegLe (subGraph G (· ∈ S i)) Δ := by
      convert! subGraph_degLe G (· ∈ S i) hG using 1
    have he := electron_lower (h := (S i).card - n i) hd hj (by
      rw [hc]; exact Nat.sub_le _ _)
    rw [hc, Nat.sub_sub_self (hn i hi)] at he
    unfold g D partF
    linarith only [he]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := g) ht fun i hi _ => hg i hi
  unfold g D at h
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  linarith only [h]

lemma add_electrons (hj : 0 ≤ J) (hG : DegLe G Δ)
    {m t : ℕ} (hm : m ≤ Fintype.card V) (ht : t ≤ m) :
    eTJ G J (Fintype.card V - m) ≤ eTJ G J (Fintype.card V - t) +
      (Δ:ℝ) * ((m:ℝ) - t) := by
  have he := Compare.tj_fill_many (stdSign V) hG hj (Fintype.card V - m) (m - t) (by omega)
  rw [show Fintype.card V - m + (m - t) = Fintype.card V - t by omega,
    Nat.cast_sub ht] at he
  exact he

/-- A uniform finite packing estimate. This accounts both for the discarded
boxes and for putting back the electrons needed for the prescribed sector. -/
theorem pack_corrected (hj : 0 ≤ J) (hG : DegLe G Δ)
    (S : ι → Finset V) (n : ι → ℕ) (I : Finset ι)
    (hd : (I : Set ι).PairwiseDisjoint S) (hn : ∀ i ∈ I, n i ≤ (S i).card)
    (B : ℕ) (hb : ∀ i ∈ I, n i ≤ B) {m : ℕ} (hm : m ≤ Fintype.card V) :
    eTJ G J (Fintype.card V - m) ≤
      (∑ i ∈ I, partF G J (S i) (n i)) +
      (1 + J) * Δ * (|(m:ℝ) - ∑ i ∈ I, (n i:ℝ)| + 2 * B) := by
  obtain ⟨T, ht, htm, hmin⟩ := choose_packing I n B hb m
  have hdt : (T : Set ι).PairwiseDisjoint S :=
    fun _ ha _ hb hne => hd (ht ha) (ht hb) hne
  have hp := (pack_parts G hj S n T hdt (fun i hi => hn i (ht hi))
    Finset.univ (fun _ _ => Finset.subset_univ _)).2
  rw [partF_univ] at hp
  have he := add_electrons hj hG hm htm
  have hl := drop_bound hj hG S n ht hn
  rw [Nat.cast_sum] at he
  let a := ∑ i ∈ I, (n i:ℝ)
  let t := ∑ i ∈ T, (n i:ℝ)
  have ht' : t ≤ (m:ℝ) := by unfold t; exact_mod_cast htm
  have hb' : min a (m:ℝ) ≤ t + B := by unfold a t; exact_mod_cast hmin
  have hc : (a - t) + ((m:ℝ) - t) ≤ |(m:ℝ) - a| + 2 * B := by
    rcases le_total a (m:ℝ) with h|h
    · rw [min_eq_left h] at hb'
      linarith [le_abs_self ((m:ℝ) - a)]
    · rw [min_eq_right h] at hb'
      linarith [neg_le_abs ((m:ℝ) - a)]
  have hD : 0 ≤ (1 + J) * (Δ:ℝ) := by positivity
  have hdiff := mul_le_mul_of_nonneg_left hc hD
  have hmul := mul_nonneg (mul_nonneg hj (Nat.cast_nonneg Δ)) (sub_nonneg.mpr ht')
  unfold a t at hdiff
  unfold t at hmul
  linarith only [he, hp, hl, hdiff, hmul]

end WeakExchange
