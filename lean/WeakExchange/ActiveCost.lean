-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FinePrice
import Mathlib

/-! # Counting the finer reads that can cost energy

Each such read is either on a non-void cube in the collar, or within
one step of one. The volume factor in counting occupied cubes is harmless
because even the unnormalized read has cost of order s⁻².
-/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

variable {d : Dim} {L q M : ℕ} [NeZero L] {J b : ℝ}

def neighborsOfActive (d : Dim) (L q M : ℕ) [NeZero L] (u : Sites d L → Kind) :=
  (active d L q M u).biUnion (neighborhood d q 1)

lemma active_in_neighbors {u : Sites d L → Kind} {a : Sites d L}
    (ha : a ∈ active d L q M u) : a ∈ neighborsOfActive d L q M u := by
  refine Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨0, ?_, ?_⟩⟩
  · simp [Fintype.mem_piFinset]
  · funext i
    simp [stepBy]

lemma neighbors_card_le (u : Sites d L → Kind) :
    (neighborsOfActive d L q M u).card ≤ (active d L q M u).card * 3 ^ d.toNat := by
  refine Finset.card_biUnion_le.trans ?_
  simpa using Finset.sum_le_sum (s := active d L q M u)
    (fun a _ => neighborhood_card (q := q) (r := 1) a)

namespace Grid
variable (D : Grid d L q)

lemma paid_nonneg (hJ : 0 < J) (u : Sites d L → Kind) (X : Finset (Sites d L)) :
    0 ≤ D.pay J u X := by
  have hr := polaronR_pos d (show 0 < 4 / J by positivity)
  unfold Grid.pay
  refine add_nonneg (add_nonneg (Finset.sum_nonneg fun a _ => ?_)
    (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)) ?_
  · split <;> [exact add_nonneg zero_le_one (D.occ_nonneg hJ _ _); exact le_rfl]
  · split <;> norm_num
  · unfold width; positivity

/-- Unweighted count for any labeling. In particular, this bound needs no
state with positive norm realizing the leaf. -/
lemma active_count (hJ : 0 < J) (u : Sites d L → Kind) (X : Finset (Sites d L)) :
    ((active d L q M u).card : ℝ) ≤
      (((2:ℝ) * M + 1) ^ d.toNat + 1 + width d J q ^ d.toNat) * D.pay J u X := by
  let Q := corners d L q
  let F := collar d L q M u
  let B := Q.filter fun a => (u a).mixed
  let O := Q.filter fun a => u a = .occupied
  let P := D.pay J u X
  let s := width d J q
  have hs : 0 < s := by
    have := D.positive
    have := polaronR_pos d (show 0 < 4 / J by positivity)
    unfold s width
    positivity
  have hcover : active d L q M u ⊆ F ∪ B ∪ O := by
    intro a ha
    obtain ⟨hq, hv, hw⟩ := Finset.mem_filter.mp ha
    by_cases h : (u a).rich
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hq,h,hw⟩))
    by_cases hm : (u a).mixed
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq,hm⟩))
    have he : u a = .occupied := by
      cases he : u a <;> simp [he, Kind.rich, Kind.mixed] at h hm hv ⊢
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq,he⟩)
  have hsplit : (B.card : ℝ) + (O.card : ℝ) / s ^ d.toNat ≤ P := by
    have hm : (B.card : ℝ) ≤ ∑ a ∈ Q, if (u a).mixed then 1 + D.occ J a X else 0 := by
      rw [← Finset.sum_filter]
      calc
        _ = ∑ _a ∈ B, (1:ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun a _ => le_add_of_nonneg_right (D.occ_nonneg hJ a X)
    exact add_le_add_left (hm.trans (le_add_of_nonneg_right (Finset.sum_nonneg
      fun x _ => Finset.sum_nonneg fun y _ => by split <;> norm_num))) _
  have hf : (F.card:ℝ) ≤ (2 * (M:ℝ) + 1) ^ d.toNat * P := lemma_3_3_c D hJ u X M
  have hb : (B.card:ℝ) ≤ P :=
    (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg O.card) (by positivity))).trans hsplit
  have ho : (O.card:ℝ) ≤ P * s ^ d.toNat := (div_le_iff₀ (by positivity)).mp
    ((le_add_of_nonneg_left (Nat.cast_nonneg B.card)).trans hsplit)
  have hsum : (active d L q M u).card ≤ F.card + B.card + O.card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hcast : ((active d L q M u).card : ℝ) ≤ F.card + (B.card:ℝ) + O.card := by
    exact_mod_cast hsum
  change _ ≤ ((2 * (M:ℝ) + 1) ^ d.toNat + 1 + s ^ d.toNat) * P
  linarith only [hcast, hf, hb, ho]

end Grid

/-- Localization without dividing by the mass of a leaf. This covers a
hole entering a cutoff from the first exterior lattice layer too. -/
lemma priced_near_active (hL : q ∣ L) (h2q : 2*q ≤ L) (hq : 4 ≤ q)
    {a : Sites d L} (ha : a ∈ corners d L q) {u : Sites d L → Kind} (hna : ¬ (u a).rich)
    {X : Finset (Sites d L)}
    (hfit : ∀ c ∈ corners d L q, (symGrid d L q hL h2q).fits J b (u c) c X)
    (g : ℝ → ℝ) (hne : hopPrice (torusGraph d.toNat L)
      (fun Y => g (blockCount (gridCutoff d L q a) Y)) X ≠ 0) (hm : 1 ≤ M) :
    a ∈ neighborsOfActive d L q M u := by
  obtain ⟨c,hc,hd,hn⟩ := hopPrice_gridCutoff_ne_zero_exists_near hq hL h2q ha g X hne
  have hv : u c ≠ .void := fun he =>
    hn ((symGrid d L q hL h2q).void_empty hc (he ▸ hfit c hc))
  have hca : c ∈ active d L q M u :=
    Finset.mem_filter.mpr ⟨hc,hv,a,ha,hna,hd.trans (Nat.le_mul_of_pos_left q hm)⟩
  obtain ⟨k,hk,he⟩ := near_offset (r := 1) (pos_of_dvd_torus hL) hL ha hc (by
    simpa [near, torusMaxDist_comm a c] using hd)
  exact Finset.mem_biUnion.mpr ⟨c,hca,Finset.mem_image.mpr
    ⟨k, Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (hk i),he.symm⟩⟩

end WeakExchange
