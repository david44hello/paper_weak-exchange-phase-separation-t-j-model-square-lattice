-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletSums
import Mathlib

/-!
# Proposition 4.1 for one cell from the dense and the sparse labels
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open SquareTJ.SingletsInside SquareTJ.SingletsMove SquareTJ.SingletsSmallSet
open scoped BigOperators Classical

variable {L₁ L₂ : ℕ}

lemma cardCut_amp (p : ℕ → Prop) {g : LabelVertex L₁ L₂ → ℂ} (hg : CellAmp g) :
    CellAmp (cardCut p g) where
  off x B h := by
    unfold cardCut
    split_ifs
    · exact hg.off x B h
    · rfl
  zero x B' hx := by
    unfold cardCut
    have h1 : ∀ s ∈ Finset.univ \ insert x B', (insert s B').card = B'.card + 1 := by
      intro s hs
      refine Finset.card_insert_of_notMem fun h => ?_
      exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_insert_of_mem h)
    by_cases hp : p (B'.card + 1)
    · rw [← hg.zero x B' hx]
      refine Finset.sum_congr rfl fun s hs => ?_
      dsimp only
      rw [h1 s hs, ite_eq_left hp]
    · refine Finset.sum_eq_zero fun s hs => ?_
      dsimp only
      rw [h1 s hs, ite_eq_right hp]

lemma labelEdgeKin_cardCut_le (p : ℕ → Prop) (g : LabelVertex L₁ L₂ → ℂ) :
    labelEdgeKin (cardCut p g) ≤ labelEdgeKin g := by
  unfold labelEdgeKin
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ?_
  by_cases h : LabelEdge v w
  · rw [ite_eq_left h, ite_eq_left h]
    unfold cardCut
    rw [edge_card h]
    split_ifs
    · exact le_rfl
    · simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  · rw [ite_eq_right h, ite_eq_right h]

lemma cellSing_split (p : ℕ → Prop) (g : LabelVertex L₁ L₂ → ℂ) :
    cellSing g = cellSing (cardCut p g) + cellSing (cardCut (fun n => ¬p n) g) := by
  unfold cellSing
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases h : p B.card
  · have h1 : ∀ x, cardCut p g (x, B) = g (x, B) := fun x => ite_eq_left h
    have h2 : ∀ x, cardCut (fun n => ¬p n) g (x, B) = 0 := fun x => ite_eq_right (not_not.mpr h)
    simp only [h1, h2]
    simp
  · have h1 : ∀ x, cardCut p g (x, B) = 0 := fun x => ite_eq_right h
    have h2 : ∀ x, cardCut (fun n => ¬p n) g (x, B) = g (x, B) := fun x => ite_eq_left h
    simp only [h1, h2]
    simp

lemma cellG_cardCut (b : ℕ) (τ : ℝ) (g : LabelVertex L₁ L₂ → ℂ) :
    cellG b τ (cardCut (fun n => ¬τ * ((L₁ * L₂ : ℕ) : ℝ) < (n : ℝ)) g) = cellG b τ g := by
  unfold cellG
  refine Finset.sum_congr rfl fun B' _ => ?_
  by_cases hB : (B'.card : ℝ) + 1 ≤ τ * ((L₁ * L₂ : ℕ) : ℝ)
  · rw [ite_eq_left hB, ite_eq_left hB]
    have h1 : ∀ (a : Fin 2) (y : CellPt L₁ L₂), y ∉ B' →
        cellM (cardCut (fun n => ¬τ * ((L₁ * L₂ : ℕ) : ℝ) < (n : ℝ)) g) B' a y =
          cellM g B' a y := by
      intro a y hy
      have h2 : ¬τ * ((L₁ * L₂ : ℕ) : ℝ) < ((insert y B').card : ℝ) := by
        rw [Finset.card_insert_of_notMem hy]
        push_cast at hB ⊢
        linarith
      unfold cellM cardCut
      dsimp only
      rw [ite_eq_left h2, ite_eq_left h2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : y ∉ B' ∧ up a y ∉ B' ∧ Iso b B' y ∧ Iso b B' (up a y)
    · rw [ite_eq_left h, ite_eq_left h, h1 a _ h.2.1, h1 a _ h.1]
    · rw [ite_eq_right h, ite_eq_right h]
  · rw [ite_eq_right hB, ite_eq_right hB]

lemma cellG_nonneg (b : ℕ) (τ : ℝ) (g : LabelVertex L₁ L₂ → ℂ) : 0 ≤ cellG b τ g := by
  unfold cellG
  refine Finset.sum_nonneg fun B' _ => ?_
  split_ifs
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun y _ => ?_
    split_ifs <;> positivity
  · exact le_rfl

/-- **`CellBound` from `CellDense` and `CellSparse`.** -/
theorem cellBound_of (hd : CellDense) (hs : CellSparse) : CellBound := by
  obtain ⟨C₁, hC₁, h1⟩ := hd
  obtain ⟨C₂, hC₂, h2⟩ := hs
  refine ⟨C₁ + C₂, by positivity, fun δ hδ hδ1 => ?_⟩
  obtain ⟨b₀, hb₀, h3⟩ := h2 δ hδ hδ1
  refine ⟨b₀, hb₀, fun b hb => ?_⟩
  obtain ⟨l₀, h4⟩ := h3 b hb
  refine ⟨l₀, fun l hl L₁ L₂ hc g hg => ?_⟩
  let p : ℕ → Prop := fun n => tau l * ((L₁ * L₂ : ℕ) : ℝ) < (n : ℝ)
  have h5 := h1 l L₁ L₂ hc _ (cardCut_amp p hg)
  have h6 := h4 l hl L₁ L₂ hc _ (cardCut_amp (fun n => ¬p n) hg) fun x B hB =>
    ite_eq_right (not_not.mpr hB)
  rw [cellG_cardCut] at h6
  have h7 := labelEdgeKin_cardCut_le (fun n => ¬p n) g
  have h8 := labelEdgeKin_nonneg (cardCut p g)
  have h9 := cellG_nonneg b (tau l) g
  have h10 := labelEdgeKin_nonneg g
  rw [cellSing_split p g]
  have hl2 : (0 : ℝ) ≤ (l : ℝ) ^ 2 := by positivity
  change _ ≤ (C₁ + C₂) * (l : ℝ) ^ 2 *
    (cellG b (tau l) g + labelEdgeKin (cardCut p g) + δ * labelEdgeKin g)
  calc _ ≤ C₁ * (l : ℝ) ^ 2 * labelEdgeKin (cardCut p g) +
        C₂ * (l : ℝ) ^ 2 * (cellG b (tau l) g + δ * labelEdgeKin g) := by
        refine add_le_add h5 (h6.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h7 hδ.le)
    _ ≤ _ := by
        have e1 : 0 ≤ C₁ * (l : ℝ) ^ 2 * (cellG b (tau l) g + δ * labelEdgeKin g) := by positivity
        have e2 : 0 ≤ C₂ * (l : ℝ) ^ 2 * labelEdgeKin (cardCut p g) := by positivity
        nlinarith

end SquareTJ.CrudeSinglet
