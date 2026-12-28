-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletDefs
import Mathlib

/-!
# `Y_D` in one cell, with the number of the flipped sites (`SquareTJ.CrudeSinglet.cellY_core`)

This is `SingletsGood.prop_4_1_singlets_cell_Y` with one change: the condition on `Nstar v` is only
for vertices `v` with `|B'| + 1` flipped sites. Without this the condition on the size of `Nstar v`
cannot be met, because `v` could have any number of flipped sites. The proof is the same.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open SquareTJ.SingletsInside SquareTJ.SingletsMove SquareTJ.SingletsSmallSet
open SquareTJ.Singlets SquareTJ.SingletsGood
open scoped BigOperators Classical

/-- The number of the flipped sites is constant along a path. -/
lemma labelPath_card {L₁ L₂ : ℕ} : ∀ (p : List (LabelVertex L₁ L₂)) (v w : LabelVertex L₁ L₂),
    IsLabelPath v w p → ∀ u ∈ p, u.2.card = v.2.card
  | [], _, _, _, _, hu => by simp at hu
  | [x], v, w, h, u, hu => by
    rw [List.mem_singleton.mp hu, h.1]
  | x :: y :: rest, v, w, h, u, hu => by
    obtain ⟨h1, h2, h3⟩ := h
    rcases List.mem_cons.mp hu with hu | hu
    · rw [hu, h1]
    · rw [labelPath_card (y :: rest) y w h3 u hu, h1, h2.2]
      exact Finset.card_map _

theorem cellY_core :
    ∃ C_move : ℕ, ∃ C : ℝ, 1 ≤ C_move ∧ 0 < C ∧
      ∀ (l L₁ L₂ : ℕ), 3 ≤ l → l ≤ L₁ → L₁ ≤ 2 * l → l ≤ L₂ → L₂ ≤ 2 * l →
      ∀ (ϑ₁ ϑ_star : ℝ), 0 < ϑ₁ → Real.sqrt ϑ₁ ≤ 1 / 42 →
        (1 : ℝ) / (l : ℝ) ^ 2 ≤ ϑ_star → ϑ_star ≤ 1 →
      ∀ (ℬ : Finset (Finset (CellPt L₁ L₂))),
        (∀ B' ∈ ℬ, 4 * (B'.card + 1) ≤ L₁ * L₂) →
      ∀ (g : LabelVertex L₁ L₂ → ℂ)
        (N₀ : Finset (CellPt L₁ L₂) → Finset (CellPt L₁ L₂))
        (Nstar : LabelVertex L₁ L₂ → Finset (CellPt L₁ L₂))
        (m1 m2 : Finset (CellPt L₁ L₂) → CellPt L₁ L₂ → ℂ),
        (∀ B' ∈ ℬ, ((N₀ B' ∪ B').card : ℝ) ≤ ϑ₁ * ((L₁ * L₂ : ℕ) : ℝ)) →
        (∀ B' ∈ ℬ, ∑ s ∈ Finset.univ \ B', cellMean g B' s = 0) →
        (∀ v : LabelVertex L₁ L₂, ((Nstar v).card : ℝ) ≤ ϑ_star * ((L₁ * L₂ : ℕ) : ℝ)) →
        (∀ B' ∈ ℬ, ∀ v : LabelVertex L₁ L₂,
          v.2.card = B'.card + 1 →
          (∀ b ∈ B', ∃ w ∈ insert v.1 v.2, cellDist b w ≤ C_move) →
          badSetN (N₀ B' ∪ B') (Real.sqrt ϑ₁ * (l : ℝ)) ⊆ Nstar v) →
        ∑ B' ∈ ℬ, ∑ s ∈ Finset.univ \ B', ‖cellMean g B' s‖ ^ 2 ≤
          C * Real.sqrt ϑ_star * (l : ℝ) ^ 2 * labelEdgeKin g +
          C / (l : ℝ) ^ 6 *
            ∑ B : Finset (CellPt L₁ L₂), (B.card : ℝ) *
              ∑ x ∈ Finset.univ \ B, ‖g (x, B)‖ ^ 2 +
          (80 / 3 : ℝ) * ∑ B' ∈ ℬ,
            let M := N₀ B' ∪ B'
            let T₀ := Finset.univ \ M
            let T := Finset.univ \ badSetN M (Real.sqrt ϑ₁ * (l : ℝ))
            (1 / ((L₁ * L₂ : ℕ) : ℝ)) *
              ∑ s ∈ T, ∑ s' ∈ T, if DirectPair T₀ s s' then
                let s'' : CellPt L₁ L₂ := (s.1, s'.2)
                ‖cellMean g B' s - m1 B' s‖ ^ 2 +
                  ‖m1 B' s - m1 B' s''‖ ^ 2 +
                  ‖m1 B' s'' - m2 B' s''‖ ^ 2 +
                  ‖m2 B' s'' - m2 B' s'‖ ^ 2 +
                  ‖m2 B' s' - cellMean g B' s'‖ ^ 2
              else 0 := by
  classical
  obtain ⟨C_move, hCm, hmove⟩ := lemma_4_3_move
  obtain ⟨C₄, hC₄, hsmall⟩ := lemma_4_4_smallset C_move hCm
  refine ⟨C_move, (4 / 3 : ℝ) * C₄, hCm, by positivity, ?_⟩
  intro l L₁ L₂ hl hL₁lo hL₁hi hL₂lo hL₂hi ϑ₁ ϑ_star hϑ0 hϑ_sm hϑs_lo hϑs_hi
    ℬ hℬ g N₀ Nstar m1 m2 hM hzero hNstar hNcov
  have hD_pos : (0 : ℝ) < ((L₁ * L₂ : ℕ) : ℝ) := by
    have : 0 < L₁ * L₂ := Nat.mul_pos (by omega) (by omega)
    exact Nat.cast_pos.mpr this
  -- Extract the moving-spin path family `P x s s' B'` from Lemma 4.3 (`lemma_4_3_move`)
  have hP_exists : ∀ (x s s' : CellPt L₁ L₂),
      ∃ P : Finset (CellPt L₁ L₂) → List (LabelVertex L₁ L₂),
        x ≠ s → x ≠ s' → s ≠ s' →
        (∀ B' : Finset (CellPt L₁ L₂), x ∉ B' → s ∉ B' → s' ∉ B' →
          IsLabelPath (x, insert s B') (x, insert s' B') (P B') ∧
          (pathEdges (P B')).length ≤ C_move * l ∧
          (∀ v ∈ P B', NearSeg (C_move : ℝ) x s' v.1 ∨ NearSeg (C_move : ℝ) s' s v.1) ∧
          (∀ v ∈ P B', ∀ b ∈ B', ∃ w ∈ insert v.1 v.2, cellDist b w ≤ C_move)) ∧
        (∀ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂,
          ((Finset.univ.filter fun B' : Finset (CellPt L₁ L₂) =>
            x ∉ B' ∧ s ∉ B' ∧ s' ∉ B' ∧ e ∈ pathEdges (P B')).card) ≤ C_move) := by
    intro x s s'
    by_cases h : x ≠ s ∧ x ≠ s' ∧ s ≠ s'
    · obtain ⟨P, hP1, hP2⟩ := hmove l L₁ L₂ hl hL₁lo hL₁hi hL₂lo hL₂hi x s s' h.1 h.2.1 h.2.2
      exact ⟨P, fun _ _ _ => ⟨hP1, hP2⟩⟩
    · refine ⟨fun _ => [], fun h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim⟩
  choose P hP using hP_exists
  let N : Finset (CellPt L₁ L₂) → Finset (CellPt L₁ L₂) :=
    fun B' => (Finset.univ \ B') ∩ badSetN (N₀ B' ∪ B') (Real.sqrt ϑ₁ * (l : ℝ))
  -- Apply Lemma 4.4 (`lemma_4_4_smallset`) to `N` and `Nstar`
  have hbad_sum :
      ∑ B' ∈ ℬ, (1 / ((L₁ * L₂ : ℕ) : ℝ)) *
        ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
          ‖cellMean g B' s - cellMean g B' s'‖ ^ 2 ≤
        C₄ * Real.sqrt ϑ_star * (l : ℝ) ^ 2 * labelEdgeKin g +
        C₄ / (l : ℝ) ^ 6 *
          ∑ B : Finset (CellPt L₁ L₂), (B.card : ℝ) *
            ∑ x ∈ Finset.univ \ B, ‖g (x, B)‖ ^ 2 := by
    refine hsmall l L₁ L₂ hl hL₁lo hL₁hi hL₂lo hL₂hi ϑ_star hϑs_lo hϑs_hi ℬ hℬ g P N Nstar
      (fun B' _ => Finset.inter_subset_left) hNstar ?_
    intro x s s' hxs hxs' hss'
    obtain ⟨hP1, hP2⟩ := hP x s s' hxs hxs' hss'
    refine ⟨?_, ?_⟩
    · intro B' hB' hx hs hs'
      obtain ⟨hp1, hp2, hp3, hp4⟩ := hP1 B' hx hs hs'
      refine ⟨hp1, hp2, hp3, fun v hv => ?_⟩
      exact Finset.inter_subset_right.trans (hNcov B' hB' v
        ((labelPath_card _ _ _ hp1 v hv).trans (Finset.card_insert_of_notMem hs)) (hp4 v hv))
    · intro e
      have hle : ((ℬ.filter fun B' =>
            x ∉ B' ∧ s ∉ B' ∧ s' ∉ B' ∧ e ∈ pathEdges (P x s s' B')).card) ≤
          ((Finset.univ.filter fun B' : Finset (CellPt L₁ L₂) =>
            x ∉ B' ∧ s ∉ B' ∧ s' ∉ B' ∧ e ∈ pathEdges (P x s s' B')).card) := by
        refine Finset.card_le_card fun B' hB' => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB' ⊢
        exact hB'.2
      have hP2e := hP2 e
      convert hle.trans hP2e using 2
  -- Pointwise cell decomposition for each `B' ∈ ℬ` using `cell_Y_decomp_direct`
  have hper_B : ∀ B' ∈ ℬ,
      ∑ s ∈ Finset.univ \ B', ‖cellMean g B' s‖ ^ 2 ≤
        (4 / 3 : ℝ) * ((1 / ((L₁ * L₂ : ℕ) : ℝ)) *
          ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
            ‖cellMean g B' s - cellMean g B' s'‖ ^ 2) +
        (80 / 3 : ℝ) *
          (let M := N₀ B' ∪ B'
           let T₀ := Finset.univ \ M
           let T := Finset.univ \ badSetN M (Real.sqrt ϑ₁ * (l : ℝ))
           (1 / ((L₁ * L₂ : ℕ) : ℝ)) *
             ∑ s ∈ T, ∑ s' ∈ T, if DirectPair T₀ s s' then
               let s'' : CellPt L₁ L₂ := (s.1, s'.2)
               ‖cellMean g B' s - m1 B' s‖ ^ 2 +
                 ‖m1 B' s - m1 B' s''‖ ^ 2 +
                 ‖m1 B' s'' - m2 B' s''‖ ^ 2 +
                 ‖m2 B' s'' - m2 B' s'‖ ^ 2 +
                 ‖m2 B' s' - cellMean g B' s'‖ ^ 2
             else 0) := by
    intro B' hB'
    have hcell := cell_Y_decomp_direct (by omega : 1 ≤ l) hL₁lo hL₁hi hL₂lo hL₂hi B' (N₀ B')
      hϑ0 hϑ_sm (hM B' hB') (cellMean g B') (m1 B') (m2 B') (hzero B' hB')
    -- Compare `1 / |D \ B'| ≤ (4 / 3) * (1 / |D|)` using `4 * (|B'| + 1) ≤ |D|`
    have hcard_S : 3 * (L₁ * L₂) ≤ 4 * (Finset.univ \ B').card := by
      have hcard_diff : (Finset.univ \ B').card + B'.card = L₁ * L₂ := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B')
        simpa [Fintype.card_prod, Fintype.card_fin] using h1
      have h4 := hℬ B' hB'
      omega
    have hS_pos : (0 : ℝ) < ((Finset.univ \ B').card : ℝ) := by
      have : 0 < (Finset.univ \ B').card := by
        have : 0 < L₁ * L₂ := Nat.mul_pos (by omega) (by omega)
        omega
      exact Nat.cast_pos.mpr this
    have hinv_le : 1 / ((Finset.univ \ B').card : ℝ) ≤ (4 / 3 : ℝ) * (1 / ((L₁ * L₂ : ℕ) : ℝ)) := by
      have hcr : (3 : ℝ) * ((L₁ * L₂ : ℕ) : ℝ) ≤ 4 * ((Finset.univ \ B').card : ℝ) := by
        exact_mod_cast hcard_S
      rw [div_le_iff₀ hS_pos]
      have hstep : 1 * (3 * ((L₁ * L₂ : ℕ) : ℝ)) ≤ 4 * ((Finset.univ \ B').card : ℝ) := by linarith
      have hdiv := (le_div_iff₀ (show (0 : ℝ) < 3 * ((L₁ * L₂ : ℕ) : ℝ) by positivity)).mpr hstep
      refine hdiv.trans_eq ?_
      field_simp [hD_pos.ne']
    have hinv20_le : 20 / ((Finset.univ \ B').card : ℝ) ≤
        (80 / 3 : ℝ) * (1 / ((L₁ * L₂ : ℕ) : ℝ)) := by
      have : 20 / ((Finset.univ \ B').card : ℝ) = 20 * (1 / ((Finset.univ \ B').card : ℝ)) := by ring
      rw [this]
      linarith [mul_le_mul_of_nonneg_left hinv_le (by norm_num : (0 : ℝ) ≤ 20)]
    have hnn1 : 0 ≤ ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
        ‖cellMean g B' s - cellMean g B' s'‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∑ s ∈ Finset.univ \ badSetN (N₀ B' ∪ B') (Real.sqrt ϑ₁ * (l : ℝ)),
        ∑ s' ∈ Finset.univ \ badSetN (N₀ B' ∪ B') (Real.sqrt ϑ₁ * (l : ℝ)),
          if DirectPair (Finset.univ \ (N₀ B' ∪ B')) s s' then
            let s'' : CellPt L₁ L₂ := (s.1, s'.2)
            ‖cellMean g B' s - m1 B' s‖ ^ 2 + ‖m1 B' s - m1 B' s''‖ ^ 2 +
              ‖m1 B' s'' - m2 B' s''‖ ^ 2 + ‖m2 B' s'' - m2 B' s'‖ ^ 2 +
              ‖m2 B' s' - cellMean g B' s'‖ ^ 2
          else 0 := by
      refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
      split_ifs <;> positivity
    have h1 := mul_le_mul_of_nonneg_right hinv_le hnn1
    have h2 := mul_le_mul_of_nonneg_right hinv20_le hnn2
    dsimp only [N] at h1 ⊢
    linarith [hcell, h1, h2]
  have hsum_B := Finset.sum_le_sum hper_B
  rw [Finset.sum_add_distrib] at hsum_B
  have hpull1 : ∑ B' ∈ ℬ, (4 / 3 : ℝ) * ((1 / ((L₁ * L₂ : ℕ) : ℝ)) *
        ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
          ‖cellMean g B' s - cellMean g B' s'‖ ^ 2) =
      (4 / 3 : ℝ) * ∑ B' ∈ ℬ, (1 / ((L₁ * L₂ : ℕ) : ℝ)) *
        ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
          ‖cellMean g B' s - cellMean g B' s'‖ ^ 2 := by rw [← Finset.mul_sum]
  have hpull2 : ∑ B' ∈ ℬ, (80 / 3 : ℝ) *
        (let M := N₀ B' ∪ B'
         let T₀ := Finset.univ \ M
         let T := Finset.univ \ badSetN M (Real.sqrt ϑ₁ * (l : ℝ))
         (1 / ((L₁ * L₂ : ℕ) : ℝ)) *
           ∑ s ∈ T, ∑ s' ∈ T, if DirectPair T₀ s s' then
             let s'' : CellPt L₁ L₂ := (s.1, s'.2)
             ‖cellMean g B' s - m1 B' s‖ ^ 2 +
               ‖m1 B' s - m1 B' s''‖ ^ 2 +
               ‖m1 B' s'' - m2 B' s''‖ ^ 2 +
               ‖m2 B' s'' - m2 B' s'‖ ^ 2 +
               ‖m2 B' s' - cellMean g B' s'‖ ^ 2
           else 0) =
      (80 / 3 : ℝ) * ∑ B' ∈ ℬ,
        (let M := N₀ B' ∪ B'
         let T₀ := Finset.univ \ M
         let T := Finset.univ \ badSetN M (Real.sqrt ϑ₁ * (l : ℝ))
         (1 / ((L₁ * L₂ : ℕ) : ℝ)) *
           ∑ s ∈ T, ∑ s' ∈ T, if DirectPair T₀ s s' then
             let s'' : CellPt L₁ L₂ := (s.1, s'.2)
             ‖cellMean g B' s - m1 B' s‖ ^ 2 +
               ‖m1 B' s - m1 B' s''‖ ^ 2 +
               ‖m1 B' s'' - m2 B' s''‖ ^ 2 +
               ‖m2 B' s'' - m2 B' s'‖ ^ 2 +
               ‖m2 B' s' - cellMean g B' s'‖ ^ 2
           else 0) := by rw [← Finset.mul_sum]
  rw [hpull1, hpull2] at hsum_B
  have hbad_mul := mul_le_mul_of_nonneg_left hbad_sum (by norm_num : (0 : ℝ) ≤ 4 / 3)
  have hcomb := hsum_B.trans (add_le_add hbad_mul le_rfl)
  refine hcomb.trans_eq ?_
  congr 1
  ring

end SquareTJ.CrudeSinglet
