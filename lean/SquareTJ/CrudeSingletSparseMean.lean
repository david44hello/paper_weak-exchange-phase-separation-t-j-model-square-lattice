-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletSparseYD
import Mathlib

/-!
# `Y_D` is bounded by `G_D` and small multiples of the energy (`SquareTJ.CrudeSinglet.meanY_le`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open SquareTJ.SingletsInside SquareTJ.SingletsMove SquareTJ.SingletsSmallSet
open SquareTJ.Singlets SquareTJ.SingletsGood
open scoped BigOperators Classical

variable {L₁ L₂ : ℕ}

lemma badSetN_mono {M M' : Finset (CellPt L₁ L₂)} (h : M ⊆ M') (r : ℝ) :
    badSetN M r ⊆ badSetN M' r := by
  intro y hy
  unfold badSetN at hy ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  rcases hy with h1 | h1 | h1
  · exact Or.inl (h h1)
  · refine Or.inr (Or.inl ?_)
    unfold isBadCol at h1 ⊢
    refine lt_of_lt_of_le h1 ?_
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ h)
  · refine Or.inr (Or.inr ?_)
    unfold isBadRow at h1 ⊢
    refine lt_of_lt_of_le h1 ?_
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma subset_badSetN (M : Finset (CellPt L₁ L₂)) (r : ℝ) : M ⊆ badSetN M r := by
  intro y hy
  unfold badSetN
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inl hy

lemma card_weight_le {g : LabelVertex L₁ L₂ → ℂ} (hD : 0 < L₁ * L₂) :
    ∑ B : Finset (CellPt L₁ L₂), (B.card : ℝ) * ∑ x ∈ Finset.univ \ B, ‖g (x, B)‖ ^ 2 ≤
      ((L₁ * L₂ : ℕ) : ℝ) * cellSing g := by
  have hDr : (0 : ℝ) < ((L₁ * L₂ : ℕ) : ℝ) := by exact_mod_cast hD
  unfold cellSing
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun B _ => ?_
  have h1 : 0 ≤ ∑ s ∈ B, ∑ x, (if CellAdj x s then ‖g (x, B)‖ ^ 2 else 0) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have h2 : ∑ x ∈ Finset.univ \ B, ‖g (x, B)‖ ^ 2 ≤ ∑ x, ‖g (x, B)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  calc (B.card : ℝ) * ∑ x ∈ Finset.univ \ B, ‖g (x, B)‖ ^ 2
      ≤ (B.card : ℝ) * ∑ x, ‖g (x, B)‖ ^ 2 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = ((L₁ * L₂ : ℕ) : ℝ) * ((B.card : ℝ) / ((L₁ * L₂ : ℕ) : ℝ) * ∑ x, ‖g (x, B)‖ ^ 2) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hDr.le

/-- The sum over the direct pairs. -/
lemma direct_total_le (hH : HolePaths) (hM : MovePaths) : ∃ C : ℝ, 0 < C ∧ ∀ (l L₁ L₂ : ℕ),
    CellSize l L₁ L₂ → ∀ (b ν Q : ℕ) (K : Fin 2 → ℕ), 1 ≤ b →
    (∀ a, side L₁ L₂ a ≤ 2 ^ K a) → (∀ a, 2 ^ K a ≤ 2 * side L₁ L₂ a) →
    (∀ a, 4 * ν ≤ 2 ^ K a) → (∀ a, K a + 1 ≤ Q) → ∀ (τ r : ℝ) (g : LabelVertex L₁ L₂ → ℂ),
    ∑ B' ∈ Finset.univ.filter (fun B' : Finset (CellPt L₁ L₂) =>
        (B'.card : ℝ) + 1 ≤ τ * ((L₁ * L₂ : ℕ) : ℝ)),
      (1 / ((L₁ * L₂ : ℕ) : ℝ)) *
        ∑ s ∈ Finset.univ \ badSetN (badM K ν (isoBad b B') ∪ B') r,
          ∑ s' ∈ Finset.univ \ badSetN (badM K ν (isoBad b B') ∪ B') r,
            (if DirectPair (Finset.univ \ (badM K ν (isoBad b B') ∪ B')) s s' then
              let s'' : CellPt L₁ L₂ := (s.1, s'.2)
              ‖cellMean g B' s - cellM g B' 1 s‖ ^ 2 + ‖cellM g B' 1 s - cellM g B' 1 s''‖ ^ 2 +
                ‖cellM g B' 1 s'' - cellM g B' 0 s''‖ ^ 2 +
                ‖cellM g B' 0 s'' - cellM g B' 0 s'‖ ^ 2 +
                ‖cellM g B' 0 s' - cellMean g B' s'‖ ^ 2 else 0) ≤
      2 * varB g + 32 * (l : ℝ) ^ 2 * cellG b τ g +
        C * (1 + (l : ℝ) * ν * (Q : ℝ) ^ 3) * labelEdgeKin g := by
  obtain ⟨CD, hCD, hdirs⟩ := cellM_dirs_le hH
  obtain ⟨CL, hCL, hlines⟩ := line_pairs_le hH hM
  refine ⟨CD + 4 * CL, by positivity, ?_⟩
  intro l L₁ L₂ hs b ν Q K hb hK1 hK2 hν hQ τ r g
  have hl0 : (0 : ℝ) < l := by have := hs.three; exact_mod_cast (by omega : 0 < l)
  have hL1 : (0 : ℝ) < L₁ := by have := hs.three; have := hs.lo₁; exact_mod_cast (by omega : 0 < L₁)
  have hL2 : (0 : ℝ) < L₂ := by have := hs.three; have := hs.lo₂; exact_mod_cast (by omega : 0 < L₂)
  have hL1u : (L₁ : ℝ) ≤ 2 * l := by exact_mod_cast hs.hi₁
  have hL2u : (L₂ : ℝ) ≤ 2 * l := by exact_mod_cast hs.hi₂
  have hD : ((L₁ * L₂ : ℕ) : ℝ) = (L₁ : ℝ) * L₂ := by push_cast; ring
  have hE := edgeKin_nonneg g
  set ℬ := Finset.univ.filter (fun B' : Finset (CellPt L₁ L₂) =>
        (B'.card : ℝ) + 1 ≤ τ * ((L₁ * L₂ : ℕ) : ℝ)) with hℬ
  let T₀ : Finset (CellPt L₁ L₂) → Finset (CellPt L₁ L₂) := fun B' =>
    Finset.univ \ (badM K ν (isoBad b B') ∪ B')
  have hgood : ∀ B' s, s ∈ T₀ B' → s ∉ isoBad b B' ∧ ∀ a, GoodAt (K a) ν (isoBad b B') a s := by
    intro B' s h
    have h1 := (Finset.mem_sdiff.mp h).2
    exact notMem_badM fun h2 => h1 (Finset.mem_union_left _ h2)
  let S1 : ℝ := ∑ B' ∈ ℬ, ∑ s, (if s ∈ T₀ B' then ‖cellMean g B' s - cellM g B' 1 s‖ ^ 2 else 0)
  let S2 : ℝ := ∑ B' ∈ ℬ, ∑ s, ∑ j ∈ Finset.range L₂, (if s ∈ T₀ B' ∧ onL 1 s j ∈ T₀ B' then
    ‖cellM g B' 1 (onL 1 s j) - cellM g B' 1 s‖ ^ 2 else 0)
  let S3 : ℝ := ∑ B' ∈ ℬ, ∑ s, (if s ∈ T₀ B' then ‖cellM g B' 1 s - cellM g B' 0 s‖ ^ 2 else 0)
  let S4 : ℝ := ∑ B' ∈ ℬ, ∑ s, ∑ j ∈ Finset.range L₁, (if s ∈ T₀ B' ∧ onL 0 s j ∈ T₀ B' then
    ‖cellM g B' 0 (onL 0 s j) - cellM g B' 0 s‖ ^ 2 else 0)
  let S5 : ℝ := ∑ B' ∈ ℬ, ∑ s, (if s ∈ T₀ B' then ‖cellMean g B' s - cellM g B' 0 s‖ ^ 2 else 0)
  let G : Fin 2 → ℝ := fun a => ∑ B' ∈ ℬ, ∑ y, regTerm b g B' a y
  have hmono : ∀ F : Finset (CellPt L₁ L₂) → CellPt L₁ L₂ → ℝ, (∀ B' s, 0 ≤ F B' s) →
      ∑ B' ∈ ℬ, ∑ s, (if s ∈ T₀ B' then F B' s else 0) ≤
      ∑ B' : Finset (CellPt L₁ L₂), ∑ s, (if s ∉ isoBad b B' then F B' s else 0) := by
    intro F hF
    refine (Finset.sum_le_sum fun B' _ => Finset.sum_le_sum fun s _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ℬ) fun B' _ _ =>
        Finset.sum_nonneg fun s _ => by split_ifs <;> first | exact hF _ _ | exact le_rfl)
    by_cases h : s ∈ T₀ B'
    · rw [ite_eq_left h, ite_eq_left (hgood B' s h).1]
    · rw [ite_eq_right h]; split_ifs <;> first | exact hF _ _ | exact le_rfl
  have b1 : S1 ≤ varB g := (hmono _ fun _ _ => sq_nonneg _).trans (mean_sub_cellM_le hb g 1)
  have b5 : S5 ≤ varB g := (hmono _ fun _ _ => sq_nonneg _).trans (mean_sub_cellM_le hb g 0)
  have b3 : S3 ≤ CD * labelEdgeKin g :=
    (hmono _ fun _ _ => sq_nonneg _).trans (hdirs l L₁ L₂ hs b hb g)
  have hlin : ∀ a : Fin 2, ∑ B' ∈ ℬ, ∑ s, ∑ j ∈ Finset.range (side L₁ L₂ a),
      (if s ∈ T₀ B' ∧ onL a s j ∈ T₀ B' then
        ‖cellM g B' a (onL a s j) - cellM g B' a s‖ ^ 2 else 0) ≤
      (side L₁ L₂ a : ℝ) ^ 2 * (16 * l * G a + CL * ν * (Q : ℝ) ^ 3 * labelEdgeKin g) := by
    intro a
    have h1 := hlines l L₁ L₂ hs b (K a) ν a hb (hK1 a) (hK2 a) (hν a) g ℬ
    refine (Finset.sum_le_sum fun B' _ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum
      fun j _ => ?_).trans (h1.trans ?_)
    · by_cases h : s ∈ T₀ B' ∧ onL a s j ∈ T₀ B'
      · rw [ite_eq_left h, ite_eq_left ⟨(hgood B' _ h.1).2 a, (hgood B' _ h.2).2 a⟩]
      · rw [ite_eq_right h]; split_ifs <;> positivity
    · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hG0 : 0 ≤ G a := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        regTerm_nonneg _ _ _ _ _
      have hside : side L₁ L₂ a ≤ 2 * l := by fin_cases a; exacts [hs.hi₁, hs.hi₂]
      have h2 : (2 : ℝ) ^ K a ≤ 4 * l := by
        have := (hK2 a).trans (Nat.mul_le_mul_left 2 hside)
        have h3 : ((2 ^ K a : ℕ) : ℝ) ≤ ((2 * (2 * l) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at h3; linarith
      have h4 : ((K a : ℝ) + 1) ^ 3 ≤ (Q : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hQ a) 3
      refine add_le_add ?_ ?_
      · exact mul_le_mul_of_nonneg_right (by linarith) hG0
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) hE
  have b2 : S2 ≤ (L₂ : ℝ) ^ 2 * (16 * l * G 1 + CL * ν * (Q : ℝ) ^ 3 * labelEdgeKin g) := hlin 1
  have b4 : S4 ≤ (L₁ : ℝ) ^ 2 * (16 * l * G 0 + CL * ν * (Q : ℝ) ^ 3 * labelEdgeKin g) := hlin 0
  have hG : cellG b τ g = G 0 + G 1 := by
    unfold cellG
    simp only [G, hℬ]
    rw [← Finset.sum_add_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun B' _ => ?_
    split_ifs
    · rw [Fin.sum_univ_two]; rfl
    · rfl
  have hB : ∀ B' ∈ ℬ, (1 / ((L₁ * L₂ : ℕ) : ℝ)) *
        ∑ s ∈ Finset.univ \ badSetN (badM K ν (isoBad b B') ∪ B') r,
          ∑ s' ∈ Finset.univ \ badSetN (badM K ν (isoBad b B') ∪ B') r,
            (if DirectPair (Finset.univ \ (badM K ν (isoBad b B') ∪ B')) s s' then
              let s'' : CellPt L₁ L₂ := (s.1, s'.2)
              ‖cellMean g B' s - cellM g B' 1 s‖ ^ 2 + ‖cellM g B' 1 s - cellM g B' 1 s''‖ ^ 2 +
                ‖cellM g B' 1 s'' - cellM g B' 0 s''‖ ^ 2 +
                ‖cellM g B' 0 s'' - cellM g B' 0 s'‖ ^ 2 +
                ‖cellM g B' 0 s' - cellMean g B' s'‖ ^ 2 else 0) ≤
      (∑ s, (if s ∈ T₀ B' then ‖cellMean g B' s - cellM g B' 1 s‖ ^ 2 else 0)) +
      (1 / (L₂ : ℝ)) * (∑ s, ∑ j ∈ Finset.range L₂, (if s ∈ T₀ B' ∧ onL 1 s j ∈ T₀ B' then
        ‖cellM g B' 1 (onL 1 s j) - cellM g B' 1 s‖ ^ 2 else 0)) +
      (∑ s, (if s ∈ T₀ B' then ‖cellM g B' 1 s - cellM g B' 0 s‖ ^ 2 else 0)) +
      (1 / (L₁ : ℝ)) * (∑ s, ∑ j ∈ Finset.range L₁, (if s ∈ T₀ B' ∧ onL 0 s j ∈ T₀ B' then
        ‖cellM g B' 0 (onL 0 s j) - cellM g B' 0 s‖ ^ 2 else 0)) +
      (∑ s, (if s ∈ T₀ B' then ‖cellMean g B' s - cellM g B' 0 s‖ ^ 2 else 0)) := by
    intro B' _
    have hsub : Finset.univ \ badSetN (badM K ν (isoBad b B') ∪ B') r ⊆ T₀ B' :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (subset_badSetN _ _)
    have h1 := mul_le_mul_of_nonneg_left (direct_sum_le hsub (cellMean g B') (cellM g B' 1)
      (cellM g B' 0)) (show (0 : ℝ) ≤ 1 / ((L₁ * L₂ : ℕ) : ℝ) by positivity)
    refine h1.trans (le_of_eq ?_)
    rw [hD]
    field_simp
  refine (Finset.sum_le_sum hB).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  change S1 + 1 / (L₂ : ℝ) * S2 + S3 + 1 / (L₁ : ℝ) * S4 + S5 ≤ _
  have hG0 : ∀ a, 0 ≤ G a := fun a => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    regTerm_nonneg _ _ _ _ _
  have hZ : ∀ a, 0 ≤ 16 * (l : ℝ) * G a + CL * ν * (Q : ℝ) ^ 3 * labelEdgeKin g := fun a => by
    have := hG0 a; positivity
  have c2 : 1 / (L₂ : ℝ) * S2 ≤ 2 * l * (16 * l * G 1 + CL * ν * (Q : ℝ) ^ 3 * labelEdgeKin g) := by
    calc _ ≤ 1 / (L₂ : ℝ) * ((L₂ : ℝ) ^ 2 * (16 * l * G 1 + CL * ν * (Q : ℝ) ^ 3 * labelEdgeKin g)) :=
          mul_le_mul_of_nonneg_left b2 (by positivity)
      _ = (L₂ : ℝ) * (16 * l * G 1 + CL * ν * (Q : ℝ) ^ 3 * labelEdgeKin g) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hL2u (hZ 1)
  have c4 : 1 / (L₁ : ℝ) * S4 ≤ 2 * l * (16 * l * G 0 + CL * ν * (Q : ℝ) ^ 3 * labelEdgeKin g) := by
    calc _ ≤ 1 / (L₁ : ℝ) * ((L₁ : ℝ) ^ 2 * (16 * l * G 0 + CL * ν * (Q : ℝ) ^ 3 * labelEdgeKin g)) :=
          mul_le_mul_of_nonneg_left b4 (by positivity)
      _ = (L₁ : ℝ) * (16 * l * G 0 + CL * ν * (Q : ℝ) ^ 3 * labelEdgeKin g) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hL1u (hZ 0)
  rw [hG]
  have h9 : 0 ≤ CD * ((l : ℝ) * ν * (Q : ℝ) ^ 3) * labelEdgeKin g := by positivity
  have h10 : 0 ≤ CL * labelEdgeKin g := by positivity
  nlinarith

end SquareTJ.CrudeSinglet
