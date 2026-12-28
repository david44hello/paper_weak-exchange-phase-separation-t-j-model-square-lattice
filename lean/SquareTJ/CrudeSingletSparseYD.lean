-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletSparseSets
public import SquareTJ.CrudeSingletSparseTerms
public import SquareTJ.CrudeSingletSparseCore
import Mathlib

/-!
# The bound of `Y_D` with explicit errors (`SquareTJ.CrudeSinglet.meanY_le`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open SquareTJ.SingletsInside SquareTJ.SingletsMove SquareTJ.SingletsSmallSet
open SquareTJ.Singlets SquareTJ.SingletsGood
open scoped BigOperators Classical

variable {L₁ L₂ : ℕ}

lemma edgeKin_nonneg (g : LabelVertex L₁ L₂ → ℂ) : 0 ≤ labelEdgeKin g := by
  unfold labelEdgeKin
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- **The sum of `a_{B'}(s)` over `s` is zero.** -/
lemma sum_cellMean_zero {g : LabelVertex L₁ L₂ → ℂ} (hg : CellAmp g)
    (B' : Finset (CellPt L₁ L₂)) : ∑ s ∈ Finset.univ \ B', cellMean g B' s = 0 := by
  have h1 : ∀ s ∈ Finset.univ \ B', cellMean g B' s =
      (1 / (((Finset.univ \ B').card - 1 : ℕ) : ℂ)) *
        ∑ x ∈ Finset.univ \ B', (if x ≠ s then g (x, insert s B') else 0) := by
    intro s hs
    have he : Finset.univ \ insert s B' = (Finset.univ \ B').erase s := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or,
        Finset.mem_erase]
    unfold cellMean
    simp only [he, Finset.card_erase_of_mem hs]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ x ∈ Finset.univ \ B', ∑ s ∈ Finset.univ \ B',
      (if x ≠ s then g (x, insert s B') else 0) = 0 := by
    intro x hx
    have hxB : x ∉ B' := (Finset.mem_sdiff.mp hx).2
    refine Eq.trans ?_ (hg.zero x B' hxB)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or,
      Finset.mem_filter, ne_eq]
    constructor
    · rintro ⟨h3, h4⟩; exact ⟨fun h => h4 h.symm, h3⟩
    · rintro ⟨h3, h4⟩; exact ⟨h4, fun h => h3 h.symm⟩
  rw [Finset.sum_eq_zero h2, mul_zero]

/-- The five terms for the direct pairs, for one set `B'`. -/
lemma direct_sum_le {T T₀ : Finset (CellPt L₁ L₂)} (hT : T ⊆ T₀) (a m1 m2 : CellPt L₁ L₂ → ℂ) :
    ∑ s ∈ T, ∑ s' ∈ T, (if DirectPair T₀ s s' then
      let s'' : CellPt L₁ L₂ := (s.1, s'.2)
      ‖a s - m1 s‖ ^ 2 + ‖m1 s - m1 s''‖ ^ 2 + ‖m1 s'' - m2 s''‖ ^ 2 +
        ‖m2 s'' - m2 s'‖ ^ 2 + ‖m2 s' - a s'‖ ^ 2 else 0) ≤
      ((L₁ * L₂ : ℕ) : ℝ) * ∑ s, (if s ∈ T₀ then ‖a s - m1 s‖ ^ 2 else 0) +
      (L₁ : ℝ) * ∑ s, ∑ j ∈ Finset.range L₂,
        (if s ∈ T₀ ∧ onL 1 s j ∈ T₀ then ‖m1 (onL 1 s j) - m1 s‖ ^ 2 else 0) +
      ((L₁ * L₂ : ℕ) : ℝ) * ∑ s, (if s ∈ T₀ then ‖m1 s - m2 s‖ ^ 2 else 0) +
      (L₂ : ℝ) * ∑ s, ∑ j ∈ Finset.range L₁,
        (if s ∈ T₀ ∧ onL 0 s j ∈ T₀ then ‖m2 (onL 0 s j) - m2 s‖ ^ 2 else 0) +
      ((L₁ * L₂ : ℕ) : ℝ) * ∑ s, (if s ∈ T₀ then ‖a s - m2 s‖ ^ 2 else 0) := by
  let F1 : CellPt L₁ L₂ → ℝ := fun s => if s ∈ T₀ then ‖a s - m1 s‖ ^ 2 else 0
  let F2 : CellPt L₁ L₂ → ℕ → ℝ := fun s j =>
    if s ∈ T₀ ∧ onL 1 s j ∈ T₀ then ‖m1 (onL 1 s j) - m1 s‖ ^ 2 else 0
  let F3 : CellPt L₁ L₂ → ℝ := fun s => if s ∈ T₀ then ‖m1 s - m2 s‖ ^ 2 else 0
  let F4 : CellPt L₁ L₂ → ℕ → ℝ := fun s j =>
    if s ∈ T₀ ∧ onL 0 s j ∈ T₀ then ‖m2 (onL 0 s j) - m2 s‖ ^ 2 else 0
  let F5 : CellPt L₁ L₂ → ℝ := fun s => if s ∈ T₀ then ‖a s - m2 s‖ ^ 2 else 0
  have p1 : ∀ s, 0 ≤ F1 s := fun s => by simp only [F1]; split_ifs <;> positivity
  have p2 : ∀ s j, 0 ≤ F2 s j := fun s j => by simp only [F2]; split_ifs <;> positivity
  have p3 : ∀ s, 0 ≤ F3 s := fun s => by simp only [F3]; split_ifs <;> positivity
  have p4 : ∀ s j, 0 ≤ F4 s j := fun s j => by simp only [F4]; split_ifs <;> positivity
  have p5 : ∀ s, 0 ≤ F5 s := fun s => by simp only [F5]; split_ifs <;> positivity
  have e1 : ∀ s s' : CellPt L₁ L₂, onL 1 s s'.2.val = (s.1, s'.2) := fun s s' => by
    have h := s'.2.isLt
    exact Prod.ext rfl (Fin.ext (show min s'.2.val (L₂ - 1) = s'.2.val by omega))
  have e0 : ∀ s s' : CellPt L₁ L₂, onL 0 s' s.1.val = (s.1, s'.2) := fun s s' => by
    have h := s.1.isLt
    exact Prod.ext (Fin.ext (show min s.1.val (L₁ - 1) = s.1.val by omega)) rfl
  let X : CellPt L₁ L₂ → CellPt L₁ L₂ → ℝ := fun s s' =>
    F1 s + F2 s s'.2.val + F3 (s.1, s'.2) + F4 s' s.1.val + F5 s'
  have hX0 : ∀ s s', 0 ≤ X s s' := fun s s' =>
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (p1 _) (p2 _ _)) (p3 _)) (p4 _ _)) (p5 _)
  have hle : ∀ s ∈ T, ∀ s' ∈ T, (if DirectPair T₀ s s' then
      let s'' : CellPt L₁ L₂ := (s.1, s'.2)
      ‖a s - m1 s‖ ^ 2 + ‖m1 s - m1 s''‖ ^ 2 + ‖m1 s'' - m2 s''‖ ^ 2 +
        ‖m2 s'' - m2 s'‖ ^ 2 + ‖m2 s' - a s'‖ ^ 2 else 0) ≤ X s s' := by
    intro s hs s' hs'
    by_cases hd : DirectPair T₀ s s'
    · rw [ite_eq_left hd]
      have hd' : (s.1, s'.2) ∈ T₀ := hd
      simp only [X, F1, F2, F3, F4, F5, e1, e0, hT hs, hT hs', hd', and_self, ite_true]
      rw [norm_sub_rev (m1 s), norm_sub_rev (m2 s') (a s')]
    · rw [ite_eq_right hd]; exact hX0 s s'
  have hsum : ∑ s, ∑ s', X s s' = ((L₁ * L₂ : ℕ) : ℝ) * ∑ s, F1 s +
      (L₁ : ℝ) * ∑ s, ∑ j ∈ Finset.range L₂, F2 s j + ((L₁ * L₂ : ℕ) : ℝ) * ∑ s, F3 s +
      (L₂ : ℝ) * ∑ s, ∑ j ∈ Finset.range L₁, F4 s j + ((L₁ * L₂ : ℕ) : ℝ) * ∑ s, F5 s := by
    simp only [X, Finset.sum_add_distrib]
    have c0 : (Finset.univ : Finset (CellPt L₁ L₂)).card = L₁ * L₂ := by simp
    have q1 : ∑ s, ∑ _s' : CellPt L₁ L₂, F1 s = ((L₁ * L₂ : ℕ) : ℝ) * ∑ s, F1 s := by
      simp only [Finset.sum_const, c0, nsmul_eq_mul, Finset.mul_sum]
    have q5 : ∑ _s : CellPt L₁ L₂, ∑ s', F5 s' = ((L₁ * L₂ : ℕ) : ℝ) * ∑ s, F5 s := by
      rw [Finset.sum_const, c0, nsmul_eq_mul]
    have q2 : ∑ s, ∑ s' : CellPt L₁ L₂, F2 s s'.2.val =
        (L₁ : ℝ) * ∑ s, ∑ j ∈ Finset.range L₂, F2 s j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Fin.sum_univ_eq_sum_range (fun j => F2 s j)]
    have q4 : ∑ s : CellPt L₁ L₂, ∑ s', F4 s' s.1.val =
        (L₂ : ℝ) * ∑ s, ∑ j ∈ Finset.range L₁, F4 s j := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => F4 s j)]
    have q3 : ∑ s : CellPt L₁ L₂, ∑ s' : CellPt L₁ L₂, F3 (s.1, s'.2) =
        ((L₁ * L₂ : ℕ) : ℝ) * ∑ s, F3 s := by
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [q1, q2, q3, q4, q5]
  calc _ ≤ ∑ s ∈ T, ∑ s' ∈ T, X s s' :=
        Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun s' hs' => hle s hs s' hs'
    _ ≤ ∑ s, ∑ s', X s s' := by
        refine (Finset.sum_le_sum fun s _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ T) fun s' _ _ => hX0 s s').trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun s _ _ =>
          Finset.sum_nonneg fun s' _ => hX0 s s'
    _ = _ := hsum

end SquareTJ.CrudeSinglet
