-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletSparseCross
import Mathlib

/-!
# The second and the fourth term of Section 4.4 (`SquareTJ.CrudeSinglet.line_pairs_le`)

The sum over all pairs of good places on one line, all lines in one direction and all sets `B'`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open SquareTJ.SingletsInside SquareTJ.SingletsMove SquareTJ.SingletsSmallSet
open scoped BigOperators Classical

variable {L₁ L₂ : ℕ}

/-- One term of `G_D`. -/
def regTerm (b : ℕ) (g : LabelVertex L₁ L₂ → ℂ) (B' : Finset (CellPt L₁ L₂)) (a : Fin 2)
    (y : CellPt L₁ L₂) : ℝ :=
  if y ∉ B' ∧ up a y ∉ B' ∧ Iso b B' y ∧ Iso b B' (up a y) then
    ‖cellM g B' a (up a y) - cellM g B' a y‖ ^ 2 else 0

lemma regTerm_nonneg (b : ℕ) (g : LabelVertex L₁ L₂ → ℂ) (B' : Finset (CellPt L₁ L₂)) (a : Fin 2)
    (y : CellPt L₁ L₂) : 0 ≤ regTerm b g B' a y := by
  unfold regTerm; split_ifs <;> positivity

lemma onL_onL (a : Fin 2) (c : CellPt L₁ L₂) (i j : ℕ) : onL a (onL a c i) j = onL a c j := by
  fin_cases a <;> rfl

lemma onL_co (a : Fin 2) (y : CellPt L₁ L₂) : onL a y (co a y) = y :=
  pt_ext a (co_onL a y (co_lt a y)) (co_onL' a y _)

lemma onL_base {a : Fin 2} {c : CellPt L₁ L₂} (hc : c ∈ base L₁ L₂ a) : onL a c 0 = c := by
  have h := (Finset.mem_filter.mp hc).2
  calc onL a c 0 = onL a c (co a c) := by rw [h]
    _ = c := onL_co a c

lemma onL_mem_base (a : Fin 2) (y : CellPt L₁ L₂) : onL a y 0 ∈ base L₁ L₂ a :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, co_onL a y (lt_of_le_of_lt (Nat.zero_le _) (co_lt a y))⟩

lemma up_onL (a : Fin 2) (c : CellPt L₁ L₂) {j : ℕ} (hj : j + 1 < side L₁ L₂ a) :
    up a (onL a c j) = onL a c (j + 1) := by
  refine pt_ext a ?_ ?_
  · rw [co_up, co_onL a c (by omega), co_onL a c hj]; omega
  · rw [co_up', co_onL', co_onL']

lemma sum_lines (a : Fin 2) (F : CellPt L₁ L₂ → ℝ) :
    ∑ c ∈ base L₁ L₂ a, ∑ j ∈ Finset.range (side L₁ L₂ a), F (onL a c j) = ∑ y, F y := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun q _ => onL a q.1 q.2) (fun y _ => (onL a y 0, co a y)) ?_ ?_ ?_ ?_ ?_
  · intro q _; exact Finset.mem_univ _
  · intro y _
    exact Finset.mem_product.mpr ⟨onL_mem_base a y, Finset.mem_range.mpr (co_lt a y)⟩
  · rintro ⟨c, j⟩ hq
    obtain ⟨hc, hj⟩ := Finset.mem_product.mp hq
    exact Prod.ext ((onL_onL a c j 0).trans (onL_base hc)) (co_onL a c (Finset.mem_range.mp hj))
  · intro y _; exact (onL_onL a y 0 _).trans (onL_co a y)
  · intro q _; rfl

/-- The regular steps on the folded line. -/
lemma reg_le {b K : ℕ} (a : Fin 2) (hK : 2 ^ K ≤ 2 * side L₁ L₂ a)
    (g : LabelVertex L₁ L₂ → ℂ) (B' : Finset (CellPt L₁ L₂)) (c : CellPt L₁ L₂) :
    ∑ u ∈ Finset.range (2 ^ K), (if u ∉ lineBad K a (isoBad b B') c ∧
        u + 1 ∉ lineBad K a (isoBad b B') c ∧ u + 1 < 2 ^ K then
        ‖lineFun g B' a c (u + 1) - lineFun g B' a c u‖ ^ 2 else 0) ≤
      2 * ∑ j ∈ Finset.range (side L₁ L₂ a), regTerm b g B' a (onL a c j) := by
  set S := side L₁ L₂ a with hSd
  let r : ℕ → ℝ := fun j => regTerm b g B' a (onL a c j)
  have hr0 : ∀ j, 0 ≤ r j := fun j => regTerm_nonneg _ _ _ _ _
  let U₁ := (Finset.range (2 ^ K)).filter fun u => u + 1 < S
  let U₂ := (Finset.range (2 ^ K)).filter fun u => S ≤ u ∧ u + 1 < 2 * S
  have hr : ∀ j, j + 1 < S → onL a c j ∉ isoBad b B' → onL a c (j + 1) ∉ isoBad b B' →
      r j = ‖cellM g B' a (onL a c (j + 1)) - cellM g B' a (onL a c j)‖ ^ 2 := by
    intro j hj h1 h2
    simp only [isoBad, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at h1 h2
    simp only [r, regTerm]
    rw [up_onL a c hj, ite_eq_left ⟨h1.1, h2.1, h1.2, h2.2⟩]
  have hterm : ∀ u ∈ Finset.range (2 ^ K), (if u ∉ lineBad K a (isoBad b B') c ∧
        u + 1 ∉ lineBad K a (isoBad b B') c ∧ u + 1 < 2 ^ K then
        ‖lineFun g B' a c (u + 1) - lineFun g B' a c u‖ ^ 2 else 0) ≤
      (if u + 1 < S then r u else 0) + (if S ≤ u ∧ u + 1 < 2 * S then r (2 * S - 2 - u) else 0) := by
    intro u hu
    have hR0 : 0 ≤ (if u + 1 < S then r u else 0) +
        (if S ≤ u ∧ u + 1 < 2 * S then r (2 * S - 2 - u) else 0) :=
      add_nonneg (by split_ifs; exacts [hr0 _, le_rfl]) (by split_ifs; exacts [hr0 _, le_rfl])
    by_cases h : u ∉ lineBad K a (isoBad b B') c ∧
        u + 1 ∉ lineBad K a (isoBad b B') c ∧ u + 1 < 2 ^ K
    swap
    · rw [ite_eq_right h]; exact hR0
    rw [ite_eq_left h]
    obtain ⟨h1, h2, h3⟩ := h
    simp only [lineBad, Finset.mem_filter, hu, true_and, ← hSd] at h1
    simp only [lineBad, Finset.mem_filter, Finset.mem_range, h3, true_and, ← hSd] at h2
    unfold lineFun
    rw [← hSd]
    by_cases c1 : u + 1 < S
    · have f1 : foldN S u = u := ite_eq_left (by omega)
      have f2 : foldN S (u + 1) = u + 1 := ite_eq_left c1
      rw [f1] at h1 ⊢; rw [f2] at h2 ⊢
      rw [ite_eq_left c1, ite_eq_right (by omega), add_zero, hr u c1 h1 h2]
    · by_cases c2 : u + 1 = S
      · have f : foldN S (u + 1) = foldN S u := by unfold foldN; split_ifs <;> omega
        rw [f, sub_self, norm_zero]; simpa using hR0
      · have f1 : foldN S u = 2 * S - 2 - u + 1 := by unfold foldN; split_ifs <;> omega
        have f2 : foldN S (u + 1) = 2 * S - 2 - u := by unfold foldN; split_ifs <;> omega
        rw [f1] at h1 ⊢; rw [f2] at h2 ⊢
        rw [ite_eq_right c1, ite_eq_left (by omega), zero_add, hr _ (by omega) h2 h1, norm_sub_rev]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib]
  refine le_trans (add_le_add ?_ ?_) (le_of_eq (two_mul _).symm)
  · rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun j _ _ => hr0 j
    have := (Finset.mem_filter.mp hu).2
    exact Finset.mem_range.mpr (by omega)
  · rw [← Finset.sum_filter]
    rw [← Finset.sum_image (g := fun u => 2 * S - 2 - u) (f := r) (s :=
      (Finset.range (2 ^ K)).filter fun u => S ≤ u ∧ u + 1 < 2 * S)]
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hr0 j
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
      have := (Finset.mem_filter.mp hu).2
      exact Finset.mem_range.mpr (by omega)
    · intro u hu u' hu' he
      have h1 := (Finset.mem_filter.mp hu).2
      have h2 := (Finset.mem_filter.mp hu').2
      dsimp only at he
      omega

/-- The line through `s` in the direction `a` has at most `ν` bad places, and `s` lies in no heavy
block. -/
def GoodAt (K ν : ℕ) (M : Finset (CellPt L₁ L₂)) (a : Fin 2) (s : CellPt L₁ L₂) : Prop :=
  (lineBad K a M (onL a s 0)).card ≤ ν ∧ lv K (lineBad K a M (onL a s 0)) (co a s) = 0

/-- **The second and the fourth term of Section 4.4.** -/
theorem line_pairs_le (hH : HolePaths) (hM : MovePaths) : ∃ C : ℝ, 0 < C ∧ ∀ (l L₁ L₂ : ℕ),
    CellSize l L₁ L₂ → ∀ (b K ν : ℕ) (a : Fin 2), 1 ≤ b → side L₁ L₂ a ≤ 2 ^ K →
    2 ^ K ≤ 2 * side L₁ L₂ a → 4 * ν ≤ 2 ^ K →
    ∀ (g : LabelVertex L₁ L₂ → ℂ) (ℬ : Finset (Finset (CellPt L₁ L₂))),
    ∑ B' ∈ ℬ, ∑ s, ∑ j ∈ Finset.range (side L₁ L₂ a),
      (if GoodAt K ν (isoBad b B') a s ∧ GoodAt K ν (isoBad b B') a (onL a s j) then
        ‖cellM g B' a (onL a s j) - cellM g B' a s‖ ^ 2 else 0) ≤
      (side L₁ L₂ a : ℝ) ^ 2 * (4 * 2 ^ K * ∑ B' ∈ ℬ, ∑ y, regTerm b g B' a y +
        C * ν * ((K : ℝ) + 1) ^ 3 * labelEdgeKin g) := by
  obtain ⟨C, hC, hker⟩ := ker_sum_le hH hM
  refine ⟨128 * C, by positivity, ?_⟩
  intro l L₁ L₂ hs b K ν a hb hK1 hK2 hν g ℬ
  let S := side L₁ L₂ a
  let Nl : Finset (CellPt L₁ L₂) → CellPt L₁ L₂ → Finset ℕ := fun B' c => lineBad K a (isoBad b B') c
  let reg : Finset (CellPt L₁ L₂) → CellPt L₁ L₂ → ℝ := fun B' c =>
    ∑ j ∈ Finset.range S, regTerm b g B' a (onL a c j)
  let ker : Finset (CellPt L₁ L₂) → CellPt L₁ L₂ → ℝ := fun B' c =>
    kerSum K (goodDiff (Nl B' c) (lineFun g B' a c))
  have hker0 : ∀ B' c, 0 ≤ ker B' c := fun B' c => kerSum_nonneg fun _ _ => goodDiff_nonneg _ _ _ _
  have hreg0 : ∀ B' c, 0 ≤ reg B' c := fun B' c => Finset.sum_nonneg fun _ _ => regTerm_nonneg _ _ _ _ _
  have hline : ∀ B', ∀ c ∈ base L₁ L₂ a, ∀ i ∈ Finset.range S, ∀ j ∈ Finset.range S,
      (if GoodAt K ν (isoBad b B') a (onL a c i) ∧
          GoodAt K ν (isoBad b B') a (onL a (onL a c i) j) then
        ‖cellM g B' a (onL a (onL a c i) j) - cellM g B' a (onL a c i)‖ ^ 2 else 0) ≤
      4 * 2 ^ K * reg B' c + 128 * K * ν * ker B' c := by
    intro B' c hc i hi j hj
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hrhs : 0 ≤ 4 * 2 ^ K * reg B' c + 128 * K * ν * ker B' c := by
      have := hker0 B' c; have := hreg0 B' c; positivity
    split_ifs with h
    swap
    · exact hrhs
    simp only [GoodAt, onL_onL, onL_base hc, co_onL a c hi', co_onL a c hj'] at h ⊢
    obtain ⟨⟨h1, h2⟩, _, h3⟩ := h
    have htop : 4 * (Nl B' c).card ≤ 2 ^ K := le_trans (Nat.mul_le_mul_left 4 h1) hν
    have hb1 := line_gap_bound (N := Nl B' c) htop (lineFun g B' a c) (s := i) (t := j)
      (lt_of_lt_of_le hi' hK1) (lt_of_lt_of_le hj' hK1) h2 h3
    have f1 : foldN S i = i := ite_eq_left hi'
    have f2 : foldN S j = j := ite_eq_left hj'
    have g1 : lineFun g B' a c i = cellM g B' a (onL a c i) := by
      change cellM g B' a (onL a c (foldN S i)) = _; rw [f1]
    have g2 : lineFun g B' a c j = cellM g B' a (onL a c j) := by
      change cellM g B' a (onL a c (foldN S j)) = _; rw [f2]
    rw [g1, g2] at hb1
    refine hb1.trans (add_le_add ?_ ?_)
    · have := mul_le_mul_of_nonneg_left (reg_le (b := b) a hK2 g B' c)
        (show (0 : ℝ) ≤ 2 * 2 ^ K by positivity)
      refine this.trans (le_of_eq ?_)
      simp only [reg, S]; ring
    · have h1' : ((Nl B' c).card : ℝ) ≤ ν := by exact_mod_cast h1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' (by positivity)) (hker0 B' c)
  have hB : ∀ B' ∈ ℬ, ∑ s, ∑ j ∈ Finset.range S,
      (if GoodAt K ν (isoBad b B') a s ∧ GoodAt K ν (isoBad b B') a (onL a s j) then
        ‖cellM g B' a (onL a s j) - cellM g B' a s‖ ^ 2 else 0) ≤
      (S : ℝ) ^ 2 * (4 * 2 ^ K * ∑ y, regTerm b g B' a y +
        128 * K * ν * ∑ c ∈ base L₁ L₂ a, ker B' c) := by
    intro B' _
    rw [← sum_lines a]
    calc _ ≤ ∑ c ∈ base L₁ L₂ a, ∑ _i ∈ Finset.range S, ∑ _j ∈ Finset.range S,
          (4 * 2 ^ K * reg B' c + 128 * K * ν * ker B' c) :=
          Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
            hline B' c hc i hi j hj
      _ = _ := by
          rw [← sum_lines a (fun y => regTerm b g B' a y)]
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib, reg, S]
          refine Finset.sum_congr rfl fun c _ => ?_
          simp only [← Finset.mul_sum]
          ring
  refine (Finset.sum_le_sum hB).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine add_le_add le_rfl ?_
  have hk := hker l L₁ L₂ hs b K a hb hK2 g
  have hsub : ∑ B' ∈ ℬ, ∑ c ∈ base L₁ L₂ a, ker B' c ≤ C * ((K : ℝ) + 1) ^ 2 * labelEdgeKin g :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun B' _ _ =>
      Finset.sum_nonneg fun c _ => hker0 B' c).trans hk
  have hE : 0 ≤ labelEdgeKin g := by
    unfold labelEdgeKin
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  calc 128 * K * ν * ∑ B' ∈ ℬ, ∑ c ∈ base L₁ L₂ a, ker B' c
      ≤ 128 * K * ν * (C * ((K : ℝ) + 1) ^ 2 * labelEdgeKin g) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
    _ ≤ 128 * ((K : ℝ) + 1) * ν * (C * ((K : ℝ) + 1) ^ 2 * labelEdgeKin g) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        linarith
    _ = _ := by ring

end SquareTJ.CrudeSinglet
