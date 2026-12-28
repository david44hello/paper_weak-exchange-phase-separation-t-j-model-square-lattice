-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletSparsePairs
import all SquareTJ.SingletsMove
import Mathlib

/-!
# The small sets of Section 4.4 (`SquareTJ.CrudeSinglet`)

* `badM`: a set `M`, the lines with more than `ν` sites of it, and the heavy blocks.
* `starM`: the sites near a vertex of the label graph or near the walls. It contains `isoBad b B'`
  for every `B'` whose sites lie near the vertex.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open SquareTJ.SingletsInside SquareTJ.SingletsMove SquareTJ.SingletsSmallSet
open scoped BigOperators Classical

variable {L₁ L₂ : ℕ}

lemma lv_eq_zero_mono {K u : ℕ} {N N' : Finset ℕ} (h : N ⊆ N') (h0 : lv K N' u = 0) :
    lv K N u = 0 := by
  by_contra hne
  obtain ⟨hK, hh⟩ := lv_spec hne
  have hh' : Heavy K N' (lv K N u - 1) u := by
    unfold Heavy at hh ⊢
    have := Finset.card_le_card (Finset.inter_subset_inter_right (u := blk K (lv K N u - 1) u) h)
    omega
  have := le_lv hK hh'
  omega

lemma goodAt_mono {K ν : ℕ} {M M' : Finset (CellPt L₁ L₂)} (h : M ⊆ M') {a : Fin 2}
    {s : CellPt L₁ L₂} (hg : GoodAt K ν M' a s) : GoodAt K ν M a s := by
  have hsub : lineBad K a M (onL a s 0) ⊆ lineBad K a M' (onL a s 0) := by
    intro u hu
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨h1, h h2⟩
  exact ⟨(Finset.card_le_card hsub).trans hg.1, lv_eq_zero_mono hsub hg.2⟩

/-- `M`, the lines with more than `ν` sites of `M`, and the heavy blocks. -/
def badM (K : Fin 2 → ℕ) (ν : ℕ) (M : Finset (CellPt L₁ L₂)) : Finset (CellPt L₁ L₂) :=
  Finset.univ.filter fun y => y ∈ M ∨ ¬ GoodAt (K 0) ν M 0 y ∨ ¬ GoodAt (K 1) ν M 1 y

lemma badM_mono (K : Fin 2 → ℕ) (ν : ℕ) {M M' : Finset (CellPt L₁ L₂)} (h : M ⊆ M') :
    badM K ν M ⊆ badM K ν M' := by
  intro y hy
  have hy' := (Finset.mem_filter.mp hy).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases hy' with h1 | h1 | h1
  · exact Or.inl (h h1)
  · exact Or.inr (Or.inl fun hg => h1 (goodAt_mono h hg))
  · exact Or.inr (Or.inr fun hg => h1 (goodAt_mono h hg))

lemma notMem_badM {K : Fin 2 → ℕ} {ν : ℕ} {M : Finset (CellPt L₁ L₂)} {y : CellPt L₁ L₂}
    (h : y ∉ badM K ν M) : y ∉ M ∧ ∀ a, GoodAt (K a) ν M a y := by
  simp only [badM, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at h
  refine ⟨h.1, fun a => ?_⟩
  fin_cases a
  · exact h.2.1
  · exact h.2.2

/-- The number of the places in heavy blocks of one size. -/
lemma card_heavy_le (K k : ℕ) (N : Finset ℕ) :
    ((Finset.range (2 ^ K)).filter fun u => Heavy K N k u).card ≤ 4 * N.card := by
  let U := (Finset.range (2 ^ K)).filter fun u => Heavy K N k u
  have hp : 0 < 2 ^ k := by positivity
  have h1 : U.card * 2 ^ k ≤ ∑ u ∈ U, 4 * (N ∩ blk K k u).card := by
    rw [← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun u hu => le_of_lt (Finset.mem_filter.mp hu).2
  have h2 : ∑ u ∈ U, (N ∩ blk K k u).card ≤ N.card * 2 ^ k := by
    have h3 : ∀ u, (N ∩ blk K k u).card = ∑ v ∈ N, if v ∈ blk K k u then 1 else 0 := by
      intro u
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
    simp_rw [h3]
    rw [Finset.sum_comm, ← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun v _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
    refine (Finset.card_le_card fun u hu => ?_).trans (card_blk_le K k v)
    obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu1).1, (Finset.mem_filter.mp hu2).2.symm⟩
  rw [← Finset.mul_sum] at h1
  have h4 : U.card * 2 ^ k ≤ (4 * N.card) * 2 ^ k := by
    calc _ ≤ _ := h1
      _ ≤ 4 * (N.card * 2 ^ k) := Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h4 hp

lemma card_lv_ne_le (K : ℕ) (N : Finset ℕ) :
    ((Finset.range (2 ^ K)).filter fun u => lv K N u ≠ 0).card ≤ (K + 1) * (4 * N.card) := by
  have hsub : ((Finset.range (2 ^ K)).filter fun u => lv K N u ≠ 0) ⊆
      (Finset.range (K + 1)).biUnion fun k => (Finset.range (2 ^ K)).filter fun u => Heavy K N k u := by
    intro u hu
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hu
    obtain ⟨h3, h4⟩ := lv_spec h2
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le h3),
      Finset.mem_filter.mpr ⟨h1, h4⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_biUnion_le_card_mul _ _ (4 * N.card) fun k _ => card_heavy_le K k N).trans ?_
  simp

lemma card_lineBad_le {K : ℕ} {a : Fin 2} (hK : 2 ^ K ≤ 2 * side L₁ L₂ a)
    (M : Finset (CellPt L₁ L₂)) (c : CellPt L₁ L₂) :
    (lineBad K a M c).card ≤
      2 * ((Finset.range (side L₁ L₂ a)).filter fun j => onL a c j ∈ M).card := by
  set S := side L₁ L₂ a with hS
  let A := (Finset.range S).filter fun j => onL a c j ∈ M
  have hsub : lineBad K a M c ⊆ A ∪ A.image fun j => 2 * S - 1 - j := by
    intro u hu
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hu
    have h3 := Finset.mem_range.mp h1
    rw [← hS] at h2
    by_cases hlt : u < S
    · have : foldN S u = u := ite_eq_left hlt
      rw [this] at h2
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, h2⟩)
    · have : foldN S u = 2 * S - 1 - u := ite_eq_right hlt
      rw [this] at h2
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨2 * S - 1 - u,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2⟩, by omega⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have := Finset.card_image_le (s := A) (f := fun j => 2 * S - 1 - j)
  change _ ≤ 2 * A.card
  omega

lemma card_eq_lines (a : Fin 2) (M : Finset (CellPt L₁ L₂)) :
    ∑ c ∈ base L₁ L₂ a, (((Finset.range (side L₁ L₂ a)).filter fun j => onL a c j ∈ M).card : ℝ) =
      (M.card : ℝ) := by
  have h := sum_lines a fun y : CellPt L₁ L₂ => if y ∈ M then (1 : ℝ) else 0
  rw [Finset.sum_boole] at h
  simp only [Finset.sum_boole] at h
  rw [h]
  congr 2
  ext; simp

/-- The number of the sites on bad lines or in heavy blocks. -/
lemma card_notGood_le {K ν : ℕ} {a : Fin 2} (hν : 1 ≤ ν) (hK1 : side L₁ L₂ a ≤ 2 ^ K)
    (hK : 2 ^ K ≤ 2 * side L₁ L₂ a) (M : Finset (CellPt L₁ L₂)) :
    ((Finset.univ.filter fun y => ¬ GoodAt K ν M a y).card : ℝ) ≤
      2 * ((side L₁ L₂ a : ℝ) / ν + 4 * (K + 1)) * M.card := by
  have hν0 : (0 : ℝ) < ν := by exact_mod_cast hν
  set S := side L₁ L₂ a with hS
  rw [← card_eq_lines a, ← card_eq_lines a M, Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => ?_
  have hl : ((lineBad K a M c).card : ℝ) ≤
      2 * (((Finset.range S).filter fun j => onL a c j ∈ M).card : ℝ) := by
    exact_mod_cast card_lineBad_le hK M c
  have hmain : (((Finset.range S).filter fun j => onL a c j ∈
      (Finset.univ.filter fun y => ¬ GoodAt K ν M a y)).card : ℝ) ≤
      ((S : ℝ) / ν + 4 * (K + 1)) * (lineBad K a M c).card := by
    by_cases hb : (lineBad K a M c).card ≤ ν
    · have hsub : ((Finset.range S).filter fun j => onL a c j ∈
          (Finset.univ.filter fun y => ¬ GoodAt K ν M a y)) ⊆
          (Finset.range (2 ^ K)).filter fun u => lv K (lineBad K a M c) u ≠ 0 := by
        intro j hj
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
        have h3 := (Finset.mem_filter.mp h2).2
        have h1' := Finset.mem_range.mp h1
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le h1' hK1), fun h0 => h3 ?_⟩
        unfold GoodAt
        rw [onL_onL, onL_base hc, co_onL a c h1']
        exact ⟨hb, h0⟩
      have h4 := (Finset.card_le_card hsub).trans (card_lv_ne_le K _)
      have h5 : (((Finset.range S).filter fun j => onL a c j ∈
          (Finset.univ.filter fun y => ¬ GoodAt K ν M a y)).card : ℝ) ≤
          (K + 1) * (4 * (lineBad K a M c).card) := by exact_mod_cast h4
      have h6 : 0 ≤ (S : ℝ) / ν * (lineBad K a M c).card := by positivity
      nlinarith
    · have h1 : (((Finset.range S).filter fun j => onL a c j ∈
          (Finset.univ.filter fun y => ¬ GoodAt K ν M a y)).card : ℝ) ≤ S := by
        have := Finset.card_filter_le (Finset.range S) fun j => onL a c j ∈
          (Finset.univ.filter fun y => ¬ GoodAt K ν M a y)
        rw [Finset.card_range] at this
        exact_mod_cast this
      have h2 : (ν : ℝ) ≤ (lineBad K a M c).card := by exact_mod_cast (not_le.mp hb).le
      have h3 : (S : ℝ) ≤ (S : ℝ) / ν * (lineBad K a M c).card := by
        calc (S : ℝ) = (S : ℝ) / ν * ν := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : 0 ≤ 4 * ((K : ℝ) + 1) * (lineBad K a M c).card := by positivity
      nlinarith
  calc _ ≤ _ := hmain
    _ ≤ ((S : ℝ) / ν + 4 * (K + 1)) *
        (2 * (((Finset.range S).filter fun j => onL a c j ∈ M).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by ring

lemma card_badM_le {K : Fin 2 → ℕ} {ν : ℕ} (hν : 1 ≤ ν) (hK1 : ∀ a, side L₁ L₂ a ≤ 2 ^ K a)
    (hK : ∀ a, 2 ^ K a ≤ 2 * side L₁ L₂ a) (M : Finset (CellPt L₁ L₂)) :
    ((badM K ν M).card : ℝ) ≤ (1 + ∑ a : Fin 2, 2 * ((side L₁ L₂ a : ℝ) / ν + 4 * (K a + 1))) *
      M.card := by
  have hsub : badM K ν M ⊆ M ∪ ((Finset.univ.filter fun y => ¬ GoodAt (K 0) ν M 0 y) ∪
      (Finset.univ.filter fun y => ¬ GoodAt (K 1) ν M 1 y)) := by
    intro y hy
    simp only [badM, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hy ⊢
    exact hy
  have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have h2 : ((badM K ν M).card : ℝ) ≤ M.card +
      (((Finset.univ.filter fun y => ¬ GoodAt (K 0) ν M 0 y).card : ℝ) +
        ((Finset.univ.filter fun y => ¬ GoodAt (K 1) ν M 1 y).card : ℝ)) := by exact_mod_cast h1
  have h3 := card_notGood_le hν (hK1 0) (hK 0) M
  have h4 := card_notGood_le hν (hK1 1) (hK 1) M
  rw [Fin.sum_univ_two]
  nlinarith

/-- The sites near the walls or near a vertex of the label graph. -/
def starM (b C : ℕ) (v : LabelVertex L₁ L₂) : Finset (CellPt L₁ L₂) :=
  Finset.univ.filter fun y => (∃ a, ¬ (2 * b ≤ co a y ∧ co a y + 2 * b < side L₁ L₂ a)) ∨
    ∃ w ∈ insert v.1 v.2, cellDist y w ≤ 2 * b + C

lemma isoBad_subset_starM {b C : ℕ} {B' : Finset (CellPt L₁ L₂)} {v : LabelVertex L₁ L₂}
    (h : ∀ z ∈ B', ∃ w ∈ insert v.1 v.2, cellDist z w ≤ C) : isoBad b B' ⊆ starM b C v := by
  intro y hy
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases (Finset.mem_filter.mp hy).2 with h1 | h1
  · obtain ⟨w, hw, hd⟩ := h y h1
    exact Or.inr ⟨w, hw, by omega⟩
  · by_cases hin : ∃ a, ¬ (2 * b ≤ co a y ∧ co a y + 2 * b < side L₁ L₂ a)
    · exact Or.inl hin
    · right
      have h2 : ∀ a, 2 * b ≤ co a y ∧ co a y + 2 * b < side L₁ L₂ a := by
        intro a; by_contra hc; exact hin ⟨a, hc⟩
      have h3 : ¬ ∀ z ∈ B', z ≠ y → 2 * b < cellDist y z := fun hall =>
        h1 ⟨(h2 0).1, (h2 0).2, (h2 1).1, (h2 1).2, hall⟩
      push Not at h3
      obtain ⟨z, hz, _, hd⟩ := h3
      obtain ⟨w, hw, hd'⟩ := h z hz
      have := cellDist_triangle y z w
      exact ⟨w, hw, by omega⟩

lemma card_starM_le {l : ℕ} (hs : CellSize l L₁ L₂) (b C : ℕ) (v : LabelVertex L₁ L₂) :
    ((starM b C v).card : ℝ) ≤ 16 * b * l + (v.2.card + 1) * (4 * b + 2 * C + 1) ^ 2 := by
  have hside : ∀ a, side L₁ L₂ a ≤ 2 * l := by
    intro a; fin_cases a; exacts [hs.hi₁, hs.hi₂]
  have hwall : ∀ a, ((Finset.univ.filter fun y : CellPt L₁ L₂ =>
      ¬ (2 * b ≤ co a y ∧ co a y + 2 * b < side L₁ L₂ a)).card : ℝ) ≤ 8 * b * l := by
    intro a
    rw [← card_eq_lines a]
    have h1 : ∀ c ∈ base L₁ L₂ a, (((Finset.range (side L₁ L₂ a)).filter fun j => onL a c j ∈
        (Finset.univ.filter fun y : CellPt L₁ L₂ =>
          ¬ (2 * b ≤ co a y ∧ co a y + 2 * b < side L₁ L₂ a))).card : ℝ) ≤ 4 * b := by
      intro c _
      have hsub : ((Finset.range (side L₁ L₂ a)).filter fun j => onL a c j ∈
          (Finset.univ.filter fun y : CellPt L₁ L₂ =>
            ¬ (2 * b ≤ co a y ∧ co a y + 2 * b < side L₁ L₂ a))) ⊆
          Finset.range (2 * b) ∪ Finset.Ico (side L₁ L₂ a - 2 * b) (side L₁ L₂ a) := by
        intro j hj
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
        have h1' := Finset.mem_range.mp h1
        have h3 := (Finset.mem_filter.mp h2).2
        rw [co_onL a c h1'] at h3
        rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_range, Nat.card_Ico] at h2
      exact_mod_cast h2.trans (by omega)
    have hbase : ((base L₁ L₂ a).card : ℝ) ≤ 2 * l := by
      have h2 : (base L₁ L₂ a).card ≤ (Finset.range (2 * l)).card := by
        refine Finset.card_le_card_of_injOn (fun c => co (1 - a) c) (fun c _ => ?_) ?_
        · exact Finset.mem_coe.mpr (Finset.mem_range.mpr
            (lt_of_lt_of_le (co_lt (1 - a) c) (hside (1 - a))))
        · intro c hc c' hc' he
          exact pt_ext a (by rw [(Finset.mem_filter.mp hc).2, (Finset.mem_filter.mp hc').2]) he
      rw [Finset.card_range] at h2
      exact_mod_cast h2
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    nlinarith
  have hball : (((insert v.1 v.2).biUnion fun w =>
      Finset.univ.filter fun y : CellPt L₁ L₂ => cellDist w y ≤ 2 * b + C).card : ℝ) ≤
      (v.2.card + 1) * (4 * b + 2 * C + 1) ^ 2 := by
    have h1 := Finset.card_biUnion_le_card_mul (insert v.1 v.2)
      (fun w => Finset.univ.filter fun y : CellPt L₁ L₂ => cellDist w y ≤ 2 * b + C)
      ((2 * (2 * b + C) + 1) * (2 * (2 * b + C) + 1)) fun w _ => card_cellBall_le w _
    have h2 := h1.trans (Nat.mul_le_mul_right _ (Finset.card_insert_le v.1 v.2))
    refine (Nat.cast_le (α := ℝ).mpr h2).trans (le_of_eq ?_)
    push_cast; ring
  have hsub : starM b C v ⊆ ((Finset.univ.filter fun y : CellPt L₁ L₂ =>
      ¬ (2 * b ≤ co 0 y ∧ co 0 y + 2 * b < side L₁ L₂ 0)) ∪
      (Finset.univ.filter fun y : CellPt L₁ L₂ =>
        ¬ (2 * b ≤ co 1 y ∧ co 1 y + 2 * b < side L₁ L₂ 1))) ∪
      ((insert v.1 v.2).biUnion fun w =>
        Finset.univ.filter fun y : CellPt L₁ L₂ => cellDist w y ≤ 2 * b + C) := by
    intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨a, h1⟩ | ⟨w, hw, hd⟩
    · refine Finset.mem_union_left _ ?_
      fin_cases a
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_⟩⟩)
      rw [cellDist_comm]; exact hd
  have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have h2 : ((starM b C v).card : ℝ) ≤
      (((Finset.univ.filter fun y : CellPt L₁ L₂ =>
        ¬ (2 * b ≤ co 0 y ∧ co 0 y + 2 * b < side L₁ L₂ 0)).card : ℝ) +
      ((Finset.univ.filter fun y : CellPt L₁ L₂ =>
        ¬ (2 * b ≤ co 1 y ∧ co 1 y + 2 * b < side L₁ L₂ 1)).card : ℝ)) +
      (((insert v.1 v.2).biUnion fun w =>
        Finset.univ.filter fun y : CellPt L₁ L₂ => cellDist w y ≤ 2 * b + C).card : ℝ) := by
    exact_mod_cast h1
  linarith [hwall 0, hwall 1]

end SquareTJ.CrudeSinglet
