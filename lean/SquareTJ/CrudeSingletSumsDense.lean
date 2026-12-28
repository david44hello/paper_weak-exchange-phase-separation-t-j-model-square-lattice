-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletSums
import all SquareTJ.SingletsSmallSet
import Mathlib

/-!
# The sum (4.2) for all labels of one cell (`SquareTJ.CrudeSinglet.CellDense`)

For a fixed place `x` of the hole the sum over the place of one flipped spin is zero. So the values
are bounded by differences between two places of the flipped spin, and these are bounded with the
paths of Lemma 4.3. Lemma 4.2 is not used.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open SquareTJ.SingletsInside SquareTJ.SingletsMove SquareTJ.SingletsSmallSet
open scoped BigOperators Classical

variable {L₁ L₂ : ℕ}

/-- The squared difference for two places of one flipped spin. -/
def moveDiff (g : LabelVertex L₁ L₂ → ℂ) (x s s' : CellPt L₁ L₂) (B' : Finset (CellPt L₁ L₂)) : ℝ :=
  if x ∉ B' ∧ s ∉ B' ∧ s' ∉ B' then ‖g (x, insert s' B') - g (x, insert s B')‖ ^ 2 else 0

lemma moveDiff_nonneg (g : LabelVertex L₁ L₂ → ℂ) (x s s' : CellPt L₁ L₂)
    (B' : Finset (CellPt L₁ L₂)) : 0 ≤ moveDiff g x s s' B' := by
  unfold moveDiff; split_ifs <;> positivity

/-- One value of `g` by the differences: Jensen's inequality and the zero sum. -/
lemma value_le_moveDiff {l : ℕ} (hc : CellSize l L₁ L₂) {g : LabelVertex L₁ L₂ → ℂ}
    (hg : CellAmp g) (x s : CellPt L₁ L₂) (B' : Finset (CellPt L₁ L₂))
    (hx : x ∉ B') (hs : s ∉ B') (hxs : x ≠ s) :
    ‖g (x, insert s B')‖ ^ 2 ≤
      2 / (l : ℝ) ^ 2 * ∑ s' : CellPt L₁ L₂,
        if x ≠ s' ∧ s ≠ s' then moveDiff g x s s' B' else 0 := by
  have hl := hc.pos
  have hR0 : 0 ≤ ∑ s' : CellPt L₁ L₂, if x ≠ s' ∧ s ≠ s' then moveDiff g x s s' B' else 0 :=
    Finset.sum_nonneg fun s' _ => by
      split_ifs
      · exact moveDiff_nonneg g x s s' B'
      · exact le_rfl
  by_cases hbig : L₁ * L₂ ≤ 2 * (insert s B').card
  · rw [hg.off x _ (Or.inr hbig)]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  let S := Finset.univ \ insert x B'
  have hsS : s ∈ S := by simp [S, hs, Ne.symm hxs]
  have hcard : S.card + (insert x B').card = L₁ * L₂ := by
    rw [← card_cellPt L₁ L₂]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  rw [Finset.card_insert_of_notMem hx] at hcard
  rw [Finset.card_insert_of_notMem hs] at hbig
  have hSlo : L₁ * L₂ ≤ 2 * S.card := by omega
  have hz := hg.zero x B' hx
  have hj := norm_sub_mean_sq_le S ⟨s, hsS⟩ (g (x, insert s B')) fun s' => g (x, insert s' B')
  rw [show ∑ s' ∈ S, g (x, insert s' B') = 0 from hz, mul_zero, sub_zero] at hj
  refine hj.trans ?_
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s, hsS⟩)
  have h1 : 1 / (S.card : ℝ) ≤ 2 / (l : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hSpos (by positivity)]
    have h2 : ((L₁ * L₂ : ℕ) : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hSlo
    linarith [hc.area_lo]
  have h3 : ∑ s' ∈ S, ‖g (x, insert s B') - g (x, insert s' B')‖ ^ 2 ≤
      ∑ s' : CellPt L₁ L₂, if x ≠ s' ∧ s ≠ s' then moveDiff g x s s' B' else 0 := by
    refine (Finset.sum_le_sum fun s' hs' => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun s' _ _ => ?_)
    · have hs'2 := (Finset.mem_sdiff.mp hs').2
      rw [Finset.mem_insert, not_or] at hs'2
      by_cases hss : s = s'
      · subst hss; simp
      · rw [ite_eq_left ⟨Ne.symm hs'2.1, hss⟩, moveDiff, ite_eq_left ⟨hx, hs, hs'2.2⟩, norm_sub_rev]
    · split_ifs
      · exact moveDiff_nonneg g x s s' B'
      · exact le_rfl
  exact mul_le_mul h1 h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- The triples of different sites. -/
def triples (L₁ L₂ : ℕ) : Finset (CellPt L₁ L₂ × CellPt L₁ L₂ × CellPt L₁ L₂) :=
  Finset.univ.filter fun i => i.1 ≠ i.2.1 ∧ i.1 ≠ i.2.2 ∧ i.2.1 ≠ i.2.2

/-- The differences summed over a set of triples, by the paths of Lemma 4.3. `N` bounds the number
of the triples whose corridor contains a given site. -/
lemma moveDiff_sum_le {C : ℕ} {l : ℕ} (hc : CellSize l L₁ L₂)
    (hP : ∀ x s s' : CellPt L₁ L₂, x ≠ s → x ≠ s' → s ≠ s' →
      ∃ P : Finset (CellPt L₁ L₂) → List (LabelVertex L₁ L₂),
        (∀ B', x ∉ B' → s ∉ B' → s' ∉ B' →
          IsLabelPath (x, insert s B') (x, insert s' B') (P B') ∧
          (pathEdges (P B')).length ≤ C * (1 + cellDist x s' + cellDist s' s) ∧
          (∀ v ∈ P B', NearSeg (C : ℝ) x s' v.1 ∨ NearSeg (C : ℝ) s' s v.1) ∧
          (∀ v ∈ P B', ∀ b ∈ B', ∃ w ∈ insert v.1 v.2, cellDist b w ≤ C)) ∧
        ∀ e, (Finset.univ.filter fun B' =>
          x ∉ B' ∧ s ∉ B' ∧ s' ∉ B' ∧ e ∈ pathEdges (P B')).card ≤ C)
    (g : LabelVertex L₁ L₂ → ℂ) (I : Finset (CellPt L₁ L₂ × CellPt L₁ L₂ × CellPt L₁ L₂))
    (hI : I ⊆ triples L₁ L₂) (N : ℝ)
    (hN : ∀ z, ((I.filter fun i => NearSeg (C : ℝ) i.1 i.2.2 z ∨ NearSeg (C : ℝ) i.2.2 i.2.1 z).card
      : ℝ) ≤ N) :
    ∑ i ∈ I, ∑ B', moveDiff g i.1 i.2.1 i.2.2 B' ≤
      5 * (C : ℝ) ^ 2 * (l : ℝ) * N * labelEdgeKin g := by
  have hP' : ∀ i : CellPt L₁ L₂ × CellPt L₁ L₂ × CellPt L₁ L₂,
      ∃ P : Finset (CellPt L₁ L₂) → List (LabelVertex L₁ L₂), i ∈ I →
        (∀ B', i.1 ∉ B' → i.2.1 ∉ B' → i.2.2 ∉ B' →
          IsLabelPath (i.1, insert i.2.1 B') (i.1, insert i.2.2 B') (P B') ∧
          (pathEdges (P B')).length ≤ C * (1 + cellDist i.1 i.2.2 + cellDist i.2.2 i.2.1) ∧
          (∀ v ∈ P B', NearSeg (C : ℝ) i.1 i.2.2 v.1 ∨ NearSeg (C : ℝ) i.2.2 i.2.1 v.1)) ∧
        ∀ e, (Finset.univ.filter fun B' =>
          i.1 ∉ B' ∧ i.2.1 ∉ B' ∧ i.2.2 ∉ B' ∧ e ∈ pathEdges (P B')).card ≤ C := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp (hI hi)).2
      obtain ⟨P, hP1, hP2⟩ := hP i.1 i.2.1 i.2.2 h1 h2 h3
      exact ⟨P, fun _ => ⟨fun B' ha hb hc' =>
        ⟨(hP1 B' ha hb hc').1, (hP1 B' ha hb hc').2.1, (hP1 B' ha hb hc').2.2.1⟩, hP2⟩⟩
    · exact ⟨fun _ => [], fun h => (hi h).elim⟩
  choose P hPi using hP'
  have hmain := path_family_bound I g
    (fun i B' => i.1 ∉ B' ∧ i.2.1 ∉ B' ∧ i.2.2 ∉ B')
    (fun i B' => (i.1, insert i.2.1 B')) (fun i B' => (i.1, insert i.2.2 B')) P
    (5 * (C : ℝ) * (l : ℝ)) (C : ℝ) N (by positivity) (Nat.cast_nonneg _)
    (fun i hi B hQ => ((hPi i hi).1 B hQ.1 hQ.2.1 hQ.2.2).1)
    (fun i hi B hQ => ?_) (fun i hi e => ?_) (fun e => ?_)
  · refine (le_of_eq ?_).trans (hmain.trans (le_of_eq (by ring)))
    rfl
  · have h1 := ((hPi i hi).1 B hQ.1 hQ.2.1 hQ.2.2).2.1
    have h2 := hc.dist_le i.1 i.2.2
    have h3 := hc.dist_le i.2.2 i.2.1
    have h4 := hc.three
    have h5 : C * (1 + cellDist i.1 i.2.2 + cellDist i.2.2 i.2.1) ≤ C * (5 * l) :=
      Nat.mul_le_mul_left C (by omega)
    have h6 : (((pathEdges (P i B)).length : ℕ) : ℝ) ≤ ((C * (5 * l) : ℕ) : ℝ) := by
      exact_mod_cast h1.trans h5
    refine h6.trans (le_of_eq ?_)
    push_cast; ring
  · refine ⟨_, fun B hQ he => ?_, Nat.cast_le.mpr ((hPi i hi).2 e)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hQ.1, hQ.2.1, hQ.2.2, he⟩
  · refine ⟨_, fun i hiI B hQ he => Finset.mem_filter.mpr ⟨hiI, ?_⟩, hN e.1.1⟩
    have h1 := (hPi i hiI).1 B hQ.1 hQ.2.1 hQ.2.2
    exact h1.2.2 e.1 (path_edges_props _ _ _ h1.1 e he).2.1

/-- The number of the triples with `x` next to `s` and with a given site near their corridor. -/
lemma card_adj_triples_le {l : ℕ} (hc : CellSize l L₁ L₂) {r : ℝ} (hr : 1 ≤ r) (z : CellPt L₁ L₂) :
    ((((triples L₁ L₂).filter fun i => CellAdj i.1 i.2.1).filter fun i =>
      NearSeg r i.1 i.2.2 z ∨ NearSeg r i.2.2 i.2.1 z).card : ℝ) ≤ 41472 * r * (l : ℝ) ^ 3 := by
  have h1 : (((triples L₁ L₂).filter fun i => CellAdj i.1 i.2.1).filter fun i =>
      NearSeg r i.1 i.2.2 z ∨ NearSeg r i.2.2 i.2.1 z) ⊆
      (Finset.univ.filter fun i : CellPt L₁ L₂ × CellPt L₁ L₂ × CellPt L₁ L₂ =>
        CellAdj i.1 i.2.1 ∧ NearSeg r i.1 i.2.2 z) ∪
      (Finset.univ.filter fun i : CellPt L₁ L₂ × CellPt L₁ L₂ × CellPt L₁ L₂ =>
        CellAdj i.1 i.2.1 ∧ NearSeg r i.2.1 i.2.2 z) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    have hadj := (Finset.mem_filter.mp hi1).2
    rcases hi2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, nearSeg_symm h⟩)
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h3 : ((Finset.univ.filter fun i : CellPt L₁ L₂ × CellPt L₁ L₂ × CellPt L₁ L₂ =>
        CellAdj i.1 i.2.1 ∧ NearSeg r i.1 i.2.2 z).card : ℝ) ≤ 20736 * r * (l : ℝ) ^ 3 := by
    rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    calc _ = ∑ a : CellPt L₁ L₂, ((Finset.univ.filter fun s => CellAdj a s).card : ℝ) *
          ((Finset.univ.filter fun b => NearSeg r a b z).card : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Fintype.sum_prod_type, Finset.card_filter, Finset.card_filter, Nat.cast_sum,
            Nat.cast_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
          by_cases ha : CellAdj a s <;> by_cases hb : NearSeg r a b z <;> simp [ha, hb]
      _ ≤ ∑ a : CellPt L₁ L₂, 9 * ((Finset.univ.filter fun b => NearSeg r a b z).card : ℝ) :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_right (card_adj_le a) (Nat.cast_nonneg _)
      _ ≤ 9 * (2304 * r * (l : ℝ) ^ 3) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (card_near_pairs_univ_le hc hr z) (by norm_num)
      _ = _ := by ring
  have h4 : ((Finset.univ.filter fun i : CellPt L₁ L₂ × CellPt L₁ L₂ × CellPt L₁ L₂ =>
        CellAdj i.1 i.2.1 ∧ NearSeg r i.2.1 i.2.2 z).card : ℝ) ≤ 20736 * r * (l : ℝ) ^ 3 := by
    refine le_trans (le_of_eq ?_) h3
    congr 1
    refine Finset.card_bij (fun i _ => (i.2.1, i.1, i.2.2)) ?_ ?_ ?_
    · intro i hi
      have := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_symm this.1, this.2⟩
    · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.2.1, h.1, h.2.2⟩
    · rintro ⟨a, b, c⟩ hi
      have := (Finset.mem_filter.mp hi).2
      exact ⟨(b, a, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_symm this.1, this.2⟩, rfl⟩
  have h5 := (Nat.cast_le (α := ℝ)).mpr h2
  push_cast at h5
  refine h5.trans ?_
  linarith

/-- The number of all triples with a given site near their corridor. -/
lemma card_triples_le {l : ℕ} (hc : CellSize l L₁ L₂) {r : ℝ} (hr : 1 ≤ r) (z : CellPt L₁ L₂) :
    (((triples L₁ L₂).filter fun i => NearSeg r i.1 i.2.2 z ∨ NearSeg r i.2.2 i.2.1 z).card : ℝ) ≤
      18432 * r * (l : ℝ) ^ 5 := by
  have h1 : ((triples L₁ L₂).filter fun i => NearSeg r i.1 i.2.2 z ∨ NearSeg r i.2.2 i.2.1 z) ⊆
      (Finset.univ.filter fun i : CellPt L₁ L₂ × CellPt L₁ L₂ × CellPt L₁ L₂ =>
        NearSeg r i.1 i.2.2 z) ∪
      (Finset.univ.filter fun i : CellPt L₁ L₂ × CellPt L₁ L₂ × CellPt L₁ L₂ =>
        NearSeg r i.2.1 i.2.2 z) := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, nearSeg_symm h⟩)
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h3 : ((Finset.univ.filter fun i : CellPt L₁ L₂ × CellPt L₁ L₂ × CellPt L₁ L₂ =>
        NearSeg r i.1 i.2.2 z).card : ℝ) ≤ 9216 * r * (l : ℝ) ^ 5 := by
    rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    calc _ = ∑ a : CellPt L₁ L₂, ((L₁ * L₂ : ℕ) : ℝ) *
          ((Finset.univ.filter fun b => NearSeg r a b z).card : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Fintype.sum_prod_type, Finset.card_filter, Nat.cast_sum]
          change ∑ _s : CellPt L₁ L₂, ∑ b : CellPt L₁ L₂,
            ((if NearSeg r a b z then 1 else 0 : ℕ) : ℝ) = _
          rw [Finset.sum_const, card_cellPt, nsmul_eq_mul]
      _ ≤ (4 * (l : ℝ) ^ 2) * (2304 * r * (l : ℝ) ^ 3) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul hc.area_hi (card_near_pairs_univ_le hc hr z)
            (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have h4 : ((Finset.univ.filter fun i : CellPt L₁ L₂ × CellPt L₁ L₂ × CellPt L₁ L₂ =>
        NearSeg r i.2.1 i.2.2 z).card : ℝ) ≤ 9216 * r * (l : ℝ) ^ 5 := by
    refine le_trans (le_of_eq ?_) h3
    congr 1
    refine Finset.card_bij (fun i _ => (i.2.1, i.1, i.2.2)) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.2.1, h.1, h.2.2⟩
    · rintro ⟨a, b, c⟩ hi
      exact ⟨(b, a, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩
  have h5 := (Nat.cast_le (α := ℝ)).mpr h2
  push_cast at h5
  refine h5.trans ?_
  linarith

/-- A sum over the sets that contain `s`, by the sets without `s`. -/
lemma sum_mem_eq (s : CellPt L₁ L₂) (F : Finset (CellPt L₁ L₂) → ℝ) :
    ∑ B, (if s ∈ B then F B else 0) = ∑ B', if s ∉ B' then F (insert s B') else 0 :=
  (sum_insert_eq_sum_mem s F).symm

/-- The values with a flipped spin at `s`, summed over the sets, by the differences. -/
lemma value_sum_le {l : ℕ} (hc : CellSize l L₁ L₂) {g : LabelVertex L₁ L₂ → ℂ}
    (hg : CellAmp g) (x s : CellPt L₁ L₂) :
    ∑ B, (if s ∈ B then ‖g (x, B)‖ ^ 2 else 0) ≤
      2 / (l : ℝ) ^ 2 * ∑ s' : CellPt L₁ L₂,
        if x ≠ s ∧ x ≠ s' ∧ s ≠ s' then ∑ B', moveDiff g x s s' B' else 0 := by
  by_cases hxs : x = s
  · subst hxs
    refine le_of_eq_of_le (Finset.sum_eq_zero fun B _ => ?_) ?_
    · by_cases h : x ∈ B
      · rw [ite_eq_left h, hg.off x B (Or.inl h)]; simp
      · rw [ite_eq_right h]
    · simp
  rw [sum_mem_eq]
  have h1 : ∀ B', (if s ∉ B' then ‖g (x, insert s B')‖ ^ 2 else 0) ≤
      2 / (l : ℝ) ^ 2 * ∑ s' : CellPt L₁ L₂,
        if x ≠ s' ∧ s ≠ s' then moveDiff g x s s' B' else 0 := by
    intro B'
    have hR0 : 0 ≤ ∑ s' : CellPt L₁ L₂, if x ≠ s' ∧ s ≠ s' then moveDiff g x s s' B' else 0 :=
      Finset.sum_nonneg fun s' _ => by
        split_ifs
        · exact moveDiff_nonneg g x s s' B'
        · exact le_rfl
    by_cases hs : s ∈ B'
    · rw [ite_eq_right (not_not.mpr hs)]; positivity
    · rw [ite_eq_left hs]
      by_cases hx : x ∈ B'
      · rw [hg.off x _ (Or.inl (Finset.mem_insert_of_mem hx))]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
      · exact value_le_moveDiff hc hg x s B' hx hs hxs
  refine (Finset.sum_le_sum fun B' _ => h1 B').trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun s' _ => ?_
  by_cases h : x ≠ s' ∧ s ≠ s'
  · rw [ite_eq_left ⟨hxs, h.1, h.2⟩]
    exact Finset.sum_congr rfl fun B' _ => ite_eq_left h
  · rw [ite_eq_right fun h' => h h'.2]
    exact Finset.sum_eq_zero fun B' _ => ite_eq_right h

private lemma sum_triple {α : Type*} [Fintype α] (F : α × α × α → ℝ) :
    ∑ i, F i = ∑ x, ∑ s, ∑ s', F (x, s, s') := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type _

/-- Both parts of (4.2), with the constants. -/
theorem cell_values_le (hmove : MovePaths) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l L₁ L₂ : ℕ), CellSize l L₁ L₂ → ∀ g : LabelVertex L₁ L₂ → ℂ, CellAmp g →
      (∑ B : Finset (CellPt L₁ L₂), ∑ s ∈ B, ∑ x, (if CellAdj x s then ‖g (x, B)‖ ^ 2 else 0)) ≤
        C * (l : ℝ) ^ 2 * labelEdgeKin g ∧
      (∑ B : Finset (CellPt L₁ L₂), (B.card : ℝ) * ∑ x, ‖g (x, B)‖ ^ 2) ≤
        C * (l : ℝ) ^ 4 * labelEdgeKin g := by
  obtain ⟨C, hC1, hP⟩ := hmove
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC1
  refine ⟨414720 * (C : ℝ) ^ 3, by positivity, ?_⟩
  intro l L₁ L₂ hc g hg
  have hl := hc.pos
  have hk := labelEdgeKin_nonneg g
  -- a sum over places `x`, `s` in terms of the triples
  have hgen : ∀ (A : CellPt L₁ L₂ → CellPt L₁ L₂ → Prop) [∀ x s, Decidable (A x s)] (N : ℝ),
      (∀ z, ((((triples L₁ L₂).filter fun i => A i.1 i.2.1).filter fun i =>
        NearSeg (C : ℝ) i.1 i.2.2 z ∨ NearSeg (C : ℝ) i.2.2 i.2.1 z).card : ℝ) ≤ N) →
      ∑ x, ∑ s, (if A x s then ∑ B, (if s ∈ B then ‖g (x, B)‖ ^ 2 else 0) else 0) ≤
        2 / (l : ℝ) ^ 2 * (5 * (C : ℝ) ^ 2 * (l : ℝ) * N * labelEdgeKin g) := by
    intro A _ N hN
    have h1 := moveDiff_sum_le hc (hP l L₁ L₂ hc) g ((triples L₁ L₂).filter fun i => A i.1 i.2.1)
      (Finset.filter_subset _ _) N hN
    have h0 : (0 : ℝ) ≤ 2 / (l : ℝ) ^ 2 := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 h0
    refine le_trans ?_ h2
    rw [triples, Finset.filter_filter, Finset.sum_filter, sum_triple (α := CellPt L₁ L₂),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases hA : A x s
    · rw [ite_eq_left hA]
      refine (value_sum_le hc hg x s).trans (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun s' _ => ?_
      by_cases h : x ≠ s ∧ x ≠ s' ∧ s ≠ s'
      · rw [ite_eq_left h, ite_eq_left ⟨h, hA⟩]
      · rw [ite_eq_right h, ite_eq_right fun h' => h h'.1]
    · rw [ite_eq_right hA]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun s' _ => ?_)
      split_ifs
      · exact Finset.sum_nonneg fun B' _ => moveDiff_nonneg g _ _ _ _
      · exact le_rfl
  constructor
  · have h1 := hgen (fun x s => CellAdj x s) (41472 * (C : ℝ) * (l : ℝ) ^ 3) fun z => card_adj_triples_le hc hCr z
    refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
    · calc _ = ∑ B : Finset (CellPt L₁ L₂), ∑ s, ∑ x,
            (if CellAdj x s then (if s ∈ B then ‖g (x, B)‖ ^ 2 else 0) else 0) := by
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s => s ∈ B)
              (fun s => ∑ x, (if CellAdj x s then (if s ∈ B then ‖g (x, B)‖ ^ 2 else 0) else 0))]
            rw [Finset.sum_eq_zero (s := Finset.univ.filter fun s => s ∉ B), add_zero]
            · refine Finset.sum_congr (by ext s; simp) fun s hs => ?_
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [ite_eq_left (Finset.mem_filter.mp hs).2]
            · intro s hs
              refine Finset.sum_eq_zero fun x _ => ?_
              rw [ite_eq_right (Finset.mem_filter.mp hs).2, ite_self]
        _ = _ := by
            rw [Finset.sum_comm]
            rw [Finset.sum_comm (f := fun x s => if CellAdj x s then
              ∑ B, (if s ∈ B then ‖g (x, B)‖ ^ 2 else 0) else 0)]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases h : CellAdj x s
            · rw [ite_eq_left h]
              exact Finset.sum_congr rfl fun B _ => ite_eq_left h
            · rw [ite_eq_right h]
              exact Finset.sum_eq_zero fun B _ => ite_eq_right h
    · field_simp
      ring
  · have h1 := hgen (fun _ _ => True) (18432 * (C : ℝ) * (l : ℝ) ^ 5) fun z => by
      simpa using card_triples_le hc hCr z
    have h2 : 2 / (l : ℝ) ^ 2 * (5 * (C : ℝ) ^ 2 * (l : ℝ) * (18432 * (C : ℝ) * (l : ℝ) ^ 5) *
        labelEdgeKin g) = 184320 * (C : ℝ) ^ 3 * (l : ℝ) ^ 4 * labelEdgeKin g := by
      field_simp
      ring
    rw [h2] at h1
    have h3 : 184320 * (C : ℝ) ^ 3 * (l : ℝ) ^ 4 * labelEdgeKin g ≤
        414720 * (C : ℝ) ^ 3 * (l : ℝ) ^ 4 * labelEdgeKin g := by
      have : 0 ≤ (C : ℝ) ^ 3 * (l : ℝ) ^ 4 * labelEdgeKin g := by positivity
      nlinarith
    refine le_trans (le_of_eq ?_) (h1.trans h3)
    simp only [ite_true]
    calc _ = ∑ B : Finset (CellPt L₁ L₂), ∑ x, ∑ s, (if s ∈ B then ‖g (x, B)‖ ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 3
          ext s; simp
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]

/-- The extra term of Lemma 4.4 and of `prop_4_1_singlets_cell_Y`: with the factor `l⁻⁶` it is at
most `C l⁻² labelEdgeKin g`. -/
theorem card_mul_value_le (hmove : MovePaths) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l L₁ L₂ : ℕ), CellSize l L₁ L₂ → ∀ g : LabelVertex L₁ L₂ → ℂ, CellAmp g →
      ∑ B : Finset (CellPt L₁ L₂), (B.card : ℝ) * ∑ x ∈ Finset.univ \ B, ‖g (x, B)‖ ^ 2 ≤
        C * (l : ℝ) ^ 4 * labelEdgeKin g := by
  obtain ⟨C, hC, h⟩ := cell_values_le hmove
  refine ⟨C, hC, fun l L₁ L₂ hc g hg => le_trans ?_ (h l L₁ L₂ hc g hg).2⟩
  refine Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

/-- **`CellDense` from the paths of Lemma 4.3.** -/
theorem cellDense_of (hmove : MovePaths) : CellDense := by
  obtain ⟨C, hC, h⟩ := cell_values_le hmove
  refine ⟨2 * C, by positivity, fun l L₁ L₂ hc g hg => ?_⟩
  obtain ⟨h1, h2⟩ := h l L₁ L₂ hc g hg
  have hl := hc.pos
  have hk := labelEdgeKin_nonneg g
  have hD : (0 : ℝ) < ((L₁ * L₂ : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hc.area_lo
  unfold cellSing
  rw [Finset.sum_add_distrib]
  have h3 : ∑ B : Finset (CellPt L₁ L₂), (B.card : ℝ) / ((L₁ * L₂ : ℕ) : ℝ) *
      ∑ x, ‖g (x, B)‖ ^ 2 ≤ C * (l : ℝ) ^ 2 * labelEdgeKin g := by
    have h4 : ∑ B : Finset (CellPt L₁ L₂), (B.card : ℝ) / ((L₁ * L₂ : ℕ) : ℝ) *
        ∑ x, ‖g (x, B)‖ ^ 2 =
        (∑ B : Finset (CellPt L₁ L₂), (B.card : ℝ) * ∑ x, ‖g (x, B)‖ ^ 2) /
          ((L₁ * L₂ : ℕ) : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun B _ => by ring
    rw [h4, div_le_iff₀ hD]
    refine h2.trans ?_
    calc C * (l : ℝ) ^ 4 * labelEdgeKin g
        = C * (l : ℝ) ^ 2 * labelEdgeKin g * (l : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc.area_lo (by positivity)
  linarith

end SquareTJ.CrudeSinglet
