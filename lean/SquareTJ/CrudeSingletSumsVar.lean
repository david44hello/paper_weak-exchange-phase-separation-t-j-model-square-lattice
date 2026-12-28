-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletSums
import all SquareTJ.SingletsSmallSet
import Mathlib

/-!
# Equation (4.3): the mean over the position of the hole (`SquareTJ.CrudeSinglet.CellVar`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open SquareTJ.SingletsInside SquareTJ.SingletsMove SquareTJ.SingletsSmallSet
open scoped BigOperators Classical

variable {L₁ L₂ : ℕ}

/-- The squared differences between two positions of the hole, summed over the positions and over the
sets with a condition `Q x B`. For a given vertex on a path the possible starting points lie in a
set `A` with `|A|^(1/2) ≤ ρ`. -/
lemma hole_diff_sum_le {C : ℕ} (hC : 1 ≤ C) {l : ℕ} (hc : CellSize l L₁ L₂)
    (hP : ∀ x x' : CellPt L₁ L₂, ∃ P : Finset (CellPt L₁ L₂) → List (LabelVertex L₁ L₂),
      (∀ B, x ∉ B → x' ∉ B →
        IsLabelPath (x, B) (x', B) (P B) ∧
        (pathEdges (P B)).length ≤ C * (1 + cellDist x x') ∧
        (∀ v ∈ P B, NearSeg (C : ℝ) x x' v.1) ∧
        (∀ v ∈ P B, ∀ b ∈ B, ∃ w ∈ insert v.1 v.2, cellDist b w ≤ C)) ∧
      ∀ e, (Finset.univ.filter fun B => x ∉ B ∧ x' ∉ B ∧ e ∈ pathEdges (P B)).card ≤ C)
    (g : LabelVertex L₁ L₂ → ℂ) (Q : CellPt L₁ L₂ → Finset (CellPt L₁ L₂) → Prop) (ρ : ℝ)
    (hQ : ∀ v : LabelVertex L₁ L₂, ∃ A : Finset (CellPt L₁ L₂), Real.sqrt (A.card : ℝ) ≤ ρ ∧
      ∀ x B, Q x B → B.card = v.2.card →
        (∀ b ∈ B, ∃ w ∈ insert v.1 v.2, cellDist b w ≤ C) → x ∈ A) :
    ∑ i : CellPt L₁ L₂ × CellPt L₁ L₂, ∑ B,
      (if i.1 ∉ B ∧ i.2 ∉ B ∧ Q i.1 B then ‖g (i.2, B) - g (i.1, B)‖ ^ 2 else 0) ≤
      3456 * (C : ℝ) ^ 3 * (l : ℝ) ^ 3 * ρ * labelEdgeKin g := by
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
  choose P hP1 hP2 using hP
  have hmain := path_family_bound (Finset.univ : Finset (CellPt L₁ L₂ × CellPt L₁ L₂)) g
    (fun i B => i.1 ∉ B ∧ i.2 ∉ B ∧ Q i.1 B)
    (fun i B => (i.1, B)) (fun i B => (i.2, B)) (fun i B => P i.1 i.2 B)
    (3 * (C : ℝ) * (l : ℝ)) (C : ℝ) (1152 * (C : ℝ) * (l : ℝ) ^ 2 * ρ) (by positivity)
    (Nat.cast_nonneg _)
    (fun i _ B h => (hP1 i.1 i.2 B h.1 h.2.1).1)
    (fun i _ B h => ?_) (fun i _ e => ?_) (fun e => ?_)
  · exact hmain.trans (le_of_eq (by ring))
  · have h1 := (hP1 i.1 i.2 B h.1 h.2.1).2.1
    have h2 := hc.dist_le i.1 i.2
    have h3 := hc.three
    have h4 : C * (1 + cellDist i.1 i.2) ≤ C * (3 * l) := Nat.mul_le_mul_left C (by omega)
    have h5 : (((pathEdges (P i.1 i.2 B)).length : ℕ) : ℝ) ≤ ((C * (3 * l) : ℕ) : ℝ) := by
      exact_mod_cast h1.trans h4
    refine h5.trans (le_of_eq ?_)
    push_cast; ring
  · refine ⟨_, fun B h he => ?_, Nat.cast_le.mpr (hP2 i.1 i.2 e)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h.1, h.2.1, he⟩
  · obtain ⟨A, hA1, hA2⟩ := hQ e.1
    refine ⟨Finset.univ.filter fun i : CellPt L₁ L₂ × CellPt L₁ L₂ =>
      i.1 ∈ A ∧ NearSeg (C : ℝ) i.1 i.2 e.1.1, fun i _ B h he => ?_, ?_⟩
    · have h1 := hP1 i.1 i.2 B h.1 h.2.1
      have h2 := (path_edges_props _ _ _ h1.1 e he).2.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, h1.2.2.1 _ h2⟩
      exact hA2 i.1 B h.2.2 (path_card _ _ _ h1.1 _ h2).symm (h1.2.2.2 _ h2)
    · have h1 := card_near_pairs_le hc hCr A e.1.1
      refine le_trans (le_of_eq ?_) (h1.trans (mul_le_mul_of_nonneg_left hA1 (by positivity)))
      rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a ∈ A),
        Finset.sum_eq_zero (s := Finset.univ.filter fun a => a ∉ A), add_zero]
      · refine Finset.sum_congr (by ext a; simp) fun a ha => ?_
        have ha' : a ∈ A := ha
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : NearSeg (C : ℝ) a b e.1.1 <;> simp [ha', hb]
      · intro a ha
        have ha' : a ∉ A := (Finset.mem_filter.mp ha).2
        exact Finset.sum_eq_zero fun b _ => by simp [ha']

/-- The step from the mean to the differences, for one set `B`. -/
lemma holeMean_sq_le {l : ℕ} (hc : CellSize l L₁ L₂) {ϑ : ℝ} (hϑ : ϑ ≤ 1 / 2)
    (g : LabelVertex L₁ L₂ → ℂ)
    (hg : ∀ x B, ϑ * ((L₁ * L₂ : ℕ) : ℝ) < (B.card : ℝ) → g (x, B) = 0)
    (B : Finset (CellPt L₁ L₂)) (x : CellPt L₁ L₂) (hx : x ∉ B) :
    ‖g (x, B) - holeMean g B‖ ^ 2 ≤
      2 / (l : ℝ) ^ 2 * ∑ x' : CellPt L₁ L₂, if x' ∉ B then ‖g (x', B) - g (x, B)‖ ^ 2 else 0 := by
  have hl := hc.pos
  by_cases hB : ϑ * ((L₁ * L₂ : ℕ) : ℝ) < (B.card : ℝ)
  · have h1 : holeMean g B = 0 := by
      unfold holeMean
      rw [Finset.sum_eq_zero fun y _ => hg y B hB, mul_zero]
    rw [h1, hg x B hB]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ?_)
    split_ifs <;> positivity
  · let S := Finset.univ \ B
    have hxS : x ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
    have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hxS⟩)
    have hcard : (S.card : ℝ) + (B.card : ℝ) = ((L₁ * L₂ : ℕ) : ℝ) := by
      rw [← card_cellPt L₁ L₂]
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    have hD : (0 : ℝ) ≤ ((L₁ * L₂ : ℕ) : ℝ) := Nat.cast_nonneg _
    have hj := norm_sub_mean_sq_le S ⟨x, hxS⟩ (g (x, B)) fun x' => g (x', B)
    refine hj.trans ?_
    have h1 : 1 / (S.card : ℝ) ≤ 2 / (l : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hSpos (by positivity)]
      nlinarith [hc.area_lo]
    have h2 : ∑ x' ∈ S, ‖g (x, B) - g (x', B)‖ ^ 2 =
        ∑ x' : CellPt L₁ L₂, if x' ∉ B then ‖g (x', B) - g (x, B)‖ ^ 2 else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext y; simp [S]) fun y _ => ?_
      rw [norm_sub_rev]
    rw [h2]
    refine mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun _ _ => ?_)
    split_ifs <;> positivity

/-- The variance over the positions with a condition, by the differences. -/
lemma var_le_diff {l : ℕ} (hc : CellSize l L₁ L₂) {ϑ : ℝ} (hϑ : ϑ ≤ 1 / 2)
    (g : LabelVertex L₁ L₂ → ℂ)
    (hg : ∀ x B, ϑ * ((L₁ * L₂ : ℕ) : ℝ) < (B.card : ℝ) → g (x, B) = 0)
    (Q : CellPt L₁ L₂ → Finset (CellPt L₁ L₂) → Prop) :
    ∑ B, ∑ x, (if x ∉ B ∧ Q x B then ‖g (x, B) - holeMean g B‖ ^ 2 else 0) ≤
      2 / (l : ℝ) ^ 2 * ∑ i : CellPt L₁ L₂ × CellPt L₁ L₂, ∑ B,
        (if i.1 ∉ B ∧ i.2 ∉ B ∧ Q i.1 B then ‖g (i.2, B) - g (i.1, B)‖ ^ 2 else 0) := by
  have h1 : ∑ i : CellPt L₁ L₂ × CellPt L₁ L₂, ∑ B,
      (if i.1 ∉ B ∧ i.2 ∉ B ∧ Q i.1 B then ‖g (i.2, B) - g (i.1, B)‖ ^ 2 else 0) =
      ∑ B, ∑ x : CellPt L₁ L₂, ∑ x' : CellPt L₁ L₂,
        (if x ∉ B ∧ x' ∉ B ∧ Q x B then ‖g (x', B) - g (x, B)‖ ^ 2 else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun B _ => Fintype.sum_prod_type _
  rw [h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun B _ => ?_
  rw [Finset.mul_sum (s := (Finset.univ : Finset (CellPt L₁ L₂)))]
  refine Finset.sum_le_sum (s := (Finset.univ : Finset (CellPt L₁ L₂))) fun x _ => ?_
  by_cases h : x ∉ B ∧ Q x B
  · rw [ite_eq_left h]
    refine (holeMean_sq_le hc hϑ g hg B x h.1).trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun x' _ => ?_
    by_cases h' : x' ∉ B
    · rw [ite_eq_left h', ite_eq_left ⟨h.1, h', h.2⟩]
    · rw [ite_eq_right h', ite_eq_right fun h'' => h' h''.2.1]
  · rw [ite_eq_right h]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ?_)
    split_ifs <;> positivity

/-- **`CellVar` from the paths of the hole.** -/
theorem cellVar_of (hhole : HolePaths) : CellVar := by
  obtain ⟨C, hC1, hP⟩ := hhole
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC1
  refine ⟨186624 * (C : ℝ) ^ 3 * (2 * C + 3), by positivity, ?_⟩
  intro l L₁ L₂ hc ϑ hϑ0 hϑ1 g _ hgB
  have hl := hc.pos
  have hk := labelEdgeKin_nonneg g
  have hϑpos : 0 < ϑ := lt_of_lt_of_le (by positivity) hϑ0
  have hϑl : 1 ≤ ϑ * (l : ℝ) ^ 2 := by
    rwa [div_le_iff₀ (by positivity)] at hϑ0
  constructor
  · -- all positions
    have h1 := hole_diff_sum_le hC1 hc (hP l L₁ L₂ hc) g (fun _ _ => True) (2 * (l : ℝ))
      fun v => ⟨Finset.univ, by
        rw [card_cellPt]
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hc.area_hi.trans (le_of_eq (by ring))⟩,
        fun x _ _ _ _ => Finset.mem_univ x⟩
    have h2 := var_le_diff hc hϑ1 g hgB fun _ _ => True
    have h0 : (0 : ℝ) ≤ 2 / (l : ℝ) ^ 2 := by positivity
    have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 h0)
    have h4 : 2 / (l : ℝ) ^ 2 * (3456 * (C : ℝ) ^ 3 * (l : ℝ) ^ 3 * (2 * (l : ℝ)) *
        labelEdgeKin g) = 13824 * (C : ℝ) ^ 3 * (l : ℝ) ^ 2 * labelEdgeKin g := by
      field_simp
      ring
    rw [h4] at h3
    refine le_trans (le_of_eq ?_) (h3.trans ?_)
    · refine Finset.sum_congr rfl fun B _ => ?_
      refine (Finset.sum_congr rfl fun x hx => ?_).trans
        (Finset.sum_subset (Finset.subset_univ (Finset.univ \ B)) fun x _ hx => ?_)
      · exact (ite_eq_left ⟨(Finset.mem_sdiff.mp hx).2, trivial⟩).symm
      · exact ite_eq_right fun h => hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h.1⟩)
    · have h5 : 0 ≤ (C : ℝ) ^ 3 * (l : ℝ) ^ 2 * labelEdgeKin g := by positivity
      nlinarith
  · -- positions next to a flipped site
    obtain ⟨Q, hQ'⟩ : ∃ Q : CellPt L₁ L₂ → Finset (CellPt L₁ L₂) → Prop, ∀ x B, Q x B ↔
        ((∃ s ∈ B, CellAdj x s) ∧ (B.card : ℝ) ≤ ϑ * ((L₁ * L₂ : ℕ) : ℝ)) :=
      ⟨_, fun _ _ => Iff.rfl⟩
    have hρ : ∀ v : LabelVertex L₁ L₂, ∃ A : Finset (CellPt L₁ L₂),
        Real.sqrt (A.card : ℝ) ≤ 3 * Real.sqrt ϑ * (l : ℝ) * (2 * C + 3) ∧
        ∀ x B, Q x B → B.card = v.2.card →
          (∀ b ∈ B, ∃ w ∈ insert v.1 v.2, cellDist b w ≤ C) → x ∈ A := by
      intro v
      by_cases hv : (v.2.card : ℝ) ≤ ϑ * ((L₁ * L₂ : ℕ) : ℝ)
      · refine ⟨(insert v.1 v.2).biUnion fun w =>
          Finset.univ.filter fun x => cellDist w x ≤ C + 1, ?_, ?_⟩
        · have h1 : ((insert v.1 v.2).biUnion fun w =>
              Finset.univ.filter fun x => cellDist w x ≤ C + 1).card ≤
              (v.2.card + 1) * (2 * (C + 1) + 1) ^ 2 := by
            refine Finset.card_biUnion_le.trans ?_
            refine (Finset.sum_le_card_nsmul _ _ _ fun w _ => card_ball_le w (C + 1)).trans ?_
            rw [smul_eq_mul]
            exact Nat.mul_le_mul_right _ (Finset.card_insert_le _ _)
          have h2 := (Nat.cast_le (α := ℝ)).mpr h1
          push_cast at h2
          refine Real.sqrt_le_iff.mpr ⟨by positivity, h2.trans ?_⟩
          have h3 : (v.2.card : ℝ) + 1 ≤ 9 * (ϑ * (l : ℝ) ^ 2) := by
            have := mul_le_mul_of_nonneg_left hc.area_hi hϑpos.le
            linarith
          calc ((v.2.card : ℝ) + 1) * (2 * ((C : ℝ) + 1) + 1) ^ 2
              ≤ 9 * (ϑ * (l : ℝ) ^ 2) * (2 * ((C : ℝ) + 1) + 1) ^ 2 :=
                mul_le_mul_of_nonneg_right h3 (by positivity)
            _ = 9 * Real.sqrt ϑ ^ 2 * (l : ℝ) ^ 2 * (2 * C + 3) ^ 2 := by
                rw [Real.sq_sqrt hϑpos.le]; ring
            _ = _ := by ring
        · intro x B hQ _ hB
          obtain ⟨⟨s, hs, hadj⟩, _⟩ := (hQ' x B).mp hQ
          obtain ⟨w, hw, hd⟩ := hB s hs
          refine Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have h1 := adj_dist hadj
          unfold cellDist at h1 hd ⊢
          omega
      · refine ⟨∅, by simp; positivity, fun x B hQ hcard _ => ?_⟩
        exact (hv (by rw [← hcard]; exact ((hQ' x B).mp hQ).2)).elim
    have h1 := hole_diff_sum_le hC1 hc (hP l L₁ L₂ hc) g Q _ hρ
    have h2 := var_le_diff hc hϑ1 g hgB Q
    have h0 : (0 : ℝ) ≤ 2 / (l : ℝ) ^ 2 := by positivity
    have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 h0)
    have h4 : 2 / (l : ℝ) ^ 2 * (3456 * (C : ℝ) ^ 3 * (l : ℝ) ^ 3 *
        (3 * Real.sqrt ϑ * (l : ℝ) * (2 * C + 3)) * labelEdgeKin g) =
        20736 * (C : ℝ) ^ 3 * (2 * C + 3) * Real.sqrt ϑ * (l : ℝ) ^ 2 * labelEdgeKin g := by
      field_simp
      ring
    rw [h4] at h3
    have h5 : ∑ B : Finset (CellPt L₁ L₂), ∑ s ∈ B, ∑ x ∈ Finset.univ \ B,
        (if CellAdj x s then ‖g (x, B) - holeMean g B‖ ^ 2 else 0) ≤
        9 * ∑ B, ∑ x, (if x ∉ B ∧ Q x B then ‖g (x, B) - holeMean g B‖ ^ 2 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun B _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine (Finset.sum_le_sum fun x hx => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ \ B))
          fun x _ _ => ?_)
      · have hxB : x ∉ B := (Finset.mem_sdiff.mp hx).2
        by_cases hB : (B.card : ℝ) ≤ ϑ * ((L₁ * L₂ : ℕ) : ℝ)
        · by_cases hs : ∃ s ∈ B, CellAdj x s
          · rw [ite_eq_left (show x ∉ B ∧ Q x B from ⟨hxB, (hQ' x B).mpr ⟨hs, hB⟩⟩), ← Finset.sum_filter,
              Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun s hs' => ?_)) (card_adj_le x)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs').2⟩
          · rw [Finset.sum_eq_zero fun s hs' => ite_eq_right fun h => hs ⟨s, hs', h⟩]
            split_ifs <;> positivity
        · have hz : ∀ y, g (y, B) = 0 := fun y => hgB y B (not_le.mp hB)
          have hm : holeMean g B = 0 := by
            unfold holeMean
            rw [Finset.sum_eq_zero fun y _ => hz y, mul_zero]
          rw [hz x, hm]
          simp
      · split_ifs <;> positivity
    refine h5.trans ((mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 9 by norm_num)).trans (le_of_eq ?_))
    ring

end SquareTJ.CrudeSinglet
