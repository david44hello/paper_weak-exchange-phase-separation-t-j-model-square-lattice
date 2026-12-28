-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletSparsePairs
import all SquareTJ.SingletsSmallSet
import all SquareTJ.SingletsMove
import Mathlib

/-!
# The other terms of Section 4.4 (`SquareTJ.CrudeSinglet`)

* `cellSing_le_mean`: the sum (4.2) is at most a constant times `Y_D` and the two sums of (4.3).
* `mean_sum_eq`: the two forms of `Y_D`.
* `mean_sub_cellM_le`: the first and the fifth term.
* `cellM_dirs_le`: the third term.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open SquareTJ.SingletsInside SquareTJ.SingletsMove SquareTJ.SingletsSmallSet
open scoped BigOperators Classical

variable {L₁ L₂ : ℕ}

lemma sq_norm_le_two (z w : ℂ) : ‖z‖ ^ 2 ≤ 2 * ‖z - w‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h := norm_add_le (z - w) w
  rw [sub_add_cancel] at h
  have := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖z - w‖ - ‖w‖)]

lemma card_adj_sparse (s : CellPt L₁ L₂) :
    (Finset.univ.filter fun x : CellPt L₁ L₂ => CellAdj x s).card ≤ 9 := by
  refine le_trans (Finset.card_le_card fun x hx => ?_) (card_cellBall_le s 1)
  have h := (Finset.mem_filter.mp hx).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [cellDist_comm]; exact cellDist_le_one_of_adj h

/-- The first sum of (4.3). -/
def varA (g : LabelVertex L₁ L₂ → ℂ) : ℝ :=
  ∑ B : Finset (CellPt L₁ L₂), ∑ x ∈ Finset.univ \ B, ‖g (x, B) - holeMean g B‖ ^ 2

/-- The second sum of (4.3). -/
def varB (g : LabelVertex L₁ L₂ → ℂ) : ℝ :=
  ∑ B : Finset (CellPt L₁ L₂), ∑ s ∈ B, ∑ x ∈ Finset.univ \ B,
    (if CellAdj x s then ‖g (x, B) - holeMean g B‖ ^ 2 else 0)

/-- `Y_D`. -/
def meanY (g : LabelVertex L₁ L₂ → ℂ) : ℝ :=
  ∑ B : Finset (CellPt L₁ L₂), (B.card : ℝ) * ‖holeMean g B‖ ^ 2

lemma cellSing_le_mean {g : LabelVertex L₁ L₂ → ℂ} (hoff : ∀ x B, x ∈ B → g (x, B) = 0)
    {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hD : 0 < L₁ * L₂)
    (hϑ : ∀ x B, ϑ * ((L₁ * L₂ : ℕ) : ℝ) < (B.card : ℝ) → g (x, B) = 0) :
    cellSing g ≤ 20 * meanY g + 2 * varB g + 2 * ϑ * varA g := by
  have hDr : (0 : ℝ) < ((L₁ * L₂ : ℕ) : ℝ) := by exact_mod_cast hD
  unfold cellSing meanY varB varA
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun B _ => ?_
  have h1 : ∑ s ∈ B, ∑ x, (if CellAdj x s then ‖g (x, B)‖ ^ 2 else 0) ≤
      ∑ s ∈ B, ∑ x ∈ Finset.univ \ B,
        2 * (if CellAdj x s then ‖g (x, B) - holeMean g B‖ ^ 2 else 0) +
      18 * ((B.card : ℝ) * ‖holeMean g B‖ ^ 2) := by
    have hs : ∀ s ∈ B, ∑ x, (if CellAdj x s then ‖g (x, B)‖ ^ 2 else 0) ≤
        ∑ x ∈ Finset.univ \ B, 2 * (if CellAdj x s then ‖g (x, B) - holeMean g B‖ ^ 2 else 0) +
          18 * ‖holeMean g B‖ ^ 2 := by
      intro s _
      have hsub : ∑ x, (if CellAdj x s then ‖g (x, B)‖ ^ 2 else 0) =
          ∑ x ∈ Finset.univ \ B, (if CellAdj x s then ‖g (x, B)‖ ^ 2 else 0) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        have hxB : x ∈ B := by simpa using hx
        rw [hoff x B hxB]; simp
      rw [hsub]
      have ht : ∀ x ∈ Finset.univ \ B, (if CellAdj x s then ‖g (x, B)‖ ^ 2 else 0) ≤
          2 * (if CellAdj x s then ‖g (x, B) - holeMean g B‖ ^ 2 else 0) +
            (if CellAdj x s then 2 * ‖holeMean g B‖ ^ 2 else 0) := by
        intro x _
        split_ifs
        · exact sq_norm_le_two _ _
        · simp
      refine (Finset.sum_le_sum ht).trans ?_
      rw [Finset.sum_add_distrib]
      refine add_le_add le_rfl ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => by
        split_ifs <;> positivity).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : ((Finset.univ.filter fun x : CellPt L₁ L₂ => CellAdj x s).card : ℝ) ≤ 9 := by
        exact_mod_cast card_adj_sparse s
      nlinarith [sq_nonneg ‖holeMean g B‖]
    refine (Finset.sum_le_sum hs).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have h2 : (B.card : ℝ) / ((L₁ * L₂ : ℕ) : ℝ) * ∑ x, ‖g (x, B)‖ ^ 2 ≤
      ∑ x ∈ Finset.univ \ B, 2 * ϑ * ‖g (x, B) - holeMean g B‖ ^ 2 +
        2 * ((B.card : ℝ) * ‖holeMean g B‖ ^ 2) := by
    by_cases hB : ϑ * ((L₁ * L₂ : ℕ) : ℝ) < (B.card : ℝ)
    · have h0 : ∑ x, ‖g (x, B)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hϑ x B hB]; simp
      rw [h0, mul_zero]
      refine add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    · have hr : (B.card : ℝ) / ((L₁ * L₂ : ℕ) : ℝ) ≤ ϑ := (div_le_iff₀ hDr).mpr (not_lt.mp hB)
      have hr0 : 0 ≤ (B.card : ℝ) / ((L₁ * L₂ : ℕ) : ℝ) := by positivity
      have hsub : ∑ x, ‖g (x, B)‖ ^ 2 = ∑ x ∈ Finset.univ \ B, ‖g (x, B)‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        have hxB : x ∈ B := by simpa using hx
        rw [hoff x B hxB]; simp
      have h3 : ∑ x, ‖g (x, B)‖ ^ 2 ≤
          2 * ∑ x ∈ Finset.univ \ B, ‖g (x, B) - holeMean g B‖ ^ 2 +
            ((L₁ * L₂ : ℕ) : ℝ) * (2 * ‖holeMean g B‖ ^ 2) := by
        rw [hsub]
        refine (Finset.sum_le_sum fun x _ => sq_norm_le_two (g (x, B)) (holeMean g B)).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        refine add_le_add le_rfl ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : (Finset.univ \ B).card ≤ L₁ * L₂ :=
          (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
        exact_mod_cast this
      have hX : 0 ≤ ∑ x ∈ Finset.univ \ B, ‖g (x, B) - holeMean g B‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc _ ≤ (B.card : ℝ) / ((L₁ * L₂ : ℕ) : ℝ) *
            (2 * ∑ x ∈ Finset.univ \ B, ‖g (x, B) - holeMean g B‖ ^ 2 +
              ((L₁ * L₂ : ℕ) : ℝ) * (2 * ‖holeMean g B‖ ^ 2)) := mul_le_mul_of_nonneg_left h3 hr0
        _ = (B.card : ℝ) / ((L₁ * L₂ : ℕ) : ℝ) *
              (2 * ∑ x ∈ Finset.univ \ B, ‖g (x, B) - holeMean g B‖ ^ 2) +
              2 * ((B.card : ℝ) * ‖holeMean g B‖ ^ 2) := by field_simp
        _ ≤ ϑ * (2 * ∑ x ∈ Finset.univ \ B, ‖g (x, B) - holeMean g B‖ ^ 2) +
              2 * ((B.card : ℝ) * ‖holeMean g B‖ ^ 2) := by
            have := mul_le_mul_of_nonneg_right hr (show (0 : ℝ) ≤
              2 * ∑ x ∈ Finset.univ \ B, ‖g (x, B) - holeMean g B‖ ^ 2 by linarith)
            linarith
        _ = _ := by rw [← Finset.mul_sum]; ring
  rw [Finset.mul_sum] at h2
  linarith

lemma mean_sum_eq (g : LabelVertex L₁ L₂ → ℂ) :
    meanY g = ∑ B' : Finset (CellPt L₁ L₂), ∑ s ∈ Finset.univ \ B', ‖cellMean g B' s‖ ^ 2 := by
  have h1 : ∑ B' : Finset (CellPt L₁ L₂), ∑ s ∈ Finset.univ \ B', ‖cellMean g B' s‖ ^ 2 =
      ∑ s, ∑ B' : Finset (CellPt L₁ L₂),
        (if s ∉ B' then ‖holeMean g (insert s B')‖ ^ 2 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B' _ => ?_
    rw [← Finset.sum_filter, Finset.filter_notMem_eq_sdiff]
    rfl
  rw [h1]
  have h2 : ∀ s : CellPt L₁ L₂, ∑ B' : Finset (CellPt L₁ L₂),
      (if s ∉ B' then ‖holeMean g (insert s B')‖ ^ 2 else 0) =
      ∑ B : Finset (CellPt L₁ L₂), (if s ∈ B then ‖holeMean g B‖ ^ 2 else 0) := fun s => by
    convert sum_insert_eq_sum_mem s fun B => ‖holeMean g B‖ ^ 2
  simp_rw [h2]
  rw [Finset.sum_comm]
  unfold meanY
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  simp

/-- **The first and the fifth term of Section 4.4.** -/
lemma mean_sub_cellM_le {b : ℕ} (hb : 1 ≤ b) (g : LabelVertex L₁ L₂ → ℂ) (a : Fin 2) :
    ∑ B' : Finset (CellPt L₁ L₂), ∑ s, (if s ∉ isoBad b B' then
      ‖cellMean g B' s - cellM g B' a s‖ ^ 2 else 0) ≤ varB g := by
  let F : CellPt L₁ L₂ → Finset (CellPt L₁ L₂) → ℝ := fun s B =>
    ∑ x ∈ Finset.univ \ B, (if CellAdj x s then ‖g (x, B) - holeMean g B‖ ^ 2 else 0)
  have hF : ∀ s B, 0 ≤ F s B := fun s B => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity
  have h1 : ∀ B' s, (if s ∉ isoBad b B' then
      ‖cellMean g B' s - cellM g B' a s‖ ^ 2 else 0) ≤
      (if s ∉ B' then F s (insert s B') else 0) := by
    intro B' s
    by_cases hs : s ∉ isoBad b B'
    swap
    · rw [ite_eq_right hs]; split_ifs <;> first | exact hF _ _ | exact le_rfl
    rw [ite_eq_left hs]
    simp only [isoBad, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hs
    obtain ⟨hs1, hs2⟩ := hs
    rw [ite_eq_left hs1]
    obtain ⟨hu, hd⟩ := iso_nb hb hs2 a
    have hc := iso_co hs2 a
    have hcu := co_up a s
    have hcd := co_dn a s
    have hne : up a s ≠ dn a s := fun h => by have := congrArg (co a) h; omega
    have adj : CellAdj (up a s) s ∧ CellAdj (dn a s) s := by
      fin_cases a
      · have h1 : 2 * b ≤ s.1.val ∧ s.1.val + 2 * b < L₁ := hc
        constructor
        · refine Or.inl ⟨Or.inr ?_, rfl⟩
          change s.1.val + 1 = min (s.1.val + 1) (L₁ - 1); omega
        · refine Or.inl ⟨Or.inl ?_, rfl⟩
          change s.1.val - 1 + 1 = s.1.val; omega
      · have h1 : 2 * b ≤ s.2.val ∧ s.2.val + 2 * b < L₂ := hc
        constructor
        · refine Or.inr ⟨rfl, Or.inr ?_⟩
          change s.2.val + 1 = min (s.2.val + 1) (L₂ - 1); omega
        · refine Or.inr ⟨rfl, Or.inl ?_⟩
          change s.2.val - 1 + 1 = s.2.val; omega
    have hpair : ‖g (up a s, insert s B') - holeMean g (insert s B')‖ ^ 2 +
        ‖g (dn a s, insert s B') - holeMean g (insert s B')‖ ^ 2 ≤ F s (insert s B') := by
      have hsub : ({up a s, dn a s} : Finset (CellPt L₁ L₂)) ⊆ Finset.univ \ insert s B' := by
        intro y hy
        rcases Finset.mem_insert.mp hy with h | h
        · rw [h]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩
        · rw [Finset.mem_singleton.mp h]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hd⟩
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun x =>
        (if CellAdj x s then ‖g (x, insert s B') - holeMean g (insert s B')‖ ^ 2 else 0))
        fun x _ _ => by split_ifs <;> positivity
      rw [Finset.sum_pair hne] at this
      simpa only [adj.1, adj.2, ite_true] using this
    have hm : cellMean g B' s = holeMean g (insert s B') := rfl
    rw [hm]
    set A := holeMean g (insert s B')
    set U := g (up a s, insert s B')
    set V := g (dn a s, insert s B')
    have he : A - cellM g B' a s = ((A - U) + (A - V)) / 2 := by
      unfold cellM; simp only [U, V]; ring
    have hn : ‖A - cellM g B' a s‖ ≤ (‖U - A‖ + ‖V - A‖) / 2 := by
      rw [he, norm_div, norm_sub_rev U A, norm_sub_rev V A]
      simp only [Complex.norm_ofNat]
      linarith [norm_add_le (A - U) (A - V)]
    refine le_trans ?_ hpair
    have := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖U - A‖ - ‖V - A‖), sq_nonneg ‖U - A‖, sq_nonneg ‖V - A‖]
  refine (Finset.sum_le_sum fun B' _ => Finset.sum_le_sum fun s _ => h1 B' s).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ s : CellPt L₁ L₂, ∑ B' : Finset (CellPt L₁ L₂),
      (if s ∉ B' then F s (insert s B') else 0) =
      ∑ B : Finset (CellPt L₁ L₂), (if s ∈ B then F s B else 0) := fun s => by
    convert sum_insert_eq_sum_mem s fun B => F s B
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine le_of_eq ?_
  unfold varB
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (by ext; simp) fun s _ => rfl

/-- **The third term of Section 4.4.** -/
theorem cellM_dirs_le (hH : HolePaths) : ∃ C : ℝ, 0 < C ∧ ∀ (l L₁ L₂ : ℕ), CellSize l L₁ L₂ →
    ∀ b : ℕ, 1 ≤ b → ∀ g : LabelVertex L₁ L₂ → ℂ,
    ∑ B' : Finset (CellPt L₁ L₂), ∑ y, (if y ∉ isoBad b B' then
      ‖cellM g B' 1 y - cellM g B' 0 y‖ ^ 2 else 0) ≤ C * labelEdgeKin g := by
  obtain ⟨Ch, hCh, hhole⟩ := hH
  have hC0 : (0 : ℝ) < Ch := by exact_mod_cast hCh
  refine ⟨Ch * (((2 * (Ch + 1) + 1 : ℕ) : ℝ) * ((2 * (Ch + 1) + 1 : ℕ) : ℝ) * (3 * Ch)),
    by positivity, ?_⟩
  intro l L₁ L₂ hs b hb g
  choose P hP hPm using hhole l L₁ L₂ hs
  obtain ⟨R, hRd⟩ : ∃ R : CellPt L₁ L₂ → Finset (CellPt L₁ L₂) → Prop,
    R = fun y B' => y ∉ isoBad b B' := ⟨_, rfl⟩
  have hR : ∀ y B', R y B' → y ∉ B' ∧ Iso b B' y := by
    intro y B' h
    rw [hRd] at h
    simpa only [isoBad, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] using h
  have key : ∀ x x' : CellPt L₁ L₂ → CellPt L₁ L₂, (∀ y, cellDist y (x y) ≤ 1 ∧ cellDist y (x' y) ≤ 1) →
      (∀ y B', R y B' → x y ∉ insert y B' ∧ x' y ∉ insert y B') →
      ∑ y, (1 : ℝ) * ∑ B' : Finset (CellPt L₁ L₂), (if R y B' then
        ‖g (x' y, insert y B') - g (x y, insert y B')‖ ^ 2 else 0) ≤
      Ch * (((2 * (Ch + 1) + 1 : ℕ) : ℝ) * ((2 * (Ch + 1) + 1 : ℕ) : ℝ) * (3 * Ch)) *
        labelEdgeKin g := by
    intro x x' hd hx
    refine path_sum_le Finset.univ (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) R
      (fun y B' => (x y, insert y B')) (fun y B' => (x' y, insert y B'))
      (fun y B' => P (x y) (x' y) (insert y B')) (fun _ => 3 * Ch) (fun _ _ => by positivity)
      (fun y z => cellDist z y ≤ Ch + 1) Ch _ (fun y _ B' hB => ?_) (fun y _ e => ?_) (fun z => ?_) g
    · obtain ⟨h1, h2⟩ := hx y B' hB
      obtain ⟨p1, p2, p3, _⟩ := hP (x y) (x' y) _ h1 h2
      obtain ⟨d1, d2⟩ := hd y
      refine ⟨p1, ?_, fun u hu => ?_⟩
      · have h3 : cellDist (x y) (x' y) ≤ 2 := by
          have := cellDist_triangle (x y) y (x' y)
          rw [cellDist_comm (x y) y] at this
          omega
        have h4 : (pathEdges (P (x y) (x' y) (insert y B'))).length ≤ Ch * 3 :=
          p2.trans (Nat.mul_le_mul_left _ (by omega))
        have h5 : ((pathEdges (P (x y) (x' y) (insert y B'))).length : ℝ) ≤ ((Ch * 3 : ℕ) : ℝ) := by
          exact_mod_cast h4
        push_cast at h5; linarith
      · have n0 := nearSeg_co (p3 u hu) 0
        have n1 := nearSeg_co (p3 u hu) (1 - 0)
        rw [cellDist_co 0] at d1 d2 ⊢
        omega
    · refine le_trans (Finset.card_le_card_of_injOn (fun B' => insert y B') ?_ ?_)
        (hPm (x y) (x' y) e)
      · intro B' hB'
        obtain ⟨hr, he⟩ := (Finset.mem_filter.mp hB').2
        obtain ⟨h1, h2⟩ := hx y B' hr
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact ⟨h1, h2, he⟩
      · intro B₁ h₁ B₂ h₂ he
        have e1 := (hR y B₁ (Finset.mem_filter.mp h₁).2.1).1
        have e2 := (hR y B₂ (Finset.mem_filter.mp h₂).2.1).1
        have := congrArg (fun B => Finset.erase B y) he
        simpa [Finset.erase_insert e1, Finset.erase_insert e2] using this
    · have he : ∑ i : CellPt L₁ L₂, (if cellDist z i ≤ Ch + 1 then 1 * (3 * (Ch : ℝ)) else 0) =
          ((Finset.univ.filter fun p : CellPt L₁ L₂ => cellDist z p ≤ Ch + 1).card : ℝ) *
            (3 * Ch) := by
        rw [one_mul, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine (le_of_eq ?_).trans ((le_of_eq he).trans ?_)
      · exact Finset.sum_congr rfl fun i _ => by congr
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast card_cellBall_le z (Ch + 1)
  have hdu : ∀ (a : Fin 2) (y : CellPt L₁ L₂), cellDist y (up a y) ≤ 1 ∧ cellDist y (dn a y) ≤ 1 := by
    intro a y
    have h1 := co_up_near a a y
    have h2 := co_up' a y
    have h3 := co_dn' a y
    rw [cellDist_co a, cellDist_co a]
    omega
  have k1 := key (up 0) (up 1) (fun y => ⟨(hdu 0 y).1, (hdu 1 y).1⟩)
    (fun y B' h => ⟨(iso_nb hb (hR y B' h).2 0).1, (iso_nb hb (hR y B' h).2 1).1⟩)
  have k2 := key (dn 0) (dn 1) (fun y => ⟨(hdu 0 y).2, (hdu 1 y).2⟩)
    (fun y B' h => ⟨(iso_nb hb (hR y B' h).2 0).2, (iso_nb hb (hR y B' h).2 1).2⟩)
  simp only [one_mul] at k1 k2
  have hpt : ∀ y B', (if y ∉ isoBad b B' then ‖cellM g B' 1 y - cellM g B' 0 y‖ ^ 2 else 0) ≤
      (1 / 2) * (if R y B' then ‖g (up 1 y, insert y B') - g (up 0 y, insert y B')‖ ^ 2 else 0) +
      (1 / 2) * (if R y B' then ‖g (dn 1 y, insert y B') - g (dn 0 y, insert y B')‖ ^ 2 else 0) := by
    intro y B'
    by_cases h : y ∉ isoBad b B'
    · have hr : R y B' := by rw [hRd]; exact h
      rw [ite_eq_left h, ite_eq_left hr, ite_eq_left hr]
      set q1 := g (up 1 y, insert y B') - g (up 0 y, insert y B')
      set q2 := g (dn 1 y, insert y B') - g (dn 0 y, insert y B')
      have he : cellM g B' 1 y - cellM g B' 0 y = (q1 + q2) / 2 := by
        unfold cellM; simp only [q1, q2]; ring
      have hn : ‖(q1 + q2) / 2‖ ≤ (‖q1‖ + ‖q2‖) / 2 := by
        rw [norm_div]; simp only [Complex.norm_ofNat]; linarith [norm_add_le q1 q2]
      rw [he]
      refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
      nlinarith [sq_nonneg (‖q1‖ - ‖q2‖)]
    · have hr : ¬ R y B' := by rw [hRd]; exact h
      rw [ite_eq_right h, ite_eq_right hr, ite_eq_right hr]; simp
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun B' _ => hpt y B').trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

end SquareTJ.CrudeSinglet
