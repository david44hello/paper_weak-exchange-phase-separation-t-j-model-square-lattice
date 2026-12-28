-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletSparseKer
import Mathlib

/-!
# A flipped spin crosses the gaps of a line (`SquareTJ.CrudeSinglet.ker_sum_le`)

`HolePaths` and `MovePaths` give the paths. The sum over all sets `B'`, all lines and all pairs of
places in the fixed family is at most `C (K + 1) ^ 2` times the energy of the edges.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open SquareTJ.SingletsInside SquareTJ.SingletsMove SquareTJ.SingletsSmallSet
open scoped BigOperators Classical

variable {L₁ L₂ : ℕ}

lemma co_sA {K : ℕ} (a : Fin 2) (hK : 2 ^ K ≤ 2 * side L₁ L₂ a) {i : LineIdx L₁ L₂}
    (hi : i ∈ idxs L₁ L₂ K a) :
    co a (sA a i) = foldN (side L₁ L₂ a) i.2.1 ∧ co a (sB a i) = foldN (side L₁ L₂ a) i.2.2 ∧
      co (1 - a) (sA a i) = co (1 - a) i.1 ∧ co (1 - a) (sB a i) = co (1 - a) i.1 := by
  have hS : 0 < side L₁ L₂ a := lt_of_le_of_lt (Nat.zero_le _) (co_lt a i.1)
  obtain ⟨hv, hv'⟩ := Finset.mem_product.mp (Finset.mem_product.mp hi).2
  exact ⟨co_onL a _ (foldN_lt hS (lt_of_lt_of_le (Finset.mem_range.mp hv) hK)),
    co_onL a _ (foldN_lt hS (lt_of_lt_of_le (Finset.mem_range.mp hv') hK)),
    co_onL' a _ _, co_onL' a _ _⟩

lemma dist_near {K : ℕ} (a : Fin 2) (hK : 2 ^ K ≤ 2 * side L₁ L₂ a) {i : LineIdx L₁ L₂}
    (hi : i ∈ idxs L₁ L₂ K a) {x x' : CellPt L₁ L₂} (hx : nearL a 1 i x) (hx' : nearL a 1 i x') :
    (cellDist x x' : ℝ) ≤ 2 + |(i.2.1 : ℝ) - i.2.2| := by
  obtain ⟨h1, h2, _, _⟩ := co_sA a hK hi
  obtain ⟨hv, hv'⟩ := Finset.mem_product.mp (Finset.mem_product.mp hi).2
  have hd := foldN_dist (S := side L₁ L₂ a) (lt_of_lt_of_le (Finset.mem_range.mp hv) hK)
    (lt_of_lt_of_le (Finset.mem_range.mp hv') hK)
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hx
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hx'
  rw [h1, h2] at a3 a4 b3 b4
  have h : cellDist x x' ≤ 2 + Int.natAbs ((i.2.1 : ℤ) - i.2.2) := by
    rw [cellDist_co a]; omega
  have hc : ((Int.natAbs ((i.2.1 : ℤ) - i.2.2) : ℕ) : ℝ) = |(i.2.1 : ℝ) - i.2.2| := by
    rw [Nat.cast_natAbs]; push_cast; rfl
  calc (cellDist x x' : ℝ) ≤ ((2 + Int.natAbs ((i.2.1 : ℤ) - i.2.2) : ℕ) : ℝ) := by exact_mod_cast h
    _ = _ := by push_cast [hc]; rw [← hc]

lemma nearL_of_seg {a : Fin 2} {C : ℕ} {i : LineIdx L₁ L₂} {x x' z : CellPt L₁ L₂}
    (hx : nearL a 1 i x) (hx' : nearL a 1 i x') (h : NearSeg (C : ℝ) x x' z) :
    nearL a (C + 1) i z := by
  have h1 := nearSeg_co h a
  have h2 := nearSeg_co h (1 - a)
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hx
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hx'
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

lemma ker_hole (hH : HolePaths) : ∃ C : ℝ, 0 < C ∧ ∀ (l L₁ L₂ : ℕ), CellSize l L₁ L₂ →
    ∀ (K : ℕ) (a : Fin 2), 2 ^ K ≤ 2 * side L₁ L₂ a → ∀ x x' t : LineIdx L₁ L₂ → CellPt L₁ L₂,
    (∀ i ∈ idxs L₁ L₂ K a, nearL a 1 i (x i) ∧ nearL a 1 i (x' i)) →
    ∀ R : LineIdx L₁ L₂ → Finset (CellPt L₁ L₂) → Prop,
    (∀ i ∈ idxs L₁ L₂ K a, ∀ B', R i B' →
      x i ∉ insert (t i) B' ∧ x' i ∉ insert (t i) B' ∧ t i ∉ B') →
    ∀ g : LabelVertex L₁ L₂ → ℂ,
    ∑ i ∈ idxs L₁ L₂ K a, kw K i.2.1 i.2.2 * ∑ B' : Finset (CellPt L₁ L₂),
      (if R i B' then ‖g (x' i, insert (t i) B') - g (x i, insert (t i) B')‖ ^ 2 else 0) ≤
      C * ((K : ℝ) + 1) ^ 2 * labelEdgeKin g := by
  obtain ⟨Ch, hCh, hhole⟩ := hH
  have hC0 : (0 : ℝ) < Ch := by exact_mod_cast hCh
  refine ⟨Ch * ((2 * ((Ch + 1 : ℕ) : ℝ) + 1) * (3 * Ch * (2 * (2 * ((Ch + 1 : ℕ) : ℝ) + 9)))),
    by positivity, ?_⟩
  intro l L₁ L₂ hs K a hK x x' t hx R hR g
  choose P hP hPm using hhole l L₁ L₂ hs
  have h := path_sum_le (idxs L₁ L₂ K a) (fun i => kw K i.2.1 i.2.2) (fun i _ => kw_nonneg _ _ _) R
    (fun i B' => (x i, insert (t i) B')) (fun i B' => (x' i, insert (t i) B'))
    (fun i B' => P (x i) (x' i) (insert (t i) B'))
    (fun i => 3 * Ch * (1 + |(i.2.1 : ℝ) - i.2.2|)) (fun i _ => by positivity)
    (fun i z => nearL a (Ch + 1) i z) Ch
    ((2 * ((Ch + 1 : ℕ) : ℝ) + 1) *
      (3 * Ch * (2 * ((2 * ((Ch + 1 : ℕ) : ℝ) + 9) * ((K : ℝ) + 1) ^ 2))))
    (fun i hi B' hB => ?_) (fun i hi e => ?_)
    (fun z => idx_near_le a hK (Ch + 1) (by positivity) z) g
  · refine h.trans (le_of_eq ?_); ring
  · obtain ⟨h1, h2, h3⟩ := hR i hi B' hB
    obtain ⟨p1, p2, p3, _⟩ := hP (x i) (x' i) _ h1 h2
    obtain ⟨n1, n2⟩ := hx i hi
    refine ⟨p1, ?_, fun u hu => nearL_of_seg n1 n2 (p3 u hu)⟩
    have hd := dist_near a hK hi n1 n2
    have hl : ((pathEdges (P (x i) (x' i) (insert (t i) B'))).length : ℝ) ≤
        Ch * (1 + (cellDist (x i) (x' i) : ℝ)) := by exact_mod_cast p2
    have h0 := abs_nonneg ((i.2.1 : ℝ) - i.2.2)
    nlinarith
  · refine le_trans (Finset.card_le_card_of_injOn (fun B' => insert (t i) B') ?_ ?_)
      (hPm (x i) (x' i) e)
    · intro B' hB'
      obtain ⟨hr, he⟩ := (Finset.mem_filter.mp hB').2
      obtain ⟨h1, h2, _⟩ := hR i hi B' hr
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨h1, h2, he⟩
    · intro B₁ h₁ B₂ h₂ he
      have e1 := (hR i hi B₁ (Finset.mem_filter.mp h₁).2.1).2.2
      have e2 := (hR i hi B₂ (Finset.mem_filter.mp h₂).2.1).2.2
      have := congrArg (fun B => Finset.erase B (t i)) he
      simpa [Finset.erase_insert e1, Finset.erase_insert e2] using this

lemma ker_move (hM : MovePaths) : ∃ C : ℝ, 0 < C ∧ ∀ (l L₁ L₂ : ℕ), CellSize l L₁ L₂ →
    ∀ (K : ℕ) (a : Fin 2), 2 ^ K ≤ 2 * side L₁ L₂ a → ∀ x s s' : LineIdx L₁ L₂ → CellPt L₁ L₂,
    (∀ i ∈ idxs L₁ L₂ K a, nearL a 1 i (x i) ∧ nearL a 1 i (s i) ∧ nearL a 1 i (s' i)) →
    ∀ R : LineIdx L₁ L₂ → Finset (CellPt L₁ L₂) → Prop,
    (∀ i ∈ idxs L₁ L₂ K a, ∀ B', R i B' →
      (x i ≠ s i ∧ x i ≠ s' i ∧ s i ≠ s' i) ∧ x i ∉ B' ∧ s i ∉ B' ∧ s' i ∉ B') →
    ∀ g : LabelVertex L₁ L₂ → ℂ,
    ∑ i ∈ idxs L₁ L₂ K a, kw K i.2.1 i.2.2 * ∑ B' : Finset (CellPt L₁ L₂),
      (if R i B' then ‖g (x i, insert (s' i) B') - g (x i, insert (s i) B')‖ ^ 2 else 0) ≤
      C * ((K : ℝ) + 1) ^ 2 * labelEdgeKin g := by
  obtain ⟨Ch, hCh, hmove⟩ := hM
  have hC0 : (0 : ℝ) < Ch := by exact_mod_cast hCh
  refine ⟨Ch * ((2 * ((Ch + 1 : ℕ) : ℝ) + 1) * (5 * Ch * (2 * (2 * ((Ch + 1 : ℕ) : ℝ) + 9)))),
    by positivity, ?_⟩
  intro l L₁ L₂ hs K a hK x s s' hx R hR g
  have hex : ∀ x s s' : CellPt L₁ L₂, ∃ P : Finset (CellPt L₁ L₂) → List (LabelVertex L₁ L₂),
      (x ≠ s ∧ x ≠ s' ∧ s ≠ s') →
      (∀ B', x ∉ B' → s ∉ B' → s' ∉ B' →
        IsLabelPath (x, insert s B') (x, insert s' B') (P B') ∧
        (pathEdges (P B')).length ≤ Ch * (1 + cellDist x s' + cellDist s' s) ∧
        (∀ v ∈ P B', NearSeg (Ch : ℝ) x s' v.1 ∨ NearSeg (Ch : ℝ) s' s v.1) ∧
        (∀ v ∈ P B', ∀ b ∈ B', ∃ w ∈ insert v.1 v.2, cellDist b w ≤ Ch)) ∧
      ∀ e, (Finset.univ.filter fun B' =>
        x ∉ B' ∧ s ∉ B' ∧ s' ∉ B' ∧ e ∈ pathEdges (P B')).card ≤ Ch := by
    intro x s s'
    by_cases h : x ≠ s ∧ x ≠ s' ∧ s ≠ s'
    · obtain ⟨P, hP⟩ := hmove l L₁ L₂ hs x s s' h.1 h.2.1 h.2.2
      exact ⟨P, fun _ => hP⟩
    · exact ⟨fun _ => [], fun h' => absurd h' h⟩
  choose P hP using hex
  have h := path_sum_le (idxs L₁ L₂ K a) (fun i => kw K i.2.1 i.2.2) (fun i _ => kw_nonneg _ _ _) R
    (fun i B' => (x i, insert (s i) B')) (fun i B' => (x i, insert (s' i) B'))
    (fun i B' => P (x i) (s i) (s' i) B')
    (fun i => 5 * Ch * (1 + |(i.2.1 : ℝ) - i.2.2|)) (fun i _ => by positivity)
    (fun i z => nearL a (Ch + 1) i z) Ch
    ((2 * ((Ch + 1 : ℕ) : ℝ) + 1) *
      (5 * Ch * (2 * ((2 * ((Ch + 1 : ℕ) : ℝ) + 9) * ((K : ℝ) + 1) ^ 2))))
    (fun i hi B' hB => ?_) (fun i hi e => ?_)
    (fun z => idx_near_le a hK (Ch + 1) (by positivity) z) g
  · refine h.trans (le_of_eq ?_); ring
  · obtain ⟨hne, h1, h2, h3⟩ := hR i hi B' hB
    obtain ⟨p1, p2, p3, _⟩ := (hP (x i) (s i) (s' i) hne).1 _ h1 h2 h3
    obtain ⟨n1, n2, n3⟩ := hx i hi
    refine ⟨p1, ?_, fun u hu => ?_⟩
    · have hd := dist_near a hK hi n1 n3
      have hd' := dist_near a hK hi n3 n2
      have hl : ((pathEdges (P (x i) (s i) (s' i) B')).length : ℝ) ≤
          Ch * (1 + (cellDist (x i) (s' i) : ℝ) + (cellDist (s' i) (s i) : ℝ)) := by
        exact_mod_cast p2
      have h0 := abs_nonneg ((i.2.1 : ℝ) - i.2.2)
      nlinarith
    · rcases p3 u hu with h | h
      · exact nearL_of_seg n1 n3 h
      · exact nearL_of_seg n3 n2 h
  · by_cases hne : x i ≠ s i ∧ x i ≠ s' i ∧ s i ≠ s' i
    · refine le_trans (Finset.card_le_card fun B' hB' => ?_) ((hP (x i) (s i) (s' i) hne).2 e)
      obtain ⟨hr, he⟩ := (Finset.mem_filter.mp hB').2
      obtain ⟨_, h1, h2, h3⟩ := hR i hi B' hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h1, h2, h3, he⟩
    · rw [Finset.filter_eq_empty_iff.mpr fun B' _ hB' => hne (hR i hi B' hB'.1).1]
      simp

/-- The sites that are flipped or not isolated. -/
def isoBad (b : ℕ) (B' : Finset (CellPt L₁ L₂)) : Finset (CellPt L₁ L₂) :=
  Finset.univ.filter fun y => y ∈ B' ∨ ¬ Iso b B' y

/-- The bad places on the folded line through `c`. -/
def lineBad (K : ℕ) (a : Fin 2) (M : Finset (CellPt L₁ L₂)) (c : CellPt L₁ L₂) : Finset ℕ :=
  (Finset.range (2 ^ K)).filter fun u => onL a c (foldN (side L₁ L₂ a) u) ∈ M

/-- The function `m^a` on the folded line through `c`. -/
def lineFun (g : LabelVertex L₁ L₂ → ℂ) (B' : Finset (CellPt L₁ L₂)) (a : Fin 2)
    (c : CellPt L₁ L₂) (u : ℕ) : ℂ := cellM g B' a (onL a c (foldN (side L₁ L₂ a) u))

lemma co_up_near (a a' : Fin 2) (s : CellPt L₁ L₂) :
    co a (up a' s) ≤ co a s + 1 ∧ co a s ≤ co a (up a' s) + 1 ∧
      co a (dn a' s) ≤ co a s + 1 ∧ co a s ≤ co a (dn a' s) + 1 := by
  have h1 := s.1.isLt
  have h2 := s.2.isLt
  fin_cases a <;> fin_cases a' <;> simp [co, up, dn] <;> omega

lemma iso_nb {b : ℕ} (hb : 1 ≤ b) {B' : Finset (CellPt L₁ L₂)} {s : CellPt L₁ L₂}
    (hs : Iso b B' s) (a' : Fin 2) :
    up a' s ∉ insert s B' ∧ dn a' s ∉ insert s B' := by
  have hc := iso_co hs a'
  have hu := co_up a' s
  have hd := co_dn a' s
  have hu' := co_up' a' s
  have hd' := co_dn' a' s
  have key : ∀ y, co a' y ≠ co a' s → cellDist s y ≤ 1 → y ∉ insert s B' := by
    intro y hne hdist hy
    have hys : y ≠ s := fun h => hne (by rw [h])
    rcases Finset.mem_insert.mp hy with h | h
    · exact hys h
    · have := hs.2.2.2.2 y h hys; omega
  constructor
  · refine key _ (by omega) ?_
    rw [cellDist_co a']; omega
  · refine key _ (by omega) ?_
    rw [cellDist_co a']; omega

lemma nearL_nb {K : ℕ} (a : Fin 2) (hK : 2 ^ K ≤ 2 * side L₁ L₂ a) {i : LineIdx L₁ L₂}
    (hi : i ∈ idxs L₁ L₂ K a) (a' : Fin 2) :
    (nearL a 1 i (sA a i) ∧ nearL a 1 i (up a' (sA a i)) ∧ nearL a 1 i (dn a' (sA a i))) ∧
      nearL a 1 i (sB a i) ∧ nearL a 1 i (up a' (sB a i)) ∧ nearL a 1 i (dn a' (sB a i)) := by
  obtain ⟨_, _, h3, h4⟩ := co_sA a hK hi
  have a1 := co_up_near a a' (sA a i)
  have a2 := co_up_near (1 - a) a' (sA a i)
  have b1 := co_up_near a a' (sB a i)
  have b2 := co_up_near (1 - a) a' (sB a i)
  unfold nearL
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega

/-- The comparison of `m^a` at two isolated places, through a neighbour beside the line. -/
lemma cellM_sub_le (g : LabelVertex L₁ L₂ → ℂ) (B' : Finset (CellPt L₁ L₂)) (a : Fin 2)
    (s s' p p' : CellPt L₁ L₂) :
    ‖cellM g B' a s - cellM g B' a s'‖ ^ 2 ≤
      2 * ‖g (up a s, insert s B') - g (p, insert s B')‖ ^ 2 +
      2 * ‖g (dn a s, insert s B') - g (p, insert s B')‖ ^ 2 +
      4 * ‖g (p, insert s' B') - g (p, insert s B')‖ ^ 2 +
      4 * ‖g (p', insert s' B') - g (p, insert s' B')‖ ^ 2 +
      2 * ‖g (up a s', insert s' B') - g (p', insert s' B')‖ ^ 2 +
      2 * ‖g (dn a s', insert s' B') - g (p', insert s' B')‖ ^ 2 := by
  set q1 := g (up a s, insert s B') - g (p, insert s B')
  set q2 := g (dn a s, insert s B') - g (p, insert s B')
  set q3 := g (p, insert s' B') - g (p, insert s B')
  set q4 := g (p', insert s' B') - g (p, insert s' B')
  set q5 := g (up a s', insert s' B') - g (p', insert s' B')
  set q6 := g (dn a s', insert s' B') - g (p', insert s' B')
  have he : cellM g B' a s - cellM g B' a s' = (q1 + q2) / 2 - q3 - q4 - (q5 + q6) / 2 := by
    unfold cellM; simp only [q1, q2, q3, q4, q5, q6]; ring
  rw [he]
  have hn : ‖(q1 + q2) / 2 - q3 - q4 - (q5 + q6) / 2‖ ≤
      (‖q1‖ + ‖q2‖) / 2 + ‖q3‖ + ‖q4‖ + (‖q5‖ + ‖q6‖) / 2 := by
    have h1 : ‖(q1 + q2) / 2‖ ≤ (‖q1‖ + ‖q2‖) / 2 := by
      rw [norm_div]; simp only [Complex.norm_ofNat]; linarith [norm_add_le q1 q2]
    have h2 : ‖(q5 + q6) / 2‖ ≤ (‖q5‖ + ‖q6‖) / 2 := by
      rw [norm_div]; simp only [Complex.norm_ofNat]; linarith [norm_add_le q5 q6]
    linarith [norm_sub_le ((q1 + q2) / 2 - q3 - q4) ((q5 + q6) / 2),
      norm_sub_le ((q1 + q2) / 2 - q3) q4, norm_sub_le ((q1 + q2) / 2) q3]
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  nlinarith [sq_nonneg (‖q1‖ - ‖q2‖), sq_nonneg (‖q5‖ - ‖q6‖),
    sq_nonneg ((‖q1‖ + ‖q2‖) / 2 - ‖q3‖), sq_nonneg ((‖q1‖ + ‖q2‖) / 2 - ‖q4‖),
    sq_nonneg ((‖q1‖ + ‖q2‖) / 2 - (‖q5‖ + ‖q6‖) / 2), sq_nonneg (‖q3‖ - ‖q4‖),
    sq_nonneg (‖q3‖ - (‖q5‖ + ‖q6‖) / 2), sq_nonneg (‖q4‖ - (‖q5‖ + ‖q6‖) / 2)]

lemma six_sum_le {ι : Type*} (I : Finset ι) (f T1 T2 T3 T4 T5 T6 : ι → ℝ)
    (h : ∀ i ∈ I, f i ≤ 2 * T1 i + 2 * T2 i + 4 * T3 i + 4 * T4 i + 2 * T5 i + 2 * T6 i)
    {A B : ℝ} (e1 : ∑ i ∈ I, T1 i ≤ A) (e2 : ∑ i ∈ I, T2 i ≤ A) (e3 : ∑ i ∈ I, T3 i ≤ B)
    (e4 : ∑ i ∈ I, T4 i ≤ A) (e5 : ∑ i ∈ I, T5 i ≤ A) (e6 : ∑ i ∈ I, T6 i ≤ A) :
    ∑ i ∈ I, f i ≤ 12 * A + 4 * B := by
  refine (Finset.sum_le_sum h).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- **The gaps of all lines.** -/
theorem ker_sum_le (hH : HolePaths) (hM : MovePaths) : ∃ C : ℝ, 0 < C ∧ ∀ (l L₁ L₂ : ℕ),
    CellSize l L₁ L₂ → ∀ (b K : ℕ) (a : Fin 2), 1 ≤ b → 2 ^ K ≤ 2 * side L₁ L₂ a →
    ∀ g : LabelVertex L₁ L₂ → ℂ,
    ∑ B' : Finset (CellPt L₁ L₂), ∑ c ∈ base L₁ L₂ a,
      kerSum K (goodDiff (lineBad K a (isoBad b B') c) (lineFun g B' a c)) ≤
      C * ((K : ℝ) + 1) ^ 2 * labelEdgeKin g := by
  obtain ⟨C₁, hC₁, h1⟩ := ker_hole hH
  obtain ⟨C₂, hC₂, h2⟩ := ker_move hM
  refine ⟨12 * C₁ + 4 * C₂, by positivity, ?_⟩
  intro l L₁ L₂ hs b K a hb hK g
  let I := idxs L₁ L₂ K a
  obtain ⟨G, hGd⟩ : ∃ G : LineIdx L₁ L₂ → Finset (CellPt L₁ L₂) → Prop, G = fun i B' =>
    sA a i ∉ isoBad b B' ∧ sB a i ∉ isoBad b B' := ⟨_, rfl⟩
  obtain ⟨G3, hG3⟩ : ∃ G3 : LineIdx L₁ L₂ → Finset (CellPt L₁ L₂) → Prop, G3 = fun i B' =>
    G i B' ∧ sA a i ≠ sB a i := ⟨_, rfl⟩
  let pA : LineIdx L₁ L₂ → CellPt L₁ L₂ := fun i => up (1 - a) (sA a i)
  let pB : LineIdx L₁ L₂ → CellPt L₁ L₂ := fun i => up (1 - a) (sB a i)
  have hG : ∀ i B', G i B' → (sA a i ∉ B' ∧ Iso b B' (sA a i)) ∧ sB a i ∉ B' ∧ Iso b B' (sB a i) := by
    intro i B' h
    simp only [hGd, isoBad, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at h
    exact h
  -- the six families of paths
  have hpAB : ∀ i ∈ I, ∀ B', G i B' → pA i ∉ insert (sB a i) B' := by
    intro i hi B' h
    obtain ⟨⟨_, i1⟩, _, _⟩ := hG i B' h
    have hn := (iso_nb hb i1 (1 - a)).1
    obtain ⟨_, _, h3, h4⟩ := co_sA a hK hi
    have hc := iso_co i1 (1 - a)
    have hu := co_up (1 - a) (sA a i)
    intro hmem
    rcases Finset.mem_insert.mp hmem with he | he
    · have := congrArg (co (1 - a)) he
      simp only [pA] at this
      omega
    · exact hn (Finset.mem_insert_of_mem he)
  have e1 := h1 l L₁ L₂ hs K a hK pA (fun i => up a (sA a i)) (sA a)
    (fun i hi => ⟨(nearL_nb a hK hi (1 - a)).1.2.1, (nearL_nb a hK hi a).1.2.1⟩) G
    (fun i hi B' h => ⟨(iso_nb hb (hG i B' h).1.2 (1 - a)).1, (iso_nb hb (hG i B' h).1.2 a).1,
      (hG i B' h).1.1⟩) g
  have e2 := h1 l L₁ L₂ hs K a hK pA (fun i => dn a (sA a i)) (sA a)
    (fun i hi => ⟨(nearL_nb a hK hi (1 - a)).1.2.1, (nearL_nb a hK hi a).1.2.2⟩) G
    (fun i hi B' h => ⟨(iso_nb hb (hG i B' h).1.2 (1 - a)).1, (iso_nb hb (hG i B' h).1.2 a).2,
      (hG i B' h).1.1⟩) g
  have e3 := h2 l L₁ L₂ hs K a hK pA (sA a) (sB a)
    (fun i hi => ⟨(nearL_nb a hK hi (1 - a)).1.2.1, (nearL_nb a hK hi a).1.1,
      (nearL_nb a hK hi a).2.1⟩) G3
    (fun i hi B' h' => have h : G i B' ∧ sA a i ≠ sB a i := by rw [hG3] at h'; exact h'
      ⟨⟨fun he => (iso_nb hb (hG i B' h.1).1.2 (1 - a)).1
        (Finset.mem_insert.mpr (Or.inl he)),
      fun he => hpAB i hi B' h.1 (Finset.mem_insert.mpr (Or.inl he)), h.2⟩,
      fun he => hpAB i hi B' h.1 (Finset.mem_insert_of_mem he), (hG i B' h.1).1.1,
      (hG i B' h.1).2.1⟩) g
  have e4 := h1 l L₁ L₂ hs K a hK pA pB (sB a)
    (fun i hi => ⟨(nearL_nb a hK hi (1 - a)).1.2.1, (nearL_nb a hK hi (1 - a)).2.2.1⟩) G
    (fun i hi B' h => ⟨hpAB i hi B' h, (iso_nb hb (hG i B' h).2.2 (1 - a)).1,
      (hG i B' h).2.1⟩) g
  have e5 := h1 l L₁ L₂ hs K a hK pB (fun i => up a (sB a i)) (sB a)
    (fun i hi => ⟨(nearL_nb a hK hi (1 - a)).2.2.1, (nearL_nb a hK hi a).2.2.1⟩) G
    (fun i hi B' h => ⟨(iso_nb hb (hG i B' h).2.2 (1 - a)).1, (iso_nb hb (hG i B' h).2.2 a).1,
      (hG i B' h).2.1⟩) g
  have e6 := h1 l L₁ L₂ hs K a hK pB (fun i => dn a (sB a i)) (sB a)
    (fun i hi => ⟨(nearL_nb a hK hi (1 - a)).2.2.1, (nearL_nb a hK hi a).2.2.2⟩) G
    (fun i hi B' h => ⟨(iso_nb hb (hG i B' h).2.2 (1 - a)).1, (iso_nb hb (hG i B' h).2.2 a).2,
      (hG i B' h).2.1⟩) g
  have hswap : ∑ B' : Finset (CellPt L₁ L₂), ∑ c ∈ base L₁ L₂ a,
      kerSum K (goodDiff (lineBad K a (isoBad b B') c) (lineFun g B' a c)) =
      ∑ i ∈ I, kw K i.2.1 i.2.2 * ∑ B' : Finset (CellPt L₁ L₂),
        (if G i B' then ‖cellM g B' a (sA a i) - cellM g B' a (sB a i)‖ ^ 2 else 0) := by
    have hB : ∀ B' : Finset (CellPt L₁ L₂), ∑ c ∈ base L₁ L₂ a,
        kerSum K (goodDiff (lineBad K a (isoBad b B') c) (lineFun g B' a c)) =
        ∑ i ∈ I, kw K i.2.1 i.2.2 *
          (if G i B' then ‖cellM g B' a (sA a i) - cellM g B' a (sB a i)‖ ^ 2 else 0) := by
      intro B'
      simp only [I, idxs]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [kerSum_eq]
      refine Finset.sum_congr rfl fun q hq => ?_
      obtain ⟨hv, hv'⟩ := Finset.mem_product.mp hq
      congr 1
      have hiff : (q.1 ∉ lineBad K a (isoBad b B') c ∧ q.2 ∉ lineBad K a (isoBad b B') c) ↔
          G (c, q) B' := by
        simp only [lineBad, Finset.mem_filter, hv, hv', true_and, hGd, sA, sB]
      unfold goodDiff
      by_cases hg : G (c, q) B'
      · rw [ite_eq_left (hiff.mpr hg), ite_eq_left hg]; rfl
      · rw [ite_eq_right (mt hiff.mp hg), ite_eq_right hg]
    simp_rw [hB]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [hswap]
  have hone : ∀ i B', (if G i B' then ‖cellM g B' a (sA a i) - cellM g B' a (sB a i)‖ ^ 2 else 0) ≤
      2 * (if G i B' then
          ‖g (up a (sA a i), insert (sA a i) B') - g (pA i, insert (sA a i) B')‖ ^ 2 else 0) +
      2 * (if G i B' then
          ‖g (dn a (sA a i), insert (sA a i) B') - g (pA i, insert (sA a i) B')‖ ^ 2 else 0) +
      4 * (if G3 i B' then
          ‖g (pA i, insert (sB a i) B') - g (pA i, insert (sA a i) B')‖ ^ 2 else 0) +
      4 * (if G i B' then
          ‖g (pB i, insert (sB a i) B') - g (pA i, insert (sB a i) B')‖ ^ 2 else 0) +
      2 * (if G i B' then
          ‖g (up a (sB a i), insert (sB a i) B') - g (pB i, insert (sB a i) B')‖ ^ 2 else 0) +
      2 * (if G i B' then
          ‖g (dn a (sB a i), insert (sB a i) B') - g (pB i, insert (sB a i) B')‖ ^ 2 else 0) := by
    intro i B'
    by_cases hg : G i B'
    · by_cases hne : sA a i = sB a i
      · refine le_trans (le_of_eq (b := (0 : ℝ)) ?_) (by positivity)
        rw [ite_eq_left hg, hne, sub_self, norm_zero]; norm_num
      · have := cellM_sub_le g B' a (sA a i) (sB a i) (pA i) (pB i)
        have hg3 : G3 i B' := by rw [hG3]; exact ⟨hg, hne⟩
        simpa only [hg, hg3, ite_true] using this
    · have hg3 : ¬ G3 i B' := by rw [hG3]; exact fun h => hg h.1
      simp only [hg, hg3, ite_false, mul_zero, add_zero, le_refl]
  have hpt : ∀ i ∈ I, kw K i.2.1 i.2.2 * ∑ B' : Finset (CellPt L₁ L₂),
      (if G i B' then ‖cellM g B' a (sA a i) - cellM g B' a (sB a i)‖ ^ 2 else 0) ≤
      2 * (kw K i.2.1 i.2.2 * ∑ B' : Finset (CellPt L₁ L₂), (if G i B' then
          ‖g (up a (sA a i), insert (sA a i) B') - g (pA i, insert (sA a i) B')‖ ^ 2 else 0)) +
      2 * (kw K i.2.1 i.2.2 * ∑ B' : Finset (CellPt L₁ L₂), (if G i B' then
          ‖g (dn a (sA a i), insert (sA a i) B') - g (pA i, insert (sA a i) B')‖ ^ 2 else 0)) +
      4 * (kw K i.2.1 i.2.2 * ∑ B' : Finset (CellPt L₁ L₂), (if G3 i B' then
          ‖g (pA i, insert (sB a i) B') - g (pA i, insert (sA a i) B')‖ ^ 2 else 0)) +
      4 * (kw K i.2.1 i.2.2 * ∑ B' : Finset (CellPt L₁ L₂), (if G i B' then
          ‖g (pB i, insert (sB a i) B') - g (pA i, insert (sB a i) B')‖ ^ 2 else 0)) +
      2 * (kw K i.2.1 i.2.2 * ∑ B' : Finset (CellPt L₁ L₂), (if G i B' then
          ‖g (up a (sB a i), insert (sB a i) B') - g (pB i, insert (sB a i) B')‖ ^ 2 else 0)) +
      2 * (kw K i.2.1 i.2.2 * ∑ B' : Finset (CellPt L₁ L₂), (if G i B' then
          ‖g (dn a (sB a i), insert (sB a i) B') - g (pB i, insert (sB a i) B')‖ ^ 2 else 0)) := by
    intro i _
    have key := mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      fun (B' : Finset (CellPt L₁ L₂)) (_ : B' ∈ Finset.univ) => hone i B') (kw_nonneg K i.2.1 i.2.2)
    refine key.trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  exact (six_sum_le I _ _ _ _ _ _ _ hpt e1 e2 e3 e4 e5 e6).trans (le_of_eq (by ring))

end SquareTJ.CrudeSinglet
