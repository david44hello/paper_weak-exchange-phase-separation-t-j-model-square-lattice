-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FillCount
import Mathlib

/-!
# Lines in a cell (`SquareTJ.Large31FillRun`)

`cell_run`: the line that begins at a site with the position `0` runs through its cell. `line_reindex`: a sum over the lines, at a fixed
number `y` of the reflected line, is a sum over the sites with the position `fold d y`. `fold_fiber`: a site of the line is met by
the reflection at most 18 times below `16 d`. These are the last tools for `GapSum`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardPlane WeakExchange.Flex
open scoped BigOperators

variable [Mesh] {L : ℕ} [NeZero L]

lemma cell_run {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (a : Fin 2) (s : T2 L) (hs : cellPos l v a s = 0) :
    ∀ p, p < lenS l v a s → cellIdx l v (Ln.stp a s p) = cellIdx l v s ∧ cellPos l v a (Ln.stp a s p) = p := by
  intro p
  induction p with
  | zero => intro _; rw [Ln.stp_zero]; exact ⟨rfl, hs⟩
  | succ p ih =>
    intro hp
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [Ln.stp_succ]
    rcases cell_step l hl hL v a (Ln.stp a s p) with ⟨c1, c2⟩ | ⟨-, c2, -⟩
    · exact ⟨c1.symm.trans h1, by rw [c2, h2]⟩
    · rw [h1, h2] at c2
      unfold lenS at hp
      omega

lemma onLine_cell {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (a : Fin 2) (s : T2 L) (hs : cellPos l v a s = 0) (y : ℕ) :
    cellIdx l v (onLine l v a s y) = cellIdx l v s ∧ cellPos l v a (onLine l v a s y) = fold (lenS l v a s) y := by
  have hd : 1 ≤ lenS l v a s := hl.trans (lenCell_bounds l L a.val _ hl (by omega)).1
  exact cell_run hl hL v a s hs _ (fold_lt hd y)

open Classical in
/-- The sum over the lines at the number `y` is at most the sum over the sites whose position is `fold d y`. -/
theorem line_reindex {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (a : Fin 2) (y : ℕ) (H : T2 L → ℝ) (hH : ∀ z, 0 ≤ H z) :
    ∑ s : T2 L, (if cellPos l v a s = 0 then H (onLine l v a s y) else 0) ≤
      ∑ z : T2 L, if fold (lenS l v a z) y = cellPos l v a z then H z else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hinj : Set.InjOn (fun s => onLine l v a s y) (Finset.univ.filter fun s : T2 L => cellPos l v a s = 0) := by
    intro s hs s' hs' h
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hs')).2
    have e1 := (onLine_cell hl hL v a s h1 y).1
    have e2 := (onLine_cell hl hL v a s' h2 y).1
    beta_reduce at h
    rw [h, e2] at e1
    have e3 : lenS l v a s = lenS l v a s' := by unfold lenS; rw [e1]
    unfold onLine Ln.stp at h
    rw [e3] at h
    exact add_right_cancel h
  rw [← Finset.sum_image (g := fun s => onLine l v a s y) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => hH z
  intro z hz
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨e1, e2⟩ := onLine_cell hl hL v a s (Finset.mem_filter.1 hs).2 y
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  have e3 : lenS l v a (onLine l v a s y) = lenS l v a s := by unfold lenS; rw [e1]
  rw [e3, e2]

omit [Mesh] in
/-- Below `16 d` every site of the line is met at most 18 times. -/
theorem fold_fiber {d : ℕ} (hd : 1 ≤ d) (t : ℕ) (X : Finset ℕ) (hX : ∀ x ∈ X, x < 16 * d) :
    (X.filter fun x => fold d x = t).card ≤ 18 := by
  classical
  have h : (X.filter fun x => fold d x = t).card ≤ (Finset.range 9 ×ˢ (Finset.univ : Finset Bool)).card := by
    refine Finset.card_le_card_of_injOn (fun x => (x / (2 * d), decide (x % (2 * d) < d))) ?_ ?_
    · intro x hx
      have h1 := hX x (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
      refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_univ _⟩)
      exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    · intro x hx x' hx' h
      have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hx')).2
      have e1 : x / (2 * d) = x' / (2 * d) := congrArg Prod.fst h
      have e2 : decide (x % (2 * d) < d) = decide (x' % (2 * d) < d) := congrArg Prod.snd h
      have e3 : x % (2 * d) < d ↔ x' % (2 * d) < d := by simpa using e2
      have m1 := Nat.mod_lt x (show 0 < 2 * d by omega)
      have m2 := Nat.mod_lt x' (show 0 < 2 * d by omega)
      have e4 : x % (2 * d) = x' % (2 * d) := by
        unfold fold at h1 h2
        by_cases hc : x % (2 * d) < d
        · rw [ite_eq_left hc] at h1
          rw [ite_eq_left (e3.1 hc)] at h2
          omega
        · rw [ite_eq_right hc] at h1
          rw [ite_eq_right fun h' => hc (e3.2 h')] at h2
          omega
      rw [← Nat.div_add_mod x (2 * d), ← Nat.div_add_mod x' (2 * d), e1, e4]
  simpa using h

end SquareTJ.Large31
