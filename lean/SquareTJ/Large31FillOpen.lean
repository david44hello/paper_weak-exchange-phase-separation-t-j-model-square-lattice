-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FillPairs
public import SquareTJ.Large31LineGeo
public import SquareTJ.Large31JumpDefs
import Mathlib

/-!
# Equation (3.8) on the torus: reflection, and the open statements (`SquareTJ.Large31FillOpen`)

A line in a cell with `d` sites is continued by reflections (`fold`). The reflection does not increase distances (`fold_dist`), so the
pairs in `jump_majorant` stay pairs of sites of one cell with a distance of at most `2^{m+1}`.

`GapSum` and `FlipGapSum` are the two statements that are still open for equation (3.8). They are definitions. A `def … : Prop`
proves nothing. `GapSum` follows from `Fill.jump_majorant` and `gap_mean_weight` with a count of the ends. `FlipGapSum` follows in the
same way with `flip_gap_mean` in addition.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open MeasureTheory
open scoped BigOperators

/-- The reflection of the natural numbers into `{0, …, d - 1}`. -/
def fold (d p : ℕ) : ℕ := if p % (2 * d) < d then p % (2 * d) else 2 * d - 1 - p % (2 * d)

lemma fold_lt {d : ℕ} (hd : 1 ≤ d) (p : ℕ) : fold d p < d := by
  have h := Nat.mod_lt p (show 0 < 2 * d by omega)
  unfold fold
  split_ifs <;> omega

lemma fold_of_lt {d p : ℕ} (hp : p < d) : fold d p = p := by
  unfold fold
  rw [Nat.mod_eq_of_lt (by omega), ite_eq_left hp]

lemma fold_step {d : ℕ} (hd : 1 ≤ d) (p : ℕ) : |(fold d (p + 1) : ℤ) - fold d p| ≤ 1 := by
  have h := Nat.mod_lt p (show 0 < 2 * d by omega)
  have h1 : (p + 1) % (2 * d) = if p % (2 * d) + 1 = 2 * d then 0 else p % (2 * d) + 1 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 2 * d by omega)]
    split_ifs with hc
    · rw [hc, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  unfold fold
  rw [h1, abs_le]
  split_ifs <;> omega

/-- The reflection does not increase distances. -/
lemma fold_dist {d : ℕ} (hd : 1 ≤ d) (x y : ℕ) : |(fold d x : ℤ) - fold d y| ≤ |(x : ℤ) - y| := by
  have key : ∀ n p : ℕ, |(fold d (p + n) : ℤ) - fold d p| ≤ n := by
    intro n p
    induction n with
    | zero => simp
    | succ n ih =>
      have h := fold_step hd (p + n)
      have e : (fold d (p + (n + 1)) : ℤ) - fold d p =
          ((fold d (p + n + 1) : ℤ) - fold d (p + n)) + ((fold d (p + n) : ℤ) - fold d p) := by
        rw [← add_assoc]; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      push_cast
      linarith
  rcases le_total y x with h | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    refine (key n y).trans (le_of_eq ?_)
    push_cast
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [abs_sub_comm, abs_sub_comm (x : ℤ)]
    refine (key n x).trans (le_of_eq ?_)
    push_cast
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]

section Lines
variable [Mesh] {L : ℕ} [NeZero L]

/-- The number of the sites in the direction `a` of the cell of `s`. -/
def lenS (l : ℕ) (v : T2 L) (a : Fin 2) (s : T2 L) : ℕ := lenCell l L a.val (cellIdx l v s a).val

/-- The site with the number `p` on the reflected line that begins at `s`. -/
def onLine (l : ℕ) (v : T2 L) (a : Fin 2) (s : T2 L) (p : ℕ) : T2 L := Ln.stp a s (fold (lenS l v a s) p)

open Classical in
/-- The bad sites of the reflected line, up to the number `2^K`. -/
def lineBad (l : ℕ) (v : T2 L) (a : Fin 2) (K : ℕ) (bad : T2 L → Prop) (s : T2 L) : Finset ℕ :=
  (Finset.range (2 ^ K)).filter fun p => bad (onLine l v a s p)

open Classical in
/-- The jumps of the filled function on all good lines of all cells, each square divided by the length of its block. A line is counted
if at most the part `2^{K-3}` of its sites is bad. -/
def jumpTotal (l : ℕ) (v : T2 L) (a : Fin 2) (K : ℕ) (bad : T2 L → Prop) (U : T2 L → ℂ) : ℝ :=
  ∑ s : T2 L, if cellPos l v a s = 0 ∧ 4 * (lineBad l v a K bad s).card ≤ 2 ^ (K - 1) then
    ∑ i ∈ Fill.jset (lineBad l v a K bad s) K (fun p => U (onLine l v a s p)) (lenS l v a s - 1),
      ‖Fill.fill (lineBad l v a K bad s) K (fun p => U (onLine l v a s p)) (i + 1) -
        Fill.fill (lineBad l v a K bad s) K (fun p => U (onLine l v a s p)) i‖ ^ 2 / 2 ^ Fill.jlev (lineBad l v a K bad s) K i
    else 0

end Lines

/-- **Step 1, proved: `gapSum` in Large31FillInt.** Equation (3.8) for the free part, in the mean over the translations. `bad` may be any condition on the label and
the site that holds at all flipped sites. -/
def GapSum : Prop := ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l K : ℕ) (a : Fin 2) (f : Fam L)
    (bad : T2 L → Finset (T2 L) → (T2 L → Finset (T2 L)) → T2 L → Prop),
    5 ≤ l → C * l ≤ L → 4 * l ≤ 2 ^ K → 2 ^ K ≤ 16 * l → (∀ Y, IsHoleFamily Y (f Y)) →
    (∀ v Y (ω : T2 L → Label (T2 L)) x, Flipped l v ω x → bad v Y (fun I => (ω I).2) x) →
    (∀ v Y, Integrable (fun ω => jumpTotal l v a K (bad v Y fun I => (ω I).2) (amplAt l v Y (f Y) ω)) (allMeasure _ _)) ∧
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∫ ω, jumpTotal l v a K (bad v Y fun I => (ω I).2) (amplAt l v Y (f Y) ω) ∂allMeasure _ _ ≤
      (L : ℝ) ^ 2 * (C * (K : ℝ) ^ 2 * kinG f)

/-- **Open (step 2).** The same for the mean amplitude `m^a_B(y)` with a flipped spin at `y`. Here the sites that are not bad are not
flipped, and their neighbours in the direction `a` lie in the same cell, are not flipped and carry no hole of `Y`. -/
def FlipGapSum : Prop := ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l K : ℕ) (a : Fin 2) (f : Fam L)
    (bad : T2 L → Finset (T2 L) → (T2 L → Finset (T2 L)) → T2 L → Prop),
    5 ≤ l → C * l ≤ L → 4 * l ≤ 2 ^ K → 2 ^ K ≤ 16 * l → (∀ Y, IsHoleFamily Y (f Y)) →
    (∀ v Y (ω : T2 L → Label (T2 L)) x, ¬bad v Y (fun I => (ω I).2) x → Isolated 1 l v Y ω x ∧ ¬Flipped l v ω x) →
    (∀ v Y, Integrable (fun ω => jumpTotal l v a K (bad v Y fun I => (ω I).2) (meanM l v Y (f Y) ω a)) (allMeasure _ _)) ∧
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∫ ω, jumpTotal l v a K (bad v Y fun I => (ω I).2) (meanM l v Y (f Y) ω a) ∂allMeasure _ _ ≤
      (L : ℝ) ^ 2 * (C * (K : ℝ) ^ 2 * kinG f)

section Use
variable [Mesh] {L : ℕ} [NeZero L]

open Classical in
/-- **Equation (3.8) for one label**, from the bound for `jumpTotal`: on every good line the square of the sum of all jumps is at most
`16 |N|` times the part of this line in `jumpTotal`. -/
theorem line_jumps_le (l : ℕ) (v : T2 L) (a : Fin 2) (K : ℕ) (bad : T2 L → Prop) (U : T2 L → ℂ) {B : ℝ}
    (hB : ∀ s, ((lineBad l v a K bad s).card : ℝ) ≤ B ∨ ¬4 * (lineBad l v a K bad s).card ≤ 2 ^ (K - 1)) :
    ∑ s : T2 L, (if cellPos l v a s = 0 ∧ 4 * (lineBad l v a K bad s).card ≤ 2 ^ (K - 1) then
      (∑ i ∈ Fill.jset (lineBad l v a K bad s) K (fun p => U (onLine l v a s p)) (lenS l v a s - 1),
        ‖Fill.fill (lineBad l v a K bad s) K (fun p => U (onLine l v a s p)) (i + 1) -
          Fill.fill (lineBad l v a K bad s) K (fun p => U (onLine l v a s p)) i‖) ^ 2 else 0) ≤
      16 * B * jumpTotal l v a K bad U := by
  unfold jumpTotal
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases h : cellPos l v a s = 0 ∧ 4 * (lineBad l v a K bad s).card ≤ 2 ^ (K - 1)
  · rw [ite_eq_left h, ite_eq_left h]
    refine (Fill.fill_jumps _ _).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => by positivity))
    have hb := (hB s).resolve_right (not_not.2 h.2)
    linarith
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

end Use

end SquareTJ.Large31
