-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FillOpen
import Mathlib

/-!
# How often a site has a given position in its cell (`SquareTJ.Large31FillCount`)

`count_pos` is the count of the translations that is needed for `GapSum`. The position may depend on the number of the cell, because the
reflection on a line depends on the length of the cell. `end_weight` is the resulting bound for the weight of the ends: the
sum over the pairs `(i, y)` with a number of at most `n` pairs gives at most `n L² / l`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardPlane WeakExchange.Flex
open scoped BigOperators

variable [Mesh] {L : ℕ} [NeZero L]

/-- For at most the fraction `1 / l` of the translations the site `z` has the position `T n` in its cell with the number `n`. -/
theorem count_pos {l : ℕ} (hl : 1 ≤ l) (hL : l ≤ L) (a : Fin 2) (z : T2 L) (T : ℕ → ℕ) :
    l * (Finset.univ.filter fun v : T2 L => cellPos l v a z = T (cellIdx l v z a).val).card ≤ L ^ 2 := by
  classical
  set S := Finset.univ.filter fun v : T2 L => cellPos l v a z = T (cellIdx l v z a).val with hS
  have hcard : S.card ≤ num l L * L := by
    have h1 : S.card ≤ (Finset.range (num l L) ×ˢ (Finset.univ : Finset (ZMod L))).card := by
      refine Finset.card_le_card_of_injOn (fun v => ((cellIdx l v z a).val, v (a + 1))) ?_ ?_
      · intro v _
        exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 (cellIdx_val_lt l hl hL v z a), Finset.mem_univ _⟩)
      · intro v hv v' hv' h
        have hv1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
        have hv2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hv')).2
        have e1 : (cellIdx l v z a).val = (cellIdx l v' z a).val := congrArg Prod.fst h
        have e2 : v (a + 1) = v' (a + 1) := congrArg Prod.snd h
        have g : ∀ w : T2 L, leftEnd l L a.val (cellIdx l w z a).val ≤ (z a - w a).val := fun w =>
          ((Mesh.idx_iff l L a.val _ (z a - w a).val hl hL (cellIdx_val_lt l hl hL w z a) (ZMod.val_lt _)).1
            (idx_val l hl hL w z a).symm).1
        have g1 := g v
        have g2 := g v'
        unfold cellPos at hv1 hv2
        rw [← e1] at hv2 g2
        have e3 : (z a - v a).val = (z a - v' a).val := by omega
        have e4 : v a = v' a := sub_right_injective (ZMod.val_injective L e3)
        funext j
        by_cases hj : j = a
        · rw [hj]; exact e4
        · have : j = a + 1 := by fin_cases a <;> fin_cases j <;> simp_all
          rw [this]; exact e2
    rwa [Finset.card_product, Finset.card_range, Finset.card_univ, ZMod.card] at h1
  calc l * S.card ≤ l * (num l L * L) := Nat.mul_le_mul_left l hcard
    _ = (num l L * l) * L := by ring
    _ ≤ L * L := Nat.mul_le_mul_right L (Mesh.size l L)
    _ = L ^ 2 := by ring

open Classical in
/-- **The weight of the ends.** For a finite set `P` of pairs `(i, y)` the number of the pairs whose site `y` on the reflected line lies at
`z` has at most the sum `|P| L² / l` over the translations. -/
theorem end_weight {l : ℕ} (hl : 1 ≤ l) (hL : l ≤ L) (a : Fin 2) (P : Finset (ℕ × ℕ)) (z : T2 L) :
    ∑ v : T2 L, ((P.filter fun p => fold (lenS l v a z) p.2 = cellPos l v a z).card : ℝ) ≤ P.card / l * (L : ℝ) ^ 2 := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have h1 : ∀ v : T2 L, ((P.filter fun p => fold (lenS l v a z) p.2 = cellPos l v a z).card : ℝ) =
      ∑ p ∈ P, if fold (lenS l v a z) p.2 = cellPos l v a z then (1 : ℝ) else 0 := fun v => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ p ∈ P, ∑ v : T2 L, (if fold (lenS l v a z) p.2 = cellPos l v a z then (1 : ℝ) else 0) ≤ (L : ℝ) ^ 2 / l := by
    intro p _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, le_div_iff₀ hl0]
    have h3 := count_pos hl hL a z fun n => fold (lenCell l L a.val n) p.2
    have e : (Finset.univ.filter fun v : T2 L => fold (lenS l v a z) p.2 = cellPos l v a z) =
        Finset.univ.filter fun v : T2 L => cellPos l v a z = fold (lenCell l L a.val (cellIdx l v z a).val) p.2 :=
      Finset.filter_congr fun v _ => eq_comm
    rw [e, mul_comm]
    exact_mod_cast h3
  refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

end SquareTJ.Large31
