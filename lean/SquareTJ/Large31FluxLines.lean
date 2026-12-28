-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31WallDefs
public import SquareTJ.Large31FillSum
import Mathlib

/-!
# Line combinatorics, `badFlip1`, and dyadic fill estimates (`SquareTJ.Large31FluxLines`)

Provides the deterministic line-level ingredients for Step 4 (`end_jump_bound`):
- `badFlip1` (which implies `Isolated 1 ∧ ¬Flipped` for `FlipGapSum`, and `Isolated b ∧ ¬Flipped`
  on interior sites `[2*b+1, lenA - 2*b - 2]` of `transGood` lines in `RegCell` cells).
- `FluxGoodLine` and `fluxLines`: subset of `goodLines` with `ϑ₁ = min ϑ₀ (1/32)`, ensuring both
  `4 * |lineBad badFlip1| ≤ 2^(K-1)` and cell-coverage `≥ 3/4`.
- `fluxLines_card_bound`: Markov count of omitted lines in any `RegCell (8*b+4)` cell.
- `heavy_count_le`, `heavy_fill_sq_sum_le`, `endpoint_fill_diff_le`: deterministic dyadic fill bounds.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
  card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open Finset
open scoped BigOperators Classical

/-! ### Deterministic dyadic fill lemmas -/

section FillLemmas

/-- At most `4 * N.card` positions in `range (2 ^ K)` lie in a heavy block (`1 ≤ hv N K p`). -/
lemma heavy_count_le (N : Finset ℕ) (K : ℕ) :
    ((range (2 ^ K)).filter fun p => 1 ≤ Fill.hv N K p).card ≤ 4 * N.card := by
  set H := (range (2 ^ K)).filter fun p => 1 ≤ Fill.hv N K p with hH
  have hreal : (H.card : ℝ) ≤ 4 * (N.card : ℝ) := by
    have h1 : ∀ p ∈ H, (1 : ℝ) ≤ 4 * ∑ x ∈ N,
        if x / 2 ^ (Fill.hv N K p - 1) = p / 2 ^ (Fill.hv N K p - 1) then
          ((2 : ℝ) ^ (Fill.hv N K p - 1))⁻¹
        else 0 := by
      intro p hp
      have hpos : 1 ≤ Fill.hv N K p := (mem_filter.mp hp).2
      have hhv := Fill.hv_heavy hpos
      unfold Fill.Heavy Fill.badIn at hhv
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hpow : (0 : ℝ) < (2 : ℝ) ^ (Fill.hv N K p - 1) := by positivity
      have hlt : (2 : ℝ) ^ (Fill.hv N K p - 1) <
          4 * ((N.filter fun x => x / 2 ^ (Fill.hv N K p - 1) = p / 2 ^ (Fill.hv N K p - 1)).card : ℝ) := by
        exact_mod_cast hhv
      calc (1 : ℝ) = (2 : ℝ) ^ (Fill.hv N K p - 1) * ((2 : ℝ) ^ (Fill.hv N K p - 1))⁻¹ :=
            (mul_inv_cancel₀ hpow.ne').symm
        _ ≤ 4 * ((N.filter fun x => x / 2 ^ (Fill.hv N K p - 1) = p / 2 ^ (Fill.hv N K p - 1)).card : ℝ) *
              ((2 : ℝ) ^ (Fill.hv N K p - 1))⁻¹ :=
            mul_le_mul_of_nonneg_right hlt.le (by positivity)
        _ = _ := by ring
    have h2 := sum_le_sum h1
    rw [sum_const, nsmul_eq_mul, mul_one, ← mul_sum, sum_comm] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have h3 : ∀ x ∈ N, ∑ p ∈ H,
        (if x / 2 ^ (Fill.hv N K p - 1) = p / 2 ^ (Fill.hv N K p - 1) then
          ((2 : ℝ) ^ (Fill.hv N K p - 1))⁻¹
        else 0) ≤ 1 := by
      intro x _
      rw [← sum_filter]
      set S := H.filter fun p => x / 2 ^ (Fill.hv N K p - 1) = p / 2 ^ (Fill.hv N K p - 1) with hS
      rcases S.eq_empty_or_nonempty with hE | ⟨p₀, hp₀⟩
      · rw [hE, sum_empty]; norm_num
      have hpos₀ : 1 ≤ Fill.hv N K p₀ := (mem_filter.mp (mem_filter.mp hp₀).1).2
      have hdiv₀ : x / 2 ^ (Fill.hv N K p₀ - 1) = p₀ / 2 ^ (Fill.hv N K p₀ - 1) := (mem_filter.mp hp₀).2
      have hx_hv : Fill.hv N K x = Fill.hv N K p₀ := Fill.hv_congr hpos₀ hdiv₀
      have hconst : ∀ p ∈ S, Fill.hv N K p = Fill.hv N K x ∧
          p / 2 ^ (Fill.hv N K x - 1) = x / 2 ^ (Fill.hv N K x - 1) := by
        intro p hp
        have hp_pos : 1 ≤ Fill.hv N K p := (mem_filter.mp (mem_filter.mp hp).1).2
        have hp_div : x / 2 ^ (Fill.hv N K p - 1) = p / 2 ^ (Fill.hv N K p - 1) := (mem_filter.mp hp).2
        have heq : Fill.hv N K x = Fill.hv N K p := Fill.hv_congr hp_pos hp_div
        exact ⟨heq.symm, by rw [heq]; exact hp_div.symm⟩
      have hsub : S ⊆ Ico (2 ^ (Fill.hv N K x - 1) * (x / 2 ^ (Fill.hv N K x - 1)))
          (2 ^ (Fill.hv N K x - 1) * (x / 2 ^ (Fill.hv N K x - 1)) + 2 ^ (Fill.hv N K x - 1)) := by
        intro p hp
        exact Fill.mem_block.mpr (hconst p hp).2
      have hScard : S.card ≤ 2 ^ (Fill.hv N K x - 1) := by
        have := card_le_card hsub
        rwa [Nat.card_Ico, Nat.add_sub_cancel_left] at this
      calc ∑ p ∈ S, ((2 : ℝ) ^ (Fill.hv N K p - 1))⁻¹
          = ∑ _p ∈ S, ((2 : ℝ) ^ (Fill.hv N K x - 1))⁻¹ :=
            sum_congr rfl fun p hp => by rw [(hconst p hp).1]
        _ = (S.card : ℝ) * ((2 : ℝ) ^ (Fill.hv N K x - 1))⁻¹ := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ((2 ^ (Fill.hv N K x - 1) : ℕ) : ℝ) * ((2 : ℝ) ^ (Fill.hv N K x - 1))⁻¹ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) (by positivity)
        _ = 1 := by push_cast; exact mul_inv_cancel₀ (by positivity)
    refine (sum_le_sum h3).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hreal

/-- Sum of `‖Fill.fill N K u p‖²` over all heavy positions `p ∈ range (2 ^ K)` is at most
`2 * K` times the sum of `‖u q‖²` over good positions `q ∈ range (2 ^ K) \ N`. -/
lemma heavy_fill_sq_sum_le (N : Finset ℕ) (K : ℕ) (hK : 1 ≤ K)
    (hN : 4 * N.card ≤ 2 ^ (K - 1)) (u : ℕ → ℂ) :
    ∑ p ∈ (range (2 ^ K)).filter (fun p => 1 ≤ Fill.hv N K p), ‖Fill.fill N K u p‖ ^ 2 ≤
      2 * (K : ℝ) * ∑ q ∈ (range (2 ^ K)).filter (fun q => q ∉ N), ‖u q‖ ^ 2 := by
  set H := (range (2 ^ K)).filter (fun p => 1 ≤ Fill.hv N K p) with hH
  set G := (range (2 ^ K)).filter (fun q => q ∉ N) with hG
  have hterm : ∀ p ∈ H, ‖Fill.fill N K u p‖ ^ 2 ≤
      2 * ((2 : ℝ) ^ Fill.hv N K p)⁻¹ *
        ∑ q ∈ Fill.goodIn N (Fill.hv N K p) p, ‖u q‖ ^ 2 := by
    intro p _
    set S := Fill.goodIn N (Fill.hv N K p) p with hS
    have hcard_nat : 3 * 2 ^ Fill.hv N K p ≤ 4 * S.card :=
      Fill.goodIn_card (Fill.not_heavy hK hN p)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Fill.hv N K p := by positivity
    have hSpos : 0 < S.card := by
      have : 0 < 2 ^ Fill.hv N K p := by positivity
      omega
    have hSr : (0 : ℝ) < S.card := by exact_mod_cast hSpos
    have hinv : (S.card : ℝ)⁻¹ ≤ 2 * ((2 : ℝ) ^ Fill.hv N K p)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hSr]
      have hcard_r : 3 * (2 : ℝ) ^ Fill.hv N K p ≤ 4 * (S.card : ℝ) := by exact_mod_cast hcard_nat
      have : (2 : ℝ) ^ Fill.hv N K p ≤ 2 * (S.card : ℝ) := by linarith
      calc (1 : ℝ) = ((2 : ℝ) ^ Fill.hv N K p)⁻¹ * (2 : ℝ) ^ Fill.hv N K p := (inv_mul_cancel₀ hpow_pos.ne').symm
        _ ≤ ((2 : ℝ) ^ Fill.hv N K p)⁻¹ * (2 * (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 2 * ((2 : ℝ) ^ Fill.hv N K p)⁻¹ * (S.card : ℝ) := by ring
    unfold Fill.fill
    rw [← hS, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    have hcs : ‖∑ x ∈ S, u x‖ ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, ‖u x‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
    calc ((S.card : ℝ)⁻¹) ^ 2 * ‖∑ x ∈ S, u x‖ ^ 2
        ≤ ((S.card : ℝ)⁻¹) ^ 2 * ((S.card : ℝ) * ∑ x ∈ S, ‖u x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖u x‖ ^ 2 := by field_simp
      _ ≤ 2 * ((2 : ℝ) ^ Fill.hv N K p)⁻¹ * ∑ x ∈ S, ‖u x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hinv (sum_nonneg fun _ _ => sq_nonneg _)
  have hgood_sub : ∀ p ∈ H, Fill.goodIn N (Fill.hv N K p) p ⊆ G := by
    intro p hp q hq
    have hp_lt : p < 2 ^ K := mem_range.mp (mem_filter.mp hp).1
    obtain ⟨hdiv, hqN⟩ := Fill.mem_goodIn.mp hq
    have hdivK := Fill.block_mono hdiv (Fill.hv_le p)
    rw [Nat.div_eq_of_lt hp_lt] at hdivK
    have hq_lt : q < 2 ^ K := (Nat.div_eq_zero_iff.mp hdivK).resolve_left (by positivity)
    exact mem_filter.mpr ⟨mem_range.mpr hq_lt, hqN⟩
  calc ∑ p ∈ H, ‖Fill.fill N K u p‖ ^ 2
      ≤ ∑ p ∈ H, ∑ k ∈ Icc 1 K,
          if Fill.hv N K p = k then
            2 * ((2 : ℝ) ^ k)⁻¹ * ∑ q ∈ G, if q / 2 ^ k = p / 2 ^ k then ‖u q‖ ^ 2 else 0
          else 0 := by
        refine sum_le_sum fun p hp => ?_
        have hk_mem : Fill.hv N K p ∈ Icc 1 K :=
          mem_Icc.mpr ⟨(mem_filter.mp hp).2, Fill.hv_le p⟩
        rw [sum_ite_eq (Icc 1 K) (Fill.hv N K p), ite_eq_left hk_mem]
        refine (hterm p hp).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun _ _ _ => sq_nonneg _
        exact mem_filter.mpr ⟨hgood_sub p hp hq, (Fill.mem_goodIn.mp hq).1⟩
    _ = ∑ k ∈ Icc 1 K, 2 * ((2 : ℝ) ^ k)⁻¹ *
          ∑ q ∈ G, (∑ p ∈ H, if Fill.hv N K p = k ∧ q / 2 ^ k = p / 2 ^ k then (1 : ℝ) else 0) * ‖u q‖ ^ 2 := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        have h1 : ∀ p ∈ H, (if Fill.hv N K p = k then
            2 * ((2 : ℝ) ^ k)⁻¹ * ∑ q ∈ G, if q / 2 ^ k = p / 2 ^ k then ‖u q‖ ^ 2 else 0 else 0) =
            2 * ((2 : ℝ) ^ k)⁻¹ * ∑ q ∈ G,
              (if Fill.hv N K p = k ∧ q / 2 ^ k = p / 2 ^ k then (1 : ℝ) else 0) * ‖u q‖ ^ 2 := by
          intro p _
          by_cases hk : Fill.hv N K p = k
          · rw [ite_eq_left hk]
            congr 1
            refine sum_congr rfl fun q _ => by by_cases hd : q / 2 ^ k = p / 2 ^ k <;> simp [hk, hd]
          · rw [ite_eq_right hk]
            simp [hk]
        rw [sum_congr rfl h1, ← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun q _ => (sum_mul _ _ _).symm
    _ ≤ ∑ k ∈ Icc 1 K, 2 * ((2 : ℝ) ^ k)⁻¹ * ∑ q ∈ G, ((2 : ℝ) ^ k) * ‖u q‖ ^ 2 := by
        refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => ?_) (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        have hsub : (H.filter fun p => Fill.hv N K p = k ∧ q / 2 ^ k = p / 2 ^ k) ⊆
            Ico (2 ^ k * (q / 2 ^ k)) (2 ^ k * (q / 2 ^ k) + 2 ^ k) := by
          intro p hp
          exact Fill.mem_block.mpr (mem_filter.mp hp).2.2.symm
        have hcard := card_le_card hsub
        rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hcard
        exact_mod_cast hcard
    _ = ∑ _k ∈ Icc 1 K, 2 * ∑ q ∈ G, ‖u q‖ ^ 2 := by
        refine sum_congr rfl fun k _ => ?_
        rw [← mul_sum]
        have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp
    _ = 2 * (K : ℝ) * ∑ q ∈ G, ‖u q‖ ^ 2 := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
        ring

/-- Deterministic endpoint discrepancy: if `p ∉ N` and `|N| ≤ B`, then `‖Fill.fill N K u p - u p‖²`
is bounded by the sum over levels `1 ≤ k ≤ K` with `2 ^ k ≤ 8 * B` of the average squared
difference over `goodIn N k p`. -/
lemma endpoint_fill_diff_le (N : Finset ℕ) (K : ℕ) (hK : 1 ≤ K)
    (hN : 4 * N.card ≤ 2 ^ (K - 1)) (u : ℕ → ℂ) (p : ℕ) (B : ℝ)
    (hNB : (N.card : ℝ) ≤ B) :
    ‖Fill.fill N K u p - u p‖ ^ 2 ≤
      ∑ k ∈ (Icc 1 K).filter (fun k => ((2 ^ k : ℕ) : ℝ) ≤ 8 * B),
        2 * ((2 : ℝ) ^ k)⁻¹ * ∑ q ∈ Fill.goodIn N k p, ‖u q - u p‖ ^ 2 := by
  have hnn : ∀ k, 0 ≤ 2 * ((2 : ℝ) ^ k)⁻¹ * ∑ q ∈ Fill.goodIn N k p, ‖u q - u p‖ ^ 2 :=
    fun k => mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  by_cases h0 : Fill.hv N K p = 0
  · rw [(Fill.fill_regular hK hN u h0).2, sub_self, norm_zero, zero_pow two_ne_zero]
    exact sum_nonneg fun k _ => hnn k
  have hpos : 1 ≤ Fill.hv N K p := by omega
  have hhv := Fill.hv_heavy hpos
  unfold Fill.Heavy at hhv
  have hbad_le : (Fill.badIn N (Fill.hv N K p - 1) p).card ≤ N.card := card_filter_le _ _
  have h2k : ((2 ^ Fill.hv N K p : ℕ) : ℝ) ≤ 8 * B := by
    have hnat : 2 ^ Fill.hv N K p ≤ 8 * N.card := by
      have : 2 ^ Fill.hv N K p = 2 * 2 ^ (Fill.hv N K p - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      omega
    have hr : ((2 ^ Fill.hv N K p : ℕ) : ℝ) ≤ 8 * (N.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hk_mem : Fill.hv N K p ∈ (Icc 1 K).filter (fun k => ((2 ^ k : ℕ) : ℝ) ≤ 8 * B) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, Fill.hv_le p⟩, h2k⟩
  refine le_trans ?_ (single_le_sum (fun k _ => hnn k) hk_mem)
  set S := Fill.goodIn N (Fill.hv N K p) p with hS
  have hcard_nat : 3 * 2 ^ Fill.hv N K p ≤ 4 * S.card :=
    Fill.goodIn_card (Fill.not_heavy hK hN p)
  have hSpos : 0 < S.card := by
    have : 0 < 2 ^ Fill.hv N K p := by positivity
    omega
  have hSr : (0 : ℝ) < S.card := by exact_mod_cast hSpos
  have hSc : (S.card : ℂ) ≠ 0 := by exact_mod_cast hSr.ne'
  have heq : Fill.fill N K u p - u p = ((S.card : ℂ))⁻¹ * ∑ q ∈ S, (u q - u p) := by
    unfold Fill.fill
    rw [← hS, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sub]
    field_simp
  rw [heq, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  have hcs : ‖∑ q ∈ S, (u q - u p)‖ ^ 2 ≤ (S.card : ℝ) * ∑ q ∈ S, ‖u q - u p‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Fill.hv N K p := by positivity
  have hinv : (S.card : ℝ)⁻¹ ≤ 2 * ((2 : ℝ) ^ Fill.hv N K p)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hSr]
    have hcard_r : 3 * (2 : ℝ) ^ Fill.hv N K p ≤ 4 * (S.card : ℝ) := by exact_mod_cast hcard_nat
    calc (1 : ℝ) = ((2 : ℝ) ^ Fill.hv N K p)⁻¹ * (2 : ℝ) ^ Fill.hv N K p := (inv_mul_cancel₀ hpow_pos.ne').symm
      _ ≤ ((2 : ℝ) ^ Fill.hv N K p)⁻¹ * (2 * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * ((2 : ℝ) ^ Fill.hv N K p)⁻¹ * (S.card : ℝ) := by ring
  calc ((S.card : ℝ)⁻¹) ^ 2 * ‖∑ q ∈ S, (u q - u p)‖ ^ 2
      ≤ ((S.card : ℝ)⁻¹) ^ 2 * ((S.card : ℝ) * ∑ q ∈ S, ‖u q - u p‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (S.card : ℝ)⁻¹ * ∑ q ∈ S, ‖u q - u p‖ ^ 2 := by field_simp
    _ ≤ 2 * ((2 : ℝ) ^ Fill.hv N K p)⁻¹ * ∑ q ∈ S, ‖u q - u p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hinv (sum_nonneg fun _ _ => sq_nonneg _)

end FillLemmas

/-! ### Torus coordinate & `Near` helpers -/

section TorusLines

variable [Mesh] {L : ℕ} [NeZero L]

omit [Mesh] [NeZero L] in
lemma fin2_eq_or_sub (a j : Fin 2) : j = a ∨ j = 1 - a := by
  fin_cases a <;> fin_cases j <;> decide

omit [Mesh] [NeZero L] in
lemma fin2_sub_ne (a : Fin 2) : 1 - a ≠ a := by
  fin_cases a <;> decide

omit [Mesh] [NeZero L] in
lemma near_symm {r : ℕ} {x y : T2 L} (h : Near r x y) : Near r y x := by
  obtain ⟨u, hu, rfl⟩ := h
  refine ⟨fun j => -u j, fun j => by simpa using hu j, ?_⟩
  funext j
  simp

omit [Mesh] [NeZero L] in
lemma near_mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {x y : T2 L} (h : Near r₁ x y) : Near r₂ x y := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u, fun j => (hu j).trans (by exact_mod_cast hr), rfl⟩

/-- If `x` has distance `≥ r` from all walls of its cell, every `z` with `Near r x z` lies in the same cell. -/
lemma cellIdx_eq_of_near_interior {l r : ℕ} (hl : 1 ≤ l) (hL : l ≤ L) {v x z : T2 L}
    (hmargin : ∀ j : Fin 2, r ≤ cellPos l v j x ∧ cellPos l v j x + r < lenS l v j x)
    (hnear : Near r x z) : cellIdx l v z = cellIdx l v x := by
  obtain ⟨u, hu, rfl⟩ := hnear
  have hI : ValidCell l (cellIdx l v x) := valid_cellIdx l hl hL v x
  rw [ValidCell.cellIdx_eq_iff l hl v _ _ hI]
  intro j
  have hcoords := (ValidCell.cellIdx_eq_iff l hl v x _ hI).mp rfl j
  have hpos := hmargin j
  unfold cellPos lenS at hpos
  have hend := Mesh.end_le l L j.val (cellIdx l v x j).val (hI j)
  have hu_le : -(r : ℤ) ≤ u j ∧ u j ≤ r := abs_le.mp (hu j)
  have hnat_nonneg : 0 ≤ ((x j - v j).val : ℤ) + u j := by omega
  set m : ℕ := (((x j - v j).val : ℤ) + u j).toNat with hm
  have hm_eq : (m : ℤ) = ((x j - v j).val : ℤ) + u j := Int.toNat_of_nonneg hnat_nonneg
  have hm_bounds : leftEnd l L j.val (cellIdx l v x j).val ≤ m ∧
      m < leftEnd l L j.val (cellIdx l v x j).val + lenCell l L j.val (cellIdx l v x j).val := by
    omega
  have hm_lt : m < L := by omega
  have hval : ((x j + (u j : ZMod L)) - v j).val = m := by
    have hsub : (x j + (u j : ZMod L)) - v j = (m : ZMod L) := by
      have : ((m : ℤ) : ZMod L) = ((x j - v j).val : ZMod L) + (u j : ZMod L) := by
        rw [hm_eq]; push_cast; rfl
      rw [ZMod.natCast_zmod_val] at this
      simpa only [Int.cast_natCast, add_sub_right_comm] using this.symm
    rw [hsub, ZMod.val_natCast_of_lt hm_lt]
  change leftEnd l L j.val (cellIdx l v x j).val ≤ (x j + (u j : ZMod L) - v j).val ∧
    (x j + (u j : ZMod L) - v j).val < leftEnd l L j.val (cellIdx l v x j).val + lenCell l L j.val (cellIdx l v x j).val
  rw [hval]
  exact hm_bounds

/-- For two sites in the same cell with `Near r y x` and `2 * l + r < L`, their `cellPos` differ by at most `r`. -/
lemma cellPos_sub_le_of_near {l r : ℕ} (hl : 1 ≤ l) (hL : 2 * l + r < L) {v x y : T2 L}
    (hc : cellIdx l v y = cellIdx l v x) (hnear : Near r y x) (j : Fin 2) :
    |(cellPos l v j x : ℤ) - (cellPos l v j y : ℤ)| ≤ r := by
  obtain ⟨u, hu, rfl⟩ := hnear
  have hI : ValidCell l (cellIdx l v y) := valid_cellIdx l hl (by omega) v y
  have hy := (ValidCell.cellIdx_eq_iff l hl v y _ hI).mp rfl j
  have hx := (ValidCell.cellIdx_eq_iff l hl v _ _ hI).mp hc.symm j
  have hlen := (Mesh.bound l L j.val (cellIdx l v y j).val hl (by omega)).2
  set a : ℕ := (y j - v j).val
  set b : ℕ := (y j + (u j : ZMod L) - v j).val
  have heq_z : ((((b : ℤ) - (a : ℤ) - u j : ℤ)) : ZMod L) = 0 := by
    push_cast
    simp only [a, b, ZMod.natCast_zmod_val]
    ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at heq_z
  change leftEnd l L j.val (cellIdx l v y j).val ≤ b ∧
    b < leftEnd l L j.val (cellIdx l v y j).val + lenCell l L j.val (cellIdx l v y j).val at hx
  have habs : |(b : ℤ) - (a : ℤ) - u j| < L := by
    have hu' := abs_le.mp (hu j)
    rw [abs_lt]
    constructor <;> omega
  have hzero : (b : ℤ) - (a : ℤ) - u j = 0 := by
    obtain ⟨k, hk⟩ := heq_z
    by_cases hk0 : k = 0
    · simp [hk, hk0]
    · have hk1 : 1 ≤ |k| := Int.one_le_abs hk0
      have : (L : ℤ) ≤ |(b : ℤ) - (a : ℤ) - u j| := by
        rw [hk, abs_mul, abs_of_nonneg (by positivity)]
        nlinarith
      omega
  unfold cellPos
  rw [← hc]
  have hdiff : ((b - leftEnd l L j.val (cellIdx l v y j).val : ℕ) : ℤ) -
      ((a - leftEnd l L j.val (cellIdx l v y j).val : ℕ) : ℤ) = u j := by
    omega
  change |((b - leftEnd l L j.val (cellIdx l v y j).val : ℕ) : ℤ) -
      ((a - leftEnd l L j.val (cellIdx l v y j).val : ℕ) : ℤ)| ≤ r
  rw [hdiff]
  exact hu j

/-! ### `badFlip1` and `FluxGoodLine` -/

/-- Bad site predicate for `meanM` fill in Step 4:
`badSiteB b` OR within `2` of any wall of its cell OR its cell contains a hole of `Y`.
Depends ONLY on `(Y, B)` so `FlipGapSum` applies directly. -/
def badFlip1B (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (a : Fin 2)
    (B : T2 L → Finset (T2 L)) (x : T2 L) : Prop :=
  badSiteB b l v B x ∨
  cellPos l v a x < 2 ∨ lenS l v a x ≤ cellPos l v a x + 2 ∨
  cellPos l v (1 - a) x < 2 ∨ lenS l v (1 - a) x ≤ cellPos l v (1 - a) x + 2 ∨
  ∃ z ∈ Y, cellIdx l v z = cellIdx l v x

/-- `badFlip1B` evaluated on a label `ω`. -/
def badFlip1 (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (a : Fin 2)
    (ω : T2 L → Label (T2 L)) (x : T2 L) : Prop :=
  badFlip1B b l v Y a (fun J => (ω J).2) x

/-- `¬badFlip1` implies `Isolated 1 ∧ ¬Flipped`, the hypothesis of `FlipGapSum`. -/
lemma not_badFlip1_imp_isolated1 {b l : ℕ} (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : l ≤ L)
    (v : T2 L) (Y : Finset (T2 L)) (a : Fin 2) (ω : T2 L → Label (T2 L)) (x : T2 L)
    (h : ¬badFlip1 b l v Y a ω x) :
    Isolated 1 l v Y ω x ∧ ¬Flipped l v ω x := by
  unfold badFlip1 badFlip1B at h
  push Not at h
  obtain ⟨hns, ha1, ha2, hb1, hb2, hY⟩ := h
  have hnfl : ¬Flipped l v ω x := fun hfl => hns (flipped_imp_badSite b l v ω x hfl)
  refine ⟨fun z hz => ?_, hnfl⟩
  have hc : cellIdx l v z = cellIdx l v x :=
    cellIdx_eq_of_near_interior hl hL (fun j => by
      rcases fin2_eq_or_sub a j with rfl | rfl <;> omega) hz
  refine ⟨hc, fun hzY => hY z hzY hc, fun _ hfl => ?_⟩
  exact hns ⟨z, hc, hfl, near_mono (by omega) (near_symm hz)⟩

/-- On an interior site (`2*b < cellPos a`, `cellPos a + 2*b < lenS a`, `transGood b`),
`¬badFlip1` implies `Isolated b ∧ ¬Flipped` (for `gradP b`). -/
lemma not_badFlip1_interior_imp_isolated_b {b l : ℕ} (hl : 1 ≤ l) (hL : l ≤ L)
    (v : T2 L) (Y : Finset (T2 L)) (a : Fin 2) (ω : T2 L → Label (T2 L)) (x : T2 L)
    (h : ¬badFlip1 b l v Y a ω x)
    (ha1 : 2 * b ≤ cellPos l v a x) (ha2 : cellPos l v a x + 2 * b < lenS l v a x)
    (ht : transGood b l v a x) :
    Isolated b l v Y ω x ∧ ¬Flipped l v ω x := by
  unfold badFlip1 badFlip1B at h
  push Not at h
  obtain ⟨hns, -, -, -, -, hY⟩ := h
  have hnfl : ¬Flipped l v ω x := fun hfl => hns (flipped_imp_badSite b l v ω x hfl)
  refine ⟨fun z hz => ?_, hnfl⟩
  have hc : cellIdx l v z = cellIdx l v x :=
    cellIdx_eq_of_near_interior hl hL (fun j => by
      rcases fin2_eq_or_sub a j with rfl | rfl
      · exact ⟨ha1, ha2⟩
      · exact ⟨by have := ht.1; omega, by have := ht.2; omega⟩) hz
  refine ⟨hc, fun hzY => hY z hzY hc, fun _ hfl => ?_⟩
  exact hns ⟨z, hc, hfl, near_symm hz⟩

/-- Strengthened good line for Step 4: `GoodLine31` plus `|lineBad badSite| ≤ min ϑ₀ (1/32) * l`. -/
def FluxGoodLine (b l K : ℕ) (ϑ₀ : ℝ) (v : T2 L) (ω : T2 L → Label (T2 L)) (a : Fin 2) (s : T2 L) : Prop :=
  GoodLine31 b l K ϑ₀ v ω a s ∧
  ((lineBad l v a K (badSite b l v ω) s).card : ℝ) ≤ min ϑ₀ (1 / 32) * (l : ℝ)

/-- Good lines of cell `I` used in `flux_bound`. -/
def fluxLines (b l K : ℕ) (ϑ₀ : ℝ) (v : T2 L) (ω : T2 L → Label (T2 L)) (a : Fin 2) (I : T2 L) :
    Finset (T2 L) :=
  (cross l v I a).filter fun s => FluxGoodLine b l K ϑ₀ v ω a s

lemma fluxLines_subset_goodLines (b l K : ℕ) (ϑ₀ : ℝ) (v : T2 L) (ω : T2 L → Label (T2 L))
    (a : Fin 2) (I : T2 L) :
    fluxLines b l K ϑ₀ v ω a I ⊆ goodLines b l K ϑ₀ v ω a I := by
  intro s hs
  obtain ⟨h1, h2⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨h1, h2.1⟩

/-- Along a line `s` with `cellPos a s = 0`, `cellPos (1 - a)` and `lenS (1 - a)` are constant. -/
lemma onLine_trans_pos {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (a : Fin 2)
    (s : T2 L) (hs : cellPos l v a s = 0) (p : ℕ) :
    cellPos l v (1 - a) (onLine l v a s p) = cellPos l v (1 - a) s ∧
    lenS l v (1 - a) (onLine l v a s p) = lenS l v (1 - a) s := by
  have hc := (onLine_cell hl hL v a s hs p).1
  have hcoord : onLine l v a s p (1 - a) = s (1 - a) := by
    unfold onLine Ln.stp
    simp [fin2_sub_ne a]
  exact ⟨by unfold cellPos; rw [hc, hcoord], by unfold lenS; rw [hc]⟩

/-- On a `FluxGoodLine` in a `RegCell (8*b+4)` cell, `lineBad badFlip1` has at most
`|lineBad badSite| + 72 ≤ min ϑ₀ (1/32) * l + 72` elements, and satisfies `4 * card ≤ 2 ^ (K - 1)`. -/
lemma badFlip1_card_le {b l K : ℕ} {ϑ₀ κ : ℝ} {v : T2 L} {Y : Finset (T2 L)}
    {ω : T2 L → Label (T2 L)} {a : Fin 2} {I s : T2 L}
    (hb : 1 ≤ b) (hl : 576 ≤ l) (hL : 2 * l ≤ L) (hK1 : 4 * l ≤ 2 ^ K) (hK2 : 2 ^ K ≤ 16 * l)
    (hReg : RegCell (8 * b + 4) l v Y ω κ I)
    (hs_cross : s ∈ cross l v I a) (hfg : FluxGoodLine b l K ϑ₀ v ω a s) :
    (lineBad l v a K (badFlip1 b l v Y a ω) s).card ≤
      (lineBad l v a K (badSite b l v ω) s).card + 72 ∧
    ((lineBad l v a K (badFlip1 b l v Y a ω) s).card : ℝ) ≤ min ϑ₀ (1 / 32) * (l : ℝ) + 72 ∧
    4 * (lineBad l v a K (badFlip1 b l v Y a ω) s).card ≤ 2 ^ (K - 1) := by
  obtain ⟨hI, hs0⟩ := (mem_filter.mp hs_cross).2
  set d := lenS l v a s with hd
  have hdl : l ≤ d := (lenCell_bounds l L a.val (cellIdx l v s a).val (by omega) (by omega)).1
  have hd1 : 1 ≤ d := by omega
  have hsub : lineBad l v a K (badFlip1 b l v Y a ω) s ⊆
      lineBad l v a K (badSite b l v ω) s ∪
        (((range (2 ^ K)).filter fun q => fold d q = 0) ∪
         ((range (2 ^ K)).filter fun q => fold d q = 1) ∪
         ((range (2 ^ K)).filter fun q => fold d q = d - 2) ∪
         ((range (2 ^ K)).filter fun q => fold d q = d - 1)) := by
    intro q hq
    obtain ⟨hqK, hbf⟩ := mem_filter.mp hq
    obtain ⟨hc, hp⟩ := onLine_cell (by omega) hL v a s hs0 q
    have hlt := fold_lt hd1 q
    obtain ⟨htp, htl⟩ := onLine_trans_pos (by omega) hL v a s hs0 q
    have htrans := hfg.1.1
    have hlen_eq : lenS l v a (onLine l v a s q) = d := by rw [hd]; unfold lenS; rw [hc]
    rw [← hd] at hp
    unfold badFlip1 badFlip1B at hbf
    rcases hbf with hbs | h1 | h2 | h3 | h4 | ⟨z, hzY, hcz⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hqK, hbs⟩)
    · rw [hp] at h1
      refine mem_union_right _ ?_
      have : fold d q = 0 ∨ fold d q = 1 := by omega
      rcases this with h0 | h1'
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hqK, h0⟩)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hqK, h1'⟩)))
    · rw [hp, hlen_eq] at h2
      refine mem_union_right _ ?_
      have : fold d q = d - 2 ∨ fold d q = d - 1 := by omega
      rcases this with h2' | h3'
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hqK, h2'⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hqK, h3'⟩)
    · rw [htp] at h3; have := htrans.1; omega
    · rw [htp, htl] at h4; have := htrans.2; omega
    · exact absurd (hcz.trans (hc.trans hI)) (hReg.1 z hzY)
  have hfib : ∀ t, ((range (2 ^ K)).filter fun q => fold d q = t).card ≤ 18 := fun t =>
    fold_fiber hd1 t (range (2 ^ K)) fun q hq => by
      have := mem_range.mp hq; omega
  have hcard1 : (lineBad l v a K (badFlip1 b l v Y a ω) s).card ≤
      (lineBad l v a K (badSite b l v ω) s).card + 72 := by
    have h1 := card_le_card hsub
    have h2 := card_union_le (lineBad l v a K (badSite b l v ω) s)
      (((range (2 ^ K)).filter fun q => fold d q = 0) ∪
       ((range (2 ^ K)).filter fun q => fold d q = 1) ∪
       ((range (2 ^ K)).filter fun q => fold d q = d - 2) ∪
       ((range (2 ^ K)).filter fun q => fold d q = d - 1))
    have h3 := card_union_le
      (((range (2 ^ K)).filter fun q => fold d q = 0) ∪
       ((range (2 ^ K)).filter fun q => fold d q = 1) ∪
       ((range (2 ^ K)).filter fun q => fold d q = d - 2))
      ((range (2 ^ K)).filter fun q => fold d q = d - 1)
    have h4 := card_union_le
      (((range (2 ^ K)).filter fun q => fold d q = 0) ∪
       ((range (2 ^ K)).filter fun q => fold d q = 1))
      ((range (2 ^ K)).filter fun q => fold d q = d - 2)
    have h5 := card_union_le
      ((range (2 ^ K)).filter fun q => fold d q = 0)
      ((range (2 ^ K)).filter fun q => fold d q = 1)
    have f0 := hfib 0; have f1 := hfib 1; have f2 := hfib (d - 2); have f3 := hfib (d - 1)
    omega
  have hcard2 : ((lineBad l v a K (badFlip1 b l v Y a ω) s).card : ℝ) ≤ min ϑ₀ (1 / 32) * (l : ℝ) + 72 := by
    have h1 : ((lineBad l v a K (badFlip1 b l v Y a ω) s).card : ℝ) ≤
        ((lineBad l v a K (badSite b l v ω) s).card : ℝ) + 72 := by exact_mod_cast hcard1
    linarith [hfg.2]
  have hcard3 : 4 * (lineBad l v a K (badFlip1 b l v Y a ω) s).card ≤ 2 ^ (K - 1) := by
    have hKpos : 1 ≤ K := by
      by_contra hc; have : K = 0 := by omega
      rw [this] at hK1; omega
    have h2K : 2 * l ≤ 2 ^ (K - 1) := by
      have : 2 ^ K = 2 * 2 ^ (K - 1) := by rw [← pow_succ', Nat.sub_add_cancel hKpos]
      omega
    have hmin : min ϑ₀ (1 / 32) ≤ 1 / 32 := min_le_right _ _
    have hlr : (576 : ℝ) ≤ l := by exact_mod_cast hl
    have h4r : (4 * (lineBad l v a K (badFlip1 b l v Y a ω) s).card : ℝ) ≤ 2 * (l : ℝ) := by
      nlinarith
    have h4n : 4 * (lineBad l v a K (badFlip1 b l v Y a ω) s).card ≤ 2 * l := by exact_mod_cast h4r
    omega
  exact ⟨hcard1, hcard2, hcard3⟩

/-! ### Markov count of bad lines in a `RegCell (8*b+4)` cell -/

/-- Constant in the fraction of omitted lines for `fluxLines`. -/
def cLine (b : ℕ) : ℝ := 600 * ((4 * (b : ℝ) + 1) ^ 2 + 1)

omit [Mesh] in
lemma cLine_pos (b : ℕ) : 0 < cLine b := by unfold cLine; positivity

/-- In any `RegCell (8*b+4)` cell `I`, the number of lines in `cross I \ fluxLines I` is at most
`cLine b * (κ² / ϑ₀ + κ + 1 / l) * (cross I).card`. -/
theorem fluxLines_card_bound {b l K : ℕ} {ϑ₀ κ : ℝ} {v : T2 L} {Y : Finset (T2 L)}
    {ω : T2 L → Label (T2 L)} {a : Fin 2} {I : T2 L}
    (hb : 1 ≤ b) (hl : 576 ≤ l) (hL : 4 * l ≤ L) (hbl : 8 * b + 4 ≤ l)
    (hK1 : 4 * l ≤ 2 ^ K) (hK2 : 2 ^ K ≤ 16 * l)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hϑ : 0 < ϑ₀)
    (hI : ValidCell l I) (hReg : RegCell (8 * b + 4) l v Y ω κ I) :
    (((cross l v I a \ fluxLines b l K ϑ₀ v ω a I).card : ℝ)) ≤
      cLine b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ)) * ((cross l v I a).card : ℝ) := by
  have hl1 : 1 ≤ l := by omega
  have hL2 : 2 * l ≤ L := by omega
  have hcross_card := card_cross l hl1 hL2 v I a hI
  have hσ_ge : (l : ℝ) ≤ (cross l v I a).card := by exact_mod_cast hcross_card.1
  -- Decompose omitted lines into 3 subsets: ¬transGood, ¬wallFree, and too many badSites.
  set C := cross l v I a with hC
  set B1 := C.filter fun s => ¬transGood b l v a s with hB1
  set B2 := C.filter fun s => ¬wallFree (6 * b + 4) b l v ω a s with hB2
  set ϑ₁ : ℝ := min ϑ₀ (1 / 32) with hϑ₁
  have hϑ₁_pos : 0 < ϑ₁ := lt_min hϑ (by norm_num)
  set B3 := C.filter fun s => ϑ₁ * (l : ℝ) < ((lineBad l v a K (badSite b l v ω) s).card : ℝ) with hB3
  have hsub : C \ fluxLines b l K ϑ₀ v ω a I ⊆ B1 ∪ B2 ∪ B3 := by
    intro s hs
    obtain ⟨hsC, hnot⟩ := mem_sdiff.mp hs
    by_contra hmem
    simp only [mem_union, not_or, hB1, hB2, hB3, mem_filter, not_and, not_not, not_lt] at hmem
    have ht : transGood b l v a s := hmem.1.1 hsC
    have hw : wallFree (6 * b + 4) b l v ω a s := hmem.1.2 hsC
    have hle1 : ((lineBad l v a K (badSite b l v ω) s).card : ℝ) ≤ ϑ₁ * (l : ℝ) := hmem.2 hsC
    have hle0 : ((lineBad l v a K (badSite b l v ω) s).card : ℝ) ≤ ϑ₀ * (l : ℝ) :=
      hle1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
    have h4 : 4 * (lineBad l v a K (badSite b l v ω) s).card ≤ 2 ^ (K - 1) := by
      have hKpos : 1 ≤ K := by
        by_contra hc; have : K = 0 := by omega
        rw [this] at hK1; omega
      have h2K : 2 * l ≤ 2 ^ (K - 1) := by
        have : 2 ^ K = 2 * 2 ^ (K - 1) := by rw [← pow_succ', Nat.sub_add_cancel hKpos]
        omega
      have hmin : ϑ₁ ≤ 1 / 32 := min_le_right _ _
      have h4r : (4 * (lineBad l v a K (badSite b l v ω) s).card : ℝ) ≤ 2 * (l : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) l]
      have h4n : 4 * (lineBad l v a K (badSite b l v ω) s).card ≤ 2 * l := by exact_mod_cast h4r
      omega
    exact hnot (mem_filter.mpr ⟨hsC, ⟨ht, hw, hle0, h4⟩, hle1⟩)
  -- Bound 1: B1.card ≤ 4 * b + 2
  have hB1_card : B1.card ≤ 4 * b + 2 := by
    have hlen_trans : ∀ s ∈ C, lenS l v (1 - a) s = lenCell l L (1 - a).val (I (1 - a)).val := by
      intro s hs; unfold lenS; rw [(mem_filter.mp hs).2.1]
    set dT := lenCell l L (1 - a).val (I (1 - a)).val with hdT
    have hmap : Set.InjOn (fun s => cellPos l v (1 - a) s) (B1 : Set (T2 L)) := by
      intro s hs s' hs' hpos
      have hsC := (mem_filter.mp (mem_coe.mp hs)).1
      have hsC' := (mem_filter.mp (mem_coe.mp hs')).1
      obtain ⟨hIs, hs0⟩ := (mem_filter.mp hsC).2
      obtain ⟨hIs', hs0'⟩ := (mem_filter.mp hsC').2
      have hcs := (ValidCell.cellIdx_eq_iff l hl1 v s I hI).mp hIs
      have hcs' := (ValidCell.cellIdx_eq_iff l hl1 v s' I hI).mp hIs'
      funext j
      rcases fin2_eq_or_sub a j with hja | hja
      · rw [hja]
        unfold cellPos at hs0 hs0'
        rw [hIs] at hs0; rw [hIs'] at hs0'
        have ha := hcs a; have ha' := hcs' a
        have hv : (s a - v a).val = (s' a - v a).val := by omega
        exact sub_left_injective (ZMod.val_injective L hv)
      · rw [hja]
        dsimp only at hpos
        unfold cellPos at hpos
        rw [hIs, hIs'] at hpos
        have hb1 := hcs (1 - a); have hb2 := hcs' (1 - a)
        have hv : (s (1 - a) - v (1 - a)).val = (s' (1 - a) - v (1 - a)).val := by omega
        exact sub_left_injective (ZMod.val_injective L hv)
    have hsub1 : B1.image (fun s => cellPos l v (1 - a) s) ⊆
        range (2 * b + 1) ∪ Ico (dT - (2 * b + 1)) dT := by
      intro p hp
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hp
      obtain ⟨hsC, hnt⟩ := mem_filter.mp hs
      have hlt : cellPos l v (1 - a) s < dT := by
        have := cellPos_lt l hl1 (by omega) v s (1 - a)
        rwa [(mem_filter.mp hsC).2.1] at this
      unfold transGood at hnt
      rw [hlen_trans s hsC] at hnt
      by_cases h1 : cellPos l v (1 - a) s ≤ 2 * b
      · exact mem_union_left _ (mem_range.mpr (by omega))
      · exact mem_union_right _ (mem_Ico.mpr ⟨by omega, hlt⟩)
    calc B1.card = (B1.image (fun s => cellPos l v (1 - a) s)).card :=
          (card_image_of_injOn hmap).symm
      _ ≤ (range (2 * b + 1) ∪ Ico (dT - (2 * b + 1)) dT).card := card_le_card hsub1
      _ ≤ (range (2 * b + 1)).card + (Ico (dT - (2 * b + 1)) dT).card := card_union_le _ _
      _ ≤ 4 * b + 2 := by rw [card_range, Nat.card_Ico]; omega
  -- Helper: injectivity of `cellPos (1-a)` on `C`.
  have hinj_C : ∀ s ∈ C, ∀ s' ∈ C, cellPos l v (1 - a) s = cellPos l v (1 - a) s' → s = s' := by
    intro s hs s' hs' hpos
    obtain ⟨hIs, hs0⟩ := (mem_filter.mp hs).2
    obtain ⟨hIs', hs0'⟩ := (mem_filter.mp hs').2
    have hcs := (ValidCell.cellIdx_eq_iff l hl1 v s I hI).mp hIs
    have hcs' := (ValidCell.cellIdx_eq_iff l hl1 v s' I hI).mp hIs'
    funext j
    rcases fin2_eq_or_sub a j with hja | hja
    · rw [hja]
      unfold cellPos at hs0 hs0'; rw [hIs] at hs0; rw [hIs'] at hs0'
      have := hcs a; have := hcs' a
      have hv : (s a - v a).val = (s' a - v a).val := by omega
      exact sub_left_injective (ZMod.val_injective L hv)
    · rw [hja]
      unfold cellPos at hpos; rw [hIs, hIs'] at hpos
      have := hcs (1 - a); have := hcs' (1 - a)
      have hv : (s (1 - a) - v (1 - a)).val = (s' (1 - a) - v (1 - a)).val := by omega
      exact sub_left_injective (ZMod.val_injective L hv)
  -- Bound 2: B2.card ≤ (4*b + 1) * κ * l
  have hB2_card : (B2.card : ℝ) ≤ (4 * (b : ℝ) + 1) * (κ * (l : ℝ)) := by
    set W := (ω I).2.filter fun y => nearWallSite (8 * b + 4) l v a y with hW
    have hWcard : (W.card : ℝ) ≤ κ * (l : ℝ) := hReg.2.2 a
    have hcover : ∀ s ∈ B2, ∃ y ∈ W,
        |(cellPos l v (1 - a) s : ℤ) - (cellPos l v (1 - a) y : ℤ)| ≤ 2 * b := by
      intro s hs
      obtain ⟨hsC, hnw⟩ := mem_filter.mp hs
      obtain ⟨hIs, hs0⟩ := (mem_filter.mp hsC).2
      unfold wallFree at hnw
      push Not at hnw
      obtain ⟨p, hp_lt, hp_strip, y, hcy, hyB, hnear⟩ := hnw
      have hrun := cell_run hl1 hL2 v a s hs0 p hp_lt
      have hcyI : cellIdx l v y = I := hcy.trans (hrun.1.trans hIs)
      have hyI : y ∈ (ω I).2 := by rwa [hcyI] at hyB
      have hda := cellPos_sub_le_of_near hl1 (by omega : 2 * l + 2 * b < L) hcy hnear a
      have hdt := cellPos_sub_le_of_near hl1 (by omega : 2 * l + 2 * b < L) hcy hnear (1 - a)
      have hlen_y : lenS l v a y = lenS l v a s := by unfold lenS; rw [hcy, hrun.1]
      have hstrip_y : nearWallSite (8 * b + 4) l v a y := by
        unfold nearWallSite
        rw [hlen_y]
        rw [hrun.2] at hda
        have := abs_le.mp hda
        rcases hp_strip with h1 | h2
        · left; omega
        · right; omega
      have ht_eq : cellPos l v (1 - a) (Ln.stp a s p) = cellPos l v (1 - a) s := by
        have hcoord : Ln.stp a s p (1 - a) = s (1 - a) := by
          unfold Ln.stp; simp [fin2_sub_ne a]
        unfold cellPos; rw [hrun.1, hcoord]
      rw [ht_eq] at hdt
      exact ⟨y, mem_filter.mpr ⟨hyI, hstrip_y⟩, hdt⟩
    have h2 : B2.card ≤ ∑ y ∈ W,
        (C.filter fun s => |(cellPos l v (1 - a) s : ℤ) - (cellPos l v (1 - a) y : ℤ)| ≤ 2 * b).card := by
      calc B2.card ≤ (W.biUnion fun y =>
            C.filter fun s => |(cellPos l v (1 - a) s : ℤ) - (cellPos l v (1 - a) y : ℤ)| ≤ 2 * b).card := by
            refine card_le_card fun s hs => ?_
            obtain ⟨y, hyW, hdist⟩ := hcover s hs
            exact mem_biUnion.mpr ⟨y, hyW, mem_filter.mpr ⟨(mem_filter.mp hs).1, hdist⟩⟩
        _ ≤ _ := card_biUnion_le
    have h2' : ∀ y ∈ W,
        (C.filter fun s => |(cellPos l v (1 - a) s : ℤ) - (cellPos l v (1 - a) y : ℤ)| ≤ 2 * b).card ≤ 4 * b + 1 := by
      intro y _
      set S := C.filter fun s => |(cellPos l v (1 - a) s : ℤ) - (cellPos l v (1 - a) y : ℤ)| ≤ 2 * b
      have hcard_le : S.card ≤ (Icc (-(2 * b : ℤ)) (2 * b)).card := by
        refine card_le_card_of_injOn (fun s => (cellPos l v (1 - a) s : ℤ) - (cellPos l v (1 - a) y : ℤ)) ?_ ?_
        · intro s hs
          exact mem_coe.mpr (mem_Icc.mpr (abs_le.mp (mem_filter.mp (mem_coe.mp hs)).2))
        · intro s hs s' hs' heq
          dsimp only at heq
          have h1 : cellPos l v (1 - a) s = cellPos l v (1 - a) s' := by omega
          exact hinj_C s (mem_filter.mp (mem_coe.mp hs)).1 s' (mem_filter.mp (mem_coe.mp hs')).1 h1
      rw [Int.card_Icc] at hcard_le
      omega
    have h2nat : B2.card ≤ W.card * (4 * b + 1) := by
      refine h2.trans ((sum_le_sum h2').trans ?_)
      rw [sum_const, smul_eq_mul]
    have h2r : (B2.card : ℝ) ≤ (W.card : ℝ) * (4 * (b : ℝ) + 1) := by exact_mod_cast h2nat
    nlinarith
  -- Bound 3: B3.card ≤ 18 * (4*b + 1)^2 * κ^2 * l / ϑ₁
  have hB3_card : (B3.card : ℝ) ≤ 18 * (4 * (b : ℝ) + 1) ^ 2 * (κ ^ 2 / ϑ₁) * (l : ℝ) := by
    have hmarkov : (B3.card : ℝ) * (ϑ₁ * (l : ℝ)) ≤
        ∑ s ∈ C, ((lineBad l v a K (badSite b l v ω) s).card : ℝ) := by
      calc (B3.card : ℝ) * (ϑ₁ * (l : ℝ))
          = ∑ _s ∈ B3, ϑ₁ * (l : ℝ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ s ∈ B3, ((lineBad l v a K (badSite b l v ω) s).card : ℝ) :=
            sum_le_sum fun s hs => (mem_filter.mp hs).2.le
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    -- Each site in cell I is hit at most 18 times on its line, and each flip in I creates ≤ (4b+1)^2 badSites.
    have hsum_nat : ∑ s ∈ C, (lineBad l v a K (badSite b l v ω) s).card ≤
        18 * ((fullCell l v I).filter fun x => badSite b l v ω x).card := by
      have h1 : ∀ s ∈ C, (lineBad l v a K (badSite b l v ω) s).card ≤
          18 * ∑ i ∈ range (lenA l I a), if badSite b l v ω (sh a i s) then 1 else 0 := by
        intro s hs
        obtain ⟨hIs, hs0⟩ := (mem_filter.mp hs).2
        set d := lenS l v a s with hd
        have hd_eq : d = lenA l I a := by rw [hd]; unfold lenS lenA; rw [hIs]
        have hdl : l ≤ d := (lenCell_bounds l L a.val (cellIdx l v s a).val hl1 (by omega)).1
        have hd1 : 1 ≤ d := by omega
        have hmap : ∀ q ∈ lineBad l v a K (badSite b l v ω) s,
            fold d q ∈ (range d).filter fun i => badSite b l v ω (sh a i s) := by
          intro q hq
          obtain ⟨-, hbs⟩ := mem_filter.mp hq
          refine mem_filter.mpr ⟨mem_range.mpr (fold_lt hd1 q), ?_⟩
          simpa only [onLine, Ln.stp, sh, hd] using hbs
        rw [← hd_eq, ← sum_filter, sum_const, smul_eq_mul, mul_one]
        calc (lineBad l v a K (badSite b l v ω) s).card
            = ∑ i ∈ (range d).filter (fun i => badSite b l v ω (sh a i s)),
                ((lineBad l v a K (badSite b l v ω) s).filter fun q => fold d q = i).card :=
              card_eq_sum_card_fiberwise hmap
          _ ≤ ∑ _i ∈ (range d).filter (fun i => badSite b l v ω (sh a i s)), 18 :=
              sum_le_sum fun i _ =>
                fold_fiber hd1 i _ fun q hq => by
                  have := mem_range.mp (mem_filter.mp hq).1; omega
          _ = 18 * ((range d).filter fun i => badSite b l v ω (sh a i s)).card := by
              rw [sum_const, smul_eq_mul, mul_comm]
      calc ∑ s ∈ C, (lineBad l v a K (badSite b l v ω) s).card
          ≤ ∑ s ∈ C, 18 * ∑ i ∈ range (lenA l I a), if badSite b l v ω (sh a i s) then 1 else 0 :=
            sum_le_sum h1
        _ = 18 * ∑ s ∈ C, ∑ i ∈ range (lenA l I a), if badSite b l v ω (sh a i s) then 1 else 0 :=
            (mul_sum _ _ _).symm
        _ = 18 * ((fullCell l v I).filter fun x => badSite b l v ω x).card := by
            congr 1
            have hsf := sum_first l hl1 hL2 v I a hI (fun x => if badSite b l v ω x then (1 : ℝ) else 0)
            have hsf_nat : (∑ s ∈ C, ∑ i ∈ range (lenA l I a),
                if badSite b l v ω (sh a i s) then (1 : ℕ) else 0 : ℝ) =
                (((fullCell l v I).filter fun x => badSite b l v ω x).card : ℝ) := by
              have hL1 : (∑ s ∈ C, ∑ i ∈ range (lenA l I a),
                  if badSite b l v ω (sh a i s) then (1 : ℕ) else 0 : ℝ) =
                  ∑ s ∈ C, ∑ i ∈ range (lenA l I a), if badSite b l v ω (sh a i s) then (1 : ℝ) else 0 := by
                push_cast; refine sum_congr rfl fun s _ => sum_congr rfl fun i _ => by split_ifs <;> simp
              rw [hL1, ← hsf, fullCell, filter_filter, card_filter, Nat.cast_sum]
              refine sum_congr rfl fun x _ => ?_
              by_cases hc : cellIdx l v x = I <;> by_cases hb' : badSite b l v ω x <;> simp [hc, hb']
            exact_mod_cast hsf_nat
    have hbad_cell : ((fullCell l v I).filter fun x => badSite b l v ω x).card ≤
        (ω I).2.card * (4 * b + 1) ^ 2 := by
      have hcov : ((fullCell l v I).filter fun x => badSite b l v ω x) ⊆
          (ω I).2.biUnion fun y => (offBox (2 * b)).image fun u => y + tor2 u := by
        intro x hx
        obtain ⟨hxD, y, hcy, hyB, u, hu, hxy⟩ := mem_filter.mp hx
        have hxI : cellIdx l v x = I := (mem_filter.mp hxD).2
        have hyI : y ∈ (ω I).2 := by rwa [hcy, hxI] at hyB
        exact mem_biUnion.mpr ⟨y, hyI, mem_image.mpr ⟨u, mem_offBox.mpr hu, hxy.symm⟩⟩
      calc ((fullCell l v I).filter fun x => badSite b l v ω x).card
          ≤ ((ω I).2.biUnion fun y => (offBox (2 * b)).image fun u => y + tor2 u).card := card_le_card hcov
        _ ≤ ∑ y ∈ (ω I).2, ((offBox (2 * b)).image fun u => y + tor2 u).card := card_biUnion_le
        _ ≤ ∑ _y ∈ (ω I).2, (offBox (2 * b)).card := sum_le_sum fun _ _ => card_image_le
        _ = (ω I).2.card * (4 * b + 1) ^ 2 := by
            rw [sum_const, smul_eq_mul, card_offBox]; ring
    have hsum_r : ∑ s ∈ C, ((lineBad l v a K (badSite b l v ω) s).card : ℝ) ≤
        18 * (4 * (b : ℝ) + 1) ^ 2 * (κ ^ 2 * (l : ℝ) ^ 2) := by
      have hnat := hsum_nat.trans (Nat.mul_le_mul_left 18 hbad_cell)
      have hr : ∑ s ∈ C, ((lineBad l v a K (badSite b l v ω) s).card : ℝ) ≤
          18 * ((ω I).2.card : ℝ) * (4 * (b : ℝ) + 1) ^ 2 := by
        have h1 : ((∑ s ∈ C, (lineBad l v a K (badSite b l v ω) s).card : ℕ) : ℝ) ≤
            ((18 * ((ω I).2.card * (4 * b + 1) ^ 2) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at h1
        linarith
      have hB := hReg.2.1
      nlinarith
    have hlr_pos : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
    have hdiv : (B3.card : ℝ) ≤ (18 * (4 * (b : ℝ) + 1) ^ 2 * (κ ^ 2 * (l : ℝ) ^ 2)) / (ϑ₁ * (l : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hϑ₁_pos hlr_pos)]
      exact hmarkov.trans hsum_r
    refine hdiv.trans (le_of_eq ?_)
    field_simp
  -- Combine B1, B2, B3 and bound `κ² / ϑ₁ ≤ κ² / ϑ₀ + 32 * κ`
  have hcard_union : ((C \ fluxLines b l K ϑ₀ v ω a I).card : ℝ) ≤
      (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) := by
    have hnat : (C \ fluxLines b l K ϑ₀ v ω a I).card ≤ B1.card + B2.card + B3.card := by
      calc _ ≤ (B1 ∪ B2 ∪ B3).card := card_le_card hsub
        _ ≤ (B1 ∪ B2).card + B3.card := card_union_le _ _
        _ ≤ B1.card + B2.card + B3.card := Nat.add_le_add_right (card_union_le _ _) _
    exact_mod_cast hnat
  have hκϑ₁ : κ ^ 2 / ϑ₁ ≤ κ ^ 2 / ϑ₀ + 32 * κ := by
    unfold ϑ₁
    rcases le_total ϑ₀ (1 / 32) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]
      have hκ_le : κ ^ 2 / (1 / 32) = 32 * κ ^ 2 := by ring
      rw [hκ_le]
      have hsq : κ ^ 2 ≤ κ := by nlinarith
      have hpos : 0 ≤ κ ^ 2 / ϑ₀ := by positivity
      linarith
  have hB1_r : (B1.card : ℝ) ≤ (4 * (b : ℝ) + 2) := by exact_mod_cast hB1_card
  have hlr_pos : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have h1 : (B1.card : ℝ) ≤ (4 * (b : ℝ) + 2) * (1 / (l : ℝ)) * (l : ℝ) := by
    field_simp; linarith
  have h2 : (B2.card : ℝ) ≤ (4 * (b : ℝ) + 1) * κ * (l : ℝ) := by linarith
  have h3 : (B3.card : ℝ) ≤ 18 * (4 * (b : ℝ) + 1) ^ 2 * (κ ^ 2 / ϑ₀ + 32 * κ) * (l : ℝ) := by
    refine hB3_card.trans ?_
    gcongr
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hsum_l : ((C \ fluxLines b l K ϑ₀ v ω a I).card : ℝ) ≤
      cLine b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ)) * (l : ℝ) := by
    unfold cLine
    have hc1 : 4 * (b : ℝ) + 2 ≤ 600 * ((4 * (b : ℝ) + 1) ^ 2 + 1) := by nlinarith
    have hc2 : 4 * (b : ℝ) + 1 + 18 * (4 * (b : ℝ) + 1) ^ 2 * 32 ≤
        600 * ((4 * (b : ℝ) + 1) ^ 2 + 1) := by nlinarith
    have hc3 : 18 * (4 * (b : ℝ) + 1) ^ 2 ≤ 600 * ((4 * (b : ℝ) + 1) ^ 2 + 1) := by nlinarith
    have hk0 : 0 ≤ κ ^ 2 / ϑ₀ := by positivity
    have hl_inv : 0 ≤ 1 / (l : ℝ) := by positivity
    have t1 : (4 * (b : ℝ) + 2) * (1 / (l : ℝ)) ≤
        600 * ((4 * (b : ℝ) + 1) ^ 2 + 1) * (1 / (l : ℝ)) :=
      mul_le_mul_of_nonneg_right hc1 hl_inv
    have t2 : (4 * (b : ℝ) + 1 + 18 * (4 * (b : ℝ) + 1) ^ 2 * 32) * κ ≤
        600 * ((4 * (b : ℝ) + 1) ^ 2 + 1) * κ :=
      mul_le_mul_of_nonneg_right hc2 hκ.le
    have t3 : 18 * (4 * (b : ℝ) + 1) ^ 2 * (κ ^ 2 / ϑ₀) ≤
        600 * ((4 * (b : ℝ) + 1) ^ 2 + 1) * (κ ^ 2 / ϑ₀) :=
      mul_le_mul_of_nonneg_right hc3 hk0
    have hcoeff : (4 * (b : ℝ) + 2) * (1 / (l : ℝ)) + (4 * (b : ℝ) + 1) * κ +
        18 * (4 * (b : ℝ) + 1) ^ 2 * (κ ^ 2 / ϑ₀ + 32 * κ) ≤
        600 * ((4 * (b : ℝ) + 1) ^ 2 + 1) * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ)) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff hlr_pos.le
    linarith
  exact hsum_l.trans (mul_le_mul_of_nonneg_left hσ_ge (by unfold cLine; positivity))

end TorusLines

end SquareTJ.Large31
