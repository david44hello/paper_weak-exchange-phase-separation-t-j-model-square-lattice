-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib

/-!
# Filled gaps on a line (`SquareTJ.Large31FillLine`)

The sites of a line are natural numbers, and `N` is the finite set of the bad sites. The dyadic block of the level `k` of `i` is
`{x | x / 2^k = i / 2^k}`. It is heavy if more than a quarter of its sites are bad. `hv i` is one plus the largest level of a heavy
block of `i`, and zero if there is none. The filled function `fill u i` is the mean of `u` over the good sites in the block of the
level `hv i`, which is not heavy. If `hv i = 0`, this is `u i`.

`fill_jumps`: the square of the sum of all jumps of `fill u` is at most `16 |N|` times the sum of the squares of the jumps, each
divided by the length `2^m` of the larger one of its two blocks. This is the deterministic part of equation (3.8).
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31.Fill

open Finset
open scoped BigOperators

/-- The bad sites in the block of the level `k` of `i`. -/
def badIn (N : Finset ℕ) (k i : ℕ) : Finset ℕ := N.filter fun x => x / 2 ^ k = i / 2 ^ k

/-- More than a quarter of the sites in the block are bad. -/
def Heavy (N : Finset ℕ) (k i : ℕ) : Prop := 2 ^ k < 4 * (badIn N k i).card

/-- The good sites in the block of the level `k` of `i`. -/
def goodIn (N : Finset ℕ) (k i : ℕ) : Finset ℕ :=
  (Ico (2 ^ k * (i / 2 ^ k)) (2 ^ k * (i / 2 ^ k) + 2 ^ k)).filter fun x => x ∉ N

open Classical in
/-- One plus the largest level of a heavy block of `i`, among the levels less than `K`. -/
def hv (N : Finset ℕ) (K i : ℕ) : ℕ := Nat.findGreatest (fun k => k = 0 ∨ Heavy N (k - 1) i) K

/-- The filled function. -/
def fill (N : Finset ℕ) (K : ℕ) (u : ℕ → ℂ) (i : ℕ) : ℂ :=
  ((goodIn N (hv N K i) i).card : ℂ)⁻¹ * ∑ x ∈ goodIn N (hv N K i) i, u x

variable {N : Finset ℕ} {K : ℕ}

lemma block_mono {x i k k' : ℕ} (h : x / 2 ^ k = i / 2 ^ k) (hk : k ≤ k') : x / 2 ^ k' = i / 2 ^ k' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

lemma heavy_congr {x i k : ℕ} (h : x / 2 ^ k = i / 2 ^ k) : Heavy N k x ↔ Heavy N k i := by
  unfold Heavy badIn; rw [h]

lemma mem_block {x i k : ℕ} : x ∈ Ico (2 ^ k * (i / 2 ^ k)) (2 ^ k * (i / 2 ^ k) + 2 ^ k) ↔ x / 2 ^ k = i / 2 ^ k := by
  have hp : 0 < 2 ^ k := by positivity
  rw [mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le (by rw [mul_comm]; exact h1) (by rw [add_mul, one_mul, mul_comm]; exact h2)
  · intro h
    have h1 := Nat.div_add_mod x (2 ^ k)
    have h2 := Nat.mod_lt x hp
    rw [h] at h1
    omega

lemma goodIn_congr {x i k : ℕ} (h : x / 2 ^ k = i / 2 ^ k) : goodIn N k x = goodIn N k i := by
  unfold goodIn; rw [h]

lemma mem_goodIn {x i k : ℕ} : x ∈ goodIn N k i ↔ x / 2 ^ k = i / 2 ^ k ∧ x ∉ N := by
  unfold goodIn; rw [mem_filter, mem_block]

lemma hv_le (i : ℕ) : hv N K i ≤ K := by classical exact Nat.findGreatest_le K

lemma hv_heavy {i : ℕ} (h : 1 ≤ hv N K i) : Heavy N (hv N K i - 1) i := by
  classical
  have h1 := Nat.findGreatest_spec (P := fun k => k = 0 ∨ Heavy N (k - 1) i) (Nat.zero_le K) (Or.inl rfl)
  rcases h1 with h1 | h1
  · unfold hv at h; omega
  · exact h1

lemma hv_max {i k : ℕ} (h : hv N K i < k) (hk : k ≤ K) : ¬Heavy N (k - 1) i := by
  classical
  have h1 := Nat.findGreatest_is_greatest (P := fun k => k = 0 ∨ Heavy N (k - 1) i) h hk
  exact fun h2 => h1 (Or.inr h2)

/-- If there are few bad sites, the block over which the mean is taken is not heavy. -/
lemma not_heavy (hK : 1 ≤ K) (hN : 4 * N.card ≤ 2 ^ (K - 1)) (i : ℕ) : ¬Heavy N (hv N K i) i := by
  by_cases h : hv N K i + 1 ≤ K
  · exact hv_max (k := hv N K i + 1) (Nat.lt_succ_self _) h
  · intro _
    have h1 : hv N K i = K := le_antisymm (hv_le i) (by omega)
    have h2 := hv_heavy (N := N) (K := K) (i := i) (by omega)
    rw [h1] at h2
    have h3 : (badIn N (K - 1) i).card ≤ N.card := card_filter_le _ _
    unfold Heavy at h2
    omega

lemma goodIn_card {i k : ℕ} (h : ¬Heavy N k i) : 3 * 2 ^ k ≤ 4 * (goodIn N k i).card := by
  have h1 := card_filter_add_card_filter_not (s := Ico (2 ^ k * (i / 2 ^ k)) (2 ^ k * (i / 2 ^ k) + 2 ^ k)) fun x => x ∉ N
  have h2 : ((Ico (2 ^ k * (i / 2 ^ k)) (2 ^ k * (i / 2 ^ k) + 2 ^ k)).filter fun x => ¬x ∉ N) = badIn N k i := by
    ext x
    unfold badIn
    rw [mem_filter, mem_filter, mem_block, not_not, and_comm]
  rw [h2, Nat.card_Ico, Nat.add_sub_cancel_left] at h1
  unfold Heavy at h
  unfold goodIn
  omega

/-- The filled function does not change `u` at the sites that lie in no heavy block, and these are good. -/
lemma fill_regular (hK : 1 ≤ K) (hN : 4 * N.card ≤ 2 ^ (K - 1)) (u : ℕ → ℂ) {i : ℕ} (h : hv N K i = 0) :
    i ∉ N ∧ fill N K u i = u i := by
  have h1 := not_heavy hK hN i
  rw [h] at h1
  have h2 : i ∉ N := by
    intro hi
    apply h1
    have h3 : i ∈ badIn N 0 i := mem_filter.2 ⟨hi, rfl⟩
    have := card_pos.2 ⟨i, h3⟩
    unfold Heavy
    omega
  refine ⟨h2, ?_⟩
  have h3 : goodIn N 0 i = {i} := by
    ext x
    rw [mem_goodIn, mem_singleton, pow_zero, Nat.div_one, Nat.div_one]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ h2⟩⟩
  unfold fill
  rw [h, h3]
  simp

lemma hv_congr {i j : ℕ} (h : 1 ≤ hv N K i) (hj : j / 2 ^ (hv N K i - 1) = i / 2 ^ (hv N K i - 1)) : hv N K j = hv N K i := by
  classical
  refine le_antisymm ?_ ?_
  · by_contra hc
    have h1 : hv N K i < hv N K j := by omega
    have h2 := hv_heavy (N := N) (K := K) (i := j) (by omega)
    exact hv_max h1 (hv_le j) ((heavy_congr (block_mono hj (by omega))).1 h2)
  · exact Nat.le_findGreatest (hv_le i) (Or.inr ((heavy_congr hj).2 (hv_heavy h)))

/-- On a maximal heavy block the filled function is constant. -/
lemma fill_const (u : ℕ → ℂ) {i j : ℕ} (h : 1 ≤ hv N K i) (hj : j / 2 ^ (hv N K i - 1) = i / 2 ^ (hv N K i - 1)) :
    fill N K u j = fill N K u i := by
  unfold fill
  rw [hv_congr h hj, goodIn_congr (block_mono hj (by omega))]

/-- A jump is at most the mean over the pairs of good sites in the two blocks. -/
lemma jump_sq_le (hK : 1 ≤ K) (hN : 4 * N.card ≤ 2 ^ (K - 1)) (u : ℕ → ℂ) (i j : ℕ) :
    ‖fill N K u j - fill N K u i‖ ^ 2 ≤
      (((goodIn N (hv N K j) j).card : ℝ) * (goodIn N (hv N K i) i).card)⁻¹ *
        ∑ y ∈ goodIn N (hv N K j) j, ∑ x ∈ goodIn N (hv N K i) i, ‖u y - u x‖ ^ 2 := by
  set S := goodIn N (hv N K j) j with hS
  set T := goodIn N (hv N K i) i with hT
  have pos : ∀ i, 0 < (goodIn N (hv N K i) i).card := fun i => by
    have h1 := goodIn_card (not_heavy hK hN i)
    have h2 : 0 < 2 ^ hv N K i := by positivity
    omega
  have hs : (0 : ℝ) < S.card := by exact_mod_cast pos j
  have ht : (0 : ℝ) < T.card := by exact_mod_cast pos i
  have hs' : (S.card : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have ht' : (T.card : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e : fill N K u j - fill N K u i = ((S.card : ℂ) * T.card)⁻¹ * ∑ p ∈ S ×ˢ T, (u p.1 - u p.2) := by
    unfold fill
    rw [← hS, ← hT, sum_product, mul_inv]
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    field_simp
  rw [e, ← sum_product', norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast, mul_pow]
  have h1 : ‖∑ p ∈ S ×ˢ T, (u p.1 - u p.2)‖ ^ 2 ≤ (S.card * T.card : ℝ) * ∑ p ∈ S ×ˢ T, ‖u p.1 - u p.2‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_))
    rw [card_product]; push_cast; ring
  calc _ ≤ (((S.card : ℝ) * T.card)⁻¹) ^ 2 * ((S.card * T.card : ℝ) * ∑ p ∈ S ×ˢ T, ‖u p.1 - u p.2‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by field_simp

/-- The heavy blocks are short in total, counted at their right ends or at their left ends. The function `s` is `i ↦ i` or
`i ↦ i + 1`, and `t` is the other one. -/
lemma block_ends (m : ℕ) (s : ℕ → ℕ) (End : ℕ → ℕ → Prop) [∀ i p, Decidable (End i p)]
    (hu : ∀ i i' p, s i / p = s i' / p → End i p → End i' p → i = i') :
    ∑ i ∈ (range m).filter (fun i => 1 ≤ hv N K (s i) ∧ End i (2 ^ (hv N K (s i) - 1))), (2 : ℝ) ^ hv N K (s i) ≤ 8 * N.card := by
  classical
  set J := (range m).filter (fun i => 1 ≤ hv N K (s i) ∧ End i (2 ^ (hv N K (s i) - 1))) with hJ
  have h1 : ∀ i ∈ J, (2 : ℝ) ^ hv N K (s i) ≤ 8 * ∑ x ∈ N, if x / 2 ^ (hv N K (s i) - 1) = s i / 2 ^ (hv N K (s i) - 1) then (1 : ℝ) else 0 := by
    intro i hi
    have h2 := (mem_filter.1 hi).2.1
    have h3 := hv_heavy h2
    unfold Heavy badIn at h3
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have h4 : 2 ^ hv N K (s i) = 2 * 2 ^ (hv N K (s i) - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel h2]
    have h5 : 2 ^ hv N K (s i) ≤ 8 * (N.filter fun x => x / 2 ^ (hv N K (s i) - 1) = s i / 2 ^ (hv N K (s i) - 1)).card := by omega
    exact_mod_cast h5
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h2 : ∀ x ∈ N, ∑ i ∈ J, (if x / 2 ^ (hv N K (s i) - 1) = s i / 2 ^ (hv N K (s i) - 1) then (1 : ℝ) else 0) ≤ 1 := by
    intro x _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : (J.filter fun i => x / 2 ^ (hv N K (s i) - 1) = s i / 2 ^ (hv N K (s i) - 1)).card ≤ 1 := by
      refine card_le_one.2 fun i hi i' hi' => ?_
      obtain ⟨a1, a2⟩ := mem_filter.1 hi
      obtain ⟨b1, b2⟩ := mem_filter.1 hi'
      have a3 := (mem_filter.1 a1).2
      have b3 := (mem_filter.1 b1).2
      have e1 := hv_congr a3.1 a2
      have e2 := hv_congr b3.1 b2
      have e : hv N K (s i') = hv N K (s i) := e2.symm.trans e1
      rw [e] at b2 b3
      exact hu i i' _ (a2.symm.trans b2) a3.2 b3.2
    exact_mod_cast this
  refine (sum_le_sum h2).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one]

/-- The level of a jump: the larger one of the two levels. -/
def jlev (N : Finset ℕ) (K i : ℕ) : ℕ := max (hv N K i) (hv N K (i + 1))

open Classical in
/-- The bonds where the filled function jumps between a heavy block and another site or block. -/
def jset (N : Finset ℕ) (K : ℕ) (u : ℕ → ℂ) (m : ℕ) : Finset ℕ :=
  (range m).filter fun i => 1 ≤ jlev N K i ∧ fill N K u (i + 1) ≠ fill N K u i

/-- The blocks at the jumps are short in total. -/
lemma jset_weight (u : ℕ → ℂ) (m : ℕ) : ∑ i ∈ jset N K u m, (2 : ℝ) ^ jlev N K i ≤ 16 * N.card := by
  classical
  have h1 := block_ends (N := N) (K := K) m (fun i => i) (fun i p => (i + 1) / p ≠ i / p) (by
    intro i i' p h a b
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact a (le_antisymm ((Nat.div_le_div_right (show i + 1 ≤ i' by omega)).trans h.ge) (Nat.div_le_div_right (Nat.le_succ i)))
    · exact b (le_antisymm ((Nat.div_le_div_right (show i' + 1 ≤ i by omega)).trans h.le) (Nat.div_le_div_right (Nat.le_succ i'))))
  have h2 := block_ends (N := N) (K := K) m (fun i => i + 1) (fun i p => i / p ≠ (i + 1) / p) (by
    intro i i' p h a b
    beta_reduce at h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact b (le_antisymm (Nat.div_le_div_right (Nat.le_succ i')) (h.ge.trans (Nat.div_le_div_right (show i + 1 ≤ i' by omega))))
    · exact a (le_antisymm (Nat.div_le_div_right (Nat.le_succ i)) (h.le.trans (Nat.div_le_div_right (show i' + 1 ≤ i by omega)))))
  beta_reduce at h1 h2
  have h3 : ∀ i ∈ jset N K u m, (2 : ℝ) ^ jlev N K i ≤
      (if 1 ≤ hv N K i ∧ (i + 1) / 2 ^ (hv N K i - 1) ≠ i / 2 ^ (hv N K i - 1) then (2 : ℝ) ^ hv N K i else 0) +
      (if 1 ≤ hv N K (i + 1) ∧ i / 2 ^ (hv N K (i + 1) - 1) ≠ (i + 1) / 2 ^ (hv N K (i + 1) - 1) then (2 : ℝ) ^ hv N K (i + 1) else 0) := by
    intro i hi
    obtain ⟨-, a1, a2⟩ := mem_filter.1 hi
    have p1 : (0 : ℝ) ≤ if 1 ≤ hv N K i ∧ (i + 1) / 2 ^ (hv N K i - 1) ≠ i / 2 ^ (hv N K i - 1) then (2 : ℝ) ^ hv N K i else 0 := by
      split_ifs <;> positivity
    have p2 : (0 : ℝ) ≤ if 1 ≤ hv N K (i + 1) ∧ i / 2 ^ (hv N K (i + 1) - 1) ≠ (i + 1) / 2 ^ (hv N K (i + 1) - 1) then
        (2 : ℝ) ^ hv N K (i + 1) else 0 := by split_ifs <;> positivity
    unfold jlev at a1 ⊢
    rcases le_total (hv N K (i + 1)) (hv N K i) with h | h
    · rw [max_eq_left h] at a1 ⊢
      have hc : 1 ≤ hv N K i ∧ (i + 1) / 2 ^ (hv N K i - 1) ≠ i / 2 ^ (hv N K i - 1) :=
        ⟨a1, fun h' => a2 (fill_const u a1 h')⟩
      rw [ite_eq_left hc] at p1 ⊢
      linarith
    · rw [max_eq_right h] at a1 ⊢
      have hc : 1 ≤ hv N K (i + 1) ∧ i / 2 ^ (hv N K (i + 1) - 1) ≠ (i + 1) / 2 ^ (hv N K (i + 1) - 1) :=
        ⟨a1, fun h' => a2 (fill_const u a1 h').symm⟩
      rw [ite_eq_left hc] at p2 ⊢
      linarith
  refine (sum_le_sum h3).trans ?_
  have hsub : jset N K u m ⊆ range m := filter_subset _ _
  refine (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => ?_).trans ?_
  · split_ifs <;> positivity
  rw [sum_add_distrib, ← sum_filter, ← sum_filter]
  linarith

/-- **Equation (3.8), deterministic part.** -/
theorem fill_jumps (u : ℕ → ℂ) (m : ℕ) :
    (∑ i ∈ jset N K u m, ‖fill N K u (i + 1) - fill N K u i‖) ^ 2 ≤
      16 * N.card * ∑ i ∈ jset N K u m, ‖fill N K u (i + 1) - fill N K u i‖ ^ 2 / 2 ^ jlev N K i := by
  have h := sum_sq_le_sum_mul_sum_of_sq_eq_mul (jset N K u m) (r := fun i => ‖fill N K u (i + 1) - fill N K u i‖)
    (f := fun i => (2 : ℝ) ^ jlev N K i) (g := fun i => ‖fill N K u (i + 1) - fill N K u i‖ ^ 2 / 2 ^ jlev N K i)
    (fun i _ => by positivity) (fun i _ => by positivity) (fun i _ => by field_simp)
  refine h.trans (mul_le_mul_of_nonneg_right (jset_weight u m) (sum_nonneg fun i _ => by positivity))

/-- On all other bonds the filled function is `u` at both ends, and both ends are good, or it is constant. -/
theorem fill_other (hK : 1 ≤ K) (hN : 4 * N.card ≤ 2 ^ (K - 1)) (u : ℕ → ℂ) {m i : ℕ} (hi : i ∈ range m)
    (h : i ∉ jset N K u m) : fill N K u (i + 1) = fill N K u i ∨
      (i ∉ N ∧ i + 1 ∉ N ∧ fill N K u i = u i ∧ fill N K u (i + 1) = u (i + 1)) := by
  classical
  by_cases h0 : fill N K u (i + 1) = fill N K u i
  · exact Or.inl h0
  · right
    have h1 : jlev N K i = 0 := by
      by_contra hc
      exact h (mem_filter.2 ⟨hi, by omega, h0⟩)
    unfold jlev at h1
    obtain ⟨a1, a2⟩ := fill_regular hK hN u (show hv N K i = 0 by omega)
    obtain ⟨b1, b2⟩ := fill_regular hK hN u (show hv N K (i + 1) = 0 by omega)
    exact ⟨a1, b1, a2, b2⟩

end SquareTJ.Large31.Fill
