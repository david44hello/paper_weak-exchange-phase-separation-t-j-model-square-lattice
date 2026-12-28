-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# One line with gaps (`SquareTJ.CrudeSinglet`), for Section 4.4

`N` is the set of the bad places on the line `[0, 2 ^ K)`. A dyadic block is heavy if more than a
quarter of its places are bad. `line_gap_bound` compares two places of a function `h` that lie in no
heavy block. The first sum contains only steps between neighbours that are not bad. The second sum
`kerSum` is a sum over a fixed family of pairs of blocks, which does not depend on `N`, so an edge
that is used by the paths between the places occurs at most `C (K + 1) ^ 2` times (`kerSum_near_le`).
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open scoped BigOperators Classical

/-- The dyadic block of size `2 ^ k` that contains `u`. -/
def blk (K k u : ℕ) : Finset ℕ := (Finset.range (2 ^ K)).filter fun v => v / 2 ^ k = u / 2 ^ k

/-- More than a quarter of the block is bad. -/
def Heavy (K : ℕ) (N : Finset ℕ) (k u : ℕ) : Prop := 2 ^ k < 4 * (N ∩ blk K k u).card

/-- One more than the largest size of a heavy block that contains `u`, and `0` if there is none. -/
def lv (K : ℕ) (N : Finset ℕ) (u : ℕ) : ℕ :=
  (Finset.range (K + 1)).sup fun k => if Heavy K N k u then k + 1 else 0

lemma div_pow_mono {u v j k : ℕ} (h : u / 2 ^ j = v / 2 ^ j) (hjk : j ≤ k) :
    u / 2 ^ k = v / 2 ^ k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

lemma blk_congr {K k u v : ℕ} (h : u / 2 ^ k = v / 2 ^ k) : blk K k u = blk K k v := by
  unfold blk; rw [h]

lemma heavy_congr {K k u v : ℕ} {N : Finset ℕ} (h : u / 2 ^ k = v / 2 ^ k) :
    Heavy K N k u ↔ Heavy K N k v := by
  unfold Heavy; rw [blk_congr h]

lemma le_lv {K k u : ℕ} {N : Finset ℕ} (hk : k ≤ K) (h : Heavy K N k u) : k + 1 ≤ lv K N u := by
  have := Finset.le_sup (f := fun k => if Heavy K N k u then k + 1 else 0)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  simpa [h, lv] using this

lemma lv_spec {K u : ℕ} {N : Finset ℕ} (h : lv K N u ≠ 0) :
    lv K N u - 1 ≤ K ∧ Heavy K N (lv K N u - 1) u := by
  obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup (Finset.range (K + 1)) ⟨0, by simp⟩
    (fun k => if Heavy K N k u then k + 1 else 0)
  change lv K N u = _ at he
  by_cases hh : Heavy K N k u
  · simp only [hh, ite_true] at he
    rw [he]
    exact ⟨by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hk, by simpa using hh⟩
  · simp only [hh, ite_false] at he
    exact absurd he h

lemma lv_le_of_same {K u v j : ℕ} {N : Finset ℕ} (hj : j ≤ K) (hh : Heavy K N j u)
    (h : u / 2 ^ j = v / 2 ^ j) : lv K N u ≤ lv K N v := by
  refine Finset.sup_le fun k hk => ?_
  have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  split_ifs with hku
  · by_cases hjk : j ≤ k
    · exact le_lv hkK ((heavy_congr (div_pow_mono h hjk)).mp hku)
    · exact le_trans (by omega) (le_lv hj ((heavy_congr h).mp hh))
  · exact Nat.zero_le _

lemma lv_eq_of_same {K u v j : ℕ} {N : Finset ℕ} (hj : j ≤ K) (hh : Heavy K N j u)
    (h : u / 2 ^ j = v / 2 ^ j) : lv K N u = lv K N v :=
  le_antisymm (lv_le_of_same hj hh h) (lv_le_of_same hj ((heavy_congr h).mp hh) h.symm)

/-- Two neighbours lie in the same maximal heavy block, or the block of each one ends between them. -/
lemma lv_step (K : ℕ) (N : Finset ℕ) (u : ℕ) :
    (lv K N u = lv K N (u + 1) ∧ u / 2 ^ lv K N u = (u + 1) / 2 ^ lv K N u) ∨
      (2 ^ (lv K N u - 1) ∣ u + 1 ∧ 2 ^ (lv K N (u + 1) - 1) ∣ u + 1) := by
  have key : ∀ j, ¬ 2 ^ j ∣ u + 1 → u / 2 ^ j = (u + 1) / 2 ^ j := fun j hj => by
    rw [Nat.succ_div, ite_eq_right hj, add_zero]
  by_cases h1 : 2 ^ (lv K N u - 1) ∣ u + 1
  · by_cases h2 : 2 ^ (lv K N (u + 1) - 1) ∣ u + 1
    · exact Or.inr ⟨h1, h2⟩
    · left
      have hne : lv K N (u + 1) ≠ 0 := fun h0 => h2 (by simp [h0])
      obtain ⟨hK, hh⟩ := lv_spec hne
      have he := lv_eq_of_same hK hh (key _ h2).symm
      exact ⟨he.symm, div_pow_mono (key _ h2) (by omega)⟩
  · left
    have hne : lv K N u ≠ 0 := fun h0 => h1 (by simp [h0])
    obtain ⟨hK, hh⟩ := lv_spec hne
    have he := lv_eq_of_same hK hh (key _ h1)
    exact ⟨he, div_pow_mono (key _ h1) (by omega)⟩

lemma blk_eq_Ico {K k u : ℕ} (hk : k ≤ K) (hu : u < 2 ^ K) :
    blk K k u = Finset.Ico (u / 2 ^ k * 2 ^ k) (u / 2 ^ k * 2 ^ k + 2 ^ k) := by
  have hp : 0 < 2 ^ k := by positivity
  have hK : 2 ^ K = 2 ^ (K - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  have hq : u / 2 ^ k + 1 ≤ 2 ^ (K - k) := (Nat.div_lt_iff_lt_mul hp).mpr (hK ▸ hu)
  have hle : u / 2 ^ k * 2 ^ k + 2 ^ k ≤ 2 ^ K := by
    rw [hK]; calc _ = (u / 2 ^ k + 1) * 2 ^ k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hq
  ext v
  simp only [blk, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨_, hv⟩
    rw [← hv]
    exact ⟨Nat.div_mul_le_self v _, by have := Nat.lt_div_mul_add (a := v) hp; omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    refine Nat.div_eq_of_lt_le h1 ?_
    calc v < _ := h2
      _ = (u / 2 ^ k + 1) * 2 ^ k := by ring

lemma card_blk {K k u : ℕ} (hk : k ≤ K) (hu : u < 2 ^ K) : (blk K k u).card = 2 ^ k := by
  rw [blk_eq_Ico hk hu]; simp

lemma mem_blk_bounds {K k u v : ℕ} (hv : v ∈ blk K k u) : u < v + 2 ^ k ∧ v < u + 2 ^ k := by
  have hp : 0 < 2 ^ k := by positivity
  have hq := (Finset.mem_filter.mp hv).2
  have h1 := Nat.div_mul_le_self v (2 ^ k)
  have h2 := Nat.div_mul_le_self u (2 ^ k)
  have h3 := Nat.lt_div_mul_add (a := v) hp
  have h4 := Nat.lt_div_mul_add (a := u) hp
  rw [hq] at h1 h3
  omega

/-- A block that is not heavy has at least three quarters of good places. -/
lemma card_good_ge {K k u : ℕ} {N : Finset ℕ} (hk : k ≤ K) (hu : u < 2 ^ K)
    (h : ¬ Heavy K N k u) : (3 / 4 : ℝ) * 2 ^ k ≤ ((blk K k u \ N).card : ℝ) := by
  have h1 : (blk K k u \ N).card + (N ∩ blk K k u).card = 2 ^ k := by
    rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter, card_blk hk hu]
  unfold Heavy at h
  have h2 : (((blk K k u \ N).card : ℝ)) + ((N ∩ blk K k u).card : ℝ) = 2 ^ k := by exact_mod_cast h1
  have h3 : (4 : ℝ) * ((N ∩ blk K k u).card : ℝ) ≤ 2 ^ k := by exact_mod_cast not_lt.mp h
  linarith

/-- The mean of `h` over the good places of the block at the level `lv`. -/
def blkMean (K : ℕ) (N : Finset ℕ) (h : ℕ → ℂ) (u : ℕ) : ℂ :=
  (1 / ((blk K (lv K N u) u \ N).card : ℂ)) * ∑ v ∈ blk K (lv K N u) u \ N, h v

/-- The difference of two means, in square, is at most the mean of the squares. -/
lemma mean_sub_mean_sq_le {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty) (h : ℕ → ℂ) :
    ‖(1 / (A.card : ℂ)) * ∑ v ∈ A, h v - (1 / (B.card : ℂ)) * ∑ v ∈ B, h v‖ ^ 2 ≤
      1 / ((A.card : ℝ) * B.card) * ∑ v ∈ A, ∑ v' ∈ B, ‖h v - h v'‖ ^ 2 := by
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hB0 : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hAc : (A.card : ℂ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hBc : (B.card : ℂ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  have he : (1 / (A.card : ℂ)) * ∑ v ∈ A, h v - (1 / (B.card : ℂ)) * ∑ v ∈ B, h v =
      (1 / ((A.card : ℂ) * B.card)) * ∑ q ∈ A ×ˢ B, (h q.1 - h q.2) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    field_simp
  rw [he, norm_mul, mul_pow]
  have hcs : ‖∑ q ∈ A ×ˢ B, (h q.1 - h q.2)‖ ^ 2 ≤
      ((A.card : ℝ) * B.card) * ∑ q ∈ A ×ˢ B, ‖h q.1 - h q.2‖ ^ 2 := by
    calc ‖∑ q ∈ A ×ˢ B, (h q.1 - h q.2)‖ ^ 2 ≤ (∑ q ∈ A ×ˢ B, ‖h q.1 - h q.2‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((A ×ˢ B).card : ℝ) * ∑ q ∈ A ×ˢ B, ‖h q.1 - h q.2‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = _ := by rw [Finset.card_product]; push_cast; ring
  have hn : ‖(1 / ((A.card : ℂ) * B.card))‖ = 1 / ((A.card : ℝ) * B.card) := by
    rw [norm_div, norm_mul, norm_one, Complex.norm_natCast, Complex.norm_natCast]
  rw [hn, ← Finset.sum_product']
  calc (1 / ((A.card : ℝ) * B.card)) ^ 2 * ‖∑ q ∈ A ×ˢ B, (h q.1 - h q.2)‖ ^ 2
      ≤ (1 / ((A.card : ℝ) * B.card)) ^ 2 *
          (((A.card : ℝ) * B.card) * ∑ q ∈ A ×ˢ B, ‖h q.1 - h q.2‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = _ := by field_simp

/-- The fixed family of pairs of blocks. -/
def kerSum (K : ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
  ∑ u ∈ Finset.range (2 ^ K), ∑ k ∈ Finset.range (K + 1), ∑ k' ∈ Finset.range (K + 1),
    if 2 ^ (k - 1) ∣ u + 1 ∧ 2 ^ (k' - 1) ∣ u + 1 then
      1 / (((2 : ℝ) ^ k + 2 ^ k') * 2 ^ k * 2 ^ k') *
        ∑ v ∈ blk K k u, ∑ v' ∈ blk K k' (u + 1), F v v'
    else 0

end SquareTJ.CrudeSinglet
