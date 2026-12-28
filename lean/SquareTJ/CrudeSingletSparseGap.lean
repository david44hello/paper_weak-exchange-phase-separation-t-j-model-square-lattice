-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletSparseLine

/-!
# One line with gaps: the inequality (`SquareTJ.CrudeSinglet.line_gap_bound`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open scoped BigOperators Classical

variable {K : ℕ} {N : Finset ℕ}

lemma notMem_of_lv_zero {u : ℕ} (hu : u < 2 ^ K) (h : lv K N u = 0) : u ∉ N := by
  intro huN
  have hb : u ∈ N ∩ blk K 0 u :=
    Finset.mem_inter.mpr ⟨huN, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, rfl⟩⟩
  have hc : 1 ≤ (N ∩ blk K 0 u).card := Finset.card_pos.mpr ⟨u, hb⟩
  have := le_lv (K := K) (N := N) (u := u) (Nat.zero_le K) (by unfold Heavy; simp only [pow_zero]; omega)
  omega

lemma blkMean_zero {u : ℕ} (h : ℕ → ℂ) (hu : u < 2 ^ K) (hz : lv K N u = 0) :
    blkMean K N h u = h u := by
  have hs : blk K 0 u \ N = {u} := by
    ext v
    simp only [blk, pow_zero, Nat.div_one, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range,
      Finset.mem_singleton]
    constructor
    · exact fun hv => hv.1.2
    · rintro rfl; exact ⟨⟨hu, rfl⟩, notMem_of_lv_zero hu hz⟩
  unfold blkMean
  rw [hz, hs]; simp

lemma not_heavy_top (htop : 4 * N.card ≤ 2 ^ K) (u : ℕ) : ¬ Heavy K N K u := by
  unfold Heavy
  have := Finset.card_le_card (Finset.inter_subset_left (s₁ := N) (s₂ := blk K K u))
  omega

lemma lv_light (htop : 4 * N.card ≤ 2 ^ K) (u : ℕ) :
    lv K N u ≤ K ∧ ¬ Heavy K N (lv K N u) u := by
  have h1 : lv K N u ≤ K := by
    by_cases h0 : lv K N u = 0
    · omega
    · obtain ⟨h1, h2⟩ := lv_spec h0
      by_contra hlt
      have he : lv K N u - 1 = K := by omega
      rw [he] at h2
      exact not_heavy_top htop u h2
  exact ⟨h1, fun hh => by have := le_lv h1 hh; omega⟩

lemma sum_ends_le (j : ℕ) (U : Finset ℕ) (hU : ∀ u ∈ U, 2 ^ j ∣ u + 1) :
    ∑ u ∈ U, (N ∩ blk K j u).card ≤ N.card ∧ ∑ u ∈ U, (N ∩ blk K j (u + 1)).card ≤ N.card := by
  have hp : 0 < 2 ^ j := by positivity
  have hinj : ∀ u ∈ U, ∀ u' ∈ U, (u + 1) / 2 ^ j = (u' + 1) / 2 ^ j → u = u' := by
    intro u hu u' hu' h
    have h1 := Nat.div_mul_cancel (hU u hu)
    have h2 := Nat.div_mul_cancel (hU u' hu')
    rw [h] at h1
    omega
  constructor
  · rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_left)
    · intro u hu u' hu' hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv hv'
      have e1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
      have e2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv').2).2
      refine hne (hinj u hu u' hu' ?_)
      rw [Nat.succ_div, Nat.succ_div, ite_eq_left (hU u hu), ite_eq_left (hU u' hu'), ← e1, ← e2]
  · rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_left)
    · intro u hu u' hu' hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv hv'
      have e1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
      have e2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv').2).2
      exact hne (hinj u hu u' hu' (by rw [← e1, ← e2]))

/-- The total size of the blocks at the ends of the gaps. -/
lemma sum_len_le (htop : 4 * N.card ≤ 2 ^ K) (U : Finset ℕ)
    (hU : ∀ u ∈ U, 2 ^ (lv K N u - 1) ∣ u + 1 ∧ 2 ^ (lv K N (u + 1) - 1) ∣ u + 1)
    (hne : ∀ u ∈ U, ¬ (lv K N u = 0 ∧ lv K N (u + 1) = 0)) :
    ∑ u ∈ U, (2 ^ lv K N u + 2 ^ lv K N (u + 1)) ≤ 32 * K * N.card := by
  let a : ℕ → ℕ → ℕ := fun j u => if 2 ^ j ∣ u + 1 then 8 * (N ∩ blk K j u).card else 0
  let b : ℕ → ℕ → ℕ := fun j u => if 2 ^ j ∣ u + 1 then 8 * (N ∩ blk K j (u + 1)).card else 0
  have hA : ∀ u ∈ U, lv K N u ≠ 0 → 2 ^ lv K N u ≤ ∑ j ∈ Finset.range K, a j u := by
    intro u hu h0
    obtain ⟨_, hh⟩ := lv_spec h0
    have hle := (lv_light htop u).1
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => a j u) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (show lv K N u - 1 < K by omega)))
    simp only [a, ite_eq_left (hU u hu).1]
    unfold Heavy at hh
    have : 2 ^ lv K N u = 2 * 2 ^ (lv K N u - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have hB : ∀ u ∈ U, lv K N (u + 1) ≠ 0 → 2 ^ lv K N (u + 1) ≤ ∑ j ∈ Finset.range K, b j u := by
    intro u hu h0
    obtain ⟨_, hh⟩ := lv_spec h0
    have hle := (lv_light htop (u + 1)).1
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => b j u) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (show lv K N (u + 1) - 1 < K by omega)))
    simp only [b, ite_eq_left (hU u hu).2]
    unfold Heavy at hh
    have : 2 ^ lv K N (u + 1) = 2 * 2 ^ (lv K N (u + 1) - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have hterm : ∀ u ∈ U, 2 ^ lv K N u + 2 ^ lv K N (u + 1) ≤
      2 * (∑ j ∈ Finset.range K, a j u + ∑ j ∈ Finset.range K, b j u) := by
    intro u hu
    by_cases h0 : lv K N u = 0
    · have h1 : lv K N (u + 1) ≠ 0 := fun h => hne u hu ⟨h0, h⟩
      have h2 := hB u hu h1
      have h3 : 1 ≤ 2 ^ lv K N (u + 1) := Nat.one_le_two_pow
      rw [h0, pow_zero]; omega
    · have h2 := hA u hu h0
      by_cases h1 : lv K N (u + 1) = 0
      · have h3 : 1 ≤ 2 ^ lv K N u := Nat.one_le_two_pow
        rw [h1, pow_zero]; omega
      · have h3 := hB u hu h1; omega
  have hsa : ∑ u ∈ U, ∑ j ∈ Finset.range K, a j u ≤ K * (8 * N.card) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ (8 * N.card) fun j _ => ?_).trans (by simp)
    simp only [a]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ (sum_ends_le j _ fun u hu => (Finset.mem_filter.mp hu).2).1
  have hsb : ∑ u ∈ U, ∑ j ∈ Finset.range K, b j u ≤ K * (8 * N.card) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ (8 * N.card) fun j _ => ?_).trans (by simp)
    simp only [b]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ (sum_ends_le j _ fun u hu => (Finset.mem_filter.mp hu).2).2
  calc _ ≤ ∑ u ∈ U, 2 * (∑ j ∈ Finset.range K, a j u + ∑ j ∈ Finset.range K, b j u) :=
        Finset.sum_le_sum hterm
    _ = 2 * (∑ u ∈ U, ∑ j ∈ Finset.range K, a j u + ∑ u ∈ U, ∑ j ∈ Finset.range K, b j u) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * (K * (8 * N.card) + K * (8 * N.card)) := by omega
    _ = _ := by ring

/-- The squared differences between good places. -/
def goodDiff (N : Finset ℕ) (h : ℕ → ℂ) (v v' : ℕ) : ℝ :=
  if v ∉ N ∧ v' ∉ N then ‖h v - h v'‖ ^ 2 else 0

lemma goodDiff_nonneg (N : Finset ℕ) (h : ℕ → ℂ) (v v' : ℕ) : 0 ≤ goodDiff N h v v' := by
  unfold goodDiff; split_ifs <;> positivity

/-- One step between two blocks. -/
lemma step_le (htop : 4 * N.card ≤ 2 ^ K) (h : ℕ → ℂ) {u : ℕ} (hu : u + 1 < 2 ^ K) :
    ‖blkMean K N h (u + 1) - blkMean K N h u‖ ^ 2 ≤
      (16 / 9) * (1 / ((2 : ℝ) ^ lv K N u * 2 ^ lv K N (u + 1)) *
        ∑ v ∈ blk K (lv K N u) u, ∑ v' ∈ blk K (lv K N (u + 1)) (u + 1), goodDiff N h v v') := by
  obtain ⟨hk, hl⟩ := lv_light htop u
  obtain ⟨hk', hl'⟩ := lv_light htop (u + 1)
  have hA := card_good_ge hk (by omega : u < 2 ^ K) hl
  have hB := card_good_ge hk' hu hl'
  set A := blk K (lv K N u) u \ N
  set B := blk K (lv K N (u + 1)) (u + 1) \ N
  have hpa : (0 : ℝ) < 2 ^ lv K N u := by positivity
  have hpb : (0 : ℝ) < 2 ^ lv K N (u + 1) := by positivity
  have hAn : A.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (A.card : ℝ) := by linarith
    exact_mod_cast this)
  have hBn : B.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (B.card : ℝ) := by linarith
    exact_mod_cast this)
  have h1 := mean_sub_mean_sq_le hAn hBn h
  have hsum : ∑ v ∈ A, ∑ v' ∈ B, ‖h v - h v'‖ ^ 2 =
      ∑ v ∈ blk K (lv K N u) u, ∑ v' ∈ blk K (lv K N (u + 1)) (u + 1), goodDiff N h v v' := by
    have hin : ∀ v, ∑ v' ∈ blk K (lv K N (u + 1)) (u + 1), goodDiff N h v v' =
        if v ∉ N then ∑ v' ∈ B, ‖h v - h v'‖ ^ 2 else 0 := by
      intro v
      by_cases hv : v ∈ N
      · simp [goodDiff, hv]
      · simp only [goodDiff, hv, not_false_eq_true, true_and, ite_true]
        rw [← Finset.sum_filter, Finset.filter_notMem_eq_sdiff]
    simp_rw [hin]
    rw [← Finset.sum_filter, Finset.filter_notMem_eq_sdiff]
  rw [hsum] at h1
  set S := ∑ v ∈ blk K (lv K N u) u, ∑ v' ∈ blk K (lv K N (u + 1)) (u + 1), goodDiff N h v v'
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => goodDiff_nonneg _ _ _ _
  have hrev : ‖blkMean K N h (u + 1) - blkMean K N h u‖ ^ 2 =
      ‖(1 / (A.card : ℂ)) * ∑ v ∈ A, h v - (1 / (B.card : ℂ)) * ∑ v ∈ B, h v‖ ^ 2 := by
    rw [norm_sub_rev]; rfl
  rw [hrev]
  refine h1.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hS
  have hprod : (9 / 16 : ℝ) * (2 ^ lv K N u * 2 ^ lv K N (u + 1)) ≤ (A.card : ℝ) * B.card := by
    calc (9 / 16 : ℝ) * (2 ^ lv K N u * 2 ^ lv K N (u + 1))
        = (3 / 4 * 2 ^ lv K N u) * (3 / 4 * 2 ^ lv K N (u + 1)) := by ring
      _ ≤ _ := mul_le_mul hA hB (by positivity) (by positivity)
  calc 1 / ((A.card : ℝ) * B.card) ≤ 1 / ((9 / 16 : ℝ) * (2 ^ lv K N u * 2 ^ lv K N (u + 1))) :=
        one_div_le_one_div_of_le (by positivity) hprod
    _ = _ := by field_simp

/-- **One line with gaps.** Two places outside of the heavy blocks. -/
theorem line_gap_bound (htop : 4 * N.card ≤ 2 ^ K) (h : ℕ → ℂ) {s t : ℕ}
    (hs : s < 2 ^ K) (ht : t < 2 ^ K) (hs0 : lv K N s = 0) (ht0 : lv K N t = 0) :
    ‖h t - h s‖ ^ 2 ≤
      2 * 2 ^ K * ∑ u ∈ Finset.range (2 ^ K),
        (if u ∉ N ∧ u + 1 ∉ N ∧ u + 1 < 2 ^ K then ‖h (u + 1) - h u‖ ^ 2 else 0) +
      128 * K * N.card * kerSum K (goodDiff N h) := by
  wlog hst : s ≤ t generalizing s t
  · rw [norm_sub_rev]; exact this ht hs ht0 hs0 (by omega)
  let Δ : ℕ → ℂ := fun u => blkMean K N h (u + 1) - blkMean K N h u
  have htel : h t - h s = ∑ u ∈ Finset.Ico s t, Δ u := by
    rw [← blkMean_zero h hs hs0, ← blkMean_zero h ht ht0]
    exact (Finset.sum_Ico_sub (fun u => blkMean K N h u) hst).symm
  let reg : ℕ → Prop := fun u => lv K N u = 0 ∧ lv K N (u + 1) = 0
  let dv : ℕ → Prop := fun u => 2 ^ (lv K N u - 1) ∣ u + 1 ∧ 2 ^ (lv K N (u + 1) - 1) ∣ u + 1
  let A := (Finset.Ico s t).filter reg
  let B := ((Finset.Ico s t).filter fun u => ¬ reg u).filter dv
  have hlt : ∀ u ∈ Finset.Ico s t, u + 1 < 2 ^ K := fun u hu => by
    have := (Finset.mem_Ico.mp hu).2; omega
  have hsplit : ∑ u ∈ Finset.Ico s t, Δ u = ∑ u ∈ A, Δ u + ∑ u ∈ B, Δ u := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico s t) reg]
    congr 1
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnu => ?_
    have hnd : ¬ dv u := fun hd => hnu (Finset.mem_filter.mpr ⟨hu, hd⟩)
    rcases lv_step K N u with ⟨h1, h2⟩ | h3
    · change blkMean K N h (u + 1) - blkMean K N h u = 0
      unfold blkMean
      rw [← h1, blk_congr h2, sub_self]
    · exact absurd h3 hnd
  have hAle : ‖∑ u ∈ A, Δ u‖ ^ 2 ≤ 2 ^ K * ∑ u ∈ Finset.range (2 ^ K),
      (if u ∉ N ∧ u + 1 ∉ N ∧ u + 1 < 2 ^ K then ‖h (u + 1) - h u‖ ^ 2 else 0) := by
    have hcard : (A.card : ℝ) ≤ 2 ^ K := by
      have h1 : A.card ≤ (Finset.Ico s t).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Nat.card_Ico] at h1
      exact_mod_cast (show A.card ≤ 2 ^ K by omega)
    have hterm : ∑ u ∈ A, ‖Δ u‖ ^ 2 ≤ ∑ u ∈ Finset.range (2 ^ K),
        (if u ∉ N ∧ u + 1 ∉ N ∧ u + 1 < 2 ^ K then ‖h (u + 1) - h u‖ ^ 2 else 0) := by
      refine le_trans (Finset.sum_le_sum (g := fun u =>
        (if u ∉ N ∧ u + 1 ∉ N ∧ u + 1 < 2 ^ K then ‖h (u + 1) - h u‖ ^ 2 else 0)) fun u hu => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => ?_)
      · obtain ⟨hu1, h0, h1⟩ := Finset.mem_filter.mp hu
        have hl := hlt u hu1
        have hN := notMem_of_lv_zero (K := K) (N := N) (by omega) h0
        have hN' := notMem_of_lv_zero (K := K) (N := N) hl h1
        rw [ite_eq_left ⟨hN, hN', hl⟩]
        change ‖blkMean K N h (u + 1) - blkMean K N h u‖ ^ 2 ≤ _
        rw [blkMean_zero h (by omega) h0, blkMean_zero h hl h1]
      · have := hlt u (Finset.mem_filter.mp hu).1
        exact Finset.mem_range.mpr (by omega)
      · split_ifs <;> positivity
    calc ‖∑ u ∈ A, Δ u‖ ^ 2 ≤ (∑ u ∈ A, ‖Δ u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (A.card : ℝ) * ∑ u ∈ A, ‖Δ u‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ _ := mul_le_mul hcard hterm (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hBle : ‖∑ u ∈ B, Δ u‖ ^ 2 ≤ 64 * K * N.card * kerSum K (goodDiff N h) := by
    let len : ℕ → ℝ := fun u => (2 : ℝ) ^ lv K N u + 2 ^ lv K N (u + 1)
    have hlen0 : ∀ u, 0 < len u := fun u => by positivity
    have hlen : ∑ u ∈ B, len u ≤ 32 * K * N.card := by
      have := sum_len_le htop B (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun u hu => (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2)
      have h2 : ((∑ u ∈ B, (2 ^ lv K N u + 2 ^ lv K N (u + 1)) : ℕ) : ℝ) ≤
          ((32 * K * N.card : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h2
      exact h2
    let T : ℕ → ℕ → ℕ → ℝ := fun u k k' =>
      if 2 ^ (k - 1) ∣ u + 1 ∧ 2 ^ (k' - 1) ∣ u + 1 then
        1 / (((2 : ℝ) ^ k + 2 ^ k') * 2 ^ k * 2 ^ k') *
          ∑ v ∈ blk K k u, ∑ v' ∈ blk K k' (u + 1), goodDiff N h v v'
      else 0
    have hT0 : ∀ u k k', 0 ≤ T u k k' := fun u k k' => by
      simp only [T]
      split_ifs
      · exact mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => goodDiff_nonneg _ _ _ _)
      · exact le_rfl
    have hterm : ∀ u ∈ B, ‖Δ u‖ ^ 2 / len u ≤ (16 / 9) *
        ∑ k ∈ Finset.range (K + 1), ∑ k' ∈ Finset.range (K + 1), T u k k' := by
      intro u hu
      obtain ⟨hu1, hd⟩ := Finset.mem_filter.mp hu
      have hl := hlt u (Finset.mem_filter.mp hu1).1
      have h1 := step_le htop h hl
      have h2 : ‖Δ u‖ ^ 2 / len u ≤ (16 / 9) * T u (lv K N u) (lv K N (u + 1)) := by
        simp only [T]
        rw [ite_eq_left hd, div_le_iff₀ (hlen0 u)]
        refine h1.trans (le_of_eq ?_)
        simp only [len]
        have : (2 : ℝ) ^ lv K N u + 2 ^ lv K N (u + 1) ≠ 0 := (hlen0 u).ne'
        field_simp
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have hk := (lv_light htop u).1
      have hk' := (lv_light htop (u + 1)).1
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun k => ∑ k' ∈ Finset.range (K + 1), T u k k')
        (fun k _ => Finset.sum_nonneg fun k' _ => hT0 u k k') (Finset.mem_range.mpr (by omega :
          lv K N u < K + 1)))
      exact Finset.single_le_sum (f := fun k' => T u (lv K N u) k')
        (fun k' _ => hT0 u _ k') (Finset.mem_range.mpr (by omega : lv K N (u + 1) < K + 1))
    have hsum : ∑ u ∈ B, ‖Δ u‖ ^ 2 / len u ≤ (16 / 9) * kerSum K (goodDiff N h) := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ =>
        Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun k' _ => hT0 u k k'
      have := hlt u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
      exact Finset.mem_range.mpr (by omega)
    have hcs : (∑ u ∈ B, ‖Δ u‖) ^ 2 ≤ (∑ u ∈ B, len u) * ∑ u ∈ B, ‖Δ u‖ ^ 2 / len u :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul B (fun u _ => (hlen0 u).le)
        (fun u _ => div_nonneg (sq_nonneg _) (hlen0 u).le)
        (fun u _ => by rw [mul_div_cancel₀ _ (hlen0 u).ne'])
    have hsum0 : 0 ≤ ∑ u ∈ B, ‖Δ u‖ ^ 2 / len u :=
      Finset.sum_nonneg fun u _ => div_nonneg (sq_nonneg _) (hlen0 u).le
    have hker0 : 0 ≤ kerSum K (goodDiff N h) := by linarith [hsum0.trans hsum]
    calc ‖∑ u ∈ B, Δ u‖ ^ 2 ≤ (∑ u ∈ B, ‖Δ u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ _ := hcs
      _ ≤ (32 * K * N.card) * ((16 / 9) * kerSum K (goodDiff N h)) :=
          mul_le_mul hlen hsum hsum0 (by positivity)
      _ ≤ _ := by
          have : (0 : ℝ) ≤ K * N.card * kerSum K (goodDiff N h) := by positivity
          nlinarith
  have hab : ‖∑ u ∈ A, Δ u + ∑ u ∈ B, Δ u‖ ^ 2 ≤
      2 * ‖∑ u ∈ A, Δ u‖ ^ 2 + 2 * ‖∑ u ∈ B, Δ u‖ ^ 2 := by
    have h1 := norm_add_le (∑ u ∈ A, Δ u) (∑ u ∈ B, Δ u)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖∑ u ∈ A, Δ u‖ - ‖∑ u ∈ B, Δ u‖)]
  rw [htel, hsplit]
  refine hab.trans ?_
  linarith

lemma card_blk_le (K k u : ℕ) : (blk K k u).card ≤ 2 ^ k := by
  have hp : 0 < 2 ^ k := by positivity
  have hsub : blk K k u ⊆ Finset.Ico (u / 2 ^ k * 2 ^ k) (u / 2 ^ k * 2 ^ k + 2 ^ k) := by
    intro v hv
    have hq := (Finset.mem_filter.mp hv).2
    rw [Finset.mem_Ico, ← hq]
    exact ⟨Nat.div_mul_le_self v _, by have := Nat.lt_div_mul_add (a := v) hp; omega⟩
  simpa using Finset.card_le_card hsub

/-- The number of the multiples of `M` near `z`. -/
lemma card_near_mult_le (K C z M : ℕ) (hM : 0 < M) :
    ((Finset.range (2 ^ K)).filter fun u =>
      M ∣ u + 1 ∧ z ≤ u + (4 * M + C) ∧ u ≤ z + (4 * M + C)).card ≤ 2 * C + 9 := by
  let X := z + 1 - (4 * M + C)
  have hmap : ∀ u ∈ (Finset.range (2 ^ K)).filter (fun u =>
      M ∣ u + 1 ∧ z ≤ u + (4 * M + C) ∧ u ≤ z + (4 * M + C)),
      (u + 1) / M ∈ Finset.Icc (X / M) (X / M + (8 + 2 * C)) := by
    intro u hu
    obtain ⟨_, _, h1, h2⟩ := Finset.mem_filter.mp hu
    rw [Finset.mem_Icc]
    refine ⟨Nat.div_le_div_right (by omega), ?_⟩
    rw [← Nat.add_mul_div_right _ _ hM]
    refine Nat.div_le_div_right ?_
    have h3 : 2 * C ≤ 2 * C * M := Nat.le_mul_of_pos_right _ hM
    have h4 : (8 + 2 * C) * M = 8 * M + 2 * C * M := by ring
    omega
  refine (Finset.card_le_card_of_injOn (fun u => (u + 1) / M) hmap ?_).trans (by simp; omega)
  intro u hu u' hu' he
  have h1 := Nat.div_mul_cancel (Finset.mem_filter.mp hu).2.1
  have h2 := Nat.div_mul_cancel (Finset.mem_filter.mp hu').2.1
  dsimp only at he
  rw [he] at h1
  omega

/-- The blocks near one place: the paths between the places of `kerSum`, with the cost of their
length, use an edge at the place `z` at most `C (K + 1) ^ 2` times. -/
theorem kerSum_near_le (K C z : ℕ) :
    kerSum K (fun v v' => if z ≤ max v v' + C ∧ min v v' ≤ z + C then
      1 + |(v : ℝ) - v'| else 0) ≤ (2 * C + 9) * ((K : ℝ) + 1) ^ 2 := by
  let M : ℕ → ℕ → ℕ := fun k k' => 2 ^ (max k k' - 1)
  have hterm : ∀ u k k' : ℕ,
      (if 2 ^ (k - 1) ∣ u + 1 ∧ 2 ^ (k' - 1) ∣ u + 1 then
        1 / (((2 : ℝ) ^ k + 2 ^ k') * 2 ^ k * 2 ^ k') *
          ∑ v ∈ blk K k u, ∑ v' ∈ blk K k' (u + 1),
            (if z ≤ max v v' + C ∧ min v v' ≤ z + C then 1 + |(v : ℝ) - v'| else 0)
      else 0) ≤ if M k k' ∣ u + 1 ∧ z ≤ u + (4 * M k k' + C) ∧ u ≤ z + (4 * M k k' + C) then
        (1 : ℝ) else 0 := by
    intro u k k'
    by_cases hd : 2 ^ (k - 1) ∣ u + 1 ∧ 2 ^ (k' - 1) ∣ u + 1
    swap
    · rw [ite_eq_right hd]; split_ifs <;> norm_num
    rw [ite_eq_left hd]
    have hMd : M k k' ∣ u + 1 := by
      rcases le_total k k' with h | h
      · simp only [M, max_eq_right h]; exact hd.2
      · simp only [M, max_eq_left h]; exact hd.1
    have hpow : ∀ i, i ≤ max k k' → 2 ^ i ≤ 2 * M k k' := by
      intro i hi
      calc 2 ^ i ≤ 2 ^ (max k k' - 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = _ := by simp only [M]; ring
    have hk := hpow k (le_max_left _ _)
    have hk' := hpow k' (le_max_right _ _)
    have hv : ∀ v ∈ blk K k u, ∀ v' ∈ blk K k' (u + 1),
        (if z ≤ max v v' + C ∧ min v v' ≤ z + C then 1 + |(v : ℝ) - v'| else 0) ≤
        if z ≤ u + (4 * M k k' + C) ∧ u ≤ z + (4 * M k k' + C) then (2 : ℝ) ^ k + 2 ^ k' else 0 := by
      intro v hv v' hv'
      have h1 := mem_blk_bounds hv
      have h2 := mem_blk_bounds hv'
      have hpos : (0 : ℝ) ≤ 2 ^ k + 2 ^ k' := by positivity
      by_cases hz : z ≤ max v v' + C ∧ min v v' ≤ z + C
      · rw [ite_eq_left hz, ite_eq_left (by omega)]
        have h3 : v + 1 ≤ v' + (2 ^ k + 2 ^ k') := by omega
        have h4 : v' + 1 ≤ v + (2 ^ k + 2 ^ k') := by omega
        have h3' : (v : ℝ) + 1 ≤ v' + (2 ^ k + 2 ^ k') := by exact_mod_cast h3
        have h4' : (v' : ℝ) + 1 ≤ v + (2 ^ k + 2 ^ k') := by exact_mod_cast h4
        have : |(v : ℝ) - v'| ≤ 2 ^ k + 2 ^ k' - 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      · rw [ite_eq_right hz]; split_ifs <;> positivity
    have hsum := Finset.sum_le_sum fun v hvm => Finset.sum_le_sum fun v' hvm' => hv v hvm v' hvm'
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    by_cases hn : z ≤ u + (4 * M k k' + C) ∧ u ≤ z + (4 * M k k' + C)
    · rw [ite_eq_left ⟨hMd, hn⟩]
      rw [ite_eq_left hn] at hsum
      have hc : ((blk K k u).card : ℝ) ≤ 2 ^ k := by exact_mod_cast card_blk_le K k u
      have hc' : ((blk K k' (u + 1)).card : ℝ) ≤ 2 ^ k' := by exact_mod_cast card_blk_le K k' (u + 1)
      have hpos : (0 : ℝ) < 2 ^ k + 2 ^ k' := by positivity
      have h5 : ((blk K k u).card : ℝ) * (((blk K k' (u + 1)).card : ℝ) * (2 ^ k + 2 ^ k')) ≤
          2 ^ k * (2 ^ k' * (2 ^ k + 2 ^ k')) :=
        mul_le_mul hc (mul_le_mul_of_nonneg_right hc' hpos.le) (by positivity) (by positivity)
      rw [one_div_mul_eq_div, div_le_one (by positivity)]
      linarith [hsum.trans h5]
    · rw [ite_eq_right hn] at hsum
      rw [ite_eq_right fun h => hn h.2]
      simp only [mul_zero] at hsum
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum
  unfold kerSum
  calc _ ≤ ∑ u ∈ Finset.range (2 ^ K), ∑ k ∈ Finset.range (K + 1), ∑ k' ∈ Finset.range (K + 1),
        (if M k k' ∣ u + 1 ∧ z ≤ u + (4 * M k k' + C) ∧ u ≤ z + (4 * M k k' + C) then
          (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ =>
          hterm u k k'
    _ = ∑ k ∈ Finset.range (K + 1), ∑ k' ∈ Finset.range (K + 1), ∑ u ∈ Finset.range (2 ^ K),
        (if M k k' ∣ u + 1 ∧ z ≤ u + (4 * M k k' + C) ∧ u ≤ z + (4 * M k k' + C) then
          (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ ≤ ∑ _k ∈ Finset.range (K + 1), ∑ _k' ∈ Finset.range (K + 1), ((2 * C + 9 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => ?_
        rw [Finset.sum_boole]
        exact_mod_cast card_near_mult_le K C z (M k k') (by simp only [M]; positivity)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring

end SquareTJ.CrudeSinglet
