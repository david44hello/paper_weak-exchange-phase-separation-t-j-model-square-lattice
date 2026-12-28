-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FillRun
import Mathlib

/-!
# The jumps on all lines as a sum over sites (`SquareTJ.Large31FillSum`)

`jumpTotal_le` is the pointwise part of `GapSum`, for one label: the jumps on all good lines are at most a sum over the levels and over the
sites `z` of the squared differences between `z` and `z + r e_a`, with the weight `endQ` of the ends.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardPlane WeakExchange.Flex
open scoped BigOperators

variable [Mesh] {L : ℕ} [NeZero L]

open Classical in
/-- The squared difference between `z` and `z + r e_a`, if both sites lie in one cell and none of them is bad. -/
def diffT (l : ℕ) (v : T2 L) (a : Fin 2) (bad : T2 L → Prop) (U : T2 L → ℂ) (z : T2 L) (r : ℤ) : ℝ :=
  if cellIdx l v z = cellIdx l v (z + Pi.single a (r : ZMod L)) ∧ ¬bad z ∧ ¬bad (z + Pi.single a (r : ZMod L)) then ‖U (z + Pi.single a (r : ZMod L)) - U z‖ ^ 2 else 0

lemma diffT_nonneg (l : ℕ) (v : T2 L) (a : Fin 2) (bad : T2 L → Prop) (U : T2 L → ℂ) (z : T2 L) (r : ℤ) : 0 ≤ diffT l v a bad U z r := by
  unfold diffT; split_ifs <;> positivity

/-- All sites of the line are reached from one of them in the direction `a`. -/
lemma onLine_add (l : ℕ) (v : T2 L) (a : Fin 2) (s : T2 L) (x y : ℕ) :
    onLine l v a s y + Pi.single a ((((fold (lenS l v a s) x : ℤ) - fold (lenS l v a s) y : ℤ)) : ZMod L) = onLine l v a s x := by
  unfold onLine Ln.stp
  rw [add_assoc, ← Pi.single_add]
  congr 2
  push_cast
  ring

/-- The pairs with one fixed site `y` of a line. -/
lemma anchor_sum {l K ρ : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (hK : 2 ^ K ≤ 16 * l) (v : T2 L) (a : Fin 2) (bad : T2 L → Prop) (U : T2 L → ℂ)
    (s : T2 L) (hs : cellPos l v a s = 0) (y : ℕ) (hy : ¬bad (onLine l v a s y)) (X : Finset ℕ) (hX : ∀ x ∈ X, x < 2 ^ K ∧ ¬bad (onLine l v a s x) ∧
      |(x : ℤ) - y| ≤ ρ) :
    ∑ x ∈ X, ‖U (onLine l v a s x) - U (onLine l v a s y)‖ ^ 2 ≤
      18 * ∑ r ∈ Finset.Icc (-(ρ : ℤ)) ρ, diffT l v a bad U (onLine l v a s y) r := by
  classical
  set d := lenS l v a s with hd
  have hdl : l ≤ d := (lenCell_bounds l L a.val _ hl (by omega)).1
  have hd1 : 1 ≤ d := hl.trans hdl
  set R : ℕ → ℤ := fun x => (fold d x : ℤ) - fold d y with hR
  have h1 : ∀ x ∈ X, ‖U (onLine l v a s x) - U (onLine l v a s y)‖ ^ 2 = diffT l v a bad U (onLine l v a s y) (R x) := by
    intro x hx
    have e := onLine_add l v a s x y
    unfold diffT
    rw [show ((R x : ℤ) : ZMod L) = ((((fold (lenS l v a s) x : ℤ) - fold (lenS l v a s) y : ℤ)) : ZMod L) from rfl, e,
      ite_eq_left ⟨(onLine_cell hl hL v a s hs y).1.trans (onLine_cell hl hL v a s hs x).1.symm, hy, (hX x hx).2.1⟩]
  have hmap : ∀ x ∈ X, R x ∈ Finset.Icc (-(ρ : ℤ)) ρ := fun x hx =>
    Finset.mem_Icc.2 (abs_le.1 ((fold_dist hd1 x y).trans (hX x hx).2.2))
  rw [Finset.sum_congr rfl h1, ← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have h2 : ∑ x ∈ X.filter (fun x => R x = r), diffT l v a bad U (onLine l v a s y) (R x) =
      ((X.filter fun x => R x = r).card : ℝ) * diffT l v a bad U (onLine l v a s y) r := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
  rw [h2]
  refine mul_le_mul_of_nonneg_right ?_ (diffT_nonneg _ _ _ _ _ _ _)
  have h3 : (X.filter fun x => R x = r) ⊆ X.filter fun x => fold d x = ((fold d y : ℤ) + r).toNat := by
    intro x hx
    obtain ⟨m1, m2⟩ := Finset.mem_filter.1 hx
    refine Finset.mem_filter.2 ⟨m1, ?_⟩
    simp only [hR] at m2
    omega
  have h4 := (Finset.card_le_card h3).trans (fold_fiber hd1 _ X fun x hx => (hX x hx).1.trans_le (hK.trans (by omega)))
  exact_mod_cast h4

/-- The levels and the block of the anchor: the smaller one of the two blocks at the bond `(i, i + 1)`. -/
def ancB (k k' i : ℕ) : Finset ℕ :=
  if k' ≤ k then Finset.Ico (2 ^ k' * ((i + 1) / 2 ^ k')) (2 ^ k' * ((i + 1) / 2 ^ k') + 2 ^ k') else
    Finset.Ico (2 ^ k * (i / 2 ^ k)) (2 ^ k * (i / 2 ^ k) + 2 ^ k)

/-- One bond: the pairs of good sites in the two blocks, as a sum over the sites of the smaller block. -/
lemma pairS_le {l K : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (hK : 2 ^ K ≤ 16 * l) (v : T2 L) (a : Fin 2) (bad : T2 L → Prop) (U : T2 L → ℂ)
    (s : T2 L) (hs : cellPos l v a s = 0) {k k' i : ℕ} (hk : k ≤ K) (hk' : k' ≤ K) (hi : i + 1 < 2 ^ K) :
    Fill.pairS (lineBad l v a K bad s) (fun p => U (onLine l v a s p)) k k' i ≤
      18 * ∑ y ∈ ancB k k' i, ∑ r ∈ Finset.Icc (-((2 ^ (max k k' + 1) : ℕ) : ℤ)) ((2 ^ (max k k' + 1) : ℕ) : ℤ),
        diffT l v a bad U (onLine l v a s y) r := by
  classical
  have hlt : ∀ {x j n : ℕ}, x / 2 ^ n = j / 2 ^ n → n ≤ K → j < 2 ^ K → x < 2 ^ K := by
    intro x j n h hn hj
    have h1 := Fill.block_mono h hn
    rw [Nat.div_eq_of_lt hj] at h1
    exact (Nat.div_eq_zero_iff.1 h1).resolve_left (by positivity)
  have hgood : ∀ {x j n : ℕ}, x ∈ Fill.goodIn (lineBad l v a K bad s) n j → n ≤ K → j < 2 ^ K → x < 2 ^ K ∧ ¬bad (onLine l v a s x) := by
    intro x j n hx hn hj
    obtain ⟨h1, h2⟩ := Fill.mem_goodIn.1 hx
    have h3 := hlt h1 hn hj
    exact ⟨h3, fun hb => h2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 h3, hb⟩)⟩
  have hnn : ∀ y, 0 ≤ ∑ r ∈ Finset.Icc (-((2 ^ (max k k' + 1) : ℕ) : ℤ)) ((2 ^ (max k k' + 1) : ℕ) : ℤ), diffT l v a bad U (onLine l v a s y) r :=
    fun y => Finset.sum_nonneg fun r _ => diffT_nonneg _ _ _ _ _ _ _
  unfold Fill.pairS ancB
  by_cases h : k' ≤ k
  · rw [ite_eq_left h, Finset.mul_sum]
    refine (Finset.sum_le_sum fun y hy => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ => mul_nonneg (by norm_num) (hnn y))
    have h1 := anchor_sum hl hL hK (ρ := 2 ^ (max k k' + 1)) v a bad U s hs y (hgood hy hk' hi).2 (Fill.goodIn (lineBad l v a K bad s) k i)
      fun x hx => ⟨(hgood hx hk (by omega)).1, (hgood hx hk (by omega)).2, by exact_mod_cast Fill.pair_dist hx hy⟩
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h1
    rw [norm_sub_rev]
  · rw [ite_eq_right h, Finset.mul_sum, Finset.sum_comm]
    refine (Finset.sum_le_sum fun x hx => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ => mul_nonneg (by norm_num) (hnn y))
    exact anchor_sum hl hL hK (ρ := 2 ^ (max k k' + 1)) v a bad U s hs x (hgood hx hk (by omega)).2 (Fill.goodIn (lineBad l v a K bad s) k' (i + 1))
      fun y hy => ⟨(hgood hy hk' hi).1, (hgood hy hk' hi).2, by rw [abs_sub_comm]; exact_mod_cast Fill.pair_dist hx hy⟩

open Classical in
/-- The weight of a site: the number of the pairs of an end `i` and a site of the smaller block that lie at `z`. -/
def endQ (l : ℕ) (a : Fin 2) (k k' : ℕ) (v z : T2 L) : ℝ :=
  ∑ i ∈ (Finset.range (2 * l)).filter (fun i => 2 ^ (max k k' - 1) ∣ i + 1), ∑ y ∈ ancB k k' i,
    if fold (lenS l v a z) y = cellPos l v a z then (1 : ℝ) else 0

/-- **The jumps on all good lines, for one label.** -/
theorem jumpTotal_le {l K : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (hK1 : 1 ≤ K) (hKl : 2 * l ≤ 2 ^ K) (hK : 2 ^ K ≤ 16 * l) (v : T2 L) (a : Fin 2)
    (bad : T2 L → Prop) (U : T2 L → ℂ) :
    jumpTotal l v a K bad U ≤ 36 * ∑ k ∈ Finset.range (K + 1), ∑ k' ∈ Finset.range (K + 1), ((2 : ℝ) ^ (max k k' + k + k'))⁻¹ *
      ∑ z : T2 L, endQ l a k k' v z * ∑ r ∈ Finset.Icc (-((2 ^ (max k k' + 1) : ℕ) : ℤ)) ((2 ^ (max k k' + 1) : ℕ) : ℤ), diffT l v a bad U z r := by
  classical
  set H : ℕ → ℕ → T2 L → ℝ := fun k k' z =>
    ∑ r ∈ Finset.Icc (-((2 ^ (max k k' + 1) : ℕ) : ℤ)) ((2 ^ (max k k' + 1) : ℕ) : ℤ), diffT l v a bad U z r with hH
  have hH0 : ∀ k k' z, 0 ≤ H k k' z := fun k k' z => Finset.sum_nonneg fun r _ => diffT_nonneg _ _ _ _ _ _ _
  set I : ℕ → ℕ → Finset ℕ := fun k k' => (Finset.range (2 * l)).filter (fun i => 2 ^ (max k k' - 1) ∣ i + 1) with hI
  -- one line
  have h1 : ∀ s : T2 L, (if cellPos l v a s = 0 ∧ 4 * (lineBad l v a K bad s).card ≤ 2 ^ (K - 1) then
      ∑ i ∈ Fill.jset (lineBad l v a K bad s) K (fun p => U (onLine l v a s p)) (lenS l v a s - 1),
        ‖Fill.fill (lineBad l v a K bad s) K (fun p => U (onLine l v a s p)) (i + 1) -
          Fill.fill (lineBad l v a K bad s) K (fun p => U (onLine l v a s p)) i‖ ^ 2 / 2 ^ Fill.jlev (lineBad l v a K bad s) K i
      else 0) ≤ ∑ k ∈ Finset.range (K + 1), ∑ k' ∈ Finset.range (K + 1), ((2 : ℝ) ^ (max k k' + k + k'))⁻¹ *
        (36 * ∑ i ∈ I k k', ∑ y ∈ ancB k k' i, if cellPos l v a s = 0 then H k k' (onLine l v a s y) else 0) := by
    intro s
    have hnn : 0 ≤ ∑ k ∈ Finset.range (K + 1), ∑ k' ∈ Finset.range (K + 1), ((2 : ℝ) ^ (max k k' + k + k'))⁻¹ *
        (36 * ∑ i ∈ I k k', ∑ y ∈ ancB k k' i, if cellPos l v a s = 0 then H k k' (onLine l v a s y) else 0) := by
      refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun k' _ => mul_nonneg (by positivity) (mul_nonneg (by norm_num) ?_)
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun y _ => ?_
      split_ifs
      · exact hH0 _ _ _
      · exact le_rfl
    by_cases h : cellPos l v a s = 0 ∧ 4 * (lineBad l v a K bad s).card ≤ 2 ^ (K - 1)
    · rw [ite_eq_left h]
      refine (Fill.jump_majorant hK1 h.2 _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k' hk' => ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hd := (lenCell_bounds l L a.val (cellIdx l v s a).val hl (by omega)).2
      have hsub : (Finset.range (lenS l v a s - 1)).filter (fun i => 2 ^ (max k k' - 1) ∣ i + 1) ⊆ I k k' :=
        Finset.filter_subset_filter _ (Finset.range_subset_range.2 (by unfold lenS; omega))
      have h2 : ∑ i ∈ (Finset.range (lenS l v a s - 1)).filter (fun i => 2 ^ (max k k' - 1) ∣ i + 1),
          Fill.pairS (lineBad l v a K bad s) (fun p => U (onLine l v a s p)) k k' i ≤
          ∑ i ∈ I k k', 18 * ∑ y ∈ ancB k k' i, H k k' (onLine l v a s y) := by
        refine (Finset.sum_le_sum fun i hi => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ => hH0 _ _ _))
        have hi' := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
        unfold lenS at hi'
        exact pairS_le hl hL hK v a bad U s h.1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk')) (by omega)
      rw [← Finset.mul_sum] at h2
      simp only [ite_eq_left h.1]
      linarith
    · rw [ite_eq_right h]; exact hnn
  unfold jumpTotal
  refine (Finset.sum_le_sum fun s _ => h1 s).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k' _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm 36]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
  rw [Finset.sum_comm]
  have e : ∑ z : T2 L, endQ l a k k' v z * H k k' z = ∑ i ∈ I k k', ∑ y ∈ ancB k k' i, ∑ z : T2 L,
      if fold (lenS l v a z) y = cellPos l v a z then H k k' z else 0 := by
    unfold endQ
    simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  change _ ≤ ∑ z : T2 L, endQ l a k k' v z * H k k' z
  rw [e]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun y _ => line_reindex hl hL v a y (H k k') (hH0 k k')

end SquareTJ.Large31
