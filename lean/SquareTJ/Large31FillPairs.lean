-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FillLine
public import SquareTJ.Large31FlipGaps
public import SquareTJ.Large31Gaps
import Mathlib

/-!
# The jumps of the filled function as sums over pairs of good sites (`SquareTJ.Large31FillPairs`)

`jump_majorant` bounds the sum of the jumps in `fill_jumps` by a sum over pairs of levels and over ends of dyadic blocks. The ends do
not depend on the bad sites. For fixed levels `k, k'` with the larger one `m` the ends have the density `2^{1-m}`, and all distances are at
most `2^{m+1}` (`pair_dist`). `gap_mean_weight` is `gap_mean` with a weight in place of a set of ends. So every pair of levels costs at
most `C k_D` in the mean over the translations, and there are at most `(K + 1)²` pairs.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31.Fill

open Finset
open scoped BigOperators

variable {N : Finset ℕ} {K : ℕ}

/-- The sum over the pairs of good sites in the block of the level `k` of `i` and in the one of the level `k'` of `i + 1`. -/
def pairS (N : Finset ℕ) (u : ℕ → ℂ) (k k' i : ℕ) : ℝ :=
  ∑ y ∈ goodIn N k' (i + 1), ∑ x ∈ goodIn N k i, ‖u y - u x‖ ^ 2

lemma pairS_nonneg (u : ℕ → ℂ) (k k' i : ℕ) : 0 ≤ pairS N u k k' i :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- At a jump the bond ends a block of the level `m - 1`. -/
lemma jump_dvd (u : ℕ → ℂ) {m i : ℕ} (h : i ∈ jset N K u m) : 2 ^ (jlev N K i - 1) ∣ i + 1 := by
  classical
  obtain ⟨-, a1, a2⟩ := mem_filter.1 h
  have key : ∀ p : ℕ, (i + 1) / p ≠ i / p → p ∣ i + 1 := by
    intro p hp
    by_contra hc
    exact hp (by rw [Nat.succ_div]; simp [hc])
  unfold jlev at a1 ⊢
  rcases le_total (hv N K (i + 1)) (hv N K i) with h' | h'
  · rw [max_eq_left h'] at a1 ⊢
    exact key _ fun h'' => a2 (fill_const u a1 h'')
  · rw [max_eq_right h'] at a1 ⊢
    exact key _ fun h'' => a2 (fill_const u a1 h''.symm).symm

/-- **The jumps, as a sum over pairs of good sites next to ends of dyadic blocks.** -/
theorem jump_majorant (hK : 1 ≤ K) (hN : 4 * N.card ≤ 2 ^ (K - 1)) (u : ℕ → ℂ) (M : ℕ) :
    ∑ i ∈ jset N K u M, ‖fill N K u (i + 1) - fill N K u i‖ ^ 2 / 2 ^ jlev N K i ≤
      2 * ∑ k ∈ range (K + 1), ∑ k' ∈ range (K + 1), ((2 : ℝ) ^ (max k k' + k + k'))⁻¹ *
        ∑ i ∈ (range M).filter (fun i => 2 ^ (max k k' - 1) ∣ i + 1), pairS N u k k' i := by
  classical
  -- one jump
  have h1 : ∀ i ∈ jset N K u M, ‖fill N K u (i + 1) - fill N K u i‖ ^ 2 / 2 ^ jlev N K i ≤
      2 * (((2 : ℝ) ^ (max (hv N K i) (hv N K (i + 1)) + hv N K i + hv N K (i + 1)))⁻¹ *
        pairS N u (hv N K i) (hv N K (i + 1)) i) := by
    intro i _
    have c1 := goodIn_card (not_heavy hK hN i)
    have c2 := goodIn_card (not_heavy hK hN (i + 1))
    set a : ℝ := ((goodIn N (hv N K i) i).card : ℝ) with ha
    set b : ℝ := ((goodIn N (hv N K (i + 1)) (i + 1)).card : ℝ) with hb
    have c1' : 3 * (2 : ℝ) ^ hv N K i ≤ 4 * a := by rw [ha]; exact_mod_cast c1
    have c2' : 3 * (2 : ℝ) ^ hv N K (i + 1) ≤ 4 * b := by rw [hb]; exact_mod_cast c2
    have p1 : (0 : ℝ) < 2 ^ hv N K i := by positivity
    have p2 : (0 : ℝ) < 2 ^ hv N K (i + 1) := by positivity
    have q1 : 0 < a := by linarith
    have q2 : 0 < b := by linarith
    have h2 := jump_sq_le hK hN u i (i + 1)
    have h3 : (b * a)⁻¹ ≤ 2 * ((2 : ℝ) ^ hv N K i * 2 ^ hv N K (i + 1))⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul c2' c1' (by positivity) (by positivity)
      nlinarith [mul_pos p1 p2]
    have hp := pairS_nonneg (N := N) u (hv N K i) (hv N K (i + 1)) i
    have h4 : ‖fill N K u (i + 1) - fill N K u i‖ ^ 2 ≤
        2 * ((2 : ℝ) ^ hv N K i * 2 ^ hv N K (i + 1))⁻¹ * pairS N u (hv N K i) (hv N K (i + 1)) i :=
      h2.trans (mul_le_mul_of_nonneg_right h3 hp)
    refine (div_le_div_of_nonneg_right h4 (by positivity)).trans (le_of_eq ?_)
    unfold jlev
    rw [pow_add, pow_add]
    field_simp
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  -- every jump is one term of the sum on the right
  have h2 : ∀ i ∈ jset N K u M, ((2 : ℝ) ^ (max (hv N K i) (hv N K (i + 1)) + hv N K i + hv N K (i + 1)))⁻¹ *
      pairS N u (hv N K i) (hv N K (i + 1)) i ≤ ∑ k ∈ range (K + 1), ∑ k' ∈ range (K + 1),
        ((2 : ℝ) ^ (max k k' + k + k'))⁻¹ * (if 2 ^ (max k k' - 1) ∣ i + 1 then pairS N u k k' i else 0) := by
    intro i hi
    have t0 : ∀ k k', 0 ≤ ((2 : ℝ) ^ (max k k' + k + k'))⁻¹ * (if 2 ^ (max k k' - 1) ∣ i + 1 then pairS N u k k' i else 0) := by
      intro k k'
      refine mul_nonneg (by positivity) ?_
      split_ifs
      · exact pairS_nonneg _ _ _ _
      · exact le_rfl
    have m1 : hv N K i ∈ range (K + 1) := mem_range.2 (Nat.lt_succ_of_le (hv_le i))
    have m2 : hv N K (i + 1) ∈ range (K + 1) := mem_range.2 (Nat.lt_succ_of_le (hv_le (i + 1)))
    have hd := jump_dvd u hi
    unfold jlev at hd
    refine le_trans ?_ (single_le_sum (f := fun k => ∑ k' ∈ range (K + 1), ((2 : ℝ) ^ (max k k' + k + k'))⁻¹ *
      (if 2 ^ (max k k' - 1) ∣ i + 1 then pairS N u k k' i else 0)) (fun k _ => sum_nonneg fun k' _ => t0 k k') m1)
    refine le_trans ?_ (single_le_sum (f := fun k' => ((2 : ℝ) ^ (max (hv N K i) k' + hv N K i + k'))⁻¹ *
      (if 2 ^ (max (hv N K i) k' - 1) ∣ i + 1 then pairS N u (hv N K i) k' i else 0)) (fun k' _ => t0 _ k') m2)
    beta_reduce
    rw [ite_eq_left hd]
  refine (sum_le_sum h2).trans ?_
  have hsub : jset N K u M ⊆ range M := filter_subset _ _
  refine (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => sum_nonneg fun k _ => sum_nonneg fun k' _ => ?_).trans (le_of_eq ?_)
  · refine mul_nonneg (by positivity) ?_
    split_ifs
    · exact pairS_nonneg _ _ _ _
    · exact le_rfl
  · rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k' _ => ?_
    rw [← mul_sum, sum_filter]

/-- The two sites of a pair are close to each other. -/
lemma pair_dist {k k' i x y : ℕ} (hx : x ∈ goodIn N k i) (hy : y ∈ goodIn N k' (i + 1)) :
    |(x : ℤ) - y| ≤ 2 ^ (max k k' + 1) := by
  have h1 := mem_Ico.1 (mem_block.2 (mem_goodIn.1 hx).1)
  have h2 := mem_Ico.1 (mem_block.2 (mem_goodIn.1 hy).1)
  have h3 := mem_Ico.1 (mem_block.2 (rfl : i / 2 ^ k = i / 2 ^ k))
  have h4 := mem_Ico.1 (mem_block.2 (rfl : (i + 1) / 2 ^ k' = (i + 1) / 2 ^ k'))
  have p1 : 2 ^ k ≤ 2 ^ max k k' := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have p2 : 2 ^ k' ≤ 2 ^ max k k' := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  have p3 : 2 ^ (max k k' + 1) = 2 * 2 ^ max k k' := pow_succ' _ _
  have h5 : x ≤ y + 2 ^ (max k k' + 1) ∧ y ≤ x + 2 ^ (max k k' + 1) := by omega
  rw [abs_le]
  constructor
  · have : (y : ℤ) ≤ x + 2 ^ (max k k' + 1) := by exact_mod_cast h5.2
    linarith
  · have : (x : ℤ) ≤ y + 2 ^ (max k k' + 1) := by exact_mod_cast h5.1
    linarith

end SquareTJ.Large31.Fill

namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open MeasureTheory

/-- **Jumps over gaps in the mean over the translations**, with a weight `q v x` in place of a set of ends. -/
theorem gap_mean_weight : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l ρ : ℕ) (a : Fin 2) (f : Fam L)
    (q : T2 L → T2 L → ℝ) (θ : ℝ), 1 ≤ ρ → C * ρ ≤ L → (∀ Y, IsHoleFamily Y (f Y)) → 0 ≤ θ → (∀ v x, 0 ≤ q v x) →
    (∀ x, ∑ v, q v x ≤ θ * (L : ℝ) ^ 2) →
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ x : T2 L, q v x *
      ∑ r ∈ Finset.Icc (-(ρ : ℤ)) ρ, ∫ ω, lineT l v Y (f Y) a r x ω ∂allMeasure _ _ ≤
      (L : ℝ) ^ 2 * (C * θ * (ρ : ℝ) ^ 3 * kinG f) := by
  obtain ⟨C, hC, H⟩ := long_hopG loopG
  refine ⟨3 * C, by positivity, ?_⟩
  intro _ L _ l ρ a f q θ hρ hL hf hθ hq hE
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hK := kinG_nonneg f
  set hop : Finset (T2 L) → ℤ → T2 L → ℝ := fun Y r x => sqn (HubbardPlane.longHop (f Y) x (x + Pi.single a (r : ZMod L)))
    with hhop
  have h0 : ∀ Y r x, 0 ≤ hop Y r x := fun Y r x => sqnG_nonneg _
  have h1 : ∀ r ∈ Finset.Icc (-(ρ : ℤ)) ρ, ∑ Y : Finset (T2 L), ∑ x, hop Y r x ≤ C * (ρ : ℝ) ^ 2 * kinG f := by
    intro r hr
    have hr' := Finset.mem_Icc.1 hr
    have h := H L ρ (sg0 L) f (Pi.single a r) hρ (by nlinarith) hf (fun j => by
      by_cases hj : j = a
      · subst hj; rw [Pi.single_eq_same, abs_le]; exact hr'
      · rw [Pi.single_eq_of_ne hj, abs_zero]; positivity)
    have e : (fun j => (((Pi.single a r : Fin 2 → ℤ) j : ℤ) : ZMod L)) = (Pi.single a (r : ZMod L) : T2 L) := by
      funext j
      by_cases hj : j = a
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    rw [e] at h
    exact h
  calc _ ≤ ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ x : T2 L, q v x * ∑ r ∈ Finset.Icc (-(ρ : ℤ)) ρ, hop Y r x := by
        refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun x _ => ?_
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => (integral_lineT l v Y (f Y) (hf Y) a r x).2) (hq v x)
    _ = ∑ Y : Finset (T2 L), ∑ x : T2 L, (∑ v : T2 L, q v x) * ∑ r ∈ Finset.Icc (-(ρ : ℤ)) ρ, hop Y r x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ Y : Finset (T2 L), ∑ x : T2 L, θ * (L : ℝ) ^ 2 * ∑ r ∈ Finset.Icc (-(ρ : ℤ)) ρ, hop Y r x :=
        Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right (hE x) (Finset.sum_nonneg fun r _ => h0 Y r x)
    _ = θ * (L : ℝ) ^ 2 * ∑ r ∈ Finset.Icc (-(ρ : ℤ)) ρ, ∑ Y : Finset (T2 L), ∑ x : T2 L, hop Y r x := by
        simp only [← Finset.mul_sum]
        refine congrArg _ ?_
        rw [Finset.sum_comm (s := Finset.Icc (-(ρ : ℤ)) ρ)]
        exact Finset.sum_congr rfl fun Y _ => Finset.sum_comm
    _ ≤ θ * (L : ℝ) ^ 2 * ∑ r ∈ Finset.Icc (-(ρ : ℤ)) ρ, C * (ρ : ℝ) ^ 2 * kinG f :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) (by positivity)
    _ = θ * (L : ℝ) ^ 2 * ((2 * ρ + 1) * (C * (ρ : ℝ) ^ 2 * kinG f)) := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
        have e : (((ρ : ℤ) + 1 - -(ρ : ℤ)).toNat : ℝ) = 2 * ρ + 1 := by
          have : ((ρ : ℤ) + 1 - -(ρ : ℤ)).toNat = 2 * ρ + 1 := by omega
          rw [this]; push_cast; ring
        rw [e]
    _ ≤ θ * (L : ℝ) ^ 2 * (3 * ρ * (C * (ρ : ℝ) ^ 2 * kinG f)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
    _ = _ := by ring

end SquareTJ.Large31
