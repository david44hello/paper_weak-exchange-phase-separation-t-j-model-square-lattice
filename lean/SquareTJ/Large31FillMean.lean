-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FillSum
import Mathlib

/-!
# Equation (3.8) for the free part, in the mean over the translations (`SquareTJ.Large31FillMean`)

`gap_sum_bound` is the bound in `GapSum`. The integrability of `jumpTotal`, which is the other half of `GapSum`, is not proved here.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open MeasureTheory
open scoped BigOperators

section Weights
variable [Mesh] {L : ℕ} [NeZero L]

lemma endQ_nonneg (l : ℕ) (a : Fin 2) (k k' : ℕ) (v z : T2 L) : 0 ≤ endQ l a k k' v z := by
  classical
  unfold endQ
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun y _ => by split_ifs <;> norm_num

lemma ancB_card (k k' i : ℕ) : (ancB k k' i).card = 2 ^ min k k' := by
  unfold ancB
  split_ifs with h
  · rw [Nat.card_Ico, Nat.add_sub_cancel_left, min_eq_right h]
  · rw [Nat.card_Ico, Nat.add_sub_cancel_left, min_eq_left (by omega)]

/-- The sum of the weights over the translations. -/
lemma endQ_sum {l : ℕ} (hl : 1 ≤ l) (hL : l ≤ L) (a : Fin 2) (k k' : ℕ) (z : T2 L) :
    ∑ v : T2 L, endQ l a k k' v z ≤ 4 * 2 ^ min k k' / 2 ^ max k k' * (L : ℝ) ^ 2 := by
  classical
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  set I := (Finset.range (2 * l)).filter (fun i => 2 ^ (max k k' - 1) ∣ i + 1) with hI
  have h1 : ∀ y, ∑ v : T2 L, (if fold (lenS l v a z) y = cellPos l v a z then (1 : ℝ) else 0) ≤ (L : ℝ) ^ 2 / l := by
    intro y
    have h := end_weight hl hL a {(0, y)} z
    simp only [Finset.card_singleton, Nat.cast_one] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) (h.trans (le_of_eq (by ring)))
    rw [Finset.filter_singleton]
    split_ifs <;> simp
  have h2 : ∑ v : T2 L, endQ l a k k' v z ≤ ∑ i ∈ I, ∑ y ∈ ancB k k' i, (L : ℝ) ^ 2 / l := by
    unfold endQ
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun y _ => h1 y
  refine h2.trans ?_
  simp only [Finset.sum_const, ancB_card, nsmul_eq_mul]
  have h3 : (I.card : ℝ) ≤ 4 * l / 2 ^ max k k' := by
    have e : I.card = 2 * l / 2 ^ (max k k' - 1) := Nat.card_multiples _ _
    rw [e]
    refine Nat.cast_div_le.trans ?_
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have p : (2 : ℝ) ^ max k k' ≤ 2 * 2 ^ (max k k' - 1) := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  calc (I.card : ℝ) * (((2 ^ min k k' : ℕ) : ℝ) * ((L : ℝ) ^ 2 / l)) ≤
        4 * l / 2 ^ max k k' * (((2 ^ min k k' : ℕ) : ℝ) * ((L : ℝ) ^ 2 / l)) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by push_cast; field_simp

end Weights

/-- **Equation (3.8) for the free part**: the bound in `GapSum`. -/
theorem gap_sum_bound : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l K : ℕ) (a : Fin 2) (f : Fam L)
    (bad : T2 L → Finset (T2 L) → (T2 L → Finset (T2 L)) → T2 L → Prop),
    5 ≤ l → C * l ≤ L → 4 * l ≤ 2 ^ K → 2 ^ K ≤ 16 * l → (∀ Y, IsHoleFamily Y (f Y)) →
    (∀ v Y (ω : T2 L → Label (T2 L)) x, Flipped l v ω x → bad v Y (fun I => (ω I).2) x) →
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∫ ω, jumpTotal l v a K (bad v Y fun I => (ω I).2) (amplAt l v Y (f Y) ω) ∂allMeasure _ _ ≤
      (L : ℝ) ^ 2 * (C * (K : ℝ) ^ 2 * kinG f) := by
  classical
  obtain ⟨C, hC, H⟩ := gap_mean_weight
  refine ⟨32 * C + 4608 * C + 2, by positivity, ?_⟩
  intro _ L _ l K a f bad hl hCL hK1 hK2 hf hbad
  have hl0 : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hk := kinG_nonneg f
  have hL2 : 2 * l ≤ L := by
    have : (2 : ℝ) * l ≤ L := by nlinarith
    exact_mod_cast this
  have hKpos : 1 ≤ K := by
    by_contra h
    have : K = 0 := by omega
    rw [this] at hK1; omega
  set J : ℕ → ℕ → Finset ℤ := fun k k' => Finset.Icc (-((2 ^ (max k k' + 1) : ℕ) : ℤ)) ((2 ^ (max k k' + 1) : ℕ) : ℤ) with hJ
  set W : ℕ → ℕ → ℝ := fun k k' => ((2 : ℝ) ^ (max k k' + k + k'))⁻¹ with hW
  -- one translation and one set `Y`
  have h1 : ∀ v Y, ∫ ω, jumpTotal l v a K (bad v Y fun I => (ω I).2) (amplAt l v Y (f Y) ω) ∂allMeasure (T2 L) (T2 L) ≤
      36 * ∑ k ∈ Finset.range (K + 1), ∑ k' ∈ Finset.range (K + 1), W k k' *
        ∑ z : T2 L, endQ l a k k' v z * ∑ r ∈ J k k', ∫ ω, lineT l v Y (f Y) a r z ω ∂allMeasure (T2 L) (T2 L) := by
    intro v Y
    have hi := fun r z => (integral_lineT l v Y (f Y) (hf Y) a r z).1
    have i1 : ∀ k k', Integrable (fun ω => W k k' * ∑ z : T2 L, endQ l a k k' v z * ∑ r ∈ J k k', lineT l v Y (f Y) a r z ω)
        (allMeasure (T2 L) (T2 L)) := fun k k' =>
      (integrable_finsetSum _ fun z _ => (integrable_finsetSum _ fun r _ => hi r z).const_mul _).const_mul _
    have i2 : Integrable (fun ω => 36 * ∑ k ∈ Finset.range (K + 1), ∑ k' ∈ Finset.range (K + 1), W k k' *
        ∑ z : T2 L, endQ l a k k' v z * ∑ r ∈ J k k', lineT l v Y (f Y) a r z ω) (allMeasure (T2 L) (T2 L)) :=
      (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => i1 k k').const_mul _
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_) i2 (Filter.Eventually.of_forall fun ω => ?_)).trans (le_of_eq ?_)
    · unfold jumpTotal
      refine Finset.sum_nonneg fun s _ => ?_
      split_ifs
      · exact Finset.sum_nonneg fun i _ => by positivity
      · exact le_rfl
    · refine (jumpTotal_le (by omega) hL2 hKpos (by omega) hK2 v a _ _).trans ?_
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => ?_) (by norm_num)
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (endQ_nonneg _ _ _ _ _ _)
      unfold diffT lineT
      by_cases c : cellIdx l v z = cellIdx l v (z + Pi.single a (r : ZMod L)) ∧ ¬bad v Y (fun I => (ω I).2) z ∧
          ¬bad v Y (fun I => (ω I).2) (z + Pi.single a (r : ZMod L))
      · rw [ite_eq_left c, ite_eq_left c.1, ite_eq_left ⟨fun h => c.2.1 (hbad v Y ω _ h), fun h => c.2.2 (hbad v Y ω _ h)⟩]
      · rw [ite_eq_right c]
        split_ifs <;> positivity
    · rw [integral_const_mul, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => i1 k k']
      refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
      rw [integral_finsetSum _ fun k' _ => i1 k k']
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [integral_const_mul, integral_finsetSum _ fun z _ => (integrable_finsetSum _ fun r _ => hi r z).const_mul _]
      refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
      rw [integral_const_mul, integral_finsetSum _ fun r _ => hi r z]
  -- one pair of levels
  have h2 : ∀ k ∈ Finset.range (K + 1), ∀ k' ∈ Finset.range (K + 1), W k k' * ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ z : T2 L,
      endQ l a k k' v z * ∑ r ∈ J k k', ∫ ω, lineT l v Y (f Y) a r z ω ∂allMeasure (T2 L) (T2 L) ≤ (L : ℝ) ^ 2 * (32 * C * kinG f) := by
    intro k hk1 k' hk2
    have hm : max k k' ≤ K := max_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk1)) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk2))
    have hρ : ((2 ^ (max k k' + 1) : ℕ) : ℝ) ≤ 32 * l := by
      have a1 : 2 ^ (max k k' + 1) ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have a2 : 2 ^ (K + 1) = 2 * 2 ^ K := pow_succ' _ _
      exact_mod_cast (by omega : 2 ^ (max k k' + 1) ≤ 32 * l)
    have h := H L l (2 ^ (max k k' + 1)) a f (endQ l a k k') (4 * 2 ^ min k k' / 2 ^ max k k') Nat.one_le_two_pow (by nlinarith) hf
      (by positivity) (fun v z => endQ_nonneg _ _ _ _ _ _) (fun z => endQ_sum (by omega) (by omega) a k k' z)
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
    have e : max k k' + k + k' = max k k' * 2 + min k k' := by
      rcases le_total k k' with h' | h'
      · rw [max_eq_right h', min_eq_left h']; omega
      · rw [max_eq_left h', min_eq_right h']; omega
    simp only [hW]
    rw [e]
    push_cast
    have pA : (2 : ℝ) ^ (max k k' + 1) = 2 ^ max k k' * 2 := pow_succ _ _
    have pB : (2 : ℝ) ^ (max k k' * 2 + min k k') = (2 ^ max k k') ^ 2 * 2 ^ min k k' := by rw [pow_add, pow_mul]
    rw [pA, pB]
    have p1 : (2 : ℝ) ^ max k k' ≠ 0 := by positivity
    have p2 : (2 : ℝ) ^ min k k' ≠ 0 := by positivity
    generalize (2 : ℝ) ^ max k k' = A at p1 ⊢
    generalize (2 : ℝ) ^ min k k' = B at p2 ⊢
    field_simp
    try ring
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (T2 L))) => Finset.sum_le_sum fun Y (_ : Y ∈ Finset.univ) => h1 v Y
  refine h3.trans ?_
  have e : ∑ v : T2 L, ∑ Y : Finset (T2 L), 36 * ∑ k ∈ Finset.range (K + 1), ∑ k' ∈ Finset.range (K + 1), W k k' *
        ∑ z : T2 L, endQ l a k k' v z * ∑ r ∈ J k k', ∫ ω, lineT l v Y (f Y) a r z ω ∂allMeasure (T2 L) (T2 L) =
      36 * ∑ k ∈ Finset.range (K + 1), ∑ k' ∈ Finset.range (K + 1), W k k' * ∑ v : T2 L, ∑ Y : Finset (T2 L),
        ∑ z : T2 L, endQ l a k k' v z * ∑ r ∈ J k k', ∫ ω, lineT l v Y (f Y) a r z ω ∂allMeasure (T2 L) (T2 L) := by
    simp only [← Finset.mul_sum]
    refine congrArg _ ?_
    rw [← Finset.sum_product', Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [← Finset.mul_sum, Finset.sum_product]
  rw [e]
  have h4 := Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun k' hk' => h2 k hk k' hk'
  refine (mul_le_mul_of_nonneg_left h4 (by norm_num)).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hKpos
  have h5 : ((K : ℝ) + 1) * (K + 1) ≤ 4 * (K : ℝ) ^ 2 := by nlinarith
  push_cast
  have h6 : 0 ≤ (L : ℝ) ^ 2 * (32 * C * kinG f) := by positivity
  have h7 := mul_le_mul_of_nonneg_right h5 h6
  have h8 : 0 ≤ (L : ℝ) ^ 2 * ((32 * C + 2) * (K : ℝ) ^ 2 * kinG f) := by positivity
  nlinarith

end SquareTJ.Large31
