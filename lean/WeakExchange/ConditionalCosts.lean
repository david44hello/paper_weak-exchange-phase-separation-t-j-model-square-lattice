-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PeriodEvent
import Mathlib

/-! # Averages conditional on a protected neighborhood -/

@[expose] public section
noncomputable section
namespace WeakExchange.Period

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {A B : Finset ι} {f g : ι → ℝ} {a : ℝ}

def frequent (A : Finset ι) : Prop := ((Aᶜ).card:ℝ) ≤ 1/4 * Fintype.card ι

def avgOn (A : Finset ι) (f : ι → ℝ) : ℝ := (∑ x ∈ A, f x) / A.card

omit [Nonempty ι] in
lemma frequent_bound (ha : frequent A) :
    3/4 * (Fintype.card ι:ℝ) ≤ (A.card:ℝ) := by
  have he : ((Aᶜ).card:ℝ) + A.card = Fintype.card ι := by exact_mod_cast Finset.card_compl_add_card A
  unfold frequent at ha
  linarith

lemma frequent_pos (ha : frequent A) : 0 < (A.card:ℝ) := by
  have hp : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  exact lt_of_lt_of_le (by positivity) (frequent_bound ha)

omit [Nonempty ι] in
lemma frequent_inter (ha : frequent A) (hb : frequent B) :
    (Fintype.card ι:ℝ) / 2 ≤ ((A ∩ B).card:ℝ) := by
  have hu : ((A ∪ B).card:ℝ) ≤ (Fintype.card ι:ℝ) := Nat.cast_le.mpr (Finset.card_le_univ _)
  have hs : ((A ∪ B).card:ℝ) + (A ∩ B).card = (A.card:ℝ) + B.card := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  linarith [frequent_bound ha,frequent_bound hb]

lemma avgOn_lower (ha : frequent A) (h : ∀ t ∈ A, a ≤ f t) : a ≤ avgOn A f := by
  rw [avgOn,le_div_iff₀ (frequent_pos ha),mul_comm]
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum h

lemma avgOn_subsum (ha : frequent A) (hf : ∀ t, 0 ≤ f t) (hb : B ⊆ A) :
    ∑ t ∈ B, f t ≤ (Fintype.card ι:ℝ) * avgOn A f := by
  have hnn : 0 ≤ avgOn A f := div_nonneg (Finset.sum_nonneg fun t _ => hf t) (by positivity)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hb (fun i _ _ => hf i)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Finset.card_le_univ A)) hnn)
  rw [avgOn,mul_div_cancel₀ _ (frequent_pos ha).ne']

lemma avgOn_joint (ha : frequent A) (hb : frequent B) (hf : ∀ t, 0 ≤ f t)
    (hg : ∀ t, 0 ≤ g t) (ha' : 0 ≤ a) (h : ∀ t ∈ A ∩ B, a ≤ f t + g t) :
    a/2 ≤ avgOn A f + avgOn B g := by
  have hp : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  have he := Finset.sum_le_sum h
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib] at he
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,show (Fintype.card ι:ℝ) * (a/2) = (Fintype.card ι:ℝ) / 2 * a by ring]
  exact (mul_le_mul_of_nonneg_right (frequent_inter ha hb) ha').trans (he.trans
    (add_le_add (avgOn_subsum ha hf Finset.inter_subset_left)
      (avgOn_subsum hb hg Finset.inter_subset_right)))

lemma avgOn_upper (ha : frequent A) (hf : ∀ t, 0 ≤ f t) :
    (Fintype.card ι:ℝ) * avgOn A f ≤ 2 * ∑ t, f t := by
  have hnn : 0 ≤ avgOn A f := div_nonneg (Finset.sum_nonneg fun t _ => hf t) (by positivity)
  have hle : (Fintype.card ι:ℝ) ≤ 2 * A.card := by linarith [frequent_bound ha]
  refine (mul_le_mul_of_nonneg_right hle hnn).trans ?_
  rw [mul_assoc,avgOn,mul_div_cancel₀ _ (frequent_pos ha).ne']
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun t _ _ => hf t)) (by norm_num)

lemma sum_conditional {κ : Type*} (S : Finset κ) (E : κ → Finset ι) (F : ι → κ → ℝ)
    (hE : ∀ k ∈ S, frequent (E k)) (hf : ∀ t, ∀ k ∈ S, 0 ≤ F t k)
    {C b : ℝ} (hc : 0 < C) (hu : ∀ t, C * (∑ k ∈ S, F t k) ≤ b) :
    C/2 * (∑ k ∈ S, avgOn (E k) (fun t => F t k)) ≤ b := by
  have hp : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  have h := Finset.sum_le_sum (fun k hk => avgOn_upper (hE k hk) (fun t => hf t k hk))
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm (s := S) (t := Finset.univ)] at h
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hu t)
  rw [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left h hc.le,hh]

end WeakExchange.Period
