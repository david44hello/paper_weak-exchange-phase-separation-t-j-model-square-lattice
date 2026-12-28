-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Packing
public import HubbardCoexistence.Phys.Compare.Density
public import HubbardCoexistence.Phys.Crossover.Singlet
import Mathlib

/-! # Endpoint estimates for the canonical variational problem

A matrix entry that moves a vacancy can equally be counted as a move
of the electron at the opposite end. This yields bounds proportional to
the electron number, including in boxes with very few electrons.
-/
@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {Δ h : ℕ}

/-- Electron count with no doubly occupied sites. -/
def electrons (ξ : TJConf V) := (holes ξ)ᶜ

lemma electron_weight (ψ : TJConf V → ℝ)
    (hψ : SuppOn (fun ξ => (holes ξ).card = h) ψ) (h1 : nsq ψ = 1) :
    ∑ ξ, (Δ * (electrons ξ).card : ℝ) * ‖ψ ξ‖ ^ 2 =
      (Δ : ℝ) * ((Fintype.card V - h : ℕ) : ℝ) := by
  conv_rhs => rw [← mul_one ((Δ : ℝ) * _), ← h1, nsq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  by_cases he : (holes ξ).card = h
  · simp only [electrons, Finset.card_compl, he]
  · simp [hψ ξ he]

lemma hop_electrons (s : SignRule V) (hG : DegLe G Δ) (ψ : TJConf V → ℝ) :
    |qf (tjHopMat s G) ψ| ≤ ∑ ξ, (Δ * (electrons ξ).card : ℝ) * ‖ψ ξ‖ ^ 2 := by
  rw [Compare.tjHopMat_eq_pairs, Compare.qf_neg_mat, abs_neg]
  exact Compare.abs_qf_family_le
    (p := fun (b : V × V) ξ η => G.Adj b.1 b.2 ∧ η b.1 = none ∧ η b.2 ≠ none ∧ ξ = swapAt b.1 b.2 η)
    (a := fun b η => holeSign s b.1 b.2 η) (fun b η => Compare.abs_holeSign s _ _ _)
    (F := fun b => swapAt b.1 b.2) (F' := fun b => swapAt b.1 b.2)
    (q := fun b η => b.2 ∈ electrons η ∧ G.Adj b.1 b.2)
    (q' := fun b η => b.1 ∈ electrons η ∧ G.Adj b.1 b.2)
    (by
      rintro b ξ η ⟨ha, _, hy, he⟩
      exact ⟨he, by simpa [electrons, holes] using hy, ha⟩)
    (by
      rintro b ξ η ⟨ha, _, hy, rfl⟩
      exact ⟨(Compare.swapAt_swapAt _ _ _).symm, by
        simpa [electrons, holes, Compare.swapAt_left] using hy, ha⟩)
    (fun η => (Δ * (electrons η).card : ℝ))
    (fun η => by exact_mod_cast Compare.card_pairs_le' hG (electrons η))
    (fun η => by exact_mod_cast Compare.card_pairs_le hG (electrons η)) ψ

lemma singlet_per_site (x y : V) (ψ : TJConf V → ℝ) :
    qf (singletMat x y) ψ ≤ ∑ ξ, if x ∈ electrons ξ then ‖ψ ξ‖ ^ 2 else 0 := by
  rw [Crossover.qf_singletMat]
  have h : Crossover.sngl x y ψ ≤ ∑ ξ : TJConf V,
      ((if ξ x ≠ none ∧ ξ y ≠ none then ‖ψ (swapAt x y ξ)‖ ^ 2 else 0) +
       (if ξ x ≠ none ∧ ξ y ≠ none then ‖ψ ξ‖ ^ 2 else 0)) / 2 := by
    refine Finset.sum_le_sum fun ξ _ => ?_
    split
    · have ha := norm_sub_le (ψ (swapAt x y ξ)) (ψ ξ)
      have hb := norm_nonneg (ψ (swapAt x y ξ) - ψ ξ)
      nlinarith [sq_nonneg (‖ψ (swapAt x y ξ)‖ - ‖ψ ξ‖)]
    · simp
  rw [← Finset.sum_div, Finset.sum_add_distrib, Crossover.sum_swap_occ, add_self_div_two] at h
  refine h.trans (Finset.sum_le_sum fun ξ _ => ?_)
  simp only [electrons, Finset.mem_compl, Localize.mem_holes]
  split_ifs <;> first | positivity | tauto

lemma exchange_electrons (hG : DegLe G Δ) (ψ : TJConf V → ℝ) :
    qf (exchangeMat G) ψ ≤ ∑ ξ, (Δ * (electrons ξ).card : ℝ) * ‖ψ ξ‖ ^ 2 := by
  let r (x : V) := ∑ ξ, if x ∈ electrons ξ then ‖ψ ξ‖ ^ 2 else 0
  have hr (x : V) : 0 ≤ r x := Finset.sum_nonneg fun _ _ => by split <;> positivity
  have hs : (∑ x, (Δ:ℝ) * r x) = ∑ ξ, (Δ * (electrons ξ).card : ℝ) * ‖ψ ξ‖ ^ 2 := by
    rw [← Finset.mul_sum]
    unfold r
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [Compare.qf_exchangeMat, ← hs]
  refine (mul_le_of_le_one_left ?_ (by norm_num : (1:ℝ)/2 ≤ 1)).trans ?_
  · exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
      split <;> [exact Compare.qf_singletMat_nonneg _ _ _; exact le_rfl]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ _y ∈ Finset.univ.filter (G.Adj x), r x :=
      Finset.sum_le_sum fun y _ => singlet_per_site x y ψ
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hG x)) (hr x)

theorem electron_lower (hG : DegLe G Δ) {J : ℝ} (hj : 0 ≤ J)
    (hh : h ≤ Fintype.card V) :
    -(1 + J) * Δ * ((Fintype.card V - h : ℕ) : ℝ) ≤ eTJ G J h := by
  obtain ⟨ψ, hψ, hn, he⟩ := exists_minimizer (tjMat (stdSign V) G J) (Compare.exists_holes hh)
  have hh₁ := (abs_le.mp (hop_electrons (stdSign _) hG ψ)).1
  have hh₂ := exchange_electrons hG ψ
  rw [electron_weight ψ hψ hn] at hh₁ hh₂
  rw [eTJ, ← he, Compare.qf_tjMat]
  linarith only [hh₁, mul_le_mul_of_nonneg_left hh₂ hj]

/-- Putting electrons at prescribed sites without a coherent superposition
gives a trial state with zero hopping and nonpositive total energy. -/
theorem energy_nonpos (G : SimpleGraph V) [DecidableRel G.Adj] {J : ℝ} (hj : 0 ≤ J)
    (hh : h ≤ Fintype.card V) : eTJ G J h ≤ 0 := by
  obtain ⟨η, hη⟩ := Compare.exists_holes hh
  let ψ (ξ : TJConf V) : ℝ := if ξ = η then 1 else 0
  have hs : SuppOn (fun ξ => (holes ξ).card = h) ψ := by
    intro ξ hξ
    have hn : ξ ≠ η := by rintro rfl; exact hξ hη
    simp [ψ, hn]
  have h1 : nsq ψ = 1 := by simp [nsq, ψ, apply_ite]
  refine bot_le_of_trial hs (h1.symm ▸ zero_lt_one) ?_
  rw [Compare.qf_tjMat, zero_mul]
  have hzero : qf (tjHopMat (stdSign V) G) ψ = 0 := by
    have hd : tjHopMat (stdSign V) G η η = 0 := by
      unfold tjHopMat
      rw [neg_eq_zero]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      apply ite_eq_right
      rintro ⟨_, hx, hy, he⟩
      exact hy ((Compare.swapAt_left x y η).symm.trans (by rw [← he, hx]))
    simpa [qf, ψ, apply_ite, ite_mul, mul_ite] using hd
  rw [hzero]
  exact sub_nonpos.mpr (mul_nonneg hj (exchange_nonneg G ψ))

end WeakExchange
