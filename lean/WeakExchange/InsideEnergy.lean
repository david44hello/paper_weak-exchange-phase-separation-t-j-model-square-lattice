-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Interior
public import WeakExchange.SingleSpin
import Mathlib

/-! # Transfer of the local kinetic price away from the collar -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardFerro HubbardSurface

/-- An admissible dyadic grid remains admissible for the smaller cutoff,
provided the latter still contains the unit scale. -/
theorem CorrectPeriod.mono {q : ℕ} {R ρ σ : ℝ} (h : CorrectPeriod R ρ q)
    (hR : 0 ≤ R) (hle : σ ≤ ρ) (hbig : 1 ≤ σ * R) : CorrectPeriod R σ q := by
  obtain ⟨k,_,hk,hd⟩ := h
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hbig (by norm_num : (1:ℝ) < 2)
  have hm := (hj.trans (mul_le_mul_of_nonneg_right hle hR)).trans_lt hk
  have hjk : j ≤ k := by
    by_contra! hlt
    exact hm.not_ge (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hlt)
  exact ⟨j,hj,hj',(pow_dvd_pow 2 (Nat.succ_le_succ hjk)).trans hd⟩

namespace Pair
variable {d : Dim} {L : ℕ} [NeZero L] {p r : Pair d L} {R : ℝ} {I Y : Region d L}

/-- Summing over all auxiliary columns eliminates the choice of the square factor. -/
lemma bond_sq (p : Pair d L) (x y : Sites d L) :
    ∑ k, HubbardTexture.sq2 (p.deltaColumn x y k) =
      ∑ j : Fin 2, (p.Γ (y,j) (y,j) + p.Γ (x,j) (x,j) -
        p.Γ (y,j) (x,j) - p.Γ (x,j) (y,j)).re :=
  sum_sq2_factor_sub p.F x y

lemma preserves.q_eq (hr : preserves R p r I) (hY : Y ⊆ I ∩ away d (4*R) Iᶜ)
    (W : Window) : r.q W R Y = p.q W R Y := by
  unfold q
  refine Finset.sum_congr rfl fun a _ => ?_
  apply congrArg (scaleAvg W.n W.s)
  funext t
  unfold shifted
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun x hx => ?_)
  dsimp only
  split_ifs with hy
  · rw [bond_sq, bond_sq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [interior_eq hr (hY hy) (hY hy), interior_eq hr (hY hx) (hY hx),
      interior_eq hr (hY hy) (hY hx), interior_eq hr (hY hx) (hY hy)]
  · rfl

lemma q_mono (p : Pair d L) (W : Window) (R : ℝ) {Y Z : Region d L}
    (hYZ : Y ⊆ Z) : p.q W R Y ≤ p.q W R Z := by
  unfold q scaleAvg shifted
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      (by positivity)) (by positivity)
  refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg hYZ ?_)
  · intro x _
    dsimp only
    split_ifs with hy hz hz
    · exact le_rfl
    · exact (hz (hYZ hy)).elim
    · exact Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
    · exact le_rfl
  · intro x _ _
    dsimp only
    split
    · exact Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
    · exact le_rfl

end Pair
end WeakExchange
