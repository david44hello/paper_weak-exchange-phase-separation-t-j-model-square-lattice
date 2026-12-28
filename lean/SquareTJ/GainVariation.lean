-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainBill
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (alpha0)

variable {L : ℕ} [NeZero L]


variable [Mesh] (l : ℕ) (v : T2 L) (a : Fin 2) (gl gr : T2 L → ℂ)

local notation "CI" => cellIdx l v

/-- The last site of each cell can use the preceding internal edge. -/
theorem change_energy (hl : 5 ≤ l) (hL : 2*l ≤ L) :
    endChange l v gl gr ≤ (8 * (l:ℝ)^2) * endEnergy l v a gl gr := by
  let d (x : T2 L) := ‖gr (CI x) - gl (CI x)‖^2
  let e (x : T2 L) := if CI x = CI (x+ee a) then
      d x / ((lenCell l L a.val (CI x a).val:ℝ)-1)^2 else 0
  have he (x) : 0 ≤ e x := by unfold e d; split_ifs <;> positivity
  have hp (x : T2 L) (h : CI x = CI (x+ee a)) : d x ≤ 4*(l:ℝ)^2 * e x := by
    have hd := len_real (v := v) (a := a) hl (by omega) x
    have hb : (lenCell l L a.val (CI x a).val:ℝ) ≤ 2*l := by
      exact_mod_cast (lenCell_bounds l L a.val (CI x a).val (by omega) (by omega)).2
    have hs : ((lenCell l L a.val (CI x a).val:ℝ)-1)^2 ≤ 4*(l:ℝ)^2 :=
      (pow_le_pow_left₀ (by linarith) (by linarith : (lenCell l L a.val (CI x a).val:ℝ)-1 ≤ 2*l) 2).trans_eq (by ring)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hs (he x))
    unfold e
    rw [ite_eq_left h,mul_div_cancel₀ _ (by positivity)]
  have h (x : T2 L) : d x ≤ 4*(l:ℝ)^2 * (e x + e (x-ee a)) := by
    rcases cell_step l (by omega) hL v a x with h|h
    · exact (hp x h.1).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (he _)) (by positivity))
    have h0 := cell_step l (by omega) hL v a (x-ee a)
    rw [sub_add_cancel] at h0
    rcases h0 with hh|hh
    · have h1 := hp (x-ee a) (by rw [sub_add_cancel]; exact hh.1)
      have hx : d x = d (x-ee a) := by unfold d; rw [hh.1]
      rw [hx]
      exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (he _)) (by positivity))
    · have := h.2.1
      have := hh.2.2.1
      have := (lenCell_bounds l L a.val (CI x a).val (by omega) (by omega)).1
      omega
  have heq : (∑ x, e (x-ee a)) = ∑ x, e x := Equiv.sum_comp (Equiv.subRight (ee a)) e
  refine (Finset.sum_le_sum fun x _ => h x).trans (le_of_eq ?_)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,heq]
  change _ = 8 * (l:ℝ)^2 * ∑ x, e x
  ring

lemma variation_cover {b K : ℕ} {θ κ A : ℝ} {F : Fam L} (hl : 5 ≤ l) (hL : 2*l ≤ L)
    (h : Covers (amount (bothAt b l K θ κ F) Bill.free) A) :
    Covers (amount (bothAt b l K θ κ F) Bill.change) (8 * (l:ℝ)^2 * A) := by
  refine (h.scale (show 0 ≤ 8*(l:ℝ)^2 by positivity)).weaken ?_ le_rfl
  intro w Y ω
  unfold amount bothAt Bill.both
  dsimp only
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => change_energy l w i _ _ hl hL

end SquareTJ.Large31
