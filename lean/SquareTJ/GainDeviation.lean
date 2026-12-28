-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainApproxInt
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


local notation "μ" => allMeasure (T2 L) (T2 L)

variable [Mesh] (b l K : ℕ) (θ κ : ℝ) (F : Fam L)
  (v : T2 L) (Y : Finset (T2 L)) (ω : Labels L) (a : Fin 2)
  (p : T2 L → ℕ)

local notation "CI" => cellIdx l v
local notation "A" => amplAt l v Y (F Y)
local notation "M" => cellAvg31 l v Y (F Y)
local notation "G" => goodLines b l K θ v
local notation "Reg" => RegCell (8*b+4) l v Y

omit [Mesh] in
lemma approx_split (x y z : ℂ) :
    ‖x-z‖^2 ≤ 2 * (‖x-y‖^2 + ‖y-z‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (show ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ by simpa only [dist_eq_norm] using dist_triangle x y z) 2).trans (by
    nlinarith [sq_nonneg (‖x-y‖-‖y-z‖)])

omit [Mesh] in
lemma avg_deviation {ι : Type} (S : Finset ι) (f : ι → ℂ) (t : ℂ) (hs : 0 < (S.card:ℝ)) :
    (S.card:ℝ) * ‖(∑ x ∈ S, f x) / (S.card:ℂ) - t‖^2 ≤ ∑ x ∈ S, ‖f x-t‖^2 := by
  have hn : (S.card:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have e : (∑ x ∈ S, f x) / (S.card:ℂ) - t = (∑ x ∈ S, (f x-t)) / (S.card:ℂ) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]; field_simp
  have h : ‖∑ x ∈ S, (f x-t)‖^2 ≤ (S.card:ℝ) * ∑ x ∈ S, ‖f x-t‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
  rw [e,norm_div,Complex.norm_natCast,div_pow]
  field_simp
  exact h

def cellRef (J : T2 L) := if Reg ω κ J then M ω J else 0

def endRef (J : T2 L) :=
  if Reg ω κ J ∧ (G ω a J).Nonempty then
    (∑ s ∈ G ω a J, uFill31 b l K v Y (F Y) ω a s (p s)) / ((G ω a J).card:ℂ)
  else 0

def deltaOn (J : T2 L) :=
  (∑ s ∈ G ω a J, fillDelta b l K F v Y ω a p s) +
    if Reg ω κ J then ∑ s ∈ G ω a J, edgeDelta l F v Y ω a p J s else 0

lemma deltaOn_nn (J : T2 L) : 0 ≤ deltaOn b l K θ κ F v Y ω a p J := by
  unfold deltaOn fillDelta edgeDelta
  split_ifs <;> positivity

structure ManyLines (b l K : ℕ) (θ κ : ℝ) (L : ℕ) : Prop where
  big : 5 ≤ l
  fits : 2*l ≤ L
  dyadic : 4*l ≤ 2^K
  top : 2^K ≤ 16*l
  pos : 0 < κ
  small : κ ≤ 1/4
  good : 0 < θ
  fraction : C_line b * (κ^2/θ + κ + 1/(l:ℝ)) ≤ 1/4

lemma end_dev (h : ManyLines b l K θ κ L) (J : T2 L) (hj : ValidCell l J) :
    (l:ℝ) * ‖endRef b l K θ κ F v Y ω a p J - cellRef b l κ F v Y ω J‖^2 ≤
      4 * deltaOn b l K θ κ F v Y ω a p J := by
  have hl := h.big
  by_cases hr : Reg ω κ J
  · let S := G ω a J
    have h0 := goodLines_card_lower a hl h.fits h.dyadic h.top h.pos h.good hj hr
    have hc : (l:ℝ) ≤ (cross l v J a).card := by
      exact_mod_cast (card_cross l (by omega) h.fits v J a hj).1
    have hs : (l:ℝ) ≤ 2 * (S.card:ℝ) := by
      have hf := mul_le_mul_of_nonneg_right h.fraction (Nat.cast_nonneg (α := ℝ) (cross l v J a).card)
      unfold S
      linarith only [h0,hc,hf,Nat.cast_nonneg (α := ℝ) (cross l v J a).card]
    have hlr : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
    have hp : 0 < (S.card:ℝ) := by linarith
    have hne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hp)
    unfold endRef cellRef deltaOn
    rw [ite_eq_left (And.intro hr hne),ite_eq_left hr,ite_eq_left hr]
    let f := fun s => uFill31 b l K v Y (F Y) ω a s (p s)
    have hv := avg_deviation S f (M ω J) hp
    have hz := Finset.sum_le_sum fun s (_ : s ∈ S) =>
      approx_split (f s) (A ω (Ln.stp a s (p s))) (M ω J)
    rw [← Finset.mul_sum,Finset.sum_add_distrib] at hz
    refine (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hv.trans hz) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    rw [← mul_assoc,show (2:ℝ)*2=4 by norm_num]
    rfl
  · have hb := deltaOn_nn b l K θ κ F v Y ω a p J
    simp only [endRef,cellRef,hr,false_and,↓reduceIte,sub_self,norm_zero,zero_pow two_ne_zero,mul_zero]
    positivity

end SquareTJ.Large31
