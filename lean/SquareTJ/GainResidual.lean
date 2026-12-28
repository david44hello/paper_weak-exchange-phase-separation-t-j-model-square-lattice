-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainPriceLimit
public import SquareTJ.GainSeams
public import SquareTJ.GainScales
public import SquareTJ.GainNoiseCover
public import SquareTJ.GainComparison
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
variable [Mesh] {b l K : ℕ} {θ κ : ℝ} {F : Fam L}


def volumeMean (g : T2 L → ℝ) := (∑ v, g v)/(L:ℝ)^2

omit [Mesh] in
lemma volume_cancel {m : ℕ} [NeZero m] (g : T2 m → ℝ) : (m:ℝ)^2 * volumeMean g = ∑ v, g v := by
  have hL0 := NeZero.pos m
  unfold volumeMean
  rw [mul_div_cancel₀ _ (by positivity)]

theorem internal_mean_le (hl : 1 ≤ l) (hb : 1 ≤ b) (hL : 8*b+4 ≤ L)
    (hf : ∀ Y, IsHoleFamily Y (F Y)) {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1/4) :
    volumeMean (fun v => internal l v F b δ) ≤ kinG F := by
  have hv (v : T2 L) : internal l v F b δ ≤ kinG F := by
    refine Finset.sum_le_sum fun Y _ => ?_
    refine le_trans (le_add_of_nonneg_right ?_)
      (internal_one l v Y F b (wallK l) δ hl hb hL (hf Y) hd hd1)
    exact mul_nonneg (by norm_num) (add_nonneg (avgR_nn ..) (avgG_nn ..))
  have hL0 := NeZero.pos L
  unfold volumeMean
  rw [div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hv v).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_square,mul_comm]

/-- The four remaining estimates at one choice of the scales. The leading
terms have to be bounded together to preserve the coefficient of the jump. -/
structure Residual (P : Bills L) (A d l s T I : ℝ) : Prop where
  energy : ∃ e j : ℝ, 0 ≤ e ∧ 0 ≤ j ∧ Covers (amount P Bill.free) e ∧
    Covers (amount P Bill.jump) j ∧ e + alpha0*j ≤ I + A*d*T
  weak : Covers (amount P Bill.weak) (d^3*l*T)
  error : Covers (amount P Bill.error) (d*s*l*T)

theorem pay_residual {A d s T I : ℝ}
    (hl : 5 ≤ l) (hL : 2*l ≤ L) (hk : 0 < κ) (hk1 : κ ≤ 1/4)
    (ha : 0 ≤ A) (hd1 : d ≤ 1) (hls : (l:ℝ) ≤ d*s)
    (ht : 0 ≤ T) (hi : I ≤ T) (hf : ∀ Y, IsHoleFamily Y (F Y))
    (h : Residual (bothAt b l K θ κ F) A d l s T I)
    (hn : Covers (amount (bothAt b l K θ κ F) Bill.noise) (d^3*s*l*T))
    (hw : ∑ v, wallBudget l v κ (8*b+4) F ≤ (L:ℝ)^2 * (d*s*l*T)) :
    ∃ e j : ℝ, 0 ≤ e ∧ 0 ≤ j ∧ e + alpha0*j ≤ I + A*d*T ∧
      Paid (bothAt b l K θ κ F) (limitBill A d l s T e j) := by
  obtain ⟨e,j,he,hj,he',hj',hu⟩ := h.energy
  have hm : e ≤ (1+A)*T := by
    have hα : 0 ≤ alpha0 := by unfold alpha0; norm_num
    linarith only [hu,hi,mul_nonneg hα hj,mul_le_mul_of_nonneg_right hd1 (show 0 ≤ A*T by positivity)]
  have hc := variation_cover l hl hL he'
  have hx := exception_cover hl hL hf hw
  have hw' := marks_cover hl hL hk hk1 hc h.error hx
  have hlr : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  exact ⟨e,j,he,hj,hu,he',hj',hc,h.weak,
    hw'.weaken (fun _ _ _ => le_rfl) (limit_mark_ok ha hlr hls ht hm),hn,h.error⟩

end SquareTJ.Large31
