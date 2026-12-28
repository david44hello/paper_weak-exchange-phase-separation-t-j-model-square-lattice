-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PeriodForms
import Mathlib

/-! # Excess comparison between a cut period and the infinite lattice -/

@[expose] public section
noncomputable section
namespace WeakExchange.Period
open HubbardCoexistence HubbardFerro HubbardSurface Tails Filter Topology
open scoped Matrix

variable {d : Dim} {L : ℕ} [NeZero L] {p : Pair d L} {t : Sites d L} {W : Window}

/-- Reference form on the lifted lattice. In dimension two the
threshold test is retained before comparison with the periodic form. -/
theorem form_lift_le (h : buffered p t W.stop) (hα : 1 - thetaVal d ≤ W.α) (R : ℝ) :
    R^2 * formQ d (thetaVal d) W.n W.s (liftSet t p.Ω) (liftSpin p t) (liftGamma p t) ≤
      p.qbar W R Finset.univ := by
  rw [qbar_columns,← spinColumn_gram]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← Equiv.sum_comp (spinEquiv d L)]
  cases d with
  | d2 =>
    have ha : 0.466 ≤ W.α := by norm_num [thetaVal] at hα; linarith
    refine (formQ_le_latQbar_d2 W.threshold W.small W.n W.s _ _ _
      (liftSpin_unit p t) (fun i => spinColumn_off p t (spinEquiv .d2 L i))
      (fun i => spinColumn_carry p t (spinEquiv .d2 L i))).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    change (∑ a : Fin Dim.d2.toNat, scaleAvg W.n W.s (HubbardPlane.latQ W.δ
      (fun z => rankOneProj (liftSpin p t z)) (spinColumn p t (spinEquiv .d2 L i)) a)) ≤ _
    exact Finset.sum_le_sum fun a _ => scaleAvg_mono fun z hz =>
      shift_d2 h ha _ a (mem_dyadicScales_pos W.first hz).2
  | d3 =>
    have ha : 0.653 ≤ W.α := by norm_num [thetaVal] at hα; linarith
    have hf := formQ_eq_latQbar_d3 W.n W.s (liftSet t p.Ω) (liftSpin p t)
      (fun i => spinColumn p t (spinEquiv .d3 L i))
      (fun x _ => liftSpin_unit p t x) (fun i => spinColumn_off p t (spinEquiv .d3 L i))
      (fun i x _ => spinColumn_carry p t (spinEquiv .d3 L i) x)
    refine hf.le.trans (Finset.sum_le_sum fun i _ => ?_)
    change (∑ a : Fin Dim.d3.toNat, scaleAvg W.n W.s (HubbardTexture.latQ
      (fun z : Lattice .d3 => if z ∈ liftSet t p.Ω then rankOneProj (liftSpin p t z) else 0)
      (spinColumn p t (spinEquiv .d3 L i)) a)) ≤ _
    exact Finset.sum_le_sum fun a _ => scaleAvg_mono fun z hz =>
      shift_d3 h ha _ a (mem_dyadicScales_pos W.first hz).2

theorem energy_lift_le (h : buffered p t W.stop) (hα : 1 - thetaVal d ≤ W.α) (R μ : ℝ) :
    latticeEnergy d R μ (thetaVal d) W.n W.s (liftSet t p.Ω) (liftSpin p t) (liftGamma p t) ≤
      p.excess W R μ Finset.univ := by
  rw [latticeEnergy,Pair.excess,card_lift,Finset.inter_univ,lift_total_trace]
  exact add_le_add (sub_le_sub (form_lift_le h hα R) le_rfl) le_rfl

end WeakExchange.Period
