-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainApproxSmall
import all SquareTJ.Large31JumpCross
import all HubbardDoping.Body.Bonds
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

lemma mask_wall_meas (I J : T2 L) :
    MeasurableSet {η : Labels L | WeakWall κ l v (wildWall (8*b+4) l v Y η κ) (noFlip η) I J} := by
  unfold WeakWall
  refine (measurable_flips (fun B => ∀ z ∈ wildWall (8*b+4) l v Y (patternLabel B) κ,
    CI z ≠ I ∧ CI z ≠ J)).inter ?_
  refine (measurable_flips fun B => (((noFlip (patternLabel B)) I).2.card:ℝ) ≤ κ^2*l).inter ?_
  refine (measurable_flips fun B => (((noFlip (patternLabel B)) J).2.card:ℝ) ≤ κ^2*l).inter ?_
  exact measurableSet_le (measurable_angle_labels I J) measurable_const

lemma mask_weak_meas (x : T2 L) :
    MeasurableSet {η : Labels L | WeakB κ l v (wildWall (8*b+4) l v Y η κ) (noFlip η) a x} := by
  unfold WeakB
  refine (measurable_const_event (CI x ≠ CI (x+ee a))).inter ?_
  refine (measurable_flips fun B => ¬Flipped l v (noFlip (patternLabel B)) x).inter ?_
  refine (measurable_flips fun B => ¬Flipped l v (noFlip (patternLabel B)) (x+ee a)).inter ?_
  exact mask_wall_meas b l κ v Y (CI x) (CI (x+ee a))

omit [Mesh] in
lemma bounded_mul_lp {f g : Labels L → ℂ} (hf : Measurable f) (hb : ∀ η, ‖f η‖ ≤ 1)
    (hg : MemLp g 2 μ) : MemLp (fun η => f η * g η) 2 μ := by
  have hm := hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  refine ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).mono'
    (hm.norm.pow 2) (Filter.Eventually.of_forall fun η => ?_)
  change ‖‖f η * g η‖^2‖ ≤ ‖g η‖^2
  rw [Real.norm_of_nonneg (sq_nonneg _),norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (hb η)) _

lemma weak_int (hf : IsHoleFamily Y (F Y)) :
    Integrable (fun η => (billAt b l K θ κ F v Y η a).weak) μ := by
  refine integrable_finsetSum _ fun x _ => ?_
  have h0 := memLp_gl31 b l K θ κ v Y (F Y) hf a (CI (x+ee a))
  have h1 := memLp_gr31 b l K θ κ v Y (F Y) hf a (CI x)
  have h := h0.sub (bounded_mul_lp (cross_measurable_bondPhase l v a x)
    (fun η => cross_bondPhase_norm l v η a x) h1)
  exact ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).indicator
    (mask_weak_meas b l κ v Y a x)

lemma free_int (hf : IsHoleFamily Y (F Y)) :
    Integrable (fun η => (billAt b l K θ κ F v Y η a).free) μ := by
  change Integrable (fun η => endEnergy l v a
    (gl31 b l K θ κ v Y (F Y) η a) (gr31 b l K θ κ v Y (F Y) η a)) μ
  unfold endEnergy
  refine integrable_finsetSum _ fun x _ => ?_
  by_cases hx : CI x = CI (x+ee a)
  · simp only [ite_eq_left hx]
    have h := (memLp_gr31 b l K θ κ v Y (F Y) hf a (CI x)).sub
      (memLp_gl31 b l K θ κ v Y (F Y) hf a (CI x))
    exact ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).div_const _
  · simp only [ite_eq_right hx]
    exact integrable_zero _ _ _

end SquareTJ.Large31
