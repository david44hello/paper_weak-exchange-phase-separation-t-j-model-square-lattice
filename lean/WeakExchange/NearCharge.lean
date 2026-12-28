-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.NearSurfacePeriod
public import WeakExchange.Crude
public import WeakExchange.OutsideLabels
import Mathlib

/-! # Mean cost of a near-surface cube in the one-body replacement -/

@[expose] public section
noncomputable section
namespace WeakExchange.NearSurface
open HubbardCoexistence HubbardFerro HubbardSurface
open scoped BigOperators

variable {d : Dim} {L q : ℕ} [NeZero L] {R w ς ζ C₂ : ℝ}

def cubeCost (W : Window) (ς : ℝ) (kc : ℕ) (ζ R : ℝ) (q : ℕ)
    (p : Pair d L) (I : Region d L) (z : Sites d L) :=
  tildeQGen WeakExchange.textureCutoff W ς kc ζ R p I (cube q z)

lemma cubeCost_nonneg (W : Window) (ς : ℝ) (kc : ℕ) (ζ R : ℝ) (q : ℕ)
    (p : Pair d L) (I : Region d L) (z : Sites d L) :
    0 ≤ cubeCost W ς kc ζ R q p I z := by
  unfold cubeCost tildeQGen
  refine add_nonneg ?_ (localTrace_nonneg p _)
  rw [← mean_nearBlockQ_eq_nearPairQ]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun a _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun s _ => ?_))
  unfold nearShifted
  refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => ?_)
  dsimp only
  split
  · exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

lemma volume_enlarged {z : Sites d L} (hR : 0 < R) (hq : 0 < q) (hd : q ∣ L)
    (hz : z ∈ corners d L q) :
    vol d R (enlarged d L q z) ≤ (3:ℝ)^d.toNat * ((q:ℝ)/R)^d.toNat := by
  rw [vol,div_pow,← mul_div_assoc,← mul_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Outside.enlarged_card_le hq hd hz)
    (by positivity)

def capFactor (d : Dim) (C₂ : ℝ) := 16*(3:ℝ)^d.toNat + 36865*C₂

lemma q_trace_price (W : Window) (p : Pair d L)
    (hR : 0 < R) (hq : 0 < q) (hd : q ∣ L) (hr : R ≤ q)
    (hw : 4*(W.stop:ℝ)+1 ≤ R) {z : Sites d L} (hz : z ∈ corners d L q)
    (hζ : ζ ≤ 1) (C₂ : ℝ) :
    let s := (q:ℝ) / R
    let Y := thicken d (ζ*R) (cube q z)
    p.q W R Y + p.localTrace Y ≤
      capFactor d C₂ * s^d.toNat +
        36865 * max 0 (p.q W R (enlarged d L q z) - C₂ * s^d.toNat) := by
  intro s Y
  have hs : Y ⊆ enlarged d L q z := Crude.thicken_cube_subset_enlarged hq hd hz
    ((mul_le_of_le_one_left hR.le hζ).trans hr)
  have ht := ShiftBounds.localTrace_enlarged_le_vol_add_q p W hd hw hr z
  have hv := volume_enlarged hR hq hd hz
  have hx := le_max_right 0 (p.q W R (enlarged d L q z) - C₂*s^d.toNat)
  have hvol : vol d R (enlarged d L q z) ≤ (3:ℝ)^d.toNat*s^d.toNat := hv
  unfold capFactor
  linarith only [ShiftBounds.q_mono p W R hs, localTrace_mono p hs, ht, hvol, hx]

def areaFactor (d : Dim) := nearSurfaceConst d 16 2304 * 10

lemma areaFactor_pos (d : Dim) : 0 < areaFactor d := by
  have := distProbConst_pos d
  unfold areaFactor nearSurfaceConst case1StepConst case2StepConst
  positivity

theorem choose_layer (d : Dim) (hw : 0 < w) (hC : 0 ≤ C₂) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1/200 ∧ 2 * areaFactor d * ζ * capFactor d C₂ ≤ 1/w := by
  have ha := areaFactor_pos d
  have hc : 0 < capFactor d C₂ := by unfold capFactor; positivity
  let a := 2 * areaFactor d * capFactor d C₂
  have hp : 0 < a := by unfold a; positivity
  let ζ := min (1/200) ((1/w)/a)
  have hz : ζ ≤ (1/w)/a := min_le_right _ _
  refine ⟨ζ,by unfold ζ; positivity,min_le_left _ _,?_⟩
  refine le_trans (le_of_eq ?_) ((le_div_iff₀ hp).mp hz)
  unfold a
  ring

end WeakExchange.NearSurface
