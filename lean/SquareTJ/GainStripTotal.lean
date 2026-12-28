-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainStripSite
public import SquareTJ.CrudeGradLongLayer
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

variable [Mesh] {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (κ : ℝ)

local notation "CI" => cellIdx l v
open Mean

local notation "Ω" => (T2 L → Label (T2 L))
local notation "μ" => allMeasure (T2 L) (T2 L)
local notation "CS" => Body.cellSites (cellIdx (d := 2) l v)

variable (r : ℕ) (x : T2 L) (g : T2 L → Cfg (T2 L) → ℂ)

open SquareTJ.CrudeGrad (cutSector)

omit [Mesh] in
lemma pair_cost_cut (χ : Sites .d2 L → ℝ) (φ : Wave .d2 L) (B : Region .d2 L) :
    HubbardDoping.Spin.pairSum B (cutSector χ φ Y x) =
      χ x ^ 2 * HubbardDoping.Spin.pairSum B (holeAmp φ Y x) := by
  unfold HubbardDoping.Spin.pairSum pairE
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun σ _ => ?_
  have h (τ : Cfg (Sites .d2 L)) :
      cutSector χ φ Y x τ = (χ x:ℂ) * holeAmp φ Y x τ := rfl
  erw [h,h,← mul_sub,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

omit [Mesh] in
lemma pair_cost_sum (hl : 3 ≤ l) (hL : 4000*l ≤ L)
    (χ : Sites .d2 L → ℝ) (φ : Wave .d2 L) :
    (∑ Z : Finset (T2 L), ∑ z : T2 L, HubbardDoping.Spin.pairSum (boxAt (5*l) z \ insert z Z)
      (cutSector χ φ Z z)) ≤
      366025 * HubbardDoping.Loops.loopConst 2 * ((l:ℝ)^6 * kinG (cutSector χ φ)) := by
  have hbox := box_singlets (L := L) (b := 5*l) (by omega) (by omega) χ φ
  have hk := kinWt_nonneg χ φ
  have hloop := loopConst_nonneg
  have hkin : kinG (cutSector χ φ) = kinWt χ φ := CrudeGrad.kinG_cut (by omega) χ φ
  rw [hkin]
  refine le_trans (le_of_eq ?_) (hbox.trans ?_)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    erw [← sum_pairSum_box φ (5*l) z,Finset.mul_sum]
    exact Finset.sum_congr rfl fun Z _ => pair_cost_cut Z z χ φ _
  · have hlr : (3:ℝ) ≤ l := by exact_mod_cast hl
    have h1 : ((2 * (5 * l) + 1 : ℕ) : ℝ) ≤ 11 * (l : ℝ) := by push_cast; linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 4
    have h3 : 0 ≤ HubbardDoping.Loops.loopConst 2 * ((5 * l : ℕ) : ℝ) ^ 2 * kinWt χ φ := by positivity
    refine (mul_le_mul_of_nonneg_right h2 h3).trans (le_of_eq ?_)
    push_cast; ring

def stripTotal (F : Fam L) :=
  ∑ Z : Finset (T2 L), ∑ z : T2 L, ∫ η, stripBudget l v Z η κ r z (F Z) ∂μ

/-- No occupation error occurs in the term for flips close to a wall. -/
theorem strip_total_le (hl : 3 ≤ l) (hL : 4000*l ≤ L) (hk : 0 < κ)
    (χ : Sites .d2 L → ℝ) (φ : Wave .d2 L) :
    ∑ w : T2 L, stripTotal l w κ r (cutSector χ φ) ≤
      (L:ℝ)^2 * (11712800 * HubbardDoping.Loops.loopConst 2 * r / κ) *
        ((l:ℝ)^2 * kinG (cutSector χ φ)) := by
  let F : Fam L := cutSector χ φ
  let T := (L:ℝ)^2 * 32 * r / (κ * (l:ℝ)^4)
  have hT : 0 ≤ T := by unfold T; positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (pair_cost_sum l hl hL χ φ) hT).trans (le_of_eq ?_))
  · unfold stripTotal
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun Z _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ =>
      strip_site_sum l Z κ r z (F Z) hl (by omega) hk (CrudeGrad.cutSector_valid χ φ Z)
  · have hlr : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    unfold T
    field_simp
    <;> ring

end SquareTJ.Large31
