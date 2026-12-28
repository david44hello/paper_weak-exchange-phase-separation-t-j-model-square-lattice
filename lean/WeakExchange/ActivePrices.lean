-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ActiveMean
public import WeakExchange.FullCellsKernel
import Mathlib

/-! # Bad and empty cells for a fixed one-body pair -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open HotCubes GluePrice HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators Classical

variable {d : Dim} {L q : ℕ} [NeZero L] {R w η : ℝ} {O I : Region d L}
  {π : Law (Region d L)} {z : Sites d L}

def badCost (K : Cells d L R w) (η : ℝ) (q : ℕ) (p : Pair d L)
    (I : Region d L) (z : Sites d L) :=
  ∑ a ∈ cubeActiveCells K q I z,
    if p.bad R η (K.large a) then 1 + p.localTrace (K.large a) else 0

/-- We may charge all active empty cells, including those outside the
two thinner bands. The active-cell bound still gives the correct power. -/
def emptyCost (K : Cells d L R w) (η : ℝ) (q : ℕ) (p : Pair d L)
    (I : Region d L) (z : Sites d L) :=
  ∑ a ∈ cubeActiveCells K q I z,
    if p.empty R η (K.large a) then w^(d.toNat-1) else 0

lemma badCost_nonneg (K : Cells d L R w) (η : ℝ) (q : ℕ) (p : Pair d L)
    (I : Region d L) (z : Sites d L) : 0 ≤ badCost K η q p I z := by
  refine Finset.sum_nonneg fun a _ => ?_
  split
  · exact add_nonneg zero_le_one (NearSurface.localTrace_nonneg p _)
  · exact le_rfl

theorem badCost_mean (K : Cells d L R w) (hπ : SurfaceLaw d R w 10 q O π)
    (hq : 0 < q) (hd : q ∣ L) (hz : z ∈ corners d L q)
    (hR : 1 ≤ R) (hw : 1 ≤ w) (h28 : 28*w*R ≤ q)
    (η : ℝ) (p : Pair d L) :
    π.mean (fun I => badCost K η q p I z) ≤
      stripFactor d * w / ((q:ℝ)/R) * K.badCharge η p (enlarged d L q z) := by
  refine active_mean K hπ hq hd hz hR hw h28
    (fun a => if p.bad R η (K.large a) then 1+p.localTrace (K.large a) else 0) ?_
  intro a
  split
  · exact add_nonneg zero_le_one (NearSurface.localTrace_nonneg p _)
  · exact le_rfl

lemma emptyCost_cap (K : Cells d L R w) (hπ : SurfaceLaw d R w 10 q O π)
    (hq : 0 < q) (h2q : 2*q < L) (hR : 2 ≤ R) (hw : 1 ≤ w) (h6 : 6*w*R ≤ q)
    (hi : 0 < π.weight I) (η : ℝ) (p : Pair d L) (z : Sites d L) :
    emptyCost K η q p I z ≤
      activeCellsConst d * 10 * ((q:ℝ)/R)^(d.toNat-1) := by
  have hv := card_activeCells_cube_le hq (by omega) h2q hR hw h6 K (hπ.1 I hi).2.2.1 z
  have hw' := zero_lt_one.trans_le hw
  calc
    _ ≤ ∑ _ ∈ cubeActiveCells K q I z, w^(d.toNat-1) := by
      refine Finset.sum_le_sum fun a _ => ?_
      split
      · exact le_rfl
      · positivity
    _ = ((cubeActiveCells K q I z).card:ℝ) * w^(d.toNat-1) := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ activeCellsConst d * 10 * (((q:ℝ)/R)/w)^(d.toNat-1) * w^(d.toNat-1) :=
      mul_le_mul_of_nonneg_right hv (by positivity)
    _ = _ := by rw [mul_assoc (activeCellsConst d * 10),← mul_pow,div_mul_cancel₀ _ hw'.ne']

lemma area_le_volume (K : Cells d L R w) (hr : 0 < R) (hw : 0 < w) (a : Sites d L) :
    w^(d.toNat-1) ≤ ((8:ℝ)^d.toNat / w) * vol d R (K.box a) := by
  have hd : 1 ≤ d.toNat := by cases d <;> decide
  have hkw : w ≤ 8*((K.k:ℝ)/R) := by
    rw [← mul_div_assoc,le_div_iff₀ hr]
    linarith [K.size.1]
  rw [vol,K.box_card_eq,Nat.cast_pow,← div_pow,div_mul_eq_mul_div,le_div_iff₀ hw,
    ← pow_succ,Nat.sub_add_cancel hd,← mul_pow]
  exact pow_le_pow_left₀ hw.le hkw _

theorem emptyCost_mean (K : Cells d L R w) (hπ : SurfaceLaw d R w 10 q O π)
    (hq : 0 < q) (hd : q ∣ L) (hz : z ∈ corners d L q)
    (hR : 1 ≤ R) (hw : 1 ≤ w) (h28 : 28*w*R ≤ q)
    (η : ℝ) (p : Pair d L) :
    π.mean (fun I => emptyCost K η q p I z) ≤
      (stripFactor d * 8^d.toNat) / ((q:ℝ)/R) * K.emptyVolume η p (enlarged d L q z) := by
  let f := fun a => if p.empty R η (K.large a) then w^(d.toNat-1) else 0
  have hr := zero_lt_one.trans_le hR
  have hw' := zero_lt_one.trans_le hw
  have hf : ∀ a, 0 ≤ f a := by intro a; unfold f; split <;> positivity
  have hc := stripFactor_pos d
  have h₁ : (∑ a ∈ K.inside (enlarged d L q z), f a) ≤
      (8^d.toNat / w) * K.emptyVolume η p (enlarged d L q z) := by
    rw [Cells.emptyVolume, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    unfold f
    split
    · exact area_le_volume K hr hw' a
    · rw [mul_zero]
  refine (active_mean K hπ hq hd hz hR hw h28 f hf).trans ?_
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity :
    0 ≤ stripFactor d * w / ((q:ℝ)/R))).trans (le_of_eq ?_)
  rw [← mul_assoc]
  congr 1
  field_simp

end WeakExchange.TruncatedPair
