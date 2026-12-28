-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SnapVolume
import Mathlib

/-! # Exact law of a translated and snapped region -/

@[expose] public section
noncomputable section
namespace WeakExchange.Geometry
open HubbardCoexistence HubbardSurface

variable {d L m l q : ℕ} [NeZero L] {A : ℝ} {w : Fin d → Fin q → ℝ}

def shiftLaw (hw : IsBoundedShiftLaw d q A w) : Law (ShiftSample d q) where
  weight := shiftWeight w
  nonnegative := shiftWeight_nonneg hw
  total := by
    unfold shiftWeight
    rw [← Fintype.prod_sum]
    simp [hw.sum_one]

def placement (m l : ℕ) (hw : IsBoundedShiftLaw d q A w) (O : Finset (Site d L)) :
    Law (Finset (Site d L)) :=
  ((shiftLaw hw).withUniform (PartSample d L m l)).image
    (fun e => snappedSurface m l O (shiftToSite e.1) e.2)

lemma placement_mean (hw : IsBoundedShiftLaw d q A w) (O : Finset (Site d L))
    (f : Finset (Site d L) → ℝ) :
    (placement m l hw O).mean f = (shiftLaw hw).mean (fun τ =>
      (∑ ω : PartSample d L m l, f (snappedSurface m l O (shiftToSite τ) ω)) /
         (Fintype.card (PartSample d L m l):ℝ)) := by
  rw [placement, Law.mean_image, Law.mean_withUniform]

lemma placement_card (hp : ValidCellParams L m l) (hw : IsBoundedShiftLaw d q A w)
    (O : Finset (Site d L)) :
    (placement m l hw O).mean (fun I => (I.card:ℝ)) = O.card := by
  rw [placement_mean]
  have hτ (τ : ShiftSample d q) :
      (∑ ω : PartSample d L m l, ((snappedSurface m l O (shiftToSite τ) ω).card:ℝ)) /
        (Fintype.card (PartSample d L m l):ℝ) = O.card := by
    rw [← Nat.cast_sum, snap_mean_card hp, Nat.cast_mul, mul_div_cancel_right₀ _ (by positivity)]
  simp_rw [hτ,Law.mean_const]

theorem placement_volume {D : Dim} {W : Fin D.toNat → Fin q → ℝ} (R : ℝ)
    (hp : ValidCellParams L m l) (hw : IsBoundedShiftLaw D.toNat q A W) (O : Region D L) :
    (placement m l hw O).mean (vol D R) = vol D R O := by
  change (placement m l hw O).mean (fun I => (I.card:ℝ) / R^D.toNat) = _
  simp only [vol,div_eq_inv_mul]
  rw [Law.mean_scale,placement_card hp]

lemma placement_event (hw : IsBoundedShiftLaw d q A w) (O : Finset (Site d L))
    (P : Finset (Site d L) → Prop) [DecidablePred P] :
    (placement m l hw O).mean (fun I => if P I then 1 else 0) =
      surfaceProb (Ω := PartSample d L m l) w
        (fun e => P (snappedSurface m l O (shiftToSite e.1) e.2)) := by
  rw [placement_mean]
  refine Finset.sum_congr rfl fun τ _ => ?_
  dsimp only [shiftLaw]
  rw [uniformProb_eq_expect_ite]
  rfl

theorem placement_cut (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {h : ℕ} {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2*h) (hlq : 8*l ≤ q)
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O)
    (hw : IsBoundedShiftLaw d q A w) {x y : Site d L} (he : (torusGraph d L).Adj x y) :
    (placement m l hw O).mean (fun I => if x ∈ I ↔ y ∈ I then 0 else 1) ≤
      64 * A / (11 * (q:ℝ)) := by
  have heq (I : Finset (Site d L)) : (if x ∈ I ↔ y ∈ I then (0:ℝ) else 1) =
      if (x ∈ I ∧ y ∉ I) ∨ (x ∉ I ∧ y ∈ I) then 1 else 0 := by
    by_cases hx : x ∈ I <;> by_cases hy : y ∈ I <;> simp [hx,hy]
  simp_rw [heq]
  rw [placement_event]
  exact prob_bond_connects_snappedSurface_le_weighted hp hq hqL hgap hqh hlq hO hw he

end WeakExchange.Geometry
