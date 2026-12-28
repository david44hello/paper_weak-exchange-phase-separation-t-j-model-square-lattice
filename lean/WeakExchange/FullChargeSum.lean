-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullChargeMean
import Mathlib

/-! # Full-box sum and bounded assignment to bad neighbors -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullCharge
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ς ζ η μ τ : ℝ}
  {K : Cells d L R w} {I : Region d L} {P : Finset (Region d L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {x z : Sites d L} {p : Pair d L} {u : Spinor}

/-- Total allowance for the full neighbors of one bad box. -/
def badFactor (d : Dim) (w : ℝ) :=
  volumeFactor d * w^d.toNat * ((3^d.toNat - 1 : ℕ) : ℝ)

lemma badFactor_nonneg (d : Dim) (hw : 0 ≤ w) : 0 ≤ badFactor d w := by
  have := volumeFactor_pos d
  unfold badFactor
  positivity

/-- First sum before imposing any thickness hypothesis on the exterior. -/
theorem mean_full_le_adjacent (s : Side I τ P ι κ) (K : Cells d L R w)
    (hw : 0 < w) (hb : CellBounds d L R w ς ζ η μ q kc)
    (hp : ∀ t : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q t) j).card:ℝ) ≤ A)
    (ω : ReadSpace I τ P ι) (l : ℕ) :
    (SpinGrid.law w).mean (fun i => ∑ z ∈ fullBoxes K η I (s.pair ω),
      s.localCost ς ζ μ η (freeRate d l) kc (SpinGrid.spin w i) K ω z) ≤
      s.mass ω * (priceFactor d A * w^(d.toNat-2) * (fullBoxes K η I (s.pair ω)).card +
        volumeFactor d * w^d.toNat * (adjacentFull K η I (s.pair ω)).card) := by
  let F := fullBoxes K η I (s.pair ω)
  let T (z : Sites d L) := ¬ K.box z ⊆ away d (2*R) (origNonFullRegion K η I (s.pair ω))
  let C := s.mass ω * (priceFactor d A * w^(d.toNat-2))
  let B := s.mass ω * (volumeFactor d * w^d.toNat)
  have hm : 0 ≤ s.mass ω := nsqSide_nonneg _
  have hc : 0 ≤ C := mul_nonneg hm
    (mul_nonneg (priceFactor_pos d (planes_nonneg hp)).le (pow_nonneg hw.le _))
  rw [Law.mean_sum]
  calc
    _ ≤ ∑ z ∈ F, (C + if T z then B else 0) := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨hv,hr⟩ := hb s K l hp ω z (Finset.mem_filter.mp hz).2
      by_cases h : T z
      · rw [ite_eq_left h]
        exact ((SpinGrid.law w).mean_const_le fun i _ => hv i).trans (le_add_of_nonneg_left hc)
      rw [ite_eq_right h,add_zero]
      exact hr (not_not.mp h)
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
        nsmul_eq_mul,nsmul_eq_mul]
      have ht : F.filter T = adjacentFull K η I (s.pair ω) := rfl
      rw [ht]
      unfold C B F
      ring

/-- The active full-cell sum after the direction average. The same grid
index is used in all summands. The coefficient of each bad box already
includes the maximum multiplicity of the assignment. -/
theorem mean_full_le (s : Side I τ P ι κ) (K : Cells d L R w)
    (hr : 1 ≤ R) (hw : 24 ≤ w) (hq : 40*w*R ≤ (q:ℝ))
    (ht : ThickBoxes d q Iᶜ) (he : 2*η < rhoStarConst d)
    (hb : CellBounds d L R w ς ζ η μ q kc)
    (hp : ∀ t : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q t) j).card:ℝ) ≤ A)
    (ω : ReadSpace I τ P ι) (l : ℕ) :
    (SpinGrid.law w).mean (fun i =>
      ∑ z ∈ (activeBoxes K I).filter (fun z => (s.pair ω).eFull R η Iᶜ (K.large z)),
        s.localCost ς ζ μ η (freeRate d l) kc (SpinGrid.spin w i) K ω z) ≤
      s.mass ω * (priceFactor d A * w^(d.toNat-2) * (fullBoxes K η I (s.pair ω)).card +
        badFactor d w * (badBoxes K η I (s.pair ω)).card) := by
  have hw0 : 0 < w := by linarith
  have hm : 0 ≤ s.mass ω := nsqSide_nonneg _
  refine (mean_full_le_adjacent s K hw0 hb hp ω l).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hm)
  have hv := volumeFactor_pos d
  have ha := Nat.cast_le (α := ℝ) |>.mpr (card_adjacentFull_le K hr hw hq ht he (s.pair ω))
  rw [Nat.cast_mul] at ha
  unfold badFactor
  rw [mul_assoc (volumeFactor d * w^d.toNat)]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

end WeakExchange.FullCharge
