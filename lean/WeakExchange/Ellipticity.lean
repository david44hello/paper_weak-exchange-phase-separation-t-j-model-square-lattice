-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.OneBody
public import HubbardPlane.Limit.PairTerm
import all HubbardFerro.Typical.Section41Mid
import Mathlib

/-! # Comparison of the two local shifted-difference forms -/

@[expose] public section
noncomputable section
namespace WeakExchange.Pair
open HubbardCoexistence HubbardFerro HubbardTexture
open scoped Matrix

variable {d : Dim} {L : ℕ} [NeZero L] (p : Pair d L)

lemma line_isProj (x : Sites d L) : IsProj (p.line x) := by
  have h := (HubbardFerro.Assembly.rankOneProj_isProj (p.unit x)).1
  unfold line siteP
  split_ifs <;> first | exact h | simp [IsProj]

lemma line_contracts (x : Sites d L) (v : Spinor) :
    sq2 (p.line x *ᵥ v) ≤ sq2 v := by
  have h := HubbardPlane.sq2_sub_proj (p.line_isProj x) v
  apply sub_nonneg.mp
  change 0 ≤ HubbardPlane.sq2 v - HubbardPlane.sq2 (p.line x *ᵥ v)
  rw [← h]
  exact sq2_nonneg _

lemma bond_bounds (W : Window) (x y : Sites d L) (v : Spinor) :
    W.α * sq2 v ≤ p.bondForm W x y v ∧ p.bondForm W x y v ≤ sq2 v := by
  unfold bondForm
  have hc := sub_nonneg.mpr W.upper
  split
  · exact ⟨mul_le_of_le_one_left (sq2_nonneg _) W.upper, le_rfl⟩
  · constructor
    · exact le_add_of_nonneg_right (mul_nonneg (by positivity)
        (add_nonneg (sq2_nonneg _) (sq2_nonneg _)))
    · have h := mul_le_mul_of_nonneg_left
        (add_le_add (p.line_contracts x v) (p.line_contracts y v)) hc
      linarith only [h]

lemma energy_mono (Y : Finset (Sites d L)) (R : ℝ) (W : Window)
    {A B : Sites d L → Sites d L → Spinor → ℝ} (c : ℝ)
    (hb : ∀ x y v, c * A x y v ≤ B x y v) :
    c * (∑ a, HubbardFerro.scaleAvg W.n W.s (p.shifted Y R A a)) ≤
      ∑ a, HubbardFerro.scaleAvg W.n W.s (p.shifted Y R B a) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  unfold HubbardFerro.scaleAvg
  rw [mul_left_comm c, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  rw [mul_left_comm c, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (by positivity)
  unfold shifted
  rw [mul_left_comm c, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
  dsimp only
  split
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hb _ _ _
  · simp

/-- For both dimensions and every subset, the cost with spin projections
lies between α times the unrestricted difference cost and that cost. -/
theorem qbar_bounds (W : Window) (R : ℝ) (Y : Finset (Sites d L)) :
    W.α * p.q W R Y ≤ p.qbar W R Y ∧ p.qbar W R Y ≤ p.q W R Y := by
  constructor
  · exact p.energy_mono Y R W W.α (fun x y v => (p.bond_bounds W x y v).1)
  · rw [← one_mul (p.qbar W R Y)]
    apply p.energy_mono Y R W 1
    intro x y v
    rw [one_mul]
    exact (p.bond_bounds W x y v).2

/-- In a region of constant spin direction the correction vanishes
on differences carried by that line, for every allowed coefficient. -/
theorem bondForm_on_line (W : Window) (x y : Sites d L) (v : Spinor)
    (hx : p.line x *ᵥ v = v) (hy : p.line y *ᵥ v = v) :
    p.bondForm W x y v = sq2 v := by
  unfold bondForm
  split
  · rfl
  · rw [hx, hy]; ring

end WeakExchange.Pair
