-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31Exchange
import Mathlib

/-!
# The flipped spin on the two sides of a gap (`SquareTJ.Large31FlipGaps`)

This is `gap_mean` for a flipped spin next to the hole. The hole is at `y - e_a`, and the flipped spin is at `y` or at `y + r e_a`. The sites
`y` run over ends `E v` that have at most the probability `θ`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open MeasureTheory

section Line
variable [Mesh] {L : ℕ} [NeZero L]

open Classical in
/-- The squared difference of the amplitudes with the hole at `x` and the flipped spin at `x + p e_a` or at `x + q e_a`, if the
two sites lie in one cell, carry spins, and are not flipped in the label `ω`. -/
def flipT (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (u u' : Fin 2 → ℤ) (x : T2 L)
    (ω : T2 L → Label (T2 L)) : ℝ :=
  if cellIdx l v (x + fun j => (u j : ZMod L)) = cellIdx l v (x + fun j => (u' j : ZMod L)) ∧
      x + (fun j => (u j : ZMod L)) ∉ insert x Y ∧ x + (fun j => (u' j : ZMod L)) ∉ insert x Y then
    (if ¬Flipped l v ω (x + fun j => (u j : ZMod L)) ∧ ¬Flipped l v ω (x + fun j => (u' j : ZMod L)) then
      ‖amplAt l v Y g (addFlip l v ω (x + fun j => (u j : ZMod L))) x -
        amplAt l v Y g (addFlip l v ω (x + fun j => (u' j : ZMod L))) x‖ ^ 2 else 0) else 0

open Classical in
lemma integral_flipT (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (hg : IsHoleFamily Y g)
    (u u' : Fin 2 → ℤ) (x : T2 L) :
    Integrable (flipT l v Y g u u' x) (allMeasure _ _) ∧
    ∫ ω, flipT l v Y g u u' x ω ∂allMeasure _ _ ≤ 4 * (if x + (fun j => (u j : ZMod L)) ∉ insert x Y ∧
        x + (fun j => (u' j : ZMod L)) ∉ insert x Y then
      pairE (x + fun j => (u j : ZMod L)) (x + fun j => (u' j : ZMod L)) (g x) else 0) := by
  by_cases hc : cellIdx l v (x + fun j => (u j : ZMod L)) = cellIdx l v (x + fun j => (u' j : ZMod L)) ∧
      x + (fun j => (u j : ZMod L)) ∉ insert x Y ∧ x + (fun j => (u' j : ZMod L)) ∉ insert x Y
  · have e : flipT l v Y g u u' x = fun ω => if ¬Flipped l v ω (x + fun j => (u j : ZMod L)) ∧
        ¬Flipped l v ω (x + fun j => (u' j : ZMod L)) then
      ‖amplAt l v Y g (addFlip l v ω (x + fun j => (u j : ZMod L))) x -
        amplAt l v Y g (addFlip l v ω (x + fun j => (u' j : ZMod L))) x‖ ^ 2 else 0 := by
      funext ω; unfold flipT; rw [ite_eq_left hc]
    rw [e, ite_eq_left hc.2]
    obtain ⟨h1, h2⟩ := label_exchange l v Y g hg x _ _ hc.1 hc.2.1 hc.2.2
    refine ⟨h1, h2.trans (le_of_eq ?_)⟩
    unfold sqn pairE
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  · have e : flipT l v Y g u u' x = fun _ => 0 := by funext ω; unfold flipT; rw [ite_eq_right hc]
    rw [e, integral_zero]
    refine ⟨integrable_zero _ _ _, ?_⟩
    split_ifs
    · exact mul_nonneg (by norm_num) (HubbardPlane.walk_pairE_nonneg _ _ _)
    · norm_num

end Line

open Classical in
/-- **The flipped spin on the two sides of a gap, in the mean over the translations**, for one pair of offsets. -/
theorem flip_gap_mean : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l ρ : ℕ) (f : Fam L) (u u' : Fin 2 → ℤ)
    (E : T2 L → T2 L → Prop) (θ : ℝ), 1 ≤ ρ → C * ρ ≤ L → (∀ Y, IsHoleFamily Y (f Y)) → (∀ j, |u j| ≤ ρ) → (∀ j, |u' j| ≤ ρ) →
    u ≠ 0 → u' ≠ 0 → u ≠ u' → 0 ≤ θ → (∀ x, ((Finset.univ.filter fun v => E v x).card : ℝ) ≤ θ * (L : ℝ) ^ 2) →
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ x : T2 L, (if E v x then ∫ ω, flipT l v Y (f Y) u u' x ω ∂allMeasure _ _ else 0) ≤
      (L : ℝ) ^ 2 * (C * θ * (ρ : ℝ) ^ 2 * kinG f) := by
  obtain ⟨C, hC, H⟩ := loopG
  refine ⟨4 * C, by positivity, ?_⟩
  intro _ L _ l ρ f u u' E θ hρ hL hf hu hu' h0 h0' hne hθ hE
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h := H L ρ (sg0 L) f u u' hρ (by nlinarith) hf hu hu' h0 h0' hne
  set ex : Finset (T2 L) → T2 L → ℝ := fun Y x => (if x + (fun j => (u j : ZMod L)) ∉ insert x Y ∧
        x + (fun j => (u' j : ZMod L)) ∉ insert x Y then
      pairE (x + fun j => (u j : ZMod L)) (x + fun j => (u' j : ZMod L)) (f Y x) else 0) with hex
  have hex0 : ∀ Y x, 0 ≤ ex Y x := fun Y x => by
    simp only [hex]
    split_ifs
    · exact HubbardPlane.walk_pairE_nonneg _ _ _
    · exact le_rfl
  calc _ ≤ ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ x : T2 L, (if E v x then 4 * ex Y x else 0) := by
        refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun x _ => ?_
        split_ifs
        · exact (integral_flipT l v Y (f Y) (hf Y) u u' x).2
        · exact le_rfl
    _ = ∑ Y : Finset (T2 L), ∑ x : T2 L, ∑ v : T2 L, (if E v x then 4 * ex Y x else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun Y _ => Finset.sum_comm
    _ ≤ ∑ Y : Finset (T2 L), ∑ x : T2 L, θ * (L : ℝ) ^ 2 * (4 * ex Y x) := by
        refine Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun x _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hE x) (mul_nonneg (by norm_num) (hex0 Y x))
    _ = θ * (L : ℝ) ^ 2 * (4 * ∑ Y : Finset (T2 L), ∑ x : T2 L, ex Y x) := by simp only [Finset.mul_sum]
    _ ≤ θ * (L : ℝ) ^ 2 * (4 * (C * (ρ : ℝ) ^ 2 * kinG f)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity)
    _ = _ := by ring

end SquareTJ.Large31
