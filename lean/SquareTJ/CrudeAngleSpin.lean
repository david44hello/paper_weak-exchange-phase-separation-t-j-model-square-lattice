-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55Defs
public import WeakExchange.CrudeSigma
public import HubbardCoexistence.Phys.DropletState.Align
import Mathlib

/-!
# Singlets by a third site (`SquareTJ.CrudeAngleSpin`)

With the hole at `x`, the singlet energy of a pair `p, q` is at most the mean of the singlet
energies of the pairs `p, u` and `q, u` over the sites `u` of a window, up to the weight of the
states with another hole in the window.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeAngle

open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Droplet HubbardCoexistence.Phys.Plaquette
open scoped BigOperators

variable {L : ℕ} [NeZero L]

/-- Singlets of `p, q` with the hole at `x`. -/
abbrev sing (x p q : Sites .d2 L) (f : Wave .d2 L) : ℝ := singletIn p q (fun η => η x = none) f

lemma sing_nonneg (x p q : Sites .d2 L) (f : Wave .d2 L) : 0 ≤ sing x p q f :=
  Crude.singletIn_nonneg _ _ _ f

lemma swapCost_le_sing {b : ℕ} {x p u : Sites .d2 L} (hp : x ≠ p) (hu : x ≠ u)
    (hpb : torusMaxDist x p ≤ b) (hub : torusMaxDist x u ≤ b) (f : Wave .d2 L) :
    swapCost x p u f / 4 ≤ sing x p u f + Crude.closeHoleWt .d2 b x f := by
  classical
  let G : TJConf (Sites .d2 L) → ℝ := fun η =>
    if η x = none ∧ ∃ z ∈ holes η, z ≠ x ∧ torusMaxDist x z ≤ b then ‖f η‖ ^ 2 else 0
  have hG0 : ∀ η, 0 ≤ G η := fun η => by dsimp only [G]; split_ifs <;> positivity
  have hsum : ∑ η, ((1 / 2) * G (swapAt p u η) + (1 / 2) * G η) = Crude.closeHoleWt .d2 b x f := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_swapAt p u G]
    unfold Crude.closeHoleWt
    dsimp only [G]
    ring
  rw [← hsum]
  unfold swapCost sing singletIn
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun η _ => ?_
  by_cases hx : η x = none
  · have hsx : swapAt p u η x = none := by rw [swapAt_fix hp hu]; exact hx
    by_cases h : η p ≠ none ∧ η u ≠ none
    · rw [ite_eq_left hx, ite_eq_left (show η x = none ∧ η p ≠ none ∧ η u ≠ none from ⟨hx, h⟩)]
      linarith [hG0 η, hG0 (swapAt p u η)]
    · rw [ite_eq_left hx, ite_eq_right (show ¬ (η x = none ∧ η p ≠ none ∧ η u ≠ none) from
        fun h' => h h'.2)]
      have hsp : swapAt p u η p = η u := by simp [swapAt]
      have hsu : swapAt p u η u = η p := by simp [swapAt]
      have h1 : η p = none ∨ η u = none := by
        by_contra hc
        push Not at hc
        exact h hc
      have hg : G η = ‖f η‖ ^ 2 := by
        dsimp only [G]
        refine ite_eq_left ⟨hx, ?_⟩
        rcases h1 with h1 | h1
        · exact ⟨p, Plaquette.mem_holes.mpr h1, hp.symm, hpb⟩
        · exact ⟨u, Plaquette.mem_holes.mpr h1, hu.symm, hub⟩
      have hgs : G (swapAt p u η) = ‖f (swapAt p u η)‖ ^ 2 := by
        dsimp only [G]
        refine ite_eq_left ⟨hsx, ?_⟩
        rcases h1 with h1 | h1
        · exact ⟨u, Plaquette.mem_holes.mpr (hsu.trans h1), hu.symm, hub⟩
        · exact ⟨p, Plaquette.mem_holes.mpr (hsp.trans h1), hp.symm, hpb⟩
      rw [hg, hgs]
      have h2 := norm_sub_le (f (swapAt p u η)) (f η)
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [sq_nonneg (‖f (swapAt p u η)‖ - ‖f η‖)]
  · rw [ite_eq_right hx, ite_eq_right (show ¬ (η x = none ∧ η p ≠ none ∧ η u ≠ none) from
      fun h' => hx h'.1)]
    linarith [hG0 η, hG0 (swapAt p u η)]

lemma sing_le_swapCost (x p q : Sites .d2 L) (f : Wave .d2 L) :
    sing x p q f ≤ swapCost x p q f / 4 := by
  unfold sing singletIn swapCost
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun η _ => ?_
  by_cases hx : η x = none
  · rw [ite_eq_left hx]
    split_ifs
    · exact le_rfl
    · positivity
  · rw [ite_eq_right hx, ite_eq_right (fun h => hx h.1)]
    simp

/-- The mean over a window of the third site. -/
theorem sing_window {b : ℕ} {x p q : Sites .d2 L} {B : Region .d2 L}
    (hB : ∀ u ∈ B, torusMaxDist x u ≤ b) (hc : 2 ≤ B.card)
    (hp : torusMaxDist x p ≤ b) (hq : torusMaxDist x q ≤ b) (f : Wave .d2 L) :
    sing x p q f ≤ 12 / (B.card : ℝ) * ∑ u ∈ B, (sing x p u f + sing x q u f) +
      9 * Crude.closeHoleWt .d2 b x f := by
  classical
  have hH := Crude.closeHoleWt_nonneg (d := .d2) b x f
  have hT : 0 ≤ ∑ u ∈ B, (sing x p u f + sing x q u f) :=
    Finset.sum_nonneg fun u _ => add_nonneg (sing_nonneg _ _ _ f) (sing_nonneg _ _ _ f)
  have hcR : (2 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hc
  by_cases hxp : x = p
  · subst hxp
    rw [show sing x x q f = 0 from singletIn_at_vacancy x q f]
    positivity
  by_cases hxq : x = q
  · subst hxq
    rw [show sing x p x f = 0 from (singletIn_symm _ _ _ _).trans (singletIn_at_vacancy x p f)]
    positivity
  have h1 : ∀ u ∈ B.erase x, sing x p q f ≤
      6 * (sing x p u f + sing x q u f) + 9 * Crude.closeHoleWt .d2 b x f := by
    intro u hu
    obtain ⟨hux, huB⟩ := Finset.mem_erase.mp hu
    have ha := sing_le_swapCost x p q f
    have hb := swapCost_triangle hxp hxq hux.symm f
    have hd := swapCost_le_sing hxp hux.symm hp (hB u huB) f
    have he := swapCost_le_sing hxq hux.symm hq (hB u huB) f
    linarith [sing_nonneg x q u f]
  have hcard : (B.card : ℝ) / 2 ≤ ((B.erase x).card : ℝ) := by
    have h := Finset.pred_card_le_card_erase (s := B) (a := x)
    have h' : B.card ≤ 2 * (B.erase x).card := by omega
    have h'' : (B.card : ℝ) ≤ 2 * ((B.erase x).card : ℝ) := by exact_mod_cast h'
    linarith
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : ∑ u ∈ B.erase x, (sing x p u f + sing x q u f) ≤
      ∑ u ∈ B, (sing x p u f + sing x q u f) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun u _ _ => add_nonneg (sing_nonneg _ _ _ f) (sing_nonneg _ _ _ f)
  set n : ℝ := ((B.erase x).card : ℝ)
  have hn : 0 < n := by linarith
  set T := ∑ u ∈ B, (sing x p u f + sing x q u f)
  have h4 : sing x p q f ≤ 6 * T / n + 9 * Crude.closeHoleWt .d2 b x f := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hn]
    nlinarith
  refine h4.trans (add_le_add_left ?_ _)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hn (by linarith)]
  nlinarith

end SquareTJ.CrudeAngle
