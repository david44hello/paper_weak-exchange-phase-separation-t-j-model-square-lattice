-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradLongDraw
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open MeasureTheory WeakExchange CellSurface
open SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open SquareTJ.Large31
open scoped BigOperators
variable {L : ℕ} [NeZero L]

abbrev Labels (L : ℕ) := T2 L → Label (T2 L)
abbrev RowFn (L : ℕ) := T2 L → Finset (T2 L) → Labels L → ℝ

/-- An integrable majorant whose total over all translations is at most the
volume times the indicated amount. A majorant suffices for all vector estimates. -/
def Covers (F : RowFn L) (b : ℝ) : Prop :=
  ∃ H : RowFn L, (∀ v Y ω, F v Y ω ≤ H v Y ω) ∧
    (∀ v Y, Integrable (H v Y) (allMeasure (T2 L) (T2 L))) ∧
    (∑ v, ∑ Y, ∫ ω, H v Y ω ∂allMeasure (T2 L) (T2 L)) ≤ (L : ℝ) ^ 2 * b

namespace Covers
variable {F G : RowFn L} {b c : ℝ}

lemma weaken (h : Covers F b) (hfg : ∀ v Y ω, G v Y ω ≤ F v Y ω) (hbc : b ≤ c) :
    Covers G c := by
  obtain ⟨H, he, hi, hb⟩ := h
  exact ⟨H, fun v Y ω => (hfg v Y ω).trans (he v Y ω), hi,
    hb.trans (mul_le_mul_of_nonneg_left hbc (sq_nonneg _))⟩

lemma add (h : Covers F b) (k : Covers G c) :
    Covers (fun v Y ω => F v Y ω + G v Y ω) (b + c) := by
  obtain ⟨H, he, hi, hb⟩ := h
  obtain ⟨J, je, ji, jc⟩ := k
  refine ⟨fun v Y ω => H v Y ω + J v Y ω, fun v Y ω => add_le_add (he v Y ω) (je v Y ω),
    fun v Y => (hi v Y).add (ji v Y), ?_⟩
  simp only [integral_add (hi _ _) (ji _ _), Finset.sum_add_distrib]
  rw [mul_add]
  exact add_le_add hb jc

lemma scale (h : Covers F b) {r : ℝ} (hr : 0 ≤ r) :
    Covers (fun v Y ω => r * F v Y ω) (r * b) := by
  obtain ⟨H, he, hi, hb⟩ := h
  refine ⟨fun v Y ω => r * H v Y ω, fun v Y ω => mul_le_mul_of_nonneg_left (he v Y ω) hr,
    fun v Y => (hi v Y).const_mul r, ?_⟩
  simp only [integral_const_mul, ← Finset.mul_sum]
  rw [mul_left_comm ((L : ℝ) ^ 2) r]
  exact mul_le_mul_of_nonneg_left hb hr

lemma sum {ι : Type} [Fintype ι] (G : ι → RowFn L)
    (hi : ∀ i v Y, Integrable (G i v Y) (allMeasure (T2 L) (T2 L)))
    (hb : ∑ v, ∑ Y, ∑ i, ∫ ω, G i v Y ω ∂allMeasure (T2 L) (T2 L) ≤ (L : ℝ) ^ 2 * b) :
    Covers (fun v Y ω => ∑ i, G i v Y ω) b := by
  refine ⟨_, fun _ _ _ => le_rfl, fun v Y => integrable_finsetSum _ fun i _ => hi i v Y, ?_⟩
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun Y _ =>
    integral_finsetSum _ fun i _ => hi i v Y)) hb

lemma direction {ι : Type} [Fintype ι] (G : Fin 2 → ι → RowFn L)
    (hi : ∀ a i v Y, Integrable (G a i v Y) (allMeasure (T2 L) (T2 L)))
    (hn : ∀ a i v Y ω, 0 ≤ G a i v Y ω)
    (hb : ∑ v, ∑ Y, ∑ a, ∑ i, ∫ ω, G a i v Y ω ∂allMeasure (T2 L) (T2 L) ≤ (L : ℝ) ^ 2 * b)
    (a : Fin 2) : Covers (fun v Y ω => ∑ i, G a i v Y ω) b := by
  apply sum (G a) (hi a)
  refine le_trans (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun Y _ => ?_) hb
  exact Finset.single_le_sum (f := fun j => ∑ i, ∫ ω, G j i v Y ω ∂allMeasure (T2 L) (T2 L))
    (fun j _ => Finset.sum_nonneg fun i _ => integral_nonneg (hn j i v Y)) (Finset.mem_univ a)
end Covers

end SquareTJ.CrudeGrad
