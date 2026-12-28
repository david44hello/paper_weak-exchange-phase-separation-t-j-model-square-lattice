-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainNoiseMean
public import SquareTJ.Large31WallDefs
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


lemma reg_calm [Mesh] {L : ℕ} [NeZero L] {b l : ℕ} {v : T2 L} {Y : Finset (T2 L)}
    {ω : T2 L → Label (T2 L)} {κ : ℝ} {J : T2 L} (hk : 0 ≤ κ) (hk1 : κ ≤ 1/4)
    (hr : RegCell b l v Y ω κ J) : Calm l v Y ω J := by
  refine ⟨hr.1,?_⟩
  have hp : 8*κ^2 ≤ 1 := by nlinarith
  have h : (8:ℝ) * (ω J).2.card ≤ (l:ℝ)^2 := by
    nlinarith only [hr.2.1,mul_le_mul_of_nonneg_right hp (sq_nonneg (l:ℝ))]
  exact_mod_cast h

lemma n31_average [Mesh] {L : ℕ} [NeZero L] (b l : ℕ) {κ : ℝ} (hk : 0 ≤ κ) (hk1 : κ ≤ 1/4)
    (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (ω : T2 L → Label (T2 L)) :
    AverageNoise l v Y ω (nAmp l v Y g ω) (n31 b l κ v Y g ω) := by
  intro J hJ
  by_cases hr : RegCell (8*b+4) l v Y ω κ J
  · exact ⟨reg_calm hk hk1 hr,ite_eq_left hr⟩
  · exact absurd (ite_eq_right hr) hJ

/-- The uncertainty of both cells adjacent to a wall, for one shift. -/
theorem n31_bound : ∃ C : ℝ, 0 < C ∧
    ∀ [Mesh] (L : ℕ) [NeZero L] (b l : ℕ) (κ : ℝ) (v : T2 L) (F : Fam L) (a : Fin 2),
      5 ≤ l → 4*l ≤ L → 0 ≤ κ → κ ≤ 1/4 → (∀ Y, IsHoleFamily Y (F Y)) →
      (∑ Y, ∫ ω, (∑ x, (‖n31 b l κ v Y (F Y) ω (wallCell l v a x false)‖ +
        ‖n31 b l κ v Y (F Y) ω (wallCell l v a x true)‖)^2) ∂allMeasure (T2 L) (T2 L)) ≤
      C/(l:ℝ)^2 * holeG F := by
  obtain ⟨C,hC,h⟩ := integrated_noise
  refine ⟨C,hC,?_⟩
  intro _ L _ b l κ v F a hl hL hk hk1 hf
  exact h L l v F a hl hL hf (fun Y => n31 b l κ v Y (F Y))
    (fun Y ω => n31_average b l hk hk1 v Y (F Y) ω)

end SquareTJ.Large31
