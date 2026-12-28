-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainKept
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
    (g : T2 L → Cfg (T2 L) → ℂ) (P : T2 L → ℕ → Prop)

local notation "Ω" => (T2 L → Label (T2 L))
local notation "μ" => allMeasure (T2 L) (T2 L)
local notation "A" => amplAt l v Y g
local notation "I" => cellIdx l v
local notation "fl" => Flipped l v
open HubbardPlane (alpha0 alpha2 kap0)

variable (F : Fam L) (b : ℕ) (κ δ : ℝ)

/-- Internal energy remaining after a dipole correction. -/
def adjusted (Z : Finset (T2 L)) :=
  (∫ ω, freeP l v (useCell l v Z κ) ω (amplAt l v Z (F Z) ω) ∂μ) -
    (1-δ/1024) * kap0 * ∫ ω, dipP b l v Z (useCell l v Z κ) ω (amplAt l v Z (F Z) ω) ∂μ

def internal :=
  let k := (Real.log (l:ℝ))⁻¹ ^ 3
  ∑ Z, (adjusted l v F b k δ Z + alpha0 * avgG l v F b k Z)

private lemma split_number {δ f G R K : ℝ} (hd : δ ≤ 1/4)
    (hG : 0 ≤ G) (hR : 0 ≤ R) (h : f + (1 - δ/1024) * alpha2 * G + R ≤ K) :
    f + alpha0 * G + 1/2000 * (R + G) ≤ K := by
  have he : alpha0 + 1/2000 ≤ (1 - δ/1024) * alpha2 := by
    unfold alpha0 alpha2
    linarith
  linarith [mul_le_mul_of_nonneg_right he hG]

theorem internal_one (hl : 1 ≤ l) (hb : 1 ≤ b) (hL : 8*b+4 ≤ L)
    (hf : IsHoleFamily Y (F Y)) (hd : 0 < δ) (hd' : δ ≤ 1/4) :
    adjusted l v F b κ δ Y + alpha0 * avgG l v F b κ Y +
      1/2000 * (avgR l v F κ Y + avgG l v F b κ Y) ≤
      ∑ a, ∑ x, sqn (hopVec (F Y) a x) := by
  have h := (energy_split b l v Y (useCell l v Y κ) (F Y)
    hb hl hL hf (δ/1024) (by positivity) (by linarith)).2.2.2.2
  refine (split_number hd' (avgG_nn l v Y F b κ) (avgR_nn l v Y F κ) h).trans ?_
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
    split_ifs <;> first | exact le_rfl | exact sqnG_nonneg _

/-- Retain a uniform positive multiple of the exact remainder, at the
coefficient α = 0.466 used in the application. -/
theorem internal_keeps_X (hl : 1 ≤ l) (hb : 1 ≤ b) (hL : 8*b+4 ≤ L)
    (hf : ∀ Y, IsHoleFamily Y (F Y)) (hd : 0 < δ) (hd' : δ ≤ 1/4) :
    internal l v F b δ + 1/2000 * meshX l b v F ≤ kinG F := by
  let k := (Real.log (l:ℝ))⁻¹ ^ 3
  have hx : meshX l b v F ≤ ∑ Z, (avgR l v F k Z + avgG l v F b k Z) :=
    kept_le l v F b k hl hb hL hf
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (by norm_num))) ?_
  unfold internal
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun Z _ => internal_one l v Z F b k δ hl hb hL (hf Z) hd hd'

end SquareTJ.Large31
