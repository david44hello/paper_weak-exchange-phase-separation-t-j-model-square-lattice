-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainReference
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

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (alpha0)

variable {L : ℕ} [NeZero L]


local notation "μ" => allMeasure (T2 L) (T2 L)

variable [Mesh] (b l K : ℕ) (θ κ : ℝ) (F : Fam L)
  (v : T2 L) (Y : Finset (T2 L)) (ω : Labels L) (a : Fin 2)
  (p : T2 L → ℕ)

local notation "CI" => cellIdx l v
local notation "A" => amplAt l v Y (F Y)
local notation "M" => cellAvg31 l v Y (F Y)
local notation "G" => goodLines b l K θ v
local notation "Reg" => RegCell (8*b+4) l v Y

def edgePos (right : Bool) (s : T2 L) := if right then lenS l v a s - 1 else 0

def edgeTotal (right : Bool) :=
  fillingSum b l K θ F v Y ω a (edgePos l v a right) +
    edgeSum b l K θ κ F v Y ω a (edgePos l v a right)

lemma line_ref (h : ManyLines b l K θ κ L) :
    (billAt b l K θ κ F v Y ω a).error ≤
      64*l * (edgeTotal b l K θ κ F v Y ω a false + edgeTotal b l K θ κ F v Y ω a true) +
      2 * refError b l κ F v Y ω := by
  let m := cellRef b l κ F v Y ω
  let u := gl31 b l K θ κ v Y (F Y) ω a
  let w := gr31 b l K θ κ v Y (F Y) ω a
  let f := lineG l v a u w
  let g (r : Bool) := endDefect b l K θ κ F v Y ω a (edgePos l v a r)
  let t := edgeTotal b l K θ κ F v Y ω a
  have hl := h.big
  have hL := h.fits
  have h0 (x : T2 L) : ‖f x - A ω x‖^2 ≤
      4 * (g false (CI x) + g true (CI x)) + 2 * ‖m (CI x) - A ω x‖^2 := by
    obtain ⟨hr,hr'⟩ := relPos_mem (v := v) (a := a) hl (by omega) x
    have hh : ‖f x - m (CI x)‖^2 ≤ 2*(g false (CI x) + g true (CI x)) :=
      linear_sub_sq hr hr' (u (CI x)) (w (CI x)) (m (CI x))
    linarith only [hh,approx_split (f x) (m (CI x)) (A ω x)]
  have hd (r : Bool) : (∑ x, g r (CI x)) ≤ 16*l * t r :=
    end_dev_sum b l K θ κ F v Y ω a (edgePos l v a r) h
  have hs := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h0 x
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib] at hs
  refine hs.trans (add_le_add ?_ le_rfl)
  exact (mul_le_mul_of_nonneg_left (add_le_add (hd false) (hd true)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by unfold t; ring)

end SquareTJ.Large31
