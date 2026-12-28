-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainPad
public import SquareTJ.Large31Coarse
import all HubbardPlane.Body.TorForm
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
    (ω : T2 L → Label (T2 L)) (κ : ℝ)

local notation "CI" => cellIdx l v

open HubbardPlane (formXY chiP sq2 scaleAvg torQ)

omit [Mesh] in
lemma threshold_le {δ t : ℝ} (hd : 0 ≤ δ) (ht : δ ≤ t)
    {u w : Fin 2 → ℂ} (hu : ip u u = 1) (hw : ip w w = 1) (z : Fin 2 → ℂ) :
    formXY t (chiP u) (chiP w) z ≤ formXY δ (chiP u) (chiP w) z := by
  by_cases h : HubbardPlane.projDist (chiP u) (chiP w) ≤ δ^2
  · have hp := h.trans (pow_le_pow_left₀ hd ht 2)
    simp only [formXY,ite_eq_left hp,ite_eq_left h,le_refl]
  · refine (HubbardPlane.Ln.formXY_le t hu hw z).trans (le_of_eq ?_)
    exact (ite_eq_right h).symm

def layerQ (t : ℝ) (n s : ℕ) (a : Fin 2) (u : T2 L → ℂ) :=
  HubbardPlane.scaleAvg n s (torQ t (cbar l v ω) (fun x i => cbar l v ω x i * u x) a)

lemma direction_unit (x : T2 L) : ip (cbar l v ω x) (cbar l v ω x) = 1 :=
  HubbardPlane.Ln.cj_unit (Ln.Dat.dirc_unit ω (CI x))

lemma layerQ_mono {δ t : ℝ} (hd : 0 ≤ δ) (ht : δ ≤ t) (n s : ℕ) (a : Fin 2)
    (u : T2 L → ℂ) : layerQ l v ω t n s a u ≤ layerQ l v ω δ n s a u := by
  refine HubbardPlane.scaleAvg_mono n s fun k _ _ => ?_
  unfold torQ
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
    threshold_le hd ht (direction_unit l v ω x) (direction_unit l v ω _) _) (by positivity)

/-- The line approximation may depend on the direction. This permits using
the endpoints measured only on the lines of that direction. -/
theorem layerQ_line {δ t ε : ℝ} (hd : 0 ≤ δ) (ht : δ ≤ t) (he : 0 < ε)
    {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (a : Fin 2) (u gl gr : T2 L → ℂ) :
    layerQ l v ω t n s a u ≤
      (1+ε) * layerQ l v ω δ n s a (lineG l v a gl gr) +
        (1 + 1/ε) * (4/(s:ℝ)^2) * ∑ x, ‖lineG l v a gl gr x - u x‖^2 := by
  let G := lineG l v a gl gr
  let U := fun (x : T2 L) (i : Fin 2) => cbar l v ω x i * G x
  let D := fun (x : T2 L) (i : Fin 2) => (u x - G x) * cbar l v ω x i
  have hq := HubbardPlane.avg_add_le δ n s hn hs (cbar l v ω) U D (direction_unit l v ω) a he
  have hfun : (fun x => U x + D x) = fun x i => cbar l v ω x i * u x := by
    funext x i
    simp only [U,D,Pi.add_apply]
    ring
  have hsq (x : T2 L) : sq2 (D x) = ‖G x - u x‖^2 := by
    dsimp only [D]
    rw [Large31.sq2_mul,HubbardPlane.sq2_of_unit (direction_unit l v ω x),mul_one,norm_sub_rev]
  rw [hfun,Finset.sum_congr rfl (fun x _ => hsq x)] at hq
  exact (layerQ_mono l v ω hd ht n s a u).trans hq

end SquareTJ.Large31
