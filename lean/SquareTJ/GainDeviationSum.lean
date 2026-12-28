-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainDeviation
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

def endDefect (J : T2 L) : ℝ :=
  ‖endRef b l K θ κ F v Y ω a p J - cellRef b l κ F v Y ω J‖^2

theorem end_dev_sum (h : ManyLines b l K θ κ L) :
    (∑ x, endDefect b l K θ κ F v Y ω a p (CI x)) ≤
      16 * l * (fillingSum b l K θ F v Y ω a p + edgeSum b l K θ κ F v Y ω a p) := by
  let f := endDefect b l K θ κ F v Y ω a p
  let g := deltaOn b l K θ κ F v Y ω a p
  have hl := h.big
  have hL := h.fits
  have hc (J : T2 L) : ∑ x ∈ fullCell l v J, f (CI x) ≤ 16*l * g J := by
    rcases (fullCell l v J).eq_empty_or_nonempty with he|⟨x,hx⟩
    · rw [he,Finset.sum_empty]
      exact mul_nonneg (by positivity) (deltaOn_nn ..)
    have hJ := index_of_mem l v J x hx
    have hj : ValidCell l J := hJ ▸ valid_cellIdx l (by omega) (by omega) v x
    have hh : (l:ℝ)*f J ≤ 4*g J := end_dev b l K θ κ F v Y ω a p h J hj
    have hu : ((fullCell l v J).card:ℝ) ≤ (2*(l:ℝ))^2 := by
      rw [← hJ]; exact_mod_cast (Flex.card_fullCell l (by omega) (by omega) v x).2
    rw [Finset.sum_congr rfl (fun z hz => congrArg f (index_of_mem l v J z hz)),
      Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hu (show 0 ≤ f J from sq_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg l)]
  have hs := Finset.sum_le_sum fun J (_ : J ∈ Finset.univ) => hc J
  have he : (∑ J, ∑ x ∈ fullCell l v J, f (CI x)) = ∑ x, f (CI x) :=
    Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := CI) (fun _ _ => Finset.mem_univ _) _
  rw [he,← Finset.mul_sum] at hs
  unfold g deltaOn at hs
  rw [Finset.sum_add_distrib] at hs
  exact hs

omit [Mesh] in
lemma linear_sub_sq {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (u w m : ℂ) :
    ‖u + (t:ℂ)*(w-u) - m‖^2 ≤ 2*(‖u-m‖^2 + ‖w-m‖^2) := by
  have h : ‖u + (t:ℂ)*(w-u) - m‖ ≤ ‖u-m‖ + ‖w-m‖ := by
    have e : u + (t:ℂ)*(w-u) - m = ((1-t:ℝ):ℂ)*(u-m) + (t:ℂ)*(w-m) := by
      push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ht'),
      Real.norm_of_nonneg ht]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
      (mul_le_of_le_one_left (norm_nonneg _) ht')
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith [sq_nonneg (‖u-m‖-‖w-m‖)])

end SquareTJ.Large31
