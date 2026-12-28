-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainPaid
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

lemma paid_nn (κ : ℝ) (a : Fin 2) (x : T2 L) (ω : Ω) : 0 ≤ paidEdge l v Y g κ a x ω := by
  unfold paidEdge selected
  split_ifs <;> positivity

lemma cell_restrict (a : Fin 2) (f : T2 L → ℝ)
    (h : ∀ x, I x ≠ I (x + ee a) → f x = 0) :
    ∑ J : T2 L, ∑ x : T2 L, (if x ∈ fullCell l v J ∧ x + ee a ∈ fullCell l v J
      then f x else 0) = ∑ x, f x := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (I x)]
  · by_cases hc : I x = I (x+ee a)
    · simp [fullCell,hc]
    · simp [h x hc]
  · intro J _ hne
    exact ite_eq_right fun hh => hne (index_of_mem l v J x hh.1).symm
  · simp

variable (F : Fam L) (κ : ℝ) (ω : T2 L → Label (T2 L))

lemma change_hop {J x y : T2 L} (hx : I x = J) (_hy : I y = J)
    (hd : 4 * κ ^ 2 * ((fullCell l v J).card:ℝ) < ((ω J).2.card:ℝ)) :
    ‖fullAmp l v F ω J ((ω J).2.map (Equiv.swap x y).toEmbedding) Y y -
      fullAmp l v F ω J (ω J).2 Y x‖^2 =
    selected l v Y (F Y) (useCell l v Y κ) x y ω := by
  have hn : ¬Sec l v (useCell l v Y κ) ω x := by
    unfold Sec useCell
    rw [hx]
    exact fun h => (not_le.mpr hd) h.2
  unfold selected
  rw [ite_eq_right hn]
  unfold fullAmp switchAt
  erw [changeB_self, hx]

lemma dense_cell_le (hL : 4 ≤ L) (J : T2 L) :
    denseForm κ (fullCell l v J) (ω J).2 (fullAmp l v F ω J) ≤
      ∑ Y : Finset (T2 L), ∑ a : Fin 2, ∑ x : T2 L,
        if x ∈ fullCell l v J ∧ x + ee a ∈ fullCell l v J then
          paidEdge l v Y (F Y) κ a x ω else 0 := by
  have hn (Z : Finset (T2 L)) (a : Fin 2) (x : T2 L) :
      0 ≤ (if x ∈ fullCell l v J ∧ x + ee a ∈ fullCell l v J then
        paidEdge l v Z (F Z) κ a x ω else 0) := by
    split_ifs <;> first | exact paid_nn .. | exact le_rfl
  unfold denseForm
  split_ifs with hd
  case neg => exact Finset.sum_nonneg fun Z _ => Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun x _ => hn Z a x
  refine Finset.sum_le_sum fun Z _ => ?_
  split_ifs with hz
  case neg => exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => hn Z a x
  let u := fullAmp l v F ω J
  let t (x y : Sites .d2 L) := (1/2:ℝ) *
    ‖u ((ω J).2.map (Equiv.swap x y).toEmbedding) Z y - u (ω J).2 Z x‖^2
  refine le_trans (le_of_eq (cell_step_sum (by omega) (fullCell l v J) t
    (fun _ _ => by unfold t; positivity))) ?_
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ => ?_
  change T2 L at x
  by_cases h : x ∈ fullCell l v J ∧ x + ee a ∈ fullCell l v J
  · have hx := index_of_mem l v J x h.1
    have hy := index_of_mem l v J (x+ee a) h.2
    have hp : I x = I (x+ee a) ∧ (Z ∩ fullCell l v (I x)).card = 0 :=
      ⟨hx.trans hy.symm,by rw [hx]; exact hz⟩
    erw [ite_eq_left h,ite_eq_left h]
    unfold paidEdge
    erw [ite_eq_left hp]
    exact le_of_eq (congrArg₂ (· + ·)
      (congrArg ((1/2:ℝ) * ·) (change_hop l v Z F κ ω hx hy hd.2))
      (congrArg ((1/2:ℝ) * ·) (change_hop l v Z F κ ω hy hx hd.2)))
  · erw [ite_eq_right h,ite_eq_right h]

theorem dense_le (hL : 4 ≤ L) :
    fullObs (denseForm κ) l v F ω ≤
      ∑ Z : Finset (T2 L), paidSum l v Z (F Z) κ ω := by
  refine (Finset.sum_le_sum fun J _ => dense_cell_le l v F κ ω hL J).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact cell_restrict l v a (fun x => paidEdge l v Z (F Z) κ a x ω)
    (fun x hx => ite_eq_right fun h => hx h.1)

end SquareTJ.Large31
