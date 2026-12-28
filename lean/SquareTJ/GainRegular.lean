-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainEdge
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

variable (F : Fam L) (κ : ℝ) (ω : T2 L → Label (T2 L)) (b : ℕ)

def gradSite (a : Fin 2) (x : T2 L) : ℝ :=
  if Sec1 l v (useCell l v Y κ) ω x then
    (if ¬fl ω x ∧ ¬fl ω (x+ee a) ∧ Isolated b l v Y ω x ∧ Isolated b l v Y ω (x+ee a)
      then ‖meanM l v Y (F Y) ω a (x+ee a) - meanM l v Y (F Y) ω a x‖^2 else 0) else 0

lemma gradSite_nonneg (a : Fin 2) (x : T2 L) : 0 ≤ gradSite l v Y F κ ω b a x := by
  unfold gradSite
  split_ifs <;> positivity

lemma alone_index {J x : T2 L} (h : alone b (fullCell l v J) (ω J).2 Y x) : I x = J := by
  apply index_of_mem l v
  exact (h x (by erw [Wall.torusMaxDist_self (d := .d2) x]; omega)).1

lemma alone_isolated {J x : T2 L} (h : alone b (fullCell l v J) (ω J).2 Y x) :
    Isolated b l v Y ω x := by
  intro z hz
  obtain ⟨hm,hy,hn⟩ := h z ((Wall.near_iff_torusMaxDist_le (d := .d2) _ x z).mp hz)
  have he := index_of_mem l v J z hm
  refine ⟨he.trans (alone_index l v Y ω b h).symm,hy,fun hne => ?_⟩
  unfold Flipped
  rw [he]
  exact hn hne

lemma mean_at {J x : T2 L} (hx : I x = J) (a : Fin 2) :
    flipMean (ω J).2 (fullAmp l v F ω J) Y a x = meanM l v Y (F Y) ω a x := by
  subst J
  rfl

set_option maxHeartbeats 650000 in
lemma regular_cell_le (J : T2 L) :
    regularForm b κ (fullCell l v J) (ω J).2 (fullAmp l v F ω J) ≤
      ∑ Z : Finset (T2 L), ∑ a, ∑ y ∈ fullCell l v J, gradSite l v Z F κ ω b a y := by
  have hn (Z : Finset (T2 L)) : 0 ≤ ∑ a, ∑ y ∈ fullCell l v J, gradSite l v Z F κ ω b a y :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun y _ => gradSite_nonneg ..
  unfold regularForm
  split_ifs with hd
  case neg => exact Finset.sum_nonneg fun Z _ => hn Z
  refine Finset.sum_le_sum fun Z _ => ?_
  split_ifs with hz
  case neg => exact hn Z
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun y _ => ?_
  split_ifs with h
  case neg => exact gradSite_nonneg ..
  change T2 L at y
  let z : T2 L := y + ee a
  have hy := alone_index l v Z ω b h.2.2.1
  have he : I z = J := alone_index l v Z ω b h.2.2.2
  have hsec : Sec1 l v (useCell l v Z κ) ω y := by
    unfold Sec1 useCell
    erw [hy, Nat.cast_add, Nat.cast_one]
    exact ⟨hz,hd.2⟩
  have hf : ¬fl ω y := by unfold Flipped; erw [hy]; exact h.1
  have hg : ¬fl ω z := by unfold Flipped; erw [he]; exact h.2.1
  have hcond : ¬fl ω y ∧ ¬fl ω z ∧ Isolated b l v Z ω y ∧ Isolated b l v Z ω z :=
    ⟨hf,hg,alone_isolated l v Z ω b h.2.2.1,alone_isolated l v Z ω b h.2.2.2⟩
  unfold gradSite
  erw [ite_eq_left hsec, ite_eq_left hcond, mean_at l v Z F ω he a, mean_at l v Z F ω hy a]

theorem regular_le :
    fullObs (regularForm b κ) l v F ω ≤
      ∑ Z : Finset (T2 L), gradP b l v Z (useCell l v Z κ) (F Z) ω := by
  refine (Finset.sum_le_sum fun J _ => regular_cell_le l v F κ ω b J).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := I) (fun _ _ => Finset.mem_univ _) (gradSite l v Z F κ ω b a)

end SquareTJ.Large31
