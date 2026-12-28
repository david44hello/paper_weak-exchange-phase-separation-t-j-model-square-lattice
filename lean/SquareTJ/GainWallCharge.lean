-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainCharge
public import SquareTJ.GainStripCost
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
open Mean

local notation "Ω" => (T2 L → Label (T2 L))
local notation "μ" => allMeasure (T2 L) (T2 L)
local notation "CS" => Body.cellSites (cellIdx (d := 2) l v)

variable (r : ℕ) (x : T2 L) (g : T2 L → Cfg (T2 L) → ℂ)

lemma wild_expand : wildArea l v (wildWall r l v Y ω κ) ω κ = wildWall r l v Y ω κ := by
  ext z
  simp only [wildArea,wildWall,Finset.mem_filter,Finset.mem_univ,true_and]
  tauto

lemma enlarged_bad (hl : 3 ≤ l) (hL : l ≤ L) (hk : 0 < κ) (hk1 : κ ≤ 1/4)
    (hb : badArea l v (wildWall r l v Y ω κ) ω κ x) :
    badArea l v Y ω κ x ∨ excessStrip l v Y ω κ r x := by
  by_contra! h
  obtain ⟨z,w,hz,hw,hbad⟩ := hb
  have hgood : Mean.WeakPair (κ^2*(l:ℝ)^2) κ (cellIdx (d := 2) l v) Y ω (CI z) (CI w) :=
    Classical.byContradiction fun hn => h.1 ⟨z,w,hz,hw,hn⟩
  have hh := near_weak_noFlip l v Y ω κ r x hl hL hk hk1 h.2
    (i := CI z) (j := CI w)
    (Finset.mem_image_of_mem _ (mem_boxAt.mpr (hz.trans (by omega))))
    (Finset.mem_image_of_mem _ (mem_boxAt.mpr
      ((CellSurface.torusMaxDist_triangle' x z w).trans (Nat.add_le_add hz hw)))) hgood
  exact hbad ⟨hh.1,hgood.2⟩

def wallCharge (a : Fin 2) (gl gr : T2 L → ℂ) : ℝ :=
  if Marked 1 κ l v (wildWall r l v Y ω κ) (noFlip ω) x then ‖lineG l v a gl gr x‖^2 else 0

theorem wall_charge (hl : 5 ≤ l) (hL : 2*l ≤ L) (hk : 0 < κ) (hk1 : κ ≤ 1/4)
    (a : Fin 2) (gl gr : T2 L → ℂ) (F : Fam L) :
    (∑ z, wallCharge l v Y ω κ r z a gl gr) ≤
      24/l * (endpointCost l v a gl gr (amplAt l v Y (F Y) ω) +
        ∑ z, (badLabel l v Y ω κ F z + stripBudget l v Y ω κ r z (F Y))) := by
  have hp := line_charge l v (wildWall r l v Y ω κ) ω κ a gl gr (amplAt l v Y (F Y) ω) hl hL
  unfold lineCharge at hp
  simp only [wild_expand] at hp
  refine hp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold linePrice endpointCost
  rw [Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun z _ => ?_)
  have hn : 0 ≤ badLabel l v Y ω κ F z := by unfold badLabel; split_ifs <;> positivity
  have ht := stripBudget_nn l v Y ω κ r z (F Y) hk.le
  split_ifs with hb
  · rcases enlarged_bad l v Y ω κ r z (by omega) (by omega) hk hk1 hb with h|h
    · unfold badLabel
      rw [ite_eq_left h]
      exact le_add_of_nonneg_right ht
    · exact le_add_of_nonneg_of_le hn (excess_price l v Y ω κ r z (F Y) (by omega) (by omega) hk h)
  · exact add_nonneg hn ht

end SquareTJ.Large31
