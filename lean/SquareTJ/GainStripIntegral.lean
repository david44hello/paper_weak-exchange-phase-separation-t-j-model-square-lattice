-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainStripCost
public import SquareTJ.GainStripMean
import all HubbardDoping.Body.Bonds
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

def nearbyCost (y : T2 L) : ℝ :=
  ∑ q ∈ (boxAt (5*l) x \ insert x Y).erase y, pairE y q (g x)

lemma nearbyCost_nn (y : T2 L) : 0 ≤ nearbyCost l Y x g y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

/-- A flip on one specified site in the strip costs one row of the pair
energy in the box, divided by the number of spins in the cell. -/
lemma strip_integral (hl : 3 ≤ l) (hL : l ≤ L) (hg : IsHoleFamily Y g) (y : T2 L) (a : Fin 2) :
    Integrable (fun η => stripTerm l v Y η r x g y a) μ ∧
    (∫ η, stripTerm l v Y η r x g y a ∂μ) ≤
      (if nearWallSite r l v a y then (1:ℝ) else 0) * (8 / (l:ℝ)^2 * nearbyCost l Y x g y) := by
  let D := CS (insert x Y) (CI y)
  have he (η : Ω) : stripPortion l v Y η r x y a ↔
      (nearWallSite r l v a y ∧ y ∈ D ∧ CI y ∈ nearCells l (cellIdx (d := 2) l v) x ∧
        l^2-1 ≤ D.card) ∧ y ∈ (η (CI y)).2 ∧ 4 * (η (CI y)).2.card ≤ D.card := by
    unfold stripPortion
    dsimp only [D]
    tauto
  by_cases ht : nearWallSite r l v a y ∧ y ∈ D ∧ CI y ∈ nearCells l (cellIdx (d := 2) l v) x ∧
      l^2-1 ≤ D.card
  case neg =>
    have hz : (fun η => stripTerm l v Y η r x g y a) = fun _ : Ω => 0 :=
      funext fun η => ite_eq_right fun h => ht ((he η).mp h).1
    rw [hz,integral_zero]
    refine ⟨integrable_zero _ _ _,mul_nonneg (by split_ifs <;> norm_num)
      (mul_nonneg (by positivity) (nearbyCost_nn ..))⟩
  have hsub : D ⊆ boxAt (5*l) x \ insert x Y :=
    cellSites_subset (by omega) (shape_mesh (by omega) hL v) ht.2.2.1
  have hi := flip_integral (cellIdx l v) (insert x Y) (g x) (hg.2 x) (CI y) y ht.2.1
  have hh : (fun η => stripTerm l v Y η r x g y a) = fun η : Ω =>
      if y ∈ (η (CI y)).2 ∧ 4 * (η (CI y)).2.card ≤ D.card then
        ‖amplAt l v Y g η x‖^2 else 0 :=
    funext fun η => if_congr ((he η).trans (and_iff_right ht)) rfl rfl
  rw [hh,ite_eq_left ht.1,one_mul]
  refine ⟨hi.1,hi.2.trans ?_⟩
  have hd : l^2 ≤ 2*D.card := by
    have h3 : 9 ≤ l^2 := by nlinarith
    have := ht.2.2.2
    omega
  have h2 : (l:ℝ)^2 ≤ 2*D.card := by exact_mod_cast hd
  have hl0 : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hm : (0:ℝ) < D.card := by nlinarith
  have hc : 4/(D.card:ℝ) ≤ 8/(l:ℝ)^2 := by
    rw [div_le_div_iff₀ hm (by positivity)]
    linarith
  have hp (q : T2 L) : 0 ≤ pairE y q (g x) := Finset.sum_nonneg fun _ _ => by positivity
  refine mul_le_mul hc ?_ (Finset.sum_nonneg fun q _ => hp q) (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase y hsub) (fun q _ _ => hp q)

lemma budget_integrable (hl : 3 ≤ l) (hL : l ≤ L) (hg : IsHoleFamily Y g) :
    Integrable (fun η => stripBudget l v Y η κ r x g) μ :=
  (integrable_finsetSum Finset.univ fun a _ => integrable_finsetSum (boxAt (5*l) x \ insert x Y)
    fun y _ => (strip_integral l v Y r x g hl hL hg y a).1).const_mul _

end SquareTJ.Large31
