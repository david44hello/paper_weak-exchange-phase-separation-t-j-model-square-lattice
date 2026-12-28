-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainDeviationSum
public import SquareTJ.GainSeams
public import SquareTJ.MeshEnergyCover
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

open Mean

def samePair (x : T2 L) :=
  ∑ y, if CI x = CI y ∧ Body.Near (2*l) x y ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω y then
    ‖A ω y - A ω x‖^2 else 0

lemma samePair_nn (x : T2 L) : 0 ≤ samePair l F v Y ω x :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma ref_site (hl : 5 ≤ l) (hL : l ≤ L) (hk : 0 < κ) (hk1 : κ ≤ 1/4) (x : T2 L)
    (hr : Reg ω κ (CI x)) (hx : ¬Flipped l v ω x) :
    ‖M ω (CI x) - A ω x‖^2 ≤ 2/(l:ℝ)^2 * samePair l F v Y ω x := by
  let S := fullCell l v (CI x) \ (ω (CI x)).2
  have hcard := (Flex.card_fullCell l (by omega) hL v x).1
  have hv := (reg_calm hk.le hk1 hr).2
  have hc : (fullCell l v (CI x)).card ≤ S.card + (ω (CI x)).2.card := by
    refine (Finset.card_le_card (show fullCell l v (CI x) ⊆ S ∪ (ω (CI x)).2 from ?_)).trans
      (Finset.card_union_le _ _)
    intro z hz
    by_cases hm : z ∈ (ω (CI x)).2
    · exact Finset.mem_union_right _ hm
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,hm⟩)
  have hs : (l:ℝ)^2 ≤ 2 * S.card := by exact_mod_cast (by omega : l^2 ≤ 2*S.card)
  have hlr : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hp : 0 < (S.card:ℝ) := by nlinarith
  have hm : (S.card:ℝ) * ‖M ω (CI x) - A ω x‖^2 ≤ samePair l F v Y ω x := by
    refine (avg_deviation S (A ω) (A ω x) hp).trans ?_
    unfold samePair
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun _ _ _ => by split_ifs <;> positivity)
    refine Finset.sum_le_sum fun y hy => ?_
    obtain ⟨hm,hf⟩ := Finset.mem_sdiff.mp hy
    have hxy := (index_of_mem l v (CI x) y hm).symm
    have hn : ¬Flipped l v ω y := by unfold Flipped; rwa [← hxy]
    rw [ite_eq_left ⟨hxy,Flex.near_of_same_cell l (by omega) hL v x y hxy,hx,hn⟩]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hm,mul_le_mul_of_nonneg_right hs (sq_nonneg (‖M ω (CI x) - A ω x‖))]

lemma irregular (hl : 5 ≤ l) (hL : l ≤ L) (hk : 0 < κ) (hk1 : κ ≤ 1/4) (x : T2 L)
    (hr : ¬Reg ω κ (CI x)) :
    ‖A ω x‖^2 ≤ badLabel l v Y ω κ F x + stripBudget l v Y ω κ (8*b+4) x (F Y) := by
  by_cases he : excessStrip l v Y ω κ (8*b+4) x
  · exact le_add_of_nonneg_of_le (by unfold badLabel; split_ifs <;> positivity)
      (excess_price l v Y ω κ (8*b+4) x (F Y) (by omega) hL hk he)
  have hb : badArea l v Y ω κ x := by
    have hz : torusMaxDist (d := 2) x x = 0 := Wall.torusMaxDist_self (d := .d2) x
    refine ⟨x,x,hz.le.trans (Nat.zero_le _),hz.le.trans (Nat.zero_le _),fun hw => ?_⟩
    have hm : CI x ∈ nearCells l (cellIdx (d := 2) l v) x :=
      Finset.mem_image_of_mem _ (mem_boxAt.mpr (hz.le.trans (Nat.zero_le _)))
    have h := near_weak_noFlip l v Y ω κ (8*b+4) x (by omega) hL hk hk1 he hm hm hw
    exact hr (regCell_of_not_mem_wildWall (fun z hz => (h.1 z hz).1)
      ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩)
  unfold badLabel
  rw [ite_eq_left hb]
  exact le_add_of_nonneg_right (stripBudget_nn l v Y ω κ (8*b+4) x (F Y) hk.le)

def refError := ∑ x, ‖cellRef b l κ F v Y ω (CI x) - A ω x‖^2

theorem ref_error (hl : 5 ≤ l) (hL : l ≤ L) (hk : 0 < κ) (hk1 : κ ≤ 1/4) :
    refError b l κ F v Y ω ≤ 2/(l:ℝ)^2 * errPair (2*l) l v Y (F Y) ω +
      flipSum b l κ F v Y ω + exceptionRow l (8*b+4) κ F v Y ω := by
  change _ ≤ 2/(l:ℝ)^2 * (∑ x, samePair l F v Y ω x) + _ + _
  unfold flipSum exceptionRow
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hp := mul_nonneg (show 0 ≤ 2/(l:ℝ)^2 by positivity) (samePair_nn l F v Y ω x)
  have hw := add_nonneg (show 0 ≤ badLabel l v Y ω κ F x by unfold badLabel; split_ifs <;> positivity)
    (stripBudget_nn l v Y ω κ (8*b+4) x (F Y) hk.le)
  unfold cellRef
  by_cases hr : Reg ω κ (CI x)
  · rw [ite_eq_left hr]
    refine le_add_of_le_of_nonneg ?_ hw
    by_cases hx : Flipped l v ω x
    · rw [ite_eq_left ⟨hx,hr⟩]
      have h0 : A ω x = 0 := CrudeGrad.amplAt_zero hx
      rw [h0,sub_zero]
      exact le_add_of_nonneg_left hp
    · exact le_add_of_le_of_nonneg (ref_site b l κ F v Y ω hl hL hk hk1 x hr hx)
        (by split_ifs <;> positivity)
  · rw [ite_eq_right hr,zero_sub,norm_neg]
    exact le_add_of_nonneg_of_le (add_nonneg hp (by split_ifs <;> positivity))
      (irregular b l κ F v Y ω hl hL hk hk1 x hr)

end SquareTJ.Large31
