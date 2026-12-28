-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainApproxCover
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

def flipPortion (x y : T2 L) : ℝ :=
  if y ∈ boxAt (5*l) x \ insert x Y then stripTerm l v Y ω (2*l) x (F Y) y 0 else 0

lemma flipPortion_nn (x y : T2 L) : 0 ≤ flipPortion l F v Y ω x y := by
  unfold flipPortion stripTerm
  split_ifs <;> positivity

lemma flipPortion_eq (hl : 5 ≤ l) (hL : l ≤ L) (hk : 0 < κ) (hk1 : κ ≤ 1/4)
    (x y : T2 L) (hxy : CI x = CI y) (hy : Flipped l v ω y) (hr : Reg ω κ (CI y))
    (ha : A ω x ≠ 0) :
    flipPortion l F v Y ω x y = ‖A ω x‖^2 := by
  have hn : CI y ∈ nearCells l (cellIdx (d := 2) l v) x := by
    rw [← hxy]
    have hz : torusMaxDist (d := 2) x x = 0 := Wall.torusMaxDist_self (d := .d2) x
    exact Finset.mem_image_of_mem _ (mem_boxAt.mpr (hz.le.trans (Nat.zero_le _)))
  have hmem := flips_valid l v Y ω x (F Y) ha (CI y) hy
  have hz := cellSites_subset (by omega : 1 ≤ l) (shape_mesh (by omega) hL v) hn hmem
  have hsize := spins_enough l v Y x (by omega) hL hn hr.1
  have he : nearWallSite (2*l) l v 0 y :=
    Or.inl ((cellPos_lt l (by omega) hL v y 0).trans_le
      (lenCell_bounds l L _ _ (by omega) hL).2)
  unfold flipPortion stripTerm
  exact (ite_eq_left hz).trans (ite_eq_left ⟨hy,he,hmem,hn,hsize,small_count (by omega) hk hk1 hsize hr.2.1⟩)

lemma flipPortion_mean (hl : 5 ≤ l) (hL : l ≤ L) (hk : 0 < κ) (hk1 : κ ≤ 1/4)
    (y : T2 L) :
    (if Flipped l v ω y ∧ Reg ω κ (CI y) then ‖M ω (CI y)‖^2 else 0) ≤
      2/(l:ℝ)^2 * ∑ x, flipPortion l F v Y ω x y := by
  split_ifs with h
  · have ha : AverageNoise l v Y ω (fun _ => A ω) (cellRef b l κ F v Y ω) := by
      intro J hJ
      by_cases hj : Reg ω κ J
      · exact ⟨reg_calm hk.le hk1 hj,ite_eq_left hj⟩
      · exact absurd (ite_eq_right hj) hJ
    have hh := avg_noise_cell l v Y ω _ _ (by omega) hL ha (CI y)
    unfold cellRef at hh
    rw [ite_eq_left h.2] at hh
    have hr : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (fullCell l v (CI y)))
      fun _ _ _ => flipPortion_nn ..)
    refine Finset.sum_le_sum fun x hx => ?_
    unfold selfNoise
    by_cases hm : A ω x = 0
    · simp only [hm,norm_zero,zero_pow two_ne_zero,ite_self]
      exact flipPortion_nn ..
    rw [flipPortion_eq b l κ F v Y ω hl hL hk hk1 x y (index_of_mem l v (CI y) x hx) h.1 h.2 hm]
    split_ifs <;> first | exact le_rfl | positivity
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => flipPortion_nn ..)

/-- Take a strip of width 2*l, so it contains every site in the cell. -/
lemma flip_whole_strip (hl : 5 ≤ l) (hL : l ≤ L) (hk : 0 < κ) (hk1 : κ ≤ 1/4) :
    flipSum b l κ F v Y ω ≤ 2 * ∑ x, stripBudget l v Y ω l (2*l) x (F Y) := by
  have hh := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) =>
    flipPortion_mean b l κ F v Y ω hl hL hk hk1 y
  rw [← Finset.mul_sum,Finset.sum_comm] at hh
  refine hh.trans ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have he : ∑ y, flipPortion l F v Y ω x y =
      ∑ y ∈ boxAt (5*l) x \ insert x Y, stripTerm l v Y ω (2*l) x (F Y) y 0 := by
    have hh := Finset.sum_subset (Finset.subset_univ (boxAt (5*l) x \ insert x Y))
      (f := flipPortion l F v Y ω x) (fun y _ hy => ite_eq_right hy)
    exact hh.symm.trans (Finset.sum_congr rfl fun y hy => ite_eq_left hy)
  unfold stripBudget
  rw [he,← mul_assoc,← sq,← mul_div_assoc,mul_one]
  refine mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i =>
    ∑ y ∈ boxAt (5*l) x \ insert x Y, stripTerm l v Y ω (2*l) x (F Y) y i)
    (fun i _ => Finset.sum_nonneg fun y _ => ?_) (Finset.mem_univ 0)) (by positivity)
  unfold stripTerm
  split_ifs <;> positivity

end SquareTJ.Large31
