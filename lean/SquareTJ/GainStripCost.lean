-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainQuiet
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

def stripPortion (y : T2 L) (a : Fin 2) : Prop :=
  y ∈ (ω (CI y)).2 ∧ nearWallSite r l v a y ∧ y ∈ CS (insert x Y) (CI y) ∧
    CI y ∈ nearCells l (cellIdx (d := 2) l v) x ∧
    l^2-1 ≤ (CS (insert x Y) (CI y)).card ∧
    4 * (ω (CI y)).2.card ≤ (CS (insert x Y) (CI y)).card

def stripTerm (y : T2 L) (a : Fin 2) : ℝ :=
  if stripPortion l v Y ω r x y a then ‖amplAt l v Y g ω x‖^2 else 0

def stripBudget : ℝ :=
  1 / (κ * l) * ∑ a, ∑ y ∈ boxAt (5*l) x \ insert x Y, stripTerm l v Y ω r x g y a

lemma stripBudget_nn : 0 ≤ κ → 0 ≤ stripBudget l v Y ω κ r x g := by
  intro hk
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    unfold stripTerm; split_ifs <;> positivity)

lemma flips_valid (ha : amplAt l v Y g ω x ≠ 0) (J : T2 L) :
    (ω J).2 ⊆ CS (insert x Y) J := by
  intro y hy
  by_contra h
  apply ha
  unfold amplAt ampl
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hz : cellVec (CS (insert x Y) J) (ω J) σ = 0 := by
    unfold cellVec
    rw [ite_eq_right (fun hs => h (hs.1 hy))]
    rfl
  rw [Finset.prod_eq_zero (Finset.mem_univ J) hz,map_zero,zero_mul]

lemma excess_price (hl : 1 ≤ l) (hL : l ≤ L) (hk : 0 < κ)
    (h : excessStrip l v Y ω κ r x) :
    ‖amplAt l v Y g ω x‖^2 ≤ stripBudget l v Y ω κ r x g := by
  by_cases ha : amplAt l v Y g ω x = 0
  · rw [ha,norm_zero,zero_pow two_ne_zero]
    exact stripBudget_nn l v Y ω κ r x g hk.le
  obtain ⟨J,hJ,hc,hc',hw⟩ := h
  unfold WallQuiet at hw
  push Not at hw
  obtain ⟨a,ha'⟩ := hw
  let D := (ω J).2.filter fun y => nearWallSite r l v a y
  let Z := boxAt (5*l) x \ insert x Y
  have hs : D ⊆ CS (insert x Y) J := (Finset.filter_subset _ _).trans (flips_valid l v Y ω x g ha J)
  have hz : D ⊆ Z := hs.trans (cellSites_subset hl (shape_mesh hl hL v) hJ)
  have he (y : T2 L) (hy : y ∈ D) : stripTerm l v Y ω r x g y a = ‖amplAt l v Y g ω x‖^2 := by
    have hmem := hs hy
    have hi : CI y = J := (Finset.mem_filter.mp hmem).2.1
    refine ite_eq_left ?_
    unfold stripPortion
    rw [hi]
    exact ⟨(Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2,hmem,hJ,hc,hc'⟩
  have hn (i : Fin 2) (y : Sites .d2 L) : 0 ≤ stripTerm l v Y ω r x g y i := by
    unfold stripTerm; split_ifs <;> positivity
  have h0 : (0:ℝ) < l := by exact_mod_cast (show 0 < l from hl)
  unfold stripBudget
  rw [one_div_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
  calc _ ≤ (D.card : ℝ)*‖amplAt l v Y g ω x‖^2 :=
      mul_le_mul_of_nonneg_right ha'.le (sq_nonneg _)
    _ = ∑ y ∈ D, stripTerm l v Y ω r x g y a := by
      rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ y ∈ Z, stripTerm l v Y ω r x g y a :=
      Finset.sum_le_sum_of_subset_of_nonneg hz (fun y _ _ => hn a y)
    _ ≤ ∑ i, ∑ y ∈ Z, stripTerm l v Y ω r x g y i :=
      Finset.single_le_sum (f := fun i => ∑ y ∈ Z, stripTerm l v Y ω r x g y i)
        (fun i _ => Finset.sum_nonneg fun y _ => hn i y) (Finset.mem_univ a)

end SquareTJ.Large31
