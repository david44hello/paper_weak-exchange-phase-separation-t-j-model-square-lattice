-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainPad
public import SquareTJ.CrudeSingletCrowded
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.Absorb WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

variable {L p l : ℕ} [NeZero L] [NeZero p]
open SquareTJ.CrudeSinglet SquareTJ.CrudeGrad

omit [NeZero p] in
lemma cell_step_sum (hL : 3 ≤ L) (D : Region .d2 L) (F : Sites .d2 L → Sites .d2 L → ℝ)
    (hF : ∀ x y, 0 ≤ F x y) :
    (∑ e ∈ bonds .d2 L D, F e.1 e.2) =
      ∑ a : Fin Dim.d2.toNat, ∑ x, if x ∈ D ∧ x + Pi.single a 1 ∈ D then
        F x (x + Pi.single a 1) + F (x + Pi.single a 1) x else 0 := by
  let G (x y : Sites .d2 L) := if x ∈ D ∧ y ∈ D then F x y else 0
  have hG (x y) : 0 ≤ G x y := by unfold G; split_ifs <;> [exact hF _ _; exact le_rfl]
  have he : bonds .d2 L D = (bonds .d2 L Finset.univ).filter
      (fun e => e.1 ∈ D ∧ e.2 ∈ D) := by
    ext e
    simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ]
    tauto
  rw [he, Finset.sum_filter, sum_bond_steps hL G hG]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  unfold G
  by_cases h : x ∈ D <;> by_cases h' : x + Pi.single a 1 ∈ D <;> simp [h,h']

omit [NeZero p] in
lemma crowd_bond_eq (D : Region .d2 L) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    {x y : Sites .d2 L} (hx : x ∈ D) (hy : y ∈ D) :
    crowdedBond D χ f x y = Absorb.weightedOrdCost (stdSign _) χ x y (crowdedWave D f) := by
  unfold crowdedBond Absorb.weightedOrdCost crowdedWave
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [card_holes_swapAt_inter D hx hy]
  by_cases h : 2 ≤ (holes η ∩ D).card
  · simp [h]
  · simp [h]

omit [NeZero p] in
lemma crowd_site (D : Region .d2 L) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (Y : Region .d2 L) {x : Sites .d2 L} (hx : x ∈ D) :
    cutSector χ (crowdedWave D f) Y x =
      if (Y ∩ D).card = 0 then 0 else cutSector χ f Y x := by
  by_cases hm : x ∈ Y
  · simp [cutSector, CrudeApply.sector, amp, hm]
  have hcard : 2 ≤ (insert x Y ∩ D).card ↔ (Y ∩ D).card ≠ 0 := by
    have hset : insert x Y ∩ D = insert x (Y ∩ D) := by
      ext z
      by_cases he : z = x
      · subst z; simp [hx]
      · simp [he]
    rw [hset, Finset.card_insert_of_notMem (show x ∉ Y ∩ D by simp [hm])]
    omega
  funext σ
  simp only [cutSector, CrudeApply.sector, amp, ite_eq_right hm, Pi.smul_apply, smul_eq_mul,
    HubbardDoping.holeVec_eq, crowdedWave, HubbardDoping.holes_mkConf, hcard]
  by_cases h : (Y ∩ D).card = 0 <;> simp [h, HubbardDoping.holeVec_eq, waveToComplex, crowdedWave, HubbardDoping.holes_mkConf, hcard]

omit [NeZero p] in
theorem crowded_steps (hL : 3 ≤ L) (D : Region .d2 L) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) :
    ∑ e ∈ bonds .d2 L D, crowdedBond D χ f e.1 e.2 =
      ∑ Y : Region .d2 L, ∑ a : Fin Dim.d2.toNat, ∑ x : Sites .d2 L,
        if x ∈ D ∧ x + Pi.single a 1 ∈ D ∧ (Y ∩ D).card ≠ 0 then
          sqn (hopVec (cutSector χ f Y) a x) else 0 := by
  rw [cell_step_sum hL D (crowdedBond D χ f) (crowdedBond_nonneg D χ f), Finset.sum_comm
    (s := (Finset.univ : Finset (Region .d2 L)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Region .d2 L)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ D
  case neg => simp [hx]
  by_cases hy : x + Pi.single a 1 ∈ D
  case neg => simp [hy]
  rw [ite_eq_left (And.intro hx hy), crowd_bond_eq D χ f hx hy, crowd_bond_eq D χ f hy hx,
    ← cut_hop (by omega)]
  refine Finset.sum_congr rfl fun Y _ => ?_
  unfold hopVec
  erw [crowd_site D χ f Y hx, crowd_site D χ f Y hy]
  by_cases h : (Y ∩ D).card = 0
  · simp [hx,hy,h,sqn]
  · simp [hx,hy,h]

end SquareTJ.Large31
