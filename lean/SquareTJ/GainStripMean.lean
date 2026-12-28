-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainStrip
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

omit [Mesh] in
lemma ends_strip (r n : ℕ) :
    ∑ i ∈ Finset.range n, (if i < r ∨ n ≤ i+r then (1:ℝ) else 0) ≤ 2 * r := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hs : (Finset.range n).filter (fun i => i < r ∨ n ≤ i+r) ⊆
      Finset.range r ∪ Finset.Ico (n-r) n := by
    intro i hi
    obtain ⟨hi,h⟩ := Finset.mem_filter.mp hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  rw [Finset.card_range,Nat.card_Ico] at hc
  exact_mod_cast hc.trans (by omega : r + (n - (n-r)) ≤ 2*r)

lemma strip_cell (hl : 1 ≤ l) (hL : 2*l ≤ L) (r : ℕ) (a : Fin 2) (J : T2 L) :
    ∑ y ∈ fullCell l v J, (if nearWallSite r l v a y then (1:ℝ) else 0) ≤
      (2*(r:ℝ)/l) * (fullCell l v J).card := by
  by_cases hem : (fullCell l v J).Nonempty
  case neg => simp [Finset.not_nonempty_iff_eq_empty.mp hem]
  obtain ⟨t,ht⟩ := hem
  have he := (Finset.mem_filter.mp ht).2
  have hj : ValidCell l J := he ▸ valid_cellIdx l hl (by omega) v t
  rw [show (∑ y ∈ fullCell l v J, (if nearWallSite r l v a y then (1:ℝ) else 0)) =
      (∑ y, if CI y = J then (if nearWallSite r l v a y then (1:ℝ) else 0) else 0)
      by rw [fullCell,Finset.sum_filter],sum_first l hl hL v J a hj]
  refine (Finset.sum_le_sum (g := fun _ => 2*(r:ℝ)) fun c hc => ?_).trans ?_
  · refine le_trans (le_of_eq ?_) (ends_strip r (lenA l J a))
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hj',hp⟩ := pos_first l hl hL v J a hj c hc i (Finset.mem_range.mp hi)
    unfold nearWallSite lenS lenA
    rw [hp,hj']
    congr!
  · rw [Finset.sum_const,nsmul_eq_mul,(card_cross l hl hL v J a hj).2.2.1,Nat.cast_mul]
    have hlr : (0:ℝ) < l := by exact_mod_cast (show 0 < l from hl)
    have hlen : (l:ℝ) ≤ (lenA l J a : ℝ) :=
      by exact_mod_cast (len_bounds l hl (by omega) J a hj).1
    calc _ = 2*(r:ℝ)/l * (l * ((cross l v J a).card:ℝ)) := by field_simp
      _ ≤ _ := by gcongr

set_option maxHeartbeats 440000 in
lemma strip_mean (hl : 1 ≤ l) (hL : 2*l ≤ L) (r : ℕ) (a : Fin 2) (y : T2 L) :
    ∑ w : T2 L, (if nearWallSite r l w a y then (1:ℝ) else 0) ≤
      (2*(r:ℝ)/l) * (L:ℝ)^2 := by
  let U (x : T2 L) := if nearWallSite r l 0 a x then (1:ℝ) else 0
  have h1 (w : T2 L) : (if nearWallSite r l w a y then (1:ℝ) else 0) = U (y-w) := by
    have hh : nearWallSite r l w a y ↔ nearWallSite r l 0 a (y-w) := by
      simp [nearWallSite,lenS,cellPos,Flex.cellIdx]
    exact if_congr hh rfl rfl
  have he : ∑ w, (if nearWallSite r l w a y then (1:ℝ) else 0) = ∑ z, U z := by
    rw [Finset.sum_congr rfl (fun w _ => h1 w)]
    exact Equiv.sum_comp (Equiv.subLeft y) U
  have hf (f : T2 L → ℝ) : (∑ J, ∑ x ∈ fullCell l 0 J, f x) = ∑ x, f x :=
    Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := Flex.cellIdx (d := 2) (L := L) l 0)
      (fun _ _ => Finset.mem_univ _) f
  rw [he,← hf U]
  refine (Finset.sum_le_sum fun J _ => strip_cell l 0 hl hL r a J).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  have hc := hf (fun _ => (1:ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one,Finset.card_univ] at hc
  rw [hc]
  simp [ZMod.card]

end SquareTJ.Large31
