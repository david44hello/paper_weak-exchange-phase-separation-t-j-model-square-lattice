-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainMarked
public import SquareTJ.Large31JumpGeometry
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

def faceWt (a : Fin 2) (x : T2 L) : ℝ :=
  if cellPos l v a x = 0 ∨ cellPos l v a x + 1 = lenA l (CI x) a then 1 else 0

lemma face_pos (a : Fin 2) (x : T2 L) : 0 ≤ faceWt l v a x := by
  unfold faceWt
  split_ifs <;> norm_num

private lemma ends_count (n : ℕ) :
    (∑ i ∈ Finset.range n, if i = 0 ∨ i+1 = n then (1:ℝ) else 0) ≤ 2 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h : (Finset.range n).filter (fun i => i = 0 ∨ i+1 = n) ⊆ ({0,n-1} : Finset ℕ) := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with h|h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by omega)))
  have ht : ({0,n-1} : Finset ℕ).card ≤ 2 := by
    have h1 := Finset.card_insert_le (0:ℕ) ({n-1} : Finset ℕ)
    simpa using h1
  exact_mod_cast (Finset.card_le_card h).trans ht

lemma cell_faces (hl : 1 ≤ l) (hL : 2*l ≤ L) (J : T2 L) (hj : ValidCell l J)
    (a : Fin 2) : (∑ x ∈ fullCell l v J, faceWt l v a x) ≤ 4 * (l:ℝ) := by
  have h : (∑ x ∈ fullCell l v J, faceWt l v a x) =
      ∑ x, if CI x = J then faceWt l v a x else 0 := by
    rw [fullCell, Finset.sum_filter]
  rw [h,sum_first l hl hL v J a hj]
  have hc := (card_cross l hl hL v J a hj).2.1
  have h2 : ((cross l v J a).card:ℝ) ≤ 2 * (l:ℝ) := by exact_mod_cast hc
  refine (Finset.sum_le_sum (g := fun _ => (2:ℝ)) fun c hc' => ?_).trans ?_
  · refine le_trans (le_of_eq ?_) (ends_count (lenA l J a))
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨he,hp⟩ := pos_first l hl hL v J a hj c hc' i (Finset.mem_range.mp hi)
    unfold faceWt
    rw [he,hp]
  · rw [Finset.sum_const, nsmul_eq_mul]
    linarith

lemma mark_face (hl : 1 ≤ l) (hL : 2*l ≤ L) {x : T2 L} {W : Finset (T2 L)}
    (hm : Marked 1 κ l v W (noFlip ω) x) :
    ∃ a : Fin 2, faceWt l v a x = 1 := by
  obtain ⟨_,a,h|h⟩ := hm
  · refine ⟨a,ite_eq_left (Or.inr ?_)⟩
    rcases cell_step l hl hL v a x with h₁|h₁
    · exact absurd ⟨h₁.1,Finset.notMem_empty _,Finset.notMem_empty _⟩ h.1.1
    · exact h₁.2.1
  · refine ⟨a,ite_eq_left (Or.inl ?_)⟩
    rcases cell_step l hl hL v a (x-ee a) with h₁|h₁
    · exact absurd ⟨h₁.1,Finset.notMem_empty _,Finset.notMem_empty _⟩ h.1.1
    · simpa using h₁.2.2.1

/-- At most eight times the side length of a cell is charged on its faces. -/
theorem marked_count (hl : 1 ≤ l) (hL : 2*l ≤ L) (J : T2 L) (hj : ValidCell l J)
    (W : Finset (T2 L)) :
    (∑ x ∈ fullCell l v J, if Marked 1 κ l v W (noFlip ω) x then (1:ℝ) else 0) ≤
      8 * (l:ℝ) := by
  have h (x : T2 L) :
      (if Marked 1 κ l v W (noFlip ω) x then (1:ℝ) else 0) ≤ ∑ a, faceWt l v a x := by
    split_ifs with hm
    · obtain ⟨a,ha⟩ := mark_face l v ω κ hl hL hm
      exact ha.ge.trans (Finset.single_le_sum (fun j _ => face_pos l v j x) (Finset.mem_univ a))
    · exact Finset.sum_nonneg fun a _ => face_pos l v a x
  refine (Finset.sum_le_sum fun x _ => h x).trans ?_
  rw [Finset.sum_comm,Fin.sum_univ_two]
  exact (add_le_add (cell_faces l v hl hL J hj 0) (cell_faces l v hl hL J hj 1)).trans_eq (by ring)

end SquareTJ.Large31
