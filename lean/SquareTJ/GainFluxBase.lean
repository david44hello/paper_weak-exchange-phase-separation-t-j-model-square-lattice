-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainCoverOps
public import SquareTJ.GainFluxInputs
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
variable [Mesh] {b l K : ℕ} {θ κ : ℝ} {F : Fam L}


variable (P : Fam L)

lemma self_cover (hf : ∀ Y, IsHoleFamily Y (P Y)) (a : Fin 2) :
    Covers (fun v Y ω => errSelf l v Y (P Y) a ω) (holeG P) := by
  refine all_shifts_cover (fun v => ?_)
  exact ⟨fun Y => (self_sum l v Y (P Y) a (hf Y)).1,Finset.sum_le_sum fun Y _ =>
    (self_sum l v Y (P Y) a (hf Y)).2⟩

lemma free_shift_cover (hl : 5 ≤ l) (hL : 4*l ≤ L) (hf : ∀ Y, IsHoleFamily Y (P Y))
    (b : ℕ) (a : Fin 2) :
    Covers (fun v Y ω => ∑ i ∈ Finset.range (4*b+3), if i = 2*b+2 then 0 else
      freeShiftPos l (4*b+4-i) v Y (P Y) a (crossFreePos (L := L) b l a i) ω)
      ((4*(b:ℝ)+3)*(1/l*kinG P)) := by
  have hi (i : ℕ) := freeShift_pos_sum l (4*b+4-i) hl hL P hf a (crossFreePos (L := L) b l a i)
  let g (i : ℕ) : RowFn L := fun v Y ω => if i = 2*b+2 then 0 else
    freeShiftPos l (4*b+4-i) v Y (P Y) a (crossFreePos (L := L) b l a i) ω
  rw [show 4*(b:ℝ)+3 = ((4*b+3:ℕ):ℝ) by push_cast <;> rfl]
  refine range_cover g (4*b+3) ?_ ?_
  · intro i v Y
    by_cases h : i = 2*b+2
    · simp only [g,ite_eq_left h]
      exact integrable_zero _ _ _
    · simp only [g,ite_eq_right h]
      exact (hi i).1 v Y
  · intro i
    by_cases h : i = 2*b+2
    · have := kinG_nonneg P
      simp only [rowSum,g,ite_eq_left h,integral_zero,Finset.sum_const_zero]
      positivity
    · simp only [rowSum,g,ite_eq_right h]
      exact (hi i).2.trans_eq (by ring)

lemma broad_cover (hl : 8 ≤ l) (hL : 16*l ≤ L) (hk : 0 < κ) (hk1 : κ ≤ 1)
    (hf : ∀ Y, IsHoleFamily Y (P Y)) {A : ℝ}
    (h : ∑ v, ∑ Y, ∑ a, ∑ x, ∫ ω, broadE κ l v Y (P Y) ω a x ∂μ ≤ (L:ℝ)^2*A)
    (a : Fin 2) :
    Covers (fun v Y ω => ∑ x, broadE κ l v Y (P Y) ω a x) A := by
  obtain ⟨C,hC,hweak⟩ := Flex.weak_bond 2 (by norm_num)
  refine CrudeGrad.Covers.direction
    (fun j x v Y ω => broadE κ l v Y (P Y) ω j x) ?_ ?_ h a
  · exact fun j x v Y => (hweak L l v κ Y (P Y) j x (by omega) hL hk hk1 (hf Y)).1
  · intro j x v Y ω
    unfold broadE
    split_ifs <;> positivity

end SquareTJ.Large31
