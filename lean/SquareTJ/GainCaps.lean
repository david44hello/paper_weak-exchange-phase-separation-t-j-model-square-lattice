-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainLeading
public import SquareTJ.GainAsymptotic
public import SquareTJ.GainEdgeInt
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


variable {δ C T R : ℝ}

lemma free_cap (hd : 0 < δ) (hf : ∀ Y, IsHoleFamily Y (F Y))
    (ht : kinG F ≤ T) (hr : C*energyRate δ l ≤ δ)
    (hu : rowSum (amount (bothAt b l (levels l) (lineTol l) (wallK l) F) Bill.free) ≤
      (1+2*δ) * ∑ v, ∑ Y, adjusted l v F b (wallK l) δ Y +
      (L:ℝ)^2 * (C*energyRate δ l*kinG F)) :
    Covers (amount (bothAt b l (levels l) (lineTol l) (wallK l) F) Bill.free)
      ((1+2*δ)*freeMean b l (wallK l) δ F + δ*T) := by
  refine covers_of_mean ?_ (hu.trans ?_)
  · intro v Y
    exact integrable_finsetSum Finset.univ fun a _ => free_int b l (levels l) (lineTol l) (wallK l) F v Y a (hf Y)
  · unfold freeMean
    rw [mul_add,mul_left_comm ((L:ℝ)^2) (1+2*δ),volume_cancel]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul hr ht (kinG_nonneg _) hd.le) (sq_nonneg _))

omit [Mesh] in
lemma weak_rates {l k n : ℝ} (hl : 0 < l) (hr : 0 < R) (hd : 0 < δ)
    (hk : 0 ≤ k) (hn : 0 ≤ n) (ht : k + n/R^2 ≤ T)
    (hw : C * weakRate l ≤ (δ/4)^3) (hx : C*R^2 ≤ (δ/4)^3*l^6) :
    C * ((wallK l^2*l + 1/l + (wallK l^2/lineTol l + wallK l)*l + lineTol l^2*l)*k +
      n/l^5) ≤ (δ/4)^3*l*T := by
  have he : wallK l^2*l + 1/l + (wallK l^2/lineTol l + wallK l)*l + lineTol l^2*l =
      weakRate l*l := by
    unfold weakRate
    have h : (1/l)^2*l = 1/l := by field_simp
    simp only [add_mul,h]
  rw [he,mul_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [mul_add _ k]
  refine add_le_add ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right hw (show 0 ≤ l*k by positivity)]
  · field_simp
    linarith only [mul_le_mul_of_nonneg_right hx hn]

lemma weak_cap (hl : 0 < (l:ℝ)) (hr : 0 < R) (hd : 0 < δ)
    (hf : ∀ Y, IsHoleFamily Y (F Y)) (ht : kinG F + holeG F/R^2 ≤ T)
    (hw : C*weakRate l ≤ (δ/4)^3) (hx : C*R^2 ≤ (δ/4)^3*(l:ℝ)^6)
    (hu : ∑ v, ∑ Y, ∑ a, ∫ ω,
        (billAt b l (levels l) (lineTol l) (wallK l) F v Y ω a).weak ∂μ ≤
      (L:ℝ)^2 * (C * ((wallK l^2*l + 1/(l:ℝ) + (wallK l^2/lineTol l + wallK l)*l +
        lineTol l^2*l)*kinG F + holeG F/(l:ℝ)^5))) :
    Covers (amount (bothAt b l (levels l) (lineTol l) (wallK l) F) Bill.weak)
      ((δ/4)^3*l*T) := by
  have hi (v Y a) := weak_int b l (levels l) (lineTol l) (wallK l) F v Y a (hf Y)
  refine covers_of_mean (fun v Y => integrable_finsetSum Finset.univ fun a _ => hi v Y a) ?_
  refine le_trans (le_of_eq ?_) (hu.trans (mul_le_mul_of_nonneg_left
    (weak_rates hl hr hd (kinG_nonneg _) (holeG_nonneg _) ht hw hx) (sq_nonneg _)))
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun Y _ =>
    integral_finsetSum Finset.univ (fun a _ => hi v Y a)

end SquareTJ.Large31
