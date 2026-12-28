-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainFlipPortion
public import SquareTJ.GainNoiseCover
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


def flipConst := 46851200 * HubbardDoping.Loops.loopConst 2

omit [Mesh] in
lemma flipConst_nonneg : 0 ≤ flipConst := by
  have := Mean.loopConst_nonneg
  unfold flipConst
  positivity

theorem flip_average (hl : 5 ≤ l) (hL : 4000*l ≤ L) (hk : 0 < κ) (hk1 : κ ≤ 1/4)
    (χ : Sites .d2 L → ℝ) (φ : Wave .d2 L) (b : ℕ) :
    rowSum (flipPart b l κ (cutSector χ φ)) ≤ (L:ℝ)^2 *
      (flipConst * (l:ℝ)^2 * kinG (cutSector χ φ)) := by
  let P := cutSector χ φ
  have hf : ∀ Y, IsHoleFamily Y (P Y) := CrudeGrad.cutSector_valid χ φ
  have hlr : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have h (v Y) :
      (∫ ω, flipSum b l κ P v Y ω ∂μ) ≤
        2 * ∑ x, ∫ ω, stripBudget l v Y ω l (2*l) x (P Y) ∂μ := by
    have hi (x) := budget_integrable l v Y l (2*l) x (P Y) (by omega) (by omega) (hf Y)
    erw [← integral_finsetSum _ (fun x _ => hi x),← integral_const_mul]
    exact integral_mono (flipSum_int b l κ P v Y (hf Y))
      ((integrable_finsetSum _ fun x _ => hi x).const_mul _)
      (fun ω => flip_whole_strip b l κ P v Y ω hl (by omega) hk hk1)
  have ht := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    Finset.sum_le_sum fun Y (_ : Y ∈ Finset.univ) => h v Y
  simp only [← Finset.mul_sum] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_left
    (strip_total_le l l (2*l) (by omega) hL hlr χ φ) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  unfold flipConst
  push_cast
  field_simp
  <;> ring

omit [Mesh] in
theorem pair_cover : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (P : Fam L),
    1 ≤ l → C*l ≤ L → (∀ Y, IsHoleFamily Y (P Y)) →
    Covers (fun v Y ω => errPair (2*l) l v Y (P Y) ω) (C*(l:ℝ)^4*kinG P) := by
  obtain ⟨C,hC,h⟩ := pair_sum loopG
  refine ⟨16*C,by positivity,?_⟩
  intro M L _ l P hl hL hf
  have hL' : C*((2*l:ℕ):ℝ) ≤ L := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have hp (v : T2 L) := h L l (2*l) v (fun _ _ => 1) P (by omega) hL' hf
  refine ⟨_,fun _ _ _ => le_rfl,fun v Y => (hp v).1 Y,?_⟩
  refine (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => (hp v).2).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_square]
  push_cast
  ring

end SquareTJ.Large31
