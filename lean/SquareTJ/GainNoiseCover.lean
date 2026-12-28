-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainBill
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


variable [Mesh] {b l K : ℕ} {θ κ : ℝ} {F : Fam L}


omit [Mesh] in
lemma card_square : (Fintype.card (T2 L):ℝ) = (L:ℝ)^2 := by simp [ZMod.card]

omit [Mesh] in
theorem noise_cover : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L]
    (b l K : ℕ) (θ κ : ℝ) (F : Fam L),
    5 ≤ l → 4*l ≤ L → 0 ≤ κ → κ ≤ 1/4 → (∀ Y, IsHoleFamily Y (F Y)) →
    Covers (amount (bothAt b l K θ κ F) Bill.noise) (C/(l:ℝ)^2 * holeG F) := by
  obtain ⟨C,hC,hn⟩ := noise_size
  refine ⟨96*C,by positivity,?_⟩
  intro _ L _ b l K θ κ F hl hL hk hk1 hf
  let H : T2 L → T2 L → Finset (T2 L) → Labels L → ℝ :=
    fun x v Y ω => selfNoise l v Y ω (nAmp l v Y (F Y) ω) x
  have h (x v Y) : Integrable (H x v Y) (allMeasure (T2 L) (T2 L)) ∧
      (∫ ω, H x v Y ω ∂allMeasure (T2 L) (T2 L)) ≤ C/(l:ℝ)^2 * sqn (F Y x) :=
    hn L l v Y (F Y) (cellIdx l v x) x hl hL (valid_cellIdx l (by omega) (by omega) v x) (hf Y)
  have hcap : Covers (fun v Y ω => ∑ x, H x v Y ω) (C/(l:ℝ)^2 * holeG F) := by
    apply CrudeGrad.Covers.sum H (fun x v Y => (h x v Y).1)
    refine le_trans (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun Y _ =>
      Finset.sum_le_sum fun x _ => (h x v Y).2) (le_of_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_square]
    simp only [← Finset.mul_sum,holeG]
  refine (hcap.scale (show (0:ℝ) ≤ 96 by norm_num)).weaken ?_ (le_of_eq (by ring))
  intro v Y ω
  have hsum := Finset.sum_le_sum fun (a : Fin 2) (_ : a ∈ Finset.univ) =>
    avg_noise_total l v Y ω _ _ (by omega) (by omega) (n31_average b l hk hk1 v Y (F Y) ω) a
  refine hsum.trans (le_of_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  unfold H
  ring

end SquareTJ.Large31
