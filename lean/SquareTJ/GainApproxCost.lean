-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainFlipAverage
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


def approxConst (P Q C : ℝ) := 256*(P+Q)+8*C+4*flipConst

lemma approx_positive {P Q C : ℝ} (hp : 0 < P) (hq : 0 < Q) (hc : 0 < C) :
    0 < approxConst P Q C := by
  have := flipConst_nonneg
  unfold approxConst
  positivity

private lemma approx_rates {P Q C θ l k D : ℝ} (hl : 0 < l) (ht : 0 < θ) (ht' : θ ≤ 1)
    (hp : 0 < P) (hk : 0 ≤ k) :
    2 * (64*l * ((P*θ^2*l*k+Q*l*k)+(P*θ^2*l*k+Q*l*k)) +
      2*(2/l^2*(C*l^4*k) + flipConst*l^2*k + D)) ≤
    approxConst P Q C * l^2 * k + 4*D := by
  have h : 2/l^2*(C*l^4*k) = 2*C*l^2*k := by field_simp
  rw [h]
  unfold approxConst
  linarith only [mul_le_mul_of_nonneg_right (pow_le_one₀ ht.le ht' (n := 2))
    (show 0 ≤ P*l^2*k by positivity)]

theorem approximation_cost : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L]
    (b l K : ℕ) (θ κ P Q D : ℝ) (χ : Sites .d2 L → ℝ) (φ : Wave .d2 L),
    ManyLines b l K θ κ L → θ ≤ 1 → 4000*l ≤ L → C*l ≤ L → 0 < P →
    let F := cutSector χ φ
    (∀ a r, rowSum (fillPart b l K θ F a r) ≤ (L:ℝ)^2 * (P*θ^2*l*kinG F)) →
    (∀ a r, rowSum (edgePart b l K θ κ F a r) ≤ (L:ℝ)^2 * (Q*l*kinG F)) →
    ∑ v, wallBudget l v κ (8*b+4) F ≤ (L:ℝ)^2 * D →
    Covers (amount (bothAt b l K θ κ F) Bill.error)
      (approxConst P Q C * (l:ℝ)^2 * kinG F + 4*D) := by
  obtain ⟨C,hC,h⟩ := pair_cover
  refine ⟨C,hC,?_⟩
  intro _ L _ b l K θ κ P Q D χ φ hl ht hL hc hp F h1 h2 hW
  have hf : ∀ Y, IsHoleFamily Y (F Y) := CrudeGrad.cutSector_valid χ φ
  have hl' := hl.big
  have h3 := flip_average hl.big hL hl.pos hl.small χ φ b
  have h4 := h L l F (by omega) hc hf
  exact (approx_combine hl hf h1 h2 h3 hW h4).weaken (fun _ _ _ => le_rfl)
    (approx_rates (by exact_mod_cast (by omega : 0 < l)) hl.good ht hp (kinG_nonneg _))

end SquareTJ.Large31
