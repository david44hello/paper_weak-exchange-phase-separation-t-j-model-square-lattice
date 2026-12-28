-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardDoping.Spin.OneCell
import all HubbardDoping.Spin.OneCell
import Mathlib

/-!
# Equation `(4.1)` and `(4.2)` of the paper: Exact singlet-inside-cell identity

For a finite spin set `A`, site `y ∈ A`, and `2 ν ≤ |A|` (total spin `j = |A|/2 - ν`),
exposes the exact sector identity `(4.1)` of Section 4:
`1 / (j + 1) * ⟨Ψ, (∑_{p ∈ A \ {y}} P_{yp}) P_j Ψ⟩ = ∑_{|B| = ν, y ∈ B} ∫ |⟨b_{χ,B}, Ψ⟩|² dχ + (ν / (2 (j + 1))) ⟨Ψ, P_j Ψ⟩`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Singlets

open HubbardDoping.Spin MeasureTheory
open scoped BigOperators Matrix ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Equation `(4.1)` of the paper**: exact singlet-inside-cell sector identity.
With `j = (|A| - 2ν) / 2` (`2ν ≤ |A|`),
`(1 / (j + 1)) * quad ((∑_{p ∈ A \ {y}} P_{yp}) * P_j) Ψ = (∑_{|B|=ν, y ∈ B} ∫ partNorm A (cellVec A (z, B)) Ψ) + (ν / (2 (j + 1))) * quad P_j Ψ`. -/
theorem exact_singlet_sector_identity (A : Finset V) (y : V) (hy : y ∈ A)
    (ν : ℕ) (hν : 2 * ν ≤ A.card) (Ψ : Cfg V → ℂ) :
    let j : ℝ := ((A.card - 2 * ν : ℕ) : ℝ) / 2
    (1 / (j + 1)) * quad ((∑ p ∈ A.erase y, pairOp y p) * spinProj A (A.card - 2 * ν)) Ψ =
      (∑ B ∈ A.powersetCard ν,
        if y ∈ B then ∫ z, partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure else 0) +
      ((ν : ℝ) / (2 * (j + 1))) * quad (spinProj A (A.card - 2 * ν)) Ψ := by
  intro j
  have hj1 : 0 < j + 1 := by dsimp only [j]; positivity
  have hmom := oneCell_flip_sector_moment A y hy ν hν Ψ
  change (j + 1) * (∑ B ∈ A.powersetCard ν,
      if y ∈ B then ∫ z, partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure else 0) =
    quad ((∑ p ∈ A.erase y, pairOp y p) * spinProj A (A.card - 2 * ν)) Ψ -
    (ν : ℝ) / 2 * quad (spinProj A (A.card - 2 * ν)) Ψ at hmom
  have h1 := congrArg (fun r : ℝ => (1 / (j + 1)) * r) hmom
  field_simp [hj1.ne'] at h1 ⊢
  linarith

/-- Multiplying `(4.1)` by `(j + 1) / |D| ≤ 1` when `A ⊆ D` (`|A| ≤ |D|`, `|D| ≥ 2`) gives the
pointwise upper bound `(4.2)` per sector `ν`:
`(1 / |D|) * quad ((∑_{p ∈ A \ {y}} P_{yp}) * P_j) Ψ ≤ (∑_{|B|=ν, y ∈ B} ∫ partNorm ...) + (ν / |D|) * quad P_j Ψ`. -/
theorem singlet_sector_div_card_le (D A : Finset V) (hAD : A ⊆ D) (hD2 : 2 ≤ D.card)
    (y : V) (hy : y ∈ A) (ν : ℕ) (hν : 2 * ν ≤ A.card) (Ψ : Cfg V → ℂ) :
    (1 / (D.card : ℝ)) * quad ((∑ p ∈ A.erase y, pairOp y p) * spinProj A (A.card - 2 * ν)) Ψ ≤
      (∑ B ∈ A.powersetCard ν,
        if y ∈ B then ∫ z, partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure else 0) +
      ((ν : ℝ) / (D.card : ℝ)) * quad (spinProj A (A.card - 2 * ν)) Ψ := by
  have hApos : 0 < A.card := Finset.card_pos.mpr ⟨y, hy⟩
  have hAD_card : A.card ≤ D.card := Finset.card_le_card hAD
  have hDpos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast lt_of_lt_of_le hApos hAD_card
  have hmom := oneCell_flip_sector_moment A y hy ν hν Ψ
  let L : ℝ := ∑ B ∈ A.powersetCard ν,
    if y ∈ B then ∫ z, partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure else 0
  have hL_nn : 0 ≤ L := by
    refine Finset.sum_nonneg fun B _ => ?_
    split_ifs
    · exact integral_nonneg fun z => oneCell_partNorm_nonneg A (cellVec A (z, B)) Ψ
    · exact le_rfl
  have hP_nn : 0 ≤ quad (spinProj A (A.card - 2 * ν)) Ψ :=
    oneCell_quad_projection_nonneg _
      ((spinProj_facts A).1 (A.card - 2 * ν)).1
      ((spinProj_facts A).1 (A.card - 2 * ν)).2.1 Ψ
  have hj1_le_D : ((A.card - 2 * ν : ℕ) : ℝ) / 2 + 1 ≤ (D.card : ℝ) := by
    have hA_le_D : (A.card : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hAD_card
    have hsub : ((A.card - 2 * ν : ℕ) : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Nat.sub_le A.card (2 * ν)
    have h2 : (2 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hD2
    linarith
  have heq : quad ((∑ p ∈ A.erase y, pairOp y p) * spinProj A (A.card - 2 * ν)) Ψ =
      (((A.card - 2 * ν : ℕ) : ℝ) / 2 + 1) * L +
      ((ν : ℝ) / 2) * quad (spinProj A (A.card - 2 * ν)) Ψ := by
    change (((A.card - 2 * ν : ℕ) : ℝ) / 2 + 1) * L = _ at hmom
    linarith
  rw [heq]
  have h1 : (1 / (D.card : ℝ)) * ((((A.card - 2 * ν : ℕ) : ℝ) / 2 + 1) * L) ≤ L := by
    rw [one_div_mul_eq_div, div_le_iff₀ hDpos]
    nlinarith
  have h2 : (1 / (D.card : ℝ)) * (((ν : ℝ) / 2) * quad (spinProj A (A.card - 2 * ν)) Ψ) ≤
      ((ν : ℝ) / (D.card : ℝ)) * quad (spinProj A (A.card - 2 * ν)) Ψ := by
    have hhalf : (ν : ℝ) / 2 ≤ (ν : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) ν]
    have hm := mul_le_mul_of_nonneg_right hhalf hP_nn
    have hm2 := mul_le_mul_of_nonneg_left hm (div_nonneg zero_le_one hDpos.le)
    linarith [show (1 / (D.card : ℝ)) * ((ν : ℝ) * quad (spinProj A (A.card - 2 * ν)) Ψ) =
      ((ν : ℝ) / (D.card : ℝ)) * quad (spinProj A (A.card - 2 * ν)) Ψ by ring]
  linarith

end SquareTJ.Singlets
