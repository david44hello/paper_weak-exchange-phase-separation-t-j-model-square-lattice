-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31MeanDefs
import all SquareTJ.NoRead
import all HubbardDoping.Spin.OneCell
import WeakExchange.TextureSpin
import WeakExchange.TextureMatrix
import Mathlib

/-!
# Bad walls: the integral over the labels for one position of the hole (`SquareTJ.Large31MeanLabel`)

`bad_site` bounds the weight of the labels for which `x` is a bad place, for fixed holes `Y` and `x`, by singlets
in the box of radius `5 l`, if no other hole is within `5 l`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31.Mean

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoRead
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (holeVec)
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix

section Sector
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The singlets in `A` in terms of the total spin. -/
lemma pairSum_sectors (A : Finset V) (Ψ : Cfg V → ℂ) :
    HubbardDoping.Spin.pairSum A Ψ = ∑ ν ∈ Finset.range (A.card / 2 + 1),
      ((ν : ℝ) * ((A.card : ℝ) - (ν : ℝ) + 1)) * quad (spinProj A (A.card - 2 * ν)) Ψ := by
  have hfacts := spinProj_facts A
  have hcas := sum_pairOp A
  have htot : HubbardDoping.Spin.pairSum A Ψ = quad (∑ p ∈ A, ∑ q ∈ A.erase p, pairOp p q) Ψ := by
    unfold HubbardDoping.Spin.pairSum
    rw [quad_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [quad_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    exact ((pairOp_proj (Finset.ne_of_mem_erase hq).symm).2.2 Ψ).symm
  have hmul_one : (∑ p ∈ A, ∑ q ∈ A.erase p, pairOp p q) =
      ∑ ν ∈ Finset.range (A.card / 2 + 1),
        ((((ν : ℝ) * ((A.card : ℝ) - (ν : ℝ) + 1) : ℝ) : ℂ) • spinProj A (A.card - 2 * ν)) := by
    have h1 : (∑ p ∈ A, ∑ q ∈ A.erase p, pairOp p q) =
        (∑ p ∈ A, ∑ q ∈ A.erase p, pairOp p q) *
          ∑ ν ∈ Finset.range (A.card / 2 + 1), spinProj A (A.card - 2 * ν) := by
      rw [hfacts.2.2.2, mul_one]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν hν => ?_
    have h2ν : 2 * ν ≤ A.card := by have := Finset.mem_range.mp hν; omega
    rw [hcas, sub_mul, Matrix.smul_mul, one_mul, (hfacts.1 (A.card - 2 * ν)).2.2, ← sub_smul]
    congr 1
    have hsub : ((A.card - 2 * ν : ℕ) : ℝ) = (A.card : ℝ) - 2 * (ν : ℝ) := by
      rw [Nat.cast_sub h2ν]; push_cast; ring
    rw [hsub]
    push_cast
    ring
  rw [htot, hmul_one, quad_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [quad_smul_real]

/-- First moment: the weight of more than `t` flipped sites costs singlets. -/
lemma hi_sector_le (A : Finset V) {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (haA : a ≤ (A.card : ℝ))
    (Ψ : Cfg V → ℂ) :
    ∑ ν ∈ Finset.range (A.card / 2 + 1),
      (if t < (ν : ℝ) then quad (spinProj A (A.card - 2 * ν)) Ψ else 0) ≤
      2 / (t * a) * HubbardDoping.Spin.pairSum A Ψ := by
  have hfacts := spinProj_facts A
  rw [pairSum_sectors, Finset.mul_sum]
  refine Finset.sum_le_sum fun ν hν => ?_
  have h2ν : 2 * ν ≤ A.card := by have := Finset.mem_range.mp hν; omega
  have h2νR : 2 * (ν : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast h2ν
  have hν0 : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
  have hnn := quad_proj_nonneg (hfacts.1 (A.card - 2 * ν)).1 (hfacts.1 (A.card - 2 * ν)).2.1 Ψ
  have hta : 0 < t * a := mul_pos ht ha
  split_ifs with h
  · have h1 : 1 ≤ 2 / (t * a) * ((ν : ℝ) * ((A.card : ℝ) - (ν : ℝ) + 1)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hta, one_mul]
      have h2 : a / 2 ≤ (A.card : ℝ) - (ν : ℝ) + 1 := by linarith
      have h3 := mul_le_mul h.le h2 (by positivity) hν0
      linarith
    calc _ = 1 * quad (spinProj A (A.card - 2 * ν)) Ψ := (one_mul _).symm
      _ ≤ (2 / (t * a) * ((ν : ℝ) * ((A.card : ℝ) - (ν : ℝ) + 1))) *
          quad (spinProj A (A.card - 2 * ν)) Ψ := mul_le_mul_of_nonneg_right h1 hnn
      _ = _ := by ring
  · have : 0 ≤ (ν : ℝ) * ((A.card : ℝ) - (ν : ℝ) + 1) := mul_nonneg hν0 (by linarith)
    positivity

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The weight of the labels with more than `t` flipped sites in one cell. -/
lemma flip_weight (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ) (hΨ : Dummy X Ψ) (I : ι) {t a : ℝ}
    (ht : 0 < t) (ha : 0 < a) (haA : a ≤ ((cellSites cell X I).card : ℝ)) :
    Integrable (fun ω : ι → Label V => if t < ((ω I).2.card : ℝ) then ‖ampl cell X ω Ψ‖ ^ 2 else 0)
      (allMeasure V ι) ∧
    ∫ ω, (if t < ((ω I).2.card : ℝ) then ‖ampl cell X ω Ψ‖ ^ 2 else 0) ∂allMeasure V ι ≤
      2 / (t * a) * HubbardDoping.Spin.pairSum (cellSites cell X I) Ψ := by
  classical
  have hmeas : MeasurableSet {r : Label V | t < (r.2.card : ℝ)} :=
    measurable_snd (show MeasurableSet {B : Finset V | t < (B.card : ℝ)} from by trivial)
  obtain ⟨hint, heq⟩ := integral_one_cell cell X Ψ hΨ I (fun r => t < (r.2.card : ℝ)) hmeas
  refine ⟨hint, ?_⟩
  rw [heq, oneCell_integral_card_filter (cellSites cell X I) Ψ (fun ν : ℕ => t < (ν : ℝ))]
  exact hi_sector_le _ ht ha haA Ψ

lemma pairSum_mono {A B : Finset V} (h : A ⊆ B) (Ψ : Cfg V → ℂ) :
    HubbardDoping.Spin.pairSum A Ψ ≤ HubbardDoping.Spin.pairSum B Ψ := by
  have h0 : ∀ p q, 0 ≤ pairE p q Ψ := fun p q => Finset.sum_nonneg fun _ _ => by positivity
  unfold HubbardDoping.Spin.pairSum
  refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset_erase p h) fun q _ _ => h0 p q).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun p _ _ => Finset.sum_nonneg fun q _ => h0 p q

end Sector

end SquareTJ.Large31.Mean
