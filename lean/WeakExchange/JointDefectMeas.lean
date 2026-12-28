-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointStateFermion
import Mathlib

/-! # The defect isometry varies measurably

The explicit diagonalization in the positive square root gives the same
matrix as the continuous functional calculus even at repeated eigenvalues.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

variable {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [DecidableEq α] [Fintype β]

lemma hermSqrt_eq_cfc {B : Matrix α α ℂ} (hB : B.PosSemidef) :
    hermSqrt hB = CFC.sqrt B := by
  have hp : (hermSqrt hB).PosSemidef := by
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    apply Matrix.PosSemidef.diagonal
    intro i
    exact Complex.nonneg_iff.mpr ⟨by simp,by simp⟩
  have h := hermSqrt_conjTranspose_mul_self hB
  rw [(hermSqrt_isHermitian hB).eq] at h
  exact (CFC.sqrt_unique h hp.nonneg).symm

theorem measurable_hermSqrt {B : Ω → Matrix α α ℂ}
    (hB : ∀ ω, (B ω).PosSemidef) (hm : ∀ i j, Measurable fun ω => B ω i j) (i j : α) :
    Measurable fun ω => hermSqrt (hB ω) i j := by
  let X := {a : α → α → ℂ // (Matrix.of a).PosSemidef}
  let f : X → Matrix α α ℂ := fun a => Matrix.of a.val
  have hf : Continuous f := continuous_subtype_val.matrixOf
  have hc : Continuous (fun a : X => CFC.sqrt (f a)) :=
    CFC.continuousOn_sqrt.comp_continuous hf (fun a => a.property.nonneg)
  have h : Measurable (fun ω => (⟨fun i j => B ω i j,hB ω⟩ : X)) :=
    (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => hm i j).subtype_mk
  simp_rw [hermSqrt_eq_cfc]
  exact (hc.matrix_elem i j).measurable.comp h

theorem measurable_defectIsometry {A : Ω → Matrix β α ℂ}
    (h : ∀ ω, (1 - (A ω)ᴴ * A ω).PosSemidef) (hm : ∀ i j, Measurable fun ω => A ω i j)
    (i : β ⊕ α) (j : α) : Measurable fun ω => defectIsometry (h ω) i j := by
  cases i with
  | inl i => exact hm i j
  | inr i =>
    apply measurable_hermSqrt h _ i j
    intro a b
    simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def]
    exact measurable_const.sub (Finset.measurable_sum _ fun c _ =>
      (Complex.continuous_conj.measurable.comp (hm c a)).mul (hm c b))

end WeakExchange.JointState
