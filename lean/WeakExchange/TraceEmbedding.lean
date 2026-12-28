-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.LocalCompression
import Mathlib

/-! # Extending a finite matrix by zero along an injection -/

@[expose] public section
noncomputable section
namespace WeakExchange.Period
open HubbardFerro.Holes
open scoped Matrix ComplexOrder

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem traceNorm_embed (X : Matrix n m ℂ) (hX : Xᴴ * X = 1) (A : Matrix m m ℂ) :
    matTraceNorm (X * A * Xᴴ) ≤ matTraceNorm A := by
  obtain ⟨U,hu,_,he⟩ := exists_polar_contraction' (X * A * Xᴴ)
  have hp : (1-X*Xᴴ).PosSemidef := by
    have he' : (1-X*Xᴴ) * (1-X*Xᴴ)ᴴ = 1-X*Xᴴ := by
      rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
        Matrix.mul_one,Matrix.mul_assoc X Xᴴ (X*Xᴴ),← Matrix.mul_assoc Xᴴ X Xᴴ,hX,
        Matrix.one_mul,sub_self,sub_zero]
    have hh := Matrix.posSemidef_self_mul_conjTranspose (1-X*Xᴴ)
    rwa [he'] at hh
  let V := Xᴴ * U * X
  have hv : (1 - V * Vᴴ).PosSemidef := by
    have ha := hu.mul_mul_conjTranspose_same Xᴴ
    have hb := hp.mul_mul_conjTranspose_same (Xᴴ*U)
    have hd : 1 - V * Vᴴ =
        Xᴴ * (1 - U * Uᴴ) * Xᴴᴴ + (Xᴴ*U) * (1-X*Xᴴ) * (Xᴴ*U)ᴴ := by
      simp only [V,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_sub,
        Matrix.sub_mul,Matrix.mul_one,Matrix.mul_assoc,hX]
      abel
    rw [hd]
    exact ha.add hb
  have hi : (U * (X * A * Xᴴ)).trace = (V * A).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ Xᴴ]
    simp only [V,Matrix.mul_assoc]
  rw [← he,hi]
  exact re_trace_mul_le_matTraceNorm' _ _ hv

def injectMatrix (f : m → n) : Matrix n m ℂ :=
  Matrix.of fun i j => if f j = i then 1 else 0

omit [Fintype m] in
lemma injectMatrix_isometry {f : m → n} (hf : Function.Injective f) :
    (injectMatrix f)ᴴ * injectMatrix f = 1 := by
  ext i j
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,injectMatrix,Matrix.one_apply,
    apply_ite star,hf.eq_iff,eq_comm]

omit [Fintype n] in
lemma injectMatrix_entry {f : m → n} (hf : Function.Injective f) (A : Matrix m m ℂ)
    (i j : m) : (injectMatrix f * A * (injectMatrix f)ᴴ) (f i) (f j) = A i j := by
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,injectMatrix,apply_ite star,ite_mul,
    mul_ite,hf.eq_iff]

omit [Fintype n] [DecidableEq m] in
lemma injectMatrix_zero {f : m → n} (A : Matrix m m ℂ) (i j : n)
    (h : i ∉ Set.range f ∨ j ∉ Set.range f) :
    (injectMatrix f * A * (injectMatrix f)ᴴ) i j = 0 := by
  rcases h with h|h <;> simp only [Set.mem_range,not_exists] at h <;>
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,injectMatrix,h]

end WeakExchange.Period
