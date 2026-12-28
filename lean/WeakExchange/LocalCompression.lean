-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CellAlternative
public import WeakExchange.LabelTrace
import Mathlib

/-! # Trace-norm cost of deleting the high-energy component -/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails
open HubbardCoexistence HubbardFerro HubbardFerro.Holes HubbardSurface
open scoped Matrix

variable {d : Dim} {A Ω : Finset (Lattice d)}
  {ι : Type*} [Fintype ι] {χ : Lattice d → Fin 2 → ℂ}

/-- Restricted spin-orbital matrix of the columns after a scalar Fourier multiplier. -/
def localFactor (A : Finset (Lattice d)) (T : LatticeL2 d →L[ℂ] LatticeL2 d)
    (B : Matrix (↥Ω × Fin 2) ι ℂ) : Matrix (↥A × Fin 2) ι ℂ :=
  Matrix.of fun i j => T (column B (i.2,j)) i.1.val

lemma localFactor_sq (A : Finset (Lattice d)) (T : LatticeL2 d →L[ℂ] LatticeL2 d)
    (B : Matrix (↥Ω × Fin 2) ι ℂ) :
    matHSSq (localFactor A T B) = ∑ i, ∑ x ∈ A, ‖T (column B i) x‖ ^ 2 := by
  rw [Finset.sum_comm (t := A), ← Finset.sum_coe_sort A]
  simp only [matHSSq,localFactor,Matrix.of_apply,Fintype.sum_prod_type]

lemma localFactor_id (A : Finset (Lattice d)) (B : Matrix (↥Ω × Fin 2) ι ℂ) :
    matHS (localFactor A (ContinuousLinearMap.id ℂ _) B) = Real.sqrt (latTrace A (B * Bᴴ)) := by
  rw [matHS,localFactor_sq,latTrace_factor]
  rfl

omit [Fintype ι] in
lemma localFactor_sub (A : Finset (Lattice d)) (U T : LatticeL2 d →L[ℂ] LatticeL2 d)
    (B : Matrix (↥Ω × Fin 2) ι ℂ) :
    localFactor A (U-T) B = localFactor A U B - localFactor A T B := by
  ext i j
  rfl

lemma gram_loss {m : Type*} [Fintype m] [DecidableEq m] (F D : Matrix m ι ℂ) :
    matTraceNorm (F * Fᴴ - (F-D) * (F-D)ᴴ) ≤
      2 * matHS F * matHS D + matHS D ^ 2 := by
  have he : F * Fᴴ - (F-D) * (F-D)ᴴ = (D * Fᴴ + F * Dᴴ) - D * Dᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  rw [he,sub_eq_add_neg]
  refine (matTraceNorm_add_le _ _).trans ?_
  rw [WeakExchange.matTraceNorm_neg (D * Dᴴ)]
  refine (add_le_add ((matTraceNorm_add_le _ _).trans
    (add_le_add (matTraceNorm_mul_le_hs _ _) (matTraceNorm_mul_le_hs _ _)))
    (matTraceNorm_mul_le_hs _ _)).trans_eq ?_
  rw [WeakExchange.matHS_conjTranspose',WeakExchange.matHS_conjTranspose']
  ring

theorem remove_high {R μ C : ℝ} {n s : ℕ} (hR : 0 < R) (hC : 0 ≤ C)
    {T : LatticeL2 d →L[ℂ] LatticeL2 d} (ht : TailBound R C T)
    (B : Matrix (↥Ω × Fin 2) ι ℂ) (hg : IsAdmissibleGamma Ω χ (B * Bᴴ))
    (A : Finset (Lattice d)) :
    let I := ContinuousLinearMap.id ℂ (LatticeL2 d)
    let H := T.comp (posPartSqrtOp d R μ n s)
    let F := localFactor A I B
    let G := localFactor A (I-H) B
    let e := Real.sqrt ((C * 2 ^ (2*d.toNat+1)) ^ 2 * weightedDefect R μ n s A Ω χ (B * Bᴴ))
    matTraceNorm (F * Fᴴ - G * Gᴴ) ≤ 2 * Real.sqrt (latTrace A (B * Bᴴ)) * e + e^2 := by
  intro I H F G e
  have hh : matHS (localFactor A H B) ≤ e := by
    rw [matHS,localFactor_sq]
    exact Real.sqrt_le_sqrt (high_columns hR hC ht μ n s B hg A)
  unfold G
  rw [localFactor_sub]
  refine (gram_loss F (localFactor A H B)).trans ?_
  have hF : matHS F = Real.sqrt (latTrace A (B * Bᴴ)) := localFactor_id A B
  rw [hF]
  exact add_le_add (mul_le_mul_of_nonneg_left hh (by positivity))
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hh _)

end WeakExchange.Tails
