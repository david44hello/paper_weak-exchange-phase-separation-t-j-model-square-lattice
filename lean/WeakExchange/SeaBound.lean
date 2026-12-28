-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ConstantSpin
import Mathlib

/-! # Trace norm of a compressed signed momentum multiplier -/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails
open HubbardCoexistence HubbardFerro HubbardFerro.Holes MeasureTheory Filter
open HubbardTexture (TorMom)
open scoped Matrix ComplexConjugate

variable {d : Dim} {ξ : Fin 2 → ℂ} {m m' : TorMom d.toNat → ℝ}

def planeSpin (A : Finset (Lattice d)) (ξ : Fin 2 → ℂ) (p : TorMom d.toNat) :
    Matrix (↥A × Fin 2) Unit ℂ :=
  Matrix.of fun i _ => UnitAddTorus.mFourier i.1.val p * ξ i.2

lemma planeSpin_sq (A : Finset (Lattice d)) (hq : ∑ i, ‖ξ i‖^2 = 1) (p : TorMom d.toNat) :
    matHSSq (planeSpin A ξ p) = (A.card:ℝ) := by
  simp [matHSSq,planeSpin,Fintype.sum_prod_type,norm_mFourier_apply,hq]

lemma planeSpin_gram (A : Finset (Lattice d)) (ξ : Fin 2 → ℂ) (p : TorMom d.toNat)
    (i j : ↥A × Fin 2) :
    (planeSpin A ξ p * (planeSpin A ξ p)ᴴ) i j =
      UnitAddTorus.mFourier (i.1.val-j.1.val) p * rankOneProj ξ i.2 j.2 := by
  simp only [Matrix.mul_apply,Fintype.sum_unique,Matrix.conjTranspose_apply,
    planeSpin,Matrix.of_apply,star_mul',rankOneProj,sub_eq_add_neg,UnitAddTorus.mFourier_add,
    Complex.star_def,UnitAddTorus.mFourier_neg]
  ring

lemma integrable_fourier_mul (hm : Integrable m) (z : Lattice d) :
    Integrable (fun p => UnitAddTorus.mFourier z p * (m p:ℂ)) := by
  refine hm.norm.mono' ((UnitAddTorus.mFourier z).continuous.aestronglyMeasurable.mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hm.aestronglyMeasurable))
    (Eventually.of_forall fun p => ?_)
  rw [norm_mul,norm_mFourier_apply,one_mul,Complex.norm_real]

lemma sea_sub (A : Finset (Lattice d)) (ξ : Fin 2 → ℂ) (hm : Integrable m)
    (hm' : Integrable m') :
    sea A m ξ - sea A m' ξ = sea A (fun p => m p - m' p) ξ := by
  ext i j
  simp only [sea, Matrix.sub_apply,Matrix.of_apply,Complex.ofReal_sub,mul_sub]
  rw [integral_sub (integrable_fourier_mul hm _) (integrable_fourier_mul hm' _),sub_mul]

theorem trace_sea (A : Finset (Lattice d)) (hq : ∑ i, ‖ξ i‖^2 = 1) (hm : Integrable m) :
    matTraceNorm (sea A m ξ) ≤ (A.card:ℝ) * ∫ p, |m p| := by
  let F := fun p => (m p) • (planeSpin A ξ p * (planeSpin A ξ p)ᴴ)
  have he (p : TorMom d.toNat) (i j : ↥A × Fin 2) :
      F p i j = UnitAddTorus.mFourier (i.1.val-j.1.val) p * (m p:ℂ) * rankOneProj ξ i.2 j.2 := by
    simp only [F,Matrix.smul_apply,planeSpin_gram,Complex.real_smul]
    ring
  have hi (i j : ↥A × Fin 2) : Integrable (fun p => F p i j) := by
    simp_rw [he]
    exact (integrable_fourier_mul hm _).mul_const _
  have hf : sea A m ξ = matrixIntegral volume F := by
    ext i j
    simp only [matrixIntegral,Matrix.of_apply,he,sea,integral_mul_const]
  rw [hf, ← integral_const_mul]
  refine (matTraceNorm_matrixIntegral_le hi).trans (integral_mono
    (integrable_matTraceNorm_of_entries hi) (hm.abs.const_mul _) fun p => ?_)
  dsimp only [F]
  rw [matTraceNorm_real_smul,mul_comm (A.card:ℝ)]
  exact mul_le_mul_of_nonneg_left ((gram_trace_le _).trans_eq (planeSpin_sq A hq p))
    (abs_nonneg _)

theorem trace_sea_sub (A : Finset (Lattice d)) (hq : ∑ i, ‖ξ i‖^2 = 1)
    (hm : Integrable m) (hm' : Integrable m') :
    matTraceNorm (sea A m ξ - sea A m' ξ) ≤ (A.card:ℝ) * ∫ p, |m p - m' p| := by
  rw [sea_sub A ξ hm hm']
  exact trace_sea A hq (hm.sub hm')

end WeakExchange.Tails
