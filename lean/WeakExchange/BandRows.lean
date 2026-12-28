-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ReflectedCutoff
import Mathlib

/-! # Fourier rows and the cost of the transition band -/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails
open HubbardCoexistence HubbardFerro HubbardFerro.Holes MeasureTheory
open HubbardTexture (TorMom)
open scoped Matrix ComplexConjugate ENNReal

variable {d : Dim} {m : TorMom d.toNat → ℝ}
  {Ω : Finset (Lattice d)} {χ : Lattice d → Fin 2 → ℂ} {ι : Type*} [Fintype ι]

def realMultiplier (d : Dim) (m : TorMom d.toNat → ℝ) : LatticeL2 d →L[ℂ] LatticeL2 d :=
  scalarFourierMultiplier d (fun p => (m p : ℂ))

/-- Row Parseval, with the sign of the phase fixed by the lattice Fourier transform. -/
lemma row_product (hm : Continuous m) (x z : Lattice d) :
    HasSum (fun y : Lattice d => operatorKernel (realMultiplier d m) x y *
      star (operatorKernel (realMultiplier d m) z y))
      (∫ p, (UnitAddTorus.mFourier (x-z) p : ℂ) * ((m p ^ 2 : ℝ) : ℂ)) := by
  let g (w : Lattice d) : C(TorMom d.toNat, ℂ) :=
    ⟨fun p => UnitAddTorus.mFourier w p * (m p : ℂ),
      (UnitAddTorus.mFourier w).continuous.mul (Complex.continuous_ofReal.comp hm)⟩
  have hmem : MemLp (fun p => (m p : ℂ)) ∞ (TorusHaar d) :=
    memLp_top_torus_of_continuous (Complex.continuous_ofReal.comp hm)
  have he (w y : Lattice d) :
      UnitAddTorus.mFourierCoeff ((g w).toLp 2 (TorusHaar d) ℂ) y =
        operatorKernel (realMultiplier d m) w y := by
    rw [realMultiplier,operatorKernel_scalarFourierMultiplier d hmem]
    unfold UnitAddTorus.mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := TorusHaar d)
      (𝕜 := ℂ) (g w)] with p he
    rw [he]
    simp only [g,ContinuousMap.coe_mk,smul_eq_mul,show -(y-w) = -y+w by abel,
      UnitAddTorus.mFourier_add,mul_assoc]
  have hp := UnitAddTorus.hasSum_prod_mFourierCoeff
    ((g z).toLp 2 (TorusHaar d) ℂ) ((g x).toLp 2 (TorusHaar d) ℂ)
  simp_rw [he] at hp
  have hi : (∫ p, conj (((g z).toLp 2 (TorusHaar d) ℂ) p) *
      (((g x).toLp 2 (TorusHaar d) ℂ) p) ∂(TorusHaar d)) =
      ∫ p, (UnitAddTorus.mFourier (x-z) p : ℂ) * ((m p ^ 2 : ℝ) : ℂ) := by
    conv_rhs => rw [← torusHaar_eq_volume d]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := TorusHaar d) (𝕜 := ℂ) (g z),
      ContinuousMap.coeFn_toLp (p := 2) (μ := TorusHaar d) (𝕜 := ℂ) (g x)] with p hz hx
    rw [hz,hx]
    simp only [g,ContinuousMap.coe_mk,map_mul,Complex.conj_ofReal,← UnitAddTorus.mFourier_neg,
      show x-z = -z+x by abel,UnitAddTorus.mFourier_add,Complex.ofReal_pow]
    ring
  rw [← hi]
  exact hp.congr_fun fun y => by rw [Complex.star_def,mul_comm]

lemma row_parseval (hm : Continuous m) (x : Lattice d) :
    HasSum (fun y => ‖operatorKernel (realMultiplier d m) x y‖ ^ 2)
      (∫ p, m p ^ 2) := by
  have h := RCLike.hasSum_re ℂ (row_product hm x x)
  simpa only [RCLike.re_to_complex,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq,sub_self,UnitAddTorus.mFourier_zero,ContinuousMap.one_apply,
    one_mul,integral_complex_ofReal] using h

theorem band_HS (hm : Continuous m) (B : Matrix (↥Ω × Fin 2) ι ℂ)
    (hg : IsAdmissibleGamma Ω χ (B * Bᴴ)) (hχ : ∀ x ∈ Ω, ∑ i, ‖χ x i‖ ^ 2 = 1)
    (A : Finset (Lattice d)) :
    matHSSq (localFactor A (realMultiplier d m) B) ≤
      2 * (A.card:ℝ) * (∫ p, m p ^ 2) := by
  let T := realMultiplier d m
  have h (a : Fin 2) (x : Lattice d) :
      ∑ k, ‖T (column B (a,k)) x‖ ^ 2 ≤ ∫ p, m p ^ 2 := by
    simp_rw [op_column,smul_eq_mul]
    refine (column_le_free B hg hχ a (fun y => operatorKernel T x y.val)).trans ?_
    rw [Finset.sum_coe_sort Ω (fun y => ‖operatorKernel T x y‖ ^ 2)]
    have hs := row_parseval hm x
    exact (hs.summable.sum_le_tsum Ω (fun y _ => sq_nonneg _)).trans_eq hs.tsum_eq
  rw [localFactor_sq,Finset.sum_comm]
  simp_rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  refine (Finset.sum_le_sum fun x _ => add_le_add (h 0 x) (h 1 x)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

end WeakExchange.Tails
