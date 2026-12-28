-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Model
public import WeakExchange.LeafLaw
public import WeakExchange.Excess
public import HubbardPlane.Flip.Defs
public import HubbardDoping.Spin.Algebra
import Mathlib

/-!
# Core definitions and non-vacuity witnesses for the 2D square-lattice t-J model (square-lattice t-J paper)

Re-exports the exact 2D definitions (`Dim.d2`) from `WeakExchange.Model` and `WeakExchange.LeafLaw`
and names the statements of the main claims. `Theorem_1_1`, `Corollary_1_2`,
`Theorems_1_1_and_1_3` and `Proposition_2_1` are definitions of statements, not proofs.

Proved here are three small checks only: the interval for `α` is not empty, the constants `a`,
`ρ_*`, `κ₂` are positive, and a singlet of two sites has the expected norm and singlet number.
-/

@[expose] public section
noncomputable section
namespace SquareTJ

open HubbardCoexistence HubbardFerro HubbardSurface HubbardDoping.Spin WeakExchange
open scoped BigOperators Matrix ComplexConjugate

/-- Lower bound for the 2D turning parameter `α` in Section 7.1 (`0.466 < α < α₂`). -/
def alphaMin2D : ℝ := 0.466

/-- Upper bound `α₂ = 0.875 / 1.875 = 7/15 ≈ 0.46667` imported from `[III]`
(`HubbardPlane.alpha2`), which is the rational lower bound strictly below the paper's
analytic endpoint `1 / (π - 1) ≈ 0.46694` and strictly above `alphaMin2D = 0.466`
(witnessed by `0.4665` in `nonvacuous_alpha2D`). -/
def alphaMax2D : ℝ := HubbardPlane.alpha2

/-- Statement of Theorem 1.1 (`thm:main`): affine ground-state energy density on `[0, (1 - ν) ρ_* J^{1/2}]`
for `d = 2` and every sufficiently small `J > 0`. -/
abbrev Theorem_1_1 : Prop := AffineLaw .d2

/-- Statement of Corollary 1.2 (`cor:limit`): attainment of the maximal linear endpoint `δ_J` and asymptotic
limits `μ_J J^{-1/2} → κ₂` and `δ_J J^{-1/2} → ρ_*` as `J → 0⁺`. -/
abbrev Corollary_1_2 : Prop := LimitingLaw .d2

/-- Statement of Theorems 1.1 and 1.3 (`thm:main`, `thm:space`), together with existence of the thermodynamic
limit at fixed exchange, under one common threshold `J_ν > 0`. -/
abbrev Theorems_1_1_and_1_3 : Prop := JointLaw .d2

/-- Statement of Proposition 2.1 (`prop:leaf2`): the 2D leaf energy lower bound (`LeafLaw .d2`). -/
abbrev Proposition_2_1 : Prop := LeafLaw .d2

/-! ### Concrete compiled non-vacuity witnesses -/

/-- Witness 1: the admissible 2D parameter window `(0.466, α₂)` is nonempty and satisfies
`1 - α < thetaVal .d2 = 0.534`. -/
theorem nonvacuous_alpha2D :
    ∃ α : ℝ, alphaMin2D < α ∧ α < alphaMax2D ∧ 1 - α < thetaVal .d2 := by
  refine ⟨0.4665, ?_, ?_, ?_⟩ <;>
    norm_num [alphaMin2D, alphaMax2D, HubbardPlane.alpha2, thetaVal]

/-- Witness 2: the 4 × 4 square torus is a valid even 2D torus with 16 sites, and all 2D
thermodynamic constants `a`, `ρ_*`, `κ₂` are strictly positive. -/
theorem nonvacuous_torus_and_constants_d2 :
    IsEvenTorusSize 4 ∧ torusSites .d2 4 = 16 ∧
    0 < exchangeDensity Dim.d2.toNat ∧
    0 < rhoStarConst .d2 ∧
    0 < kappaConst .d2 := by
  refine ⟨⟨by decide, ⟨2, rfl⟩⟩, by decide, ?_, ?_, ?_⟩
  · exact Sec1.exchangeDensity_pos .d2
  · exact Sec1.rhoStarConst_pos .d2
  · exact Sec1.kappaConst_pos .d2

/-- Witness 3: on a two-site cell `{0, 1} : Finset (Fin 2)`, the normalized singlet vector
`(|01⟩ - |10⟩) / √2` has squared norm `1` and singlet expectation `pairE 0 1 = 1`. -/
def twoSiteSinglet : Cfg (Fin 2) → ℂ := fun σ =>
  if σ 0 = 0 ∧ σ 1 = 1 then (1 / Real.sqrt 2 : ℝ)
  else if σ 0 = 1 ∧ σ 1 = 0 then -(1 / Real.sqrt 2 : ℝ)
  else 0

theorem nonvacuous_twoSiteSinglet :
    sqn twoSiteSinglet = 1 ∧ pairE (0 : Fin 2) 1 twoSiteSinglet = 1 := by
  have h2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcfg : ∀ σ : Cfg (Fin 2), σ = ![0, 0] ∨ σ = ![0, 1] ∨ σ = ![1, 0] ∨ σ = ![1, 1] := by
    intro σ
    have h0 : σ 0 = 0 ∨ σ 0 = 1 := by generalize σ 0 = x; fin_cases x <;> simp
    have h1 : σ 1 = 0 ∨ σ 1 = 1 := by generalize σ 1 = x; fin_cases x <;> simp
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  have huniv : (Finset.univ : Finset (Cfg (Fin 2))) =
      {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
    ext σ; simp [hcfg σ]
  have hne : (![0, 0] : Cfg (Fin 2)) ≠ ![0, 1] ∧ (![0, 0] : Cfg (Fin 2)) ≠ ![1, 0] ∧
      (![0, 0] : Cfg (Fin 2)) ≠ ![1, 1] ∧ (![0, 1] : Cfg (Fin 2)) ≠ ![1, 0] ∧
      (![0, 1] : Cfg (Fin 2)) ≠ ![1, 1] ∧ (![1, 0] : Cfg (Fin 2)) ≠ ![1, 1] := by decide
  constructor
  · unfold sqn
    rw [huniv]
    simp only [hne, not_false_eq_true, or_self, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_insert, Finset.sum_singleton, twoSiteSinglet,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    norm_num [h2]
  · unfold pairE
    rw [huniv]
    simp only [hne, not_false_eq_true, or_self, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_insert, Finset.sum_singleton, swapCfg, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, twoSiteSinglet,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    norm_num
    have h4 : (2 / Real.sqrt 2 : ℝ) ^ 2 = 2 := by rw [div_pow, h2]; norm_num
    have hpos : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hnorm : ‖((1 / Real.sqrt 2 : ℝ) : ℂ) + ((1 / Real.sqrt 2 : ℝ) : ℂ)‖ = 2 / Real.sqrt 2 := by
      rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      ring
    have hnorm2 : ‖-((1 / Real.sqrt 2 : ℝ) : ℂ) - ((1 / Real.sqrt 2 : ℝ) : ℂ)‖ = 2 / Real.sqrt 2 := by
      have : -((1 / Real.sqrt 2 : ℝ) : ℂ) - ((1 / Real.sqrt 2 : ℝ) : ℂ) =
          -(((1 / Real.sqrt 2 : ℝ) : ℂ) + ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by ring
      rw [this, norm_neg, hnorm]
    rw [show ((Real.sqrt 2)⁻¹ : ℂ) + ((Real.sqrt 2)⁻¹ : ℂ) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) + ((1 / Real.sqrt 2 : ℝ) : ℂ) by push_cast; ring,
      show -((Real.sqrt 2)⁻¹ : ℂ) - ((Real.sqrt 2)⁻¹ : ℂ) =
        -((1 / Real.sqrt 2 : ℝ) : ℂ) - ((1 / Real.sqrt 2 : ℝ) : ℂ) by push_cast; ring,
      hnorm, hnorm2, h4]
    norm_num

end SquareTJ
