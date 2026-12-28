-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardFerro.Defs
public import HubbardPlane.Limit.Defs
public import HubbardTexture.Limit.Defs
import all HubbardFerro.Typical.Section41Mid

/-! # Position-space versions of the comparison at the reference coefficients -/
@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardFerro
open scoped Matrix

/-- The one-particle density of a finite family of two-component columns. -/
def gramDensity {d N : ℕ} (Ω : Finset (Fin d → ℤ))
    (ψ : Fin N → (Fin d → ℤ) → Fin 2 → ℂ) :
    Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ :=
  Matrix.of fun ⟨x, a⟩ ⟨y, b⟩ => ∑ i : Fin N, ψ i x.1 a * star (ψ i y.1 b)

/-- Square lattice. The comparison uses the thresholded form with
0 < δ < 1/8, on columns supported on Ω and carried by the unit spinors. -/
theorem formQ_le_latQbar_d2 {N : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 8)
    (n₀ s₀ : ℕ) (Ω : Finset (Fin 2 → ℤ)) (χ : (Fin 2 → ℤ) → Fin 2 → ℂ)
    (ψ : Fin N → (Fin 2 → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ x, ∑ a : Fin 2, ‖χ x a‖ ^ 2 = 1)
    (h0 : ∀ i x, x ∉ Ω → ψ i x = 0)
    (hcarry : ∀ i x, rankOneProj (χ x) *ᵥ ψ i x = ψ i x) :
    formQ .d2 (thetaVal .d2) n₀ s₀ Ω χ (gramDensity Ω ψ) ≤
      ∑ i : Fin N, HubbardPlane.latQbar δ n₀ s₀ (fun x => rankOneProj (χ x)) (ψ i) :=
  HubbardFerro.Assembly.formQ_le_latQbar_d2 hδ hδ1 n₀ s₀ Ω χ ψ hχ h0 hcarry

/-- Cubic lattice. At the reference coefficient the two forms agree
on supported columns carried by the spinor projections. -/
theorem formQ_eq_latQbar_d3 {N : ℕ} (n₀ s₀ : ℕ)
    (Ω : Finset (Fin 3 → ℤ)) (χ : (Fin 3 → ℤ) → Fin 2 → ℂ)
    (ψ : Fin N → (Fin 3 → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ x ∈ Ω, ∑ a : Fin 2, ‖χ x a‖ ^ 2 = 1)
    (h0 : ∀ i x, x ∉ Ω → ψ i x = 0)
    (hcarry : ∀ i x, x ∈ Ω → rankOneProj (χ x) *ᵥ ψ i x = ψ i x) :
    formQ .d3 (thetaVal .d3) n₀ s₀ Ω χ (gramDensity Ω ψ) =
      ∑ i : Fin N, HubbardTexture.latQbar n₀ s₀
        (fun x => if x ∈ Ω then rankOneProj (χ x) else 0) (ψ i) :=
  HubbardFerro.Assembly.formQ_eq_latQbar_d3 n₀ s₀ Ω χ ψ hχ h0 hcarry

end WeakExchange
