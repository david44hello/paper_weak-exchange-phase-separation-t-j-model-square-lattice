-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointKinetic
public import WeakExchange.JointKinIntegral
import Mathlib

/-! # The kinetic identity for the same purified wave with varying labels -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory

local instance instDecidableEqSitesResolved {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Apply to the same purification as the complex reduced matrices. The
parameter space can include both discrete readings and coherent labels. -/
theorem Resolves.kinetic_terms {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {I I' : Region d L} (hdisj : Disjoint I I')
    {κ₁ κ₂ κ_A : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κ_A]
    (ψ₁ : Ω → κ₁ → TJConf ↥I → Fock ↥Iᶜ)
    (ψ₂ : Ω → κ₂ → TJConf ↥I' → Fock ↥I'ᶜ)
    (hsec₂ : ∀ ω, HasFixedHoleSector (ψ₂ ω))
    (T₁ : Ω → Matrix ↥(layer I I') ↥Iᶜ ℂ)
    (hT₁ : ∀ ω, (1 - T₁ ω * (T₁ ω)ᴴ).PosSemidef)
    (T₂ : Ω → Matrix ↥(layer I I') ↥I'ᶜ ℂ)
    (hT₂ : ∀ ω, (1 - T₂ ω * (T₂ ω)ᴴ).PosSemidef)
    (φ φ' ψ : Ω → Sites d L → ℝ)
    (hw : ∀ ω, ∀ z ∈ layer I I', (φ ω z) ^ 2 + (ψ ω z) ^ 2 + (φ' ω z) ^ 2 ≤ 1)
    (γ₀ : Ω → Matrix ↥(layer I I') ↥(layer I I') ℂ)
    (hγ₀ : ∀ ω, (γ₀ ω).PosSemidef) (h1γ₀ : ∀ ω, (1 - γ₀ ω).PosSemidef)
    (A_free : Ω → Region d L)
    (hA_sub : ∀ ω, A_free ω ⊆ layer I I')
    (hA_zero : ∀ ω, ∀ z ∈ A_free ω, φ ω z = 0 ∧ φ' ω z = 0 ∧ ψ ω z = 0)
    (η_free : ∀ ω, Cfg ↥(A_free ω) → EuclideanSpace ℂ κ_A)
    (hη_unit : ∀ ω, (∑ τ : Cfg ↥(A_free ω), ‖η_free ω τ‖ ^ 2) = 1)
    (ξ : Ω → Sites d L → Spinor)
    (hξ_unit : ∀ ω, ∀ z ∈ layer I I', sq2 (ξ ω z) = 1)
    (hsep : ∀ x ∈ I, ∀ y ∈ I', ¬(torusGraph d.toNat L).Adj x y)
    (hp : ∀ ω, Pinned (φ ω) (T₁ ω)) (hp' : ∀ ω, Pinned (φ' ω) (T₂ ω))
    {κ : Type} [Fintype κ] {Ξ : TJConf (Sites d L) → EuclideanSpace ℂ κ}
    (hr : Resolves μ (fun ω => jointWaveFixed hdisj (ψ₁ ω) (ψ₂ ω) (hT₁ ω) (hT₂ ω)
      (φ ω) (φ' ω) (ψ ω) (hw ω) (hγ₀ ω) (h1γ₀ ω) (A_free ω) (η_free ω) (ξ ω)) Ξ) :
    let K := fun ω =>
      nsqSide (ψ₂ ω) * (layerPairs (channelPair (φ ω) (T₁ ω) (ξ ω) (ψ₁ ω)) +
        boundarySum (ψ₁ ω) (ξ ω)) +
      nsqSide (ψ₁ ω) * (layerPairs (channelPair (φ' ω) (T₂ ω) (ξ ω) (ψ₂ ω)) +
        boundarySum (ψ₂ ω) (ξ ω)) +
      nsqSide (ψ₁ ω) * nsqSide (ψ₂ ω) * layerPairs (seaPairForm (ψ ω) (γ₀ ω) (ξ ω))
    Integrable K μ ∧
      kinetic d Finset.univ Ξ - kinetic d I Ξ - kinetic d I' Ξ = ∫ ω, K ω ∂μ := by
  intro K
  let F := fun ω => jointWaveFixed hdisj (ψ₁ ω) (ψ₂ ω) (hT₁ ω) (hT₂ ω)
      (φ ω) (φ' ω) (ψ ω) (hw ω) (hγ₀ ω) (h1γ₀ ω) (A_free ω) (η_free ω) (ξ ω)
  have he : (fun ω => kinetic d Finset.univ (F ω) - kinetic d I (F ω) - kinetic d I' (F ω)) = K :=
    funext fun ω => jointWaveFixed_kinetic hdisj (ψ₁ ω) (hsec₂ ω) (hT₁ ω) (hT₂ ω)
      (φ ω) (φ' ω) (ψ ω) (hw ω) (hγ₀ ω) (h1γ₀ ω) (hA_sub ω) (hA_zero ω) (hη_unit ω)
      (hξ_unit ω) hsep (hp ω) (hp' ω)
  rw [← he]
  exact ⟨((hr.integrable_kinetic Finset.univ).sub (hr.integrable_kinetic I)).sub
    (hr.integrable_kinetic I'),hr.kinetic_excess I I'⟩

end WeakExchange.JointState
