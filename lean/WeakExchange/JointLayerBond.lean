-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHopping
import Mathlib

/-! # Hopping form of the actual three-channel layer density -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexOrder

local instance instDecidableEqSitesBond {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]

set_option maxHeartbeats 700000 in

/-- At fixed interior configurations, the matrix obtained from the
exterior powers and the Slater mixture has the three prescribed hopping
contributions. The spinors need only be normalized at the two endpoints. -/
theorem layer_hop_slice {I I' : Region d L}
    {κ₁ κ₂ : Type} [Fintype κ₁] [Fintype κ₂]
    (ψ₁ : κ₁ → TJConf ↥I → Fock ↥Iᶜ)
    {ψ₂ : κ₂ → TJConf ↥I' → Fock ↥I'ᶜ} (hsec₂ : HasFixedHoleSector ψ₂)
    {T₁ : Matrix ↥(layer I I') ↥Iᶜ ℂ} (hT₁ : (1 - T₁ * T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer I I') ↥I'ᶜ ℂ} (hT₂ : (1 - T₂ * T₂ᴴ).PosSemidef)
    (φ φ' ψ : Sites d L → ℝ)
    (hw : ∀ z ∈ layer I I', (φ z) ^ 2 + (ψ z) ^ 2 + (φ' z) ^ 2 ≤ 1)
    {γ₀ : Matrix ↥(layer I I') ↥(layer I I') ℂ}
    (hγ₀ : γ₀.PosSemidef) (h1γ₀ : (1 - γ₀).PosSemidef)
    (η₁ : TJConf ↥I) (η₂ : TJConf ↥I')
    (ξ : Sites d L → Spinor) (x y : ↥(layer I I'))
    (hx : sq2 (ξ x.val) = 1) (hy : sq2 (ξ y.val) = 1) :
    let mix := seaInput hγ₀ h1γ₀
    let wS := seaWeight mix
    let FS := seaDet mix
    let V_ℒ := layerDefectIso hT₁ hT₂ φ φ' ψ hw
    let a := ∑ i, ‖ψ₁ i η₁‖^2
    let b := ∑ i, ‖ψ₂ i η₂‖^2
    let D := fun u w : ↥(layer I I') => (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
      (wS S : ℂ) *
        ⟪annihilate (Sum.inl w)
            (secondQuant V_ℒ
              (fockWedge
                (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                (FS S))),
          annihilate (Sum.inl u)
            (secondQuant V_ℒ
              (fockWedge
                (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                (FS S)))⟫_ℂ)
    hopForm (fun z => ξ z.val) x y D =
      b * (∑ i, ∑ Y, sq2 (modTexVec φ T₁ ξ (ψ₁ i η₁) Y y - modTexVec φ T₁ ξ (ψ₁ i η₁) Y x)) +
      a * (∑ i, ∑ Y, sq2 (modTexVec φ' T₂ ξ (ψ₂ i η₂) Y y - modTexVec φ' T₂ ξ (ψ₂ i η₂) Y x)) +
      a*b * seaPairForm ψ γ₀ ξ x y := by
  intro mix wS FS V_ℒ a b D
  refine Eq.trans ?_ (hop_three_channels φ φ' ψ T₁ T₂ (fun i => ψ₁ i η₁)
    (fun i => ψ₂ i η₂) γ₀ ξ x y hx hy a b)
  refine congrArg (hopForm (fun z : ↥(layer I I') => ξ z.val) x y) ?_
  exact funext fun u => funext fun w =>
    layerOneRDM_slice ψ₁ hsec₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ η₁ η₂ u w

end WeakExchange.JointState
