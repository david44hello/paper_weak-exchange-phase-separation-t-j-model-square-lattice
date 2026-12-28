-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointPhysical
public import WeakExchange.JointLayerEnergy
import Mathlib

/-! # The three contributions to the kinetic energy outside the two retained regions -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesKinetic {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]

def boundarySum {W : Region d L} {κ : Type} [Fintype κ]
    (u : κ → TJConf ↥W → Fock ↥Wᶜ) (ξ : Sites d L → Spinor) : ℝ :=
  ∑ e ∈ boundary d L W, if he : e.1 ∈ W ∧ e.2 ∈ Wᶜ then
    boundaryEdgeCost u ξ e.1 e.2 he.1 he.2 else 0

/-- On the outer endpoints of the boundary of W the cutoff is one
and the corresponding transfer row is the original site evaluation. -/
def Pinned {I J W : Region d L} (φ : Sites d L → ℝ)
    (T : Matrix ↥(layer I J) ↥Wᶜ ℂ) : Prop :=
  ∀ e ∈ boundary d L W, ∀ h : e.2 ∈ layer I J, φ e.2 = 1 ∧
    ∀ z : ↥Wᶜ, T ⟨e.2,h⟩ z = if z.val = e.2 then 1 else 0

set_option maxHeartbeats 800000 in
theorem boundary_sum_first {I I' : Region d L} (hdisj : Disjoint I I')
    {κ₁ κ₂ κ_A : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κ_A]
    (ψ₁ : κ₁ → TJConf ↥I → Fock ↥Iᶜ)
    (ψ₂ : κ₂ → TJConf ↥I' → Fock ↥I'ᶜ)
    {T₁ : Matrix ↥(layer I I') ↥Iᶜ ℂ} (hT₁ : (1 - T₁ * T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer I I') ↥I'ᶜ ℂ} (hT₂ : (1 - T₂ * T₂ᴴ).PosSemidef)
    (φ φ' ψ : Sites d L → ℝ)
    (hw : ∀ z ∈ layer I I', (φ z) ^ 2 + (ψ z) ^ 2 + (φ' z) ^ 2 ≤ 1)
    {γ₀ : Matrix ↥(layer I I') ↥(layer I I') ℂ}
    (hγ₀ : γ₀.PosSemidef) (h1γ₀ : (1 - γ₀).PosSemidef)
    {A : Region d L} (hA : A ⊆ layer I I')
    (hz : ∀ z ∈ A, φ z = 0 ∧ φ' z = 0 ∧ ψ z = 0)
    {g : Cfg ↥A → EuclideanSpace ℂ κ_A} (hg : (∑ τ, ‖g τ‖^2) = 1)
    {ξ : Sites d L → Spinor} (hξ : ∀ z ∈ layer I I', z ∉ A → sq2 (ξ z) = 1)
    (hsep : ∀ x ∈ I, ∀ y ∈ I', ¬(torusGraph d.toNat L).Adj x y)
    (hp : Pinned φ T₁) :
    let F := jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A g ξ
    (∑ e ∈ boundary d L I, (ordCost (stdSign _) e.1 e.2 F + ordCost (stdSign _) e.2 e.1 F)) =
      nsqSide ψ₂ * boundarySum ψ₁ ξ := by
  intro F
  rw [boundarySum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hm := Finset.mem_product.mp (Finset.mem_filter.mp he).1
  have hL := boundary_snd_mem_layer_left hsep he
  let y : ↥(layer I I') := ⟨e.2,hL⟩
  let z : ↥Iᶜ := ⟨e.2,hm.2⟩
  obtain ⟨hφ,hT⟩ := hp e he hL
  have hy : e.2 ∉ A := by
    intro h
    obtain ⟨h₁,h₂,_⟩ := hz _ h
    linarith
  have hp' : φ' e.2 = 0 := by nlinarith [hw _ hL,sq_nonneg (ψ e.2)]
  have hψ : ψ e.2 = 0 := by nlinarith [hw _ hL,sq_nonneg (φ' e.2)]
  rw [dite_eq_left hm,boundaryEdgeCost_eq _ _ _ _ (hξ _ hL hy)]
  refine joint_boundary_first hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ hA hz hg hξ
    ⟨e.1,hm.1⟩ y hy z 1 ?_
  rintro ((a|a)|a) <;> simp [y,z,hφ,hp',hψ,hT,Subtype.ext_iff]

set_option maxHeartbeats 800000 in
theorem boundary_sum_second {I I' : Region d L} (hdisj : Disjoint I I')
    {κ₁ κ₂ κ_A : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κ_A]
    (ψ₁ : κ₁ → TJConf ↥I → Fock ↥Iᶜ)
    (ψ₂ : κ₂ → TJConf ↥I' → Fock ↥I'ᶜ)
    {T₁ : Matrix ↥(layer I I') ↥Iᶜ ℂ} (hT₁ : (1 - T₁ * T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer I I') ↥I'ᶜ ℂ} (hT₂ : (1 - T₂ * T₂ᴴ).PosSemidef)
    (φ φ' ψ : Sites d L → ℝ)
    (hw : ∀ z ∈ layer I I', (φ z) ^ 2 + (ψ z) ^ 2 + (φ' z) ^ 2 ≤ 1)
    {γ₀ : Matrix ↥(layer I I') ↥(layer I I') ℂ}
    (hγ₀ : γ₀.PosSemidef) (h1γ₀ : (1 - γ₀).PosSemidef)
    {A : Region d L} (hA : A ⊆ layer I I')
    (hz : ∀ z ∈ A, φ z = 0 ∧ φ' z = 0 ∧ ψ z = 0)
    {g : Cfg ↥A → EuclideanSpace ℂ κ_A} (hg : (∑ τ, ‖g τ‖^2) = 1)
    {ξ : Sites d L → Spinor} (hξ : ∀ z ∈ layer I I', z ∉ A → sq2 (ξ z) = 1)
    (hsep : ∀ x ∈ I, ∀ y ∈ I', ¬(torusGraph d.toNat L).Adj x y)
    (hp : Pinned φ' T₂) :
    let F := jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A g ξ
    (∑ e ∈ boundary d L I', (ordCost (stdSign _) e.1 e.2 F + ordCost (stdSign _) e.2 e.1 F)) =
      nsqSide ψ₁ * boundarySum ψ₂ ξ := by
  intro F
  rw [boundarySum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hm := Finset.mem_product.mp (Finset.mem_filter.mp he).1
  have hL := boundary_snd_mem_layer_right hsep he
  let y : ↥(layer I I') := ⟨e.2,hL⟩
  let z : ↥I'ᶜ := ⟨e.2,hm.2⟩
  obtain ⟨hφ,hT⟩ := hp e he hL
  have hy : e.2 ∉ A := by
    intro h
    obtain ⟨h₁,h₂,_⟩ := hz _ h
    linarith
  have hp' : φ e.2 = 0 := by nlinarith [hw _ hL,sq_nonneg (ψ e.2)]
  have hψ : ψ e.2 = 0 := by nlinarith [hw _ hL,sq_nonneg (φ e.2)]
  rw [dite_eq_left hm,boundaryEdgeCost_eq _ _ _ _ (hξ _ hL hy)]
  refine joint_boundary_second hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ hA hz hg hξ
    ⟨e.1,hm.1⟩ y hy z 1 ?_
  rintro ((a|a)|a) <;> simp [y,z,hφ,hp',hψ,hT,Subtype.ext_iff]

/-- At fixed labels the same joint wave has the two physical channel
energies (each including its interface) and the sea contribution. -/
theorem jointWaveFixed_kinetic {I I' : Region d L} (hdisj : Disjoint I I')
    {κ₁ κ₂ κ_A : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κ_A]
    (ψ₁ : κ₁ → TJConf ↥I → Fock ↥Iᶜ)
    {ψ₂ : κ₂ → TJConf ↥I' → Fock ↥I'ᶜ} (hs : HasFixedHoleSector ψ₂)
    {T₁ : Matrix ↥(layer I I') ↥Iᶜ ℂ} (hT₁ : (1 - T₁ * T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer I I') ↥I'ᶜ ℂ} (hT₂ : (1 - T₂ * T₂ᴴ).PosSemidef)
    (φ φ' ψ : Sites d L → ℝ)
    (hw : ∀ z ∈ layer I I', (φ z) ^ 2 + (ψ z) ^ 2 + (φ' z) ^ 2 ≤ 1)
    {γ₀ : Matrix ↥(layer I I') ↥(layer I I') ℂ}
    (hγ₀ : γ₀.PosSemidef) (h1γ₀ : (1 - γ₀).PosSemidef)
    {A : Region d L} (hA : A ⊆ layer I I')
    (hz : ∀ z ∈ A, φ z = 0 ∧ φ' z = 0 ∧ ψ z = 0)
    {g : Cfg ↥A → EuclideanSpace ℂ κ_A} (hg : (∑ τ, ‖g τ‖^2) = 1)
    {ξ : Sites d L → Spinor} (hξ : ∀ z ∈ layer I I', sq2 (ξ z) = 1)
    (hsep : ∀ x ∈ I, ∀ y ∈ I', ¬(torusGraph d.toNat L).Adj x y)
    (hp : Pinned φ T₁) (hp' : Pinned φ' T₂) :
    let F := jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A g ξ
    kinetic d Finset.univ F - kinetic d I F - kinetic d I' F =
      nsqSide ψ₂ * (layerPairs (channelPair φ T₁ ξ ψ₁) + boundarySum ψ₁ ξ) +
      nsqSide ψ₁ * (layerPairs (channelPair φ' T₂ ξ ψ₂) + boundarySum ψ₂ ξ) +
      nsqSide ψ₁ * nsqSide ψ₂ * layerPairs (seaPairForm ψ γ₀ ξ) := by
  intro F
  have hξ' := fun z (h : z ∈ layer I I') (_ : z ∉ A) => hξ z h
  rw [kinetic_compl_eq_layer_add_boundaries hdisj hsep]
  have he := jointWaveFixed_layer_energy hdisj ψ₁ hs hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ hA hz hg hξ
  have h₁ := boundary_sum_first hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ hA hz hg hξ' hsep hp
  have h₂ := boundary_sum_second hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ hA hz hg hξ' hsep hp'
  unfold F
  rw [he,h₁,h₂]
  ring

end WeakExchange.JointState
