-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointLayerRow
public import WeakExchange.Crude
import Mathlib

/-! # The physical layer energy as two texture energies and a sea energy -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesLayerEnergy {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]

def channelPair {I J W : Region d L} {κ : Type} [Fintype κ]
    (φ : Sites d L → ℝ) (T : Matrix ↥(layer I J) ↥Wᶜ ℂ) (ξ : Sites d L → Spinor)
    (F : κ → TJConf ↥W → Fock ↥Wᶜ) (x y : ↥(layer I J)) : ℝ :=
  ∑ a, ∑ i, ∑ Y, sq2 (modTexVec φ T ξ (F i a) Y y - modTexVec φ T ξ (F i a) Y x)

lemma sum_two_sides {A B : Type*} [Fintype A] [Fintype B] (s p : A → ℝ) (t q : B → ℝ) (c : ℝ) :
    (∑ a, ∑ b, (t b * p a + s a * q b + s a * t b * c)) =
      (∑ b, t b) * (∑ a, p a) + (∑ a, s a) * (∑ b, q b) +
      (∑ a, s a) * (∑ b, t b) * c := by
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]

set_option maxHeartbeats 1200000 in
theorem jointWaveFixed_layer_bond {I I' : Region d L} (hdisj : Disjoint I I')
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
    {x y : ↥(layer I I')} (hxy : x ≠ y) :
    let F := jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A g ξ
    ordCost (stdSign _) x.val y.val F + ordCost (stdSign _) y.val x.val F =
      nsqSide ψ₂ * channelPair φ T₁ ξ ψ₁ x y +
      nsqSide ψ₁ * channelPair φ' T₂ ξ ψ₂ x y +
      nsqSide ψ₁ * nsqSide ψ₂ * seaPairForm ψ γ₀ ξ x y := by
  intro F
  rw [ordCost_layerRow hdisj F x y,ordCost_layerRow hdisj F y x]
  simp only [← Finset.sum_add_distrib]
  refine Eq.trans ?_ (sum_two_sides
    (fun a => ∑ i, ‖ψ₁ i a‖^2)
    (fun a => ∑ i, ∑ Y, sq2 (modTexVec φ T₁ ξ (ψ₁ i a) Y y - modTexVec φ T₁ ξ (ψ₁ i a) Y x))
    (fun b => ∑ j, ‖ψ₂ j b‖^2)
    (fun b => ∑ j, ∑ Y, sq2 (modTexVec φ' T₂ ξ (ψ₂ j b) Y y - modTexVec φ' T₂ ξ (ψ₂ j b) Y x))
    (seaPairForm ψ γ₀ ξ x y))
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    joint_row_bond hdisj ψ₁ hs hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ hA hz hg
      (fun z h _ => hξ z h) a b hxy (hξ _ x.property) (hξ _ y.property)

/-- Sum a two-site quantity over unoriented bonds of the layer. -/
def layerPairs {I J : Region d L} (p : ↥(layer I J) → ↥(layer I J) → ℝ) : ℝ :=
  (∑ e ∈ bonds d L (layer I J), if h : e.1 ∈ layer I J ∧ e.2 ∈ layer I J then
    p ⟨e.1,h.1⟩ ⟨e.2,h.2⟩ else 0) / 2

lemma kinetic_layer_of_pairs {I J : Region d L} {κ : Type} [Fintype κ]
    (F : TJConf (Sites d L) → EuclideanSpace ℂ κ)
    (p q r : ↥(layer I J) → ↥(layer I J) → ℝ) (a b : ℝ)
    (he : ∀ x y : ↥(layer I J), x ≠ y →
      ordCost (stdSign _) x.val y.val F + ordCost (stdSign _) y.val x.val F =
        b * p x y + a * q x y + a * b * r x y) :
    kinetic d (layer I J) F = b * layerPairs p + a * layerPairs q + a * b * layerPairs r := by
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [← Crude.sum_bonds_ordCost_symm]
  unfold layerPairs
  have htwo (c z : ℝ) : 2 * (c * (z / 2)) = c*z := by ring
  simp only [mul_add,htwo]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he' => ?_
  have hm := Finset.mem_product.mp (Finset.mem_filter.mp he').1
  have hn := (Finset.mem_filter.mp he').2.ne
  simp only [dite_eq_left hm]
  exact he ⟨e.1,hm.1⟩ ⟨e.2,hm.2⟩ (fun h => hn (congrArg Subtype.val h))

theorem jointWaveFixed_layer_energy {I I' : Region d L} (hdisj : Disjoint I I')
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
    {ξ : Sites d L → Spinor} (hξ : ∀ z ∈ layer I I', sq2 (ξ z) = 1) :
    let F := jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A g ξ
    kinetic d (layer I I') F =
      nsqSide ψ₂ * layerPairs (channelPair φ T₁ ξ ψ₁) +
      nsqSide ψ₁ * layerPairs (channelPair φ' T₂ ξ ψ₂) +
      nsqSide ψ₁ * nsqSide ψ₂ * layerPairs (seaPairForm ψ γ₀ ξ) := by
  intro F
  exact kinetic_layer_of_pairs F _ _ _ _ _ fun _ _ hxy =>
    jointWaveFixed_layer_bond hdisj ψ₁ hs hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ hA hz hg hξ hxy

/-- Evaluate the third term of jointWaveFixed_layer_energy for the patched sea. -/
theorem layerPairs_sea {I J : Region d L} {ι : Type*} (K : Finset ι)
    {Γ : Matrix (Sites d L) (Sites d L) ℝ} (hΓ : IsRealProjKernel Γ)
    (ψ : Sites d L → ℝ) (θ : ι → Sites d L → ℝ) (c : ι → Sites d L → ℂ)
    (ξ : Sites d L → Spinor) (hξ : ∀ z ∈ layer I J, sq2 (ξ z) = 1) :
    let χ := fun k z => c k z • star (ξ z)
    layerPairs (seaPairForm ψ (seaGamma0 K Γ θ c (layer I J)) ξ) =
      layerPairs (I := I) (J := J) (fun x y => ∑ k ∈ K, ∑ z : Sites d L,
        sq2 ((Γ y.val z : ℂ) • seaModVec ψ θ χ k y.val -
          (Γ x.val z : ℂ) • seaModVec ψ θ χ k x.val)) := by
  intro χ
  refine congrArg layerPairs (funext fun x => funext fun y => ?_)
  exact sea_twoSite_energy_eq K hΓ ψ θ c ξ (layer I J) (x := x) (y := y)
    (hξ _ x.property) (hξ _ y.property)

end WeakExchange.JointState
