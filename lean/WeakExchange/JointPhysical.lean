-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointCrossSplit
public import WeakExchange.JointBoundaryMode
public import WeakExchange.JointLayerRow
import Mathlib

/-! # The physical boundary energy of the fixed-label joint wave -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesPhysical {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]

lemma sum_cross_first {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (w : D → ℝ) (hw : ∑ k, w k = 1) (u : A → C → ℝ) (p : B → ℝ) :
    (∑ a, ∑ i, ∑ j, ∑ k, w k * u a j * p i) =
      (∑ a, ∑ j, u a j) * ∑ i, p i := by
  simp only [← Finset.sum_mul,hw,one_mul,← Finset.mul_sum]

lemma sum_cross_second {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (w : D → ℝ) (hw : ∑ k, w k = 1) (u : A → B → ℝ) (p : C → ℝ) :
    (∑ a, ∑ i, ∑ j, ∑ k, w k * u a i * p j) =
      (∑ a, ∑ i, u a i) * ∑ j, p j := by
  simp only [← Finset.sum_mul,hw,one_mul,← Finset.mul_sum]

set_option maxHeartbeats 1500000 in
theorem joint_boundary_first {I I' : Region d L} (hdisj : Disjoint I I')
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
    (x : ↥I) (y : ↥(layer I I')) (hy : y.val ∉ A) (z : ↥Iᶜ) (t : ℂ)
    (hrow : ∀ j, layerDefectIso hT₁ hT₂ φ φ' ψ hw (Sum.inl y) j =
      if j = Sum.inl (Sum.inl z) then t else 0) :
    let F := jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A g ξ
    ordCost (stdSign _) x.val y.val F + ordCost (stdSign _) y.val x.val F =
      nsqSide ψ₂ * ∑ i, crossCost (ξ y.val) t x z (ψ₁ i) := by
  intro F
  let mix := seaInput hγ₀ h1γ₀
  let V := layerDefectIso hT₁ hT₂ φ φ' ψ hw
  have hV := layerDefectIso_isometry hT₁ hT₂ φ φ' ψ hw
  have hw' := sea_spec mix
  rw [physical_first hdisj F x y]
  refine Eq.trans ?_ (sum_cross_first (seaWeight mix) hw'.2.1
    (fun b j => ‖ψ₂ j b‖^2) (fun i => crossCost (ξ y.val) t x z (ψ₁ i)))
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_jointAuxIdx]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun S _ => ?_
  let U := fun a => secondQuant V (layerInput ψ₁ ψ₂ a b mix i j S)
  have hU : ∀ a, Avoids A (U a) :=
    fun _ _ hX Z => unwrapWedge_eq_zero_of_mem_free hT₁ hT₂ hw hz _ hX Z
  have hmat := matches_first hV (hw'.2.2.2.1 S) x (holes b).card (ψ₁ i) (ψ₂ j b) hrow
  refine Eq.trans ?_ (trace_rowBond hA hξ hg (hw'.1 S) hU hy hmat)
  refine Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun k _ => ?_
  refine congrArg (rowBond _ x y) (funext fun a => ?_)
  unfold F
  rw [joint_layerRow hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ hA hz g ξ a b]
  rfl

set_option maxHeartbeats 1500000 in
theorem joint_boundary_second {I I' : Region d L} (hdisj : Disjoint I I')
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
    (x : ↥I') (y : ↥(layer I I')) (hy : y.val ∉ A) (z : ↥I'ᶜ) (t : ℂ)
    (hrow : ∀ j, layerDefectIso hT₁ hT₂ φ φ' ψ hw (Sum.inl y) j =
      if j = Sum.inl (Sum.inr z) then t else 0) :
    let F := jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A g ξ
    ordCost (stdSign _) x.val y.val F + ordCost (stdSign _) y.val x.val F =
      nsqSide ψ₁ * ∑ j, crossCost (ξ y.val) t x z (ψ₂ j) := by
  intro F
  let mix := seaInput hγ₀ h1γ₀
  let V := layerDefectIso hT₁ hT₂ φ φ' ψ hw
  have hV := layerDefectIso_isometry hT₁ hT₂ φ φ' ψ hw
  have hw' := sea_spec mix
  rw [physical_second hdisj F x y]
  refine Eq.trans ?_ (sum_cross_second (seaWeight mix) hw'.2.1
    (fun a i => ‖ψ₁ i a‖^2) (fun j => crossCost (ξ y.val) t x z (ψ₂ j)))
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_jointAuxIdx]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun S _ => ?_
  let U := fun b => secondQuant V (layerInput ψ₁ ψ₂ a b mix i j S)
  have hU : ∀ b, Avoids A (U b) :=
    fun _ _ hX Z => unwrapWedge_eq_zero_of_mem_free hT₁ hT₂ hw hz _ hX Z
  have hmat := matches_second hV (hw'.2.2.2.1 S) x (ψ₁ i a) (ψ₂ j) hrow
  refine Eq.trans ?_ (trace_rowBond hA hξ hg (hw'.1 S) hU hy hmat)
  refine Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun k _ => ?_
  refine congrArg (rowBond _ x y) (funext fun b => ?_)
  unfold F
  rw [joint_layerRow hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ hA hz g ξ a b]
  rfl

end WeakExchange.JointState
