-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointPhase
public import HubbardTexture.Angle.Parts
import Mathlib

/-! # Covariance of the joint wave under phases on either retained system -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open HubbardDoping.Spin (Label)
open HubbardDoping.Body (ampl cellSites)

local instance instDecidableEqSitesCov {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]

theorem measurable_partialLabelFock (W : Region d L)
    {ι κ : Type} [Fintype ι] [DecidableEq ι] (cell : ↥Wᶜ → ι)
    (f : TJConf (Sites d L) → EuclideanSpace ℂ κ) (i : κ) (x : TJConf ↥W) (X : Finset ↥Wᶜ) :
    Measurable fun ω => partialLabelFock W cell ω f i x X := by
  simp only [partialLabelFock,WithLp.ofLp_toLp,ampl]
  refine Finset.measurable_sum _ fun σ _ => Measurable.mul ?_ measurable_const
  refine Complex.continuous_conj.measurable.comp ?_
  exact Finset.measurable_prod _ fun j _ =>
    (HubbardTexture.measurable_cellVec_label (cellSites cell X j) σ).comp (measurable_pi_apply j)

lemma turn_partial (W : Region d L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (cell : ↥Wᶜ → ι) (ω : ι → Label ↥Wᶜ)
    (f : TJConf (Sites d L) → EuclideanSpace ℂ κ) (t : TJConf ↥W → ℂ) :
    partialLabelFock W cell ω (turn W t f) =
      fun i x => t x • partialLabelFock W cell ω f i x := by
  funext i x
  ext X
  simp only [partialLabelFock, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, ampl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [HubbardDoping.holeVec_eq,HubbardDoping.holeVec_eq]
  split
  · simp only [partialSliceWave,turn,restr_join,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul]
    ring
  · simp

lemma turn_joint_1 {I I' : Region d L} (hdisj : Disjoint I I')
    {κ₁ κ₂ κ_A : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κ_A]
    (ψ₁ : κ₁ → TJConf ↥I → Fock ↥Iᶜ)
    (ψ₂ : κ₂ → TJConf ↥I' → Fock ↥I'ᶜ)
    {T₁ : Matrix ↥(layer I I') ↥Iᶜ ℂ} (hT₁ : (1 - T₁ * T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer I I') ↥I'ᶜ ℂ} (hT₂ : (1 - T₂ * T₂ᴴ).PosSemidef)
    (φ φ' ψ : Sites d L → ℝ)
    (hw : ∀ z ∈ layer I I', (φ z) ^ 2 + (ψ z) ^ 2 + (φ' z) ^ 2 ≤ 1)
    {γ₀ : Matrix ↥(layer I I') ↥(layer I I') ℂ}
    (hγ₀ : γ₀.PosSemidef) (h1γ₀ : (1 - γ₀).PosSemidef)
    (A : Region d L) (ηA : Cfg ↥A → EuclideanSpace ℂ κ_A) (ξ : Sites d L → Spinor)
    (t : TJConf ↥I → ℂ) :
    turn I t (jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A ηA ξ) =
      jointWaveFixed hdisj (fun i x => t x • ψ₁ i x) ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A ηA ξ := by
  funext η
  ext k
  simp only [turn, jointWaveFixed, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
  split
  · simp only [map_smul,LinearMap.smul_apply,unwrapWedge_smul]
    ring
  · exact mul_zero _

lemma turn_joint_2 {I I' : Region d L} (hdisj : Disjoint I I')
    {κ₁ κ₂ κ_A : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κ_A]
    (ψ₁ : κ₁ → TJConf ↥I → Fock ↥Iᶜ)
    (ψ₂ : κ₂ → TJConf ↥I' → Fock ↥I'ᶜ)
    {T₁ : Matrix ↥(layer I I') ↥Iᶜ ℂ} (hT₁ : (1 - T₁ * T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer I I') ↥I'ᶜ ℂ} (hT₂ : (1 - T₂ * T₂ᴴ).PosSemidef)
    (φ φ' ψ : Sites d L → ℝ)
    (hw : ∀ z ∈ layer I I', (φ z) ^ 2 + (ψ z) ^ 2 + (φ' z) ^ 2 ≤ 1)
    {γ₀ : Matrix ↥(layer I I') ↥(layer I I') ℂ}
    (hγ₀ : γ₀.PosSemidef) (h1γ₀ : (1 - γ₀).PosSemidef)
    (A : Region d L) (ηA : Cfg ↥A → EuclideanSpace ℂ κ_A) (ξ : Sites d L → Spinor)
    (t : TJConf ↥I' → ℂ) :
    turn I' t (jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A ηA ξ) =
      jointWaveFixed hdisj ψ₁ (fun i x => t x • ψ₂ i x) hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A ηA ξ := by
  funext η
  ext k
  simp only [turn, jointWaveFixed, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
  split
  · simp only [map_smul,LinearMap.smul_apply,unwrapWedge_smul]
    ring
  · exact mul_zero _

end WeakExchange.JointState
