-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointStateCore
import Mathlib

/-! # Layer one-particle density and hole occupation -/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace JointState

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (holeVec mkConf holes_mkConf mkConf_holes getD_mkConf holeVec_eq sum_conf bond_eq)
open HubbardDoping.Body (amp Dummy)
open HubbardDoping.Spin (Cfg swapCfg sqn ip)
open HubbardTexture (sq2)
open MeasureTheory
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

local instance instDecidableEqSitesLayer {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

section FixedJointIdentities

variable {d : Dim} {L : ℕ} [NeZero L]

set_option maxHeartbeats 3200000 in
/-- **Three-channel layer one-particle density matrix theorem (`φ T₁ γ₁ T₁ᴴ φ + φ' T₂ γ₂ T₂ᴴ φ' + ψ γ₀ ψ`)**:
for fixed `(η₁, η₂)` and any `u, w : ↥(layer I I')`, summing the layer Fock 1-RDM over `(i₁, i₂, S)`
eliminates all six inter-channel blocks and yields the exact three-channel sum. -/
theorem layerOneRDM_slice {I I' : Region d L}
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
    (u w : ↥(layer I I')) :
    let mix := seaInput hγ₀ h1γ₀
    let wS := seaWeight mix
    let FS := seaDet mix
    let V_ℒ := layerDefectIso hT₁ hT₂ φ φ' ψ hw
    (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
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
                (FS S)))⟫_ℂ) =
    (((∑ i₂ : κ₂, ‖ψ₂ i₂ η₂‖ ^ 2 : ℝ) : ℂ) *
      ∑ i₁ : κ₁, ∑ y₁ : ↥Iᶜ, ∑ y₂ : ↥Iᶜ,
        ((φ u.1 : ℂ) * T₁ u y₁) *
          ⟪annihilate y₂ (ψ₁ i₁ η₁), annihilate y₁ (ψ₁ i₁ η₁)⟫_ℂ *
          conj ((φ w.1 : ℂ) * T₁ w y₂)) +
    (((∑ i₁ : κ₁, ‖ψ₁ i₁ η₁‖ ^ 2 : ℝ) : ℂ) *
      ∑ i₂ : κ₂, ∑ y₁ : ↥I'ᶜ, ∑ y₂ : ↥I'ᶜ,
        ((φ' u.1 : ℂ) * T₂ u y₁) *
          ⟪annihilate y₂ (ψ₂ i₂ η₂), annihilate y₁ (ψ₂ i₂ η₂)⟫_ℂ *
          conj ((φ' w.1 : ℂ) * T₂ w y₂)) +
    (((∑ i₁ : κ₁, ‖ψ₁ i₁ η₁‖ ^ 2 : ℝ) : ℂ) *
      ((∑ i₂ : κ₂, ‖ψ₂ i₂ η₂‖ ^ 2 : ℝ) : ℂ) *
      ((ψ u.1 : ℂ) * γ₀ u w * (ψ w.1 : ℂ))) := by
  intro mix wS FS V_ℒ
  have hw_sum : (∑ S, wS S) = 1 := (sea_spec mix).2.1
  have hFS_unit : ∀ S, ‖FS S‖ = 1 := (sea_spec mix).2.2.2.1
  have hFS_orth : ∀ S z, ⟪FS S, annihilate z (FS S)⟫_ℂ = 0 :=
    (sea_spec mix).2.2.2.2.1
  have hFS_rdm : ∀ z₁ z₂,
      (∑ S, (wS S : ℂ) * ⟪annihilate z₂ (FS S), annihilate z₁ (FS S)⟫_ℂ) = γ₀ z₁ z₂ :=
    (sea_spec mix).2.2.2.2.2
  have hV : V_ℒᴴ * V_ℒ = 1 := layerDefectIso_isometry hT₁ hT₂ φ φ' ψ hw
  let k := (holes η₂).card
  have hpoint : ∀ (i₁ : κ₁) (i₂ : κ₂) (S : Finset ↥(layer I I')),
      ⟪annihilate (Sum.inl w)
          (secondQuant V_ℒ
            (fockWedge (fockWedge (parityPow k (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂)) (FS S))),
        annihilate (Sum.inl u)
          (secondQuant V_ℒ
            (fockWedge (fockWedge (parityPow k (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂)) (FS S)))⟫_ℂ =
      (((‖ψ₂ i₂ η₂‖ ^ 2 : ℝ) : ℂ) *
        ∑ y₁ : ↥Iᶜ, ∑ y₂ : ↥Iᶜ,
          ((φ u.1 : ℂ) * T₁ u y₁) *
            ⟪annihilate y₂ (ψ₁ i₁ η₁), annihilate y₁ (ψ₁ i₁ η₁)⟫_ℂ *
            conj ((φ w.1 : ℂ) * T₁ w y₂)) +
      (((‖ψ₁ i₁ η₁‖ ^ 2 : ℝ) : ℂ) *
        ∑ y₁ : ↥I'ᶜ, ∑ y₂ : ↥I'ᶜ,
          ((φ' u.1 : ℂ) * T₂ u y₁) *
            ⟪annihilate y₂ (ψ₂ i₂ η₂), annihilate y₁ (ψ₂ i₂ η₂)⟫_ℂ *
            conj ((φ' w.1 : ℂ) * T₂ w y₂)) +
      (((‖ψ₁ i₁ η₁‖ ^ 2 : ℝ) : ℂ) * ((‖ψ₂ i₂ η₂‖ ^ 2 : ℝ) : ℂ) *
        ((ψ u.1 : ℂ) * ⟪annihilate w (FS S), annihilate u (FS S)⟫_ℂ * (ψ w.1 : ℂ))) := by
    intro i₁ i₂ S
    let u₁' := parityPow k (ψ₁ i₁ η₁)
    let u₂' := ψ₂ i₂ η₂
    let u₃' := FS S
    let Ψ_in := fockWedge (fockWedge u₁' u₂') u₃'
    have hann1 : ∀ y₁ : ↥Iᶜ,
        annihilate (Sum.inl (Sum.inl y₁)) Ψ_in =
          fockWedge (fockWedge (annihilate y₁ u₁') u₂') u₃' := fun y₁ => by
      dsimp only [Ψ_in]
      rw [annihilate_inl_fockWedge, annihilate_inl_fockWedge]
    have hann2 : ∀ y₂ : ↥I'ᶜ,
        annihilate (Sum.inl (Sum.inr y₂)) Ψ_in =
          fockWedge (fockWedge (parityPow 1 u₁') (annihilate y₂ u₂')) u₃' := fun y₂ => by
      dsimp only [Ψ_in]
      rw [annihilate_inl_fockWedge, annihilate_inr_fockWedge]
    have hann3 : ∀ z₃ : ↥(layer I I'),
        annihilate (Sum.inr z₃) Ψ_in =
          fockWedge (parityPow 1 (fockWedge u₁' u₂')) (annihilate z₃ u₃') := fun z₃ => by
      dsimp only [Ψ_in]
      rw [annihilate_inr_fockWedge]
    have hnorm3 : ⟪u₃', u₃'⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hFS_unit S, RCLike.ofReal_one, one_pow]
    have hnorm1 : ⟪u₁', u₁'⟫_ℂ = ((‖ψ₁ i₁ η₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, parityPow_norm, RCLike.ofReal_eq_complex_ofReal,
        Complex.ofReal_pow]
    have hnorm2 : ⟪u₂', u₂'⟫_ℂ = ((‖ψ₂ i₂ η₂‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
    have horth2_r : ∀ y₂ : ↥I'ᶜ, ⟪u₂', annihilate y₂ u₂'⟫_ℂ = 0 :=
      fun y₂ => hsec₂.inner_annihilate_eq_zero i₂ η₂ y₂
    have horth2_l : ∀ y₂ : ↥I'ᶜ, ⟪annihilate y₂ u₂', u₂'⟫_ℂ = 0 := by
      intro y₂
      rw [← inner_conj_symm, horth2_r y₂, map_zero]
    have horth3_r : ∀ z₃ : ↥(layer I I'), ⟪u₃', annihilate z₃ u₃'⟫_ℂ = 0 :=
      fun z₃ => hFS_orth S z₃
    have horth3_l : ∀ z₃ : ↥(layer I I'), ⟪annihilate z₃ u₃', u₃'⟫_ℂ = 0 := by
      intro z₃
      rw [← inner_conj_symm, horth3_r z₃, map_zero]
    rw [oneRDM_secondQuant hV Ψ_in (Sum.inl u) (Sum.inl w)]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hsplit_inner : ∀ a₁ : (↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I'),
        (∑ a₂ : (↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I'),
          V_ℒ (Sum.inl u) a₁ * ⟪annihilate a₂ Ψ_in, annihilate a₁ Ψ_in⟫_ℂ *
            conj (V_ℒ (Sum.inl w) a₂)) =
        ((∑ y₂ : ↥Iᶜ,
            V_ℒ (Sum.inl u) a₁ *
              ⟪annihilate (Sum.inl (Sum.inl y₂)) Ψ_in, annihilate a₁ Ψ_in⟫_ℂ *
              conj (V_ℒ (Sum.inl w) (Sum.inl (Sum.inl y₂)))) +
          (∑ y₂ : ↥I'ᶜ,
            V_ℒ (Sum.inl u) a₁ *
              ⟪annihilate (Sum.inl (Sum.inr y₂)) Ψ_in, annihilate a₁ Ψ_in⟫_ℂ *
              conj (V_ℒ (Sum.inl w) (Sum.inl (Sum.inr y₂))))) +
        (∑ z₂ : ↥(layer I I'),
          V_ℒ (Sum.inl u) a₁ *
            ⟪annihilate (Sum.inr z₂) Ψ_in, annihilate a₁ Ψ_in⟫_ℂ *
            conj (V_ℒ (Sum.inl w) (Sum.inr z₂))) := fun a₁ => by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp_rw [hsplit_inner, Finset.sum_add_distrib]
    -- Evaluate all 9 blocks cleanly:
    have hb11 : (∑ y₁ : ↥Iᶜ, ∑ y₂ : ↥Iᶜ,
          V_ℒ (Sum.inl u) (Sum.inl (Sum.inl y₁)) *
            ⟪annihilate (Sum.inl (Sum.inl y₂)) Ψ_in,
              annihilate (Sum.inl (Sum.inl y₁)) Ψ_in⟫_ℂ *
            conj (V_ℒ (Sum.inl w) (Sum.inl (Sum.inl y₂)))) =
        ((‖ψ₂ i₂ η₂‖ ^ 2 : ℝ) : ℂ) *
          ∑ y₁ : ↥Iᶜ, ∑ y₂ : ↥Iᶜ,
            ((φ u.1 : ℂ) * T₁ u y₁) *
              ⟪annihilate y₂ (ψ₁ i₁ η₁), annihilate y₁ (ψ₁ i₁ η₁)⟫_ℂ *
              conj ((φ w.1 : ℂ) * T₁ w y₂) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      rw [hann1 y₁, hann1 y₂, fockWedge_inner, fockWedge_inner, hnorm3, mul_one, hnorm2]
      have hp1 : ⟪annihilate y₂ u₁', annihilate y₁ u₁'⟫_ℂ =
          ⟪annihilate y₂ (ψ₁ i₁ η₁), annihilate y₁ (ψ₁ i₁ η₁)⟫_ℂ := by
        dsimp only [u₁']
        rw [annihilate_parityPow, annihilate_parityPow, inner_smul_left, inner_smul_right,
          parityPow_inner, map_pow, map_neg, map_one]
        have hk2 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
        linear_combination ⟪annihilate y₂ (ψ₁ i₁ η₁), annihilate y₁ (ψ₁ i₁ η₁)⟫_ℂ * hk2
      rw [hp1]
      dsimp only [V_ℒ]
      rw [layerDefectIso_inl_inl_inl, layerDefectIso_inl_inl_inl]
      ring
    have hb12 : (∑ y₁ : ↥Iᶜ, ∑ y₂ : ↥I'ᶜ,
          V_ℒ (Sum.inl u) (Sum.inl (Sum.inl y₁)) *
            ⟪annihilate (Sum.inl (Sum.inr y₂)) Ψ_in,
              annihilate (Sum.inl (Sum.inl y₁)) Ψ_in⟫_ℂ *
            conj (V_ℒ (Sum.inl w) (Sum.inl (Sum.inr y₂)))) = 0 := by
      refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => ?_
      rw [hann1 y₁, hann2 y₂, fockWedge_inner, fockWedge_inner, horth2_l y₂]
      ring
    have hb13 : (∑ y₁ : ↥Iᶜ, ∑ z₂ : ↥(layer I I'),
          V_ℒ (Sum.inl u) (Sum.inl (Sum.inl y₁)) *
            ⟪annihilate (Sum.inr z₂) Ψ_in,
              annihilate (Sum.inl (Sum.inl y₁)) Ψ_in⟫_ℂ *
            conj (V_ℒ (Sum.inl w) (Sum.inr z₂))) = 0 := by
      refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun z₂ _ => ?_
      rw [hann1 y₁, hann3 z₂, fockWedge_inner, horth3_l z₂]
      ring
    have hb21 : (∑ y₁ : ↥I'ᶜ, ∑ y₂ : ↥Iᶜ,
          V_ℒ (Sum.inl u) (Sum.inl (Sum.inr y₁)) *
            ⟪annihilate (Sum.inl (Sum.inl y₂)) Ψ_in,
              annihilate (Sum.inl (Sum.inr y₁)) Ψ_in⟫_ℂ *
            conj (V_ℒ (Sum.inl w) (Sum.inl (Sum.inl y₂)))) = 0 := by
      refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => ?_
      rw [hann2 y₁, hann1 y₂, fockWedge_inner, fockWedge_inner, horth2_r y₁]
      ring
    have hb22 : (∑ y₁ : ↥I'ᶜ, ∑ y₂ : ↥I'ᶜ,
          V_ℒ (Sum.inl u) (Sum.inl (Sum.inr y₁)) *
            ⟪annihilate (Sum.inl (Sum.inr y₂)) Ψ_in,
              annihilate (Sum.inl (Sum.inr y₁)) Ψ_in⟫_ℂ *
            conj (V_ℒ (Sum.inl w) (Sum.inl (Sum.inr y₂)))) =
        ((‖ψ₁ i₁ η₁‖ ^ 2 : ℝ) : ℂ) *
          ∑ y₁ : ↥I'ᶜ, ∑ y₂ : ↥I'ᶜ,
            ((φ' u.1 : ℂ) * T₂ u y₁) *
              ⟪annihilate y₂ (ψ₂ i₂ η₂), annihilate y₁ (ψ₂ i₂ η₂)⟫_ℂ *
              conj ((φ' w.1 : ℂ) * T₂ w y₂) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      rw [hann2 y₁, hann2 y₂, fockWedge_inner, fockWedge_inner, hnorm3, mul_one,
        parityPow_inner, hnorm1]
      dsimp only [V_ℒ, u₂']
      rw [layerDefectIso_inl_inl_inr, layerDefectIso_inl_inl_inr]
      ring
    have hb23 : (∑ y₁ : ↥I'ᶜ, ∑ z₂ : ↥(layer I I'),
          V_ℒ (Sum.inl u) (Sum.inl (Sum.inr y₁)) *
            ⟪annihilate (Sum.inr z₂) Ψ_in,
              annihilate (Sum.inl (Sum.inr y₁)) Ψ_in⟫_ℂ *
            conj (V_ℒ (Sum.inl w) (Sum.inr z₂))) = 0 := by
      refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun z₂ _ => ?_
      rw [hann2 y₁, hann3 z₂, fockWedge_inner, horth3_l z₂]
      ring
    have hb31 : (∑ z₁ : ↥(layer I I'), ∑ y₂ : ↥Iᶜ,
          V_ℒ (Sum.inl u) (Sum.inr z₁) *
            ⟪annihilate (Sum.inl (Sum.inl y₂)) Ψ_in,
              annihilate (Sum.inr z₁) Ψ_in⟫_ℂ *
            conj (V_ℒ (Sum.inl w) (Sum.inl (Sum.inl y₂)))) = 0 := by
      refine Finset.sum_eq_zero fun z₁ _ => Finset.sum_eq_zero fun y₂ _ => ?_
      rw [hann3 z₁, hann1 y₂, fockWedge_inner, horth3_r z₁]
      ring
    have hb32 : (∑ z₁ : ↥(layer I I'), ∑ y₂ : ↥I'ᶜ,
          V_ℒ (Sum.inl u) (Sum.inr z₁) *
            ⟪annihilate (Sum.inl (Sum.inr y₂)) Ψ_in,
              annihilate (Sum.inr z₁) Ψ_in⟫_ℂ *
            conj (V_ℒ (Sum.inl w) (Sum.inl (Sum.inr y₂)))) = 0 := by
      refine Finset.sum_eq_zero fun z₁ _ => Finset.sum_eq_zero fun y₂ _ => ?_
      rw [hann3 z₁, hann2 y₂, fockWedge_inner, horth3_r z₁]
      ring
    have hb33 : (∑ z₁ : ↥(layer I I'), ∑ z₂ : ↥(layer I I'),
          V_ℒ (Sum.inl u) (Sum.inr z₁) *
            ⟪annihilate (Sum.inr z₂) Ψ_in,
              annihilate (Sum.inr z₁) Ψ_in⟫_ℂ *
            conj (V_ℒ (Sum.inl w) (Sum.inr z₂))) =
        ((‖ψ₁ i₁ η₁‖ ^ 2 : ℝ) : ℂ) * ((‖ψ₂ i₂ η₂‖ ^ 2 : ℝ) : ℂ) *
          ((ψ u.1 : ℂ) * ⟪annihilate w (FS S), annihilate u (FS S)⟫_ℂ * (ψ w.1 : ℂ)) := by
      dsimp only [V_ℒ]
      simp_rw [layerDefectIso_inl_inr]
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single w]
        · rw [ite_eq_left rfl, ite_eq_left rfl, Complex.conj_ofReal,
            hann3 u, hann3 w, fockWedge_inner, parityPow_inner, fockWedge_inner,
            hnorm1, hnorm2]
          dsimp only [u₃']
          ring
        · intro z₂ _ hne
          rw [ite_eq_right (Ne.symm hne), map_zero, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ w)).elim
      · intro z₁ _ hne
        refine Finset.sum_eq_zero fun z₂ _ => ?_
        rw [ite_eq_right (Ne.symm hne), zero_mul, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ u)).elim
    rw [hb11, hb12, hb13, hb21, hb22, hb23, hb31, hb32, hb33]
    ring
  have hpoint_sum :
      (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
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
                  (FS S)))⟫_ℂ) =
      (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
        (wS S : ℂ) *
          (((‖ψ₂ i₂ η₂‖ ^ 2 : ℝ) : ℂ) *
            ∑ y₁ : ↥Iᶜ, ∑ y₂ : ↥Iᶜ,
              ((φ u.1 : ℂ) * T₁ u y₁) *
                ⟪annihilate y₂ (ψ₁ i₁ η₁), annihilate y₁ (ψ₁ i₁ η₁)⟫_ℂ *
                conj ((φ w.1 : ℂ) * T₁ w y₂))) +
      (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
        (wS S : ℂ) *
          (((‖ψ₁ i₁ η₁‖ ^ 2 : ℝ) : ℂ) *
            ∑ y₁ : ↥I'ᶜ, ∑ y₂ : ↥I'ᶜ,
              ((φ' u.1 : ℂ) * T₂ u y₁) *
                ⟪annihilate y₂ (ψ₂ i₂ η₂), annihilate y₁ (ψ₂ i₂ η₂)⟫_ℂ *
                conj ((φ' w.1 : ℂ) * T₂ w y₂))) +
      (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
        (wS S : ℂ) *
          (((‖ψ₁ i₁ η₁‖ ^ 2 : ℝ) : ℂ) * ((‖ψ₂ i₂ η₂‖ ^ 2 : ℝ) : ℂ) *
            ((ψ u.1 : ℂ) * ⟪annihilate w (FS S), annihilate u (FS S)⟫_ℂ * (ψ w.1 : ℂ)))) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
      Finset.sum_congr rfl fun S _ => ?_
    rw [hpoint i₁ i₂ S]
    ring
  rw [hpoint_sum]
  have hwC : (∑ S, (wS S : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, hw_sum, Complex.ofReal_one]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · simp_rw [← Finset.sum_mul, hwC, one_mul]
    rw [Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [Finset.mul_sum]
  · simp_rw [← Finset.sum_mul, hwC, one_mul]
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.mul_sum]
  · calc (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
            (wS S : ℂ) *
              (((‖ψ₁ i₁ η₁‖ ^ 2 : ℝ) : ℂ) * ((‖ψ₂ i₂ η₂‖ ^ 2 : ℝ) : ℂ) *
                ((ψ u.1 : ℂ) * ⟪annihilate w (FS S), annihilate u (FS S)⟫_ℂ * (ψ w.1 : ℂ))))
        = ∑ i₁ : κ₁, ∑ i₂ : κ₂,
            (((‖ψ₁ i₁ η₁‖ ^ 2 : ℝ) : ℂ) * ((‖ψ₂ i₂ η₂‖ ^ 2 : ℝ) : ℂ) *
              ((ψ u.1 : ℂ) *
                (∑ S, (wS S : ℂ) * ⟪annihilate w (FS S), annihilate u (FS S)⟫_ℂ) *
                (ψ w.1 : ℂ))) := by
          refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ => by ring
      _ = _ := by
          simp_rw [hFS_rdm u w]
          rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i₁ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]


/-- Factorized expression for the side-`1` or side-`2` block of the layer 1-RDM in terms of
`modTexVec φ T ξ u Y`. -/
lemma modTexVec_ip_sum_eq {E_reg I I' : Region d L}
    (φ : Sites d L → ℝ) (T : Matrix ↥(layer I I') ↥E_reg ℂ)
    (_ξ : Sites d L → Spinor) (u_fock : Fock ↥E_reg)
    (u w : ↥(layer I I')) :
    (∑ Y : Finset ↥E_reg,
        ((φ u.1 : ℂ) * ∑ y₁ : ↥E_reg, T u y₁ * (annihilate y₁ u_fock) Y) *
          conj ((φ w.1 : ℂ) * ∑ y₂ : ↥E_reg, T w y₂ * (annihilate y₂ u_fock) Y)) =
      ∑ y₁ : ↥E_reg, ∑ y₂ : ↥E_reg,
        ((φ u.1 : ℂ) * T u y₁) *
          ⟪annihilate y₂ u_fock, annihilate y₁ u_fock⟫_ℂ *
          conj ((φ w.1 : ℂ) * T w y₂) := by
  simp_rw [PiLp.inner_apply, RCLike.inner_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Y _ => ?_
  simp only [map_sum, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y₂ _ => by ring

end FixedJointIdentities

end JointState
end WeakExchange
