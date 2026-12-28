-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointStateReduced
public import WeakExchange.JointStateLayer
import Mathlib

/-! # Occupation in the layer of the joint state -/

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

local instance instDecidableEqSitesOccupation {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

section FixedJointIdentities

variable {d : Dim} {L : ℕ} [NeZero L]

/-- **Identity (d1): Exact three-part mean hole number in `layer I I'`**. -/
theorem jointWaveFixed_occupation_layer {I I' : Region d L} (hdisj : Disjoint I I')
    {κ₁ κ₂ κ_A : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κ_A]
    (ψ₁ : κ₁ → TJConf ↥I → Fock ↥Iᶜ)
    {ψ₂ : κ₂ → TJConf ↥I' → Fock ↥I'ᶜ} (hsec₂ : HasFixedHoleSector ψ₂)
    {T₁ : Matrix ↥(layer I I') ↥Iᶜ ℂ} (hT₁ : (1 - T₁ * T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer I I') ↥I'ᶜ ℂ} (hT₂ : (1 - T₂ * T₂ᴴ).PosSemidef)
    (φ φ' ψ : Sites d L → ℝ)
    (hw : ∀ z ∈ layer I I', (φ z) ^ 2 + (ψ z) ^ 2 + (φ' z) ^ 2 ≤ 1)
    {γ₀ : Matrix ↥(layer I I') ↥(layer I I') ℂ}
    (hγ₀ : γ₀.PosSemidef) (h1γ₀ : (1 - γ₀).PosSemidef)
    {A_free : Region d L} (hA_sub : A_free ⊆ layer I I')
    (hA_zero : ∀ z ∈ A_free, φ z = 0 ∧ φ' z = 0 ∧ ψ z = 0)
    {η_free : Cfg ↥A_free → EuclideanSpace ℂ κ_A}
    (hη_unit : (∑ τ : Cfg ↥A_free, ‖η_free τ‖ ^ 2) = 1)
    {ξ : Sites d L → Spinor}
    (hξ_unit : ∀ z ∈ layer I I', z ∉ A_free → sq2 (ξ z) = 1) :
    occupation d (layer I I')
        (jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A_free η_free ξ) =
      nsqSide ψ₂ *
        (∑ z : ↥(layer I I'), ∑ η₁ : TJConf ↥I, ∑ i₁ : κ₁, ∑ Y : Finset ↥Iᶜ,
          sq2 (modTexVec φ T₁ ξ (ψ₁ i₁ η₁) Y z)) +
      nsqSide ψ₁ *
        (∑ z : ↥(layer I I'), ∑ η₂ : TJConf ↥I', ∑ i₂ : κ₂, ∑ Y : Finset ↥I'ᶜ,
          sq2 (modTexVec φ' T₂ ξ (ψ₂ i₂ η₂) Y z)) +
      (nsqSide ψ₁ * nsqSide ψ₂) *
        (∑ z : ↥(layer I I'), (ψ z.1) ^ 2 * (γ₀ z z).re) := by
  let Ξ := jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A_free η_free ξ
  let mix := seaInput hγ₀ h1γ₀
  let wS := seaWeight mix
  let FS := seaDet mix
  have hw_nn : ∀ S, 0 ≤ wS S := (sea_spec mix).1
  let V_ℒ := layerDefectIso hT₁ hT₂ φ φ' ψ hw
  unfold occupation
  rw [sum_triJoinT hdisj]
  have hcard_inter : ∀ (η₁ : TJConf ↥I) (η₂ : TJConf ↥I') (η₃ : TJConf ↥(layer I I')),
      ((holes (triJoinT hdisj η₁ η₂ η₃) ∩ layer I I').card : ℝ) =
        ∑ z : ↥(layer I I'), if z ∈ holes η₃ then (1 : ℝ) else 0 := by
    intro η₁ η₂ η₃
    have himg : (holes η₃).image Subtype.val =
        holes (triJoinT hdisj η₁ η₂ η₃) ∩ layer I I' := by
      ext w
      simp only [Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨?_, z.2⟩
        rw [holes_triJoinT]
        change (triEquiv hdisj) (Sum.inr z) ∈ _
        unfold triJoinS
        rwa [Tensor.inr_mem_joinS]
      · rintro ⟨hw, hwL⟩
        refine ⟨⟨w, hwL⟩, ?_, rfl⟩
        rw [holes_triJoinT] at hw
        change (triEquiv hdisj) (Sum.inr ⟨w, hwL⟩) ∈ _ at hw
        unfold triJoinS at hw
        rwa [Tensor.inr_mem_joinS] at hw
    have hboole : (∑ z : ↥(layer I I'), if z ∈ holes η₃ then (1 : ℝ) else 0) =
        ((holes η₃).card : ℝ) := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective, hboole]
  simp_rw [hcard_inter, Finset.sum_mul]
  have hslice : ∀ (η₁ : TJConf ↥I) (η₂ : TJConf ↥I'),
      (∑ η₃ : TJConf ↥(layer I I'), ∑ z : ↥(layer I I'),
        (if z ∈ holes η₃ then (1 : ℝ) else 0) * ‖Ξ (triJoinT hdisj η₁ η₂ η₃)‖ ^ 2) =
      ∑ z : ↥(layer I I'),
        ((∑ i₂ : κ₂, ‖ψ₂ i₂ η₂‖ ^ 2) *
          (∑ i₁ : κ₁, ∑ Y : Finset ↥Iᶜ, sq2 (modTexVec φ T₁ ξ (ψ₁ i₁ η₁) Y z)) +
         (∑ i₁ : κ₁, ‖ψ₁ i₁ η₁‖ ^ 2) *
          (∑ i₂ : κ₂, ∑ Y : Finset ↥I'ᶜ, sq2 (modTexVec φ' T₂ ξ (ψ₂ i₂ η₂) Y z)) +
         (∑ i₁ : κ₁, ‖ψ₁ i₁ η₁‖ ^ 2) * (∑ i₂ : κ₂, ‖ψ₂ i₂ η₂‖ ^ 2) *
          ((ψ z.1) ^ 2 * (γ₀ z z).re)) := by
    intro η₁ η₂
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hfib : (∑ η₃ : TJConf ↥(layer I I'),
          (if z ∈ holes η₃ then (1 : ℝ) else 0) * ‖Ξ (triJoinT hdisj η₁ η₂ η₃)‖ ^ 2) =
        ∑ X₃ : Finset ↥(layer I I'),
          (if z ∈ X₃ then (1 : ℝ) else 0) *
            ∑ η₃ : TJConf ↥(layer I I'),
              if holes η₃ = X₃ then ‖Ξ (triJoinT hdisj η₁ η₂ η₃)‖ ^ 2 else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η₃ _ => ?_
      simp
    rw [hfib]
    have hX₃ : ∀ X₃ : Finset ↥(layer I I'),
        (∑ η₃ : TJConf ↥(layer I I'),
          if holes η₃ = X₃ then ‖Ξ (triJoinT hdisj η₁ η₂ η₃)‖ ^ 2 else 0) =
        ∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
          wS S * ∑ Z_def,
            ‖unwrapWedge
              (secondQuant V_ℒ
                (fockWedge
                  (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                  (FS S))) X₃ Z_def‖ ^ 2 := by
      intro X₃
      by_cases hX_free : ∀ w ∈ X₃, w.1 ∉ A_free
      · have hpt : ∀ η₃ : TJConf ↥(layer I I'), holes η₃ = X₃ →
            ‖Ξ (triJoinT hdisj η₁ η₂ η₃)‖ ^ 2 =
            ((∑ k_A : κ_A,
                ‖η_free (fun w : ↥A_free => (η₃ ⟨w.1, hA_sub w.2⟩).getD 0) k_A‖ ^ 2) *
              ‖layerSpinFactor A_free ξ η₃‖ ^ 2) *
            (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
              wS S * ∑ Z_def,
                ‖unwrapWedge
                  (secondQuant V_ℒ
                    (fockWedge
                      (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                      (FS S))) X₃ Z_def‖ ^ 2) := by
          intro η₃ hη₃
          have hd1 : Disjoint (holes (triJoinT hdisj η₁ η₂ η₃)) A_free :=
            (disjoint_holes_triJoinT_iff hdisj hA_sub η₁ η₂ η₃).mpr (hη₃ ▸ hX_free)
          have htg_sq : ‖(triGauge hdisj (triJoinT hdisj η₁ η₂ η₃) : ℂ)‖ ^ 2 = 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, triGauge_sq]
          have hcfg_id : (fun w : ↥A_free => (triJoinT hdisj η₁ η₂ η₃ w.1).getD 0) =
              fun w : ↥A_free => (η₃ ⟨w.1, hA_sub w.2⟩).getD 0 := by
            funext w
            exact congrArg (fun o => o.getD 0)
              (Tensor.joinT_inr (triEquiv hdisj) _ η₃ ⟨w.1, hA_sub w.2⟩)
          rw [PiLp.norm_sq_eq_of_L2, sum_jointAuxIdx]
          have hΞ_norm : ∀ (i₁ : κ₁) (i₂ : κ₂) (S : Finset ↥(layer I I'))
              (Z_def : Finset ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I'))) (k_A : κ_A),
              ‖Ξ (triJoinT hdisj η₁ η₂ η₃) (i₁, i₂, S, Z_def, k_A)‖ ^ 2 =
                wS S *
                  ‖unwrapWedge
                    (secondQuant V_ℒ
                      (fockWedge
                        (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                        (FS S))) X₃ Z_def‖ ^ 2 *
                  ‖layerSpinFactor A_free ξ η₃‖ ^ 2 *
                  ‖η_free (fun w : ↥A_free => (η₃ ⟨w.1, hA_sub w.2⟩).getD 0) k_A‖ ^ 2 := by
            intro i₁ i₂ S Z_def k_A
            dsimp only [Ξ, jointWaveFixed]
            rw [ite_eq_left hd1, restrConf_I_triJoinT, restrConf_I'_triJoinT,
              restrConf_layer_triJoinT, hη₃, hcfg_id,
              norm_mul, norm_mul, norm_mul, norm_mul,
              mul_pow, mul_pow, mul_pow, mul_pow,
              htg_sq, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
              Real.sq_sqrt (hw_nn S)]
          rw [Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
            Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun Z_def _ =>
              Finset.sum_congr rfl fun k_A _ => hΞ_norm i₁ i₂ S Z_def k_A]
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
          ring
        calc (∑ η₃ : TJConf ↥(layer I I'),
                if holes η₃ = X₃ then ‖Ξ (triJoinT hdisj η₁ η₂ η₃)‖ ^ 2 else 0)
            = (∑ η₃ : TJConf ↥(layer I I'),
                if holes η₃ = X₃ then
                  (∑ k_A : κ_A,
                      ‖η_free (fun w : ↥A_free => (η₃ ⟨w.1, hA_sub w.2⟩).getD 0) k_A‖ ^ 2) *
                    ‖layerSpinFactor A_free ξ η₃‖ ^ 2
                else 0) * _ := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun η₃ _ => ?_
              by_cases hη₃ : holes η₃ = X₃
              · rw [ite_eq_left hη₃, ite_eq_left hη₃, hpt η₃ hη₃]
              · simp [hη₃]
          _ = _ := by rw [sum_layer_conf_norm hA_sub hη_unit hξ_unit hX_free, one_mul]
      · have hlhs : (∑ η₃ : TJConf ↥(layer I I'),
              if holes η₃ = X₃ then ‖Ξ (triJoinT hdisj η₁ η₂ η₃)‖ ^ 2 else 0) = 0 := by
          refine Finset.sum_eq_zero fun η₃ _ => ?_
          by_cases hη₃ : holes η₃ = X₃
          · have hnd : ¬Disjoint (holes (triJoinT hdisj η₁ η₂ η₃)) A_free := by
              rw [disjoint_holes_triJoinT_iff hdisj hA_sub, hη₃]
              exact hX_free
            have hz0 : Ξ (triJoinT hdisj η₁ η₂ η₃) = 0 := by
              ext idx; dsimp only [Ξ, jointWaveFixed]; rw [ite_eq_right hnd]; rfl
            simp [hη₃, hz0]
          · simp [hη₃]
        have hrhs : (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
              wS S * ∑ Z_def,
                ‖unwrapWedge
                  (secondQuant V_ℒ
                    (fockWedge
                      (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                      (FS S))) X₃ Z_def‖ ^ 2) = 0 := by
          refine Finset.sum_eq_zero fun i₁ _ => Finset.sum_eq_zero fun i₂ _ =>
            Finset.sum_eq_zero fun S _ => ?_
          have hZ : (∑ Z_def : Finset ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I')),
                ‖unwrapWedge
                  (secondQuant V_ℒ
                    (fockWedge
                      (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                      (FS S))) X₃ Z_def‖ ^ 2) = 0 := by
            refine Finset.sum_eq_zero fun Z_def _ => ?_
            rw [unwrapWedge_eq_zero_of_mem_free hT₁ hT₂ hw hA_zero
                (fockWedge (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂)) (FS S))
                hX_free Z_def,
              norm_zero, sq, mul_zero]
          rw [hZ, mul_zero]
        rw [hlhs, hrhs]
    rw [Finset.sum_congr rfl fun X₃ _ => congrArg ((if z ∈ X₃ then (1 : ℝ) else 0) * ·) (hX₃ X₃)]
    have hnum_id : ∀ Φ_out : Fock (↥(layer I I') ⊕ ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I'))),
        (∑ X₃ : Finset ↥(layer I I'),
          (if z ∈ X₃ then (1 : ℝ) else 0) * ∑ Z_def, ‖unwrapWedge Φ_out X₃ Z_def‖ ^ 2) =
        (⟪annihilate (Sum.inl z) Φ_out, annihilate (Sum.inl z) Φ_out⟫_ℂ).re := by
      intro Φ_out
      have hadj : ⟪annihilate (Sum.inl z) Φ_out, annihilate (Sum.inl z) Φ_out⟫_ℂ =
          ⟪Φ_out, create (Sum.inl z) (annihilate (Sum.inl z) Φ_out)⟫_ℂ := by
        rw [create, LinearMap.adjoint_inner_right]
      rw [hadj, ← sum_unwrapWedge_conj_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun X₃ _ => ?_
      rw [Complex.re_sum]
      simp_rw [unwrapWedge_num_inl]
      by_cases hzX : z ∈ X₃
      · simp only [ite_eq_left hzX, one_mul]
        refine Finset.sum_congr rfl fun Z_def _ => ?_
        rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      · simp [hzX]
    calc (∑ X₃ : Finset ↥(layer I I'),
            (if z ∈ X₃ then (1 : ℝ) else 0) *
              ∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
                wS S * ∑ Z_def,
                  ‖unwrapWedge
                    (secondQuant V_ℒ
                      (fockWedge
                        (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                        (FS S))) X₃ Z_def‖ ^ 2)
        = ∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
            wS S *
              (⟪annihilate (Sum.inl z)
                  (secondQuant V_ℒ
                    (fockWedge
                      (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                      (FS S))),
                annihilate (Sum.inl z)
                  (secondQuant V_ℒ
                    (fockWedge
                      (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                      (FS S)))⟫_ℂ).re := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← hnum_id, Finset.mul_sum]
          refine Finset.sum_congr rfl fun X₃ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun Z_def _ => by ring
      _ = (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
            (wS S : ℂ) *
              ⟪annihilate (Sum.inl z)
                  (secondQuant V_ℒ
                    (fockWedge
                      (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                      (FS S))),
                annihilate (Sum.inl z)
                  (secondQuant V_ℒ
                    (fockWedge
                      (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                      (FS S)))⟫_ℂ).re := by
          simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
      _ = _ := by
          rw [layerOneRDM_slice ψ₁ hsec₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ η₁ η₂ z z]
          simp only [← modTexVec_ip_sum_eq φ T₁ ξ _ z z,
            ← modTexVec_ip_sum_eq φ' T₂ ξ _ z z]
          have hsq1 : ∀ (i₁ : κ₁) (Y : Finset ↥Iᶜ),
              (((φ z.1 : ℂ) * ∑ y₁ : ↥Iᶜ, T₁ z y₁ * (annihilate y₁ (ψ₁ i₁ η₁)) Y) *
                conj ((φ z.1 : ℂ) * ∑ y₂ : ↥Iᶜ, T₁ z y₂ * (annihilate y₂ (ψ₁ i₁ η₁)) Y)).re =
              sq2 (modTexVec φ T₁ ξ (ψ₁ i₁ η₁) Y z) := by
            intro i₁ Y
            rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
            unfold modTexVec
            rw [sq2_smul, sq2_star]
            by_cases hzA : z.1 ∈ A_free
            · have hφ0 : φ z.1 = 0 := (hA_zero z.1 hzA).1
              simp [hφ0]
            · rw [hξ_unit z.1 z.2 hzA, mul_one]
          have hsq2 : ∀ (i₂ : κ₂) (Y : Finset ↥I'ᶜ),
              (((φ' z.1 : ℂ) * ∑ y₁ : ↥I'ᶜ, T₂ z y₁ * (annihilate y₁ (ψ₂ i₂ η₂)) Y) *
                conj ((φ' z.1 : ℂ) * ∑ y₂ : ↥I'ᶜ, T₂ z y₂ * (annihilate y₂ (ψ₂ i₂ η₂)) Y)).re =
              sq2 (modTexVec φ' T₂ ξ (ψ₂ i₂ η₂) Y z) := by
            intro i₂ Y
            rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
            unfold modTexVec
            rw [sq2_smul, sq2_star]
            by_cases hzA : z.1 ∈ A_free
            · have hφ'0 : φ' z.1 = 0 := (hA_zero z.1 hzA).2.1
              simp [hφ'0]
            · rw [hξ_unit z.1 z.2 hzA, mul_one]
          simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero, Complex.re_sum, hsq1, hsq2]
          ring
  rw [Finset.sum_congr rfl fun η₁ _ => Finset.sum_congr rfl fun η₂ _ => hslice η₁ η₂]
  simp only [Finset.sum_add_distrib]
  congr 2
  · unfold nsqSide
    rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η₂ _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  · unfold nsqSide
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun η₁ _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  · unfold nsqSide
    simp only [← Finset.sum_mul, ← Finset.mul_sum]

end FixedJointIdentities

end JointState
end WeakExchange
