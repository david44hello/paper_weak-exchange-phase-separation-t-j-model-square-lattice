-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointStateCore
import Mathlib

/-! # Reduced states on I and I' and the hole-free cells -/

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

local instance instDecidableEqSitesReduced {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

/-! ## Section 4: Spin peeling, reduced states and hole-free cells -/

section FixedJointIdentities

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Zero-extension of a spin configuration on `↥A` to `Cfg W`. -/
def extendZero {W : Type*} [DecidableEq W] (A : Finset W) (τ : Cfg ↥A) : Cfg W :=
  fun z => if hz : z ∈ A then τ ⟨z, hz⟩ else 0

lemma sum_cfg_on_finset {W : Type*} [Fintype W] [DecidableEq W]
    {β : Type*} [AddCommMonoid β] (A : Finset W) (Φ : Cfg W → β) :
    (∑ σ : Cfg W, if ∀ z, z ∉ A → σ z = 0 then Φ σ else 0) =
      ∑ τ : Cfg ↥A, Φ (extendZero A τ) := by
  rw [← Finset.sum_filter]
  have hleft : ∀ σ ∈ Finset.univ.filter (fun σ : Cfg W => ∀ z, z ∉ A → σ z = 0),
      extendZero A (fun z : ↥A => σ z.1) = σ := by
    intro σ hσ
    funext z
    by_cases hz : z ∈ A
    · simp [extendZero, hz]
    · simp [extendZero, hz, (Finset.mem_filter.mp hσ).2 z hz]
  refine Finset.sum_nbij' (fun σ (z : ↥A) => σ z.1) (extendZero A)
    (fun _ _ => Finset.mem_univ _)
    (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => by simp [extendZero, hz]⟩)
    hleft
    (fun τ _ => by funext z; simp [extendZero, z.2])
    (fun σ hσ => congrArg Φ (hleft σ hσ).symm)

lemma sum_cfg_split_at {W : Type*} [Fintype W] [DecidableEq W]
    {β : Type*} [AddCommMonoid β] (a : W) (g : Cfg W → β) :
    (∑ σ : Cfg W, g σ) =
      ∑ s : Fin 2, ∑ τ : Cfg W, if τ a = 0 then g (Function.update τ a s) else 0 := by
  rw [← Finset.sum_product']
  simp_rw [← Finset.sum_filter]
  have hleft : ∀ σ : Cfg W, Function.update (Function.update σ a 0) a (σ a) = σ := by
    intro σ
    funext z
    by_cases hza : z = a
    · subst hza; simp
    · simp [hza]
  refine Finset.sum_nbij'
    (fun σ => (σ a, Function.update σ a 0))
    (fun p => Function.update p.2 a p.1)
    (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun σ _ => hleft σ)
    (fun p hp => by
      have h0 : p.2 a = 0 := (Finset.mem_filter.mp hp).2
      refine Prod.ext (by simp) (funext fun z => ?_)
      by_cases hza : z = a
      · subst hza; simp [h0]
      · simp [hza])
    (fun σ _ => congrArg g (hleft σ).symm)

/-- **Spin-peeling identity**: integrates out product spin weights `∏_{z ∈ S} w(z, σ z)` over `S`
disjoint from `P` while preserving arbitrary entangled weights `Φ` supported on `P`. -/
lemma sum_cfg_peel {W : Type*} [Fintype W] [DecidableEq W]
    (P S : Finset W) (hd : Disjoint P S) (Φ : Cfg W → ℝ)
    (hΦ : ∀ σ τ : Cfg W, (∀ z ∈ P, σ z = τ z) → Φ σ = Φ τ)
    (w : W → Fin 2 → ℝ) :
    (∑ σ : Cfg W,
        if ∀ z, z ∉ P ∪ S → σ z = 0 then Φ σ * ∏ z ∈ S, w z (σ z) else 0) =
      (∑ σ : Cfg W, if ∀ z, z ∉ P → σ z = 0 then Φ σ else 0) *
        ∏ z ∈ S, ∑ s : Fin 2, w z s := by
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a S ha ih =>
    have haP : a ∉ P := Finset.disjoint_right.mp hd (Finset.mem_insert_self a S)
    have hdS : Disjoint P S := hd.mono_right (Finset.subset_insert a S)
    rw [Finset.prod_insert ha]
    calc (∑ σ : Cfg W,
            if ∀ z, z ∉ P ∪ insert a S → σ z = 0 then
              Φ σ * ∏ z ∈ insert a S, w z (σ z) else 0)
        = ∑ s : Fin 2, ∑ τ : Cfg W,
            if τ a = 0 then
              if ∀ z, z ∉ P ∪ insert a S → Function.update τ a s z = 0 then
                Φ (Function.update τ a s) *
                  ∏ z ∈ insert a S, w z (Function.update τ a s z)
              else 0
            else 0 := sum_cfg_split_at a _
      _ = ∑ s : Fin 2, w a s *
            (∑ τ : Cfg W,
              if ∀ z, z ∉ P ∪ S → τ z = 0 then Φ τ * ∏ z ∈ S, w z (τ z) else 0) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          by_cases hτa : τ a = 0
          · rw [ite_eq_left hτa]
            have hcond : (∀ z, z ∉ P ∪ insert a S → Function.update τ a s z = 0) ↔
                (∀ z, z ∉ P ∪ S → τ z = 0) := by
              constructor
              · intro h z hz
                by_cases hza : z = a
                · subst hza; exact hτa
                · have hz' : z ∉ P ∪ insert a S := by
                    simp only [Finset.mem_union, Finset.mem_insert] at hz ⊢
                    tauto
                  simpa [hza] using h z hz'
              · intro h z hz
                have hza : z ≠ a := fun he =>
                  hz (Finset.mem_union_right P (he ▸ Finset.mem_insert_self a S))
                have hz' : z ∉ P ∪ S := fun hm =>
                  hz (Finset.union_subset_union_right (Finset.subset_insert a S) hm)
                simpa [hza] using h z hz'
            by_cases hc : ∀ z, z ∉ P ∪ S → τ z = 0
            · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
              have hΦeq : Φ (Function.update τ a s) = Φ τ :=
                hΦ _ _ fun z hz => Function.update_of_ne (fun h : z = a => haP (h ▸ hz)) _ _
              have hpeq : (∏ z ∈ insert a S, w z (Function.update τ a s z)) =
                  w a s * ∏ z ∈ S, w z (τ z) := by
                rw [Finset.prod_insert ha, Function.update_self]
                congr 1
                exact Finset.prod_congr rfl fun z hz =>
                  congrArg (w z) (Function.update_of_ne (fun h : z = a => ha (h ▸ hz)) _ _)
              rw [hΦeq, hpeq]
              ring
            · rw [ite_eq_right (fun h => hc (hcond.mp h)), ite_eq_right hc, mul_zero]
          · rw [ite_eq_right hτa]
            have hnot : ¬(∀ z, z ∉ P ∪ S → τ z = 0) := by
              intro h
              have haPS : a ∉ P ∪ S := by simp [haP, ha]
              exact hτa (h a haPS)
            rw [ite_eq_right hnot, mul_zero]
      _ = (∑ s : Fin 2, w a s) *
            (∑ τ : Cfg W,
              if ∀ z, z ∉ P ∪ S → τ z = 0 then Φ τ * ∏ z ∈ S, w z (τ z) else 0) :=
          (Finset.sum_mul _ _ _).symm
      _ = (∑ σ : Cfg W, if ∀ z, z ∉ P → σ z = 0 then Φ σ else 0) *
            ((∑ s : Fin 2, w a s) * ∏ z ∈ S, ∑ s : Fin 2, w z s) := by
          rw [ih hdS]
          ring


lemma sum_jointAuxIdx {β : Type*} [AddCommMonoid β] {I I' : Region d L}
    {κ₁ κ₂ κ_A : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κ_A]
    (G : JointAuxIdx d L I I' κ₁ κ₂ κ_A → β) :
    (∑ idx : JointAuxIdx d L I I' κ₁ κ₂ κ_A, G idx) =
      ∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
        ∑ Z_def : Finset ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I')), ∑ k_A : κ_A,
          G (i₁, i₂, S, Z_def, k_A) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S _ => ?_
  exact Fintype.sum_prod_type _

lemma disjoint_holes_triJoinT_iff {I I' A_free : Region d L}
    (hdisj : Disjoint I I') (hA_sub : A_free ⊆ layer I I')
    (η₁ : TJConf ↥I) (η₂ : TJConf ↥I') (η₃ : TJConf ↥(layer I I')) :
    Disjoint (holes (triJoinT hdisj η₁ η₂ η₃)) A_free ↔
      ∀ z ∈ holes η₃, z.1 ∉ A_free := by
  rw [Finset.disjoint_left]
  constructor
  · intro h z hz hA
    have hz_holes : z.1 ∈ holes (triJoinT hdisj η₁ η₂ η₃) := by
      rw [holes_triJoinT]
      change (triEquiv hdisj) (Sum.inr z) ∈ _
      unfold triJoinS
      rwa [Tensor.inr_mem_joinS]
    exact h hz_holes hA
  · intro h w hw hA
    have hwL : w ∈ layer I I' := hA_sub hA
    have hz : (⟨w, hwL⟩ : ↥(layer I I')) ∈ holes η₃ := by
      rw [holes_triJoinT] at hw
      change (triEquiv hdisj) (Sum.inr ⟨w, hwL⟩) ∈ _ at hw
      unfold triJoinS at hw
      rwa [Tensor.inr_mem_joinS] at hw
    exact h ⟨w, hwL⟩ hz hA

/-- Vanishing of `unwrapWedge (secondQuant V_ℒ Ψ_in) X₃ Z_def` whenever `X₃` meets `A_free`
and `φ = φ' = ψ = 0` on `A_free`. -/
lemma unwrapWedge_eq_zero_of_mem_free {I I' A_free : Region d L}
    {T₁ : Matrix ↥(layer I I') ↥Iᶜ ℂ} (hT₁ : (1 - T₁ * T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer I I') ↥I'ᶜ ℂ} (hT₂ : (1 - T₂ * T₂ᴴ).PosSemidef)
    {φ φ' ψ : Sites d L → ℝ}
    (hw : ∀ z ∈ layer I I', (φ z) ^ 2 + (ψ z) ^ 2 + (φ' z) ^ 2 ≤ 1)
    (hA_zero : ∀ z ∈ A_free, φ z = 0 ∧ φ' z = 0 ∧ ψ z = 0)
    (Ψ_in : Fock ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I')))
    {X₃ : Finset ↥(layer I I')}
    (hX₃ : ¬∀ z ∈ X₃, z.1 ∉ A_free)
    (Z_def : Finset ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I'))) :
    unwrapWedge (secondQuant (layerDefectIso hT₁ hT₂ φ φ' ψ hw) Ψ_in) X₃ Z_def = 0 := by
  push Not at hX₃
  obtain ⟨z, hzX, hzA⟩ := hX₃
  obtain ⟨hφ, hφ', hψ⟩ := hA_zero z.1 hzA
  have hrow : ∀ a : (↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I'),
      layerDefectIso hT₁ hT₂ φ φ' ψ hw (Sum.inl z) a = 0 := by
    intro a
    rcases a with (y₁ | y₂) | z₃
    · rw [layerDefectIso_inl_inl_inl, hφ, Complex.ofReal_zero, zero_mul]
    · rw [layerDefectIso_inl_inl_inr, hφ', Complex.ofReal_zero, zero_mul]
    · rw [layerDefectIso_inl_inr, hψ, Complex.ofReal_zero, ite_self]
  have hann := annihilate_secondQuant_eq_zero_of_row_zero
    (layerDefectIso_isometry hT₁ hT₂ φ φ' ψ hw) hrow Ψ_in
  exact unwrapWedge_eq_zero_of_annihilate_inl_eq_zero hann hzX Z_def

/-- Sum over all spin configurations on `layer I I'` with fixed vacancy set `X₃` disjoint
from `A_free` of a spin functional `Φ` on `A_free` times the product spinor weight `‖layerSpinFactor‖²`. -/
lemma sum_layer_conf_spin {I I' A_free : Region d L}
    (hA_sub : A_free ⊆ layer I I')
    {ξ : Sites d L → Spinor}
    (hξ_unit : ∀ z ∈ layer I I', z ∉ A_free → sq2 (ξ z) = 1)
    {X₃ : Finset ↥(layer I I')} (hX₃ : ∀ z ∈ X₃, z.1 ∉ A_free)
    (G_A : Cfg ↥A_free → ℝ) :
    (∑ η₃ : TJConf ↥(layer I I'),
        if holes η₃ = X₃ then
          G_A (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) *
            ‖layerSpinFactor A_free ξ η₃‖ ^ 2
        else 0) =
      ∑ τ : Cfg ↥A_free, G_A τ := by
  let ℒ := layer I I'
  let A_sub : Finset ↥ℒ := restrSet ℒ A_free
  let S : Finset ↥ℒ := (A_sub ∪ X₃)ᶜ
  have hd : Disjoint A_sub S := by
    rw [Finset.disjoint_left]
    intro z hzA hzS
    exact (Finset.mem_compl.mp hzS) (Finset.mem_union_left X₃ hzA)
  have hAS_compl : ∀ z : ↥ℒ, z ∉ A_sub ∪ S ↔ z ∈ X₃ := by
    intro z
    by_cases hzX : z ∈ X₃
    · refine ⟨fun _ => hzX, fun _ hmem => ?_⟩
      rcases Finset.mem_union.mp hmem with hzA | hzS
      · have hA' : z.1 ∈ A_free := by simpa [A_sub, restrSet] using hzA
        exact hX₃ z hzX hA'
      · exact (Finset.mem_compl.mp hzS) (Finset.mem_union_right A_sub hzX)
    · refine ⟨fun hnot => False.elim (hnot (Finset.mem_union_right A_sub ?_)),
        fun h => (hzX h).elim⟩
      rw [Finset.mem_compl, Finset.mem_union, not_or]
      exact ⟨fun hzA => hnot (Finset.mem_union_left S hzA), hzX⟩
  rw [sum_conf]
  simp_rw [holes_mkConf]
  have hcollapse : ∀ X₃' : Finset ↥ℒ,
      (∑ σ₃ : Cfg ↥ℒ,
        if ∀ x ∈ X₃', σ₃ x = 0 then
          if X₃' = X₃ then
            G_A (fun z : ↥A_free => (mkConf X₃' σ₃ ⟨z.1, hA_sub z.2⟩).getD 0) *
              ‖layerSpinFactor A_free ξ (mkConf X₃' σ₃)‖ ^ 2
          else 0
        else 0) =
      if X₃' = X₃ then
        ∑ σ₃ : Cfg ↥ℒ,
          if ∀ x ∈ X₃, σ₃ x = 0 then
            G_A (fun z : ↥A_free => (mkConf X₃ σ₃ ⟨z.1, hA_sub z.2⟩).getD 0) *
              ‖layerSpinFactor A_free ξ (mkConf X₃ σ₃)‖ ^ 2
          else 0
      else 0 := by
    intro X₃'
    by_cases h : X₃' = X₃
    · subst X₃'
      rw [ite_eq_left rfl]
      refine Finset.sum_congr rfl fun σ₃ _ => ?_
      by_cases hx0 : ∀ x ∈ X₃, σ₃ x = 0
      · rw [ite_eq_left hx0, ite_eq_left rfl, ite_eq_left hx0]
      · rw [ite_eq_right hx0, ite_eq_right hx0]
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun σ₃ _ => ?_
      rw [ite_eq_right h, ite_self]
  rw [Finset.sum_congr rfl fun X₃' _ => hcollapse X₃']
  rw [Finset.sum_ite_eq' Finset.univ X₃, ite_eq_left (Finset.mem_univ X₃)]
  let Φ : Cfg ↥ℒ → ℝ := fun σ₃ => G_A (fun z : ↥A_free => σ₃ ⟨z.1, hA_sub z.2⟩)
  have hΦ : ∀ σ τ : Cfg ↥ℒ, (∀ z ∈ A_sub, σ z = τ z) → Φ σ = Φ τ := by
    intro σ τ h
    dsimp only [Φ]
    congr 1
    funext z
    exact h ⟨z.1, hA_sub z.2⟩ (by simp [A_sub, restrSet, z.2])
  have hrew : (∑ σ₃ : Cfg ↥ℒ,
        if ∀ x ∈ X₃, σ₃ x = 0 then
          G_A (fun z : ↥A_free => (mkConf X₃ σ₃ ⟨z.1, hA_sub z.2⟩).getD 0) *
            ‖layerSpinFactor A_free ξ (mkConf X₃ σ₃)‖ ^ 2
        else 0) =
      ∑ σ₃ : Cfg ↥ℒ,
        if ∀ z, z ∉ A_sub ∪ S → σ₃ z = 0 then
          Φ σ₃ * ∏ z ∈ S, ‖ξ z.1 (σ₃ z)‖ ^ 2
        else 0 := by
    refine Finset.sum_congr rfl fun σ₃ _ => ?_
    have hc : (∀ x ∈ X₃, σ₃ x = 0) ↔ (∀ z, z ∉ A_sub ∪ S → σ₃ z = 0) :=
      forall_congr' fun z => imp_congr_left (hAS_compl z).symm
    by_cases h0 : ∀ x ∈ X₃, σ₃ x = 0
    · rw [ite_eq_left h0, ite_eq_left (hc.mp h0)]
      have hGA : (fun z : ↥A_free => (mkConf X₃ σ₃ ⟨z.1, hA_sub z.2⟩).getD 0) =
          fun z : ↥A_free => σ₃ ⟨z.1, hA_sub z.2⟩ := by
        funext z
        have hnotX : (⟨z.1, hA_sub z.2⟩ : ↥ℒ) ∉ X₃ := fun hm => hX₃ _ hm z.2
        simp [mkConf, hnotX]
      rw [hGA]
      congr 1
      unfold layerSpinFactor
      rw [norm_prod, ← Finset.prod_pow]
      calc (∏ z : ↥ℒ, ‖if z.1 ∈ A_free ∨ mkConf X₃ σ₃ z = none then (1 : ℂ)
              else ξ z.1 ((mkConf X₃ σ₃ z).getD 0)‖ ^ 2)
          = ∏ z : ↥ℒ, if z ∈ S then ‖ξ z.1 (σ₃ z)‖ ^ 2 else 1 := by
            refine Finset.prod_congr rfl fun z _ => ?_
            by_cases hzS : z ∈ S
            · have hnu := Finset.mem_compl.mp hzS
              have hnotA : z.1 ∉ A_free := fun hA =>
                hnu (Finset.mem_union_left X₃ (by simp [A_sub, restrSet, hA]))
              have hnotX : z ∉ X₃ := fun hX => hnu (Finset.mem_union_right A_sub hX)
              simp [hzS, hnotA, mkConf, hnotX]
            · have hmem : z ∈ A_sub ∪ X₃ := by simpa only [S,Finset.mem_compl,not_not] using hzS
              rcases Finset.mem_union.mp hmem with hzA | hzX
              · have hA' : z.1 ∈ A_free := by simpa [A_sub, restrSet] using hzA
                simp [hzS, hA']
              · simp [hzS, mkConf, hzX]
        _ = ∏ z ∈ S, ‖ξ z.1 (σ₃ z)‖ ^ 2 := by
            rw [← Finset.prod_filter]
            congr 1
            ext z; simp
    · rw [ite_eq_right h0, ite_eq_right (fun h => h0 (hc.mpr h))]
  rw [hrew, sum_cfg_peel A_sub S hd Φ hΦ (fun z s => ‖ξ z.1 s‖ ^ 2)]
  have hprod1 : (∏ z ∈ S, ∑ s : Fin 2, ‖ξ z.1 s‖ ^ 2) = 1 := by
    refine Finset.prod_eq_one fun z hzS => ?_
    have hnotA : z.1 ∉ A_free := fun hA =>
      (Finset.mem_compl.mp hzS) (Finset.mem_union_left X₃ (by simp [A_sub, restrSet, hA]))
    exact hξ_unit z.1 z.2 hnotA
  rw [hprod1, mul_one, sum_cfg_on_finset A_sub Φ]
  let eA : ↥A_free ≃ ↥A_sub :=
    { toFun := fun z => ⟨⟨z.1, hA_sub z.2⟩, by simp [A_sub, restrSet, z.2]⟩
      invFun := fun z => ⟨z.1.1, by simpa [A_sub, restrSet] using z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eCfg : Cfg ↥A_sub ≃ Cfg ↥A_free :=
    { toFun := fun τ z => τ (eA z)
      invFun := fun τ z => τ (eA.symm z)
      left_inv := fun τ => by funext z; simp
      right_inv := fun τ => by funext z; simp }
  rw [← eCfg.sum_comp]
  refine Finset.sum_congr rfl fun τ _ => ?_
  dsimp only [Φ, eCfg]
  congr 1
  funext z
  have hz_mem : (⟨z.1, hA_sub z.2⟩ : ↥ℒ) ∈ A_sub := by simp [A_sub, restrSet, z.2]
  simp [extendZero, hz_mem, eA]

/-- Normalized spin sum over `layer I I'` for fixed `holes η₃ = X₃` disjoint from `A_free`. -/
lemma sum_layer_conf_norm {I I' A_free : Region d L}
    (hA_sub : A_free ⊆ layer I I')
    {κ_A : Type} [Fintype κ_A]
    {η_free : Cfg ↥A_free → EuclideanSpace ℂ κ_A}
    (hη_unit : (∑ τ : Cfg ↥A_free, ‖η_free τ‖ ^ 2) = 1)
    {ξ : Sites d L → Spinor}
    (hξ_unit : ∀ z ∈ layer I I', z ∉ A_free → sq2 (ξ z) = 1)
    {X₃ : Finset ↥(layer I I')} (hX₃ : ∀ z ∈ X₃, z.1 ∉ A_free) :
    (∑ η₃ : TJConf ↥(layer I I'),
        if holes η₃ = X₃ then
          (∑ k_A : κ_A, ‖η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A‖ ^ 2) *
            ‖layerSpinFactor A_free ξ η₃‖ ^ 2
        else 0) = 1 := by
  have hnorm : ∀ τ : Cfg ↥A_free, (∑ k_A : κ_A, ‖η_free τ k_A‖ ^ 2) = ‖η_free τ‖ ^ 2 :=
    fun τ => (PiLp.norm_sq_eq_of_L2 _ _).symm
  simp_rw [hnorm]
  rw [sum_layer_conf_spin hA_sub hξ_unit hX₃ (fun τ => ‖η_free τ‖ ^ 2)]
  exact hη_unit

set_option maxHeartbeats 1000000 in
/-- **Identity (a): Real part of the reduced state of `jointWaveFixed` on `I`**. -/
theorem jointWaveFixed_reducedDensity_I {I I' : Region d L} (hdisj : Disjoint I I')
    {κ₁ κ₂ κ_A : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κ_A]
    (ψ₁ : κ₁ → TJConf ↥I → Fock ↥Iᶜ)
    (ψ₂ : κ₂ → TJConf ↥I' → Fock ↥I'ᶜ)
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
    (hξ_unit : ∀ z ∈ layer I I', z ∉ A_free → sq2 (ξ z) = 1)
    (η₁ η₁' : TJConf ↥I) :
    reducedDensity I
        (jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A_free η_free ξ)
        η₁ η₁' =
      nsqSide ψ₂ * sideReducedDensity ψ₁ η₁ η₁' := by
  let Ξ := jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A_free η_free ξ
  let mix := seaInput hγ₀ h1γ₀
  let wS := seaWeight mix
  let FS := seaDet mix
  have hw_nn : ∀ S, 0 ≤ wS S := (sea_spec mix).1
  have hw_sum : (∑ S, wS S) = 1 := (sea_spec mix).2.1
  have hFS_unit : ∀ S, ‖FS S‖ = 1 := (sea_spec mix).2.2.2.1
  let V_ℒ := layerDefectIso hT₁ hT₂ φ φ' ψ hw
  have hV : V_ℒᴴ * V_ℒ = 1 := layerDefectIso_isometry hT₁ hT₂ φ φ' ψ hw
  unfold reducedDensity
  rw [Pinned.sum_joinT (complSiteEquivI hdisj)]
  simp_rw [joinT_complSiteEquivI hdisj]
  have hslice : ∀ η₂ : TJConf ↥I',
      (∑ η₃ : TJConf ↥(layer I I'),
        regionGauge I (triJoinT hdisj η₁ η₂ η₃) *
          regionGauge I (triJoinT hdisj η₁' η₂ η₃) *
          ⟪Ξ (triJoinT hdisj η₁ η₂ η₃), Ξ (triJoinT hdisj η₁' η₂ η₃)⟫_ℝ) =
      (∑ i₂ : κ₂, ‖ψ₂ i₂ η₂‖ ^ 2) * sideReducedDensity ψ₁ η₁ η₁' := by
    intro η₂
    have hfib : (∑ η₃ : TJConf ↥(layer I I'),
          regionGauge I (triJoinT hdisj η₁ η₂ η₃) *
            regionGauge I (triJoinT hdisj η₁' η₂ η₃) *
            ⟪Ξ (triJoinT hdisj η₁ η₂ η₃), Ξ (triJoinT hdisj η₁' η₂ η₃)⟫_ℝ) =
        ∑ X₃ : Finset ↥(layer I I'), ∑ η₃ : TJConf ↥(layer I I'),
          if holes η₃ = X₃ then
            regionGauge I (triJoinT hdisj η₁ η₂ η₃) *
              regionGauge I (triJoinT hdisj η₁' η₂ η₃) *
              ⟪Ξ (triJoinT hdisj η₁ η₂ η₃), Ξ (triJoinT hdisj η₁' η₂ η₃)⟫_ℝ
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η₃ _ => ?_
      simp
    rw [hfib]
    have hX₃_term : ∀ X₃ : Finset ↥(layer I I'),
        (∑ η₃ : TJConf ↥(layer I I'),
          if holes η₃ = X₃ then
            regionGauge I (triJoinT hdisj η₁ η₂ η₃) *
              regionGauge I (triJoinT hdisj η₁' η₂ η₃) *
              ⟪Ξ (triJoinT hdisj η₁ η₂ η₃), Ξ (triJoinT hdisj η₁' η₂ η₃)⟫_ℝ
          else 0) =
        ∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
          wS S *
          (∑ Z_def : Finset ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I')),
            (conj (unwrapWedge
                (secondQuant V_ℒ
                  (fockWedge
                    (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                    (FS S))) X₃ Z_def) *
              unwrapWedge
                (secondQuant V_ℒ
                  (fockWedge
                    (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁')) (ψ₂ i₂ η₂))
                    (FS S))) X₃ Z_def).re) := by
      intro X₃
      by_cases hX_free : ∀ z ∈ X₃, z.1 ∉ A_free
      · have hpt : ∀ η₃ : TJConf ↥(layer I I'), holes η₃ = X₃ →
            regionGauge I (triJoinT hdisj η₁ η₂ η₃) *
              regionGauge I (triJoinT hdisj η₁' η₂ η₃) *
              ⟪Ξ (triJoinT hdisj η₁ η₂ η₃), Ξ (triJoinT hdisj η₁' η₂ η₃)⟫_ℝ =
            ((∑ k_A : κ_A,
                ‖η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A‖ ^ 2) *
              ‖layerSpinFactor A_free ξ η₃‖ ^ 2) *
            (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
              wS S *
              ∑ Z_def : Finset ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I')),
                (conj (unwrapWedge
                    (secondQuant V_ℒ
                      (fockWedge
                        (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                        (FS S))) X₃ Z_def) *
                  unwrapWedge
                    (secondQuant V_ℒ
                      (fockWedge
                        (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁')) (ψ₂ i₂ η₂))
                        (FS S))) X₃ Z_def).re) := by
          intro η₃ hη₃
          have hd1 : Disjoint (holes (triJoinT hdisj η₁ η₂ η₃)) A_free :=
            (disjoint_holes_triJoinT_iff hdisj hA_sub η₁ η₂ η₃).mpr (hη₃ ▸ hX_free)
          have hd2 : Disjoint (holes (triJoinT hdisj η₁' η₂ η₃)) A_free :=
            (disjoint_holes_triJoinT_iff hdisj hA_sub η₁' η₂ η₃).mpr (hη₃ ▸ hX_free)
          have hgc := regionGauge_mul_triGauge_I_cancel hdisj η₁ η₁' η₂ η₃
          have hfree_eq : (fun z : ↥A_free => (triJoinT hdisj η₁ η₂ η₃ z.1).getD 0) =
              fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0 := by
            funext z
            exact congrArg (fun o => o.getD 0)
              (Tensor.joinT_inr (triEquiv hdisj) _ η₃ ⟨z.1, hA_sub z.2⟩)
          have hfree_eq' : (fun z : ↥A_free => (triJoinT hdisj η₁' η₂ η₃ z.1).getD 0) =
              fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0 := by
            funext z
            exact congrArg (fun o => o.getD 0)
              (Tensor.joinT_inr (triEquiv hdisj) _ η₃ ⟨z.1, hA_sub z.2⟩)
          rw [euclid_inner_real_eq_re, PiLp.inner_apply, Complex.re_sum, sum_jointAuxIdx]
          have hΞ1 : ∀ (i₁ : κ₁) (i₂ : κ₂) (S : Finset ↥(layer I I'))
              (Z_def : Finset ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I'))) (k_A : κ_A),
              Ξ (triJoinT hdisj η₁ η₂ η₃) (i₁, i₂, S, Z_def, k_A) =
                (triGauge hdisj (triJoinT hdisj η₁ η₂ η₃) : ℂ) *
                  (Real.sqrt (wS S) : ℂ) *
                  unwrapWedge
                    (secondQuant V_ℒ
                      (fockWedge
                        (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                        (FS S))) X₃ Z_def *
                  layerSpinFactor A_free ξ η₃ *
                  η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A := by
            intro i₁ i₂ S Z_def k_A
            dsimp only [Ξ, jointWaveFixed]
            rw [ite_eq_left hd1, restrConf_I_triJoinT, restrConf_I'_triJoinT,
              restrConf_layer_triJoinT, hη₃, hfree_eq]
          have hΞ2 : ∀ (i₁ : κ₁) (i₂ : κ₂) (S : Finset ↥(layer I I'))
              (Z_def : Finset ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I'))) (k_A : κ_A),
              Ξ (triJoinT hdisj η₁' η₂ η₃) (i₁, i₂, S, Z_def, k_A) =
                (triGauge hdisj (triJoinT hdisj η₁' η₂ η₃) : ℂ) *
                  (Real.sqrt (wS S) : ℂ) *
                  unwrapWedge
                    (secondQuant V_ℒ
                      (fockWedge
                        (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁')) (ψ₂ i₂ η₂))
                        (FS S))) X₃ Z_def *
                  layerSpinFactor A_free ξ η₃ *
                  η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A := by
            intro i₁ i₂ S Z_def k_A
            dsimp only [Ξ, jointWaveFixed]
            rw [ite_eq_left hd2, restrConf_I_triJoinT, restrConf_I'_triJoinT,
              restrConf_layer_triJoinT, hη₃, hfree_eq']
          simp only [hΞ1, hΞ2, RCLike.inner_apply]
          have hw_sq : ∀ S, Real.sqrt (wS S) * Real.sqrt (wS S) = wS S :=
            fun S => Real.mul_self_sqrt (hw_nn S)
          have hspin_sq : conj (layerSpinFactor A_free ξ η₃) * layerSpinFactor A_free ξ η₃ =
              ((‖layerSpinFactor A_free ξ η₃‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.conj_mul', Complex.ofReal_pow]
          let normA : ℝ := (∑ k_A : κ_A,
              ‖η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A‖ ^ 2) *
            ‖layerSpinFactor A_free ξ η₃‖ ^ 2
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i₂ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun Z_def _ => ?_

          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k_A _ => ?_
          have hk_sq : conj (η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A) *
              η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A =
              ((‖η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.conj_mul', Complex.ofReal_pow]
          simp only [map_mul, Complex.conj_ofReal]
          set u := unwrapWedge
            (secondQuant V_ℒ
              (fockWedge (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂)) (FS S)))
            X₃ Z_def
          set u' := unwrapWedge
            (secondQuant V_ℒ
              (fockWedge (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁')) (ψ₂ i₂ η₂)) (FS S)))
            X₃ Z_def
          have hprodC :
              (u' * layerSpinFactor A_free ξ η₃ *
                η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A *
                ((triGauge hdisj (triJoinT hdisj η₁' η₂ η₃) : ℂ) * (Real.sqrt (wS S) : ℂ))) *
              (conj u * conj (layerSpinFactor A_free ξ η₃) *
                conj (η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A) *
                ((triGauge hdisj (triJoinT hdisj η₁ η₂ η₃) : ℂ) * (Real.sqrt (wS S) : ℂ))) =
              (((triGauge hdisj (triJoinT hdisj η₁ η₂ η₃) *
                  triGauge hdisj (triJoinT hdisj η₁' η₂ η₃) *
                  wS S *
                  ‖η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A‖ ^ 2 *
                  ‖layerSpinFactor A_free ξ η₃‖ ^ 2 : ℝ) : ℂ)) * (conj u * u') := by
            calc _
                = ((triGauge hdisj (triJoinT hdisj η₁ η₂ η₃) : ℂ) *
                    (triGauge hdisj (triJoinT hdisj η₁' η₂ η₃) : ℂ)) *
                  ((Real.sqrt (wS S) : ℂ) * (Real.sqrt (wS S) : ℂ)) *
                  (conj (η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A) *
                    η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A) *
                  (conj (layerSpinFactor A_free ξ η₃) * layerSpinFactor A_free ξ η₃) *
                  (conj u * u') := by ring
              _ = _ := by
                  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul (Real.sqrt (wS S)),
                    hw_sq S, hk_sq, hspin_sq]
                  push_cast
                  ring
          -- Note exact multiplication order of RCLike.inner_apply:
          have hrc : ((triGauge hdisj (triJoinT hdisj η₁' η₂ η₃) : ℂ) *
                (Real.sqrt (wS S) : ℂ) * u' * layerSpinFactor A_free ξ η₃ *
                η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A) *
              ((triGauge hdisj (triJoinT hdisj η₁ η₂ η₃) : ℂ) *
                (Real.sqrt (wS S) : ℂ) * conj u * conj (layerSpinFactor A_free ξ η₃) *
                conj (η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A)) =
              (((triGauge hdisj (triJoinT hdisj η₁ η₂ η₃) *
                  triGauge hdisj (triJoinT hdisj η₁' η₂ η₃) *
                  wS S *
                  ‖η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A‖ ^ 2 *
                  ‖layerSpinFactor A_free ξ η₃‖ ^ 2 : ℝ) : ℂ)) * (conj u * u') := by
            linear_combination hprodC
          rw [hrc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          linear_combination
            (wS S * ‖η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A‖ ^ 2 *
              ‖layerSpinFactor A_free ξ η₃‖ ^ 2 * (conj u * u').re) * hgc
        calc (∑ η₃ : TJConf ↥(layer I I'),
                if holes η₃ = X₃ then
                  regionGauge I (triJoinT hdisj η₁ η₂ η₃) *
                    regionGauge I (triJoinT hdisj η₁' η₂ η₃) *
                    ⟪Ξ (triJoinT hdisj η₁ η₂ η₃), Ξ (triJoinT hdisj η₁' η₂ η₃)⟫_ℝ
                else 0)
            = (∑ η₃ : TJConf ↥(layer I I'),
                if holes η₃ = X₃ then
                  (∑ k_A : κ_A,
                      ‖η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A‖ ^ 2) *
                    ‖layerSpinFactor A_free ξ η₃‖ ^ 2
                else 0) *
              (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
                wS S *
                ∑ Z_def, (conj (unwrapWedge _ X₃ Z_def) * unwrapWedge _ X₃ Z_def).re) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun η₃ _ => ?_
              by_cases hη₃ : holes η₃ = X₃
              · rw [ite_eq_left hη₃, ite_eq_left hη₃, hpt η₃ hη₃]
              · simp [hη₃]
          _ = _ := by rw [sum_layer_conf_norm hA_sub hη_unit hξ_unit hX_free, one_mul]
      · have hzero1 : ∀ η₃ : TJConf ↥(layer I I'), holes η₃ = X₃ →
            Ξ (triJoinT hdisj η₁ η₂ η₃) = 0 := by
          intro η₃ hη₃
          have hnd : ¬Disjoint (holes (triJoinT hdisj η₁ η₂ η₃)) A_free := by
            rw [disjoint_holes_triJoinT_iff hdisj hA_sub, hη₃]
            exact hX_free
          ext idx
          dsimp only [Ξ, jointWaveFixed]
          rw [ite_eq_right hnd]
          rfl
        have hlhs : (∑ η₃ : TJConf ↥(layer I I'),
              if holes η₃ = X₃ then
                regionGauge I (triJoinT hdisj η₁ η₂ η₃) *
                  regionGauge I (triJoinT hdisj η₁' η₂ η₃) *
                  ⟪Ξ (triJoinT hdisj η₁ η₂ η₃), Ξ (triJoinT hdisj η₁' η₂ η₃)⟫_ℝ
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun η₃ _ => ?_
          by_cases hη₃ : holes η₃ = X₃
          · rw [ite_eq_left hη₃, hzero1 η₃ hη₃, inner_zero_left, mul_zero]
          · exact ite_eq_right hη₃
        have hrhs : (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
              wS S *
              ∑ Z_def : Finset ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I')),
                (conj (unwrapWedge
                    (secondQuant V_ℒ
                      (fockWedge
                        (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                        (FS S))) X₃ Z_def) *
                  unwrapWedge
                    (secondQuant V_ℒ
                      (fockWedge
                        (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁')) (ψ₂ i₂ η₂))
                        (FS S))) X₃ Z_def).re) = 0 := by
          refine Finset.sum_eq_zero fun i₁ _ => Finset.sum_eq_zero fun i₂ _ =>
            Finset.sum_eq_zero fun S _ => ?_
          have hZ : (∑ Z_def : Finset ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I')),
                (conj (unwrapWedge
                    (secondQuant V_ℒ
                      (fockWedge
                        (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                        (FS S))) X₃ Z_def) *
                  unwrapWedge
                    (secondQuant V_ℒ
                      (fockWedge
                        (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁')) (ψ₂ i₂ η₂))
                        (FS S))) X₃ Z_def).re) = 0 := by
            refine Finset.sum_eq_zero fun Z_def _ => ?_
            rw [unwrapWedge_eq_zero_of_mem_free hT₁ hT₂ hw hA_zero
                (fockWedge (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂)) (FS S))
                hX_free Z_def,
              map_zero, zero_mul, Complex.zero_re]
          rw [hZ, mul_zero]
        rw [hlhs, hrhs]
    rw [Finset.sum_congr rfl fun X₃ _ => hX₃_term X₃]
    rw [Finset.sum_comm]
    have hpull : (∑ i₁ : κ₁, ∑ X₃ : Finset ↥(layer I I'), ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
          wS S *
          ∑ Z_def : Finset ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I')),
            (conj (unwrapWedge
                (secondQuant V_ℒ
                  (fockWedge
                    (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                    (FS S))) X₃ Z_def) *
              unwrapWedge
                (secondQuant V_ℒ
                  (fockWedge
                    (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁')) (ψ₂ i₂ η₂))
                    (FS S))) X₃ Z_def).re) =
        ∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
          wS S * (⟪ψ₁ i₁ η₁, ψ₁ i₁ η₁'⟫_ℂ).re * ‖ψ₂ i₂ η₂‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.mul_sum]
      have hparseval := congrArg Complex.re
        (sum_unwrapWedge_conj_mul
          (secondQuant V_ℒ
            (fockWedge (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂)) (FS S)))
          (secondQuant V_ℒ
            (fockWedge (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁')) (ψ₂ i₂ η₂)) (FS S))))
      simp only [Complex.re_sum] at hparseval
      rw [hparseval, secondQuant_inner hV, fockWedge_inner, fockWedge_inner,
        parityPow_inner, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        hFS_unit S, RCLike.ofReal_one, one_pow, mul_one,
        RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    rw [hpull]
    calc (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
            wS S * (⟪ψ₁ i₁ η₁, ψ₁ i₁ η₁'⟫_ℂ).re * ‖ψ₂ i₂ η₂‖ ^ 2)
        = ∑ i₁ : κ₁, ∑ i₂ : κ₂,
            ((∑ S : Finset ↥(layer I I'), wS S) *
              (⟪ψ₁ i₁ η₁, ψ₁ i₁ η₁'⟫_ℂ).re * ‖ψ₂ i₂ η₂‖ ^ 2) :=
          Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => by
            simp_rw [mul_assoc, ← Finset.sum_mul]
      _ = (∑ i₂ : κ₂, ‖ψ₂ i₂ η₂‖ ^ 2) * sideReducedDensity ψ₁ η₁ η₁' := by
          simp_rw [hw_sum, one_mul]
          unfold sideReducedDensity
          rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i₂ _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i₁ _ => mul_comm _ _
  rw [Finset.sum_congr rfl fun η₂ _ => hslice η₂, ← Finset.sum_mul]
  rfl

set_option maxHeartbeats 1000000 in
/-- **Total squared norm of `jointWaveFixed`**: `nsq Ξ = nsqSide ψ₁ * nsqSide ψ₂`. -/
theorem jointWaveFixed_nsq {I I' : Region d L} (hdisj : Disjoint I I')
    {κ₁ κ₂ κ_A : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κ_A]
    (ψ₁ : κ₁ → TJConf ↥I → Fock ↥Iᶜ)
    (ψ₂ : κ₂ → TJConf ↥I' → Fock ↥I'ᶜ)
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
    nsq (jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A_free η_free ξ) =
      nsqSide ψ₁ * nsqSide ψ₂ := by
  rw [nsq_eq_sum_reducedDensity I]
  rw [Finset.sum_congr rfl fun η₁ _ =>
    jointWaveFixed_reducedDensity_I hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw
      hγ₀ h1γ₀ hA_sub hA_zero hη_unit hξ_unit η₁ η₁]
  rw [← Finset.mul_sum, mul_comm]
  refine congrArg (· * nsqSide ψ₂) ?_
  unfold sideReducedDensity nsqSide
  refine Finset.sum_congr rfl fun η₁ _ => Finset.sum_congr rfl fun i₁ _ => ?_
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re]

set_option maxHeartbeats 1000000 in
/-- **Identity (b): Real part of the reduced state of `jointWaveFixed` on `I'`**. -/
theorem jointWaveFixed_reducedDensity_I' {I I' : Region d L} (hdisj : Disjoint I I')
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
    (hξ_unit : ∀ z ∈ layer I I', z ∉ A_free → sq2 (ξ z) = 1)
    (η₂ η₂' : TJConf ↥I') :
    reducedDensity I'
        (jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A_free η_free ξ)
        η₂ η₂' =
      nsqSide ψ₁ * sideReducedDensity ψ₂ η₂ η₂' := by
  let Ξ := jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A_free η_free ξ
  let mix := seaInput hγ₀ h1γ₀
  let wS := seaWeight mix
  let FS := seaDet mix
  have hw_nn : ∀ S, 0 ≤ wS S := (sea_spec mix).1
  have hw_sum : (∑ S, wS S) = 1 := (sea_spec mix).2.1
  have hFS_unit : ∀ S, ‖FS S‖ = 1 := (sea_spec mix).2.2.2.1
  let V_ℒ := layerDefectIso hT₁ hT₂ φ φ' ψ hw
  have hV : V_ℒᴴ * V_ℒ = 1 := layerDefectIso_isometry hT₁ hT₂ φ φ' ψ hw
  unfold reducedDensity
  rw [Pinned.sum_joinT (complSiteEquivI' hdisj)]
  simp_rw [joinT_complSiteEquivI' hdisj]
  have hslice : ∀ η₁ : TJConf ↥I,
      (∑ η₃ : TJConf ↥(layer I I'),
        regionGauge I' (triJoinT hdisj η₁ η₂ η₃) *
          regionGauge I' (triJoinT hdisj η₁ η₂' η₃) *
          ⟪Ξ (triJoinT hdisj η₁ η₂ η₃), Ξ (triJoinT hdisj η₁ η₂' η₃)⟫_ℝ) =
      (∑ i₁ : κ₁, ‖ψ₁ i₁ η₁‖ ^ 2) * sideReducedDensity ψ₂ η₂ η₂' := by
    intro η₁
    have hfib : (∑ η₃ : TJConf ↥(layer I I'),
          regionGauge I' (triJoinT hdisj η₁ η₂ η₃) *
            regionGauge I' (triJoinT hdisj η₁ η₂' η₃) *
            ⟪Ξ (triJoinT hdisj η₁ η₂ η₃), Ξ (triJoinT hdisj η₁ η₂' η₃)⟫_ℝ) =
        ∑ X₃ : Finset ↥(layer I I'), ∑ η₃ : TJConf ↥(layer I I'),
          if holes η₃ = X₃ then
            regionGauge I' (triJoinT hdisj η₁ η₂ η₃) *
              regionGauge I' (triJoinT hdisj η₁ η₂' η₃) *
              ⟪Ξ (triJoinT hdisj η₁ η₂ η₃), Ξ (triJoinT hdisj η₁ η₂' η₃)⟫_ℝ
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η₃ _ => ?_
      simp
    rw [hfib]
    let gpar : ℝ := (-1 : ℝ) ^ ((holes η₁).card * (holes η₂).card) *
      (-1 : ℝ) ^ ((holes η₁).card * (holes η₂').card)
    have hX₃_term : ∀ X₃ : Finset ↥(layer I I'),
        (∑ η₃ : TJConf ↥(layer I I'),
          if holes η₃ = X₃ then
            regionGauge I' (triJoinT hdisj η₁ η₂ η₃) *
              regionGauge I' (triJoinT hdisj η₁ η₂' η₃) *
              ⟪Ξ (triJoinT hdisj η₁ η₂ η₃), Ξ (triJoinT hdisj η₁ η₂' η₃)⟫_ℝ
          else 0) =
        ∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
          gpar * wS S *
          (∑ Z_def : Finset ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I')),
            (conj (unwrapWedge
                (secondQuant V_ℒ
                  (fockWedge
                    (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                    (FS S))) X₃ Z_def) *
              unwrapWedge
                (secondQuant V_ℒ
                  (fockWedge
                    (fockWedge (parityPow (holes η₂').card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂'))
                    (FS S))) X₃ Z_def).re) := by
      intro X₃
      by_cases hX_free : ∀ z ∈ X₃, z.1 ∉ A_free
      · have hpt : ∀ η₃ : TJConf ↥(layer I I'), holes η₃ = X₃ →
            regionGauge I' (triJoinT hdisj η₁ η₂ η₃) *
              regionGauge I' (triJoinT hdisj η₁ η₂' η₃) *
              ⟪Ξ (triJoinT hdisj η₁ η₂ η₃), Ξ (triJoinT hdisj η₁ η₂' η₃)⟫_ℝ =
            ((∑ k_A : κ_A,
                ‖η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A‖ ^ 2) *
              ‖layerSpinFactor A_free ξ η₃‖ ^ 2) *
            (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
              gpar * wS S *
              ∑ Z_def : Finset ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I')),
                (conj (unwrapWedge
                    (secondQuant V_ℒ
                      (fockWedge
                        (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                        (FS S))) X₃ Z_def) *
                  unwrapWedge
                    (secondQuant V_ℒ
                      (fockWedge
                        (fockWedge (parityPow (holes η₂').card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂'))
                        (FS S))) X₃ Z_def).re) := by
          intro η₃ hη₃
          have hd1 : Disjoint (holes (triJoinT hdisj η₁ η₂ η₃)) A_free :=
            (disjoint_holes_triJoinT_iff hdisj hA_sub η₁ η₂ η₃).mpr (hη₃ ▸ hX_free)
          have hd2 : Disjoint (holes (triJoinT hdisj η₁ η₂' η₃)) A_free :=
            (disjoint_holes_triJoinT_iff hdisj hA_sub η₁ η₂' η₃).mpr (hη₃ ▸ hX_free)
          have hgc : (regionGauge I' (triJoinT hdisj η₁ η₂ η₃) *
                triGauge hdisj (triJoinT hdisj η₁ η₂ η₃)) *
              (regionGauge I' (triJoinT hdisj η₁ η₂' η₃) *
                triGauge hdisj (triJoinT hdisj η₁ η₂' η₃)) = gpar := by
            unfold regionGauge triGauge
            rw [holes_triJoinT, holes_triJoinT,
              regionGauge_mul_triGauge_I'_parity hdisj (holes η₁) (holes η₂),
              regionGauge_mul_triGauge_I'_parity hdisj (holes η₁) (holes η₂')]
            let X₀ := triJoinS hdisj (holes η₁) ∅ (holes η₃)
            dsimp only [gpar]
            linear_combination
              (gpar * (pairGauge (stdSign (Sites d L)) (triSign hdisj) X₀ *
                pairGauge (stdSign (Sites d L)) (triSign hdisj) X₀)) *
                pairGauge_sq (stdSign (Sites d L)) (regionGlueSign I') X₀ +
              gpar * pairGauge_sq (stdSign (Sites d L)) (triSign hdisj) X₀
          have hfree_eq : (fun z : ↥A_free => (triJoinT hdisj η₁ η₂ η₃ z.1).getD 0) =
              fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0 := by
            funext z
            exact congrArg (fun o => o.getD 0)
              (Tensor.joinT_inr (triEquiv hdisj) _ η₃ ⟨z.1, hA_sub z.2⟩)
          have hfree_eq' : (fun z : ↥A_free => (triJoinT hdisj η₁ η₂' η₃ z.1).getD 0) =
              fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0 := by
            funext z
            exact congrArg (fun o => o.getD 0)
              (Tensor.joinT_inr (triEquiv hdisj) _ η₃ ⟨z.1, hA_sub z.2⟩)
          rw [euclid_inner_real_eq_re, PiLp.inner_apply, Complex.re_sum, sum_jointAuxIdx]
          have hΞ1 : ∀ (i₁ : κ₁) (i₂ : κ₂) (S : Finset ↥(layer I I'))
              (Z_def : Finset ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I'))) (k_A : κ_A),
              Ξ (triJoinT hdisj η₁ η₂ η₃) (i₁, i₂, S, Z_def, k_A) =
                (triGauge hdisj (triJoinT hdisj η₁ η₂ η₃) : ℂ) *
                  (Real.sqrt (wS S) : ℂ) *
                  unwrapWedge
                    (secondQuant V_ℒ
                      (fockWedge
                        (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                        (FS S))) X₃ Z_def *
                  layerSpinFactor A_free ξ η₃ *
                  η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A := by
            intro i₁ i₂ S Z_def k_A
            dsimp only [Ξ, jointWaveFixed]
            rw [ite_eq_left hd1, restrConf_I_triJoinT, restrConf_I'_triJoinT,
              restrConf_layer_triJoinT, hη₃, hfree_eq]
          have hΞ2 : ∀ (i₁ : κ₁) (i₂ : κ₂) (S : Finset ↥(layer I I'))
              (Z_def : Finset ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I'))) (k_A : κ_A),
              Ξ (triJoinT hdisj η₁ η₂' η₃) (i₁, i₂, S, Z_def, k_A) =
                (triGauge hdisj (triJoinT hdisj η₁ η₂' η₃) : ℂ) *
                  (Real.sqrt (wS S) : ℂ) *
                  unwrapWedge
                    (secondQuant V_ℒ
                      (fockWedge
                        (fockWedge (parityPow (holes η₂').card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂'))
                        (FS S))) X₃ Z_def *
                  layerSpinFactor A_free ξ η₃ *
                  η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A := by
            intro i₁ i₂ S Z_def k_A
            dsimp only [Ξ, jointWaveFixed]
            rw [ite_eq_left hd2, restrConf_I_triJoinT, restrConf_I'_triJoinT,
              restrConf_layer_triJoinT, hη₃, hfree_eq']
          simp only [hΞ1, hΞ2, RCLike.inner_apply]
          have hw_sq : ∀ S, Real.sqrt (wS S) * Real.sqrt (wS S) = wS S :=
            fun S => Real.mul_self_sqrt (hw_nn S)
          have hspin_sq : conj (layerSpinFactor A_free ξ η₃) * layerSpinFactor A_free ξ η₃ =
              ((‖layerSpinFactor A_free ξ η₃‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.conj_mul', Complex.ofReal_pow]
          let normA : ℝ := (∑ k_A : κ_A,
              ‖η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A‖ ^ 2) *
            ‖layerSpinFactor A_free ξ η₃‖ ^ 2
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i₂ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun Z_def _ => ?_

          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k_A _ => ?_
          have hk_sq : conj (η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A) *
              η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A =
              ((‖η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.conj_mul', Complex.ofReal_pow]
          simp only [map_mul, Complex.conj_ofReal]
          set u := unwrapWedge
            (secondQuant V_ℒ
              (fockWedge (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂)) (FS S)))
            X₃ Z_def
          set u' := unwrapWedge
            (secondQuant V_ℒ
              (fockWedge (fockWedge (parityPow (holes η₂').card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂')) (FS S)))
            X₃ Z_def
          have hrc : ((triGauge hdisj (triJoinT hdisj η₁ η₂' η₃) : ℂ) *
                (Real.sqrt (wS S) : ℂ) * u' * layerSpinFactor A_free ξ η₃ *
                η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A) *
              ((triGauge hdisj (triJoinT hdisj η₁ η₂ η₃) : ℂ) *
                (Real.sqrt (wS S) : ℂ) * conj u * conj (layerSpinFactor A_free ξ η₃) *
                conj (η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A)) =
              (((triGauge hdisj (triJoinT hdisj η₁ η₂ η₃) *
                  triGauge hdisj (triJoinT hdisj η₁ η₂' η₃) *
                  wS S *
                  ‖η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A‖ ^ 2 *
                  ‖layerSpinFactor A_free ξ η₃‖ ^ 2 : ℝ) : ℂ)) * (conj u * u') := by
            calc _
                = ((triGauge hdisj (triJoinT hdisj η₁ η₂ η₃) : ℂ) *
                    (triGauge hdisj (triJoinT hdisj η₁ η₂' η₃) : ℂ)) *
                  ((Real.sqrt (wS S) : ℂ) * (Real.sqrt (wS S) : ℂ)) *
                  (conj (η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A) *
                    η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A) *
                  (conj (layerSpinFactor A_free ξ η₃) * layerSpinFactor A_free ξ η₃) *
                  (conj u * u') := by ring
              _ = _ := by
                  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul (Real.sqrt (wS S)),
                    hw_sq S, hk_sq, hspin_sq]
                  push_cast
                  ring
          rw [hrc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          linear_combination
            (wS S * ‖η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A‖ ^ 2 *
              ‖layerSpinFactor A_free ξ η₃‖ ^ 2 * (conj u * u').re) * hgc
        calc (∑ η₃ : TJConf ↥(layer I I'),
                if holes η₃ = X₃ then
                  regionGauge I' (triJoinT hdisj η₁ η₂ η₃) *
                    regionGauge I' (triJoinT hdisj η₁ η₂' η₃) *
                    ⟪Ξ (triJoinT hdisj η₁ η₂ η₃), Ξ (triJoinT hdisj η₁ η₂' η₃)⟫_ℝ
                else 0)
            = (∑ η₃ : TJConf ↥(layer I I'),
                if holes η₃ = X₃ then
                  (∑ k_A : κ_A,
                      ‖η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) k_A‖ ^ 2) *
                    ‖layerSpinFactor A_free ξ η₃‖ ^ 2
                else 0) *
              (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
                gpar * wS S *
                ∑ Z_def, (conj (unwrapWedge _ X₃ Z_def) * unwrapWedge _ X₃ Z_def).re) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun η₃ _ => ?_
              by_cases hη₃ : holes η₃ = X₃
              · rw [ite_eq_left hη₃, ite_eq_left hη₃, hpt η₃ hη₃]
              · simp [hη₃]
          _ = _ := by rw [sum_layer_conf_norm hA_sub hη_unit hξ_unit hX_free, one_mul]
      · have hzero1 : ∀ η₃ : TJConf ↥(layer I I'), holes η₃ = X₃ →
            Ξ (triJoinT hdisj η₁ η₂ η₃) = 0 := by
          intro η₃ hη₃
          have hnd : ¬Disjoint (holes (triJoinT hdisj η₁ η₂ η₃)) A_free := by
            rw [disjoint_holes_triJoinT_iff hdisj hA_sub, hη₃]
            exact hX_free
          ext idx
          dsimp only [Ξ, jointWaveFixed]
          rw [ite_eq_right hnd]
          rfl
        have hlhs : (∑ η₃ : TJConf ↥(layer I I'),
              if holes η₃ = X₃ then
                regionGauge I' (triJoinT hdisj η₁ η₂ η₃) *
                  regionGauge I' (triJoinT hdisj η₁ η₂' η₃) *
                  ⟪Ξ (triJoinT hdisj η₁ η₂ η₃), Ξ (triJoinT hdisj η₁ η₂' η₃)⟫_ℝ
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun η₃ _ => ?_
          by_cases hη₃ : holes η₃ = X₃
          · rw [ite_eq_left hη₃, hzero1 η₃ hη₃, inner_zero_left, mul_zero]
          · exact ite_eq_right hη₃
        have hrhs : (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
              gpar * wS S *
              ∑ Z_def : Finset ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I')),
                (conj (unwrapWedge
                    (secondQuant V_ℒ
                      (fockWedge
                        (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                        (FS S))) X₃ Z_def) *
                  unwrapWedge
                    (secondQuant V_ℒ
                      (fockWedge
                        (fockWedge (parityPow (holes η₂').card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂'))
                        (FS S))) X₃ Z_def).re) = 0 := by
          refine Finset.sum_eq_zero fun i₁ _ => Finset.sum_eq_zero fun i₂ _ =>
            Finset.sum_eq_zero fun S _ => ?_
          have hZ : (∑ Z_def : Finset ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I')),
                (conj (unwrapWedge
                    (secondQuant V_ℒ
                      (fockWedge
                        (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                        (FS S))) X₃ Z_def) *
                  unwrapWedge
                    (secondQuant V_ℒ
                      (fockWedge
                        (fockWedge (parityPow (holes η₂').card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂'))
                        (FS S))) X₃ Z_def).re) = 0 := by
            refine Finset.sum_eq_zero fun Z_def _ => ?_
            rw [unwrapWedge_eq_zero_of_mem_free hT₁ hT₂ hw hA_zero
                (fockWedge (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂)) (FS S))
                hX_free Z_def,
              map_zero, zero_mul, Complex.zero_re]
          rw [hZ, mul_zero]
        rw [hlhs, hrhs]
    rw [Finset.sum_congr rfl fun X₃ _ => hX₃_term X₃]
    rw [Finset.sum_comm]
    have hpull : (∑ i₁ : κ₁, ∑ X₃ : Finset ↥(layer I I'), ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
          gpar * wS S *
          ∑ Z_def : Finset ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I')),
            (conj (unwrapWedge
                (secondQuant V_ℒ
                  (fockWedge
                    (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                    (FS S))) X₃ Z_def) *
              unwrapWedge
                (secondQuant V_ℒ
                  (fockWedge
                    (fockWedge (parityPow (holes η₂').card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂'))
                    (FS S))) X₃ Z_def).re) =
        ∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
          wS S * ‖ψ₁ i₁ η₁‖ ^ 2 * (⟪ψ₂ i₂ η₂, ψ₂ i₂ η₂'⟫_ℂ).re := by
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.mul_sum]
      have hparseval := congrArg Complex.re
        (sum_unwrapWedge_conj_mul
          (secondQuant V_ℒ
            (fockWedge (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂)) (FS S)))
          (secondQuant V_ℒ
            (fockWedge (fockWedge (parityPow (holes η₂').card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂')) (FS S))))
      simp only [Complex.re_sum] at hparseval
      rw [hparseval, secondQuant_inner hV, fockWedge_inner, fockWedge_inner,
        inner_self_eq_norm_sq_to_K (FS S), hFS_unit S, RCLike.ofReal_one, one_pow, mul_one]
      by_cases hcard : (holes η₂).card = (holes η₂').card
      · have hg1 : gpar = 1 := by
          dsimp only [gpar]
          rw [hcard, ← mul_pow]; norm_num
        rw [hg1, one_mul, hcard, parityPow_inner, inner_self_eq_norm_sq_to_K,
          RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      · rw [hsec₂.inner_eq_zero_of_card_ne i₂ hcard, mul_zero, Complex.zero_re,
          mul_zero, mul_zero]
    rw [hpull]
    calc (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
            wS S * ‖ψ₁ i₁ η₁‖ ^ 2 * (⟪ψ₂ i₂ η₂, ψ₂ i₂ η₂'⟫_ℂ).re)
        = ∑ i₁ : κ₁, ∑ i₂ : κ₂,
            ((∑ S : Finset ↥(layer I I'), wS S) *
              ‖ψ₁ i₁ η₁‖ ^ 2 * (⟪ψ₂ i₂ η₂, ψ₂ i₂ η₂'⟫_ℂ).re) :=
          Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => by
            simp_rw [mul_assoc, ← Finset.sum_mul]
      _ = (∑ i₁ : κ₁, ‖ψ₁ i₁ η₁‖ ^ 2) * sideReducedDensity ψ₂ η₂ η₂' := by
          simp_rw [hw_sum, one_mul]
          unfold sideReducedDensity
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i₁ _ => (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_congr rfl fun η₁ _ => hslice η₁, ← Finset.sum_mul]
  rfl

/-- **Identity (c1): Zero hole occupation on any subregion `D ⊆ A_free`**. -/
theorem jointWaveFixed_occupation_free {I I' : Region d L} (hdisj : Disjoint I I')
    {κ₁ κ₂ κ_A : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κ_A]
    (ψ₁ : κ₁ → TJConf ↥I → Fock ↥Iᶜ)
    (ψ₂ : κ₂ → TJConf ↥I' → Fock ↥I'ᶜ)
    {T₁ : Matrix ↥(layer I I') ↥Iᶜ ℂ} (hT₁ : (1 - T₁ * T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer I I') ↥I'ᶜ ℂ} (hT₂ : (1 - T₂ * T₂ᴴ).PosSemidef)
    (φ φ' ψ : Sites d L → ℝ)
    (hw : ∀ z ∈ layer I I', (φ z) ^ 2 + (ψ z) ^ 2 + (φ' z) ^ 2 ≤ 1)
    {γ₀ : Matrix ↥(layer I I') ↥(layer I I') ℂ}
    (hγ₀ : γ₀.PosSemidef) (h1γ₀ : (1 - γ₀).PosSemidef)
    (A_free : Region d L)
    (η_free : Cfg ↥A_free → EuclideanSpace ℂ κ_A)
    (ξ : Sites d L → Spinor)
    {D : Region d L} (hDA : D ⊆ A_free) :
    occupation d D
        (jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A_free η_free ξ) = 0 := by
  unfold occupation
  refine Finset.sum_eq_zero fun η _ => ?_
  by_cases hd : Disjoint (holes η) A_free
  · have hemp : holes η ∩ D = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_right hDA)
    simp [hemp]
  · have hz : jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A_free η_free ξ η = 0 := by
      ext idx
      dsimp only [jointWaveFixed]
      rw [ite_eq_right hd]
      rfl
    simp [hz]

set_option maxHeartbeats 1400000 in
/-- **Identity (c2): Exact singlet expectation on any subregion `D ⊆ A_free`**. -/
theorem jointWaveFixed_singlets_free {I I' : Region d L} (hdisj : Disjoint I I')
    {κ₁ κ₂ κ_A : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κ_A]
    (ψ₁ : κ₁ → TJConf ↥I → Fock ↥Iᶜ)
    (ψ₂ : κ₂ → TJConf ↥I' → Fock ↥I'ᶜ)
    {T₁ : Matrix ↥(layer I I') ↥Iᶜ ℂ} (hT₁ : (1 - T₁ * T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer I I') ↥I'ᶜ ℂ} (hT₂ : (1 - T₂ * T₂ᴴ).PosSemidef)
    (φ φ' ψ : Sites d L → ℝ)
    (hw : ∀ z ∈ layer I I', (φ z) ^ 2 + (ψ z) ^ 2 + (φ' z) ^ 2 ≤ 1)
    {γ₀ : Matrix ↥(layer I I') ↥(layer I I') ℂ}
    (hγ₀ : γ₀.PosSemidef) (h1γ₀ : (1 - γ₀).PosSemidef)
    {A_free : Region d L} (hA_sub : A_free ⊆ layer I I')
    (hA_zero : ∀ z ∈ A_free, φ z = 0 ∧ φ' z = 0 ∧ ψ z = 0)
    {η_free : Cfg ↥A_free → EuclideanSpace ℂ κ_A}
    (_hη_unit : (∑ τ : Cfg ↥A_free, ‖η_free τ‖ ^ 2) = 1)
    {ξ : Sites d L → Spinor}
    (hξ_unit : ∀ z ∈ layer I I', z ∉ A_free → sq2 (ξ z) = 1)
    {D : Region d L} (hDA : D ⊆ A_free) :
    singlets d D
        (jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A_free η_free ξ) =
      (nsqSide ψ₁ * nsqSide ψ₂) * freeRegionSinglets A_free D η_free := by
  let Ξ := jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A_free η_free ξ
  let mix := seaInput hγ₀ h1γ₀
  let wS := seaWeight mix
  let FS := seaDet mix
  have hw_nn : ∀ S, 0 ≤ wS S := (sea_spec mix).1
  have hw_sum : (∑ S, wS S) = 1 := (sea_spec mix).2.1
  have hFS_unit : ∀ S, ‖FS S‖ = 1 := (sea_spec mix).2.2.2.1
  let V_ℒ := layerDefectIso hT₁ hT₂ φ φ' ψ hw
  have hV : V_ℒᴴ * V_ℒ = 1 := layerDefectIso_isometry hT₁ hT₂ φ φ' ψ hw
  unfold singlets freeRegionSinglets
  rw [mul_div_assoc']
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have heD := Finset.mem_product.mp (Finset.mem_filter.mp he).1
  have hm : e.1 ∈ A_free ∧ e.2 ∈ A_free := ⟨hDA heD.1, hDA heD.2⟩
  rw [dite_eq_left hm, Crossover.qf_singletMat]
  unfold Crossover.sngl
  let x := e.1
  let y := e.2
  have hxL : x ∈ layer I I' := hA_sub hm.1
  have hyL : y ∈ layer I I' := hA_sub hm.2
  have hsw_tri : ∀ (η₁ : TJConf ↥I) (η₂ : TJConf ↥I') (η₃ : TJConf ↥(layer I I')),
      swapAt x y (triJoinT hdisj η₁ η₂ η₃) =
        triJoinT hdisj η₁ η₂ (swapAt ⟨x, hxL⟩ ⟨y, hyL⟩ η₃) :=
    fun η₁ η₂ η₃ => Tensor.swapAt_right (triEquiv hdisj) ⟨x, hxL⟩ ⟨y, hyL⟩ _ η₃
  rw [sum_triJoinT hdisj]
  have hslice : ∀ (η₁ : TJConf ↥I) (η₂ : TJConf ↥I'),
      (∑ η₃ : TJConf ↥(layer I I'),
        if triJoinT hdisj η₁ η₂ η₃ x ≠ none ∧ triJoinT hdisj η₁ η₂ η₃ y ≠ none then
          ‖Ξ (swapAt x y (triJoinT hdisj η₁ η₂ η₃)) - Ξ (triJoinT hdisj η₁ η₂ η₃)‖ ^ 2 / 4
        else 0) =
      ((∑ i₁ : κ₁, ‖ψ₁ i₁ η₁‖ ^ 2) * (∑ i₂ : κ₂, ‖ψ₂ i₂ η₂‖ ^ 2)) *
        ∑ τ : Cfg ↥A_free,
          ‖η_free (swapCfg ⟨x, hm.1⟩ ⟨y, hm.2⟩ τ) - η_free τ‖ ^ 2 / 4 := by
    intro η₁ η₂
    have hfib : (∑ η₃ : TJConf ↥(layer I I'),
          if triJoinT hdisj η₁ η₂ η₃ x ≠ none ∧ triJoinT hdisj η₁ η₂ η₃ y ≠ none then
            ‖Ξ (swapAt x y (triJoinT hdisj η₁ η₂ η₃)) - Ξ (triJoinT hdisj η₁ η₂ η₃)‖ ^ 2 / 4
          else 0) =
        ∑ X₃ : Finset ↥(layer I I'), ∑ η₃ : TJConf ↥(layer I I'),
          if holes η₃ = X₃ then
            if triJoinT hdisj η₁ η₂ η₃ x ≠ none ∧ triJoinT hdisj η₁ η₂ η₃ y ≠ none then
              ‖Ξ (swapAt x y (triJoinT hdisj η₁ η₂ η₃)) - Ξ (triJoinT hdisj η₁ η₂ η₃)‖ ^ 2 / 4
            else 0
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η₃ _ => ?_
      simp
    rw [hfib]
    have hX₃_term : ∀ X₃ : Finset ↥(layer I I'),
        (∑ η₃ : TJConf ↥(layer I I'),
          if holes η₃ = X₃ then
            if triJoinT hdisj η₁ η₂ η₃ x ≠ none ∧ triJoinT hdisj η₁ η₂ η₃ y ≠ none then
              ‖Ξ (swapAt x y (triJoinT hdisj η₁ η₂ η₃)) - Ξ (triJoinT hdisj η₁ η₂ η₃)‖ ^ 2 / 4
            else 0
          else 0) =
        (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
          wS S * ∑ Z_def : Finset ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I')),
            ‖unwrapWedge
              (secondQuant V_ℒ
                (fockWedge
                  (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                  (FS S))) X₃ Z_def‖ ^ 2) *
        (∑ τ : Cfg ↥A_free,
          ‖η_free (swapCfg ⟨x, hm.1⟩ ⟨y, hm.2⟩ τ) - η_free τ‖ ^ 2 / 4) := by
      intro X₃
      by_cases hX_free : ∀ z ∈ X₃, z.1 ∉ A_free
      · have hpt : ∀ η₃ : TJConf ↥(layer I I'), holes η₃ = X₃ →
            (if triJoinT hdisj η₁ η₂ η₃ x ≠ none ∧ triJoinT hdisj η₁ η₂ η₃ y ≠ none then
              ‖Ξ (swapAt x y (triJoinT hdisj η₁ η₂ η₃)) - Ξ (triJoinT hdisj η₁ η₂ η₃)‖ ^ 2 / 4
            else 0) =
            ((‖η_free (swapCfg ⟨x, hm.1⟩ ⟨y, hm.2⟩
                  (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0)) -
                η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0)‖ ^ 2 / 4) *
              ‖layerSpinFactor A_free ξ η₃‖ ^ 2) *
            (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
              wS S * ∑ Z_def,
                ‖unwrapWedge
                  (secondQuant V_ℒ
                    (fockWedge
                      (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                      (FS S))) X₃ Z_def‖ ^ 2) := by
          intro η₃ hη₃
          let η := triJoinT hdisj η₁ η₂ η₃
          have hx3 : η₃ ⟨x, hxL⟩ ≠ none := by
            have hnot : (⟨x, hxL⟩ : ↥(layer I I')) ∉ holes η₃ :=
              fun hz => hX_free _ (hη₃ ▸ hz) hm.1
            simpa [holes] using hnot
          have hy3 : η₃ ⟨y, hyL⟩ ≠ none := by
            have hnot : (⟨y, hyL⟩ : ↥(layer I I')) ∉ holes η₃ :=
              fun hz => hX_free _ (hη₃ ▸ hz) hm.2
            simpa [holes] using hnot
          have hx_occ : η x ≠ none := by
            simpa [η, triJoinT_of_mem_layer hdisj η₁ η₂ η₃ hxL] using hx3
          have hy_occ : η y ≠ none := by
            simpa [η, triJoinT_of_mem_layer hdisj η₁ η₂ η₃ hyL] using hy3
          rw [ite_eq_left ⟨hx_occ, hy_occ⟩]
          have hholes_sw : holes (swapAt x y η) = holes η :=
            Crossover.holes_swapAt hx_occ hy_occ
          have hholes3_sw : holes (swapAt ⟨x, hxL⟩ ⟨y, hyL⟩ η₃) = holes η₃ :=
            Crossover.holes_swapAt hx3 hy3
          have hd1 : Disjoint (holes η) A_free :=
            (disjoint_holes_triJoinT_iff hdisj hA_sub η₁ η₂ η₃).mpr (hη₃ ▸ hX_free)
          have hd2 : Disjoint (holes (swapAt x y η)) A_free := hholes_sw ▸ hd1
          have htg_eq : triGauge hdisj (swapAt x y η) = triGauge hdisj η :=
            congrArg (pairGauge _ _) hholes_sw
          have htg_sq : ‖(triGauge hdisj η : ℂ)‖ ^ 2 = 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, triGauge_sq]
          have hspin_sw : layerSpinFactor A_free ξ (swapAt ⟨x, hxL⟩ ⟨y, hyL⟩ η₃) =
              layerSpinFactor A_free ξ η₃ := by
            unfold layerSpinFactor
            refine Finset.prod_congr rfl fun z _ => ?_
            by_cases hzA : z.1 ∈ A_free
            · simp [hzA]
            · have hzx : z ≠ ⟨x, hxL⟩ := fun h => hzA (h ▸ hm.1)
              have hzy : z ≠ ⟨y, hyL⟩ := fun h => hzA (h ▸ hm.2)
              rw [Crossover.swapAt_of_ne hzx hzy]
          have hcfg_sw : (fun z : ↥A_free => (swapAt x y η z.1).getD 0) =
              swapCfg ⟨x, hm.1⟩ ⟨y, hm.2⟩ (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0) := by
            funext z
            let z' : ↥A_free := Equiv.swap (⟨x, hm.1⟩ : ↥A_free) ⟨y, hm.2⟩ z
            have hsub : Equiv.swap x y z.1 = z'.1 :=
              Subtype.val_injective.swap_apply ⟨x, hm.1⟩ ⟨y, hm.2⟩ z
            change (η (Equiv.swap x y z.1)).getD 0 = (η₃ ⟨z'.1, hA_sub z'.2⟩).getD 0
            rw [hsub]
            dsimp only [η]
            rw [triJoinT_of_mem_layer hdisj η₁ η₂ η₃ (hA_sub z'.2)]
          have hcfg_id : (fun z : ↥A_free => (η z.1).getD 0) =
              fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0 := by
            funext z
            dsimp only [η]
            rw [triJoinT_of_mem_layer hdisj η₁ η₂ η₃ (hA_sub z.2)]
          rw [PiLp.norm_sq_eq_of_L2, sum_jointAuxIdx]
          have hidx : ∀ (i₁ : κ₁) (i₂ : κ₂) (S : Finset ↥(layer I I'))
              (Z_def : Finset ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I'))) (k_A : κ_A),
              ‖(Ξ (swapAt x y η) - Ξ η) (i₁, i₂, S, Z_def, k_A)‖ ^ 2 =
                wS S *
                  ‖unwrapWedge
                    (secondQuant V_ℒ
                      (fockWedge
                        (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                        (FS S))) X₃ Z_def‖ ^ 2 *
                  ‖layerSpinFactor A_free ξ η₃‖ ^ 2 *
                  ‖(η_free (swapCfg ⟨x, hm.1⟩ ⟨y, hm.2⟩
                      (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0)) -
                    η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0)) k_A‖ ^ 2 := by
            intro i₁ i₂ S Z_def k_A
            change ‖Ξ (swapAt x y η) (i₁, i₂, S, Z_def, k_A) -
                Ξ η (i₁, i₂, S, Z_def, k_A)‖ ^ 2 = _
            have hsw_η : swapAt x y η = triJoinT hdisj η₁ η₂ (swapAt ⟨x, hxL⟩ ⟨y, hyL⟩ η₃) :=
              hsw_tri η₁ η₂ η₃
            dsimp only [Ξ, jointWaveFixed]
            rw [ite_eq_left hd2, ite_eq_left hd1, htg_eq, hcfg_sw, hcfg_id, hsw_η,
              restrConf_I_triJoinT, restrConf_I'_triJoinT, restrConf_layer_triJoinT]
            dsimp only [η]
            rw [restrConf_I_triJoinT, restrConf_I'_triJoinT, restrConf_layer_triJoinT,
              hholes3_sw, hspin_sw, hη₃, ← mul_sub,
              norm_mul, norm_mul, norm_mul, norm_mul,
              mul_pow, mul_pow, mul_pow, mul_pow,
              htg_sq, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
              Real.sq_sqrt (hw_nn S)]
            rfl
          rw [Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
            Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun Z_def _ =>
              Finset.sum_congr rfl fun k_A _ => hidx i₁ i₂ S Z_def k_A]
          have hsum_kA :
              (∑ k_A : κ_A,
                ‖(η_free (swapCfg ⟨x, hm.1⟩ ⟨y, hm.2⟩
                    (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0)) -
                  η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0)) k_A‖ ^ 2) =
              ‖η_free (swapCfg ⟨x, hm.1⟩ ⟨y, hm.2⟩
                  (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0)) -
                η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0)‖ ^ 2 :=
            (PiLp.norm_sq_eq_of_L2 _ _).symm
          simp_rw [← Finset.mul_sum, hsum_kA]
          simp only [← Finset.sum_mul, ← Finset.mul_sum]
          ring
        calc (∑ η₃ : TJConf ↥(layer I I'),
                if holes η₃ = X₃ then
                  if triJoinT hdisj η₁ η₂ η₃ x ≠ none ∧ triJoinT hdisj η₁ η₂ η₃ y ≠ none then
                    ‖Ξ (swapAt x y (triJoinT hdisj η₁ η₂ η₃)) - Ξ (triJoinT hdisj η₁ η₂ η₃)‖ ^ 2 / 4
                  else 0
                else 0)
            = (∑ η₃ : TJConf ↥(layer I I'),
                if holes η₃ = X₃ then
                  (‖η_free (swapCfg ⟨x, hm.1⟩ ⟨y, hm.2⟩
                        (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0)) -
                      η_free (fun z : ↥A_free => (η₃ ⟨z.1, hA_sub z.2⟩).getD 0)‖ ^ 2 / 4) *
                    ‖layerSpinFactor A_free ξ η₃‖ ^ 2
                else 0) *
              (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
                wS S * ∑ Z_def,
                  ‖unwrapWedge
                    (secondQuant V_ℒ
                      (fockWedge
                        (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                        (FS S))) X₃ Z_def‖ ^ 2) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun η₃ _ => ?_
              by_cases hη₃ : holes η₃ = X₃
              · rw [ite_eq_left hη₃, ite_eq_left hη₃, hpt η₃ hη₃]
              · simp [hη₃]
          _ = _ := by
              rw [sum_layer_conf_spin hA_sub hξ_unit hX_free
                (fun τ => ‖η_free (swapCfg ⟨x, hm.1⟩ ⟨y, hm.2⟩ τ) - η_free τ‖ ^ 2 / 4),
                mul_comm]
      · have hlhs : (∑ η₃ : TJConf ↥(layer I I'),
              if holes η₃ = X₃ then
                if triJoinT hdisj η₁ η₂ η₃ x ≠ none ∧ triJoinT hdisj η₁ η₂ η₃ y ≠ none then
                  ‖Ξ (swapAt x y (triJoinT hdisj η₁ η₂ η₃)) - Ξ (triJoinT hdisj η₁ η₂ η₃)‖ ^ 2 / 4
                else 0
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun η₃ _ => ?_
          by_cases hη₃ : holes η₃ = X₃
          · rw [ite_eq_left hη₃]
            by_cases hocc : triJoinT hdisj η₁ η₂ η₃ x ≠ none ∧
                triJoinT hdisj η₁ η₂ η₃ y ≠ none
            · have hnd1 : ¬Disjoint (holes (triJoinT hdisj η₁ η₂ η₃)) A_free := by
                rw [disjoint_holes_triJoinT_iff hdisj hA_sub, hη₃]
                exact hX_free
              have hnd2 : ¬Disjoint (holes (swapAt x y (triJoinT hdisj η₁ η₂ η₃))) A_free := by
                rwa [Crossover.holes_swapAt hocc.1 hocc.2]
              have hz1 : Ξ (triJoinT hdisj η₁ η₂ η₃) = 0 := by
                ext idx; dsimp only [Ξ, jointWaveFixed]; rw [ite_eq_right hnd1]; rfl
              have hz2 : Ξ (swapAt x y (triJoinT hdisj η₁ η₂ η₃)) = 0 := by
                ext idx; dsimp only [Ξ, jointWaveFixed]; rw [ite_eq_right hnd2]; rfl
              simp [hocc, hz1, hz2]
            · simp [hocc]
          · simp [hη₃]
        have hrhs : (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
              wS S * ∑ Z_def : Finset ((↥Iᶜ ⊕ ↥I'ᶜ) ⊕ ↥(layer I I')),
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
        rw [hlhs, hrhs, zero_mul]
    rw [Finset.sum_congr rfl fun X₃ _ => hX₃_term X₃, ← Finset.sum_mul]
    refine congrArg₂ (· * ·) ?_ rfl
    rw [Finset.sum_comm]
    have hpull : (∑ i₁ : κ₁, ∑ X₃ : Finset ↥(layer I I'), ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
          wS S * ∑ Z_def,
            ‖unwrapWedge
              (secondQuant V_ℒ
                (fockWedge
                  (fockWedge (parityPow (holes η₂).card (ψ₁ i₁ η₁)) (ψ₂ i₂ η₂))
                  (FS S))) X₃ Z_def‖ ^ 2) =
        ∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
          wS S * ‖ψ₁ i₁ η₁‖ ^ 2 * ‖ψ₂ i₂ η₂‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.mul_sum, sum_unwrapWedge_norm_sq, secondQuant_norm hV,
        fockWedge_norm, fockWedge_norm, parityPow_norm, hFS_unit S, mul_one, mul_pow]
      ring
    rw [hpull]
    calc (∑ i₁ : κ₁, ∑ i₂ : κ₂, ∑ S : Finset ↥(layer I I'),
            wS S * ‖ψ₁ i₁ η₁‖ ^ 2 * ‖ψ₂ i₂ η₂‖ ^ 2)
        = ∑ i₁ : κ₁, ∑ i₂ : κ₂,
            ((∑ S, wS S) * ‖ψ₁ i₁ η₁‖ ^ 2 * ‖ψ₂ i₂ η₂‖ ^ 2) :=
          Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => by
            simp_rw [mul_assoc, ← Finset.sum_mul]
      _ = (∑ i₁ : κ₁, ‖ψ₁ i₁ η₁‖ ^ 2) * (∑ i₂ : κ₂, ‖ψ₂ i₂ η₂‖ ^ 2) := by
          simp_rw [hw_sum, one_mul]
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i₁ _ => (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_congr rfl fun η₁ _ => Finset.sum_congr rfl fun η₂ _ => hslice η₁ η₂]
  simp only [← Finset.sum_mul]
  refine congrArg₂ (· * ·) ?_ rfl
  unfold nsqSide
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun η₁ _ => (Finset.mul_sum _ _ _).symm

end FixedJointIdentities

end JointState
end WeakExchange
