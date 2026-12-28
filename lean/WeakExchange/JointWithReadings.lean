-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointReadProduct
public import WeakExchange.JointProduct
import Mathlib

/-! # Both complex marginals and the layer occupation after the exterior readings -/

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
local instance instDecidableEqSitesReadFull {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]

set_option maxHeartbeats 1600000 in
/-- The two copies undergo independent exterior exchange readings before
their coherent measurements. All spatial data may depend on all outcomes. -/
theorem joint_read_product
    {I I' : Region d L} (hdisj : Disjoint I I')
    {τ : ℝ} (hτ : 0 < τ) {P P' : Finset (Region d L)}
    (hP : (P : Set (Region d L)).PairwiseDisjoint id)
    (hP' : (P' : Set (Region d L)).PairwiseDisjoint id)
    (hI : ∀ D ∈ P, D ⊆ Iᶜ) (hI' : ∀ D ∈ P', D ⊆ I'ᶜ)
    {κ_Ψ κ_Φ : Type} [Fintype κ_Ψ] [Fintype κ_Φ]
    (Ψ : TJConf (Sites d L) → EuclideanSpace ℂ κ_Ψ) (hΨ_unit : nsq Ψ = 1)
    (Φ : TJConf (Sites d L) → EuclideanSpace ℂ κ_Φ) (hΦ_unit : nsq Φ = 1)
    (hΦ : SectorMixture Φ)
    {ι ι' κ_A : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    [Fintype κ_A] (c : ↥Iᶜ → ι) (c' : ↥I'ᶜ → ι')
    (T₁ : (ReadPair I I' τ P P' ι ι') → Matrix ↥(layer I I') ↥Iᶜ ℂ)
    (hT₁ : ∀ ω, (1 - T₁ ω * (T₁ ω)ᴴ).PosSemidef)
    (T₂ : (ReadPair I I' τ P P' ι ι') → Matrix ↥(layer I I') ↥I'ᶜ ℂ)
    (hT₂ : ∀ ω, (1 - T₂ ω * (T₂ ω)ᴴ).PosSemidef)
    (φ φ' ψ : (ReadPair I I' τ P P' ι ι') → Sites d L → ℝ)
    (hw : ∀ ω, ∀ z ∈ layer I I', (φ ω z) ^ 2 + (ψ ω z) ^ 2 + (φ' ω z) ^ 2 ≤ 1)
    (γ₀ : (ReadPair I I' τ P P' ι ι') → Matrix ↥(layer I I') ↥(layer I I') ℂ)
    (hγ₀ : ∀ ω, (γ₀ ω).PosSemidef) (h1γ₀ : ∀ ω, (1 - γ₀ ω).PosSemidef)
    (A_free : (ReadPair I I' τ P P' ι ι') → Region d L)
    (hA_sub : ∀ ω, A_free ω ⊆ layer I I')
    (hA_zero : ∀ ω, ∀ z ∈ A_free ω, φ ω z = 0 ∧ φ' ω z = 0 ∧ ψ ω z = 0)
    (η_free : ∀ ω, Cfg ↥(A_free ω) → EuclideanSpace ℂ κ_A)
    (hη_unit : ∀ ω, (∑ τ : Cfg ↥(A_free ω), ‖η_free ω τ‖ ^ 2) = 1)
    (ξ : (ReadPair I I' τ P P' ι ι') → Sites d L → Spinor)
    (hξ_unit : ∀ ω, ∀ z ∈ layer I I', z ∉ A_free ω → sq2 (ξ ω z) = 1)
    (mT₁ : ∀ z u, Measurable (fun ω => T₁ ω z u))
    (mT₂ : ∀ z u, Measurable (fun ω => T₂ ω z u))
    (mφ : ∀ z, Measurable (fun ω => φ ω z))
    (mφ' : ∀ z, Measurable (fun ω => φ' ω z))
    (mψ : ∀ z, Measurable (fun ω => ψ ω z))
    (mγ : ∀ z u, Measurable (fun ω => γ₀ ω z u))
    (mA : ∀ z, MeasurableSet {ω | z ∈ A_free ω})
    (mη : ∀ (σ : Cfg (Sites d L)) k, Measurable
      (fun ω => η_free ω (fun z => σ z.val) k))
    (mξ : ∀ z t, Measurable (fun ω => ξ ω z t)) :
    let μ := (readMeasure I τ P ι).prod (readMeasure I' τ P' ι')
    let ψ₁ := fun z : ReadPair I I' τ P P' ι ι' => readFock I c Ψ z.1
    let ψ₂ := fun z : ReadPair I I' τ P P' ι ι' => readFock I' c' Φ z.2
    let F := fun ω => jointWaveFixed hdisj (ψ₁ ω) (ψ₂ ω) (hT₁ ω) (hT₂ ω)
      (φ ω) (φ' ω) (ψ ω) (hw ω) (hγ₀ ω) (h1γ₀ ω) (A_free ω) (η_free ω) (ξ ω)
    ∃ Ξ : TJConf (Sites d L) → EuclideanSpace ℂ (TJConf (Sites d L)),
      Resolves μ F Ξ ∧
      complexReduced I Ξ = complexReduced I Ψ ∧
      complexReduced I' Ξ = complexReduced I' Φ ∧
      nsq Ξ = 1 ∧
      SameReducedState I Ξ Ψ ∧
      SameReducedState I' Ξ Φ ∧
      (∀ Z : Region d L, Z ⊆ I →
        kinetic d Z Ξ = kinetic d Z Ψ ∧
        singlets d Z Ξ = singlets d Z Ψ ∧
        occupation d Z Ξ = occupation d Z Ψ ∧
        ∀ R m : ℝ, localGrand d R m Z Ξ = localGrand d R m Z Ψ) ∧
      (∀ R m : ℝ, surfaceEnergy d R m I Ξ = surfaceEnergy d R m I Ψ) ∧
      (∀ Z : Region d L, Z ⊆ I' →
        kinetic d Z Ξ = kinetic d Z Φ ∧
        singlets d Z Ξ = singlets d Z Φ ∧
        occupation d Z Ξ = occupation d Z Φ ∧
        ∀ R m : ℝ, localGrand d R m Z Ξ = localGrand d R m Z Φ) ∧
      (∀ R m : ℝ, surfaceEnergy d R m I' Ξ = surfaceEnergy d R m I' Φ) ∧
      occupation d (layer I I') Ξ =
        (∫ ω, (nsqSide (ψ₂ ω) *
          (∑ z : ↥(layer I I'), ∑ η₁ : TJConf ↥I, ∑ i₁ : κ_Ψ, ∑ Y : Finset ↥Iᶜ,
            sq2 (modTexVec (φ ω) (T₁ ω) (ξ ω) (ψ₁ ω i₁ η₁) Y z)) +
        nsqSide (ψ₁ ω) *
          (∑ z : ↥(layer I I'), ∑ η₂ : TJConf ↥I', ∑ i₂ : κ_Φ, ∑ Y : Finset ↥I'ᶜ,
            sq2 (modTexVec (φ' ω) (T₂ ω) (ξ ω) (ψ₂ ω i₂ η₂) Y z)) +
        (nsqSide (ψ₁ ω) * nsqSide (ψ₂ ω)) *
          (∑ z : ↥(layer I I'), (ψ ω z.1) ^ 2 * (γ₀ ω z z).re)) ∂μ) ∧
      occupation d Finset.univ Ξ =
        occupation d I Ψ + occupation d I' Φ + occupation d (layer I I') Ξ := by
  intro μ ψ₁ ψ₂ F
  have mF := measurable_jointWaveFixed hdisj ψ₁ ψ₂ T₁ hT₁ T₂ hT₂ φ φ' ψ hw γ₀ hγ₀ h1γ₀
    A_free η_free ξ
    (fun i x X => (readFock_measurable (τ := τ) (P := P) I c Ψ i x X).comp measurable_fst)
    (fun i x X => (readFock_measurable (τ := τ) (P := P') I' c' Φ i x X).comp measurable_snd)
    mT₁ mT₂ mφ mφ' mψ mγ mA mη mξ
  have hm (x y) : AEStronglyMeasurable (fun ω => ⟪F ω x,F ω y⟫_ℂ) μ :=
    (measurable_euclidean_inner (mF x) (mF y)).aestronglyMeasurable
  obtain ⟨hi,hr,hr'⟩ := readFock_pair I I' hτ hP hP' hI hI' c c' Ψ Φ hΨ_unit hΦ_unit
  have hr₀ := hr (fun _ => 1)
  have hr₀' := hr' (fun _ => 1)
  simp only [turn_one,sideTurn_one] at hr₀ hr₀'
  have hsec (ω : ReadPair I I' τ P P' ι ι') : HasFixedHoleSector (ψ₂ ω) :=
    readFock_mixture I' c' Φ hΦ ω.2
  have hn : Integrable (fun ω => nsq (F ω)) μ := by
    refine hi.congr (ae_of_all μ (fun ω => ?_))
    exact (jointWaveFixed_nsq hdisj (ψ₁ ω) (ψ₂ ω) (hT₁ ω) (hT₂ ω)
      (φ ω) (φ' ω) (ψ ω) (hw ω) (hγ₀ ω) (h1γ₀ ω) (hA_sub ω) (hA_zero ω)
      (hη_unit ω) (hξ_unit ω)).symm
  obtain ⟨Ξ,hres,hrest⟩ := exists_jointState_reduced_and_layer hdisj Ψ hΨ_unit Φ hΦ_unit μ ψ₁ ψ₂
    hsec
    T₁ hT₁ T₂ hT₂ φ φ' ψ hw γ₀ hγ₀ h1γ₀ A_free hA_sub hA_zero η_free hη_unit ξ hξ_unit
    (integrable_entries F hn hm) hr₀ hr₀'
  change Resolves μ F Ξ at hres
  refine ⟨Ξ,hres,complexReduced_of_turn I ?_,complexReduced_of_turn I' ?_,hrest⟩
  · intro t _
    have he := hr t
    funext x y
    rw [hres.turn_reduced,← he x y]
    apply integral_congr_ae
    refine ae_of_all μ fun ω => ?_
    dsimp only [F]
    rw [turn_joint_1]
    exact jointWaveFixed_reducedDensity_I hdisj _ _ (hT₁ ω) (hT₂ ω)
      (φ ω) (φ' ω) (ψ ω) (hw ω) (hγ₀ ω) (h1γ₀ ω) (hA_sub ω) (hA_zero ω)
      (hη_unit ω) (hξ_unit ω) x y
  · intro t _
    have he := hr' t
    funext x y
    rw [hres.turn_reduced,← he x y]
    apply integral_congr_ae
    refine ae_of_all μ fun ω => ?_
    dsimp only [F]
    rw [turn_joint_2]
    exact jointWaveFixed_reducedDensity_I' hdisj _
      (sector_sideTurn (hsec ω) t) (hT₁ ω) (hT₂ ω)
      (φ ω) (φ' ω) (ψ ω) (hw ω) (hγ₀ ω) (h1γ₀ ω) (hA_sub ω) (hA_zero ω)
      (hη_unit ω) (hξ_unit ω) x y

end WeakExchange.JointState
