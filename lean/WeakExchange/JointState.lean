-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Local
public import WeakExchange.OneBody
public import WeakExchange.Surface
public import WeakExchange.RegionExchange
public import WeakExchange.SingleSpin
public import WeakExchange.JointStateWeights
public import WeakExchange.JointSlater
public import WeakExchange.JointStateOccupation
public import WeakExchange.JointMarginals
public import HubbardDoping.Body.Labels
import Mathlib

/-!
# Creating the joint state (Section 13 / Lemma 13.1)

This module serves as the top-level entry point for the Section 13 joint-state construction,
bringing together:

* `WeakExchange.JointStateWeights` — layer geometry `layer I I'`, complement bond and hole
  decompositions, Section 13.2 smooth spatial cutoffs (`keepWeight`, `oneSideSeaWeight`),
  spherical geodesic interpolation (`slerp`, `tildeNOneSide`), and the patched Fermi-sea
  operator `seaGamma0` with `0 ≤ seaGamma0 ≤ 1` and exact two-site sea energy and diagonal
  hole-density identities.
* `WeakExchange.JointStateFermion` — canonical anticommutation relations (CAR) on finite
  Fock space `Fock ι`, isometric second quantization `secondQuant`, `fockWedge` / `unwrapWedge`,
  Naimark/Stinespring defect isometry `defectIsometry`, and the Slater-determinant convex
  decomposition `sea_spec` of `JointSlater`.
* `WeakExchange.JointStateCore`, `JointStateReduced`, `JointStateLayer`, `JointStateOccupation` — real parts of fermionic reduced density matrices `reducedDensity` and
  `SameReducedState` (preserving `nsq`, `occupation`, `singlets`, `kinetic`, `localGrand`,
  and `surfaceEnergy` on subregions), finite-matrix purification `purifyFamily` over arbitrary
  measure spaces, the three-channel layer defect isometry `layerDefectIso`, and the fixed-label
  joint wave `jointWaveFixed` together with its real reduced-matrix identities on `I` and `I'`,
  hole-free cell identities on `A_free`, three-channel layer 1-RDM identity `layerOneRDM_slice`,
  and three-part layer hole occupation identity `jointWaveFixed_occupation_layer`.

Here we connect partial-region coherent spin labels on `Wᶜ` via `HubbardDoping.Body.ampl`
and `HubbardDoping.Body.integral_ampl`, and assemble the purified joint state `Ξ` preserving
the real parts of the reduced states (and the displayed observables) of `Ψ` on `I` and of `Φ`
on `I'`, together with the three-part mean hole count in `layer I I'`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace JointState

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (holeVec holeVec_dummy mkConf holes_mkConf sum_sqn_holeVec)
open HubbardDoping.Body (allMeasure ampl integral_ampl)
open HubbardDoping.Spin (Cfg Label sqn)
open HubbardTexture (sq2)
open MeasureTheory
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

local instance instDecidableEqSitesTop {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

/-! ## Purified joint state over product parameter measures -/

section PurifiedJointState

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Link a single purified wave to its full family of label slices for all
local kinetic, occupation and singlet observables and every oriented hop, including the full complex matrix of inner products. -/
def Resolves {Ω : Type*} [MeasurableSpace Ω] {κ κ' : Type} [Fintype κ] [Fintype κ']
    (μ : Measure Ω) (F : Ω → TJConf (Sites d L) → EuclideanSpace ℂ κ)
    (Ξ : TJConf (Sites d L) → EuclideanSpace ℂ κ') : Prop :=
  (∀ Y, kinetic d Y Ξ = ∫ ω, kinetic d Y (F ω) ∂μ) ∧
  (∀ Y, occupation d Y Ξ = ∫ ω, occupation d Y (F ω) ∂μ) ∧
  (∀ Y, singlets d Y Ξ = ∫ ω, singlets d Y (F ω) ∂μ) ∧
  (∀ (s : SignRule (Sites d L)) x y, ordCost s x y Ξ = ∫ ω, ordCost s x y (F ω) ∂μ) ∧
  (∀ x y, Integrable (fun ω => ⟪F ω x,F ω y⟫_ℂ) μ) ∧
  ∀ x y, ⟪Ξ x,Ξ y⟫_ℂ = ∫ ω, ⟪F ω x,F ω y⟫_ℂ ∂μ

lemma resolves_purify {Ω : Type*} [MeasurableSpace Ω] {κ : Type} [Fintype κ]
    (μ : Measure Ω) (F : Ω → TJConf (Sites d L) → EuclideanSpace ℂ κ)
    (hi : ∀ x y, Integrable (fun ω => ⟪F ω x,F ω y⟫_ℂ) μ) :
    Resolves μ F (purifyFamily μ F hi) :=
  ⟨fun Y => purifyFamily_kinetic μ Y F hi,fun Y => purifyFamily_occupation μ Y F hi,
   fun Y => purifyFamily_singlets μ Y F hi,fun s x y => purifyFamily_ordCost μ s x y F hi,
   hi,purifyFamily_inner_complex μ F hi⟩

/-- **Purified Section 13 joint state `Ξ`** assembled by integrating `jointWaveFixed` over a
parameter measure `(Ω, μ)` via `purifyFamily`, preserving the real parts of the fermionic reduced states (and hence
`kinetic`, `singlets`, `occupation`, `localGrand`, and `surfaceEnergy`) of `Ψ` on `I` and of `Φ`
on `I'`, together with the exact three-part mean hole number in `layer I I'` and total hole count. -/
theorem exists_jointState_reduced_and_layer
    {I I' : Region d L} (hdisj : Disjoint I I')
    {κ_Ψ κ_Φ : Type} [Fintype κ_Ψ] [Fintype κ_Φ]
    (Ψ : TJConf (Sites d L) → EuclideanSpace ℂ κ_Ψ) (hΨ_unit : nsq Ψ = 1)
    (Φ : TJConf (Sites d L) → EuclideanSpace ℂ κ_Φ) (_hΦ_unit : nsq Φ = 1)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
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
    (hξ_unit : ∀ ω, ∀ z ∈ layer I I', z ∉ A_free ω → sq2 (ξ ω z) = 1)
    (hInt : ∀ η η' : TJConf (Sites d L),
      Integrable (fun ω =>
        ⟪jointWaveFixed hdisj (ψ₁ ω) (ψ₂ ω) (hT₁ ω) (hT₂ ω) (φ ω) (φ' ω) (ψ ω) (hw ω) (hγ₀ ω) (h1γ₀ ω)
            (A_free ω) (η_free ω) (ξ ω) η,
          jointWaveFixed hdisj (ψ₁ ω) (ψ₂ ω) (hT₁ ω) (hT₂ ω) (φ ω) (φ' ω) (ψ ω) (hw ω) (hγ₀ ω) (h1γ₀ ω)
            (A_free ω) (η_free ω) (ξ ω) η'⟫_ℂ) μ)
    (h_rdm_I : ∀ η₁ η₁' : TJConf ↥I,
      (∫ ω, nsqSide (ψ₂ ω) * sideReducedDensity (ψ₁ ω) η₁ η₁' ∂μ) =
        reducedDensity I Ψ η₁ η₁')
    (h_rdm_I' : ∀ η₂ η₂' : TJConf ↥I',
      (∫ ω, nsqSide (ψ₁ ω) * sideReducedDensity (ψ₂ ω) η₂ η₂' ∂μ) =
        reducedDensity I' Φ η₂ η₂') :
    ∃ Ξ : TJConf (Sites d L) → EuclideanSpace ℂ (TJConf (Sites d L)),
      Resolves μ (fun ω => jointWaveFixed hdisj (ψ₁ ω) (ψ₂ ω) (hT₁ ω) (hT₂ ω)
        (φ ω) (φ' ω) (ψ ω) (hw ω) (hγ₀ ω) (h1γ₀ ω) (A_free ω) (η_free ω) (ξ ω)) Ξ ∧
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
          (∑ z : ↥(layer I I'), ∑ η₁ : TJConf ↥I, ∑ i₁ : κ₁, ∑ Y : Finset ↥Iᶜ,
            sq2 (modTexVec (φ ω) (T₁ ω) (ξ ω) (ψ₁ ω i₁ η₁) Y z)) +
        nsqSide (ψ₁ ω) *
          (∑ z : ↥(layer I I'), ∑ η₂ : TJConf ↥I', ∑ i₂ : κ₂, ∑ Y : Finset ↥I'ᶜ,
            sq2 (modTexVec (φ' ω) (T₂ ω) (ξ ω) (ψ₂ ω i₂ η₂) Y z)) +
        (nsqSide (ψ₁ ω) * nsqSide (ψ₂ ω)) *
          (∑ z : ↥(layer I I'), (ψ ω z.1) ^ 2 * (γ₀ ω z z).re)) ∂μ) ∧
      occupation d Finset.univ Ξ =
        occupation d I Ψ + occupation d I' Φ + occupation d (layer I I') Ξ := by
  let F : Ω → TJConf (Sites d L) →
      EuclideanSpace ℂ (JointAuxIdx d L I I' κ₁ κ₂ κ_A) :=
    fun ω => jointWaveFixed hdisj (ψ₁ ω) (ψ₂ ω) (hT₁ ω) (hT₂ ω) (φ ω) (φ' ω) (ψ ω) (hw ω) (hγ₀ ω) (h1γ₀ ω)
      (A_free ω) (η_free ω) (ξ ω)
  let Ξ := purifyFamily μ F hInt
  have hsameI : SameReducedState I Ξ Ψ := by
    ext η₁ η₁'
    unfold Ξ
    rw [purifyFamily_reducedDensity μ I F hInt η₁ η₁']
    have hpt : ∀ ω, reducedDensity I (F ω) η₁ η₁' =
        nsqSide (ψ₂ ω) * sideReducedDensity (ψ₁ ω) η₁ η₁' := fun ω =>
      jointWaveFixed_reducedDensity_I hdisj (ψ₁ ω) (ψ₂ ω) (hT₁ ω) (hT₂ ω) (φ ω) (φ' ω) (ψ ω) (hw ω)
        (hγ₀ ω) (h1γ₀ ω) (hA_sub ω) (hA_zero ω) (hη_unit ω) (hξ_unit ω) η₁ η₁'
    rw [integral_congr_ae (ae_of_all _ hpt), h_rdm_I η₁ η₁']
  have hsameI' : SameReducedState I' Ξ Φ := by
    ext η₂ η₂'
    unfold Ξ
    rw [purifyFamily_reducedDensity μ I' F hInt η₂ η₂']
    have hpt : ∀ ω, reducedDensity I' (F ω) η₂ η₂' =
        nsqSide (ψ₁ ω) * sideReducedDensity (ψ₂ ω) η₂ η₂' := fun ω =>
      jointWaveFixed_reducedDensity_I' hdisj (ψ₁ ω) (hsec₂ ω) (hT₁ ω) (hT₂ ω) (φ ω) (φ' ω) (ψ ω) (hw ω)
        (hγ₀ ω) (h1γ₀ ω) (hA_sub ω) (hA_zero ω) (hη_unit ω) (hξ_unit ω) η₂ η₂'
    rw [integral_congr_ae (ae_of_all _ hpt), h_rdm_I' η₂ η₂']
  have hnsq : nsq Ξ = 1 := hsameI.nsq_eq.trans hΨ_unit
  refine ⟨Ξ, resolves_purify μ F hInt, hnsq, hsameI, hsameI', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z hZI
    exact ⟨hsameI.kinetic_eq hZI, hsameI.singlets_eq hZI, hsameI.occupation_eq hZI,
      fun R m => hsameI.localGrand_eq R m hZI⟩
  · intro R m
    exact hsameI.surfaceEnergy_eq R m (Finset.Subset.refl I)
  · intro Z hZI'
    exact ⟨hsameI'.kinetic_eq hZI', hsameI'.singlets_eq hZI', hsameI'.occupation_eq hZI',
      fun R m => hsameI'.localGrand_eq R m hZI'⟩
  · intro R m
    exact hsameI'.surfaceEnergy_eq R m (Finset.Subset.refl I')
  · unfold Ξ
    rw [purifyFamily_occupation μ (layer I I') F hInt]
    have hpt : ∀ ω, occupation d (layer I I') (F ω) =
        nsqSide (ψ₂ ω) *
          (∑ z : ↥(layer I I'), ∑ η₁ : TJConf ↥I, ∑ i₁ : κ₁, ∑ Y : Finset ↥Iᶜ,
            sq2 (modTexVec (φ ω) (T₁ ω) (ξ ω) (ψ₁ ω i₁ η₁) Y z)) +
        nsqSide (ψ₁ ω) *
          (∑ z : ↥(layer I I'), ∑ η₂ : TJConf ↥I', ∑ i₂ : κ₂, ∑ Y : Finset ↥I'ᶜ,
            sq2 (modTexVec (φ' ω) (T₂ ω) (ξ ω) (ψ₂ ω i₂ η₂) Y z)) +
        (nsqSide (ψ₁ ω) * nsqSide (ψ₂ ω)) *
          (∑ z : ↥(layer I I'), (ψ ω z.1) ^ 2 * (γ₀ ω z z).re) := fun ω =>
      jointWaveFixed_occupation_layer hdisj (ψ₁ ω) (hsec₂ ω) (hT₁ ω) (hT₂ ω) (φ ω) (φ' ω) (ψ ω) (hw ω)
        (hγ₀ ω) (h1γ₀ ω) (hA_sub ω) (hA_zero ω) (hη_unit ω) (hξ_unit ω)
    rw [integral_congr_ae (ae_of_all _ hpt)]
  · rw [occupation_univ_eq_add_layer hdisj Ξ,
      hsameI.occupation_eq (Finset.Subset.refl I),
      hsameI'.occupation_eq (Finset.Subset.refl I')]

end PurifiedJointState

end JointState
end WeakExchange
