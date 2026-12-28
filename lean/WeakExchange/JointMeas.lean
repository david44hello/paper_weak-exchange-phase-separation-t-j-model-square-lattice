-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointStateCore
public import WeakExchange.JointFockMeas
public import WeakExchange.JointDefectMeas
import Mathlib

/-! # Measurability of the joint state from its data -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesMeas {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {Ω : Type} [MeasurableSpace Ω]

lemma measurable_avoid (A : Ω → Region d L) (mA : ∀ z, MeasurableSet {ω | z ∈ A ω})
    (B : Region d L) : MeasurableSet {ω | Disjoint B (A ω)} := by
  have he : {ω | Disjoint B (A ω)} = ⋂ z : ↥B, {ω | z.val ∈ A ω}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff,Finset.disjoint_left]
    exact ⟨fun h z => h z.property,fun h z hz => h ⟨z,hz⟩⟩
  rw [he]
  exact MeasurableSet.iInter fun z => (mA z.val).compl

lemma measurable_spinFactor {I J : Region d L}
    (A : Ω → Region d L) (mA : ∀ z, MeasurableSet {ω | z ∈ A ω})
    (ξ : Ω → Sites d L → Spinor) (mξ : ∀ z t, Measurable (fun ω => ξ ω z t))
    (ζ : TJConf ↥(layer I J)) :
    Measurable fun ω => layerSpinFactor (A ω) (ξ ω) ζ := by
  unfold layerSpinFactor
  refine Finset.measurable_prod _ fun z _ => ?_
  by_cases hz : ζ z = none
  · simp only [hz,or_true,↓reduceIte]
    exact measurable_const
  · simp only [hz,or_false]
    exact Measurable.ite (mA z.1) measurable_const (mξ z.1 _)

theorem measurable_jointWaveFixed
    {I I' : Region d L} (hdisj : Disjoint I I')
    {κ₁ κ₂ κ_A : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κ_A]
    (ψ₁ : Ω → κ₁ → TJConf ↥I → Fock ↥Iᶜ)
    (ψ₂ : Ω → κ₂ → TJConf ↥I' → Fock ↥I'ᶜ)
    (T₁ : Ω → Matrix ↥(layer I I') ↥Iᶜ ℂ)
    (hT₁ : ∀ ω, (1 - T₁ ω * (T₁ ω)ᴴ).PosSemidef)
    (T₂ : Ω → Matrix ↥(layer I I') ↥I'ᶜ ℂ)
    (hT₂ : ∀ ω, (1 - T₂ ω * (T₂ ω)ᴴ).PosSemidef)
    (φ φ' ψ : Ω → Sites d L → ℝ)
    (hw : ∀ ω, ∀ z ∈ layer I I', (φ ω z) ^ 2 + (ψ ω z) ^ 2 + (φ' ω z) ^ 2 ≤ 1)
    (γ₀ : Ω → Matrix ↥(layer I I') ↥(layer I I') ℂ)
    (hγ₀ : ∀ ω, (γ₀ ω).PosSemidef) (h1γ₀ : ∀ ω, (1 - γ₀ ω).PosSemidef)
    (A_free : Ω → Region d L)
    (η_free : ∀ ω, Cfg ↥(A_free ω) → EuclideanSpace ℂ κ_A)
    (ξ : Ω → Sites d L → Spinor)
    (m₁ : ∀ i η X, Measurable (fun ω => ψ₁ ω i η X))
    (m₂ : ∀ i η X, Measurable (fun ω => ψ₂ ω i η X))
    (mT₁ : ∀ z u, Measurable (fun ω => T₁ ω z u))
    (mT₂ : ∀ z u, Measurable (fun ω => T₂ ω z u))
    (mφ : ∀ z, Measurable (fun ω => φ ω z))
    (mφ' : ∀ z, Measurable (fun ω => φ' ω z))
    (mψ : ∀ z, Measurable (fun ω => ψ ω z))
    (mγ : ∀ z u, Measurable (fun ω => γ₀ ω z u))
    (mA : ∀ z, MeasurableSet {ω | z ∈ A_free ω})
    (mη : ∀ (σ : Cfg (Sites d L)) k, Measurable
      (fun ω => η_free ω (fun z => σ z.val) k))
    (mξ : ∀ z t, Measurable (fun ω => ξ ω z t))
    (η : TJConf (Sites d L)) (k : JointAuxIdx d L I I' κ₁ κ₂ κ_A) :
    Measurable fun ω => jointWaveFixed hdisj (ψ₁ ω) (ψ₂ ω) (hT₁ ω) (hT₂ ω)
      (φ ω) (φ' ω) (ψ ω) (hw ω) (hγ₀ ω) (h1γ₀ ω) (A_free ω) (η_free ω) (ξ ω) η k := by
  have mV : ∀ i j, Measurable (fun ω =>
      layerDefectIso (hT₁ ω) (hT₂ ω) (φ ω) (φ' ω) (ψ ω) (hw ω) i j) := by
    unfold layerDefectIso
    apply measurable_defectIsometry
    intro z j
    unfold layerThreeChannel
    rcases j with (j|j)|j
    · simp only [threeChannelMat_inl_inl, Matrix.diagonal_mul]
      exact (Complex.continuous_ofReal.measurable.comp (mφ z.val)).mul (mT₁ z j)
    · simp only [threeChannelMat_inl_inr, Matrix.diagonal_mul]
      exact (Complex.continuous_ofReal.measurable.comp (mφ' z.val)).mul (mT₂ z j)
    · simp only [threeChannelMat_inr, Matrix.diagonal_apply]
      by_cases he : z = j
      · simp only [ite_eq_left he]
        exact Complex.continuous_ofReal.measurable.comp (mψ _)
      · simp only [ite_eq_right he]
        exact measurable_const
  have ma := measurable_seaInput hγ₀ h1γ₀ mγ
  have mw := measurable_seaWeight ma k.2.2.1
  have mroot := Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp mw)
  let ζ := restrConf I η
  let ζ' := restrConf I' η
  have mp (Y) : Measurable (fun ω => parityPow (holes ζ').card (ψ₁ ω k.1 ζ) Y) := by
    simp only [parityPow_apply]
    exact measurable_const.mul (m₁ k.1 ζ Y)
  have mv := measurable_wedge (measurable_wedge mp (m₂ k.2.1 ζ')) (measurable_seaDet ma k.2.2.1)
  have mu := measurable_unwrap (measurable_secondQuant mV mv)
    (holes (restrConf (layer I I') η)) k.2.2.2.1
  have ms := measurable_spinFactor A_free mA ξ mξ (restrConf (layer I I') η)
  have me := mη (fun z => (η z).getD 0) k.2.2.2.2
  exact Measurable.ite (measurable_avoid A_free mA (holes η))
    ((((measurable_const.mul mroot).mul mu).mul ms).mul me) measurable_const

lemma measurable_euclidean_inner {κ : Type} [Fintype κ]
    {u v : Ω → EuclideanSpace ℂ κ} (hu : ∀ i, Measurable fun ω => u ω i)
    (hv : ∀ i, Measurable fun ω => v ω i) :
    Measurable fun ω => ⟪u ω, v ω⟫_ℂ := by
  simp only [PiLp.inner_apply,RCLike.inner_apply]
  exact Finset.measurable_sum _ fun i _ =>
    (hv i).mul (Complex.continuous_conj.measurable.comp (hu i))

end WeakExchange.JointState
