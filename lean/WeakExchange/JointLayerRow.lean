-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointLiftedBond
import Mathlib

/-! # Layer hopping of the Slater mixture with the two interior configurations fixed -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesLayerRow {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]

def layerInput {I I' : Region d L} {κ₁ κ₂ : Type}
    (ψ₁ : κ₁ → TJConf ↥I → Fock ↥Iᶜ)
    (ψ₂ : κ₂ → TJConf ↥I' → Fock ↥I'ᶜ)
    (a : TJConf ↥I) (b : TJConf ↥I') (mix : SeaInput ↥(layer I I'))
    (i : κ₁) (j : κ₂) (S : Finset ↥(layer I I')) :=
  fockWedge (fockWedge (parityPow (holes b).card (ψ₁ i a)) (ψ₂ j b)) (seaDet mix S)

set_option maxHeartbeats 700000 in
lemma joint_layerRow {I I' : Region d L} (hdisj : Disjoint I I')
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
    (g : Cfg ↥A → EuclideanSpace ℂ κ_A) (ξ : Sites d L → Spinor)
    (a : TJConf ↥I) (b : TJConf ↥I')
    (k : JointAuxIdx d L I I' κ₁ κ₂ κ_A) :
    let mix := seaInput hγ₀ h1γ₀
    let V := layerDefectIso hT₁ hT₂ φ φ' ψ hw
    let U := secondQuant V (layerInput ψ₁ ψ₂ a b mix k.1 k.2.1 k.2.2.1)
    layerRow hdisj (jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A g ξ) a b k =
      spinLift hA (fun τ => g τ k.2.2.2.2) ξ
        (scaledRow (seaWeight mix k.2.2.1) U k.2.2.2.1) := by
  intro mix V U
  funext η
  let ζ := triJoinT hdisj a b η
  have hc : (fun z : ↥A => (triJoinT hdisj a b η z.val).getD 0) =
      fun z : ↥A => (η ⟨z.val,hA z.property⟩).getD 0 :=
    funext fun z => congrArg (fun o : Option (Fin 2) => o.getD 0)
      (triJoinT_of_mem_layer hdisj a b η (hA z.property))
  have htg : (triGauge hdisj ζ : ℂ) * (triGauge hdisj ζ : ℂ) = 1 := by
    exact_mod_cast triGauge_sq hdisj ζ
  simp only [layerRow,jointWaveFixed,WithLp.ofLp_toLp,restrConf_I_triJoinT,
    restrConf_I'_triJoinT,restrConf_layer_triJoinT,hc,spinLift,spinAmp,scaledRow]
  by_cases he : Disjoint (holes ζ) A
  · rw [ite_eq_left he]
    change (triGauge hdisj ζ : ℂ) *
      ((triGauge hdisj ζ : ℂ) * (Real.sqrt (seaWeight mix k.2.2.1) : ℂ) *
        unwrapWedge U (holes η) k.2.2.2.1 * layerSpinFactor A ξ η *
        g (fun z => (η ⟨z.val,hA z.property⟩).getD 0) k.2.2.2.2) = _
    simp only [← mul_assoc,htg,one_mul]
  · rw [ite_eq_right he,mul_zero]
    have hn : ¬∀ z ∈ holes η, z.val ∉ A :=
      fun h => he ((disjoint_holes_triJoinT_iff hdisj hA a b η).mpr h)
    have hzero : unwrapWedge U (holes η) k.2.2.2.1 = 0 :=
      unwrapWedge_eq_zero_of_mem_free hT₁ hT₂ hw hz _ hn _
    rw [hzero,mul_zero,zero_mul]

set_option maxHeartbeats 1400000 in
/-- Both ordered hops on a layer bond for a fixed pair of retained configurations. -/
theorem joint_row_bond {I I' : Region d L} (hdisj : Disjoint I I')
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
    {ξ : Sites d L → Spinor} (hξ : ∀ z ∈ layer I I', z ∉ A → sq2 (ξ z) = 1)
    (a : TJConf ↥I) (b : TJConf ↥I')
    {x y : ↥(layer I I')} (hxy : x ≠ y)
    (hx : sq2 (ξ x.val) = 1) (hy : sq2 (ξ y.val) = 1) :
    let F := jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A g ξ
    (∑ k, (ordCost (stdSign _) x y (layerRow hdisj F a b k) +
      ordCost (stdSign _) y x (layerRow hdisj F a b k))) =
      (∑ j, ‖ψ₂ j b‖^2) *
        (∑ i, ∑ Y, sq2 (modTexVec φ T₁ ξ (ψ₁ i a) Y y - modTexVec φ T₁ ξ (ψ₁ i a) Y x)) +
      (∑ i, ‖ψ₁ i a‖^2) *
        (∑ j, ∑ Y, sq2 (modTexVec φ' T₂ ξ (ψ₂ j b) Y y - modTexVec φ' T₂ ξ (ψ₂ j b) Y x)) +
      (∑ i, ‖ψ₁ i a‖^2) * (∑ j, ‖ψ₂ j b‖^2) * seaPairForm ψ γ₀ ξ x y := by
  intro F
  let mix := seaInput hγ₀ h1γ₀
  let V := layerDefectIso hT₁ hT₂ φ φ' ψ hw
  let U := fun i j S => secondQuant V (layerInput ψ₁ ψ₂ a b mix i j S)
  let M := fun i j S (z r : ↥(layer I I')) => (seaWeight mix S:ℂ) *
    ⟪annihilate (Sum.inl r) (U i j S),annihilate (Sum.inl z) (U i j S)⟫_ℂ
  let v := fun z : ↥(layer I I') => ξ z.val
  refine Eq.trans (b := hopForm v x y (fun z r => ∑ i, ∑ j, ∑ S, M i j S z r)) ?_
    (layer_hop_slice ψ₁ hs hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ a b ξ x y hx hy)
  rw [sum_jointAuxIdx,hopForm_sum _ _ _ _ (fun i z r => ∑ j, ∑ S, M i j S z r)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hopForm_sum _ _ _ _ (fun j z r => ∑ S, M i j S z r)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hopForm_sum _ _ _ _ (M i j)]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hU : ∀ X, (¬∀ z ∈ X, z.val ∉ A) → ∀ Z, unwrapWedge (U i j S) X Z = 0 :=
    fun _ hX Z => unwrapWedge_eq_zero_of_mem_free hT₁ hT₂ hw hz _ hX Z
  refine Eq.trans ?_ (lifted_bond hA hξ hg ((sea_spec mix).1 S) (U i j S) hU hxy)
  refine Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun k _ => ?_
  unfold F
  rw [joint_layerRow hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ hA hz g ξ a b]

end WeakExchange.JointState
