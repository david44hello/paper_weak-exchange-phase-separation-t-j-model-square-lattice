-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHoleNumber
public import WeakExchange.JointFormula
import Mathlib

/-! # Conservation of the total count including auxiliary vacancies -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

section Wedge
variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

lemma unwrap_ne {u : Fock (B ⊕ E)} {X : Finset B} {Y : Finset E} :
    unwrapWedge u X Y ≠ 0 ↔ u (Tensor.joinS (Equiv.refl _) X Y) ≠ 0 := by
  obtain ⟨e,he,hu⟩ := exists_wedgeSign X Y
  have hn : e ≠ 0 := by intro h; simp [h] at he
  rw [unwrapWedge,hu,inner_smul_left,inner_fockKet_left]
  simp [hn]

lemma wedge_split {u : Fock B} {v : Fock E} {T : Finset (B ⊕ E)} (ht : fockWedge u v T ≠ 0) :
    ∃ X : Finset B, ∃ Y : Finset E, u X ≠ 0 ∧ v Y ≠ 0 ∧ T.card = X.card + Y.card := by
  obtain ⟨X,Y,rfl⟩ := Tensor.exists_joinS (Equiv.refl _) T
  have hn := unwrap_ne.mpr ht
  rw [unwrapWedge_fockWedge] at hn
  exact ⟨X,Y,left_ne_zero_of_mul hn,right_ne_zero_of_mul hn,Tensor.card_joinS _ _ _⟩

lemma second_split {V : Matrix E B ℂ} {u : Fock B} {Y : Finset E}
    (hy : secondQuant V u Y ≠ 0) : ∃ X : Finset B, u X ≠ 0 ∧ Y.card = X.card := by
  by_contra h
  push Not at h
  apply hy
  rw [fock_decomp u,map_sum]
  simp only [map_smul,WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_eq_zero fun X _ => ?_
  by_cases hx : u X = 0
  · rw [hx,zero_mul]
  · rw [secondQuant_fockKet_sector V X Y (h X hx),mul_zero]

end Wedge

local instance instDecidableEqSitesNumber {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
set_option maxHeartbeats 800000 in
theorem jointWaveFixed_sectors {I I' : Region d L} (hdisj : Disjoint I I')
    {κ₁ κ₂ κ_A : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κ_A]
    (ψ₁ : κ₁ → TJConf ↥I → Fock ↥Iᶜ)
    (ψ₂ : κ₂ → TJConf ↥I' → Fock ↥I'ᶜ)
    {T₁ : Matrix ↥(layer I I') ↥Iᶜ ℂ} (hT₁ : (1 - T₁ * T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer I I') ↥I'ᶜ ℂ} (hT₂ : (1 - T₂ * T₂ᴴ).PosSemidef)
    (φ φ' ψ : Sites d L → ℝ)
    (hw : ∀ z ∈ layer I I', (φ z) ^ 2 + (ψ z) ^ 2 + (φ' z) ^ 2 ≤ 1)
    {γ₀ : Matrix ↥(layer I I') ↥(layer I I') ℂ}
    (hγ₀ : γ₀.PosSemidef) (h1γ₀ : (1 - γ₀).PosSemidef)
    (A : Region d L) (g : Cfg ↥A → EuclideanSpace ℂ κ_A) (ξ : Sites d L → Spinor)
    (h₁ : HasFixedHoleSector ψ₁) (h₂ : HasFixedHoleSector ψ₂) :
    SectorMixture (jointWaveFixed hdisj ψ₁ ψ₂ hT₁ hT₂ φ φ' ψ hw hγ₀ h1γ₀ A g ξ) := by
  rintro ⟨i,j,S,Z,k⟩
  obtain ⟨n,hn⟩ := h₁ i
  obtain ⟨m,hm⟩ := h₂ j
  refine ⟨n+m+S.card-Z.card,fun η hne => ?_⟩
  by_contra he
  dsimp only [jointWaveFixed,WithLp.ofLp_toLp] at he
  split at he
  · have hu := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul he))
    obtain ⟨T,hT,ht⟩ := second_split (unwrap_ne.mp hu)
    obtain ⟨D,F,hD,hF,hd⟩ := wedge_split hT
    obtain ⟨X,Y,hX,hY,hxy⟩ := wedge_split hD
    rw [parityPow_apply] at hX
    have hn' := hn _ _ (right_ne_zero_of_mul hX)
    have hm' := hm _ _ hY
    have hf : F.card = S.card := by
      by_contra hc
      exact hF ((sea_spec (seaInput hγ₀ h1γ₀)).2.2.1 S F hc)
    have hcard : (holes η).card =
        (holes (restrConf I η)).card + (holes (restrConf I' η)).card +
        (holes (restrConf (layer I I') η)).card := by
      conv_lhs => rw [← triJoinT_restrConf hdisj η, holes_triJoinT,triJoinS,
        Tensor.card_joinS,Tensor.card_joinS]
    rw [Tensor.card_joinS] at ht
    omega
  · exact he rfl

variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']
variable {K H : Type} [Fintype H] {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}

theorem Gluing.mixture (G : Gluing R w ς kc s r K H) (h₁ : SectorMixture s.wave) (h₂ : SectorMixture r.wave)
    (ω : ReadPair I J τ P P' ι ι') : SectorMixture (G.wave ω) :=
  jointWaveFixed_sectors G.hd _ _ _ _ _ _ _ _ _ _ _ _ _
    (readFock_mixture I s.cell s.wave h₁ ω.1) (readFock_mixture J r.cell r.wave h₂ ω.2)

end WeakExchange.JointState
