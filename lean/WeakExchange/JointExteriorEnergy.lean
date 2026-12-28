-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointTextureRows
import Mathlib

/-! # From the physical layer to the sum over all exterior bonds -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open Whitney
local instance instDecidableEqSitesOuter {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {I J E W : Region d L} {S : Sites d L → Sites d L → ℝ}
    {χ ξ ξ₀ : Sites d L → Spinor} {B : Region d L} {κ : Type} [Fintype κ]

/-- The weighted G of Section 10, evaluated on one annihilation amplitude
and extended by zero on input sites outside E. -/
def weightedG (E : Region d L) (S : Sites d L → Sites d L → ℝ)
    (χ : Sites d L → Spinor) (φ : Sites d L → ℝ) (u : Fock ↥E)
    (Y : Finset ↥E) (x : Sites d L) : Spinor :=
  let v := extendAmp E (fun z => annihilate z u Y)
  (φ x : ℂ) • (textureGM E S χ (embedConjSpinor χ v) x).ofLp

lemma modTexVec_eq_weightedG (hX : layer I J ⊆ E)
    (hξ : IsTextureSpinorField E S χ B ξ₀)
    (φ : Sites d L → ℝ) (hsame : ∀ z ∈ layer I J, φ z ≠ 0 → ξ z = ξ₀ z)
    (u : Fock ↥E) (Y : Finset ↥E) (x : ↥(layer I J)) :
    modTexVec φ (textureRows (layer I J) E S χ ξ₀) ξ u Y x =
      weightedG E S χ φ u Y x.val := by
  let v := extendAmp E (fun z => annihilate z u Y)
  have he : (∑ z, textureRows (layer I J) E S χ ξ₀ x z * annihilate z u Y) =
      textureTM E S χ ξ₀ v x.val := by
    rw [← textureRows_apply (X := layer I J) (x := x) v]
    exact Finset.sum_congr rfl fun z _ => by simp [v,extendAmp, z.property]
  by_cases hx : φ x.val = 0
  · simp [modTexVec,weightedG,hx]
  unfold modTexVec
  rw [he,hsame _ x.property hx]
  dsimp only [weightedG,textureGM]
  rw [textureG_eq_star_spinor_smul_textureT isTextureCutoff_textureCutoff hξ _ (hX x.property)]
  funext i
  change ((φ x.val:ℂ) * textureTM E S χ ξ₀ v x.val) * star (ξ₀ x.val i) =
    (φ x.val:ℂ) * (star (ξ₀ x.val i) * textureTM E S χ ξ₀ v x.val)
  ring

def exteriorPair (W : Region d L) (S : Sites d L → Sites d L → ℝ)
    (χ : Sites d L → Spinor) (φ : Sites d L → ℝ)
    (F : κ → TJConf ↥W → Fock ↥Wᶜ) (x y : Sites d L) : ℝ :=
  ∑ a, ∑ i, ∑ Y, sq2 (weightedG Wᶜ S χ φ (F i a) Y y - weightedG Wᶜ S χ φ (F i a) Y x)

def exteriorEnergy (W : Region d L) (S : Sites d L → Sites d L → ℝ)
    (χ : Sites d L → Spinor) (φ : Sites d L → ℝ)
    (F : κ → TJConf ↥W → Fock ↥Wᶜ) : ℝ :=
  (∑ e ∈ bonds d L Wᶜ, exteriorPair W S χ φ F e.1 e.2) / 2

/-- No extra cost from the opposite side when the weight vanishes
on each end of every exterior bond that leaves the layer. -/
theorem channel_energy_eq_exterior (hX : layer I J ⊆ Wᶜ)
    (hξ : IsTextureSpinorField Wᶜ S χ B ξ₀)
    (φ : Sites d L → ℝ) (hsame : ∀ z ∈ layer I J, φ z ≠ 0 → ξ z = ξ₀ z)
    (hz : ∀ e ∈ bonds d L Wᶜ, e ∉ bonds d L (layer I J) → φ e.1 = 0 ∧ φ e.2 = 0)
    (F : κ → TJConf ↥W → Fock ↥Wᶜ) :
    layerPairs (channelPair φ (textureRows (layer I J) Wᶜ S χ ξ₀) ξ F) =
      exteriorEnergy W S χ φ F := by
  unfold layerPairs exteriorEnergy
  refine congrArg (· / 2) (Eq.trans ?_ (Finset.sum_subset (Crude.bonds_mono hX) ?_))
  · refine Finset.sum_congr rfl fun e he => ?_
    rw [dite_eq_left (Finset.mem_product.mp (Finset.mem_filter.mp he).1)]
    simp only [channelPair,exteriorPair,modTexVec_eq_weightedG hX hξ φ hsame]
  · intro e he hn
    obtain ⟨h₁,h₂⟩ := hz _ he hn
    simp [exteriorPair,weightedG,h₁,h₂,sq2]

end WeakExchange.JointState
