-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointMeasureCost
public import WeakExchange.JointCollar
public import WeakExchange.JointWithReadings
import Mathlib

/-! # Channel energy is insensitive to spinors outside the retained region -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory Whitney Reading
open HubbardDoping.Spin (Label)

local instance instDecidableEqSitesSideCharge {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {I J W : Region d L} {κ ι : Type} [Fintype κ]
    {φ : Sites d L → ℝ} {T : Matrix ↥(layer I J) ↥Wᶜ ℂ}
    {ξ ξ₀ : Sites d L → Spinor}

def channelEnergy (φ : Sites d L → ℝ) (T : Matrix ↥(layer I J) ↥Wᶜ ℂ)
    (ξ : Sites d L → Spinor) (F : κ → TJConf ↥W → Fock ↥Wᶜ) : ℝ :=
  layerPairs (channelPair φ T ξ F) + boundarySum F ξ

lemma channelEnergy_congr (hp : Pinned φ T)
    (hb : ∀ e ∈ boundary d L W, e.2 ∈ layer I J)
    (hξ : ∀ z ∈ layer I J, φ z ≠ 0 → ξ z = ξ₀ z)
    (F : κ → TJConf ↥W → Fock ↥Wᶜ) :
    channelEnergy φ T ξ F = channelEnergy φ T ξ₀ F := by
  have hm (u : Fock ↥Wᶜ) (X : Finset ↥Wᶜ) (z : ↥(layer I J)) :
      modTexVec φ T ξ u X z = modTexVec φ T ξ₀ u X z := by
    by_cases hz : φ z.val = 0
    · simp [modTexVec,hz]
    · rw [modTexVec,modTexVec,hξ _ z.property hz]
  unfold channelEnergy
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg layerPairs (funext fun x => funext fun y => ?_)
    simp only [channelPair,hm]
  · unfold boundarySum
    refine Finset.sum_congr rfl fun e he => ?_
    have heq := hξ _ (hb e he) (by rw [(hp e he (hb e he)).1]; norm_num)
    simp only [boundaryEdgeCost,heq]

lemma measurable_channelEnergy {Ω : Type} [MeasurableSpace Ω]
    {φ : Ω → Sites d L → ℝ} {T : Ω → Matrix ↥(layer I J) ↥Wᶜ ℂ}
    {ξ : Ω → Sites d L → Spinor} {F : Ω → κ → TJConf ↥W → Fock ↥Wᶜ}
    (mF : ∀ i a Y, Measurable (fun ω => F ω i a Y))
    (mξ : ∀ x s, Measurable (fun ω => ξ ω x s))
    (mφ : ∀ x, Measurable (fun ω => φ ω x))
    (mT : ∀ x y, Measurable (fun ω => T ω x y)) :
    Measurable fun ω => channelEnergy (φ ω) (T ω) (ξ ω) (F ω) :=
  (measurable_layer_channel mF mξ mφ mT).add (measurable_boundarySum mF mξ)

theorem sea_nonneg {ι : Type*} (K : Finset ι)
    {Γ : Matrix (Sites d L) (Sites d L) ℝ} (hΓ : IsRealProjKernel Γ)
    (ψ : Sites d L → ℝ) (θ : ι → Sites d L → ℝ) (c : ι → Sites d L → ℂ)
    (ξ : Sites d L → Spinor) (hξ : ∀ z ∈ layer I J, sq2 (ξ z) = 1) :
    0 ≤ layerPairs (seaPairForm ψ (seaGamma0 K Γ θ c (layer I J)) ξ) := by
  rw [layerPairs_sea K hΓ ψ θ c ξ hξ]
  exact layerPairs_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- One side depends only on its own spectral readings and coherent labels. -/
def readCharge [Fintype ι] [DecidableEq ι] {τ : ℝ} {P : Finset (Region d L)}
    (R w ς : ℝ) (kc : ℕ) (W : Region d L) (c : ↥Wᶜ → ι)
    (f : TJConf (Sites d L) → EuclideanSpace ℂ κ)
    (g : ReadSpace W τ P ι → Sites d L → ℝ) (ω : ReadSpace W τ P ι) : ℝ :=
  exteriorEnergy W (whitneyKernel d L ς kc Wᶜ) (labelSpinor Wᶜ c ω.2)
    (retained R w W (g ω)) (readFock W c f ω) +
    boundarySum (readFock W c f ω) (whitneySpin W ς kc c ω.2)

lemma channelEnergy_readCharge [Fintype ι] [DecidableEq ι] {τ : ℝ} {P : Finset (Region d L)}
    {R w ς : ℝ} (kc : ℕ) (hW : W.Nonempty) (hς : 0 < ς)
    (hX : layer I J ⊆ Wᶜ) (c : ↥Wᶜ → ι) (f : TJConf (Sites d L) → EuclideanSpace ℂ κ)
    (g : ReadSpace W τ P ι → Sites d L → ℝ) (ω : ReadSpace W τ P ι)
    (hz : ∀ e ∈ bonds d L Wᶜ, e ∉ bonds d L (layer I J) →
      retained R w W (g ω) e.1 = 0 ∧ retained R w W (g ω) e.2 = 0) :
    channelEnergy (retained R w W (g ω)) (whitneyRows (layer I J) W ς kc c ω.2)
      (whitneySpin W ς kc c ω.2) (readFock W c f ω) = readCharge R w ς kc W c f g ω := by
  unfold channelEnergy readCharge whitneyRows
  rw [channel_energy_eq_exterior hX (whitneySpin_spec hW hς kc c ω.2) _
    (fun _ _ _ => rfl) hz]

end WeakExchange.JointState
