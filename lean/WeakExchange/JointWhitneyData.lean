-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointTextureMeas
import Mathlib

/-! # Coherent cell labels and Whitney transfer at both interfaces -/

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
open HubbardDoping.Spin (Label)
local instance instDecidableEqSitesWhitney {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]

variable {ι : Type} {W I J : Region d L}

/-- The Section 10 spin field in a fixed coherent configuration. -/
def whitneySpin (W : Region d L) (ς : ℝ) (kc : ℕ) (c : ↥Wᶜ → ι) (ω : ι → Label ↥Wᶜ) :=
  mkTextureSpinor Wᶜ (whitneyKernel d L ς kc Wᶜ) (labelSpinor Wᶜ c ω) (innerStrip ς W)

def whitneyRows (X W : Region d L) (ς : ℝ) (kc : ℕ) (c : ↥Wᶜ → ι)
    (ω : ι → Label ↥Wᶜ) :=
  textureRows X Wᶜ (whitneyKernel d L ς kc Wᶜ) (labelSpinor Wᶜ c ω) (whitneySpin W ς kc c ω)

theorem whitneySpin_spec (hW : W.Nonempty) {ς : ℝ} (hς : 0 < ς)
    (kc : ℕ) (c : ↥Wᶜ → ι) (ω : ι → Label ↥Wᶜ) :
    IsTextureSpinorField Wᶜ (whitneyKernel d L ς kc Wᶜ) (labelSpinor Wᶜ c ω) (innerStrip ς W)
      (whitneySpin W ς kc c ω) := by
  refine isTextureSpinorField_mkTextureSpinor (labelSpinor_unit _ _ _) fun x hx => ?_
  obtain ⟨hx,hr⟩ := Finset.mem_filter.mp hx
  exact textureN_eq_siteBloch_of_isIdentityAt _
    (whitney_identity_at hς (by rwa [compl_compl]) hx (by rwa [compl_compl]))

theorem whitneyRows_contraction {X : Region d L} (hX : X ⊆ Wᶜ)
    (hW : W.Nonempty) {ς : ℝ} (hς : 0 < ς) {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (c : ↥Wᶜ → ι) (ω : ι → Label ↥Wᶜ) :
    let T := whitneyRows X W ς kc c ω
    (1 - T * Tᴴ).PosSemidef :=
  textureRows_contraction hX (whitney_markov hL ς _).toIsAveragingKernel
    (fun x _ => labelSpinor_unit _ _ _ x) (whitneySpin_spec hW hς kc c ω)

theorem whitneyRows_pinned (hW : W.Nonempty) {ς w R : ℝ} (hς : 0 < ς) (hsmall : ς < 1)
    (hw : 1 ≤ w) (hR : 1 ≤ R) (kc : ℕ) (g : Sites d L → ℝ) (hg : ∀ z, g z ≤ 1)
    (c : ↥Wᶜ → ι) (ω : ι → Label ↥Wᶜ) :
    Pinned (fun z => keepWeight w ((torusDist W z:ℝ) / R) (g z))
      (whitneyRows (layer I J) W ς kc c ω) :=
  pinned_whitney hς hsmall hw hR g hg (fun x _ => labelSpinor_unit _ _ _ x)
    (whitneySpin_spec hW hς kc c ω)

lemma measurable_whitneySpin (W : Region d L) (ς : ℝ) (kc : ℕ) (c : ↥Wᶜ → ι)
    (x : Sites d L) :
    Measurable (fun ω => whitneySpin W ς kc c ω x) :=
  measurable_mkTextureSpinor _ _ (measurable_labelSpinor Wᶜ c) _ x

lemma measurable_whitneyRows (X W : Region d L) (ς : ℝ) (kc : ℕ) (c : ↥Wᶜ → ι)
    (x : ↥X) (y : ↥Wᶜ) :
    Measurable (fun ω => whitneyRows X W ς kc c ω x y) :=
  measurable_textureRows _ _ (measurable_labelSpinor Wᶜ c) (measurable_whitneySpin W ς kc c) x y

end WeakExchange.JointState
