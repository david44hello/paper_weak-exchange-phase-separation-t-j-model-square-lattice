-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointSideCharge
import Mathlib

/-! # One exterior, its measured state, its two cutoffs and its own energy -/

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
local instance instDecidableEqSitesJointSideCharge {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

/-- Data used on one side of the layer. The spatial masks g and gp may
depend on both the exchange and coherent readings on that side. -/
structure Side (W : Region d L) (τ : ℝ) (P : Finset (Region d L)) (ι κ : Type)
    [Fintype κ] where
  nonempty : W.Nonempty
  outside : ∀ D ∈ P, D ⊆ Wᶜ
  disjoint : (P : Set (Region d L)).PairwiseDisjoint id
  cell : ↥Wᶜ → ι
  wave : TJConf (Sites d L) → EuclideanSpace ℂ κ
  unit : nsq wave = 1
  g : ReadSpace W τ P ι → Sites d L → ℝ
  gp : ReadSpace W τ P ι → Sites d L → ℝ
  bound : ∀ ω x, g ω x ∈ Set.Icc (0:ℝ) 1 ∧ gp ω x ∈ Set.Icc (0:ℝ) 1
  meas : ∀ z, Measurable (fun ω => g ω z) ∧ Measurable (fun ω => gp ω z)

namespace Side
variable (s : Side W τ P ι κ)

abbrev f (ω : ReadSpace W τ P ι) := readFock W s.cell s.wave ω
abbrev spin (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) := whitneySpin W ς kc s.cell ω.2
abbrev T (X : Region d L) (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) :=
  whitneyRows X W ς kc s.cell ω.2
abbrev keep (R w : ℝ) (ω : ReadSpace W τ P ι) := retained R w W (s.g ω)
def sea (R w : ℝ) (ω : ReadSpace W τ P ι) (z : Sites d L) :=
  oneSideSeaWeight w (depth R W z) (s.g ω z) (s.gp ω z)
abbrev charge (R w ς : ℝ) (kc : ℕ) := readCharge R w ς kc W s.cell s.wave s.g
abbrev mass (ω : ReadSpace W τ P ι) := nsqSide (s.f ω)

lemma normal (hτ : 0 < τ) :
    Integrable s.mass (readMeasure W τ P ι) ∧ (∫ ω, s.mass ω ∂readMeasure W τ P ι) = 1 := by
  obtain ⟨hi,he⟩ := readFock_norm W hτ s.disjoint s.cell s.wave
  exact ⟨hi,he.trans s.unit⟩

section Geometry
omit [Fintype ι] [DecidableEq ι]

lemma mT (X : Region d L) (ς : ℝ) (kc : ℕ) (x : ↥X) (y : ↥Wᶜ) :
    Measurable fun ω => s.T X ς kc ω x y :=
  (measurable_whitneyRows X W ς kc s.cell x y).comp measurable_snd

lemma mSpin (ς : ℝ) (kc : ℕ) (z : Sites d L) (i : Fin 2) :
    Measurable fun ω => s.spin ς kc ω z i :=
  (measurable_pi_apply i).comp ((measurable_whitneySpin W ς kc s.cell z).comp measurable_snd)

lemma mKeep (R w : ℝ) (z : Sites d L) : Measurable fun ω => s.keep R w ω z :=
  measurable_const.mul ((s.meas z).1.max measurable_const)

lemma mSea (R w : ℝ) (z : Sites d L) : Measurable fun ω => s.sea R w ω z := by
  unfold sea oneSideSeaWeight
  by_cases h : depth R W z ≤ 4*w
  · simp only [ite_eq_left h]
    exact (measurable_const.mul (s.meas z).1).mul (s.meas z).2
  · simp only [ite_eq_right h]
    exact ((s.meas z).1.mul (s.meas z).2).max measurable_const

lemma contraction {X : Region d L} (hX : X ⊆ Wᶜ) (hς : 0 < ς) (hL : 2^kc ∣ L)
    (ω : ReadSpace W τ P ι) :
    (1 - s.T X ς kc ω * (s.T X ς kc ω)ᴴ).PosSemidef :=
  whitneyRows_contraction hX s.nonempty hς hL _ _

lemma pin (I J : Region d L) (hς : 0 < ς) (hl : ς < 1) (hw : 1 ≤ w) (hR : 1 ≤ R)
    (kc : ℕ) (ω : ReadSpace W τ P ι) :
    Pinned (s.keep R w ω) (s.T (layer I J) ς kc ω) :=
  whitneyRows_pinned s.nonempty hς hl hw hR kc _ (fun z => (s.bound ω z).1.2) _ _

end Geometry

lemma meas_charge (hς : 0 < ς) (hw : 1 ≤ w) (hR : 1 ≤ R) (kc : ℕ)
    (h : Wide R w W J) :
    Measurable (s.charge R w ς kc) ∧ ∀ ω, 0 ≤ s.charge R w ς kc ω := by
  have he : s.charge R w ς kc = fun ω =>
      channelEnergy (s.keep R w ω) (s.T (layer W J) ς kc ω) (s.spin ς kc ω) (s.f ω) :=
    funext fun ω => (channelEnergy_readCharge kc s.nonempty hς (I := W) (J := J)
      Finset.inter_subset_left s.cell s.wave s.g ω (h.zero_bonds hw hR (s.g ω))).symm
  rw [he]
  exact ⟨measurable_channelEnergy (F := s.f) (readFock_measurable W s.cell s.wave)
    (s.mSpin ς kc) (s.mKeep R w) (s.mT _ ς kc),fun _ => channel_nonneg ..⟩

end Side
end WeakExchange.JointState
