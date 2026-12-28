-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointSideData
import Mathlib

/-! # Two exterior readings and the spatial data for the joint wave -/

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
local instance instDecidableEqSitesJointSideData {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

/-- Geometric and spin data of Section 13.2. K indexes the scalar patches
and H purifies the state on the cells kept free of holes. No energy or
marginal identity is an input. -/
structure Gluing (R w ς : ℝ) (kc : ℕ) (s : Side I τ P ι κ) (r : Side J τ P' ι' κ')
    (K H : Type) [Fintype H] where
  hR : 1 ≤ R
  hw : 1 ≤ w
  hς : 0 < ς
  small : ς < 1
  divides : 2^kc ∣ L
  wide : Wide R w I J
  spin : ReadPair I J τ P P' ι ι' → Sites d L → Spinor
  norm : ∀ ω, ∀ x ∈ layer I J, sq2 (spin ω x) = 1
  first : ∀ ω, ∀ x ∈ layer I J, depth R I x < 2*w → spin ω x = s.spin ς kc ω.1 x
  second : ∀ ω, ∀ x ∈ layer I J, depth R J x < 2*w → spin ω x = r.spin ς kc ω.2 x
  mSpin : ∀ x t, Measurable (fun ω => spin ω x t)
  patches : Finset K
  Γ : Matrix (Sites d L) (Sites d L) ℝ
  proj : IsRealProjKernel Γ
  θ : ReadPair I J τ P P' ι ι' → K → Sites d L → ℝ
  c : ReadPair I J τ P P' ι ι' → K → Sites d L → ℂ
  cover : ∀ ω, ∀ x ∈ layer I J, ∑ k ∈ patches, (θ ω k x)^2 * ‖c ω k x‖^2 ≤ 1
  mθ : ∀ k z, Measurable (fun ω => θ ω k z)
  mc : ∀ k z, Measurable (fun ω => c ω k z)
  free : ReadPair I J τ P P' ι ι' → Region d L
  subset : ∀ ω, free ω ⊆ layer I J
  away : ∀ ω, ∀ z ∈ free ω,
    (s.g ω.1 z = 0 ∧ 2 ≤ depth R I z ∧ depth R I z ≤ 4*w ∧ 2*w ≤ depth R J z) ∨
    (r.g ω.2 z = 0 ∧ 2 ≤ depth R J z ∧ depth R J z ≤ 4*w ∧ 2*w ≤ depth R I z)
  mFree : ∀ z, MeasurableSet {ω | z ∈ free ω}
  state : ∀ ω, Cfg ↥(free ω) → EuclideanSpace ℂ H
  unit : ∀ ω, (∑ σ, ‖state ω σ‖^2) = 1
  mState : ∀ (σ : Cfg (Sites d L)) k, Measurable (fun ω => state ω (fun z => σ z.val) k)

variable {K H : Type} [Fintype H] {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}

namespace Gluing
variable (G : Gluing R w ς kc s r K H)

omit [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

include G in
lemma pos : 0 < w := lt_of_lt_of_le zero_lt_one G.hw
include G in
lemma hd : Disjoint I J := G.wide.disjoint G.pos
include G in
lemma separated : ∀ x ∈ I, ∀ y ∈ J, ¬(torusGraph d.toNat L).Adj x y :=
  G.wide.separated G.hw G.hR

def weight (_G : Gluing R w ς kc s r K H) (ω : ReadPair I J τ P P' ι ι') (z : Sites d L) : ℝ :=
  s.sea R w ω.1 z * r.sea R w ω.2 z

lemma mWeight (z : Sites d L) : Measurable (fun ω => G.weight ω z) :=
  ((s.mSea R w z).comp measurable_fst).mul ((r.mSea R w z).comp measurable_snd)

lemma budget (ω : ReadPair I J τ P P' ι ι') (z : Sites d L) :
    (s.keep R w ω.1 z)^2 + (G.weight ω z)^2 + (r.keep R w ω.2 z)^2 ≤ 1 := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := s.bound ω.1 z
  obtain ⟨⟨h₅,h₆⟩,⟨h₇,h₈⟩⟩ := r.bound ω.2 z
  exact joint_weights_sq_sum_le_one G.pos h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    (G.wide.zero_product G.pos (s.g ω.1) (r.g ω.2) z)

lemma vanish (ω : ReadPair I J τ P P' ι ι') (z : Sites d L) (hz : z ∈ G.free ω) :
    s.keep R w ω.1 z = 0 ∧ r.keep R w ω.2 z = 0 ∧ G.weight ω z = 0 := by
  rcases G.away ω z hz with ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩
  · refine ⟨keepWeight_eq_zero_of_bad_ge_two h₁ h₂,retained_zero G.pos _ h₄,?_⟩
    unfold weight Side.sea
    rw [oneSideSeaWeight_eq_zero_of_bad_le_four_w h₁ h₃,zero_mul]
  · refine ⟨retained_zero G.pos _ h₄,keepWeight_eq_zero_of_bad_ge_two h₁ h₂,?_⟩
    unfold weight Side.sea
    rw [oneSideSeaWeight_eq_zero_of_bad_le_four_w h₁ h₃,mul_zero]

def gamma (ω : ReadPair I J τ P P' ι ι') := seaGamma0 G.patches G.Γ (G.θ ω) (G.c ω) (layer I J)

lemma positive (ω : ReadPair I J τ P P' ι ι') : (G.gamma ω).PosSemidef :=
  seaGamma0_posSemidef _ G.proj _ _ _

lemma bounded (ω : ReadPair I J τ P P' ι ι') : (1 - G.gamma ω).PosSemidef :=
  one_sub_seaGamma0_posSemidef _ G.proj _ _ _ (fun x => G.cover ω _ x.property)

lemma mGamma (x y : ↥(layer I J)) : Measurable (fun ω => G.gamma ω x y) := by
  simp only [gamma,seaGamma0,Matrix.of_apply]
  refine Finset.measurable_sum _ fun k _ => ?_
  exact (((Complex.continuous_ofReal.measurable.comp (G.mθ k x.val)).mul
    (G.mc k x.val)).mul measurable_const).mul
      ((Complex.continuous_conj.measurable.comp (G.mc k y.val)).mul
        (Complex.continuous_ofReal.measurable.comp (G.mθ k y.val)))

end Gluing
end WeakExchange.JointState
