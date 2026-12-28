-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointFormula
public import WeakExchange.JointPatchPhase
public import WeakExchange.GluePriceSea
import Mathlib

/-! # The torus sea on the same measurable patch phases -/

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
local instance instDecidableEqSitesJointFormula {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

/-- Spatial input to the torus sea. Patch partition, unit phase, projection
kernel and positive contraction are all constructed from these data. -/
structure SeaProfile (R w ς : ℝ) (kc : ℕ) (s : Side I τ P ι κ) (r : Side J τ P' ι' κ')
    (H : Type) [Fintype H] where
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
  free : ReadPair I J τ P P' ι ι' → Region d L
  subset : ∀ ω, free ω ⊆ layer I J
  away : ∀ ω, ∀ z ∈ free ω,
    (s.g ω.1 z = 0 ∧ 2 ≤ depth R I z ∧ depth R I z ≤ 4*w ∧ 2*w ≤ depth R J z) ∨
    (r.g ω.2 z = 0 ∧ 2 ≤ depth R J z ∧ depth R J z ≤ 4*w ∧ 2*w ≤ depth R I z)
  mFree : ∀ z, MeasurableSet {ω | z ∈ free ω}
  state : ∀ ω, Cfg ↥(free ω) → EuclideanSpace ℂ H
  unit : ∀ ω, (∑ σ, ‖state ω σ‖^2) = 1
  mState : ∀ (σ : Cfg (Sites d L)) k, Measurable (fun ω => state ω (fun z => σ z.val) k)

variable {H : Type} [Fintype H] {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}

namespace SeaProfile
variable (A : SeaProfile R w ς kc s r H)

omit [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

abbrev patch (R w : ℝ) (I J : Region d L) :=
  GluePrice.seaTheta ⌊w*R/32⌋₊ R w I J

def mask (_A : SeaProfile R w ς kc s r H) (ω : ReadPair I J τ P P' ι ι') (x : Sites d L) : ℝ :=
  s.sea R w ω.1 x * r.sea R w ω.2 x

lemma mask_meas (x : Sites d L) : Measurable (fun ω => A.mask ω x) :=
  ((s.mSea R w x).comp measurable_fst).mul ((r.mSea R w x).comp measurable_snd)

lemma mask_off (ω : ReadPair I J τ P P' ι ι') {x : Sites d L} (hx : x ∉ layer I J) :
    A.mask ω x = 0 := by
  have hw : 0 < w := lt_of_lt_of_le zero_lt_one A.hw
  have he (W : Region d L) (h : x ∈ W) : depth R W x ≤ w := by
    simp [depth,torusDist_eq_zero_of_mem h,hw.le]
  unfold mask Side.sea
  by_cases hi : x ∈ I
  · rw [oneSideSeaWeight_eq_zero_of_le_w hw (he I hi),zero_mul]
  · have hj : x ∈ J := Classical.byContradiction fun hj => hx (mem_layer.mpr ⟨hi,hj⟩)
    rw [oneSideSeaWeight_eq_zero_of_le_w hw (he J hj),mul_zero]

def active (ω : ReadPair I J τ P P' ι ι') (k : Option (Sites d L)) : Region d L :=
  Finset.univ.filter fun x => A.mask ω x * patch R w I J k x ≠ 0

lemma active_mem (ω : ReadPair I J τ P P' ι ι') (k : Option (Sites d L)) {x : Sites d L}
    (hx : x ∈ A.active ω k) : x ∈ layer I J := by
  by_contra h
  exact (Finset.mem_filter.mp hx).2 (by rw [A.mask_off ω h,zero_mul])

lemma active_meas (k : Option (Sites d L)) (x : Sites d L) :
    MeasurableSet {ω | x ∈ A.active ω k} := by
  simp only [active,Finset.mem_filter,Finset.mem_univ,true_and]
  exact (measurableSet_eq_fun ((A.mask_meas x).mul measurable_const) measurable_const).compl

def phase (ω : ReadPair I J τ P P' ι ι') (k : Option (Sites d L)) (x : Sites d L) : ℂ :=
  align (anchor (A.active ω k) (A.spin ω)) (A.spin ω x)

lemma phase_unit (ω : ReadPair I J τ P P' ι ι') (k : Option (Sites d L)) (x : Sites d L) :
    ‖A.phase ω k x‖ = 1 := align_unit _ _

lemma phase_meas (k : Option (Sites d L)) (x : Sites d L) :
    Measurable (fun ω => A.phase ω k x) := by
  have hs (y) : Measurable (fun ω => A.spin ω y) := measurable_pi_iff.mpr (A.mSpin y)
  exact align_meas (measurable_anchor (A.active_meas k) hs) (hs x)

def assemble (μ : ℝ) : Gluing R w ς kc s r (Option (Sites d L)) H where
  hR := A.hR
  hw := A.hw
  hς := A.hς
  small := A.small
  divides := A.divides
  wide := A.wide
  spin := A.spin
  norm := A.norm
  first := A.first
  second := A.second
  mSpin := A.mSpin
  patches := Finset.univ
  Γ := torusSeaR d L (nnFermiModes d L R μ)
  proj := nnFermiModes_isRealProjKernel d L R μ
  θ := fun _ => patch R w I J
  c := A.phase
  cover := by
    intro ω x _
    simp only [phase_unit,one_pow,mul_one,patch]
    exact (GluePrice.sum_seaTheta_sq _ _ _ _ _ _).le
  mθ := fun _ _ => measurable_const
  mc := A.phase_meas
  free := A.free
  subset := A.subset
  away := A.away
  mFree := A.mFree
  state := A.state
  unit := A.unit
  mState := A.mState

end SeaProfile
end WeakExchange.JointState
