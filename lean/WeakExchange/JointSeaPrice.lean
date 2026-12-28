-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointSeaProfile
public import WeakExchange.JointSeaTrace
import Mathlib

/-! # The price of the sea in the measured joint state -/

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
local instance instDecidableEqSitesJointSeaProfile {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

variable {H : Type} [Fintype H] {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}

namespace SeaProfile
variable (A : SeaProfile R w ς kc s r H)

def direction (ω : ReadPair I J τ P P' ι ι') (x : Sites d L) := blochVec (A.spin ω x)

def patchSpin (ω : ReadPair I J τ P P' ι ι') (k : Option (Sites d L)) (x : Sites d L) :=
  A.phase ω k x • star (A.spin ω x)

def smallVariation (ω : ReadPair I J τ P P' ι ι') : Prop :=
  ∀ k, ∀ x ∈ A.active ω k, ∀ y ∈ A.active ω k,
    ∑ a, (A.direction ω x a - A.direction ω y a)^2 ≤ 1

omit [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] in
lemma patchSpin_unit (ω : ReadPair I J τ P P' ι ι') (k : Option (Sites d L)) (x : Sites d L)
    (hx : A.mask ω x * patch R w I J k x ≠ 0) : sq2 (A.patchSpin ω k x) = 1 := by
  have hm : x ∈ A.active ω k := Finset.mem_filter.mpr ⟨Finset.mem_univ x,hx⟩
  rw [patchSpin,sq2_smul,phase_unit,sq2_star,A.norm _ _ (A.active_mem ω k hm),one_pow,one_mul]

omit [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] in
lemma patchSpin_diff {ω : ReadPair I J τ P P' ι ι'} (h : A.smallVariation ω)
    (k : Option (Sites d L)) (x y : Sites d L)
    (hx : A.mask ω x * patch R w I J k x ≠ 0) (hy : A.mask ω y * patch R w I J k y ≠ 0) :
    sq2 (A.patchSpin ω k y - A.patchSpin ω k x) ≤
      (1/3:ℝ) * ∑ a, (A.direction ω y a - A.direction ω x a)^2 :=
  aligned_patch (S := A.active ω k) (ξ := A.spin ω)
    (fun z hz => A.norm ω z (A.active_mem ω k hz)) (h k)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)

theorem seaCount_eq (μ : ℝ) (ω : ReadPair I J τ P P' ι ι') :
    (A.assemble μ).seaCount ω = (s.mass ω.1 * r.mass ω.2) *
      (GluePrice.seaModeDensity d L R μ * ∑ x, (A.mask ω x)^2) := by
  exact congrArg (s.mass ω.1 * r.mass ω.2 * ·) (layer_sea_count (I := I) (J := J)
    Finset.univ (torusSeaR_diag d L (nnFermiModes d L R μ))
    (A.mask ω) (patch R w I J) (A.phase ω) (GluePrice.sum_seaTheta_sq _ _ _ _ _)
    (A.phase_unit ω) (fun _ hx => A.mask_off ω hx))

def price (μ : ℝ) (ω : ReadPair I J τ P P' ι ι') : ℝ :=
  let ψ := A.mask ω
  let n := A.direction ω
  let cap := ((Real.sqrt μ + 2) / 2) ^ d.toNat
  ((-exchangeDensity d.toNat + GluePrice.seaBulkDefect d L R μ) *
    ∑ x : Sites d L, (ψ x)^2) / R^d.toNat +
  cap * (∑ a : Fin d.toNat, ∑ x : Sites d L,
    let y := x + Pi.single a 1
    R^2 * (ψ y - ψ x)^2 +
    (1/6:ℝ) * (ψ x^2 + ψ y^2) * (R^2 * GluePrice.vecNormSq (n y - n x)) +
    (1/2:ℝ) * (ψ x^2 + ψ y^2) *
      (if 4*w ≤ GluePrice.rescaledDist R I x ∧ 4*w ≤ GluePrice.rescaledDist R J x ∧
          4*w ≤ GluePrice.rescaledDist R I y ∧ 4*w ≤ GluePrice.rescaledDist R J y
        then 0 else GluePrice.seaPartGradConst d / w^2)) / R^d.toNat

set_option maxHeartbeats 800000 in
/-- The estimate uses the actual measurable phases which occur in the
Slater mixture of the joint wave. The angular hypothesis is pointwise
on the active patches only. -/
theorem sea_price {μ : ℝ} (hμ : 0 ≤ μ) (hRL : R ≤ L)
    (hwR : 64 ≤ w*R) (hwL : w*R ≤ 32*L)
    (ω : ReadPair I J τ P P' ι ι') (hv : A.smallVariation ω) :
    R^2 * (A.assemble μ).seaEnergy ω - μ * (A.assemble μ).seaCount ω ≤
      (s.mass ω.1 * r.mass ω.2) * A.price μ ω := by
  have hm : 0 ≤ s.mass ω.1 * r.mass ω.2 :=
    mul_nonneg (nsqSide_nonneg _) (nsqSide_nonneg _)
  have h := GluePrice.section13_sea_energy_for_lift
    (lt_of_lt_of_le zero_lt_one A.hR) (lt_of_lt_of_le zero_lt_one A.hw)
    hRL hμ hwR hwL I J (A.direction ω) (A.mask ω) (A.patchSpin ω)
    (A.patchSpin_unit ω) (A.patchSpin_diff hv)
  have he := layer_sea_le_axis Finset.univ (nnFermiModes_isRealProjKernel d L R μ)
    (A.mask ω) (patch R w I J) (A.phase ω) (A.spin ω) (A.norm ω)
  rw [seaCount_eq,Gluing.seaEnergy, mul_left_comm (R^2), mul_left_comm μ, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hm
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left he (sq_nonneg R)) le_rfl) h

end SeaProfile
end WeakExchange.JointState
