-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointBands
public import WeakExchange.JointBalance
import Mathlib

/-! # Averaging the actual sea contribution over both measured exteriors -/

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
local instance instDecidableEqSitesJSAvg {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

abbrev SeaFields (d : Dim) (L : ℕ) :=
  (Sites d L → ℝ) × (Sites d L → Fin 3 → ℝ)

def fieldPrice (R w μ : ℝ) (I J : Region d L) (Z : SeaFields d L) : ℝ :=
  let ψ := Z.1
  let n := Z.2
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

lemma fieldPrice_continuous (R w μ : ℝ) (I J : Region d L) :
    Continuous (fieldPrice R w μ I J) := by
  unfold fieldPrice GluePrice.vecNormSq
  simp only [Pi.sub_apply]
  fun_prop

variable {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}

namespace CollarData
variable (C : CollarData R w ς kc s r)

def fields (ω : ReadPair I J τ P P' ι ι') : SeaFields d L :=
  (C.profile.mask ω,C.profile.direction ω)

omit [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] in
lemma mFields : Measurable C.fields := by
  refine (measurable_pi_iff.mpr C.profile.mask_meas).prodMk (measurable_pi_iff.mpr fun x =>
    measurable_pi_iff.mpr fun a => ?_)
  exact (continuous_blochVec_apply a).measurable.comp (C.mJoined x)

omit [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] in
lemma fields_mem (ω : ReadPair I J τ P P' ι ι') :
    C.fields ω ∈ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1 : Set (SeaFields d L)) := by
  constructor
  · rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    change ‖C.profile.mask ω x‖ ≤ 1
    rw [C.mask_eq]
    obtain ⟨h₁,h₂⟩ := GluePrice.seaWeightTwo_mem_Icc R w (blochVec C.u)
      I (C.N ω.1) (s.dir ς kc ω.1) J (C.N' ω.2) (r.dir ς kc ω.2) x
    rwa [Real.norm_of_nonneg h₁]
  · rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    change ‖blochVec (C.joined ω x) i‖ ≤ 1
    rw [Real.norm_eq_abs,← sq_le_one_iff_abs_le_one]
    exact (Finset.single_le_sum (f := fun a => (blochVec (C.joined ω x) a)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq (spin_dir_unit (C.joined_unit ω x))

def seaCost (μ : ℝ) (ω : ReadPair I J τ P P' ι ι') : ℝ :=
  s.mass ω.1 * r.mass ω.2 * C.profile.price μ ω

theorem integrable_seaCost (hτ : 0 < τ) (μ : ℝ) :
    Integrable (C.seaCost μ) (Gluing.productMeasure I J τ P P' ι ι') := by
  have hc : IsCompact (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1 : Set (SeaFields d L)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hf := fieldPrice_continuous R w μ I J
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have hi := ((s.normal hτ).1.mul_prod (r.normal hτ).1).bdd_mul
    (hf.measurable.comp C.mFields).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => hM _ (C.fields_mem ω))
  refine hi.congr (ae_of_all _ fun ω => ?_)
  exact mul_comm _ _

theorem average_sea (hτ : 0 < τ) (hs : SectorMixture r.wave)
    {μ : ℝ} (hμ : 0 ≤ μ) (hRL : R ≤ L) (hwR : 64 ≤ w*R) (hwL : w*R ≤ 32*L)
    (hv : ∀ᵐ ω ∂Gluing.productMeasure I J τ P P' ι ι', C.profile.smallVariation ω) :
    (∫ ω, (C.profile.assemble μ).seaPrice μ ω ∂Gluing.productMeasure I J τ P P' ι ι') ≤
      ∫ ω, C.seaCost μ ω ∂Gluing.productMeasure I J τ P P' ι ι' := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hc,_,_,_,he,_⟩ := (C.profile.assemble μ).lemma_13_1 hτ hs
  exact integral_mono_ae ((he.const_mul _).sub (hc.const_mul _)) (C.integrable_seaCost hτ μ)
    (hv.mono fun ω h => C.profile.sea_price hμ hRL hwR hwL ω h)

end CollarData
end WeakExchange.JointState
