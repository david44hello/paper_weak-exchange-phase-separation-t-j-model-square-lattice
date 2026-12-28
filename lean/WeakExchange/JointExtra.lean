-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointSideTerms
import Mathlib

/-! # Integrability of each single exterior price -/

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
local instance instDecidableEqSitesJExtra {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

open GluePrice

def sideFieldPrice (R w μ b : ℝ) (W : Region d L) (Z : SeaFields d L × ℝ) : ℝ :=
  (exchangeDensity d.toNat * missing W Z.1.1 - b * Z.2) / R^d.toNat +
    seaCap d μ * (∑ a : Fin d.toNat, ∑ x : Sites d L,
      let y := x + Pi.single a 1
      seaBondTerm d R w (Z.1.1 x) (Z.1.1 y) (Z.1.2 x) (Z.1.2 y)
        (4*w ≤ rescaledDist R W x ∧ 4*w ≤ rescaledDist R W y)) / R^d.toNat

lemma sideFieldPrice_continuous (R w μ b : ℝ) (W : Region d L) :
    Continuous (sideFieldPrice R w μ b W) := by
  unfold sideFieldPrice missing seaBondTerm vecNormSq
  simp only [Pi.sub_apply]
  fun_prop

namespace Side
variable (s : Side W τ P ι κ)

variable (R w ς : ℝ) (kc : ℕ) (u : Spinor)
    (N : ReadSpace W τ P ι → Region d L) (hN : ∀ z, MeasurableSet {ω | z ∈ N ω})

section Fields
omit [Fintype ι] [DecidableEq ι]

def sideFields (ω : ReadSpace W τ P ι) : SeaFields d L × ℝ :=
  ((seaWeightOne R w (blochVec u) W (N ω) (s.dir ς kc ω),
    turnedDirOne R w u W (s.dir ς kc ω)), ((freeBand R w W (N ω) P).card:ℝ))

include hN in
lemma mSideFields (hw : 0 < w) (hς : 0 < ς) (hu : sq2 u = 1) :
    Measurable (s.sideFields R w ς kc u N) := by
  refine Measurable.prodMk (Measurable.prodMk (measurable_pi_iff.mpr fun x => ?_)
    (measurable_pi_iff.mpr fun x => ?_)) (measurable_region_eval hN (fun T =>
      ((freeBand R w W T P).card:ℝ)))
  · simp_rw [← oneSideSeaWeight_eq s.nonempty]
    exact (s.withCutoffs R w ς kc u N hN).mSea R w x
  · simp_rw [← s.turned_dir R hw hς kc hu]
    exact (continuous_pi fun a => continuous_blochVec_apply a).measurable.comp
      (s.mTurned R w ς kc u x)

lemma sideFields_mem (hς : 0 < ς) (hu : sq2 u = 1) (ω : ReadSpace W τ P ι) :
    s.sideFields R w ς kc u N ω ∈ ((Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) ×ˢ
      Set.Icc (0:ℝ) (Fintype.card (Sites d L) : ℝ) : Set (SeaFields d L × ℝ)) := by
  refine ⟨⟨?_,?_⟩,Nat.cast_nonneg _,Nat.cast_le.mpr (Finset.card_le_univ _)⟩
  · rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    obtain ⟨ha,hb⟩ := seaWeightOne_mem_Icc R w (blochVec u) W (N ω) (s.dir ς kc ω) x
    change ‖seaWeightOne R w (blochVec u) W (N ω) (s.dir ς kc ω) x‖ ≤ 1
    rw [Real.norm_of_nonneg ha]
    exact hb
  · rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs,← sq_le_one_iff_abs_le_one]
    exact (Finset.single_le_sum (f := fun a => (turnedDirOne R w u W (s.dir ς kc ω) x a)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq
      (turnedDirOne_normSq R w hu W (s.dir_unit hς kc ω) x)

end Fields

include hN in
theorem extra_integrable (hτ : 0 < τ) (hw : 0 < w) (hς : 0 < ς) (hu : sq2 u = 1) (μ b : ℝ) :
    Integrable (s.extra R w ς μ b kc u N) (readMeasure W τ P ι) := by
  have hc : IsCompact ((Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) ×ˢ
      Set.Icc (0:ℝ) (Fintype.card (Sites d L) : ℝ) : Set (SeaFields d L × ℝ)) :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod isCompact_Icc
  have hf := sideFieldPrice_continuous R w μ b W
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have hi := (s.normal hτ).1.bdd_mul
    (hf.measurable.comp (s.mSideFields R w ς kc u N hN hw hς hu)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => hM _ (s.sideFields_mem R w ς kc u N hς hu ω))
  exact hi.congr (ae_of_all _ fun ω => mul_comm _ _)

end Side
end WeakExchange.JointState
