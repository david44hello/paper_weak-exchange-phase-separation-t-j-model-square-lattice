-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointGluingWave
import Mathlib

/-! # Separating the two measured hole counts and the sea occupation -/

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
local instance instDecidableEqSitesJointCount {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

variable {K H : Type} [Fintype H] {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}

namespace Gluing
variable (G : Gluing R w ς kc s r K H)

section OneSide
variable {P₁ : Finset (Region d L)} {ι₁ κ₁ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype κ₁]
    (u : Side W τ P₁ ι₁ κ₁)

def sideCount (I J : Region d L) (R w ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P₁ ι₁) : ℝ :=
  channelCount u ω (u.spin ς kc ω) I J R w ς kc

lemma sideCount_nonneg (I J : Region d L) (R w ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P₁ ι₁) :
    0 ≤ sideCount u I J R w ς kc ω := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sideCount_measurable (I J : Region d L) (R w ς : ℝ) (kc : ℕ) :
    Measurable (sideCount u I J R w ς kc) := by
  unfold sideCount channelCount sq2
  refine Finset.measurable_sum _ fun z _ => Finset.measurable_sum _ fun a _ =>
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun Y _ =>
    Finset.measurable_sum _ fun j _ => ?_
  exact (measurable_modTexVec (F := u.f) (readFock_measurable W u.cell u.wave)
    (u.mSpin ς kc) (u.mKeep R w) (u.mT (layer I J) ς kc) i a Y z j).norm.pow_const _

lemma channelCount_eq (ω : ReadSpace W τ P₁ ι₁) (v : Sites d L → Spinor)
    (hw : 0 < w) (hsame : ∀ z ∈ layer I J, depth R W z < 2*w → v z = u.spin ς kc ω z) :
    channelCount u ω v I J R w ς kc = sideCount u I J R w ς kc ω := by
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun Y _ => ?_
  by_cases hz : depth R W z.val < 2*w
  · simp only [modTexVec,hsame _ z.property hz]
  · have he : u.keep R w ω z.val = 0 := retained_zero hw _ (le_of_not_gt hz)
    simp [modTexVec,he]

end OneSide

def seaCount (ω : ReadPair I J τ P P' ι ι') : ℝ :=
  (s.mass ω.1 * r.mass ω.2) * ∑ z : ↥(layer I J), (G.weight ω z.val)^2 * (G.gamma ω z z).re

lemma seaCount_nonneg (ω : ReadPair I J τ P P' ι ι') : 0 ≤ G.seaCount ω :=
  mul_nonneg (mul_nonneg (nsqSide_nonneg _) (nsqSide_nonneg _))
    (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (Complex.nonneg_iff.mp (G.positive ω).diag_nonneg).1)

lemma count_at (hs : SectorMixture r.wave)
    (ω : ReadPair I J τ P P' ι ι') : occupation d (layer I J) (G.wave ω) = G.count ω :=
  jointWaveFixed_occupation_layer G.hd (s.f ω.1) (readFock_mixture J r.cell r.wave hs ω.2)
    (s.contraction Finset.inter_subset_left G.hς G.divides ω.1)
    (r.contraction Finset.inter_subset_right G.hς G.divides ω.2)
    (s.keep R w ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => G.budget ω z)
    (G.positive ω) (G.bounded ω) (G.subset ω) (G.vanish ω) (G.unit ω) (fun z hz _ => G.norm ω z hz)

set_option maxHeartbeats 1200000 in
theorem count_integrals (hτ : 0 < τ) (hs : SectorMixture r.wave)
    {Ξ : TJConf (Sites d L) → EuclideanSpace ℂ (TJConf (Sites d L))}
    (hΞ : Resolves (productMeasure I J τ P P' ι ι') G.wave Ξ) :
    Integrable (sideCount s I J R w ς kc) (readMeasure I τ P ι) ∧
    Integrable (sideCount r I J R w ς kc) (readMeasure J τ P' ι') ∧
    Integrable G.seaCount (productMeasure I J τ P P' ι ι') ∧
    occupation d (layer I J) Ξ =
      (∫ ω, sideCount s I J R w ς kc ω ∂readMeasure I τ P ι) +
      (∫ ω, sideCount r I J R w ς kc ω ∂readMeasure J τ P' ι') +
      (∫ ω, G.seaCount ω ∂productMeasure I J τ P P' ι ι') := by
  have := readMeasure_sigma I τ P ι
  have := readMeasure_sigma J τ P' ι'
  have hi : Integrable (fun ω => occupation d (layer I J) (G.wave ω))
      (productMeasure I J τ P P' ι ι') := by
    unfold occupation
    refine integrable_finsetSum _ fun a _ => ?_
    simpa only [real_inner_self_eq_norm_sq] using
      (integrable_inner_real_of_complex hΞ.2.2.2.2.1 a a).const_mul
        ((holes a ∩ layer I J).card:ℝ)
  have he (ω : ReadPair I J τ P P' ι ι') : occupation d (layer I J) (G.wave ω) =
      r.mass ω.2 * sideCount s I J R w ς kc ω.1 +
      s.mass ω.1 * sideCount r I J R w ς kc ω.2 + G.seaCount ω := by
    rw [G.count_at hs,count,channelCount_eq s ω.1 (G.spin ω) G.pos (G.first ω),
      channelCount_eq r ω.2 (G.spin ω) G.pos (G.second ω)]
    rfl
  rw [hΞ.2.1]
  rw [funext he] at hi ⊢
  exact three_integrals (s.normal hτ).1 (r.normal hτ).1 (s.normal hτ).2 (r.normal hτ).2
    (fun ω => nsqSide_nonneg (s.f ω)) (fun ω => nsqSide_nonneg (r.f ω))
    (sideCount_measurable s I J R w ς kc) (sideCount_measurable r I J R w ς kc)
    (sideCount_nonneg s I J R w ς kc) (sideCount_nonneg r I J R w ς kc)
    G.seaCount_nonneg hi

end Gluing
end WeakExchange.JointState
