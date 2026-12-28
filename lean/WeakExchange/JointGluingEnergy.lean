-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointGluingWave
import Mathlib

/-! # Applying the kinetic identity and separating the two exterior integrals -/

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
local instance instDecidableEqSitesJointGluingWave {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

variable {K H : Type} [Fintype H] {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}

namespace Gluing
variable (G : Gluing R w ς kc s r K H)

def seaEnergy (ω : ReadPair I J τ P P' ι ι') : ℝ :=
  s.mass ω.1 * r.mass ω.2 * layerPairs (seaPairForm (G.weight ω) (G.gamma ω) (G.spin ω))

theorem seaEnergy_eq (ω : ReadPair I J τ P P' ι ι') :
    let χ := fun k z => G.c ω k z • star (G.spin ω z)
    G.seaEnergy ω = s.mass ω.1 * r.mass ω.2 *
      layerPairs (I := I) (J := J) (fun x y => ∑ k ∈ G.patches, ∑ z : Sites d L,
        sq2 ((G.Γ y.val z:ℂ) • seaModVec (G.weight ω) (G.θ ω) χ k y.val -
          (G.Γ x.val z:ℂ) • seaModVec (G.weight ω) (G.θ ω) χ k x.val)) := by
  intro χ
  exact congrArg (s.mass ω.1 * r.mass ω.2 * ·)
    (layerPairs_sea G.patches G.proj (G.weight ω) (G.θ ω) (G.c ω) (G.spin ω) (G.norm ω))

lemma seaEnergy_nonneg (ω : ReadPair I J τ P P' ι ι') : 0 ≤ G.seaEnergy ω :=
  mul_nonneg (mul_nonneg (nsqSide_nonneg _) (nsqSide_nonneg _))
    (sea_nonneg G.patches G.proj (G.weight ω) (G.θ ω) (G.c ω) (G.spin ω) (G.norm ω))

omit [Fintype ι'] [DecidableEq ι'] in
lemma charge_first (ω : ReadPair I J τ P P' ι ι') :
    channelEnergy (s.keep R w ω.1) (s.T (layer I J) ς kc ω.1) (G.spin ω) (s.f ω.1) =
      s.charge R w ς kc ω.1 := by
  have hp := s.pin I J G.hς G.small G.hw G.hR kc ω.1
  have hc (z : Sites d L) (hz : z ∈ layer I J) (hne : s.keep R w ω.1 z ≠ 0) :
      G.spin ω z = s.spin ς kc ω.1 z :=
    G.first ω z hz (lt_of_not_ge fun h => hne (retained_zero G.pos _ h))
  rw [channelEnergy_congr hp (fun _ he => boundary_snd_mem_layer_left G.separated he) hc]
  apply channelEnergy_readCharge kc s.nonempty G.hς Finset.inter_subset_left
  exact G.wide.zero_bonds G.hw G.hR _

omit [Fintype ι] [DecidableEq ι] in
lemma charge_second (ω : ReadPair I J τ P P' ι ι') :
    channelEnergy (r.keep R w ω.2) (r.T (layer I J) ς kc ω.2) (G.spin ω) (r.f ω.2) =
      r.charge R w ς kc ω.2 := by
  have hp := r.pin I J G.hς G.small G.hw G.hR kc ω.2
  have hc (z : Sites d L) (hz : z ∈ layer I J) (hne : r.keep R w ω.2 z ≠ 0) :
      G.spin ω z = r.spin ς kc ω.2 z :=
    G.second ω z hz (lt_of_not_ge fun h => hne (retained_zero G.pos _ h))
  rw [channelEnergy_congr hp (fun _ he => boundary_snd_mem_layer_right G.separated he) hc]
  apply channelEnergy_readCharge kc r.nonempty G.hς Finset.inter_subset_right
  rw [layer_comm I J]
  exact G.wide.symm.zero_bonds G.hw G.hR _

def total (ω : ReadPair I J τ P P' ι ι') : ℝ :=
  r.mass ω.2 * s.charge R w ς kc ω.1 + s.mass ω.1 * r.charge R w ς kc ω.2 + G.seaEnergy ω

set_option maxHeartbeats 1000000 in
theorem kinetic_at (hs : SectorMixture r.wave)
    (ω : ReadPair I J τ P P' ι ι') :
    kinetic d Finset.univ (G.wave ω) - kinetic d I (G.wave ω) - kinetic d J (G.wave ω) =
      G.total ω := by
  unfold total
  rw [← G.charge_first ω,← G.charge_second ω]
  exact jointWaveFixed_kinetic G.hd (s.f ω.1) (readFock_mixture J r.cell r.wave hs ω.2)
    (s.contraction Finset.inter_subset_left G.hς G.divides ω.1)
    (r.contraction Finset.inter_subset_right G.hς G.divides ω.2)
    (s.keep R w ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => G.budget ω z)
    (G.positive ω) (G.bounded ω) (G.subset ω) (G.vanish ω) (G.unit ω) (G.norm ω)
    G.separated (s.pin I J G.hς G.small G.hw G.hR kc ω.1)
      (r.pin I J G.hς G.small G.hw G.hR kc ω.2)

theorem kinetic_integrals (hτ : 0 < τ) (hs : SectorMixture r.wave)
    {Ξ : TJConf (Sites d L) → EuclideanSpace ℂ (TJConf (Sites d L))}
    (hΞ : Resolves (productMeasure I J τ P P' ι ι') G.wave Ξ) :
    Integrable (s.charge R w ς kc) (readMeasure I τ P ι) ∧
    Integrable (r.charge R w ς kc) (readMeasure J τ P' ι') ∧
    Integrable G.seaEnergy (productMeasure I J τ P P' ι ι') ∧
    kinetic d Finset.univ Ξ - kinetic d I Ξ - kinetic d J Ξ =
      (∫ ω, s.charge R w ς kc ω ∂readMeasure I τ P ι) +
      (∫ ω, r.charge R w ς kc ω ∂readMeasure J τ P' ι') +
      (∫ ω, G.seaEnergy ω ∂productMeasure I J τ P P' ι ι') := by
  have := readMeasure_sigma I τ P ι
  have := readMeasure_sigma J τ P' ι'
  have hi : Integrable G.total (productMeasure I J τ P P' ι ι') := by
    refine (((hΞ.integrable_kinetic Finset.univ).sub (hΞ.integrable_kinetic I)).sub
      (hΞ.integrable_kinetic J)).congr (ae_of_all _ fun ω => G.kinetic_at hs ω)
  rw [hΞ.kinetic_excess]
  simp_rw [G.kinetic_at hs]
  obtain ⟨ma,na⟩ := s.meas_charge G.hς G.hw G.hR kc G.wide
  obtain ⟨mb,nb⟩ := r.meas_charge G.hς G.hw G.hR kc G.wide.symm
  exact three_integrals (s.normal hτ).1 (r.normal hτ).1 (s.normal hτ).2 (r.normal hτ).2
    (fun _ => nsqSide_nonneg _) (fun _ => nsqSide_nonneg _) ma mb na nb G.seaEnergy_nonneg hi

end Gluing
end WeakExchange.JointState
