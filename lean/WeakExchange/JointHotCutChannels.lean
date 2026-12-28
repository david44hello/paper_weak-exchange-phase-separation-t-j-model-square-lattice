-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutSecond
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open HubbardTexture (sq2)
open MeasureTheory
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesChannels {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {w ς : ℝ} {kc : ℕ} {P' : Finset (Region d L)} {ι' κ' : Type}
    [Fintype ι'] [DecidableEq ι'] [Fintype κ'] {K H : Type} [Fintype H]
    {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}
    (G : Gluing R w ς kc s r K H) (S : Region d L) (σ : Fin 2)

open Whitney CrudeApply.Strip

variable (ω : ReadPair I J τ P P' ι ι')

def firstGrad (s : Side I τ P ι κ) (R w ς : ℝ) (kc : ℕ) (S : Region d L)
    (ω : ReadSpace I τ P ι) : ℝ :=
  (∑ e ∈ bonds d L Iᶜ, s.bond ς kc ω (keep s R w S ω) e.1 e.2) / 2

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
lemma spin_agrees (x : Sites d L) (hx : x ∈ layer I J) (h : keep s R w S ω.1 x ≠ 0) :
    G.spin ω x = s.spin ς kc ω.1 x :=
  G.first ω x hx (lt_of_not_ge fun ht =>
    h (by rw [keep,show s.keep R w ω.1 x = 0 from retained_zero G.pos _ ht,zero_mul]))

omit [Fintype ι'] [DecidableEq ι'] in
theorem first_grad_eq :
    layerPairs (channelPair (keep s R w S ω.1) (s.T (layer I J) ς kc ω.1)
      (G.spin ω) ((removed s R S σ).f ω.1)) = firstGrad s R w ς kc S ω.1 := by
  have hz (e) (he : e ∈ bonds d L Iᶜ) (hn : e ∉ bonds d L (layer I J)) :
      keep s R w S ω.1 e.1 = 0 ∧ keep s R w S ω.1 e.2 = 0 := by
    obtain ⟨ha,hb⟩ := G.wide.zero_bonds G.hw G.hR (s.g ω.1) e he hn
    simp only [keep,Side.keep,ha,hb,zero_mul,and_self]
  refine (channel_energy_eq_exterior (I := I) (J := J) Finset.inter_subset_left
    (whitneySpin_spec s.nonempty G.hς kc s.cell ω.1.2) _ (spin_agrees G S ω) hz
    ((removed s R S σ).f ω.1)).trans ?_
  exact congrArg (· / 2) (Finset.sum_congr rfl fun e _ =>
    bond_of_pair s (removed s R S σ) ω.1 (mass_eq ..) (pair_eq ..) ς kc _ e.1 e.2)

omit [Fintype ι'] [DecidableEq ι'] in
theorem first_count_eq :
    (∑ z : ↥(layer I J), ∑ a, ∑ i, ∑ Y,
      sq2 (modTexVec (keep s R w S ω.1) (s.T (layer I J) ς kc ω.1)
        (G.spin ω) ((removed s R S σ).f ω.1 i a) Y z)) =
    s.measuredMass ς kc ω.1 (layer I J) (keep s R w S ω.1) := by
  let t := removed s R S σ
  let φ := keep s R w S ω.1
  have he : t.measuredMass ς kc ω.1 (layer I J) φ = s.measuredMass ς kc ω.1 (layer I J) φ := by
    rw [Side.measuredMass_eq,Side.measuredMass_eq,Side.normalized,Side.normalized]
    unfold t
    rw [pair_eq,mass_eq]
    rfl
  refine Eq.trans ?_ he
  unfold Side.measuredMass
  rw [← Finset.sum_coe_sort (layer I J)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun Y _ => ?_
  exact congrArg sq2 (modTexVec_eq_weightedG (I := I) (J := J) Finset.inter_subset_left
    (whitneySpin_spec s.nonempty G.hς kc s.cell ω.1.2) φ (spin_agrees G S ω) (t.f ω.1 i a) Y x)

set_option maxHeartbeats 800000 in
theorem count_at (hs : SectorMixture r.wave) :
    occupation d (layer I J) (trial G S σ ω) =
      r.mass ω.2 * s.measuredMass ς kc ω.1 (layer I J) (keep s R w S ω.1) +
      s.mass ω.1 * Gluing.sideCount r I J R w ς kc ω.2 + G.seaCount ω := by
  refine (jointWaveFixed_occupation_layer G.hd ((removed s R S σ).f ω.1)
    (readFock_mixture J r.cell r.wave hs ω.2)
    (s.contraction (X := layer I J) Finset.inter_subset_left G.hς G.divides ω.1)
    (r.contraction (X := layer I J) Finset.inter_subset_right G.hς G.divides ω.2)
    (keep s R w S ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => budget G S ω z)
    (G.positive ω) (G.bounded ω) (G.subset ω) (vanish G S ω) (G.unit ω)
    (fun z hz _ => G.norm ω z hz)).trans ?_
  rw [← first_count_eq G S σ ω,← Gluing.channelCount_eq r ω.2 (G.spin ω) G.pos (G.second ω),
    Gluing.seaCount,← mass_eq s R S σ ω.1]
  rfl

set_option maxHeartbeats 800000 in
theorem kinetic_at (hs : SectorMixture r.wave) :
    let f := trial G S σ ω
    kinetic d Finset.univ f - kinetic d I f - kinetic d J f =
      hops (boundary d L I) f + r.mass ω.2 * firstGrad s R w ς kc S ω.1 +
      s.mass ω.1 * r.charge R w ς kc ω.2 + G.seaEnergy ω := by
  intro f
  have hL := jointWaveFixed_layer_energy G.hd ((removed s R S σ).f ω.1)
    (readFock_mixture J r.cell r.wave hs ω.2)
    (s.contraction (X := layer I J) Finset.inter_subset_left G.hς G.divides ω.1)
    (r.contraction (X := layer I J) Finset.inter_subset_right G.hς G.divides ω.2)
    (keep s R w S ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => budget G S ω z)
    (G.positive ω) (G.bounded ω) (G.subset ω) (vanish G S ω) (G.unit ω) (G.norm ω)
  rw [kinetic_compl_eq_layer_add_boundaries G.hd G.separated]
  change kinetic d (layer I J) f + hops (boundary d L I) f + hops (boundary d L J) f = _
  unfold f
  rw [second_trial,← G.charge_second ω,← first_grad_eq G S σ ω,Gluing.seaEnergy,channelEnergy]
  have hm : nsqSide ((removed s R S σ).f ω.1) = s.mass ω.1 := mass_eq ..
  dsimp only at hL
  rw [hm] at hL
  unfold trial
  rw [hL]
  unfold Side.mass
  ring

end WeakExchange.JointHotCut
