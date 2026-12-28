-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Chain
public import WeakExchange.Assembly
import Mathlib

/-! # Proposition 3.4 and the volume count at critical density -/

@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

theorem error_per_gap (d : Dim) (J b : ℝ) (q : ℕ) :
    Tendsto (fun k => readError d J b q k / levelGap b k) atTop (𝓝 0) := by
  have ht := (Scale.rate_gap_zero (blockFactor d) (width d J q) (b/8)).div_const
    (2 * polaronR d (4/J)^2 * polaronR d (4/J)^d.toNat)
  rw [zero_div] at ht
  exact ht.congr fun _ => by unfold readError levelGap; ring

theorem error_length_per_gap (d : Dim) (J b : ℝ) (q : ℕ) :
    Tendsto (fun k => readError d J b q k * width d J (topSide q k) / levelGap b k)
      atTop (𝓝 0) := by
  have ht := (Scale.rate_scaled_zero (blockFactor d) (width d J q) (b/8)).div_const
    (2 * polaronR d (4/J)^2 * polaronR d (4/J)^d.toNat)
  rw [zero_div] at ht
  refine ht.congr fun k => ?_
  rw [show topSide q k = blockSide q k from rfl, width_blockSide]
  unfold readError levelGap
  ring

variable {d : Dim} {J b c : ℝ} {q M : ℕ}

/-- A leaf of positive weight has a configuration to which the
top-level density count applies. -/
lemma Grid.entry_nonfull {L h k : ℕ} [NeZero L] (D : Grid d L q)
    (hk : blockSide q k ∣ L) (hJ : 0 < J) (hb : 0 < b) (hb' : b < 1/8)
    (hρ : holeDensity d L h ≤ cutoff d J (8*b)) {f : Wave d L} (hf : sector d L h f)
    {e : PathEntry d L} (he : e ∈ D.entries J b M k)
    (hpos : 0 < nsq (labelState f e.1)) :
    8*b / 2 * levelGap b k * torusSites d L ≤ Grid.nonfull d L q e.2.1.u := by
  obtain ⟨_,hcl,_,_,hfit⟩ := D.planTree_invariant hb M k e he
  obtain ⟨η,hη⟩ : ∃ η, labelState f e.1 η ≠ 0 := by
    by_contra! hz
    simp [nsq, hz] at hpos
  have hcard : (holes η).card = h := by
    by_contra hn
    exact hη (label_sector hf e.1 η hn)
  have hn : e.1 (holes η) ≠ 0 := by
    intro hz
    exact hη (by simp [labelState, weigh, hz])
  have h := D.top_nonfull_volume (M := M) (st := e.2.1) hJ (by positivity : 0 < 8*b)
    (by linarith) hk hρ hcard
  rw [show 8*b/8 = b by ring] at h
  exact h hcl (hfit _ hn)

/-- The chain required by the affine criterion, with no assumed tree,
geometry or counting estimates. -/
theorem critical_chain (hJ : 0 < J) (hR : 1 ≤ polaronR d (4/J))
    (hb : 0 < b) (hb' : b < 1/8) (hc : smallCharges d b c (width d J q) M)
    (hm : 1 ≤ M) (m : ℝ) :
    CriticalChain d J (8*b) m (readPayment d J c q) q M (readError d J b q) (levelGap b) := by
  intro k
  filter_upwards [eventually_ge_atTop (2*q)] with L h2q
  intro _ _ hk h _ hρ f hf h1
  have hL : q ∣ L := (dvd_blockSide q k).trans hk
  let D := symGrid d L q hL h2q
  let E := D.entries J b M k
  refine ⟨D, E.length, (fun i => (E.get i).1), (fun i => (E.get i).2.1.u),
    D.entries_partition J b M k, ?_, ?_, ?_⟩
  · intro i
    rw [show 8*b/8 = b by ring]
    exact D.planTree_allowed hb M k f (List.get_mem E i)
  · intro i hp
    exact D.entry_nonfull hk hJ hb hb' hρ hf (List.get_mem E i) hp
  · have hch := chain_finite hL h2q hk hJ hR hb hb'.le hc hm m h f
    rw [h1, mul_one] at hch
    exact hch

/-- Coefficient in original units for a given leaf gain. -/
def halfGain (d : Dim) (b c : ℝ) := c * b ^ ((d.toReal - 1) / d.toReal) / 2

lemma readPayment_halfGain (d : Dim) (J b c : ℝ) (q : ℕ) :
    readPayment d J (halfGain d b c) q = gain d J b c q := by
  unfold readPayment halfGain gain
  ring

/-- All scale parameters before J. In particular the two limits can
be used for the same torus sizes in the two headline deductions. -/
theorem chain_law (d : Dim) (hb : 0 < b) (hb' : b < 1/8) (hm : 3 ≤ M) (hc : 0 < c) :
    ∃ s₀ : ℝ, 1 ≤ s₀ ∧ ∀ J : ℝ, 0 < J → 1 ≤ polaronR d (4/J) →
    ∀ q : ℕ, s₀ ≤ width d J q → ∀ m : ℝ,
      CriticalChain d J (8*b) m (gain d J b c q) q M (readError d J b q) (levelGap b) ∧
      Tendsto (fun k => readError d J b q k / levelGap b k) atTop (𝓝 0) ∧
      Tendsto (fun k => readError d J b q k * width d J (topSide q k) / levelGap b k)
        atTop (𝓝 0) := by
  have hg : 0 < halfGain d b c := by unfold halfGain; positivity
  obtain ⟨s₀,hs,hcost⟩ := smallCharges_threshold d b hb M hg
  refine ⟨s₀,hs,fun J hJ hR q hq m => ⟨?_,error_per_gap d J b q,error_length_per_gap d J b q⟩⟩
  rw [← readPayment_halfGain]
  exact critical_chain hJ hR hb hb' (hcost _ hq) (by omega) m

end WeakExchange
