-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PadUniform
public import WeakExchange.AffineLeaf
import Mathlib

/-! # The spatial assertion from the same leaf estimate -/

@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

variable {d : Dim} {J b c m : ℝ} {q M : ℕ}

lemma pressure_of_leaf_bound (hJ : 0 < J) (hR : 1 ≤ polaronR d (4/J))
    (hb : 0 < b) (hb' : b < 1/8) (hq : 0 < q) (hm : 1 ≤ M)
    (hc : smallCharges d b c (width d J q) M)
    (hp : 0 < readPayment d J c q)
    (hx : cutoff d J (8*b) ∈ Set.Ioo (0:ℝ) 1)
    (hs : Supports (energy d J) (cutoff d J (8*b)) m)
    (hl : LeafBound d J (8*b) m (readPayment d J c q) q M) :
    pressure (energy d J) (cutoff d J (8*b)) m = 0 := by
  have ch := critical_chain hJ hR hb hb' hc hm m
  apply pressure_zero (by positivity : 0 < 8*b) (pressure_nonneg hs) hp.le
    (readError d J b q) (levelGap b) (levelGap_pos hb) (error_per_gap d J b q)
  intro k η hη
  refine ⟨8*b / 2 * levelGap b k, 0, le_rfl, le_rfl, ?_⟩
  rw [mul_zero, add_zero]
  exact pressure_at_level hJ hp.le hq ⟨hx.1.le,hx.2.le⟩ (thermodynamic d hJ).1 hs ch hl k η hη

lemma price_error_limit (d : Dim) (J b c ε : ℝ) (q r : ℕ) :
    Tendsto (fun k => countPrice d J b ε q k r / readPayment d J c q * readError d J b q k)
      atTop (𝓝 0) := by
  have h := (error_length_per_gap d J b q).const_mul
    (allFactor d J q r / (ε * readPayment d J c q))
  rw [mul_zero] at h
  refine h.congr fun k => ?_
  rw [show topSide q k = blockSide q k from rfl, width_blockSide]
  unfold countPrice
  ring

/-- At a fixed exchange the chain yields both pressure zero and the
test cube. The relative enlargement is chosen before the last read. -/
theorem spatial_of_leaf_bound (hJ : 0 < J) (hR : 1 ≤ polaronR d (4/J))
    (hb : 0 < b) (hb' : b < 1/8) (hq : 0 < q) (hm : 1 ≤ M)
    (hc : smallCharges d b c (width d J q) M)
    (hp : 0 < readPayment d J c q)
    (hx : cutoff d J (8*b) ∈ Set.Ioo (0:ℝ) 1)
    (hs : Supports (energy d J) (cutoff d J (8*b)) m)
    (hl : LeafBound d J (8*b) m (readPayment d J c q) q M) :
    AffineAt d J (8*b) ∧ SpatialAt d J (8*b) := by
  have hz := pressure_of_leaf_bound hJ hR hb hb' hq hm hc hp hx hs hl
  have hconv := (thermodynamic d hJ).2.1
  refine ⟨affine_of_pressure hconv hx hs hz, ?_⟩
  intro ε hε
  obtain ⟨r,hr⟩ := choose_test_ratio d hb
  obtain ⟨k,hk⟩ := ((price_error_limit d J b c ε q r).eventually (gt_mem_nhds hε)).exists
  let N := blockSide q (k+r)
  let A := countPrice d J b ε q k r / readPayment d J c q
  have hA : 0 < A := div_pos (countPrice_pos d hJ hb hε hq k r) hp
  have hsmall : A * readError d J b q k < ε := hk
  obtain ⟨η,hη,hη'⟩ : ∃ η : ℝ, 0 < η ∧ A * (readError d J b q k + η) < ε := by
    refine ⟨(ε - A * readError d J b q k) / A / 2,
      half_pos (div_pos (sub_pos.mpr hsmall) hA),?_⟩
    rw [mul_add, ← mul_div_assoc, mul_div_cancel₀ _ hA.ne']
    linarith
  have hN : 0 < N := blockSide_pos hq _
  have htrial : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → N ∣ L →
      ∀ h ≤ torusSites d L, ∀ f : Wave d L, sector d L h f → nsq f = 1 →
        waveCount d J b ε N f ≤ A * (torusGrand d L J m h f +
          (readError d J b q k + η) * torusSites d L) := by
    filter_upwards [hl η hη, eventually_ge_atTop (2*q)] with L hleaf hL
    intro _ he hd h hh f hf h1
    have hd' : q ∣ L := (dvd_blockSide q (k+r)).trans hd
    exact wave_count_bound hd' hL hd hJ hR hb hb'.le hc hm (hr q k) hε hz hp hf h1
      (fun D u g => hleaf he D h hh u g)
  have hmean := Pad.transport hN hJ ⟨hx.1.le,hx.2.le⟩
    (straight_of_zero hconv hx hs hz) hA.le hη' htrial
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp hmean
  have hR' := zero_lt_one.trans_le hR
  refine ⟨width d J N,N,max L₀ N,div_pos (by positivity) hR',hN,
    div_mul_cancel₀ _ hR'.ne',le_max_right _ _,?_⟩
  intro L _ hL hbig h hh hx' ρ hρ O ho
  exact translate_of_mean _ _ _ _ _ _ _ ho
    (hL₀ L ((le_max_left _ _).trans hbig) hL h hh hx' ρ hρ)

end WeakExchange
