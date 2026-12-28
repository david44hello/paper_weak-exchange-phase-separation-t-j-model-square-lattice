-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SpatialLeaf
import Mathlib

/-! # Joint consequences of the leaf estimate -/

@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface

/-- Both the energy and the spatial conclusion use one choice of the
small exchange threshold, independent of the accuracy of the spatial test. -/
theorem joint_of_leaf (d : Dim) (hl : LeafLaw d) : JointLaw d := by
  obtain ⟨b₀,c,hb₀,hmax,hc,hf⟩ := hl
  apply joint_of_small_deficits d (show 0 < 8*b₀ by positivity)
  intro ν hp hu hn
  let b := ν/8
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ b₀ := by unfold b; linarith
  have heq : ν = 8*b := by unfold b; ring
  have hsmall := hb'.trans_lt hmax
  obtain ⟨M,s₀,δ,hM,hs,hd,hd',hleaf⟩ := hf b hb hb'
  have hg : 0 < halfGain d b c := by unfold halfGain; positivity
  obtain ⟨s₁,_,hcost⟩ := smallCharges_threshold d b hb M hg
  let S := max s₀ s₁
  have hsl : s₀ ≤ S := le_max_left _ _
  have hsr : s₁ ≤ S := le_max_right _ _
  obtain ⟨R₀,hR₀,hfloor⟩ := hleaf (S+1) (by linarith)
  have he : ∀ᶠ J : ℝ in 𝓝[>] 0, max R₀ (1/δ) ≤ polaronR d (4/J) :=
    (large_length d).eventually_ge_atTop _
  obtain ⟨τ,hτ,ht⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  refine ⟨min τ 1,lt_min hτ zero_lt_one,?_⟩
  intro J hj hj'
  have hJ := hj'.trans (min_le_right _ _)
  have hR := ht (show J ∈ Set.Ioc 0 τ from ⟨hj,hj'.trans (min_le_left _ _)⟩)
  have hr := polaronR_pos d (show 0 < 4/J by positivity)
  have hbig : 1 ≤ δ * polaronR d (4/J) := by
    rw [mul_comm, ← div_le_iff₀ hd]
    exact (le_max_right _ _).trans hR
  obtain ⟨q,hq,hperiod,hqS⟩ := choose_period hr hd' hbig (hs.trans hsl)
  have hx := cutoff_interior d hj hJ hp hu
  have hthermo := thermodynamic d hj
  obtain ⟨m,hm⟩ := support_exists hthermo.2.1 hx
  have hbound : R₀ ≤ polaronR d (4/J) := (le_max_left _ _).trans hR
  rw [heq] at hx hm ⊢
  have hfloor' := hfloor J hj hbound q hq hperiod ⟨hsl.trans hqS.1,hqS.2⟩ m hm
  have hpay := gain_pos d hj hb hc hq
  rw [← readPayment_halfGain] at hfloor' hpay
  exact ⟨hthermo.1,spatial_of_leaf_bound hj (hR₀.trans hbound) hb hsmall hq
    (by omega : 1 ≤ M) (hcost _ (hsr.trans hqS.1)) hpay hx hm hfloor'⟩

/-- The precise remaining input for the three-dimensional paper. -/
theorem three_dimensional_of_leaf (hl : LeafLaw .d3) :
    JointLaw .d3 ∧ AffineLaw .d3 ∧ LimitingLaw .d3 :=
  ⟨joint_of_leaf .d3 hl,affine_of_leaf .d3 hl,limiting_of_leaf .d3 hl⟩

end WeakExchange
