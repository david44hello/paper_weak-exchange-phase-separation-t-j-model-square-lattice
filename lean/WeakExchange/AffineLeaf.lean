-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ChainLaw
import Mathlib

/-! # The two energy conclusions from the leaf estimate alone -/

@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface

/-- There is no spatial input to this implication. We choose the
supporting slope after fixing both scales, and only for a positive
interior density. -/
theorem affine_of_leaf (d : Dim) (hl : LeafLaw d) : AffineLaw d := by
  obtain ⟨b₀,c,hb₀,hmax,hc,hf⟩ := hl
  intro ν hp hu
  let b := min (ν/8) b₀
  have hb : 0 < b := lt_min (by positivity) hb₀
  have hb' : b ≤ b₀ := min_le_right _ _
  have hsmall := hb'.trans_lt hmax
  have hν : 8*b ≤ ν := by linarith only [show b ≤ ν/8 from min_le_left _ _]
  obtain ⟨M,s₀,δ,hM,hs,hd,hd',hleaf⟩ := hf b hb hb'
  obtain ⟨s₁,_,hchain⟩ := chain_law d hb hsmall hM hc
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
  have hx := cutoff_interior d hj hJ (by positivity : 0 < 8*b) (hν.trans_lt hu)
  have hthermo := thermodynamic d hj
  obtain ⟨m,hm⟩ := support_exists hthermo.2.1 hx
  have hbound : R₀ ≤ polaronR d (4/J) := (le_max_left _ _).trans hR
  have hfloor' := hfloor J hj hbound q hq hperiod ⟨hsl.trans hqS.1,hqS.2⟩ m hm
  obtain ⟨ch,err,_⟩ := hchain J hj (hR₀.trans hbound) q (hsr.trans hqS.1) m
  have ha := affine_of_chain_leaf hj (by positivity : 0 < 8*b) (gain_pos d hj hb hc hq).le
    hq hx hthermo.1 hthermo.2.1 hm (levelGap_pos hb) err ch hfloor'
  have hρ := Sec1.rhoStarConst_pos d
  have hcut : cutoff d J ν ≤ cutoff d J (8*b) := by unfold cutoff; gcongr
  exact ⟨ha.1, ⟨(cutoff_interior d hj hJ hp hu).1.le,hcut.trans ha.2.1.2⟩,
    fun y hy => ha.2.2 y ⟨hy.1,hy.2.trans hcut⟩⟩

theorem limiting_of_leaf (d : Dim) (hl : LeafLaw d) : LimitingLaw d :=
  corollary_of_theorem d (affine_of_leaf d hl)

end WeakExchange
