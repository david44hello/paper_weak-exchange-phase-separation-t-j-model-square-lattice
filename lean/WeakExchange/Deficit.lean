-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Model
public import HubbardSurface.Sec1Constants
public import HubbardSurface.Sec7TypicalBase
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

theorem weaken_deficit (d : Dim) {J ν ν' : ℝ} (hj : 0 < J)
    (_hp : 0 < ν) (hle : ν ≤ ν') (hl : ν' < 1)
    (ha : AffineAt d J ν) (hs : SpatialAt d J ν) :
    AffineAt d J ν' ∧ SpatialAt d J ν' := by
  have hρ := Sec1.rhoStarConst_pos d
  have hc : cutoff d J ν' ≤ cutoff d J ν := by
    unfold cutoff
    gcongr
  have hc' : 0 ≤ cutoff d J ν' := by
    have := sub_pos.mpr hl
    unfold cutoff; positivity
  refine ⟨⟨ha.1, ⟨hc', hc.trans ha.2.1.2⟩,
    fun y hy => ha.2.2 y ⟨hy.1, hy.2.trans hc⟩⟩, ?_⟩
  intro ε hε
  obtain ⟨ℓ, q, N, hlp, hq, he, hN, h⟩ := hs ε hε
  refine ⟨ℓ, q, N, hlp, hq, he, hN, ?_⟩
  intro L _ hL hbig k hk hcut ρ hρg O hO
  obtain ⟨z, hz⟩ := h L hL hbig k hk
    (hcut.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))) ρ hρg O hO
  refine ⟨z, le_trans ?_ hz⟩
  unfold middleFraction
  dsimp only
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ =>
    Finset.sum_le_sum fun X _ => ?_) (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Sec7.holeSetProb_nonneg_of_pos hρg.1 X)
  have hν : (1 - ν') * (rhoStarConst d * ℓ ^ d.toNat) ≤
      (1 - ν) * (rhoStarConst d * ℓ ^ d.toNat) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  split_ifs <;> norm_num
  grind

theorem joint_of_small_deficits (d : Dim) {ν₀ : ℝ} (hn : 0 < ν₀)
    (h : ∀ ν : ℝ, 0 < ν → ν < 1 → ν ≤ ν₀ → ∃ Jν : ℝ, 0 < Jν ∧
      ∀ J : ℝ, 0 < J → J ≤ Jν → HasEnergyLimit d J ∧ AffineAt d J ν ∧ SpatialAt d J ν) :
    JointLaw d := by
  intro ν hp hl
  let ν' := min ν ν₀
  have hpos := lt_min hp hn
  obtain ⟨c, hc, ht⟩ := h ν' hpos ((min_le_left _ _).trans_lt hl) (min_le_right _ _)
  refine ⟨c, hc, fun J hj hJ => ?_⟩
  obtain ⟨he, ha, hs⟩ := ht J hj hJ
  exact ⟨he, weaken_deficit d hj hpos (min_le_left _ _) hl ha hs⟩

end WeakExchange
