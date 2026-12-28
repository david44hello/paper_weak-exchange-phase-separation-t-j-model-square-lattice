-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageDirections
public import WeakExchange.ExteriorInputs
import Mathlib

/-! # The last volume choice, uniform in the input wave and in every draw -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open CellSurface Absorb GluePrice

variable {d : Dim} {R J m b w δ ξ : ℝ}

/-- The same state works at every radius and for every surface, with
all its translates in the same sector. The trial tolerance δ is arbitrary. -/
theorem prepare (hJ : 0 < J) (hr : R = polaronR d (4/J))
    (hb : 0 < b) (hb' : b < 1/8) (hw : 0 < w)
    (hx : cutoff d J (8*b) ∈ Set.Icc (0:ℝ) 1)
    (hs : Supports (energy d J) (cutoff d J (8*b)) m)
    (hμ : R^2*m ≤ kappaConst d + 1)
    (hp : R^2 * R^d.toNat * pressure (energy d J) (cutoff d J (8*b)) m ≤ tolerance d w / 2)
    (hξ : 0 < ξ) (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      let V := vol d R (Finset.univ : Region d L)
      let P := R^2 * R^d.toNat * pressure (energy d J) (cutoff d J (8*b)) m
      pL d J m L ≤ tolerance d w ∧ pL d J m L ≤ P + ξ/2 ∧
      count d J b L ≤ torusSites d L ∧
      ∃ g : Wave d L, sector d L (count d J b L) g ∧ nsq g = 1 ∧
        surfaceEnergy d R (R^2*m) Finset.univ g ≤ (-pL d J m L + ξ/2) * V ∧
        surfaceEnergy d R (R^2*m) Finset.univ g ≤ (-pL d J m L + δ) * V ∧
        ∀ t : Sites d L, let n := occupation d Finset.univ (shift t g)
        (1-8*b)*rhoStarConst d*V - 1 < n ∧ n ≤ (1-8*b)*rhoStarConst d*V ∧
        R^2 * kinetic d Finset.univ (shift t g) + n ≤ (4 + kappaConst d + d.toReal)*V := by
  filter_upwards [choose_reference hJ hr hx hs hw hp hξ hδ] with L hL
  intro _ he V P
  obtain ⟨hlo,h₁,h₂,hk,_,_,g,hg,hn,hg'⟩ := hL he
  have hr' : 0 < R := hr.symm ▸ polaronR_pos d (by positivity)
  have hv : 0 ≤ V := (volume_pos d L hr').le
  refine ⟨h₁,h₂,hk,g,hg,hn,?_,?_,?_⟩
  · exact hg'.trans (mul_le_mul_of_nonneg_right (add_le_add_right (min_le_left _ _) _) hv)
  · exact hg'.trans (mul_le_mul_of_nonneg_right
      (add_le_add_right ((min_le_right _ _).trans (min_le_right _ _)) _) hv)
  · exact translated_budget he.1 hJ hr hb hb' hμ hg hn hlo
      ((min_le_right _ _).trans (min_le_left _ _)) hg'

lemma side_eventually : ∀ᶠ R : ℝ in atTop, (Exterior.side R : ℝ) ≤ R := by
  filter_upwards [eventually_ge_atTop 1,Exterior.root_grows.eventually_ge_atTop 2]
    with R hr ht
  have h1 : 1 ≤ Exterior.root R := by linarith
  calc
    (Exterior.side R : ℝ) ≤ 2 * Exterior.root R ^ 9 := (Exterior.ceil_bounds h1 9).2
    _ ≤ Exterior.root R ^ 9 * Exterior.root R :=
      (mul_le_mul_of_nonneg_right ht (pow_nonneg (by linarith) 9)).trans_eq (mul_comm _ _)
    _ ≤ R := by
      rw [← pow_succ]
      exact (Exterior.power_drop h1 (by decide : 9+1 ≤ 20)).trans_eq
        (Exterior.root_pow (by linarith))

end WeakExchange.GlueAverage
