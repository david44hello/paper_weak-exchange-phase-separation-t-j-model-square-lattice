-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Critical
public import WeakExchange.Translate
public import WeakExchange.Corollary
import Mathlib

/-! # Spatial criterion from the translated block count

The number of scales is chosen before the side of the torus and before
the state. We work in original energy units. The positive prefactor of
the payment can depend on J and ν.
-/
@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface

/-- Largest block at level k, in original lattice sites. -/
def topSide (q k : ℕ) := q * 4 ^ k

/-- The quantitative estimate on medium-density blocks in the last
paragraph of Section 3. The constants are independent of the number
of scales. The arbitrarily small per-volume error permits the loss
from extending a torus whose side is not divisible by the largest block. -/
def SpatialEstimate (d : Dim) (J ν : ℝ) (q : ℕ) (a γ : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C D : ℝ, ∀ k, ∀ η : ℝ, 0 < η → ∀ᶠ L : ℕ in atTop,
    ∀ [NeZero L], IsEvenTorusSize L → ∀ h ≤ torusSites d L,
      (h : ℝ) ≤ cutoff d J ν * torusSites d L →
      ∀ ρ : State d L, IsTJGround d L (4 / J) h ρ →
      let ℓ := width d J (topSide q k)
      meanMiddle d ρ ν ε ℓ (topSide q k) ≤ C * a k * ℓ / (ε * γ k) + D / ℓ + η

variable {d : Dim} {q M : ℕ} {ν J c m : ℝ} {a γ : ℕ → ℝ}

lemma width_top (d : Dim) (hj : 0 < J) (hq : 0 < q) :
    Tendsto (fun k => width d J (topSide q k)) atTop atTop := by
  have hr := polaronR_pos d (show 0 < 4 / J by positivity)
  have he := (tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < 4 by norm_num)).const_mul_atTop (show 0 < (q:ℝ) by positivity)
  simpa [width, topSide, div_eq_mul_inv] using he.atTop_mul_const (inv_pos.mpr hr)

lemma spatial_of_estimate (hj : 0 < J) (hq : 0 < q)
    (herr : Tendsto (fun k => a k * width d J (topSide q k) / γ k) atTop (𝓝 0))
    (hs : SpatialEstimate d J ν q a γ) : SpatialAt d J ν := by
  intro ε hε
  obtain ⟨C, D, h⟩ := hs ε hε
  have ht := spatial_error_tendsto a γ _ C D ε (width_top d hj hq) herr
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h k (ε/2) (half_pos hε))
  have hr := polaronR_pos d (show 0 < 4 / J by positivity)
  have htq : 0 < topSide q k := by unfold topSide; positivity
  refine ⟨width d J (topSide q k), topSide q k, max N (topSide q k),
    by unfold width; positivity, htq, div_mul_cancel₀ _ hr.ne', le_max_right _ _, ?_⟩
  intro L _ hL hbig holes hh hcut ρ hρ O ho
  apply translate_of_mean _ _ _ _ _ _ _ ho
  have hl := hN L (le_trans (le_max_left _ _) hbig) hL holes hh hcut ρ hρ
  refine hl.trans ?_
  exact (add_le_add_left hk.le (ε/2)).trans (by linarith)

/-- The fixed-exchange implications used by both dimensions. This isolates
the spatial count, the finite chain and the leaf energy as separate inputs. -/
theorem laws_at_exchange (hj : 0 < J) (hν : 0 < ν) (hc : 0 ≤ c) (hq : 0 < q)
    (hx : cutoff d J ν ∈ Set.Ioo (0:ℝ) 1) (ht : HasEnergyLimit d J)
    (hconv : ConvexOn ℝ (Set.Icc 0 1) (energy d J))
    (hs : Supports (energy d J) (cutoff d J ν) m)
    (hg : ∀ k, 0 < γ k) (herr : Tendsto (fun k => a k / γ k) atTop (𝓝 0))
    (herr' : Tendsto (fun k => a k * width d J (topSide q k) / γ k) atTop (𝓝 0))
    (hchain : CriticalChain d J ν m c q M a γ) (hleaf : LeafBound d J ν m c q M)
    (hcount : AffineAt d J ν → SpatialEstimate d J ν q a γ) :
    AffineAt d J ν ∧ SpatialAt d J ν := by
  have ha := affine_of_chain_leaf hj hν hc hq hx ht hconv hs hg herr hchain hleaf
  exact ⟨ha, spatial_of_estimate hj hq herr' (hcount ha)⟩

end WeakExchange
