-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Sec7SpinAverage
import all HubbardSurface.Sec7VolumeConclusion

/-!
# The normalized spin limit of Proposition 7.2

Select a point-count cutoff with large Palm probability. At each good
plateau center the lower estimate for this test gives enough marked holes
with a large normalized spin score. The total spin also has a uniform
upper bound tending to one.
-/

@[expose] public section
noncomputable section

namespace HubbardSurface.Sec7

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface.Sec1
open HubbardTexture (TorMom)
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ComplexConjugate ENNReal


private lemma score_arithmetic {β δ b s m J T : ℝ} (hβ : 0 < β) (hsmall : 32 * β ≤ 1)
    (hδ : δ ≤ β) (hδ' : δ ≤ b * s * (2 * β))
    (hs : 0 ≤ b * s) (hm : 1 - β ≤ m)
    (hJ : b * (s * (m - δ)) - δ ≤ J) (hT : (1 - 28 * β) * J ≤ T) :
    b * s * (1 - 32 * β) ≤ T := by
  have h1 : b * s * (1 - 4 * β) ≤ J := by
    linarith only [mul_le_mul_of_nonneg_left (show 1 - 2 * β ≤ m - δ by linarith) hs, hJ, hδ']
  have h2 : 1 - 32 * β ≤ (1 - 28 * β) * (1 - 4 * β) := by nlinarith [sq_nonneg β]
  have h3 : 0 ≤ 1 - 28 * β := by linarith
  refine (mul_le_mul_of_nonneg_left h2 hs).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left h1 h3).trans hT

namespace RegularSequence
variable {d : Dim} {L : ℕ → ℕ} [∀ n, NeZero (L n)] {R : ℕ → ℝ} {h : ℕ → ℕ}
  {A : ∀ n, Retained d (L n) (R n) (h n)}

variable {ℓ : ℝ} (H : RegularSequence d ℓ A)
include H

lemma spinCost_vanishes (hℓ : 0 < ℓ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n) atTop atTop) :
    Tendsto (fun n => (A n).centerAvg ((A n).spinCost ℓ)) atTop (𝓝 0) := by
  have he := (H.cost_vanishes hℓ hR hLR).add (H.local_flips hℓ hR hLR)
  rw [add_zero] at he
  exact he.congr fun n => ((A n).centerAvg_add _ _).symm

set_option maxHeartbeats 600000 in
lemma spin_bounds (hℓ : 0 < ℓ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n) atTop atTop)
    (hp : ∀ n, (A n).ρ.IsPositive)
    (hξ : Tendsto (fun n => (A n).ξ) atTop (𝓝 0))
    (μ : ProbabilityMeasure (PointConfig d.toNat ℓ)) (hμ : IsPalmDeterminantalProcess d ℓ μ)
    {β : ℝ} (hβ : 0 < β) (hb : 32 * β ≤ 1) :
    ∀ᶠ n in atTop, 1 - 57 * β ≤ typicalHoleSpinNorm d (L n) (R n) ℓ (h n) (A n).ρ ∧
      typicalHoleSpinNorm d (L n) (R n) ℓ (h n) (A n).ρ ≤ 1 + 2 * β := by
  obtain ⟨K, hK⟩ := exists_countTest μ hβ
  have hρ := rhoStarConst_pos d
  let δ := min β (rhoStarConst d * β)
  have hδ : 0 < δ := lt_min hβ (mul_pos hρ hβ)
  have hRp (n) := (A n).Rpos
  obtain ⟨τ, hτ, hlow⟩ := uniform_markSum_lower d hℓ L R hRp hR hLR μ hμ
    (countTest K) (countTest_bounds K) hδ
  obtain ⟨u, hu, hi, he⟩ := choose_tolerance ((ℓ + 3) ^ d.toNat) hτ
  let v := min u (β * (ℓ ^ d.toNat / 2))
  have hv : 0 < v := lt_min hu (by positivity)
  have hvol := (H.plateau.sub ((H.spinCost_vanishes hℓ hR hLR).div_const v)).mul_const (rhoStarConst d)
  rw [zero_div, sub_zero, div_mul_cancel₀ _ hρ.ne'] at hvol
  have hcard := typicalWindow_scaled_card_tendsto d one_pos L R hRp hR hLR
  rw [one_pow] at hcard
  filter_upwards [hlow, H.density.eventually (gt_mem_nhds (by linarith [rhoStar_lt_one d] :
    rhoStarConst d < 2)), Metric.tendsto_nhds.mp H.density u hu,
    H.tail.eventually (gt_mem_nhds hu),
    hvol.eventually (lt_mem_nhds (by linarith : 1 - β < 1)),
    hcard.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    thin_cells hℓ hR hLR hξ hβ ((K : ℝ) + 1)] with n hloc hf hfd ht hV hsize hthin
  rw [Real.dist_eq] at hfd
  refine ⟨(A n).spin_lower hℓ (hp n) hthin hv hb hV.le ?_,
    (A n).spin_upper hℓ (hp n) hthin (by simp)⟩
  intro k x hx hc
  have hcu : (A n).cost ℓ k x ≤ u :=
    (le_add_of_nonneg_right ((A n).localFlips_nonneg (ℓ + 2) k x)).trans
      (hc.trans (min_le_left _ _))
  obtain ⟨D, hsub, g, hg, hI, hE⟩ :=
    (A n).close_of_cost hℓ (H.width n) hu hi he hf.le hfd.le ht.le k x hx hcu
  obtain ⟨hpos, htr, hsec⟩ := (A n).hole_state k.1
  have hl := hloc x D hsub ((A n).hole k.1) hpos htr (h n) hsec g hg hI hE
  have hcut := (A n).spinAt_cutoff k hx hℓ hβ (H.width n) hthin (hc.trans (min_le_right _ _))
  have hRn := hRp n
  refine score_arithmetic hβ hb (min_le_left _ _) ?_ (by positivity) hK hl hcut
  refine (min_le_right _ _).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hsize.le (mul_pos hρ hβ).le]

/-- For the original states, the conditional squared spin of a window centered
at a uniformly chosen hole, divided by the squared half-volume, tends to one. -/
theorem spin_limit (hℓ : 0 < ℓ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n) atTop atTop)
    (hp : ∀ n, (A n).ρ.IsPositive)
    (hξ : Tendsto (fun n => (A n).ξ) atTop (𝓝 0))
    (μ : ProbabilityMeasure (PointConfig d.toNat ℓ)) (hμ : IsPalmDeterminantalProcess d ℓ μ) :
    Tendsto (fun n => typicalHoleSpinNorm d (L n) (R n) ℓ (h n) (A n).ρ) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let β := min (ε / 60) (1 / 32)
  have hβ : 0 < β := lt_min (by positivity) (by norm_num)
  have h1 : 32 * β ≤ 1 := by linarith [show β ≤ 1 / 32 from min_le_right _ _]
  have h2 : β ≤ ε / 60 := min_le_left _ _
  filter_upwards [H.spin_bounds hℓ hR hLR hp hξ μ hμ hβ h1] with n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hn.1, hn.2]

end RegularSequence
end HubbardSurface.Sec7
