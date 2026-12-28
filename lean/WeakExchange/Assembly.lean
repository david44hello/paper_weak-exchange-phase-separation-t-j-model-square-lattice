-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.LeafLaw
public import WeakExchange.Thermo
public import WeakExchange.Deficit
public import WeakExchange.PressureLimit
import Mathlib

/-!
# Implications of the finite contour estimates

The thermodynamic limit and convexity are theorems for the projected
Hamiltonian. The remaining inputs here are the read estimate, the
individual leaf estimate and the spatial counting estimate.
-/
@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface

/-- The chain at the critical density, with the volume payment and
the remaining spatial estimate for states below that density. The
same admissible q, gap, price and payment work for both conclusions. -/
def ReadEstimates (d : Dim) : Prop :=
  ∀ b : ℝ, 0 < b → b < 1/8 → ∀ M : ℕ, 3 ≤ M → ∀ c : ℝ, 0 < c →
    ∃ s₀ : ℝ, 1 ≤ s₀ ∧ ∀ J : ℝ, 0 < J → J ≤ 1 →
    ∀ q : ℕ, 0 < q → s₀ ≤ width d J q →
    ∀ m : ℝ, Supports (energy d J) (cutoff d J (8*b)) m →
      ∃ a γ : ℕ → ℝ, (∀ k, 0 < γ k) ∧
        Tendsto (fun k => a k / γ k) atTop (𝓝 0) ∧
        Tendsto (fun k => a k * width d J (topSide q k) / γ k) atTop (𝓝 0) ∧
        CriticalChain d J (8*b) m (gain d J b c q) q M a γ ∧
        (LeafBound d J (8*b) m (gain d J b c q) q M →
          AffineAt d J (8*b) → SpatialEstimate d J (8*b) q a γ)

lemma large_length (d : Dim) :
    Tendsto (fun J : ℝ => polaronR d (4 / J)) (𝓝[>] 0) atTop := by
  have hd := Sec1.dim_toReal_pos d
  simp only [polaronR, exchange_of_inverse]
  exact tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num) (by positivity))

lemma cutoff_interior (d : Dim) {J ν : ℝ} (hj : 0 < J) (hj' : J ≤ 1)
    (hp : 0 < ν) (hl : ν < 1) : cutoff d J ν ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨hx, hx'⟩ := below_edge d hj hp hl
  exact ⟨hx, lt_of_le_of_lt (hx'.trans (mul_le_of_le_one_right (Sec1.rhoStarConst_pos d).le
    (Real.rpow_le_one hj.le hj' (dens_pos d).le))) (Sec1.rhoStar_lt_one d)⟩

/-- The same exchange threshold works in both assertions. The base
block side is chosen after M and the required gain and before the
large-R threshold. Rounding to the dyadic period costs at most one. -/
theorem joint_of_contours (d : Dim) (hc : ReadEstimates d) (hl : LeafLaw d) : JointLaw d := by
  obtain ⟨b₀, c, hb, hb', hc', hf⟩ := hl
  apply joint_of_small_deficits d (show 0 < 8*b₀ by positivity)
  intro ν hp hu hn
  let b := ν / 8
  have hbpos : 0 < b := by unfold b; positivity
  have hbb : b ≤ b₀ := by unfold b; linarith
  have heq : ν = 8 * b := by unfold b; ring
  obtain ⟨M, s₀, δ, hM, hs, hd, hd', hleaf⟩ := hf b hbpos hbb
  obtain ⟨s₁, hs₁, hchain⟩ := hc b hbpos (hbb.trans_lt hb') M hM c hc'
  let S := max s₀ s₁
  have hsl : s₀ ≤ S := le_max_left _ _
  have hsr : s₁ ≤ S := le_max_right _ _
  obtain ⟨R₀, _, hfloor⟩ := hleaf (S+1) (by linarith)
  have he : ∀ᶠ J : ℝ in 𝓝[>] 0, max R₀ (1/δ) ≤ polaronR d (4 / J) :=
    (large_length d).eventually_ge_atTop _
  obtain ⟨τ, hτ, ht⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  refine ⟨min τ 1, lt_min hτ zero_lt_one, ?_⟩
  intro J hj hsmall
  have hJ := hsmall.trans (min_le_right _ _)
  have hR := ht (show J ∈ Set.Ioc 0 τ from ⟨hj, hsmall.trans (min_le_left _ _)⟩)
  have hr := polaronR_pos d (show 0 < 4 / J by positivity)
  have hbig : 1 ≤ δ * polaronR d (4 / J) := by
    rw [mul_comm, ← div_le_iff₀ hd]
    exact (le_max_right _ _).trans hR
  obtain ⟨q, hq, hperiod, hqS⟩ := choose_period hr hd' hbig (hs.trans hsl)
  have hx := cutoff_interior d hj hJ hp hu
  have hthermo := thermodynamic d hj
  obtain ⟨m, hm⟩ := support_exists hthermo.2.1 hx
  rw [heq] at hx hm ⊢
  have hfloor' := hfloor J hj ((le_max_left _ _).trans hR) q hq hperiod
    ⟨hsl.trans hqS.1, hqS.2⟩ m hm
  obtain ⟨a, γ, hg, e₀, e₁, ch, spatial⟩ :=
    hchain J hj hJ q hq (hsr.trans hqS.1) m hm
  exact ⟨hthermo.1, laws_at_exchange hj (by positivity) (gain_pos d hj hbpos hc' hq).le hq
    hx hthermo.1 hthermo.2.1 hm hg e₀ e₁ ch hfloor' (spatial hfloor')⟩

/-- Corollary 1.2 from Theorem 1.1 alone. -/
theorem corollary_of_theorem (d : Dim) (ha : AffineLaw d) : LimitingLaw d :=
  limitingLaw_of_affine (eventually_mem_nhdsWithin.mono fun _ h => (thermodynamic d h).1) ha

/-- Uniform pressure control, with no assumed energy-limit hypothesis. -/
theorem pressure_vanishes (d : Dim) {ν : ℝ} (hn : 0 < ν) (hn' : ν < 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℝ in 𝓝[>] 0,
      ∀ m : ℝ, Supports (energy d J) (cutoff d J ν) m →
        0 ≤ pressure (energy d J) (cutoff d J ν) m / J ∧
        pressure (energy d J) (cutoff d J ν) m / J < ε :=
  pressure_small d hn hn' (eventually_mem_nhdsWithin.mono fun _ h => (thermodynamic d h).1)

end WeakExchange
