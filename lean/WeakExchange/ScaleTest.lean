-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.BalancedLimitDispersion
import Mathlib

/-! # Additional accuracy requirements on a balanced window -/

@[expose] public section
noncomputable section
namespace WeakExchange.Balanced
open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface

/-- The index k can select a tolerance independently of the number n of blocks.
At each fixed upper bound on R/s, the test must hold uniformly for large R.
No estimate of the rate as that upper bound grows is needed. -/
structure ScaleTest where
  holds : ℕ → ℕ → ℝ → ℕ → Prop
  uniform : ∀ n k : ℕ, 1 ≤ n → ∀ B : ℝ, 1 ≤ B →
    ∀ᶠ R : ℝ in atTop, ∀ s : ℕ, R ≤ B * s → holds n k R s

namespace ScaleTest

def trivial : ScaleTest := ⟨fun _ _ _ _ => True,
  fun _ _ _ _ _ => Eventually.of_forall fun _ _ _ => True.intro⟩

def passes (T : ScaleTest) (n : ℕ) (s : ℝ → ℕ) :=
  ∀ k : ℕ, ∀ᶠ R : ℝ in atTop, T.holds n k R (s R)

/-- A lower bound on the relative window size follows from the annulus
condition and the upper bound on the balanced chemical potential. -/
lemma relative {R μ η K : ℝ} {n s : ℕ} (hR : 0 < R) (hη : 0 < η)
    (hK : R^2 * μ ≤ K) (hw : η / 2 ≤ Real.sqrt μ * (2 ^ n * s)) :
    R ≤ max 1 (2 * Real.sqrt K * 2^n / η) * (s:ℝ) := by
  have hsq : R * Real.sqrt μ ≤ Real.sqrt K := by
    have h := Real.sqrt_le_sqrt hK
    rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hR.le] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg s))
  rw [div_mul_eq_mul_div,le_div_iff₀ hη]
  have h1 := mul_le_mul_of_nonneg_left hw hR.le
  have h2 := mul_le_mul_of_nonneg_right hsq (show (0:ℝ) ≤ 2^n * s by positivity)
  linarith only [h1,h2]

/-- At any given positive annulus size η the selected test can be enforced
just by decreasing the upper bound on μ. -/
lemma threshold (T : ScaleTest) (d : Dim) {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ u : ℝ, 0 < u ∧ ∀ (R μ : ℝ) (s : ℕ), 1 ≤ R → 0 < μ → μ ≤ u →
      kappaConst d / 2 ≤ R^2 * μ → R^2 * μ ≤ 2 * kappaConst d →
      η/2 ≤ Real.sqrt μ * (2^n * s) → T.holds n k R s := by
  let B := max 1 (2 * Real.sqrt (2 * kappaConst d) * 2^n / η)
  obtain ⟨r,hr⟩ := eventually_atTop.1 (T.uniform n k hn B (le_max_left _ _))
  let a := max 1 r
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hκ := Sec1.kappaConst_pos d
  refine ⟨kappaConst d / 2 / a^2, by positivity, ?_⟩
  intro R μ s hR hμ hu hlo hhi hw
  have hp := zero_lt_one.trans_le hR
  have har : a ≤ R := by
    by_contra! h
    have ht := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h hp.le (by decide : 2 ≠ 0)) hμ
    exact (hlo.trans_lt ht).not_ge (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hu)
  exact hr R ((le_max_right _ _).trans har) s (relative hp hη hhi hw)

end ScaleTest
end WeakExchange.Balanced
