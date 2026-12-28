-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Spatial
public import WeakExchange.Scales
import Mathlib

/-! # Quantifiers of the leaf law in dimensions two and three -/
@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface

/-- Half the gain per unit payment. The power of b is 2/3 in three
dimensions and 1/2 in two. The factor R⁻² converts to original units. -/
def gain (d : Dim) (J b c : ℝ) (q : ℕ) : ℝ :=
  c * b ^ ((d.toReal - 1) / d.toReal) * width d J q ^ (d.toNat - 1) /
    (2 * polaronR d (4 / J) ^ 2)

/-- The grid period required for the dyadic decomposition. The parameter
δ here is the product of the two fixed small geometric parameters in Section 9. -/
def CorrectPeriod (R δ : ℝ) (q : ℕ) : Prop :=
  ∃ k : ℕ, (2:ℝ) ^ k ≤ δ * R ∧ δ * R < 2 ^ (k+1) ∧ 2 ^ (k+1) ∣ q

/-- Proposition 3.5. Uniformity of the threshold in bounded s₁ is expressed
by choosing an arbitrary upper bound S before the threshold R₀. The
integer base length q satisfies s₁ = q/R, with the required dyadic period.
The supporting slope is in energy-per-site units. -/
def LeafLaw (d : Dim) : Prop :=
  ∃ b₀ c : ℝ, 0 < b₀ ∧ b₀ < 1 / 8 ∧ 0 < c ∧
    ∀ b : ℝ, 0 < b → b ≤ b₀ →
    ∃ (M : ℕ) (s₀ δ : ℝ), 3 ≤ M ∧ 1 ≤ s₀ ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
    ∀ S : ℝ, s₀ ≤ S → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ J : ℝ, 0 < J →
      R₀ ≤ polaronR d (4 / J) →
      ∀ q : ℕ, 0 < q → CorrectPeriod (polaronR d (4 / J)) δ q →
        width d J q ∈ Set.Icc s₀ S →
        ∀ m : ℝ, Supports (energy d J) (cutoff d J (8 * b)) m →
          LeafBound d J (8 * b) m (gain d J b c q) q M

/-- A compatible period exists for every sufficiently large R, at the
cost of increasing the requested rescaled side by at most one. -/
lemma choose_period {R δ s : ℝ} (hR : 0 < R) (hδ : δ ≤ 1 / 2)
    (hbig : 1 ≤ δ * R) (hs : 1 ≤ s) :
    ∃ q : ℕ, 0 < q ∧ CorrectPeriod R δ q ∧ (q:ℝ) / R ∈ Set.Icc s (s + 1) := by
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hbig (by norm_num : (1:ℝ) < 2)
  let t : ℕ := 2 ^ (k + 1)
  have ht : (0:ℝ) < t := by unfold t; positivity
  have ht' : (t:ℝ) ≤ R := by
    unfold t; push_cast; rw [pow_succ]; nlinarith
  let n := ⌈s * R / t⌉₊
  have hlow : s * R ≤ n * (t:ℝ) := (div_le_iff₀ ht).mp (Nat.le_ceil _)
  have hpos : 0 < s * R := mul_pos (by linarith) hR
  have hhigh : (n:ℝ) < s * R / t + 1 := Nat.ceil_lt_add_one (div_nonneg hpos.le ht.le)
  have hx := mul_lt_mul_of_pos_right hhigh ht
  rw [add_mul, div_mul_cancel₀ _ ht.ne', one_mul] at hx
  refine ⟨n*t, ?_, ⟨k, hk, hk', dvd_mul_left _ _⟩, ?_⟩
  · exact_mod_cast hpos.trans_le hlow
  · rw [Set.mem_Icc, le_div_iff₀ hR, div_le_iff₀ hR, Nat.cast_mul]
    exact ⟨hlow, by linarith⟩

lemma gain_pos (d : Dim) {J b c : ℝ} {q : ℕ} (hj : 0 < J) (hb : 0 < b) (hc : 0 < c)
    (hq : 0 < q) : 0 < gain d J b c q := by
  have := polaronR_pos d (show 0 < 4 / J by positivity)
  unfold gain width
  positivity

end WeakExchange
