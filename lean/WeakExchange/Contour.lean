-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Pressure
public import WeakExchange.Labels
import Mathlib

/-!
# From leaf energies to the vanishing of pressure

The estimates in this file distinguish the cost of the measurements from
the energy of their output states. The latter need only be estimated one
leaf at a time. All counting quantities in the first lemma are normalized
by the total volume. The thermodynamic limit is taken before the limit
in the number of levels.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open Filter Topology HubbardCoexistence

section Finite
variable {ι : Type*} [Fintype ι]

/-- The balance after Proposition 3.5 in per-volume units. w is the mass of a leaf, n the
volume fraction of its non-full cubes, q its mean payment divided by
volume, and c half of the gain per unit payment. -/
theorem contour_balance (w n q g : ι → ℝ) (p c a η : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hchain : ∑ i, w i * (g i - c * q i) ≤ -p + η + a)
    (hleaf : ∀ i, 0 < w i → -p * (1 - n i) + 2 * c * q i - η ≤ g i) :
    p * (∑ i, w i * n i) + c * (∑ i, w i * q i) ≤ a + 2 * η := by
  have h : ∑ i, (-p * w i + p * (w i * n i) + c * (w i * q i) - η * w i) ≤
      ∑ i, w i * (g i - c * q i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rcases (hw i).eq_or_lt with hi|hi
    · simp [← hi]
    · linarith only [mul_le_mul_of_nonneg_left (hleaf i hi) hi.le]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hw1] at h
  linarith only [h, hchain]

/-- At least ν/2 of the top-level blocks have mean occupation below
1-ν/4 as soon as the overall mean is at most 1-3ν/4. The weights allow
a joint average over leaves, configurations, and top-level blocks. -/
theorem low_block_mass (w u : ι → ℝ) {ν : ℝ} (hν : 0 < ν) (_hν' : ν < 1)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hu : ∀ i, 0 ≤ u i)
    (hmean : ∑ i, w i * u i ≤ 1 - 3 * ν / 4) :
    ν / 2 ≤ ∑ i, if u i < 1 - ν / 4 then w i else 0 := by
  have hc : ∑ i, ((1 - ν / 4) * w i - (if u i < 1 - ν / 4 then w i else 0)) ≤
      ∑ i, w i * u i := by
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · nlinarith [hw i, hu i]
    · rename_i hi
      rw [sub_zero, mul_comm]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt hi) (hw i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw1] at hc
  linarith

/-- Each low top block contributes at least a fraction γ of non-full
volume. This is the part of the counting argument used for pressure. -/
theorem nonfull_mass (w u n : ι → ℝ) {ν γ : ℝ} (hν : 0 < ν) (hν' : ν < 1)
    (hg : 0 ≤ γ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hu : ∀ i, 0 ≤ u i)
    (hmean : ∑ i, w i * u i ≤ 1 - 3 * ν / 4)
    (hn : ∀ i, 0 ≤ n i) (hlow : ∀ i, u i < 1 - ν / 4 → γ ≤ n i) :
    ν / 2 * γ ≤ ∑ i, w i * n i := by
  refine (mul_le_mul_of_nonneg_right (low_block_mass w u hν hν' hw hw1 hu hmean) hg).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact mul_le_mul_of_nonneg_left (hlow i ‹_›) (hw i)
  · rw [zero_mul]; exact mul_nonneg (hw i) (hn i)

end Finite

/-- The limit in the side length leaves only the unpaid top-scale error.
No uniformity in k is assumed here. -/
theorem pressure_zero {ν p c : ℝ} (hν : 0 < ν) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (a γ : ℕ → ℝ) (hg : ∀ k, 0 < γ k)
    (ht : Tendsto (fun k => a k / γ k) atTop (𝓝 0))
    (balance : ∀ k, ∀ η : ℝ, 0 < η → ∃ n q : ℝ,
      ν / 2 * γ k ≤ n ∧ 0 ≤ q ∧ p * n + c * q ≤ a k + 2 * η) :
    p = 0 := by
  have h : ∀ k, p * (ν / 2) ≤ a k / γ k := by
    intro k
    rw [le_div_iff₀ (hg k), mul_assoc]
    by_contra! hf
    obtain ⟨n, q, hn, hq, he⟩ :=
      balance k ((p * (ν / 2 * γ k) - a k) / 4) (by linarith)
    linarith only [hf, he, mul_le_mul_of_nonneg_left hn hp, mul_nonneg hc hq]
  have hle := ge_of_tendsto ht (Eventually.of_forall h)
  exact le_antisymm (nonpos_of_mul_nonpos_left hle (half_pos hν)) hp

/-- The two terms governing the intermediate-cube fraction vanish for
fixed positive ε. The second limit uses the extra factor ℓ in the scale choice. -/
theorem spatial_error_tendsto (a γ ℓ : ℕ → ℝ) (C D ε : ℝ)
    (hℓ : Tendsto ℓ atTop atTop)
    (h : Tendsto (fun k => a k * ℓ k / γ k) atTop (𝓝 0)) :
    Tendsto (fun k => C * a k * ℓ k / (ε * γ k) + D / ℓ k) atTop (𝓝 0) := by
  have hh := (h.const_mul (C / ε)).add (hℓ.inv_tendsto_atTop.const_mul D)
  rw [mul_zero, mul_zero, add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun k => ?_)
  simp only [Pi.inv_apply, div_eq_mul_inv, mul_inv_rev]
  ring

end WeakExchange
