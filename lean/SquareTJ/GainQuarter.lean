-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from HubbardPlane to rectangular partitions with arbitrary interval lengths.
module

public import SquareTJ.Large31LinesBound

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane HubbardPlane.Ln WeakExchange.Flex Finset
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt

namespace Ln

set_option maxHeartbeats 1000000 in
/-- Line estimate for every threshold up to 1/16. Using a quarter of the input tolerance costs a factor of 64 in the bad-pair estimate. -/
theorem line_dir_quarter : ∃ C : ℝ, 5 ≤ C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (d : Dat L) (δ : ℝ) (n₀ s₀ : ℕ) (w β₁ : ℝ), 0 < δ → δ ≤ 1 / 16 →
    1 / δ ^ 3 ≤ 64 * n₀ → 1 ≤ n₀ → 5 ≤ d.l → 1 ≤ d.b → 0 < d.κ → d.κ ≤ δ ^ 2 → (d.l : ℝ) / δ ^ 4 ≤ s₀ → 2 ^ (n₀ + 3) * s₀ ≤ L →
    1 / δ ^ 3 ≤ w * d.l → 0 < w → 0 < β₁ → 1 ≤ δ * β₁ * s₀ →
    (∀ x, d.Dr x → (d.g x = 0 ∨ Marked d.b d.κ d.l d.v d.Y d.ω x) ∧
      (d.g (x + ee d.a) = 0 ∨ Marked d.b d.κ d.l d.v d.Y d.ω (x + ee d.a))) →
    scaleAvg n₀ s₀ (torQ δ d.cb d.Fg d.a) ≤
      (1 + C * δ) * (d.EgS + alpha0 * d.EjW) + C * δ * (w * d.EgW + β₁ * d.Emk) +
        C / δ ^ 2 * (1 / (s₀ * d.l) * d.EnW + d.EnS + 1 / d.l * d.EnK) := by
  classical
  obtain ⟨J, hJ, hbad⟩ := Dat.bad_sum
  let K := 64 * J
  have hK : 1 ≤ K := by unfold K; linarith
  refine ⟨2000000 + 10 * K, by linarith, ?_⟩
  intro _ L _ d δ n₀ s₀ w β₁ hδ hδC hn hn1 hl hb hκ hκδ hls hLL hwl hw hβ hβs hmark
  have hδ5 : δ < 1 / 5 := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  have hl0 : (0 : ℝ) < d.l := by exact_mod_cast (by omega : 0 < d.l)
  have hl1 : (1 : ℝ) ≤ d.l := by exact_mod_cast (by omega : 1 ≤ d.l)
  have hls' : (d.l : ℝ) ≤ s₀ * δ ^ 4 := by rwa [div_le_iff₀ (by positivity)] at hls
  have h4 : δ ^ 4 ≤ 1 / 5 := by
    calc δ ^ 4 ≤ (1 / 5) ^ 4 := by gcongr
      _ ≤ _ := by norm_num
  have hs5' : 5 * (d.l : ℝ) ≤ s₀ := by
    have : (s₀ : ℝ) * δ ^ 4 ≤ s₀ * (1 / 5) := by gcongr
    linarith
  have hs5 : 5 * d.l ≤ s₀ := by exact_mod_cast hs5'
  have hs1 : 1 ≤ s₀ := by omega
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast hs1
  have hn0 : (0 : ℝ) < n₀ := by exact_mod_cast hn1
  have hκδ' : d.κ ≤ δ := hκδ.trans (by nlinarith)
  have hL : 2 * d.l ≤ L := by
    have : 2 * s₀ ≤ 2 ^ (n₀ + 3) * s₀ := Nat.mul_le_mul_right _ (by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (n₀ + 3) := Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have p1 := d.EgS_nonneg
  have p2 := d.EjW_nonneg
  have p3 := d.EgW_nonneg
  have p4 := d.EnW_nonneg
  have p5 := d.EnS_nonneg
  have p6 := d.EnK_nonneg
  have p7 := d.Emk_nonneg
  have hr : (d.l : ℝ) / s₀ ≤ δ := by
    rw [div_le_iff₀ hs0]
    have : δ ^ 4 ≤ δ := by
      calc δ ^ 4 = δ * δ ^ 3 := by ring
        _ ≤ δ * 1 := by gcongr; exact pow_le_one₀ hδ.le hδ1
        _ = δ := mul_one _
    nlinarith
  have havg := avg_pairs d δ n₀ s₀ hl hL hb hκ.le hδ hδ1 hκδ' hn1 hs5 hr
  have hb2 := hbad L d δ n₀ s₀ hl hb hκ.le (hκδ'.trans hδ1) hδ hδ1 hn1 hs5 hLL hmark
  refine (havg.trans (add_le_add le_rfl hb2)).trans ?_
  -- the constants
  have k1 : J / (n₀ * δ ^ 2) ≤ K * δ := by
    have : 1 ≤ 64 * n₀ * δ ^ 3 := by rwa [div_le_iff₀ (by positivity)] at hn
    rw [div_le_iff₀ (by positivity)]
    calc J = J * 1 := (mul_one J).symm
      _ ≤ J * (64 * n₀ * δ ^ 3) := by gcongr
      _ = _ := by unfold K; ring
  have k2 : 1 / (d.l : ℝ) ≤ δ ^ 3 * w := by
    rw [div_le_iff₀ (by positivity)] at hwl ⊢
    linarith
  have k3 : 1 / (s₀ : ℝ) ≤ δ * β₁ := by rw [div_le_iff₀ hs0]; exact hβs
  have hnz : 0 ≤ 1 / (s₀ * d.l) * d.EnW := by positivity
  have hkz : 0 ≤ 1 / d.l * d.EnK := by positivity
  set A1 := 1 / (s₀ * d.l) * d.EnW with hA1
  set A2 := 1 / d.l * d.EnK with hA2
  have m1 : 1 / (d.l : ℝ) * d.EgW ≤ δ ^ 2 * (δ * (w * d.EgW)) := by
    calc _ ≤ δ ^ 3 * w * d.EgW := by gcongr
      _ = _ := by ring
  have m2 : 1 / (s₀ : ℝ) * d.Emk ≤ δ * (β₁ * d.Emk) := by
    calc _ ≤ δ * β₁ * d.Emk := by gcongr
      _ = _ := by ring
  have m3 : 1 / (s₀ * d.l) * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) ≤ d.EjW + A1 := by
    have e : 1 / (s₀ * d.l) * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) = (d.l : ℝ) / s₀ * d.EjW + A1 := by rw [hA1]; field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right (hr.trans hδ1) p2
    linarith
  have hWw : 0 ≤ w * d.EgW := by positivity
  have hMm : 0 ≤ β₁ * d.Emk := by positivity
  have hd2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
  have z1 : δ ≤ 1 / δ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc δ * δ ^ 2 = δ ^ 3 := by ring
      _ ≤ 1 := pow_le_one₀ hδ.le hδ1
  have z2 : 1 / δ ≤ 1 / δ ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hN0 : 0 ≤ A1 + d.EnS + A2 := by positivity
  -- the first part
  have f1 : 200000 / δ * (3 / d.l * d.EgW + 3 / (s₀ * d.l) * d.EnW + d.EnS + 3 / d.l * d.EnK + 2 * δ ^ 2 * d.EjW) ≤
      600000 * (δ * (w * d.EgW)) + 600000 * (1 / δ ^ 2 * (A1 + d.EnS + A2)) + 400000 * (δ * d.EjW) := by
    have e : 200000 / δ * (3 / d.l * d.EgW + 3 / (s₀ * d.l) * d.EnW + d.EnS + 3 / d.l * d.EnK + 2 * δ ^ 2 * d.EjW) =
        600000 * (1 / δ * (1 / (d.l : ℝ) * d.EgW)) + 1 / δ * (600000 * A1 + 200000 * d.EnS + 600000 * A2) + 400000 * (δ * d.EjW) := by
      rw [hA1, hA2]; field_simp; ring
    rw [e]
    have g1 : 1 / δ * (1 / (d.l : ℝ) * d.EgW) ≤ δ * (w * d.EgW) := by
      calc _ ≤ 1 / δ * (δ ^ 2 * (δ * (w * d.EgW))) := by gcongr
        _ = δ * (δ * (w * d.EgW)) := by field_simp
        _ ≤ 1 * (δ * (w * d.EgW)) := by gcongr
        _ = _ := one_mul _
    have g2 : 1 / δ * (600000 * A1 + 200000 * d.EnS + 600000 * A2) ≤ 600000 * (1 / δ ^ 2 * (A1 + d.EnS + A2)) := by
      calc _ ≤ 1 / δ ^ 2 * (600000 * (A1 + d.EnS + A2)) := by gcongr; linarith
        _ = _ := by ring
    linarith
  -- the second part
  have f2 : J / (n₀ * δ ^ 2) * (d.EgS + d.EjW + d.EnS + 1 / d.l * (d.EgW + d.EnK) + 1 / s₀ * d.Emk +
        1 / (s₀ * d.l) * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW)) ≤
      K * (δ * d.EgS + 2 * (δ * d.EjW) + δ * (w * d.EgW) + δ * (β₁ * d.Emk) + 1 / δ ^ 2 * (A1 + d.EnS + A2)) := by
    have g0 : 0 ≤ 1 / (d.l : ℝ) * d.EgW := by positivity
    have g1 : d.EgS + d.EjW + d.EnS + 1 / d.l * (d.EgW + d.EnK) + 1 / s₀ * d.Emk + 1 / (s₀ * d.l) * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) ≤
        d.EgS + 2 * d.EjW + w * d.EgW + β₁ * d.Emk + (A1 + d.EnS + A2) := by
      have h1 : 1 / (d.l : ℝ) * (d.EgW + d.EnK) = 1 / d.l * d.EgW + A2 := by rw [hA2]; ring
      have h2 : δ ^ 2 * (δ * (w * d.EgW)) ≤ 1 * (1 * (w * d.EgW)) := by gcongr
      have h3 : δ * (β₁ * d.Emk) ≤ 1 * (β₁ * d.Emk) := by gcongr
      rw [h1]; linarith
    have g2 : 0 ≤ d.EgS + 2 * d.EjW + w * d.EgW + β₁ * d.Emk + (A1 + d.EnS + A2) := by positivity
    calc _ ≤ J / (n₀ * δ ^ 2) * (d.EgS + 2 * d.EjW + w * d.EgW + β₁ * d.Emk + (A1 + d.EnS + A2)) := by gcongr
      _ ≤ K * δ * (d.EgS + 2 * d.EjW + w * d.EgW + β₁ * d.Emk + (A1 + d.EnS + A2)) := by gcongr
      _ = K * (δ * d.EgS + 2 * (δ * d.EjW) + δ * (w * d.EgW) + δ * (β₁ * d.Emk) + δ * (A1 + d.EnS + A2)) := by ring
      _ ≤ _ := by gcongr
  refine (add_le_add (add_le_add le_rfl f1) f2).trans ?_
  have e : (2000000 + 10 * K) / δ ^ 2 * (A1 + d.EnS + A2) = (2000000 + 10 * K) * (1 / δ ^ 2 * (A1 + d.EnS + A2)) := by ring
  rw [e]
  have n1 : 0 ≤ 1 / δ ^ 2 * (A1 + d.EnS + A2) := by positivity
  have n2 : 0 ≤ δ * d.EgS := by positivity
  have n3 : 0 ≤ δ * d.EjW := by positivity
  have n4 : 0 ≤ δ * (w * d.EgW) := by positivity
  have n5 : 0 ≤ δ * (β₁ * d.Emk) := by positivity
  have hK0 : 0 ≤ K := by linarith
  have w1 := mul_nonneg hK0 n1
  have w2 := mul_nonneg hK0 n2
  have w3 := mul_nonneg hK0 n3
  have w4 := mul_nonneg hK0 n4
  have w5 := mul_nonneg hK0 n5
  unfold alpha0
  linarith

end Ln
end SquareTJ.Large31
