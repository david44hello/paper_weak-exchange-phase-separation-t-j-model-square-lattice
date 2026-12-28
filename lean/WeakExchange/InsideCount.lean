-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.HardCube
import Mathlib

/-! # A low smoothed block inside every test cube with few holes -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

variable {d : Dim} {L q k N M : ℕ} [NeZero L] {J b : ℝ}

lemma insideBlocks_contain (hk : blockSide q k ∣ L) (hn : N ≤ L)
    {z c : Sites d L} (hc : c ∈ insideBlocks d L (blockSide q k) N z)
    {y : Sites d L} (hy : y ∈ cube (blockSide q k) c) {x : Sites d L}
    (hx : 4 * torusMaxDist x y ≤ q) : x ∈ cube N z := by
  obtain ⟨w,hw⟩ := (Finset.mem_filter.mp hc).2
  obtain ⟨hw₁,hw₂⟩ := Finset.mem_inter.mp hw
  have hQ := pos_of_dvd_L hk
  have hq := Nat.le_of_dvd hQ (dvd_blockSide q k)
  have hdist := Paths.torusMaxDist_le_of_mem_cube hQ hy hw₁
  exact innerCube_margin hn hw₂ ((Whitney.torusMaxDist_triangle x y w).trans (by omega))

lemma insideBlocks_cube (hk : blockSide q k ∣ L) (hn : N ≤ L)
    {z c : Sites d L} (hc : c ∈ insideBlocks d L (blockSide q k) N z) :
    cube (blockSide q k) c ⊆ cube N z := by
  intro x hx
  exact insideBlocks_contain hk hn hc hx (by simp)

namespace Grid
variable (D : Grid d L q)

theorem inside_count (hk : blockSide q k ∣ L) (hn : N ≤ L)
    (z : Sites d L) (X : Finset (Sites d L)) :
    ∑ c ∈ insideBlocks d L (blockSide q k) N z, blockCount (D.blockChi k c) X ≤
      ((X ∩ cube N z).card : ℝ) := by
  let Y := X ∩ cube N z
  let S := insideBlocks d L (blockSide q k) N z
  rw [← D.sum_blockCount_top hk]
  calc
    _ = ∑ c ∈ S, blockCount (D.blockChi k c) Y := by
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [D.blockCount_blockChi, D.blockCount_blockChi]
      refine Finset.sum_congr rfl fun a ha => ?_
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun x hx hxy => ?_
      have ha' := Finset.mem_filter.mp ha
      have hsub := (cube_subset_cube_iff (dvd_blockSide q k) hk (Finset.mem_filter.mp hc).1
        ha'.1).mpr ha'.2
      by_cases h : D.χ a x = 0
      · simp [h]
      obtain ⟨y,hy,he⟩ := D.support a ha'.1 x h
      exact (hxy (Finset.mem_inter.mpr ⟨hx,insideBlocks_contain hk hn hc (hsub hy) he⟩)).elim
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun c _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The margin hypothesis is purely numerical. It fixes the ratio between
the side of the test cube and the largest side read. -/
theorem low_inside (hk : blockSide q k ∣ L) (hn : N ≤ L) (hn' : 0 < N)
    (hJ : 0 < J) (hb : 0 < b) (hb' : b ≤ 1/8)
    (hm : (1-4*b) * (N:ℝ)^d.toNat ≤ ((N - 4*blockSide q k : ℕ):ℝ)^d.toNat)
    {z : Sites d L} {X : Finset (Sites d L)}
    (hcount : ((X ∩ cube N z).card:ℝ) ≤ (1-8*b) * (rhoStarConst d * width d J N ^ d.toNat)) :
    ∃ c ∈ insideBlocks d L (blockSide q k) N z, D.blockOcc J k c X ≤ 1-3*b := by
  let Q := blockSide q k
  let T := insideBlocks d L Q N z
  let R := polaronR d (4/J)
  let ρ := rhoStarConst d
  have hr : 0 < R := polaronR_pos d (by positivity)
  have hρ : 0 < ρ := Sec1.rhoStarConst_pos d
  have hQ : 0 < Q := pos_of_dvd_L hk
  have hside : 0 < width d J Q := div_pos (by positivity) hr
  have hB : 0 < ρ * width d J Q ^ d.toNat := by positivity
  by_contra! hall
  have hsum : (T.card:ℝ) * ((1-3*b) * (ρ * width d J Q ^ d.toNat)) ≤
      ((X ∩ cube N z).card : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum ?_).trans (D.inside_count hk hn z X)
    exact fun c hc => (le_div_iff₀ hB).mp (hall c hc).le
  have hvol : (1-4*b) * (N:ℝ)^d.toNat ≤ (T.card:ℝ) * (Q:ℝ)^d.toNat :=
    hm.trans (by exact_mod_cast insideBlocks_card hk hn z)
  have hstrict : (1-8*b)*(N:ℝ)^d.toNat < (1-3*b) * ((T.card:ℝ) * (Q:ℝ)^d.toNat) := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hvol (by linarith))
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
  have h := mul_lt_mul_of_pos_left hstrict (div_pos hρ (pow_pos hr d.toNat))
  apply (hsum.trans hcount).not_gt
  change (1-8*b) * (ρ * ((N:ℝ)/R) ^ d.toNat) <
    (T.card : ℝ) * ((1-3*b) * (ρ * ((Q:ℝ)/R)^d.toNat))
  rw [div_pow, div_pow]
  convert h using 1 <;> ring

end Grid
end WeakExchange
