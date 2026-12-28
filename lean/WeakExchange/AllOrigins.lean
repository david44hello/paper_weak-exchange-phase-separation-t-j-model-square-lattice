-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TestPrice
import Mathlib

/-! # A single bound for all hard cube origins -/

@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

theorem choose_test_ratio (d : Dim) {b : ℝ} (hb : 0 < b) :
    ∃ r : ℕ, ∀ q k, enoughInside d b q k r := by
  have ht : Tendsto (fun r : ℕ => (1 - 4 / (4:ℝ)^r)^d.toNat) atTop (𝓝 1) := by
    have hv := tendsto_const_nhds (x := (4:ℝ)) |>.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4))
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hv).pow d.toNat
  obtain ⟨r,hr,hr'⟩ := ((ht.eventually (lt_mem_nhds (show (1:ℝ)-4*b < 1 by linarith))).and
    (eventually_ge_atTop 1)).exists
  refine ⟨r,fun q k => ?_⟩
  have h4 : 4 ≤ (4:ℕ)^r := le_self_pow₀ (by decide) (by omega)
  have he : blockSide q (k+r) = 4^r * blockSide q k := by
    unfold blockSide; rw [pow_add]; ring
  have hcast : ((blockSide q (k+r) - 4*blockSide q k : ℕ):ℝ) =
      (1 - 4 / (4:ℝ)^r) * (blockSide q (k+r):ℝ) := by
    rw [he, Nat.cast_sub (Nat.mul_le_mul_right _ h4)]
    push_cast
    field_simp

  unfold enoughInside
  dsimp only
  rw [hcast, mul_pow]
  exact mul_le_mul_of_nonneg_right (le_of_lt hr) (by positivity)

variable {d : Dim} {L q k r M : ℕ} [NeZero L] {J b ε : ℝ}

open Classical in
def middleSites (d : Dim) (J b ε : ℝ) (N : ℕ) (X : Finset (Sites d L)) :=
  Finset.univ.filter fun z => hardMiddle d J b ε N z X

/-- Coefficient after summing the triple-block payments. -/
def allFactor (d : Dim) (J : ℝ) (q r : ℕ) :=
  (q:ℝ)^d.toNat * testFactor d J q r * 3^d.toNat

lemma allFactor_pos (d : Dim) {J : ℝ} (hJ : 0 < J) {q : ℕ} (hq : 0 < q) (r : ℕ) :
    0 < allFactor d J q r := by
  have := testFactor_pos d hJ hq r
  unfold allFactor; positivity

/-- This is a count for each supported hole configuration. The origin
set can include all lattice sites, with no alignment restriction. -/
theorem Grid.all_origins (D : Grid d L q) (hj : blockSide q (k+r) ∣ L)
    (hJ : 0 < J) (hb : 0 < b) (hb' : b ≤ 1/8) (hm : enoughInside d b q k r)
    (hε : 0 < ε) {st : PlanState d L} {X : Finset (Sites d L)}
    (hcl : st.IsClosed q M k b) (hfit : D.stateFits J b k st X) :
    ((middleSites d J b ε (blockSide q (k+r)) X).card : ℝ) ≤
      allFactor d J q r * Scale.length (width d J q) k /
        (ε * levelGap b k) * D.pay J st.u X := by
  classical
  let N := blockSide q (k+r)
  let S := middleSites d J b ε N X
  let T := corners d L N
  let Q := cubes3 d L q (k+r)
  let F := fun p => S ∩ cube N p
  let B := testFactor d J q r * Scale.length (width d J q) k / (ε * levelGap b k)
  have hs : 0 < width d J q := div_pos (Nat.cast_pos.mpr D.positive) (polaronR_pos d (by positivity))
  have hB : 0 < B := div_pos (mul_pos (testFactor_pos d hJ D.positive r)
    (Scale.length_pos hs k)) (mul_pos hε (levelGap_pos hb k))
  have hsub : S ⊆ T.biUnion F := fun z hz =>
    Finset.mem_biUnion.mpr ⟨cornerOf d L N z,cornerOf_mem_corners N z,
      Finset.mem_inter.mpr ⟨hz,mem_cube_cornerOf hj z⟩⟩
  have hS := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcast : (S.card:ℝ) ≤ ∑ p ∈ T, ((F p).card:ℝ) := by exact_mod_cast hS
  refine hcast.trans ?_
  calc
    _ ≤ ∑ p ∈ T, (q:ℝ)^d.toNat * B * D.payOn J st.u X (Q p) := by
      refine Finset.sum_le_sum fun p hp => ?_
      rcases (F p).eq_empty_or_nonempty with he|⟨z,hz⟩
      · rw [he, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (by positivity) (D.payOn_nonneg hJ _ _ _)
      obtain ⟨hzS,hzp⟩ := Finset.mem_inter.mp hz
      have hmid := (Finset.mem_filter.mp hzS).2
      have hh := D.test_price hj hJ hb hb' hm hε hcl hfit hp hzp hmid
      have hn : (F p).card ≤ N ^ d.toNat :=
        (Finset.card_le_card Finset.inter_subset_right).trans
          (Whitney.cube_card (Nat.le_of_dvd (NeZero.pos L) hj) p).le
      refine (Nat.cast_le (α := ℝ) |>.mpr hn).trans ?_
      unfold N blockSide
      push_cast
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ (q:ℝ)^d.toNat * B * ((3:ℝ)^d.toNat * D.pay J st.u X) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (D.sum_payOn_cubes3 hJ hj st.u X) (by positivity)
    _ = _ := by unfold B allFactor; ring

end WeakExchange
