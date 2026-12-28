-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TestCounts
import Mathlib

/-! # Quantitative payment for an intermediate translated test cube -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

def relativeFactor (d : Dim) (r : ℕ) : ℝ :=
  3^d.toNat * (3:ℝ)^(d.toNat+1) * ((4:ℝ)^r)^d.toNat

lemma relativeFactor_pos (d : Dim) (r : ℕ) : 0 < relativeFactor d r := by
  unfold relativeFactor
  positivity

variable {d : Dim} {L q k r M : ℕ} [NeZero L] {J b ε : ℝ}

/-- The slack due to the test cube being larger than the top read
costs a fixed factor, independent of k. -/
lemma rich_times_gap {F G P γ : ℝ} (hf : 0 ≤ F)
    (hg : γ * ((4:ℝ)^k)^d.toNat ≤ G)
    (hFG : F * G ≤ (3:ℝ)^d.toNat * ((3 * 4^(k+r):ℕ):ℝ)^(d.toNat+1) * P) :
    γ * F ≤ relativeFactor d r * (4:ℝ)^(k+r) * P := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((4:ℝ)^k)^d.toNat by positivity)
  calc
    _ = F * (γ * ((4:ℝ)^k)^d.toNat) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hg hf).trans (hFG.trans (le_of_eq (by
      unfold relativeFactor
      push_cast
      rw [pow_succ, mul_pow, pow_add (4:ℝ) k r, mul_pow]
      ring)))

/-- Coefficient for the estimate at a fixed exchange. No exponent in
it depends on the number of reads. -/
def testFactor (d : Dim) (J : ℝ) (q r : ℕ) :=
  let s := width d J q
  (relativeFactor d r + (1 + s^d.toNat)) * (q:ℝ)^d.toNat * 4^r /
    (rhoStarConst d * s^d.toNat * s)

lemma testFactor_pos (d : Dim) {J : ℝ} (hJ : 0 < J) {q : ℕ} (hq : 0 < q) (r : ℕ) :
    0 < testFactor d J q r := by
  have := Sec1.rhoStarConst_pos d
  have hR := polaronR_pos d (show 0 < 4/J by positivity)
  have hc := relativeFactor_pos d r
  unfold testFactor width
  dsimp
  positivity

def hardMiddle (d : Dim) (J b ε : ℝ) (N : ℕ) (z : Sites d L)
    (X : Finset (Sites d L)) : Prop :=
  let H := rhoStarConst d * width d J N ^ d.toNat
  ε * H ≤ ((X ∩ cube N z).card:ℝ) ∧ ((X ∩ cube N z).card:ℝ) ≤ (1-8*b) * H

def enoughInside (d : Dim) (b : ℝ) (q k r : ℕ) : Prop :=
  let N := blockSide q (k+r)
  (1-4*b) * (N:ℝ)^d.toNat ≤ ((N - 4*blockSide q k:ℕ):ℝ)^d.toNat

theorem Grid.test_price (D : Grid d L q) (hj : blockSide q (k+r) ∣ L)
    (hJ : 0 < J) (hb : 0 < b) (hb' : b ≤ 1/8) (hm : enoughInside d b q k r)
    (hε : 0 < ε) {st : PlanState d L} {X : Finset (Sites d L)}
    (hcl : st.IsClosed q M k b) (hfit : D.stateFits J b k st X)
    {z p : Sites d L} (hp : p ∈ corners d L (blockSide q (k+r)))
    (hz : z ∈ cube (blockSide q (k+r)) p)
    (hmid : hardMiddle d J b ε (blockSide q (k+r)) z X) :
    ((4:ℝ)^(k+r))^d.toNat ≤ testFactor d J q r * Scale.length (width d J q) k /
      (ε * levelGap b k) * D.payOn J st.u X (cubes3 d L q (k+r) p) := by
  let A := cubes3 d L q (k+r) p
  let F := ((A.filter fun a => (st.u a).rich).card:ℝ)
  let P := D.payOn J st.u X A
  let γ := levelGap b k
  let s := width d J q
  let B := (4:ℝ)^(k+r)
  let ρ := rhoStarConst d
  have hk : blockSide q k ∣ L := (blockSide_dvd_of_le q (Nat.le_add_right k r)).trans hj
  have hn := D.test_nonfull hk hj hJ hb hb' hm hcl hfit hp hz hmid.2
  have hF : γ * F ≤ relativeFactor d r * B * P :=
    rich_times_gap (Nat.cast_nonneg _) hn (D.cubes3_isoperimetric hJ hj hp st.u X)
  have hγ : 0 < γ := levelGap_pos hb k
  have hγ' : γ ≤ B :=
    (levelGap_le_one hb.le (by linarith) k).trans (one_le_pow₀ (by norm_num))
  have hP : 0 ≤ P := D.payOn_nonneg hJ _ _ _
  have hρ : 0 < ρ := Sec1.rhoStarConst_pos d
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr D.positive) (polaronR_pos d (by positivity))
  have hlow := hmid.1.trans (D.test_nonvoid hj hJ hfit.1 hp hz)
  rw [width_blockSide, Scale.length] at hlow
  have htotal : ε * γ * (ρ * s^d.toNat) * B^d.toNat ≤
      ((relativeFactor d r + (1 + s^d.toNat)) * (q:ℝ)^d.toNat * B) * P := by
    calc
      _ = γ * (ε * (ρ * (s * B)^d.toNat)) := by rw [mul_pow]; ring
      _ ≤ γ * ((F + (1 + s^d.toNat) * P) * (q:ℝ)^d.toNat) :=
        mul_le_mul_of_nonneg_left hlow hγ.le
      _ = (γ * F + γ * ((1 + s^d.toNat) * P)) * (q:ℝ)^d.toNat := by ring
      _ ≤ (relativeFactor d r * B * P + B * ((1 + s^d.toNat) * P)) * (q:ℝ)^d.toNat :=
        mul_le_mul_of_nonneg_right (add_le_add hF (mul_le_mul_of_nonneg_right hγ'
          (by positivity))) (by positivity)
      _ = _ := by ring
  refine le_trans ((le_div_iff₀ (show 0 < ε * γ * (ρ * s^d.toNat) by positivity)).mpr
    ((mul_comm _ _).le.trans htotal)) (le_of_eq ?_)
  change ((relativeFactor d r + (1 + s^d.toNat)) * (q:ℝ)^d.toNat * B) * P /
      (ε * γ * (ρ * s^d.toNat)) =
    ((relativeFactor d r + (1 + s^d.toNat)) * (q:ℝ)^d.toNat * 4^r / (ρ * s^d.toNat * s)) *
      (s * 4^k) / (ε * γ) * P
  rw [show B = 4^k * 4^r from pow_add _ _ _]
  field_simp

end WeakExchange
