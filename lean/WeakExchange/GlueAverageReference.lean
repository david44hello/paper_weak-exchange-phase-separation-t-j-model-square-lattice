-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageScales
import Mathlib

/-! # Hole count and kinetic cost of the translated canonical reference -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

variable {d : Dim} {L : ℕ} [NeZero L] {R w J m b ε : ℝ}

def count (d : Dim) (J b : ℝ) (L : ℕ) :=
  ⌊cutoff d J (8*b) * (torusSites d L : ℝ)⌋₊

lemma count_eq (hJ : 0 < J) (hr : R = polaronR d (4/J)) (b : ℝ) (L : ℕ) [NeZero L] :
    count d J b L =
      ⌊(1-8*b) * rhoStarConst d * vol d R (Finset.univ : Region d L)⌋₊ := by
  have hr' : 0 < R := hr.symm ▸ polaronR_pos d (by positivity)
  have hd : d.toReal = (d.toNat:ℝ) := by cases d <;> norm_num [Dim.toNat,Dim.toReal]
  have he : J ^ densExp d = (R ^ d.toNat)⁻¹ := by
    rw [← length_vol d hJ, ← hr, hd, Real.rpow_neg hr'.le, Real.rpow_natCast]
  unfold count cutoff
  rw [show J ^ (d.toReal / (d.toReal + 2)) = _ from he, vol_univ]
  congr 1
  ring

lemma singlets_bound (hL : 4 ≤ L) {g : Wave d L} (hn : nsq g = 1) :
    singlets d Finset.univ g ≤ d.toReal * (Finset.univ : Region d L).card := by
  have h := internal_count d hL Finset.univ
  have hb : boundary d L Finset.univ = ∅ := by simp [boundary]
  rw [hb,Finset.card_empty,Nat.cast_zero,add_zero] at h
  have hs := Finset.sum_le_sum (s := bonds d L Finset.univ) fun e _ =>
    CubeTrial.qf_singletMat_le e.1 e.2 g
  rw [Finset.sum_const,nsmul_eq_mul,hn,mul_one,h] at hs
  unfold singlets
  linarith only [hs]

/-- No density-of-states estimate is needed here since the reference sector
is fixed before the translation. Its occupation differs from the specified
scaled density times volume by less than one hole. -/
theorem translated_budget (hL : 4 ≤ L) (hJ : 0 < J) (hr : R = polaronR d (4/J))
    (hb : 0 < b) (hb' : b < 1/8) (hμ : R^2*m ≤ kappaConst d + 1)
    {g : Wave d L} (hg : sector d L (count d J b L) g) (hn : nsq g = 1)
    (hp : -1 ≤ pL d J m L) (hε : ε ≤ 1)
    (he : surfaceEnergy d R (R^2*m) Finset.univ g ≤
      (-pL d J m L + ε) * vol d R (Finset.univ : Region d L))
    (t : Sites d L) :
    let V := vol d R (Finset.univ : Region d L)
    let n := occupation d Finset.univ (shift t g)
    (1-8*b)*rhoStarConst d*V - 1 < n ∧ n ≤ (1-8*b)*rhoStarConst d*V ∧
      R^2 * kinetic d Finset.univ (shift t g) + n ≤ (4 + kappaConst d + d.toReal)*V := by
  intro V n
  have hr' : 0 < R := hr.symm ▸ polaronR_pos d (by positivity)
  have hv : 0 < V := volume_pos d L hr'
  have hnt := (shift_nsq t g).trans hn
  have hn' : n = (count d J b L:ℝ) := by
    unfold n
    rw [occupation_univ (shift_sector hg t), hnt,mul_one]
  have hn0 : 0 ≤ n := by rw [hn']; positivity
  have hn₁ : n ≤ (1-8*b)*rhoStarConst d*V := by
    rw [hn',count_eq hJ hr]
    exact Nat.floor_le (mul_nonneg
      (mul_nonneg (by linarith) (Sec1.rhoStarConst_pos d).le) hv.le)
  refine ⟨?_,hn₁,?_⟩
  · rw [hn',count_eq hJ hr,sub_lt_iff_lt_add]
    exact Nat.lt_floor_add_one _
  have hnV : n ≤ V := hn₁.trans (mul_le_of_le_one_left hv.le
    ((mul_le_of_le_one_left (Sec1.rhoStarConst_pos d).le (by linarith)).trans
      (Sec1.rhoStar_lt_one d).le))
  have hμn := (mul_le_mul_of_nonneg_right hμ hn0).trans
    (mul_le_mul_of_nonneg_left hnV (by linarith [Sec1.kappaConst_pos d]))
  have hx : singlets d Finset.univ (shift t g) / R^d.toNat ≤ d.toReal * V :=
    (div_le_div_of_nonneg_right (singlets_bound hL hnt) (by positivity)).trans_eq
      (mul_div_assoc _ _ _)
  have he' := (shift_energy hL R (R^2*m) g t).trans_le (he.trans
    (mul_le_mul_of_nonneg_right (show -pL d J m L + ε ≤ 2 by linarith) hv.le))
  have hbdy : boundary d L Finset.univ = ∅ := by simp [boundary]
  rw [surface_local_eq d hL,hbdy,Finset.card_empty,Nat.cast_zero,mul_zero,zero_mul,
    zero_div,sub_zero,localGrand,hnt,mul_one,mul_div_assoc] at he'
  have hbg := mul_nonneg (Sec1.exchangeDensity_pos d).le hv.le
  unfold n V vol at *
  linarith only [he',hμn,hx,hbg,hnV]

end WeakExchange.GlueAverage
