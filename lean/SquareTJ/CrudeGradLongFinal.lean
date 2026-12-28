-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradLongMean
public import SquareTJ.CrudeGradMain
import Mathlib

/-!
# One layer in the mean, from `LongMean` (`CrudeGradLongFinal`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

variable {L : ℕ} [NeZero L] {p l : ℕ} [NeZero p]

lemma meanDiff_symm (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (x y : Sites .d2 L) :
    meanDiff p l χ f x y = meanDiff p l χ f y x := by
  unfold meanDiff
  simp only [cutDiff_symm _ χ f x y]

lemma long_arith {M q ς ρ l t K N κ n m C : ℝ} (hM : 0 < M) (hq : 0 < q) (hς : 0 < ς)
    (hC : 0 ≤ C) (hρ : ς * M ≤ ρ) (hρ2 : ρ ≤ 17 * (ς * M)) (hl : 0 < l) (ht : 0 ≤ t)
    (hK : K ≤ 16 * κ) (hN : N ≤ n) (hκ : 0 ≤ κ) (hn : 0 ≤ n) (hm : m ≤ 5 * M) (hm0 : 0 ≤ m)
    (hK0 : 0 ≤ K) (hN0 : 0 ≤ N) :
    24 * m / q * (4 * (16384 / (ς * M / 8) ^ 6) * (1296 * ρ ^ 4 * (C * (25 * ρ ^ 2) *
      ((1 + t * l ^ 2 / ρ) * K + (1 / (ρ * l ^ 3) + 1 / l ^ 5) * N)))) ≤
      24 * 5 * 4 * 16384 * 1296 * 25 * 136 ^ 6 * 16 * C / q *
        (M * κ + t * l ^ 2 / ς * κ + M / l ^ 5 * n + 1 / (ς * l ^ 3) * n) := by
  have hu : 0 < ς * M := by positivity
  have hρ0 : 0 < ρ := by linarith
  have hratio : ρ ^ 6 / (ς * M / 8) ^ 6 ≤ 136 ^ 6 := by
    rw [← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 6
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hMρ : M / ρ ≤ 1 / ς := by
    rw [div_le_div_iff₀ hρ0 hς]; linarith
  set B := (1 + t * l ^ 2 / ρ) * K + (1 / (ρ * l ^ 3) + 1 / l ^ 5) * N with hB
  have hB0 : 0 ≤ B := by positivity
  have hMB : M * B ≤ 16 * (M * κ + t * l ^ 2 / ς * κ + M / l ^ 5 * n + 1 / (ς * l ^ 3) * n) := by
    have g1 : M * K ≤ M * (16 * κ) := mul_le_mul_of_nonneg_left hK hM.le
    have g2 : M / ρ * (t * l ^ 2 * K) ≤ 1 / ς * (t * l ^ 2 * (16 * κ)) := by gcongr
    have g3 : M / ρ * (1 / l ^ 3 * N) ≤ 1 / ς * (1 / l ^ 3 * n) := by gcongr
    have g4 : M / l ^ 5 * N ≤ M / l ^ 5 * n := mul_le_mul_of_nonneg_left hN (by positivity)
    have e : M * B = M * K + M / ρ * (t * l ^ 2 * K) + M / ρ * (1 / l ^ 3 * N) + M / l ^ 5 * N := by
      rw [hB]; field_simp; ring
    have e2 : 1 / ς * (t * l ^ 2 * (16 * κ)) = 16 * (t * l ^ 2 / ς * κ) := by ring
    have e3 : 1 / ς * (1 / l ^ 3 * n) = 1 / (ς * l ^ 3) * n := by field_simp
    have p1 : 0 ≤ M / l ^ 5 * n := by positivity
    have p2 : 0 ≤ 1 / (ς * l ^ 3) * n := by positivity
    rw [e]
    rw [e2] at g2
    rw [e3] at g3
    linarith
  have hK2 : 0 ≤ 24 * 4 * 16384 * 1296 * 25 * C / q * (ρ ^ 6 / (ς * M / 8) ^ 6) := by positivity
  calc _ = 24 * 4 * 16384 * 1296 * 25 * C / q * (ρ ^ 6 / (ς * M / 8) ^ 6) * (m * B) := by ring
    _ ≤ 24 * 4 * 16384 * 1296 * 25 * C / q * (ρ ^ 6 / (ς * M / 8) ^ 6) * (5 * M * B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hB0) hK2
    _ ≤ 24 * 4 * 16384 * 1296 * 25 * C / q * 136 ^ 6 * (5 * M * B) := by gcongr
    _ = 24 * 5 * 4 * 16384 * 1296 * 25 * 136 ^ 6 * C / q * (M * B) := by ring
    _ ≤ 24 * 5 * 4 * 16384 * 1296 * 25 * 136 ^ 6 * C / q *
        (16 * (M * κ + t * l ^ 2 / ς * κ + M / l ^ 5 * n + 1 / (ς * l ^ 3) * n)) := by gcongr
    _ = _ := by ring

/-- The kinetic energies on the right side of `LongMean` for the cut-off of a cube. -/
lemma cut_kinetic {q : ℕ} (hq : 4 ≤ q) (hqL : q ∣ L) {Q : Sites .d2 L}
    (hQ : Q ∈ corners .d2 L q) (f : Wave .d2 L) {r R : ℝ} (hr : 4 * r ≤ q) (hR : 0 < R)
    (hRq : R ≤ q) :
    (∑ e ∈ bonds .d2 L Finset.univ, Absorb.weightedOrdCost (stdSign _) (chiHatQ q Q) e.1 e.2 f) +
        kinetic .d2 (thicken .d2 r (Finset.univ.filter fun x => chiHatQ q Q x ≠ 0)) f ≤
      16 * (kinetic .d2 (Absorb.fiveCube .d2 L q Q) f +
        occupation .d2 (Absorb.fiveCube .d2 L q Q) f / R ^ 2) := by
  have hk0 := Crude.kinetic_nonneg .d2 (Absorb.fiveCube .d2 L q Q) f
  have hn0 := Crude.occupation_nonneg .d2 (Absorb.fiveCube .d2 L q Q) f
  have h1 := weighted_kinetic_le hq hqL hQ f
  have h2 := Crude.kinetic_mono (thicken_supp_subset (by omega) hqL hQ hr) f
  have h3 : 16 / (q : ℝ) ^ 2 * occupation .d2 (Absorb.fiveCube .d2 L q Q) f ≤
      16 * (occupation .d2 (Absorb.fiveCube .d2 L q Q) f / R ^ 2) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact div_le_div_of_nonneg_left hn0 (by positivity) (pow_le_pow_left₀ hR.le hRq 2)
  linarith

set_option maxHeartbeats 800000 in
/-- **One dyadic layer in the mean**, from `LongMean`. The number of holes occurs also in the
kinetic term, divided by `R²`. This is the price of the cut-off. -/
theorem layer_mean_long (h : LongMean) : ∃ C₃ C : ℝ, 1 ≤ C₃ ∧ 0 < C ∧ ∃ l₀ : ℕ, 1 ≤ l₀ ∧
    ∀ (R ς M : ℝ) (q l p kc L : ℕ) [NeZero L] [NeZero p] (hq : 2 ≤ q), 0 < R → R ≤ q → l₀ ≤ l →
      0 < ς → 1280 * C₃ * ς ≤ 1 → C₃ * l ≤ ς * M → ς * M ≤ 8 * ((2 ^ kc : ℕ) : ℝ) →
      1000 * l ≤ q → 40 * M + 8 ≤ q → q ∣ L → 2 ^ kc ∣ L → CellParams L p l →
      ∀ S_O : Finset (Sites .d2 L), S_O ⊆ corners .d2 L q →
      ∀ Q ∈ corners .d2 L q, ∀ f : Wave .d2 L,
        let κ := kinetic .d2 (Absorb.fiveCube .d2 L q Q) f +
          occupation .d2 (Absorb.fiveCube .d2 L q Q) f / R ^ 2
        (section8JointLaw2D hq p l).mean (fun s =>
          ∑ e ∈ layerBonds (surf p l (S_O.biUnion (cube q)) s) (cube q Q) M,
            gradAt s.2 (surf p l (S_O.biUnion (cube q)) s) ς kc f e.1 e.2) ≤
          C / q * (M * κ + (l : ℝ) ^ ((1 : ℝ) / 10) * (l : ℝ) ^ 2 / ς * κ +
            M / (l : ℝ) ^ 5 * occupation .d2 (Absorb.fiveCube .d2 L q Q) f +
            1 / (ς * (l : ℝ) ^ 3) * occupation .d2 (Absorb.fiveCube .d2 L q Q) f) := by
  obtain ⟨C₃, C, hC₃, hC, l₀, h⟩ := h
  refine ⟨C₃, 24 * 5 * 4 * 16384 * 1296 * 25 * 136 ^ 6 * 16 * C, hC₃, by positivity, max l₀ 1,
    le_max_right _ _, ?_⟩
  intro R ς M q l p kc L _ _ hq hR0 hRq hl₀ hς hςC hlM hMkc hlq hMq hqL hkc hp S_O hS Q hQ f κ
  have hl1 : 1 ≤ l := (le_max_right _ _).trans hl₀
  have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hq0 : 0 < q := by omega
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqL' : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hqL
  have hqL'' : (q : ℝ) ≤ L := by exact_mod_cast hqL'
  have hς1 : 1280 * ς ≤ 1 := by nlinarith
  have hlM' : (l : ℝ) ≤ ς * M := by nlinarith
  have hu1 : 1 ≤ ς * M := hl1'.trans hlM'
  have hM0 : 0 < M := by
    by_contra h0
    push Not at h0
    nlinarith
  have huM : 1280 * C₃ * (ς * M) ≤ M := by
    calc 1280 * C₃ * (ς * M) = 1280 * C₃ * ς * M := by ring
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right hςC hM0.le
      _ = M := one_mul M
  set χ := chiHatQ (L := L) q Q
  set ρ := layerStep ς M with hρ
  have hρ1 : 16 * (ς * M) ≤ ρ := Nat.le_ceil _
  have hρ2 : (ρ : ℝ) ≤ 17 * (ς * M) := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 16 * (ς * M))).le
    change ((⌈16 * (ς * M)⌉₊ : ℕ) : ℝ) ≤ _
    linarith
  have hρ0 : 1 ≤ ρ := by
    have : (1 : ℝ) ≤ ρ := by linarith
    exact_mod_cast this
  have hρ0' : (0 : ℝ) < ρ := by linarith
  set m := ⌈4 * M⌉₊
  have hm2 : (m : ℝ) ≤ 4 * M + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hm1 : 1 ≤ m := Nat.ceil_pos.mpr (by positivity)
  have hmq : 8 * m ≤ q := by
    have : ((8 * m : ℕ) : ℝ) ≤ q := by push_cast; linarith
    exact_mod_cast this
  set Kχ := (∑ e ∈ bonds .d2 L Finset.univ, Absorb.weightedOrdCost (stdSign _) χ e.1 e.2 f) +
    kinetic .d2 (thicken .d2 (C₃ * l) (Finset.univ.filter fun x => χ x ≠ 0)) f with hKχ
  set Nχ := Absorb.weightedOccupation χ f with hNχ
  have hK0 : 0 ≤ Kχ := add_nonneg
    (Finset.sum_nonneg fun e _ => Absorb.weightedOrdCost_nonneg _ _ _ _ f)
    (Crude.kinetic_nonneg ..)
  have hN0 : 0 ≤ Nχ := Absorb.weightedOccupation_nonneg _ f
  set t : ℝ := (l : ℝ) ^ ((1 : ℝ) / 10)
  have ht : 0 ≤ t := by positivity
  have hl0 : (0 : ℝ) < l := by linarith
  set B := (1 + t * (l : ℝ) ^ 2 / ρ) * Kχ + (1 / ((ρ : ℝ) * (l : ℝ) ^ 3) + 1 / (l : ℝ) ^ 5) * Nχ
    with hB
  have hB0 : 0 ≤ B := by positivity
  set G : ℝ := C * (25 * (ρ : ℝ) ^ 2) * B with hG
  have hsteps : ∀ n : ℕ, ρ ≤ n → n ≤ 5 * ρ → ∀ (a : Fin Dim.d2.toNat) (v : Sites .d2 L),
      torusMaxDist 0 v ≤ ρ →
      ∑ x ∈ Finset.univ, meanDiff p l χ f (x + v + axis a n) (x + v) ≤ G := by
    intro n hn1 hn2 a v _
    have hn1' : (ρ : ℝ) ≤ n := by exact_mod_cast hn1
    have hn2' : (n : ℝ) ≤ 5 * ρ := by exact_mod_cast hn2
    have hshift : ∑ x, meanDiff p l χ f (x + v + axis a n) (x + v) =
        ∑ z, meanDiff p l χ f (z + axis a n) z :=
      Equiv.sum_comp (Equiv.addRight v) fun z => meanDiff p l χ f (z + axis a n) z
    have hmean : ∑ z, meanDiff p l χ f (z + axis a n) z =
        (uniformLaw (PartDraw .d2 L p l)).mean fun P => ∑ z, cutDiff P χ f (z + axis a n) z :=
      (Law.mean_sum _ Finset.univ fun z P => cutDiff P χ f (z + axis a n) z).symm
    have hCn : C₃ * n ≤ L := by
      have : C₃ * n ≤ C₃ * (85 * (ς * M)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    rw [hshift, hmean]
    refine (h l n p L ((le_max_left _ _).trans hl₀) (by linarith) hCn hp χ
      (chiHatQ_mem_Icc q Q) f a).trans ?_
    have hsq : (n : ℝ) ^ 2 ≤ 25 * (ρ : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg n) hn2' 2
      linarith [mul_pow 5 (ρ : ℝ) 2]
    have hn0 : (0 : ℝ) < n := by linarith
    refine mul_le_mul (mul_le_mul_of_nonneg_left hsq hC.le) ?_ (by positivity) (by positivity)
    rw [hB]
    gcongr
  have hbox := box_sum Finset.univ hρ0 (meanDiff_four (p := p) (l := l) χ f)
    (meanDiff_symm (p := p) (l := l) χ f) (by positivity : 0 ≤ G) hsteps
  have hsep := separate_mean hq hqL hm1 hmq
    (fun P x => 4 * (16384 / (ς * M / 8) ^ 6) * boxSum (cutDiff P χ f) ρ x)
    (fun P x => mul_nonneg (by positivity) (boxSum_nonneg (cutDiff_nonneg P χ f) ρ x)) _
    (fun s => layer_event hq0 hς hς1 hlM' hMkc hMq hqL hkc hp (by omega) hS hQ f s)
  refine hsep.trans ?_
  simp only [Law.mean_scale, mean_boxSum, ← Finset.mul_sum]
  have hk0 := Crude.kinetic_nonneg .d2 (Absorb.fiveCube .d2 L q Q) f
  have hn0 := Crude.occupation_nonneg .d2 (Absorb.fiveCube .d2 L q Q) f
  have hςMM : ς * M ≤ M := by nlinarith
  have hKκ : Kχ ≤ 16 * κ := cut_kinetic (by omega) hqL hQ f (by linarith) hR0 hRq
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbox (by positivity))
    (by positivity)) ?_
  have hM1 : 1 ≤ M := by nlinarith
  exact long_arith hM0 hq0' hς hC.le (by linarith) hρ2 hl0 ht hKκ
    (weighted_occupation_le hq0 hqL hQ f) (by positivity) hn0 (by linarith) (by positivity) hK0 hN0

end SquareTJ.CrudeGrad
