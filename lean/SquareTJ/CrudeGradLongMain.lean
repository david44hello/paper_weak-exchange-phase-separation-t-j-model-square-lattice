-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradLongFinal
import Mathlib

/-!
# Lemma 5.3 from Lemma 5.2 in the mean over the partition (`CrudeGradLongMain`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

/-- **Lemma 5.3 from `LongMean`.** -/
theorem gradBound_of_longMean (hlong : LongMean) : GradBound := by
  obtain ⟨C₃, Cf, hC₃, hCf, l₀, hl₀1, hfar⟩ := layer_mean_long hlong
  have hC₃0 : 0 < C₃ := by linarith
  refine ⟨1 / (1280 * C₃), by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  intro ς hς hςle
  have hςC : 1280 * C₃ * ς ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hςle; linarith
  have hς1 : 1280 * ς ≤ 1 := by nlinarith
  set C₄ : ℝ := 2 * C₃ / ς with hC₄
  have hC₄0 : 0 ≤ C₄ := by positivity
  obtain ⟨Cn, hCn, hnear⟩ := near_mean hς (by linarith) hC₄0
  refine ⟨2 * (Cn + 8 * Cf + 3 * Cf / ς), by positivity, ?_⟩
  intro ζ hζ hζ1
  refine ⟨fun R => |gradErr R|, fun R => abs_nonneg _, ?_, ?_⟩
  · simpa using tendsto_gradErr.abs
  filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_ge_atTop (1 / ζ),
    small_cell_le (pathRadius C₄ + Crude.sigmaRadius .d2), small_cell_le (pathRadius C₄),
    small_cell_le (2 * pathRadius C₄ / ζ), small_cell_le 1000,
    (tendsto_natCast_atTop_iff.mp tendsto_smallCellSide).eventually_ge_atTop (max l₀ 5)]
    with R hR hRζ e1 e2 e3 e4 e6
  intro q kc hq hqR hkc1 hkc2 L p _ _ hqL hkc hp S_O hS Q hQ f
  have hR0 : 0 < R := by linarith
  set l := smallCellSide2D R with hl
  have hl₀ : l₀ ≤ l := (le_max_left _ _).trans e6
  have hl5 : 5 ≤ l := (le_max_right _ _).trans e6
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
  have hq0' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqR' : 100 * R ≤ q := by
    rw [le_div_iff₀ hR0] at hqR
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hR0.le) hqR
    rw [le_inv_comm₀ (by norm_num) hζ]
    linarith
  have hlq : 1000 * l ≤ q := by
    have : ((1000 * l : ℕ) : ℝ) ≤ q := by push_cast; linarith
    exact_mod_cast this
  have hp2l : 2 * l ≤ L := by
    have := Nat.le_of_dvd (NeZero.pos L) hqL
    omega
  have hT : 1 ≤ 4 * ζ * R := by
    rw [div_le_iff₀ hζ] at hRζ
    linarith
  have hTR : 4 * ζ * R ≤ R / 25 := by nlinarith
  have hkcl : ς * (pathRadius C₄ * l) ≤ ((2 ^ kc : ℕ) : ℝ) := by
    refine le_trans ?_ hkc1
    have : pathRadius C₄ * l ≤ ζ * R / 2 := by
      have h := mul_le_mul_of_nonneg_left e3 hζ.le
      have h' : ζ * (2 * pathRadius C₄ / ζ * (l : ℝ)) = 2 * (pathRadius C₄ * l) := by field_simp
      rw [h'] at h
      linarith
    calc ς * (pathRadius C₄ * l) ≤ ς * (ζ * R / 2) := mul_le_mul_of_nonneg_left this hς.le
      _ = _ := by ring
  set k := kinetic .d2 (Absorb.fiveCube .d2 L q Q) f with hk
  set n := occupation .d2 (Absorb.fiveCube .d2 L q Q) f with hn
  have hk0 : 0 ≤ k := Crude.kinetic_nonneg ..
  have hn0 : 0 ≤ n := Crude.occupation_nonneg ..
  have hnR : 0 ≤ n / R ^ 2 := by positivity
  have hκ0 : 0 ≤ k + n / R ^ 2 := by linarith
  have hΛ : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  set π := section8JointLaw2D (L := L) hq p l
  let J : Draw L q p l → Region .d2 L := surf p l (S_O.biUnion (cube q))
  have hN := hnear R q l p kc L hq hR hl5 hlq (by linarith) e2 hkcl hqL hkc hp S_O hS Q hQ f
  let D := layerSet C₄ l (4 * ζ * R)
  have hF (j : ℕ) (hj : j ∈ D) := hfar R ς ((2 ^ j : ℕ) : ℝ) q l p kc L hq hR0 (by linarith) hl₀
    hς hςC
    (by
      have h := mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hj).2 hς.le
      have h' : ς * (C₄ * l / 2) = C₃ * l := by rw [hC₄]; field_simp
      rwa [h'] at h)
    (by
      have h := mul_le_mul_of_nonneg_left (layerSet_le hT hj) hς.le
      linarith) hlq
    (by
      have h := layerSet_le hT hj
      linarith) hqL hkc hp S_O hS Q hQ f
  -- the sum over the layers
  have hsumF : ∑ j ∈ D, π.mean (fun s => ∑ e ∈ layerBonds (J s) (cube q Q) ((2 ^ j : ℕ) : ℝ),
      gradAt s.2 (J s) ς kc f e.1 e.2) ≤
      Cf / q * (8 * (ζ * R) * (k + n / R ^ 2) + 3 * Real.log R *
          ((l : ℝ) ^ ((1 : ℝ) / 10) * (l : ℝ) ^ 2 / ς * (k + n / R ^ 2)) +
        8 * (ζ * R) / (l : ℝ) ^ 5 * n + 3 * Real.log R * (1 / (ς * (l : ℝ) ^ 3) * n)) :=
    layers_sum hT (by linarith) hR hCf.le hq0' hκ0 hn0 (by positivity) (by positivity)
      (by positivity) _ hF
  -- one draw
  have hpt (s : Draw L q p l) := gradSum_split hp hp2l
    (surf_adapted hp hp2l (S_O.biUnion (cube q)) (shiftSite s.1) s.2) hkc (ς := ς)
    (by linarith : 0 ≤ 4 * ζ * R) C₄ (cube q Q) f
  have hmean : π.mean (fun s => gradSum ς ζ R kc s.2 (J s) (cube q Q) f) ≤
      Cn / q * ((l : ℝ) ^ 2 * Real.log R * (k + n / R ^ 2) + Real.log R / (l : ℝ) ^ 3 * n) +
      ∑ j ∈ D, π.mean (fun s => ∑ e ∈ layerBonds (J s) (cube q Q) ((2 ^ j : ℕ) : ℝ),
        gradAt s.2 (J s) ς kc f e.1 e.2) := by
    refine (π.mean_le fun s _ => hpt s).trans ?_
    rw [π.mean_add, π.mean_sum]
    refine add_le_add (hN.trans ?_) le_rfl
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hl2 : (l : ℝ) ^ 2 ≤ (l : ℝ) ^ ((1 : ℝ) / 10) * (l : ℝ) ^ 2 :=
    le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hl1 (by norm_num))
  have harith := final_arith (Cn := Cn) (Cf := Cf) (ς := ς) (ζ := ζ) (R := R) (q := q)
    (lam := (l : ℝ) ^ ((1 : ℝ) / 10) * (l : ℝ) ^ 2) (l3 := (l : ℝ) ^ 3) (l6 := (l : ℝ) ^ 5)
    (Λ := Real.log R) (k := k + n / R ^ 2) (n := n) hCn.le hCf.le hς hζ (by linarith) hR0 hq0' hΛ
    (by positivity) (by positivity) (by positivity) hκ0 hn0 hl2 hsumF
  refine hmean.trans (harith.trans ?_)
  have hc : 0 ≤ (Cn + 8 * Cf + 3 * Cf / ς) / ((q : ℝ) / R) := by positivity
  have h1 : ζ + gradErr R ≤ ζ + |gradErr R| := add_le_add le_rfl (le_abs_self (gradErr R))
  have h2 : 0 ≤ ζ + |gradErr R| := add_nonneg hζ.le (abs_nonneg _)
  calc _ ≤ (Cn + 8 * Cf + 3 * Cf / ς) / ((q : ℝ) / R) * (ζ + |gradErr R|) *
        (2 * (k + n / R ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hc) (by linarith) (by linarith)
          (mul_nonneg hc h2)
    _ = _ := by ring

end SquareTJ.CrudeGrad

#print axioms SquareTJ.CrudeGrad.gradBound_of_longMean
