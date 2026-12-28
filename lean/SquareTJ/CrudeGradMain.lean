-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradFarMean
public import SquareTJ.Crude55Scales
import Mathlib

/-!
# Lemma 5.3 from Lemma 5.2 (`CrudeGradMain`)

`gradBound_of_long`: the statement `GradBound` of Crude55Defs follows from `LongBound`, which is a
statement about one draw, one distance and one state.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

/-! ### The error of the small cells -/

/-- The error in front of the kinetic energy and of the number of holes. -/
def gradErr (R : ℝ) : ℝ :=
  let l : ℝ := smallCellSide2D R
  l ^ ((1 : ℝ) / 10) * l ^ 2 * Real.log R / R + (R ^ 2 / l ^ 5 + R * Real.log R / l ^ 3)

lemma tendsto_gradErr : Tendsto gradErr atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => R ^ (-(9 / 200 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h2 : Tendsto (fun R : ℝ => R ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h3 : Tendsto (fun R : ℝ => R ^ (-(17 / 50 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h4 : Tendsto (fun R : ℝ => 800 * R ^ (-(9 / 200 : ℝ)) + (R ^ (-(1 / 4 : ℝ)) +
      100 * R ^ (-(17 / 50 : ℝ)))) atTop (𝓝 0) := by
    simpa using (h1.const_mul 800).add (h2.add (h3.const_mul 100))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have := Real.log_nonneg hR
    unfold gradErr
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := by linarith
    obtain ⟨hlo, hhi⟩ := smallCellSide_bounds hR
    unfold gradErr
    dsimp only
    set l : ℝ := (smallCellSide2D R : ℝ)
    have hp : 0 < R ^ ((9 : ℝ) / 20) := by positivity
    have hl0 : 0 < l := lt_of_lt_of_le hp hlo
    have hlog : Real.log R ≤ 100 * R ^ ((1 : ℝ) / 100) := by
      have h := Real.log_le_rpow_div hR0.le (by norm_num : (0 : ℝ) < 1 / 100)
      calc Real.log R ≤ R ^ ((1 : ℝ) / 100) / (1 / 100) := h
        _ = _ := by ring
    have hlog0 := Real.log_nonneg hR
    refine add_le_add ?_ (add_le_add ?_ ?_)
    · rw [div_le_iff₀ hR0]
      have e1 : l ^ ((1 : ℝ) / 10) ≤ 2 * R ^ ((9 : ℝ) / 200) := by
        calc l ^ ((1 : ℝ) / 10) ≤ (2 * R ^ ((9 : ℝ) / 20)) ^ ((1 : ℝ) / 10) :=
              Real.rpow_le_rpow hl0.le hhi (by norm_num)
          _ = 2 ^ ((1 : ℝ) / 10) * R ^ ((9 : ℝ) / 200) := by
              rw [Real.mul_rpow (by norm_num) hp.le, ← Real.rpow_mul hR0.le]
              norm_num
          _ ≤ 2 * R ^ ((9 : ℝ) / 200) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc (2 : ℝ) ^ ((1 : ℝ) / 10) ≤ 2 ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2
      have e2 : l ^ 2 ≤ 4 * R ^ ((9 : ℝ) / 10) := by
        have h := pow_le_pow_left₀ hl0.le hhi 2
        rw [mul_pow, ← Real.rpow_mul_natCast hR0.le] at h
        norm_num at h ⊢
        exact h
      calc l ^ ((1 : ℝ) / 10) * l ^ 2 * Real.log R
          ≤ 2 * R ^ ((9 : ℝ) / 200) * (4 * R ^ ((9 : ℝ) / 10)) * (100 * R ^ ((1 : ℝ) / 100)) := by
            gcongr
        _ = 800 * (R ^ ((9 : ℝ) / 200) * R ^ ((9 : ℝ) / 10) * R ^ ((1 : ℝ) / 100)) := by ring
        _ = 800 * R ^ (-(9 / 200 : ℝ)) * R := by
            rw [← Real.rpow_add hR0, ← Real.rpow_add hR0, mul_assoc, ← Real.rpow_add_one hR0.ne']
            norm_num
    · rw [div_le_iff₀ (by positivity)]
      have h := pow_le_pow_left₀ hp.le hlo 5
      have he : R ^ (-(1 / 4 : ℝ)) * (R ^ ((9 : ℝ) / 20)) ^ 5 = R ^ 2 := by
        rw [← Real.rpow_mul_natCast hR0.le, ← Real.rpow_add hR0, ← Real.rpow_natCast]
        norm_num
      rw [← he]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    · rw [div_le_iff₀ (by positivity)]
      have h := pow_le_pow_left₀ hp.le hlo 3
      have he : 100 * R ^ (-(17 / 50 : ℝ)) * (R ^ ((9 : ℝ) / 20)) ^ 3 =
          R * (100 * R ^ ((1 : ℝ) / 100)) := by
        have g : R * R ^ ((1 : ℝ) / 100) = R ^ ((1 : ℝ) / 100 + 1) := by
          rw [Real.rpow_add_one hR0.ne', mul_comm]
        rw [← Real.rpow_mul_natCast hR0.le, mul_assoc, ← Real.rpow_add hR0, mul_left_comm, g]
        norm_num
      calc R * Real.log R ≤ R * (100 * R ^ ((1 : ℝ) / 100)) := by gcongr
        _ = 100 * R ^ (-(17 / 50 : ℝ)) * (R ^ ((9 : ℝ) / 20)) ^ 3 := he.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- The small cells are much smaller than `R`. -/
lemma small_cell_le (K : ℝ) : ∀ᶠ R : ℝ in atTop, K * (smallCellSide2D R : ℝ) ≤ R := by
  have h : Tendsto (fun R : ℝ => R ^ ((11 : ℝ) / 20)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), h.eventually_ge_atTop (2 * |K|)] with R hR hK
  have hR0 : 0 < R := by linarith
  have hl := (smallCellSide_bounds hR).2
  calc K * (smallCellSide2D R : ℝ) ≤ |K| * (smallCellSide2D R : ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) (Nat.cast_nonneg _)
    _ ≤ |K| * (2 * R ^ ((9 : ℝ) / 20)) := mul_le_mul_of_nonneg_left hl (abs_nonneg K)
    _ = 2 * |K| * R ^ ((9 : ℝ) / 20) := by ring
    _ ≤ R ^ ((11 : ℝ) / 20) * R ^ ((9 : ℝ) / 20) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
    _ = R := by rw [← Real.rpow_add hR0]; norm_num

/-! ### The dyadic layers -/

variable {L : ℕ} [NeZero L]

/-- The dyadic layers between `C₄ l` and `T`. -/
def layerSet (C₄ : ℝ) (l : ℕ) (T : ℝ) : Finset ℕ :=
  (Finset.range (Nat.log 2 ⌊T⌋₊ + 1)).filter fun j => C₄ * l / 2 ≤ ((2 ^ j : ℕ) : ℝ)

lemma layer_cover (I Y : Region .d2 L) {C₄ T : ℝ} {l : ℕ} (hT : 0 ≤ T) :
    Crude.nearSurfaceBonds .d2 L I Y T ⊆ Crude.nearSurfaceBonds .d2 L I Y (C₄ * l) ∪
      (layerSet C₄ l T).biUnion fun j => layerBonds I Y ((2 ^ j : ℕ) : ℝ) := by
  intro e he
  obtain ⟨hb, hx⟩ := Finset.mem_filter.mp he
  obtain ⟨hxY, h1, h2⟩ := Crude.mem_crudeLayer_iff.mp hx
  by_cases hnear : (Whitney.torusDist I e.1 : ℝ) ≤ C₄ * l
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨hb, Crude.mem_crudeLayer_iff.mpr ⟨hxY, h1, hnear⟩⟩)
  push Not at hnear
  set r := Whitney.torusDist I e.1 with hr
  have hr0 : r ≠ 0 := by omega
  have ha : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 hr0
  have hb' : r < 2 ^ (Nat.log 2 r + 1) := Nat.lt_pow_succ_log_self (by norm_num) r
  have ha' : ((2 ^ Nat.log 2 r : ℕ) : ℝ) ≤ r := by exact_mod_cast ha
  have hb'' : (r : ℝ) ≤ 2 * ((2 ^ Nat.log 2 r : ℕ) : ℝ) := by
    have : r ≤ 2 * 2 ^ Nat.log 2 r := by rw [pow_succ] at hb'; omega
    exact_mod_cast this
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Nat.log 2 r,
    Finset.mem_filter.mpr ⟨?_, by linarith⟩, Finset.mem_filter.mpr ⟨hb, hxY, ha', hb''⟩⟩)
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_floor h2)))

lemma layerSet_le {C₄ T : ℝ} {l j : ℕ} (hT : 1 ≤ T) (hj : j ∈ layerSet C₄ l T) :
    ((2 ^ j : ℕ) : ℝ) ≤ T := by
  have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hf : ⌊T⌋₊ ≠ 0 := (Nat.floor_pos.mpr hT).ne'
  have h : 2 ^ j ≤ ⌊T⌋₊ :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_log_le_self 2 hf)
  exact (by exact_mod_cast h : ((2 ^ j : ℕ) : ℝ) ≤ (⌊T⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))

lemma layerSet_sum {C₄ T : ℝ} {l : ℕ} (hT : 1 ≤ T) :
    ∑ j ∈ layerSet C₄ l T, ((2 ^ j : ℕ) : ℝ) ≤ 2 * T := by
  have hf : ⌊T⌋₊ ≠ 0 := (Nat.floor_pos.mpr hT).ne'
  have h : ∑ j ∈ Finset.range (Nat.log 2 ⌊T⌋₊ + 1), 2 ^ j ≤ 2 * ⌊T⌋₊ := by
    have h1 := Nat.geomSum_lt (m := 2) (n := Nat.log 2 ⌊T⌋₊ + 1)
      (s := Finset.range (Nat.log 2 ⌊T⌋₊ + 1)) (by norm_num) fun k hk => Finset.mem_range.mp hk
    have h2 : 2 ^ Nat.log 2 ⌊T⌋₊ ≤ ⌊T⌋₊ := Nat.pow_log_le_self 2 hf
    rw [pow_succ] at h1
    omega
  calc _ ≤ ∑ j ∈ Finset.range (Nat.log 2 ⌊T⌋₊ + 1), ((2 ^ j : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun j _ _ => Nat.cast_nonneg _
    _ = ((∑ j ∈ Finset.range (Nat.log 2 ⌊T⌋₊ + 1), 2 ^ j : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((2 * ⌊T⌋₊ : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ 2 * T := by push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ T)]

lemma layerSet_card {C₄ T R : ℝ} {l : ℕ} (hT : 1 ≤ T) (hTR : T ≤ R) (hR : 3 ≤ R) :
    ((layerSet C₄ l T).card : ℝ) ≤ 3 * Real.log R := by
  have hR0 : 0 < R := by linarith
  have hf : ⌊T⌋₊ ≠ 0 := (Nat.floor_pos.mpr hT).ne'
  have hc : (layerSet C₄ l T).card ≤ Nat.log 2 ⌊T⌋₊ + 1 :=
    (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have hc' : ((layerSet C₄ l T).card : ℝ) ≤ (Nat.log 2 ⌊T⌋₊ : ℝ) + 1 := by exact_mod_cast hc
  have h2 : (2 : ℝ) ^ Nat.log 2 ⌊T⌋₊ ≤ R := by
    have h := Nat.pow_log_le_self 2 hf
    calc (2 : ℝ) ^ Nat.log 2 ⌊T⌋₊ = ((2 ^ Nat.log 2 ⌊T⌋₊ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast h
      _ ≤ R := (Nat.floor_le (by linarith)).trans hTR
  have h3 : (Nat.log 2 ⌊T⌋₊ : ℝ) * Real.log 2 ≤ Real.log R := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2
  have h4 : 1 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le hR0]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hR
  have h5 := Real.log_two_gt_d9
  have h6 : (0 : ℝ) ≤ (Nat.log 2 ⌊T⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- The sum of the bounds of all layers. -/
lemma layers_sum {C₄ ζ R Cf q k n A B l6 : ℝ} {l : ℕ} (hT : 1 ≤ 4 * ζ * R) (hTR : 4 * ζ * R ≤ R)
    (hR : 3 ≤ R) (hCf : 0 ≤ Cf) (hq : 0 < q) (hk : 0 ≤ k) (hn : 0 ≤ n) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hl6 : 0 < l6) (a : ℕ → ℝ)
    (ha : ∀ j ∈ layerSet C₄ l (4 * ζ * R), a j ≤ Cf / q * (((2 ^ j : ℕ) : ℝ) * k + A * k +
      ((2 ^ j : ℕ) : ℝ) / l6 * n + B * n)) :
    ∑ j ∈ layerSet C₄ l (4 * ζ * R), a j ≤
      Cf / q * (8 * (ζ * R) * k + 3 * Real.log R * (A * k) +
        8 * (ζ * R) / l6 * n + 3 * Real.log R * (B * n)) := by
  refine (Finset.sum_le_sum ha).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_const,
    nsmul_eq_mul]
  have s1 := layerSet_sum (C₄ := C₄) (l := l) hT
  have s2 := layerSet_card (C₄ := C₄) (l := l) hT hTR hR
  have s1' : ∑ j ∈ layerSet C₄ l (4 * ζ * R), ((2 ^ j : ℕ) : ℝ) ≤ 8 * (ζ * R) := by linarith
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact mul_le_mul_of_nonneg_right s1' hk
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_right s2 (by positivity)
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right s1' hl6.le) hn
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_right s2 (by positivity)

/-- One draw: the near part and the layers. -/
lemma gradSum_split {p l kc : ℕ} [NeZero p] (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    {P : PartDraw .d2 L p l} {I : Region .d2 L} (hI : CellAdapted P I) (hkc : 2 ^ kc ∣ L)
    {ς ζ R : ℝ} (hT : 0 ≤ 4 * ζ * R) (C₄ : ℝ) (Y : Region .d2 L) (f : Wave .d2 L) :
    gradSum ς ζ R kc P I Y f ≤
      ∑ e ∈ Crude.nearSurfaceBonds .d2 L I Y (C₄ * l), gradAt P I ς kc f e.1 e.2 +
      ∑ j ∈ layerSet C₄ l (4 * ζ * R), ∑ e ∈ layerBonds I Y ((2 ^ j : ℕ) : ℝ),
        gradAt P I ς kc f e.1 e.2 := by
  rw [gradSum_eq P I (mem_ext_iff hp h2l hI) hkc]
  have hnn (e : Sites .d2 L × Sites .d2 L) : 0 ≤ gradAt P I ς kc f e.1 e.2 := gradAt_nonneg ..
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (layer_cover I Y (C₄ := C₄) (l := l) hT) fun e _ _ => hnn e).trans ?_
  refine le_trans ?_ (add_le_add le_rfl (sum_union_le (layerSet C₄ l (4 * ζ * R))
    (fun j => layerBonds I Y ((2 ^ j : ℕ) : ℝ)) hnn))
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => hnn e)

/-- The last step: all terms of the near part and of the layers. -/
lemma final_arith {Cn Cf ς ζ R q lam l3 l6 Λ k n s : ℝ} (hCn : 0 ≤ Cn) (hCf : 0 ≤ Cf) (hς : 0 < ς)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hR : 0 < R) (hq : 0 < q) (hΛ : 0 ≤ Λ) (hl3 : 0 < l3)
    (hl6 : 0 < l6) (hlam : 0 ≤ lam) (hk : 0 ≤ k) (hn : 0 ≤ n) {l2 : ℝ} (hl2 : l2 ≤ lam)
    (hs : s ≤ Cf / q * (8 * (ζ * R) * k + 3 * Λ * (lam / ς * k) + 8 * (ζ * R) / l6 * n +
      3 * Λ * (1 / (ς * l3) * n))) :
    Cn / q * (l2 * Λ * k + Λ / l3 * n) + s ≤
      (Cn + 8 * Cf + 3 * Cf / ς) / (q / R) *
        (ζ + (lam * Λ / R + (R ^ 2 / l6 + R * Λ / l3))) * (k + n / R ^ 2) := by
  set X := lam * Λ * k with hX
  set Y := R / l6 * n with hY
  set V := Λ / l3 * n with hV
  set T := ζ * R * k with hT
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hV0 : 0 ≤ V := by positivity
  have hT0 : 0 ≤ T := by positivity
  have h1 : l2 * Λ * k ≤ X := by rw [hX]; gcongr
  have h2 : ζ * R / l6 * n ≤ Y := by
    rw [hY]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hl6.le) hn
    nlinarith
  have h3 : 8 * (ζ * R) * k + 3 * Λ * (lam / ς * k) + 8 * (ζ * R) / l6 * n +
      3 * Λ * (1 / (ς * l3) * n) ≤ 8 * T + 3 / ς * X + 8 * Y + 3 / ς * V := by
    have e1 : 3 * Λ * (lam / ς * k) = 3 / ς * X := by rw [hX]; ring
    have e2 : 3 * Λ * (1 / (ς * l3) * n) = 3 / ς * V := by rw [hV]; field_simp
    have e3 : 8 * (ζ * R) / l6 * n = 8 * (ζ * R / l6 * n) := by ring
    rw [e1, e2, e3, hT]
    linarith
  have hsum : T + X + Y + V ≤
      R * ((ζ + (lam * Λ / R + (R ^ 2 / l6 + R * Λ / l3))) * (k + n / R ^ 2)) := by
    have hexp : R * ((ζ + (lam * Λ / R + (R ^ 2 / l6 + R * Λ / l3))) * (k + n / R ^ 2)) =
        T + X + Y + V + (R ^ 3 / l6 * k + R ^ 2 * Λ / l3 * k + ζ * n / R +
          lam * Λ * n / R ^ 2) := by
      rw [hT, hX, hY, hV]; field_simp; ring
    rw [hexp]
    exact le_add_of_nonneg_right (by positivity)
  have hς3 : 0 ≤ 3 / ς := by positivity
  calc _ ≤ Cn / q * (X + V) + Cf / q * (8 * T + 3 / ς * X + 8 * Y + 3 / ς * V) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (by positivity))
          (hs.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
    _ = 1 / q * (Cn * (X + V) + Cf * (8 * T + 3 / ς * X + 8 * Y + 3 / ς * V)) := by ring
    _ ≤ 1 / q * ((Cn + 8 * Cf + 3 * Cf / ς) * (T + X + Y + V)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have p1 : 0 ≤ Cn * (T + Y) := by positivity
        have p2 : 0 ≤ Cf * (3 / ς * (T + Y)) := by positivity
        have p3 : 0 ≤ Cf * (8 * (X + V)) := by positivity
        have e : 3 * Cf / ς = Cf * (3 / ς) := by ring
        rw [e]
        linarith
    _ ≤ 1 / q * ((Cn + 8 * Cf + 3 * Cf / ς) *
        (R * ((ζ + (lam * Λ / R + (R ^ 2 / l6 + R * Λ / l3))) * (k + n / R ^ 2)))) := by gcongr
    _ = _ := by field_simp

/-- **Lemma 5.3 from Lemma 5.2.** -/
theorem gradBound_of_long (hlong : LongBound) : GradBound := by
  obtain ⟨C₃, Cf, hC₃, hCf, l₀, hl₀1, hfar⟩ := layer_mean hlong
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
  refine ⟨Cn + 8 * Cf + 3 * Cf / ς, by positivity, ?_⟩
  intro ζ hζ hζ1
  refine ⟨fun R => |gradErr R|, fun R => abs_nonneg _, ?_, ?_⟩
  · simpa using tendsto_gradErr.abs
  have hσr : 0 < Crude.sigmaRadius .d2 := Crude.sigmaRadius_pos .d2
  filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_ge_atTop (1 / ζ),
    small_cell_le (pathRadius C₄ + Crude.sigmaRadius .d2), small_cell_le (pathRadius C₄),
    small_cell_le (2 * pathRadius C₄ / ζ), small_cell_le 1000,
    small_cell_le (4 * Crude.sigmaRadius .d2),
    (tendsto_natCast_atTop_iff.mp tendsto_smallCellSide).eventually_ge_atTop (max l₀ 5)]
    with R hR hRζ e1 e2 e3 e4 e5 e6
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
  have hΛ : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  set π := section8JointLaw2D (L := L) hq p l
  let J : Draw L q p l → Region .d2 L := surf p l (S_O.biUnion (cube q))
  have hN := hnear R q l p kc L hq hR hl5 hlq (by linarith) e2 hkcl hqL hkc hp S_O hS Q hQ f
  let D := layerSet C₄ l (4 * ζ * R)
  have hF (j : ℕ) (hj : j ∈ D) := hfar R ς ((2 ^ j : ℕ) : ℝ) q l p kc L hq hR0 hl₀ hς hςC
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
      Cf / q * (8 * (ζ * R) * k + 3 * Real.log R *
          ((l : ℝ) ^ ((1 : ℝ) / 10) * (l : ℝ) ^ 2 / ς * k) +
        8 * (ζ * R) / (l : ℝ) ^ 5 * n + 3 * Real.log R * (1 / (ς * (l : ℝ) ^ 3) * n)) :=
    layers_sum hT (by linarith) hR hCf.le hq0' hk0 hn0 (by positivity) (by positivity)
      (by positivity) _ hF
  -- one draw
  have hpt (s : Draw L q p l) := gradSum_split hp hp2l
    (surf_adapted hp hp2l (S_O.biUnion (cube q)) (shiftSite s.1) s.2) hkc (ς := ς)
    (by linarith : 0 ≤ 4 * ζ * R) C₄ (cube q Q) f
  have hmean : π.mean (fun s => gradSum ς ζ R kc s.2 (J s) (cube q Q) f) ≤
      Cn / q * ((l : ℝ) ^ 2 * Real.log R * k + Real.log R / (l : ℝ) ^ 3 * n) +
      ∑ j ∈ D, π.mean (fun s => ∑ e ∈ layerBonds (J s) (cube q Q) ((2 ^ j : ℕ) : ℝ),
        gradAt s.2 (J s) ς kc f e.1 e.2) := by
    refine (π.mean_le fun s _ => hpt s).trans ?_
    rw [π.mean_add, π.mean_sum]
    exact add_le_add hN le_rfl
  have hl2 : (l : ℝ) ^ 2 ≤ (l : ℝ) ^ ((1 : ℝ) / 10) * (l : ℝ) ^ 2 :=
    le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hl1 (by norm_num))
  have harith := final_arith (Cn := Cn) (Cf := Cf) (ς := ς) (ζ := ζ) (R := R) (q := q)
    (lam := (l : ℝ) ^ ((1 : ℝ) / 10) * (l : ℝ) ^ 2) (l3 := (l : ℝ) ^ 3) (l6 := (l : ℝ) ^ 5)
    (Λ := Real.log R) (k := k) (n := n) hCn.le hCf.le hς hζ (by linarith) hR0 hq0' hΛ
    (by positivity) (by positivity) (by positivity) hk0 hn0 hl2 hsumF
  refine hmean.trans (harith.trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact add_le_add le_rfl (le_abs_self (gradErr R))

end SquareTJ.CrudeGrad
