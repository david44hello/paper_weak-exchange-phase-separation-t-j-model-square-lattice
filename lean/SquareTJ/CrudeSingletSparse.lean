-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletSparseYBound
import Mathlib

/-!
# The labels with few flipped sites (`SquareTJ.CrudeSinglet.cellSparse_of`)

Section 4.4 for one cell: the sum (4.2) is bounded by `C l² (G_D + δ k_D)` for large `l`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open Filter Topology
open SquareTJ.SingletsInside SquareTJ.SingletsMove SquareTJ.SingletsSmallSet
open scoped BigOperators Classical

/-- The size `Q` of the logarithms and the largest number `ν` of the bad sites on a good line. -/
lemma scales (l L₁ L₂ : ℕ) (hs : CellSize l L₁ L₂) : ∃ K : Fin 2 → ℕ,
    (∀ a, side L₁ L₂ a ≤ 2 ^ K a) ∧ (∀ a, 2 ^ K a ≤ 2 * side L₁ L₂ a) ∧
    ∀ a, K a + 1 ≤ Nat.log 2 l + 3 := by
  have h3 := hs.three
  have hlo : ∀ a, l ≤ side L₁ L₂ a := by intro a; fin_cases a; exacts [hs.lo₁, hs.lo₂]
  have hhi : ∀ a, side L₁ L₂ a ≤ 2 * l := by intro a; fin_cases a; exacts [hs.hi₁, hs.hi₂]
  have h2 : ∀ a, 2 ^ Nat.clog 2 (side L₁ L₂ a) ≤ 2 * side L₁ L₂ a := by
    intro a
    have hS : 1 < side L₁ L₂ a := by have := hlo a; omega
    have hc : 0 < Nat.clog 2 (side L₁ L₂ a) := Nat.clog_pos (by norm_num) (by omega)
    have h4 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hS
    have h5 : 2 ^ Nat.clog 2 (side L₁ L₂ a) = 2 * 2 ^ (Nat.clog 2 (side L₁ L₂ a)).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos hc).symm
    omega
  refine ⟨fun a => Nat.clog 2 (side L₁ L₂ a), fun a => Nat.le_pow_clog (by norm_num) _, h2, ?_⟩
  intro a
  have h6 : l < 2 ^ (Nat.log 2 l + 1) := Nat.lt_pow_succ_log_self (by norm_num) l
  have h7 : 2 ^ Nat.clog 2 (side L₁ L₂ a) < 2 ^ (Nat.log 2 l + 3) := by
    have h8 : 2 ^ (Nat.log 2 l + 3) = 4 * 2 ^ (Nat.log 2 l + 1) := by ring
    have := h2 a; have := hhi a; omega
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h7
  change Nat.clog 2 (side L₁ L₂ a) + 1 ≤ _
  omega

/-- The logarithm to the base 2 against the natural logarithm. -/
lemma log_bounds {l : ℕ} (hl : 0 < l) (hX : 1 ≤ Real.log l) :
    Real.log l ≤ ((Nat.log 2 l + 3 : ℕ) : ℝ) ∧ ((Nat.log 2 l + 3 : ℕ) : ℝ) ≤ 5 * Real.log l := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have h2a : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2b : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h1 : (l : ℝ) < 2 ^ (Nat.log 2 l + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) l
  have h2 : (2 : ℝ) ^ (Nat.log 2 l) ≤ l := by exact_mod_cast Nat.pow_log_le_self 2 hl.ne'
  have h3 := Real.log_lt_log hl0 h1
  have h4 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3 h4
  push_cast at h3 ⊢
  have hk : (0 : ℝ) ≤ Nat.log 2 l := Nat.cast_nonneg _
  constructor <;> nlinarith

/-- The two quantities that go to zero. -/
lemma eventually_small {ε : ℝ} (hε : 0 < ε) : ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l →
    1 ≤ Real.log l ∧ (Real.log l)⁻¹ ≤ ε ∧ Real.log l ^ 4 / l ≤ ε := by
  have h1 : Tendsto (fun l : ℕ => Real.log (l : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun l : ℕ => (Real.log (l : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp h1
  have h3 : Tendsto (fun l : ℕ => Real.log (l : ℝ) ^ 4 / (l : ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 4)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h := (h1.eventually_ge_atTop 1).and
    ((h2.eventually (eventually_le_nhds hε)).and (h3.eventually (eventually_le_nhds hε)))
  obtain ⟨l₀, h₀⟩ := eventually_atTop.mp h
  exact ⟨l₀, fun l hl => h₀ l hl⟩

/-- The bad set of a vertex is small. -/
lemma bad_small {l L₁ L₂ : ℕ} (hs : CellSize l L₁ L₂) (b Cm ν : ℕ) (K : Fin 2 → ℕ) (hν1 : 1 ≤ ν)
    (hK1 : ∀ a, side L₁ L₂ a ≤ 2 ^ K a) (hK2 : ∀ a, 2 ^ K a ≤ 2 * side L₁ L₂ a)
    {Q X τ ε ϑ₁ : ℝ} (hνl : (l : ℝ) ≤ 2 * ν * Q ^ 4) (hKQ : ∀ a, (K a : ℝ) + 1 ≤ Q) (hQ3 : 3 ≤ Q)
    (hQ4 : Q ^ 4 ≤ 625 * X ^ 4) (hu' : X ^ 4 ≤ ε * l) (q2 : X ^ 4 * τ ≤ 4 * ε) (hτ0 : 0 ≤ τ)
    (hε0 : 0 ≤ ε)
    (e3 : 20625 * (16 * (b : ℝ) + 5 * (4 * (b : ℝ) + 2 * Cm + 1) ^ 2) * ε ≤ ϑ₁) :
    ∀ v : LabelVertex L₁ L₂, (v.2.card : ℝ) ≤ τ * ((L₁ * L₂ : ℕ) : ℝ) →
      ((badM K ν (starM b Cm v)).card : ℝ) ≤ ϑ₁ * ((L₁ * L₂ : ℕ) : ℝ) := by
  intro v hv
  have hl3 := hs.three
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
  have hl0 : (0 : ℝ) < l := by linarith
  have hν0 : (0 : ℝ) < ν := by exact_mod_cast hν1
  have hX4 : 0 ≤ X ^ 4 := by positivity
  have hDn : l * l ≤ L₁ * L₂ := Nat.mul_le_mul hs.lo₁ hs.lo₂
  have hld : (l : ℝ) * l ≤ ((L₁ * L₂ : ℕ) : ℝ) := by exact_mod_cast hDn
  have h1 := card_badM_le hν1 hK1 hK2 (starM b Cm v)
  have h2 := card_starM_le hs b Cm v
  have h3 : (1 + ∑ a : Fin 2, 2 * ((side L₁ L₂ a : ℝ) / ν + 4 * (K a + 1))) ≤ 33 * Q ^ 4 := by
    have h4 : ∀ a, 2 * ((side L₁ L₂ a : ℝ) / ν + 4 * (K a + 1)) ≤ 8 * Q ^ 4 + 8 * Q := by
      intro a
      have h5 : (side L₁ L₂ a : ℝ) ≤ 2 * l := by
        have : side L₁ L₂ a ≤ 2 * l := by fin_cases a; exacts [hs.hi₁, hs.hi₂]
        exact_mod_cast this
      have h6 : (side L₁ L₂ a : ℝ) / ν ≤ 4 * Q ^ 4 := by
        rw [div_le_iff₀ hν0]; linarith
      linarith [hKQ a]
    have h8 : Q ≤ Q ^ 4 / 27 := by
      have h10 : (27 : ℝ) ≤ Q ^ 3 := by
        calc (27 : ℝ) = 3 ^ 3 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) hQ3 3
      have h9 : Q ^ 4 = Q * Q ^ 3 := by ring
      rw [h9]; nlinarith
    rw [Fin.sum_univ_two]
    linarith [h4 0, h4 1]
  generalize ((L₁ * L₂ : ℕ) : ℝ) = D at *
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ (4 * (b : ℝ) + 2 * Cm + 1) ^ 2 := sq_nonneg _
  generalize (4 * (b : ℝ) + 2 * Cm + 1) ^ 2 = c at *
  have hD0 : 0 ≤ D := le_trans (by positivity) hld
  have h4 : ((starM b Cm v).card : ℝ) ≤ 16 * b * l + (τ * D + 1) * c := by
    refine h2.trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) hc0
  have h5 : ((badM K ν (starM b Cm v)).card : ℝ) ≤
      33 * Q ^ 4 * (16 * b * l + (τ * D + 1) * c) :=
    h1.trans (mul_le_mul h3 h4 (Nat.cast_nonneg _) (by positivity))
  have hP : 0 ≤ 16 * (b : ℝ) * l + (τ * D + 1) * c := by positivity
  have h6 : 33 * Q ^ 4 * (16 * b * l + (τ * D + 1) * c) ≤
      20625 * X ^ 4 * (16 * b * l + (τ * D + 1) * c) :=
    mul_le_mul_of_nonneg_right (by linarith) hP
  have q1 : X ^ 4 * l ≤ ε * D := by
    calc X ^ 4 * l ≤ ε * l * l := mul_le_mul_of_nonneg_right hu' hl0.le
      _ = ε * (l * l) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hld hε0
  have q3 : X ^ 4 ≤ ε * D := by
    have : X ^ 4 * 1 ≤ X ^ 4 * l := mul_le_mul_of_nonneg_left hl1 hX4
    linarith
  have q4 : 20625 * X ^ 4 * (16 * b * l + (τ * D + 1) * c) =
      20625 * (16 * b * (X ^ 4 * l) + c * (X ^ 4 * τ * D) + c * X ^ 4) := by ring
  have q5 : 16 * (b : ℝ) * (X ^ 4 * l) ≤ 16 * b * (ε * D) :=
    mul_le_mul_of_nonneg_left q1 (by positivity)
  have q6 : c * (X ^ 4 * τ * D) ≤ c * (4 * ε * D) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q2 hD0) hc0
  have q7 : c * X ^ 4 ≤ c * (ε * D) := mul_le_mul_of_nonneg_left q3 hc0
  calc _ ≤ _ := h5.trans h6
    _ ≤ 20625 * (16 * (b : ℝ) + 5 * c) * ε * D := by rw [q4]; linarith
    _ ≤ ϑ₁ * D := mul_le_mul_of_nonneg_right e3 hD0

/-- The small numbers. -/
lemma small_facts {δ ε w X l τ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hε0 : 0 < ε)
    (e1 : ε ≤ δ ^ 2 / 4) (e2 : ε ≤ 1 / 1000) (hX : 1 ≤ X) (hXw : X * w = 1) (hw0 : 0 < w)
    (hw : w ≤ ε) (hl1 : 1 ≤ l) (hu : X ^ 4 ≤ ε * l) (hτe : τ = 4 * w ^ 6) :
    (0 < τ ∧ τ ≤ δ ^ 2 ∧ τ ≤ 1 / 8 ∧ 1 / l ^ 2 ≤ τ) ∧ X ^ 4 * τ ≤ 4 * ε ∧ 1 / l ^ 2 ≤ δ ^ 2 ∧
      1 ≤ δ * l ^ 2 ∧ w ≤ δ := by
  have hl0 : 0 < l := by linarith
  have hX0 : 0 < X := by linarith
  have hw1 : w ≤ 1 := by linarith
  have hδ1 : δ ^ 2 ≤ δ := by nlinarith
  have hτw : τ ≤ 4 * w := by
    rw [hτe]
    have : w ^ 6 ≤ w ^ 1 := pow_le_pow_of_le_one hw0.le hw1 (by norm_num)
    linarith
  have hX4 : 1 ≤ X ^ 4 := one_le_pow₀ hX
  have hlε : 1 ≤ ε * l := hX4.trans hu
  have hl2 : 1 ≤ ε * l ^ 2 := by
    have h1 : ε * l * 1 ≤ ε * l * l := mul_le_mul_of_nonneg_left hl1 (by positivity)
    have h2 : ε * l ^ 2 = ε * l * l := by ring
    linarith
  have hz : 0 < l ^ 2 := by positivity
  refine ⟨⟨by rw [hτe]; positivity, by linarith, by linarith, ?_⟩, ?_, ?_, ?_, by linarith⟩
  · rw [div_le_iff₀ hz, hτe]
    have h1 : X ^ 4 ≤ l := hu.trans (by nlinarith)
    have h2 : X ^ 3 ≤ l := (pow_le_pow_right₀ hX (by norm_num)).trans h1
    have h3 : (X ^ 3) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    have h4 : w ^ 6 * (X ^ 3) ^ 2 = 1 := by
      calc w ^ 6 * (X ^ 3) ^ 2 = (X * w) ^ 6 := by ring
        _ = 1 := by rw [hXw, one_pow]
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ w ^ 6 by positivity)
    linarith
  · have h1 : X ^ 4 * τ = 4 * w ^ 2 * (X * w) ^ 4 := by rw [hτe]; ring
    rw [h1, hXw, one_pow, mul_one]
    have h2 : w ^ 2 ≤ w ^ 1 := pow_le_pow_of_le_one hw0.le hw1 (by norm_num)
    linarith
  · rw [div_le_iff₀ hz]
    have h1 : ε * l ^ 2 ≤ δ ^ 2 * l ^ 2 := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg δ]) hz.le
    linarith
  · have h1 : ε * l ^ 2 ≤ δ * l ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg δ]) hz.le
    linarith

/-- The error of the lines. -/
lemma lines_small {l ν Q X w δ : ℝ} (hl0 : 0 < l) (hν0 : 0 < ν) (hQ0 : 0 < Q) (hXw : X * w = 1)
    (hw0 : 0 < w) (hQ1 : X ≤ Q) (hνu : ν * Q ^ 4 ≤ l) (hwδ : w ≤ δ) :
    l * ν * Q ^ 3 ≤ δ * l ^ 2 := by
  have h1 : ν * Q ^ 3 * Q ≤ l := by
    calc ν * Q ^ 3 * Q = ν * Q ^ 4 := by ring
      _ ≤ l := hνu
  have h3 : ν * Q ^ 3 * X ≤ l := (mul_le_mul_of_nonneg_left hQ1 (by positivity)).trans h1
  have h2 : ν * Q ^ 3 ≤ l * w := by
    calc ν * Q ^ 3 = ν * Q ^ 3 * (X * w) := by rw [hXw, mul_one]
      _ = ν * Q ^ 3 * X * w := by ring
      _ ≤ l * w := mul_le_mul_of_nonneg_right h3 hw0.le
  calc l * ν * Q ^ 3 = l * (ν * Q ^ 3) := by ring
    _ ≤ l * (l * w) := mul_le_mul_of_nonneg_left h2 hl0.le
    _ ≤ l * (l * δ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwδ hl0.le) hl0.le
    _ = δ * l ^ 2 := by ring

/-- The sum of all terms. -/
lemma total_le {C Cv δ z G E S Y VA VB sτ τ W : ℝ} (hC : 0 < C) (hCv : 0 < Cv) (hz : 0 < z)
    (hG : 0 ≤ G) (hE : 0 ≤ E) (hτ0 : 0 ≤ τ) (hτδ : τ ≤ δ) (hsτ : sτ ≤ δ) (h1 : 1 ≤ δ * z)
    (hW : W ≤ δ * z) (hS : S ≤ 20 * Y + 2 * VB + 2 * τ * VA)
    (hY : Y ≤ C * z * G + C * ((δ + sτ) * z + 1 + W) * E) (hVA : VA ≤ Cv * z * E)
    (hVB : VB ≤ Cv * sτ * z * E) : S ≤ (80 * C + 4 * Cv) * z * (G + δ * E) := by
  have r3 : (δ + sτ) * z + 1 + W ≤ 4 * δ * z := by
    have := mul_le_mul_of_nonneg_right hsτ hz.le
    linarith
  have r4 : Y ≤ C * z * G + C * (4 * δ * z) * E :=
    hY.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r3 hC.le) hE))
  have r5 : VB ≤ Cv * δ * z * E := by
    have := mul_le_mul_of_nonneg_left hsτ (show 0 ≤ Cv * (z * E) by positivity)
    linarith
  have r6 : τ * VA ≤ Cv * δ * z * E := by
    have h2 : 0 ≤ Cv * z * E := by positivity
    calc τ * VA ≤ τ * (Cv * z * E) := mul_le_mul_of_nonneg_left hVA hτ0
      _ ≤ δ * (Cv * z * E) := mul_le_mul_of_nonneg_right hτδ h2
      _ = _ := by ring
  have r7 : 0 ≤ (60 * C + 4 * Cv) * (z * G) := by positivity
  have r8 : (80 * C + 4 * Cv) * z * (G + δ * E) -
      (20 * (C * z * G + C * (4 * δ * z) * E) + 2 * (Cv * δ * z * E) + 2 * (Cv * δ * z * E)) =
      (60 * C + 4 * Cv) * (z * G) := by ring
  linarith

/-- The choice of `ν`. -/
lemma choose_nu {l Qn : ℕ} (hQ : 3 ≤ Qn) (hQl : Qn ^ 4 ≤ l) : ∃ ν : ℕ, 1 ≤ ν ∧ 4 * ν ≤ l ∧
    (ν : ℝ) * (Qn : ℝ) ^ 4 ≤ l ∧ (l : ℝ) ≤ 2 * ν * (Qn : ℝ) ^ 4 := by
  have hQn0 : 0 < Qn ^ 4 := by positivity
  have h0 : l / Qn ^ 4 * Qn ^ 4 ≤ l := Nat.div_mul_le_self l (Qn ^ 4)
  have h1 : l < l / Qn ^ 4 * Qn ^ 4 + Qn ^ 4 := Nat.lt_div_mul_add (a := l) hQn0
  have hν1 : 1 ≤ l / Qn ^ 4 := (Nat.one_le_div_iff hQn0).mpr hQl
  generalize l / Qn ^ 4 = ν at *
  have h4 : 4 ≤ Qn ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hQ 4)
  have h5 : Qn ^ 4 ≤ ν * Qn ^ 4 := Nat.le_mul_of_pos_left _ hν1
  have h6 : ν * 4 ≤ ν * Qn ^ 4 := Nat.mul_le_mul_left _ h4
  refine ⟨ν, hν1, by omega, by exact_mod_cast h0, ?_⟩
  have h7 : l ≤ 2 * (ν * Qn ^ 4) := by omega
  have h8 : (l : ℝ) ≤ ((2 * (ν * Qn ^ 4) : ℕ) : ℝ) := by exact_mod_cast h7
  push_cast at h8; linarith

/-- **Section 4.4 with the end of Section 4.1**, from the path lemmas, the bound of the dense labels
and equation (4.3). -/
theorem cellSparse_of (hM : MovePaths) (hH : HolePaths) (hCD : CellDense) (hCV : CellVar) :
    CellSparse := by
  obtain ⟨Cm, C, hC, hY⟩ := meanY_le hH hM hCD hCV
  obtain ⟨Cv, hCv, hvar⟩ := hCV
  refine ⟨80 * C + 4 * Cv, by positivity, ?_⟩
  intro δ hδ hδ4
  refine ⟨1, le_rfl, fun b hb => ?_⟩
  obtain ⟨ϑ₁, hϑ0, hsϑ⟩ : ∃ ϑ₁ : ℝ, 0 < ϑ₁ ∧ Real.sqrt ϑ₁ = δ ^ 2 / 17 :=
    ⟨(δ ^ 2 / 17) ^ 2, by positivity, Real.sqrt_sq (by positivity)⟩
  obtain ⟨ε, hε0, e1, e2, e3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ^ 2 / 4 ∧ ε ≤ 1 / 1000 ∧
      20625 * (16 * (b : ℝ) + 5 * (4 * (b : ℝ) + 2 * Cm + 1) ^ 2) * ε ≤ ϑ₁ := by
    have hP : 0 ≤ 20625 * (16 * (b : ℝ) + 5 * (4 * (b : ℝ) + 2 * Cm + 1) ^ 2) := by positivity
    generalize 20625 * (16 * (b : ℝ) + 5 * (4 * (b : ℝ) + 2 * Cm + 1) ^ 2) = P at *
    have hP1 : 0 < P + 1 := by linarith
    refine ⟨min (min (δ ^ 2 / 4) (1 / 1000)) (ϑ₁ / (P + 1)),
      lt_min (lt_min (by positivity) (by norm_num)) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    calc P * min (min (δ ^ 2 / 4) (1 / 1000)) (ϑ₁ / (P + 1)) ≤ P * (ϑ₁ / (P + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hP
      _ = ϑ₁ * (P / (P + 1)) := by ring
      _ ≤ ϑ₁ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hP1).mpr (by linarith)) hϑ0.le
      _ = ϑ₁ := mul_one _
  obtain ⟨l₀, hl₀⟩ := eventually_small hε0
  refine ⟨max l₀ 3, fun l hl L₁ L₂ hs g hg hsupp => ?_⟩
  obtain ⟨hX, hw, hu⟩ := hl₀ l (le_trans (le_max_left _ _) hl)
  have hl3 := hs.three
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
  have hl0 : (0 : ℝ) < l := by linarith
  obtain ⟨hQ1, hQ2⟩ := log_bounds (by omega : 0 < l) hX
  obtain ⟨K, hK1, hK2, hKQ⟩ := scales l L₁ L₂ hs
  have hτe : tau l = 4 * (Real.log (l : ℝ))⁻¹ ^ 6 := by unfold tau; ring
  have hX0 : 0 < Real.log (l : ℝ) := by linarith
  have hXw : Real.log (l : ℝ) * (Real.log (l : ℝ))⁻¹ = 1 := mul_inv_cancel₀ hX0.ne'
  have hw0 : 0 < (Real.log (l : ℝ))⁻¹ := inv_pos.mpr hX0
  have hu' : Real.log (l : ℝ) ^ 4 ≤ ε * l := (div_le_iff₀ hl0).mp hu
  have hQ3n : 3 ≤ Nat.log 2 l + 3 := Nat.le_add_left _ _
  generalize Nat.log 2 l + 3 = Qn at *
  generalize Real.log (l : ℝ) = X at *
  generalize X⁻¹ = w at *
  generalize tau l = τ at *
  obtain ⟨⟨hτ0, hτδ, hτ8, hτl⟩, q2, hlδ, h1z, hwδ⟩ :=
    small_facts hδ hδ4 hε0 e1 e2 hX hXw hw0 hw hl1 hu' hτe
  have hQ3 : (3 : ℝ) ≤ (Qn : ℝ) := by exact_mod_cast hQ3n
  have hQ0 : (0 : ℝ) < (Qn : ℝ) := by linarith
  have hQ4 : (Qn : ℝ) ^ 4 ≤ 625 * X ^ 4 := by
    calc (Qn : ℝ) ^ 4 ≤ (5 * X) ^ 4 := pow_le_pow_left₀ hQ0.le hQ2 4
      _ = _ := by ring
  have hQl : (Qn : ℝ) ^ 4 ≤ l := by
    have h1 : ε * l ≤ 1 / 1000 * l := mul_le_mul_of_nonneg_right e2 hl0.le
    linarith
  obtain ⟨ν, hν1, hν4l, hνu, hνl⟩ := choose_nu hQ3n (by exact_mod_cast hQl)
  have hν0 : (0 : ℝ) < ν := by exact_mod_cast hν1
  have hν4 : ∀ a, 4 * ν ≤ 2 ^ K a := by
    intro a
    have h1 : l ≤ side L₁ L₂ a := by fin_cases a; exacts [hs.lo₁, hs.lo₂]
    exact hν4l.trans (h1.trans (hK1 a))
  have hcard := bad_small hs b Cm ν K hν1 hK1 hK2 hνl (fun a => by exact_mod_cast hKQ a) hQ3 hQ4
    hu' q2 hτ0.le hε0.le e3
  have hδ2 : δ ^ 2 ≤ 1 / 16 := by nlinarith
  have hδ1 : δ ^ 2 ≤ δ := by nlinarith
  have hmY := hY l L₁ L₂ hs b ν Qn K hb hK1 hK2 hν4 hKQ τ ϑ₁ hτl hτ8 hϑ0
    (by rw [hsϑ]; linarith) (by rw [hsϑ]; linarith) hcard g hg hsupp
  have hs17 : Real.sqrt (17 * Real.sqrt ϑ₁) = δ := by
    rw [hsϑ, show 17 * (δ ^ 2 / 17) = δ ^ 2 by ring, Real.sqrt_sq hδ.le]
  rw [hs17] at hmY
  obtain ⟨v1, v2⟩ := hvar l L₁ L₂ hs τ hτl (by linarith) g (fun x B h => hg.off x B (Or.inl h)) hsupp
  have hD0 : 0 < L₁ * L₂ := Nat.mul_pos (by have := hs.lo₁; omega) (by have := hs.lo₂; omega)
  have hsing := cellSing_le_mean (fun x B h => hg.off x B (Or.inl h)) hτ0.le hD0 hsupp
  have hG0 : 0 ≤ cellG b τ g := by
    unfold cellG
    refine Finset.sum_nonneg fun _ _ => ?_
    split_ifs
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    · exact le_rfl
  exact total_le hC hCv (by positivity) hG0 (edgeKin_nonneg g) hτ0.le (hτδ.trans hδ1)
    (Real.sqrt_le_iff.mpr ⟨hδ.le, hτδ⟩) h1z
    (lines_small hl0 hν0 hQ0 hXw hw0 hQ1 hνu hwδ) hsing hmY v1 v2

end SquareTJ.CrudeSinglet
