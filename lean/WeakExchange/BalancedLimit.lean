-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.BalancedLimitDispersion
public import WeakExchange.SlowScale
public import WeakExchange.ScaleTest
import Mathlib

/-!
# Convergence of the balanced threshold and diagonalized scale selection

For fixed dyadic block count `n ≥ 1`, any scale choice `s ≥ 1` with `(2 ^ n * s) / R → 0`
as `R → ∞` makes the rescaled balanced threshold `R² μ` converge to `kappaConst d`,
in both dimensions three and two. Choosing a slowly shrinking dyadic scale `s(R) = 2 ^ m(R)`
by diagonalization over the nonuniform-in-`n` smallness thresholds simultaneously ensures
`s(R) → ∞`, `(2 ^ n * s(R)) / R → 0`, `R² μ(R) → kappaConst d`, and the admissibility
hypotheses of `lemma_4_1`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Balanced

open Filter Topology HubbardCoexistence HubbardFerro HubbardFerro.Excess HubbardSurface MeasureTheory
open HubbardTexture (TorMom)

/-- Any threshold `μ` satisfying `balanced d R μ n s` at `R > 0` is strictly positive. -/
lemma pos_of_balanced (d : Dim) {R μ : ℝ} (hR : 0 < R) {n s : ℕ}
    (hb : balanced d R μ n s) : 0 < μ := by
  by_contra hle
  push Not at hle
  have hzero : (fun p : TorMom d.toNat => negPartE d n s μ p) = fun _ => 0 := by
    funext p
    unfold negPartE
    exact max_eq_left (by linarith [multiW_nonneg d n s p])
  unfold balanced at hb
  rw [hzero, integral_zero, mul_zero] at hb
  have ha : 0 < exchangeDensity d.toNat / R ^ d.toNat := by
    have := Sec1.exchangeDensity_pos d
    positivity
  linarith

/-- The unique balanced threshold `μ` in lattice units for `R > 0` (and `0` for `R ≤ 0`). -/
def balancedMu (d : Dim) (R : ℝ) (n s : ℕ) : ℝ :=
  if hR : 0 < R then (exists_balanced d R hR n s).choose else 0

lemma balancedMu_pos (d : Dim) {R : ℝ} (hR : 0 < R) (n s : ℕ) :
    0 < balancedMu d R n s := by
  unfold balancedMu
  rw [dite_eq_left hR]
  exact (exists_balanced d R hR n s).choose_spec.1.1

lemma balanced_balancedMu (d : Dim) {R : ℝ} (hR : 0 < R) (n s : ℕ) :
    balanced d R (balancedMu d R n s) n s := by
  unfold balancedMu
  rw [dite_eq_left hR]
  exact (exists_balanced d R hR n s).choose_spec.1.2

lemma eq_balancedMu_of_balanced (d : Dim) {R μ : ℝ} (hR : 0 < R) {n s : ℕ}
    (hb : balanced d R μ n s) : μ = balancedMu d R n s := by
  have hμ := pos_of_balanced d hR hb
  unfold balancedMu
  rw [dite_eq_left hR]
  exact (exists_balanced d R hR n s).choose_spec.2 μ ⟨hμ, hb⟩

lemma balanced_iff_trialNegPartIntegral (d : Dim) {R μ : ℝ} (hR : 0 < R) (n s : ℕ) :
    balanced d R μ n s ↔
      trialNegPartIntegral d R n s (R ^ 2 * μ) = exchangeDensity d.toNat := by
  rw [trialNegPartIntegral_eq_negPartE d hR n s (R ^ 2 * μ),
    mul_div_cancel_left₀ μ (by positivity : R ^ 2 ≠ 0)]
  unfold balanced
  have hRd : 0 < R ^ d.toNat := pow_pos hR _
  constructor
  · intro h
    rw [h, mul_div_cancel₀ _ hRd.ne']
  · intro h
    rw [eq_div_iff hRd.ne', mul_comm]
    exact h

/-- Quantitative convergence of `R² μ` to `kappaConst d`, uniformly over all `n ≥ 1` and `s ≥ 1`:
for every tolerance `ζ > 0`, there are `R₀ ≥ 1` and `ε₀ > 0` (independent of `n` and `s`) such
that whenever `R ≥ R₀`, `1 ≤ n`, `1 ≤ s`, and `(2 ^ n * s) / R ≤ ε₀`, every balanced `μ`
satisfies `|R² μ - kappaConst d| < ζ`. -/
theorem balanced_rescaled_approx (d : Dim) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ R₀ ε₀ : ℝ, 1 ≤ R₀ ∧ 0 < ε₀ ∧
      ∀ (R μ : ℝ) (n s : ℕ), R₀ ≤ R → 1 ≤ n → 1 ≤ s → ((2 ^ n * s : ℕ) : ℝ) / R ≤ ε₀ →
        balanced d R μ n s → |R ^ 2 * μ - kappaConst d| < ζ := by
  have hκ := Sec1.kappaConst_pos d
  have hL := Sec1.fermiL1_pos d
  have hd := Sec1.dim_toReal_pos d
  have ha_eq := Sec1.L_one_mul_kappa_rpow_eq_a d
  let e : ℝ := 1 + d.toReal / 2
  have he : 0 < e := by unfold e; positivity
  let κ_lo : ℝ := max (kappaConst d / 2) (kappaConst d - ζ / 2)
  let κ_hi : ℝ := kappaConst d + ζ / 2
  have hκ_lo_pos : 0 < κ_lo := lt_of_lt_of_le (half_pos hκ) (le_max_left _ _)
  have hκ_lo_lt : κ_lo < kappaConst d := max_lt (half_lt_self hκ) (by linarith)
  have hκ_hi_pos : 0 < κ_hi := by unfold κ_hi; linarith
  have hκ_hi_gt : kappaConst d < κ_hi := by unfold κ_hi; linarith
  have hlo_val : fermiL1 d * κ_lo ^ e < exchangeDensity d.toNat := by
    rw [← ha_eq]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hκ_lo_pos.le hκ_lo_lt he) hL
  have hhi_val : exchangeDensity d.toNat < fermiL1 d * κ_hi ^ e := by
    rw [← ha_eq]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hκ.le hκ_hi_gt he) hL
  let Δ_lo : ℝ := exchangeDensity d.toNat - fermiL1 d * κ_lo ^ e
  let Δ_hi : ℝ := fermiL1 d * κ_hi ^ e - exchangeDensity d.toNat
  have hΔ_lo : 0 < Δ_lo := sub_pos.mpr hlo_val
  have hΔ_hi : 0 < Δ_hi := sub_pos.mpr hhi_val
  obtain ⟨R₁, ε₁, hR₁, hε₁, hap₁⟩ := trial_negPart_approx d hκ_lo_pos.le hΔ_lo
  obtain ⟨R₂, ε₂, hR₂, hε₂, hap₂⟩ := trial_negPart_approx d hκ_hi_pos.le hΔ_hi
  refine ⟨max R₁ R₂, min ε₁ ε₂, hR₁.trans (le_max_left _ _), lt_min hε₁ hε₂,
    fun R μ n s hR hn hs hstop hb => ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le one_pos ((hR₁.trans (le_max_left _ _)).trans hR)
  have hbal := (balanced_iff_trialNegPartIntegral d hR0 n s).mp hb
  have h1 := (abs_lt.mp (hap₁ R n s ((le_max_left _ _).trans hR) hn hs (hstop.trans (min_le_left _ _)))).2
  have h2 := (abs_lt.mp (hap₂ R n s ((le_max_right _ _).trans hR) hn hs (hstop.trans (min_le_right _ _)))).1
  have hlt_a : trialNegPartIntegral d R n s κ_lo < exchangeDensity d.toNat := by
    unfold Δ_lo at h1; linarith
  have hgt_a : exchangeDensity d.toNat < trialNegPartIntegral d R n s κ_hi := by
    unfold Δ_hi at h2; linarith
  have hgt_lo : κ_lo < R ^ 2 * μ := by
    by_contra hcon
    push Not at hcon
    have hm := trialNegPartIntegral_mono d hR0.le n s hcon
    linarith
  have hlt_hi : R ^ 2 * μ < κ_hi := by
    by_contra hcon
    push Not at hcon
    have hm := trialNegPartIntegral_mono d hR0.le n s hcon
    linarith
  have hlo_sub : kappaConst d - ζ < κ_lo :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  rw [abs_lt]
  exact ⟨by linarith, by unfold κ_hi at hlt_hi; linarith⟩

/-- Convergence `R² μ → kappaConst d` along any filter where `R → ∞`, `1 ≤ n`, `1 ≤ s`,
`(2 ^ n * s) / R → 0`, and `balanced d R μ n s` holds eventually (allowing `n` to vary). -/
theorem tendsto_balanced_rescaled_var {α : Type*} {l : Filter α} (d : Dim)
    {R μ : α → ℝ} {n s : α → ℕ}
    (hR : Tendsto R l atTop)
    (hn : ∀ᶠ x in l, 1 ≤ n x)
    (hs : ∀ᶠ x in l, 1 ≤ s x)
    (hstop : Tendsto (fun x => ((2 ^ n x * s x : ℕ) : ℝ) / R x) l (𝓝 0))
    (hbal : ∀ᶠ x in l, balanced d (R x) (μ x) (n x) (s x)) :
    Tendsto (fun x => (R x) ^ 2 * μ x) l (𝓝 (kappaConst d)) := by
  rw [Metric.tendsto_nhds]
  intro ζ hζ
  obtain ⟨R₀, ε₀, _, hε₀, happr⟩ := balanced_rescaled_approx d hζ
  have hev_stop : ∀ᶠ x in l, ((2 ^ n x * s x : ℕ) : ℝ) / R x ≤ ε₀ := by
    filter_upwards [hstop.eventually (Metric.ball_mem_nhds 0 hε₀)] with x hx
    change dist (((2 ^ n x * s x : ℕ) : ℝ) / R x) 0 < ε₀ at hx
    rw [Real.dist_eq, sub_zero] at hx
    exact (le_abs_self _).trans hx.le
  filter_upwards [hR.eventually_ge_atTop R₀, hn, hs, hev_stop, hbal] with x hxR hxn hxs hxstop hxb
  rw [Real.dist_eq]
  exact happr (R x) (μ x) (n x) (s x) hxR hxn hxs hxstop hxb

/-- Convergence `R² μ → kappaConst d` for fixed `n ≥ 1` along any filter where `R → ∞`,
`1 ≤ s`, `(2 ^ n * s) / R → 0`, and `balanced d R μ n s` holds eventually. -/
theorem tendsto_balanced_rescaled {α : Type*} {l : Filter α} (d : Dim) {n : ℕ} (hn : 1 ≤ n)
    {R μ : α → ℝ} {s : α → ℕ}
    (hR : Tendsto R l atTop)
    (hs : ∀ᶠ x in l, 1 ≤ s x)
    (hstop : Tendsto (fun x => ((2 ^ n * s x : ℕ) : ℝ) / R x) l (𝓝 0))
    (hbal : ∀ᶠ x in l, balanced d (R x) (μ x) n (s x)) :
    Tendsto (fun x => (R x) ^ 2 * μ x) l (𝓝 (kappaConst d)) :=
  tendsto_balanced_rescaled_var d hR (Eventually.of_forall fun _ => hn) hs hstop hbal

/-- Convergence `R² * balancedMu d R n s → kappaConst d` along any filter where `R → ∞`,
`1 ≤ s`, and `(2 ^ n * s) / R → 0`. -/
theorem tendsto_balancedMu_rescaled {α : Type*} {l : Filter α} (d : Dim) {n : ℕ} (hn : 1 ≤ n)
    {R : α → ℝ} {s : α → ℕ}
    (hR : Tendsto R l atTop)
    (hs : ∀ᶠ x in l, 1 ≤ s x)
    (hstop : Tendsto (fun x => ((2 ^ n * s x : ℕ) : ℝ) / R x) l (𝓝 0)) :
    Tendsto (fun x => (R x) ^ 2 * balancedMu d (R x) n (s x)) l (𝓝 (kappaConst d)) := by
  refine tendsto_balanced_rescaled d hn hR hs hstop ?_
  filter_upwards [hR.eventually_gt_atTop 0] with x hxR
  exact balanced_balancedMu d hxR n (s x)

/-- Dimension-three specialization of `tendsto_balanced_rescaled`. -/
theorem tendsto_balanced_rescaled_d3 {α : Type*} {l : Filter α} {n : ℕ} (hn : 1 ≤ n)
    {R μ : α → ℝ} {s : α → ℕ}
    (hR : Tendsto R l atTop)
    (hs : ∀ᶠ x in l, 1 ≤ s x)
    (hstop : Tendsto (fun x => ((2 ^ n * s x : ℕ) : ℝ) / R x) l (𝓝 0))
    (hbal : ∀ᶠ x in l, balanced .d3 (R x) (μ x) n (s x)) :
    Tendsto (fun x => (R x) ^ 2 * μ x) l (𝓝 (kappaConst .d3)) :=
  tendsto_balanced_rescaled .d3 hn hR hs hstop hbal

/-- Dimension-two specialization of `tendsto_balanced_rescaled`. -/
theorem tendsto_balanced_rescaled_d2 {α : Type*} {l : Filter α} {n : ℕ} (hn : 1 ≤ n)
    {R μ : α → ℝ} {s : α → ℕ}
    (hR : Tendsto R l atTop)
    (hs : ∀ᶠ x in l, 1 ≤ s x)
    (hstop : Tendsto (fun x => ((2 ^ n * s x : ℕ) : ℝ) / R x) l (𝓝 0))
    (hbal : ∀ᶠ x in l, balanced .d2 (R x) (μ x) n (s x)) :
    Tendsto (fun x => (R x) ^ 2 * μ x) l (𝓝 (kappaConst .d2)) :=
  tendsto_balanced_rescaled .d2 hn hR hs hstop hbal

/-! ### Slowly shrinking dyadic scale and diagonalization -/

private def minUpTo (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | j + 1 => min (minUpTo f j) (f (j + 1))

private lemma minUpTo_pos {f : ℕ → ℝ} :
    ∀ {k : ℕ}, (∀ j ≤ k, 0 < f j) → 0 < minUpTo f k
  | 0, h => h 0 le_rfl
  | k + 1, h => lt_min (minUpTo_pos fun j hj => h j (Nat.le_succ_of_le hj)) (h (k + 1) le_rfl)

private lemma minUpTo_le {f : ℕ → ℝ} :
    ∀ {k j : ℕ}, j ≤ k → minUpTo f k ≤ f j
  | 0, _, hj => by
    have : _ = 0 := Nat.eq_zero_of_le_zero hj
    subst this
    exact le_rfl
  | k + 1, j, hj => by
    rcases Nat.of_le_succ hj with h | rfl
    · exact (min_le_left _ _).trans (minUpTo_le h)
    · exact min_le_right _ _

private def nearPow2Exp (X : ℝ) : ℕ :=
  if h : 1 ≤ X then (exists_nat_pow_near h one_lt_two).choose else 0

private def greatestIdx (RSeq : ℕ → ℝ) (R : ℝ) : ℕ :=
  open Classical in
  Nat.findGreatest (fun j => RSeq j ≤ R) ⌊R⌋₊

private lemma greatestIdx_spec {RSeq : ℕ → ℝ} {R : ℝ} (hR : RSeq 0 ≤ R) :
    RSeq (greatestIdx RSeq R) ≤ R := by
  unfold greatestIdx
  open Classical in
  exact Nat.findGreatest_spec (P := fun j => RSeq j ≤ R) (Nat.zero_le ⌊R⌋₊) hR

private lemma le_greatestIdx {RSeq : ℕ → ℝ} (J : ℕ) {R : ℝ}
    (hR : max (RSeq J) (J : ℝ) ≤ R) : J ≤ greatestIdx RSeq R := by
  open Classical in
  have h1 : (J : ℝ) ≤ R := (le_max_right _ _).trans hR
  exact Nat.le_findGreatest (Nat.le_floor h1) ((le_max_left _ _).trans hR)

private lemma nearPow2Exp_bounds {X : ℝ} (hX : 1 ≤ X) :
    (2 : ℝ) ^ nearPow2Exp X ≤ X ∧ X < 2 * (2 : ℝ) ^ nearPow2Exp X := by
  unfold nearPow2Exp
  rw [dite_eq_left hX]
  obtain ⟨h1, h2⟩ := (exists_nat_pow_near hX one_lt_two).choose_spec
  rw [pow_succ'] at h2
  exact ⟨h1, h2⟩

private lemma dyadic_window_match {R μ κ η_k : ℝ} {n s : ℕ}
    (hR : 0 < R) (hμ : 0 < μ) (hκ : 0 < κ) (hη : 0 < η_k)
    (hclose : |R ^ 2 * μ - κ| < κ / 10)
    (hlo : (3 / 8 : ℝ) * η_k < Real.sqrt κ * ((2 ^ n * s : ℕ) : ℝ) / R)
    (hhi : Real.sqrt κ * ((2 ^ n * s : ℕ) : ℝ) / R ≤ (3 / 4 : ℝ) * η_k) :
    ∃ e : ℝ, (e = (15 / 16 : ℝ) * η_k ∨ e = (5 / 8 : ℝ) * η_k) ∧
      0 < e ∧ e ≤ η_k ∧
      e / 2 ≤ Real.sqrt μ * (2 ^ n * s) ∧
      Real.sqrt μ * (2 ^ n * s) ≤ e := by
  have hsκ : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hbounds := abs_lt.mp hclose
  have hsq_lo : ((5 / 6 : ℝ) * Real.sqrt κ) ^ 2 ≤ (R * Real.sqrt μ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hκ.le, Real.sq_sqrt hμ.le]
    linarith
  have hsq_hi : (R * Real.sqrt μ) ^ 2 ≤ ((10 / 9 : ℝ) * Real.sqrt κ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hκ.le, Real.sq_sqrt hμ.le]
    linarith
  have hRμ_lo : (5 / 6 : ℝ) * Real.sqrt κ ≤ R * Real.sqrt μ :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_lo
  have hRμ_hi : R * Real.sqrt μ ≤ (10 / 9 : ℝ) * Real.sqrt κ :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_hi
  let z : ℝ := Real.sqrt κ * ((2 ^ n * s : ℕ) : ℝ) / R
  have hz_pos : 0 < z := lt_trans (by positivity) hlo
  have hprod_eq : Real.sqrt μ * (2 ^ n * s) = (R * Real.sqrt μ / Real.sqrt κ) * z := by
    unfold z
    push_cast
    field_simp [hR.ne', hsκ.ne']
  have hfac_lo : (5 / 6 : ℝ) ≤ R * Real.sqrt μ / Real.sqrt κ :=
    (le_div_iff₀ hsκ).mpr hRμ_lo
  have hfac_hi : R * Real.sqrt μ / Real.sqrt κ ≤ (10 / 9 : ℝ) :=
    (div_le_iff₀ hsκ).mpr hRμ_hi
  have hm_lo : (5 / 6 : ℝ) * z ≤ Real.sqrt μ * (2 ^ n * s) := by
    rw [hprod_eq]
    exact mul_le_mul_of_nonneg_right hfac_lo hz_pos.le
  have hm_hi : Real.sqrt μ * (2 ^ n * s) ≤ (10 / 9 : ℝ) * z := by
    rw [hprod_eq]
    exact mul_le_mul_of_nonneg_right hfac_hi hz_pos.le
  by_cases hz : z ≤ (9 / 16 : ℝ) * η_k
  · refine ⟨(5 / 8 : ℝ) * η_k, Or.inr rfl, by positivity, by linarith, ?_, ?_⟩
    · linarith
    · linarith
  · push Not at hz
    refine ⟨(15 / 16 : ℝ) * η_k, Or.inl rfl, by positivity, by linarith, ?_, ?_⟩
    · linarith
    · linarith

/-- Master diagonalization theorem for a slowly shrinking dyadic scale `s R = 2 ^ m R`.
Given any countable family of admissibility bounds `(η_bound k, μ_bound k)`, there is a
dyadic exponent `m : ℝ → ℕ` such that `s R = 2 ^ m R` satisfies `s R → ∞`,
`(2 ^ n * s R) / R → 0`, `R² * balancedMu d R n (s R) → kappaConst d`, and for every
index `k` eventually supplies an admissible parameter `η ∈ (0, η_bound k]` with
`μ ≤ μ_bound k η` and `η / 2 ≤ √μ * (2 ^ n * s R) ≤ η`. -/
theorem exists_dyadic_balanced_scale (d : Dim) {n : ℕ} (hn : 1 ≤ n)
    (η_bound : ℕ → ℝ) (hη_bound : ∀ k, 0 < η_bound k)
    (μ_bound : ℕ → ℝ → ℝ)
    (hμ_bound : ∀ k η, 0 < η → η ≤ η_bound k → 0 < μ_bound k η) :
    ∃ s m : ℝ → ℕ,
      (∀ R, s R = 2 ^ m R) ∧
      (∀ R, 1 ≤ s R) ∧
      Tendsto s atTop atTop ∧
      Tendsto (fun R : ℝ => (s R : ℝ)) atTop atTop ∧
      Tendsto (fun R : ℝ => ((2 ^ n * s R : ℕ) : ℝ) / R) atTop (𝓝 0) ∧
      SlowScale n s ∧
      Tendsto (fun R : ℝ => R ^ 2 * balancedMu d R n (s R)) atTop (𝓝 (kappaConst d)) ∧
      (∀ μ : ℝ → ℝ, (∀ᶠ R in atTop, balanced d R (μ R) n (s R)) →
        Tendsto (fun R : ℝ => R ^ 2 * μ R) atTop (𝓝 (kappaConst d))) ∧
      (∀ k : ℕ, ∃ R_k : ℝ, 1 ≤ R_k ∧ ∀ (R μ : ℝ), R_k ≤ R →
        balanced d R μ n (s R) →
        0 < μ ∧ kappaConst d / 2 ≤ R ^ 2 * μ ∧ R ^ 2 * μ ≤ 2 * kappaConst d ∧
        ∃ η : ℝ, 0 < η ∧ η ≤ η_bound k ∧ η ≤ 1 / ((k : ℝ) + 1) ∧
          μ ≤ μ_bound k η ∧
          η / 2 ≤ Real.sqrt μ * (2 ^ n * s R) ∧
          Real.sqrt μ * (2 ^ n * s R) ≤ η) := by
  have hκ := Sec1.kappaConst_pos d
  have hsκ : 0 < Real.sqrt (kappaConst d) := Real.sqrt_pos.mpr hκ
  obtain ⟨R_bal, ε_bal, hR_bal, hε_bal, hbal_approx⟩ :=
    balanced_rescaled_approx d (ζ := kappaConst d / 10) (by positivity)
  -- Decreasing positive scale sequence `ηSeq k ≤ min (1 / (k + 1)) (min_{j ≤ k} η_bound j)`
  let ηSeq : ℕ → ℝ := fun k =>
    min (1 / ((k : ℝ) + 1)) (minUpTo η_bound k)
  have hηSeq_pos : ∀ k, 0 < ηSeq k := fun k =>
    lt_min (by positivity) (minUpTo_pos fun j _ => hη_bound j)
  have hηSeq_inv : ∀ k, ηSeq k ≤ 1 / ((k : ℝ) + 1) := fun _ => min_le_left _ _
  have hηSeq_bd : ∀ {k j : ℕ}, j ≤ k → ηSeq k ≤ η_bound j := fun hj =>
    (min_le_right _ _).trans (minUpTo_le hj)
  -- Two dyadic window witnesses at level `k`
  let e₀ : ℕ → ℝ := fun k => (15 / 16 : ℝ) * ηSeq k
  let e₁ : ℕ → ℝ := fun k => (5 / 8 : ℝ) * ηSeq k
  have he₀_pos : ∀ k, 0 < e₀ k := fun k => mul_pos (by norm_num) (hηSeq_pos k)
  have he₁_pos : ∀ k, 0 < e₁ k := fun k => mul_pos (by norm_num) (hηSeq_pos k)
  have he₀_le : ∀ k, e₀ k ≤ ηSeq k := fun k => by unfold e₀; linarith [hηSeq_pos k]
  have he₁_le : ∀ k, e₁ k ≤ ηSeq k := fun k => by unfold e₁; linarith [hηSeq_pos k]
  let μBar : ℕ → ℝ := fun k =>
    minUpTo (fun j => min (μ_bound j (e₀ k)) (μ_bound j (e₁ k))) k
  have hμBar_pos : ∀ k, 0 < μBar k := fun k =>
    minUpTo_pos fun j hj =>
      lt_min (hμ_bound j (e₀ k) (he₀_pos k) ((he₀_le k).trans (hηSeq_bd hj)))
        (hμ_bound j (e₁ k) (he₁_pos k) ((he₁_le k).trans (hηSeq_bd hj)))
  have hμBar_le₀ : ∀ {k j : ℕ}, j ≤ k → μBar k ≤ μ_bound j (e₀ k) := fun hj =>
    (minUpTo_le hj).trans (min_le_left _ _)
  have hμBar_le₁ : ∀ {k j : ℕ}, j ≤ k → μBar k ≤ μ_bound j (e₁ k) := fun hj =>
    (minUpTo_le hj).trans (min_le_right _ _)
  -- Starting index `K₀` ensuring `(3 / 4) * ηSeq k / √κ_d ≤ ε_bal` for all `k ≥ K₀`
  let K₀ : ℕ := ⌈1 / (Real.sqrt (kappaConst d) * ε_bal)⌉₊
  have hK₀_bal : ∀ k : ℕ, K₀ ≤ k →
      (3 / 4 : ℝ) * ηSeq k / Real.sqrt (kappaConst d) ≤ ε_bal := by
    intro k hk
    have hk_cast : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hceil : 1 / (Real.sqrt (kappaConst d) * ε_bal) ≤ (K₀ : ℝ) := Nat.le_ceil _
    have h1 : 1 ≤ ((k : ℝ) + 1) * (Real.sqrt (kappaConst d) * ε_bal) := by
      have hpos : 0 < Real.sqrt (kappaConst d) * ε_bal := mul_pos hsκ hε_bal
      have h2 := (div_le_iff₀ hpos).mp (hceil.trans (by linarith : (K₀ : ℝ) ≤ (k : ℝ) + 1))
      linarith
    have h3 : ηSeq k ≤ 1 / ((k : ℝ) + 1) := hηSeq_inv k
    rw [div_le_iff₀ hsκ]
    have h4 : (3 / 4 : ℝ) * ηSeq k ≤ 1 / ((k : ℝ) + 1) := by
      linarith [hηSeq_pos k]
    have h5 : (1 / ((k : ℝ) + 1)) ≤ ε_bal * Real.sqrt (kappaConst d) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  -- Monotone diverging threshold sequence `RSeq`
  let baseReq : ℕ → ℝ := fun j =>
    let k := K₀ + j
    max R_bal (max ((4 / 3 : ℝ) * Real.sqrt (kappaConst d) * (2 : ℝ) ^ n * (2 : ℝ) ^ (k + 1) / ηSeq k)
      (Real.sqrt (2 * kappaConst d / μBar k)))
  -- Hold the j-th window until the next inverse relative length is
  -- bounded by the corresponding root of R.
  let inverseSide (j : ℕ) : ℝ :=
    Real.sqrt (kappaConst d) * (2:ℝ)^n / ((3/8:ℝ) * ηSeq (K₀+j))
  let RReq (j : ℕ) := max (baseReq j) ((inverseSide j)^(j+1))
  let RSeq : ℕ → ℝ := fun j =>
    Nat.rec (RReq 0) (fun i prev => max (prev + 1) (RReq (i + 1))) j
  have hRReq_le : ∀ j, RReq j ≤ RSeq j := by
    intro j
    cases j with
    | zero => exact le_rfl
    | succ i => exact le_max_right _ _
  have hRSeq_mono : Monotone RSeq := by
    refine monotone_nat_of_le_succ fun i => ?_
    have : RSeq i + 1 ≤ RSeq (i + 1) := le_max_left _ _
    linarith
  -- Index and dyadic exponent functions of `R`
  let jIdx : ℝ → ℕ := greatestIdx RSeq
  let kIdx : ℝ → ℕ := fun R => K₀ + jIdx R
  let targetX : ℝ → ℝ := fun R =>
    (3 / 4 : ℝ) * ηSeq (kIdx R) * R / (Real.sqrt (kappaConst d) * (2 : ℝ) ^ n)
  let m : ℝ → ℕ := fun R => nearPow2Exp (targetX R)
  let s : ℝ → ℕ := fun R => 2 ^ m R
  have hs_ge1 : ∀ R, 1 ≤ s R := fun R => Nat.one_le_two_pow
  have hjIdx_spec : ∀ {R : ℝ}, RSeq 0 ≤ R → RSeq (jIdx R) ≤ R := fun hR =>
    greatestIdx_spec hR
  have hjIdx_ge : ∀ (J : ℕ) {R : ℝ}, max (RSeq J) (J : ℝ) ≤ R → J ≤ jIdx R := fun J {_} hR =>
    le_greatestIdx J hR
  have hjIdx_top : Tendsto jIdx atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro J
    exact ⟨max (RSeq J) (J : ℝ), fun R hR => hjIdx_ge J hR⟩
  have hcore : ∀ {R : ℝ}, RSeq 0 ≤ R →
      1 ≤ R ∧ R_bal ≤ R ∧
      2 ^ kIdx R ≤ s R ∧
      (3 / 8 : ℝ) * ηSeq (kIdx R) < Real.sqrt (kappaConst d) * ((2 ^ n * s R : ℕ) : ℝ) / R ∧
      Real.sqrt (kappaConst d) * ((2 ^ n * s R : ℕ) : ℝ) / R ≤ (3 / 4 : ℝ) * ηSeq (kIdx R) ∧
      ((2 ^ n * s R : ℕ) : ℝ) / R ≤ ε_bal ∧
      2 * kappaConst d / R ^ 2 ≤ μBar (kIdx R) := by
    intro R hR0
    have hRj : baseReq (jIdx R) ≤ R :=
      (le_max_left _ _).trans ((hRReq_le (jIdx R)).trans (hjIdx_spec hR0))
    have hRbal : R_bal ≤ R := (le_max_left _ _).trans hRj
    have hR1 : 1 ≤ R := hR_bal.trans hRbal
    have hRpos : 0 < R := lt_of_lt_of_le one_pos hR1
    have hX_ge : (2 : ℝ) ^ (kIdx R + 1) ≤ targetX R := by
      have h1 : (4 / 3 : ℝ) * Real.sqrt (kappaConst d) * (2 : ℝ) ^ n * (2 : ℝ) ^ (kIdx R + 1) /
          ηSeq (kIdx R) ≤ R :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hRj
      have hηp := hηSeq_pos (kIdx R)
      rw [div_le_iff₀ hηp] at h1
      unfold targetX
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hX1 : 1 ≤ targetX R := le_trans one_le_two
      (le_trans (by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (kIdx R + 1) :=
          pow_le_pow_right₀ one_le_two (by omega)
        norm_num at this
        exact this) hX_ge)
    have hpow := nearPow2Exp_bounds hX1
    have hs_cast : ((s R : ℕ) : ℝ) = (2 : ℝ) ^ m R := by unfold s; push_cast; rfl
    change (2 : ℝ) ^ m R ≤ targetX R ∧ targetX R < 2 * (2 : ℝ) ^ m R at hpow
    rw [← hs_cast] at hpow
    have hs_pow : 2 ^ kIdx R ≤ s R := by
      have h2k : 2 * (2 : ℝ) ^ kIdx R < 2 * (s R : ℝ) := by
        rw [pow_succ'] at hX_ge
        linarith [hpow.2]
      have hlt : (2 : ℝ) ^ kIdx R < (s R : ℝ) := by linarith
      exact_mod_cast hlt.le
    have hden_pos : 0 < Real.sqrt (kappaConst d) * (2 : ℝ) ^ n := by positivity
    have hlo_z : (3 / 8 : ℝ) * ηSeq (kIdx R) <
        Real.sqrt (kappaConst d) * ((2 ^ n * s R : ℕ) : ℝ) / R := by
      have h1 := hpow.2
      unfold targetX at h1
      rw [div_lt_iff₀ hden_pos] at h1
      rw [lt_div_iff₀ hRpos]
      push_cast
      linarith
    have hhi_z : Real.sqrt (kappaConst d) * ((2 ^ n * s R : ℕ) : ℝ) / R ≤
        (3 / 4 : ℝ) * ηSeq (kIdx R) := by
      have h1 := hpow.1
      unfold targetX at h1
      rw [le_div_iff₀ hden_pos] at h1
      rw [div_le_iff₀ hRpos]
      push_cast
      linarith
    have hstop_le : ((2 ^ n * s R : ℕ) : ℝ) / R ≤ (3 / 4 : ℝ) * ηSeq (kIdx R) / Real.sqrt (kappaConst d) := by
      rw [le_div_iff₀ hsκ]
      have : (((2 ^ n * s R : ℕ) : ℝ) / R) * Real.sqrt (kappaConst d) =
          Real.sqrt (kappaConst d) * ((2 ^ n * s R : ℕ) : ℝ) / R := by ring
      linarith
    have hstop_bal : ((2 ^ n * s R : ℕ) : ℝ) / R ≤ ε_bal :=
      hstop_le.trans (hK₀_bal (kIdx R) (Nat.le_add_right K₀ _))
    have hμ_le : 2 * kappaConst d / R ^ 2 ≤ μBar (kIdx R) := by
      have hsq : Real.sqrt (2 * kappaConst d / μBar (kIdx R)) ≤ R :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hRj
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
      rw [Real.sq_sqrt (div_nonneg (by positivity) (hμBar_pos _).le)] at h1
      rw [div_le_iff₀ (hμBar_pos _)] at h1
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact ⟨hR1, hRbal, hs_pow, hlo_z, hhi_z, hstop_bal, hμ_le⟩
  -- Limit properties of `s R`
  have hs_top : Tendsto s atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨max (RSeq 0) (max (RSeq B) (B : ℝ)), fun R hR => ?_⟩
    have hc := hcore ((le_max_left _ _).trans hR)
    have hjB : B ≤ jIdx R := hjIdx_ge B ((le_max_right _ _).trans hR)
    have hkB : B ≤ kIdx R := le_trans hjB (Nat.le_add_left _ _)
    exact le_trans (le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_right (by norm_num) hkB)) hc.2.2.1
  have hs_real_top : Tendsto (fun R : ℝ => (s R : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs_top
  have hstop_zero : Tendsto (fun R : ℝ => ((2 ^ n * s R : ℕ) : ℝ) / R) atTop (𝓝 0) := by
    have hupper : Tendsto (fun R : ℝ =>
        (3 / 4 : ℝ) / (Real.sqrt (kappaConst d) * (((jIdx R : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ => (3 / 4 : ℝ) / (Real.sqrt (kappaConst d) * ((j : ℝ) + 1)))
          atTop (𝓝 0) := by
        have hmul : Tendsto (fun j : ℕ => Real.sqrt (kappaConst d) * ((j : ℝ) + 1)) atTop atTop :=
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul_atTop hsκ
        simpa using tendsto_const_nhds.div_atTop hmul
      exact h1.comp hjIdx_top
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      positivity
    · filter_upwards [eventually_ge_atTop (RSeq 0)] with R hR0
      have hc := hcore hR0
      have h1 : ((2 ^ n * s R : ℕ) : ℝ) / R ≤
          (3 / 4 : ℝ) * ηSeq (kIdx R) / Real.sqrt (kappaConst d) := by
        rw [le_div_iff₀ hsκ]
        have heq : (((2 ^ n * s R : ℕ) : ℝ) / R) * Real.sqrt (kappaConst d) =
            Real.sqrt (kappaConst d) * ((2 ^ n * s R : ℕ) : ℝ) / R := by ring
        rw [heq]
        exact hc.2.2.2.2.1
      have h2 : ηSeq (kIdx R) ≤ 1 / (((jIdx R : ℕ) : ℝ) + 1) := by
        refine (hηSeq_inv (kIdx R)).trans ?_
        have hle : ((jIdx R : ℕ) : ℝ) + 1 ≤ ((kIdx R : ℕ) : ℝ) + 1 := by
          unfold kIdx; push_cast; linarith [Nat.cast_nonneg (α := ℝ) K₀]
        exact one_div_le_one_div_of_le
          (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos) hle
      calc ((2 ^ n * s R : ℕ) : ℝ) / R
          ≤ (3 / 4 : ℝ) * ηSeq (kIdx R) / Real.sqrt (kappaConst d) := h1
        _ ≤ (3 / 4 : ℝ) * (1 / (((jIdx R : ℕ) : ℝ) + 1)) / Real.sqrt (kappaConst d) := by
            gcongr
        _ = (3 / 4 : ℝ) / (Real.sqrt (kappaConst d) * (((jIdx R : ℕ) : ℝ) + 1)) := by
            field_simp [hsκ.ne']
  have hslow : SlowScale n s := by
    apply slow_of_lower n s jIdx hjIdx_top hstop_zero
    filter_upwards [eventually_ge_atTop (RSeq 0)] with R hR
    have hcoreR := hcore hR
    have hRpos := zero_lt_one.trans_le hcoreR.1
    have he := hηSeq_pos (kIdx R)
    have hi : 0 < inverseSide (jIdx R) := by
      change 0 < Real.sqrt (kappaConst d) * (2:ℝ)^n / ((3/8:ℝ) * ηSeq (kIdx R))
      positivity
    refine ⟨inverseSide (jIdx R),hi,
      (le_max_right _ _).trans ((hRReq_le (jIdx R)).trans (hjIdx_spec hR)),?_⟩
    have hlo := hcoreR.2.2.2.1
    push_cast at hlo
    change 1 ≤ Real.sqrt (kappaConst d) * (2:ℝ)^n / ((3/8:ℝ) * ηSeq (kIdx R)) * _
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
    exact hlo.le.trans (le_of_eq (by ring))
  have hbalMu_lim : Tendsto (fun R : ℝ => R ^ 2 * balancedMu d R n (s R)) atTop (𝓝 (kappaConst d)) :=
    tendsto_balancedMu_rescaled d hn tendsto_id (Eventually.of_forall hs_ge1) hstop_zero
  have hbal_any_lim : ∀ μ : ℝ → ℝ, (∀ᶠ R in atTop, balanced d R (μ R) n (s R)) →
      Tendsto (fun R : ℝ => R ^ 2 * μ R) atTop (𝓝 (kappaConst d)) := fun μ hμ =>
    tendsto_balanced_rescaled d hn tendsto_id (Eventually.of_forall hs_ge1) hstop_zero hμ
  refine ⟨s, m, fun _ => rfl, hs_ge1, hs_top, hs_real_top, hstop_zero, hslow, hbalMu_lim, hbal_any_lim,
    fun k => ?_⟩
  let R_k : ℝ := max (RSeq k) ((k : ℝ) + 1)
  have hRk1 : 1 ≤ R_k :=
    le_trans (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ (k : ℝ) + 1) (le_max_right _ _)
  refine ⟨R_k, hRk1, fun R μ hR hb => ?_⟩
  have hR0 : RSeq 0 ≤ R :=
    (hRSeq_mono (Nat.zero_le k)).trans ((le_max_left _ _).trans hR)
  obtain ⟨hR1, hRbal, _, hlo_z, hhi_z, hstop_bal, hμ_le⟩ := hcore hR0
  have hRpos : 0 < R := lt_of_lt_of_le one_pos hR1
  have hμ_pos : 0 < μ := pos_of_balanced d hRpos hb
  have hclose : |R ^ 2 * μ - kappaConst d| < kappaConst d / 10 :=
    hbal_approx R μ n (s R) hRbal hn (hs_ge1 R) hstop_bal hb
  have hclose_bds := abs_lt.mp hclose
  have hk_lo : kappaConst d / 2 ≤ R ^ 2 * μ := by linarith
  have hk_hi : R ^ 2 * μ ≤ 2 * kappaConst d := by linarith
  have hμ_div : μ ≤ 2 * kappaConst d / R ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hμ_bar : μ ≤ μBar (kIdx R) := hμ_div.trans hμ_le
  have hjk : k ≤ jIdx R := by
    refine hjIdx_ge k (max_le ((le_max_left _ _).trans hR) ?_)
    have : (k : ℝ) + 1 ≤ R := (le_max_right _ _).trans hR
    linarith
  have hkk : k ≤ kIdx R := le_trans hjk (Nat.le_add_left _ _)
  obtain ⟨η, hη_cases, hη_pos, hη_le_seq, hwin_lo, hwin_hi⟩ :=
    dyadic_window_match hRpos hμ_pos hκ (hηSeq_pos (kIdx R)) hclose hlo_z hhi_z
  have hη_bd_k : η ≤ η_bound k := hη_le_seq.trans (hηSeq_bd hkk)
  have hη_inv_k : η ≤ 1 / ((k : ℝ) + 1) := by
    refine (hη_le_seq.trans (hηSeq_inv (kIdx R))).trans ?_
    have : (k : ℝ) + 1 ≤ (kIdx R : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkk 1
    exact one_div_le_one_div_of_le (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos) this
  have hμ_adm_k : μ ≤ μ_bound k η := by
    rcases hη_cases with rfl | rfl
    · exact hμ_bar.trans (hμBar_le₀ hkk)
    · exact hμ_bar.trans (hμBar_le₁ hkk)
  exact ⟨hμ_pos, hk_lo, hk_hi, η, hη_pos, hη_bd_k, hη_inv_k, hμ_adm_k, hwin_lo, hwin_hi⟩

private lemma rescaled_fermiDensity (d : Dim) {R μ : ℝ} (hR : 0 < R) (hμ : 0 < μ) :
    R ^ d.toNat * fermiDensity d μ = fermiDensity d (R ^ 2 * μ) := by
  unfold fermiDensity
  have he : (R ^ 2 * μ) ^ (d.toReal / 2) = R ^ d.toNat * μ ^ (d.toReal / 2) := by
    rw [Real.mul_rpow (by positivity) hμ.le, ← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]
    have hd : (↑(2 : ℕ) : ℝ) * (d.toReal / 2) = (d.toNat : ℝ) := by
      cases d <;> norm_num [Dim.toReal, Dim.toNat]
    rw [hd, Real.rpow_natCast]
  rw [he]
  ring

/-- Section 4.1 diagonalized scale selection and `lemma_4_1`:
there is an absolute constant `c > 0` (independent of `n`, `R`, `μ`, `θ`, `Ω`, `χ`, `Γ`)
such that for every `n ≥ 1` there exist a dyadic scale `s : ℝ → ℕ`, an exponent `m : ℝ → ℕ`
with `s R = 2 ^ m R`, and a threshold `R₀ ≥ 1` satisfying:
- `s R → ∞` and `(2 ^ n * s R) / R → 0` as `R → ∞`,
- `R² * balancedMu d R n (s R) → kappaConst d` (and `R² * μ R → kappaConst d` for every
  eventually balanced `μ R`),
- `R^d * fermiRho d n (s R) (balancedMu d R n (s R)) → rhoStarConst d`,
- for all `R ≥ R₀`, `θ ≤ thetaVal d`, and balanced `μ`, the two-sided bounds
  `kappaConst d / 2 ≤ R² μ ≤ 2 * kappaConst d` and the exact lattice excess bound
  `c * integratedDefect d R μ n (s R) Ω χ Γ ≤ latticeEnergy d R μ θ n (s R) Ω χ Γ` hold. -/
theorem exists_balanced_scale_with (d : Dim) (T : ScaleTest) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ (s m : ℝ → ℕ) (R₀ : ℝ),
        T.passes n s ∧ 1 ≤ R₀ ∧
        (∀ R, s R = 2 ^ m R) ∧
        (∀ R, 1 ≤ s R) ∧
        Tendsto s atTop atTop ∧
        Tendsto (fun R : ℝ => (s R : ℝ)) atTop atTop ∧
        Tendsto (fun R : ℝ => ((2 ^ n * s R : ℕ) : ℝ) / R) atTop (𝓝 0) ∧
        SlowScale n s ∧
        Tendsto (fun R : ℝ => R ^ 2 * balancedMu d R n (s R)) atTop (𝓝 (kappaConst d)) ∧
        (∀ μ : ℝ → ℝ, (∀ᶠ R in atTop, balanced d R (μ R) n (s R)) →
          Tendsto (fun R : ℝ => R ^ 2 * μ R) atTop (𝓝 (kappaConst d))) ∧
        Tendsto (fun R : ℝ => R ^ d.toNat * fermiRho d n (s R) (balancedMu d R n (s R)))
          atTop (𝓝 (rhoStarConst d)) ∧
        ∀ (R μ θ : ℝ), R₀ ≤ R → θ ≤ thetaVal d →
          balanced d R μ n (s R) →
          0 < μ ∧ kappaConst d / 2 ≤ R ^ 2 * μ ∧ R ^ 2 * μ ≤ 2 * kappaConst d ∧
          ∀ (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
            (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
            (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) →
            IsAdmissibleGamma Ω χ Γ →
            c * integratedDefect d R μ n (s R) Ω χ Γ ≤
              latticeEnergy d R μ θ n (s R) Ω χ Γ := by
  obtain ⟨c, hc, h41⟩ := lemma_4_1 d
  refine ⟨c, hc, fun n hn => ?_⟩
  obtain ⟨η₄₁, hη₄₁, h41n⟩ := h41 n hn
  have hasymp : ∀ k : ℕ, ∃ η_a : ℝ, 0 < η_a ∧
      ∀ η : ℝ, 0 < η → η ≤ η_a → ∃ μ_a : ℝ, 0 < μ_a ∧
        ∀ (μ : ℝ) (s : ℕ), 0 < μ → μ ≤ μ_a → 1 ≤ s →
          η / 2 ≤ Real.sqrt μ * (2 ^ n * s) → Real.sqrt μ * (2 ^ n * s) ≤ η →
          |fermiRho d n s μ - fermiDensity d μ| ≤
            (1 / ((k : ℝ) + 1)) * fermiDensity d μ := by
    intro k
    obtain ⟨η_a, hη_a, ha⟩ :=
      fermi_rho_and_negE_asymp d n hn (ε := 1 / ((k : ℝ) + 1)) (by positivity)
    refine ⟨η_a, hη_a, fun η hη hηle => ?_⟩
    obtain ⟨μ_a, hμ_a, ha'⟩ := ha η hη hηle
    exact ⟨μ_a, hμ_a, fun μ s hμ hμle hs h1 h2 => (ha' μ s hμ hμle hs h1 h2).1⟩
  choose η_a hη_a h_a_rest using hasymp
  let η_bound : ℕ → ℝ := fun k => min η₄₁ (η_a k)
  have hη_bound : ∀ k, 0 < η_bound k := fun k => lt_min hη₄₁ (hη_a k)
  have hμ_ex : ∀ (k : ℕ) (η : ℝ), ∃ μ₀ : ℝ,
      0 < η → η ≤ η_bound k → 0 < μ₀ ∧
        (∀ (μ R θ : ℝ) (s : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ R → θ ≤ thetaVal d → 1 ≤ s →
          η / 2 ≤ Real.sqrt μ * (2 ^ n * s) → Real.sqrt μ * (2 ^ n * s) ≤ η →
          kappaConst d / 2 ≤ R ^ 2 * μ → R ^ 2 * μ ≤ 2 * kappaConst d →
          balanced d R μ n s →
          ∀ (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
            (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
            (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) →
            IsAdmissibleGamma Ω χ Γ →
            c * integratedDefect d R μ n s Ω χ Γ ≤ latticeEnergy d R μ θ n s Ω χ Γ) ∧
        (∀ (μ : ℝ) (s : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s →
          η / 2 ≤ Real.sqrt μ * (2 ^ n * s) → Real.sqrt μ * (2 ^ n * s) ≤ η →
          |fermiRho d n s μ - fermiDensity d μ| ≤
            (1 / ((k : ℝ) + 1)) * fermiDensity d μ) := by
    intro k η
    by_cases h : 0 < η ∧ η ≤ η_bound k
    · obtain ⟨μ₁, hμ₁, hm₁⟩ := h41n η h.1 (h.2.trans (min_le_left _ _))
      obtain ⟨μ₂, hμ₂, hm₂⟩ := h_a_rest k η h.1 (h.2.trans (min_le_right _ _))
      refine ⟨min μ₁ μ₂, fun _ _ => ⟨lt_min hμ₁ hμ₂, ?_, ?_⟩⟩
      · intro μ R θ s hμ hμle
        exact hm₁ μ R θ s hμ (hμle.trans (min_le_left _ _))
      · intro μ s hμ hμle
        exact hm₂ μ s hμ (hμle.trans (min_le_right _ _))
    · exact ⟨1, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose μ_bound hμ_spec using hμ_ex
  -- Add the tests at the same annulus sizes as the dispersion estimates.
  have hex (k : ℕ) (η : ℝ) : ∃ u : ℝ, 0 < u ∧ (0 < η →
      ∀ (R μ : ℝ) (s : ℕ), 1 ≤ R → 0 < μ → μ ≤ u →
        kappaConst d / 2 ≤ R^2 * μ → R^2 * μ ≤ 2 * kappaConst d →
        η/2 ≤ Real.sqrt μ * (2^n * s) → T.holds n k R s) := by
    by_cases hη : 0 < η
    · obtain ⟨u,hu,h⟩ := T.threshold d hn k hη
      exact ⟨u,hu,fun _ => h⟩
    · exact ⟨1,one_pos,fun e => (hη e).elim⟩
  choose u hu htest using hex
  obtain ⟨s, m, hsm, hs_ge1, hs_top, hs_real_top, hstop_zero, hslow, hbalMu_lim, hbal_any_lim, hdiag⟩ :=
    exists_dyadic_balanced_scale d hn η_bound hη_bound (fun k η => min (μ_bound k η) (u k η))
      (fun k η h1 h2 => lt_min (hμ_spec k η h1 h2).1 (hu k η))
  have hpass : T.passes n s := by
    intro k
    obtain ⟨r,hr,h⟩ := hdiag k
    filter_upwards [eventually_ge_atTop r] with R hR
    have hrR := hr.trans hR
    obtain ⟨hm,h₁,h₂,η,he,_,_,hu',hw,_⟩ :=
      h R _ hR (balanced_balancedMu d (zero_lt_one.trans_le hrR) n (s R))
    exact htest k η he R _ _ hrR hm (le_min_iff.mp hu').2 h₁ h₂ hw
  obtain ⟨R₀, hR₀, hdiag0⟩ := hdiag 0
  -- Convergence of `R^d * fermiRho d n (s R) (balancedMu d R n (s R)) → rhoStarConst d`
  have hrho_lim : Tendsto (fun R : ℝ => R ^ d.toNat * fermiRho d n (s R) (balancedMu d R n (s R)))
      atTop (𝓝 (rhoStarConst d)) := by
    have hκ := Sec1.kappaConst_pos d
    have hdens_cont : ContinuousAt (fermiDensity d) (kappaConst d) := by
      unfold fermiDensity
      exact continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hκ.ne'))
    have hdens_lim : Tendsto (fun R : ℝ => fermiDensity d (R ^ 2 * balancedMu d R n (s R)))
        atTop (𝓝 (rhoStarConst d)) := by
      unfold rhoStarConst
      exact hdens_cont.tendsto.comp hbalMu_lim
    have hdiff_zero : Tendsto (fun R : ℝ =>
        R ^ d.toNat * fermiRho d n (s R) (balancedMu d R n (s R)) -
          fermiDensity d (R ^ 2 * balancedMu d R n (s R))) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hρ_pos := Sec1.rhoStarConst_pos d
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (2 * rhoStarConst d) / ((k : ℝ) + 1) < ε := by
        obtain ⟨k, hk⟩ := exists_nat_gt (2 * rhoStarConst d / ε)
        refine ⟨k, ?_⟩
        rw [div_lt_iff₀ (by positivity)]
        have hk' := (div_lt_iff₀ hε).mp hk
        linarith
      obtain ⟨R_k, hR_k, hdiag_k⟩ := hdiag k
      have hev_dens := hdens_lim.eventually (gt_mem_nhds (by linarith : rhoStarConst d < 2 * rhoStarConst d))
      filter_upwards [eventually_ge_atTop R_k, hev_dens] with R hR hdens_lt
      have hRpos : 0 < R := lt_of_lt_of_le one_pos (hR_k.trans hR)
      have hb := balanced_balancedMu d hRpos n (s R)
      obtain ⟨hμ_pos, _, _, η, hη_pos, hη_le, _, hμ_le, hw_lo, hw_hi⟩ := hdiag_k R _ hR hb
      have has := (hμ_spec k η hη_pos hη_le).2.2 _ (s R) hμ_pos (le_min_iff.mp hμ_le).1 (hs_ge1 R) hw_lo hw_hi
      have hRd : 0 < R ^ d.toNat := pow_pos hRpos _
      have hmul : |R ^ d.toNat * fermiRho d n (s R) (balancedMu d R n (s R)) -
          fermiDensity d (R ^ 2 * balancedMu d R n (s R))| ≤
          1 / ((k : ℝ) + 1) * fermiDensity d (R ^ 2 * balancedMu d R n (s R)) := by
        calc |R ^ d.toNat * fermiRho d n (s R) (balancedMu d R n (s R)) -
                fermiDensity d (R ^ 2 * balancedMu d R n (s R))|
            = R ^ d.toNat * |fermiRho d n (s R) (balancedMu d R n (s R)) -
                fermiDensity d (balancedMu d R n (s R))| := by
              rw [← rescaled_fermiDensity d hRpos hμ_pos, ← mul_sub, abs_mul, abs_of_pos hRd]
          _ ≤ R ^ d.toNat * (1 / ((k : ℝ) + 1) * fermiDensity d (balancedMu d R n (s R))) :=
              mul_le_mul_of_nonneg_left has hRd.le
          _ = 1 / ((k : ℝ) + 1) * fermiDensity d (R ^ 2 * balancedMu d R n (s R)) := by
              rw [← rescaled_fermiDensity d hRpos hμ_pos]
              ring
      rw [Real.dist_eq, sub_zero]
      have hle2 : 1 / ((k : ℝ) + 1) * fermiDensity d (R ^ 2 * balancedMu d R n (s R)) <
          (2 * rhoStarConst d) / ((k : ℝ) + 1) := by
        rw [one_div_mul_eq_div]
        exact div_lt_div_of_pos_right hdens_lt (by positivity)
      exact lt_of_le_of_lt hmul (lt_trans hle2 hk)
    simpa using hdiff_zero.add hdens_lim
  refine ⟨s, m, R₀, hpass, hR₀, hsm, hs_ge1, hs_top, hs_real_top, hstop_zero, hslow, hbalMu_lim, hbal_any_lim,
    hrho_lim, fun R μ θ hR hθ hb => ?_⟩
  obtain ⟨hμ_pos, hk₁, hk₂, η, hη_pos, hη_le, _, hμ_le, hw₁, hw₂⟩ := hdiag0 R μ hR hb
  refine ⟨hμ_pos, hk₁, hk₂, fun Ω χ Γ hχ hΓ => ?_⟩
  exact (hμ_spec 0 η hη_pos hη_le).2.1 μ R θ (s R) hμ_pos (le_min_iff.mp hμ_le).1 (hR₀.trans hR) hθ (hs_ge1 R)
    hw₁ hw₂ hk₁ hk₂ hb Ω χ Γ hχ hΓ

/-- The unconditioned balanced scales are obtained by taking the empty test. -/
theorem exists_balanced_scale_lemma_4_1 (d : Dim) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ (s m : ℝ → ℕ) (R₀ : ℝ),
        1 ≤ R₀ ∧
        (∀ R, s R = 2 ^ m R) ∧
        (∀ R, 1 ≤ s R) ∧
        Tendsto s atTop atTop ∧
        Tendsto (fun R : ℝ => (s R : ℝ)) atTop atTop ∧
        Tendsto (fun R : ℝ => ((2 ^ n * s R : ℕ) : ℝ) / R) atTop (𝓝 0) ∧
        SlowScale n s ∧
        Tendsto (fun R : ℝ => R ^ 2 * balancedMu d R n (s R)) atTop (𝓝 (kappaConst d)) ∧
        (∀ μ : ℝ → ℝ, (∀ᶠ R in atTop, balanced d R (μ R) n (s R)) →
          Tendsto (fun R : ℝ => R ^ 2 * μ R) atTop (𝓝 (kappaConst d))) ∧
        Tendsto (fun R : ℝ => R ^ d.toNat * fermiRho d n (s R) (balancedMu d R n (s R)))
          atTop (𝓝 (rhoStarConst d)) ∧
        ∀ (R μ θ : ℝ), R₀ ≤ R → θ ≤ thetaVal d →
          balanced d R μ n (s R) →
          0 < μ ∧ kappaConst d / 2 ≤ R ^ 2 * μ ∧ R ^ 2 * μ ≤ 2 * kappaConst d ∧
          ∀ (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
            (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
            (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) →
            IsAdmissibleGamma Ω χ Γ →
            c * integratedDefect d R μ n (s R) Ω χ Γ ≤
              latticeEnergy d R μ θ n (s R) Ω χ Γ := by
  obtain ⟨c,hc,h⟩ := exists_balanced_scale_with d ScaleTest.trivial
  refine ⟨c,hc,fun n hn => ?_⟩
  obtain ⟨s,m,r,_,hs⟩ := h n hn
  exact ⟨s,m,r,hs⟩

/-- Dimension-three specialization of `exists_balanced_scale_lemma_4_1`. -/
theorem exists_balanced_scale_lemma_4_1_d3 :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ (s m : ℝ → ℕ) (R₀ : ℝ),
        1 ≤ R₀ ∧
        (∀ R, s R = 2 ^ m R) ∧
        (∀ R, 1 ≤ s R) ∧
        Tendsto s atTop atTop ∧
        Tendsto (fun R : ℝ => (s R : ℝ)) atTop atTop ∧
        Tendsto (fun R : ℝ => ((2 ^ n * s R : ℕ) : ℝ) / R) atTop (𝓝 0) ∧
        SlowScale n s ∧
        Tendsto (fun R : ℝ => R ^ 2 * balancedMu .d3 R n (s R)) atTop (𝓝 (kappaConst .d3)) ∧
        (∀ μ : ℝ → ℝ, (∀ᶠ R in atTop, balanced .d3 R (μ R) n (s R)) →
          Tendsto (fun R : ℝ => R ^ 2 * μ R) atTop (𝓝 (kappaConst .d3))) ∧
        Tendsto (fun R : ℝ => R ^ 3 * fermiRho .d3 n (s R) (balancedMu .d3 R n (s R)))
          atTop (𝓝 (rhoStarConst .d3)) ∧
        ∀ (R μ θ : ℝ), R₀ ≤ R → θ ≤ thetaVal .d3 →
          balanced .d3 R μ n (s R) →
          0 < μ ∧ kappaConst .d3 / 2 ≤ R ^ 2 * μ ∧ R ^ 2 * μ ≤ 2 * kappaConst .d3 ∧
          ∀ (Ω : Finset (Lattice .d3)) (χ : Lattice .d3 → Fin 2 → ℂ)
            (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
            (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) →
            IsAdmissibleGamma Ω χ Γ →
            c * integratedDefect .d3 R μ n (s R) Ω χ Γ ≤
              latticeEnergy .d3 R μ θ n (s R) Ω χ Γ :=
  exists_balanced_scale_lemma_4_1 .d3

/-- Dimension-two specialization of `exists_balanced_scale_lemma_4_1`. -/
theorem exists_balanced_scale_lemma_4_1_d2 :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ (s m : ℝ → ℕ) (R₀ : ℝ),
        1 ≤ R₀ ∧
        (∀ R, s R = 2 ^ m R) ∧
        (∀ R, 1 ≤ s R) ∧
        Tendsto s atTop atTop ∧
        Tendsto (fun R : ℝ => (s R : ℝ)) atTop atTop ∧
        Tendsto (fun R : ℝ => ((2 ^ n * s R : ℕ) : ℝ) / R) atTop (𝓝 0) ∧
        SlowScale n s ∧
        Tendsto (fun R : ℝ => R ^ 2 * balancedMu .d2 R n (s R)) atTop (𝓝 (kappaConst .d2)) ∧
        (∀ μ : ℝ → ℝ, (∀ᶠ R in atTop, balanced .d2 R (μ R) n (s R)) →
          Tendsto (fun R : ℝ => R ^ 2 * μ R) atTop (𝓝 (kappaConst .d2))) ∧
        Tendsto (fun R : ℝ => R ^ 2 * fermiRho .d2 n (s R) (balancedMu .d2 R n (s R)))
          atTop (𝓝 (rhoStarConst .d2)) ∧
        ∀ (R μ θ : ℝ), R₀ ≤ R → θ ≤ thetaVal .d2 →
          balanced .d2 R μ n (s R) →
          0 < μ ∧ kappaConst .d2 / 2 ≤ R ^ 2 * μ ∧ R ^ 2 * μ ≤ 2 * kappaConst .d2 ∧
          ∀ (Ω : Finset (Lattice .d2)) (χ : Lattice .d2 → Fin 2 → ℂ)
            (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
            (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) →
            IsAdmissibleGamma Ω χ Γ →
            c * integratedDefect .d2 R μ n (s R) Ω χ Γ ≤
              latticeEnergy .d2 R μ θ n (s R) Ω χ Γ :=
  exists_balanced_scale_lemma_4_1 .d2

end WeakExchange.Balanced
