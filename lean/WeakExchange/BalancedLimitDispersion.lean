-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Balance
import all HubbardFerro.Excess.FermiShell
import Mathlib

/-!
# Rescaled multiscale dispersion and trial negative-part integral convergence

In rescaled momentum coordinates `q ∈ (-π R, π R]^d`, the rescaled dispersion
`𝔥(q) = R² * multiW d n s p` satisfies `0 ≤ 𝔥(q) ≤ ‖q‖²`, converges uniformly to `‖q‖²`
on every compact ball as `(2 ^ n * s) / R → 0`, and has its sublevel set `{𝔥 ≤ A}`
eventually contained in the fixed ball of radius `2 √A`. Combining these estimates gives
convergence of the rescaled negative-part integral at any fixed trial threshold `κ ≥ 0`
to `fermiL1 d * κ ^ (1 + d / 2)`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Balanced

open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface MeasureTheory
open HubbardTexture (TorMom Mom)

/-- Rescaled momentum coordinate `q = 2π R p̃ ∈ (-π R, π R]^d` of `p ∈ TorMom d`,
matching the torus coordinate charts `tx (R ^ 2)⁻¹` in dimensions two and three. -/
def rescaledMom (d : Dim) (R : ℝ) (p : TorMom d.toNat) : Mom d.toNat :=
  match d with
  | .d2 => HubbardPlane.tx (R ^ 2)⁻¹ p
  | .d3 => HubbardTexture.tx (R ^ 2)⁻¹ p

/-- The rescaled Brillouin zone `(-π R, π R]^d` in `Mom d`. -/
def rescaledBox (d : Dim) (R : ℝ) : Set (Mom d.toNat) :=
  {q | ∀ a : Fin d.toNat, q a ∈ Set.Ioc (-(Real.pi * R)) (Real.pi * R)}

/-- Rescaled multiscale dispersion `𝔥(q)` on `Mom d`, agreeing with `R² * multiW d n s p`
at `q = rescaledMom d R p`. -/
def rescaledDispersion (d : Dim) (R : ℝ) (n s : ℕ) (q : Mom d.toNat) : ℝ :=
  ∑ a : Fin d.toNat, scaleAvg n s fun k =>
    (2 - 2 * Real.cos (((k : ℝ) * R⁻¹) * q a)) / ((k : ℝ) * R⁻¹) ^ 2

/-- Rescaled negative-part integral `R^d ∫ (κ - R² w(p))_+ dp` at a trial coefficient `κ`. -/
def trialNegPartIntegral (d : Dim) (R : ℝ) (n s : ℕ) (κ : ℝ) : ℝ :=
  R ^ d.toNat * ∫ p : TorMom d.toNat, max 0 (κ - R ^ 2 * multiW d n s p)

private lemma rescaledDispersion_eq_wf (d : Dim) (R : ℝ) (n s : ℕ) :
    rescaledDispersion d R n s = HubbardFerro.Excess.Wf d.toNat n s R⁻¹ := rfl

private lemma sqrt_inv_sq {R : ℝ} (hR : 0 < R) : Real.sqrt ((R ^ 2)⁻¹) = R⁻¹ := by
  rw [Real.sqrt_inv, Real.sqrt_sq hR.le]

private lemma inv_sq_rpow_half_dim (d : Dim) {R : ℝ} (hR : 0 < R) :
    ((R ^ 2)⁻¹) ^ (d.toReal / 2) = (R ^ d.toNat)⁻¹ := by
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]
  have he : (↑(2 : ℕ) : ℝ) * (d.toReal / 2) = (d.toNat : ℝ) := by
    cases d <;> norm_num [Dim.toReal, Dim.toNat]
  rw [he, Real.rpow_natCast]

private lemma rescaledCoord (d : Dim) {R : ℝ} (hR : 0 < R) :
    HubbardFerro.Excess.Coord d.toNat (d.toReal / 2) (R ^ 2)⁻¹ (multiW d)
      (rescaledMom d R) (rescaledBox d R) := by
  have hμ : 0 < (R ^ 2)⁻¹ := by positivity
  have hbox_lim : Real.pi / Real.sqrt ((R ^ 2)⁻¹) = Real.pi * R := by
    rw [sqrt_inv_sq hR, div_inv_eq_mul]
  cases d with
  | d2 =>
    have hc := HubbardFerro.Excess.coord2 hμ
    have hb : HubbardPlane.boxS (R ^ 2)⁻¹ = rescaledBox .d2 R := by
      unfold HubbardPlane.boxS rescaledBox
      simp only [hbox_lim]
      rfl
    have hm : rescaledMom .d2 R = HubbardPlane.tx (R ^ 2)⁻¹ := funext fun _ => rfl
    simpa only [hm, hb, Dim.toNat, Dim.toReal] using hc
  | d3 =>
    have hc := HubbardFerro.Excess.coord3 hμ
    have hb : HubbardTexture.boxS (R ^ 2)⁻¹ = rescaledBox .d3 R := by
      unfold HubbardTexture.boxS rescaledBox
      simp only [hbox_lim]
      rfl
    have hm : rescaledMom .d3 R = HubbardTexture.tx (R ^ 2)⁻¹ := funext fun _ => rfl
    simpa only [hm, hb, Dim.toNat, Dim.toReal] using hc

lemma rescaledDispersion_continuous (d : Dim) (R : ℝ) (n s : ℕ) :
    Continuous (rescaledDispersion d R n s) := by
  rw [rescaledDispersion_eq_wf]
  exact HubbardFerro.Excess.wf_cont d.toNat n s R⁻¹

lemma rescaledDispersion_nonneg (d : Dim) (R : ℝ) (n s : ℕ) (q : Mom d.toNat) :
    0 ≤ rescaledDispersion d R n s q :=
  HubbardFerro.Excess.wf_nonneg d.toNat n s R⁻¹ q

lemma rescaledDispersion_le_norm_sq (d : Dim) {R : ℝ} (hR : 0 < R)
    {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (q : Mom d.toNat) :
    rescaledDispersion d R n s q ≤ ‖q‖ ^ 2 :=
  HubbardFerro.Excess.wf_le_sq hn hs (inv_pos.mpr hR) q

lemma rescaledMom_measurable (d : Dim) {R : ℝ} (hR : 0 < R) :
    Measurable (rescaledMom d R) :=
  (rescaledCoord d hR).meas

lemma measurableSet_rescaledBox (d : Dim) {R : ℝ} (hR : 0 < R) :
    MeasurableSet (rescaledBox d R) :=
  (rescaledCoord d hR).measB

lemma rescaledMom_mem_box (d : Dim) {R : ℝ} (hR : 0 < R) (p : TorMom d.toNat) :
    rescaledMom d R p ∈ rescaledBox d R :=
  (rescaledCoord d hR).mem p

lemma closedBall_subset_rescaledBox (d : Dim) {B R : ℝ} (hB : B < Real.pi * R) :
    Metric.closedBall (0 : Mom d.toNat) B ⊆ rescaledBox d R := by
  intro q hq a
  rw [mem_closedBall_zero_iff] at hq
  have ha := abs_le.mp ((HubbardFerro.Excess.abs_apply_le q a).trans hq)
  exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

lemma rescaledMom_norm_sq (d : Dim) {R : ℝ} (hR : 0 < R) (p : TorMom d.toNat) :
    ‖rescaledMom d R p‖ ^ 2 = R ^ 2 * torMomNormSq p := by
  have hn := (rescaledCoord d hR).norm p
  rw [sqrt_inv_sq hR, div_inv_eq_mul] at hn
  have hnn : 0 ≤ torMomNormSq p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hn, mul_pow, Real.sq_sqrt hnn, mul_comm]

theorem rescaledDispersion_rescaledMom (d : Dim) {R : ℝ} (hR : 0 < R)
    (n s : ℕ) (p : TorMom d.toNat) :
    rescaledDispersion d R n s (rescaledMom d R p) = R ^ 2 * multiW d n s p := by
  have hw := (rescaledCoord d hR).weight n s p
  rw [sqrt_inv_sq hR] at hw
  rw [rescaledDispersion_eq_wf, hw, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

lemma multiW_le_torMomNormSq (d : Dim) {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (p : TorMom d.toNat) :
    multiW d n s p ≤ torMomNormSq p := by
  have h1 := rescaledDispersion_le_norm_sq d one_pos hn hs (rescaledMom d 1 p)
  rw [rescaledDispersion_rescaledMom d one_pos, rescaledMom_norm_sq d one_pos] at h1
  linarith

theorem integral_rescaledMom (d : Dim) {R : ℝ} (hR : 0 < R)
    (g : Mom d.toNat → ℝ) (hg : Measurable g) :
    R ^ d.toNat * (∫ p : TorMom d.toNat, g (rescaledMom d R p)) =
      ((2 * Real.pi) ^ d.toNat)⁻¹ * ∫ q in rescaledBox d R, g q := by
  have hμ : 0 < (R ^ 2)⁻¹ := by positivity
  rw [HubbardFerro.Excess.integral_T (rescaledCoord d hR) hμ g hg,
    inv_sq_rpow_half_dim d hR, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul]

/-- Lower bound for the rescaled dispersion on a compact ball of radius `B`. -/
theorem rescaledDispersion_ge_on_ball (d : Dim) {R B : ℝ} (hR : 0 < R)
    {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hB : (((2 ^ n * s : ℕ) : ℝ) / R) * B ≤ 1)
    {q : Mom d.toNat} (hq : ‖q‖ ≤ B) :
    (1 - ((((2 ^ n * s : ℕ) : ℝ) / R) * B) ^ 2) * ‖q‖ ^ 2 ≤
      rescaledDispersion d R n s q := by
  let η : ℝ := ((2 ^ n * s : ℕ) : ℝ) / R
  have hη : R⁻¹ * (2 ^ n * s) ≤ η := by
    unfold η
    push_cast
    linarith [div_eq_inv_mul ((2 : ℝ) ^ n * (s : ℝ)) R]
  exact HubbardFerro.Excess.wf_ge hn hs (inv_pos.mpr hR) hη hB q hq

/-- Quantitative uniform bound `|𝔥(q) - ‖q‖²| ≤ ((2^n s) / R)² B⁴` on `closedBall 0 B`. -/
theorem rescaledDispersion_approx_on_ball (d : Dim) {R B : ℝ} (hR : 0 < R)
    {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hB : (((2 ^ n * s : ℕ) : ℝ) / R) * B ≤ 1)
    {q : Mom d.toNat} (hq : ‖q‖ ≤ B) :
    |rescaledDispersion d R n s q - ‖q‖ ^ 2| ≤
      (((2 ^ n * s : ℕ) : ℝ) / R) ^ 2 * B ^ 4 := by
  have hB0 : 0 ≤ B := (norm_nonneg q).trans hq
  have hup := rescaledDispersion_le_norm_sq d hR hn hs q
  have hlo := rescaledDispersion_ge_on_ball d hR hn hs hB hq
  have hq2 : ‖q‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg q) hq 2
  have hmul : ((((2 ^ n * s : ℕ) : ℝ) / R) * B) ^ 2 * ‖q‖ ^ 2 ≤
      ((((2 ^ n * s : ℕ) : ℝ) / R) * B) ^ 2 * B ^ 2 :=
    mul_le_mul_of_nonneg_left hq2 (sq_nonneg _)
  rw [abs_le]
  constructor
  · nlinarith
  · have : 0 ≤ (((2 ^ n * s : ℕ) : ℝ) / R) ^ 2 * B ^ 4 := by positivity
    linarith

/-- Uniform convergence of the rescaled dispersion to `‖q‖²` on every compact ball
as `(2 ^ n * s) / R → 0`, uniformly over all `n ≥ 1` and `s ≥ 1`. -/
theorem rescaledDispersion_uniform_on_ball (d : Dim)
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (R : ℝ) (n s : ℕ), 0 < R → 1 ≤ n → 1 ≤ s →
      ((2 ^ n * s : ℕ) : ℝ) / R ≤ ε₀ →
      (∀ q ∈ Metric.closedBall (0 : Mom d.toNat) B,
        |rescaledDispersion d R n s q - ‖q‖ ^ 2| ≤ δ) ∧
      (∀ p : TorMom d.toNat, ‖rescaledMom d R p‖ ≤ B →
        |R ^ 2 * multiW d n s p - ‖rescaledMom d R p‖ ^ 2| ≤ δ) := by
  let ε₀ : ℝ := min (1 / B) (Real.sqrt δ / B ^ 2)
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
  refine ⟨ε₀, hε₀, fun R n s hR hn hs hle => ?_⟩
  have h1 : (((2 ^ n * s : ℕ) : ℝ) / R) * B ≤ 1 := by
    have := hle.trans (min_le_left _ _)
    rwa [le_div_iff₀ hB] at this
  have h2 : (((2 ^ n * s : ℕ) : ℝ) / R) ^ 2 * B ^ 4 ≤ δ := by
    have ha : ((2 ^ n * s : ℕ) : ℝ) / R ≤ Real.sqrt δ / B ^ 2 := hle.trans (min_le_right _ _)
    have hb : (((2 ^ n * s : ℕ) : ℝ) / R) * B ^ 2 ≤ Real.sqrt δ :=
      (le_div_iff₀ (by positivity)).mp ha
    have hc := pow_le_pow_left₀ (by positivity) hb 2
    rw [Real.sq_sqrt hδ.le] at hc
    linarith [show ((((2 ^ n * s : ℕ) : ℝ) / R) * B ^ 2) ^ 2 =
      (((2 ^ n * s : ℕ) : ℝ) / R) ^ 2 * B ^ 4 by ring]
  have hball : ∀ q : Mom d.toNat, ‖q‖ ≤ B →
      |rescaledDispersion d R n s q - ‖q‖ ^ 2| ≤ δ := fun q hq =>
    (rescaledDispersion_approx_on_ball d hR hn hs h1 hq).trans h2
  refine ⟨fun q hq => hball q (mem_closedBall_zero_iff.mp hq), fun p hp => ?_⟩
  rw [← rescaledDispersion_rescaledMom d hR n s p]
  exact hball (rescaledMom d R p) hp

private lemma scaleAvg_cT_lower_uniform {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    {r ε y : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hstop : r * ((2 ^ n * s : ℕ) : ℝ) ≤ ε)
    (hy : r * |y| ≤ Real.pi) :
    min (y ^ 2 / 4) (1 / (288 * ε ^ 2)) ≤
      scaleAvg n s (fun k => HubbardFerro.Excess.cT ((k : ℝ) * r) y) := by
  set C : ℝ := min (y ^ 2 / 4) (1 / (288 * ε ^ 2))
  have hconst := HubbardFerro.Excess.scaleAvg_const' hn hs C
  rw [← hconst]
  unfold scaleAvg
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by positivity)
  rw [Finset.mem_range] at hi
  let M : ℕ := 2 ^ i * s
  have hM_pos : 0 < M := Nat.mul_pos (by positivity) hs
  have hM1 : 1 ≤ M := hM_pos
  have hM_cast : (2 : ℝ) ^ i * (s : ℝ) = (M : ℝ) := by unfold M; push_cast; rfl
  have h2M_eq : 2 ^ (i + 1) * s = 2 * M := by unfold M; rw [pow_succ']; ring
  rw [hM_cast, h2M_eq]
  have h2M_le : 2 * M ≤ 2 ^ n * s := by
    rw [← h2M_eq]
    exact Nat.mul_le_mul_right s (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hi))
  have h2Mr : (2 * (M : ℝ)) * r ≤ ε := by
    have h1 : (2 * (M : ℝ)) ≤ ((2 ^ n * s : ℕ) : ℝ) := by exact_mod_cast h2M_le
    have h2 := mul_le_mul_of_nonneg_right h1 hr.le
    linarith
  have hMr_pos : 0 < (M : ℝ) := by exact_mod_cast hM_pos
  have hcard : ((2 * M - M : ℕ) : ℝ) = (M : ℝ) := by
    have : 2 * M - M = M := by omega
    rw [this]
  let θ : ℝ := r * |y|
  have hθ0 : 0 ≤ θ := mul_nonneg hr.le (abs_nonneg y)
  by_cases hlt : (M : ℝ) * θ < 1
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by positivity)
    rw [Finset.mem_Ico] at hk
    have hk1 : 1 ≤ k := le_trans hM1 hk.1
    have hk_pos : 0 < (k : ℝ) * r := mul_pos (Nat.cast_pos.mpr hk1) hr
    have hk2 : (k : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hk.2.le
    have hkθ : |(k : ℝ) * θ| ≤ Real.pi := by
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hθ0)]
      have := mul_le_mul_of_nonneg_right hk2 hθ0
      linarith [Real.pi_gt_three]
    have ha := HubbardFerro.Excess.aT_ge hkθ
    rw [HubbardFerro.Excess.cT_eq_aT hr, le_div_iff₀ (pow_pos hk_pos 2)]
    have heq : ((k : ℝ) * θ) ^ 2 = y ^ 2 * ((k : ℝ) * r) ^ 2 := by
      unfold θ
      rw [mul_pow, mul_pow, sq_abs]
      ring
    rw [heq] at ha
    have hC1 : C ≤ y ^ 2 / 4 := min_le_left _ _
    nlinarith [sq_nonneg ((k : ℝ) * r)]
  · push Not at hlt
    have hθ_pos : 0 < θ := by
      rcases hθ0.eq_or_lt with h0 | h0
      · exfalso; rw [← h0, mul_zero] at hlt; linarith
      · exact h0
    have hb := HubbardFerro.Excess.block_sum M hM1 hθ_pos hy hlt
    have hsum_const : 1 / (M : ℝ) * ∑ _k ∈ Finset.Ico M (2 * M), C = C := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hcard]
      field_simp [hMr_pos.ne']
    rw [hsum_const]
    have hsum_le : (M : ℝ) / 288 / ε ^ 2 ≤
        ∑ k ∈ Finset.Ico M (2 * M), HubbardFerro.Excess.cT ((k : ℝ) * r) y := by
      calc (M : ℝ) / 288 / ε ^ 2
          ≤ (∑ k ∈ Finset.Ico M (2 * M), HubbardFerro.Excess.aT θ k) / ε ^ 2 :=
            div_le_div_of_nonneg_right hb (sq_nonneg ε)
        _ = ∑ k ∈ Finset.Ico M (2 * M), HubbardFerro.Excess.aT θ k / ε ^ 2 :=
            Finset.sum_div _ _ _
        _ ≤ ∑ k ∈ Finset.Ico M (2 * M), HubbardFerro.Excess.cT ((k : ℝ) * r) y := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_Ico] at hk
            have hk1 : 1 ≤ k := le_trans hM1 hk.1
            have hk_pos : 0 < (k : ℝ) * r := mul_pos (Nat.cast_pos.mpr hk1) hr
            have hk2 : (k : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hk.2.le
            have hkr_le : (k : ℝ) * r ≤ ε :=
              (mul_le_mul_of_nonneg_right hk2 hr.le).trans h2Mr
            rw [HubbardFerro.Excess.cT_eq_aT hr]
            exact div_le_div_of_nonneg_left (HubbardFerro.Excess.aT_nonneg θ k)
              (pow_pos hk_pos 2) (pow_le_pow_left₀ hk_pos.le hkr_le 2)
    have hC2 : C ≤ 1 / (M : ℝ) * ((M : ℝ) / 288 / ε ^ 2) := by
      have h1 : 1 / (288 * ε ^ 2) = 1 / (M : ℝ) * ((M : ℝ) / 288 / ε ^ 2) := by
        field_simp [hMr_pos.ne', hε.ne']
      rw [← h1]
      exact min_le_right _ _
    exact hC2.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))

/-- Eventual fixed ball containing the sublevel set `{𝔥 < 2 A}` (and `{𝔥 ≤ A}`) inside
the rescaled Brillouin zone, with threshold `ε₀` independent of the block count `n ≥ 1`. -/
theorem rescaledDispersion_sublevel_subset_ball (d : Dim) {A : ℝ} (hA : 0 < A) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (R : ℝ) (n s : ℕ), 0 < R → 1 ≤ n → 1 ≤ s →
      ((2 ^ n * s : ℕ) : ℝ) / R ≤ ε₀ →
      ∀ q ∈ rescaledBox d R, rescaledDispersion d R n s q < 2 * A →
        ‖q‖ < 2 * Real.sqrt A := by
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  let ε₀ : ℝ := (24 * Real.sqrt A)⁻¹
  have hε₀ : 0 < ε₀ := by unfold ε₀; positivity
  refine ⟨ε₀, hε₀, fun R n s hR hn hs hle q hq hdisp => ?_⟩
  have hr : 0 < R⁻¹ := inv_pos.mpr hR
  have hstop : R⁻¹ * ((2 ^ n * s : ℕ) : ℝ) ≤ ε₀ := by
    rwa [inv_mul_eq_div]
  have h288 : 1 / (288 * ε₀ ^ 2) = 2 * A := by
    unfold ε₀
    rw [inv_pow, mul_pow, Real.sq_sqrt hA.le]
    field_simp [hA.ne']
    ring
  have hcoord : ∀ a : Fin d.toNat,
      q a ^ 2 / 4 ≤ scaleAvg n s (fun k => HubbardFerro.Excess.cT ((k : ℝ) * R⁻¹) (q a)) := by
    intro a
    have hqa := hq a
    have habs : |q a| ≤ Real.pi * R := abs_le.mpr ⟨hqa.1.le, hqa.2⟩
    have hy : R⁻¹ * |q a| ≤ Real.pi := by
      rw [inv_mul_eq_div, div_le_iff₀ hR]
      exact habs
    have hlow := scaleAvg_cT_lower_uniform hn hs hr hε₀ hstop hy
    rw [h288] at hlow
    have hle_tot : scaleAvg n s (fun k => HubbardFerro.Excess.cT ((k : ℝ) * R⁻¹) (q a)) ≤
        rescaledDispersion d R n s q := by
      rw [rescaledDispersion_eq_wf]
      unfold HubbardFerro.Excess.Wf
      exact Finset.single_le_sum
        (f := fun b : Fin d.toNat =>
          scaleAvg n s (fun k => HubbardFerro.Excess.cT ((k : ℝ) * R⁻¹) (q b)))
        (fun b _ => HubbardFerro.Excess.scaleAvg_nonneg' fun k =>
          HubbardFerro.Excess.cT_nonneg _ _)
        (Finset.mem_univ a)
    have hlt2A : min (q a ^ 2 / 4) (2 * A) < 2 * A := lt_of_le_of_lt (hlow.trans hle_tot) hdisp
    rcases min_cases (q a ^ 2 / 4) (2 * A) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rwa [hmin] at hlow
    · exfalso; linarith
  have hnorm8 : ‖q‖ ^ 2 < 8 * A := by
    have hsum : ∑ a : Fin d.toNat, q a ^ 2 / 4 ≤ rescaledDispersion d R n s q := by
      rw [rescaledDispersion_eq_wf]
      unfold HubbardFerro.Excess.Wf
      exact Finset.sum_le_sum fun a _ => hcoord a
    rw [← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq] at hsum
    linarith
  have hnorm3 : ‖q‖ ≤ 3 * Real.sqrt A := by
    have hsq : ‖q‖ ^ 2 ≤ (3 * Real.sqrt A) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA.le]
      linarith
    exact (sq_le_sq₀ (norm_nonneg q) (by positivity)).mp hsq
  have hB1 : (((2 ^ n * s : ℕ) : ℝ) / R) * (3 * Real.sqrt A) ≤ 1 / 8 := by
    calc (((2 ^ n * s : ℕ) : ℝ) / R) * (3 * Real.sqrt A)
        ≤ ε₀ * (3 * Real.sqrt A) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = 1 / 8 := by unfold ε₀; field_simp [hsA.ne']; ring
  have hge := rescaledDispersion_ge_on_ball d hR hn hs (by linarith) hnorm3
  have hprod_nn : 0 ≤ (((2 ^ n * s : ℕ) : ℝ) / R) * (3 * Real.sqrt A) :=
    mul_nonneg (by positivity) (by positivity)
  have hsq_18 : ((((2 ^ n * s : ℕ) : ℝ) / R) * (3 * Real.sqrt A)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hprod_nn hB1 2
  have h63 : (63 / 64 : ℝ) * ‖q‖ ^ 2 ≤ rescaledDispersion d R n s q :=
    (mul_le_mul_of_nonneg_right (by norm_num at hsq_18 ⊢; linarith) (sq_nonneg ‖q‖)).trans hge
  have hsq4 : ‖q‖ ^ 2 < (2 * Real.sqrt A) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hA.le]
    linarith
  exact lt_of_not_ge fun hcon =>
    not_le.mpr hsq4 (pow_le_pow_left₀ (by positivity) hcon 2)

/-- Eventual fixed ball of radius `2 √A` containing `{p | R² * multiW d n s p ≤ A}`,
uniformly over all `n ≥ 1` and `s ≥ 1`. -/
theorem multiW_sublevel_subset_ball (d : Dim) {A : ℝ} (hA : 0 < A) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (R : ℝ) (n s : ℕ), 0 < R → 1 ≤ n → 1 ≤ s →
      ((2 ^ n * s : ℕ) : ℝ) / R ≤ ε₀ →
      ∀ p : TorMom d.toNat, R ^ 2 * multiW d n s p ≤ A →
        ‖rescaledMom d R p‖ < 2 * Real.sqrt A := by
  obtain ⟨ε₀, hε₀, hsub⟩ := rescaledDispersion_sublevel_subset_ball d hA
  refine ⟨ε₀, hε₀, fun R n s hR hn hs hle p hp => ?_⟩
  refine hsub R n s hR hn hs hle (rescaledMom d R p) (rescaledMom_mem_box d hR p) ?_
  rw [rescaledDispersion_rescaledMom d hR n s p]
  linarith

/-- Exact continuum negative-part integral `(2π)⁻ᵈ ∫ (κ - ‖q‖²)_+ dq = L_{1,d} κ^{1 + d/2}`. -/
theorem continuum_negPart_integral (d : Dim) {κ : ℝ} (hκ : 0 ≤ κ) :
    ((2 * Real.pi) ^ d.toNat)⁻¹ * (∫ q : Mom d.toNat, max 0 (κ - ‖q‖ ^ 2)) =
      fermiL1 d * κ ^ (1 + d.toReal / 2) := by
  have hd := Sec1.dim_toReal_pos d
  rcases hκ.eq_or_lt with rfl | hκ'
  · have hzero : (fun q : Mom d.toNat => max (0 : ℝ) (0 - ‖q‖ ^ 2)) = fun _ => 0 := by
      funext q
      exact max_eq_left (by linarith [sq_nonneg ‖q‖])
    rw [hzero, integral_zero, mul_zero, Real.zero_rpow (by linarith), mul_zero]
  · have hsκ : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ'
    have hpt : (fun q : Mom d.toNat => max 0 (κ - ‖q‖ ^ 2)) =
        fun q : Mom d.toNat => κ * max 0 (1 - ‖(Real.sqrt κ)⁻¹ • q‖ ^ 2) := by
      funext q
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsκ.le), mul_pow, inv_pow,
        Real.sq_sqrt hκ'.le, mul_max_of_nonneg _ _ hκ'.le, mul_zero, mul_sub, mul_one,
        mul_inv_cancel_left₀ hκ'.ne']
    rw [hpt, integral_const_mul,
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Mom d.toNat))
        (fun x : Mom d.toNat => max 0 (1 - ‖x‖ ^ 2)) hsκ.le,
      finrank_euclideanSpace_fin, smul_eq_mul,
      HubbardFerro.Excess.model_energy (HubbardFerro.Excess.dim_cases d),
      HubbardFerro.Excess.vol_unit d, ← HubbardFerro.Excess.dim_real d]
    have hpow : κ * (Real.sqrt κ) ^ d.toNat = κ ^ (1 + d.toReal / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (κ ^ (1 / 2 : ℝ)) d.toNat,
        ← Real.rpow_mul hκ'.le, ← HubbardFerro.Excess.dim_real d,
        Real.rpow_add hκ', Real.rpow_one]
      congr 2
      ring
    unfold fermiL1
    linear_combination ((2 * Real.pi) ^ d.toNat)⁻¹ * (1 + d.toReal / 2)⁻¹ * unitBallVol d * hpow

lemma integrable_continuum_negPart (d : Dim) (κ : ℝ) :
    Integrable (fun q : Mom d.toNat => max 0 (κ - ‖q‖ ^ 2)) := by
  rcases le_or_gt κ 0 with hκ | hκ
  · have hzero : (fun q : Mom d.toNat => max 0 (κ - ‖q‖ ^ 2)) = fun _ => 0 := by
      funext q
      exact max_eq_left (by linarith [sq_nonneg ‖q‖])
    rw [hzero]
    exact integrable_zero _ _ _
  · have hsκ : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
    let B : ℝ := 2 * Real.sqrt κ
    have hdom : Integrable ((Metric.closedBall (0 : Mom d.toNat) B).indicator fun _ => κ) := by
      rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
      exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
    refine hdom.mono' (by fun_prop : Continuous fun q : Mom d.toNat => max 0 (κ - ‖q‖ ^ 2)).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    by_cases hq : ‖q‖ ≤ B
    · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hq)]
      exact max_le hκ.le (by linarith [sq_nonneg ‖q‖])
    · push Not at hq
      have hsq : κ < ‖q‖ ^ 2 := by
        have h1 : B ^ 2 < ‖q‖ ^ 2 := pow_lt_pow_left₀ hq (by positivity) two_ne_zero
        have h2 : B ^ 2 = 4 * κ := by unfold B; rw [mul_pow, Real.sq_sqrt hκ.le]; norm_num
        linarith
      rw [max_eq_left (by linarith),
        Set.indicator_of_notMem (by rw [mem_closedBall_zero_iff]; exact not_le.mpr hq)]

lemma trialNegPartIntegral_eq_negPartE (d : Dim) {R : ℝ} (hR : 0 < R)
    (n s : ℕ) (κ : ℝ) :
    trialNegPartIntegral d R n s κ =
      R ^ d.toNat * (R ^ 2 * ∫ p : TorMom d.toNat, negPartE d n s (κ / R ^ 2) p) := by
  unfold trialNegPartIntegral negPartE
  rw [← integral_const_mul (R ^ 2)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [mul_max_of_nonneg _ _ (sq_nonneg R), mul_zero, mul_sub, mul_div_cancel₀ _ (by positivity)]

lemma trialNegPartIntegral_mono (d : Dim) {R : ℝ} (hR : 0 ≤ R) (n s : ℕ)
    {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂) :
    trialNegPartIntegral d R n s κ₁ ≤ trialNegPartIntegral d R n s κ₂ := by
  unfold trialNegPartIntegral
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hR _)
  have hi (κ : ℝ) : Integrable (fun p : TorMom d.toNat => max 0 (κ - R ^ 2 * multiW d n s p)) := by
    have hc : Continuous (fun p : TorMom d.toNat => max 0 (κ - R ^ 2 * multiW d n s p)) :=
      continuous_const.max (continuous_const.sub (continuous_const.mul (multiW_continuous d n s)))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact integral_mono (hi κ₁) (hi κ₂) fun p => max_le_max le_rfl (by linarith)

private lemma abs_max_zero_sub_le {a b δ : ℝ} (h : |a - b| ≤ δ) :
    |max (0 : ℝ) a - max (0 : ℝ) b| ≤ δ := by
  have h' := abs_le.mp h
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h
  rw [abs_le]
  constructor
  · have hm : max (0 : ℝ) b ≤ max (0 : ℝ) a + δ :=
      max_le (by linarith [le_max_left (0 : ℝ) a]) (by linarith [le_max_right (0 : ℝ) a, h'.1])
    linarith
  · have hm : max (0 : ℝ) a ≤ max (0 : ℝ) b + δ :=
      max_le (by linarith [le_max_left (0 : ℝ) b]) (by linarith [le_max_right (0 : ℝ) b, h'.2])
    linarith

/-- Quantitative convergence of the negative-part integral at any fixed trial coefficient `κ ≥ 0`,
proved from uniform dispersion convergence on the compact ball of radius `2 √κ` and containment
of the sublevel set `{𝔥 ≤ κ}` in that ball, with thresholds `R₀` and `ε₀` uniform in `n ≥ 1`. -/
theorem trial_negPart_approx (d : Dim)
    {κ : ℝ} (hκ : 0 ≤ κ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ R₀ ε₀ : ℝ, 1 ≤ R₀ ∧ 0 < ε₀ ∧
      ∀ (R : ℝ) (n s : ℕ), R₀ ≤ R → 1 ≤ n → 1 ≤ s → ((2 ^ n * s : ℕ) : ℝ) / R ≤ ε₀ →
        |trialNegPartIntegral d R n s κ - fermiL1 d * κ ^ (1 + d.toReal / 2)| < ζ := by
  have hd := Sec1.dim_toReal_pos d
  rcases hκ.eq_or_lt with rfl | hκ'
  · refine ⟨1, 1, le_rfl, one_pos, fun R n s hR _ _ _ => ?_⟩
    have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
    have hzero : trialNegPartIntegral d R n s 0 = 0 := by
      unfold trialNegPartIntegral
      have hpt : (fun p : TorMom d.toNat => max 0 (0 - R ^ 2 * multiW d n s p)) = fun _ => 0 := by
        funext p
        exact max_eq_left (by nlinarith [multiW_nonneg d n s p, sq_nonneg R])
      rw [hpt, integral_zero, mul_zero]
    rw [hzero, Real.zero_rpow (by linarith), mul_zero, sub_self, abs_zero]
    exact hζ
  · let B : ℝ := 2 * Real.sqrt κ
    have hB : 0 < B := by unfold B; exact mul_pos two_pos (Real.sqrt_pos.mpr hκ')
    let K : Set (Mom d.toNat) := Metric.closedBall (0 : Mom d.toNat) B
    have hKm : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
    have hKf : volume K < ⊤ := (isCompact_closedBall _ _).measure_lt_top
    let cπ : ℝ := ((2 * Real.pi) ^ d.toNat)⁻¹
    have hcπ : 0 < cπ := by unfold cπ; positivity
    let V : ℝ := cπ * volume.real K
    have hV : 0 ≤ V := mul_nonneg hcπ.le measureReal_nonneg
    let δ : ℝ := ζ / (V + 1)
    have hδ : 0 < δ := div_pos hζ (by linarith)
    obtain ⟨ε₁, hε₁, hsub⟩ := rescaledDispersion_sublevel_subset_ball d hκ'
    obtain ⟨ε₂, hε₂, hunif⟩ := rescaledDispersion_uniform_on_ball d hB hδ
    let R₀ : ℝ := max 1 (B / 3 + 1)
    have hR₀ : 1 ≤ R₀ := le_max_left _ _
    refine ⟨R₀, min ε₁ ε₂, hR₀, lt_min hε₁ hε₂, fun R n s hR hn hs hle => ?_⟩
    have hR0 : 0 < R := lt_of_lt_of_le one_pos (hR₀.trans hR)
    have hBR : B < Real.pi * R := by
      have h1 : B / 3 + 1 ≤ R := (le_max_right _ _).trans hR
      have h2 : B + 3 ≤ 3 * R := by linarith
      have hπ : 3 < Real.pi := Real.pi_gt_three
      nlinarith
    have hKbox : K ⊆ rescaledBox d R := closedBall_subset_rescaledBox d hBR
    have hbox_meas : MeasurableSet (rescaledBox d R) := measurableSet_rescaledBox d hR0
    -- Rewrite the torus integral over `rescaledBox d R`
    have htor : trialNegPartIntegral d R n s κ =
        cπ * ∫ q in rescaledBox d R, max 0 (κ - rescaledDispersion d R n s q) := by
      unfold trialNegPartIntegral cπ
      have hcongr : (fun p : TorMom d.toNat => max 0 (κ - R ^ 2 * multiW d n s p)) =
          fun p => max 0 (κ - rescaledDispersion d R n s (rescaledMom d R p)) := by
        funext p
        rw [rescaledDispersion_rescaledMom d hR0 n s p]
      rw [hcongr]
      exact integral_rescaledMom d hR0
        (fun q => max 0 (κ - rescaledDispersion d R n s q))
        (continuous_const.max (continuous_const.sub (rescaledDispersion_continuous d R n s))).measurable
    -- Outside `rescaledBox d R` (which contains `K`), `max 0 (κ - ‖q‖²) = 0`
    have houtK : ∀ q : Mom d.toNat, q ∉ K → κ < ‖q‖ ^ 2 := by
      intro q hq
      rw [mem_closedBall_zero_iff] at hq
      push Not at hq
      have h1 : B ^ 2 < ‖q‖ ^ 2 := pow_lt_pow_left₀ hq hB.le two_ne_zero
      have h2 : B ^ 2 = 4 * κ := by unfold B; rw [mul_pow, Real.sq_sqrt hκ'.le]; norm_num
      linarith
    have hcont_box : (∫ q in rescaledBox d R, max 0 (κ - ‖q‖ ^ 2)) =
        ∫ q : Mom d.toNat, max 0 (κ - ‖q‖ ^ 2) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_
      have hqK : q ∉ K := fun h => hq (hKbox h)
      exact max_eq_left (by linarith [houtK q hqK])
    -- Pointwise comparison on `rescaledBox d R`
    have hsub' := hsub R n s hR0 hn hs (hle.trans (min_le_left _ _))
    have hunif' := (hunif R n s hR0 hn hs (hle.trans (min_le_right _ _))).1
    have hpt : ∀ q ∈ rescaledBox d R,
        |max 0 (κ - rescaledDispersion d R n s q) - max 0 (κ - ‖q‖ ^ 2)| ≤
          K.indicator (fun _ => δ) q := by
      intro q hq
      by_cases hqK : q ∈ K
      · rw [Set.indicator_of_mem hqK]
        refine abs_max_zero_sub_le ?_
        have hd_le := hunif' q hqK
        rwa [sub_sub_sub_cancel_left, abs_sub_comm]
      · rw [Set.indicator_of_notMem hqK]
        have h1 : max 0 (κ - ‖q‖ ^ 2) = 0 := max_eq_left (by linarith [houtK q hqK])
        have h2 : κ < rescaledDispersion d R n s q := by
          by_contra hcon
          push Not at hcon
          have hlt := hsub' q hq (by linarith)
          exact hqK (mem_closedBall_zero_iff.mpr hlt.le)
        have h3 : max 0 (κ - rescaledDispersion d R n s q) = 0 := max_eq_left (by linarith)
        rw [h1, h3, sub_self, abs_zero]
    -- Integrability on `rescaledBox d R`
    have hi_ind : Integrable (K.indicator fun _ => δ) := by
      rw [integrable_indicator_iff hKm]
      exact integrableOn_const hKf.ne
    have hi_cont : IntegrableOn (fun q : Mom d.toNat => max 0 (κ - ‖q‖ ^ 2)) (rescaledBox d R) :=
      (integrable_continuum_negPart d κ).integrableOn
    have hi_disp : IntegrableOn (fun q : Mom d.toNat => max 0 (κ - rescaledDispersion d R n s q))
        (rescaledBox d R) := by
      have hdom : IntegrableOn (K.indicator fun _ => κ) (rescaledBox d R) := by
        refine Integrable.integrableOn ?_
        rw [integrable_indicator_iff hKm]
        exact integrableOn_const hKf.ne
      refine hdom.mono'
        (continuous_const.max (continuous_const.sub (rescaledDispersion_continuous d R n s))).aestronglyMeasurable
        (ae_restrict_of_forall_mem hbox_meas fun q hq => ?_)
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      by_cases hqK : q ∈ K
      · rw [Set.indicator_of_mem hqK]
        exact max_le hκ'.le (by linarith [rescaledDispersion_nonneg d R n s q])
      · rw [Set.indicator_of_notMem hqK]
        have h2 : κ < rescaledDispersion d R n s q := by
          by_contra hcon
          push Not at hcon
          exact hqK (mem_closedBall_zero_iff.mpr (hsub' q hq (by linarith)).le)
        rw [max_eq_left (by linarith)]
    -- Combine integrals
    rw [htor, ← continuum_negPart_integral d hκ'.le, ← hcont_box]
    change |cπ * (∫ q in rescaledBox d R, max 0 (κ - rescaledDispersion d R n s q)) -
      cπ * (∫ q in rescaledBox d R, max 0 (κ - ‖q‖ ^ 2))| < ζ
    rw [← mul_sub, abs_mul, abs_of_pos hcπ, ← integral_sub hi_disp hi_cont]
    have hnorm_le : |∫ q in rescaledBox d R,
        (max 0 (κ - rescaledDispersion d R n s q) - max 0 (κ - ‖q‖ ^ 2))| ≤
        ∫ q in rescaledBox d R, K.indicator (fun _ => δ) q := by
      refine (abs_integral_le_integral_abs).trans ?_
      exact setIntegral_mono_on (hi_disp.sub hi_cont).abs hi_ind.integrableOn hbox_meas hpt
    have hind_int : (∫ q in rescaledBox d R, K.indicator (fun _ => δ) q) ≤ δ * volume.real K := by
      calc (∫ q in rescaledBox d R, K.indicator (fun _ => δ) q)
          ≤ ∫ q : Mom d.toNat, K.indicator (fun _ => δ) q :=
            setIntegral_le_integral hi_ind (Eventually.of_forall fun q =>
              Set.indicator_nonneg (fun _ _ => hδ.le) q)
        _ = δ * volume.real K := by
            rw [integral_indicator_const _ hKm, smul_eq_mul, mul_comm]
    have hprod : cπ * (δ * volume.real K) = δ * V := by unfold V; ring
    have hltζ : δ * V < ζ := by
      unfold δ
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    calc cπ * |∫ q in rescaledBox d R,
            (max 0 (κ - rescaledDispersion d R n s q) - max 0 (κ - ‖q‖ ^ 2))|
        ≤ cπ * (δ * volume.real K) := mul_le_mul_of_nonneg_left (hnorm_le.trans hind_int) hcπ.le
      _ = δ * V := hprod
      _ < ζ := hltζ

/-- Convergence of the rescaled negative-part integral at any fixed trial threshold `κ ≥ 0`
along any filter with `R → ∞`, `1 ≤ n`, `1 ≤ s`, and `(2 ^ n * s) / R → 0`
(allowing `n` as well as `s` to vary). -/
theorem tendsto_trial_negPart_var {α : Type*} {l : Filter α} (d : Dim)
    {R : α → ℝ} {n s : α → ℕ}
    (hR : Tendsto R l atTop)
    (hn : ∀ᶠ x in l, 1 ≤ n x)
    (hs : ∀ᶠ x in l, 1 ≤ s x)
    (hstop : Tendsto (fun x => ((2 ^ n x * s x : ℕ) : ℝ) / R x) l (𝓝 0))
    {κ : ℝ} (hκ : 0 ≤ κ) :
    Tendsto (fun x => trialNegPartIntegral d (R x) (n x) (s x) κ) l
      (𝓝 (fermiL1 d * κ ^ (1 + d.toReal / 2))) := by
  rw [Metric.tendsto_nhds]
  intro ζ hζ
  obtain ⟨R₀, ε₀, _, hε₀, happr⟩ := trial_negPart_approx d hκ hζ
  have hev_stop : ∀ᶠ x in l, ((2 ^ n x * s x : ℕ) : ℝ) / R x ≤ ε₀ := by
    filter_upwards [hstop.eventually (Metric.ball_mem_nhds 0 hε₀)] with x hx
    change dist (((2 ^ n x * s x : ℕ) : ℝ) / R x) 0 < ε₀ at hx
    rw [Real.dist_eq, sub_zero] at hx
    exact (le_abs_self _).trans hx.le
  filter_upwards [hR.eventually_ge_atTop R₀, hn, hs, hev_stop] with x hxR hxn hxs hxstop
  rw [Real.dist_eq]
  exact happr (R x) (n x) (s x) hxR hxn hxs hxstop

/-- Convergence of the rescaled negative-part integral at any fixed trial threshold `κ ≥ 0`
and fixed block count `n ≥ 1` along any filter with `R → ∞`, `1 ≤ s`, and `(2 ^ n * s) / R → 0`. -/
theorem tendsto_trial_negPart {α : Type*} {l : Filter α} (d : Dim) {n : ℕ} (hn : 1 ≤ n)
    {R : α → ℝ} {s : α → ℕ}
    (hR : Tendsto R l atTop)
    (hs : ∀ᶠ x in l, 1 ≤ s x)
    (hstop : Tendsto (fun x => ((2 ^ n * s x : ℕ) : ℝ) / R x) l (𝓝 0))
    {κ : ℝ} (hκ : 0 ≤ κ) :
    Tendsto (fun x => trialNegPartIntegral d (R x) n (s x) κ) l
      (𝓝 (fermiL1 d * κ ^ (1 + d.toReal / 2))) :=
  tendsto_trial_negPart_var d hR (Eventually.of_forall fun _ => hn) hs hstop hκ

/-- Equivalent `negPartE` form of `tendsto_trial_negPart`: for any fixed trial coefficient
`κ ≥ 0`, `R ^ d * (R ^ 2 * ∫ p, negPartE d n s (κ / R ^ 2) p) → fermiL1 d * κ ^ (1 + d / 2)`. -/
theorem tendsto_trial_negPartE {α : Type*} {l : Filter α} (d : Dim) {n : ℕ} (hn : 1 ≤ n)
    {R : α → ℝ} {s : α → ℕ}
    (hR : Tendsto R l atTop)
    (hs : ∀ᶠ x in l, 1 ≤ s x)
    (hstop : Tendsto (fun x => ((2 ^ n * s x : ℕ) : ℝ) / R x) l (𝓝 0))
    {κ : ℝ} (hκ : 0 ≤ κ) :
    Tendsto
      (fun x => (R x) ^ d.toNat *
        ((R x) ^ 2 * ∫ p : TorMom d.toNat, negPartE d n (s x) (κ / (R x) ^ 2) p))
      l (𝓝 (fermiL1 d * κ ^ (1 + d.toReal / 2))) := by
  refine (tendsto_trial_negPart d hn hR hs hstop hκ).congr' ?_
  filter_upwards [hR.eventually_gt_atTop 0] with x hxR
  exact trialNegPartIntegral_eq_negPartE d hxR n (s x) κ

end WeakExchange.Balanced
