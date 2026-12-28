-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.AbsorbDist
import Mathlib

/-!
# Normalized dyadic radius law and summable collar price (Section 6, Step 3)

Constructs the finite probability law `radiusLaw M` with normalized weights proportional
to `2^(-r)` on `10 ≤ r ≤ M - 10` (`20 ≤ M`), proves the polynomial-exponential expected
surface-cube bound `𝔼_r[#∂𝒪_r] · ‖f‖² ≤ C · Pay` by exact algebraic telescoping,
and establishes the dyadic shell absorption of `𝔼_r[(C_w / s₁) ∑_{Q ∈ ∂𝒪_r} g(Q)]`
against `𝔼_r[c_w ∑_{Q ∈ ℱ, dist(Q) ≤ r - 9} g(Q)]` up to the exponentially decaying
outer tail `O(C_w (2M + 1)^d 2^(-M)) s₁^(d - 1) Pay`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace Absorb

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

section RadiusDistribution

/-- Support `[10, M - 10]` of the random collar radius in Section 6. -/
def radiusSet (M : ℕ) : Finset ℕ :=
  Finset.Icc 10 (M - 10)

/-- Finite index type of admissible radii `10 ≤ r ≤ M - 10`. -/
abbrev Radii (M : ℕ) : Type := ↥(radiusSet M)

lemma ten_mem_radiusSet {M : ℕ} (hM : 20 ≤ M) : 10 ∈ radiusSet M := by
  rw [radiusSet, Finset.mem_Icc]
  omega

/-- Normalization constant `Z_M = ∑_{r = 10}^{M - 10} (1 / 2)^r`. -/
def radiusNorm (M : ℕ) : ℝ :=
  ∑ r ∈ radiusSet M, ((1 / 2 : ℝ) ^ r)

lemma radiusNorm_lower {M : ℕ} (hM : 20 ≤ M) :
    (1 / 2 : ℝ) ^ 10 ≤ radiusNorm M := by
  unfold radiusNorm
  exact Finset.single_le_sum (fun _ _ => by positivity) (ten_mem_radiusSet hM)

lemma radiusNorm_pos {M : ℕ} (hM : 20 ≤ M) : 0 < radiusNorm M :=
  lt_of_lt_of_le (by positivity) (radiusNorm_lower hM)

lemma radiusNorm_upper (M : ℕ) :
    radiusNorm M ≤ (1 / 2 : ℝ) ^ 9 := by
  unfold radiusNorm radiusSet
  let K := (M - 10) + 1
  have hsub : Finset.Icc 10 (M - 10) ⊆ (Finset.range K).image (· + 10) := by
    intro r hr
    obtain ⟨h10, hhi⟩ := Finset.mem_Icc.mp hr
    refine Finset.mem_image.mpr ⟨r - 10, Finset.mem_range.mpr (by omega), by omega⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  rw [Finset.sum_image fun a _ b _ h => Nat.add_right_cancel h]
  let f : ℕ → ℝ := fun j => 2 * (1 / 2 : ℝ) ^ (j + 10)
  have htele : ∀ j : ℕ, (1 / 2 : ℝ) ^ (j + 10) = f j - f (j + 1) := by
    intro j
    dsimp only [f]
    rw [show j + 1 + 10 = (j + 10) + 1 by omega, pow_succ]
    ring
  simp_rw [htele, Finset.sum_range_sub' f K]
  have hfK : 0 ≤ f K := by dsimp only [f]; positivity
  have hf0 : f 0 = (1 / 2 : ℝ) ^ 9 := by dsimp only [f]; norm_num
  linarith

/-- The normalized `2^(-r)` probability distribution on `Radii M` (`10 ≤ r ≤ M - 10`). -/
def radiusLaw (M : ℕ) (hM : 20 ≤ M) : Law (Radii M) where
  weight r := ((1 / 2 : ℝ) ^ (r.1 : ℕ)) / radiusNorm M
  nonnegative r := div_nonneg (by positivity) (radiusNorm_pos hM).le
  total := by
    have hZ : radiusNorm M ≠ 0 := (radiusNorm_pos hM).ne'
    rw [← Finset.sum_div, Finset.sum_coe_sort (radiusSet M) (fun r => (1 / 2 : ℝ) ^ r)]
    exact div_self hZ

lemma radiusLaw_weight_le {M : ℕ} (hM : 20 ≤ M) (r : Radii M) :
    (radiusLaw M hM).weight r ≤ 1024 * (1 / 2 : ℝ) ^ (r.1 : ℕ) := by
  dsimp only [radiusLaw]
  have hlo := radiusNorm_lower hM
  have hpos := radiusNorm_pos hM
  rw [div_le_iff₀ hpos]
  have h10 : (1024 : ℝ) * (1 / 2 : ℝ) ^ 10 = 1 := by norm_num
  calc
    (1 / 2 : ℝ) ^ (r.1 : ℕ) = (1 / 2 : ℝ) ^ (r.1 : ℕ) * ((1024 : ℝ) * (1 / 2 : ℝ) ^ 10) := by
      rw [h10, mul_one]
    _ ≤ (1 / 2 : ℝ) ^ (r.1 : ℕ) * (1024 * radiusNorm M) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1024 * (1 / 2 : ℝ) ^ (r.1 : ℕ) * radiusNorm M := by ring

lemma radiusLaw_weight_ge {M : ℕ} (hM : 20 ≤ M) (r : Radii M) :
    512 * (1 / 2 : ℝ) ^ (r.1 : ℕ) ≤ (radiusLaw M hM).weight r := by
  dsimp only [radiusLaw]
  have hhi := radiusNorm_upper M
  have hpos := radiusNorm_pos hM
  rw [le_div_iff₀ hpos]
  have h9 : (512 : ℝ) * (1 / 2 : ℝ) ^ 9 = 1 := by norm_num
  calc
    512 * (1 / 2 : ℝ) ^ (r.1 : ℕ) * radiusNorm M
      ≤ 512 * (1 / 2 : ℝ) ^ (r.1 : ℕ) * (1 / 2 : ℝ) ^ 9 :=
        mul_le_mul_of_nonneg_left hhi (by positivity)
    _ = (1 / 2 : ℝ) ^ (r.1 : ℕ) * ((512 : ℝ) * (1 / 2 : ℝ) ^ 9) := by ring
    _ = (1 / 2 : ℝ) ^ (r.1 : ℕ) := by rw [h9, mul_one]

/-- Polynomial-exponential sum bound `∑_{r=10}^{M-10} (2r + 9)^3 (1/2)^r ≤ 61450 · (1/2)^10`
proved by exact cubic telescoping. -/
lemma sum_poly_cubic_half_pow_le (M : ℕ) :
    ∑ r ∈ radiusSet M, ((2 : ℝ) * r + 9) ^ 3 * (1 / 2 : ℝ) ^ r ≤
      61450 * (1 / 2 : ℝ) ^ 10 := by
  unfold radiusSet
  let K := (M - 10) + 1
  have hsub : Finset.Icc 10 (M - 10) ⊆ (Finset.range K).image (· + 10) := by
    intro r hr
    obtain ⟨h10, hhi⟩ := Finset.mem_Icc.mp hr
    refine Finset.mem_image.mpr ⟨r - 10, Finset.mem_range.mpr (by omega), by omega⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  rw [Finset.sum_image fun a _ b _ h => Nat.add_right_cancel h]
  let P : ℝ → ℝ := fun x => 16 * x ^ 3 + 264 * x ^ 2 + 1572 * x + 3330
  let F : ℕ → ℝ := fun j => P ((j + 10 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + 10)
  have hstep : ∀ j : ℕ,
      ((2 : ℝ) * ((j + 10 : ℕ) : ℝ) + 9) ^ 3 * (1 / 2 : ℝ) ^ (j + 10) ≤ F j - F (j + 1) := by
    intro j
    dsimp only [F]
    set x : ℝ := ((j + 10 : ℕ) : ℝ)
    have hx : 0 ≤ x := Nat.cast_nonneg _
    have hsucc : (((j + 1 + 10 : ℕ) : ℝ)) = x + 1 := by dsimp only [x]; push_cast; ring
    have hpow : (1 / 2 : ℝ) ^ (j + 1 + 10) = (1 / 2 : ℝ) ^ (j + 10) * (1 / 2 : ℝ) := by
      rw [show j + 1 + 10 = (j + 10) + 1 by omega, pow_succ]
    rw [hsucc, hpow]
    have hid : P x - (1 / 2 : ℝ) * P (x + 1) - (2 * x + 9) ^ 3 = 12 * x + 10 := by
      dsimp only [P]; ring
    have hle : (2 * x + 9) ^ 3 ≤ P x - (1 / 2 : ℝ) * P (x + 1) := by linarith
    calc
      (2 * x + 9) ^ 3 * (1 / 2 : ℝ) ^ (j + 10)
        ≤ (P x - (1 / 2 : ℝ) * P (x + 1)) * (1 / 2 : ℝ) ^ (j + 10) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = P x * (1 / 2 : ℝ) ^ (j + 10) -
          P (x + 1) * ((1 / 2 : ℝ) ^ (j + 10) * (1 / 2 : ℝ)) := by ring
  refine (Finset.sum_le_sum fun j _ => hstep j).trans ?_
  rw [Finset.sum_range_sub' F K]
  have hFK : 0 ≤ F K := by
    dsimp only [F, P]
    positivity
  have hF0 : F 0 = 61450 * (1 / 2 : ℝ) ^ 10 := by
    dsimp only [F, P]
    norm_num
  linarith

lemma radiusLaw_mean_poly_le (d : Dim) {M : ℕ} (hM : 20 ≤ M) :
    (radiusLaw M hM).mean (fun r => ((2 : ℝ) * (r.1 : ℕ) + 9) ^ d.toNat) ≤ 61450 := by
  unfold Law.mean
  have hpos := radiusNorm_pos hM
  have hlo := radiusNorm_lower hM
  have hdim : d.toNat ≤ 3 := by cases d <;> decide
  have heach : ∀ r : Radii M,
      (radiusLaw M hM).weight r * ((2 : ℝ) * (r.1 : ℕ) + 9) ^ d.toNat ≤
        (((2 : ℝ) * (r.1 : ℕ) + 9) ^ 3 * (1 / 2 : ℝ) ^ (r.1 : ℕ)) / radiusNorm M := by
    intro r
    dsimp only [radiusLaw]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) * (r.1 : ℕ) + 9 := by
      have : (0 : ℝ) ≤ (r.1 : ℕ) := Nat.cast_nonneg _
      linarith
    have hpow : ((2 : ℝ) * (r.1 : ℕ) + 9) ^ d.toNat ≤ ((2 : ℝ) * (r.1 : ℕ) + 9) ^ 3 :=
      pow_le_pow_right₀ h1 hdim
    rw [div_mul_eq_mul_div, mul_comm ((1 / 2 : ℝ) ^ (r.1 : ℕ))]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow (by positivity)) hpos.le
  refine (Finset.sum_le_sum fun r _ => heach r).trans ?_
  rw [← Finset.sum_div,
    Finset.sum_coe_sort (radiusSet M) (fun r => ((2 : ℝ) * r + 9) ^ 3 * (1 / 2 : ℝ) ^ r),
    div_le_iff₀ hpos]
  exact (sum_poly_cubic_half_pow_le M).trans (mul_le_mul_of_nonneg_left hlo (by norm_num))

end RadiusDistribution

section SummableCollarPrice

variable {d : Dim} {L q : ℕ} [NeZero L]

/-- **Step 3, first price bound**: expected boundary size `𝔼_r[#∂𝒪_r · ‖f‖²] ≤ 61450 · Pay`. -/
theorem mean_collarBoundary_mul_nsq_le (D : Grid d L q) {J : ℝ} (hJ : 0 < J)
    (u : Sites d L → Kind) (f : Wave d L) {M : ℕ} (hM : 20 ≤ M) :
    (radiusLaw M hM).mean
      (fun r => ((collarBoundary d q (outerRegion d L q u r.1)).card : ℝ) * nsq f) ≤
      61450 * D.payment J u f := by
  have heach : ∀ r : Radii M, 0 < (radiusLaw M hM).weight r →
      ((collarBoundary d q (outerRegion d L q u r.1)).card : ℝ) * nsq f ≤
        ((2 : ℝ) * (r.1 : ℕ) + 9) ^ d.toNat * D.payment J u f := by
    intro r _
    have hr10 : 10 ≤ r.1 := (Finset.mem_Icc.mp r.2).1
    exact collarBoundary_card_mul_nsq_le D hJ u f (by omega : 4 ≤ r.1)
  refine ((radiusLaw M hM).mean_le heach).trans ?_
  have hsc : (radiusLaw M hM).mean
      (fun r => ((2 : ℝ) * (r.1 : ℕ) + 9) ^ d.toNat * D.payment J u f) =
      (radiusLaw M hM).mean (fun r => ((2 : ℝ) * (r.1 : ℕ) + 9) ^ d.toNat) *
        D.payment J u f := by
    simp_rw [mul_comm _ (D.payment J u f)]
    rw [Law.mean_scale, mul_comm]
  rw [hsc]
  exact mul_le_mul_of_nonneg_right (radiusLaw_mean_poly_le d hM) (D.payment_nonneg hJ u f)

/-- Upper bound on the probability that a given cube `Q` falls in `∂𝒪_r` under `radiusLaw M`:
at most `147456 · (1/2)^(cubeDist M Q)`. -/
lemma mean_mem_collarBoundary_le (hq : 0 < q) (hL : q ∣ L) (u : Sites d L → Kind)
    {M : ℕ} (hM : 20 ≤ M) (Q : Sites d L) :
    (radiusLaw M hM).mean
      (fun r => if Q ∈ collarBoundary d q (outerRegion d L q u r.1) then (1 : ℝ) else 0) ≤
      147456 * (1 / 2 : ℝ) ^ (cubeDist d L q u M Q) := by
  set k := cubeDist d L q u M Q
  unfold Law.mean
  let S : Finset (Radii M) := Finset.univ.filter fun r =>
    Q ∈ collarBoundary d q (outerRegion d L q u r.1)
  have hsum_eq : (∑ r : Radii M, (radiusLaw M hM).weight r *
      (if Q ∈ collarBoundary d q (outerRegion d L q u r.1) then (1 : ℝ) else 0)) =
      ∑ r ∈ S, (radiusLaw M hM).weight r := by
    simp only [S, mul_ite, mul_one, mul_zero, Finset.sum_filter]
  rw [hsum_eq]
  by_cases hS : S.Nonempty
  · obtain ⟨r₀, hr₀S⟩ := hS
    have hr₀_mem : Q ∈ collarBoundary d q (outerRegion d L q u r₀.1) :=
      (Finset.mem_filter.mp hr₀S).2
    obtain ⟨hr₀_lo, hr₀_hi⟩ := Finset.mem_Icc.mp r₀.2
    have hk_bounds := collarBoundary_cubeDist_bounds hq hL u hr₀_lo (by omega : r₀.1 + 4 ≤ M) hr₀_mem
    have hk4 : 4 ≤ k := by dsimp only [k]; omega
    have hterm : ∀ r ∈ S, (radiusLaw M hM).weight r ≤ 16384 * (1 / 2 : ℝ) ^ k := by
      intro r hr
      have hr_mem : Q ∈ collarBoundary d q (outerRegion d L q u r.1) :=
        (Finset.mem_filter.mp hr).2
      obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Icc.mp r.2
      have hrb := collarBoundary_cubeDist_bounds hq hL u hr_lo (by omega : r.1 + 4 ≤ M) hr_mem
      have hkr : k - 4 ≤ r.1 := by dsimp only [k]; omega
      have hpow : (1 / 2 : ℝ) ^ (r.1 : ℕ) ≤ (1 / 2 : ℝ) ^ (k - 4) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hkr
      have hshift : (1 / 2 : ℝ) ^ (k - 4) = 16 * (1 / 2 : ℝ) ^ k := by
        have hk_eq : k = (k - 4) + 4 := by omega
        conv_rhs => rw [hk_eq, pow_add]
        norm_num
        ring
      calc
        (radiusLaw M hM).weight r ≤ 1024 * (1 / 2 : ℝ) ^ (r.1 : ℕ) := radiusLaw_weight_le hM r
        _ ≤ 1024 * (1 / 2 : ℝ) ^ (k - 4) := by linarith
        _ = 16384 * (1 / 2 : ℝ) ^ k := by rw [hshift]; ring
    have hcard : S.card ≤ 9 := by
      have h9 : (Finset.Icc (k - 4) (k + 4)).card = 9 := by
        rw [Nat.card_Icc]; omega
      rw [← h9]
      refine Finset.card_le_card_of_injOn Subtype.val (fun r hr => ?_)
        (fun _ _ _ _ h => Subtype.ext h)
      rw [Finset.mem_coe] at hr ⊢
      have hr_mem : Q ∈ collarBoundary d q (outerRegion d L q u r.1) :=
        (Finset.mem_filter.mp hr).2
      obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Icc.mp r.2
      have hrb := collarBoundary_cubeDist_bounds hq hL u hr_lo (by omega : r.1 + 4 ≤ M) hr_mem
      rw [Finset.mem_Icc]
      dsimp only [k]
      omega
    calc
      ∑ r ∈ S, (radiusLaw M hM).weight r
        ≤ ∑ _r ∈ S, (16384 * (1 / 2 : ℝ) ^ k) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (16384 * (1 / 2 : ℝ) ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 9 * (16384 * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 147456 * (1 / 2 : ℝ) ^ k := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    positivity

/-- Lower bound on the probability that `withinDist (r - 9) Q` holds under `radiusLaw M`:
for every `Q ∈ collar d L q M u` with `cubeDist M Q ≤ M - 19`, the single outcome
`r = cubeDist M Q + 9` contributes at least `(1/2)^(cubeDist M Q)`. -/
lemma mean_withinDist_sub_nine_ge (u : Sites d L → Kind)
    {M : ℕ} (hM : 20 ≤ M) {Q : Sites d L}
    (hQ : Q ∈ collar d L q M u) (hdist : cubeDist d L q u M Q ≤ M - 19) :
    (1 / 2 : ℝ) ^ (cubeDist d L q u M Q) ≤
      (radiusLaw M hM).mean
        (fun r => if withinDist d L q u (r.1 - 9) Q then (1 : ℝ) else 0) := by
  obtain ⟨hQc, hrich, hQM⟩ := mem_collar_iff.mp hQ
  set k := cubeDist d L q u M Q
  have hk1 : 1 ≤ k := (cubeDist_pos_iff_rich hQc).mpr hrich
  have hr₀_mem : k + 9 ∈ radiusSet M := by
    rw [radiusSet, Finset.mem_Icc]
    omega
  let r₀ : Radii M := ⟨k + 9, hr₀_mem⟩
  have hwd : withinDist d L q u (r₀.1 - 9) Q := by
    dsimp only [r₀]
    rw [Nat.add_sub_cancel]
    exact withinDist_cubeDist hQM
  have hif : (if withinDist d L q u (r₀.1 - 9) Q then (1 : ℝ) else 0) = 1 :=
    ite_eq_left hwd
  have hge := radiusLaw_weight_ge hM r₀
  have h512 : (512 : ℝ) * (1 / 2 : ℝ) ^ 9 = 1 := by norm_num
  have hterm0 : (1 / 2 : ℝ) ^ k ≤
      (radiusLaw M hM).weight r₀ *
        (if withinDist d L q u (r₀.1 - 9) Q then (1 : ℝ) else 0) := by
    rw [hif, mul_one]
    have hpow : (1 / 2 : ℝ) ^ (r₀.1 : ℕ) = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 9 := by
      dsimp only [r₀]; rw [pow_add]
    rw [hpow] at hge
    calc
      (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ k * ((512 : ℝ) * (1 / 2 : ℝ) ^ 9) := by
        rw [h512, mul_one]
      _ = 512 * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 9) := by ring
      _ ≤ (radiusLaw M hM).weight r₀ := hge
  unfold Law.mean
  refine hterm0.trans ?_
  refine Finset.single_le_sum
    (f := fun r : Radii M => (radiusLaw M hM).weight r *
      (if withinDist d L q u (r.1 - 9) Q then (1 : ℝ) else 0))
    (fun r _ => ?_) (Finset.mem_univ r₀)
  refine mul_nonneg ((radiusLaw M hM).nonnegative r) ?_
  split_ifs <;> norm_num

/-- **Step 3, dyadic collar charge absorption**: when `147456 * Cw ≤ cw_eff * s₁`,
the expected boundary charge `𝔼_r[(Cw / s₁) ∑_{Q ∈ ∂𝒪_r} g(Q)]` is absorbed by the
expected interior gain `𝔼_r[cw_eff ∑_{Q ∈ collar(M), dist(Q) ≤ r - 9} g(Q)]` plus the
exponentially small outer tail `(147456 * 2^19 * Cw * (2M + 1)^d * (1/2)^M) s₁^(d-1) Pay`. -/
theorem mean_collarBoundary_charge_absorb (D : Grid d L q) {J Cw cw_eff : ℝ}
    (hJ : 0 < J) (hCw : 0 ≤ Cw) (hcw : 0 ≤ cw_eff)
    (u : Sites d L → Kind) (f : Wave d L)
    {M : ℕ} (hM : 20 ≤ M)
    (g : Sites d L → ℝ) (hg_nn : ∀ a, 0 ≤ g a)
    (hg_cap : ∀ a ∈ collar d L q M u, g a ≤ 2 * width d J q ^ d.toNat * nsq f)
    (habsorb : 147456 * Cw ≤ cw_eff * width d J q) :
    let s₁ := width d J q
    (radiusLaw M hM).mean
      (fun r => (Cw / s₁) * ∑ Q ∈ collarBoundary d q (outerRegion d L q u r.1), g Q) ≤
    (radiusLaw M hM).mean
      (fun r => cw_eff * ∑ Q ∈ (collar d L q M u).filter (withinDist d L q u (r.1 - 9)), g Q) +
    (147456 * (2 : ℝ) ^ 19 * Cw * ((2 : ℝ) * M + 1) ^ d.toNat * (1 / 2 : ℝ) ^ M) *
      (s₁ ^ (d.toNat - 1) * D.payment J u f) := by
  intro s₁
  have hs₁ : 0 < s₁ := by
    have := D.positive
    have := polaronR_pos d (show 0 < 4 / J by positivity)
    dsimp only [s₁, width]; positivity
  set π := radiusLaw M hM
  set F := collar d L q M u
  have hsub_r : ∀ r : Radii M, collarBoundary d q (outerRegion d L q u r.1) ⊆ F := by
    intro r Q hQ
    obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Icc.mp r.2
    have h1 := collarBoundary_subset_collar D.positive D.divides u (by omega : 4 ≤ r.1) hQ
    obtain ⟨hQc, hrich, hwd⟩ := mem_collar_iff.mp h1
    exact mem_collar_iff.mpr ⟨hQc, hrich, withinDist_mono (by omega : r.1 + 4 ≤ M) hwd⟩
  have hlhs_eq : π.mean (fun r => (Cw / s₁) *
      ∑ Q ∈ collarBoundary d q (outerRegion d L q u r.1), g Q) =
      ∑ Q ∈ F, (Cw / s₁) * g Q *
        π.mean (fun r => if Q ∈ collarBoundary d q (outerRegion d L q u r.1) then (1 : ℝ) else 0) := by
    have hrew : ∀ r : Radii M,
        ∑ Q ∈ collarBoundary d q (outerRegion d L q u r.1), g Q =
        ∑ Q ∈ F, g Q * (if Q ∈ collarBoundary d q (outerRegion d L q u r.1) then (1 : ℝ) else 0) := by
      intro r
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      congr 1
      ext Q
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hsub_r r h, h⟩, And.right⟩
    simp_rw [hrew, Law.mean_scale, Law.mean_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Law.mean_scale]
    ring
  have hrhs_eq : π.mean (fun r => cw_eff *
      ∑ Q ∈ F.filter (withinDist d L q u (r.1 - 9)), g Q) =
      ∑ Q ∈ F, cw_eff * g Q *
        π.mean (fun r => if withinDist d L q u (r.1 - 9) Q then (1 : ℝ) else 0) := by
    have hrew : ∀ r : Radii M,
        ∑ Q ∈ F.filter (withinDist d L q u (r.1 - 9)), g Q =
        ∑ Q ∈ F, g Q * (if withinDist d L q u (r.1 - 9) Q then (1 : ℝ) else 0) := by
      intro r
      simp [Finset.sum_filter, mul_ite]
    simp_rw [hrew, Law.mean_scale, Law.mean_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Law.mean_scale]
    ring
  rw [hlhs_eq, hrhs_eq]
  have hCw_s : 147456 * (Cw / s₁) ≤ cw_eff := by
    rw [← mul_div_assoc, div_le_iff₀ hs₁]
    exact habsorb
  have hsplit : ∀ Q ∈ F,
      (Cw / s₁) * g Q *
        π.mean (fun r => if Q ∈ collarBoundary d q (outerRegion d L q u r.1) then (1 : ℝ) else 0) ≤
      cw_eff * g Q *
        π.mean (fun r => if withinDist d L q u (r.1 - 9) Q then (1 : ℝ) else 0) +
      (147456 * (2 : ℝ) ^ 19 * Cw * (1 / 2 : ℝ) ^ M * s₁ ^ (d.toNat - 1)) * nsq f := by
    intro Q hQF
    have hprob_le := mean_mem_collarBoundary_le D.positive D.divides u hM Q
    set k := cubeDist d L q u M Q
    have hstep1 : (Cw / s₁) * g Q *
        π.mean (fun r => if Q ∈ collarBoundary d q (outerRegion d L q u r.1) then (1 : ℝ) else 0) ≤
        (147456 * (Cw / s₁)) * g Q * (1 / 2 : ℝ) ^ k := by
      have hm := mul_le_mul_of_nonneg_left hprob_le (mul_nonneg (div_nonneg hCw hs₁.le) (hg_nn Q))
      linarith [show (Cw / s₁) * g Q * (147456 * (1 / 2 : ℝ) ^ k) =
        (147456 * (Cw / s₁)) * g Q * (1 / 2 : ℝ) ^ k by ring]
    by_cases hk : k ≤ M - 19
    · have hprob_ge := mean_withinDist_sub_nine_ge u hM hQF hk
      have h1 : (147456 * (Cw / s₁)) * g Q * (1 / 2 : ℝ) ^ k ≤
          cw_eff * g Q * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCw_s (hg_nn Q)) (by positivity)
      have h2 : cw_eff * g Q * (1 / 2 : ℝ) ^ k ≤
          cw_eff * g Q *
            π.mean (fun r => if withinDist d L q u (r.1 - 9) Q then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left hprob_ge (mul_nonneg hcw (hg_nn Q))
      have htail_nn : 0 ≤ (147456 * (2 : ℝ) ^ 19 * Cw * (1 / 2 : ℝ) ^ M *
          s₁ ^ (d.toNat - 1)) * nsq f := by
        have := nsq_nonneg f; positivity
      linarith
    · have hk_ge : M - 18 ≤ k := by omega
      have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (M - 18) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_ge
      have hshift : (1 / 2 : ℝ) ^ (M - 18) = (2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ M := by
        have hM_eq : M = (M - 18) + 18 := by omega
        conv_rhs => rw [hM_eq, pow_add]
        norm_num
        ring
      have hgain_nn : 0 ≤ cw_eff * g Q *
          π.mean (fun r => if withinDist d L q u (r.1 - 9) Q then (1 : ℝ) else 0) := by
        refine mul_nonneg (mul_nonneg hcw (hg_nn Q)) (Finset.sum_nonneg fun r _ => ?_)
        refine mul_nonneg (π.nonnegative r) ?_
        dsimp only
        split_ifs <;> norm_num
      have hs_pow : s₁ ^ d.toNat = s₁ * s₁ ^ (d.toNat - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by cases d <;> decide)]
      have hgQ := hg_cap Q hQF
      have hbound : (147456 * (Cw / s₁)) * g Q * (1 / 2 : ℝ) ^ k ≤
          (147456 * (2 : ℝ) ^ 19 * Cw * (1 / 2 : ℝ) ^ M * s₁ ^ (d.toNat - 1)) * nsq f := by
        calc
          (147456 * (Cw / s₁)) * g Q * (1 / 2 : ℝ) ^ k
            ≤ (147456 * (Cw / s₁)) * (2 * s₁ ^ d.toNat * nsq f) * ((2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ M) := by
              have ha := mul_le_mul hgQ (hpow.trans_eq hshift) (by positivity)
                (by have := nsq_nonneg f; positivity)
              have hb := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 147456 * (Cw / s₁))
              linarith
          _ = (147456 * (2 : ℝ) ^ 19 * Cw * (1 / 2 : ℝ) ^ M * s₁ ^ (d.toNat - 1)) * nsq f := by
              rw [hs_pow]; field_simp [hs₁.ne']
      linarith
  refine (Finset.sum_le_sum hsplit).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  have hF_le := collar_card_mul_nsq_le D hJ u f M
  have hcoeff : 0 ≤ 147456 * (2 : ℝ) ^ 19 * Cw * (1 / 2 : ℝ) ^ M * s₁ ^ (d.toNat - 1) := by
    positivity
  calc
    (F.card : ℝ) * ((147456 * (2 : ℝ) ^ 19 * Cw * (1 / 2 : ℝ) ^ M * s₁ ^ (d.toNat - 1)) * nsq f)
      = (147456 * (2 : ℝ) ^ 19 * Cw * (1 / 2 : ℝ) ^ M * s₁ ^ (d.toNat - 1)) *
          ((F.card : ℝ) * nsq f) := by ring
    _ ≤ (147456 * (2 : ℝ) ^ 19 * Cw * (1 / 2 : ℝ) ^ M * s₁ ^ (d.toNat - 1)) *
          (((2 : ℝ) * M + 1) ^ d.toNat * D.payment J u f) :=
        mul_le_mul_of_nonneg_left hF_le hcoeff
    _ = (147456 * (2 : ℝ) ^ 19 * Cw * ((2 : ℝ) * M + 1) ^ d.toNat * (1 / 2 : ℝ) ^ M) *
          (s₁ ^ (d.toNat - 1) * D.payment J u f) := by ring

/-- Elementary exponential decay `((2M + 1)^3) ≤ 4913 · (3/2)^(M - 8)` for `8 ≤ M`,
giving `∃ M ≥ 20, ((2M + 1)^d) * (1/2)^M ≤ ε` for every `ε > 0`. -/
lemma exists_radius_cutoff (d : Dim) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 20 ≤ M ∧ ((2 : ℝ) * M + 1) ^ d.toNat * (1 / 2 : ℝ) ^ M ≤ ε := by
  have hcub : ∀ k : ℕ, ((2 : ℝ) * ((k + 8 : ℕ) : ℝ) + 1) ^ 3 ≤ 4913 * (3 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hratio : ((2 : ℝ) * ((k + 1 + 8 : ℕ) : ℝ) + 1) ≤
          (19 / 17 : ℝ) * ((2 : ℝ) * ((k + 8 : ℕ) : ℝ) + 1) := by
        push_cast; linarith
      have hpow3 : ((2 : ℝ) * ((k + 1 + 8 : ℕ) : ℝ) + 1) ^ 3 ≤
          (19 / 17 : ℝ) ^ 3 * ((2 : ℝ) * ((k + 8 : ℕ) : ℝ) + 1) ^ 3 := by
        have hp := pow_le_pow_left₀ (by positivity) hratio 3
        rwa [mul_pow] at hp
      have hnum : (19 / 17 : ℝ) ^ 3 ≤ (3 / 2 : ℝ) := by norm_num
      calc
        ((2 : ℝ) * ((k + 1 + 8 : ℕ) : ℝ) + 1) ^ 3
          ≤ (19 / 17 : ℝ) ^ 3 * ((2 : ℝ) * ((k + 8 : ℕ) : ℝ) + 1) ^ 3 := hpow3
        _ ≤ (3 / 2 : ℝ) * (4913 * (3 / 2 : ℝ) ^ k) :=
            mul_le_mul hnum ih (by positivity) (by norm_num)
        _ = 4913 * (3 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  have hlim : Tendsto (fun k : ℕ => (4913 * (1 / 2 : ℝ) ^ 8) * (3 / 4 : ℝ) ^ k)
      atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).const_mul
        (4913 * (1 / 2 : ℝ) ^ 8)
    rwa [mul_zero] at h0
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  let k := max K 12
  refine ⟨k + 8, by omega, ?_⟩
  have hdim : d.toNat ≤ 3 := by cases d <;> decide
  have h1 : (1 : ℝ) ≤ (2 : ℝ) * ((k + 8 : ℕ) : ℝ) + 1 := by
    have : (0 : ℝ) ≤ ((k + 8 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  calc
    ((2 : ℝ) * ((k + 8 : ℕ) : ℝ) + 1) ^ d.toNat * (1 / 2 : ℝ) ^ (k + 8)
      ≤ ((2 : ℝ) * ((k + 8 : ℕ) : ℝ) + 1) ^ 3 * (1 / 2 : ℝ) ^ (k + 8) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hdim) (by positivity)
    _ ≤ (4913 * (3 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 8) := by
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right (hcub k) (by positivity)
    _ = (4913 * (1 / 2 : ℝ) ^ 8) * (3 / 4 : ℝ) ^ k := by
        rw [show (3 / 4 : ℝ) = (3 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num, mul_pow]
        ring
    _ ≤ ε := (hK k (le_max_left K 12)).le

end SummableCollarPrice

end Absorb
end WeakExchange
