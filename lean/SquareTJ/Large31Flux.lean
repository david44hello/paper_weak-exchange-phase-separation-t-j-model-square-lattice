-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardPlane.Body.Defs
import Mathlib

/-!
# The jumps cost at most the energy of the flipped spin (`SquareTJ.Large31Flux`)

This is the core of the proof of `T ≤ (1 + Cδ) G + …` in Section 3.4, for cells with sides up to `R^{2/3 - c}`.
All cells of all rows in one direction are treated together. The cell `j` has the next cell `s j`, `u j` is the
jump at the wall between them divided by the distance `ℓ_j` of the middles, and `h j i c` is the amplitude with a
flipped spin at the site number `i` of the line `c` in the cell `j`. The test function is linear along every cell. So the
sum of `h` over a cell enters only with a constant factor, and the energy of the test function is `∑ σ ℓ_j |u j|²`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open Finset
open scoped BigOperators ComplexConjugate

/-- Summation by parts for a linear test function. -/
lemma abel_linear_aux (A D : ℂ) (h : ℕ → ℂ) (m : ℕ) :
    ∑ i ∈ range m, (A + ((i : ℂ) + 1) * D) * (h (i + 1) - h i) + D * ∑ i ∈ range (m + 1), h i =
      (A + ((m : ℂ) + 1) * D) * h m - A * h 0 := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ _ (m + 1), mul_add]
    push_cast
    linear_combination ih

/-- The boundary terms of a linear test function with the end values `A` and `B`. -/
lemma abel_linear {n : ℕ} (hn : 1 ≤ n) (A B : ℂ) (h : ℕ → ℂ) :
    B * h (n - 1) - A * h 0 =
      ∑ i ∈ range (n - 1), (A + ((i : ℂ) + 1) * ((B - A) / n)) * (h (i + 1) - h i) +
        (B - A) / n * ∑ i ∈ range n, h i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have h1 := abel_linear_aux A ((B - A) / ((m + 1 : ℕ) : ℂ)) h m
  rw [Nat.add_sub_cancel, h1]
  push_cast
  rw [mul_div_cancel₀ _ hm]
  ring

lemma norm_sq_convex (A B : ℂ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ‖A + (t : ℂ) * (B - A)‖ ^ 2 ≤ (1 - t) * ‖A‖ ^ 2 + t * ‖B‖ ^ 2 := by
  have e : A + (t : ℂ) * (B - A) = ((1 - t : ℝ) : ℂ) * A + (t : ℂ) * B := by push_cast; ring
  have h2 : ‖A + (t : ℂ) * (B - A)‖ ≤ (1 - t) * ‖A‖ + t * ‖B‖ := by
    rw [e]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0,
      Real.norm_of_nonneg (by linarith)]
  refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (‖A‖ - ‖B‖))]

lemma sum_succ_eq (m : ℕ) : ∑ i ∈ range m, ((i : ℝ) + 1) = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

/-- The energy of the linear test function. -/
lemma linear_energy {n : ℕ} (hn : 1 ≤ n) (A B : ℂ) :
    ∑ i ∈ range (n - 1), ‖A + ((i : ℂ) + 1) * ((B - A) / n)‖ ^ 2 ≤ (n : ℝ) / 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ i ∈ range (n - 1), ‖A + ((i : ℂ) + 1) * ((B - A) / n)‖ ^ 2 ≤
      (1 - ((i : ℝ) + 1) / n) * ‖A‖ ^ 2 + ((i : ℝ) + 1) / n * ‖B‖ ^ 2 := by
    intro i hi
    have hi' : i + 1 ≤ n := by have := mem_range.1 hi; omega
    have hi'' : ((i : ℝ) + 1) ≤ n := by exact_mod_cast hi'
    have e : ((i : ℂ) + 1) * ((B - A) / n) = (((((i : ℝ) + 1) / n : ℝ)) : ℂ) * (B - A) := by
      push_cast; ring
    rw [e]
    exact norm_sq_convex A B (by positivity) ((div_le_one hn0).2 hi'')
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, ← sum_div, sum_succ_eq, sum_const,
    card_range, nsmul_eq_mul, mul_one, Nat.cast_sub hn, Nat.cast_one]
  have e1 : (n : ℝ) - 1 - ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1) / 2 / n = ((n : ℝ) - 1) / 2 := by
    field_simp; ring
  have e2 : ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1) / 2 / n = ((n : ℝ) - 1) / 2 := by
    field_simp; ring
  rw [e1, e2]
  nlinarith [sq_nonneg ‖A‖, sq_nonneg ‖B‖]

lemma re_mul_le (z w : ℂ) : (z * w).re ≤ ‖z‖ ^ 2 / 2 + ‖w‖ ^ 2 / 2 := by
  have h1 : (z * w).re ≤ ‖z‖ * ‖w‖ := (Complex.re_le_norm _).trans (norm_mul _ _).le
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

/-- `x y ≤ (p x² + y² / p) / 2`. -/
lemma young {x y p : ℝ} (hp : 0 < p) : x * y ≤ p / 2 * x ^ 2 + y ^ 2 / (2 * p) := by
  have h : p / 2 * x ^ 2 + y ^ 2 / (2 * p) - x * y = (p * x - y) ^ 2 / (2 * p) := by
    field_simp; ring
  have h2 : 0 ≤ (p * x - y) ^ 2 / (2 * p) := by positivity
  linarith

variable {ι Λ : Type*} [Fintype ι] [DecidableEq Λ]

lemma linear_norm_le {n : ℕ} {i : ℕ} (hi : i ∈ range (n - 1)) (A B : ℂ) :
    ‖A + ((i : ℂ) + 1) * ((B - A) / n)‖ ≤ ‖A‖ + ‖B‖ := by
  have hi' : i + 1 ≤ n := by have := mem_range.1 hi; omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hi'' : ((i : ℝ) + 1) / n ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast hi')
  have h0 : 0 ≤ ((i : ℝ) + 1) / n := by positivity
  have e : A + ((i : ℂ) + 1) * ((B - A) / n) =
      ((1 - ((i : ℝ) + 1) / n : ℝ) : ℂ) * A + (((((i : ℝ) + 1) / n : ℝ)) : ℂ) * B := by
    push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) hi''

omit [DecidableEq Λ] in
/-- One cell: the boundary terms are at most half of the energy of the test function plus half of the energy of `h` on the good
bonds, up to the sum of `h` over the cell and the jumps on the other bonds. -/
lemma cell_flux (S : Finset Λ) {n : ℕ} (hn : 1 ≤ n) (A B : ℂ) (h : ℕ → Λ → ℂ) (E : Λ → Finset ℕ) :
    (∑ c ∈ S, (B * h (n - 1) c - A * h 0 c)).re ≤
      S.card * ((n : ℝ) / 4 * (‖A‖ ^ 2 + ‖B‖ ^ 2)) +
        1 / 2 * ∑ c ∈ S, ∑ i ∈ range (n - 1) \ E c, ‖h (i + 1) c - h i c‖ ^ 2 +
        (‖A‖ + ‖B‖) * ∑ c ∈ S, ∑ i ∈ range (n - 1) ∩ E c, ‖h (i + 1) c - h i c‖ +
        (‖A‖ + ‖B‖) / n * ‖∑ c ∈ S, ∑ i ∈ range n, h i c‖ := by
  have e : ∑ c ∈ S, (B * h (n - 1) c - A * h 0 c) =
      ∑ c ∈ S, ∑ i ∈ range (n - 1), (A + ((i : ℂ) + 1) * ((B - A) / n)) * (h (i + 1) c - h i c) +
        (B - A) / n * ∑ c ∈ S, ∑ i ∈ range n, h i c := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => abel_linear hn A B fun i => h i c
  rw [e, Complex.add_re, Complex.re_sum]
  have h1 : ∀ c ∈ S, (∑ i ∈ range (n - 1), (A + ((i : ℂ) + 1) * ((B - A) / n)) * (h (i + 1) c - h i c)).re ≤
      (n : ℝ) / 4 * (‖A‖ ^ 2 + ‖B‖ ^ 2) + 1 / 2 * ∑ i ∈ range (n - 1) \ E c, ‖h (i + 1) c - h i c‖ ^ 2 +
        (‖A‖ + ‖B‖) * ∑ i ∈ range (n - 1) ∩ E c, ‖h (i + 1) c - h i c‖ := by
    intro c _
    rw [Complex.re_sum, ← sum_inter_add_sum_sdiff (range (n - 1)) (E c)]
    have a1 : ∑ i ∈ range (n - 1) ∩ E c, ((A + ((i : ℂ) + 1) * ((B - A) / n)) * (h (i + 1) c - h i c)).re ≤
        (‖A‖ + ‖B‖) * ∑ i ∈ range (n - 1) ∩ E c, ‖h (i + 1) c - h i c‖ := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => (Complex.re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (linear_norm_le (mem_inter.1 hi).1 A B) (norm_nonneg _)
    have a2 : ∑ i ∈ range (n - 1) \ E c, ((A + ((i : ℂ) + 1) * ((B - A) / n)) * (h (i + 1) c - h i c)).re ≤
        (n : ℝ) / 4 * (‖A‖ ^ 2 + ‖B‖ ^ 2) + 1 / 2 * ∑ i ∈ range (n - 1) \ E c, ‖h (i + 1) c - h i c‖ ^ 2 := by
      refine (sum_le_sum fun i _ => re_mul_le _ _).trans ?_
      rw [sum_add_distrib, ← sum_div, ← sum_div]
      have b1 := linear_energy hn A B
      have b2 : ∑ i ∈ range (n - 1) \ E c, ‖A + ((i : ℂ) + 1) * ((B - A) / n)‖ ^ 2 ≤
          ∑ i ∈ range (n - 1), ‖A + ((i : ℂ) + 1) * ((B - A) / n)‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sq_nonneg _
      linarith
    linarith
  have h2 : ((B - A) / n * ∑ c ∈ S, ∑ i ∈ range n, h i c).re ≤
      (‖A‖ + ‖B‖) / n * ‖∑ c ∈ S, ∑ i ∈ range n, h i c‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_div, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)) (norm_nonneg _)
    linarith [norm_sub_le B A]
  have h3 := sum_le_sum h1
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum] at h3
  linarith

/-- **The jumps cost at most the energy of the flipped spin.** The cells `j` have the lengths `d j`, the cross-sections have
`σ j` lines, and `S j` are the good lines of the cell `j`. On a line that is good for both cells the jump
`ℓ_j u_j` is a combination of the amplitudes with the flipped spin at the two ends next to the wall, up to `ρ`. The set `E j c`
contains the bonds on the line `c` where `h` jumps over a gap. There the jumps enter with the square of their sum on the line,
divided by `l`. So they are small if the gaps on every good line are short in total. -/
theorem flux_bound (s : ι ≃ ι) (d σ : ι → ℝ) (n : ι → ℕ) (S : ι → Finset Λ) (u : ι → ℂ) (a₁ a₂ : ι → ℂ)
    (h : ι → ℕ → Λ → ℂ) (E : ι → Λ → Finset ℕ) (ρ : ι → Λ → ℂ) {l θ η : ℝ} (hl : 0 < l) (hθ : 0 < θ) (hη : 0 < η)
    (hn : ∀ j, 1 ≤ n j) (hnd : ∀ j, (n j : ℝ) ≤ d j) (hnl : ∀ j, l ≤ 2 * n j) (hdl : ∀ j, l ≤ d j)
    (hσ : ∀ j, 0 < σ j) (hσs : ∀ j, σ (s j) = σ j) (hS : ∀ j, ((S j).card : ℝ) ≤ σ j)
    (hSS : ∀ j, (1 - 2 * θ) * σ j ≤ ((S j ∩ S (s j)).card : ℝ))
    (hS1 : ∀ j, ((S j \ S (s j)).card : ℝ) ≤ θ * σ j) (hS2 : ∀ j, ((S (s j) \ S j).card : ℝ) ≤ θ * σ j)
    (ha₁ : ∀ j, ‖a₁ j‖ ≤ 1) (ha₂ : ∀ j, ‖a₂ j‖ ≤ 1)
    (hrel : ∀ j, u j ≠ 0 → ∀ c ∈ S j ∩ S (s j),
      (((d j + d (s j)) / 2 : ℝ) : ℂ) * u j = -(a₁ j * h j (n j - 1) c + a₂ j * h (s j) 0 c) + ρ j c) :
    (1 - 4 * θ - 11 * η) * ∑ j, σ j * ((d j + d (s j)) / 2) * ‖u j‖ ^ 2 ≤
      ∑ j, ∑ c ∈ S j, ∑ i ∈ range (n j - 1) \ E j c, ‖h j (i + 1) c - h j i c‖ ^ 2 +
        1 / (η * l) * ∑ j, ∑ c ∈ S j, (∑ i ∈ range (n j - 1) ∩ E j c, ‖h j (i + 1) c - h j i c‖) ^ 2 +
        8 / η * ∑ j, ‖∑ c ∈ S j, ∑ i ∈ range (n j), h j i c‖ ^ 2 / (σ j * l ^ 3) +
        θ / (η * l) * ∑ j, ∑ c ∈ S j, (‖h j (n j - 1) c‖ ^ 2 + ‖h j 0 c‖ ^ 2) +
        1 / (η * l) * ∑ j, ∑ c ∈ S j ∩ S (s j), ‖ρ j c‖ ^ 2 := by
  classical
  set el : ι → ℝ := fun j => (d j + d (s j)) / 2 with hel
  have hell : ∀ j, l ≤ el j := fun j => by have := hdl j; have := hdl (s j); simp only [hel]; linarith
  -- the end values of the test function
  set QR : ι → ℂ := fun j => -(conj (u j) * a₁ j) with hQR
  set QL : ι → ℂ := fun k => conj (u (s.symm k)) * a₂ (s.symm k) with hQL
  have hQRn : ∀ j, ‖QR j‖ ≤ ‖u j‖ := fun j => by
    simp only [hQR, norm_neg, norm_mul, RCLike.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) (ha₁ j)
  have hQLn : ∀ j, ‖QL (s j)‖ ≤ ‖u j‖ := fun j => by
    simp only [hQL, Equiv.symm_apply_apply, norm_mul, RCLike.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) (ha₂ j)
  -- the walls
  have hwall : ∀ j, ((S j ∩ S (s j)).card : ℝ) * (el j * ‖u j‖ ^ 2) ≤
      (∑ c ∈ S j, QR j * h j (n j - 1) c).re - (∑ c ∈ S (s j), QL (s j) * h (s j) 0 c).re +
        3 * (η * (σ j * l)) / 2 * ‖u j‖ ^ 2 +
        θ / (2 * (η * l)) * (∑ c ∈ S j, ‖h j (n j - 1) c‖ ^ 2 + ∑ c ∈ S (s j), ‖h (s j) 0 c‖ ^ 2) +
        1 / (2 * (η * l)) * ∑ c ∈ S j ∩ S (s j), ‖ρ j c‖ ^ 2 := by
    intro j
    have hσj := hσ j
    by_cases hu : u j = 0
    · have h1 : QR j = 0 := by simp [hQR, hu]
      have h2 : QL (s j) = 0 := by simp [hQL, hu]
      have h3 : 0 ≤ θ / (2 * (η * l)) * (∑ c ∈ S j, ‖h j (n j - 1) c‖ ^ 2 + ∑ c ∈ S (s j), ‖h (s j) 0 c‖ ^ 2) := by
        positivity
      have h4 : 0 ≤ 1 / (2 * (η * l)) * ∑ c ∈ S j ∩ S (s j), ‖ρ j c‖ ^ 2 := by positivity
      simp only [h1, h2, hu, zero_mul, sum_const_zero, Complex.zero_re, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, sub_zero, zero_add]
      exact add_nonneg h3 h4
    -- the identity
    have hid : (((S j ∩ S (s j)).card : ℝ) * (el j * ‖u j‖ ^ 2) : ℝ) =
        (∑ c ∈ S j ∩ S (s j), (QR j * h j (n j - 1) c - QL (s j) * h (s j) 0 c + conj (u j) * ρ j c)).re := by
      have h1 : ∀ c ∈ S j ∩ S (s j), QR j * h j (n j - 1) c - QL (s j) * h (s j) 0 c + conj (u j) * ρ j c =
          ((el j * ‖u j‖ ^ 2 : ℝ) : ℂ) := by
        intro c hc
        have h2 := hrel j hu c hc
        have h3 : conj (u j) * u j = ((‖u j‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul']; push_cast; ring
        simp only [hQR, hQL, Equiv.symm_apply_apply]
        have h4 : -(conj (u j) * a₁ j) * h j (n j - 1) c - conj (u j) * a₂ j * h (s j) 0 c + conj (u j) * ρ j c =
            conj (u j) * ((el j : ℂ) * u j) := by rw [h2]; ring
        rw [h4]
        push_cast at h3 ⊢
        linear_combination (el j : ℂ) * h3
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
      norm_cast
    rw [hid, sum_add_distrib, sum_sub_distrib, Complex.add_re, Complex.sub_re]
    have s1 : ∑ c ∈ S j ∩ S (s j), QR j * h j (n j - 1) c =
        ∑ c ∈ S j, QR j * h j (n j - 1) c - ∑ c ∈ S j \ S (s j), QR j * h j (n j - 1) c := by
      rw [← sum_inter_add_sum_sdiff (S j) (S (s j))]; ring
    have s2 : ∑ c ∈ S j ∩ S (s j), QL (s j) * h (s j) 0 c =
        ∑ c ∈ S (s j), QL (s j) * h (s j) 0 c - ∑ c ∈ S (s j) \ S j, QL (s j) * h (s j) 0 c := by
      rw [inter_comm, ← sum_inter_add_sum_sdiff (S (s j)) (S j)]; ring
    rw [s1, s2, Complex.sub_re, Complex.sub_re]
    -- a sum over few lines
    have hfew : ∀ (T U : Finset Λ) (_ : T ⊆ U) (_ : (T.card : ℝ) ≤ θ * σ j) (Q : ℂ) (_ : ‖Q‖ ≤ ‖u j‖) (φ : Λ → ℂ),
        |(∑ c ∈ T, Q * φ c).re| ≤ η * (σ j * l) / 2 * ‖u j‖ ^ 2 + θ / (2 * (η * l)) * ∑ c ∈ U, ‖φ c‖ ^ 2 := by
      intro T U hTU hT Q hQ φ
      have hp : 0 < η * l / θ := by positivity
      have h1 : |(∑ c ∈ T, Q * φ c).re| ≤ ∑ c ∈ T, (η * l / θ / 2 * ‖u j‖ ^ 2 + ‖φ c‖ ^ 2 / (2 * (η * l / θ))) := by
        refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_))
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right hQ (norm_nonneg _)).trans (young hp)
      refine h1.trans ?_
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div]
      have h2 : (T.card : ℝ) * (η * l / θ / 2 * ‖u j‖ ^ 2) ≤ η * (σ j * l) / 2 * ‖u j‖ ^ 2 := by
        calc _ ≤ θ * σ j * (η * l / θ / 2 * ‖u j‖ ^ 2) := mul_le_mul_of_nonneg_right hT (by positivity)
          _ = _ := by field_simp
      have h3 : (∑ c ∈ T, ‖φ c‖ ^ 2) / (2 * (η * l / θ)) ≤ θ / (2 * (η * l)) * ∑ c ∈ U, ‖φ c‖ ^ 2 := by
        calc _ = θ / (2 * (η * l)) * ∑ c ∈ T, ‖φ c‖ ^ 2 := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hTU fun _ _ _ => sq_nonneg _) (by positivity)
      linarith
    have f1 := hfew (S j \ S (s j)) (S j) sdiff_subset (hS1 j) (QR j) (hQRn j) fun c => h j (n j - 1) c
    have f2 := hfew (S (s j) \ S j) (S (s j)) sdiff_subset (hS2 j) (QL (s j)) (hQLn j) fun c => h (s j) 0 c
    -- the rest `ρ`
    have f3 : (∑ c ∈ S j ∩ S (s j), conj (u j) * ρ j c).re ≤
        η * (σ j * l) / 2 * ‖u j‖ ^ 2 + 1 / (2 * (η * l)) * ∑ c ∈ S j ∩ S (s j), ‖ρ j c‖ ^ 2 := by
      have hp : 0 < η * l := by positivity
      refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      have h1 : ∀ c ∈ S j ∩ S (s j), ‖conj (u j) * ρ j c‖ ≤ η * l / 2 * ‖u j‖ ^ 2 + ‖ρ j c‖ ^ 2 / (2 * (η * l)) := by
        intro c _
        rw [norm_mul, RCLike.norm_conj]
        exact young hp
      refine (sum_le_sum h1).trans ?_
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div]
      have h2 : ((S j ∩ S (s j)).card : ℝ) ≤ σ j :=
        (Nat.cast_le.2 (card_le_card inter_subset_left)).trans (hS j)
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ η * l / 2 * ‖u j‖ ^ 2 by positivity)
      have e : (∑ c ∈ S j ∩ S (s j), ‖ρ j c‖ ^ 2) / (2 * (η * l)) =
          1 / (2 * (η * l)) * ∑ c ∈ S j ∩ S (s j), ‖ρ j c‖ ^ 2 := by ring
      rw [e]
      linarith
    have g1 := (abs_le.1 f1).1
    have g2 := (abs_le.1 f2).2
    linarith
  -- the cells
  have hcell : ∀ j, (∑ c ∈ S j, QR j * h j (n j - 1) c).re - (∑ c ∈ S j, QL j * h j 0 c).re ≤
      σ j * (d j / 4 * (‖u (s.symm j)‖ ^ 2 + ‖u j‖ ^ 2)) +
        1 / 2 * ∑ c ∈ S j, ∑ i ∈ range (n j - 1) \ E j c, ‖h j (i + 1) c - h j i c‖ ^ 2 +
        (η * (σ j * l) * (‖u (s.symm j)‖ ^ 2 + ‖u j‖ ^ 2) +
          1 / (2 * (η * l)) * ∑ c ∈ S j, (∑ i ∈ range (n j - 1) ∩ E j c, ‖h j (i + 1) c - h j i c‖) ^ 2) +
        (η * (σ j * l) * (‖u (s.symm j)‖ ^ 2 + ‖u j‖ ^ 2) +
          4 / η * (‖∑ c ∈ S j, ∑ i ∈ range (n j), h j i c‖ ^ 2 / (σ j * l ^ 3))) := by
    intro j
    have hσj := hσ j
    have hQL' : ‖QL j‖ ≤ ‖u (s.symm j)‖ := by
      have := hQLn (s.symm j); rwa [Equiv.apply_symm_apply] at this
    have hq : ‖QL j‖ ^ 2 + ‖QR j‖ ^ 2 ≤ ‖u (s.symm j)‖ ^ 2 + ‖u j‖ ^ 2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) hQL' 2) (pow_le_pow_left₀ (norm_nonneg _) (hQRn j) 2)
    have h1 := cell_flux (S j) (hn j) (QL j) (QR j) (h j) (E j)
    rw [sum_sub_distrib, Complex.sub_re] at h1
    have hn0 : (0 : ℝ) < n j := by exact_mod_cast hn j
    have h2 : ((S j).card : ℝ) * ((n j : ℝ) / 4 * (‖QL j‖ ^ 2 + ‖QR j‖ ^ 2)) ≤
        σ j * (d j / 4 * (‖u (s.symm j)‖ ^ 2 + ‖u j‖ ^ 2)) := by
      have := hnd j
      have := hS j
      have : (0 : ℝ) ≤ d j := hn0.le.trans (hnd j)
      gcongr
    have hJ : (‖QL j‖ + ‖QR j‖) * ∑ c ∈ S j, ∑ i ∈ range (n j - 1) ∩ E j c, ‖h j (i + 1) c - h j i c‖ ≤
        η * (σ j * l) * (‖u (s.symm j)‖ ^ 2 + ‖u j‖ ^ 2) +
          1 / (2 * (η * l)) * ∑ c ∈ S j, (∑ i ∈ range (n j - 1) ∩ E j c, ‖h j (i + 1) c - h j i c‖) ^ 2 := by
      have hp : 0 < η * l := by positivity
      have b1 : ∀ c ∈ S j, (‖QL j‖ + ‖QR j‖) * ∑ i ∈ range (n j - 1) ∩ E j c, ‖h j (i + 1) c - h j i c‖ ≤
          η * l * (‖u (s.symm j)‖ ^ 2 + ‖u j‖ ^ 2) +
            (∑ i ∈ range (n j - 1) ∩ E j c, ‖h j (i + 1) c - h j i c‖) ^ 2 / (2 * (η * l)) := by
        intro c _
        refine (mul_le_mul_of_nonneg_right (add_le_add hQL' (hQRn j)) (sum_nonneg fun _ _ => norm_nonneg _)).trans ?_
        refine (young hp).trans (add_le_add ?_ le_rfl)
        have b2 : (‖u (s.symm j)‖ + ‖u j‖) ^ 2 ≤ 2 * (‖u (s.symm j)‖ ^ 2 + ‖u j‖ ^ 2) := add_sq_le
        have b3 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ η * l / 2 by positivity)
        linarith
      rw [mul_sum]
      refine (sum_le_sum b1).trans ?_
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div]
      have b4 := mul_le_mul_of_nonneg_right (hS j)
        (show 0 ≤ η * l * (‖u (s.symm j)‖ ^ 2 + ‖u j‖ ^ 2) by positivity)
      refine add_le_add (b4.trans (le_of_eq (by ring))) (le_of_eq (by ring))
    set Z := ‖∑ c ∈ S j, ∑ i ∈ range (n j), h j i c‖ with hZ
    have hZ0 : 0 ≤ Z := norm_nonneg _
    have h3 : (‖QL j‖ + ‖QR j‖) / n j * Z ≤ 2 / l * ((‖u (s.symm j)‖ + ‖u j‖) * Z) := by
      have e1 : (‖QL j‖ + ‖QR j‖) / n j ≤ (‖u (s.symm j)‖ + ‖u j‖) * (2 / l) := by
        rw [div_eq_mul_one_div]
        refine mul_le_mul (add_le_add hQL' (hQRn j)) ?_ (by positivity) (by positivity)
        rw [div_le_div_iff₀ hn0 hl]
        linarith [hnl j]
      calc _ ≤ (‖u (s.symm j)‖ + ‖u j‖) * (2 / l) * Z := mul_le_mul_of_nonneg_right e1 hZ0
        _ = _ := by ring
    have h4 : 2 / l * ((‖u (s.symm j)‖ + ‖u j‖) * Z) ≤
        η * (σ j * l) * (‖u (s.symm j)‖ ^ 2 + ‖u j‖ ^ 2) + 4 / η * (Z ^ 2 / (σ j * l ^ 3)) := by
      have hp : 0 < η * (σ j * l ^ 2) / 2 := by positivity
      have h5 := young (x := ‖u (s.symm j)‖ + ‖u j‖) (y := Z) hp
      have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 / l by positivity)
      have e : 2 / l * (η * (σ j * l ^ 2) / 2 / 2 * (‖u (s.symm j)‖ + ‖u j‖) ^ 2 + Z ^ 2 / (2 * (η * (σ j * l ^ 2) / 2))) =
          η * (σ j * l) / 2 * (‖u (s.symm j)‖ + ‖u j‖) ^ 2 + 2 / η * (Z ^ 2 / (σ j * l ^ 3)) := by
        field_simp
      rw [e] at h6
      have h7 : (‖u (s.symm j)‖ + ‖u j‖) ^ 2 ≤ 2 * (‖u (s.symm j)‖ ^ 2 + ‖u j‖ ^ 2) := add_sq_le
      have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ η * (σ j * l) / 2 by positivity)
      have h9 : 2 / η * (Z ^ 2 / (σ j * l ^ 3)) ≤ 4 / η * (Z ^ 2 / (σ j * l ^ 3)) := by gcongr; norm_num
      linarith
    linarith
  -- the sum over the walls and over the cells
  have hw := sum_le_sum fun j (_ : j ∈ univ) => hwall j
  have hc := sum_le_sum fun j (_ : j ∈ univ) => hcell j
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hw hc
  have r1 : ∑ j, (QL (s j) * ∑ c ∈ S (s j), h (s j) 0 c).re = ∑ j, (QL j * ∑ c ∈ S j, h j 0 c).re :=
    Equiv.sum_comp s fun j => (QL j * ∑ c ∈ S j, h j 0 c).re
  have r2 : ∑ j, ∑ c ∈ S (s j), ‖h (s j) 0 c‖ ^ 2 = ∑ j, ∑ c ∈ S j, ‖h j 0 c‖ ^ 2 :=
    Equiv.sum_comp s fun j => ∑ c ∈ S j, ‖h j 0 c‖ ^ 2
  rw [r1, r2] at hw
  set T := ∑ j, σ j * el j * ‖u j‖ ^ 2 with hT
  -- the energy of the test function
  have r3 : ∑ j, σ j * (d j / 4 * (‖u (s.symm j)‖ ^ 2 + ‖u j‖ ^ 2)) = T / 2 := by
    have e1 : ∑ j, σ j * (d j / 4 * ‖u (s.symm j)‖ ^ 2) = ∑ j, σ j * (d (s j) / 4 * ‖u j‖ ^ 2) := by
      rw [← Equiv.sum_comp s]
      refine sum_congr rfl fun j _ => ?_
      rw [Equiv.symm_apply_apply, hσs]
    have e2 : ∑ j, σ j * (d j / 4 * (‖u (s.symm j)‖ ^ 2 + ‖u j‖ ^ 2)) =
        ∑ j, σ j * (d j / 4 * ‖u (s.symm j)‖ ^ 2) + ∑ j, σ j * (d j / 4 * ‖u j‖ ^ 2) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [e2, e1, ← sum_add_distrib, hT, sum_div]
    refine sum_congr rfl fun j _ => ?_
    simp only [hel]; ring
  have hTl : ∑ j, σ j * l * ‖u j‖ ^ 2 ≤ T := by
    refine sum_le_sum fun j _ => ?_
    have := hσ j
    have := hell j
    gcongr
  have r4 : ∑ j, η * (σ j * l) * (‖u (s.symm j)‖ ^ 2 + ‖u j‖ ^ 2) ≤ 2 * η * T := by
    have e1 : ∑ j, η * (σ j * l) * ‖u (s.symm j)‖ ^ 2 = ∑ j, η * (σ j * l) * ‖u j‖ ^ 2 := by
      rw [← Equiv.sum_comp s]
      refine sum_congr rfl fun j _ => ?_
      rw [Equiv.symm_apply_apply, hσs]
    have e2 : ∑ j, η * (σ j * l) * ‖u j‖ ^ 2 = η * ∑ j, σ j * l * ‖u j‖ ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    have e3 : ∑ j, η * (σ j * l) * (‖u (s.symm j)‖ ^ 2 + ‖u j‖ ^ 2) =
        2 * (η * ∑ j, σ j * l * ‖u j‖ ^ 2) := by
      rw [← e2, two_mul]
      nth_rewrite 1 [← e1]
      rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [e3]
    have := mul_le_mul_of_nonneg_left hTl hη.le
    linarith
  have r5 : ∑ j, 3 * (η * (σ j * l)) / 2 * ‖u j‖ ^ 2 ≤ 3 * η / 2 * T := by
    have e : ∑ j, 3 * (η * (σ j * l)) / 2 * ‖u j‖ ^ 2 = 3 * η / 2 * ∑ j, σ j * l * ‖u j‖ ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hTl (by positivity)
  have r6 : (1 - 2 * θ) * T ≤ ∑ j, ((S j ∩ S (s j)).card : ℝ) * (el j * ‖u j‖ ^ 2) := by
    rw [hT, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have h1 : 0 ≤ el j * ‖u j‖ ^ 2 := mul_nonneg (hl.le.trans (hell j)) (sq_nonneg _)
    calc _ = (1 - 2 * θ) * σ j * (el j * ‖u j‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hSS j) h1
  have r7 : ∑ j, ∑ c ∈ S j, (‖h j (n j - 1) c‖ ^ 2 + ‖h j 0 c‖ ^ 2) =
      ∑ j, ∑ c ∈ S j, ‖h j (n j - 1) c‖ ^ 2 + ∑ j, ∑ c ∈ S j, ‖h j 0 c‖ ^ 2 := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => sum_add_distrib
  rw [r7]
  have e8 : θ / (η * l) = 2 * (θ / (2 * (η * l))) := by field_simp
  have e9 : 1 / (η * l) = 2 * (1 / (2 * (η * l))) := by field_simp
  have e10 : 8 / η = 2 * (4 / η) := by ring
  rw [e8, e9, e10]
  rw [r3] at hc
  linarith

end SquareTJ.Large31
