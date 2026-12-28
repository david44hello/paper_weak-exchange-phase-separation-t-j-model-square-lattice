-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CellBudgetIso
public import WeakExchange.Turning
import Mathlib

/-!
# Rescaled shift-oscillation lower bound in a cube

Equation (4.5) in the proof of Lemma 4.4: dividing a cube `B` of side `M ≥ R ≥ 4` into
sub-boxes of side comparable to `R / 4` bounds the rescaled `|z| ≤ 1` shift-oscillation of
`1_Ω` (and hence of `magField Ω χ`) inside `B` from below by `c * min(v₀, v₀^((d - 1)/d))`,
where `v₀ = min(|B ∩ Ω|, |B \ Ω|) / R^d`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro
open scoped BigOperators

/-- Rescaled unit-cube shift oscillation of `1_Ω` restricted to pairs `x, x + y ∈ B`. -/
def indicatorBoxOsc (d : Dim) (R : ℝ) (B Ω : Finset (Lattice d)) : ℝ :=
  (∑ x ∈ B, ∑ y ∈ shifts d R,
    if x + y ∈ B then
      ((if x + y ∈ Ω then (1 : ℝ) else 0) - (if x ∈ Ω then 1 else 0)) ^ 2
    else 0) / (R ^ d.toNat) ^ 2

/-- Rescaled unit-cube shift oscillation of `magField Ω χ` restricted to pairs `x, x + y ∈ B`. -/
def magBoxOsc (d : Dim) (R : ℝ) (B Ω : Finset (Lattice d))
    (χ : Lattice d → Fin 2 → ℂ) : ℝ :=
  (∑ x ∈ B, ∑ y ∈ shifts d R,
    if x + y ∈ B then
      ∑ a : Fin 3, (magField Ω χ (x + y) a - magField Ω χ x a) ^ 2
    else 0) / (R ^ d.toNat) ^ 2

lemma indicatorBoxOsc_nonneg (d : Dim) (R : ℝ) (B Ω : Finset (Lattice d)) :
    0 ≤ indicatorBoxOsc d R B Ω := by
  unfold indicatorBoxOsc
  refine div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_) (sq_nonneg _)
  split_ifs <;> positivity

/-- Every unit spinor `χ : Fin 2 → ℂ` has unit Bloch vector `|blochVec χ|^2 = 1`. -/
lemma blochVec_norm_sq_eq_one (χ : Fin 2 → ℂ) (hχ : ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1) :
    ∑ a : Fin 3, (blochVec χ a) ^ 2 = 1 := by
  have hb0 : blochVec χ 0 = 2 * ((χ 0).re * (χ 1).re + (χ 0).im * (χ 1).im) := by
    simp [blochVec, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  have hb1 : blochVec χ 1 = 2 * ((χ 0).re * (χ 1).im - (χ 0).im * (χ 1).re) := by
    simp [blochVec, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  have hb2 : blochVec χ 2 =
      ((χ 0).re ^ 2 + (χ 0).im ^ 2) - ((χ 1).re ^ 2 + (χ 1).im ^ 2) := by
    simp [blochVec, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  have hnorm : ((χ 0).re ^ 2 + (χ 0).im ^ 2) + ((χ 1).re ^ 2 + (χ 1).im ^ 2) = 1 := by
    simp only [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hχ
    linarith
  rw [Fin.sum_univ_three, hb0, hb1, hb2]
  nlinarith

/-- Pointwise comparison `|1_Ω(y) - 1_Ω(x)|^2 ≤ |m(y) - m(x)|^2` for unit spinors on `Ω`. -/
lemma indicator_sub_sq_le_magField {D : ℕ} {Ω : Finset (Fin D → ℤ)}
    {χ : (Fin D → ℤ) → Fin 2 → ℂ} {x y : Fin D → ℤ}
    (hx : x ∈ Ω → ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    (hy : y ∈ Ω → ∑ i : Fin 2, ‖χ y i‖ ^ 2 = 1) :
    ((if y ∈ Ω then (1 : ℝ) else 0) - (if x ∈ Ω then 1 else 0)) ^ 2 ≤
      ∑ a : Fin 3, (magField Ω χ y a - magField Ω χ x a) ^ 2 := by
  by_cases h1 : y ∈ Ω <;> by_cases h2 : x ∈ Ω
  · simp only [h1, h2, ↓reduceIte, sub_self, zero_pow (by norm_num : 2 ≠ 0)]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · simp only [magField, h1, h2, ↓reduceIte, sub_zero, one_pow,
      blochVec_norm_sq_eq_one (χ y) (hy h1), le_rfl]
  · simp only [magField, h1, h2, ↓reduceIte, zero_sub, neg_sq, one_pow,
      blochVec_norm_sq_eq_one (χ x) (hx h2), le_rfl]
  · simp [magField, h1, h2]

lemma indicatorBoxOsc_le_magBoxOsc (d : Dim) (R : ℝ) (B Ω : Finset (Lattice d))
    (χ : Lattice d → Fin 2 → ℂ)
    (hχ : ∀ x ∈ B ∩ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) :
    indicatorBoxOsc d R B Ω ≤ magBoxOsc d R B Ω χ := by
  unfold indicatorBoxOsc magBoxOsc
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx =>
    Finset.sum_le_sum fun y _ => ?_) (sq_nonneg _)
  by_cases hxy : x + y ∈ B
  · rw [ite_eq_left hxy, ite_eq_left hxy]
    exact indicator_sub_sq_le_magField
      (fun h => hχ x (Finset.mem_inter.mpr ⟨hx, h⟩))
      (fun h => hχ (x + y) (Finset.mem_inter.mpr ⟨hxy, h⟩))
  · rw [ite_eq_right hxy, ite_eq_right hxy]

/-! ### Sub-box partition of `[0, M)^D` into blocks of side `[r, 2r)` -/

private def shiftsNat (D : ℕ) (R : ℝ) : Finset (Fin D → ℤ) :=
  Fintype.piFinset fun _ : Fin D => Finset.Icc (-(⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ)

private def oscNat (D : ℕ) (R : ℝ) (B Ω : Finset (Fin D → ℤ)) : ℝ :=
  (∑ x ∈ B, ∑ y ∈ shiftsNat D R,
    if x + y ∈ B then
      ((if x + y ∈ Ω then (1 : ℝ) else 0) - (if x ∈ Ω then 1 else 0)) ^ 2
    else 0) / (R ^ D) ^ 2

private lemma oscNat_nonneg (D : ℕ) (R : ℝ) (B Ω : Finset (Fin D → ℤ)) :
    0 ≤ oscNat D R B Ω := by
  unfold oscNat
  refine div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_) (sq_nonneg _)
  split_ifs <;> positivity

private def subInterval (M r N : ℕ) (k : ℤ) : Finset ℤ :=
  if k < (N : ℤ) - 1 then Finset.Ico (k * (r : ℤ)) ((k + 1) * (r : ℤ))
  else Finset.Ico (((N - 1 : ℕ) : ℤ) * (r : ℤ)) (M : ℤ)

private lemma subInterval_card {M r : ℕ} (_hr : 1 ≤ r) (hM : r ≤ M) {k : ℤ}
    (_hk : k ∈ Finset.Ico (0 : ℤ) ((M / r : ℕ) : ℤ)) :
    r ≤ (subInterval M r (M / r) k).card ∧ (subInterval M r (M / r) k).card ≤ 2 * r := by
  have hN : 1 ≤ M / r := Nat.div_pos hM (by omega)
  have hdiv := Nat.div_add_mod M r
  have hmod := Nat.mod_lt M (by omega : 0 < r)
  obtain ⟨N, hN_def⟩ : ∃ N : ℕ, M / r = N := ⟨M / r, rfl⟩
  obtain ⟨rem, hrem_def⟩ : ∃ rem : ℕ, M % r = rem := ⟨M % r, rfl⟩
  rw [hN_def] at hN hdiv ⊢
  rw [hrem_def] at hdiv hmod
  unfold subInterval
  split_ifs with hlt
  · rw [Int.card_Ico]
    have : ((k + 1) * (r : ℤ) - k * (r : ℤ)).toNat = r := by
      have h1 : (k + 1) * (r : ℤ) - k * (r : ℤ) = (r : ℤ) := by ring
      rw [h1]; exact Int.toNat_natCast r
    rw [this]; omega
  · rw [Int.card_Ico]
    have hdiv_z : (r : ℤ) * (N : ℤ) + (rem : ℤ) = (M : ℤ) := by exact_mod_cast hdiv
    have hN1_z : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
    have hdiff : (M : ℤ) - ((N - 1 : ℕ) : ℤ) * (r : ℤ) = ((r + rem : ℕ) : ℤ) := by
      rw [hN1_z]; push_cast; linarith
    rw [hdiff, Int.toNat_natCast]
    omega

private lemma subInterval_bounds {M r : ℕ} (hr : 1 ≤ r) (hM : r ≤ M) {k t : ℤ}
    (hk : k ∈ Finset.Ico (0 : ℤ) ((M / r : ℕ) : ℤ))
    (ht : t ∈ subInterval M r (M / r) k) :
    (0 ≤ t ∧ t < (M : ℤ)) ∧ (k * (r : ℤ) ≤ t ∧ t < (k + 2) * (r : ℤ)) := by
  have hN : 1 ≤ M / r := Nat.div_pos hM (by omega)
  have hdiv := Nat.div_add_mod M r
  have hmod := Nat.mod_lt M (by omega : 0 < r)
  obtain ⟨N, hN_def⟩ : ∃ N : ℕ, M / r = N := ⟨M / r, rfl⟩
  obtain ⟨rem, hrem_def⟩ : ∃ rem : ℕ, M % r = rem := ⟨M % r, rfl⟩
  rw [hN_def] at hk hN hdiv ht
  rw [hrem_def] at hdiv hmod
  rw [Finset.mem_Ico] at hk
  have hdiv_z : (r : ℤ) * (N : ℤ) + (rem : ℤ) = (M : ℤ) := by exact_mod_cast hdiv
  have hmod_z : (rem : ℤ) < (r : ℤ) := by exact_mod_cast hmod
  unfold subInterval at ht
  split_ifs at ht with hlt
  · rw [Finset.mem_Ico] at ht
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨ht.1, by nlinarith⟩⟩
  · rw [Finset.mem_Ico] at ht
    have hk_eq : k = ((N - 1 : ℕ) : ℤ) := by omega
    have hN1_z : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
    rw [hk_eq]
    rw [hN1_z] at ht ⊢
    exact ⟨⟨by nlinarith, ht.2⟩, ⟨ht.1, by nlinarith⟩⟩

private lemma mem_subInterval_iff {M r : ℕ} (hr : 1 ≤ r) (hM : r ≤ M) {k t : ℤ}
    (hk : k ∈ Finset.Ico (0 : ℤ) ((M / r : ℕ) : ℤ))
    (ht : t ∈ Finset.Ico (0 : ℤ) (M : ℤ)) :
    t ∈ subInterval M r (M / r) k ↔ min (((M / r : ℕ) : ℤ) - 1) (t / (r : ℤ)) = k := by
  have hN : 1 ≤ M / r := Nat.div_pos hM (by omega)
  obtain ⟨N, hN_def⟩ : ∃ N : ℕ, M / r = N := ⟨M / r, rfl⟩
  rw [hN_def] at hk hN ⊢
  rw [Finset.mem_Ico] at hk ht
  have hr_pos : (0 : ℤ) < (r : ℤ) := by omega
  have hdiv_iff : ∀ a : ℤ, a * (r : ℤ) ≤ t ↔ a ≤ t / (r : ℤ) :=
    fun a => (Int.le_ediv_iff_mul_le hr_pos).symm
  unfold subInterval
  split_ifs with hlt
  · rw [Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      have hq1 : k ≤ t / (r : ℤ) := (hdiv_iff k).mp h1
      have hq2 : ¬ (k + 1 ≤ t / (r : ℤ)) := fun hc => not_le.mpr h2 ((hdiv_iff (k + 1)).mpr hc)
      have hq : t / (r : ℤ) = k := by omega
      rw [hq, min_eq_right (by omega)]
    · intro hmin
      have hq : t / (r : ℤ) = k := by
        rcases le_total (((N : ℕ) : ℤ) - 1) (t / (r : ℤ)) with hle | hle
        · rw [min_eq_left hle] at hmin; omega
        · rwa [min_eq_right hle] at hmin
      have h1 : k * (r : ℤ) ≤ t := (hdiv_iff k).mpr (by omega)
      have h2 : ¬ ((k + 1) * (r : ℤ) ≤ t) := fun hc => by
        have := (hdiv_iff (k + 1)).mp hc; omega
      exact ⟨h1, lt_of_not_ge h2⟩
  · rw [Finset.mem_Ico]
    have hk_eq : k = ((N - 1 : ℕ) : ℤ) := by omega
    have hN1 : ((N - 1 : ℕ) : ℤ) = ((N : ℕ) : ℤ) - 1 := by omega
    rw [hk_eq, hN1]
    constructor
    · rintro ⟨h1, _⟩
      exact min_eq_left ((hdiv_iff (((N : ℕ) : ℤ) - 1)).mp h1)
    · intro hmin
      have hq : ((N : ℕ) : ℤ) - 1 ≤ t / (r : ℤ) := by
        rcases le_total (((N : ℕ) : ℤ) - 1) (t / (r : ℤ)) with hle | hle
        · exact hle
        · rw [min_eq_right hle] at hmin; omega
      exact ⟨(hdiv_iff (((N : ℕ) : ℤ) - 1)).mpr hq, ht.2⟩

private lemma mem_latBox_add {D : ℕ} (c₀ : Fin D → ℤ) (M : ℕ) (x : Fin D → ℤ) :
    x + c₀ ∈ latBox c₀ (fun _ => M) ↔ x ∈ latBox (0 : Fin D → ℤ) (fun _ => M) := by
  simp only [latBox, Fintype.mem_piFinset, Finset.mem_Ico, Pi.add_apply, Pi.zero_apply, zero_add]
  exact forall_congr' fun j => ⟨fun h => ⟨by omega, by omega⟩, fun h => ⟨by omega, by omega⟩⟩

private lemma translate_oscNat {D : ℕ} (R : ℝ) (c₀ : Fin D → ℤ)
    (B B₀ S Ω : Finset (Fin D → ℤ))
    (hB : ∀ x, x + c₀ ∈ B ↔ x ∈ B₀)
    (hS : ∀ x, x ∈ S ↔ x ∈ B₀ ∧ x + c₀ ∈ Ω) :
    (B ∩ Ω).card = S.card ∧
    (B \ Ω).card = (B₀ \ S).card ∧
    oscNat D R B Ω = oscNat D R B₀ S := by
  have hc1 : (B ∩ Ω).card = S.card := by
    symm
    refine Finset.card_bij (fun x _ => x + c₀) (fun x hx => ?_)
      (fun _ _ _ _ h => add_right_cancel h) (fun y hy => ?_)
    · obtain ⟨h1, h2⟩ := (hS x).mp hx
      exact Finset.mem_inter.mpr ⟨(hB x).mpr h1, h2⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hy
      have hyB : y - c₀ + c₀ ∈ B := by rw [sub_add_cancel]; exact h1
      have hyΩ : y - c₀ + c₀ ∈ Ω := by rw [sub_add_cancel]; exact h2
      exact ⟨y - c₀, (hS (y - c₀)).mpr ⟨(hB (y - c₀)).mp hyB, hyΩ⟩, sub_add_cancel y c₀⟩
  have hc2 : (B \ Ω).card = (B₀ \ S).card := by
    symm
    refine Finset.card_bij (fun x _ => x + c₀) (fun x hx => ?_)
      (fun _ _ _ _ h => add_right_cancel h) (fun y hy => ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨(hB x).mpr h1, fun h => h2 ((hS x).mpr ⟨h1, h⟩)⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hy
      have hyB : y - c₀ + c₀ ∈ B := by rw [sub_add_cancel]; exact h1
      have hyB₀ : y - c₀ ∈ B₀ := (hB (y - c₀)).mp hyB
      refine ⟨y - c₀, Finset.mem_sdiff.mpr ⟨hyB₀, fun h => h2 ?_⟩, sub_add_cancel y c₀⟩
      have h3 := ((hS (y - c₀)).mp h).2
      rwa [sub_add_cancel] at h3
  refine ⟨hc1, hc2, ?_⟩
  unfold oscNat
  congr 1
  symm
  refine Finset.sum_nbij' (fun x => x + c₀) (fun y => y - c₀)
    (fun x hx => (hB x).mpr hx)
    (fun y hy => (hB (y - c₀)).mp (by rw [sub_add_cancel]; exact hy))
    (fun x _ => add_sub_cancel_right x c₀)
    (fun y _ => sub_add_cancel y c₀)
    (fun x hx => ?_)
  refine Finset.sum_congr rfl fun y _ => ?_
  have hxy : x + c₀ + y = x + y + c₀ := by abel
  rw [hxy]
  by_cases h1 : x + y ∈ B₀
  · have h2 : x + y + c₀ ∈ B := (hB (x + y)).mpr h1
    rw [ite_eq_left h2, ite_eq_left h1]
    have hs1 : (x + y ∈ S) ↔ (x + y + c₀ ∈ Ω) :=
      (hS (x + y)).trans (and_iff_right h1)
    have hs2 : (x ∈ S) ↔ (x + c₀ ∈ Ω) :=
      (hS x).trans (and_iff_right hx)
    by_cases ha1 : x + y + c₀ ∈ Ω <;> by_cases ha2 : x + c₀ ∈ Ω
    · rw [ite_eq_left ha1, ite_eq_left (hs1.mpr ha1), ite_eq_left ha2, ite_eq_left (hs2.mpr ha2)]
    · rw [ite_eq_left ha1, ite_eq_left (hs1.mpr ha1), ite_eq_right ha2,
        ite_eq_right (fun h => ha2 (hs2.mp h))]
    · rw [ite_eq_right ha1, ite_eq_right (fun h => ha1 (hs1.mp h)), ite_eq_left ha2,
        ite_eq_left (hs2.mpr ha2)]
    · rw [ite_eq_right ha1, ite_eq_right (fun h => ha1 (hs1.mp h)), ite_eq_right ha2,
        ite_eq_right (fun h => ha2 (hs2.mp h))]
  · have h2 : x + y + c₀ ∉ B := fun h => h1 ((hB (x + y)).mp h)
    rw [ite_eq_right h2, ite_eq_right h1]

private lemma pair_sum_boole_sq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (V : Finset β) (P : α → Prop) (Q : β → Prop)
    [DecidablePred P] [DecidablePred Q] :
    (∑ x ∈ U, ∑ y ∈ V, ((if Q y then (1 : ℝ) else 0) - (if P x then 1 else 0)) ^ 2) =
      ((U.filter P).card : ℝ) * ((V.filter fun y => ¬ Q y).card : ℝ) +
      ((U.filter fun x => ¬ P x).card : ℝ) * ((V.filter Q).card : ℝ) := by
  have hterm : ∀ x y, ((if Q y then (1 : ℝ) else 0) - (if P x then 1 else 0)) ^ 2 =
      (if P x then (1 : ℝ) else 0) * (if ¬ Q y then 1 else 0) +
      (if ¬ P x then (1 : ℝ) else 0) * (if Q y then 1 else 0) := by
    intro x y
    by_cases hp : P x <;> by_cases hq : Q y <;> simp [hp, hq]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul_sum, Finset.sum_boole]

private lemma osc_case1_alg (D : ℕ) {R m : ℝ} (hRd : R ^ D ≠ 0) :
    (1 / (2 * (8 : ℝ) ^ D)) * (m / R ^ D) = ((R / 8) ^ D * (m / 2)) / (R ^ D) ^ 2 := by
  rw [div_pow]
  field_simp [hRd]

private lemma osc_case2_alg (D : ℕ) {R c v : ℝ} (hRd : R ^ D ≠ 0) :
    (c / (4 * (8 : ℝ) ^ (2 * D))) * v = (((R / 8) ^ D / 2) ^ 2 * (c * v)) / (R ^ D) ^ 2 := by
  have h8 : ((8 : ℝ) ^ (2 * D)) = ((8 : ℝ) ^ D) ^ 2 := by
    rw [mul_comm 2 D, pow_mul]
  have h80 : (8 : ℝ) ^ D ≠ 0 := pow_ne_zero D (by norm_num)
  rw [h8, div_pow, div_pow]
  field_simp [hRd, h80]
  ring

private lemma oscNat_latBox_lower (D : ℕ) (hD : 2 ≤ D) :
    ∃ c_osc : ℝ, 0 < c_osc ∧
      ∀ (c₀ : Fin D → ℤ) (M : ℕ) (R : ℝ), 4 ≤ R → R ≤ (M : ℝ) →
        ∀ (Ω : Finset (Fin D → ℤ)),
          let B := latBox c₀ fun _ => M
          let v₀ := min (((B ∩ Ω).card : ℝ) / R ^ D) (((B \ Ω).card : ℝ) / R ^ D)
          c_osc * min v₀ (v₀ ^ (1 - 1 / (D : ℝ))) ≤ oscNat D R B Ω := by
  obtain ⟨c_d, hc_d, hiso⟩ := box_edge_isoperimetric D hD
  let c₁ : ℝ := 1 / (2 * (8 : ℝ) ^ D)
  let c₂ : ℝ := c_d / (4 * (8 : ℝ) ^ (2 * D))
  have hc₁ : 0 < c₁ := by unfold c₁; positivity
  have hc₂ : 0 < c₂ := by unfold c₂; positivity
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun c₀ M R hR4 hRM Ω => ?_⟩
  have hR_pos : 0 < R := by linarith
  have hRd_pos : 0 < R ^ D := pow_pos hR_pos D
  obtain ⟨B, hB_def⟩ : ∃ B : Finset (Fin D → ℤ), latBox c₀ (fun _ => M) = B := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀_def⟩ : ∃ B₀ : Finset (Fin D → ℤ), latBox (0 : Fin D → ℤ) (fun _ => M) = B₀ :=
    ⟨_, rfl⟩
  obtain ⟨S, hS_def⟩ : ∃ S : Finset (Fin D → ℤ), (B₀.filter fun x => x + c₀ ∈ Ω) = S :=
    ⟨_, rfl⟩
  have hB_mem : ∀ x, x + c₀ ∈ B ↔ x ∈ B₀ := by
    intro x; rw [← hB_def, ← hB₀_def]; exact mem_latBox_add c₀ M x
  have hS_mem : ∀ x, x ∈ S ↔ x ∈ B₀ ∧ x + c₀ ∈ Ω := by
    intro x; rw [← hS_def, Finset.mem_filter]
  obtain ⟨hc_in, hc_out, hosc_eq⟩ := translate_oscNat R c₀ B B₀ S Ω hB_mem hS_mem
  have hS_sub : S ⊆ B₀ := by rw [← hS_def]; exact Finset.filter_subset _ _
  obtain ⟨m₀, hm₀_def⟩ : ∃ m₀ : ℝ, min (S.card : ℝ) ((B₀ \ S).card : ℝ) = m₀ := ⟨_, rfl⟩
  let v₀ : ℝ := m₀ / R ^ D
  have hv₀_eq : min (((B ∩ Ω).card : ℝ) / R ^ D)
      (((B \ Ω).card : ℝ) / R ^ D) = v₀ := by
    rw [hc_in, hc_out]
    unfold v₀
    rw [← hm₀_def, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      min_mul_of_nonneg _ _ (inv_nonneg.mpr hRd_pos.le)]
  change min c₁ c₂ * min _ _ ≤ _
  rw [hB_def, hv₀_eq, hosc_eq]
  have hm₀_nn : 0 ≤ m₀ := by rw [← hm₀_def]; exact le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hv₀_nn : 0 ≤ v₀ := div_nonneg hm₀_nn hRd_pos.le
  have hexp_pos : 0 < (1 : ℝ) - 1 / (D : ℝ) := by
    have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have : 1 / (D : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hD2
    linarith
  rcases hm₀_nn.eq_or_lt with hm0 | hm_pos
  · have hv0 : v₀ = 0 := by unfold v₀; rw [← hm0, zero_div]
    rw [hv0, Real.zero_rpow hexp_pos.ne', min_self, mul_zero]
    exact oscNat_nonneg D R B₀ S
  let r : ℕ := ⌊R / 4⌋₊
  have hr1 : 1 ≤ r := Nat.le_floor (by norm_num; linarith : ((1 : ℕ) : ℝ) ≤ R / 4)
  have h4r_R : 4 * (r : ℝ) ≤ R := by
    have := Nat.floor_le (by positivity : 0 ≤ R / 4)
    linarith only [this]
  have h4r_floor : 4 * r ≤ ⌊R⌋₊ := Nat.le_floor (by push_cast; exact h4r_R)
  have hr_ge : R / 8 ≤ (r : ℝ) := by
    have hlt := Nat.lt_floor_add_one (R / 4)
    have hr1_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    linarith only [hlt, hr1_r]
  have hrM : r ≤ M := by
    have : (r : ℝ) ≤ (M : ℝ) := by linarith only [h4r_R, hRM, hr_ge, hR_pos]
    exact_mod_cast this
  obtain ⟨N, hN_def⟩ : ∃ N : ℕ, M / r = N := ⟨M / r, rfl⟩
  have hN1 : 1 ≤ N := by rw [← hN_def]; exact Nat.div_pos hrM (by omega)
  obtain ⟨G, hG_def⟩ : ∃ G : Finset (Fin D → ℤ), latBox (0 : Fin D → ℤ) (fun _ => N) = G :=
    ⟨_, rfl⟩
  obtain ⟨W, hW_def⟩ : ∃ W : (Fin D → ℤ) → Finset (Fin D → ℤ),
      (fun α : Fin D → ℤ => Fintype.piFinset fun j => subInterval M r N (α j)) = W := ⟨_, rfl⟩
  have hmemG : ∀ α : Fin D → ℤ, α ∈ G ↔ ∀ j, α j ∈ Finset.Ico (0 : ℤ) (N : ℤ) := by
    intro α; simp [← hG_def, latBox, Fintype.mem_piFinset]
  have hmemB₀ : ∀ x : Fin D → ℤ, x ∈ B₀ ↔ ∀ j, x j ∈ Finset.Ico (0 : ℤ) (M : ℤ) := by
    intro x; simp [← hB₀_def, latBox, Fintype.mem_piFinset]
  have hW_card : ∀ α ∈ G, r ^ D ≤ (W α).card ∧ (W α).card ≤ (2 * r) ^ D := by
    intro α hα
    have hα' := (hmemG α).mp hα
    rw [← hN_def] at hα'
    have hWα : W α = Fintype.piFinset fun j => subInterval M r (M / r) (α j) := by
      rw [← hW_def, hN_def]
    rw [hWα, Fintype.card_piFinset]
    constructor
    · calc r ^ D = ∏ _j : Fin D, r := by simp
        _ ≤ ∏ j : Fin D, (subInterval M r (M / r) (α j)).card :=
            Finset.prod_le_prod fun j _ => (subInterval_card hr1 hrM (hα' j)).1
    · calc ∏ j : Fin D, (subInterval M r (M / r) (α j)).card
          ≤ ∏ _j : Fin D, (2 * r) :=
            Finset.prod_le_prod fun j _ => (subInterval_card hr1 hrM (hα' j)).2
        _ = (2 * r) ^ D := by simp
  let idxPt (x : Fin D → ℤ) : Fin D → ℤ := fun j => min ((N : ℤ) - 1) (x j / (r : ℤ))
  have hidx_mem : ∀ x ∈ B₀, idxPt x ∈ G := by
    intro x hx
    rw [hmemG]
    intro j
    have hxj := Finset.mem_Ico.mp (((hmemB₀ x).mp hx) j)
    have hq0 : 0 ≤ x j / (r : ℤ) := Int.ediv_nonneg hxj.1 (by omega)
    rw [Finset.mem_Ico]
    exact ⟨le_min (by omega) hq0, lt_of_le_of_lt (min_le_left _ _) (by omega)⟩
  have hmemW_iff : ∀ α ∈ G, ∀ x ∈ B₀, x ∈ W α ↔ idxPt x = α := by
    intro α hα x hx
    have hα' := (hmemG α).mp hα
    have hx' := (hmemB₀ x).mp hx
    rw [← hW_def]
    simp only [Fintype.mem_piFinset, funext_iff, idxPt, ← hN_def] at hα' ⊢
    exact forall_congr' fun j => mem_subInterval_iff hr1 hrM (hα' j) (hx' j)
  have hW_sub : ∀ α ∈ G, W α ⊆ B₀ := by
    intro α hα x hx
    have hα' := (hmemG α).mp hα
    rw [← hN_def] at hα'
    rw [← hW_def, ← hN_def, Fintype.mem_piFinset] at hx
    rw [hmemB₀]
    intro j
    rw [Finset.mem_Ico]
    exact (subInterval_bounds hr1 hrM (hα' j) (hx j)).1
  have hW_disj : (G : Set (Fin D → ℤ)).PairwiseDisjoint W := by
    intro α hα β hβ hne
    show Disjoint (W α) (W β)
    rw [Finset.disjoint_left]
    intro x hxα hxβ
    have hxB : x ∈ B₀ := hW_sub α hα hxα
    have e1 := (hmemW_iff α hα x hxB).mp hxα
    have e2 := (hmemW_iff β hβ x hxB).mp hxβ
    exact hne (e1.symm.trans e2)
  have hW_union : G.biUnion W = B₀ := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨α, hα, hx⟩; exact hW_sub α hα hx
    · intro hx; exact ⟨idxPt x, hidx_mem x hx, (hmemW_iff _ (hidx_mem x hx) x hx).mpr rfl⟩
  have hW_shift : ∀ α ∈ G, ∀ β ∈ G, (∀ j, |β j - α j| ≤ 1) →
      ∀ x ∈ W α, ∀ x' ∈ W β, x' - x ∈ shiftsNat D R := by
    intro α hα β hβ hadj x hx x' hx'
    have hα' := (hmemG α).mp hα
    have hβ' := (hmemG β).mp hβ
    rw [← hN_def] at hα' hβ'
    rw [← hW_def, ← hN_def, Fintype.mem_piFinset] at hx hx'
    rw [shiftsNat, Fintype.mem_piFinset]
    intro j
    have hb1 := (subInterval_bounds hr1 hrM (hα' j) (hx j)).2
    have hb2 := (subInterval_bounds hr1 hrM (hβ' j) (hx' j)).2
    have hd1 := abs_le.mp (hadj j)
    have h4rf : (4 * (r : ℤ)) ≤ (⌊R⌋₊ : ℤ) := by exact_mod_cast h4r_floor
    rw [Finset.mem_Icc, Pi.sub_apply]
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨a, ha_def⟩ : ∃ a : (Fin D → ℤ) → ℕ, (fun α => ((W α).filter (· ∈ S)).card) = a :=
    ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : (Fin D → ℤ) → ℕ, (fun α => ((W α).filter (· ∉ S)).card) = b :=
    ⟨_, rfl⟩
  let fOsc (x x' : Fin D → ℤ) : ℝ :=
    if x' - x ∈ shiftsNat D R then
      ((if x' ∈ S then (1 : ℝ) else 0) - (if x ∈ S then 1 else 0)) ^ 2
    else 0
  have hfOsc_nn : ∀ x x', 0 ≤ fOsc x x' := fun x x' => by
    dsimp [fOsc]; split_ifs <;> positivity
  have hosc_double : (R ^ D) ^ 2 * oscNat D R B₀ S =
      ∑ α ∈ G, ∑ β ∈ G, ∑ x ∈ W α, ∑ x' ∈ W β, fOsc x x' := by
    unfold oscNat
    rw [mul_div_cancel₀ _ (pow_pos hRd_pos 2).ne']
    have hrow : ∀ x ∈ B₀,
        (∑ y ∈ shiftsNat D R, if x + y ∈ B₀ then
          ((if x + y ∈ S then (1 : ℝ) else 0) - (if x ∈ S then 1 else 0)) ^ 2 else 0) =
        ∑ x' ∈ B₀, fOsc x x' := by
      intro x _
      dsimp only [fOsc]
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_nbij' (fun y => x + y) (fun x' => x' - x)
        (fun y hy => ?_) (fun x' hx' => ?_)
        (fun y _ => add_sub_cancel_left x y) (fun x' _ => add_sub_cancel x x')
        (fun _ _ => rfl)
      · rw [Finset.mem_filter] at hy ⊢
        exact ⟨hy.2, by rw [add_sub_cancel_left]; exact hy.1⟩
      · rw [Finset.mem_filter] at hx' ⊢
        exact ⟨hx'.2, by rw [add_sub_cancel]; exact hx'.1⟩
    rw [Finset.sum_congr rfl hrow, ← hW_union, Finset.sum_biUnion hW_disj]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm, Finset.sum_biUnion hW_disj]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  let pairVal (α β : Fin D → ℤ) : ℝ := ∑ x ∈ W α, ∑ x' ∈ W β, fOsc x x'
  have hpair_nn : ∀ α β, 0 ≤ pairVal α β := fun α β =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hfOsc_nn _ _
  have hpair_eq : ∀ α ∈ G, ∀ β ∈ G, (∀ j, |β j - α j| ≤ 1) →
      pairVal α β = (a α : ℝ) * (b β : ℝ) + (b α : ℝ) * (a β : ℝ) := by
    intro α hα β hβ hadj
    dsimp [pairVal, fOsc]
    have hcongr : ∑ x ∈ W α, ∑ x' ∈ W β,
        (if x' - x ∈ shiftsNat D R then
          ((if x' ∈ S then (1 : ℝ) else 0) - (if x ∈ S then 1 else 0)) ^ 2 else 0) =
        ∑ x ∈ W α, ∑ x' ∈ W β,
          ((if x' ∈ S then (1 : ℝ) else 0) - (if x ∈ S then 1 else 0)) ^ 2 :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun x' hx' =>
        ite_eq_left (hW_shift α hα β hβ hadj x hx x' hx')
    rw [hcongr, pair_sum_boole_sq, ← ha_def, ← hb_def]
  let diagSet : Finset ((Fin D → ℤ) × (Fin D → ℤ)) := G.image fun α => (α, α)
  let dirSet (j : Fin D) : Finset ((Fin D → ℤ) × (Fin D → ℤ)) :=
    (G.filter fun α => α + Pi.single j 1 ∈ G).image fun α => (α, α + Pi.single j 1)
  let stepSet : Finset ((Fin D → ℤ) × (Fin D → ℤ)) := Finset.univ.biUnion dirSet
  have hdiag_sub : diagSet ⊆ G ×ˢ G := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨α, hα, rfl⟩
    exact Finset.mem_product.mpr ⟨hα, hα⟩
  have hstep_sub : stepSet ⊆ G ×ˢ G := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, _, hj⟩
    rcases Finset.mem_image.mp hj with ⟨α, hα, rfl⟩
    rw [Finset.mem_filter] at hα
    exact Finset.mem_product.mpr ⟨hα.1, hα.2⟩
  have hdisj_ds : Disjoint diagSet stepSet := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨α, _, rfl⟩
    rcases Finset.mem_biUnion.mp hp2 with ⟨j, _, hj⟩
    rcases Finset.mem_image.mp hj with ⟨α', _, heq⟩
    have h1 : α' = α := congrArg Prod.fst heq
    have h2 : α' + Pi.single j 1 = α := congrArg Prod.snd heq
    rw [h1] at h2
    have h3 := congrFun h2 j
    simp at h3
  have hdir_disj : ((Finset.univ : Finset (Fin D)) : Set (Fin D)).PairwiseDisjoint dirSet := by
    intro j₁ _ j₂ _ hne
    show Disjoint (dirSet j₁) (dirSet j₂)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨α₁, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨α₂, _, heq⟩
    have h1 : α₂ = α₁ := congrArg Prod.fst heq
    have h2 : α₂ + Pi.single j₂ 1 = α₁ + Pi.single j₁ 1 := congrArg Prod.snd heq
    rw [h1] at h2
    have h3 := congrFun (add_left_cancel h2) j₁
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_same] at h3
    norm_num at h3
  have hosc_ge : (∑ α ∈ G, 2 * (a α : ℝ) * (b α : ℝ)) +
      (∑ j : Fin D, ∑ α ∈ G.filter (fun α => α + Pi.single j 1 ∈ G),
        ((a α : ℝ) * (b (α + Pi.single j 1) : ℝ) + (b α : ℝ) * (a (α + Pi.single j 1) : ℝ))) ≤
      (R ^ D) ^ 2 * oscNat D R B₀ S := by
    rw [hosc_double]
    change _ ≤ ∑ α ∈ G, ∑ β ∈ G, pairVal α β
    rw [← Finset.sum_product']
    have hunion_sub : diagSet ∪ stepSet ⊆ G ×ˢ G := Finset.union_subset hdiag_sub hstep_sub
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hunion_sub
      (fun p _ _ => hpair_nn p.1 p.2)
    rw [Finset.sum_union hdisj_ds] at h1
    refine le_trans (add_le_add ?_ ?_) h1
    · rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
      refine Finset.sum_le_sum fun α hα => ?_
      rw [hpair_eq α hα α hα (fun _ => by simp)]
      linarith
    · rw [Finset.sum_biUnion hdir_disj]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
      refine Finset.sum_le_sum fun α hα => ?_
      rw [Finset.mem_filter] at hα
      rw [hpair_eq α hα.1 (α + Pi.single j 1) hα.2 (fun k => by
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [Pi.single_eq_of_ne hkj])]
  obtain ⟨A, hA_def⟩ : ∃ A : Finset (Fin D → ℤ),
      (G.filter fun α => (W α).card ≤ 2 * a α) = A := ⟨_, rfl⟩
  obtain ⟨Ac, hAc_def⟩ : ∃ Ac : Finset (Fin D → ℤ),
      (G.filter fun α => ¬ ((W α).card ≤ 2 * a α)) = Ac := ⟨_, rfl⟩
  have hA_disj : Disjoint A Ac := by
    rw [← hA_def, ← hAc_def, Finset.disjoint_left]
    intro α h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h2.2 h1.2
  have hA_union : A ∪ Ac = G := by
    rw [← hA_def, ← hAc_def]
    ext α; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have ha_ge : ∀ α ∈ A, (r : ℝ) ^ D / 2 ≤ (a α : ℝ) := by
    intro α hα
    rw [← hA_def, Finset.mem_filter] at hα
    have h1 : (r ^ D : ℕ) ≤ 2 * a α := (hW_card α hα.1).1.trans hα.2
    have h2 : (r : ℝ) ^ D ≤ 2 * (a α : ℝ) := by exact_mod_cast h1
    linarith only [h2]
  have hb_ge : ∀ α ∈ Ac, (r : ℝ) ^ D / 2 ≤ (b α : ℝ) := by
    intro α hα
    rw [← hAc_def, Finset.mem_filter] at hα
    have hab : a α + b α = (W α).card := by
      rw [← ha_def, ← hb_def]
      exact Finset.card_filter_add_card_filter_not (· ∈ S)
    have h1 : (r ^ D : ℕ) ≤ 2 * b α := by have := (hW_card α hα.1).1; omega
    have h2 : (r : ℝ) ^ D ≤ 2 * (b α : ℝ) := by exact_mod_cast h1
    linarith only [h2]
  have hsum_a : ∑ α ∈ G, a α = S.card := by
    have h1 : B₀.filter (· ∈ S) = S := by
      ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS_sub h, h⟩⟩
    have hd_a : (G : Set (Fin D → ℤ)).PairwiseDisjoint (fun α => (W α).filter (· ∈ S)) :=
      fun α hα β hβ hne =>
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hW_disj hα hβ hne)
    conv_rhs => rw [← h1, ← hW_union, Finset.filter_biUnion, Finset.card_biUnion hd_a]
    rw [← ha_def]
  have hsum_b : ∑ α ∈ G, b α = (B₀ \ S).card := by
    rw [← hb_def]
    have h1 : B₀.filter (· ∉ S) = B₀ \ S := by
      ext x; simp [Finset.mem_filter, Finset.mem_sdiff]
    have hd_b : (G : Set (Fin D → ℤ)).PairwiseDisjoint (fun α => (W α).filter (· ∉ S)) :=
      fun α hα β hβ hne =>
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hW_disj hα hβ hne)
    rw [← h1, ← hW_union, Finset.filter_biUnion, Finset.card_biUnion hd_b]
  by_cases hwithin : m₀ / 2 ≤ (∑ α ∈ Ac, (a α : ℝ)) + (∑ α ∈ A, (b α : ℝ))
  · have hdiag_lo : (r : ℝ) ^ D * (m₀ / 2) ≤ ∑ α ∈ G, 2 * (a α : ℝ) * (b α : ℝ) := by
      rw [← hA_union, Finset.sum_union hA_disj]
      have hA_sum : (r : ℝ) ^ D * (∑ α ∈ A, (b α : ℝ)) ≤
          ∑ α ∈ A, 2 * (a α : ℝ) * (b α : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun α hα => ?_
        have := ha_ge α hα
        have hb0 : 0 ≤ (b α : ℝ) := Nat.cast_nonneg _
        nlinarith only [this, hb0]
      have hAc_sum : (r : ℝ) ^ D * (∑ α ∈ Ac, (a α : ℝ)) ≤
          ∑ α ∈ Ac, 2 * (a α : ℝ) * (b α : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun α hα => ?_
        have := hb_ge α hα
        have ha0 : 0 ≤ (a α : ℝ) := Nat.cast_nonneg _
        nlinarith only [this, ha0]
      have hr_pow_nn : 0 ≤ (r : ℝ) ^ D := by positivity
      nlinarith only [hwithin, hA_sum, hAc_sum, hr_pow_nn]
    have hstep_nn : 0 ≤ ∑ j : Fin D, ∑ α ∈ G.filter (fun α => α + Pi.single j 1 ∈ G),
        ((a α : ℝ) * (b (α + Pi.single j 1) : ℝ) + (b α : ℝ) * (a (α + Pi.single j 1) : ℝ)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hrd_ge : (R / 8) ^ D ≤ (r : ℝ) ^ D :=
      pow_le_pow_left₀ (by positivity) hr_ge D
    have htot : (R / 8) ^ D * (m₀ / 2) ≤ (R ^ D) ^ 2 * oscNat D R B₀ S := by
      have h1 := mul_le_mul_of_nonneg_right hrd_ge (by positivity : 0 ≤ m₀ / 2)
      linarith only [h1, hdiag_lo, hstep_nn, hosc_ge]
    have hc₁_v₀ : c₁ * v₀ ≤ oscNat D R B₀ S := by
      have hdiv := (div_le_iff₀' (pow_pos hRd_pos 2)).mpr htot
      refine le_trans ?_ hdiv
      exact le_of_eq (osc_case1_alg D hRd_pos.ne')
    calc min c₁ c₂ * min v₀ (v₀ ^ (1 - 1 / (D : ℝ)))
        ≤ c₁ * v₀ := mul_le_mul (min_le_left _ _) (min_le_left _ _)
            (le_min hv₀_nn (Real.rpow_nonneg hv₀_nn _)) hc₁.le
      _ ≤ oscNat D R B₀ S := hc₁_v₀
  · push Not at hwithin
    have hAc_a_nn : 0 ≤ ∑ α ∈ Ac, (a α : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hA_b_nn : 0 ≤ ∑ α ∈ A, (b α : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hA_card_lo : m₀ / 2 ≤ (A.card : ℝ) * ((2 * (r : ℝ)) ^ D) := by
      have htot_a : (∑ α ∈ A, (a α : ℝ)) + (∑ α ∈ Ac, (a α : ℝ)) = (S.card : ℝ) := by
        rw [← Finset.sum_union hA_disj, hA_union, ← Nat.cast_sum, hsum_a]
      have hm_le_S : m₀ ≤ (S.card : ℝ) := by rw [← hm₀_def]; exact min_le_left _ _
      have hle_W : ∑ α ∈ A, (a α : ℝ) ≤ ∑ _α ∈ A, ((2 * (r : ℝ)) ^ D) := by
        refine Finset.sum_le_sum fun α hα => ?_
        have hαG : α ∈ G := by rw [← hA_def, Finset.mem_filter] at hα; exact hα.1
        have h1 : a α ≤ (W α).card := by rw [← ha_def]; exact Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : a α ≤ (2 * r) ^ D := h1.trans (hW_card α hαG).2
        exact_mod_cast h2
      rw [Finset.sum_const, nsmul_eq_mul] at hle_W
      linarith only [hwithin, hA_b_nn, htot_a, hm_le_S, hle_W]
    have hAc_card_lo : m₀ / 2 ≤ (Ac.card : ℝ) * ((2 * (r : ℝ)) ^ D) := by
      have htot_b : (∑ α ∈ A, (b α : ℝ)) + (∑ α ∈ Ac, (b α : ℝ)) = ((B₀ \ S).card : ℝ) := by
        rw [← Finset.sum_union hA_disj, hA_union, ← Nat.cast_sum, hsum_b]
      have hm_le_Sc : m₀ ≤ ((B₀ \ S).card : ℝ) := by rw [← hm₀_def]; exact min_le_right _ _
      have hle_W : ∑ α ∈ Ac, (b α : ℝ) ≤ ∑ _α ∈ Ac, ((2 * (r : ℝ)) ^ D) := by
        refine Finset.sum_le_sum fun α hα => ?_
        have hαG : α ∈ G := by rw [← hAc_def, Finset.mem_filter] at hα; exact hα.1
        have h1 : b α ≤ (W α).card := by rw [← hb_def]; exact Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : b α ≤ (2 * r) ^ D := h1.trans (hW_card α hαG).2
        exact_mod_cast h2
      rw [Finset.sum_const, nsmul_eq_mul] at hle_W
      linarith only [hwithin, hAc_a_nn, htot_b, hm_le_Sc, hle_W]
    have h2r_le_Rd : 2 * (2 * (r : ℝ)) ^ D ≤ R ^ D := by
      have h2r : 2 * (r : ℝ) ≤ R / 2 := by linarith only [h4r_R]
      have hpow : (2 * (r : ℝ)) ^ D ≤ (R / 2) ^ D := pow_le_pow_left₀ (by positivity) h2r D
      have h2D : (2 : ℝ) ≤ (2 : ℝ) ^ D := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ D := pow_le_pow_right₀ (by norm_num) (by omega)
      have hdiv : 2 * (R / 2) ^ D ≤ R ^ D := by
        rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity), mul_comm (2 : ℝ) (R ^ D)]
        exact mul_le_mul_of_nonneg_left h2D hRd_pos.le
      exact (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans hdiv
    have hGA : G.filter (· ∈ A) = A := by
      rw [← hA_def]; ext α; simp only [Finset.mem_filter]; tauto
    have hGAc : G.filter (· ∉ A) = Ac := by
      rw [← hA_def, ← hAc_def]; ext α; simp only [Finset.mem_filter]; tauto
    let k_min : ℕ := min (G.filter (· ∈ A)).card (G.filter (· ∉ A)).card
    have hv₀_le_kmin : v₀ ≤ (k_min : ℝ) := by
      have hA_v₀ : v₀ ≤ (A.card : ℝ) := by
        rw [show v₀ = m₀ / R ^ D from rfl, div_le_iff₀ hRd_pos]
        have h1 : m₀ ≤ (A.card : ℝ) * (2 * (2 * (r : ℝ)) ^ D) := by linarith only [hA_card_lo]
        exact h1.trans (mul_le_mul_of_nonneg_left h2r_le_Rd (Nat.cast_nonneg _))
      have hAc_v₀ : v₀ ≤ (Ac.card : ℝ) := by
        rw [show v₀ = m₀ / R ^ D from rfl, div_le_iff₀ hRd_pos]
        have h1 : m₀ ≤ (Ac.card : ℝ) * (2 * (2 * (r : ℝ)) ^ D) := by linarith only [hAc_card_lo]
        exact h1.trans (mul_le_mul_of_nonneg_left h2r_le_Rd (Nat.cast_nonneg _))
      dsimp [k_min]
      rw [hGA, hGAc, Nat.cast_min]
      exact le_min hA_v₀ hAc_v₀
    have hiso_G := hiso 0 N A
    rw [hG_def] at hiso_G
    change c_d * (k_min : ℝ) ^ (1 - 1 / (D : ℝ)) ≤ (boxInternalBoundary G A : ℝ) at hiso_G
    have hv₀_pow_le : c_d * v₀ ^ (1 - 1 / (D : ℝ)) ≤ (boxInternalBoundary G A : ℝ) :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv₀_nn hv₀_le_kmin hexp_pos.le) hc_d.le).trans
        hiso_G
    have hstep_lo : ((r : ℝ) ^ D / 2) ^ 2 * (boxInternalBoundary G A : ℝ) ≤
        ∑ j : Fin D, ∑ α ∈ G.filter (fun α => α + Pi.single j 1 ∈ G),
          ((a α : ℝ) * (b (α + Pi.single j 1) : ℝ) + (b α : ℝ) * (a (α + Pi.single j 1) : ℝ)) := by
      unfold boxInternalBoundary
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      let E_j := G.filter fun α => α + Pi.single j 1 ∈ G ∧
        ((α ∈ A ∧ α + Pi.single j 1 ∉ A) ∨ (α ∉ A ∧ α + Pi.single j 1 ∈ A))
      have hsub_j : E_j ⊆ G.filter (fun α => α + Pi.single j 1 ∈ G) := by
        intro α hα
        rw [Finset.mem_filter] at hα ⊢
        exact ⟨hα.1, hα.2.1⟩
      calc ((r : ℝ) ^ D / 2) ^ 2 * (E_j.card : ℝ)
          = ∑ _α ∈ E_j, ((r : ℝ) ^ D / 2) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ α ∈ E_j,
              ((a α : ℝ) * (b (α + Pi.single j 1) : ℝ) +
                (b α : ℝ) * (a (α + Pi.single j 1) : ℝ)) := by
              refine Finset.sum_le_sum fun α hα => ?_
              rw [Finset.mem_filter] at hα
              obtain ⟨hαG, hβG, hflip⟩ := hα
              rcases hflip with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hβAc : α + Pi.single j 1 ∈ Ac := by
                  rw [← hGAc, Finset.mem_filter]; exact ⟨hβG, h2⟩
                have ha1 := ha_ge α h1
                have hb2 := hb_ge _ hβAc
                have hnn : 0 ≤ (b α : ℝ) * (a (α + Pi.single j 1) : ℝ) := by positivity
                have hmul := mul_le_mul ha1 hb2 (by positivity) (Nat.cast_nonneg _)
                nlinarith only [hmul, hnn]
              · have hαAc : α ∈ Ac := by
                  rw [← hGAc, Finset.mem_filter]; exact ⟨hαG, h1⟩
                have hb1 := hb_ge α hαAc
                have ha2 := ha_ge _ h2
                have hnn : 0 ≤ (a α : ℝ) * (b (α + Pi.single j 1) : ℝ) := by positivity
                have hmul := mul_le_mul hb1 ha2 (by positivity) (Nat.cast_nonneg _)
                nlinarith only [hmul, hnn]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub_j (fun _ _ _ => by positivity)
    have hdiag_nn : 0 ≤ ∑ α ∈ G, 2 * (a α : ℝ) * (b α : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hrd_ge : (R / 8) ^ D ≤ (r : ℝ) ^ D := pow_le_pow_left₀ (by positivity) hr_ge D
    have hr_sq_ge : ((R / 8) ^ D / 2) ^ 2 ≤ ((r : ℝ) ^ D / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hrd_ge]) 2
    have htot : ((R / 8) ^ D / 2) ^ 2 * (c_d * v₀ ^ (1 - 1 / (D : ℝ))) ≤
        (R ^ D) ^ 2 * oscNat D R B₀ S := by
      have h1 := mul_le_mul hr_sq_ge hv₀_pow_le
        (mul_nonneg hc_d.le (Real.rpow_nonneg hv₀_nn _)) (sq_nonneg _)
      linarith only [h1, hstep_lo, hdiag_nn, hosc_ge]
    have hc₂_v₀ : c₂ * v₀ ^ (1 - 1 / (D : ℝ)) ≤ oscNat D R B₀ S := by
      have hdiv := (div_le_iff₀' (pow_pos hRd_pos 2)).mpr htot
      refine le_trans ?_ hdiv
      exact le_of_eq (osc_case2_alg D hRd_pos.ne')
    calc min c₁ c₂ * min v₀ (v₀ ^ (1 - 1 / (D : ℝ)))
        ≤ c₂ * v₀ ^ (1 - 1 / (D : ℝ)) :=
            mul_le_mul (min_le_right _ _) (min_le_right _ _)
              (le_min hv₀_nn (Real.rpow_nonneg hv₀_nn _)) hc₂.le
      _ ≤ oscNat D R B₀ S := hc₂_v₀

/-- **Equation (4.5) of Lemma 4.4:** Rescaled unit-cube shift oscillation of `1_Ω` inside a cube
`B = latBox c₀ (fun _ => M)` with `4 ≤ R ≤ M` is bounded below by `c_osc * min(v₀, v₀^((d-1)/d))`,
where `v₀ = min(|B ∩ Ω|, |B \ Ω|) / R^d` and `c_osc > 0` depends only on `d`. -/
theorem oscillation_latBox_lower (d : Dim) :
    ∃ c_osc : ℝ, 0 < c_osc ∧
      ∀ (c₀ : Lattice d) (M : ℕ) (R : ℝ), 4 ≤ R → R ≤ (M : ℝ) →
        ∀ (Ω : Finset (Lattice d)),
          let B := latBox c₀ fun _ => M
          let v₀ := min (((B ∩ Ω).card : ℝ) / R ^ d.toNat) (((B \ Ω).card : ℝ) / R ^ d.toNat)
          c_osc * min v₀ (v₀ ^ ((d.toReal - 1) / d.toReal)) ≤ indicatorBoxOsc d R B Ω := by
  obtain ⟨c_osc, hc, hlem⟩ := oscNat_latBox_lower d.toNat (by cases d <;> decide)
  have hexp : (1 : ℝ) - 1 / (d.toNat : ℝ) = (d.toReal - 1) / d.toReal := by
    cases d <;> norm_num [Dim.toNat, Dim.toReal]
  refine ⟨c_osc, hc, fun c₀ M R hR4 hRM Ω => ?_⟩
  have h := hlem c₀ M R hR4 hRM Ω
  rw [hexp] at h
  exact h

/-- **Equation (4.5) for magnetization field `magField Ω χ`:** for unit spinors on `B ∩ Ω`,
the rescaled unit-cube shift oscillation of `magField Ω χ` inside `B = latBox c₀ (fun _ => M)`
is at least `c_osc * min(v₀, v₀^((d-1)/d))`. -/
theorem magBoxOsc_latBox_lower (d : Dim) :
    ∃ c_osc : ℝ, 0 < c_osc ∧
      ∀ (c₀ : Lattice d) (M : ℕ) (R : ℝ), 4 ≤ R → R ≤ (M : ℝ) →
        ∀ (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ),
          let B := latBox c₀ fun _ => M
          let v₀ := min (((B ∩ Ω).card : ℝ) / R ^ d.toNat) (((B \ Ω).card : ℝ) / R ^ d.toNat)
          (∀ x ∈ B ∩ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) →
            c_osc * min v₀ (v₀ ^ ((d.toReal - 1) / d.toReal)) ≤ magBoxOsc d R B Ω χ := by
  obtain ⟨c_osc, hc, hlem⟩ := oscillation_latBox_lower d
  exact ⟨c_osc, hc, fun c₀ M R hR4 hRM Ω χ hχ =>
    (hlem c₀ M R hR4 hRM Ω).trans (indicatorBoxOsc_le_magBoxOsc d R _ Ω χ hχ)⟩

end WeakExchange
