-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.HopCancel
public import HubbardDoping.Spin.Moments
public import HubbardDoping.Spin.OneCell
public import HubbardDoping.Spin.Addition
import Mathlib

/-!
# Lemma 5.4 (`h:lem:hop`): the bound for spin states with fixed total spins of the cells

Proved here:
1. `sigma_dot_spinA_eq`: `∑_a σ_s^a S_A^a = (|A|/2) · 1 - 2 ∑_{p ∈ A} P_{sp}`.
2. `quad_spinA2_le`: on any total-spin `k/2` sector (`spinProj A k *ᵥ v = v`),
   `⟨v, S_A^z v⟩ ≤ (k/2) ‖v‖²` via `S_- S_+ = S_A² - (S_A^z)² - S_A^z ≥ 0` + Cauchy-Schwarz.
3. `spinA_dot_spinA_le`: for disjoint cells `D₁, D₂` in total-spin sectors `k₁/2, k₂/2`,
   `⟨Ψ, (S_{D₁} · S_{D₂}) Ψ⟩ ≤ (k₁ / 2) * (k₂ / 2) * ‖Ψ‖²` (highest-weight proof that
   `spinProj (D₁ ∪ D₂) l * spinProj D₁ k₁ * spinProj D₂ k₂ = 0` for all `l > k₁ + k₂`).
4. `sigma_dot_spinA_ge_neg`: via `HubbardDoping.Spin.spinProj_up`,
   `-(k / 2 + 1) * ‖Ψ‖² ≤ ⟨Ψ, (σ_s · S_A) Ψ⟩` on the `k/2` sector.
5. `lemma_5_4_sector_bound`: combines (1), (3), (4) and `HopCancel.first_order_e_cancel` to bound
   an expectation value of spin operators, with the cancellation of the terms of first order in `e_i`.

Hypotheses of 5: the cells are disjoint and do not contain `s`, the weights are nonnegative with
the sum one, and `Ψ` has a fixed total spin in every cell.

Missing from Lemma 5.4: the inequality of the lemma. The integral over the labels, the operator
`T_ω`, the hop `f(y) - U_{yx} f(x)`, the crowded cells and the remainder `Σ'` do not occur, and
the expression in 5 is not identified with an integral over the labels.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.SurfaceHop

open HubbardDoping.Spin SquareTJ.HopCancel MeasureTheory
open scoped BigOperators Matrix ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Operator identity for `σ_s · S_A`:
`∑_a (siteOp s (sigma a)) * (spinA A a) = (|A|/2) · 1 - 2 ∑_{p ∈ A} pairOp s p`. -/
theorem sigma_dot_spinA_eq (A : Finset V) (s : V) (hs : s ∉ A) :
    ∑ a : Fin 3, siteOp s (sigma a) * spinA A a =
      ((A.card : ℂ) / 2) • (1 : Op V) - (2 : ℂ) • (∑ p ∈ A, pairOp s p) := by
  have h := sum_pairOp_site A s hs
  have h2 : ∑ a : Fin 3, siteOp s (sigma a) * spinA A a =
      (2 : ℂ) • ∑ a : Fin 3, spinA {s} a * spinA A a := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hs1 : spinA {s} a = (1 / 2 : ℂ) • siteOp s (sigma a) := by
      unfold spinA
      rw [Finset.sum_singleton]
      ext σ τ
      simp only [siteOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hs1, Matrix.smul_mul, smul_smul]
    norm_num
  rw [h2, h, smul_sub, smul_smul, show (2 : ℂ) * ((A.card : ℂ) / 4) = (A.card : ℂ) / 2 by ring]
  abel

section SpinWeightHelpers

private def spinPlus (A : Finset V) : Op V := spinA A 0 + Complex.I • spinA A 1
private def spinMinus (A : Finset V) : Op V := spinA A 0 - Complex.I • spinA A 1

private lemma spinPlus_star (A : Finset V) : star (spinPlus A) = spinMinus A := by
  unfold spinPlus spinMinus
  rw [star_add, star_smul, (spinA_isSelfAdjoint A 0).star_eq, (spinA_isSelfAdjoint A 1).star_eq,
    Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]

private lemma spinMinus_star (A : Finset V) : star (spinMinus A) = spinPlus A := by
  rw [← spinPlus_star, star_star]

private lemma spinMinus_mul_spinPlus (A : Finset V) :
    spinMinus A * spinPlus A = totSq A - spinA A 2 * spinA A 2 - spinA A 2 := by
  unfold spinMinus spinPlus totSq
  rw [Fin.sum_univ_three]
  have hcomm := spinA_comm A 0
  have h01 : spinA A 0 * spinA A 1 - spinA A 1 * spinA A 0 = Complex.I • spinA A 2 := hcomm
  calc (spinA A 0 - Complex.I • spinA A 1) * (spinA A 0 + Complex.I • spinA A 1)
      = spinA A 0 * spinA A 0 + Complex.I • (spinA A 0 * spinA A 1 - spinA A 1 * spinA A 0) -
          (Complex.I * Complex.I) • (spinA A 1 * spinA A 1) := by
        simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
        abel
    _ = spinA A 0 * spinA A 0 + (Complex.I * Complex.I) • spinA A 2 -
          (Complex.I * Complex.I) • (spinA A 1 * spinA A 1) := by
        rw [h01, smul_smul]
    _ = spinA A 0 * spinA A 0 + spinA A 1 * spinA A 1 + spinA A 2 * spinA A 2 -
          spinA A 2 * spinA A 2 - spinA A 2 := by
        simp only [Complex.I_mul_I, neg_one_smul]
        abel

private lemma spinPlus_mul_spinMinus (A : Finset V) :
    spinPlus A * spinMinus A = totSq A - spinA A 2 * spinA A 2 + spinA A 2 := by
  unfold spinMinus spinPlus totSq
  rw [Fin.sum_univ_three]
  have h01 : spinA A 0 * spinA A 1 - spinA A 1 * spinA A 0 = Complex.I • spinA A 2 :=
    spinA_comm A 0
  calc (spinA A 0 + Complex.I • spinA A 1) * (spinA A 0 - Complex.I • spinA A 1)
      = spinA A 0 * spinA A 0 - Complex.I • (spinA A 0 * spinA A 1 - spinA A 1 * spinA A 0) -
          (Complex.I * Complex.I) • (spinA A 1 * spinA A 1) := by
        simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, smul_smul]
        abel
    _ = spinA A 0 * spinA A 0 - (Complex.I * Complex.I) • spinA A 2 -
          (Complex.I * Complex.I) • (spinA A 1 * spinA A 1) := by
        rw [h01, smul_smul]
    _ = spinA A 0 * spinA A 0 + spinA A 1 * spinA A 1 + spinA A 2 * spinA A 2 -
          spinA A 2 * spinA A 2 + spinA A 2 := by
        simp only [Complex.I_mul_I, neg_one_smul]
        abel

private lemma quad_star_mul_self (M : Op V) (v : Cfg V → ℂ) :
    quad (star M * M) v = sqn (M *ᵥ v) := by
  unfold quad sqn
  have h1 : star v ⬝ᵥ (star M * M) *ᵥ v = star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    congr 1
    ext σ
    simp [Matrix.vecMul, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, mul_comm]
  rw [h1]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

private lemma quad_add_op (M N : Op V) (v : Cfg V → ℂ) :
    quad (M + N) v = quad M v + quad N v := by
  simp [quad, Matrix.add_mulVec, dotProduct_add]

private lemma quad_sub_op (M N : Op V) (v : Cfg V → ℂ) :
    quad (M - N) v = quad M v - quad N v := by
  simp [quad, Matrix.sub_mulVec, dotProduct_sub]

private lemma quad_smul_real (c : ℝ) (M : Op V) (v : Cfg V → ℂ) :
    quad ((c : ℂ) • M) v = c * quad M v := by
  simp [quad, Matrix.smul_mulVec, dotProduct_smul]

private lemma quad_one_eq_sqn (v : Cfg V → ℂ) : quad (1 : Op V) v = sqn v := by
  have := quad_star_mul_self (1 : Op V) v
  simpa using this

private lemma quad_sq_le_sqn_mul_sqn (M : Op V) (v : Cfg V → ℂ) :
    (quad M v) ^ 2 ≤ sqn v * sqn (M *ᵥ v) := by
  have hre : |quad M v| ≤ ∑ σ : Cfg V, ‖v σ‖ * ‖(M *ᵥ v) σ‖ := by
    unfold quad
    calc |(star v ⬝ᵥ M *ᵥ v).re|
        ≤ ‖star v ⬝ᵥ M *ᵥ v‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ σ : Cfg V, ‖star (v σ) * (M *ᵥ v) σ‖ := norm_sum_le _ _
      _ = ∑ σ : Cfg V, ‖v σ‖ * ‖(M *ᵥ v) σ‖ := by
          refine Finset.sum_congr rfl fun σ _ => by rw [norm_mul, norm_star]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun σ => ‖v σ‖) (fun σ => ‖(M *ᵥ v) σ‖)
  have h1 : (quad M v) ^ 2 = |quad M v| ^ 2 := (sq_abs _).symm
  rw [h1]
  exact (pow_le_pow_left₀ (abs_nonneg _) hre 2).trans hcs

/-- On any total-spin `k/2` sector (`spinProj A k *ᵥ v = v`), `⟨v, S_A^z v⟩ ≤ (k/2) ‖v‖²`. -/
lemma quad_spinA2_le (A : Finset V) (k : ℕ) (v : Cfg V → ℂ)
    (hv : spinProj A k *ᵥ v = v) :
    quad (spinA A 2) v ≤ ((k : ℝ) / 2) * sqn v := by
  have htot : quad (totSq A) v = ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1)) * sqn v := by
    have hmul : totSq A *ᵥ v = ((((k : ℝ) / 2 * ((k : ℝ) / 2 + 1) : ℝ)) : ℂ) • v := by
      rw [← hv, Matrix.mulVec_mulVec, ((spinProj_facts A).1 k).2.2, Matrix.smul_mulVec, hv]
    unfold quad
    rw [hmul, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hsqn : (star v ⬝ᵥ v).re = sqn v := by
      simpa [quad] using quad_one_eq_sqn v
    rw [hsqn]
  have hnn : 0 ≤ sqn (spinPlus A *ᵥ v) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hquad_mp : sqn (spinPlus A *ᵥ v) =
      quad (totSq A) v - sqn (spinA A 2 *ᵥ v) - quad (spinA A 2) v := by
    rw [← quad_star_mul_self (spinPlus A) v, spinPlus_star, spinMinus_mul_spinPlus,
      quad_sub_op, quad_sub_op]
    have h2 : quad (spinA A 2 * spinA A 2) v = sqn (spinA A 2 *ᵥ v) := by
      conv_lhs => arg 1; arg 1; rw [← (spinA_isSelfAdjoint A 2).star_eq]
      exact quad_star_mul_self (spinA A 2) v
    rw [h2]
  have hcs := quad_sq_le_sqn_mul_sqn (spinA A 2) v
  have hs : 0 ≤ sqn v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hineq : sqn v * (sqn (spinA A 2 *ᵥ v) + quad (spinA A 2) v) ≤
      sqn v * (((k : ℝ) / 2 * ((k : ℝ) / 2 + 1)) * sqn v) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  have hquad_ineq : (quad (spinA A 2) v) ^ 2 + sqn v * quad (spinA A 2) v ≤
      ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) * (sqn v) ^ 2 := by nlinarith
  by_contra hgt
  push_neg at hgt
  have hj : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
  have hpos1 : 0 < quad (spinA A 2) v - ((k : ℝ) / 2) * sqn v := by linarith
  have hpos2 : 0 < quad (spinA A 2) v + ((k : ℝ) / 2 + 1) * sqn v := by nlinarith
  have hprod : 0 < (quad (spinA A 2) v - ((k : ℝ) / 2) * sqn v) *
      (quad (spinA A 2) v + ((k : ℝ) / 2 + 1) * sqn v) := mul_pos hpos1 hpos2
  nlinarith

private def count1 (C : Finset V) (σ : Cfg V) : ℕ := (C.filter fun x => σ x = 1).card

private def diagCountProj (C : Finset V) (c : ℕ) : Op V :=
  Matrix.of fun σ τ => if σ = τ ∧ count1 C σ = c then 1 else 0

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma siteOp_smul (x : V) (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp x (c • M) = c • siteOp x M := by
  ext σ τ
  simp only [siteOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma spinA2_apply (C : Finset V) (σ τ : Cfg V) :
    spinA C 2 σ τ = if σ = τ then (((C.card : ℂ) / 2 - (count1 C σ : ℂ))) else 0 := by
  have hsite : ∀ x : V, siteOp x (sigma 2) σ τ =
      if σ = τ then (if σ x = 0 then (1 : ℂ) else -1) else 0 := by
    intro x
    by_cases hστ : σ = τ
    · subst hστ
      simp only [siteOp, Matrix.of_apply, ↓reduceIte, sigma]
      rcases fin2_cases (σ x) with h0 | h1
      · simp [h0]
      · simp [h1]
    · simp only [siteOp, Matrix.of_apply, hστ, ↓reduceIte]
      split_ifs with hother
      · have hx : σ x ≠ τ x := fun hx => hστ (funext fun y => if hy : y = x then hy ▸ hx else hother y hy)
        rcases fin2_cases (σ x) with h0 | h0 <;> rcases fin2_cases (τ x) with h1 | h1
        · exact (hx (h0.trans h1.symm)).elim
        · rw [h0, h1]; simp [sigma]
        · rw [h0, h1]; simp [sigma]
        · exact (hx (h0.trans h1.symm)).elim
      · rfl
  have hspinA_eq : spinA C 2 = (1 / 2 : ℂ) • ∑ x ∈ C, siteOp x (sigma 2) := by
    unfold spinA
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => siteOp_smul x (1 / 2 : ℂ) (sigma 2)
  rw [hspinA_eq, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp_rw [hsite]
  by_cases hστ : σ = τ
  · subst hστ
    simp only [↓reduceIte]
    have hsum : ∑ x ∈ C, (if σ x = 0 then (1 : ℂ) else -1) =
        (C.card : ℂ) - 2 * (count1 C σ : ℂ) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not C (fun x => σ x = 1)
        (fun x => if σ x = 0 then (1 : ℂ) else -1)).symm
      rw [hpart]
      have h1 : ∑ x ∈ C.filter (fun x => σ x = 1), (if σ x = 0 then (1 : ℂ) else -1) =
          -((count1 C σ : ℂ)) := by
        calc ∑ x ∈ C.filter (fun x => σ x = 1), (if σ x = 0 then (1 : ℂ) else -1)
            = ∑ _x ∈ C.filter (fun x => σ x = 1), (-1 : ℂ) :=
              Finset.sum_congr rfl fun x hx => by
                have h := (Finset.mem_filter.mp hx).2
                simp [h]
          _ = -((count1 C σ : ℂ)) := by simp [count1]
      have h2 : ∑ x ∈ C.filter (fun x => ¬σ x = 1), (if σ x = 0 then (1 : ℂ) else -1) =
          ((C.card : ℂ) - (count1 C σ : ℂ)) := by
        calc ∑ x ∈ C.filter (fun x => ¬σ x = 1), (if σ x = 0 then (1 : ℂ) else -1)
            = ∑ _x ∈ C.filter (fun x => ¬σ x = 1), (1 : ℂ) :=
              Finset.sum_congr rfl fun x hx => by
                have h := (Finset.mem_filter.mp hx).2
                have h0 : σ x = 0 := (fin2_cases (σ x)).resolve_right h
                simp [h0]
          _ = ((C.filter fun x => ¬σ x = 1).card : ℂ) := by simp
          _ = (C.card : ℂ) - (count1 C σ : ℂ) := by
              have hc := Finset.card_filter_add_card_filter_not (s := C) (p := fun x => σ x = 1)
              have hcast : (count1 C σ : ℂ) + ((C.filter fun x => ¬σ x = 1).card : ℂ) = (C.card : ℂ) := by
                exact_mod_cast hc
              linear_combination hcast
      rw [h1, h2]; ring
    rw [hsum]; ring
  · simp [hστ]

private lemma commute_diagCountProj_of_commute_spinA2 {C : Finset V} {M : Op V}
    (hcomm : Commute (spinA C 2) M) (c : ℕ) : Commute (diagCountProj C c) M := by
  have hzero : ∀ σ τ : Cfg V, count1 C σ ≠ count1 C τ → M σ τ = 0 := by
    intro σ τ hne
    have hmul := congrFun (congrFun hcomm.eq σ) τ
    simp only [Matrix.mul_apply, spinA2_apply] at hmul
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hmul
    have hdiff : ((C.card : ℂ) / 2 - (count1 C σ : ℂ)) ≠ ((C.card : ℂ) / 2 - (count1 C τ : ℂ)) := by
      intro heq
      have : (count1 C σ : ℂ) = (count1 C τ : ℂ) := by linear_combination -heq
      exact hne (Nat.cast_injective this)
    have hfac : (((C.card : ℂ) / 2 - (count1 C σ : ℂ)) - ((C.card : ℂ) / 2 - (count1 C τ : ℂ))) * M σ τ = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hdiff)
  ext σ τ
  simp only [Matrix.mul_apply, diagCountProj, Matrix.of_apply]
  have hL : (∑ x : Cfg V, (if σ = x ∧ count1 C σ = c then (1 : ℂ) else 0) * M x τ) =
      if count1 C σ = c then M σ τ else 0 := by
    rw [Finset.sum_eq_single σ]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ σ) h
  have hR : (∑ x : Cfg V, M σ x * (if x = τ ∧ count1 C x = c then (1 : ℂ) else 0)) =
      if count1 C τ = c then M σ τ else 0 := by
    rw [Finset.sum_eq_single τ]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ τ) h
  rw [hL, hR]
  by_cases h1 : count1 C σ = c <;> by_cases h2 : count1 C τ = c
  · simp [h1, h2]
  · simp [h1, h2, hzero σ τ (by omega)]
  · simp [h1, h2, hzero σ τ (by omega)]
  · simp [h1, h2]

private lemma spinPlus_shifts_count1 (C : Finset V) (σ τ : Cfg V)
    (h : spinPlus C σ τ ≠ 0) : count1 C σ + 1 = count1 C τ := by
  have hsite : ∀ x : V, (siteOp x (sigma 0) + Complex.I • siteOp x (sigma 1)) σ τ ≠ 0 →
      (∀ y, y ≠ x → σ y = τ y) ∧ σ x = 0 ∧ τ x = 1 := by
    intro x hx
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, siteOp, Matrix.of_apply] at hx
    split_ifs at hx with hother
    · refine ⟨hother, ?_⟩
      rcases fin2_cases (σ x) with h0 | h0 <;> rcases fin2_cases (τ x) with h1 | h1
      · rw [h0, h1] at hx; simp [sigma] at hx
      · exact ⟨h0, h1⟩
      · rw [h0, h1] at hx; exfalso; apply hx
        change (1 : ℂ) + Complex.I * Complex.I = 0
        rw [Complex.I_mul_I]; ring
      · rw [h0, h1] at hx; simp [sigma] at hx
    · simp at hx
  have hplus_eq : spinPlus C = ∑ x ∈ C, (1 / 2 : ℂ) • (siteOp x (sigma 0) + Complex.I • siteOp x (sigma 1)) := by
    unfold spinPlus spinA
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [siteOp_smul, siteOp_smul, smul_add, smul_comm]
  rw [hplus_eq, Matrix.sum_apply] at h
  obtain ⟨x, hxC, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [Matrix.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, not_or] at hxne
  obtain ⟨hother, hσx, hτx⟩ := hsite x hxne.2
  unfold count1
  have hfilt : C.filter (fun y => τ y = 1) = insert x (C.filter (fun y => σ y = 1)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert]
    by_cases hyx : y = x
    · subst hyx; simp [hxC, hτx]
    · simp [hyx, hother y hyx]
  have hxnot : x ∉ C.filter (fun y => σ y = 1) := by
    simp [hσx]
  rw [hfilt, Finset.card_insert_of_notMem hxnot]

/-- Highest-weight coupling bound: for disjoint `D₁, D₂` and `l > k₁ + k₂`,
`spinProj (D₁ ∪ D₂) l * spinProj D₁ k₁ * spinProj D₂ k₂ = 0`. -/
lemma spinProj_union_mul_eq_zero_of_gt {D₁ D₂ : Finset V} (hdisj : Disjoint D₁ D₂)
    {k₁ k₂ l : ℕ} (hgt : k₁ + k₂ < l) :
    spinProj (D₁ ∪ D₂) l * spinProj D₁ k₁ * spinProj D₂ k₂ = 0 := by
  set C := D₁ ∪ D₂
  have hC1 : D₁ ⊆ C := Finset.subset_union_left
  have hC2 : D₂ ⊆ C := Finset.subset_union_right
  have hcomm_z1 : Commute (spinA C 2) (spinProj D₁ k₁) :=
    (spinProj_commute D₁ k₁ (spinA C 2) (totSq_commute_of_subset hC1 2)).symm
  have hcomm_z2 : Commute (spinA C 2) (spinProj D₂ k₂) :=
    (spinProj_commute D₂ k₂ (spinA C 2) (totSq_commute_of_subset hC2 2)).symm
  have hcomm_zC : Commute (spinA C 2) (spinProj C l) :=
    (spinProj_commute C l (spinA C 2) (totSq_commute C 2)).symm
  have hcomm_p1 : Commute (spinPlus C) (spinProj D₁ k₁) := by
    have h0 := totSq_commute_of_subset hC1 0
    have h1 := totSq_commute_of_subset hC1 1
    exact (spinProj_commute D₁ k₁ (spinPlus C) (h0.add_right (h1.smul_right Complex.I))).symm
  have hcomm_p2 : Commute (spinPlus C) (spinProj D₂ k₂) := by
    have h0 := totSq_commute_of_subset hC2 0
    have h1 := totSq_commute_of_subset hC2 1
    exact (spinProj_commute D₂ k₂ (spinPlus C) (h0.add_right (h1.smul_right Complex.I))).symm
  have hcomm_pC : Commute (spinPlus C) (spinProj C l) := by
    have h0 := totSq_commute C 0
    have h1 := totSq_commute C 1
    exact (spinProj_commute C l (spinPlus C) (h0.add_right (h1.smul_right Complex.I))).symm
  -- Suppose the product is nonzero
  by_contra hne
  have hex_v : ∃ v : Cfg V → ℂ, v ≠ 0 ∧
      spinProj D₁ k₁ *ᵥ v = v ∧ spinProj D₂ k₂ *ᵥ v = v ∧ spinProj C l *ᵥ v = v := by
    have hex_entry : ∃ σ τ, (spinProj C l * spinProj D₁ k₁ * spinProj D₂ k₂) σ τ ≠ 0 := by
      by_contra hall; push_neg at hall; apply hne; ext σ τ; exact hall σ τ
    obtain ⟨σ, τ, hστ⟩ := hex_entry
    let eτ : Cfg V → ℂ := fun x => if x = τ then 1 else 0
    let v := (spinProj C l * spinProj D₁ k₁ * spinProj D₂ k₂) *ᵥ eτ
    have hv_ne : v ≠ 0 := by
      intro hv0
      have := congrFun hv0 σ
      simp [v, eτ, Matrix.mulVec, dotProduct] at this
      exact hστ this
    -- All three projections pairwise commute
    have h12 : Commute (spinProj D₁ k₁) (spinProj D₂ k₂) := by
      have ht : Commute (totSq D₁) (totSq D₂) := by
        unfold totSq
        exact Commute.sum_left _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
          ((spinA_commute_of_disjoint hdisj a b).mul_right (spinA_commute_of_disjoint hdisj a b)).mul_left
            ((spinA_commute_of_disjoint hdisj a b).mul_right (spinA_commute_of_disjoint hdisj a b))
      have h' : Commute (totSq D₁) (spinProj D₂ k₂) :=
        (spinProj_commute D₂ k₂ (totSq D₁) ht.symm).symm
      exact spinProj_commute D₁ k₁ (spinProj D₂ k₂) h'
    have hC1c : Commute (spinProj C l) (spinProj D₁ k₁) := by
      have ht : Commute (totSq D₁) (totSq C) := by
        unfold totSq
        exact Commute.sum_right _ _ _ fun a _ =>
          (totSq_commute_of_subset hC1 a).mul_right (totSq_commute_of_subset hC1 a)
      exact spinProj_commute C l (spinProj D₁ k₁) (spinProj_commute D₁ k₁ (totSq C) ht).symm
    have hC2c : Commute (spinProj C l) (spinProj D₂ k₂) := by
      have ht : Commute (totSq D₂) (totSq C) := by
        unfold totSq
        exact Commute.sum_right _ _ _ fun a _ =>
          (totSq_commute_of_subset hC2 a).mul_right (totSq_commute_of_subset hC2 a)
      exact spinProj_commute C l (spinProj D₂ k₂) (spinProj_commute D₂ k₂ (totSq C) ht).symm
    refine ⟨v, hv_ne, ?_, ?_, ?_⟩
    · dsimp only [v]
      rw [Matrix.mulVec_mulVec]
      congr 1
      calc spinProj D₁ k₁ * (spinProj C l * spinProj D₁ k₁ * spinProj D₂ k₂)
          = (spinProj D₁ k₁ * spinProj C l) * spinProj D₁ k₁ * spinProj D₂ k₂ := by
            simp only [Matrix.mul_assoc]
        _ = (spinProj C l * spinProj D₁ k₁) * spinProj D₁ k₁ * spinProj D₂ k₂ := by
            rw [hC1c.symm.eq]
        _ = spinProj C l * (spinProj D₁ k₁ * spinProj D₁ k₁) * spinProj D₂ k₂ := by
            simp only [Matrix.mul_assoc]
        _ = spinProj C l * spinProj D₁ k₁ * spinProj D₂ k₂ := by
            rw [((spinProj_facts D₁).1 k₁).2.1]
    · dsimp only [v]
      rw [Matrix.mulVec_mulVec]
      congr 1
      calc spinProj D₂ k₂ * (spinProj C l * spinProj D₁ k₁ * spinProj D₂ k₂)
          = (spinProj D₂ k₂ * spinProj C l) * spinProj D₁ k₁ * spinProj D₂ k₂ := by
            simp only [Matrix.mul_assoc]
        _ = (spinProj C l * spinProj D₂ k₂) * spinProj D₁ k₁ * spinProj D₂ k₂ := by
            rw [hC2c.symm.eq]
        _ = spinProj C l * (spinProj D₂ k₂ * spinProj D₁ k₁) * spinProj D₂ k₂ := by
            simp only [Matrix.mul_assoc]
        _ = spinProj C l * (spinProj D₁ k₁ * spinProj D₂ k₂) * spinProj D₂ k₂ := by
            rw [h12.symm.eq]
        _ = spinProj C l * spinProj D₁ k₁ * (spinProj D₂ k₂ * spinProj D₂ k₂) := by
            simp only [Matrix.mul_assoc]
        _ = spinProj C l * spinProj D₁ k₁ * spinProj D₂ k₂ := by
            rw [((spinProj_facts D₂).1 k₂).2.1]
    · dsimp only [v]
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ((spinProj_facts C).1 l).2.1]
  obtain ⟨v, hv_ne, hv1, hv2, hvC⟩ := hex_v
  -- Pick minimal `c` with a nonzero joint eigenvector in `diagCountProj C c`
  let Pred : ℕ → Prop := fun c =>
    ∃ w : Cfg V → ℂ, w ≠ 0 ∧ diagCountProj C c *ᵥ w = w ∧
      spinProj D₁ k₁ *ᵥ w = w ∧ spinProj D₂ k₂ *ᵥ w = w ∧ spinProj C l *ᵥ w = w
  have hex_c : ∃ c, Pred c := by
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, v σ₀ ≠ 0 := by
      by_contra hall; push_neg at hall; exact hv_ne (funext hall)
    let c₀ := count1 C σ₀
    let w₀ := diagCountProj C c₀ *ᵥ v
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0
      have := congrFun h0 σ₀
      simp [w₀, diagCountProj, c₀, Matrix.mulVec, dotProduct] at this
      exact hσ₀ this
    have hw₀_proj : diagCountProj C c₀ *ᵥ w₀ = w₀ := by
      ext σ
      simp only [w₀, Matrix.mulVec, dotProduct, diagCountProj, Matrix.of_apply]
      rw [Finset.sum_eq_single σ]
      · by_cases hc : count1 C σ = c₀
        · simp [hc]
        · simp [hc]
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ σ) h
    refine ⟨c₀, w₀, hw₀_ne, hw₀_proj, ?_, ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, ← (commute_diagCountProj_of_commute_spinA2 hcomm_z1 c₀).eq,
        ← Matrix.mulVec_mulVec, hv1]
    · rw [Matrix.mulVec_mulVec, ← (commute_diagCountProj_of_commute_spinA2 hcomm_z2 c₀).eq,
        ← Matrix.mulVec_mulVec, hv2]
    · rw [Matrix.mulVec_mulVec, ← (commute_diagCountProj_of_commute_spinA2 hcomm_zC c₀).eq,
        ← Matrix.mulVec_mulVec, hvC]
  classical
  let c := Nat.find hex_c
  obtain ⟨w, hw_ne, hwc, hw1, hw2, hwC⟩ := Nat.find_spec hex_c
  -- `spinPlus C *ᵥ w` must vanish by minimality of `c`
  have hplus_zero : spinPlus C *ᵥ w = 0 := by
    by_contra hp_ne
    have hsup : ∀ σ, (spinPlus C *ᵥ w) σ ≠ 0 → count1 C σ + 1 = c := by
      intro σ hσ
      rw [Matrix.mulVec, dotProduct] at hσ
      obtain ⟨τ, _, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ
      have h1 : spinPlus C σ τ ≠ 0 := left_ne_zero_of_mul hτ
      have h2 : w τ ≠ 0 := right_ne_zero_of_mul hτ
      have hτc : count1 C τ = c := by
        have hwτ := congrFun hwc τ
        simp only [Matrix.mulVec, dotProduct, diagCountProj, Matrix.of_apply] at hwτ
        rw [Finset.sum_eq_single τ] at hwτ
        · by_contra hnc
          have h0 : (if count1 C τ = c then (1 : ℂ) else 0) * w τ = w τ := by
            simpa only [↓reduceIte, true_and] using hwτ
          rw [if_neg hnc, zero_mul] at h0
          exact h2 h0.symm
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ τ) h
      exact (spinPlus_shifts_count1 C σ τ h1).trans hτc
    obtain ⟨σ₁, hσ₁⟩ : ∃ σ₁, (spinPlus C *ᵥ w) σ₁ ≠ 0 := by
      by_contra hall; push_neg at hall; exact hp_ne (funext hall)
    have hc_pos : 0 < c := by have := hsup σ₁ hσ₁; omega
    have hmin := Nat.find_min hex_c (Nat.sub_lt hc_pos zero_lt_one)
    apply hmin
    refine ⟨spinPlus C *ᵥ w, hp_ne, ?_, ?_, ?_, ?_⟩
    · ext σ
      simp only [Matrix.mulVec, dotProduct, diagCountProj, Matrix.of_apply]
      rw [Finset.sum_eq_single σ]
      · by_cases h0 : (spinPlus C *ᵥ w) σ = 0
        · change (if σ = σ ∧ count1 C σ = c - 1 then (1 : ℂ) else 0) * (spinPlus C *ᵥ w) σ =
            (spinPlus C *ᵥ w) σ
          rw [h0, mul_zero]
        · have hc' : count1 C σ = c - 1 := by have := hsup σ h0; omega
          change (if σ = σ ∧ count1 C σ = c - 1 then (1 : ℂ) else 0) * (spinPlus C *ᵥ w) σ =
            (spinPlus C *ᵥ w) σ
          simp [hc']
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ σ) h
    · rw [Matrix.mulVec_mulVec, ← hcomm_p1.eq, ← Matrix.mulVec_mulVec, hw1]
    · rw [Matrix.mulVec_mulVec, ← hcomm_p2.eq, ← Matrix.mulVec_mulVec, hw2]
    · rw [Matrix.mulVec_mulVec, ← hcomm_pC.eq, ← Matrix.mulVec_mulVec, hwC]
  -- On `w`, `spinA C 2 *ᵥ w = m • w` with `m = |C|/2 - c`
  let m : ℝ := (C.card : ℝ) / 2 - (c : ℝ)
  have hSz_w : spinA C 2 *ᵥ w = (m : ℂ) • w := by
    ext σ
    simp only [Matrix.mulVec, dotProduct, spinA2_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single σ]
    · by_cases hwσ : w σ = 0
      · simp [hwσ]
      · have hσc : count1 C σ = c := by
          have hwσ' := congrFun hwc σ
          simp only [Matrix.mulVec, dotProduct, diagCountProj, Matrix.of_apply] at hwσ'
          rw [Finset.sum_eq_single σ] at hwσ'
          · by_contra hnc
            have h0 : (if count1 C σ = c then (1 : ℂ) else 0) * w σ = w σ := by
              simpa only [↓reduceIte, true_and] using hwσ'
            rw [if_neg hnc, zero_mul] at h0
            exact hwσ h0.symm
          · intro x _ hx; simp [hx.symm]
          · intro h; exact absurd (Finset.mem_univ σ) h
        simp [m, hσc]
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ σ) h
  have hsqn_pos : 0 < sqn w := by
    obtain ⟨σ, hσ⟩ : ∃ σ, w σ ≠ 0 := by
      by_contra hall; push_neg at hall; exact hw_ne (funext hall)
    have hpos : 0 < ‖w σ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hσ)
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun τ _ => sq_nonneg ‖w τ‖) (Finset.mem_univ σ))
  have hquad_Sz : quad (spinA C 2) w = m * sqn w := by
    unfold quad
    rw [hSz_w, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have h1 : (star w ⬝ᵥ w).re = sqn w := by simpa [quad] using quad_one_eq_sqn w
    rw [h1]
  have hsqn_Sz : sqn (spinA C 2 *ᵥ w) = m ^ 2 * sqn w := by
    rw [hSz_w]
    unfold sqn
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, ← Finset.mul_sum]
  have htotC : quad (totSq C) w = ((l : ℝ) / 2 * ((l : ℝ) / 2 + 1)) * sqn w := by
    have hmul : totSq C *ᵥ w = ((((l : ℝ) / 2 * ((l : ℝ) / 2 + 1) : ℝ)) : ℂ) • w := by
      rw [← hwC, Matrix.mulVec_mulVec, ((spinProj_facts C).1 l).2.2, Matrix.smul_mulVec, hwC]
    unfold quad
    rw [hmul, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have h1 : (star w ⬝ᵥ w).re = sqn w := by simpa [quad] using quad_one_eq_sqn w
    rw [h1]
  have hSz2 : quad (spinA C 2 * spinA C 2) w = m ^ 2 * sqn w := by
    conv_lhs => arg 1; arg 1; rw [← (spinA_isSelfAdjoint C 2).star_eq]
    rw [quad_star_mul_self, hsqn_Sz]
  have hmp_zero : ((l : ℝ) / 2 * ((l : ℝ) / 2 + 1) - m ^ 2 - m) * sqn w = 0 := by
    have h0 : sqn (spinPlus C *ᵥ w) = 0 := by rw [hplus_zero]; simp [sqn]
    rw [← quad_star_mul_self (spinPlus C) w, spinPlus_star, spinMinus_mul_spinPlus,
      quad_sub_op, quad_sub_op, htotC, hSz2, hquad_Sz] at h0
    linarith
  have hpm_nn : 0 ≤ ((l : ℝ) / 2 * ((l : ℝ) / 2 + 1) - m ^ 2 + m) * sqn w := by
    have hnn : 0 ≤ sqn (spinMinus C *ᵥ w) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← quad_star_mul_self (spinMinus C) w, spinMinus_star, spinPlus_mul_spinMinus,
      quad_add_op, quad_sub_op, htotC, hSz2, hquad_Sz] at hnn
    linarith
  have hm_eq : m = (l : ℝ) / 2 := by
    have h1 : m ^ 2 + m = (l : ℝ) / 2 * ((l : ℝ) / 2 + 1) := by nlinarith
    have h2 : 0 ≤ m := by nlinarith
    have hfac : (m - (l : ℝ) / 2) * (m + (l : ℝ) / 2 + 1) = 0 := by linarith
    have hpos : 0 < m + (l : ℝ) / 2 + 1 := by positivity
    linarith [(mul_eq_zero.mp hfac).resolve_right hpos.ne']
  -- Compare with `quad (spinA C 2) w = quad (spinA D₁ 2) w + quad (spinA D₂ 2) w ≤ (k₁/2 + k₂/2) sqn w`
  have hadd_z : spinA C 2 = spinA D₁ 2 + spinA D₂ 2 := by
    unfold spinA; rw [Finset.sum_union hdisj]
  have hle1 := quad_spinA2_le D₁ k₁ w hw1
  have hle2 := quad_spinA2_le D₂ k₂ w hw2
  have hsum_le : m * sqn w ≤ ((k₁ : ℝ) / 2 + (k₂ : ℝ) / 2) * sqn w := by
    rw [← hquad_Sz, hadd_z, quad_add_op]; linarith
  have hl_le : (l : ℝ) ≤ (k₁ : ℝ) + (k₂ : ℝ) := by nlinarith [hm_eq, hsum_le, hsqn_pos]
  have hl_nat : l ≤ k₁ + k₂ := by exact_mod_cast hl_le
  omega

end SpinWeightHelpers

/-- Exact total-spin coupling bound for disjoint cells `D₁, D₂` in sectors `k₁/2` and `k₂/2`:
`⟨Ψ, (S_{D₁} · S_{D₂}) Ψ⟩ ≤ (k₁ / 2) * (k₂ / 2) * ‖Ψ‖²`. -/
theorem spinA_dot_spinA_le {D₁ D₂ : Finset V} (hdisj : Disjoint D₁ D₂)
    (k₁ k₂ : ℕ) (Ψ : Cfg V → ℂ)
    (h1 : spinProj D₁ k₁ *ᵥ Ψ = Ψ) (h2 : spinProj D₂ k₂ *ᵥ Ψ = Ψ) :
    quad (∑ a : Fin 3, spinA D₁ a * spinA D₂ a) Ψ ≤
      ((k₁ : ℝ) / 2) * ((k₂ : ℝ) / 2) * sqn Ψ := by
  set C := D₁ ∪ D₂
  -- `totSq C = totSq D₁ + totSq D₂ + 2 • ∑ a, spinA D₁ a * spinA D₂ a`
  have htot_union : totSq C = totSq D₁ + totSq D₂ + (2 : ℂ) • ∑ a : Fin 3, spinA D₁ a * spinA D₂ a := by
    unfold totSq
    have hsplit : ∀ a : Fin 3, spinA C a = spinA D₁ a + spinA D₂ a := fun a => by
      unfold spinA; rw [Finset.sum_union hdisj]
    simp_rw [hsplit]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hc := (spinA_commute_of_disjoint hdisj a a).eq
    calc (spinA D₁ a + spinA D₂ a) * (spinA D₁ a + spinA D₂ a)
        = spinA D₁ a * spinA D₁ a + spinA D₁ a * spinA D₂ a +
          spinA D₂ a * spinA D₁ a + spinA D₂ a * spinA D₂ a := by noncomm_ring
      _ = spinA D₁ a * spinA D₁ a + spinA D₂ a * spinA D₂ a + (2 : ℂ) • (spinA D₁ a * spinA D₂ a) := by
          rw [← hc]; module
  -- Bound `quad (totSq C) Ψ ≤ ((k₁ + k₂)/2) * ((k₁ + k₂)/2 + 1) * sqn Ψ` via resolution of identity
  have htotC_le : quad (totSq C) Ψ ≤
      (((k₁ + k₂ : ℕ) : ℝ) / 2 * (((k₁ + k₂ : ℕ) : ℝ) / 2 + 1)) * sqn Ψ := by
    have hres := (spinProj_facts C).2.2.2
    have htot_exp : totSq C = ∑ ν ∈ Finset.range (C.card / 2 + 1),
        ((((C.card - 2 * ν : ℕ) : ℝ) / 2 * (((C.card - 2 * ν : ℕ) : ℝ) / 2 + 1) : ℝ) : ℂ) •
          spinProj C (C.card - 2 * ν) := by
      calc totSq C = totSq C * 1 := (mul_one _).symm
        _ = totSq C * ∑ ν ∈ Finset.range (C.card / 2 + 1), spinProj C (C.card - 2 * ν) := by rw [hres]
        _ = ∑ ν ∈ Finset.range (C.card / 2 + 1), totSq C * spinProj C (C.card - 2 * ν) := by
            rw [Finset.mul_sum]
        _ = _ := Finset.sum_congr rfl fun ν _ => ((spinProj_facts C).1 _).2.2
    have hquad_sum : ∀ (S : Finset ℕ) (f : ℕ → Op V),
        quad (∑ ν ∈ S, f ν) Ψ = ∑ ν ∈ S, quad (f ν) Ψ := by
      intro S f
      unfold quad
      rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    have hproj_nn : ∀ l : ℕ, 0 ≤ quad (spinProj C l) Ψ := fun l => by
      have hfact := (spinProj_facts C).1 l
      calc 0 ≤ sqn (spinProj C l *ᵥ Ψ) := Finset.sum_nonneg fun _ _ => sq_nonneg _
        _ = quad (star (spinProj C l) * spinProj C l) Ψ := (quad_star_mul_self _ _).symm
        _ = quad (spinProj C l) Ψ := by rw [hfact.1.star_eq, hfact.2.1]
    have hproj_zero : ∀ l : ℕ, k₁ + k₂ < l → quad (spinProj C l) Ψ = 0 := by
      intro l hl
      have h0 : spinProj C l *ᵥ Ψ = 0 := by
        calc spinProj C l *ᵥ Ψ
            = spinProj C l *ᵥ (spinProj D₁ k₁ *ᵥ (spinProj D₂ k₂ *ᵥ Ψ)) := by rw [h2, h1]
          _ = (spinProj C l * spinProj D₁ k₁ * spinProj D₂ k₂) *ᵥ Ψ := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = 0 := by rw [spinProj_union_mul_eq_zero_of_gt hdisj hl, Matrix.zero_mulVec]
      unfold quad; rw [h0, dotProduct_zero, Complex.zero_re]
    rw [htot_exp, hquad_sum]
    calc ∑ ν ∈ Finset.range (C.card / 2 + 1),
            quad (((((C.card - 2 * ν : ℕ) : ℝ) / 2 * (((C.card - 2 * ν : ℕ) : ℝ) / 2 + 1) : ℝ) : ℂ) •
              spinProj C (C.card - 2 * ν)) Ψ
        = ∑ ν ∈ Finset.range (C.card / 2 + 1),
            (((C.card - 2 * ν : ℕ) : ℝ) / 2 * (((C.card - 2 * ν : ℕ) : ℝ) / 2 + 1)) *
              quad (spinProj C (C.card - 2 * ν)) Ψ :=
          Finset.sum_congr rfl fun ν _ => quad_smul_real _ _ _
      _ ≤ ∑ ν ∈ Finset.range (C.card / 2 + 1),
            (((k₁ + k₂ : ℕ) : ℝ) / 2 * (((k₁ + k₂ : ℕ) : ℝ) / 2 + 1)) *
              quad (spinProj C (C.card - 2 * ν)) Ψ := by
          refine Finset.sum_le_sum fun ν _ => ?_
          by_cases hgt : k₁ + k₂ < C.card - 2 * ν
          · rw [hproj_zero _ hgt, mul_zero, mul_zero]
          · have hle : ((C.card - 2 * ν : ℕ) : ℝ) ≤ ((k₁ + k₂ : ℕ) : ℝ) :=
              Nat.cast_le.mpr (Nat.le_of_not_lt hgt)
            refine mul_le_mul_of_nonneg_right ?_ (hproj_nn _)
            nlinarith [Nat.cast_nonneg (α := ℝ) (C.card - 2 * ν)]
      _ = (((k₁ + k₂ : ℕ) : ℝ) / 2 * (((k₁ + k₂ : ℕ) : ℝ) / 2 + 1)) *
            ∑ ν ∈ Finset.range (C.card / 2 + 1), quad (spinProj C (C.card - 2 * ν)) Ψ := by
          rw [← Finset.mul_sum]
      _ = (((k₁ + k₂ : ℕ) : ℝ) / 2 * (((k₁ + k₂ : ℕ) : ℝ) / 2 + 1)) * sqn Ψ := by
          rw [← hquad_sum, hres, quad_one_eq_sqn]
  have htot1 : quad (totSq D₁) Ψ = ((k₁ : ℝ) / 2 * ((k₁ : ℝ) / 2 + 1)) * sqn Ψ := by
    have hmul : totSq D₁ *ᵥ Ψ = ((((k₁ : ℝ) / 2 * ((k₁ : ℝ) / 2 + 1) : ℝ)) : ℂ) • Ψ := by
      rw [← h1, Matrix.mulVec_mulVec, ((spinProj_facts D₁).1 k₁).2.2, Matrix.smul_mulVec, h1]
    unfold quad
    rw [hmul, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hsq : (star Ψ ⬝ᵥ Ψ).re = sqn Ψ := by simpa [quad] using quad_one_eq_sqn Ψ
    rw [hsq]
  have htot2 : quad (totSq D₂) Ψ = ((k₂ : ℝ) / 2 * ((k₂ : ℝ) / 2 + 1)) * sqn Ψ := by
    have hmul : totSq D₂ *ᵥ Ψ = ((((k₂ : ℝ) / 2 * ((k₂ : ℝ) / 2 + 1) : ℝ)) : ℂ) • Ψ := by
      rw [← h2, Matrix.mulVec_mulVec, ((spinProj_facts D₂).1 k₂).2.2, Matrix.smul_mulVec, h2]
    unfold quad
    rw [hmul, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hsq : (star Ψ ⬝ᵥ Ψ).re = sqn Ψ := by simpa [quad] using quad_one_eq_sqn Ψ
    rw [hsq]
  have hquad_u : quad (totSq C) Ψ =
      quad (totSq D₁) Ψ + quad (totSq D₂) Ψ + 2 * quad (∑ a : Fin 3, spinA D₁ a * spinA D₂ a) Ψ := by
    rw [htot_union, quad_add_op, quad_add_op]
    have h2 : quad ((2 : ℂ) • ∑ a : Fin 3, spinA D₁ a * spinA D₂ a) Ψ =
        2 * quad (∑ a : Fin 3, spinA D₁ a * spinA D₂ a) Ψ := by
      simpa using quad_smul_real 2 (∑ a : Fin 3, spinA D₁ a * spinA D₂ a) Ψ
    rw [h2]
  rw [hquad_u, htot1, htot2] at htotC_le
  push_cast at htotC_le
  linarith

/-- Lower bound `-(k/2 + 1) ‖Ψ‖² ≤ ⟨Ψ, (σ_s · S_A) Ψ⟩` on the `k/2` sector of `A` (`s ∉ A`),
immediate from `HubbardDoping.Spin.spinProj_up`. -/
theorem sigma_dot_spinA_ge_neg (A : Finset V) (s : V) (hs : s ∉ A) (k : ℕ)
    (Ψ : Cfg V → ℂ) (hsec : spinProj A k *ᵥ Ψ = Ψ) :
    -(((k : ℝ) / 2 + 1) * sqn Ψ) ≤ quad (∑ a : Fin 3, siteOp s (sigma a) * spinA A a) Ψ := by
  have h2 : ∑ a : Fin 3, siteOp s (sigma a) * spinA A a = (2 : ℂ) • spinDot s A := by
    unfold spinDot
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hs1 : spinA {s} a = (1 / 2 : ℂ) • siteOp s (sigma a) := by
      unfold spinA; rw [Finset.sum_singleton]
      ext σ τ; simp only [siteOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hs1, Matrix.smul_mul, smul_smul]; norm_num
  -- `spinProj A k * spinProj (insert s A) (k + 1)` is a Hermitian projection, hence PSD
  have hcomm : Commute (spinProj A k) (spinProj (insert s A) (k + 1)) := by
    have ht : Commute (totSq A) (totSq (insert s A)) := by
      unfold totSq
      exact Commute.sum_right _ _ _ fun a _ =>
        (totSq_commute_of_subset (Finset.subset_insert s A) a).mul_right
          (totSq_commute_of_subset (Finset.subset_insert s A) a)
    exact spinProj_commute A k (spinProj (insert s A) (k + 1))
      (spinProj_commute (insert s A) (k + 1) (totSq A) ht.symm).symm
  have hnn : 0 ≤ quad (spinProj A k * spinProj (insert s A) (k + 1)) Ψ := by
    have hP := (spinProj_facts A).1 k
    have hQ := (spinProj_facts (insert s A)).1 (k + 1)
    have hM : star (spinProj A k * spinProj (insert s A) (k + 1)) *
        (spinProj A k * spinProj (insert s A) (k + 1)) =
        spinProj A k * spinProj (insert s A) (k + 1) := by
      rw [star_mul, hP.1.star_eq, hQ.1.star_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (spinProj A k),
        hP.2.1, ← Matrix.mul_assoc, hcomm.symm.eq, Matrix.mul_assoc, hQ.2.1]
    rw [← hM, quad_star_mul_self]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [spinProj_up A s hs k] at hnn
  have hmul : (spinProj A k * (((k : ℂ) / 2 + 1) • (1 : Op V) + (2 : ℂ) • spinDot s A)) *ᵥ Ψ =
      spinProj A k *ᵥ ((((k : ℝ) / 2 + 1 : ℝ) : ℂ) • Ψ +
        ((∑ a : Fin 3, siteOp s (sigma a) * spinA A a) *ᵥ Ψ)) := by
    rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h2]
    push_cast; rfl
  have hquad_eq : quad ((1 / ((k : ℂ) + 1)) •
      (spinProj A k * (((k : ℂ) / 2 + 1) • (1 : Op V) + (2 : ℂ) • spinDot s A))) Ψ =
      (1 / ((k : ℝ) + 1)) * (((k : ℝ) / 2 + 1) * sqn Ψ +
        quad (∑ a : Fin 3, siteOp s (sigma a) * spinA A a) Ψ) := by
    have hreal : (1 / ((k : ℂ) + 1)) = ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [hreal, quad_smul_real]
    congr 1
    unfold quad
    rw [hmul, Matrix.dotProduct_mulVec]
    have hPstar : star Ψ ᵥ* spinProj A k = star Ψ := by
      have hsa := ((spinProj_facts A).1 k).1.star_eq
      ext σ
      have := congrFun (congrArg star hsec) σ
      simp only [Pi.star_apply, Matrix.vecMul, Matrix.mulVec, dotProduct] at this ⊢
      rw [← this, star_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hent : star (spinProj A k σ τ) = spinProj A k τ σ := by
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using
          congrFun (congrFun hsa τ) σ
      rw [star_mul', hent, mul_comm]
    rw [hPstar, dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hsq : (star Ψ ⬝ᵥ Ψ).re = sqn Ψ := by simpa [quad] using quad_one_eq_sqn Ψ
    rw [hsq]
  rw [hquad_eq] at hnn
  have hden : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hpos := (mul_nonneg_iff_of_pos_left (one_div_pos.mpr hden)).mp hnn
  linarith

/-- **Spin-operator bound used in Lemma 5.4 (`h:lem:hop`)**, for a fixed state `Ψ`, without labels:
for pairwise disjoint cells `cells : ι → Finset V` not containing `s`, probability weights `w`,
and a spin state `Ψ` in simultaneous total-spin sectors `k i = |cells i| - 2 ν i`,
letting `j i = k i / 2`, `e i = 1 / (j i + 1)`, and `w_bad = ∑_{i ∉ G} w i`:
`(1/2)((1 + ∑ w_i²) ‖Ψ‖² + ∑_{i ≠ i'} w_i w_{i'} e_i e_{i'} ⟨S_i · S_{i'}⟩) - ∑ w_i e_i ⟨σ_s · S_i⟩`
`≤ ((1/2) (∑ w_i e_i)² + ∑ w_i² e_i + 2 w_bad) ‖Ψ‖² + 2 ∑_{i ∈ G} w_i e_i ∑_{p ∈ cells i} pairE s p Ψ`. -/
theorem lemma_5_4_sector_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cells : ι → Finset V) (s : V)
    (hdisj : Pairwise fun i i' => Disjoint (cells i) (cells i'))
    (hs : ∀ i, s ∉ cells i)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (ν : ι → ℕ) (hν : ∀ i, 2 * ν i ≤ (cells i).card)
    (G : Finset ι)
    (Ψ : Cfg V → ℂ)
    (hsec : ∀ i, spinProj (cells i) ((cells i).card - 2 * ν i) *ᵥ Ψ = Ψ) :
    let j : ι → ℝ := fun i => (((cells i).card - 2 * ν i : ℕ) : ℝ) / 2
    let e : ι → ℝ := fun i => 1 / (j i + 1)
    let w_bad : ℝ := ∑ i ∈ Finset.univ \ G, w i
    (1 / 2 : ℝ) * ((1 + ∑ i, (w i) ^ 2) * sqn Ψ +
        ∑ i, ∑ i' ∈ Finset.univ.erase i,
          w i * w i' * e i * e i' * quad (∑ a : Fin 3, spinA (cells i) a * spinA (cells i') a) Ψ) -
      ∑ i, w i * e i * quad (∑ a : Fin 3, siteOp s (sigma a) * spinA (cells i) a) Ψ ≤
    ((1 / 2 : ℝ) * (∑ i, w i * e i) ^ 2 + (∑ i, (w i) ^ 2 * e i) + 2 * w_bad) * sqn Ψ +
      2 * ∑ i ∈ G, w i * e i * ∑ p ∈ cells i, pairE s p Ψ := by
  intro j e w_bad
  have hj_nn : ∀ i, 0 ≤ j i := fun i => by dsimp only [j]; positivity
  have he_pos : ∀ i, 0 < e i := fun i => by dsimp only [e]; have := hj_nn i; positivity
  have hje : ∀ i, j i * e i = 1 - e i := fun i => by
    dsimp only [e]
    have hden : j i + 1 ≠ 0 := by linarith [hj_nn i]
    field_simp [hden]; ring
  -- 1. Bound off-diagonal spin-spin sum via `spinA_dot_spinA_le`
  have hpair_le : ∑ i, ∑ i' ∈ Finset.univ.erase i,
        w i * w i' * e i * e i' * quad (∑ a : Fin 3, spinA (cells i) a * spinA (cells i') a) Ψ ≤
      (∑ i, ∑ i' ∈ Finset.univ.erase i, w i * w i' * (1 - e i) * (1 - e i')) * sqn Ψ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i' hi' => ?_
    have hne : i ≠ i' := (Finset.mem_erase.mp hi').1.symm
    have hdot := spinA_dot_spinA_le (hdisj hne) ((cells i).card - 2 * ν i)
      ((cells i').card - 2 * ν i') Ψ (hsec i) (hsec i')
    have hm := mul_le_mul_of_nonneg_left hdot
      (mul_nonneg (mul_nonneg (mul_nonneg (hw i) (hw i')) (he_pos i).le) (he_pos i').le)
    refine hm.trans (le_of_eq ?_)
    have h1 := hje i; have h2 := hje i'
    dsimp only [j] at h1 h2
    calc w i * w i' * e i * e i' *
            (((((cells i).card - 2 * ν i : ℕ) : ℝ) / 2) *
              ((((cells i').card - 2 * ν i' : ℕ) : ℝ) / 2) * sqn Ψ)
        = w i * w i' * (((((cells i).card - 2 * ν i : ℕ) : ℝ) / 2) * e i) *
            (((((cells i').card - 2 * ν i' : ℕ) : ℝ) / 2) * e i') * sqn Ψ := by ring
      _ = w i * w i' * (1 - e i) * (1 - e i') * sqn Ψ := by rw [h1, h2]
  have hpair_id : ∑ i, ∑ i' ∈ Finset.univ.erase i, w i * w i' * (1 - e i) * (1 - e i') =
      (1 - ∑ i, w i * e i) ^ 2 - ∑ i, (w i) ^ 2 * (1 - e i) ^ 2 := by
    have hsum1 : ∑ i, w i * (1 - e i) = 1 - ∑ i, w i * e i := by
      have : ∑ i, w i * (1 - e i) = ∑ i, w i - ∑ i, w i * e i := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hw1]
    have hfull : (∑ i, w i * (1 - e i)) ^ 2 =
        (∑ i, (w i) ^ 2 * (1 - e i) ^ 2) +
        ∑ i, ∑ i' ∈ Finset.univ.erase i, w i * w i' * (1 - e i) * (1 - e i') := by
      rw [sq, Finset.sum_mul]
      have h1 : ∀ i, w i * (1 - e i) * ∑ i', w i' * (1 - e i') =
          (w i) ^ 2 * (1 - e i) ^ 2 +
          ∑ i' ∈ Finset.univ.erase i, w i * w i' * (1 - e i) * (1 - e i') := fun i => by
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun i' _ => by ring
      simp_rw [h1, Finset.sum_add_distrib]
    rw [hsum1] at hfull
    linarith
  -- 2. Lower bound `∑ w_i e_i ⟨σ_s · S_i⟩` on `G` and `univ \ G`
  have hgood_lb : ∀ i ∈ G,
      (1 - e i) * sqn Ψ - 2 * e i * ∑ p ∈ cells i, pairE s p Ψ ≤
        e i * quad (∑ a : Fin 3, siteOp s (sigma a) * spinA (cells i) a) Ψ := by
    intro i _
    have heq := sigma_dot_spinA_eq (cells i) s (hs i)
    have hquad_pair : quad (∑ a : Fin 3, siteOp s (sigma a) * spinA (cells i) a) Ψ =
        ((cells i).card : ℝ) / 2 * sqn Ψ - 2 * ∑ p ∈ cells i, pairE s p Ψ := by
      rw [heq, quad_sub_op]
      have h1 : quad ((((cells i).card : ℂ) / 2) • (1 : Op V)) Ψ = ((cells i).card : ℝ) / 2 * sqn Ψ := by
        have hcast : (((cells i).card : ℂ) / 2) = (((((cells i).card : ℝ) / 2 : ℝ)) : ℂ) := by
          push_cast; rfl
        rw [hcast, quad_smul_real (((cells i).card : ℝ) / 2), quad_one_eq_sqn]
      have h2 : quad ((2 : ℂ) • ∑ p ∈ cells i, pairOp s p) Ψ = 2 * ∑ p ∈ cells i, pairE s p Ψ := by
        have hcast : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
        rw [hcast, quad_smul_real]
        congr 1
        unfold quad
        rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hne : s ≠ p := fun h => hs i (h ▸ hp)
        exact (pairOp_proj hne).2.2 Ψ
      rw [h1, h2]
    have hcard_ge : j i ≤ ((cells i).card : ℝ) / 2 := by
      dsimp only [j]
      have hle : (cells i).card - 2 * ν i ≤ (cells i).card := Nat.sub_le _ _
      have : (((cells i).card - 2 * ν i : ℕ) : ℝ) ≤ ((cells i).card : ℝ) := Nat.cast_le.mpr hle
      linarith
    have hsqn_nn : 0 ≤ sqn Ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hquad_pair]
    have hm := mul_le_mul_of_nonneg_left
      (show j i * sqn Ψ - 2 * ∑ p ∈ cells i, pairE s p Ψ ≤
        ((cells i).card : ℝ) / 2 * sqn Ψ - 2 * ∑ p ∈ cells i, pairE s p Ψ by
        nlinarith) (he_pos i).le
    have hid : e i * (j i * sqn Ψ - 2 * ∑ p ∈ cells i, pairE s p Ψ) =
        (1 - e i) * sqn Ψ - 2 * e i * ∑ p ∈ cells i, pairE s p Ψ := by
      have hji := hje i
      calc e i * (j i * sqn Ψ - 2 * ∑ p ∈ cells i, pairE s p Ψ)
          = (j i * e i) * sqn Ψ - 2 * e i * ∑ p ∈ cells i, pairE s p Ψ := by ring
        _ = (1 - e i) * sqn Ψ - 2 * e i * ∑ p ∈ cells i, pairE s p Ψ := by rw [hji]
    linarith [hm, hid]
  have hbad_lb : ∀ i,
      ((1 - e i) - 2) * sqn Ψ ≤
        e i * quad (∑ a : Fin 3, siteOp s (sigma a) * spinA (cells i) a) Ψ := by
    intro i
    have hneg := sigma_dot_spinA_ge_neg (cells i) s (hs i) ((cells i).card - 2 * ν i) Ψ (hsec i)
    have hsqn_nn : 0 ≤ sqn Ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hm := mul_le_mul_of_nonneg_left hneg (he_pos i).le
    have hcan : e i * ((((cells i).card - 2 * ν i : ℕ) : ℝ) / 2 + 1) = 1 := by
      dsimp only [e, j]
      have hden : (((cells i).card - 2 * ν i : ℕ) : ℝ) / 2 + 1 ≠ 0 := by positivity
      field_simp [hden]
    have h1 : -sqn Ψ ≤ e i * quad (∑ a : Fin 3, siteOp s (sigma a) * spinA (cells i) a) Ψ := by
      have : e i * -(((((cells i).card - 2 * ν i : ℕ) : ℝ) / 2 + 1) * sqn Ψ) = -sqn Ψ := by
        calc e i * -(((((cells i).card - 2 * ν i : ℕ) : ℝ) / 2 + 1) * sqn Ψ)
            = -(e i * ((((cells i).card - 2 * ν i : ℕ) : ℝ) / 2 + 1) * sqn Ψ) := by ring
          _ = -(1 * sqn Ψ) := by rw [hcan]
          _ = -sqn Ψ := by ring
      linarith [hm, this]
    have he_le1 : e i ≤ 1 := by
      dsimp only [e]
      rw [div_le_one (by linarith [hj_nn i])]
      linarith [hj_nn i]
    nlinarith [he_pos i, hsqn_nn]
  -- Sum over `G` and `univ \ G`
  have hlin_lb : (1 - ∑ i, w i * e i - 2 * w_bad) * sqn Ψ -
      2 * ∑ i ∈ G, w i * e i * ∑ p ∈ cells i, pairE s p Ψ ≤
      ∑ i, w i * e i * quad (∑ a : Fin 3, siteOp s (sigma a) * spinA (cells i) a) Ψ := by
    have hsplit : ∑ i : ι, w i * e i * quad (∑ a : Fin 3, siteOp s (sigma a) * spinA (cells i) a) Ψ =
        (∑ i ∈ G, w i * (e i * quad (∑ a : Fin 3, siteOp s (sigma a) * spinA (cells i) a) Ψ)) +
        (∑ i ∈ Finset.univ \ G, w i * (e i * quad (∑ a : Fin 3, siteOp s (sigma a) * spinA (cells i) a) Ψ)) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ G)]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    have hG_sum : ∑ i ∈ G, w i * ((1 - e i) * sqn Ψ - 2 * e i * ∑ p ∈ cells i, pairE s p Ψ) ≤
        ∑ i ∈ G, w i * (e i * quad (∑ a : Fin 3, siteOp s (sigma a) * spinA (cells i) a) Ψ) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hgood_lb i hi) (hw i)
    have hB_sum : ∑ i ∈ Finset.univ \ G, w i * (((1 - e i) - 2) * sqn Ψ) ≤
        ∑ i ∈ Finset.univ \ G, w i * (e i * quad (∑ a : Fin 3, siteOp s (sigma a) * spinA (cells i) a) Ψ) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbad_lb i) (hw i)
    have hG_rew : ∑ i ∈ G, w i * ((1 - e i) * sqn Ψ - 2 * e i * ∑ p ∈ cells i, pairE s p Ψ) =
        (∑ i ∈ G, w i * (1 - e i)) * sqn Ψ - 2 * ∑ i ∈ G, w i * e i * ∑ p ∈ cells i, pairE s p Ψ := by
      have hsub : ∑ i ∈ G, w i * ((1 - e i) * sqn Ψ - 2 * e i * ∑ p ∈ cells i, pairE s p Ψ) =
          ∑ i ∈ G, ((w i * (1 - e i)) * sqn Ψ - 2 * (w i * e i * ∑ p ∈ cells i, pairE s p Ψ)) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [hsub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hB_rew : ∑ i ∈ Finset.univ \ G, w i * (((1 - e i) - 2) * sqn Ψ) =
        (∑ i ∈ Finset.univ \ G, w i * (1 - e i)) * sqn Ψ - 2 * w_bad * sqn Ψ := by
      dsimp only [w_bad]
      have : ∑ i ∈ Finset.univ \ G, w i * (((1 - e i) - 2) * sqn Ψ) =
          ∑ i ∈ Finset.univ \ G, (w i * (1 - e i) * sqn Ψ - 2 * (w i * sqn Ψ)) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [this, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have htot_w : (∑ i ∈ G, w i * (1 - e i)) + (∑ i ∈ Finset.univ \ G, w i * (1 - e i)) =
        1 - ∑ i, w i * e i := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ G)]
      have : ∑ i, w i * (1 - e i) = ∑ i, w i - ∑ i, w i * e i := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hw1]
    rw [hG_rew] at hG_sum
    rw [hB_rew] at hB_sum
    linarith [hG_sum, hB_sum, show ((∑ i ∈ G, w i * (1 - e i)) + (∑ i ∈ Finset.univ \ G, w i * (1 - e i))) * sqn Ψ =
      (1 - ∑ i, w i * e i) * sqn Ψ by rw [htot_w]]
  -- 3. Combine with exact first-order `e_i` cancellation
  have hsq_id : (∑ i, (w i) ^ 2) - (∑ i, (w i) ^ 2 * (1 - e i) ^ 2) =
      2 * (∑ i, (w i) ^ 2 * e i) - ∑ i, (w i) ^ 2 * (e i) ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have he_sq_nn : 0 ≤ ∑ i, (w i) ^ 2 * (e i) ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  have hsqn_nn : 0 ≤ sqn Ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcancel_ineq :
      ((1 / 2 : ℝ) * (1 + ∑ i, (w i) ^ 2 + ((1 - ∑ i, w i * e i) ^ 2 - ∑ i, (w i) ^ 2 * (1 - e i) ^ 2)) -
        (1 - ∑ i, w i * e i)) * sqn Ψ ≤
      ((1 / 2 : ℝ) * (∑ i, w i * e i) ^ 2 + ∑ i, (w i) ^ 2 * e i) * sqn Ψ := by
    refine mul_le_mul_of_nonneg_right ?_ hsqn_nn
    linarith [hsq_id, he_sq_nn]
  rw [hpair_id] at hpair_le
  linarith [hpair_le, hlin_lb, hcancel_ineq]

end SquareTJ.SurfaceHop
