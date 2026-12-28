-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardPlane.Limit.Defs
public import HubbardFerro.Defs
import Mathlib

/-!
# Proposition 7.2 (`prop:reduction2`), Step 2: pointwise inequalities for the cut-offs

Proved here, for real numbers and vectors in `ℂ²`, without further hypotheses:
1. `young_four_thirds`: the second inequality in `(7.5)`, that is
   `C r (φ^{4/3} + r²) ≤ δ' φ² + (C³ / δ'² + C) r³`.
2. `cutQ2_branch_lower`: the lower bound for one summand of the form `bar{\mathcal Q}` of `φ F`, for a
   pair of points below the threshold and any `α ≥ 0`. It keeps the term
   `(1/2)(φ_y² - φ_x²)(‖F_y‖² - ‖F_x‖²)` and the term `(1/4)(φ_y² - φ_x²)(A₁ - A₂)`.
3. `partition_unity_form_identity`: the identity of Step 4 for a partition of unity
   `∑_j χ_j² = 1` and a Hermitian form on `ℂ²`.

Missing from `(7.7)`: the sum over the pairs, the summation by parts and the mean over the surfaces.
They are in `SquareTJ.OutsideCut2D`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CutQ2

open HubbardPlane HubbardFerro
open scoped BigOperators Matrix ComplexConjugate

/-- Squared Euclidean norm of a `ℂ²` spinor. -/
def sq2 (v : Fin 2 → ℂ) : ℝ := ∑ i : Fin 2, ‖v i‖ ^ 2

/-- The second inequality in `(7.5)`: for `φ ≥ 0`, `r ≥ 0`, `C ≥ 0`, `δ' > 0`,
`C * r * (φ ^ (4/3) + r²) ≤ δ' * φ² + (C ^ 3 / δ' ^ 2 + C) * r³`. -/
theorem young_four_thirds {φ r C δ' : ℝ} (hφ : 0 ≤ φ) (hr : 0 ≤ r) (hC : 0 ≤ C) (hδ : 0 < δ') :
    C * r * (φ ^ ((4 : ℝ) / 3) + r ^ 2) ≤ δ' * φ ^ 2 + (C ^ 3 / δ' ^ 2 + C) * r ^ 3 := by
  have hterm2 : C * r * r ^ 2 = C * r ^ 3 := by ring
  have hterm1 : C * r * φ ^ ((4 : ℝ) / 3) ≤ δ' * φ ^ 2 + (C ^ 3 / δ' ^ 2) * r ^ 3 := by
    -- Cube both sides of AM-GM: a^(2/3) b^(1/3) ≤ (2/3) a + (1/3) b ≤ a + b
    let x : ℝ := (δ' * φ ^ 2) ^ ((1 : ℝ) / 3)
    let y : ℝ := ((C ^ 3 / δ' ^ 2) * r ^ 3) ^ ((1 : ℝ) / 3)
    have hx_nn : 0 ≤ x := Real.rpow_nonneg (by positivity) _
    have hy_nn : 0 ≤ y := Real.rpow_nonneg (by positivity) _
    have hx3 : x ^ 3 = δ' * φ ^ 2 := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hy3 : y ^ 3 = (C ^ 3 / δ' ^ 2) * r ^ 3 := by
      dsimp only [y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hamgm : 3 * (x ^ 2 * y) ≤ 2 * x ^ 3 + y ^ 3 := by
      have h1 : 0 ≤ (x - y) ^ 2 * (2 * x + y) := by positivity
      linarith
    have hprod : x ^ 2 * y = C * r * φ ^ ((4 : ℝ) / 3) := by
      have hprod3 : (x ^ 2 * y) ^ 3 = (C * r * φ ^ ((4 : ℝ) / 3)) ^ 3 := by
        calc (x ^ 2 * y) ^ 3 = (x ^ 3) ^ 2 * y ^ 3 := by ring
          _ = (δ' * φ ^ 2) ^ 2 * ((C ^ 3 / δ' ^ 2) * r ^ 3) := by rw [hx3, hy3]
          _ = C ^ 3 * r ^ 3 * φ ^ 4 := by field_simp [hδ.ne']
          _ = (C * r) ^ 3 * (φ ^ ((4 : ℝ) / 3)) ^ 3 := by
              have hφ4 : (φ ^ ((4 : ℝ) / 3)) ^ 3 = φ ^ 4 := by
                rw [← Real.rpow_natCast (φ ^ ((4 : ℝ) / 3)) 3, ← Real.rpow_mul hφ]
                norm_num
              rw [hφ4]; ring
          _ = (C * r * φ ^ ((4 : ℝ) / 3)) ^ 3 := by ring
      have hl_nn : 0 ≤ x ^ 2 * y := by positivity
      have hr_nn : 0 ≤ C * r * φ ^ ((4 : ℝ) / 3) :=
        mul_nonneg (mul_nonneg hC hr) (Real.rpow_nonneg hφ _)
      have hfac : (x ^ 2 * y - C * r * φ ^ ((4 : ℝ) / 3)) *
          ((x ^ 2 * y) ^ 2 + (x ^ 2 * y) * (C * r * φ ^ ((4 : ℝ) / 3)) +
            (C * r * φ ^ ((4 : ℝ) / 3)) ^ 2) = 0 := by linarith [hprod3]
      by_contra hne
      have hpos : 0 < (x ^ 2 * y) ^ 2 + (x ^ 2 * y) * (C * r * φ ^ ((4 : ℝ) / 3)) +
          (C * r * φ ^ ((4 : ℝ) / 3)) ^ 2 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · nlinarith [sq_pos_of_pos (lt_of_le_of_lt hl_nn hlt)]
        · nlinarith [sq_pos_of_pos (lt_of_le_of_lt hr_nn hgt)]
      exact sub_ne_zero.mpr hne ((mul_eq_zero.mp hfac).resolve_right hpos.ne')
    rw [← hprod]
    nlinarith [hx3, hy3, show 0 ≤ x ^ 3 by positivity, show 0 ≤ y ^ 3 by positivity]
  linarith

/-- Core scalar-vector identity in Section 7.3:
`sq2 (φ_y • v₁ - φ_x • v₂) = φ_x * φ_y * sq2 (v₁ - v₂) + (1/2) (φ_y² - φ_x²) (sq2 v₁ - sq2 v₂) + (1/2) (φ_x - φ_y)² (sq2 v₁ + sq2 v₂)`. -/
theorem sq2_weighted_diff_identity (φx φy : ℝ) (v₁ v₂ : Fin 2 → ℂ) :
    sq2 ((φy : ℂ) • v₁ - (φx : ℂ) • v₂) =
      φx * φy * sq2 (v₁ - v₂) +
      (1 / 2 : ℝ) * (φy ^ 2 - φx ^ 2) * (sq2 v₁ - sq2 v₂) +
      (1 / 2 : ℝ) * (φx - φy) ^ 2 * (sq2 v₁ + sq2 v₂) := by
  have h1d : ∀ a b : ℂ,
      ‖(φy : ℂ) * a - (φx : ℂ) * b‖ ^ 2 =
        φx * φy * ‖a - b‖ ^ 2 +
        (1 / 2 : ℝ) * (φy ^ 2 - φx ^ 2) * (‖a‖ ^ 2 - ‖b‖ ^ 2) +
        (1 / 2 : ℝ) * (φx - φy) ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    intro a b
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp only [sq2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  linarith [h1d (v₁ 0) (v₂ 0), h1d (v₁ 1) (v₂ 1)]

/-- Corollary of `sq2_weighted_diff_identity`: for `φx, φy ≥ 0` and `prob ≤ min (φx²) (φy²)`,
`sq2 (φ_y • v₁ - φ_x • v₂) ≥ prob * sq2 (v₁ - v₂) + (1/2) (φ_y² - φ_x²) (sq2 v₁ - sq2 v₂)`. -/
theorem sq2_weighted_diff_ge {φx φy prob : ℝ} (hx : 0 ≤ φx) (hy : 0 ≤ φy)
    (hp : prob ≤ min (φx ^ 2) (φy ^ 2)) (v₁ v₂ : Fin 2 → ℂ) :
    prob * sq2 (v₁ - v₂) + (1 / 2 : ℝ) * (φy ^ 2 - φx ^ 2) * (sq2 v₁ - sq2 v₂) ≤
      sq2 ((φy : ℂ) • v₁ - (φx : ℂ) • v₂) := by
  rw [sq2_weighted_diff_identity]
  have hprob_le : prob ≤ φx * φy := by
    have h1 : prob ≤ φx ^ 2 := hp.trans (min_le_left _ _)
    have h2 : prob ≤ φy ^ 2 := hp.trans (min_le_right _ _)
    rcases le_total φx φy with hxy | hyx
    · exact h1.trans (by nlinarith)
    · exact h2.trans (by nlinarith)
  have hterm1 : prob * sq2 (v₁ - v₂) ≤ φx * φy * sq2 (v₁ - v₂) :=
    mul_le_mul_of_nonneg_right hprob_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hterm3 : 0 ≤ (1 / 2 : ℝ) * (φx - φy) ^ 2 * (sq2 v₁ + sq2 v₂) :=
    mul_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  linarith

/-- Orthogonality split for a Hermitian idempotent `P : Matrix (Fin 2) (Fin 2) ℂ`:
`sq2 v = sq2 (P *ᵥ v) + sq2 ((1 - P) *ᵥ v)`. -/
lemma sq2_split_proj {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hsa : P.conjTranspose = P) (hid : P * P = P) (v : Fin 2 → ℂ) :
    sq2 v = sq2 (P *ᵥ v) + sq2 ((1 - P) *ᵥ v) := by
  have hsq_dot : ∀ u : Fin 2 → ℂ, sq2 u = (star u ⬝ᵥ u).re := fun u => by
    simp only [sq2, dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have horth : star (P *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v) = 0 := by
    have h1 : star (P *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v) = star v ⬝ᵥ (P.conjTranspose * (1 - P)) *ᵥ v := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, Fin.sum_univ_two, star_add, star_mul']
      ring
    rw [h1, hsa, mul_sub, mul_one, hid, sub_self, Matrix.zero_mulVec, dotProduct_zero]
  have horth2 : star ((1 - P) *ᵥ v) ⬝ᵥ (P *ᵥ v) = 0 := by
    have := congrArg star horth
    simpa [dotProduct, mul_comm] using this
  have hsum : v = P *ᵥ v + (1 - P) *ᵥ v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  rw [hsq_dot v, hsq_dot (P *ᵥ v), hsq_dot ((1 - P) *ᵥ v)]
  conv_lhs => rw [hsum]
  rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, horth, horth2]
  simp

/-- **Exact `(7.7)` summand lower bound for the `‖P'_x - P'_y‖ ≤ δ₁` branch**:
for vectors `Fx, Fy : Fin 2 → ℂ` carried by Hermitian projections `Px, Py` (`Px *ᵥ Fx = Fx`,
`Py *ᵥ Fy = Fy`), `0 < α < 1`, `φx, φy ≥ 0`, and `prob ≤ min (φx²) (φy²)`:
the weighted `(7.1)` summand of `(φx • Fx, φy • Fy)` is at least `prob` times the unweighted
`(7.1)` summand of `(Fx, Fy)` plus the summation-by-parts term and `(1/4)(φy² - φx²)(A₁ - A₂)`,
where `A₁ = sq2 ((1 - Py) *ᵥ Fx)` and `A₂ = sq2 ((1 - Px) *ᵥ Fy)`. -/
theorem cutQ2_branch_lower {α φx φy prob : ℝ} (hα : 0 ≤ α) (hx : 0 ≤ φx) (hy : 0 ≤ φy)
    (hp : prob ≤ min (φx ^ 2) (φy ^ 2))
    {Px Py : Matrix (Fin 2) (Fin 2) ℂ}
    (hPxs : Px.conjTranspose = Px) (hPxi : Px * Px = Px)
    (hPys : Py.conjTranspose = Py) (hPyi : Py * Py = Py)
    (Fx Fy : Fin 2 → ℂ) (hcx : Px *ᵥ Fx = Fx) (hcy : Py *ᵥ Fy = Fy) :
    let Δ := Fy - Fx
    let Δφ := (φy : ℂ) • Fy - (φx : ℂ) • Fx
    let S := (1 / 2 : ℝ) * (sq2 (Px *ᵥ Δ) + sq2 (Py *ᵥ Δ)) +
      (α / 2) * (sq2 ((1 - Px) *ᵥ Δ) + sq2 ((1 - Py) *ᵥ Δ))
    let Sφ := (1 / 2 : ℝ) * (sq2 (Px *ᵥ Δφ) + sq2 (Py *ᵥ Δφ)) +
      (α / 2) * (sq2 ((1 - Px) *ᵥ Δφ) + sq2 ((1 - Py) *ᵥ Δφ))
    let A₁ := sq2 ((1 - Py) *ᵥ Fx)
    let A₂ := sq2 ((1 - Px) *ᵥ Fy)
    prob * S +
      (1 / 2 : ℝ) * (φy ^ 2 - φx ^ 2) * (sq2 Fy - sq2 Fx) +
      (1 / 4 : ℝ) * (φy ^ 2 - φx ^ 2) * (A₁ - A₂) ≤ Sφ := by
  intro Δ Δφ S Sφ A₁ A₂
  -- Rewrite each projected difference using `Px *ᵥ Fx = Fx` and `Py *ᵥ Fy = Fy`
  have h1x : Px *ᵥ Δ = Px *ᵥ Fy - Fx := by
    dsimp only [Δ]; rw [Matrix.mulVec_sub, hcx]
  have h1y : Py *ᵥ Δ = Fy - Py *ᵥ Fx := by
    dsimp only [Δ]; rw [Matrix.mulVec_sub, hcy]
  have h1xφ : Px *ᵥ Δφ = (φy : ℂ) • (Px *ᵥ Fy) - (φx : ℂ) • Fx := by
    dsimp only [Δφ]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hcx]
  have h1yφ : Py *ᵥ Δφ = (φy : ℂ) • Fy - (φx : ℂ) • (Py *ᵥ Fx) := by
    dsimp only [Δφ]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hcy]
  have h2x : (1 - Px) *ᵥ Δ = (1 - Px) *ᵥ Fy := by
    have h0 : (1 - Px) *ᵥ Fx = 0 := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hcx, sub_self]
    dsimp only [Δ]; rw [Matrix.mulVec_sub, h0, sub_zero]
  have h2y : (1 - Py) *ᵥ Δ = -((1 - Py) *ᵥ Fx) := by
    have h0 : (1 - Py) *ᵥ Fy = 0 := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hcy, sub_self]
    dsimp only [Δ]; rw [Matrix.mulVec_sub, h0, zero_sub]
  have h2xφ : (1 - Px) *ᵥ Δφ = (φy : ℂ) • ((1 - Px) *ᵥ Fy) := by
    have h0 : (1 - Px) *ᵥ Fx = 0 := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hcx, sub_self]
    dsimp only [Δφ]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, h0, smul_zero, sub_zero]
  have h2yφ : (1 - Py) *ᵥ Δφ = -((φx : ℂ) • ((1 - Py) *ᵥ Fx)) := by
    have h0 : (1 - Py) *ᵥ Fy = 0 := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hcy, sub_self]
    dsimp only [Δφ]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, h0, smul_zero, zero_sub]
  -- Apply `sq2_weighted_diff_ge` to the two `P` terms
  have hb1 : prob * sq2 (Px *ᵥ Δ) +
      (1 / 2 : ℝ) * (φy ^ 2 - φx ^ 2) * (sq2 (Px *ᵥ Fy) - sq2 Fx) ≤ sq2 (Px *ᵥ Δφ) := by
    rw [h1x, h1xφ]
    exact sq2_weighted_diff_ge hx hy hp (Px *ᵥ Fy) Fx
  have hb2 : prob * sq2 (Py *ᵥ Δ) +
      (1 / 2 : ℝ) * (φy ^ 2 - φx ^ 2) * (sq2 Fy - sq2 (Py *ᵥ Fx)) ≤ sq2 (Py *ᵥ Δφ) := by
    rw [h1y, h1yφ]
    exact sq2_weighted_diff_ge hx hy hp Fy (Py *ᵥ Fx)
  -- Orthogonal decompositions give `sq2 (Px *ᵥ Fy) = sq2 Fy - A₂` and `sq2 (Py *ᵥ Fx) = sq2 Fx - A₁`
  have hsp_x : sq2 (Px *ᵥ Fy) = sq2 Fy - A₂ := by
    have := sq2_split_proj hPxs hPxi Fy; dsimp only [A₂]; linarith
  have hsp_y : sq2 (Py *ᵥ Fx) = sq2 Fx - A₁ := by
    have := sq2_split_proj hPys hPyi Fx; dsimp only [A₁]; linarith
  -- Bound the `(1 - P)` terms using `prob ≤ φx²` and `prob ≤ φy²`
  have hneg_sq2 : ∀ u : Fin 2 → ℂ, sq2 (-u) = sq2 u := fun u => by simp [sq2]
  have hsmul_sq2 : ∀ (r : ℝ) (u : Fin 2 → ℂ), sq2 ((r : ℂ) • u) = r ^ 2 * sq2 u := fun r u => by
    simp only [sq2, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]
  have hA2_eq : sq2 ((1 - Px) *ᵥ Δ) = A₂ := by rw [h2x]
  have hA1_eq : sq2 ((1 - Py) *ᵥ Δ) = A₁ := by rw [h2y, hneg_sq2]
  have hA2φ_eq : sq2 ((1 - Px) *ᵥ Δφ) = φy ^ 2 * A₂ := by rw [h2xφ, hsmul_sq2]
  have hA1φ_eq : sq2 ((1 - Py) *ᵥ Δφ) = φx ^ 2 * A₁ := by rw [h2yφ, hneg_sq2, hsmul_sq2]
  have hA1_nn : 0 ≤ A₁ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA2_nn : 0 ≤ A₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp_x : prob ≤ φx ^ 2 := hp.trans (min_le_left _ _)
  have hp_y : prob ≤ φy ^ 2 := hp.trans (min_le_right _ _)
  have htail : prob * (A₂ + A₁) ≤ φy ^ 2 * A₂ + φx ^ 2 * A₁ := by
    nlinarith
  have htail_α : (α / 2) * (prob * (A₂ + A₁)) ≤ (α / 2) * (φy ^ 2 * A₂ + φx ^ 2 * A₁) :=
    mul_le_mul_of_nonneg_left htail (by positivity)
  rw [hsp_x] at hb1
  rw [hsp_y] at hb2
  dsimp only [S, Sφ]
  rw [hA2_eq, hA1_eq, hA2φ_eq, hA1φ_eq]
  linarith

/-- **Step 4 Partition-of-Unity Identity for Hermitian quadratic forms**:
if `∑ j, (χ j x)² = 1` and `∑ j, (χ j y)² = 1`, and `A` is Hermitian (`Aᴴ = A`), then
`∑ j, Re ⟨χ_j(y) v₁ - χ_j(x) v₂, A (χ_j(y) v₁ - χ_j(x) v₂)⟩ = Re ⟨v₁ - v₂, A (v₁ - v₂)⟩ + (∑ j, (χ_j(x) - χ_j(y))²) * Re ⟨v₁, A v₂⟩`. -/
theorem partition_unity_form_identity {ι : Type*} [Fintype ι]
    (χx χy : ι → ℝ) (hx : ∑ j, (χx j) ^ 2 = 1) (hy : ∑ j, (χy j) ^ 2 = 1)
    {n : Type*} [Fintype n] (A : Matrix n n ℂ) (hA : A.conjTranspose = A) (v₁ v₂ : n → ℂ) :
    (∑ j, (star ((χy j : ℂ) • v₁ - (χx j : ℂ) • v₂) ⬝ᵥ
        A *ᵥ ((χy j : ℂ) • v₁ - (χx j : ℂ) • v₂)).re) =
      (star (v₁ - v₂) ⬝ᵥ A *ᵥ (v₁ - v₂)).re +
      (∑ j, (χx j - χy j) ^ 2) * (star v₁ ⬝ᵥ A *ᵥ v₂).re := by
  have hsym : (star v₂ ⬝ᵥ A *ᵥ v₁).re = (star v₁ ⬝ᵥ A *ᵥ v₂).re := by
    have hconj : star (star v₁ ⬝ᵥ A *ᵥ v₂) = star v₂ ⬝ᵥ A *ᵥ v₁ := by
      simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', star_star, Pi.star_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have hij : star (A i j) = A j i := by
        have := congrFun (congrFun hA j) i
        simpa [Matrix.conjTranspose_apply] using this
      rw [hij]; ring
    have hre := congrArg Complex.re hconj
    simpa [Complex.conj_re] using hre.symm
  have hexp : ∀ a b : ℝ,
      (star ((b : ℂ) • v₁ - (a : ℂ) • v₂) ⬝ᵥ A *ᵥ ((b : ℂ) • v₁ - (a : ℂ) • v₂)).re =
        b ^ 2 * (star v₁ ⬝ᵥ A *ᵥ v₁).re + a ^ 2 * (star v₂ ⬝ᵥ A *ᵥ v₂).re -
          2 * a * b * (star v₁ ⬝ᵥ A *ᵥ v₂).re := by
    intro a b
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      star_sub, star_smul, star_smul, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
      sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [hsym]
    ring
  have hbase := hexp 1 1
  simp only [Complex.ofReal_one, one_smul, one_pow, one_mul, mul_one] at hbase
  have hsum_cross : ∑ j, (2 * χx j * χy j) = 2 - ∑ j, (χx j - χy j) ^ 2 := by
    have h1 : ∑ j, (χx j - χy j) ^ 2 =
        (∑ j, (χx j) ^ 2) + (∑ j, (χy j) ^ 2) - ∑ j, (2 * χx j * χy j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith [hx, hy]
  calc ∑ j, (star ((χy j : ℂ) • v₁ - (χx j : ℂ) • v₂) ⬝ᵥ
          A *ᵥ ((χy j : ℂ) • v₁ - (χx j : ℂ) • v₂)).re
      = ∑ j, ((χy j) ^ 2 * (star v₁ ⬝ᵥ A *ᵥ v₁).re + (χx j) ^ 2 * (star v₂ ⬝ᵥ A *ᵥ v₂).re -
          2 * χx j * χy j * (star v₁ ⬝ᵥ A *ᵥ v₂).re) :=
        Finset.sum_congr rfl fun j _ => hexp (χx j) (χy j)
    _ = (∑ j, (χy j) ^ 2) * (star v₁ ⬝ᵥ A *ᵥ v₁).re +
        (∑ j, (χx j) ^ 2) * (star v₂ ⬝ᵥ A *ᵥ v₂).re -
        (∑ j, (2 * χx j * χy j)) * (star v₁ ⬝ᵥ A *ᵥ v₂).re := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = (star v₁ ⬝ᵥ A *ᵥ v₁).re + (star v₂ ⬝ᵥ A *ᵥ v₂).re -
        (2 - ∑ j, (χx j - χy j) ^ 2) * (star v₁ ⬝ᵥ A *ᵥ v₂).re := by
        rw [hx, hy, hsum_cross, one_mul, one_mul]
    _ = (star (v₁ - v₂) ⬝ᵥ A *ᵥ (v₁ - v₂)).re +
        (∑ j, (χx j - χy j) ^ 2) * (star v₁ ⬝ᵥ A *ᵥ v₂).re := by
        rw [hbase]; ring

end SquareTJ.CutQ2
