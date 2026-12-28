-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CutQ2
public import SquareTJ.Model
public import WeakExchange.OutsideCut
public import WeakExchange.QuarticProfile
import Mathlib

/-!
# Equation `(7.8)` on `Pair .d2 L` (`SquareTJ.OutsideCut2D`)

Proves the planar (`d = .d2`, `0 < W.α`, in particular `W.α = alphaMin2D = 0.466 < 1/2`)
counterpart of `WeakExchange.Outside.qbar_exterior_mean_le` and
`WeakExchange.Outside.qbar_exterior_psi_mean_le` (Step 2, Equation `(7.8)` of the paper):

For any surface law `π : Law (Region .d2 L)`, any 2D pair `p : Pair .d2 L`, any window `W` with
`0 < W.α`, any `δ' ≥ 0`, and any increment constants `B₂, C₃ ≥ 0` on the boundary zone `S₂`:
`(1 + δ' / (2 * W.α)) * (scalePair p (extProfile π) _).qbar W R Finset.univ`
`≥ π.mean (fun I => p.qbar W R Iᶜ) - (R ^ 2 * B₂ + R ^ 2 * C₃ * (W.stop : ℝ)) * p.localTrace S₂`.

Unlike the 3D proof in `[J]`, this handles both branches of the 2D `Pair.bondForm`
(`projDist > W.δ²` and `projDist ≤ W.δ²`) and works for `α < 1/2` by combining
`SquareTJ.CutQ2.cutQ2_branch_lower` with the `(7.6)` Young increment bound
`SquareTJ.CutQ2.young_four_thirds`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.OutsideCut2D

open WeakExchange WeakExchange.Outside SquareTJ.CutQ2
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardTexture (IsProj)
open scoped Matrix ComplexOrder BigOperators ComplexConjugate

variable {L : ℕ} [NeZero L]

/-- In `d = .d2`, the site line projector `p.line x` fixes every column `fun i => p.F (x, i) k`
of the square root `p.F` of `p.Γ` (since `0 ≤ p.Γ ≤ spinProjection p.Ω p.χ`). -/
lemma line_mulVec_F_2d (p : Pair .d2 L) (x : Sites .d2 L) (k : Orb .d2 L) :
    p.line x *ᵥ (fun i => p.F (x, i) k) = fun i => p.F (x, i) k := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := p.line x
  have hP : IsProj P := p.line_isProj x
  let Q : Matrix (Fin 2) (Fin 2) ℂ := 1 - P
  have hQh : Qᴴ = Q := by
    dsimp only [Q]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.1]
  have hPQ : P * Q = 0 := by
    dsimp only [Q]; rw [Matrix.mul_sub, Matrix.mul_one, hP.2, sub_self]
  have hQ0 : Q *ᵥ (fun i => p.F (x, i) k) = 0 := by
    funext i₀
    let v : Orb .d2 L → ℂ := fun z => if z.1 = x then Q z.2 i₀ else 0
    have hPv : spinProjection (d := .d2) p.Ω p.χ *ᵥ v = 0 := by
      funext ⟨z, j⟩
      simp only [Matrix.mulVec, dotProduct, spinProjection, Matrix.of_apply, v]
      rw [Fintype.sum_prod_type]
      by_cases hzx : z = x
      · subst hzx
        rw [Finset.sum_eq_single z (fun y _ hy => by simp [hy.symm]) (by simp)]
        by_cases hz : z ∈ p.Ω
        · simp only [hz, and_self, ↓reduceIte]
          have hPeq : rankOneProj (p.χ z) = P := by
            simp [P, Pair.line]
          rw [hPeq]
          change (P * Q) j i₀ = 0
          rw [hPQ]; rfl
        · simp [hz]
      · refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun l _ => ?_
        by_cases hyz : z = y
        · subst hyz; simp [hzx]
        · simp [hyz]
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp p.cap).2 v
    rw [Matrix.sub_mulVec, hPv, zero_sub, dotProduct_neg, Complex.le_def] at hpsd
    have hre : (star v ⬝ᵥ ((p.F * p.Fᴴ) *ᵥ v)).re ≤ 0 := by
      simpa using hpsd.1
    have hsum_sq : (star v ⬝ᵥ ((p.F * p.Fᴴ) *ᵥ v)).re =
        ∑ m : Orb .d2 L, ‖(p.Fᴴ *ᵥ v) m‖ ^ 2 := by
      have hst : star (p.Fᴴ *ᵥ v) = star v ᵥ* p.F := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hst]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hsum_sq] at hre
    have hm0 : ‖(p.Fᴴ *ᵥ v) k‖ ^ 2 = 0 :=
      le_antisymm
        ((Finset.single_le_sum (fun m _ => sq_nonneg ‖(p.Fᴴ *ᵥ v) m‖) (Finset.mem_univ k)).trans hre)
        (sq_nonneg _)
    have hFk : (p.Fᴴ *ᵥ v) k = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hm0)
    have hexp : (p.Fᴴ *ᵥ v) k = star ((Q *ᵥ (fun i => p.F (x, i) k)) i₀) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, v]
      rw [Fintype.sum_prod_type,
        Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
      simp only [↓reduceIte]
      rw [star_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul']
      have hQji : Q j i₀ = star (Q i₀ j) := by
        have := congrFun (congrFun hQh j) i₀
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hQji, mul_comm]
    rw [hexp, star_eq_zero] at hFk
    exact hFk
  have hsub : (1 - P) *ᵥ (fun i => p.F (x, i) k) = 0 := hQ0
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
  exact hsub.symm

private lemma bondForm_2d_else_eq {P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hP₁ : IsProj P₁) (hP₂ : IsProj P₂) (α : ℝ) (v : Fin 2 → ℂ) :
    α * HubbardTexture.sq2 v +
      (1 - α) / 2 * (HubbardTexture.sq2 (P₁ *ᵥ v) + HubbardTexture.sq2 (P₂ *ᵥ v)) =
      (1 / 2 : ℝ) * (CutQ2.sq2 (P₁ *ᵥ v) + CutQ2.sq2 (P₂ *ᵥ v)) +
        (α / 2) * (CutQ2.sq2 ((1 - P₁) *ᵥ v) + CutQ2.sq2 ((1 - P₂) *ᵥ v)) := by
  have hsq : ∀ u : Fin 2 → ℂ, HubbardTexture.sq2 u = CutQ2.sq2 u := fun _ => rfl
  simp only [hsq]
  have ho₁ := CutQ2.sq2_split_proj hP₁.1 hP₁.2 v
  have ho₂ := CutQ2.sq2_split_proj hP₂.1 hP₂.2 v
  linear_combination (α / 2) * ho₁ + (α / 2) * ho₂

/-- **Pointwise 2D polar cutoff inequality for `Pair.bondForm`** (handles both branches of
`Pair.bondForm` in `d = .d2` and any `0 < W.α`, including `W.α = 0.466 < 1/2`!). -/
lemma scalePair_bondForm_polar_2d (p : Pair .d2 L) (W : Window) (hα : 0 < W.α)
    {δ' E : ℝ} (hδ' : 0 ≤ δ') (hE : 0 ≤ E)
    (φ : Sites .d2 L → ℝ) (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (x y : Sites .d2 L) (k : Orb .d2 L) {Pxy : ℝ}
    (_hP0 : 0 ≤ Pxy) (hPx : Pxy ≤ φ x ^ 2) (hPy : Pxy ≤ φ y ^ 2)
    (hinc : |φ y ^ 2 - φ x ^ 2| ≤ δ' * max (φ x ^ 2) (φ y ^ 2) + E) :
    let u : Spinor := fun i => p.F (x, i) k
    let w : Spinor := fun i => p.F (y, i) k
    Pxy * p.bondForm W x y (p.deltaColumn x y k) +
      (1 / 2 : ℝ) * (φ y ^ 2 - φ x ^ 2) * (CutQ2.sq2 w - CutQ2.sq2 u) -
      (1 / 4 : ℝ) * E * (CutQ2.sq2 u + CutQ2.sq2 w) ≤
      (1 + δ' / (2 * W.α)) *
        (scalePair p φ hφ).bondForm W x y ((scalePair p φ hφ).deltaColumn x y k) := by
  intro u w
  have hsq : ∀ v : Spinor, HubbardTexture.sq2 v = CutQ2.sq2 v := fun _ => rfl
  have hu_nn : 0 ≤ CutQ2.sq2 u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw_nn : 0 ≤ CutQ2.sq2 w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdel : p.deltaColumn x y k = w - u := rfl
  have hdel_φ : (scalePair p φ hφ).deltaColumn x y k = (φ y : ℂ) • w - (φ x : ℂ) • u := by
    funext i
    simp [Pair.deltaColumn, scalePair_F_apply, u, w]
  have hp_min : Pxy ≤ min (φ x ^ 2) (φ y ^ 2) := le_min hPx hPy
  have hcoef_nn : 0 ≤ δ' / (2 * W.α) := by positivity
  by_cases hjump : W.δ ^ 2 < HubbardPlane.projDist (p.line x) (p.line y)
  · -- Branch 1 (`projDist > W.δ²`): summand is `sq2 Δ`
    have hb₁ : p.bondForm W x y (p.deltaColumn x y k) = CutQ2.sq2 (w - u) := by
      unfold Pair.bondForm
      simp only [true_and, hjump, ↓reduceIte, hdel, hsq]
    have hb₂ : (scalePair p φ hφ).bondForm W x y ((scalePair p φ hφ).deltaColumn x y k) =
        CutQ2.sq2 ((φ y : ℂ) • w - (φ x : ℂ) • u) := by
      unfold Pair.bondForm
      rw [scalePair_line, scalePair_line]
      simp only [true_and, hjump, ↓reduceIte, hdel_φ, hsq]
    rw [hb₁, hb₂]
    have hpol := CutQ2.sq2_weighted_diff_ge (hφ x).1 (hφ y).1 hp_min w u
    have hSφ_nn : 0 ≤ CutQ2.sq2 ((φ y : ℂ) • w - (φ x : ℂ) • u) :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hextra : 0 ≤ (δ' / (2 * W.α)) * CutQ2.sq2 ((φ y : ℂ) • w - (φ x : ℂ) • u) :=
      mul_nonneg hcoef_nn hSφ_nn
    have hE_nn : 0 ≤ (1 / 4 : ℝ) * E * (CutQ2.sq2 u + CutQ2.sq2 w) := by positivity
    linarith
  · -- Branch 2 (`projDist ≤ W.δ²`): use `CutQ2.cutQ2_branch_lower` + `(7.6)` increment bound
    let P₁ := p.line x
    let P₂ := p.line y
    have hP₁ : IsProj P₁ := p.line_isProj x
    have hP₂ : IsProj P₂ := p.line_isProj y
    have hu : P₁ *ᵥ u = u := line_mulVec_F_2d p x k
    have hw : P₂ *ᵥ w = w := line_mulVec_F_2d p y k
    have hb₁ : p.bondForm W x y (p.deltaColumn x y k) =
        (1 / 2 : ℝ) * (CutQ2.sq2 (P₁ *ᵥ (w - u)) + CutQ2.sq2 (P₂ *ᵥ (w - u))) +
          (W.α / 2) * (CutQ2.sq2 ((1 - P₁) *ᵥ (w - u)) + CutQ2.sq2 ((1 - P₂) *ᵥ (w - u))) := by
      unfold Pair.bondForm
      simp only [true_and, hjump, ↓reduceIte, hdel]
      exact bondForm_2d_else_eq hP₁ hP₂ W.α (w - u)
    have hb₂ : (scalePair p φ hφ).bondForm W x y ((scalePair p φ hφ).deltaColumn x y k) =
        (1 / 2 : ℝ) * (CutQ2.sq2 (P₁ *ᵥ ((φ y : ℂ) • w - (φ x : ℂ) • u)) +
            CutQ2.sq2 (P₂ *ᵥ ((φ y : ℂ) • w - (φ x : ℂ) • u))) +
          (W.α / 2) * (CutQ2.sq2 ((1 - P₁) *ᵥ ((φ y : ℂ) • w - (φ x : ℂ) • u)) +
            CutQ2.sq2 ((1 - P₂) *ᵥ ((φ y : ℂ) • w - (φ x : ℂ) • u))) := by
      unfold Pair.bondForm
      rw [scalePair_line, scalePair_line]
      simp only [true_and, hjump, ↓reduceIte, hdel_φ]
      exact bondForm_2d_else_eq hP₁ hP₂ W.α ((φ y : ℂ) • w - (φ x : ℂ) • u)
    rw [hb₁, hb₂]
    have hbr := CutQ2.cutQ2_branch_lower hα.le (hφ x).1 (hφ y).1 hp_min hP₁.1 hP₁.2 hP₂.1 hP₂.2 u w hu hw
    dsimp only at hbr
    set Sφ : ℝ := (1 / 2 : ℝ) * (CutQ2.sq2 (P₁ *ᵥ ((φ y : ℂ) • w - (φ x : ℂ) • u)) +
        CutQ2.sq2 (P₂ *ᵥ ((φ y : ℂ) • w - (φ x : ℂ) • u))) +
      (W.α / 2) * (CutQ2.sq2 ((1 - P₁) *ᵥ ((φ y : ℂ) • w - (φ x : ℂ) • u)) +
        CutQ2.sq2 ((1 - P₂) *ᵥ ((φ y : ℂ) • w - (φ x : ℂ) • u)))
    let A₁ : ℝ := CutQ2.sq2 ((1 - P₂) *ᵥ u)
    let A₂ : ℝ := CutQ2.sq2 ((1 - P₁) *ᵥ w)
    have hA₁_nn : 0 ≤ A₁ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hA₂_nn : 0 ≤ A₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hA₁_le : A₁ ≤ CutQ2.sq2 u := by
      have hsp := CutQ2.sq2_split_proj hP₂.1 hP₂.2 u
      have hnn : 0 ≤ CutQ2.sq2 (P₂ *ᵥ u) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      dsimp only [A₁]; linarith
    have hA₂_le : A₂ ≤ CutQ2.sq2 w := by
      have hsp := CutQ2.sq2_split_proj hP₁.1 hP₁.2 w
      have hnn : 0 ≤ CutQ2.sq2 (P₁ *ᵥ w) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      dsimp only [A₂]; linarith
    have hsmul_sq2 : ∀ (r : ℝ) (v : Fin 2 → ℂ), CutQ2.sq2 ((r : ℂ) • v) = r ^ 2 * CutQ2.sq2 v := by
      intro r v
      simp only [CutQ2.sq2, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]
    have hneg_sq2 : ∀ v : Fin 2 → ℂ, CutQ2.sq2 (-v) = CutQ2.sq2 v := fun v => by simp [CutQ2.sq2]
    have hA2φ : CutQ2.sq2 ((1 - P₁) *ᵥ ((φ y : ℂ) • w - (φ x : ℂ) • u)) = φ y ^ 2 * A₂ := by
      have h0 : (1 - P₁) *ᵥ u = 0 := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hu, sub_self]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, h0, smul_zero, sub_zero,
        hsmul_sq2]
    have hA1φ : CutQ2.sq2 ((1 - P₂) *ᵥ ((φ y : ℂ) • w - (φ x : ℂ) • u)) = φ x ^ 2 * A₁ := by
      have h0 : (1 - P₂) *ᵥ w = 0 := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hw, sub_self]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, h0, smul_zero, zero_sub,
        hneg_sq2, hsmul_sq2]
    have htail_le_Sφ : (W.α / 2) * (φ x ^ 2 * A₁ + φ y ^ 2 * A₂) ≤ Sφ := by
      have h1 : 0 ≤ CutQ2.sq2 (P₁ *ᵥ ((φ y : ℂ) • w - (φ x : ℂ) • u)) :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 : 0 ≤ CutQ2.sq2 (P₂ *ᵥ ((φ y : ℂ) • w - (φ x : ℂ) • u)) :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      dsimp only [Sφ]
      rw [hA2φ, hA1φ]
      linarith
    -- Absorb the `-(1/4)(φ y² - φ x²)(A₁ - A₂)` remainder into `(δ' / (2 α)) * Sφ + (1/4) E (sq2 u + sq2 w)`
    have hrem : -(δ' / (2 * W.α)) * Sφ - (1 / 4 : ℝ) * E * (CutQ2.sq2 u + CutQ2.sq2 w) ≤
        (1 / 4 : ℝ) * (φ y ^ 2 - φ x ^ 2) * (A₁ - A₂) := by
      rcases le_total (φ x ^ 2) (φ y ^ 2) with hle | hle
      · have hd_nn : 0 ≤ φ y ^ 2 - φ x ^ 2 := sub_nonneg.mpr hle
        have hinc' : φ y ^ 2 - φ x ^ 2 ≤ δ' * φ y ^ 2 + E := by
          rwa [abs_of_nonneg hd_nn, max_eq_right hle] at hinc
        have hstep1 : -(1 / 4 : ℝ) * (φ y ^ 2 - φ x ^ 2) * A₂ ≤
            (1 / 4 : ℝ) * (φ y ^ 2 - φ x ^ 2) * (A₁ - A₂) := by
          have : 0 ≤ (1 / 4 : ℝ) * (φ y ^ 2 - φ x ^ 2) * A₁ := by positivity
          linarith
        have hstep2 : (1 / 4 : ℝ) * (φ y ^ 2 - φ x ^ 2) * A₂ ≤
            (1 / 4 : ℝ) * δ' * (φ y ^ 2 * A₂) + (1 / 4 : ℝ) * E * CutQ2.sq2 w := by
          have h1 := mul_le_mul_of_nonneg_right hinc' hA₂_nn
          have h2 : E * A₂ ≤ E * CutQ2.sq2 w := mul_le_mul_of_nonneg_left hA₂_le hE
          linarith
        have hstep3 : (1 / 4 : ℝ) * δ' * (φ y ^ 2 * A₂) ≤ (δ' / (2 * W.α)) * Sφ := by
          have h1 : φ y ^ 2 * A₂ ≤ φ x ^ 2 * A₁ + φ y ^ 2 * A₂ := by
            have : 0 ≤ φ x ^ 2 * A₁ := by positivity
            linarith
          have h2 : (W.α / 2) * (φ y ^ 2 * A₂) ≤ Sφ :=
            (mul_le_mul_of_nonneg_left h1 (by positivity)).trans htail_le_Sφ
          have h3 := mul_le_mul_of_nonneg_left h2 hcoef_nn
          have heq : (δ' / (2 * W.α)) * ((W.α / 2) * (φ y ^ 2 * A₂)) =
              (1 / 4 : ℝ) * δ' * (φ y ^ 2 * A₂) := by
            field_simp [hα.ne']; ring
          linarith
        have hE_u : 0 ≤ (1 / 4 : ℝ) * E * CutQ2.sq2 u := by positivity
        linarith
      · have hd_nn : 0 ≤ φ x ^ 2 - φ y ^ 2 := sub_nonneg.mpr hle
        have hinc' : φ x ^ 2 - φ y ^ 2 ≤ δ' * φ x ^ 2 + E := by
          have habs : |φ y ^ 2 - φ x ^ 2| = φ x ^ 2 - φ y ^ 2 := by
            rw [abs_sub_comm, abs_of_nonneg hd_nn]
          rwa [habs, max_eq_left hle] at hinc
        have hstep1 : -(1 / 4 : ℝ) * (φ x ^ 2 - φ y ^ 2) * A₁ ≤
            (1 / 4 : ℝ) * (φ y ^ 2 - φ x ^ 2) * (A₁ - A₂) := by
          have : 0 ≤ (1 / 4 : ℝ) * (φ x ^ 2 - φ y ^ 2) * A₂ := by positivity
          linarith
        have hstep2 : (1 / 4 : ℝ) * (φ x ^ 2 - φ y ^ 2) * A₁ ≤
            (1 / 4 : ℝ) * δ' * (φ x ^ 2 * A₁) + (1 / 4 : ℝ) * E * CutQ2.sq2 u := by
          have h1 := mul_le_mul_of_nonneg_right hinc' hA₁_nn
          have h2 : E * A₁ ≤ E * CutQ2.sq2 u := mul_le_mul_of_nonneg_left hA₁_le hE
          linarith
        have hstep3 : (1 / 4 : ℝ) * δ' * (φ x ^ 2 * A₁) ≤ (δ' / (2 * W.α)) * Sφ := by
          have h1 : φ x ^ 2 * A₁ ≤ φ x ^ 2 * A₁ + φ y ^ 2 * A₂ := by
            have : 0 ≤ φ y ^ 2 * A₂ := by positivity
            linarith
          have h2 : (W.α / 2) * (φ x ^ 2 * A₁) ≤ Sφ :=
            (mul_le_mul_of_nonneg_left h1 (by positivity)).trans htail_le_Sφ
          have h3 := mul_le_mul_of_nonneg_left h2 hcoef_nn
          have heq : (δ' / (2 * W.α)) * ((W.α / 2) * (φ x ^ 2 * A₁)) =
              (1 / 4 : ℝ) * δ' * (φ x ^ 2 * A₁) := by
            field_simp [hα.ne']; ring
          linarith
        have hE_w : 0 ≤ (1 / 4 : ℝ) * E * CutQ2.sq2 w := by positivity
        linarith
    linarith [hbr, hrem]

private lemma qbar_shifted_weighted_le_2d (p : Pair .d2 L) (W : Window) (hα : 0 < W.α)
    (R : ℝ) {δ' B₂ B₂' C₃ : ℝ} (hδ' : 0 ≤ δ') (hB₂ : 0 ≤ B₂) (hB₂' : 0 ≤ B₂') (hC₃ : 0 ≤ C₃)
    (φ : Sites .d2 L → ℝ) (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (S₂ : Region .d2 L) (a : Fin Dim.d2.toNat) {t : ℕ} (ht1 : 1 ≤ t)
    (hconst_t : ∀ x, x ∉ S₂ →
      φ (x + (Pi.single a (t : ZMod L) : Sites .d2 L)) = φ x ∧
      φ (x - (Pi.single a (t : ZMod L) : Sites .d2 L)) = φ x)
    (hdiff₂ : ∀ z : Sites .d2 L,
      |φ (z + (Pi.single a 1 : Sites .d2 L)) ^ 2 +
        φ (z - (Pi.single a 1 : Sites .d2 L)) ^ 2 -
        2 * φ z ^ 2| ≤ B₂)
    (hinc_t : ∀ x : Sites .d2 L,
      |φ (x + (Pi.single a (t : ZMod L) : Sites .d2 L)) ^ 2 - φ x ^ 2| ≤
        δ' * max (φ x ^ 2) (φ (x + (Pi.single a (t : ZMod L) : Sites .d2 L)) ^ 2) +
          (B₂' * (t : ℝ) ^ 2 + C₃ * (t : ℝ) ^ 3))
    (Pxy : Sites .d2 L → ℝ) (hP0 : ∀ x, 0 ≤ Pxy x)
    (hPx : ∀ x, Pxy x ≤ φ x ^ 2)
    (hPy : ∀ x, Pxy x ≤ φ (x + (Pi.single a (t : ZMod L) : Sites .d2 L)) ^ 2) :
    (R / (t : ℝ)) ^ 2 * (∑ x : Sites .d2 L, Pxy x *
      ∑ k : Orb .d2 L, p.bondForm W x (x + (Pi.single a (t : ZMod L) : Sites .d2 L))
        (p.deltaColumn x (x + (Pi.single a (t : ZMod L) : Sites .d2 L)) k)) -
      ((1 / 2 : ℝ) * R ^ 2 * (B₂ + B₂') + (1 / 2 : ℝ) * R ^ 2 * C₃ * (t : ℝ)) * p.localTrace S₂ ≤
    (1 + δ' / (2 * W.α)) *
      (scalePair p φ hφ).shifted Finset.univ R ((scalePair p φ hφ).bondForm W) a t := by
  let e1 : Sites .d2 L := Pi.single a 1
  let v : Sites .d2 L := Pi.single a (t : ZMod L)
  have hv_eq : v = t • e1 := by
    funext j
    by_cases hj : j = a
    · subst hj; simp [v, e1]
    · simp [v, e1, hj]
  let m : Sites .d2 L → ℝ := fun x => ∑ i, (p.Γ (x, i) (x, i)).re
  have hm_nn : ∀ x, 0 ≤ m x := fun x =>
    Finset.sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp (p.positive.diag_nonneg (i := (x, i)))).1
  let E_x : Sites .d2 L → ℝ := fun x =>
    if x ∈ S₂ ∧ x + v ∈ S₂ then B₂' * (t : ℝ) ^ 2 + C₃ * (t : ℝ) ^ 3 else 0
  have hEx_nn : ∀ x, 0 ≤ E_x x := fun x => by
    dsimp only [E_x]; split_ifs
    · positivity
    · exact le_rfl
  have hinc_x : ∀ x : Sites .d2 L,
      |φ (x + v) ^ 2 - φ x ^ 2| ≤ δ' * max (φ x ^ 2) (φ (x + v) ^ 2) + E_x x := by
    intro x
    by_cases hx : x ∈ S₂ ∧ x + v ∈ S₂
    · simp only [E_x, hx]; exact hinc_t x
    · have heq : φ (x + v) = φ x := by
        by_cases hx1 : x ∈ S₂
        · have hx2 : x + v ∉ S₂ := fun h => hx ⟨hx1, h⟩
          have h := (hconst_t (x + v) hx2).2
          rw [add_sub_cancel_right] at h
          exact h.symm
        · exact (hconst_t x hx1).1
      rw [heq, sub_self, abs_zero]
      have hmax_nn : 0 ≤ max (φ x ^ 2) (φ x ^ 2) := le_max_of_le_left (sq_nonneg _)
      exact add_nonneg (mul_nonneg hδ' hmax_nn) (hEx_nn x)
  have hpoint : ∀ x : Sites .d2 L,
      Pxy x * (∑ k, p.bondForm W x (x + v) (p.deltaColumn x (x + v) k)) +
        (1 / 2 : ℝ) * (φ (x + v) ^ 2 - φ x ^ 2) * (m (x + v) - m x) -
        (1 / 4 : ℝ) * E_x x * (m x + m (x + v)) ≤
      (1 + δ' / (2 * W.α)) * ∑ k, (scalePair p φ hφ).bondForm W x (x + v)
        ((scalePair p φ hφ).deltaColumn x (x + v) k) := by
    intro x
    have hsum_k := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
      scalePair_bondForm_polar_2d p W hα hδ' (hEx_nn x) φ hφ x (x + v) k
        (hP0 x) (hPx x) (hPy x) (hinc_x x)
    have hrow : ∀ z : Sites .d2 L, ∑ k : Orb .d2 L, CutQ2.sq2 (fun i => p.F (z, i) k) = m z :=
      fun z => p.row_identity z
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, hrow] at hsum_k
    exact hsum_k
  have hsum_x := Finset.sum_le_sum (s := Finset.univ) fun x _ => hpoint x
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_x
  have hsbp : ∑ x : Sites .d2 L, (1 / 2 : ℝ) * (φ (x + v) ^ 2 - φ x ^ 2) * (m (x + v) - m x) =
      -(1 / 2 : ℝ) * ∑ x : Sites .d2 L, (φ (x + v) ^ 2 + φ (x - v) ^ 2 - 2 * φ x ^ 2) * m x := by
    have hshift : ∑ x : Sites .d2 L, (φ (x + v) ^ 2 - φ x ^ 2) * m (x + v) =
        ∑ z : Sites .d2 L, (φ z ^ 2 - φ (z - v) ^ 2) * m z := by
      refine (Finset.sum_congr rfl fun x _ => ?_).trans
        (Equiv.sum_comp (Equiv.addRight v) (fun z => (φ z ^ 2 - φ (z - v) ^ 2) * m z))
      change (φ (x + v) ^ 2 - φ x ^ 2) * m (x + v) =
        (φ (x + v) ^ 2 - φ ((x + v) - v) ^ 2) * m (x + v)
      rw [add_sub_cancel_right]
    have hexp : ∑ x : Sites .d2 L, (1 / 2 : ℝ) * (φ (x + v) ^ 2 - φ x ^ 2) * (m (x + v) - m x) =
        (1 / 2 : ℝ) * (∑ x, (φ (x + v) ^ 2 - φ x ^ 2) * m (x + v) -
          ∑ x, (φ (x + v) ^ 2 - φ x ^ 2) * m x) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hexp, hshift, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hd2_bound : ∑ x : Sites .d2 L, (φ (x + v) ^ 2 + φ (x - v) ^ 2 - 2 * φ x ^ 2) * m x ≤
      (t : ℝ) ^ 2 * B₂ * p.localTrace S₂ := by
    unfold Pair.localTrace
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S₂)]
    · refine Finset.sum_le_sum fun x _ => ?_
      have hstep := second_diff_step_bound (fun z => φ z ^ 2) e1 hB₂ x t
        (fun k _ => hdiff₂ (x + k • e1))
      rw [← hv_eq] at hstep
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hstep) (hm_nn x)
    · intro x _ hxS
      obtain ⟨hc1, hc2⟩ := hconst_t x hxS
      change (φ (x + v) ^ 2 + φ (x - v) ^ 2 - 2 * φ x ^ 2) * m x = 0
      rw [hc1, hc2]
      ring
  have hE_bound : ∑ x : Sites .d2 L, (1 / 4 : ℝ) * E_x x * (m x + m (x + v)) ≤
      (1 / 2 : ℝ) * (B₂' * (t : ℝ) ^ 2 + C₃ * (t : ℝ) ^ 3) * p.localTrace S₂ := by
    have h1 : ∀ x : Sites .d2 L,
        (1 / 4 : ℝ) * E_x x * (m x + m (x + v)) ≤
          (1 / 4 : ℝ) * (B₂' * (t : ℝ) ^ 2 + C₃ * (t : ℝ) ^ 3) *
            ((if x ∈ S₂ then m x else 0) + (if x + v ∈ S₂ then m (x + v) else 0)) := by
      intro x
      dsimp only [E_x]
      split_ifs with h1 h2 h3
      · linarith
      · exact absurd h1.2 h3
      · exact absurd h1.1 h2
      · exact absurd h1.1 h2
      · nlinarith [hm_nn x, hm_nn (x + v), show 0 ≤ (1 / 4 : ℝ) * (B₂' * (t : ℝ) ^ 2 + C₃ * (t : ℝ) ^ 3) by positivity]
      · nlinarith [hm_nn x, hm_nn (x + v), show 0 ≤ (1 / 4 : ℝ) * (B₂' * (t : ℝ) ^ 2 + C₃ * (t : ℝ) ^ 3) by positivity]
      · nlinarith [hm_nn x, hm_nn (x + v), show 0 ≤ (1 / 4 : ℝ) * (B₂' * (t : ℝ) ^ 2 + C₃ * (t : ℝ) ^ 3) by positivity]
      · nlinarith [hm_nn x, hm_nn (x + v), show 0 ≤ (1 / 4 : ℝ) * (B₂' * (t : ℝ) ^ 2 + C₃ * (t : ℝ) ^ 3) by positivity]
    have hsum1 := Finset.sum_le_sum (s := Finset.univ) fun x _ => h1 x
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum1
    have hs1 : ∑ x : Sites .d2 L, (if x ∈ S₂ then m x else 0) = p.localTrace S₂ := by
      unfold Pair.localTrace
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hs2 : ∑ x : Sites .d2 L, (if x + v ∈ S₂ then m (x + v) else 0) = p.localTrace S₂ :=
      (Equiv.sum_comp (Equiv.addRight v) (fun z => if z ∈ S₂ then m z else 0)).trans hs1
    rw [hs1, hs2] at hsum1
    linarith
  have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have hmul := mul_le_mul_of_nonneg_left hsum_x (sq_nonneg (R / (t : ℝ)))
  have hmul2 := mul_le_mul_of_nonneg_left hd2_bound
    (show 0 ≤ (1 / 2 : ℝ) * (R / (t : ℝ)) ^ 2 by positivity)
  have hmul3 := mul_le_mul_of_nonneg_left hE_bound (sq_nonneg (R / (t : ℝ)))
  have hcancel2 : (1 / 2 : ℝ) * (R / (t : ℝ)) ^ 2 * ((t : ℝ) ^ 2 * B₂ * p.localTrace S₂) =
      (1 / 2 : ℝ) * R ^ 2 * B₂ * p.localTrace S₂ := by
    field_simp [ht_ne]
  have hcancel3 : (R / (t : ℝ)) ^ 2 * ((1 / 2 : ℝ) * (B₂' * (t : ℝ) ^ 2 + C₃ * (t : ℝ) ^ 3) * p.localTrace S₂) =
      ((1 / 2 : ℝ) * R ^ 2 * B₂' + (1 / 2 : ℝ) * R ^ 2 * C₃ * (t : ℝ)) * p.localTrace S₂ := by
    field_simp [ht_ne]
  rw [hsbp] at hmul
  rw [hcancel2] at hmul2
  rw [hcancel3] at hmul3
  have hrhs : (scalePair p φ hφ).shifted Finset.univ R ((scalePair p φ hφ).bondForm W) a t =
      (R / (t : ℝ)) ^ 2 * ∑ x : Sites .d2 L, ∑ k : Orb .d2 L,
        (scalePair p φ hφ).bondForm W x (x + v) ((scalePair p φ hφ).deltaColumn x (x + v) k) := by
    unfold Pair.shifted
    simp only [Finset.mem_univ, ↓reduceIte]
    rfl
  rw [hrhs]
  have hmul_rhs : (R / (t : ℝ)) ^ 2 * ((1 + δ' / (2 * W.α)) *
      ∑ x : Sites .d2 L, ∑ k : Orb .d2 L,
        (scalePair p φ hφ).bondForm W x (x + v) ((scalePair p φ hφ).deltaColumn x (x + v) k)) =
      (1 + δ' / (2 * W.α)) * ((R / (t : ℝ)) ^ 2 *
      ∑ x : Sites .d2 L, ∑ k : Orb .d2 L,
        (scalePair p φ hφ).bondForm W x (x + v) ((scalePair p φ hφ).deltaColumn x (x + v) k)) := by
    ring
  linarith

/-- **Equation `(7.8)` on `Pair .d2 L`** (valid for every `0 < W.α`, in particular `W.α = 0.466`!):
replaces `WeakExchange.Outside.qbar_exterior_mean_le` on the square lattice without requiring `α ≥ 1/2`. -/
theorem qbar_exterior_mean_le_2d (π : Law (Region .d2 L)) (p : Pair .d2 L)
    (W : Window) (hα : 0 < W.α) (R : ℝ)
    {δ' B₂ B₂' C₃ : ℝ} (hδ' : 0 ≤ δ') (hB₂ : 0 ≤ B₂) (hB₂' : 0 ≤ B₂') (hC₃ : 0 ≤ C₃)
    (S₂ : Region .d2 L)
    (hconst : ∀ x, x ∉ S₂ → ∀ a : Fin Dim.d2.toNat, ∀ t : ℕ, t < W.stop →
      extProfile π (x + (Pi.single a (t : ZMod L) : Sites .d2 L)) = extProfile π x ∧
      extProfile π (x - (Pi.single a (t : ZMod L) : Sites .d2 L)) = extProfile π x)
    (hdiff₂ : ∀ z : Sites .d2 L, ∀ a : Fin Dim.d2.toNat,
      |extProfile π (z + (Pi.single a 1 : Sites .d2 L)) ^ 2 +
        extProfile π (z - (Pi.single a 1 : Sites .d2 L)) ^ 2 -
        2 * extProfile π z ^ 2| ≤ B₂)
    (hinc : ∀ x : Sites .d2 L, ∀ a : Fin Dim.d2.toNat, ∀ t : ℕ, 1 ≤ t → t < W.stop →
      |extProfile π (x + (Pi.single a (t : ZMod L) : Sites .d2 L)) ^ 2 - extProfile π x ^ 2| ≤
        δ' * max (extProfile π x ^ 2)
          (extProfile π (x + (Pi.single a (t : ZMod L) : Sites .d2 L)) ^ 2) +
          (B₂' * (t : ℝ) ^ 2 + C₃ * (t : ℝ) ^ 3)) :
    π.mean (fun I => p.qbar W R Iᶜ) -
      (R ^ 2 * (B₂ + B₂') + R ^ 2 * C₃ * (W.stop : ℝ)) * p.localTrace S₂ ≤
      (1 + δ' / (2 * W.α)) *
        (scalePair p (extProfile π) (extProfile_mem_Icc π)).qbar W R Finset.univ := by
  have htr_nn : 0 ≤ p.localTrace S₂ :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp (p.positive.diag_nonneg (i := (x, i)))).1
  have hshift_each : ∀ (a : Fin Dim.d2.toNat) (t : ℕ), 1 ≤ t → t < W.stop →
      π.mean (fun I => p.shifted Iᶜ R (p.bondForm W) a t) -
        ((1 / 2 : ℝ) * R ^ 2 * (B₂ + B₂') + (1 / 2 : ℝ) * R ^ 2 * C₃ * (W.stop : ℝ)) * p.localTrace S₂ ≤
      (1 + δ' / (2 * W.α)) *
        (scalePair p (extProfile π) (extProfile_mem_Icc π)).shifted Finset.univ R
          ((scalePair p (extProfile π) (extProfile_mem_Icc π)).bondForm W) a t := by
    intro a t ht1 ht_stop
    let v : Sites .d2 L := Pi.single a (t : ZMod L)
    let Pxy : Sites .d2 L → ℝ := fun x =>
      π.mean (fun I => if x ∈ Iᶜ ∧ x + v ∈ Iᶜ then (1 : ℝ) else 0)
    have hmean_sh : π.mean (fun I => p.shifted Iᶜ R (p.bondForm W) a t) =
        (R / (t : ℝ)) ^ 2 * ∑ x : Sites .d2 L, Pxy x *
          ∑ k : Orb .d2 L, p.bondForm W x (x + v) (p.deltaColumn x (x + v) k) := by
      have hI : ∀ I : Region .d2 L, p.shifted Iᶜ R (p.bondForm W) a t =
          (R / (t : ℝ)) ^ 2 * ∑ x : Sites .d2 L,
            (if x ∈ Iᶜ ∧ x + v ∈ Iᶜ then (1 : ℝ) else 0) *
              ∑ k : Orb .d2 L, p.bondForm W x (x + v) (p.deltaColumn x (x + v) k) := by
        intro I
        unfold Pair.shifted
        congr 1
        symm
        rw [← Finset.sum_subset (Finset.subset_univ Iᶜ)]
        · refine Finset.sum_congr rfl fun x hx => ?_
          by_cases hy : x + v ∈ Iᶜ <;> simp [hx, hy, v]
        · intro x _ hx; simp [hx]
      simp_rw [hI, π.mean_scale, π.mean_sum Finset.univ]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold Pxy Law.mean
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun I _ => by ring
    rw [hmean_sh]
    have hP0 : ∀ x, 0 ≤ Pxy x := fun x =>
      Finset.sum_nonneg fun I _ =>
        mul_nonneg (π.nonnegative I) (by dsimp only; split_ifs <;> norm_num)
    have hPx : ∀ x, Pxy x ≤ extProfile π x ^ 2 := fun x => by
      dsimp only [Pxy]; rw [extProfile_sq]
      exact π.mean_le fun I _ => by
        by_cases hx : x ∈ Iᶜ <;> by_cases hy : x + v ∈ Iᶜ <;> simp [hx, hy]
    have hPy : ∀ x, Pxy x ≤ extProfile π (x + v) ^ 2 := fun x => by
      dsimp only [Pxy]; rw [extProfile_sq]
      exact π.mean_le fun I _ => by
        by_cases hx : x ∈ Iᶜ <;> by_cases hy : x + v ∈ Iᶜ <;> simp [hx, hy]
    have hbase := qbar_shifted_weighted_le_2d p W hα R hδ' hB₂ hB₂' hC₃
      (extProfile π) (extProfile_mem_Icc π) S₂ a ht1
      (fun x hxS => hconst x hxS a t ht_stop)
      (fun z => hdiff₂ z a)
      (fun x => hinc x a t ht1 ht_stop)
      Pxy hP0 hPx hPy
    have ht_le : (t : ℝ) ≤ (W.stop : ℝ) := by exact_mod_cast ht_stop.le
    have hmono : (1 / 2 : ℝ) * R ^ 2 * C₃ * (t : ℝ) * p.localTrace S₂ ≤
        (1 / 2 : ℝ) * R ^ 2 * C₃ * (W.stop : ℝ) * p.localTrace S₂ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht_le (by positivity)) htr_nn
    linarith
  unfold Pair.qbar
  rw [π.mean_sum Finset.univ, Finset.mul_sum]
  have ha_each : ∀ a : Fin Dim.d2.toNat,
      π.mean (fun I => HubbardFerro.scaleAvg W.n W.s (p.shifted Iᶜ R (p.bondForm W) a)) -
        ((1 / 2 : ℝ) * R ^ 2 * (B₂ + B₂') + (1 / 2 : ℝ) * R ^ 2 * C₃ * (W.stop : ℝ)) * p.localTrace S₂ ≤
      (1 + δ' / (2 * W.α)) *
        HubbardFerro.scaleAvg W.n W.s
          ((scalePair p (extProfile π) (extProfile_mem_Icc π)).shifted Finset.univ R
            ((scalePair p (extProfile π) (extProfile_mem_Icc π)).bondForm W) a) := by
    intro a
    have hmean_avg : π.mean (fun I => HubbardFerro.scaleAvg W.n W.s (p.shifted Iᶜ R (p.bondForm W) a)) =
        HubbardFerro.scaleAvg W.n W.s (fun t => π.mean (fun I => p.shifted Iᶜ R (p.bondForm W) a t)) := by
      unfold HubbardFerro.scaleAvg
      rw [π.mean_scale, π.mean_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [π.mean_scale, π.mean_sum]
    rw [hmean_avg]
    let A : ℝ := ((1 / 2 : ℝ) * R ^ 2 * (B₂ + B₂') + (1 / 2 : ℝ) * R ^ 2 * C₃ * (W.stop : ℝ)) * p.localTrace S₂
    have haff1 := HubbardTexture.scaleAvg_affine W.n W.s W.blocks W.first
      (fun t => π.mean (fun I => p.shifted Iᶜ R (p.bondForm W) a t)) 1 (-A)
    simp only [one_mul, ← sub_eq_add_neg] at haff1
    have haff2 := HubbardTexture.scaleAvg_affine W.n W.s W.blocks W.first
      ((scalePair p (extProfile π) (extProfile_mem_Icc π)).shifted Finset.univ R
        ((scalePair p (extProfile π) (extProfile_mem_Icc π)).bondForm W) a)
      (1 + δ' / (2 * W.α)) 0
    simp only [add_zero] at haff2
    change HubbardTexture.scaleAvg W.n W.s (fun t => π.mean (fun I => p.shifted Iᶜ R (p.bondForm W) a t)) - A ≤
      (1 + δ' / (2 * W.α)) *
        HubbardTexture.scaleAvg W.n W.s
          ((scalePair p (extProfile π) (extProfile_mem_Icc π)).shifted Finset.univ R
            ((scalePair p (extProfile π) (extProfile_mem_Icc π)).bondForm W) a)
    rw [← haff1, ← haff2]
    exact HubbardTexture.scaleAvg_mono W.n W.s fun t htlo hthi =>
      hshift_each a t (W.first.trans htlo) hthi
  have hsum_a := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin Dim.d2.toNat))) fun a _ => ha_each a
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_a
  have hd2 : (Dim.d2.toNat : ℝ) = 2 := rfl
  rw [hd2] at hsum_a
  linarith

/-- **Equation `(7.8)` applied to `scalePair p ψ hψ`**:
`(1 + δ' / (2 * W.α)) * (scalePair p (φ * ψ) _).qbar W R Finset.univ ≥ π.mean (fun I => (scalePair p ψ _).qbar W R Iᶜ) - (R² (B₂ + B₂') + R² C₃ W.stop) * p.localTrace S₂`. -/
theorem qbar_exterior_psi_mean_le_2d (π : Law (Region .d2 L)) (p : Pair .d2 L)
    (ψ : Sites .d2 L → ℝ) (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1)
    (W : Window) (hα : 0 < W.α) (R : ℝ)
    {δ' B₂ B₂' C₃ : ℝ} (hδ' : 0 ≤ δ') (hB₂ : 0 ≤ B₂) (hB₂' : 0 ≤ B₂') (hC₃ : 0 ≤ C₃)
    (S₂ : Region .d2 L)
    (hconst : ∀ x, x ∉ S₂ → ∀ a : Fin Dim.d2.toNat, ∀ t : ℕ, t < W.stop →
      extProfile π (x + (Pi.single a (t : ZMod L) : Sites .d2 L)) = extProfile π x ∧
      extProfile π (x - (Pi.single a (t : ZMod L) : Sites .d2 L)) = extProfile π x)
    (hdiff₂ : ∀ z : Sites .d2 L, ∀ a : Fin Dim.d2.toNat,
      |extProfile π (z + (Pi.single a 1 : Sites .d2 L)) ^ 2 +
        extProfile π (z - (Pi.single a 1 : Sites .d2 L)) ^ 2 -
        2 * extProfile π z ^ 2| ≤ B₂)
    (hinc : ∀ x : Sites .d2 L, ∀ a : Fin Dim.d2.toNat, ∀ t : ℕ, 1 ≤ t → t < W.stop →
      |extProfile π (x + (Pi.single a (t : ZMod L) : Sites .d2 L)) ^ 2 - extProfile π x ^ 2| ≤
        δ' * max (extProfile π x ^ 2)
          (extProfile π (x + (Pi.single a (t : ZMod L) : Sites .d2 L)) ^ 2) +
          (B₂' * (t : ℝ) ^ 2 + C₃ * (t : ℝ) ^ 3)) :
    let hφψ : ∀ x, extProfile π x * ψ x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
      ⟨mul_nonneg (extProfile_nonneg π x) (hψ x).1,
       (mul_le_of_le_one_right (extProfile_nonneg π x) (hψ x).2).trans (extProfile_le_one π x)⟩
    π.mean (fun I => (scalePair p ψ hψ).qbar W R Iᶜ) -
      (R ^ 2 * (B₂ + B₂') + R ^ 2 * C₃ * (W.stop : ℝ)) * p.localTrace S₂ ≤
      (1 + δ' / (2 * W.α)) *
        (scalePair p (fun x => extProfile π x * ψ x) hφψ).qbar W R Finset.univ := by
  intro hφψ
  have h1 := qbar_exterior_mean_le_2d π (scalePair p ψ hψ) W hα R hδ' hB₂ hB₂' hC₃ S₂ hconst hdiff₂ hinc
  rw [scalePair_scalePair] at h1
  have htr : (scalePair p ψ hψ).localTrace S₂ ≤ p.localTrace S₂ :=
    scalePair_localTrace_le p ψ hψ S₂
  have hcoeff : 0 ≤ R ^ 2 * (B₂ + B₂') + R ^ 2 * C₃ * (W.stop : ℝ) := by positivity
  linarith [mul_le_mul_of_nonneg_left htr hcoeff]

/-- Discrete 1D Taylor bound: `|f t - f 0 - t * (f 1 - f 0)| ≤ (t² / 2) * B` from uniform
second-difference bound `|f (k + 2) + f k - 2 * f (k + 1)| ≤ B`. -/
private lemma discrete_taylor_first_order (f : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hd2 : ∀ k : ℕ, |f (k + 2) + f k - 2 * f (k + 1)| ≤ B) :
    ∀ t : ℕ, |f t - f 0 - (t : ℝ) * (f 1 - f 0)| ≤ ((t : ℝ) ^ 2 / 2) * B := by
  have hstep : ∀ m : ℕ, |(f (m + 1) - f m) - (f 1 - f 0)| ≤ (m : ℝ) * B := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hid : (f (k + 2) - f (k + 1)) - (f 1 - f 0) =
          ((f (k + 1) - f k) - (f 1 - f 0)) + (f (k + 2) + f k - 2 * f (k + 1)) := by ring
      rw [hid]
      calc
        |((f (k + 1) - f k) - (f 1 - f 0)) + (f (k + 2) + f k - 2 * f (k + 1))|
          ≤ |(f (k + 1) - f k) - (f 1 - f 0)| + |f (k + 2) + f k - 2 * f (k + 1)| :=
            abs_add_le _ _
        _ ≤ (k : ℝ) * B + B := add_le_add ih (hd2 k)
        _ = ((k + 1 : ℕ) : ℝ) * B := by push_cast; ring
  have hsum_m : ∀ n : ℕ, (∑ m ∈ Finset.range n, (m : ℝ)) ≤ (n : ℝ) ^ 2 / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      push_cast
      nlinarith
  intro t
  have htel : f t - f 0 - (t : ℝ) * (f 1 - f 0) =
      ∑ m ∈ Finset.range t, ((f (m + 1) - f m) - (f 1 - f 0)) := by
    induction t with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]; push_cast; ring
  rw [htel]
  calc
    |∑ m ∈ Finset.range t, ((f (m + 1) - f m) - (f 1 - f 0))|
      ≤ ∑ m ∈ Finset.range t, |(f (m + 1) - f m) - (f 1 - f 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range t, (m : ℝ) * B := Finset.sum_le_sum fun m _ => hstep m
    _ = (∑ m ∈ Finset.range t, (m : ℝ)) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ ((t : ℝ) ^ 2 / 2) * B := mul_le_mul_of_nonneg_right (hsum_m t) hB

/-- **Equation `(7.8)` specialized to the actual Section 8 quartic surface law `π_I` on `T2 L`**:
derives the shift-`t` increment bound directly from `Quartic.section8_profile` + `CutQ2.young_four_thirds`,
with boundary error `(900 / s₁² + ((728³ / δ'² + 728) / s₁²) * (W.stop / q)) * p.localTrace S₂`
— completely free of `1 / δ'` blowup once `W.stop / q ≤ δ'²`! -/
theorem qbar_exterior_section8_2d {q m l : ℕ} (hL : 3 ≤ L) (hq : 2 ≤ q) (O : Region .d2 L)
    (p : Pair .d2 L) (ψ : Sites .d2 L → ℝ) (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1)
    (W : Window) (hα : 0 < W.α) {R δ' : ℝ} (hR : 0 < R) (hδ' : 0 < δ')
    (S₂ : Region .d2 L)
    (hconst : ∀ x, x ∉ S₂ → ∀ a : Fin Dim.d2.toNat, ∀ t : ℕ, t < W.stop →
      extProfile (CellSurface.section8Law m l (CellSurface.quarticShiftWeights_valid Dim.d2.toNat hq) O)
        (x + (Pi.single a (t : ZMod L) : Sites .d2 L)) =
        extProfile (CellSurface.section8Law m l (CellSurface.quarticShiftWeights_valid Dim.d2.toNat hq) O) x ∧
      extProfile (CellSurface.section8Law m l (CellSurface.quarticShiftWeights_valid Dim.d2.toNat hq) O)
        (x - (Pi.single a (t : ZMod L) : Sites .d2 L)) =
        extProfile (CellSurface.section8Law m l (CellSurface.quarticShiftWeights_valid Dim.d2.toNat hq) O) x) :
    let π := CellSurface.section8Law m l (CellSurface.quarticShiftWeights_valid Dim.d2.toNat hq) O
    let s₁ : ℝ := (q : ℝ) / R
    let hφψ : ∀ x, extProfile π x * ψ x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
      ⟨mul_nonneg (extProfile_nonneg π x) (hψ x).1,
       (mul_le_of_le_one_right (extProfile_nonneg π x) (hψ x).2).trans (extProfile_le_one π x)⟩
    π.mean (fun I => (scalePair p ψ hψ).qbar W R Iᶜ) -
      (900 / s₁ ^ 2 + ((728 ^ 3 / δ' ^ 2 + 728) / s₁ ^ 2) * ((W.stop : ℝ) / (q : ℝ))) *
        p.localTrace S₂ ≤
      (1 + δ' / (2 * W.α)) *
        (scalePair p (fun x => extProfile π x * ψ x) hφψ).qbar W R Finset.univ := by
  intro π s₁ hφψ
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨h47, _, haxis, _⟩ := WeakExchange.Quartic.section8_profile (d := .d2) hL hq m l O
  let B₂ : ℝ := 600 / (q : ℝ) ^ 2
  let B₂' : ℝ := 300 / (q : ℝ) ^ 2
  let C₃ : ℝ := (728 ^ 3 / δ' ^ 2 + 728) / (q : ℝ) ^ 3
  have hinc : ∀ x : Sites .d2 L, ∀ a : Fin Dim.d2.toNat, ∀ t : ℕ, 1 ≤ t → t < W.stop →
      |extProfile π (x + (Pi.single a (t : ZMod L) : Sites .d2 L)) ^ 2 - extProfile π x ^ 2| ≤
        δ' * max (extProfile π x ^ 2)
          (extProfile π (x + (Pi.single a (t : ZMod L) : Sites .d2 L)) ^ 2) +
          (B₂' * (t : ℝ) ^ 2 + C₃ * (t : ℝ) ^ 3) := by
    intro x a t ht1 _
    let e1 : Sites .d2 L := Pi.single a 1
    let g : ℕ → ℝ := fun k => extProfile π (x + k • e1) ^ 2
    have hgt : g t = extProfile π (x + (Pi.single a (t : ZMod L) : Sites .d2 L)) ^ 2 := by
      dsimp only [g, e1]; congr 2; funext j; by_cases hj : j = a <;> simp [hj]
    have hg0 : g 0 = extProfile π x ^ 2 := by simp [g]
    have hd2 : ∀ k : ℕ, |g (k + 2) + g k - 2 * g (k + 1)| ≤ B₂ := by
      intro k
      have hk2 : x + (k + 2) • e1 = (x + (k + 1) • e1) + e1 := by
        rw [add_nsmul, add_nsmul, one_nsmul, two_nsmul]; abel
      have hk0 : x + k • e1 = (x + (k + 1) • e1) - e1 := by
        rw [add_nsmul, one_nsmul]; abel
      dsimp only [g]
      rw [hk2, hk0]
      exact haxis (x + (k + 1) • e1) a
    have htay := discrete_taylor_first_order g (by positivity) hd2 t
    have hadj : (torusGraph 2 L).Adj x (x + e1) := by
      refine ⟨?_, a, Or.inl rfl⟩
      intro heq
      have h1 : (1 : ZMod L) = 0 := by
        have := congrFun heq a
        simpa [e1] using this.symm
      have hval := congrArg ZMod.val h1
      rw [ZMod.val_zero, ZMod.val_one'' (by omega : L ≠ 1)] at hval
      omega
    have h1step : |g 1 - g 0| ≤ 728 / (q : ℝ) * (extProfile π x ^ ((4 : ℝ) / 3) + 1 / (q : ℝ) ^ 2) := by
      simpa [g, e1] using h47 x (x + e1) hadj
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    have h1_le_t2 : 1 / (q : ℝ) ^ 2 ≤ ((t : ℝ) / (q : ℝ)) ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have hyoung := CutQ2.young_four_thirds (extProfile_nonneg π x)
      (show 0 ≤ (t : ℝ) / (q : ℝ) by positivity) (by norm_num : (0 : ℝ) ≤ 728) hδ'
    have hfirst : |(t : ℝ) * (g 1 - g 0)| ≤
        δ' * extProfile π x ^ 2 + C₃ * (t : ℝ) ^ 3 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t)]
      calc
        (t : ℝ) * |g 1 - g 0|
          ≤ (t : ℝ) * (728 / (q : ℝ) * (extProfile π x ^ ((4 : ℝ) / 3) + 1 / (q : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left h1step (by positivity)
        _ ≤ 728 * ((t : ℝ) / (q : ℝ)) * (extProfile π x ^ ((4 : ℝ) / 3) + ((t : ℝ) / (q : ℝ)) ^ 2) := by
            have heq : (t : ℝ) * (728 / (q : ℝ)) = 728 * ((t : ℝ) / (q : ℝ)) := by ring
            rw [← mul_assoc, heq]
            exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h1_le_t2) (by positivity)
        _ ≤ δ' * extProfile π x ^ 2 + (728 ^ 3 / δ' ^ 2 + 728) * ((t : ℝ) / (q : ℝ)) ^ 3 := hyoung
        _ = δ' * extProfile π x ^ 2 + C₃ * (t : ℝ) ^ 3 := by dsimp only [C₃]; ring
    have htri : |g t - g 0| ≤ |g t - g 0 - (t : ℝ) * (g 1 - g 0)| + |(t : ℝ) * (g 1 - g 0)| := by
      have : g t - g 0 = (g t - g 0 - (t : ℝ) * (g 1 - g 0)) + (t : ℝ) * (g 1 - g 0) := by ring
      conv_lhs => rw [this]
      exact abs_add_le _ _
    have hmax : δ' * extProfile π x ^ 2 ≤
        δ' * max (extProfile π x ^ 2)
          (extProfile π (x + (Pi.single a (t : ZMod L) : Sites .d2 L)) ^ 2) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hδ'.le
    have hB2' : ((t : ℝ) ^ 2 / 2) * B₂ = B₂' * (t : ℝ) ^ 2 := by dsimp only [B₂, B₂']; ring
    rw [← hgt, ← hg0] at hmax ⊢
    rw [← hg0] at hfirst
    linarith [htri, htay, hfirst, hmax, hB2']
  have hmain := qbar_exterior_psi_mean_le_2d π p ψ hψ W hα R hδ'.le (by positivity) (by positivity)
    (by positivity) S₂ hconst haxis hinc
  have hcoef_eq : R ^ 2 * (B₂ + B₂') + R ^ 2 * C₃ * (W.stop : ℝ) =
      900 / s₁ ^ 2 + ((728 ^ 3 / δ' ^ 2 + 728) / s₁ ^ 2) * ((W.stop : ℝ) / (q : ℝ)) := by
    dsimp only [B₂, B₂', C₃, s₁]
    field_simp [hR.ne', hq0.ne']
    ring
  rwa [hcoef_eq] at hmain

end SquareTJ.OutsideCut2D
