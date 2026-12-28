-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TruncatedPairMatrix
public import WeakExchange.TruncatedPairCollar
public import WeakExchange.TruncatedPairWeights
import Mathlib

/-!
# Finite-dimensional one-body collar construction and `Pair.Replacement` (Section 15.3)

Top-level assembly module for Section 15.3 (Proposition 15.1 after Lemma 15.3) on `(ℤ / Lℤ)^d`:
1. **Universal Lipschitz and difference bounds for `blochContraction` and `retainedFactor`**:
   * `sq2_blochContraction_sub_mulVec_le`: `‖(M(v₁) - M(v₂)) w‖² ≤ (Lϑ + 1)² |v₁ - v₂|² ‖w‖²`,
   * `retainedFactor_exterior_diff_le`: explicit column-summed difference bound on `Iᶜ` in terms
     of `∇(χ_S φ)`, `∇(𝒮 F)`, and `∇(𝒮 n)` weighted by `𝒮(siteMass p)`.
2. **Multiscale-to-nearest-neighbor telescoping inequalities**:
   * `multiscale_scalar_le_nn`: global torus multiscale difference sum bounded by `R²` times the
     nearest-neighbor bond difference sum,
   * `multiscale_factor_region_le_nn`: multiscale difference sum of any factor `F` on `Y` bounded
     by `R²` times the nearest-neighbor bond sum on `thicken d (W.stop : ℝ) Y`.
3. **Hot-cube capping, `Law.mean` concavity, and spin-direction selection**:
   * `Law.mean_min_le`, `Law.exists_le_mean`, `hot_cap_split`, and `hot_or_cold_bracket_le`,
   * assembling the Section 14.3 / 15.3 surface expectations into `∑_{z ∈ surfaceCubes} K.price`.
4. **Actual `Pair.Replacement` theorems**:
   * `replacement_of_collarDatum` and `eventually_replacement_of_collarDatum`,
   * `concrete_whitney_preserves_and_joinsSea` (unconditional `Pair.preserves` and `Pair.joinsSea`
     for the concrete Whitney + Section 15.3 collar construction),
   * `replacement_of_section15_bounds` and `eventually_replacement_of_section15_bounds`,
     producing actual `Pair.Replacement W K μ η C₁ C₂ Cw ε ξ q O π p` from the explicit
     Lemma 15.2--15.3 near-surface, Equation (15.1) cutoff, and local cell bounds.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace TruncatedPair

open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-! ## Section 1: Universal Lipschitz bound for `blochContraction` and `retainedFactor` -/

section ContractionLipschitz

lemma sq2_blochProj_contracts {u : Fin 3 → ℝ} (hu : ∑ a : Fin 3, (u a) ^ 2 = 1) (w : Spinor) :
    sq2 (blochProj u *ᵥ w) ≤ sq2 w := by
  have h := HubbardPlane.sq2_sub_proj (blochProj_isProj hu) w
  apply sub_nonneg.mp
  change 0 ≤ HubbardPlane.sq2 w - HubbardPlane.sq2 (blochProj u *ᵥ w)
  rw [← h]
  exact HubbardTexture.sq2_nonneg _

lemma sq2_blochContraction_mulVec_le {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsRadialCutoff ϑ Lϑ)
    (v : Fin 3 → ℝ) (w : Spinor) :
    sq2 (blochContraction ϑ v *ᵥ w) ≤ sq2 w := by
  unfold blochContraction
  by_cases hv : euclidNorm3 v ≤ 1 / 2
  · rw [ite_eq_left hv, Matrix.zero_mulVec, (sq2_eq_zero_iff 0).mpr rfl]
    exact HubbardTexture.sq2_nonneg w
  · rw [ite_eq_right hv, Matrix.smul_mulVec, sq2_smul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    have hpos : 0 < euclidNorm3 v := by linarith
    have h0 := hϑ.nonneg (euclidNorm3 v)
    have h1 := hϑ.le_one (euclidNorm3 v)
    have hsq1 : (ϑ (euclidNorm3 v)) ^ 2 ≤ 1 := by nlinarith
    have hproj := sq2_blochProj_contracts (unitVec3_norm_sq hpos) w
    nlinarith [HubbardTexture.sq2_nonneg (blochProj ((euclidNorm3 v)⁻¹ • v) *ᵥ w)]

lemma sq2_add_le_of_bounds {u₁ u₂ : Spinor} {a₁ a₂ D : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hD : 0 ≤ D)
    (h₁ : sq2 u₁ ≤ a₁ ^ 2 * D) (h₂ : sq2 u₂ ≤ a₂ ^ 2 * D) :
    sq2 (u₁ + u₂) ≤ (a₁ + a₂) ^ 2 * D := by
  have htri : sq2 (u₁ + u₂) ≤ sq2 u₁ + sq2 u₂ + 2 * Real.sqrt (sq2 u₁ * sq2 u₂) := by
    have hn0 : ‖(u₁ + u₂) 0‖ ≤ ‖u₁ 0‖ + ‖u₂ 0‖ := norm_add_le _ _
    have hn1 : ‖(u₁ + u₂) 1‖ ≤ ‖u₁ 1‖ + ‖u₂ 1‖ := norm_add_le _ _
    have hs0 : ‖(u₁ + u₂) 0‖ ^ 2 ≤ (‖u₁ 0‖ + ‖u₂ 0‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn0 2
    have hs1 : ‖(u₁ + u₂) 1‖ ^ 2 ≤ (‖u₁ 1‖ + ‖u₂ 1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn1 2
    have hcs : (‖u₁ 0‖ * ‖u₂ 0‖ + ‖u₁ 1‖ * ‖u₂ 1‖) ^ 2 ≤ sq2 u₁ * sq2 u₂ := by
      simp only [sq2, Fin.sum_univ_two]
      nlinarith [sq_nonneg (‖u₁ 0‖ * ‖u₂ 1‖ - ‖u₁ 1‖ * ‖u₂ 0‖)]
    have hcross : ‖u₁ 0‖ * ‖u₂ 0‖ + ‖u₁ 1‖ * ‖u₂ 1‖ ≤ Real.sqrt (sq2 u₁ * sq2 u₂) := by
      have hsq := Real.sqrt_le_sqrt hcs
      rwa [Real.sqrt_sq (by positivity)] at hsq
    have hu_add : sq2 (u₁ + u₂) = ‖(u₁ + u₂) 0‖ ^ 2 + ‖(u₁ + u₂) 1‖ ^ 2 := by
      simp [sq2, Fin.sum_univ_two]
    have hu1 : sq2 u₁ = ‖u₁ 0‖ ^ 2 + ‖u₁ 1‖ ^ 2 := by
      simp [sq2, Fin.sum_univ_two]
    have hu2 : sq2 u₂ = ‖u₂ 0‖ ^ 2 + ‖u₂ 1‖ ^ 2 := by
      simp [sq2, Fin.sum_univ_two]
    nlinarith [hs0, hs1, hcross, hu_add, hu1, hu2]
  have hprod : Real.sqrt (sq2 u₁ * sq2 u₂) ≤ a₁ * a₂ * D := by
    have hmul : sq2 u₁ * sq2 u₂ ≤ (a₁ * a₂ * D) ^ 2 := by
      have hm := mul_le_mul h₁ h₂ (HubbardTexture.sq2_nonneg u₂) (by positivity)
      refine hm.trans (le_of_eq ?_)
      ring
    have hsq := Real.sqrt_le_sqrt hmul
    rwa [Real.sqrt_sq (by positivity)] at hsq
  nlinarith

/-- Exact radial-angular decomposition in `ℝ³`: for `r₁ = |v₁| > 0` and `r₂ = |v₂| > 0`,
`|v₁ - v₂|² = (r₁ - r₂)² + r₁ r₂ |v₁ / r₁ - v₂ / r₂|²`. -/
lemma radial_unit_sub_sq_identity {v₁ v₂ : Fin 3 → ℝ}
    (hr₁ : 0 < euclidNorm3 v₁) (hr₂ : 0 < euclidNorm3 v₂) :
    (∑ a : Fin 3, (v₁ a - v₂ a) ^ 2) =
      (euclidNorm3 v₁ - euclidNorm3 v₂) ^ 2 +
        euclidNorm3 v₁ * euclidNorm3 v₂ *
          ∑ a : Fin 3, (((euclidNorm3 v₁)⁻¹ • v₁) a - ((euclidNorm3 v₂)⁻¹ • v₂) a) ^ 2 := by
  set r₁ := euclidNorm3 v₁
  set r₂ := euclidNorm3 v₂
  have h1 : r₁ ^ 2 = ∑ a : Fin 3, (v₁ a) ^ 2 := euclidNorm3_sq v₁
  have h2 : r₂ ^ 2 = ∑ a : Fin 3, (v₂ a) ^ 2 := euclidNorm3_sq v₂
  simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at h1 h2 ⊢
  field_simp [hr₁.ne', hr₂.ne']
  nlinarith

/-- **Lemma 10.1 Universal Bloch Contraction Lipschitz Bound**:
`‖(blochContraction ϑ v₁ - blochContraction ϑ v₂) w‖² ≤ (Lϑ + 1)² |v₁ - v₂|² ‖w‖²`. -/
theorem sq2_blochContraction_sub_mulVec_le {ϑ : ℝ → ℝ} {Lϑ : ℝ}
    (hϑ : IsRadialCutoff ϑ Lϑ) (hLϑ : 0 ≤ Lϑ) (v₁ v₂ : Fin 3 → ℝ) (w : Spinor) :
    sq2 ((blochContraction ϑ v₁ - blochContraction ϑ v₂) *ᵥ w) ≤
      (Lϑ + 1) ^ 2 * (∑ a : Fin 3, (v₁ a - v₂ a) ^ 2) * sq2 w := by
  set r₁ := euclidNorm3 v₁
  set r₂ := euclidNorm3 v₂
  set d_sq := ∑ a : Fin 3, (v₁ a - v₂ a) ^ 2
  have hd_nn : 0 ≤ d_sq := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw_nn : 0 ≤ sq2 w := HubbardTexture.sq2_nonneg w
  have hr_diff_sq : (r₁ - r₂) ^ 2 ≤ d_sq := by
    have h := abs_euclidNorm3_sub_le v₁ v₂
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, euclidNorm3_sq] at hsq
    simpa [r₁, r₂, d_sq] using hsq
  have hϑ_diff_sq : (ϑ r₁ - ϑ r₂) ^ 2 ≤ Lϑ ^ 2 * d_sq := by
    have hlip := hϑ.lip r₁ r₂
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
    rw [sq_abs, mul_pow, sq_abs] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_left hr_diff_sq (sq_nonneg Lϑ))
  by_cases h1 : r₁ ≤ 1 / 2
  · by_cases h2 : r₂ ≤ 1 / 2
    · have hm1 : blochContraction ϑ v₁ = 0 := by unfold blochContraction; exact ite_eq_left h1
      have hm2 : blochContraction ϑ v₂ = 0 := by unfold blochContraction; exact ite_eq_left h2
      rw [hm1, hm2, sub_self, Matrix.zero_mulVec, (sq2_eq_zero_iff 0).mpr rfl]
      positivity
    · have hr₂_pos : 0 < r₂ := by linarith
      have hm1 : blochContraction ϑ v₁ = 0 := by unfold blochContraction; exact ite_eq_left h1
      have hm2 : blochContraction ϑ v₂ = ((ϑ r₂ : ℝ) : ℂ) • blochProj (r₂⁻¹ • v₂) := by
        unfold blochContraction; exact ite_eq_right h2
      have hϑ₁ : ϑ r₁ = 0 := hϑ.zero_of_le_half r₁ h1
      rw [hm1, hm2, zero_sub, Matrix.neg_mulVec, Matrix.smul_mulVec]
      have hneg : sq2 (-(((ϑ r₂ : ℝ) : ℂ) • (blochProj (r₂⁻¹ • v₂) *ᵥ w))) =
          (ϑ r₂) ^ 2 * sq2 (blochProj (r₂⁻¹ • v₂) *ᵥ w) := by
        have hneg_sq : ∀ u : Spinor, sq2 (-u) = sq2 u := fun u => by simp [sq2]
        rw [hneg_sq, sq2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hneg]
      have hϑ₂_sq : (ϑ r₂) ^ 2 ≤ Lϑ ^ 2 * d_sq := by simpa [hϑ₁] using hϑ_diff_sq
      have hproj := sq2_blochProj_contracts (unitVec3_norm_sq hr₂_pos) w
      have hL_le : Lϑ ^ 2 ≤ (Lϑ + 1) ^ 2 := by nlinarith
      calc (ϑ r₂) ^ 2 * sq2 (blochProj (r₂⁻¹ • v₂) *ᵥ w)
          ≤ (Lϑ ^ 2 * d_sq) * sq2 w :=
            mul_le_mul hϑ₂_sq hproj (HubbardTexture.sq2_nonneg _) (by positivity)
        _ ≤ (Lϑ + 1) ^ 2 * d_sq * sq2 w := by
            nlinarith [mul_nonneg hd_nn hw_nn]
  · by_cases h2 : r₂ ≤ 1 / 2
    · have hr₁_pos : 0 < r₁ := by linarith
      have hm1 : blochContraction ϑ v₁ = ((ϑ r₁ : ℝ) : ℂ) • blochProj (r₁⁻¹ • v₁) := by
        unfold blochContraction; exact ite_eq_right h1
      have hm2 : blochContraction ϑ v₂ = 0 := by unfold blochContraction; exact ite_eq_left h2
      have hϑ₂ : ϑ r₂ = 0 := hϑ.zero_of_le_half r₂ h2
      rw [hm1, hm2, sub_zero, Matrix.smul_mulVec, sq2_smul, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      have hϑ₁_sq : (ϑ r₁) ^ 2 ≤ Lϑ ^ 2 * d_sq := by simpa [hϑ₂] using hϑ_diff_sq
      have hproj := sq2_blochProj_contracts (unitVec3_norm_sq hr₁_pos) w
      have hL_le : Lϑ ^ 2 ≤ (Lϑ + 1) ^ 2 := by nlinarith
      calc (ϑ r₁) ^ 2 * sq2 (blochProj (r₁⁻¹ • v₁) *ᵥ w)
          ≤ (Lϑ ^ 2 * d_sq) * sq2 w :=
            mul_le_mul hϑ₁_sq hproj (HubbardTexture.sq2_nonneg _) (by positivity)
        _ ≤ (Lϑ + 1) ^ 2 * d_sq * sq2 w := by
            nlinarith [mul_nonneg hd_nn hw_nn]
    · have hr₁_gt : 1 / 2 < r₁ := lt_of_not_ge h1
      have hr₂_gt : 1 / 2 < r₂ := lt_of_not_ge h2
      have hr₁_pos : 0 < r₁ := by linarith
      have hr₂_pos : 0 < r₂ := by linarith
      have hm1 : blochContraction ϑ v₁ = ((ϑ r₁ : ℝ) : ℂ) • blochProj (r₁⁻¹ • v₁) := by
        unfold blochContraction; exact ite_eq_right h1
      have hm2 : blochContraction ϑ v₂ = ((ϑ r₂ : ℝ) : ℂ) • blochProj (r₂⁻¹ • v₂) := by
        unfold blochContraction; exact ite_eq_right h2
      set u₁ := r₁⁻¹ • v₁
      set u₂ := r₂⁻¹ • v₂
      let z₁ : Spinor := ((ϑ r₁ - ϑ r₂ : ℝ) : ℂ) • (blochProj u₁ *ᵥ w)
      let z₂ : Spinor := ((ϑ r₂ : ℝ) : ℂ) • (blochProj u₁ *ᵥ w - blochProj u₂ *ᵥ w)
      have hsplit : (blochContraction ϑ v₁ - blochContraction ϑ v₂) *ᵥ w = z₁ + z₂ := by
        rw [hm1, hm2, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
        funext i
        simp only [z₁, z₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Complex.ofReal_sub]
        ring
      rw [hsplit]
      have hz₁ : sq2 z₁ ≤ Lϑ ^ 2 * (d_sq * sq2 w) := by
        dsimp only [z₁]
        rw [sq2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hproj := sq2_blochProj_contracts (unitVec3_norm_sq hr₁_pos) w
        calc (ϑ r₁ - ϑ r₂) ^ 2 * sq2 (blochProj u₁ *ᵥ w)
            ≤ (Lϑ ^ 2 * d_sq) * sq2 w :=
              mul_le_mul hϑ_diff_sq hproj (HubbardTexture.sq2_nonneg _) (by positivity)
          _ = Lϑ ^ 2 * (d_sq * sq2 w) := by ring
      have hz₂ : sq2 z₂ ≤ 1 ^ 2 * (d_sq * sq2 w) := by
        dsimp only [z₂]
        rw [sq2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          sq2_blochProj_sub_mulVec u₁ u₂ w]
        have hϑ₂_0 := hϑ.nonneg r₂
        have hϑ₂_1 := hϑ.le_one r₂
        have hϑ₂_sq : (ϑ r₂) ^ 2 ≤ 1 := by nlinarith
        have hrad := radial_unit_sub_sq_identity hr₁_pos hr₂_pos
        have hu_diff : (1 / 4 : ℝ) * (∑ a : Fin 3, (u₁ a - u₂ a) ^ 2) ≤ d_sq := by
          have hprod_ge : (1 / 4 : ℝ) ≤ r₁ * r₂ := by nlinarith
          have hu_nn : 0 ≤ ∑ a : Fin 3, (u₁ a - u₂ a) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hle1 : (1 / 4 : ℝ) * (∑ a : Fin 3, (u₁ a - u₂ a) ^ 2) ≤
              (r₁ * r₂) * (∑ a : Fin 3, (u₁ a - u₂ a) ^ 2) :=
            mul_le_mul_of_nonneg_right hprod_ge hu_nn
          dsimp only [d_sq, r₁, r₂, u₁, u₂] at hrad hle1 ⊢
          nlinarith [sq_nonneg (euclidNorm3 v₁ - euclidNorm3 v₂)]
        calc (ϑ r₂) ^ 2 * ((1 / 4 : ℝ) * (∑ a : Fin 3, (u₁ a - u₂ a) ^ 2) * sq2 w)
            ≤ 1 * (d_sq * sq2 w) :=
              mul_le_mul hϑ₂_sq (mul_le_mul_of_nonneg_right hu_diff hw_nn)
                (by positivity) zero_le_one
          _ = 1 ^ 2 * (d_sq * sq2 w) := by ring
      have hcomb := sq2_add_le_of_bounds hLϑ zero_le_one (mul_nonneg hd_nn hw_nn) hz₁ hz₂
      refine hcomb.trans (le_of_eq ?_)
      ring

/-- **Section 10 / 15.3 Exterior Difference Bound for `retainedFactor`**:
bounds `∑_k ‖(A F)(y, ·)_k - (A F)(x, ·)_k‖²` for `x, y ∈ Iᶜ` explicitly by the scalar weight
difference, the smoothed factor difference `𝒮 F`, and the smoothed Bloch direction difference `𝒮 n`. -/
theorem retainedFactor_exterior_diff_le {d : Dim} {L : ℕ} [NeZero L]
    {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsRadialCutoff ϑ Lϑ) (hLϑ : 0 ≤ Lϑ)
    {I : Region d L} {S : Sites d L → Sites d L → ℝ} (hS : IsSubMarkovKernel Iᶜ S)
    (χ_S φ : Sites d L → ℝ) (p : Pair d L)
    {x y : Sites d L} (hx : x ∈ Iᶜ) (hy : y ∈ Iᶜ) :
    (∑ k : Orb d L, sq2 (factorDelta (retainedFactor ϑ I S χ_S φ p) x y k)) ≤
      3 * (χ_S y * φ y - χ_S x * φ x) ^ 2 *
        (∑ z ∈ Iᶜ, S y z * ∑ i : Fin 2, (p.Γ (z, i) (z, i)).re) +
      3 * (χ_S x * φ x) ^ 2 *
        (∑ k : Orb d L, sq2 (smoothedCol Iᶜ S p k y - smoothedCol Iᶜ S p k x)) +
      3 * (Lϑ + 1) ^ 2 * (χ_S x * φ x) ^ 2 *
        (∑ a : Fin 3, (smoothedBloch Iᶜ S p.χ y a - smoothedBloch Iᶜ S p.χ x a) ^ 2) *
        (∑ z ∈ Iᶜ, S x z * ∑ i : Fin 2, (p.Γ (z, i) (z, i)).re) := by
  have hsq2_3 : ∀ u₁ u₂ u₃ : Spinor,
      sq2 (u₁ + u₂ + u₃) ≤ 3 * sq2 u₁ + 3 * sq2 u₂ + 3 * sq2 u₃ := by
    intro u₁ u₂ u₃
    have h1d : ∀ z₁ z₂ z₃ : ℂ,
        ‖z₁ + z₂ + z₃‖ ^ 2 ≤ 3 * ‖z₁‖ ^ 2 + 3 * ‖z₂‖ ^ 2 + 3 * ‖z₃‖ ^ 2 := by
      intro z₁ z₂ z₃
      have htri : ‖z₁ + z₂ + z₃‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖), sq_nonneg (‖z₁‖ - ‖z₃‖), sq_nonneg (‖z₂‖ - ‖z₃‖)]
    simp only [sq2, Fin.sum_univ_two, Pi.add_apply]
    linarith [h1d (u₁ 0) (u₂ 0) (u₃ 0), h1d (u₁ 1) (u₂ 1) (u₃ 1)]
  have hsmooth_jensen : ∀ w ∈ Iᶜ,
      (∑ k : Orb d L, sq2 (smoothedCol Iᶜ S p k w)) ≤
        ∑ z ∈ Iᶜ, S w z * ∑ i : Fin 2, (p.Γ (z, i) (z, i)).re := by
    intro w hw
    have hk_le : ∀ k : Orb d L,
        sq2 (smoothedCol Iᶜ S p k w) ≤
          ∑ z ∈ Iᶜ, S w z * sq2 (fun i => p.F (z, i) k) := by
      intro k
      dsimp only [sq2, smoothedCol]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm (s := Iᶜ)]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : ‖∑ z ∈ Iᶜ, (S w z : ℂ) * p.F (z, i) k‖ ≤
          ∑ z ∈ Iᶜ, S w z * ‖p.F (z, i) k‖ := by
        refine (norm_sum_le Iᶜ _).trans (Finset.sum_le_sum fun z _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS.nonneg w z)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Iᶜ
        (fun z => Real.sqrt (S w z)) (fun z => Real.sqrt (S w z) * ‖p.F (z, i) k‖)
      have hc1 : (∑ z ∈ Iᶜ, Real.sqrt (S w z) * (Real.sqrt (S w z) * ‖p.F (z, i) k‖)) =
          ∑ z ∈ Iᶜ, S w z * ‖p.F (z, i) k‖ :=
        Finset.sum_congr rfl fun z _ => by
          rw [← mul_assoc, ← sq, Real.sq_sqrt (hS.nonneg w z)]
      have hc2 : (∑ z ∈ Iᶜ, Real.sqrt (S w z) ^ 2) = ∑ z ∈ Iᶜ, S w z :=
        Finset.sum_congr rfl fun z _ => Real.sq_sqrt (hS.nonneg w z)
      have hc3 : (∑ z ∈ Iᶜ, (Real.sqrt (S w z) * ‖p.F (z, i) k‖) ^ 2) =
          ∑ z ∈ Iᶜ, S w z * ‖p.F (z, i) k‖ ^ 2 :=
        Finset.sum_congr rfl fun z _ => by rw [mul_pow, Real.sq_sqrt (hS.nonneg w z)]
      rw [hc1, hc2, hc3] at hcs
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (hcs.trans ?_)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hS.row_sum_le_one w hw)
        (Finset.sum_nonneg fun z _ => mul_nonneg (hS.nonneg w z) (sq_nonneg _))
    calc (∑ k : Orb d L, sq2 (smoothedCol Iᶜ S p k w))
        ≤ ∑ k : Orb d L, ∑ z ∈ Iᶜ, S w z * sq2 (fun i => p.F (z, i) k) :=
          Finset.sum_le_sum fun k _ => hk_le k
      _ = ∑ z ∈ Iᶜ, S w z * ∑ i : Fin 2, (p.Γ (z, i) (z, i)).re := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.mul_sum, p.row_identity z]
  have hcol : ∀ k : Orb d L,
      sq2 (factorDelta (retainedFactor ϑ I S χ_S φ p) x y k) ≤
        3 * (χ_S y * φ y - χ_S x * φ x) ^ 2 * sq2 (smoothedCol Iᶜ S p k y) +
        3 * (χ_S x * φ x) ^ 2 * sq2 (smoothedCol Iᶜ S p k y - smoothedCol Iᶜ S p k x) +
        3 * (Lϑ + 1) ^ 2 * (χ_S x * φ x) ^ 2 *
          (∑ a : Fin 3, (smoothedBloch Iᶜ S p.χ y a - smoothedBloch Iᶜ S p.χ x a) ^ 2) *
          sq2 (smoothedCol Iᶜ S p k x) := by
    intro k
    set Mx := blochContraction ϑ (smoothedBloch Iᶜ S p.χ x)
    set My := blochContraction ϑ (smoothedBloch Iᶜ S p.χ y)
    set ux := smoothedCol Iᶜ S p k x
    set uy := smoothedCol Iᶜ S p k y
    let u₁ : Spinor := ((χ_S y * φ y - χ_S x * φ x : ℝ) : ℂ) • (My *ᵥ uy)
    let u₂ : Spinor := ((χ_S x * φ x : ℝ) : ℂ) • (My *ᵥ (uy - ux))
    let u₃ : Spinor := ((χ_S x * φ x : ℝ) : ℂ) • ((My - Mx) *ᵥ ux)
    have hsplit : factorDelta (retainedFactor ϑ I S χ_S φ p) x y k = u₁ + u₂ + u₃ := by
      funext i
      simp only [factorDelta,
        retainedFactor_apply_of_mem_exterior ϑ I S χ_S φ p hy i k,
        retainedFactor_apply_of_mem_exterior ϑ I S χ_S φ p hx i k,
        u₁, u₂, u₃, Mx, My, ux, uy, Matrix.mulVec_sub, Matrix.sub_mulVec,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub]
      ring
    rw [hsplit]
    have hb₁ : sq2 u₁ ≤ (χ_S y * φ y - χ_S x * φ x) ^ 2 * sq2 uy := by
      dsimp only [u₁]
      rw [sq2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_left (sq2_blochContraction_mulVec_le hϑ _ uy) (sq_nonneg _)
    have hb₂ : sq2 u₂ ≤ (χ_S x * φ x) ^ 2 * sq2 (uy - ux) := by
      dsimp only [u₂]
      rw [sq2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_left (sq2_blochContraction_mulVec_le hϑ _ (uy - ux)) (sq_nonneg _)
    have hb₃ : sq2 u₃ ≤ (χ_S x * φ x) ^ 2 *
        ((Lϑ + 1) ^ 2 *
          (∑ a : Fin 3, (smoothedBloch Iᶜ S p.χ y a - smoothedBloch Iᶜ S p.χ x a) ^ 2) *
          sq2 ux) := by
      dsimp only [u₃]
      rw [sq2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_left
        (sq2_blochContraction_sub_mulVec_le hϑ hLϑ _ _ ux) (sq_nonneg _)
    linarith [hsq2_3 u₁ u₂ u₃, hb₁, hb₂, hb₃]
  calc (∑ k : Orb d L, sq2 (factorDelta (retainedFactor ϑ I S χ_S φ p) x y k))
      ≤ ∑ k : Orb d L,
          (3 * (χ_S y * φ y - χ_S x * φ x) ^ 2 * sq2 (smoothedCol Iᶜ S p k y) +
           3 * (χ_S x * φ x) ^ 2 * sq2 (smoothedCol Iᶜ S p k y - smoothedCol Iᶜ S p k x) +
           3 * (Lϑ + 1) ^ 2 * (χ_S x * φ x) ^ 2 *
             (∑ a : Fin 3, (smoothedBloch Iᶜ S p.χ y a - smoothedBloch Iᶜ S p.χ x a) ^ 2) *
             sq2 (smoothedCol Iᶜ S p k x)) :=
        Finset.sum_le_sum fun k _ => hcol k
    _ = 3 * (χ_S y * φ y - χ_S x * φ x) ^ 2 * (∑ k : Orb d L, sq2 (smoothedCol Iᶜ S p k y)) +
        3 * (χ_S x * φ x) ^ 2 *
          (∑ k : Orb d L, sq2 (smoothedCol Iᶜ S p k y - smoothedCol Iᶜ S p k x)) +
        3 * (Lϑ + 1) ^ 2 * (χ_S x * φ x) ^ 2 *
          (∑ a : Fin 3, (smoothedBloch Iᶜ S p.χ y a - smoothedBloch Iᶜ S p.χ x a) ^ 2) *
          (∑ k : Orb d L, sq2 (smoothedCol Iᶜ S p k x)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by
        have hjy := hsmooth_jensen y hy
        have hjx := hsmooth_jensen x hx
        have hnn1 : 0 ≤ 3 * (χ_S y * φ y - χ_S x * φ x) ^ 2 := by positivity
        have hnn3 : 0 ≤ 3 * (Lϑ + 1) ^ 2 * (χ_S x * φ x) ^ 2 *
            (∑ a : Fin 3, (smoothedBloch Iᶜ S p.χ y a - smoothedBloch Iᶜ S p.χ x a) ^ 2) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        linarith [mul_le_mul_of_nonneg_left hjy hnn1, mul_le_mul_of_nonneg_left hjx hnn3]

end ContractionLipschitz

/-! ## Section 2: Multiscale-to-nearest-neighbor telescoping inequalities -/

section Telescoping

lemma scaleAvg_const_eq {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (c : ℝ) :
    scaleAvg n₀ s₀ (fun _ => c) = c := by
  have hn_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hs_pos : (0 : ℝ) < (s₀ : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
  unfold scaleAvg
  have hinner : ∀ i ∈ Finset.range n₀,
      1 / ((2 : ℝ) ^ i * (s₀ : ℝ)) *
        (∑ _s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), c) = c := by
    intro i _
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hsub : 2 ^ (i + 1) * s₀ - 2 ^ i * s₀ = 2 ^ i * s₀ := by
      have h2 : 2 ^ (i + 1) * s₀ = 2 ^ i * s₀ + 2 ^ i * s₀ := by ring
      omega
    rw [hsub]
    have hcast : ((2 ^ i * s₀ : ℕ) : ℝ) = (2 : ℝ) ^ i * (s₀ : ℝ) := by push_cast; ring
    rw [hcast, ← mul_assoc, one_div_mul_cancel (mul_pos (pow_pos zero_lt_two i) hs_pos).ne',
      one_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← mul_assoc, one_div_mul_cancel hn_pos.ne', one_mul]

lemma scaleAvg_mono_window (W : Window) {φ₁ φ₂ : ℕ → ℝ}
    (hle : ∀ t, W.s ≤ t → t < W.stop → φ₁ t ≤ φ₂ t) :
    scaleAvg W.n W.s φ₁ ≤ scaleAvg W.n W.s φ₂ := by
  unfold scaleAvg Window.stop at *
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => ?_) (by positivity)
  have hi_lt : i < W.n := Finset.mem_range.mp hi
  rcases Finset.mem_Ico.mp ht with ⟨ht_lo, ht_hi⟩
  have hlo : W.s ≤ t := by
    have h1 : 1 * W.s ≤ 2 ^ i * W.s := Nat.mul_le_mul_right W.s Nat.one_le_two_pow
    omega
  have hhi : t < 2 ^ W.n * W.s :=
    lt_of_lt_of_le ht_hi
      (Nat.mul_le_mul_right W.s (Nat.pow_le_pow_right (by norm_num) (by omega)))
  exact hle t hlo hhi

lemma torusMaxDist_add_single_le {d : Dim} {L : ℕ}
    (x : Sites d L) (a : Fin d.toNat) (j : ℕ) :
    torusMaxDist (x + Pi.single a (j : ZMod L)) x ≤ j := by
  unfold torusMaxDist
  refine Finset.sup_le fun b _ => ?_
  by_cases hba : b = a
  · subst hba
    simp only [Pi.add_apply, Pi.single_eq_same, add_sub_cancel_left]
    refine (min_le_left _ _).trans ?_
    rw [ZMod.val_natCast]
    exact Nat.mod_le j L
  · simp [Pi.add_apply, Pi.single_eq_of_ne hba]

lemma add_single_succ_eq {d : Dim} {L : ℕ} [NeZero L]
    (x : Sites d L) (a : Fin d.toNat) (j : ℕ) :
    x + Pi.single a (((j + 1 : ℕ) : ZMod L)) =
      (x + Pi.single a (j : ZMod L)) + Pi.single a (1 : ZMod L) := by
  funext b
  by_cases hba : b = a
  · subst hba
    simp [Nat.cast_add, add_assoc]
  · simp [Pi.single_eq_of_ne hba]

private lemma sum_translate_le {d : Dim} {L : ℕ}
    (Z Z' : Region d L) (v : Sites d L)
    (hv : ∀ x ∈ Z, x + v ∈ Z') (φ : Sites d L → ℝ) (hφ : ∀ y, 0 ≤ φ y) :
    (∑ x ∈ Z, φ (x + v)) ≤ ∑ y ∈ Z', φ y := by
  have hinj : Set.InjOn (fun x : Sites d L => x + v) (Z : Set (Sites d L)) :=
    fun _ _ _ _ h => add_right_cancel h
  have himg : Z.image (fun x : Sites d L => x + v) ⊆ Z' := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact hv x hx
  rw [← Finset.sum_image (f := φ) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg himg fun y _ _ => hφ y

private lemma sum_region_step_le {d : Dim} {L : ℕ} [NeZero L]
    (Y Y' : Region d L) (a : Fin d.toNat) {t : ℕ} (ht1 : 1 ≤ t)
    (hmem : ∀ x ∈ Y, ∀ j ∈ Finset.range t, x + Pi.single a (j : ZMod L) ∈ Y')
    (D : Sites d L → Sites d L → ℝ)
    (hD_nn : ∀ z, 0 ≤ D z (z + Pi.single a (1 : ZMod L)))
    (htel : ∀ x ∈ Y,
      D x (x + Pi.single a (t : ZMod L)) / (t : ℝ) ^ 2 ≤
        (1 / (t : ℝ)) * ∑ j ∈ Finset.range t,
          D (x + Pi.single a (j : ZMod L))
            ((x + Pi.single a (j : ZMod L)) + Pi.single a (1 : ZMod L))) :
    (1 / (t : ℝ) ^ 2) * (∑ x ∈ Y, D x (x + Pi.single a (t : ZMod L))) ≤
      ∑ z ∈ Y', D z (z + Pi.single a (1 : ZMod L)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ht1)
  let step (z : Sites d L) : ℝ := D z (z + Pi.single a (1 : ZMod L))
  let g (x : Sites d L) (j : ℕ) : ℝ := step (x + Pi.single a (j : ZMod L))
  have h1 : (1 / (t : ℝ) ^ 2) * (∑ x ∈ Y, D x (x + Pi.single a (t : ZMod L))) ≤
      ∑ x ∈ Y, (1 / (t : ℝ)) * ∑ j ∈ Finset.range t, g x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hdiv : (1 / (t : ℝ) ^ 2) * D x (x + Pi.single a (t : ZMod L)) =
        D x (x + Pi.single a (t : ZMod L)) / (t : ℝ) ^ 2 := by ring
    rw [hdiv]
    exact htel x hx
  have h2 : (∑ x ∈ Y, (1 / (t : ℝ)) * ∑ j ∈ Finset.range t, g x j) =
      (1 / (t : ℝ)) * ∑ j ∈ Finset.range t, ∑ x ∈ Y, g x j := by
    rw [← Finset.mul_sum]
    exact congrArg ((1 / (t : ℝ)) * ·) (Finset.sum_comm (f := g))
  have h3 : (1 / (t : ℝ)) * (∑ j ∈ Finset.range t, ∑ x ∈ Y, g x j) ≤
      (1 / (t : ℝ)) * ∑ _j ∈ Finset.range t, ∑ z ∈ Y', step z := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity)
    exact sum_translate_le Y Y' (Pi.single a (j : ZMod L))
      (fun x hx => hmem x hx j hj) step hD_nn
  have h4 : (1 / (t : ℝ)) * (∑ _j ∈ Finset.range t, ∑ z ∈ Y', step z) = ∑ z ∈ Y', step z := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      one_div_mul_cancel ht_pos.ne', one_mul]
  linarith

private lemma factor_site_telescoping_le {d : Dim} {L : ℕ} [NeZero L] {κ : Type*} [Fintype κ]
    (F : Matrix (Orb d L) κ ℂ) (a : Fin d.toNat) (x : Sites d L) {t : ℕ} (ht1 : 1 ≤ t) :
    (∑ m : κ, sq2 (factorDelta F x (x + Pi.single a (t : ZMod L)) m)) / (t : ℝ) ^ 2 ≤
      (1 / (t : ℝ)) * ∑ j ∈ Finset.range t,
        ∑ m : κ, sq2 (factorDelta F (x + Pi.single a (j : ZMod L))
          ((x + Pi.single a (j : ZMod L)) + Pi.single a (1 : ZMod L)) m) := by
  let g (m : κ) (j : ℕ) : ℝ :=
    sq2 (factorDelta F (x + Pi.single a (j : ZMod L))
      ((x + Pi.single a (j : ZMod L)) + Pi.single a (1 : ZMod L)) m)
  have h1 : (∑ m : κ, sq2 (factorDelta F x (x + Pi.single a (t : ZMod L)) m)) / (t : ℝ) ^ 2 ≤
      ∑ m : κ, (1 / (t : ℝ)) * ∑ j ∈ Finset.range t, g m j := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun m _ => ?_
    have hfd : factorDelta F x (x + Pi.single a (t : ZMod L)) m =
        (fun z i => F (z, i) m) (x + Pi.single a (t : ZMod L)) -
          (fun z i => F (z, i) m) x := rfl
    rw [hfd]
    refine (sq2_telescoping_step (fun z i => F (z, i) m) a x ht1).trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [g]
    rw [add_single_succ_eq x a j]
    rfl
  have h2 : (∑ m : κ, (1 / (t : ℝ)) * ∑ j ∈ Finset.range t, g m j) =
      (1 / (t : ℝ)) * ∑ j ∈ Finset.range t, ∑ m : κ, g m j := by
    rw [← Finset.mul_sum]
    exact congrArg ((1 / (t : ℝ)) * ·) (Finset.sum_comm (f := g))
  linarith

/-- Global torus multiscale scalar gradient bound:
`∑_a scaleAvg((R / t)² ∑_x (f(x + t e_a) - f(x))²) ≤ R² ∑_a ∑_x (f(x + e_a) - f(x))²`. -/
theorem multiscale_scalar_le_nn {d : Dim} {L : ℕ} [NeZero L]
    (W : Window) (R : ℝ) (f : Sites d L → ℝ) :
    (∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
      (R / (t : ℝ)) ^ 2 * ∑ x : Sites d L, (f (x + Pi.single a (t : ZMod L)) - f x) ^ 2) ≤
      R ^ 2 * ∑ a : Fin d.toNat, ∑ x : Sites d L,
        (f (x + Pi.single a (1 : ZMod L)) - f x) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  refine (scaleAvg_mono_window W fun t ht _ => ?_).trans_eq
    (scaleAvg_const_eq W.blocks W.first _)
  have ht1 : 1 ≤ t := W.first.trans ht
  have hstep := sum_region_step_le Finset.univ Finset.univ a ht1
    (fun _ _ _ _ => Finset.mem_univ _)
    (fun x y => (f y - f x) ^ 2)
    (fun _ => sq_nonneg _)
    (fun x _ => (sq_telescoping_step f a x ht1).trans (le_of_eq (by
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [add_single_succ_eq x a j])))
  have hfactor (S : ℝ) : (R / (t : ℝ)) ^ 2 * S = R ^ 2 * ((1 / (t : ℝ) ^ 2) * S) := by ring
  rw [hfactor]
  exact mul_le_mul_of_nonneg_left hstep (sq_nonneg R)

/-- Local Section 15.3 multiscale-to-nearest-neighbor bound on a region `Y`:
every shifted pair `(x, x + t e_a)` in `Y` (`t < W.stop`) telescopes into unit steps inside
`thicken d (W.stop : ℝ) Y`, bounding `factorQ W R F Y` by the nearest-neighbor bond energy on
`thicken d (W.stop : ℝ) Y`. -/
theorem multiscale_factor_region_le_nn {d : Dim} {L : ℕ} [NeZero L] {κ : Type*} [Fintype κ]
    (W : Window) (R : ℝ) (F : Matrix (Orb d L) κ ℂ) (Y : Region d L) :
    factorQ W R F Y ≤
      R ^ 2 * ∑ a : Fin d.toNat, ∑ z ∈ thicken d (W.stop : ℝ) Y,
        ∑ m : κ, sq2 (factorDelta F z (z + Pi.single a (1 : ZMod L)) m) := by
  let Y_th := thicken d (W.stop : ℝ) Y
  let D (x y : Sites d L) : ℝ := ∑ m : κ, sq2 (factorDelta F x y m)
  rw [Finset.mul_sum]
  unfold factorQ
  refine Finset.sum_le_sum fun a _ => ?_
  refine (scaleAvg_mono_window W fun t ht_lo ht_hi => ?_).trans_eq
    (scaleAvg_const_eq W.blocks W.first _)
  have ht1 : 1 ≤ t := W.first.trans ht_lo
  have hmem_th : ∀ x ∈ Y, ∀ j ∈ Finset.range t, x + Pi.single a (j : ZMod L) ∈ Y_th := by
    intro x hx j hj
    have hj_lt : j < W.stop := (Finset.mem_range.mp hj).trans ht_hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, ?_⟩
    exact (Nat.cast_le.mpr (torusMaxDist_add_single_le x a j)).trans (by exact_mod_cast hj_lt.le)
  unfold factorShifted
  have hdrop_if : (∑ x ∈ Y,
      if x + Pi.single a (t : ZMod L) ∈ Y then D x (x + Pi.single a (t : ZMod L)) else 0) ≤
      ∑ x ∈ Y, D x (x + Pi.single a (t : ZMod L)) := by
    refine Finset.sum_le_sum fun x _ => ?_
    split
    · exact le_rfl
    · exact Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
  have hstep := sum_region_step_le Y Y_th a ht1 hmem_th D
    (fun _ => Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _)
    (fun x _ => factor_site_telescoping_le F a x ht1)
  have hfactor (S : ℝ) : (R / (t : ℝ)) ^ 2 * S = R ^ 2 * ((1 / (t : ℝ) ^ 2) * S) := by ring
  refine (mul_le_mul_of_nonneg_left hdrop_if (sq_nonneg _)).trans ?_
  rw [hfactor]
  exact mul_le_mul_of_nonneg_left hstep (sq_nonneg R)

end Telescoping

/-! ## Section 3: Hot-cube capping, `Law.mean` concavity, and spin-direction selection -/

section HotCapping

lemma Law.mean_min_le {α : Type} [Fintype α] (π : Law α) (f : α → ℝ) (M : ℝ) :
    π.mean (fun i => min (f i) M) ≤ min (π.mean f) M :=
  le_min (π.mean_le fun _ _ => min_le_left _ _)
    ((π.mean_le fun _ _ => min_le_right _ _).trans_eq (π.mean_const M))

lemma Law.exists_le_mean {α : Type} [Fintype α] (Ξ : Law α) (f : α → ℝ) :
    ∃ x : α, 0 < Ξ.weight x ∧ f x ≤ Ξ.mean f := by
  by_contra h
  push Not at h
  have hsum : ∑ x : α, Ξ.weight x * (Ξ.mean f) < ∑ x : α, Ξ.weight x * f x := by
    have hex_pos : ∃ x₀ : α, 0 < Ξ.weight x₀ := by
      by_contra hall0
      push Not at hall0
      have htot := Ξ.total
      have hzero : (∑ x : α, Ξ.weight x) = 0 :=
        Finset.sum_eq_zero fun x _ => le_antisymm (hall0 x) (Ξ.nonnegative x)
      linarith
    obtain ⟨x₀, hx₀⟩ := hex_pos
    refine Finset.sum_lt_sum (fun x _ => ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
    · rcases (Ξ.nonnegative x).eq_or_lt with he | hp
      · rw [← he, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (h x hp).le hp.le
    · exact mul_lt_mul_of_pos_left (h x₀ hx₀) hx₀
  rw [← Finset.sum_mul, Ξ.total, one_mul] at hsum
  exact lt_irrefl (Ξ.mean f) hsum

lemma hot_cap_split_nonneg {a b H : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hH : 0 ≤ H)
    (hab : H ≤ a + b) :
    H ≤ 2 * min a H + 2 * min b H := by
  rcases le_total (H / 2) a with ha | ha
  · have h1 : H / 2 ≤ min a H := le_min ha (by linarith)
    have h2 : 0 ≤ min b H := le_min hb0 hH
    linarith
  · have hb : H / 2 ≤ b := by linarith
    have h1 : 0 ≤ min a H := le_min ha0 hH
    have h2 : H / 2 ≤ min b H := le_min hb (by linarith)
    linarith

/-- Unifies the Section 14.2 / 15.3 hot-cube and cold-cube surface brackets into a single
capped expression before taking the expectation `π.mean`. -/
lemma hot_or_cold_bracket_le {qT B V Z H c_hot c_q c_B c_V c_Z c_0 w m_V : ℝ}
    (hq0 : 0 ≤ qT) (hB0 : 0 ≤ B) (hH : 0 ≤ H)
    (hc_hot : 0 ≤ c_hot) (_hc_q : 0 ≤ c_q) (_hc_B : 0 ≤ c_B) (_hc_V : 0 ≤ c_V)
    (hc_0 : 0 ≤ c_0 / w * H)
    (hV_cap : V ≤ m_V * H) :
    (if H < qT + B then
       c_hot * H + c_V * V + c_Z * Z
     else
       c_q * qT + c_B * B + c_V * V + c_Z * Z + c_0 / w * H) ≤
    max c_q (2 * c_hot) * min qT H +
    max c_B (2 * c_hot) * min B H +
    c_V * min V (m_V * H) +
    c_Z * Z +
    c_0 / w * H := by
  have hV_eq : min V (m_V * H) = V := min_eq_left hV_cap
  rw [hV_eq]
  have hmin_q_nn : 0 ≤ min qT H := le_min hq0 hH
  have hmin_B_nn : 0 ≤ min B H := le_min hB0 hH
  by_cases hhot : H < qT + B
  · rw [ite_eq_left hhot]
    have hsplit := hot_cap_split_nonneg hq0 hB0 hH hhot.le
    have h1 : 2 * c_hot * min qT H ≤ max c_q (2 * c_hot) * min qT H :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hmin_q_nn
    have h2 : 2 * c_hot * min B H ≤ max c_B (2 * c_hot) * min B H :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hmin_B_nn
    nlinarith
  · rw [ite_eq_right hhot]
    push Not at hhot
    have hq_le : qT ≤ H := by linarith
    have hB_le : B ≤ H := by linarith
    rw [min_eq_left hq_le, min_eq_left hB_le]
    have h1 : c_q * qT ≤ max c_q (2 * c_hot) * qT :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hq0
    have h2 : c_B * B ≤ max c_B (2 * c_hot) * B :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hB0
    linarith

lemma min_add_le_add_min {a b M : ℝ} (ha : 0 ≤ a) (_hM : 0 ≤ M) :
    min (a + b) M ≤ a + min b M := by
  rcases le_total b M with h | h
  · rw [min_eq_left h]
    exact min_le_left (a + b) M
  · rw [min_eq_right h]
    exact (min_le_right (a + b) M).trans (le_add_of_nonneg_left ha)

lemma min_scale_div_s_le {d : Dim} {k X s m : ℝ}
    (hs : 0 < s) (hX : 0 ≤ X) (hm : 0 < m) :
    min ((k / s) * X) (m * s ^ (d.toNat - 1)) ≤
      (max k m / s) * min X (s ^ d.toNat) := by
  have hd_pow : s * s ^ (d.toNat - 1) = s ^ d.toNat := by
    cases d <;> simp [Dim.toNat] <;> ring
  rcases le_total X (s ^ d.toNat) with hle | hge
  · rw [min_eq_left hle]
    refine (min_le_left _ _).trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left k m) hs.le) hX
  · rw [min_eq_right hge]
    refine (min_le_right _ _).trans ?_
    have hsd_eq : (max k m / s) * s ^ d.toNat = max k m * s ^ (d.toNat - 1) := by
      rw [← hd_pow]
      field_simp [hs.ne']
    rw [hsd_eq]
    exact mul_le_mul_of_nonneg_right (le_max_right k m) (pow_nonneg hs.le _)

end HotCapping

/-! ## Section 4: Unconditional Whitney concrete replacement and `Pair.Replacement` assembly -/

section ReplacementAssembly

variable {d : Dim} {L : ℕ} [NeZero L]

/-- **Unconditional Section 15.3 Concrete Whitney Replacement Theorem**:
for any `R > 0`, `w ≥ 2`, `2 ^ kc ∣ L`, `ς : ℝ`, surface `I`, non-full union `N_cells`,
hot boundary `S_hot ⊆ Iᶜ`, input `p : Pair d L`, unit exterior spinor `χ₀`, window `W`,
threshold `μ`, and valid inner collar partition `(K_inner, τ_inner)`, the concrete matrix
construction `(mkConcreteCollarDatum ...).toPair` produces a genuine `r : Pair d L` satisfying:
* `Pair.preserves R p r I` (exact spinors and occupied set throughout `I`, exact `p.Γ` beyond `4 R`),
* `Pair.joinsSea W R μ w r I` (exact periodic Fermi sea in direction `χ₀` beyond `5 w R`), and
* the exact Section 15.3 matrix excess bound combining `(truncateKeep p (interiorCutoff R S_hot)).excess`,
  `exteriorTouchQ`, `seaMultiscaleGrad`, and `seaBulkDefect`. -/
theorem concrete_whitney_pair_spec {ι₀ : Type*} [DecidableEq ι₀]
    {R w : ℝ} (hR : 0 < R) (hw : 2 ≤ w)
    {kc : ℕ} (hL : 2 ^ kc ∣ L) (ς : ℝ)
    (I N_cells : Region d L)
    {S_hot : Finset (Sites d L)} (hShot : S_hot ⊆ Iᶜ)
    (p : Pair d L) {χ₀ : Spinor} (hχ₀ : sq2 χ₀ = 1)
    (W : Window) (μ : ℝ)
    (K_inner : Finset ι₀) (τ_inner : ι₀ → Sites d L → ℝ)
    (hτ_part : ∀ x,
      collarPsi R w I N_cells (Whitney.whitneyKernel d L ς kc Iᶜ) p χ₀ x ≠ 0 →
      seaExtTheta R w I x < 1 → ∑ k ∈ K_inner, (τ_inner k x) ^ 2 = 1)
    (hτ_var : ∀ k ∈ K_inner, ∀ x y : Sites d L,
      collarPsi R w I N_cells (Whitney.whitneyKernel d L ς kc Iᶜ) p χ₀ x *
        seaCombinedTheta R w I τ_inner (some k) x ≠ 0 →
      collarPsi R w I N_cells (Whitney.whitneyKernel d L ς kc Iᶜ) p χ₀ y *
        seaCombinedTheta R w I τ_inner (some k) y ≠ 0 →
      ∑ a : Fin 3,
        (collarTurnDir R w I (Whitney.whitneyKernel d L ς kc Iᶜ) p χ₀ x a -
          collarTurnDir R w I (Whitney.whitneyKernel d L ς kc Iᶜ) p χ₀ y a) ^ 2 ≤ 1) :
    let S := Whitney.whitneyKernel d L ς kc Iᶜ
    let C := mkConcreteCollarDatum hR hw I N_cells hShot radialCutoff S p hχ₀
      K_inner τ_inner hτ_part hτ_var
    let r := C.toPair isRadialCutoff_radialCutoff (whitneyKernel_isSubMarkovKernel hL ς Iᶜ) W μ
    let ρ_sea := ((fermiModes d L W μ).card : ℝ) / (torusSites d L : ℝ)
    Pair.preserves R p r I ∧
    Pair.joinsSea W R μ w r I ∧
    r.excess W R μ Finset.univ ≤
      (truncateKeep p C.χ_S C.hχ_S).excess W R μ I +
      exteriorTouchQ W R C.factorTilde Iᶜ -
      R ^ 2 * μ * factorTrace C.factorTilde Iᶜ +
      exchangeDensity d.toNat * (∑ x ∈ C.Ω_E, (1 - (C.ψ x) ^ 2)) / R ^ d.toNat +
      ρ_sea * seaMultiscaleGrad W R C.K_patch C.ψ C.ξ_E C.θ +
      seaBulkDefect d L W R μ * vol d R (Finset.univ : Region d L) := by
  intro S C r ρ_sea
  have hS : IsSubMarkovKernel Iᶜ S := whitneyKernel_isSubMarkovKernel hL ς Iᶜ
  have hwR : 0 < 5 * w * R := by nlinarith
  exact ⟨C.toPair_preserves isRadialCutoff_radialCutoff hS W μ,
    C.toPair_joinsSea isRadialCutoff_radialCutoff hS W μ hwR,
    toPair_excess_le C isRadialCutoff_radialCutoff hS W μ hR⟩

/-- Unconditional existence of a one-body collar `Pair d L` satisfying both `Pair.preserves` on `I`
and `Pair.joinsSea` beyond `5 w R` for any input `p : Pair d L`, surface `I`, and `2 ^ kc ∣ L`. -/
theorem exists_truncated_pair_preserves_joinsSea
    {R w : ℝ} (hR : 0 < R) (hw : 2 ≤ w)
    {kc : ℕ} (hL : 2 ^ kc ∣ L) (ς : ℝ)
    (I : Region d L) (p : Pair d L) (W : Window) (μ : ℝ) :
    ∃ r : Pair d L, Pair.preserves R p r I ∧ Pair.joinsSea W R μ w r I := by
  let χ₀ : Spinor := ![1, 0]
  have hχ₀ : sq2 χ₀ = 1 := by simp [χ₀, sq2, Fin.sum_univ_two]
  let S := Whitney.whitneyKernel d L ς kc Iᶜ
  have hS : IsSubMarkovKernel Iᶜ S := whitneyKernel_isSubMarkovKernel hL ς Iᶜ
  let C := defaultCollarDatum hR hw I ∅ (Finset.empty_subset Iᶜ) radialCutoff S p hχ₀
  have hwR : 0 < 5 * w * R := by nlinarith
  exact ⟨C.toPair isRadialCutoff_radialCutoff hS W μ,
    C.toPair_preserves isRadialCutoff_radialCutoff hS W μ,
    C.toPair_joinsSea isRadialCutoff_radialCutoff hS W μ hwR⟩

/-- **Direct Matrix-to-`Pair.Replacement` Assembly Theorem**:
given a `CollarDatum` family `C I` on the positive-weight draws of `π`, `seaBulkDefect ≤ ξ`,
and the surface-mean bound on the decomposed Section 15.3 matrix energy terms, yields the
exact `Pair.Replacement W K μ η C₁ C₂ Cw ε ξ q O π p` of Proposition 15.1. -/
theorem replacement_of_collarDatum {ι : Type*} [DecidableEq ι]
    (W : Window) {R w : ℝ} (hR : 0 < R) (hw : 0 < w)
    (K : Cells d L R w) (μ η C₁ C₂ Cw ε ξ : ℝ) (q : ℕ) (O : Region d L)
    (π : Law (Region d L)) (p : Pair d L)
    {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsRadialCutoff ϑ Lϑ)
    (S : Region d L → Sites d L → Sites d L → ℝ)
    (hS : ∀ I, 0 < π.weight I → IsSubMarkovKernel Iᶜ (S I))
    (C : ∀ I, 0 < π.weight I → CollarDatum (ι := ι) d L R w I ϑ (S I) p)
    (hbulk : seaBulkDefect d L W R μ ≤ ξ)
    (henergy :
      let ρ_sea := ((fermiModes d L W μ).card : ℝ) / (torusSites d L : ℝ)
      π.mean (fun I =>
        if hI : 0 < π.weight I then
          (truncateKeep p (C I hI).χ_S (C I hI).hχ_S).excess W R μ I +
          exteriorTouchQ W R (C I hI).factorTilde Iᶜ -
          R ^ 2 * μ * factorTrace (C I hI).factorTilde Iᶜ +
          exchangeDensity d.toNat *
            (∑ x ∈ (C I hI).Ω_E, (1 - ((C I hI).ψ x) ^ 2)) / R ^ d.toNat +
          ρ_sea * seaMultiscaleGrad W R (C I hI).K_patch (C I hI).ψ (C I hI).ξ_E (C I hI).θ
        else 0) ≤
      π.mean (fun I => p.excess W R μ I + ε * p.q W R (Pair.innerStrip d R I)) +
        ∑ z ∈ surfaceCubes d q O, K.price W η C₁ C₂ Cw q p z) :
    Pair.Replacement W K μ η C₁ C₂ Cw ε ξ q O π p := by
  classical
  let r : Region d L → Pair d L := fun I =>
    if hI : 0 < π.weight I then
      (C I hI).toPair hϑ (hS I hI) W μ
    else p
  have hwR : 0 < 5 * w * R := by positivity
  refine ⟨r, fun I hI => ?_, ?_⟩
  · dsimp only [r]
    rw [dite_eq_left hI]
    exact ⟨(C I hI).toPair_preserves hϑ (hS I hI) W μ,
      (C I hI).toPair_joinsSea hϑ (hS I hI) W μ hwR⟩
  · let ρ_sea := ((fermiModes d L W μ).card : ℝ) / (torusSites d L : ℝ)
    let decomp : Region d L → ℝ := fun I =>
      if hI : 0 < π.weight I then
        (truncateKeep p (C I hI).χ_S (C I hI).hχ_S).excess W R μ I +
        exteriorTouchQ W R (C I hI).factorTilde Iᶜ -
        R ^ 2 * μ * factorTrace (C I hI).factorTilde Iᶜ +
        exchangeDensity d.toNat *
          (∑ x ∈ (C I hI).Ω_E, (1 - ((C I hI).ψ x) ^ 2)) / R ^ d.toNat +
        ρ_sea * seaMultiscaleGrad W R (C I hI).K_patch (C I hI).ψ (C I hI).ξ_E (C I hI).θ
      else 0
    have hpt : ∀ I, 0 < π.weight I →
        (r I).excess W R μ Finset.univ ≤
          decomp I + ξ * vol d R (Finset.univ : Region d L) := by
      intro I hI
      dsimp only [r, decomp]
      rw [dite_eq_left hI, dite_eq_left hI]
      have hex := toPair_excess_le (C I hI) hϑ (hS I hI) W μ hR
      have hvol_nn : 0 ≤ vol d R (Finset.univ : Region d L) := by
        unfold vol; positivity
      have hbulk_vol : seaBulkDefect d L W R μ * vol d R (Finset.univ : Region d L) ≤
          ξ * vol d R (Finset.univ : Region d L) :=
        mul_le_mul_of_nonneg_right hbulk hvol_nn
      linarith
    have hmean := π.mean_le hpt
    rw [π.mean_add, π.mean_const] at hmean
    linarith [hmean, henergy]

lemma badCharge_nonneg {R w : ℝ} (K : Cells d L R w) (η : ℝ) (p : Pair d L) (Y : Region d L) :
    0 ≤ K.badCharge η p Y := by
  unfold Cells.badCharge
  refine Finset.sum_nonneg fun a _ => ?_
  split
  · have htr : 0 ≤ p.localTrace (K.large a) :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
        (Complex.nonneg_iff.mp (p.positive.diag_nonneg (i := (x, i)))).1
    linarith
  · exact le_rfl

lemma emptyVolume_nonneg {R w : ℝ} (hR : 0 < R) (K : Cells d L R w) (η : ℝ)
    (p : Pair d L) (Y : Region d L) :
    0 ≤ K.emptyVolume η p Y := by
  unfold Cells.emptyVolume
  refine Finset.sum_nonneg fun a _ => ?_
  split
  · unfold vol; positivity
  · exact le_rfl

/-- **Full Section 15.3 Hot-Cube Capping & Spin-Ensemble `Pair.Replacement` Assembly Theorem**:
combines a finite spin-direction ensemble `Ξ : Law α_spin`, per-draw `CollarDatum` constructions
`C j I` (such as `mkConcreteCollarDatum` with `Whitney.whitneyKernel`), the per-draw hot/cold
collar bound (from Equation (15.1) + Lemma 14.2 / 13.2), and the four Section 15.3 expectation
bounds (`qTilde` via Lemma 15.3 + Lemma 15.2(b), `B_surf`, `V_surf`, and `Z_surf`) to deduce
actual **`Pair.Replacement W K μ η C₁ C₂ Cw ε ξ q O π p`**. -/
theorem replacement_of_section15_bounds {ι : Type*} [DecidableEq ι]
    {α_spin : Type} [Fintype α_spin] (Ξ : Law α_spin)
    (W : Window) {R w : ℝ} (hR : 0 < R) (hw : 0 < w)
    (K : Cells d L R w) (μ η C₁ C₂ Cw ε ξ : ℝ)
    {q : ℕ} (hq : 0 < q) (O : Region d L)
    (π : Law (Region d L)) (p : Pair d L)
    {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsRadialCutoff ϑ Lϑ)
    (S : Region d L → Sites d L → Sites d L → ℝ)
    (hS : ∀ I, 0 < π.weight I → IsSubMarkovKernel Iᶜ (S I))
    (C : ∀ j, 0 < Ξ.weight j → ∀ I, 0 < π.weight I →
      CollarDatum (ι := ι) d L R w I ϑ (S I) p)
    (hbulk : seaBulkDefect d L W R μ ≤ ξ)
    (qTilde B_surf V_surf : Region d L → Sites d L → ℝ)
    (Z_surf : α_spin → Region d L → Sites d L → ℝ)
    {c_hot c_q c_B c_V c_Z c_0 a_q b_q b_B a_V b_V a_Z m_V : ℝ}
    (hc_hot : 0 ≤ c_hot) (hc_q : 0 ≤ c_q) (hc_B : 0 ≤ c_B)
    (hc_V : 0 ≤ c_V) (hc_Z : 0 ≤ c_Z) (hc_0 : 0 ≤ c_0) (hm_V : 0 < m_V)
    (hqT_nn : ∀ I, 0 < π.weight I → ∀ z ∈ surfaceCubes d q O, 0 ≤ qTilde I z)
    (hB_nn : ∀ I, 0 < π.weight I → ∀ z ∈ surfaceCubes d q O, 0 ≤ B_surf I z)
    (hV_cap : ∀ I, 0 < π.weight I → ∀ z ∈ surfaceCubes d q O,
      V_surf I z ≤ m_V * ((q : ℝ) / R) ^ (d.toNat - 1))
    (hdraw :
      let s := (q : ℝ) / R
      let H := s ^ (d.toNat - 1)
      let ρ_sea := ((fermiModes d L W μ).card : ℝ) / (torusSites d L : ℝ)
      ∀ j (hj : 0 < Ξ.weight j), ∀ I (hI : 0 < π.weight I),
        (truncateKeep p (C j hj I hI).χ_S (C j hj I hI).hχ_S).excess W R μ I +
        exteriorTouchQ W R (C j hj I hI).factorTilde Iᶜ -
        R ^ 2 * μ * factorTrace (C j hj I hI).factorTilde Iᶜ +
        exchangeDensity d.toNat *
          (∑ x ∈ (C j hj I hI).Ω_E, (1 - ((C j hj I hI).ψ x) ^ 2)) / R ^ d.toNat +
        ρ_sea * seaMultiscaleGrad W R (C j hj I hI).K_patch (C j hj I hI).ψ
          (C j hj I hI).ξ_E (C j hj I hI).θ ≤
        p.excess W R μ I + ε * p.q W R (Pair.innerStrip d R I) +
          ∑ z ∈ surfaceCubes d q O,
            (if H < qTilde I z + B_surf I z then
               c_hot * H + c_V * V_surf I z + c_Z * Z_surf j I z
             else
               c_q * qTilde I z + c_B * B_surf I z + c_V * V_surf I z +
                 c_Z * Z_surf j I z + c_0 / w * H))
    (hmean_q :
      let s := (q : ℝ) / R
      let H := s ^ (d.toNat - 1)
      ∀ z ∈ surfaceCubes d q O,
        π.mean (fun I => qTilde I z) ≤
          (a_q / w) * H +
            (b_q / s) * max 0 (p.q W R (enlarged d L q z) - C₂ * s ^ d.toNat))
    (hmean_B :
      let s := (q : ℝ) / R
      ∀ z ∈ surfaceCubes d q O,
        π.mean (fun I => B_surf I z) ≤
          (b_B / s) * K.badCharge η p (enlarged d L q z))
    (hmean_V :
      let s := (q : ℝ) / R
      ∀ z ∈ surfaceCubes d q O,
        π.mean (fun I => V_surf I z) ≤
          (a_V / s) * K.emptyVolume η p (enlarged d L q z) +
            (b_V / s) * K.badCharge η p (enlarged d L q z))
    (hmean_Z :
      let s := (q : ℝ) / R
      let H := s ^ (d.toNat - 1)
      ∀ z ∈ surfaceCubes d q O,
        Ξ.mean (fun j => π.mean (fun I => Z_surf j I z)) ≤ (a_Z / w) * H)
    (ha_q : 0 ≤ a_q) (ha_V : 0 ≤ a_V)
    (hC₁_w : max c_q (2 * c_hot) * a_q + c_Z * a_Z + c_0 ≤ C₁)
    (hC₁_V : c_V * a_V ≤ C₁)
    (hCw : max c_q (2 * c_hot) * max b_q 1 +
      max c_B (2 * c_hot) * max b_B 1 +
      c_V * max b_V m_V ≤ Cw) :
    Pair.Replacement W K μ η C₁ C₂ Cw ε ξ q O π p := by
  let s : ℝ := (q : ℝ) / R
  let H : ℝ := s ^ (d.toNat - 1)
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr hq) hR
  have hH : 0 ≤ H := pow_nonneg hs.le _
  let Q_surf := surfaceCubes d q O
  -- Select an optimal spin direction `j₀` whose total `Z_surf` cost is at most the `Ξ`-mean
  obtain ⟨j₀, hj₀, hZ_sel⟩ :=
    Law.exists_le_mean Ξ (fun j => ∑ z ∈ Q_surf, π.mean (fun I => Z_surf j I z))
  have hZ_tot : ∑ z ∈ Q_surf, π.mean (fun I => Z_surf j₀ I z) ≤
      ∑ z ∈ Q_surf, (a_Z / w) * H := by
    refine hZ_sel.trans ?_
    rw [Ξ.mean_sum]
    exact Finset.sum_le_sum fun z hz => hmean_Z z hz
  -- Apply `replacement_of_collarDatum` to `C j₀ hj₀`
  refine replacement_of_collarDatum W hR hw K μ η C₁ C₂ Cw ε ξ q O π p hϑ S hS
    (C j₀ hj₀) hbulk ?_
  let k_q := max c_q (2 * c_hot)
  let k_B := max c_B (2 * c_hot)
  have hk_q_nn : 0 ≤ k_q := hc_q.trans (le_max_left _ _)
  have hk_B_nn : 0 ≤ k_B := hc_B.trans (le_max_left _ _)
  have hc0_H : 0 ≤ c_0 / w * H := mul_nonneg (div_nonneg hc_0 hw.le) hH
  -- Step 1: Pointwise per-draw hot/cold unification
  have hpt_draw :
      let ρ_sea := ((fermiModes d L W μ).card : ℝ) / (torusSites d L : ℝ)
      ∀ I, 0 < π.weight I →
        (if hI : 0 < π.weight I then
          (truncateKeep p (C j₀ hj₀ I hI).χ_S (C j₀ hj₀ I hI).hχ_S).excess W R μ I +
          exteriorTouchQ W R (C j₀ hj₀ I hI).factorTilde Iᶜ -
          R ^ 2 * μ * factorTrace (C j₀ hj₀ I hI).factorTilde Iᶜ +
          exchangeDensity d.toNat *
            (∑ x ∈ (C j₀ hj₀ I hI).Ω_E, (1 - ((C j₀ hj₀ I hI).ψ x) ^ 2)) / R ^ d.toNat +
          ρ_sea * seaMultiscaleGrad W R (C j₀ hj₀ I hI).K_patch (C j₀ hj₀ I hI).ψ
            (C j₀ hj₀ I hI).ξ_E (C j₀ hj₀ I hI).θ
        else 0) ≤
        (p.excess W R μ I + ε * p.q W R (Pair.innerStrip d R I)) +
          ∑ z ∈ Q_surf,
            (k_q * min (qTilde I z) H +
             k_B * min (B_surf I z) H +
             c_V * min (V_surf I z) (m_V * H) +
             c_Z * Z_surf j₀ I z +
             c_0 / w * H) := by
    intro ρ_sea I hI
    rw [dite_eq_left hI]
    refine (hdraw j₀ hj₀ I hI).trans (add_le_add le_rfl (Finset.sum_le_sum fun z hz => ?_))
    exact hot_or_cold_bracket_le (hqT_nn I hI z hz) (hB_nn I hI z hz) hH
      hc_hot hc_q hc_B hc_V hc0_H (hV_cap I hI z hz)
  have hmean_step := π.mean_le hpt_draw
  rw [π.mean_add, π.mean_sum] at hmean_step
  refine hmean_step.trans (add_le_add le_rfl ?_)
  -- Step 2: Bound each cube's `π.mean` terms and assemble `∑_{z ∈ Q_surf} K.price`
  have hcube_bound : ∀ z ∈ Q_surf,
      π.mean (fun I =>
        k_q * min (qTilde I z) H +
        k_B * min (B_surf I z) H +
        c_V * min (V_surf I z) (m_V * H) +
        c_Z * Z_surf j₀ I z +
        c_0 / w * H) ≤
      ((k_q * a_q + c_0) / w) * H +
      ((c_V * a_V) / s) * K.emptyVolume η p (enlarged d L q z) +
      ((k_q * max b_q 1 + k_B * max b_B 1 + c_V * max b_V m_V) / s) *
        min (K.charge W η C₂ q p z) (s ^ d.toNat) +
      c_Z * π.mean (fun I => Z_surf j₀ I z) := by
    intro z hz
    simp only [π.mean_add, π.mean_scale, π.mean_const]
    let Y := enlarged d L q z
    let excQ := max 0 (p.q W R Y - C₂ * s ^ d.toNat)
    let badC := K.badCharge η p Y
    let empV := K.emptyVolume η p Y
    let chg := K.charge W η C₂ q p z
    have hexc_nn : 0 ≤ excQ := le_max_left _ _
    have hbad_nn : 0 ≤ badC := badCharge_nonneg K η p Y
    have hemp_nn : 0 ≤ empV := emptyVolume_nonneg hR K η p Y
    have hexc_le_chg : min excQ (s ^ d.toNat) ≤ min chg (s ^ d.toNat) :=
      min_le_min_right _ (by unfold chg Cells.charge; linarith)
    have hbad_le_chg : min badC (s ^ d.toNat) ≤ min chg (s ^ d.toNat) :=
      min_le_min_right _ (by unfold chg Cells.charge; linarith)
    -- Bound `min (qTilde) H`
    have hq_part : k_q * π.mean (fun I => min (qTilde I z) H) ≤
        (k_q * a_q / w) * H +
          (k_q * max b_q 1 / s) * min chg (s ^ d.toNat) := by
      have h1 : π.mean (fun I => min (qTilde I z) H) ≤
          (a_q / w) * H + min ((b_q / s) * excQ) (1 * H) := by
        calc π.mean (fun I => min (qTilde I z) H)
            ≤ min (π.mean (fun I => qTilde I z)) H := Law.mean_min_le π _ H
          _ ≤ min ((a_q / w) * H + (b_q / s) * excQ) H :=
              min_le_min_right H (hmean_q z hz)
          _ ≤ (a_q / w) * H + min ((b_q / s) * excQ) H :=
              min_add_le_add_min (mul_nonneg (div_nonneg ha_q hw.le) hH) hH
          _ = (a_q / w) * H + min ((b_q / s) * excQ) (1 * H) := by rw [one_mul]
      have h2 : min ((b_q / s) * excQ) (1 * H) ≤
          (max b_q 1 / s) * min chg (s ^ d.toNat) :=
        (min_scale_div_s_le hs hexc_nn zero_lt_one).trans
          (mul_le_mul_of_nonneg_left hexc_le_chg
            (div_nonneg (zero_le_one.trans (le_max_right _ _)) hs.le))
      have hm := mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl h2)) hk_q_nn
      linarith [show k_q * ((a_q / w) * H + (max b_q 1 / s) * min chg (s ^ d.toNat)) =
        (k_q * a_q / w) * H + (k_q * max b_q 1 / s) * min chg (s ^ d.toNat) by ring]
    -- Bound `min (B_surf) H`
    have hB_part : k_B * π.mean (fun I => min (B_surf I z) H) ≤
        (k_B * max b_B 1 / s) * min chg (s ^ d.toNat) := by
      have h1 : π.mean (fun I => min (B_surf I z) H) ≤
          (max b_B 1 / s) * min chg (s ^ d.toNat) := by
        calc π.mean (fun I => min (B_surf I z) H)
            ≤ min (π.mean (fun I => B_surf I z)) H := Law.mean_min_le π _ H
          _ ≤ min ((b_B / s) * badC) (1 * H) := by
              rw [one_mul]; exact min_le_min_right H (hmean_B z hz)
          _ ≤ (max b_B 1 / s) * min badC (s ^ d.toNat) :=
              min_scale_div_s_le hs hbad_nn zero_lt_one
          _ ≤ (max b_B 1 / s) * min chg (s ^ d.toNat) :=
              mul_le_mul_of_nonneg_left hbad_le_chg
                (div_nonneg (zero_le_one.trans (le_max_right _ _)) hs.le)
      have hm := mul_le_mul_of_nonneg_left h1 hk_B_nn
      linarith [show k_B * ((max b_B 1 / s) * min chg (s ^ d.toNat)) =
        (k_B * max b_B 1 / s) * min chg (s ^ d.toNat) by ring]
    -- Bound `min (V_surf) (m_V * H)`
    have hV_part : c_V * π.mean (fun I => min (V_surf I z) (m_V * H)) ≤
        (c_V * a_V / s) * empV +
          (c_V * max b_V m_V / s) * min chg (s ^ d.toNat) := by
      have h1 : π.mean (fun I => min (V_surf I z) (m_V * H)) ≤
          (a_V / s) * empV + min ((b_V / s) * badC) (m_V * H) := by
        calc π.mean (fun I => min (V_surf I z) (m_V * H))
            ≤ min (π.mean (fun I => V_surf I z)) (m_V * H) := Law.mean_min_le π _ _
          _ ≤ min ((a_V / s) * empV + (b_V / s) * badC) (m_V * H) :=
              min_le_min_right _ (hmean_V z hz)
          _ ≤ (a_V / s) * empV + min ((b_V / s) * badC) (m_V * H) :=
              min_add_le_add_min
                (mul_nonneg (div_nonneg ha_V hs.le) hemp_nn) (mul_nonneg hm_V.le hH)
      have h2 : min ((b_V / s) * badC) (m_V * H) ≤
          (max b_V m_V / s) * min chg (s ^ d.toNat) :=
        (min_scale_div_s_le hs hbad_nn hm_V).trans
          (mul_le_mul_of_nonneg_left hbad_le_chg
            (div_nonneg (hm_V.le.trans (le_max_right _ _)) hs.le))
      have hm := mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl h2)) hc_V
      linarith [show c_V * ((a_V / s) * empV + (max b_V m_V / s) * min chg (s ^ d.toNat)) =
        (c_V * a_V / s) * empV + (c_V * max b_V m_V / s) * min chg (s ^ d.toNat) by ring]
    have hcombine :
        ((k_q * a_q / w) * H + (k_q * max b_q 1 / s) * min chg (s ^ d.toNat)) +
        ((k_B * max b_B 1 / s) * min chg (s ^ d.toNat)) +
        ((c_V * a_V / s) * empV + (c_V * max b_V m_V / s) * min chg (s ^ d.toNat)) +
        c_Z * π.mean (fun I => Z_surf j₀ I z) + c_0 / w * H =
        ((k_q * a_q + c_0) / w) * H +
        ((c_V * a_V) / s) * empV +
        ((k_q * max b_q 1 + k_B * max b_B 1 + c_V * max b_V m_V) / s) *
          min chg (s ^ d.toNat) +
        c_Z * π.mean (fun I => Z_surf j₀ I z) := by ring
    linarith [hq_part, hB_part, hV_part, hcombine]
  let mainTerm (z : Sites d L) : ℝ :=
    ((k_q * a_q + c_0) / w) * H +
    ((c_V * a_V) / s) * K.emptyVolume η p (enlarged d L q z) +
    ((k_q * max b_q 1 + k_B * max b_B 1 + c_V * max b_V m_V) / s) *
      min (K.charge W η C₂ q p z) (s ^ d.toNat)
  have hsum_cubes :
      ∑ z ∈ Q_surf, π.mean (fun I =>
        k_q * min (qTilde I z) H +
        k_B * min (B_surf I z) H +
        c_V * min (V_surf I z) (m_V * H) +
        c_Z * Z_surf j₀ I z +
        c_0 / w * H) ≤
      (∑ z ∈ Q_surf, mainTerm z) +
        c_Z * ∑ z ∈ Q_surf, π.mean (fun I => Z_surf j₀ I z) := by
    refine (Finset.sum_le_sum hcube_bound).trans (le_of_eq ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hZ_scaled : c_Z * ∑ z ∈ Q_surf, π.mean (fun I => Z_surf j₀ I z) ≤
      ∑ z ∈ Q_surf, (c_Z * a_Z / w) * H := by
    calc c_Z * ∑ z ∈ Q_surf, π.mean (fun I => Z_surf j₀ I z)
        ≤ c_Z * ∑ z ∈ Q_surf, (a_Z / w) * H := mul_le_mul_of_nonneg_left hZ_tot hc_Z
      _ = ∑ z ∈ Q_surf, (c_Z * a_Z / w) * H := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
  refine (hsum_cubes.trans (add_le_add le_rfl hZ_scaled)).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  dsimp only [mainTerm]
  have hprice : K.price W η C₁ C₂ Cw q p z =
      (C₁ / w) * H + (C₁ / s) * K.emptyVolume η p (enlarged d L q z) +
        (Cw / s) * min (K.charge W η C₂ q p z) (s ^ d.toNat) := rfl
  rw [hprice]
  have hchg_nn : 0 ≤ min (K.charge W η C₂ q p z) (s ^ d.toNat) := by
    refine le_min ?_ (pow_nonneg hs.le _)
    unfold Cells.charge
    exact add_nonneg (badCharge_nonneg K η p _) (le_max_left _ _)
  have hemp_nn : 0 ≤ K.emptyVolume η p (enlarged d L q z) :=
    emptyVolume_nonneg hR K η p _
  have h1 : ((k_q * a_q + c_Z * a_Z + c_0) / w) * H ≤ (C₁ / w) * H :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC₁_w hw.le) hH
  have h2 : ((c_V * a_V) / s) * K.emptyVolume η p (enlarged d L q z) ≤
      (C₁ / s) * K.emptyVolume η p (enlarged d L q z) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC₁_V hs.le) hemp_nn
  have h3 : ((k_q * max b_q 1 + k_B * max b_B 1 + c_V * max b_V m_V) / s) *
        min (K.charge W η C₂ q p z) (s ^ d.toNat) ≤
      (Cw / s) * min (K.charge W η C₂ q p z) (s ^ d.toNat) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCw hs.le) hchg_nn
  have hre : (((k_q * a_q + c_0) / w) * H +
      ((c_V * a_V) / s) * K.emptyVolume η p (enlarged d L q z) +
      ((k_q * max b_q 1 + k_B * max b_B 1 + c_V * max b_V m_V) / s) *
        min (K.charge W η C₂ q p z) (s ^ d.toNat)) +
      (c_Z * a_Z / w) * H =
      ((k_q * a_q + c_Z * a_Z + c_0) / w) * H +
      ((c_V * a_V) / s) * K.emptyVolume η p (enlarged d L q z) +
      ((k_q * max b_q 1 + k_B * max b_B 1 + c_V * max b_V m_V) / s) *
        min (K.charge W η C₂ q p z) (s ^ d.toNat) := by ring
  linarith [h1, h2, h3, hre]

/-- **Large-Torus Balanced `Pair.Replacement` Theorem (`∀ᶠ L in atTop`)**:
combines `eventually_seaBulkDefect_le` (for `balanced d R μ W.n W.s` and `0 < ξ`) with
`replacement_of_collarDatum`, automatically discharging the `ξ * vol d R Finset.univ` finite-torus
sea bulk error for all sufficiently large `L`. -/
theorem eventually_replacement_of_collarDatum {ι : Type*} [DecidableEq ι]
    (W : Window) {R w μ : ℝ} (hR : 0 < R) (hw : 0 < w)
    (hbal : balanced d R μ W.n W.s)
    (η C₁ C₂ Cw ε : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (q : ℕ)
    {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsRadialCutoff ϑ Lϑ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      ∀ (K : Cells d L R w) (O : Region d L) (π : Law (Region d L)) (p : Pair d L)
        (S : Region d L → Sites d L → Sites d L → ℝ)
        (_ : ∀ I, 0 < π.weight I → IsSubMarkovKernel Iᶜ (S I))
        (C : ∀ I, 0 < π.weight I → CollarDatum (ι := ι) d L R w I ϑ (S I) p),
        (let ρ_sea := ((fermiModes d L W μ).card : ℝ) / (torusSites d L : ℝ)
         π.mean (fun I =>
           if hI : 0 < π.weight I then
             (truncateKeep p (C I hI).χ_S (C I hI).hχ_S).excess W R μ I +
             exteriorTouchQ W R (C I hI).factorTilde Iᶜ -
             R ^ 2 * μ * factorTrace (C I hI).factorTilde Iᶜ +
             exchangeDensity d.toNat *
               (∑ x ∈ (C I hI).Ω_E, (1 - ((C I hI).ψ x) ^ 2)) / R ^ d.toNat +
             ρ_sea * seaMultiscaleGrad W R (C I hI).K_patch (C I hI).ψ (C I hI).ξ_E (C I hI).θ
           else 0) ≤
         π.mean (fun I => p.excess W R μ I + ε * p.q W R (Pair.innerStrip d R I)) +
           ∑ z ∈ surfaceCubes d q O, K.price W η C₁ C₂ Cw q p z) →
        Pair.Replacement W K μ η C₁ C₂ Cw ε ξ q O π p := by
  filter_upwards [eventually_seaBulkDefect_le d W hR hbal hξ] with L hbulk
  intro _ K O π p S hS C henergy
  exact replacement_of_collarDatum W hR hw K μ η C₁ C₂ Cw ε ξ q O π p hϑ S hS C hbulk henergy

/-- **Large-Torus Balanced Section 15.3 `Pair.Replacement` Theorem (`∀ᶠ L in atTop`)**:
combines `eventually_seaBulkDefect_le` (for `balanced d R μ W.n W.s` and `0 < ξ`) with
`replacement_of_section15_bounds`, discharging the `ξ * vol d R Finset.univ` finite-torus sea
bulk error for all sufficiently large `L`. -/
theorem eventually_replacement_of_section15_bounds {ι : Type*} [DecidableEq ι]
    {α_spin : Type} [Fintype α_spin] (Ξ : Law α_spin)
    (W : Window) {R w μ : ℝ} (hR : 0 < R) (hw : 0 < w)
    (hbal : balanced d R μ W.n W.s)
    (η C₁ C₂ Cw ε : ℝ) {ξ : ℝ} (hξ : 0 < ξ) {q : ℕ} (hq : 0 < q)
    {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsRadialCutoff ϑ Lϑ)
    {c_hot c_q c_B c_V c_Z c_0 a_q b_q b_B a_V b_V a_Z m_V : ℝ}
    (hc_hot : 0 ≤ c_hot) (hc_q : 0 ≤ c_q) (hc_B : 0 ≤ c_B)
    (hc_V : 0 ≤ c_V) (hc_Z : 0 ≤ c_Z) (hc_0 : 0 ≤ c_0) (hm_V : 0 < m_V)
    (ha_q : 0 ≤ a_q) (ha_V : 0 ≤ a_V)
    (hC₁_w : max c_q (2 * c_hot) * a_q + c_Z * a_Z + c_0 ≤ C₁)
    (hC₁_V : c_V * a_V ≤ C₁)
    (hCw : max c_q (2 * c_hot) * max b_q 1 +
      max c_B (2 * c_hot) * max b_B 1 +
      c_V * max b_V m_V ≤ Cw) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      ∀ (K : Cells d L R w) (O : Region d L) (π : Law (Region d L)) (p : Pair d L)
        (S : Region d L → Sites d L → Sites d L → ℝ)
        (_ : ∀ I, 0 < π.weight I → IsSubMarkovKernel Iᶜ (S I))
        (C : ∀ j, 0 < Ξ.weight j → ∀ I, 0 < π.weight I →
          CollarDatum (ι := ι) d L R w I ϑ (S I) p)
        (qTilde B_surf V_surf : Region d L → Sites d L → ℝ)
        (Z_surf : α_spin → Region d L → Sites d L → ℝ),
        (∀ I, 0 < π.weight I → ∀ z ∈ surfaceCubes d q O, 0 ≤ qTilde I z) →
        (∀ I, 0 < π.weight I → ∀ z ∈ surfaceCubes d q O, 0 ≤ B_surf I z) →
        (∀ I, 0 < π.weight I → ∀ z ∈ surfaceCubes d q O,
          V_surf I z ≤ m_V * ((q : ℝ) / R) ^ (d.toNat - 1)) →
        (let s := (q : ℝ) / R
         let H := s ^ (d.toNat - 1)
         let ρ_sea := ((fermiModes d L W μ).card : ℝ) / (torusSites d L : ℝ)
         ∀ j (hj : 0 < Ξ.weight j), ∀ I (hI : 0 < π.weight I),
           (truncateKeep p (C j hj I hI).χ_S (C j hj I hI).hχ_S).excess W R μ I +
           exteriorTouchQ W R (C j hj I hI).factorTilde Iᶜ -
           R ^ 2 * μ * factorTrace (C j hj I hI).factorTilde Iᶜ +
           exchangeDensity d.toNat *
             (∑ x ∈ (C j hj I hI).Ω_E, (1 - ((C j hj I hI).ψ x) ^ 2)) / R ^ d.toNat +
           ρ_sea * seaMultiscaleGrad W R (C j hj I hI).K_patch (C j hj I hI).ψ
             (C j hj I hI).ξ_E (C j hj I hI).θ ≤
           p.excess W R μ I + ε * p.q W R (Pair.innerStrip d R I) +
             ∑ z ∈ surfaceCubes d q O,
               (if H < qTilde I z + B_surf I z then
                  c_hot * H + c_V * V_surf I z + c_Z * Z_surf j I z
                else
                  c_q * qTilde I z + c_B * B_surf I z + c_V * V_surf I z +
                    c_Z * Z_surf j I z + c_0 / w * H)) →
        (let s := (q : ℝ) / R
         let H := s ^ (d.toNat - 1)
         ∀ z ∈ surfaceCubes d q O,
           π.mean (fun I => qTilde I z) ≤
             (a_q / w) * H +
               (b_q / s) * max 0 (p.q W R (enlarged d L q z) - C₂ * s ^ d.toNat)) →
        (let s := (q : ℝ) / R
         ∀ z ∈ surfaceCubes d q O,
           π.mean (fun I => B_surf I z) ≤
             (b_B / s) * K.badCharge η p (enlarged d L q z)) →
        (let s := (q : ℝ) / R
         ∀ z ∈ surfaceCubes d q O,
           π.mean (fun I => V_surf I z) ≤
             (a_V / s) * K.emptyVolume η p (enlarged d L q z) +
               (b_V / s) * K.badCharge η p (enlarged d L q z)) →
        (let s := (q : ℝ) / R
         let H := s ^ (d.toNat - 1)
         ∀ z ∈ surfaceCubes d q O,
           Ξ.mean (fun j => π.mean (fun I => Z_surf j I z)) ≤ (a_Z / w) * H) →
        Pair.Replacement W K μ η C₁ C₂ Cw ε ξ q O π p := by
  filter_upwards [eventually_seaBulkDefect_le d W hR hbal hξ] with L hbulk
  intro _ K O π p S hS C qTilde B_surf V_surf Z_surf hqT_nn hB_nn hV_cap
    hdraw hmean_q hmean_B hmean_V hmean_Z
  exact replacement_of_section15_bounds Ξ W hR hw K μ η C₁ C₂ Cw ε ξ hq O π p hϑ S hS C
    hbulk qTilde B_surf V_surf Z_surf hc_hot hc_q hc_B hc_V hc_Z hc_0 hm_V
    hqT_nn hB_nn hV_cap hdraw hmean_q hmean_B hmean_V hmean_Z ha_q ha_V hC₁_w hC₁_V hCw

end ReplacementAssembly

end TruncatedPair
end WeakExchange
