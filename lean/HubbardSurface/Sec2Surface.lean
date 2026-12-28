-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Defs
public import HubbardSurface.Utility
public import HubbardSurface.Sec1Constants
public import HubbardFerro.Hooks
public import HubbardFerro.Excess.FermiShell
public import HubbardCoexistence.Phys.Bridge.Operators
public import HubbardCoexistence.Phys.Bridge.Torus

/-!
# Section 2: Trace Inequality with Surface Term (Proposition 2.2) and Many-Hole Lower Bound (Theorem 2.3)

Combines Lemma 2.1 (`HubbardSurface.Utility.lemma_2_1`), Hook D-2 (`hook_D2_single_triple`),
Hook D-1(b) (`hook_D1_eq33_retained_excess_fn`), and `fermi_rho_and_negE_asymp` to prove
Proposition 2.2 and Main Theorem 2.3 cleanly from Lean's three standard axioms.
-/

@[expose] public section

noncomputable section

namespace HubbardSurface.Sec2

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface
open HubbardSurface.Utility HubbardSurface.Sec1
open HubbardTexture (TorMom)
open scoped BigOperators InnerProductSpace Matrix ComplexOrder

/-- A unit spinor `χ : Fin 2 → ℂ` has unit Bloch vector `∑ a : Fin 3, (blochVec χ a)^2 = 1`. -/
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

/-- Lower bound on `boundaryB` via Lemma 2.1: `c_surf * φ_μ(|Ω|) ≤ boundaryB d μ Ω χ`. -/
lemma boundaryB_ge_surfacePhi (d : Dim) :
    ∃ c : ℝ, 0 < c ∧ ∀ (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ),
        (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) →
        c * surfacePhi d μ (Ω.card : ℝ) ≤ boundaryB d μ Ω χ := by
  obtain ⟨c, hc, hlem⟩ := lemma_2_1 d 3
  refine ⟨c, hc, fun μ hμ hμ1 Ω χ hχ => ?_⟩
  have h1 := hlem μ hμ hμ1 Ω (magField Ω χ)
    (fun x hx => by
      simp only [magField, if_pos hx]
      exact blochVec_norm_sq_eq_one (χ x) (hχ x hx))
    (fun x hx a => by simp [magField, hx])
  have hhat : ∀ K (a : Fin 3),
      (∑ x ∈ Ω, UnitAddTorus.mFourier (-x) K * ((magField Ω χ x a : ℝ) : ℂ)) =
        magHat Ω χ K a := fun K a => by
    unfold magHat
    refine Finset.sum_congr rfl fun x hx => ?_
    simp [magField, hx]
  refine h1.trans (le_of_eq ?_)
  unfold boundaryB
  refine integral_congr_ae (Filter.Eventually.of_forall fun K => ?_)
  simp_rw [hhat]

/-- Nonnegativity of `turnW d n₀ s₀ Ω χ Γ` for any unit spinor field `χ` and admissible `Γ`. -/
lemma turnW_nonneg (d : Dim) (n₀ s₀ : ℕ)
    (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ)
    (hχ : ∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    (hΓ : IsAdmissibleGamma Ω χ Γ) :
    0 ≤ turnW d n₀ s₀ Ω χ Γ := by
  unfold turnW scaleAvg
  have hcoeff_nn : 0 ≤ (if d = .d3 then (1 / 2 : ℝ) else 1 / 4) := by split_ifs <;> norm_num
  refine mul_nonneg hcoeff_nn (Finset.sum_nonneg fun a _ => ?_)
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => ?_)
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun p q => Γ (x, p) (x, q)
  have hD_psd : D.PosSemidef := hΓ.1.submatrix (fun p : Fin 2 => (x, p))
  have hM_le_one : ∀ z : Fin d.toNat → ℤ,
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (if d = .d3 then (if z ∈ Ω then rankOneProj (χ z) else 0)
         else HubbardPlane.signN (if z ∈ Ω then rankOneProj (χ z) else 0))).PosSemidef := by
    intro z
    by_cases hz : z ∈ Ω
    · have hunit := hχ z hz
      have hP_psd : (rankOneProj (χ z)).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun v => ?_⟩
        · ext p q; simp [rankOneProj, Matrix.conjTranspose_apply, mul_comm]
        · have hsum : star v ⬝ᵥ rankOneProj (χ z) *ᵥ v =
              (∑ p : Fin 2, star (v p) * χ z p) * star (∑ p : Fin 2, star (v p) * χ z p) := by
            simp only [dotProduct, Matrix.mulVec, rankOneProj, Matrix.of_apply, Fin.sum_univ_two,
              Pi.star_apply, star_add, star_mul, star_star]
            ring
          rw [hsum, Complex.star_def, Complex.mul_conj']
          exact_mod_cast sq_nonneg ‖∑ p : Fin 2, star (v p) * χ z p‖
      have h1P_psd : (1 - rankOneProj (χ z)).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun v => ?_⟩
        · ext p q
          simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_psd.1.eq]
        · have hcs : ‖∑ p : Fin 2, star (v p) * χ z p‖ ^ 2 ≤
              (∑ p : Fin 2, ‖v p‖ ^ 2) * (∑ p : Fin 2, ‖χ z p‖ ^ 2) := by
            have h1 := norm_sum_le (Finset.univ : Finset (Fin 2)) (fun p => star (v p) * χ z p)
            have h2 : (∑ p : Fin 2, ‖star (v p) * χ z p‖) ^ 2 ≤
                (∑ p : Fin 2, ‖v p‖ ^ 2) * (∑ p : Fin 2, ‖χ z p‖ ^ 2) := by
              have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2))
                (fun p => ‖v p‖) (fun p => ‖χ z p‖)
              simpa [norm_mul, norm_star] using this
            calc ‖∑ p : Fin 2, star (v p) * χ z p‖ ^ 2
                ≤ (∑ p : Fin 2, ‖star (v p) * χ z p‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) h1 2
              _ ≤ (∑ p : Fin 2, ‖v p‖ ^ 2) * (∑ p : Fin 2, ‖χ z p‖ ^ 2) := h2
          rw [hunit, mul_one] at hcs
          have heval : star v ⬝ᵥ (1 - rankOneProj (χ z)) *ᵥ v =
              (((∑ p : Fin 2, ‖v p‖ ^ 2) - ‖∑ p : Fin 2, star (v p) * χ z p‖ ^ 2 : ℝ) : ℂ) := by
            simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
            have hleft : star v ⬝ᵥ v = ((∑ p : Fin 2, ‖v p‖ ^ 2 : ℝ) : ℂ) := by
              simp only [dotProduct, Pi.star_apply, Complex.star_def, Fin.sum_univ_two, Complex.ofReal_add]
              congr 1 <;> (rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow])
            have hright : star v ⬝ᵥ rankOneProj (χ z) *ᵥ v =
                ((‖∑ p : Fin 2, star (v p) * χ z p‖ ^ 2 : ℝ) : ℂ) := by
              have hsum : star v ⬝ᵥ rankOneProj (χ z) *ᵥ v =
                  (∑ p : Fin 2, star (v p) * χ z p) * star (∑ p : Fin 2, star (v p) * χ z p) := by
                simp only [dotProduct, Matrix.mulVec, rankOneProj, Matrix.of_apply, Fin.sum_univ_two,
                  Pi.star_apply, star_add, star_mul, star_star]
                ring
              rw [hsum, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
            rw [hleft, hright, Complex.ofReal_sub]
          rw [heval]
          exact_mod_cast sub_nonneg.mpr hcs
      split_ifs with hd3
      · simpa [hz] using h1P_psd
      · have htr1 : (rankOneProj (χ z)).trace = 1 := by
          simp only [Matrix.trace, Matrix.diag_apply, rankOneProj, Matrix.of_apply, Fin.sum_univ_two,
            Complex.star_def, Complex.mul_conj']
          have h1 : ((‖χ z 0‖ ^ 2 : ℝ) : ℂ) + ((‖χ z 1‖ ^ 2 : ℝ) : ℂ) =
              (((‖χ z 0‖ ^ 2 + ‖χ z 1‖ ^ 2 : ℝ) : ℂ)) := (Complex.ofReal_add _ _).symm
          have h2 : ‖χ z 0‖ ^ 2 + ‖χ z 1‖ ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hunit
          simpa [Complex.ofReal_pow, h2] using h1
        have hsign : (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            HubbardPlane.signN (rankOneProj (χ z)) = (2 : ℝ) • (1 - rankOneProj (χ z)) := by
          unfold HubbardPlane.signN
          rw [htr1, one_smul]
          ext p q
          simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
            Complex.real_smul, smul_eq_mul, Complex.ofReal_ofNat]
          ring
        simp only [hz, ↓reduceIte, hsign]
        exact h1P_psd.smul (by norm_num : (0 : ℝ) ≤ 2)
    · split_ifs with hd3
      · simp only [hz, ↓reduceIte, sub_zero]
        exact Matrix.PosSemidef.one
      · have hsign0 : HubbardPlane.signN (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
          unfold HubbardPlane.signN; simp
        simp only [hz, ↓reduceIte, hsign0, sub_zero]
        exact Matrix.PosSemidef.one
  have hA_psd : ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (if d = .d3 then (if x.1 + Pi.single a (s : ℤ) ∈ Ω then rankOneProj (χ (x.1 + Pi.single a (s : ℤ))) else 0)
       else HubbardPlane.signN (if x.1 + Pi.single a (s : ℤ) ∈ Ω then rankOneProj (χ (x.1 + Pi.single a (s : ℤ))) else 0)) -
      (if d = .d3 then (if x.1 - Pi.single a (s : ℤ) ∈ Ω then rankOneProj (χ (x.1 - Pi.single a (s : ℤ))) else 0)
       else HubbardPlane.signN (if x.1 - Pi.single a (s : ℤ) ∈ Ω then rankOneProj (χ (x.1 - Pi.single a (s : ℤ))) else 0))).PosSemidef := by
    have hsplit : (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (if d = .d3 then (if x.1 + Pi.single a (s : ℤ) ∈ Ω then rankOneProj (χ (x.1 + Pi.single a (s : ℤ))) else 0)
         else HubbardPlane.signN (if x.1 + Pi.single a (s : ℤ) ∈ Ω then rankOneProj (χ (x.1 + Pi.single a (s : ℤ))) else 0)) -
        (if d = .d3 then (if x.1 - Pi.single a (s : ℤ) ∈ Ω then rankOneProj (χ (x.1 - Pi.single a (s : ℤ))) else 0)
         else HubbardPlane.signN (if x.1 - Pi.single a (s : ℤ) ∈ Ω then rankOneProj (χ (x.1 - Pi.single a (s : ℤ))) else 0)) =
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (if d = .d3 then (if x.1 + Pi.single a (s : ℤ) ∈ Ω then rankOneProj (χ (x.1 + Pi.single a (s : ℤ))) else 0)
         else HubbardPlane.signN (if x.1 + Pi.single a (s : ℤ) ∈ Ω then rankOneProj (χ (x.1 + Pi.single a (s : ℤ))) else 0))) +
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (if d = .d3 then (if x.1 - Pi.single a (s : ℤ) ∈ Ω then rankOneProj (χ (x.1 - Pi.single a (s : ℤ))) else 0)
         else HubbardPlane.signN (if x.1 - Pi.single a (s : ℤ) ∈ Ω then rankOneProj (χ (x.1 - Pi.single a (s : ℤ))) else 0))) := by
      ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsplit]
    exact (hM_le_one _).add (hM_le_one _)
  have htr_nn : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, A.PosSemidef → B.PosSemidef →
      0 ≤ (A * B).trace.re := by
    intro A B hA hB
    have hmul := hB.1.spectral_theorem
    have htr_eq : (A * B).trace =
        ∑ k : Fin 2, ((hB.1.eigenvalues k : ℝ) : ℂ) *
          (star (fun i => (hB.1.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) i k) ⬝ᵥ
            A *ᵥ (fun i => (hB.1.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) i k)) := by
      have hB_eq : B = (hB.1.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
          Matrix.diagonal (RCLike.ofReal ∘ hB.1.eigenvalues) *
          star (hB.1.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) := by
        simpa [Unitary.conjStarAlgAut_apply] using hmul
      conv_lhs => rw [hB_eq, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, dotProduct, Matrix.mulVec,
        Matrix.star_apply, Pi.star_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [htr_eq, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg (hB.eigenvalues_nonneg k)
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 _)).1
  exact htr_nn _ D hA_psd hD_psd

/-- **Proposition 2.2 (`prop:trace`):** Trace inequality with the positive surface term
`c μ^{1 + d/2} φ_μ(|Ω|)`, where `c > 0` depends only on `d`. -/
theorem proposition_2_2 (d : Dim) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n₀ : ℕ), 1 ≤ n₀ → ∀ (ζ : ℝ), 0 < ζ →
        ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (η : ℝ), 0 < η → η ≤ η₀ →
          ∃ μ₀ : ℝ, 0 < μ₀ ∧ μ₀ ≤ 1 ∧ ∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
            η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) →
            Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η →
            ∀ (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
              (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
              (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) →
              IsAdmissibleGamma Ω χ Γ →
              -(1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) * (Ω.card : ℝ) +
                c * μ ^ (1 + d.toReal / 2) * surfacePhi d μ (Ω.card : ℝ) ≤
                formQ d (thetaVal d) n₀ s₀ Ω χ Γ - μ * Γ.trace.re := by
  obtain ⟨c₁, C, hc₁, _, hD2⟩ := HubbardFerro.Hooks.hook_D2_single_triple d
  obtain ⟨c_s, hc_s, hB⟩ := boundaryB_ge_surfacePhi d
  refine ⟨c₁ * c_s, mul_pos hc₁ hc_s, fun n₀ hn₀ ζ hζ => ?_⟩
  obtain ⟨η₁, hη₁, hD2'⟩ := hD2 n₀ hn₀
  obtain ⟨η₂, hη₂, hneg⟩ := HubbardFerro.Excess.fermi_rho_and_negE_asymp d n₀ hn₀ hζ
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun η hη hηle => ?_⟩
  obtain ⟨μ₁, hμ₁, hD2''⟩ := hD2' η hη (hηle.trans (min_le_left _ _))
  obtain ⟨μ₂, hμ₂, hneg'⟩ := hneg η hη (hηle.trans (min_le_right _ _))
  refine ⟨min 1 (min μ₁ μ₂), lt_min one_pos (lt_min hμ₁ hμ₂), min_le_left _ _,
    fun μ s₀ hμ hμle hs₀ hlo hhi Ω χ Γ hχ hΓ => ?_⟩
  have hμ1 : μ ≤ 1 := hμle.trans (min_le_left _ _)
  have hμD2 : μ ≤ μ₁ := hμle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμneg : μ ≤ μ₂ := hμle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h1 := (hD2'' μ s₀ hμ hμD2 hs₀ hlo hhi Ω χ Γ hχ hΓ).1
  have h2 := (hneg' μ s₀ hμ hμneg hs₀ hlo hhi).2
  have hneg_le : (∫ p : TorMom d.toNat, negPartE d n₀ s₀ μ p) ≤
      (1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) := by
    have hab := (abs_le.mp h2).2
    linarith
  have hturn_nn : 0 ≤ turnW d n₀ s₀ Ω χ Γ := turnW_nonneg d n₀ s₀ Ω χ Γ hχ hΓ
  have hB_ge := hB μ hμ hμ1 Ω χ hχ
  have hμ_pow_nn : 0 ≤ μ ^ (1 + d.toReal / 2) := Real.rpow_nonneg hμ.le _
  have hsurf : c₁ * c_s * μ ^ (1 + d.toReal / 2) * surfacePhi d μ (Ω.card : ℝ) ≤
      HubbardFerro.excessX d n₀ s₀ μ Ω χ Γ := by
    have h1' : c₁ * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ω χ ≤
        HubbardFerro.excessX d n₀ s₀ μ Ω χ Γ := by
      nlinarith
    have h2' : c₁ * c_s * μ ^ (1 + d.toReal / 2) * surfacePhi d μ (Ω.card : ℝ) ≤
        c₁ * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ω χ := by
      have := mul_le_mul_of_nonneg_left hB_ge (mul_nonneg hc₁.le hμ_pow_nn)
      linarith
    exact h2'.trans h1'
  unfold HubbardFerro.excessX at hsurf
  have hΩ_nn : 0 ≤ (Ω.card : ℝ) := Nat.cast_nonneg _
  nlinarith

/-! ### Nonnegativity of `⟨p_x⟩_ρ` and `⟨K⟩_ρ` on projected `h`-hole states -/

lemma emptyOp_apply {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) (ψ : Fock (V × Fin 2)) (T : Finset (V × Fin 2)) :
    (emptyOp x ψ) T = if (x, (0 : Fin 2)) ∉ T ∧ (x, (1 : Fin 2)) ∉ T then ψ T else 0 := by
  unfold emptyOp
  rw [Module.End.mul_apply, LinearMap.sub_apply]
  change (((1 : Module.End ℂ (Fock (V × Fin 2))) -
        create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2))) ψ) T -
      ((create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2)))
        (((1 : Module.End ℂ (Fock (V × Fin 2))) -
          create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2))) ψ)) T = _
  rw [HubbardCoexistence.Phys.create_annihilate_self_apply, LinearMap.sub_apply]
  change ψ T - ((create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2))) ψ) T -
    (if (x, (0 : Fin 2)) ∈ T then
      ψ T - ((create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2))) ψ) T else 0) = _
  rw [HubbardCoexistence.Phys.create_annihilate_self_apply]
  by_cases h0 : (x, (0 : Fin 2)) ∈ T <;> by_cases h1 : (x, (1 : Fin 2)) ∈ T <;> simp [h0, h1]

lemma stateExpect_emptyOp_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) (ρ : Module.End ℂ (Fock (V × Fin 2))) (hpos : ρ.IsPositive) :
    0 ≤ stateExpect (emptyOp x) ρ := by
  unfold stateExpect
  let b := (EuclideanSpace.basisFun (Finset (V × Fin 2)) ℂ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℂ b (emptyOp x * ρ), Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun S _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, Module.End.mul_apply, emptyOp_apply]
  split_ifs
  · have h1 : ((ρ (EuclideanSpace.single S (1 : ℂ))).ofLp S).re = basisProb ρ S := by
      unfold basisProb
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [h1]
    exact basisProb_nonneg hpos S
  · simp

/-- For any pure state `ψ` in `projectedSpace ⊓ electronSector (N - h)`, `⟨ψ, K ψ⟩ ≥ 0`. -/
lemma inner_torusKOp_nonneg (d : Dim) (L h : ℕ) [NeZero L]
    (hhN : h ≤ torusSites d L)
    (ψ : Fock (Site d.toNat L × Fin 2))
    (hψ : ψ ∈ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) :
    0 ≤ (⟪ψ, torusKOp d L h ψ⟫_ℂ).re := by
  have hproj : ψ ∈ projectedSpace (Site d.toNat L) := (Submodule.mem_inf.mp hψ).1
  have hsec : ψ ∈ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) :=
    (Submodule.mem_inf.mp hψ).2
  have hProjψ : projectionOp (Site d.toNat L) ψ = ψ := by
    ext S
    simp only [projectionOp, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hS : NoDouble S
    · simp [hS]
    · simp [hS, hproj S hS]
  have hcardV : Fintype.card (Site d.toNat L) = torusSites d L := by
    unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  -- Expand `⟨ψ, (Π V_hop Π + 2 d h) ψ⟩.re = 2 d h ‖ψ‖^2 - ∑_{Adj x y} ∑_σ Re ⟨ψ, c†_{xσ} c_{yσ} ψ⟩`.
  have hK_expand : (⟪ψ, torusKOp d L h ψ⟫_ℂ).re =
      2 * d.toReal * (h : ℝ) * ∑ S : Finset (Site d.toNat L × Fin 2), ‖ψ S‖ ^ 2 -
        ∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
          if (torusGraph d.toNat L).Adj x y then
            ∑ σ : Fin 2, (⟪ψ, (create (x, σ) * annihilate (y, σ)) ψ⟫_ℂ).re
          else 0 := by
    unfold torusKOp hoppingOp
    have hProjSelf : ∀ φ : Fock (Site d.toNat L × Fin 2),
        ⟪ψ, projectionOp (Site d.toNat L) φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := fun φ => by
      simp only [PiLp.inner_apply, projectionOp, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : NoDouble S
      · simp [hS]
      · simp [hS, hproj S hS]
    rw [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
      inner_add_right, Complex.add_re, Module.End.mul_apply, Module.End.mul_apply, hProjψ,
      hProjSelf, LinearMap.neg_apply, inner_neg_right, Complex.neg_re,
      inner_smul_right]
    have hnorm : ⟪ψ, ψ⟫_ℂ = ((∑ S : Finset (Site d.toNat L × Fin 2), ‖ψ S‖ ^ 2 : ℝ) : ℂ) := by
      simp only [PiLp.inner_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [hnorm, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [LinearMap.sum_apply, inner_sum, Complex.re_sum]
    have hite : ∀ x y : Site d.toNat L,
        (⟪ψ, (if (torusGraph d.toNat L).Adj x y then
          ∑ σ : Fin 2, create (x, σ) * annihilate (y, σ) else 0) ψ⟫_ℂ).re =
        if (torusGraph d.toNat L).Adj x y then
          ∑ σ : Fin 2, (⟪ψ, (create (x, σ) * annihilate (y, σ)) ψ⟫_ℂ).re else 0 := fun x y => by
      split_ifs
      · simp [LinearMap.sum_apply, inner_sum, Complex.re_sum]
      · simp
    simp_rw [hite]
    ring
  rw [hK_expand]
  -- Bound each hopping term `|Re ⟨ψ, c†_{xσ} c_{yσ} ψ⟩| ≤ (1/2) (‖c_{xσ} ψ‖^2 + ‖c_{yσ} ψ‖^2)`
  -- Wait: EVEN BETTER — use `⟨ψ, c†_{xσ} c_{yσ} ψ⟩ = ⟨c_{xσ} ψ, c_{yσ} ψ⟩`!
  -- Wait: on a hop `y → x` with `x ≠ y`, `c_{xσ} ψ` is nonzero ONLY on `S` where `(x, σ) ∉ S` and `insert (x, σ) S` is occupied (hence `x` has electron `(x,σ)` and `y` is empty in `insert (x,σ) S` if we restrict to the support of `c_{yσ} ψ`!)
  have hterm_bound : ∀ (x y : Site d.toNat L) (σ : Fin 2), x ≠ y →
      (⟪ψ, (create (x, σ) * annihilate (y, σ)) ψ⟫_ℂ).re ≤
        (1 / 2 : ℝ) * ∑ S : Finset (Site d.toNat L × Fin 2),
          (if (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S ∧ (y, σ) ∈ S then ‖ψ S‖ ^ 2 else 0) +
        (1 / 2 : ℝ) * ∑ S : Finset (Site d.toNat L × Fin 2),
          (if (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S ∧ (x, σ) ∈ S then ‖ψ S‖ ^ 2 else 0) := by
    intro x y σ hxy
    rw [Module.End.mul_apply, create, LinearMap.adjoint_inner_right, PiLp.inner_apply, Complex.re_sum]
    have h2 : ∀ T : Finset (Site d.toNat L × Fin 2),
        (⟪(annihilate (x, σ) ψ) T, (annihilate (y, σ) ψ) T⟫_ℂ).re ≤
          (1 / 2 : ℝ) * (if (x, (0 : Fin 2)) ∉ T ∧ (x, (1 : Fin 2)) ∉ T ∧
              (y, (0 : Fin 2)) ∉ T ∧ (y, (1 : Fin 2)) ∉ T then
            ‖ψ (insert (y, σ) T)‖ ^ 2 + ‖ψ (insert (x, σ) T)‖ ^ 2 else 0) := by
      intro T
      by_cases hcond : (x, (0 : Fin 2)) ∉ T ∧ (x, (1 : Fin 2)) ∉ T ∧
          (y, (0 : Fin 2)) ∉ T ∧ (y, (1 : Fin 2)) ∉ T
      · rw [if_pos hcond]
        have hxT : (x, σ) ∉ T := by fin_cases σ <;> [exact hcond.1; exact hcond.2.1]
        have hyT : (y, σ) ∉ T := by fin_cases σ <;> [exact hcond.2.2.1; exact hcond.2.2.2]
        have hax : ‖(annihilate (x, σ) ψ) T‖ = ‖ψ (insert (x, σ) T)‖ := by
          simp only [annihilate, LinearMap.coe_mk, AddHom.coe_mk, hxT, ↓reduceIte,
            norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hsign : |jwSign (x, σ) T| = 1 := by
            unfold jwSign
            rw [Finset.abs_prod]
            refine Finset.prod_eq_one fun k _ => ?_
            unfold orbSign; split_ifs <;> norm_num
          rw [hsign, one_mul]
        have hay : ‖(annihilate (y, σ) ψ) T‖ = ‖ψ (insert (y, σ) T)‖ := by
          simp only [annihilate, LinearMap.coe_mk, AddHom.coe_mk, hyT, ↓reduceIte,
            norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hsign : |jwSign (y, σ) T| = 1 := by
            unfold jwSign
            rw [Finset.abs_prod]
            refine Finset.prod_eq_one fun k _ => ?_
            unfold orbSign; split_ifs <;> norm_num
          rw [hsign, one_mul]
        have hcs : (⟪(annihilate (x, σ) ψ) T, (annihilate (y, σ) ψ) T⟫_ℂ).re ≤
            ‖(annihilate (x, σ) ψ) T‖ * ‖(annihilate (y, σ) ψ) T‖ :=
          (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        rw [hax, hay] at hcs
        nlinarith [sq_nonneg (‖ψ (insert (x, σ) T)‖ - ‖ψ (insert (y, σ) T)‖)]
      · rw [if_neg hcond, mul_zero]
        -- At least one of `annihilate (x,σ) ψ T` or `annihilate (y,σ) ψ T` is `0` because `ψ ∈ projectedSpace`!
        have hzero : (annihilate (x, σ) ψ) T = 0 ∨ (annihilate (y, σ) ψ) T = 0 := by
          by_cases hx0 : (x, (0 : Fin 2)) ∈ T
          · left
            simp only [annihilate, LinearMap.coe_mk, AddHom.coe_mk]
            split_ifs with hxσ
            · rfl
            · have hnd : ¬NoDouble (insert (x, σ) T) := fun h => by
                fin_cases σ
                · exact hxσ hx0
                · exact h x ⟨Finset.mem_insert_of_mem hx0, Finset.mem_insert_self _ _⟩
              simp [hproj _ hnd]
          · by_cases hx1 : (x, (1 : Fin 2)) ∈ T
            · left
              simp only [annihilate, LinearMap.coe_mk, AddHom.coe_mk]
              split_ifs with hxσ
              · rfl
              · have hnd : ¬NoDouble (insert (x, σ) T) := fun h => by
                  fin_cases σ
                  · exact h x ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hx1⟩
                  · exact hxσ hx1
                simp [hproj _ hnd]
            · by_cases hy0 : (y, (0 : Fin 2)) ∈ T
              · right
                simp only [annihilate, LinearMap.coe_mk, AddHom.coe_mk]
                split_ifs with hyσ
                · rfl
                · have hnd : ¬NoDouble (insert (y, σ) T) := fun h => by
                    fin_cases σ
                    · exact hyσ hy0
                    · exact h y ⟨Finset.mem_insert_of_mem hy0, Finset.mem_insert_self _ _⟩
                  simp [hproj _ hnd]
              · have hy1 : (y, (1 : Fin 2)) ∈ T := by tauto
                right
                simp only [annihilate, LinearMap.coe_mk, AddHom.coe_mk]
                split_ifs with hyσ
                · rfl
                · have hnd : ¬NoDouble (insert (y, σ) T) := fun h => by
                    fin_cases σ
                    · exact h y ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hy1⟩
                    · exact hyσ hy1
                  simp [hproj _ hnd]
        rcases hzero with hz | hz <;> simp [hz]
    refine (Finset.sum_le_sum fun T _ => h2 T).trans ?_
    rw [← Finset.mul_sum]
    have hsplit : ∑ T : Finset (Site d.toNat L × Fin 2),
        (if (x, (0 : Fin 2)) ∉ T ∧ (x, (1 : Fin 2)) ∉ T ∧
            (y, (0 : Fin 2)) ∉ T ∧ (y, (1 : Fin 2)) ∉ T then
          ‖ψ (insert (y, σ) T)‖ ^ 2 + ‖ψ (insert (x, σ) T)‖ ^ 2 else 0) =
      (∑ T : Finset (Site d.toNat L × Fin 2),
        if (x, (0 : Fin 2)) ∉ T ∧ (x, (1 : Fin 2)) ∉ T ∧
            (y, (0 : Fin 2)) ∉ T ∧ (y, (1 : Fin 2)) ∉ T then ‖ψ (insert (y, σ) T)‖ ^ 2 else 0) +
      (∑ T : Finset (Site d.toNat L × Fin 2),
        if (x, (0 : Fin 2)) ∉ T ∧ (x, (1 : Fin 2)) ∉ T ∧
            (y, (0 : Fin 2)) ∉ T ∧ (y, (1 : Fin 2)) ∉ T then ‖ψ (insert (x, σ) T)‖ ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
    rw [hsplit, mul_add]
    have hinj_sum : ∀ (u v : Site d.toNat L), u ≠ v →
        (∑ T : Finset (Site d.toNat L × Fin 2),
          if (u, (0 : Fin 2)) ∉ T ∧ (u, (1 : Fin 2)) ∉ T ∧
              (v, (0 : Fin 2)) ∉ T ∧ (v, (1 : Fin 2)) ∉ T then ‖ψ (insert (v, σ) T)‖ ^ 2 else 0) ≤
        ∑ S : Finset (Site d.toNat L × Fin 2),
          if (u, (0 : Fin 2)) ∉ S ∧ (u, (1 : Fin 2)) ∉ S ∧ (v, σ) ∈ S then ‖ψ S‖ ^ 2 else 0 := by
      intro u v huv
      let P1 : Finset (Finset (Site d.toNat L × Fin 2)) :=
        Finset.univ.filter fun T => (u, (0 : Fin 2)) ∉ T ∧ (u, (1 : Fin 2)) ∉ T ∧
          (v, (0 : Fin 2)) ∉ T ∧ (v, (1 : Fin 2)) ∉ T
      let P2 : Finset (Finset (Site d.toNat L × Fin 2)) :=
        Finset.univ.filter fun S => (u, (0 : Fin 2)) ∉ S ∧ (u, (1 : Fin 2)) ∉ S ∧ (v, σ) ∈ S
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      have hinj : Set.InjOn (insert (v, σ)) (P1 : Set (Finset (Site d.toNat L × Fin 2))) := by
        intro T₁ hT₁ T₂ hT₂ heq
        have hv1 : (v, σ) ∉ T₁ := by
          have hc := (Finset.mem_filter.mp hT₁).2; fin_cases σ <;> [exact hc.2.2.1; exact hc.2.2.2]
        have hv2 : (v, σ) ∉ T₂ := by
          have hc := (Finset.mem_filter.mp hT₂).2; fin_cases σ <;> [exact hc.2.2.1; exact hc.2.2.2]
        have h1 := congrArg (fun S => S.erase (v, σ)) heq
        rwa [Finset.erase_insert hv1, Finset.erase_insert hv2] at h1
      have hsub : P1.image (insert (v, σ)) ⊆ P2 := by
        intro S hS
        rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
        have hc := (Finset.mem_filter.mp hT).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, Finset.mem_insert_self _ _⟩
        · intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
          · exact huv (congrArg Prod.fst h1)
          · exact hc.1 h2
        · intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
          · exact huv (congrArg Prod.fst h1)
          · exact hc.2.1 h2
      rw [← Finset.sum_image (f := fun S => ‖ψ S‖ ^ 2) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hfirst := hinj_sum x y hxy
    have hsecond :
        (∑ T : Finset (Site d.toNat L × Fin 2),
          if (x, (0 : Fin 2)) ∉ T ∧ (x, (1 : Fin 2)) ∉ T ∧
              (y, (0 : Fin 2)) ∉ T ∧ (y, (1 : Fin 2)) ∉ T then ‖ψ (insert (x, σ) T)‖ ^ 2 else 0) ≤
        ∑ S : Finset (Site d.toNat L × Fin 2),
          if (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S ∧ (x, σ) ∈ S then ‖ψ S‖ ^ 2 else 0 := by
      have hswap : ∀ T : Finset (Site d.toNat L × Fin 2),
          (if (x, (0 : Fin 2)) ∉ T ∧ (x, (1 : Fin 2)) ∉ T ∧
              (y, (0 : Fin 2)) ∉ T ∧ (y, (1 : Fin 2)) ∉ T then ‖ψ (insert (x, σ) T)‖ ^ 2 else 0) =
          (if (y, (0 : Fin 2)) ∉ T ∧ (y, (1 : Fin 2)) ∉ T ∧
              (x, (0 : Fin 2)) ∉ T ∧ (x, (1 : Fin 2)) ∉ T then ‖ψ (insert (x, σ) T)‖ ^ 2 else 0) :=
        fun T => by congr 1; exact propext (by tauto)
      simp_rw [hswap]
      exact hinj_sum y x hxy.symm
    linarith
  -- Sum `hterm_bound` over `x, y, σ` and use `torus_degLe_aux` + `card_emptySites_of_noDouble`!
  have hhop_le :
      (∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
        if (torusGraph d.toNat L).Adj x y then
          ∑ σ : Fin 2, (⟪ψ, (create (x, σ) * annihilate (y, σ)) ψ⟫_ℂ).re
        else 0) ≤
      2 * d.toReal * (h : ℝ) * ∑ S : Finset (Site d.toNat L × Fin 2), ‖ψ S‖ ^ 2 := by
    let F : Site d.toNat L → Site d.toNat L → ℝ := fun u v =>
      ∑ σ : Fin 2, ∑ S : Finset (Site d.toNat L × Fin 2),
        if (u, (0 : Fin 2)) ∉ S ∧ (u, (1 : Fin 2)) ∉ S ∧ (v, σ) ∈ S then ‖ψ S‖ ^ 2 else 0
    have hstep1 :
        (∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
          if (torusGraph d.toNat L).Adj x y then
            ∑ σ : Fin 2, (⟪ψ, (create (x, σ) * annihilate (y, σ)) ψ⟫_ℂ).re
          else 0) ≤
        ∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
          if (torusGraph d.toNat L).Adj x y then (1 / 2 : ℝ) * F x y + (1 / 2 : ℝ) * F y x else 0 := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      split_ifs with hadj
      · have hne : x ≠ y := (torusGraph d.toNat L).ne_of_adj hadj
        calc ∑ σ : Fin 2, (⟪ψ, (create (x, σ) * annihilate (y, σ)) ψ⟫_ℂ).re
            ≤ ∑ σ : Fin 2,
                ((1 / 2 : ℝ) * ∑ S, (if (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S ∧ (y, σ) ∈ S then ‖ψ S‖ ^ 2 else 0) +
                 (1 / 2 : ℝ) * ∑ S, (if (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S ∧ (x, σ) ∈ S then ‖ψ S‖ ^ 2 else 0)) :=
              Finset.sum_le_sum fun σ _ => hterm_bound x y σ hne
          _ = (1 / 2 : ℝ) * F x y + (1 / 2 : ℝ) * F y x := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      · exact le_rfl
    have hsymm_sum :
        (∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
          if (torusGraph d.toNat L).Adj x y then (1 / 2 : ℝ) * F x y + (1 / 2 : ℝ) * F y x else 0) =
        ∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
          if (torusGraph d.toNat L).Adj x y then F x y else 0 := by
      have hsplit :
          (∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
            if (torusGraph d.toNat L).Adj x y then (1 / 2 : ℝ) * F x y + (1 / 2 : ℝ) * F y x else 0) =
          (1 / 2 : ℝ) * (∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
            if (torusGraph d.toNat L).Adj x y then F x y else 0) +
          (1 / 2 : ℝ) * (∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
            if (torusGraph d.toNat L).Adj x y then F y x else 0) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      rw [hsplit]
      have hcomm :
          (∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
            if (torusGraph d.toNat L).Adj x y then F y x else 0) =
          ∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
            if (torusGraph d.toNat L).Adj x y then F x y else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        congr 1; exact propext ((torusGraph d.toNat L).adj_comm x y)
      rw [hcomm]; ring
    have hF_bound :
        (∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
          if (torusGraph d.toNat L).Adj x y then F x y else 0) ≤
        2 * d.toReal * (h : ℝ) * ∑ S : Finset (Site d.toNat L × Fin 2), ‖ψ S‖ ^ 2 := by
      -- Swap `S` to the outside!
      have hrew :
          (∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
            if (torusGraph d.toNat L).Adj x y then F x y else 0) =
          ∑ S : Finset (Site d.toNat L × Fin 2),
            ‖ψ S‖ ^ 2 *
              (∑ x ∈ emptySites S, ∑ y ∈ Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y,
                ∑ σ : Fin 2, if (y, σ) ∈ S then (1 : ℝ) else 0) := by
        have hF_def : ∀ x y : Site d.toNat L,
            (if (torusGraph d.toNat L).Adj x y then F x y else 0) =
            ∑ S : Finset (Site d.toNat L × Fin 2),
              ‖ψ S‖ ^ 2 * (if (torusGraph d.toNat L).Adj x y ∧
                (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then
                ∑ σ : Fin 2, if (y, σ) ∈ S then (1 : ℝ) else 0 else 0) := fun x y => by
          dsimp only [F]
          rw [Finset.sum_comm]
          by_cases hadj : (torusGraph d.toNat L).Adj x y
          · simp only [hadj, ↓reduceIte, true_and]
            refine Finset.sum_congr rfl fun S _ => ?_
            by_cases hx : (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S
            · rcases hx with ⟨hx0, hx1⟩
              simp only [hx0, hx1, not_false_eq_true, and_self, ↓reduceIte, true_and, Finset.mul_sum]
              refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring
            · have hneg : ¬((x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S) := hx
              simp only [hneg, ↓reduceIte, mul_zero]
              exact Finset.sum_eq_zero fun σ _ => by
                rw [if_neg]; intro h; exact hneg ⟨h.1, h.2.1⟩
          · simp [hadj]
        simp_rw [hF_def]
        have hswap1 : ∀ x : Site d.toNat L,
            (∑ y : Site d.toNat L, ∑ S : Finset (Site d.toNat L × Fin 2),
              ‖ψ S‖ ^ 2 * (if (torusGraph d.toNat L).Adj x y ∧
                (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then
                ∑ σ : Fin 2, if (y, σ) ∈ S then (1 : ℝ) else 0 else 0)) =
            ∑ S : Finset (Site d.toNat L × Fin 2), ∑ y : Site d.toNat L,
              ‖ψ S‖ ^ 2 * (if (torusGraph d.toNat L).Adj x y ∧
                (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then
                ∑ σ : Fin 2, if (y, σ) ∈ S then (1 : ℝ) else 0 else 0) :=
          fun x => Finset.sum_comm
        simp_rw [hswap1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        simp_rw [← Finset.mul_sum]
        congr 1
        simp_rw [emptySites, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S
        · simp only [hx, ↓reduceIte]
          refine Finset.sum_congr rfl fun y _ => by simp [hx]
        · simp only [hx, ↓reduceIte]
          exact Finset.sum_eq_zero fun y _ => by simp [hx]
      rw [hrew, Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases hgood : NoDouble S ∧ S.card = torusSites d L - h
      · have hper_y : ∀ y : Site d.toNat L, (∑ σ : Fin 2, if (y, σ) ∈ S then (1 : ℝ) else 0) ≤ 1 := by
          intro y
          rw [Fin.sum_univ_two]
          by_cases h0 : (y, (0 : Fin 2)) ∈ S
          · have h1 : (y, (1 : Fin 2)) ∉ S := fun h1 => hgood.1 y ⟨h0, h1⟩
            simp [h0, h1]
          · by_cases h1 : (y, (1 : Fin 2)) ∈ S <;> simp [h0, h1]
        have hdeg : ∀ x : Site d.toNat L,
            ((Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y).card : ℝ) ≤ 2 * d.toReal := fun x => by
          have h1 := HubbardCoexistence.Phys.torus_degLe_aux d.toNat L x
          have hnat : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
          have h2 : ((Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y).card : ℝ) ≤ (2 * d.toNat : ℕ) := by
            exact_mod_cast h1
          simpa [hnat] using h2
        have hcard_e : (emptySites S).card = h := by
          have hsum := card_emptySites_of_noDouble hgood.1
          rw [hcardV, hgood.2] at hsum; omega
        have hinner :
            (∑ x ∈ emptySites S, ∑ y ∈ (Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y),
              ∑ σ : Fin 2, if (y, σ) ∈ S then (1 : ℝ) else 0) ≤ 2 * d.toReal * (h : ℝ) := by
          have h1 :
              (∑ x ∈ emptySites S, ∑ y ∈ (Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y),
                ∑ σ : Fin 2, if (y, σ) ∈ S then (1 : ℝ) else 0) ≤
              ∑ x ∈ emptySites S, ∑ _y ∈ (Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y), (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hper_y y
          have h2 :
              (∑ x ∈ emptySites S, ∑ _y ∈ (Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y), (1 : ℝ)) =
              ∑ x ∈ emptySites S, ((Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y).card : ℝ) := by
            simp
          have h3 :
              (∑ x ∈ emptySites S, ((Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y).card : ℝ)) ≤
              ∑ _x ∈ emptySites S, (2 * d.toReal) :=
            Finset.sum_le_sum fun x _ => hdeg x
          have h4 : (∑ _x ∈ emptySites S, (2 * d.toReal)) = 2 * d.toReal * (h : ℝ) := by
            simp [hcard_e]; ring
          linarith only [h1, h2, h3, h4]
        have hmul := mul_le_mul_of_nonneg_left hinner (sq_nonneg ‖ψ S‖)
        linarith
      · have hψ0 : ψ S = 0 := by
          by_cases hnd : NoDouble S
          · exact hsec S (fun hc => hgood ⟨hnd, hc⟩)
          · exact hproj S hnd
        simp [hψ0]
    exact hstep1.trans (hsymm_sum ▸ hF_bound)
  linarith

lemma stateExpect_torusKOp_nonneg (d : Dim) (L h : ℕ) [NeZero L]
    (hhN : h ≤ torusSites d L)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hpos : ρ.IsPositive) (hsupp : LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) :
    0 ≤ stateExpect (torusKOp d L h) ρ := by
  -- Spectral theorem for positive `ρ` on finite-dimensional `Fock`:
  -- `ρ = ∑ k, λ_k |u_k⟩⟨u_k|` with `λ_k ≥ 0`, and if `λ_k > 0` then `u_k = λ_k⁻¹ • ρ u_k ∈ range ρ`!
  have hsym := hpos.1
  let n := Module.finrank ℂ (Fock (Site d.toNat L × Fin 2))
  let eb := hsym.eigenvectorBasis (hn := rfl)
  let ev := hsym.eigenvalues (hn := rfl)
  have htr : stateExpect (torusKOp d L h) ρ =
      ∑ k : Fin n, ev k * (⟪eb k, torusKOp d L h (eb k)⟫_ℂ).re := by
    unfold stateExpect
    rw [LinearMap.trace_eq_matrix_trace ℂ eb.toBasis (torusKOp d L h * ρ), Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (torusKOp d L h * ρ) (eb k) = ((ev k : ℝ) : ℂ) • torusKOp d L h (eb k) := by
      rw [Module.End.mul_apply, hsym.apply_eigenvectorBasis, RCLike.ofReal_eq_complex_ofReal, map_smul]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, h1, OrthonormalBasis.repr_apply_apply,
      inner_smul_right, Complex.re_ofReal_mul]
  rw [htr]
  refine Finset.sum_nonneg fun k _ => ?_
  have hev_nn : 0 ≤ ev k := by
    have h1 := hpos.re_inner_nonneg_right (eb k)
    rw [hsym.apply_eigenvectorBasis, RCLike.ofReal_eq_complex_ofReal, inner_smul_right,
      inner_self_eq_norm_sq_to_K, eb.orthonormal.1 k] at h1
    simpa using h1
  by_cases h0 : ev k = 0
  · simp [h0]
  · have hpos_k : 0 < ev k := lt_of_le_of_ne hev_nn (Ne.symm h0)
    have hmem : eb k ∈ projectedSpace (Site d.toNat L) ⊓
        electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) := by
      have hin : eb k ∈ LinearMap.range ρ := by
        refine ⟨((ev k)⁻¹ : ℂ) • eb k, ?_⟩
        rw [map_smul, hsym.apply_eigenvectorBasis, smul_smul, RCLike.ofReal_eq_complex_ofReal,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos_k.ne'), one_smul]
      exact hsupp hin
    exact mul_nonneg hev_nn (inner_torusKOp_nonneg d L h hhN (eb k) hmem)

/-- **Theorem 2.3 (`thm:general`, Main Theorem #1):** Many-hole kinetic lower bound with surface term. -/
theorem theorem_2_3_proved (d : Dim) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ M₀ ζ : ℝ, 1 ≤ M₀ → 0 < ζ → ζ < 1 →
        ∃ ε₀ C₁ Q₀ : ℝ, 0 < ε₀ ∧ 0 < C₁ ∧ 0 < Q₀ ∧
          ∀ (ε μ : ℝ) (L h : ℕ) [NeZero L]
            (Ω : Finset (Site d.toNat L))
            (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
            0 < ε → ε ≤ ε₀ → C₁ / ε ≤ (L : ℝ) →
            0 < μ → μ ≤ M₀ * ε ^ 2 →
            1 ≤ h → h ≤ torusSites d L →
            ρ.IsPositive → LinearMap.trace ℂ _ ρ = 1 →
            LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
              electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
            (μ - ζ * ε ^ 2) * (h : ℝ) -
              (1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) * (Ω.card : ℝ) +
              c₁ * μ ^ (1 + d.toReal / 2) * surfacePhi d μ (Ω.card : ℝ) ≤
              stateExpect (torusKOp d L h) ρ +
                Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, stateExpect (emptyOp x) ρ := by
  obtain ⟨c_D2, _, hc_D2, _, hD2⟩ := HubbardFerro.Hooks.hook_D2_single_triple d
  obtain ⟨c_s, hc_s, hB⟩ := boundaryB_ge_surfacePhi d
  let c_main : ℝ := min (fermiL1 d) (c_D2 * c_s / 2)
  have hc_main_pos : 0 < c_main := lt_min (fermiL1_pos d) (by positivity)
  have hc_main_le_L : c_main ≤ fermiL1 d := min_le_left _ _
  have hc_main_le_half : c_main ≤ c_D2 * c_s / 2 := min_le_right _ _
  refine ⟨c_main, hc_main_pos, fun M₀ ζ hM₀ hζ hζ1 => ?_⟩
  let ζ' : ℝ := ζ / (M₀ + 1)
  have hζ'_pos : 0 < ζ' := div_pos hζ (by linarith)
  have hζ'_le1 : ζ' ≤ 1 := by
    dsimp only [ζ']
    rw [div_le_one (by linarith)]
    linarith
  have hζ_le_M₀ : ζ ≤ M₀ := by linarith
  obtain ⟨n₀, hn₀, hD1⟩ := HubbardFerro.Hooks.hook_D1_eq33_retained_excess_fn d ζ' ζ M₀ 1
    hζ'_pos hζ'_le1 hζ hζ_le_M₀ one_pos
  obtain ⟨η₀, hη₀, hD2'⟩ := hD2 n₀ hn₀
  let μ_max : ℝ → ℝ := fun r =>
    if hr : 0 < r ∧ r ≤ η₀ then min 1 (Classical.choose (hD2' r hr.1 hr.2)) else 1
  have hμ_max_pos : ∀ r : ℝ, 0 < r → 0 < μ_max r := fun r hr => by
    dsimp only [μ_max]
    split_ifs with h
    · exact lt_min one_pos (Classical.choose_spec (hD2' r h.1 h.2)).1
    · exact one_pos
  obtain ⟨η_scale, ε₀, C₁, C_box, Q₀, hηs_pos, hηs_le, hε₀_pos, hε₀_sq, hC₁_pos, _, hQ₀_pos, hmain⟩ :=
    hD1 η₀ hη₀ μ_max hμ_max_pos
  refine ⟨ε₀, C₁, Q₀, hε₀_pos, hC₁_pos, hQ₀_pos, fun ε μ L h _ Ω ρ hε hεle hLge hμ hμle hh1 hhN hpos htr hsupp => ?_⟩
  by_cases hsmall : μ ≤ ζ * ε ^ 2
  · have hK_nn : 0 ≤ stateExpect (torusKOp d L h) ρ := stateExpect_torusKOp_nonneg d L h hhN ρ hpos hsupp
    have hp_nn : 0 ≤ Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, stateExpect (emptyOp x) ρ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => stateExpect_emptyOp_nonneg x ρ hpos)
    have h1 : (μ - ζ * ε ^ 2) * (h : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    have h2 : c_main * μ ^ (1 + d.toReal / 2) * surfacePhi d μ (Ω.card : ℝ) ≤
        (1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) * (Ω.card : ℝ) := by
      have hphi := surfacePhi_le_self d μ (Ω.card : ℝ)
      have hμp : 0 ≤ μ ^ (1 + d.toReal / 2) := Real.rpow_nonneg hμ.le _
      have hL_le : c_main ≤ (1 + ζ) * fermiL1 d := by
        have := fermiL1_pos d; nlinarith
      calc c_main * μ ^ (1 + d.toReal / 2) * surfacePhi d μ (Ω.card : ℝ)
          ≤ c_main * μ ^ (1 + d.toReal / 2) * (Ω.card : ℝ) :=
            mul_le_mul_of_nonneg_left hphi (mul_nonneg hc_main_pos.le hμp)
        _ ≤ (1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) * (Ω.card : ℝ) := by
            have := mul_le_mul_of_nonneg_right hL_le (mul_nonneg hμp (Nat.cast_nonneg (α := ℝ) Ω.card))
            linarith
    linarith
  · push_neg at hsmall
    obtain ⟨s₀, nW, center, side, η, mL, pw, χ, Γ,
      hs₀, hlo, hhi, hside, hη01, hηsum, hηsupp, _, _, _, hpw0, hpw1, hχΓ, _, _, hineq⟩ :=
      hmain ε μ L h ρ Ω hε hεle hLge hsmall.le hμle hh1 hhN hpos htr hsupp
    have hμ_le_max : μ ≤ μ_max η_scale := by
      have hεsq : ε ^ 2 ≤ ε₀ ^ 2 := pow_le_pow_left₀ hε.le hεle 2
      have hM0 : 0 ≤ M₀ := by linarith
      exact hμle.trans ((mul_le_mul_of_nonneg_left hεsq hM0).trans hε₀_sq)
    have hμ_le1 : μ ≤ 1 := by
      have : μ_max η_scale ≤ 1 := by
        dsimp only [μ_max]; split_ifs with h
        · exact min_le_left _ _
        · exact le_rfl
      exact hμ_le_max.trans this
    have hμ_le_D2 : μ ≤ Classical.choose (hD2' η_scale hηs_pos hηs_le) := by
      have hcond : 0 < η_scale ∧ η_scale ≤ η₀ := ⟨hηs_pos, hηs_le⟩
      have h1 : μ_max η_scale = min 1 (Classical.choose (hD2' η_scale hηs_pos hηs_le)) := by
        dsimp only [μ_max]; rw [dif_pos hcond]
      rw [h1] at hμ_le_max
      exact hμ_le_max.trans (min_le_right _ _)
    have hD2_spec := (Classical.choose_spec (hD2' η_scale hηs_pos hηs_le)).2
    let Qi := fun i => windowBox d L (1 / ε) (side i * ε) (center i)
    let Ωzi := fun i => liftTorusBox d L (center i) (Ω ∩ Qi i)
    have hcard_eq : ∀ i : Fin nW, (Ωzi i).card = (Ω ∩ Qi i).card := fun i => by
      refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
      funext j
      have hcoord_eq : torusCoord (x j - center i j) = torusCoord (y j - center i j) :=
        congrFun hxy j
      have hcoe : ∀ a : ZMod L, ((torusCoord a : ℤ) : ZMod L) = a := fun a => by
        unfold torusCoord
        split_ifs <;> simp
      have hsub_eq : x j - center i j = y j - center i j := by
        rw [← hcoe (x j - center i j), ← hcoe (y j - center i j), hcoord_eq]
      exact sub_left_inj.mp hsub_eq
    have hcover : Ω.card ≤ ∑ i : Fin nW, (Ωzi i).card := by
      have hsub : Ω ⊆ Finset.univ.biUnion fun i : Fin nW => Ω ∩ Qi i := by
        intro x hx
        have hne_zero : ∃ i : Fin nW, η i x ≠ 0 := by
          by_contra hall
          push_neg at hall
          have h0 : ∑ i : Fin nW, (η i x) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by simp [hall i]
          linarith [hηsum x]
        obtain ⟨i, hi⟩ := hne_zero
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_inter.mpr ⟨hx, hηsupp i x hi⟩⟩
      calc Ω.card ≤ (Finset.univ.biUnion fun i : Fin nW => Ω ∩ Qi i).card := Finset.card_le_card hsub
        _ ≤ ∑ i : Fin nW, (Ω ∩ Qi i).card := Finset.card_biUnion_le
        _ = ∑ i : Fin nW, (Ωzi i).card := Finset.sum_congr rfl fun i _ => (hcard_eq i).symm
    have hexcess_lb :
        c_D2 * c_s * μ ^ (1 + d.toReal / 2) * surfacePhi d μ (Ω.card : ℝ) ≤
          ∑ ω : Fin mL, pw ω * ∑ i : Fin nW, excessX d n₀ s₀ μ (Ωzi i) (χ ω i) (Γ ω i) := by
      have hper : ∀ ω : Fin mL, ∀ i : Fin nW,
          c_D2 * c_s * μ ^ (1 + d.toReal / 2) * surfacePhi d μ ((Ωzi i).card : ℝ) ≤
            excessX d n₀ s₀ μ (Ωzi i) (χ ω i) (Γ ω i) := by
        intro ω i
        have h1 := (hD2_spec μ s₀ hμ hμ_le_D2 hs₀ hlo hhi (Ωzi i) (χ ω i) (Γ ω i)
          (hχΓ ω i).1 (hχΓ ω i).2).1
        have hturn := turnW_nonneg d n₀ s₀ (Ωzi i) (χ ω i) (Γ ω i) (hχΓ ω i).1 (hχΓ ω i).2
        have hB_ge := hB μ hμ hμ_le1 (Ωzi i) (χ ω i) (hχΓ ω i).1
        have hμ_pow_nn : 0 ≤ μ ^ (1 + d.toReal / 2) := Real.rpow_nonneg hμ.le _
        have h2 := mul_le_mul_of_nonneg_left hB_ge (mul_nonneg hc_D2.le hμ_pow_nn)
        nlinarith
      calc c_D2 * c_s * μ ^ (1 + d.toReal / 2) * surfacePhi d μ (Ω.card : ℝ)
          ≤ c_D2 * c_s * μ ^ (1 + d.toReal / 2) *
              surfacePhi d μ (∑ i : Fin nW, ((Ωzi i).card : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (surfacePhi_mono d hμ (Nat.cast_nonneg _) ?_) (by positivity)
            exact_mod_cast hcover
        _ ≤ c_D2 * c_s * μ ^ (1 + d.toReal / 2) *
              ∑ i : Fin nW, surfacePhi d μ ((Ωzi i).card : ℝ) :=
            mul_le_mul_of_nonneg_left
              (surfacePhi_sum_le d hμ Finset.univ _ fun _ _ => Nat.cast_nonneg _) (by positivity)
        _ = ∑ ω : Fin mL, pw ω * ∑ i : Fin nW,
              (c_D2 * c_s * μ ^ (1 + d.toReal / 2) * surfacePhi d μ ((Ωzi i).card : ℝ)) := by
            rw [Finset.mul_sum, ← Finset.sum_mul, hpw1, one_mul]
        _ ≤ ∑ ω : Fin mL, pw ω * ∑ i : Fin nW, excessX d n₀ s₀ μ (Ωzi i) (χ ω i) (Γ ω i) :=
            Finset.sum_le_sum fun ω _ =>
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hper ω i) (hpw0 ω)
    have h1ζ'_pos : 0 < 1 + ζ' := by linarith
    have h1ζ'_le2 : 1 + ζ' ≤ 2 := by linarith
    have hineq' :
        μ * (h : ℝ) - (1 + ζ') * fermiL1 d * μ ^ (1 + d.toReal / 2) * (Ω.card : ℝ) -
          ζ' * ε ^ 2 * (h : ℝ) +
          ∑ ω : Fin mL, pw ω * ∑ i : Fin nW, HubbardFerro.excessX d n₀ s₀ μ (Ωzi i) (χ ω i) (Γ ω i) ≤
        (1 + ζ') * stateExpect (torusKOp d L h) ρ +
          Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, stateExpect (emptyOp x) ρ := hineq
    have hcomb :
        (μ - ζ' * ε ^ 2) * (h : ℝ) -
          (1 + ζ') * fermiL1 d * μ ^ (1 + d.toReal / 2) * (Ω.card : ℝ) +
          c_D2 * c_s * μ ^ (1 + d.toReal / 2) * surfacePhi d μ (Ω.card : ℝ) ≤
        (1 + ζ') * stateExpect (torusKOp d L h) ρ +
          Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, stateExpect (emptyOp x) ρ := by
      linarith only [hineq', hexcess_lb]
    have hcoeff1 : (1 + ζ') * (μ - ζ * ε ^ 2) ≤ μ - ζ' * ε ^ 2 := by
      have h1 : ζ' * (M₀ + 1) = ζ := div_mul_cancel₀ ζ (by linarith only [hM₀])
      have h1' : ζ' * (M₀ * ε ^ 2) + ζ' * ε ^ 2 = ζ * ε ^ 2 := by
        have := congrArg (· * ε ^ 2) h1; linarith only [this,
          show ζ' * (M₀ + 1) * ε ^ 2 = ζ' * (M₀ * ε ^ 2) + ζ' * ε ^ 2 by ring]
      have h2 : ζ' * μ ≤ ζ' * (M₀ * ε ^ 2) := mul_le_mul_of_nonneg_left hμle hζ'_pos.le
      have h3 : (1 + ζ') * (μ - ζ * ε ^ 2) = μ + ζ' * μ - ζ * ε ^ 2 - ζ' * ζ * ε ^ 2 := by ring
      have h4 : 0 ≤ ζ' * ζ * ε ^ 2 := by positivity
      linarith only [h1', h2, h3, h4]
    have hcoeff2 : (1 + ζ') * c_main ≤ c_D2 * c_s := by
      nlinarith only [h1ζ'_le2, hc_main_le_half, hc_main_pos]
    have hphi_nn : 0 ≤ μ ^ (1 + d.toReal / 2) * surfacePhi d μ (Ω.card : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hμ.le _) (surfacePhi_nonneg d hμ.le (Nat.cast_nonneg _))
    have hΩ_term : (1 + ζ') * fermiL1 d * μ ^ (1 + d.toReal / 2) * (Ω.card : ℝ) ≤
        (1 + ζ') * ((1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) * (Ω.card : ℝ)) := by
      have hnn : 0 ≤ fermiL1 d * μ ^ (1 + d.toReal / 2) * (Ω.card : ℝ) :=
        mul_nonneg (mul_nonneg (fermiL1_pos d).le (Real.rpow_nonneg hμ.le _)) (Nat.cast_nonneg _)
      have hle : 1 + ζ' ≤ (1 + ζ') * (1 + ζ) := by
        have : 0 ≤ (1 + ζ') * ζ := by positivity
        linarith only [this]
      have hmul := mul_le_mul_of_nonneg_right hle hnn
      linarith only [hmul,
        show (1 + ζ') * (fermiL1 d * μ ^ (1 + d.toReal / 2) * (Ω.card : ℝ)) =
          (1 + ζ') * fermiL1 d * μ ^ (1 + d.toReal / 2) * (Ω.card : ℝ) by ring,
        show (1 + ζ') * (1 + ζ) * (fermiL1 d * μ ^ (1 + d.toReal / 2) * (Ω.card : ℝ)) =
          (1 + ζ') * ((1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) * (Ω.card : ℝ)) by ring]
    have hp_nn : 0 ≤ Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, stateExpect (emptyOp x) ρ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => stateExpect_emptyOp_nonneg x ρ hpos)
    have hmul_goal :
        (1 + ζ') * ((μ - ζ * ε ^ 2) * (h : ℝ) -
          (1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) * (Ω.card : ℝ) +
          c_main * μ ^ (1 + d.toReal / 2) * surfacePhi d μ (Ω.card : ℝ)) ≤
        (1 + ζ') * (stateExpect (torusKOp d L h) ρ +
          Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, stateExpect (emptyOp x) ρ) := by
      have h_h : (1 + ζ') * (μ - ζ * ε ^ 2) * (h : ℝ) ≤ (μ - ζ' * ε ^ 2) * (h : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff1 (Nat.cast_nonneg _)
      have h_s : (1 + ζ') * c_main * (μ ^ (1 + d.toReal / 2) * surfacePhi d μ (Ω.card : ℝ)) ≤
          c_D2 * c_s * (μ ^ (1 + d.toReal / 2) * surfacePhi d μ (Ω.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoeff2 hphi_nn
      nlinarith only [hcomb, h_h, h_s, hΩ_term, hp_nn, hζ'_pos]
    exact le_of_mul_le_mul_left hmul_goal h1ζ'_pos

end HubbardSurface.Sec2
