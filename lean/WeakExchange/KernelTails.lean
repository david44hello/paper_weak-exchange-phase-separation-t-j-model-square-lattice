-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Excess
public import WeakExchange.KernelTailsFourier
public import WeakExchange.KernelTailsOperators
public import WeakExchange.KernelTailsSymbol
import Mathlib

/-!
# Lemma 4.2. Fourier tail estimates on the lattice with multiscale symbol

We construct the real-object operators of Section 4.2 on `ℓ²(ℤ^d)`:
- the position-space multiscale difference operator `multiscaleDiffOp` (`D`),
  its identification with `vecFourierMultiplier d (multiscaleVecSymbol d R n₀ s₀)`,
  and the operator identity `D* D = hamiltonianOp` (`h = D* D`),
- the high-energy cutoff multiplier `thetaOp` (`Θ = ϑ(h)`), the positive-part
  square-root multiplier `posPartSqrtOp` (`e_+^{1/2}`), and the regularized
  inverse-square-root multiplier `thetaPosInvSqrtOp` (`Θ e_+^{-1/2}`), together
  with `(Θ e_+^{-1/2}) e_+^{1/2} = Θ`,
- **Lemma 4.2(a)**: off-diagonal operator norm bounds
  `‖1_A T 1_{A'}‖ ≤ C_N (1 + dist(A, A'))^{-N}` for `T = Θ e_+^{-1/2}` and
  `T = D Θ e_+^{-1/2}`, uniformly in `n₀, s₀, R, μ, A, A'`,
- **Lemma 4.2(b)**: rescaled kernel density bounds
  `‖rescaledKernel R S x y‖ ≤ C_N (1 + |x - y|/R)^{-N}` for `S = 1 - Θ` and
  `S = D (1 - Θ)`, uniformly in `n₀, s₀, R, x, y`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails

open HubbardCoexistence HubbardFerro HubbardSurface MeasureTheory
open scoped BigOperators ContDiff ENNReal InnerProductSpace ComplexConjugate

section MultiscaleOperators

lemma smul_scalarFourierMultiplier (d : Dim) (c : ℂ)
    {m : HubbardTexture.TorMom d.toNat → ℂ} (hm : MemLp m ∞ (TorusHaar d)) :
    c • scalarFourierMultiplier d m =
      scalarFourierMultiplier d (fun t => c * m t) := by
  have hc : MemLp (fun _ : HubbardTexture.TorMom d.toNat => c) ∞ (TorusHaar d) :=
    memLp_top_torus_of_continuous continuous_const
  rw [← scalarFourierMultiplier_comp d hc hm]
  ext F : 1
  simp only [smul_apply, ContinuousLinearMap.comp_apply]
  have hLHS : c • scalarFourierMultiplier d m F =
      (fourierTransformEquiv d).symm
        (c • fourierTransformEquiv d (scalarFourierMultiplier d m F)) := by
    rw [(fourierTransformEquiv d).symm.map_smul, LinearIsometryEquiv.symm_apply_apply]
  rw [hLHS, scalarFourierMultiplier_eq_of_memLp d hc]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  congr 1
  let g : TorusL2 d := fourierTransformEquiv d (scalarFourierMultiplier d m F)
  change c • g = (hc.toLp (fun _ => c) • g : TorusL2 d)
  apply Subtype.ext
  refine AEEqFun.ext ?_
  filter_upwards [Lp.coeFn_smul c g,
    Lp.coeFn_lpSMul (r := 2) (hc.toLp (fun _ => c)) g, hc.coeFn_toLp] with t h1 h2 h3
  rw [h1, h2, Pi.smul_apply, Pi.smul_apply', h3]

/-- Identification of the spatial shift operator `(shiftOp d z F)(x) = F(x + z)` on `ℓ²(ℤ^d)`
with the scalar Fourier multiplier `t ↦ e^{2π i z · t}`. -/
theorem shiftOp_eq_scalarFourierMultiplier (d : Dim) (z : Lattice d) :
    shiftOp d z =
      scalarFourierMultiplier d (fun t => (UnitAddTorus.mFourier z t : ℂ)) := by
  have hm : MemLp (fun t : HubbardTexture.TorMom d.toNat => (UnitAddTorus.mFourier z t : ℂ))
      ∞ (TorusHaar d) :=
    memLp_top_torus_of_continuous (UnitAddTorus.mFourier z).continuous
  refine lp.ext_continuousLinearMap (by simp : (2 : ℝ≥0∞) ≠ ⊤) fun y => ?_
  apply ContinuousLinearMap.ext_ring
  ext x
  have hsingle : (lp.singleContinuousLinearMap ℂ (fun _ : Lattice d => ℂ) 2 y) (1 : ℂ) =
      lp.single 2 y (1 : ℂ) := rfl
  simp only [ContinuousLinearMap.comp_apply, hsingle]
  change (shiftOp d z (lp.single 2 y (1 : ℂ))) x =
    operatorKernel (scalarFourierMultiplier d (fun t => (UnitAddTorus.mFourier z t : ℂ))) x y
  rw [shiftOp_apply, operatorKernel_scalarFourierMultiplier d hm x y]
  let b := UnitAddTorus.mFourierBasis (d := Fin d.toNat)
  have hcoeff_lp : UnitAddTorus.mFourierCoeff (fun t => (UnitAddTorus.mFourier z t : ℂ)) (y - x) =
      UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourierLp 2 z) (y - x) := by
    unfold UnitAddTorus.mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 z] with t ht
    rw [ht]
  have hbasis : UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourierLp 2 z) (y - x) =
      (lp.single 2 z (1 : ℂ) : Lattice d → ℂ) (y - x) := by
    rw [← UnitAddTorus.mFourierBasis_repr (UnitAddTorus.mFourierLp 2 z) (y - x)]
    have hbz : UnitAddTorus.mFourierLp 2 z = b z := by
      simp [b]
    rw [hbz]
    have hrepr : b.repr (b z) = lp.single 2 z (1 : ℂ) := by
      apply b.repr.symm.injective
      rw [LinearIsometryEquiv.symm_apply_apply, HilbertBasis.repr_symm_single]
    rw [hrepr]
  rw [hcoeff_lp, hbasis]
  change (lp.single 2 y (1 : ℂ) : Lattice d → ℂ) (x + z) =
    (lp.single 2 z (1 : ℂ) : Lattice d → ℂ) (y - x)
  simp only [lp.coeFn_single, Pi.single_apply]
  by_cases h : x + z = y
  · have h2 : y - x = z := by rw [← h]; abel
    simp [h, h2]
  · have h2 : y - x ≠ z := fun h2' => h (by rw [← h2']; abel)
    simp [h, h2]

/-- Real-object position-space multiscale finite-difference operator
`D : ℓ²(ℤ^d; ℂ) →L[ℂ] ℓ²(ℤ^d; ScaleFiber d n₀ s₀)` with components
`(D F)(x)_{(a, (i, s))} = √(dyadicWeight) · (R / s) · (F(x + s e_a) - F(x))`. -/
def multiscaleDiffOp (d : Dim) (R : ℝ) (n₀ s₀ : ℕ) :
    LatticeL2 d →L[ℂ] ScaleLatticeL2 d n₀ s₀ :=
  ∑ p : ScaleIdx d n₀ s₀,
    (scaleCoeff R n₀ s₀ p.2 : ℂ) •
      ((fiberSingleCLM d p).comp
        (shiftOp d (Pi.single p.1 (p.2.1.2 : ℤ)) - ContinuousLinearMap.id ℂ (LatticeL2 d)))

@[simp]
lemma multiscaleDiffOp_apply_coord (d : Dim) (R : ℝ) (n₀ s₀ : ℕ)
    (F : LatticeL2 d) (x : Lattice d) (p : ScaleIdx d n₀ s₀) :
    (multiscaleDiffOp d R n₀ s₀ F x) p =
      (scaleCoeff R n₀ s₀ p.2 : ℂ) *
        (F (x + Pi.single p.1 (p.2.1.2 : ℤ)) - F x) := by
  unfold multiscaleDiffOp
  rw [sum_apply, lp_finset_sum_apply]
  let proj : ScaleFiber d n₀ s₀ →L[ℂ] ℂ := EuclideanSpace.proj p
  have hproj : (∑ q : ScaleIdx d n₀ s₀,
      ((scaleCoeff R n₀ s₀ q.2 : ℂ) •
        ((fiberSingleCLM d q).comp
          (shiftOp d (Pi.single q.1 (q.2.1.2 : ℤ)) -
            ContinuousLinearMap.id ℂ (LatticeL2 d)))) F x) p =
      ∑ q : ScaleIdx d n₀ s₀,
        (((scaleCoeff R n₀ s₀ q.2 : ℂ) •
          ((fiberSingleCLM d q).comp
            (shiftOp d (Pi.single q.1 (q.2.1.2 : ℤ)) -
              ContinuousLinearMap.id ℂ (LatticeL2 d)))) F x) p :=
    map_sum proj _ Finset.univ
  have hfib : ∀ (q : ScaleIdx d n₀ s₀) (u : LatticeL2 d),
      (fiberSingleCLM d q u x) p = open Classical in if p = q then u x else 0 := by
    intro q u
    change (EuclideanSpace.single q (u x)) p = _
    simp [EuclideanSpace.single]
  rw [hproj, Finset.sum_eq_single p]
  · simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply,
      smul_eq_mul, hfib p, ↓reduceIte, lp.coeFn_sub, Pi.sub_apply, shiftOp_apply]
  · intro q _ hqp
    have hpq : p ≠ q := Ne.symm hqp
    simp only [smul_apply, ContinuousLinearMap.comp_apply, lp.coeFn_smul, Pi.smul_apply,
      PiLp.smul_apply, smul_eq_mul, hfib q, hpq, ↓reduceIte, mul_zero]
  · intro habs; exact (habs (Finset.mem_univ p)).elim

/-- Pointwise position-space quadratic energy density of `multiscaleDiffOp`:
`‖(D F)(x)‖² = R² ∑_a scaleAvg(s ↦ ‖F(x + s e_a) - F(x)‖² / s²)`. -/
theorem norm_sq_multiscaleDiffOp_apply (d : Dim) (R : ℝ) (n₀ s₀ : ℕ)
    (F : LatticeL2 d) (x : Lattice d) :
    ‖multiscaleDiffOp d R n₀ s₀ F x‖ ^ 2 =
      R ^ 2 * ∑ a : Fin d.toNat, scaleAvg n₀ s₀ fun s =>
        ‖F (x + Pi.single a (s : ℤ)) - F x‖ ^ 2 / (s : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [scaleAvg_eq_sum_dyadicScales, Finset.mul_sum, ← Finset.sum_attach (dyadicScales n₀ s₀)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [multiscaleDiffOp_apply_coord, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  unfold scaleCoeff
  rw [mul_pow, Real.sq_sqrt (dyadicWeight_nonneg n₀ s₀ z.1.1), div_pow]
  ring

/-- The position-space multiscale difference operator `multiscaleDiffOp` coincides with the
vector-valued Fourier multiplier `vecFourierMultiplier d (multiscaleVecSymbol d R n₀ s₀)`. -/
theorem multiscaleDiffOp_eq_vecFourierMultiplier (d : Dim) (R : ℝ) (n₀ s₀ : ℕ) :
    multiscaleDiffOp d R n₀ s₀ = vecFourierMultiplier d (multiscaleVecSymbol d R n₀ s₀) := by
  unfold multiscaleDiffOp vecFourierMultiplier
  refine Finset.sum_congr rfl fun p _ => ?_
  have hm1 : MemLp (fun t : HubbardTexture.TorMom d.toNat =>
      (UnitAddTorus.mFourier (Pi.single p.1 (p.2.1.2 : ℤ)) t : ℂ)) ∞ (TorusHaar d) :=
    memLp_top_torus_of_continuous (UnitAddTorus.mFourier _).continuous
  have hm0 : MemLp (fun _ : HubbardTexture.TorMom d.toNat => (1 : ℂ)) ∞ (TorusHaar d) :=
    memLp_top_torus_of_continuous continuous_const
  have hm_diff : MemLp (fun t : HubbardTexture.TorMom d.toNat =>
      (UnitAddTorus.mFourier (Pi.single p.1 (p.2.1.2 : ℤ)) t : ℂ) - 1) ∞ (TorusHaar d) :=
    hm1.sub hm0
  rw [shiftOp_eq_scalarFourierMultiplier, ← scalarFourierMultiplier_one d,
    ← scalarFourierMultiplier_sub d hm1 hm0,
    ← ContinuousLinearMap.comp_smul,
    smul_scalarFourierMultiplier d (scaleCoeff R n₀ s₀ p.2 : ℂ) hm_diff]
  rfl

/-- Rescaled kinetic Hamiltonian `h = R² w(-i R⁻¹ ∇)` on `ℓ²(ℤ^d; ℂ)`. -/
def hamiltonianOp (d : Dim) (R : ℝ) (n₀ s₀ : ℕ) :
    LatticeL2 d →L[ℂ] LatticeL2 d :=
  scalarFourierMultiplier d (fun t => (rescaledDispersion d R n₀ s₀ t : ℂ))

/-- Sesquilinear form identity `⟪D F₁, D F₂⟫ = ⟪h F₁, F₂⟫` on `ℓ²(ℤ^d; ℂ)`. -/
theorem multiscaleDiffOp_inner_self (d : Dim) (R : ℝ) (n₀ s₀ : ℕ)
    (F₁ F₂ : LatticeL2 d) :
    ⟪multiscaleDiffOp d R n₀ s₀ F₁, multiscaleDiffOp d R n₀ s₀ F₂⟫_ℂ =
      ⟪hamiltonianOp d R n₀ s₀ F₁, F₂⟫_ℂ := by
  rw [multiscaleDiffOp_eq_vecFourierMultiplier]
  unfold vecFourierMultiplier
  simp only [sum_apply]
  rw [sum_inner]
  simp_rw [inner_sum]
  have horth : ∀ p q : ScaleIdx d n₀ s₀, p ≠ q →
      ∀ u v : LatticeL2 d, ⟪fiberSingleCLM d p u, fiberSingleCLM d q v⟫_ℂ = 0 := by
    intro p q hpq u v
    rw [lp.inner_eq_tsum]
    have hzero : (fun x : Lattice d =>
        ⟪(fiberSingleCLM d p u) x, (fiberSingleCLM d q v) x⟫_ℂ) = fun _ => (0 : ℂ) := by
      funext x
      change ∑ r : ScaleIdx d n₀ s₀,
        ⟪(EuclideanSpace.single p (u x) : ScaleFiber d n₀ s₀) r,
          (EuclideanSpace.single q (v x) : ScaleFiber d n₀ s₀) r⟫_ℂ = 0
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hrp : r = p
      · subst hrp
        simp [EuclideanSpace.single, hpq]
      · simp [EuclideanSpace.single, hrp]
    rw [hzero, tsum_zero]
  have hdiag : ∀ p : ScaleIdx d n₀ s₀, ∀ u v : LatticeL2 d,
      ⟪fiberSingleCLM d p u, fiberSingleCLM d p v⟫_ℂ = ⟪u, v⟫_ℂ := by
    intro p u v
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun x => ?_
    change ∑ r : ScaleIdx d n₀ s₀,
      ⟪(EuclideanSpace.single p (u x) : ScaleFiber d n₀ s₀) r,
        (EuclideanSpace.single p (v x) : ScaleFiber d n₀ s₀) r⟫_ℂ = ⟪u x, v x⟫_ℂ
    rw [Finset.sum_eq_single p]
    · simp [EuclideanSpace.single]
    · intro r _ hrp
      simp [EuclideanSpace.single, hrp]
    · intro habs; exact (habs (Finset.mem_univ p)).elim
  have hsum_diag :
      ∑ p : ScaleIdx d n₀ s₀, ∑ q : ScaleIdx d n₀ s₀,
          ⟪(fiberSingleCLM d p).comp
              (scalarFourierMultiplier d (fun t => multiscaleVecSymbol d R n₀ s₀ t p)) F₁,
            (fiberSingleCLM d q).comp
              (scalarFourierMultiplier d (fun t => multiscaleVecSymbol d R n₀ s₀ t q)) F₂⟫_ℂ =
        ∑ p : ScaleIdx d n₀ s₀,
          ⟪scalarFourierMultiplier d (fun t => multiscaleVecSymbol d R n₀ s₀ t p) F₁,
            scalarFourierMultiplier d (fun t => multiscaleVecSymbol d R n₀ s₀ t p) F₂⟫_ℂ := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p]
    · exact hdiag p _ _
    · intro q _ hqp
      exact horth p q (Ne.symm hqp) _ _
    · intro habs; exact (habs (Finset.mem_univ p)).elim
  rw [hsum_diag]
  let g₁ : TorusL2 d := fourierTransformEquiv d F₁
  let g₂ : TorusL2 d := fourierTransformEquiv d F₂
  have hmG : ∀ p : ScaleIdx d n₀ s₀,
      MemLp (fun t => multiscaleVecSymbol d R n₀ s₀ t p) ∞ (TorusHaar d) :=
    fun p => memLp_top_torus_of_continuous (continuous_multiscaleVecSymbol_coord d R n₀ s₀ p)
  have hmH : MemLp (fun t => (rescaledDispersion d R n₀ s₀ t : ℂ)) ∞ (TorusHaar d) :=
    memLp_top_torus_of_continuous
      (Complex.continuous_ofReal.comp (continuous_rescaledDispersion d R n₀ s₀))
  have hterm_int : ∀ p : ScaleIdx d n₀ s₀,
      Integrable (fun t => ((‖multiscaleVecSymbol d R n₀ s₀ t p‖ ^ 2 : ℝ) : ℂ) *
        ⟪g₁ t, g₂ t⟫_ℂ) (TorusHaar d) := by
    intro p
    have hg12 : Integrable (fun t => ⟪g₁ t, g₂ t⟫_ℂ) (TorusHaar d) :=
      MeasureTheory.L2.integrable_inner g₁ g₂
    have hcont : Continuous (fun t => ((‖multiscaleVecSymbol d R n₀ s₀ t p‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (((continuous_multiscaleVecSymbol_coord d R n₀ s₀ p).norm).pow 2)
    obtain ⟨Cp, hCp⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact hg12.bdd_mul hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => hCp t (Set.mem_univ t))
  have hterm_eq : ∀ p : ScaleIdx d n₀ s₀,
      ⟪scalarFourierMultiplier d (fun t => multiscaleVecSymbol d R n₀ s₀ t p) F₁,
        scalarFourierMultiplier d (fun t => multiscaleVecSymbol d R n₀ s₀ t p) F₂⟫_ℂ =
      ∫ t, ((‖multiscaleVecSymbol d R n₀ s₀ t p‖ ^ 2 : ℝ) : ℂ) *
        ⟪g₁ t, g₂ t⟫_ℂ ∂(TorusHaar d) := by
    intro p
    rw [← LinearIsometryEquiv.inner_map_map (fourierTransformEquiv d),
      scalarFourierMultiplier_eq_of_memLp d (hmG p)]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
    change ⟪((hmG p).toLp _ • g₁ : TorusL2 d), ((hmG p).toLp _ • g₂ : TorusL2 d)⟫_ℂ = _
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) ((hmG p).toLp _) g₁,
      Lp.coeFn_lpSMul (r := 2) ((hmG p).toLp _) g₂,
      (hmG p).coeFn_toLp] with t h1 h2 he
    rw [h1, h2, Pi.smul_apply', Pi.smul_apply', he]
    simp only [RCLike.inner_apply, smul_eq_mul, map_mul]
    calc (multiscaleVecSymbol d R n₀ s₀ t p * g₂ t) *
          (conj (multiscaleVecSymbol d R n₀ s₀ t p) * conj (g₁ t))
        = (multiscaleVecSymbol d R n₀ s₀ t p * conj (multiscaleVecSymbol d R n₀ s₀ t p)) *
            (g₂ t * conj (g₁ t)) := by ring
      _ = ((‖multiscaleVecSymbol d R n₀ s₀ t p‖ ^ 2 : ℝ) : ℂ) * (g₂ t * conj (g₁ t)) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm_eq]
  rw [← integral_finsetSum Finset.univ (fun p _ => hterm_int p)]
  unfold hamiltonianOp
  rw [← LinearIsometryEquiv.inner_map_map (fourierTransformEquiv d),
    scalarFourierMultiplier_eq_of_memLp d hmH]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
  change _ = ⟪(hmH.toLp _ • g₁ : TorusL2 d), g₂⟫_ℂ
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hmH.toLp _) g₁, hmH.coeFn_toLp] with t h1 he
  rw [← Finset.sum_mul, h1, Pi.smul_apply', he]
  have hsum_norm : (∑ p : ScaleIdx d n₀ s₀, ((‖multiscaleVecSymbol d R n₀ s₀ t p‖ ^ 2 : ℝ) : ℂ)) =
      (rescaledDispersion d R n₀ s₀ t : ℂ) := by
    rw [← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq, norm_sq_multiscaleVecSymbol]
  rw [hsum_norm]
  simp only [RCLike.inner_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  ring

/-- Operator factorization `D* D = h` of Lemma 4.2 on `ℓ²(ℤ^d; ℂ)`. -/
theorem multiscaleDiffOp_adjoint_comp_self (d : Dim) (R : ℝ) (n₀ s₀ : ℕ) :
    (ContinuousLinearMap.adjoint (multiscaleDiffOp d R n₀ s₀)).comp
        (multiscaleDiffOp d R n₀ s₀) =
      hamiltonianOp d R n₀ s₀ := by
  ext F₁ : 1
  refine ext_inner_right ℂ fun F₂ => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    multiscaleDiffOp_inner_self]

/-- Smooth high-energy cutoff operator `Θ = ϑ(h)` on `ℓ²(ℤ^d; ℂ)`. -/
def thetaOp (d : Dim) (R : ℝ) (n₀ s₀ : ℕ) (ϑ : ℝ → ℝ) :
    LatticeL2 d →L[ℂ] LatticeL2 d :=
  scalarFourierMultiplier d (fun t => (ϑ (rescaledDispersion d R n₀ s₀ t) : ℂ))

/-- Square-root positive-part kinetic operator `e_+^{1/2} = ((h - κ_R)_+)^{1/2}` on `ℓ²(ℤ^d; ℂ)`. -/
def posPartSqrtOp (d : Dim) (R μ : ℝ) (n₀ s₀ : ℕ) :
    LatticeL2 d →L[ℂ] LatticeL2 d :=
  scalarFourierMultiplier d (fun t => (Real.sqrt (R ^ 2 * posPartE d n₀ s₀ μ t) : ℂ))

/-- High-energy regularized inverse-square-root operator `Θ e_+^{-1/2} = ϕ(h)` on `ℓ²(ℤ^d; ℂ)`. -/
def thetaPosInvSqrtOp (d : Dim) (R μ : ℝ) (n₀ s₀ : ℕ) (ϑ : ℝ → ℝ) :
    LatticeL2 d →L[ℂ] LatticeL2 d :=
  scalarFourierMultiplier d
    (fun t => (highEnergyPhi ϑ (R ^ 2 * μ) (rescaledDispersion d R n₀ s₀ t) : ℂ))

/-- Canonical high-energy cutoff operator `Θ` using `highEnergyCutoff d`
(compatible with the full `lemma_4_1` spectral window `R² μ ≤ 2 κ_d`). -/
abbrev canonicalThetaOp (d : Dim) (R : ℝ) (n₀ s₀ : ℕ) :
    LatticeL2 d →L[ℂ] LatticeL2 d :=
  thetaOp d R n₀ s₀ (highEnergyCutoff d)

/-- Canonical `Θ e_+^{-1/2}` operator using `highEnergyCutoff d`. -/
abbrev canonicalThetaPosInvSqrtOp (d : Dim) (R μ : ℝ) (n₀ s₀ : ℕ) :
    LatticeL2 d →L[ℂ] LatticeL2 d :=
  thetaPosInvSqrtOp d R μ n₀ s₀ (highEnergyCutoff d)

/-- Paper-threshold high-energy cutoff operator `Θ` using `paperHighEnergyCutoff d`
(`0` on `(-∞, κ_d + 1]`, `1` on `[2 κ_d + 2, ∞)`). -/
abbrev paperThetaOp (d : Dim) (R : ℝ) (n₀ s₀ : ℕ) :
    LatticeL2 d →L[ℂ] LatticeL2 d :=
  thetaOp d R n₀ s₀ (paperHighEnergyCutoff d)

/-- Paper-threshold `Θ e_+^{-1/2}` operator using `paperHighEnergyCutoff d`. -/
abbrev paperThetaPosInvSqrtOp (d : Dim) (R μ : ℝ) (n₀ s₀ : ℕ) :
    LatticeL2 d →L[ℂ] LatticeL2 d :=
  thetaPosInvSqrtOp d R μ n₀ s₀ (paperHighEnergyCutoff d)

/-- Rescaled continuum-density matrix kernel `R^d K_S(x, y)` matching the rescaled integral
`∫ f(x) dx = R^{-d} ∑_{x ∈ ℤ^d} f(x)` of Section 4.1. -/
def rescaledKernel {d : Dim} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℝ) (S : LatticeL2 d →L[ℂ] VectorLatticeL2 d E) (x y : Lattice d) : E :=
  ((R ^ d.toNat : ℝ) : ℂ) • operatorKernel S x y

lemma norm_rescaledKernel {d : Dim} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R : ℝ} (hR : 0 ≤ R) (S : LatticeL2 d →L[ℂ] VectorLatticeL2 d E) (x y : Lattice d) :
    ‖rescaledKernel R S x y‖ = R ^ d.toNat * ‖operatorKernel S x y‖ := by
  unfold rescaledKernel
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hR d.toNat)]

/-- Squared norm identity `‖e_+^{1/2} F‖² = R² ∫ e_+(t) |ℱ F(t)|² dt` linking `posPartSqrtOp`
to the positive-energy defect integral in `integratedDefect`. -/
theorem norm_sq_posPartSqrtOp_apply (d : Dim) (R μ : ℝ) (n₀ s₀ : ℕ) (F : LatticeL2 d) :
    ‖posPartSqrtOp d R μ n₀ s₀ F‖ ^ 2 =
      R ^ 2 * ∫ t : HubbardTexture.TorMom d.toNat,
        posPartE d n₀ s₀ μ t * ‖fourierTransformEquiv d F t‖ ^ 2 := by
  have hcont_pos : Continuous (posPartE d n₀ s₀ μ) :=
    continuous_const.max ((continuous_multiW d n₀ s₀).sub continuous_const)
  have hm : MemLp (fun t : HubbardTexture.TorMom d.toNat =>
      (Real.sqrt (R ^ 2 * posPartE d n₀ s₀ μ t) : ℂ)) ∞ (TorusHaar d) :=
    memLp_top_torus_of_continuous
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.mul hcont_pos)))
  unfold posPartSqrtOp
  rw [scalarFourierMultiplier_eq_of_memLp d hm]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map]
  let g : TorusL2 d := fourierTransformEquiv d F
  let u : TorusL2 d := hm.toLp _ • g
  change ‖u‖ ^ 2 = R ^ 2 * ∫ t : HubbardTexture.TorMom d.toNat, posPartE d n₀ s₀ μ t * ‖g t‖ ^ 2
  have hvol_eq : (∫ t : HubbardTexture.TorMom d.toNat, posPartE d n₀ s₀ μ t * ‖g t‖ ^ 2) =
      ∫ t, posPartE d n₀ s₀ μ t * ‖g t‖ ^ 2 ∂(TorusHaar d) := by
    congr 1
    exact (torusHaar_eq_volume d).symm
  rw [hvol_eq, norm_sq_eq_re_inner (𝕜 := ℂ) u, MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner u u),
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hm.toLp _) g, hm.coeFn_toLp] with t h1 he
  rw [inner_self_eq_norm_sq (𝕜 := ℂ) (u t)]
  dsimp only [u]
  rw [h1, Pi.smul_apply', he, smul_eq_mul, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (mul_nonneg (sq_nonneg R) (show 0 ≤ posPartE d n₀ s₀ μ t from le_max_left 0 _))]
  ring

private lemma highEnergyPhi_mul_sqrt_posPartE {d : Dim} {R μ : ℝ} {n₀ s₀ : ℕ}
    {ϑ : ℝ → ℝ} {b₀ b₁ : ℝ} (hϑ : IsHighEnergyCutoff ϑ b₀ b₁)
    (hκ : R ^ 2 * μ ≤ b₀) (t : HubbardTexture.TorMom d.toNat) :
    highEnergyPhi ϑ (R ^ 2 * μ) (rescaledDispersion d R n₀ s₀ t) *
        Real.sqrt (R ^ 2 * posPartE d n₀ s₀ μ t) =
      ϑ (rescaledDispersion d R n₀ s₀ t) := by
  unfold highEnergyPhi
  by_cases h0 : ϑ (rescaledDispersion d R n₀ s₀ t) = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hgt : b₀ < rescaledDispersion d R n₀ s₀ t := by
      by_contra hle
      push Not at hle
      exact h0 (hϑ.eq_zero_of_le _ hle)
    have hdiff_pos : 0 < rescaledDispersion d R n₀ s₀ t - R ^ 2 * μ := by linarith
    have hpos_eq : R ^ 2 * posPartE d n₀ s₀ μ t =
        rescaledDispersion d R n₀ s₀ t - R ^ 2 * μ := by
      unfold posPartE rescaledDispersion
      have hsub : R ^ 2 * (multiW d n₀ s₀ t - μ) = R ^ 2 * multiW d n₀ s₀ t - R ^ 2 * μ := by ring
      have hnn : 0 ≤ multiW d n₀ s₀ t - μ := by
        by_contra hneg
        push Not at hneg
        have : R ^ 2 * (multiW d n₀ s₀ t - μ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg R) hneg.le
        unfold rescaledDispersion at hdiff_pos
        linarith
      rw [max_eq_right hnn, hsub]
    rw [hpos_eq, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hdiff_pos]
    norm_num

/-- Exact operator factorization `(Θ e_+^{-1/2}) ∘ e_+^{1/2} = Θ` used in Lemma 4.3. -/
theorem thetaPosInvSqrtOp_comp_posPartSqrtOp (d : Dim) (R μ : ℝ) (n₀ s₀ : ℕ)
    {ϑ : ℝ → ℝ} {b₀ b₁ δ₀ : ℝ} (hϑ : IsHighEnergyCutoff ϑ b₀ b₁)
    (hδ₀ : 0 < δ₀) (hκ : R ^ 2 * μ ≤ b₀ - δ₀) :
    (thetaPosInvSqrtOp d R μ n₀ s₀ ϑ).comp (posPartSqrtOp d R μ n₀ s₀) =
      thetaOp d R n₀ s₀ ϑ := by
  have hm1 : MemLp (fun t : HubbardTexture.TorMom d.toNat =>
      (highEnergyPhi ϑ (R ^ 2 * μ) (rescaledDispersion d R n₀ s₀ t) : ℂ)) ∞ (TorusHaar d) :=
    memLp_top_torus_of_continuous
      (Complex.continuous_ofReal.comp
        ((contDiff_highEnergyPhi hϑ hδ₀ hκ).continuous.comp
          (continuous_rescaledDispersion d R n₀ s₀)))
  have hcont_pos : Continuous (posPartE d n₀ s₀ μ) :=
    continuous_const.max ((continuous_multiW d n₀ s₀).sub continuous_const)
  have hm2 : MemLp (fun t : HubbardTexture.TorMom d.toNat =>
      (Real.sqrt (R ^ 2 * posPartE d n₀ s₀ μ t) : ℂ)) ∞ (TorusHaar d) :=
    memLp_top_torus_of_continuous
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.mul hcont_pos)))
  unfold thetaPosInvSqrtOp posPartSqrtOp thetaOp
  rw [scalarFourierMultiplier_comp d hm1 hm2]
  congr 1
  funext t
  rw [← Complex.ofReal_mul, highEnergyPhi_mul_sqrt_posPartE hϑ (by linarith) t]

/-- Commuted factorization `e_+^{1/2} ∘ (Θ e_+^{-1/2}) = Θ`. -/
theorem posPartSqrtOp_comp_thetaPosInvSqrtOp (d : Dim) (R μ : ℝ) (n₀ s₀ : ℕ)
    {ϑ : ℝ → ℝ} {b₀ b₁ δ₀ : ℝ} (hϑ : IsHighEnergyCutoff ϑ b₀ b₁)
    (hδ₀ : 0 < δ₀) (hκ : R ^ 2 * μ ≤ b₀ - δ₀) :
    (posPartSqrtOp d R μ n₀ s₀).comp (thetaPosInvSqrtOp d R μ n₀ s₀ ϑ) =
      thetaOp d R n₀ s₀ ϑ := by
  have hm1 : MemLp (fun t : HubbardTexture.TorMom d.toNat =>
      (highEnergyPhi ϑ (R ^ 2 * μ) (rescaledDispersion d R n₀ s₀ t) : ℂ)) ∞ (TorusHaar d) :=
    memLp_top_torus_of_continuous
      (Complex.continuous_ofReal.comp
        ((contDiff_highEnergyPhi hϑ hδ₀ hκ).continuous.comp
          (continuous_rescaledDispersion d R n₀ s₀)))
  have hcont_pos : Continuous (posPartE d n₀ s₀ μ) :=
    continuous_const.max ((continuous_multiW d n₀ s₀).sub continuous_const)
  have hm2 : MemLp (fun t : HubbardTexture.TorMom d.toNat =>
      (Real.sqrt (R ^ 2 * posPartE d n₀ s₀ μ t) : ℂ)) ∞ (TorusHaar d) :=
    memLp_top_torus_of_continuous
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.mul hcont_pos)))
  unfold thetaPosInvSqrtOp posPartSqrtOp thetaOp
  rw [scalarFourierMultiplier_comp d hm2 hm1]
  congr 1
  funext t
  rw [mul_comm, ← Complex.ofReal_mul, highEnergyPhi_mul_sqrt_posPartE hϑ (by linarith) t]

/-- Difference-operator factorization `(D Θ e_+^{-1/2}) ∘ e_+^{1/2} = D Θ`. -/
theorem diff_thetaPosInvSqrtOp_comp_posPartSqrtOp (d : Dim) (R μ : ℝ) (n₀ s₀ : ℕ)
    {ϑ : ℝ → ℝ} {b₀ b₁ δ₀ : ℝ} (hϑ : IsHighEnergyCutoff ϑ b₀ b₁)
    (hδ₀ : 0 < δ₀) (hκ : R ^ 2 * μ ≤ b₀ - δ₀) :
    ((multiscaleDiffOp d R n₀ s₀).comp (thetaPosInvSqrtOp d R μ n₀ s₀ ϑ)).comp
        (posPartSqrtOp d R μ n₀ s₀) =
      (multiscaleDiffOp d R n₀ s₀).comp (thetaOp d R n₀ s₀ ϑ) := by
  rw [ContinuousLinearMap.comp_assoc,
    thetaPosInvSqrtOp_comp_posPartSqrtOp d R μ n₀ s₀ hϑ hδ₀ hκ]

lemma one_sub_thetaOp_eq_scalarFourierMultiplier (d : Dim) (R : ℝ) (n₀ s₀ : ℕ)
    {ϑ : ℝ → ℝ} {b₀ b₁ : ℝ} (hϑ : IsHighEnergyCutoff ϑ b₀ b₁) :
    ContinuousLinearMap.id ℂ (LatticeL2 d) - thetaOp d R n₀ s₀ ϑ =
      scalarFourierMultiplier d
        (fun t => ((1 - ϑ (rescaledDispersion d R n₀ s₀ t) : ℝ) : ℂ)) := by
  have hm1 : MemLp (fun _ : HubbardTexture.TorMom d.toNat => (1 : ℂ)) ∞ (TorusHaar d) :=
    memLp_top_torus_of_continuous continuous_const
  have hmϑ : MemLp (fun t : HubbardTexture.TorMom d.toNat =>
      (ϑ (rescaledDispersion d R n₀ s₀ t) : ℂ)) ∞ (TorusHaar d) :=
    memLp_top_torus_of_continuous
      (Complex.continuous_ofReal.comp (hϑ.smooth.continuous.comp
        (continuous_rescaledDispersion d R n₀ s₀)))
  unfold thetaOp
  rw [← scalarFourierMultiplier_one d, ← scalarFourierMultiplier_sub d hm1 hmϑ]
  congr 1
  funext t
  push_cast
  rfl

lemma diff_comp_one_sub_thetaOp_eq_vecFourierMultiplier (d : Dim) (R : ℝ) (n₀ s₀ : ℕ)
    {ϑ : ℝ → ℝ} {b₀ b₁ : ℝ} (hϑ : IsHighEnergyCutoff ϑ b₀ b₁) :
    (multiscaleDiffOp d R n₀ s₀).comp
        (ContinuousLinearMap.id ℂ (LatticeL2 d) - thetaOp d R n₀ s₀ ϑ) =
      vecFourierMultiplier d
        (fun t => ((1 - ϑ (rescaledDispersion d R n₀ s₀ t) : ℝ) : ℂ) •
          multiscaleVecSymbol d R n₀ s₀ t) := by
  have hM : ∀ p : ScaleIdx d n₀ s₀,
      MemLp (fun t => multiscaleVecSymbol d R n₀ s₀ t p) ∞ (TorusHaar d) :=
    fun p => memLp_top_torus_of_continuous (continuous_multiscaleVecSymbol_coord d R n₀ s₀ p)
  have hm : MemLp (fun t : HubbardTexture.TorMom d.toNat =>
      ((1 - ϑ (rescaledDispersion d R n₀ s₀ t) : ℝ) : ℂ)) ∞ (TorusHaar d) :=
    memLp_top_torus_of_continuous
      (Complex.continuous_ofReal.comp
        ((continuous_const.sub hϑ.smooth.continuous).comp
          (continuous_rescaledDispersion d R n₀ s₀)))
  rw [multiscaleDiffOp_eq_vecFourierMultiplier,
    one_sub_thetaOp_eq_scalarFourierMultiplier d R n₀ s₀ hϑ,
    vecFourierMultiplier_comp_scalar d hM hm]

lemma diff_comp_thetaPosInvSqrtOp_eq_vecFourierMultiplier (d : Dim) (R μ : ℝ) (n₀ s₀ : ℕ)
    {ϑ : ℝ → ℝ} {b₀ b₁ δ₀ : ℝ} (hϑ : IsHighEnergyCutoff ϑ b₀ b₁)
    (hδ₀ : 0 < δ₀) (hκ : R ^ 2 * μ ≤ b₀ - δ₀) :
    (multiscaleDiffOp d R n₀ s₀).comp (thetaPosInvSqrtOp d R μ n₀ s₀ ϑ) =
      vecFourierMultiplier d
        (fun t => (highEnergyPhi ϑ (R ^ 2 * μ) (rescaledDispersion d R n₀ s₀ t) : ℂ) •
          multiscaleVecSymbol d R n₀ s₀ t) := by
  have hM : ∀ p : ScaleIdx d n₀ s₀,
      MemLp (fun t => multiscaleVecSymbol d R n₀ s₀ t p) ∞ (TorusHaar d) :=
    fun p => memLp_top_torus_of_continuous (continuous_multiscaleVecSymbol_coord d R n₀ s₀ p)
  have hm : MemLp (fun t : HubbardTexture.TorMom d.toNat =>
      (highEnergyPhi ϑ (R ^ 2 * μ) (rescaledDispersion d R n₀ s₀ t) : ℂ)) ∞ (TorusHaar d) :=
    memLp_top_torus_of_continuous
      (Complex.continuous_ofReal.comp
        ((contDiff_highEnergyPhi hϑ hδ₀ hκ).continuous.comp
          (continuous_rescaledDispersion d R n₀ s₀)))
  rw [multiscaleDiffOp_eq_vecFourierMultiplier]
  exact vecFourierMultiplier_comp_scalar d hM hm

end MultiscaleOperators

section Lemma42

/-- **Lemma 4.2(a) (general smooth high-energy cutoff)**: off-diagonal operator norm bounds
`‖1_A T 1_{A'}‖ ≤ C_N (1 + dist_R(A, A'))^{-N}` for `T = Θ e_+^{-1/2}` and `T = D Θ e_+^{-1/2}`,
with constant `C_N > 0` depending only on `(d, ϑ, b₀, b₁, δ₀, N)` and completely independent of
`n₀, s₀, R, μ, A, A'`. -/
theorem lemma_4_2_part_a_general (d : Dim)
    {ϑ : ℝ → ℝ} {b₀ b₁ δ₀ : ℝ} (hϑ : IsHighEnergyCutoff ϑ b₀ b₁) (hδ₀ : 0 < δ₀) (N : ℕ) :
    ∃ C_N : ℝ, 0 < C_N ∧
      ∀ (n₀ s₀ : ℕ) (R μ : ℝ),
        1 ≤ n₀ → 1 ≤ s₀ → 0 < R → (2 : ℝ) ^ n₀ * (s₀ : ℝ) ≤ R →
        0 ≤ R ^ 2 * μ → R ^ 2 * μ ≤ b₀ - δ₀ →
        ∀ A A' : Set (Lattice d),
          ‖(indicatorOp ℂ A).comp
              ((thetaPosInvSqrtOp d R μ n₀ s₀ ϑ).comp (indicatorOp ℂ A'))‖ ≤
            C_N * (1 + rescaledSetDist R A A') ^ (-(N : ℝ)) ∧
          ‖(indicatorOp (ScaleFiber d n₀ s₀) A).comp
              (((multiscaleDiffOp d R n₀ s₀).comp
                (thetaPosInvSqrtOp d R μ n₀ s₀ ϑ)).comp (indicatorOp ℂ A'))‖ ≤
            C_N * (1 + rescaledSetDist R A A') ^ (-(N : ℝ)) := by
  let Kmax : ℕ := N + 2 * d.toNat
  obtain ⟨Cg, hCg_nn, hCg⟩ := highEnergyPhi_weighted_deriv_bounds hϑ hδ₀ Kmax
  let B : ℝ := (2 : ℝ) ^ (Kmax ^ 2 + Kmax) * Cg
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity) hCg_nn
  let C_raw : ℝ := (3 : ℝ) ^ d.toNat * (4 : ℝ) ^ Kmax * (1 + Real.sqrt d.toReal) ^ N * B
  let C_N : ℝ := C_raw + 1
  have hCN_pos : 0 < C_N := by
    have : 0 ≤ C_raw := by dsimp only [C_raw]; positivity
    dsimp only [C_N]; linarith
  refine ⟨C_N, hCN_pos, fun n₀ s₀ R μ hn hs hR hscale hκ0 hκ_hi A A' => ?_⟩
  have h1dist : 0 < 1 + rescaledSetDist R A A' := by
    linarith [rescaledSetDist_nonneg hR A A']
  have hrpow_nn : 0 ≤ (1 + rescaledSetDist R A A') ^ (-(N : ℝ)) :=
    Real.rpow_nonneg h1dist.le _
  have hg_smooth : ContDiff ℝ ∞ (highEnergyPhi ϑ (R ^ 2 * μ)) :=
    contDiff_highEnergyPhi hϑ hδ₀ hκ_hi
  obtain ⟨hm_smooth, hM_smooth, hm_meas, hM_meas, hm_bdd, hM_bdd⟩ :=
    profile_multiscale_symbol_regularity d hR hn hs hscale hg_smooth Kmax hCg_nn
      (hCg (R ^ 2 * μ) hκ0 hκ_hi)
  have hm_bdd_B : ∀ a : Fin d.toNat, ∀ k ≤ Kmax, ∀ t,
      ‖rescaledTorusDeriv R k a
        (fun t => (highEnergyPhi ϑ (R ^ 2 * μ) (rescaledDispersion d R n₀ s₀ t) : ℂ)) t‖ ≤ B := by
    intro a k hk t
    refine (hm_bdd a k hk t).trans ?_
    dsimp only [B]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)) hCg_nn
  have hscalar := scalarFourierMultiplier_offDiag_decay hR N
    (fun t => (highEnergyPhi ϑ (R ^ 2 * μ) (rescaledDispersion d R n₀ s₀ t) : ℂ))
    hB_nn hm_meas
    (fun a t => (hm_smooth a t).of_le
      (WithTop.coe_le_coe.mpr (le_top : ((N + 2 * d.toNat : ℕ) : ℕ∞) ≤ ⊤)))
    hm_bdd_B A A'
  have hvec := vecFourierMultiplier_offDiag_decay hR N
    (fun t => (highEnergyPhi ϑ (R ^ 2 * μ) (rescaledDispersion d R n₀ s₀ t) : ℂ) •
      multiscaleVecSymbol d R n₀ s₀ t)
    hB_nn hM_meas
    (fun a t => (hM_smooth a t).of_le
      (WithTop.coe_le_coe.mpr (le_top : ((N + 2 * d.toNat : ℕ) : ℕ∞) ≤ ⊤)))
    hM_bdd A A'
  have hCraw_le : C_raw ≤ C_N := by dsimp only [C_N]; linarith
  refine ⟨?_, ?_⟩
  · unfold thetaPosInvSqrtOp
    exact hscalar.trans (mul_le_mul_of_nonneg_right hCraw_le hrpow_nn)
  · rw [diff_comp_thetaPosInvSqrtOp_eq_vecFourierMultiplier d R μ n₀ s₀ hϑ hδ₀ hκ_hi]
    exact hvec.trans (mul_le_mul_of_nonneg_right hCraw_le hrpow_nn)

/-- **Lemma 4.2(b) (general smooth high-energy cutoff)**: rescaled kernel density decay
`‖rescaledKernel R S x y‖ ≤ C_N (1 + |x - y| / R)^{-N}` for `S = 1 - Θ` and `S = D (1 - Θ)`,
with constant `C_N > 0` depending only on `(d, ϑ, b₀, b₁, N)` and completely independent of
`n₀, s₀, R, x, y`. -/
theorem lemma_4_2_part_b_general (d : Dim)
    {ϑ : ℝ → ℝ} {b₀ b₁ : ℝ} (hϑ : IsHighEnergyCutoff ϑ b₀ b₁) (N : ℕ) :
    ∃ C_N : ℝ, 0 < C_N ∧
      ∀ (n₀ s₀ : ℕ) (R : ℝ),
        1 ≤ n₀ → 1 ≤ s₀ → 0 < R → (2 : ℝ) ^ n₀ * (s₀ : ℝ) ≤ R →
        (∀ t : HubbardTexture.TorMom d.toNat,
          rescaledDispersion d R n₀ s₀ t ≤ b₁ → R ^ 2 * torMomNormSq t ≤ 4 * b₁) →
        ∀ x y : Lattice d,
          ‖rescaledKernel R (ContinuousLinearMap.id ℂ (LatticeL2 d) - thetaOp d R n₀ s₀ ϑ) x y‖ ≤
            C_N * (1 + rescaledDist R x y) ^ (-(N : ℝ)) ∧
          ‖rescaledKernel R
              ((multiscaleDiffOp d R n₀ s₀).comp
                (ContinuousLinearMap.id ℂ (LatticeL2 d) - thetaOp d R n₀ s₀ ϑ)) x y‖ ≤
            C_N * (1 + rescaledDist R x y) ^ (-(N : ℝ)) := by
  have hb₁_pos : 0 < b₁ := lt_trans hϑ.b₀_pos hϑ.b₀_lt_b₁
  obtain ⟨Cg, hCg_nn, hCg⟩ := one_sub_cutoff_weighted_deriv_bounds hϑ N
  let M_bound : ℝ := (2 : ℝ) ^ (N ^ 2 + N) * Cg
  have hM_nn : 0 ≤ M_bound := mul_nonneg (by positivity) hCg_nn
  let B : ℝ := 2 * Real.sqrt b₁
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hB_sq : B ^ 2 = 4 * b₁ := by
    dsimp only [B]
    rw [mul_pow, Real.sq_sqrt hb₁_pos.le]
    ring
  let C_raw : ℝ := (2 : ℝ) ^ N * (B / Real.pi) ^ d.toNat *
    (M_bound + Real.sqrt d.toReal ^ N * M_bound)
  let C_N : ℝ := C_raw + 1
  have hCN_pos : 0 < C_N := by
    have : 0 ≤ C_raw := by dsimp only [C_raw]; positivity
    dsimp only [C_N]; linarith
  refine ⟨C_N, hCN_pos, fun n₀ s₀ R hn hs hR hscale hcoerc x y => ?_⟩
  have hprob := unitAddTorus_isProbabilityMeasure (Fin d.toNat)
  have h1dist : 0 < 1 + rescaledDist R x y := by
    linarith [rescaledDist_nonneg hR x y]
  have hrpow_nn : 0 ≤ (1 + rescaledDist R x y) ^ (-(N : ℝ)) :=
    Real.rpow_nonneg h1dist.le _
  have hg_smooth : ContDiff ℝ ∞ (fun u : ℝ => 1 - ϑ u) := contDiff_const.sub hϑ.smooth
  obtain ⟨hm_smooth, hM_smooth, hm_meas, hM_meas, hm_bdd, hM_bdd⟩ :=
    profile_multiscale_symbol_regularity d hR hn hs hscale hg_smooth N hCg_nn hCg
  obtain ⟨hm_supp₀, hm_suppN, hM_supp₀, hM_suppN⟩ :=
    low_energy_symbol_support_vanishing d R n₀ s₀ hϑ hcoerc N
  let mLow : HubbardTexture.TorMom d.toNat → ℂ :=
    fun t => ((1 - ϑ (rescaledDispersion d R n₀ s₀ t) : ℝ) : ℂ)
  let MLow : HubbardTexture.TorMom d.toNat → ScaleFiber d n₀ s₀ :=
    fun t => ((1 - ϑ (rescaledDispersion d R n₀ s₀ t) : ℝ) : ℂ) • multiscaleVecSymbol d R n₀ s₀ t
  have ha0 : Fin d.toNat := ⟨0, by cases d <;> decide⟩
  have hm_bdd_M : ∀ a : Fin d.toNat, ∀ j ≤ N, ∀ t,
      ‖rescaledTorusDeriv R j a mLow t‖ ≤ M_bound := by
    intro a j hj t
    refine (hm_bdd a j hj t).trans ?_
    dsimp only [M_bound]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)) hCg_nn
  have hm0_bdd : ∀ t, ‖mLow t‖ ≤ M_bound := by
    intro t
    have h := hm_bdd_M ha0 0 (Nat.zero_le N) t
    rwa [rescaledTorusDeriv_zero] at h
  have hM0_bdd : ∀ t, ‖MLow t‖ ≤ M_bound := by
    intro t
    have h := hM_bdd ha0 0 (Nat.zero_le N) t
    rwa [rescaledTorusDeriv_zero] at h
  let cN : ℂ := (Complex.I / (2 * (Real.pi : ℂ) * (R : ℂ))) ^ N
  have hcN_ne : cN ≠ 0 := pow_ne_zero N
    (div_ne_zero Complex.I_ne_zero
      (by exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hR.ne'))
  -- Integrability of `mLow` and `torusPartial N a mLow`.
  have hm_int : Integrable mLow := by
    have hmeas0 := hm_meas ha0 0 (Nat.zero_le N)
    rw [rescaledTorusDeriv_zero] at hmeas0
    exact Integrable.of_bound hmeas0 M_bound (Filter.Eventually.of_forall hm0_bdd)
  have hmN_int : ∀ a : Fin d.toNat, Integrable (torusPartial N a mLow) := by
    intro a
    have heq : torusPartial N a mLow = cN⁻¹ • rescaledTorusDeriv R N a mLow := by
      funext t
      change torusPartial N a mLow t = cN⁻¹ • (cN • torusPartial N a mLow t)
      rw [inv_smul_smul₀ hcN_ne]
    rw [heq]
    exact (Integrable.of_bound (hm_meas a N le_rfl) M_bound
      (Filter.Eventually.of_forall (hm_bdd_M a N le_rfl))).smul _
  -- Integrability of `MLow` and `torusPartial N a MLow`.
  have hM_vec_meas : ∀ a : Fin d.toNat, ∀ j ≤ N,
      AEStronglyMeasurable (rescaledTorusDeriv R j a MLow)
        (volume : Measure (HubbardTexture.TorMom d.toNat)) := by
    intro a j hj
    have heq : rescaledTorusDeriv R j a MLow =
        ∑ p : ScaleIdx d n₀ s₀, fun t => (rescaledTorusDeriv R j a MLow t p) •
          (EuclideanSpace.single p (1 : ℂ) : ScaleFiber d n₀ s₀) := by
      funext t; ext q
      rw [Finset.sum_apply]
      have hproj : (∑ p : ScaleIdx d n₀ s₀, (rescaledTorusDeriv R j a MLow t p) •
          (EuclideanSpace.single p (1 : ℂ) : ScaleFiber d n₀ s₀)) q =
          ∑ p : ScaleIdx d n₀ s₀, ((rescaledTorusDeriv R j a MLow t p) •
            (EuclideanSpace.single p (1 : ℂ) : ScaleFiber d n₀ s₀)) q :=
        map_sum (EuclideanSpace.proj q : ScaleFiber d n₀ s₀ →L[ℂ] ℂ) _ Finset.univ
      rw [hproj, Finset.sum_eq_single q]
      · simp [EuclideanSpace.single]
      · intro p _ hpq
        have hqp : q ≠ p := Ne.symm hpq
        simp [EuclideanSpace.single, hqp]
      · intro habs; exact (habs (Finset.mem_univ q)).elim
    rw [heq]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun p _ =>
      (hM_meas a j hj p).smul_const ((EuclideanSpace.single p (1 : ℂ) : ScaleFiber d n₀ s₀))
  have hM_int : Integrable MLow := by
    have hmeas0 := hM_vec_meas ha0 0 (Nat.zero_le N)
    rw [rescaledTorusDeriv_zero] at hmeas0
    exact Integrable.of_bound hmeas0 M_bound (Filter.Eventually.of_forall hM0_bdd)
  have hMN_int : ∀ a : Fin d.toNat, Integrable (torusPartial N a MLow) := by
    intro a
    have heq : torusPartial N a MLow = cN⁻¹ • rescaledTorusDeriv R N a MLow := by
      funext t
      change torusPartial N a MLow t = cN⁻¹ • (cN • torusPartial N a MLow t)
      rw [inv_smul_smul₀ hcN_ne]
    rw [heq]
    exact (Integrable.of_bound (hM_vec_meas a N le_rfl) M_bound
      (Filter.Eventually.of_forall (hM_bdd a N le_rfl))).smul _
  -- Apply `compact_support_mFourierCoeff_decay` to `mLow` and `MLow`.
  have hscalar_tail := compact_support_mFourierCoeff_decay hR hB_nn hM_nn hM_nn N mLow
    hm_int hmN_int
    (fun a t => (hm_smooth a t).of_le (by simp))
    (fun t ht => hm_supp₀ t (by rwa [← hB_sq]))
    (fun a t ht => hm_suppN a t (by rwa [← hB_sq]))
    hm0_bdd (fun a t => hm_bdd_M a N le_rfl t) x y
  have hvec_tail := compact_support_mFourierCoeff_decay hR hB_nn hM_nn hM_nn N MLow
    hM_int hMN_int
    (fun a t => (hM_smooth a t).of_le (by simp))
    (fun t ht => hM_supp₀ t (by rwa [← hB_sq]))
    (fun a t ht => hM_suppN a t (by rwa [← hB_sq]))
    hM0_bdd (fun a t => hM_bdd a N le_rfl t) x y
  -- Identify operator kernels with `mFourierCoeff`.
  have hmLow_memLp : MemLp mLow ∞ (TorusHaar d) :=
    memLp_top_torus_of_continuous
      (Complex.continuous_ofReal.comp
        ((continuous_const.sub hϑ.smooth.continuous).comp
          (continuous_rescaledDispersion d R n₀ s₀)))
  have hMLow_memLp : ∀ p : ScaleIdx d n₀ s₀, MemLp (fun t => MLow t p) ∞ (TorusHaar d) := by
    intro p
    refine memLp_top_torus_of_continuous ?_
    exact (Complex.continuous_ofReal.comp
      ((continuous_const.sub hϑ.smooth.continuous).comp
        (continuous_rescaledDispersion d R n₀ s₀))).mul
      (continuous_multiscaleVecSymbol_coord d R n₀ s₀ p)
  have hCraw_le : C_raw ≤ C_N := by dsimp only [C_N]; linarith
  refine ⟨?_, ?_⟩
  · rw [norm_rescaledKernel hR.le,
      one_sub_thetaOp_eq_scalarFourierMultiplier d R n₀ s₀ hϑ,
      operatorKernel_scalarFourierMultiplier d hmLow_memLp x y]
    exact hscalar_tail.trans (mul_le_mul_of_nonneg_right hCraw_le hrpow_nn)
  · rw [norm_rescaledKernel hR.le,
      diff_comp_one_sub_thetaOp_eq_vecFourierMultiplier d R n₀ s₀ hϑ,
      operatorKernel_vecFourierMultiplier d hMLow_memLp x y]
    exact hvec_tail.trans (mul_le_mul_of_nonneg_right hCraw_le hrpow_nn)

/-- **Lemma 4.2 (Tails)** on admissible scales matching `lemma_4_1`:
for every dimension `d` and decay order `N`, there is `C_N > 0` **independent of `n₀, η, μ, R, s₀`**
such that on the admissible domain (`κ_d / 2 ≤ R² μ ≤ 2 κ_d`, `η / 2 ≤ √μ (2^{n₀} s₀) ≤ η`),
both the operator off-diagonal bounds (a) for `Θ e_+^{-1/2}` and `D Θ e_+^{-1/2}` and the rescaled
kernel density bounds (b) for `1 - Θ` and `D (1 - Θ)` hold simultaneously. -/
theorem lemma_4_2 (d : Dim) (N : ℕ) :
    ∃ C_N : ℝ, 0 < C_N ∧
      ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ η₀ : ℝ, 0 < η₀ ∧
        ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ μ₀ : ℝ, 0 < μ₀ ∧
          ∀ (μ R : ℝ) (s₀ : ℕ),
            0 < μ → μ ≤ μ₀ → 1 ≤ R → 1 ≤ s₀ →
            η / 2 ≤ Real.sqrt μ * ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) →
            Real.sqrt μ * ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) ≤ η →
            kappaConst d / 2 ≤ R ^ 2 * μ → R ^ 2 * μ ≤ 2 * kappaConst d →
            (∀ A A' : Set (Lattice d),
              ‖(indicatorOp ℂ A).comp
                  ((canonicalThetaPosInvSqrtOp d R μ n₀ s₀).comp (indicatorOp ℂ A'))‖ ≤
                C_N * (1 + rescaledSetDist R A A') ^ (-(N : ℝ)) ∧
              ‖(indicatorOp (ScaleFiber d n₀ s₀) A).comp
                  (((multiscaleDiffOp d R n₀ s₀).comp
                    (canonicalThetaPosInvSqrtOp d R μ n₀ s₀)).comp (indicatorOp ℂ A'))‖ ≤
                C_N * (1 + rescaledSetDist R A A') ^ (-(N : ℝ))) ∧
            (∀ x y : Lattice d,
              ‖rescaledKernel R
                  (ContinuousLinearMap.id ℂ (LatticeL2 d) - canonicalThetaOp d R n₀ s₀) x y‖ ≤
                C_N * (1 + rescaledDist R x y) ^ (-(N : ℝ)) ∧
              ‖rescaledKernel R
                  ((multiscaleDiffOp d R n₀ s₀).comp
                    (ContinuousLinearMap.id ℂ (LatticeL2 d) - canonicalThetaOp d R n₀ s₀)) x y‖ ≤
                C_N * (1 + rescaledDist R x y) ^ (-(N : ℝ))) := by
  have hκ : 0 < kappaConst d := Sec1.kappaConst_pos d
  have hϑ := isHighEnergyCutoff_highEnergyCutoff d
  obtain ⟨Ca, hCa_pos, H_a⟩ := lemma_4_2_part_a_general d hϑ zero_lt_one N
  obtain ⟨Cb, hCb_pos, H_b⟩ := lemma_4_2_part_b_general d hϑ N
  let C_N : ℝ := max Ca Cb
  have hCN_pos : 0 < C_N := lt_max_of_lt_left hCa_pos
  refine ⟨C_N, hCN_pos, fun n₀ hn₀ => ?_⟩
  have hb₁_nn : 0 ≤ 4 * kappaConst d + 2 := by positivity
  obtain ⟨η₁, hη₁, H_coerc⟩ := rescaledDispersion_sublevel_ball_admissible d n₀ hn₀ hb₁_nn
  let η₀ : ℝ := min η₁ (Real.sqrt (kappaConst d / 2))
  have hη₀_pos : 0 < η₀ := lt_min hη₁ (Real.sqrt_pos.mpr (by positivity))
  refine ⟨η₀, hη₀_pos, fun η hη hη_le => ?_⟩
  obtain ⟨μ₀, hμ₀, H_μ⟩ := H_coerc η hη (hη_le.trans (min_le_left _ _))
  refine ⟨μ₀, hμ₀, fun μ R s₀ hμ hμ_le hR1 hs₀ hlo hhi hκ_lo hκ_hi => ?_⟩
  have hR_pos : 0 < R := by linarith
  have hscale : (2 : ℝ) ^ n₀ * (s₀ : ℝ) ≤ R := by
    have hRμ : Real.sqrt (kappaConst d / 2) ≤ R * Real.sqrt μ := by
      have h1 := Real.sqrt_le_sqrt hκ_lo
      rwa [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR_pos.le] at h1
    have hsqμ_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
    have hmul : Real.sqrt μ * ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) ≤ R * Real.sqrt μ :=
      hhi.trans ((hη_le.trans (min_le_right _ _)).trans hRμ)
    nlinarith
  have hκ0 : 0 ≤ R ^ 2 * μ := by positivity
  have hκ_sep : R ^ 2 * μ ≤ (2 * kappaConst d + 1) - 1 := by linarith
  have hcoerc := H_μ μ R s₀ hμ hμ_le hR_pos hs₀ hlo hhi hκ_lo
  refine ⟨fun A A' => ?_, fun x y => ?_⟩
  · have ha := H_a n₀ s₀ R μ hn₀ hs₀ hR_pos hscale hκ0 hκ_sep A A'
    have hrpow_nn : 0 ≤ (1 + rescaledSetDist R A A') ^ (-(N : ℝ)) :=
      Real.rpow_nonneg (by linarith [rescaledSetDist_nonneg hR_pos A A']) _
    exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right (le_max_left Ca Cb) hrpow_nn),
      ha.2.trans (mul_le_mul_of_nonneg_right (le_max_left Ca Cb) hrpow_nn)⟩
  · have hb := H_b n₀ s₀ R hn₀ hs₀ hR_pos hscale hcoerc x y
    have hrpow_nn : 0 ≤ (1 + rescaledDist R x y) ^ (-(N : ℝ)) :=
      Real.rpow_nonneg (by linarith [rescaledDist_nonneg hR_pos x y]) _
    exact ⟨hb.1.trans (mul_le_mul_of_nonneg_right (le_max_right Ca Cb) hrpow_nn),
      hb.2.trans (mul_le_mul_of_nonneg_right (le_max_right Ca Cb) hrpow_nn)⟩

/-- **Lemma 4.2 (Tails) with paper thresholds `(-∞, κ_d + 1]` and `[2 κ_d + 2, ∞)`**:
holds with `C_N > 0` independent of `n₀, η, μ, R, s₀` whenever `κ_d / 2 ≤ R² μ ≤ κ_d + 1/2`
(which holds for all large `R` since `κ_R → κ_d`). -/
theorem lemma_4_2_paperCutoff (d : Dim) (N : ℕ) :
    ∃ C_N : ℝ, 0 < C_N ∧
      ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ η₀ : ℝ, 0 < η₀ ∧
        ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ μ₀ : ℝ, 0 < μ₀ ∧
          ∀ (μ R : ℝ) (s₀ : ℕ),
            0 < μ → μ ≤ μ₀ → 1 ≤ R → 1 ≤ s₀ →
            η / 2 ≤ Real.sqrt μ * ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) →
            Real.sqrt μ * ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) ≤ η →
            kappaConst d / 2 ≤ R ^ 2 * μ → R ^ 2 * μ ≤ kappaConst d + 1 / 2 →
            (∀ A A' : Set (Lattice d),
              ‖(indicatorOp ℂ A).comp
                  ((paperThetaPosInvSqrtOp d R μ n₀ s₀).comp (indicatorOp ℂ A'))‖ ≤
                C_N * (1 + rescaledSetDist R A A') ^ (-(N : ℝ)) ∧
              ‖(indicatorOp (ScaleFiber d n₀ s₀) A).comp
                  (((multiscaleDiffOp d R n₀ s₀).comp
                    (paperThetaPosInvSqrtOp d R μ n₀ s₀)).comp (indicatorOp ℂ A'))‖ ≤
                C_N * (1 + rescaledSetDist R A A') ^ (-(N : ℝ))) ∧
            (∀ x y : Lattice d,
              ‖rescaledKernel R
                  (ContinuousLinearMap.id ℂ (LatticeL2 d) - paperThetaOp d R n₀ s₀) x y‖ ≤
                C_N * (1 + rescaledDist R x y) ^ (-(N : ℝ)) ∧
              ‖rescaledKernel R
                  ((multiscaleDiffOp d R n₀ s₀).comp
                    (ContinuousLinearMap.id ℂ (LatticeL2 d) - paperThetaOp d R n₀ s₀)) x y‖ ≤
                C_N * (1 + rescaledDist R x y) ^ (-(N : ℝ))) := by
  have hκ : 0 < kappaConst d := Sec1.kappaConst_pos d
  have hϑ := isHighEnergyCutoff_paperHighEnergyCutoff d
  obtain ⟨Ca, hCa_pos, H_a⟩ := lemma_4_2_part_a_general d hϑ (by norm_num : (0 : ℝ) < 1 / 2) N
  obtain ⟨Cb, hCb_pos, H_b⟩ := lemma_4_2_part_b_general d hϑ N
  let C_N : ℝ := max Ca Cb
  have hCN_pos : 0 < C_N := lt_max_of_lt_left hCa_pos
  refine ⟨C_N, hCN_pos, fun n₀ hn₀ => ?_⟩
  have hb₁_nn : 0 ≤ 2 * kappaConst d + 2 := by positivity
  obtain ⟨η₁, hη₁, H_coerc⟩ := rescaledDispersion_sublevel_ball_admissible d n₀ hn₀ hb₁_nn
  let η₀ : ℝ := min η₁ (Real.sqrt (kappaConst d / 2))
  have hη₀_pos : 0 < η₀ := lt_min hη₁ (Real.sqrt_pos.mpr (by positivity))
  refine ⟨η₀, hη₀_pos, fun η hη hη_le => ?_⟩
  obtain ⟨μ₀, hμ₀, H_μ⟩ := H_coerc η hη (hη_le.trans (min_le_left _ _))
  refine ⟨μ₀, hμ₀, fun μ R s₀ hμ hμ_le hR1 hs₀ hlo hhi hκ_lo hκ_hi => ?_⟩
  have hR_pos : 0 < R := by linarith
  have hscale : (2 : ℝ) ^ n₀ * (s₀ : ℝ) ≤ R := by
    have hRμ : Real.sqrt (kappaConst d / 2) ≤ R * Real.sqrt μ := by
      have h1 := Real.sqrt_le_sqrt hκ_lo
      rwa [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR_pos.le] at h1
    have hsqμ_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
    have hmul : Real.sqrt μ * ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) ≤ R * Real.sqrt μ :=
      hhi.trans ((hη_le.trans (min_le_right _ _)).trans hRμ)
    nlinarith
  have hκ0 : 0 ≤ R ^ 2 * μ := by positivity
  have hκ_sep : R ^ 2 * μ ≤ (kappaConst d + 1) - 1 / 2 := by linarith
  have hcoerc := H_μ μ R s₀ hμ hμ_le hR_pos hs₀ hlo hhi hκ_lo
  refine ⟨fun A A' => ?_, fun x y => ?_⟩
  · have ha := H_a n₀ s₀ R μ hn₀ hs₀ hR_pos hscale hκ0 hκ_sep A A'
    have hrpow_nn : 0 ≤ (1 + rescaledSetDist R A A') ^ (-(N : ℝ)) :=
      Real.rpow_nonneg (by linarith [rescaledSetDist_nonneg hR_pos A A']) _
    exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right (le_max_left Ca Cb) hrpow_nn),
      ha.2.trans (mul_le_mul_of_nonneg_right (le_max_left Ca Cb) hrpow_nn)⟩
  · have hb := H_b n₀ s₀ R hn₀ hs₀ hR_pos hscale hcoerc x y
    have hrpow_nn : 0 ≤ (1 + rescaledDist R x y) ^ (-(N : ℝ)) :=
      Real.rpow_nonneg (by linarith [rescaledDist_nonneg hR_pos x y]) _
    exact ⟨hb.1.trans (mul_le_mul_of_nonneg_right (le_max_right Ca Cb) hrpow_nn),
      hb.2.trans (mul_le_mul_of_nonneg_right (le_max_right Ca Cb) hrpow_nn)⟩

end Lemma42

end WeakExchange.Tails
