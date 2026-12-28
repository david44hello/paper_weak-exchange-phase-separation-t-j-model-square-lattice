-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Local
public import HubbardCoexistence.Phys.Measurement.Unitary
public import HubbardDoping.Spin.Defs
import Mathlib

/-!
# Smooth functional calculus perturbation and partition-angle spectral windows

This module proves two analytic ingredients for spectral readings of finite-cell
exchange operators:

1. A dimension-independent Hilbert-space perturbation bound for the continuous
   functional calculus `cfc θ` of a smooth function `θ : ℝ → ℝ` applied to two
   self-adjoint operators (and therefore to two self-adjoint or real symmetric
   matrices of arbitrary size), proved via Fourier inversion and unitary Duhamel
   perturbation.
2. Smooth spectral reading functions `readTheta τ₀ B s` built from trigonometric
   partition angles `partAngle`, forming a smooth quadratic partition of unity
   on `[0, B]` with compact supports of length at most `τ₀` and an exact
   low-exchange threshold classification.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Reading

open MeasureTheory Complex
open HubbardCoexistence.Phys.Measurement (expI norm_expI_sub_le)
open scoped BigOperators InnerProductSpace FourierTransform Matrix ContDiff

attribute [local instance 101] secondCountableTopologyEither_of_left

/-! ## Part 1: Dimension-free smooth functional calculus perturbation -/

/-- Explicit Fourier-transform Lipschitz constant for smooth functional calculus. -/
def fourierLipConst (θ : ℝ → ℝ) : ℝ :=
  2 * Real.pi * ∫ u : ℝ, |u| * ‖𝓕 (fun x : ℝ => (θ x : ℂ)) u‖

lemma fourierLipConst_nonneg (θ : ℝ → ℝ) : 0 ≤ fourierLipConst θ := by
  unfold fourierLipConst
  refine mul_nonneg (by positivity) (integral_nonneg fun u => ?_)
  positivity

private lemma one_add_sq_le_two_mul_one_add_abs_cube (u : ℝ) :
    1 + u ^ 2 ≤ 2 * (1 + |u| ^ 3) := by
  have h0 : 0 ≤ |u| := abs_nonneg u
  have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
  rw [hsq]
  rcases le_or_gt |u| 1 with h | h
  · have h2 : |u| ^ 2 ≤ 1 := by nlinarith
    have h3 : 0 ≤ |u| ^ 3 := by positivity
    linarith
  · have h2 : |u| ^ 2 ≤ |u| ^ 3 := by nlinarith
    have h3 : 0 ≤ |u| ^ 3 := by positivity
    linarith

private lemma one_add_sq_mul_abs_le_two_mul_one_add_abs_cube (u : ℝ) :
    (1 + u ^ 2) * |u| ≤ 2 * (1 + |u| ^ 3) := by
  have h0 : 0 ≤ |u| := abs_nonneg u
  have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
  rw [hsq]
  rcases le_or_gt |u| 1 with h | h
  · have h2 : |u| ^ 2 ≤ 1 := by nlinarith
    have h3 : 0 ≤ |u| ^ 3 := by positivity
    nlinarith
  · nlinarith [sq_nonneg (|u| - 1)]

private lemma integrable_fourier_and_moment_of_compactSupport {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ (3 : ℕ) θ) (hsupp : HasCompactSupport θ) :
    let g : ℝ → ℂ := fun x => (θ x : ℂ)
    Integrable g ∧ Integrable (𝓕 g) ∧ Integrable (fun u : ℝ => |u| * ‖𝓕 g u‖) := by
  intro g
  have hg_cd : ContDiff ℝ (3 : ℕ) g := Complex.ofRealCLM.contDiff.comp hθ
  have hg_supp : HasCompactSupport g := hsupp.comp_left Complex.ofReal_zero
  have hderiv_int : ∀ k ≤ 3, Integrable (iteratedDeriv k g) := by
    intro k hk
    have hcont : Continuous (iteratedDeriv k g) :=
      hg_cd.continuous_iteratedDeriv k (by exact_mod_cast hk)
    have hcs : HasCompactSupport (iteratedDeriv k g) := by
      refine HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact fun x hx => ?_
      rw [Function.mem_support] at hx
      by_contra hnot
      have hev : g =ᶠ[nhds x] 0 := by
        rw [Filter.eventuallyEq_iff_exists_mem]
        refine ⟨(tsupport g)ᶜ, hg_supp.isCompact.isClosed.isOpen_compl.mem_nhds hnot, fun y hy => ?_⟩
        exact image_eq_zero_of_notMem_tsupport hy
      exact hx ((hev.iteratedDeriv k).eq_of_nhds.trans (by simp))
    exact hcont.integrable_of_hasCompactSupport hcs
  have hg_int : Integrable g := by simpa using hderiv_int 0 (by omega)
  let B : ℝ := (∫ v : ℝ, ‖g v‖) + ((2 * Real.pi) ^ 3)⁻¹ * ∫ v : ℝ, ‖iteratedDeriv 3 g v‖
  have hB_bd : ∀ u : ℝ, (1 + |u| ^ 3) * ‖𝓕 g u‖ ≤ B :=
    Real.one_add_pow_mul_norm_fourier_le hg_cd hderiv_int
  have hB_nonneg : 0 ≤ B :=
    le_trans (by positivity) (hB_bd 0)
  have hdom : Integrable (fun u : ℝ => (2 * B) * (1 + u ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (2 * B)
  have hFg_meas : AEStronglyMeasurable (𝓕 g) volume :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by fun_prop) hg_int).aestronglyMeasurable
  have hFg_int : Integrable (𝓕 g) := by
    refine hdom.mono' hFg_meas (Filter.Eventually.of_forall fun u => ?_)
    have h1 : 0 < 1 + u ^ 2 := by positivity
    rw [le_mul_inv_iff₀ h1]
    calc
      ‖𝓕 g u‖ * (1 + u ^ 2) = (1 + u ^ 2) * ‖𝓕 g u‖ := mul_comm _ _
      _ ≤ 2 * (1 + |u| ^ 3) * ‖𝓕 g u‖ := by
        have := one_add_sq_le_two_mul_one_add_abs_cube u
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = 2 * ((1 + |u| ^ 3) * ‖𝓕 g u‖) := by ring
      _ ≤ 2 * B := mul_le_mul_of_nonneg_left (hB_bd u) (by norm_num)
  have hmom_int : Integrable (fun u : ℝ => |u| * ‖𝓕 g u‖) := by
    have hmeas : AEStronglyMeasurable (fun u : ℝ => |u| * ‖𝓕 g u‖) volume :=
      (continuous_abs.aestronglyMeasurable).mul hFg_meas.norm
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg u) (norm_nonneg _))]
    have h1 : 0 < 1 + u ^ 2 := by positivity
    rw [le_mul_inv_iff₀ h1]
    calc
      |u| * ‖𝓕 g u‖ * (1 + u ^ 2) = ((1 + u ^ 2) * |u|) * ‖𝓕 g u‖ := by ring
      _ ≤ (2 * (1 + |u| ^ 3)) * ‖𝓕 g u‖ :=
        mul_le_mul_of_nonneg_right (one_add_sq_mul_abs_le_two_mul_one_add_abs_cube u)
          (norm_nonneg _)
      _ = 2 * ((1 + |u| ^ 3) * ‖𝓕 g u‖) := by ring
      _ ≤ 2 * B := mul_le_mul_of_nonneg_left (hB_bd u) (by norm_num)
  exact ⟨hg_int, hFg_int, hmom_int⟩

private lemma fourier_repr_of_compactSupport {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ (3 : ℕ) θ) (hsupp : HasCompactSupport θ) (r : ℝ) :
    (θ r : ℂ) =
      ∫ u : ℝ, 𝓕 (fun x : ℝ => (θ x : ℂ)) u *
        Complex.exp ((2 * Real.pi * u * Complex.I) * (r : ℂ)) := by
  let g : ℝ → ℂ := fun x => (θ x : ℂ)
  obtain ⟨hg_int, hFg_int, -⟩ := integrable_fourier_and_moment_of_compactSupport hθ hsupp
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp hθ.continuous
  have hinv := congrFun (hg_cont.fourierInv_fourier_eq hg_int hFg_int) r
  change g r = _
  rw [← hinv, Real.fourierInv_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast
  ring

private lemma cfc_fourier_mode {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) (c : ℂ) (u : ℝ) :
    cfc (fun z : ℂ => c * Complex.exp ((2 * Real.pi * u * Complex.I) * z)) T =
      c • expI ((2 * Real.pi * u) • T) := by
  have hTn : IsStarNormal T := hT.isStarNormal
  let α : ℂ := 2 * Real.pi * u * Complex.I
  have hαn : IsStarNormal (α • T) := by
    rw [isStarNormal_iff, star_smul, hT.star_eq]
    exact Commute.smul_left (Commute.smul_right (Commute.refl T) _) _
  have h1 : cfc (fun z : ℂ => c * Complex.exp (α * z)) T =
      c • cfc (fun z : ℂ => Complex.exp (α • z)) T := by
    simpa only [smul_eq_mul] using
      (cfc_const_mul c (fun z : ℂ => Complex.exp (α * z)) T)
  have h2 : cfc (fun z : ℂ => Complex.exp (α • z)) T = cfc Complex.exp (α • T) :=
    cfc_comp_smul α Complex.exp T (ha := hTn)
  have h3 : cfc Complex.exp (α • T) = NormedSpace.exp (α • T) :=
    CFC.complex_exp_eq_normedSpace_exp (a := α • T) (ha := hαn)
  have h4 : α • T = Complex.I • ((2 * Real.pi * u : ℝ) • T) := by
    rw [← Complex.coe_smul (2 * Real.pi * u) T, smul_smul]
    congr 1
    simp [α]
    ring
  rw [h1, h2, h3, h4]
  rfl

private lemma cfc_eq_fourier_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {θ : ℝ → ℝ} (hθ : ContDiff ℝ (3 : ℕ) θ) (hsupp : HasCompactSupport θ)
    (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) :
    let g : ℝ → ℂ := fun x => (θ x : ℂ)
    Integrable (fun u : ℝ => g |> 𝓕 <| u) ∧
    Integrable (fun u : ℝ => (𝓕 g u) • expI ((2 * Real.pi * u) • T)) ∧
    cfc θ T = ∫ u : ℝ, (𝓕 g u) • expI ((2 * Real.pi * u) • T) := by
  intro g
  obtain ⟨hg_int, hFg_int, -⟩ := integrable_fourier_and_moment_of_compactSupport hθ hsupp
  have hTn : IsStarNormal T := hT.isStarNormal
  let F : ℝ → ℂ → ℂ := fun u z => 𝓕 g u * Complex.exp ((2 * Real.pi * u * Complex.I) * z)
  have hFg_cont : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hg_int
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.univ ×ˢ spectrum ℂ T) := by
    refine Continuous.continuousOn ?_
    unfold Function.uncurry F
    fun_prop
  have hK : IsCompact (spectrum ℂ T) := spectrum.isCompact T
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  let bound : ℝ → ℝ := fun u => ‖𝓕 g u‖ * Real.exp (2 * Real.pi * |u| * 0 + 1)
  have hreal_spec : ∀ z ∈ spectrum ℂ T, (z.re : ℂ) = z := fun z hz =>
    (SpectrumRestricts.real_iff.mp hT.spectrumRestricts z hz).symm
  have hbound_ge : ∀ᵐ u : ℝ, ∀ z ∈ spectrum ℂ T, ‖F u z‖ ≤ ‖𝓕 g u‖ := by
    refine Filter.Eventually.of_forall fun u z hz => ?_
    unfold F
    rw [← hreal_spec z hz, norm_mul]
    have hexp : ‖Complex.exp ((2 * Real.pi * u * Complex.I) * (z.re : ℂ))‖ = 1 := by
      have heq : (2 * Real.pi * u * Complex.I) * (z.re : ℂ) =
          ((2 * Real.pi * u * z.re : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
  have hint_cfc : Integrable (fun u : ℝ => cfc (F u) T) :=
    integrable_cfc F (fun u => ‖𝓕 g u‖) T hF_cont hbound_ge hFg_int.norm.hasFiniteIntegral hTn
  have hmode : ∀ u : ℝ, cfc (F u) T = (𝓕 g u) • expI ((2 * Real.pi * u) • T) :=
    fun u => cfc_fourier_mode T hT (𝓕 g u) u
  have hint_expI : Integrable (fun u : ℝ => (𝓕 g u) • expI ((2 * Real.pi * u) • T)) := by
    simpa only [hmode] using hint_cfc
  have hcfc_int : cfc (fun z : ℂ => ∫ u : ℝ, F u z) T = ∫ u : ℝ, cfc (F u) T :=
    cfc_integral F (fun u => ‖𝓕 g u‖) T hF_cont hbound_ge hFg_int.norm.hasFiniteIntegral hTn
  have heq : cfc θ T = cfc (fun z : ℂ => ∫ u : ℝ, F u z) T := by
    rw [cfc_real_eq_complex θ hT]
    refine cfc_congr fun z hz => ?_
    rw [fourier_repr_of_compactSupport hθ hsupp z.re]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    unfold F
    rw [hreal_spec z hz]
  refine ⟨hFg_int, hint_expI, ?_⟩
  rw [heq, hcfc_int]
  exact integral_congr_ae (Filter.Eventually.of_forall hmode)

/-- Hilbert-space functional calculus perturbation bound for compactly supported `C³` functions.
The constant `fourierLipConst θ` depends only on `θ`, never on the Hilbert space `E`. -/
theorem hilbert_cfc_perturbation_compactSupport {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ (3 : ℕ) θ) (hsupp : HasCompactSupport θ)
    (T₁ T₂ : E →L[ℂ] E) (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂) :
    ‖cfc θ T₁ - cfc θ T₂‖ ≤ fourierLipConst θ * ‖T₁ - T₂‖ := by
  let g : ℝ → ℂ := fun x => (θ x : ℂ)
  obtain ⟨-, -, hmom_int⟩ := integrable_fourier_and_moment_of_compactSupport hθ hsupp
  obtain ⟨-, hint₁, hrepr₁⟩ := cfc_eq_fourier_integral hθ hsupp T₁ hT₁
  obtain ⟨-, hint₂, hrepr₂⟩ := cfc_eq_fourier_integral hθ hsupp T₂ hT₂
  rw [hrepr₁, hrepr₂, ← integral_sub hint₁ hint₂]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ u : ℝ,
      ‖(𝓕 g u) • expI ((2 * Real.pi * u) • T₁) - (𝓕 g u) • expI ((2 * Real.pi * u) • T₂)‖ ≤
        (2 * Real.pi * (|u| * ‖𝓕 g u‖)) * ‖T₁ - T₂‖ := by
    intro u
    rw [← smul_sub, norm_smul]
    have hsa₁ : IsSelfAdjoint ((2 * Real.pi * u : ℝ) • T₁) :=
      IsSelfAdjoint.smul (IsSelfAdjoint.all _) hT₁
    have hsa₂ : IsSelfAdjoint ((2 * Real.pi * u : ℝ) • T₂) :=
      IsSelfAdjoint.smul (IsSelfAdjoint.all _) hT₂
    have hexp := norm_expI_sub_le hsa₁ hsa₂
    have hdiff : ‖(2 * Real.pi * u : ℝ) • T₁ - (2 * Real.pi * u : ℝ) • T₂‖ =
        (2 * Real.pi * |u|) * ‖T₁ - T₂‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    calc
      ‖𝓕 g u‖ * ‖expI ((2 * Real.pi * u) • T₁) - expI ((2 * Real.pi * u) • T₂)‖
          ≤ ‖𝓕 g u‖ * ((2 * Real.pi * |u|) * ‖T₁ - T₂‖) :=
        mul_le_mul_of_nonneg_left (hexp.trans_eq hdiff) (norm_nonneg _)
      _ = (2 * Real.pi * (|u| * ‖𝓕 g u‖)) * ‖T₁ - T₂‖ := by ring
  have hint_rhs : Integrable (fun u : ℝ => (2 * Real.pi * (|u| * ‖𝓕 g u‖)) * ‖T₁ - T₂‖) :=
    (hmom_int.const_mul (2 * Real.pi)).mul_const ‖T₁ - T₂‖
  refine (integral_mono (hint₁.sub hint₂).norm hint_rhs hpt).trans ?_
  rw [integral_mul_const, integral_const_mul]
  rfl

/-- Hilbert-space functional calculus perturbation bound for any `C³` function on bounded spectra
`[-M, M]`, with a constant depending only on `θ` and `M`. -/
theorem hilbert_cfc_perturbation {θ : ℝ → ℝ} (hθ : ContDiff ℝ (3 : ℕ) θ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (T₁ T₂ : E →L[ℂ] E), IsSelfAdjoint T₁ → IsSelfAdjoint T₂ →
      spectrum ℝ T₁ ⊆ Set.Icc (-M) M → spectrum ℝ T₂ ⊆ Set.Icc (-M) M →
      ‖cfc θ T₁ - cfc θ T₂‖ ≤ L * ‖T₁ - T₂‖ := by
  let bump : ContDiffBump (0 : ℝ) :=
    { rIn := M + 1
      rOut := M + 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  let θc : ℝ → ℝ := fun x => bump x * θ x
  have hθc_cd : ContDiff ℝ (3 : ℕ) θc := bump.contDiff.mul hθ
  have hθc_supp : HasCompactSupport θc := bump.hasCompactSupport.mul_right
  refine ⟨fourierLipConst θc, fourierLipConst_nonneg θc, ?_⟩
  intro E _ _ _ T₁ T₂ hT₁ hT₂ hs₁ hs₂
  have heqOn : Set.EqOn θ θc (Set.Icc (-M) M) := by
    intro x hx
    have hball : x ∈ Metric.closedBall (0 : ℝ) bump.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
      exact ⟨by dsimp [bump]; linarith [hx.1], by dsimp [bump]; linarith [hx.2]⟩
    show θ x = bump x * θ x
    rw [bump.one_of_mem_closedBall hball, one_mul]
  have hc₁ : cfc θ T₁ = cfc θc T₁ := cfc_congr (heqOn.mono hs₁)
  have hc₂ : cfc θ T₂ = cfc θc T₂ := cfc_congr (heqOn.mono hs₂)
  rw [hc₁, hc₂]
  exact hilbert_cfc_perturbation_compactSupport hθc_cd hθc_supp T₁ T₂ hT₁ hT₂

/-! ### Transfer to self-adjoint and real symmetric matrices of arbitrary size -/

lemma toEuclideanCLM_cfc {N : Type*} [Fintype N] [DecidableEq N]
    (θ : ℝ → ℝ) (A : Matrix N N ℂ) (hA : IsSelfAdjoint A) (hθ : Continuous θ) :
    Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (cfc θ A) =
      cfc θ (Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) A) := by
  let φ := (Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ)).toStarAlgHom
  have hcont : Continuous φ := by
    simpa using φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hφA : IsSelfAdjoint (φ A) := hA.map φ
  exact φ.map_cfc θ A hθ.continuousOn hcont hA hφA

/-- Perturbation bound for `cfc θ` on self-adjoint complex matrices of any finite index type `N`,
with Lipschitz constant `fourierLipConst θ` completely independent of `Fintype.card N`. -/
theorem matrix_cfc_perturbation_compactSupport {N : Type*} [Fintype N] [DecidableEq N]
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ (3 : ℕ) θ) (hsupp : HasCompactSupport θ)
    (A B : Matrix N N ℂ) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (cfc θ A - cfc θ B)‖ ≤
      fourierLipConst θ * ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (A - B)‖ := by
  rw [map_sub, toEuclideanCLM_cfc θ A hA hθ.continuous, toEuclideanCLM_cfc θ B hB hθ.continuous]
  have hTA : IsSelfAdjoint (Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) A) := hA.map _
  have hTB : IsSelfAdjoint (Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) B) := hB.map _
  simpa only [map_sub] using
    hilbert_cfc_perturbation_compactSupport hθ hsupp _ _ hTA hTB

lemma nsq_eq_euclidean_norm_sq {N : Type*} [Fintype N] (v : N → ℂ) :
    HubbardCoexistence.Phys.nsq v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ N)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

lemma nsq_mulVec_le_opNorm_sq {N : Type*} [Fintype N] [DecidableEq N]
    (M : Matrix N N ℂ) (v : N → ℂ) :
    HubbardCoexistence.Phys.nsq (M *ᵥ v) ≤
      ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) M‖ ^ 2 * HubbardCoexistence.Phys.nsq v := by
  rw [nsq_eq_euclidean_norm_sq, nsq_eq_euclidean_norm_sq]
  have hv : WithLp.toLp 2 (M *ᵥ v) =
      Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) M (WithLp.toLp 2 v) := rfl
  rw [hv]
  have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) M)
    (WithLp.toLp 2 v)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rwa [mul_pow] at hsq

/-- Vector `L²` perturbation bound for `cfc θ` on self-adjoint matrices, independent of `|N|`. -/
theorem matrix_cfc_nsq_sub_le {N : Type*} [Fintype N] [DecidableEq N]
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ (3 : ℕ) θ) (hsupp : HasCompactSupport θ)
    (A B : Matrix N N ℂ) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (v : N → ℂ) :
    HubbardCoexistence.Phys.nsq ((cfc θ A - cfc θ B) *ᵥ v) ≤
      (fourierLipConst θ * ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (A - B)‖) ^ 2 *
        HubbardCoexistence.Phys.nsq v := by
  refine (nsq_mulVec_le_opNorm_sq (cfc θ A - cfc θ B) v).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact pow_le_pow_left₀ (norm_nonneg _)
    (matrix_cfc_perturbation_compactSupport hθ hsupp A B hA hB) 2

theorem spin_cfc_sqn_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ (3 : ℕ) θ) (hsupp : HasCompactSupport θ)
    (A B : HubbardDoping.Spin.Op V) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (v : HubbardDoping.Spin.Cfg V → ℂ) :
    HubbardDoping.Spin.sqn ((cfc θ A - cfc θ B) *ᵥ v) ≤
      (fourierLipConst θ *
        ‖Matrix.toEuclideanCLM (n := HubbardDoping.Spin.Cfg V) (𝕜 := ℂ) (A - B)‖) ^ 2 *
        HubbardDoping.Spin.sqn v :=
  matrix_cfc_nsq_sub_le hθ hsupp A B hA hB v

/-- Real functional calculus of a real symmetric matrix, obtained as the real part of the
complex matrix functional calculus. -/
def realCfc {N : Type*} [Fintype N] [DecidableEq N] (θ : ℝ → ℝ) (M : Matrix N N ℝ) :
    Matrix N N ℝ :=
  (cfc θ (M.map Complex.ofReal)).map Complex.re

private def matrixConjStarAlgHom (N : Type*) [Fintype N] [DecidableEq N] :
    Matrix N N ℂ →⋆ₐ[ℝ] Matrix N N ℂ where
  toFun A := A.map star
  map_one' := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  map_mul' A B := by
    ext i j
    simp [Matrix.mul_apply]
  map_zero' := by ext i j; simp
  map_add' A B := by ext i j; simp
  commutes' r := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal, h]
  map_star' A := by
    ext i j
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]

lemma isSelfAdjoint_map_ofReal {N : Type*} [Fintype N] [DecidableEq N]
    {M : Matrix N N ℝ} (hM : M.IsSymm) :
    IsSelfAdjoint (M.map Complex.ofReal) := by
  rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose]
  ext i j
  simp [Matrix.conjTranspose_apply, hM.apply j i]

lemma realCfc_map_ofReal {N : Type*} [Fintype N] [DecidableEq N]
    (θ : ℝ → ℝ) {M : Matrix N N ℝ} (hM : M.IsSymm) :
    (realCfc θ M).map Complex.ofReal = cfc θ (M.map Complex.ofReal) := by
  have hsa : IsSelfAdjoint (M.map Complex.ofReal) := isSelfAdjoint_map_ofReal hM
  let φ := matrixConjStarAlgHom N
  have hφ_cont : Continuous φ :=
    continuous_matrix fun i j => Complex.continuous_conj.comp (continuous_apply_apply i j)
  have hfix : φ (M.map Complex.ofReal) = M.map Complex.ofReal := by
    ext i j
    simp [φ, matrixConjStarAlgHom]
  have hcfc_fix : φ (cfc θ (M.map Complex.ofReal)) = cfc θ (M.map Complex.ofReal) := by
    have h1 := φ.map_cfc θ (M.map Complex.ofReal)
      (Matrix.finite_real_spectrum.continuousOn θ) hφ_cont hsa (by rwa [hfix])
    rwa [hfix] at h1
  ext i j
  have hij := congrFun (congrFun hcfc_fix i) j
  change star (cfc θ (M.map Complex.ofReal) i j) = cfc θ (M.map Complex.ofReal) i j at hij
  simp only [realCfc, Matrix.map_apply]
  exact Complex.conj_eq_iff_re.mp hij

lemma realCfc_isSymm {N : Type*} [Fintype N] [DecidableEq N]
    (θ : ℝ → ℝ) {M : Matrix N N ℝ} (hM : M.IsSymm) :
    (realCfc θ M).IsSymm := by
  have hsa : IsSelfAdjoint ((realCfc θ M).map Complex.ofReal) := by
    rw [realCfc_map_ofReal θ hM]
    exact cfc_predicate θ _
  ext i j
  have hij := congrFun (congrFun hsa.star_eq i) j
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using hij

/-- Action of a real matrix on an `H`-valued configuration vector (including purified waves). -/
def realMatAct {N H : Type*} [Fintype N] [NormedAddCommGroup H] [Module ℝ H]
    (K : Matrix N N ℝ) (f : N → H) : N → H :=
  fun i => ∑ j, K i j • f j

lemma realMatAct_mul {N H : Type*} [Fintype N] [NormedAddCommGroup H] [Module ℝ H]
    (K₁ K₂ : Matrix N N ℝ) (f : N → H) :
    realMatAct K₁ (realMatAct K₂ f) = realMatAct (K₁ * K₂) f := by
  funext i
  simp only [realMatAct, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

/-- An `L²` operator norm bound on a real matrix `K` (measured via `toEuclideanCLM` on `ℂ^N`)
lifts automatically to `realMatAct K` on `N → H` for every real inner product space `H`. -/
theorem nsq_realMatAct_le {N H : Type*} [Fintype N] [DecidableEq N]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Matrix N N ℝ) {C : ℝ}
    (hK : ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (K.map Complex.ofReal)‖ ≤ C)
    (f : N → H) :
    HubbardCoexistence.Phys.nsq (realMatAct K f) ≤
      C ^ 2 * HubbardCoexistence.Phys.nsq f := by
  let M : Matrix N N ℝ := Kᵀ * K
  have hM : M.IsHermitian := by
    ext i j
    simp [M, Matrix.mul_apply, mul_comm]
  let b := hM.eigenvectorBasis
  let ev := hM.eigenvalues
  have hev_le : ∀ α : N, ev α ≤ C ^ 2 := by
    intro α
    let u : EuclideanSpace ℝ N := b α
    let uC : EuclideanSpace ℂ N := WithLp.toLp 2 fun i => ((u.ofLp i : ℝ) : ℂ)
    have hu_norm : ‖uC‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ‖u‖ ^ 2 = 1 := by rw [b.orthonormal.1 α, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [uC] using h1
    have hKu : ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (K.map Complex.ofReal) uC‖ ^ 2 =
        ∑ i : N, (∑ j : N, K i j * u.ofLp j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      have he : (Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (K.map Complex.ofReal) uC).ofLp i =
          ((∑ j : N, K i j * u.ofLp j : ℝ) : ℂ) := by
        simp [Matrix.mulVec, dotProduct, uC]
      rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hMu : ∑ i : N, (∑ j : N, K i j * u.ofLp j) ^ 2 = ev α := by
      have heig : M *ᵥ u.ofLp = ev α • u.ofLp := hM.mulVec_eigenvectorBasis α
      have hdot : u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) = ev α := by
        rw [heig, dotProduct_smul, smul_eq_mul]
        have hu1 : u.ofLp ⬝ᵥ u.ofLp = 1 := by
          have h := congrArg (· ^ 2) (b.orthonormal.1 α)
          rw [one_pow, EuclideanSpace.norm_sq_eq] at h
          simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using h
        rw [hu1, mul_one]
      rw [← hdot]
      calc
        ∑ i : N, (∑ j : N, K i j * u.ofLp j) ^ 2
            = ∑ i : N, ∑ j : N, ∑ k : N, u.ofLp j * (K i j * K i k * u.ofLp k) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              ring
        _ = ∑ j : N, u.ofLp j * ∑ k : N, (∑ i : N, K i j * K i k) * u.ofLp k := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
        _ = u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := by
              simp [dotProduct, Matrix.mulVec, M, Matrix.mul_apply, Matrix.transpose_apply]
    have hle := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (K.map Complex.ofReal)) uC
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (hle.trans (mul_le_mul_of_nonneg_right hK (norm_nonneg uC))) 2
    rw [mul_pow, hu_norm, mul_one, hKu, hMu] at hsq
    exact hsq
  let w : N → H := fun α => ∑ j : N, (b α).ofLp j • f j
  have hparseval : ∑ α : N, ‖w α‖ ^ 2 = HubbardCoexistence.Phys.nsq f := by
    have hexp : ∀ α : N, ‖w α‖ ^ 2 =
        ∑ j : N, ∑ k : N, (b α).ofLp j * (b α).ofLp k * ⟪f j, f k⟫_ℝ := by
      intro α
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    calc
      ∑ j : N, ∑ α : N, ∑ k : N, (b α).ofLp j * (b α).ofLp k * ⟪f j, f k⟫_ℝ
          = ∑ j : N, ∑ k : N, (∑ α : N, (b α).ofLp j * (b α).ofLp k) * ⟪f j, f k⟫_ℝ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
      _ = ∑ j : N, ‖f j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have horth : ∀ k : N, ∑ α : N, (b α).ofLp j * (b α).ofLp k =
                if j = k then 1 else 0 := by
              intro k
              have hU := hM.eigenvectorUnitary.2.2
              have hent := congrFun (congrFun hU j) k
              simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
                Matrix.one_apply, hM.eigenvectorUnitary_apply, b] using hent
            simp_rw [horth, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
              ite_true, real_inner_self_eq_norm_sq]
      _ = HubbardCoexistence.Phys.nsq f := rfl
  have hlhs : HubbardCoexistence.Phys.nsq (realMatAct K f) =
      ∑ α : N, ev α * ‖w α‖ ^ 2 := by
    have hM_decomp : ∀ j k : N, M j k = ∑ α : N, ev α * (b α).ofLp j * (b α).ofLp k := by
      intro j k
      have hspec := hM.spectral_theorem
      have hent := congrFun (congrFun hspec j) k
      simpa [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        hM.eigenvectorUnitary_apply, b, ev, mul_assoc, mul_left_comm, mul_comm] using hent
    calc
      HubbardCoexistence.Phys.nsq (realMatAct K f)
          = ∑ i : N, ∑ j : N, ∑ k : N, K i j * K i k * ⟪f j, f k⟫_ℝ := by
            unfold HubbardCoexistence.Phys.nsq realMatAct
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← real_inner_self_eq_norm_sq, sum_inner]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [inner_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [real_inner_smul_left, real_inner_smul_right]
            ring
      _ = ∑ j : N, ∑ k : N, M j k * ⟪f j, f k⟫_ℝ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      _ = ∑ j : N, ∑ k : N, (∑ α : N, ev α * (b α).ofLp j * (b α).ofLp k) * ⟪f j, f k⟫_ℝ := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            rw [hM_decomp j k]
      _ = ∑ α : N, ev α * ‖w α‖ ^ 2 := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext j
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [inner_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (f k) (f j)]
            ring
  rw [hlhs, ← hparseval, Finset.mul_sum]
  exact Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_right (hev_le α) (sq_nonneg _)

/-! ## Part 2: Partition-angle spectral reading functions `readTheta` -/

/-- Smooth partition angle ramp of width `δ` starting at `k * δ`, valued in `[0, π / 2]`. -/
def partAngle (δ : ℝ) (k : ℤ) (t : ℝ) : ℝ :=
  (Real.pi / 2) * Real.smoothTransition ((t - (k : ℝ) * δ) / δ)

lemma partAngle_contDiff (δ : ℝ) (k : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (partAngle δ k) := by
  unfold partAngle
  by_cases hδ : δ = 0
  · subst hδ; simp; exact contDiff_const
  · exact contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ))

lemma partAngle_mem_Icc (δ : ℝ) (k : ℤ) (t : ℝ) :
    partAngle δ k t ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
  unfold partAngle
  have h0 := Real.smoothTransition.nonneg ((t - (k : ℝ) * δ) / δ)
  have h1 := Real.smoothTransition.le_one ((t - (k : ℝ) * δ) / δ)
  exact ⟨by positivity, by nlinarith [Real.pi_pos]⟩

lemma partAngle_eq_zero_of_le {δ : ℝ} (hδ : 0 < δ) (k : ℤ) {t : ℝ} (ht : t ≤ (k : ℝ) * δ) :
    partAngle δ k t = 0 := by
  unfold partAngle
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le),
    mul_zero]

lemma partAngle_eq_pi_div_two_of_ge {δ : ℝ} (hδ : 0 < δ) (k : ℤ) {t : ℝ}
    (ht : ((k : ℝ) + 1) * δ ≤ t) :
    partAngle δ k t = Real.pi / 2 := by
  unfold partAngle
  have h1 : 1 ≤ (t - (k : ℝ) * δ) / δ := by
    rw [le_div_iff₀ hδ]; linarith
  rw [Real.smoothTransition.one_of_one_le h1, mul_one]

/-- Number of spectral windows of length `τ₀` covering `[0, B]`. -/
def numWindows (τ₀ B : ℝ) : ℕ := ⌈2 * B / τ₀⌉₊ + 2

lemma numWindows_pos (τ₀ B : ℝ) : 0 < numWindows τ₀ B := by
  unfold numWindows; omega

instance (τ₀ B : ℝ) : NeZero (numWindows τ₀ B) := ⟨(numWindows_pos τ₀ B).ne'⟩

/-- Smooth spectral window function `θ_s` built from consecutive partition angles. -/
def readTheta (τ₀ B : ℝ) (s : Fin (numWindows τ₀ B)) (t : ℝ) : ℝ :=
  Real.sin (partAngle (τ₀ / 2) ((s.val : ℤ) - 1) t) *
    Real.cos (partAngle (τ₀ / 2) (s.val : ℤ) t)

lemma readTheta_contDiff (τ₀ B : ℝ) (s : Fin (numWindows τ₀ B)) :
    ContDiff ℝ (⊤ : ℕ∞) (readTheta τ₀ B s) := by
  unfold readTheta
  exact (Real.contDiff_sin.comp (partAngle_contDiff _ _)).mul
    (Real.contDiff_cos.comp (partAngle_contDiff _ _))

lemma readTheta_contDiff_three (τ₀ B : ℝ) (s : Fin (numWindows τ₀ B)) :
    ContDiff ℝ (3 : ℕ) (readTheta τ₀ B s) :=
  (readTheta_contDiff τ₀ B s).of_le (by decide : ((3 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))

lemma readTheta_nonneg (τ₀ B : ℝ) (s : Fin (numWindows τ₀ B)) (t : ℝ) :
    0 ≤ readTheta τ₀ B s t := by
  unfold readTheta
  obtain ⟨h10, h11⟩ := partAngle_mem_Icc (τ₀ / 2) ((s.val : ℤ) - 1) t
  obtain ⟨h20, h21⟩ := partAngle_mem_Icc (τ₀ / 2) (s.val : ℤ) t
  exact mul_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi h10 (by linarith [Real.pi_pos]))
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h21⟩)

lemma readTheta_le_one (τ₀ B : ℝ) (s : Fin (numWindows τ₀ B)) (t : ℝ) :
    readTheta τ₀ B s t ≤ 1 := by
  unfold readTheta
  obtain ⟨h10, h11⟩ := partAngle_mem_Icc (τ₀ / 2) ((s.val : ℤ) - 1) t
  obtain ⟨_, h21⟩ := partAngle_mem_Icc (τ₀ / 2) (s.val : ℤ) t
  have hs0 : 0 ≤ Real.sin (partAngle (τ₀ / 2) ((s.val : ℤ) - 1) t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h10 (by linarith [Real.pi_pos])
  have hc0 : 0 ≤ Real.cos (partAngle (τ₀ / 2) (s.val : ℤ) t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h21⟩
  nlinarith [Real.sin_le_one (partAngle (τ₀ / 2) ((s.val : ℤ) - 1) t),
    Real.cos_le_one (partAngle (τ₀ / 2) (s.val : ℤ) t)]

lemma readTheta_eq_zero_of_le {τ₀ : ℝ} (hτ : 0 < τ₀) (B : ℝ)
    (s : Fin (numWindows τ₀ B)) {t : ℝ} (ht : t ≤ ((s.val : ℝ) - 1) * (τ₀ / 2)) :
    readTheta τ₀ B s t = 0 := by
  unfold readTheta
  have ht' : t ≤ (((s.val : ℤ) - 1 : ℤ) : ℝ) * (τ₀ / 2) := by push_cast; linarith
  rw [partAngle_eq_zero_of_le (half_pos hτ) ((s.val : ℤ) - 1) ht', Real.sin_zero, zero_mul]

lemma readTheta_eq_zero_of_ge {τ₀ : ℝ} (hτ : 0 < τ₀) (B : ℝ)
    (s : Fin (numWindows τ₀ B)) {t : ℝ} (ht : ((s.val : ℝ) + 1) * (τ₀ / 2) ≤ t) :
    readTheta τ₀ B s t = 0 := by
  unfold readTheta
  have ht' : (((s.val : ℤ) : ℝ) + 1) * (τ₀ / 2) ≤ t := by push_cast; linarith
  rw [partAngle_eq_pi_div_two_of_ge (half_pos hτ) (s.val : ℤ) ht', Real.cos_pi_div_two, mul_zero]

/-- Each spectral window `readTheta τ₀ B s` is supported in an open interval of length `τ₀`. -/
theorem readTheta_support_subset {τ₀ : ℝ} (hτ : 0 < τ₀) (B : ℝ)
    (s : Fin (numWindows τ₀ B)) :
    Function.support (readTheta τ₀ B s) ⊆
      Set.Ioo (((s.val : ℝ) - 1) * (τ₀ / 2)) (((s.val : ℝ) + 1) * (τ₀ / 2)) := by
  intro t ht
  rw [Function.mem_support] at ht
  refine ⟨?_, ?_⟩
  · by_contra hle
    exact ht (readTheta_eq_zero_of_le hτ B s (not_lt.mp hle))
  · by_contra hge
    exact ht (readTheta_eq_zero_of_ge hτ B s (not_lt.mp hge))

theorem readTheta_support_diam {τ₀ : ℝ} (hτ : 0 < τ₀) (B : ℝ)
    (s : Fin (numWindows τ₀ B)) {x y : ℝ}
    (hx : readTheta τ₀ B s x ≠ 0) (hy : readTheta τ₀ B s y ≠ 0) :
    |x - y| ≤ τ₀ := by
  have hx' := readTheta_support_subset hτ B s hx
  have hy' := readTheta_support_subset hτ B s hy
  rw [abs_le]
  exact ⟨by linarith [hx'.1, hy'.2], by linarith [hx'.2, hy'.1]⟩

lemma readTheta_hasCompactSupport {τ₀ : ℝ} (hτ : 0 < τ₀) (B : ℝ)
    (s : Fin (numWindows τ₀ B)) :
    HasCompactSupport (readTheta τ₀ B s) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := ((s.val : ℝ) - 1) * (τ₀ / 2)) (b := ((s.val : ℝ) + 1) * (τ₀ / 2))) ?_
  exact (readTheta_support_subset hτ B s).trans Set.Ioo_subset_Icc_self

/-- Exact quadratic partition of unity `∑_s θ_s(t)² = 1` on `[0, B]`. -/
theorem sum_readTheta_sq_eq_one {τ₀ B : ℝ} (hτ : 0 < τ₀) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) B) :
    ∑ s : Fin (numWindows τ₀ B), (readTheta τ₀ B s t) ^ 2 = 1 := by
  have hδ : 0 < τ₀ / 2 := half_pos hτ
  let k : ℕ := ⌊t / (τ₀ / 2)⌋₊
  have ht0 : 0 ≤ t := ht.1
  have hk_lo : (k : ℝ) * (τ₀ / 2) ≤ t :=
    (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg ht0 hδ.le))
  have hk_hi : t < ((k : ℝ) + 1) * (τ₀ / 2) :=
    (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
  have hk_lt : k + 1 < numWindows τ₀ B := by
    have h1 : (k : ℝ) ≤ 2 * B / τ₀ := by
      have : t / (τ₀ / 2) ≤ 2 * B / τ₀ := by
        rw [div_div_eq_mul_div]
        have : t * 2 ≤ 2 * B := by linarith [ht.2]
        exact div_le_div_of_nonneg_right this hτ.le
      exact (Nat.floor_le (div_nonneg ht0 hδ.le)).trans this
    have h2 : k ≤ ⌈2 * B / τ₀⌉₊ := Nat.cast_le.mp (h1.trans (Nat.le_ceil _))
    unfold numWindows
    omega
  let s₀ : Fin (numWindows τ₀ B) := ⟨k, by omega⟩
  let s₁ : Fin (numWindows τ₀ B) := ⟨k + 1, hk_lt⟩
  have hs_ne : s₀ ≠ s₁ := fun h => by
    have := congrArg Fin.val h; dsimp [s₀, s₁] at this; omega
  have hother : ∀ s : Fin (numWindows τ₀ B), s ∉ ({s₀, s₁} : Finset _) →
      (readTheta τ₀ B s t) ^ 2 = 0 := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    have hne0 : s.val ≠ k := fun e => hs.1 (Fin.ext e)
    have hne1 : s.val ≠ k + 1 := fun e => hs.2 (Fin.ext e)
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · have hle : (s.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : s.val + 1 ≤ k)
      have hge : ((s.val : ℝ) + 1) * (τ₀ / 2) ≤ t :=
        (mul_le_mul_of_nonneg_right hle hδ.le).trans hk_lo
      rw [readTheta_eq_zero_of_ge hτ B s hge, sq, zero_mul]
    · have hge1 : k + 2 ≤ s.val := by omega
      have hle : (k : ℝ) + 1 ≤ (s.val : ℝ) - 1 := by
        have : ((k + 2 : ℕ) : ℝ) ≤ (s.val : ℝ) := by exact_mod_cast hge1
        push_cast at this; linarith
      have hle' : t ≤ ((s.val : ℝ) - 1) * (τ₀ / 2) :=
        hk_hi.le.trans (mul_le_mul_of_nonneg_right hle hδ.le)
      rw [readTheta_eq_zero_of_le hτ B s hle', sq, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ ({s₀, s₁} : Finset _)) (fun s _ hs => hother s hs),
    Finset.sum_pair hs_ne]
  have h_s0 : readTheta τ₀ B s₀ t = Real.cos (partAngle (τ₀ / 2) (k : ℤ) t) := by
    unfold readTheta
    dsimp [s₀]
    have hge : ((((k : ℤ) - 1 : ℤ) : ℝ) + 1) * (τ₀ / 2) ≤ t := by push_cast; linarith
    rw [partAngle_eq_pi_div_two_of_ge hδ ((k : ℤ) - 1) hge, Real.sin_pi_div_two, one_mul]
  have h_s1 : readTheta τ₀ B s₁ t = Real.sin (partAngle (τ₀ / 2) (k : ℤ) t) := by
    unfold readTheta
    dsimp [s₁]
    have hle : t ≤ (((k : ℤ) + 1 : ℤ) : ℝ) * (τ₀ / 2) := by push_cast; linarith [hk_hi.le]
    have hcos : partAngle (τ₀ / 2) ((k : ℤ) + 1) t = 0 :=
      partAngle_eq_zero_of_le hδ ((k : ℤ) + 1) hle
    rw [show (k : ℤ) + 1 - 1 = (k : ℤ) by ring, hcos, Real.cos_zero, mul_one]
  rw [h_s0, h_s1, Real.cos_sq_add_sin_sq]

/-- Low-exchange spectral windows: those whose support meets `[0, τ₀]` (namely `s.val ≤ 2`). -/
def isLowWindow {τ₀ B : ℝ} (s : Fin (numWindows τ₀ B)) : Bool :=
  decide (s.val ≤ 2)

/-- Every point in the support of a low window satisfies `t ≤ 2 * τ₀`. -/
theorem readTheta_le_two_mul_of_low {τ₀ : ℝ} (hτ : 0 < τ₀) (B : ℝ)
    (s : Fin (numWindows τ₀ B)) (hlow : isLowWindow s = true)
    {t : ℝ} (ht : readTheta τ₀ B s t ≠ 0) :
    t ≤ 2 * τ₀ := by
  have hs : s.val ≤ 2 := of_decide_eq_true hlow
  have hmem := readTheta_support_subset hτ B s ht
  have hs' : (s.val : ℝ) ≤ 2 := by exact_mod_cast hs
  nlinarith [hmem.2]

/-- Every point in the support of a non-low window satisfies `τ₀ ≤ t`. -/
theorem readTheta_ge_of_not_low {τ₀ : ℝ} (hτ : 0 < τ₀) (B : ℝ)
    (s : Fin (numWindows τ₀ B)) (hhi : isLowWindow s = false)
    {t : ℝ} (ht : readTheta τ₀ B s t ≠ 0) :
    τ₀ ≤ t := by
  have hs : ¬s.val ≤ 2 := of_decide_eq_false hhi
  have hs3 : (3 : ℝ) ≤ (s.val : ℝ) := by exact_mod_cast (by omega : 3 ≤ s.val)
  have hmem := readTheta_support_subset hτ B s ht
  nlinarith [hmem.1]

end WeakExchange.Reading
