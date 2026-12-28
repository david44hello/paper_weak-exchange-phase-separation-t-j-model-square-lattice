-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Excess
import Mathlib

/-!
# Fourier coefficients of smooth periodic functions via repeated integration by parts

We develop a reusable calculus for directional derivatives along coordinate
slices of the multivariate unit torus `UnitAddTorus ι`, prove multivariate
repeated integration by parts for `UnitAddTorus.mFourierCoeff` in any complete
complex normed space, and deduce quantitative spatial decay bounds for Fourier
coefficients in rescaled physical units `q = 2πR t`, both for globally bounded
symbols and for symbols supported in a physical momentum ball of radius `O(1)`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails

open HubbardCoexistence MeasureTheory
open scoped BigOperators Interval

section MeasureNormalization

lemma unitAddCircle_volume_eq_haar :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))

lemma unitAddTorus_volume_eq (ι : Type*) [Fintype ι] :
    (volume : Measure (UnitAddTorus ι)) =
      Measure.pi (fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
  change Measure.pi (fun _ : ι => (volume : Measure UnitAddCircle)) = _
  rw [unitAddCircle_volume_eq_haar]

lemma unitAddTorus_isProbabilityMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus ι)) := by
  rw [unitAddTorus_volume_eq]
  infer_instance

lemma mFourierCoeff_eq_volume_integral {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : UnitAddTorus ι → E) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff f n =
      ∫ t : UnitAddTorus ι, UnitAddTorus.mFourier (-n) t • f t := by
  unfold UnitAddTorus.mFourierCoeff
  congr 1
  exact (unitAddTorus_volume_eq ι).symm

lemma norm_mFourier_apply {ι : Type*} [Fintype ι] (n : ι → ℤ) (t : UnitAddTorus ι) :
    ‖(UnitAddTorus.mFourier n t : ℂ)‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
    Circle.norm_coe, Finset.prod_const_one]

lemma norm_mFourierCoeff_le_integral_norm {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : UnitAddTorus ι → E) (n : ι → ℤ) :
    ‖UnitAddTorus.mFourierCoeff f n‖ ≤ ∫ t : UnitAddTorus ι, ‖f t‖ := by
  rw [mFourierCoeff_eq_volume_integral]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change ‖UnitAddTorus.mFourier (-n) t • f t‖ = ‖f t‖
  rw [norm_smul, norm_mFourier_apply, one_mul]

lemma norm_mFourierCoeff_le_of_bound {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : UnitAddTorus ι → E) (n : ι → ℤ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ t, ‖f t‖ ≤ C) :
    ‖UnitAddTorus.mFourierCoeff f n‖ ≤ C := by
  have hprob := unitAddTorus_isProbabilityMeasure ι
  by_cases hint : Integrable (fun t => ‖f t‖)
  · refine (norm_mFourierCoeff_le_integral_norm f n).trans ?_
    refine (integral_mono hint (integrable_const C) hf).trans ?_
    simp
  · rw [mFourierCoeff_eq_volume_integral]
    have hnot : ¬ Integrable (fun t : UnitAddTorus ι => UnitAddTorus.mFourier (-n) t • f t) := by
      intro hi
      apply hint
      refine hi.norm.congr (Filter.Eventually.of_forall fun t => ?_)
      change ‖UnitAddTorus.mFourier (-n) t • f t‖ = ‖f t‖
      rw [norm_smul, norm_mFourier_apply, one_mul]
    rw [integral_undef hnot, norm_zero]
    exact hC

end MeasureNormalization

section PeriodicOneDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma periodic_iteratedDeriv {T : ℝ} {g : ℝ → E} (hg : Function.Periodic g T) (N : ℕ) :
    Function.Periodic (iteratedDeriv N g) T := by
  intro x
  have hfun : (fun z => g (z + T)) = g := funext hg
  have hshift := congrFun (iteratedDeriv_comp_add_const N g T) x
  rw [hfun] at hshift
  exact hshift.symm

lemma one_periodic_intervalIntegral_fourier_step [CompleteSpace E]
    {g : ℝ → E} (hg : ContDiff ℝ (1 : ℕ) g) (hper : Function.Periodic g 1) (m : ℤ) :
    ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) •
        (∫ u in (0 : ℝ)..1, (fourier (-m) (u : UnitAddCircle) : ℂ) • g u) =
      (-Complex.I) •
        (∫ u in (0 : ℝ)..1, (fourier (-m) (u : UnitAddCircle) : ℂ) • deriv g u) := by
  let φ : ℝ → ℂ := fun u => fourier (-m) (u : UnitAddCircle)
  let φ' : ℝ → ℂ := fun u => (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * φ u
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (φ' u) u := by
    intro u
    have h := hasDerivAt_fourier_neg (1 : ℝ) m u
    simpa [φ, φ', div_one] using h
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (deriv g u) u := fun u =>
    (hg.differentiable (by norm_num) u).hasDerivAt
  have hφ_cont : Continuous φ :=
    (fourier (-m)).continuous.comp (AddCircle.continuous_mk' (1 : ℝ))
  have hφ'_cont : Continuous φ' := continuous_const.mul hφ_cont
  have hg'_cont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul
    (a := (0 : ℝ)) (b := (1 : ℝ))
    (fun u _ => hφ_deriv u) (fun u _ => hg_deriv u)
    (hφ'_cont.intervalIntegrable _ _) (hg'_cont.intervalIntegrable _ _)
  have hφ1 : φ 1 = φ 0 := by
    dsimp only [φ]
    have hcoe : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
      simp
    rw [hcoe]
  have hg1 : g 1 = g 0 := by simpa using hper 0
  rw [hφ1, hg1, sub_self, zero_sub] at hibp
  let c₀ : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
  have hpull : (∫ u in (0 : ℝ)..1, φ' u • g u) =
      c₀ • (∫ u in (0 : ℝ)..1, φ u • g u) := by
    have hpt : (fun u => φ' u • g u) = fun u => c₀ • (φ u • g u) :=
      funext fun u => mul_smul c₀ (φ u) (g u)
    rw [hpt]
    exact intervalIntegral.integral_smul c₀ (fun u => φ u • g u)
  rw [hpull] at hibp
  have hmul := congrArg ((-Complex.I) • ·) hibp
  rw [smul_neg, smul_smul, ← neg_smul] at hmul
  have hcoeff : -((-Complex.I) * c₀) = ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) := by
    dsimp only [c₀]
    push_cast
    calc -((-Complex.I) * (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)))
        = -2 * (Real.pi : ℂ) * (m : ℂ) * (Complex.I * Complex.I) := by ring
      _ = ((2 : ℂ) * (Real.pi : ℂ) * (m : ℂ)) := by rw [Complex.I_mul_I]; ring
  rw [hcoeff] at hmul
  exact hmul.symm

theorem one_periodic_intervalIntegral_fourier_iteratedDeriv [CompleteSpace E]
    (N : ℕ) {g : ℝ → E} (hg : ContDiff ℝ N g) (hper : Function.Periodic g 1) (m : ℤ) :
    ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) ^ N •
        (∫ u in (0 : ℝ)..1, (fourier (-m) (u : UnitAddCircle) : ℂ) • g u) =
      (-Complex.I) ^ N •
        (∫ u in (0 : ℝ)..1, (fourier (-m) (u : UnitAddCircle) : ℂ) • iteratedDeriv N g u) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hgN : ContDiff ℝ N g := hg.of_le (by exact_mod_cast Nat.le_succ N)
    have hstep_diff : ContDiff ℝ (1 : ℕ) (iteratedDeriv N g) := by
      rw [iteratedDeriv_eq_iterate]
      exact ContDiff.iterate_deriv' 1 N (by simpa [add_comm] using hg)
    have hperN : Function.Periodic (iteratedDeriv N g) 1 := periodic_iteratedDeriv hper N
    have h1 := one_periodic_intervalIntegral_fourier_step hstep_diff hperN m
    rw [← iteratedDeriv_succ] at h1
    rw [pow_succ, mul_smul, smul_comm, ih hgN, smul_comm, h1, ← mul_smul, ← pow_succ]

end PeriodicOneDim

section TorusSlicesAndIBP

/-- One-dimensional periodic slice of `f : UnitAddTorus ι → E` along coordinate `a`. -/
def torusSlice {ι E : Type*} [DecidableEq ι] (f : UnitAddTorus ι → E) (a : ι)
    (t : UnitAddTorus ι) (u : ℝ) : E :=
  f (Function.update t a (u : UnitAddCircle))

/-- Physical-momentum slice `w ↦ f(t[a := w / (2πR)])` along coordinate `a`. -/
def physicalSlice {ι E : Type*} [DecidableEq ι] (R : ℝ) (f : UnitAddTorus ι → E) (a : ι)
    (t : UnitAddTorus ι) (w : ℝ) : E :=
  f (Function.update t a ((w / (2 * Real.pi * R) : ℝ) : UnitAddCircle))

/-- Directional derivative `∂_{t_a}^N f(t)` on `UnitAddTorus ι`. -/
def torusPartial {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (a : ι) (f : UnitAddTorus ι → E) (t : UnitAddTorus ι) : E :=
  iteratedDeriv N (torusSlice f a t) (AddCircle.equivIoc (1 : ℝ) 0 (t a)).1

/-- Rescaled physical momentum operator `(i ∂_{q_a})^N = (i / (2πR))^N ∂_{t_a}^N`. -/
def rescaledTorusDeriv {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℝ) (N : ℕ) (a : ι) (f : UnitAddTorus ι → E) (t : UnitAddTorus ι) : E :=
  (Complex.I / (2 * (Real.pi : ℂ) * (R : ℂ))) ^ N • torusPartial N a f t

lemma torusSlice_periodic {ι E : Type*} [DecidableEq ι]
    (f : UnitAddTorus ι → E) (a : ι) (t : UnitAddTorus ι) :
    Function.Periodic (torusSlice f a t) 1 := by
  intro u
  simp only [torusSlice]
  have hcoe : ((u + 1 : ℝ) : UnitAddCircle) = (u : UnitAddCircle) :=
    AddCircle.coe_add_period (1 : ℝ) u
  rw [hcoe]

@[simp]
lemma torusSlice_update {ι E : Type*} [DecidableEq ι]
    (f : UnitAddTorus ι → E) (a : ι) (t : UnitAddTorus ι) (z : UnitAddCircle) :
    torusSlice f a (Function.update t a z) = torusSlice f a t := by
  funext u
  simp [torusSlice]

lemma physicalSlice_eq_torusSlice {ι E : Type*} [DecidableEq ι]
    (R : ℝ) (f : UnitAddTorus ι → E) (a : ι) (t : UnitAddTorus ι) (w : ℝ) :
    physicalSlice R f a t w = torusSlice f a t ((1 / (2 * Real.pi * R)) * w) := by
  simp [physicalSlice, torusSlice, div_eq_inv_mul]

section SliceCalculus

variable {ι : Type*} [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma torusPartial_eq_of_coe_eq (N : ℕ) (a : ι) (f : UnitAddTorus ι → E)
    (t : UnitAddTorus ι) {u : ℝ} (hu : (u : UnitAddCircle) = t a) :
    torusPartial N a f t = iteratedDeriv N (torusSlice f a t) u := by
  unfold torusPartial
  set u₀ : ℝ := (AddCircle.equivIoc (1 : ℝ) 0 (t a)).1
  have hu₀ : (u₀ : UnitAddCircle) = t a :=
    AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (0 : ℝ))
  have heq : (u : UnitAddCircle) = (u₀ : UnitAddCircle) := hu.trans hu₀.symm
  obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp heq
  have hu_eq : u₀ = u + (k : ℝ) * 1 := by
    dsimp only at hk
    rw [zsmul_eq_mul] at hk
    linarith
  have hper := periodic_iteratedDeriv (torusSlice_periodic f a t) N
  rw [hu_eq]
  exact hper.int_mul k u

@[simp]
theorem torusPartial_update_coe (N : ℕ) (a : ι) (f : UnitAddTorus ι → E)
    (t : UnitAddTorus ι) (u : ℝ) :
    torusPartial N a f (Function.update t a (u : UnitAddCircle)) =
      iteratedDeriv N (torusSlice f a t) u := by
  rw [torusPartial_eq_of_coe_eq N a f (Function.update t a (u : UnitAddCircle))
    (u := u) (by simp), torusSlice_update]

@[simp]
lemma torusPartial_zero (a : ι) (f : UnitAddTorus ι → E) :
    torusPartial 0 a f = f := by
  funext t
  have hu₀ : (((AddCircle.equivIoc (1 : ℝ) 0 (t a)).1 : ℝ) : UnitAddCircle) = t a :=
    AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (0 : ℝ))
  simp [torusPartial, torusSlice, hu₀]

@[simp]
lemma rescaledTorusDeriv_zero (R : ℝ) (a : ι) (f : UnitAddTorus ι → E) :
    rescaledTorusDeriv R 0 a f = f := by
  funext t
  simp [rescaledTorusDeriv]

/-- The rescaled torus derivative `(i ∂_{q_a})^N f` evaluated along a physical momentum slice
equals `i^N` times the `N`-th `ℝ`-derivative of `physicalSlice R f a t`. -/
theorem rescaledTorusDeriv_eq_physicalSlice {R : ℝ} (hR : R ≠ 0) (N : ℕ) (a : ι)
    (f : UnitAddTorus ι → E) (t : UnitAddTorus ι) (w : ℝ)
    (hs : ContDiff ℝ N (torusSlice f a t)) :
    rescaledTorusDeriv R N a f
        (Function.update t a ((w / (2 * Real.pi * R) : ℝ) : UnitAddCircle)) =
      (Complex.I ^ N) • iteratedDeriv N (physicalSlice R f a t) w := by
  have hc : (2 * Real.pi * R : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hR
  have hcomp : physicalSlice R f a t = fun v => torusSlice f a t ((1 / (2 * Real.pi * R)) * v) :=
    funext (physicalSlice_eq_torusSlice R f a t)
  rw [hcomp, congrFun (iteratedDeriv_comp_const_smul hs (1 / (2 * Real.pi * R))) w]
  simp only [rescaledTorusDeriv, torusPartial_update_coe, one_div]
  rw [show (2 * Real.pi * R)⁻¹ * w = w / (2 * Real.pi * R) by ring]
  rw [← algebraMap_smul ℂ ((2 * Real.pi * R)⁻¹ ^ N), ← smul_assoc, smul_eq_mul,
    Complex.coe_algebraMap]
  congr 1
  push_cast
  rw [div_eq_mul_inv, mul_pow]

theorem norm_rescaledTorusDeriv_eq_norm_physicalSlice {R : ℝ} (hR : R ≠ 0) (N : ℕ) (a : ι)
    (f : UnitAddTorus ι → E) (t : UnitAddTorus ι)
    (hs : ContDiff ℝ N (torusSlice f a t)) :
    ∃ w : ℝ, (Function.update t a ((w / (2 * Real.pi * R) : ℝ) : UnitAddCircle)) = t ∧
      ‖rescaledTorusDeriv R N a f t‖ = ‖iteratedDeriv N (physicalSlice R f a t) w‖ := by
  have hc : (2 * Real.pi * R : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hR
  let u₀ : ℝ := (AddCircle.equivIoc (1 : ℝ) 0 (t a)).1
  have hu₀ : (u₀ : UnitAddCircle) = t a :=
    AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (0 : ℝ))
  let w : ℝ := (2 * Real.pi * R) * u₀
  have hw_div : w / (2 * Real.pi * R) = u₀ := mul_div_cancel_left₀ u₀ hc
  have hupd : Function.update t a ((w / (2 * Real.pi * R) : ℝ) : UnitAddCircle) = t := by
    rw [hw_div, hu₀, Function.update_eq_self]
  refine ⟨w, hupd, ?_⟩
  conv_lhs => rw [← hupd]
  rw [rescaledTorusDeriv_eq_physicalSlice hR N a f t w hs, norm_smul, norm_pow,
    Complex.norm_I, one_pow, one_mul]

end SliceCalculus

section MultivariateIBP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Measure-preserving splitting of `UnitAddTorus ι` at coordinate `a : ι`. -/
private def torusSplitEquiv (a : ι) :
    UnitAddTorus ι ≃ᵐ UnitAddCircle × ({j : ι // j ≠ a} → UnitAddCircle) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => UnitAddCircle) (· = a)).trans
    ((MeasurableEquiv.piUnique (fun _ : {j : ι // j = a} => UnitAddCircle)).prodCongr
      (MeasurableEquiv.refl ({j : ι // j ≠ a} → UnitAddCircle)))

private lemma measurePreserving_torusSplitEquiv (a : ι) :
    MeasurePreserving (torusSplitEquiv a) volume volume := by
  unfold torusSplitEquiv
  have h1 := measurePreserving_piEquivPiSubtypeProd
    (fun _ : ι => (volume : Measure UnitAddCircle)) (· = a)
  have h2 : MeasurePreserving
      ((MeasurableEquiv.piUnique (fun _ : {j : ι // j = a} => UnitAddCircle)).prodCongr
        (MeasurableEquiv.refl ({j : ι // j ≠ a} → UnitAddCircle)))
      ((Measure.pi fun _ : {j : ι // j = a} => (volume : Measure UnitAddCircle)).prod
        (Measure.pi fun _ : {j : ι // j ≠ a} => (volume : Measure UnitAddCircle)))
      volume :=
    (measurePreserving_piUnique (fun _ : {j : ι // j = a} => (volume : Measure UnitAddCircle))).prod
      (MeasurePreserving.id (volume : Measure ({j : ι // j ≠ a} → UnitAddCircle)))
  have hfintype : Fintype.subtypeEq a = Subtype.fintype (fun x => x = a) :=
    Subsingleton.elim _ _
  rw [hfintype] at h2
  exact h1.trans h2

omit [Fintype ι] in
private lemma torusSplitEquiv_symm_eq_update (a : ι)
    (z : UnitAddCircle) (w : {j : ι // j ≠ a} → UnitAddCircle) :
    (torusSplitEquiv a).symm (z, w) =
      Function.update ((torusSplitEquiv a).symm (0, w)) a z := by
  funext j
  by_cases hja : j = a
  · subst hja
    simp [torusSplitEquiv, MeasurableEquiv.trans, MeasurableEquiv.prodCongr,
      MeasurableEquiv.piUnique, MeasurableEquiv.piEquivPiSubtypeProd,
      Equiv.piEquivPiSubtypeProd, Equiv.piUnique]
  · simp [torusSplitEquiv, MeasurableEquiv.trans, MeasurableEquiv.prodCongr,
      MeasurableEquiv.piUnique, MeasurableEquiv.piEquivPiSubtypeProd,
      Equiv.piEquivPiSubtypeProd, Equiv.piUnique, hja]

/-- **Multivariate repeated integration by parts for Fourier coefficients on `UnitAddTorus ι`.** -/
theorem mFourierCoeff_torusPartial [CompleteSpace E]
    (N : ℕ) (a : ι) (f : UnitAddTorus ι → E) (n : ι → ℤ)
    (hf : Integrable f) (hN : Integrable (torusPartial N a f))
    (hsmooth : ∀ t, ContDiff ℝ N (torusSlice f a t)) :
    ((2 * Real.pi * (n a : ℝ) : ℝ) : ℂ) ^ N • UnitAddTorus.mFourierCoeff f n =
      (-Complex.I) ^ N • UnitAddTorus.mFourierCoeff (torusPartial N a f) n := by
  have hprob := unitAddTorus_isProbabilityMeasure ι
  have hprob1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
    rw [unitAddCircle_volume_eq_haar]; infer_instance
  let mp := (measurePreserving_torusSplitEquiv (ι := ι) a).symm
  let F₀ : UnitAddTorus ι → E := fun t => UnitAddTorus.mFourier (-n) t • f t
  let F_N : UnitAddTorus ι → E := fun t => UnitAddTorus.mFourier (-n) t • torusPartial N a f t
  have hF₀_int : Integrable F₀ := by
    refine hf.bdd_smul 1 (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t => (norm_mFourier_apply (-n) t).le
  have hFN_int : Integrable F_N := by
    refine hN.bdd_smul 1 (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t => (norm_mFourier_apply (-n) t).le
  rw [mFourierCoeff_eq_volume_integral, mFourierCoeff_eq_volume_integral]
  change ((2 * Real.pi * (n a : ℝ) : ℝ) : ℂ) ^ N • (∫ t, F₀ t) =
    (-Complex.I) ^ N • (∫ t, F_N t)
  rw [← mp.integral_comp' F₀, ← mp.integral_comp' F_N]
  have hF₀_prod : Integrable (F₀ ∘ (torusSplitEquiv a).symm)
      ((volume : Measure UnitAddCircle).prod
        (volume : Measure ({j : ι // j ≠ a} → UnitAddCircle))) :=
    (mp.integrable_comp_emb (torusSplitEquiv a).symm.measurableEmbedding).mpr hF₀_int
  have hFN_prod : Integrable (F_N ∘ (torusSplitEquiv a).symm)
      ((volume : Measure UnitAddCircle).prod
        (volume : Measure ({j : ι // j ≠ a} → UnitAddCircle))) :=
    (mp.integrable_comp_emb (torusSplitEquiv a).symm.measurableEmbedding).mpr hFN_int
  change ((2 * Real.pi * (n a : ℝ) : ℝ) : ℂ) ^ N •
      (∫ x, (F₀ ∘ (torusSplitEquiv a).symm) x ∂(volume.prod volume)) =
    (-Complex.I) ^ N •
      (∫ x, (F_N ∘ (torusSplitEquiv a).symm) x ∂(volume.prod volume))
  rw [MeasureTheory.integral_prod_symm _ hF₀_prod, MeasureTheory.integral_prod_symm _ hFN_prod,
    ← integral_smul, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  let t₀ : UnitAddTorus ι := (torusSplitEquiv a).symm (0, w)
  let c : ℂ := ∏ j ∈ Finset.univ.erase a, fourier (-n j) (t₀ j)
  have hmF : ∀ z : UnitAddCircle,
      (UnitAddTorus.mFourier (-n) (Function.update t₀ a z) : ℂ) = c * fourier (-n a) z := by
    intro z
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    rw [Function.update_self, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hja : j ≠ a := (Finset.mem_erase.mp hj).1
    rw [Function.update_of_ne hja]
  have hslice₀ : (∫ z : UnitAddCircle, (F₀ ∘ (torusSplitEquiv a).symm) (z, w)) =
      c • (∫ u in (0 : ℝ)..1, (fourier (-n a) (u : UnitAddCircle) : ℂ) • torusSlice f a t₀ u) := by
    have hcongr : (fun z : UnitAddCircle => (F₀ ∘ (torusSplitEquiv a).symm) (z, w)) =
        fun z : UnitAddCircle => c • ((fourier (-n a) z : ℂ) • f (Function.update t₀ a z)) := by
      funext z
      dsimp only [Function.comp_apply, F₀]
      rw [torusSplitEquiv_symm_eq_update, hmF z, mul_smul]
    rw [hcongr, integral_smul, ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0
      (fun z : UnitAddCircle => (fourier (-n a) z : ℂ) • f (Function.update t₀ a z)), zero_add]
    rfl
  have hsliceN : (∫ z : UnitAddCircle, (F_N ∘ (torusSplitEquiv a).symm) (z, w)) =
      c • (∫ u in (0 : ℝ)..1, (fourier (-n a) (u : UnitAddCircle) : ℂ) •
        iteratedDeriv N (torusSlice f a t₀) u) := by
    have hcongr : (fun z : UnitAddCircle => (F_N ∘ (torusSplitEquiv a).symm) (z, w)) =
        fun z : UnitAddCircle =>
          c • ((fourier (-n a) z : ℂ) • torusPartial N a f (Function.update t₀ a z)) := by
      funext z
      dsimp only [Function.comp_apply, F_N]
      rw [torusSplitEquiv_symm_eq_update, hmF z, mul_smul]
    rw [hcongr, integral_smul, ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0
      (fun z : UnitAddCircle => (fourier (-n a) z : ℂ) •
        torusPartial N a f (Function.update t₀ a z)), zero_add]
    congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    exact congrArg ((fourier (-n a) (u : UnitAddCircle) : ℂ) • ·)
      (torusPartial_update_coe N a f t₀ u)
  dsimp only
  rw [hslice₀, hsliceN, smul_comm _ c, smul_comm _ c]
  congr 1
  exact one_periodic_intervalIntegral_fourier_iteratedDeriv N (hsmooth t₀)
    (torusSlice_periodic f a t₀) (n a)

/-- Rescaled lattice displacement identity: multiplying `mFourierCoeff f (y - x)` by
`((x_a - y_a) / R)^N` gives the `(y - x)`-th Fourier coefficient of `(i ∂_{q_a})^N f`. -/
theorem rescaled_disp_mFourierCoeff [CompleteSpace E]
    {R : ℝ} (hR : R ≠ 0) (N : ℕ) (a : ι) (f : UnitAddTorus ι → E) (x y : ι → ℤ)
    (hf : Integrable f) (hN : Integrable (torusPartial N a f))
    (hsmooth : ∀ t, ContDiff ℝ N (torusSlice f a t)) :
    ((((x a - y a : ℤ) : ℝ) / R : ℝ) : ℂ) ^ N • UnitAddTorus.mFourierCoeff f (y - x) =
      UnitAddTorus.mFourierCoeff (rescaledTorusDeriv R N a f) (y - x) := by
  have hpull : UnitAddTorus.mFourierCoeff (rescaledTorusDeriv R N a f) (y - x) =
      (Complex.I / (2 * (Real.pi : ℂ) * (R : ℂ))) ^ N •
        UnitAddTorus.mFourierCoeff (torusPartial N a f) (y - x) := by
    simp only [mFourierCoeff_eq_volume_integral, rescaledTorusDeriv]
    simp_rw [smul_comm (UnitAddTorus.mFourier (-(y - x)) _)
      ((Complex.I / (2 * (Real.pi : ℂ) * (R : ℂ))) ^ N)]
    exact integral_smul _ _
  rw [hpull]
  have hibp := mFourierCoeff_torusPartial N a f (y - x) hf hN hsmooth
  have hmul := congrArg ((1 / (2 * (Real.pi : ℂ) * (R : ℂ))) ^ N • ·) hibp
  rw [smul_smul, smul_smul, ← mul_pow, ← mul_pow] at hmul
  have hleft : (1 / (2 * (Real.pi : ℂ) * (R : ℂ))) *
      ((2 * Real.pi * (((y - x) a : ℤ) : ℝ) : ℝ) : ℂ) =
      -((((x a - y a : ℤ) : ℝ) / R : ℝ) : ℂ) := by
    have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [Pi.sub_apply]
    push_cast
    field_simp
    ring
  have hright : (1 / (2 * (Real.pi : ℂ) * (R : ℂ))) * (-Complex.I) =
      -(Complex.I / (2 * (Real.pi : ℂ) * (R : ℂ))) := by
    ring
  rw [hleft, hright,
    neg_pow ((((x a - y a : ℤ) : ℝ) / R : ℝ) : ℂ) N,
    neg_pow (Complex.I / (2 * (Real.pi : ℂ) * (R : ℂ))) N,
    mul_smul, mul_smul] at hmul
  have hsign : ((-1 : ℂ) ^ N) ≠ 0 := pow_ne_zero N (by norm_num)
  have hcancel := congrArg (((-1 : ℂ) ^ N)⁻¹ • ·) hmul
  rwa [inv_smul_smul₀ hsign, inv_smul_smul₀ hsign] at hcancel

end MultivariateIBP

end TorusSlicesAndIBP

section RescaledDistancesAndDecay

/-- Rescaled Euclidean distance `|x - y| / R` between lattice sites in `ℤ^d`. -/
def rescaledDist {d : Dim} (R : ℝ) (x y : Lattice d) : ℝ :=
  Real.sqrt (∑ a : Fin d.toNat, ((x a - y a : ℤ) : ℝ) ^ 2) / R

/-- Rescaled `ℓ^∞` distance `max_a |x_a - y_a| / R` between lattice sites in `ℤ^d`. -/
def rescaledMaxDist {d : Dim} (R : ℝ) (x y : Lattice d) : ℝ :=
  haveI : NeZero d.toNat := ⟨by cases d <;> decide⟩
  (Finset.univ.sup' Finset.univ_nonempty fun a =>
    |((x a - y a : ℤ) : ℝ)|) / R

/-- Rescaled distance `dist(A, A')` between subsets of `ℤ^d` (zero if either set is empty). -/
def rescaledSetDist {d : Dim} (R : ℝ) (A A' : Set (Lattice d)) : ℝ :=
  sInf ((fun p : Lattice d × Lattice d => rescaledDist R p.1 p.2) '' (A ×ˢ A'))

lemma fin_d_nonempty (d : Dim) : (Finset.univ : Finset (Fin d.toNat)).Nonempty := by
  have : NeZero d.toNat := ⟨by cases d <;> decide⟩
  exact Finset.univ_nonempty

lemma rescaledDist_nonneg {d : Dim} {R : ℝ} (hR : 0 < R) (x y : Lattice d) :
    0 ≤ rescaledDist R x y := by
  unfold rescaledDist
  positivity

lemma rescaledDist_symm {d : Dim} (R : ℝ) (x y : Lattice d) :
    rescaledDist R x y = rescaledDist R y x := by
  unfold rescaledDist
  congr 2
  refine Finset.sum_congr rfl fun a _ => ?_
  push_cast
  ring

lemma rescaledSetDist_nonneg {d : Dim} {R : ℝ} (hR : 0 < R) (A A' : Set (Lattice d)) :
    0 ≤ rescaledSetDist R A A' := by
  unfold rescaledSetDist
  by_cases hne : ((fun p : Lattice d × Lattice d => rescaledDist R p.1 p.2) '' (A ×ˢ A')).Nonempty
  · exact Real.sInf_nonneg fun r hr => by
      rcases hr with ⟨p, -, rfl⟩
      exact rescaledDist_nonneg hR p.1 p.2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

lemma rescaledSetDist_le {d : Dim} {R : ℝ} (hR : 0 < R) {A A' : Set (Lattice d)}
    {x y : Lattice d} (hx : x ∈ A) (hy : y ∈ A') :
    rescaledSetDist R A A' ≤ rescaledDist R x y := by
  unfold rescaledSetDist
  have hbdd : BddBelow ((fun p : Lattice d × Lattice d => rescaledDist R p.1 p.2) '' (A ×ˢ A')) := by
    refine ⟨0, fun r hr => ?_⟩
    rcases hr with ⟨p, -, rfl⟩
    exact rescaledDist_nonneg hR p.1 p.2
  exact csInf_le hbdd ⟨(x, y), ⟨hx, hy⟩, rfl⟩

lemma exists_coord_rescaledDist_le {d : Dim} {R : ℝ} (hR : 0 < R) (x y : Lattice d) :
    ∃ a : Fin d.toNat,
      rescaledDist R x y ≤ Real.sqrt d.toReal * (|((x a - y a : ℤ) : ℝ)| / R) := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ
    (fun b : Fin d.toNat => |((x b - y b : ℤ) : ℝ)|) (fin_d_nonempty d)
  refine ⟨a, ?_⟩
  unfold rescaledDist
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hR.le
  have hsum : ∑ b : Fin d.toNat, ((x b - y b : ℤ) : ℝ) ^ 2 ≤
      d.toReal * |((x a - y a : ℤ) : ℝ)| ^ 2 := by
    calc ∑ b : Fin d.toNat, ((x b - y b : ℤ) : ℝ) ^ 2
        ≤ ∑ _b : Fin d.toNat, |((x a - y a : ℤ) : ℝ)| ^ 2 := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [← sq_abs (((x b - y b : ℤ) : ℝ))]
          exact pow_le_pow_left₀ (abs_nonneg _) (ha b (Finset.mem_univ b)) 2
      _ = d.toReal * |((x a - y a : ℤ) : ℝ)| ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          cases d <;> norm_num [Dim.toReal, Dim.toNat]
  have hd : 0 ≤ d.toReal := by cases d <;> norm_num [Dim.toReal]
  calc Real.sqrt (∑ b : Fin d.toNat, ((x b - y b : ℤ) : ℝ) ^ 2)
      ≤ Real.sqrt (d.toReal * |((x a - y a : ℤ) : ℝ)| ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d.toReal * |((x a - y a : ℤ) : ℝ)| := by
        rw [Real.sqrt_mul hd, Real.sqrt_sq (abs_nonneg _)]

lemma one_add_pow_le_two_pow_mul {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    (1 + r) ^ N ≤ (2 : ℝ) ^ N * (1 + r ^ N) := by
  rcases le_total r 1 with h | h
  · calc (1 + r) ^ N ≤ (2 : ℝ) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      _ ≤ (2 : ℝ) ^ N * (1 + r ^ N) :=
        le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hr N])
  · calc (1 + r) ^ N ≤ (2 * r) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      _ = (2 : ℝ) ^ N * r ^ N := mul_pow 2 r N
      _ ≤ (2 : ℝ) ^ N * (1 + r ^ N) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Reusable Fourier tail bound from `L¹` bounds on `f` and `(i ∂_{q_a})^N f`. -/
theorem norm_mFourierCoeff_decay_of_L1 {d : Dim}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {R : ℝ} (hR : 0 < R) (N : ℕ) (f : HubbardTexture.TorMom d.toNat → E)
    {I₀ I_N : ℝ} (_hI₀ : 0 ≤ I₀) (_hIN : 0 ≤ I_N)
    (hf : Integrable f) (hN : ∀ a, Integrable (torusPartial N a f))
    (hsmooth : ∀ a t, ContDiff ℝ N (torusSlice f a t))
    (hb₀ : ∫ t, ‖f t‖ ≤ I₀)
    (hbN : ∀ a, ∫ t, ‖rescaledTorusDeriv R N a f t‖ ≤ I_N)
    (x y : Lattice d) :
    ‖UnitAddTorus.mFourierCoeff f (y - x)‖ ≤
      (2 : ℝ) ^ N * (I₀ + Real.sqrt d.toReal ^ N * I_N) *
        (1 + rescaledDist R x y) ^ (-(N : ℝ)) := by
  have hr : 0 ≤ rescaledDist R x y := rescaledDist_nonneg hR x y
  have h1r : 0 < 1 + rescaledDist R x y := by linarith
  rw [Real.rpow_neg h1r.le, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos h1r N)]
  have h0 : ‖UnitAddTorus.mFourierCoeff f (y - x)‖ ≤ I₀ :=
    (norm_mFourierCoeff_le_integral_norm f (y - x)).trans hb₀
  obtain ⟨a, ha⟩ := exists_coord_rescaledDist_le hR x y
  have hdisp := congrArg (‖·‖)
    (rescaled_disp_mFourierCoeff hR.ne' N a f x y hf (hN a) (hsmooth a))
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos hR] at hdisp
  have hNa : (|((x a - y a : ℤ) : ℝ)| / R) ^ N * ‖UnitAddTorus.mFourierCoeff f (y - x)‖ ≤ I_N := by
    rw [hdisp]
    exact (norm_mFourierCoeff_le_integral_norm _ _).trans (hbN a)
  have hd : 0 ≤ Real.sqrt d.toReal := Real.sqrt_nonneg _
  have hdistN : rescaledDist R x y ^ N * ‖UnitAddTorus.mFourierCoeff f (y - x)‖ ≤
      Real.sqrt d.toReal ^ N * I_N := by
    calc rescaledDist R x y ^ N * ‖UnitAddTorus.mFourierCoeff f (y - x)‖
        ≤ (Real.sqrt d.toReal * (|((x a - y a : ℤ) : ℝ)| / R)) ^ N *
            ‖UnitAddTorus.mFourierCoeff f (y - x)‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr ha N) (norm_nonneg _)
      _ = Real.sqrt d.toReal ^ N *
            ((|((x a - y a : ℤ) : ℝ)| / R) ^ N * ‖UnitAddTorus.mFourierCoeff f (y - x)‖) := by
          rw [mul_pow, mul_assoc]
      _ ≤ Real.sqrt d.toReal ^ N * I_N :=
          mul_le_mul_of_nonneg_left hNa (pow_nonneg hd N)
  calc ‖UnitAddTorus.mFourierCoeff f (y - x)‖ * (1 + rescaledDist R x y) ^ N
      ≤ ‖UnitAddTorus.mFourierCoeff f (y - x)‖ * ((2 : ℝ) ^ N * (1 + rescaledDist R x y ^ N)) :=
        mul_le_mul_of_nonneg_left (one_add_pow_le_two_pow_mul hr N) (norm_nonneg _)
    _ = (2 : ℝ) ^ N * (‖UnitAddTorus.mFourierCoeff f (y - x)‖ +
          rescaledDist R x y ^ N * ‖UnitAddTorus.mFourierCoeff f (y - x)‖) := by ring
    _ ≤ (2 : ℝ) ^ N * (I₀ + Real.sqrt d.toReal ^ N * I_N) :=
        mul_le_mul_of_nonneg_left (add_le_add h0 hdistN) (by positivity)

/-- Measure of the physical momentum ball `{t ∈ TorMom D : R² |2π t|² ≤ B²}` on the unit torus.
Since each coordinate satisfies `dist(t_j, 0) ≤ B / (2π R)`, the torus measure is at most
`(B / (π R))^D`. -/
lemma volume_torMomNormSq_ball_le {D : ℕ} {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B) :
    (volume : Measure (HubbardTexture.TorMom D)).real
        {t | R ^ 2 * HubbardFerro.torMomNormSq t ≤ B ^ 2} ≤
      (B / (Real.pi * R)) ^ D := by
  let r : ℝ := B / (2 * Real.pi * R)
  have hr : 0 ≤ r := by unfold r; positivity
  let S₁ : Set UnitAddCircle := Metric.closedBall (0 : UnitAddCircle) r
  have hsub : {t : HubbardTexture.TorMom D | R ^ 2 * HubbardFerro.torMomNormSq t ≤ B ^ 2} ⊆
      Set.univ.pi fun _ : Fin D => S₁ := by
    intro t ht j _
    change dist (t j) 0 ≤ r
    have hj : (2 * Real.pi * dist (t j) (0 : UnitAddCircle)) ^ 2 ≤
        HubbardFerro.torMomNormSq t := by
      unfold HubbardFerro.torMomNormSq
      exact Finset.single_le_sum
        (f := fun k : Fin D => (2 * Real.pi * dist (t k) (0 : UnitAddCircle)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have hmul : (R * (2 * Real.pi * dist (t j) (0 : UnitAddCircle))) ^ 2 ≤ B ^ 2 := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left hj (sq_nonneg R)).trans ht
    have habs := abs_le_of_sq_le_sq' hmul hB
    have hpos : 0 < 2 * Real.pi * R := by positivity
    rw [le_div_iff₀ hpos]
    linarith [habs.2]
  have hvol₁ : (volume : Measure UnitAddCircle).real S₁ ≤ B / (Real.pi * R) := by
    by_cases hbig : (1 : ℝ) ≤ B / (Real.pi * R)
    · have hprob1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
        rw [unitAddCircle_volume_eq_haar]; infer_instance
      have hle1 : (volume : Measure UnitAddCircle).real S₁ ≤ 1 := by
        calc (volume : Measure UnitAddCircle).real S₁
            ≤ (volume : Measure UnitAddCircle).real Set.univ :=
              MeasureTheory.measureReal_mono (Set.subset_univ _)
          _ = 1 := probReal_univ
      exact hle1.trans hbig
    · push Not at hbig
      have h2r : r + r = B / (Real.pi * R) := by
        unfold r
        ring
      have hr_half : r < 1 / 2 := by linarith
      let mp1 := AddCircle.measurePreserving_mk (1 : ℝ) (-1 / 2 : ℝ)
      have hpre : Set.Icc (-r) r =
          (Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)) ∩ (fun u : ℝ => (u : UnitAddCircle)) ⁻¹' S₁ := by
        ext u
        constructor
        · intro hu
          refine ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
          change dist (u : UnitAddCircle) 0 ≤ r
          rw [dist_zero_right]
          have hnorm : ‖(u : UnitAddCircle)‖ = |u| := by
            refine (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr ?_
            rw [abs_one]
            exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
          rw [hnorm]
          exact abs_le.mpr hu
        · rintro ⟨huI, huS⟩
          change dist (u : UnitAddCircle) 0 ≤ r at huS
          rw [dist_zero_right] at huS
          have hnorm : ‖(u : UnitAddCircle)‖ = |u| := by
            refine (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr ?_
            rw [abs_one]
            exact abs_le.mpr ⟨by linarith [huI.1], by linarith [huI.2]⟩
          rw [hnorm] at huS
          exact abs_le.mp huS
      have hmeasS₁ : MeasurableSet S₁ := Metric.isClosed_closedBall.measurableSet
      have heq_m : volume S₁ = volume (Set.Icc (-r) r) := by
        rw [← mp1.measure_preimage hmeasS₁.nullMeasurableSet,
          Measure.restrict_apply' measurableSet_Ioc, Set.inter_comm, ← hpre]
      simp only [Measure.real, heq_m, Real.volume_Icc, sub_neg_eq_add]
      rw [ENNReal.toReal_ofReal (by linarith), h2r]
  calc (volume : Measure (HubbardTexture.TorMom D)).real
          {t | R ^ 2 * HubbardFerro.torMomNormSq t ≤ B ^ 2}
      ≤ (volume : Measure (HubbardTexture.TorMom D)).real (Set.univ.pi fun _ : Fin D => S₁) :=
        MeasureTheory.measureReal_mono hsub
    _ = ((volume : Measure UnitAddCircle).real S₁) ^ D := by
        change (Measure.pi fun _ : Fin D => (volume : Measure UnitAddCircle)).real
          (Set.univ.pi fun _ : Fin D => S₁) = _
        simp [Measure.real, Measure.pi_pi]
    _ ≤ (B / (Real.pi * R)) ^ D :=
        pow_le_pow_left₀ MeasureTheory.measureReal_nonneg hvol₁ D

/-- Reusable compact-physical-support Fourier tail bound: if `f` vanishes outside the physical
momentum ball `{R² |2π t|² ≤ B²}` and `‖(i ∂_{q_a})^k f‖ ≤ M` for `k ∈ {0, N}`, then
`R^d ‖mFourierCoeff f (y - x)‖ ≤ C_{d,N}(B, M) (1 + |x - y|/R)^{-N}`. -/
theorem compact_support_mFourierCoeff_decay {d : Dim}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {R B M₀ M_N : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hM₀ : 0 ≤ M₀) (hMN : 0 ≤ M_N)
    (N : ℕ) (f : HubbardTexture.TorMom d.toNat → E)
    (hf : Integrable f) (hN : ∀ a, Integrable (torusPartial N a f))
    (hsmooth : ∀ a t, ContDiff ℝ N (torusSlice f a t))
    (hsupp₀ : ∀ t, B ^ 2 < R ^ 2 * HubbardFerro.torMomNormSq t → f t = 0)
    (hsuppN : ∀ a t, B ^ 2 < R ^ 2 * HubbardFerro.torMomNormSq t →
      rescaledTorusDeriv R N a f t = 0)
    (hb₀ : ∀ t, ‖f t‖ ≤ M₀)
    (hbN : ∀ a t, ‖rescaledTorusDeriv R N a f t‖ ≤ M_N)
    (x y : Lattice d) :
    R ^ d.toNat * ‖UnitAddTorus.mFourierCoeff f (y - x)‖ ≤
      ((2 : ℝ) ^ N * (B / Real.pi) ^ d.toNat *
        (M₀ + Real.sqrt d.toReal ^ N * M_N)) *
        (1 + rescaledDist R x y) ^ (-(N : ℝ)) := by
  have hprob := unitAddTorus_isProbabilityMeasure (Fin d.toNat)
  let S : Set (HubbardTexture.TorMom d.toNat) :=
    {t | R ^ 2 * HubbardFerro.torMomNormSq t ≤ B ^ 2}
  have hS_meas : MeasurableSet S := by
    refine (isClosed_le ?_ continuous_const).measurableSet
    refine continuous_const.mul <| continuous_finsetSum _ fun j _ => ?_
    exact (continuous_const.mul ((continuous_apply j).dist continuous_const)).pow 2
  have hL1 : ∀ (g : HubbardTexture.TorMom d.toNat → E) (M : ℝ),
      0 ≤ M → Integrable g → (∀ t, B ^ 2 < R ^ 2 * HubbardFerro.torMomNormSq t → g t = 0) →
      (∀ t, ‖g t‖ ≤ M) →
      ∫ t, ‖g t‖ ≤ M * (B / (Real.pi * R)) ^ d.toNat := by
    intro g M hM hg hgs hgb
    have hle : ∀ t, ‖g t‖ ≤ S.indicator (fun _ => M) t := by
      intro t
      by_cases ht : t ∈ S
      · rw [Set.indicator_of_mem ht]
        exact hgb t
      · rw [Set.indicator_of_notMem ht, hgs t (not_le.mp ht), norm_zero]
    calc ∫ t, ‖g t‖
        ≤ ∫ t, S.indicator (fun _ => M) t :=
          integral_mono hg.norm ((integrable_const M).indicator hS_meas) hle
      _ = M * (volume : Measure (HubbardTexture.TorMom d.toNat)).real S := by
          rw [integral_indicator hS_meas, MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ M * (B / (Real.pi * R)) ^ d.toNat :=
          mul_le_mul_of_nonneg_left (volume_torMomNormSq_ball_le hR hB) hM
  have hI₀ := hL1 f M₀ hM₀ hf hsupp₀ hb₀
  have hIN : ∀ a, ∫ t, ‖rescaledTorusDeriv R N a f t‖ ≤ M_N * (B / (Real.pi * R)) ^ d.toNat := by
    intro a
    have hNa_int : Integrable (rescaledTorusDeriv R N a f) := (hN a).smul _
    exact hL1 _ M_N hMN hNa_int (hsuppN a) (hbN a)
  have hdecay := norm_mFourierCoeff_decay_of_L1 hR N f
    (by positivity : 0 ≤ M₀ * (B / (Real.pi * R)) ^ d.toNat)
    (by positivity : 0 ≤ M_N * (B / (Real.pi * R)) ^ d.toNat)
    hf hN hsmooth hI₀ hIN x y
  have hmul := mul_le_mul_of_nonneg_left hdecay (pow_nonneg hR.le d.toNat)
  refine hmul.trans (le_of_eq ?_)
  have hpow : R ^ d.toNat * (B / (Real.pi * R)) ^ d.toNat = (B / Real.pi) ^ d.toNat := by
    rw [← mul_pow]
    congr 1
    field_simp
  calc R ^ d.toNat * ((2 : ℝ) ^ N *
        (M₀ * (B / (Real.pi * R)) ^ d.toNat +
          Real.sqrt d.toReal ^ N * (M_N * (B / (Real.pi * R)) ^ d.toNat)) *
        (1 + rescaledDist R x y) ^ (-(N : ℝ)))
      = (2 : ℝ) ^ N * (R ^ d.toNat * (B / (Real.pi * R)) ^ d.toNat) *
          (M₀ + Real.sqrt d.toReal ^ N * M_N) *
          (1 + rescaledDist R x y) ^ (-(N : ℝ)) := by ring
    _ = _ := by rw [hpow]

end RescaledDistancesAndDecay

end WeakExchange.Tails
