-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CellBudgetCells
public import WeakExchange.Surface
import Mathlib

/-!
# Pointwise nonnegative lattice defect and `Cells` bridge lemmas

1. Constructs the pointwise nonnegative local defect `localDefect d R μ n s Ω χ Γ x` on the
   infinite lattice `Lattice d = Fin d.toNat → ℤ` (equation (4.1)) and proves:
   - `0 ≤ localDefect d R μ n s Ω χ Γ x` and `localOscillation d R Ω χ x ≤ localDefect ... x`
     for admissible `0 ≤ Γ ≤ P`,
   - `Summable (localDefect d R μ n s Ω χ Γ)` and
     `(∑' x, localDefect d R μ n s Ω χ Γ x) / R ^ d.toNat = integratedDefect d R μ n s Ω χ Γ`.
2. Connects the shifted periodic cell structure `Cells d L R w` (`K.origins`, `K.box`, `K.large`,
   `K.inside`, `K.badCharge`, `K.emptyVolume`, `K.charge`, `enlarged`) of `WeakExchange.Surface`
   with `threeCube` and cell-by-cell density and empty-cell bounds.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardTexture (TorMom)
open scoped BigOperators Matrix ComplexConjugate ComplexOrder Classical

/-! ### Pointwise nonnegative local defect on `Lattice d` -/

private lemma torMom_volume_eq_haar {D : ℕ} :
    (volume : Measure (TorMom D)) =
      Measure.pi (fun _ : Fin D => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  change Measure.pi (fun _ : Fin D => (volume : Measure UnitAddCircle)) = _
  rw [hvol]

/-- Position-space kernel `(f^(1/2))^(z) = ∫ e^(-i p·z) √(f(p)) dp` on `ℤ^D`. -/
def spectralKernel {D : ℕ} (f : TorMom D → ℝ) (z : Fin D → ℤ) : ℂ :=
  ∫ p : TorMom D, (UnitAddTorus.mFourier (-z) p : ℂ) * ((Real.sqrt (f p) : ℝ) : ℂ)

/-- Pointwise diagonal `<x| f^(1/2) A f^(1/2) |x>` summed over spin `s : Fin 2`. -/
def localMomTrace {D : ℕ} (f : TorMom D → ℝ) (Ω : Finset (Fin D → ℤ))
    (A : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) (x : Fin D → ℤ) : ℝ :=
  ∑ s : Fin 2,
    (∑ y₁ : ↥Ω, ∑ y₂ : ↥Ω,
      star (spectralKernel f (x - y₁.1)) * A (y₁, s) (y₂, s) *
        spectralKernel f (x - y₂.1)).re

lemma localMomTrace_nonneg {D : ℕ} (f : TorMom D → ℝ) (Ω : Finset (Fin D → ℤ))
    {A : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ} (hA : A.PosSemidef) (x : Fin D → ℤ) :
    0 ≤ localMomTrace f Ω A x := by
  unfold localMomTrace
  refine Finset.sum_nonneg fun s _ => ?_
  let w : ↥Ω × Fin 2 → ℂ := fun p => if p.2 = s then spectralKernel f (x - p.1.1) else 0
  have hnn := hA.re_dotProduct_nonneg w
  rw [RCLike.re_to_complex] at hnn
  have heq : star w ⬝ᵥ A *ᵥ w =
      ∑ y₁ : ↥Ω, ∑ y₂ : ↥Ω,
        star (spectralKernel f (x - y₁.1)) * A (y₁, s) (y₂, s) *
          spectralKernel f (x - y₂.1) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := (Finset.univ : Finset ↥Ω))]
    rw [Finset.sum_eq_single s]
    · refine Finset.sum_congr rfl fun y₁ _ => ?_
      simp only [w, Pi.star_apply, ↓reduceIte]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      rw [Finset.sum_eq_single s]
      · simp [mul_assoc]
      · intro s' _ hs'; simp [hs']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro s' _ hs'
      refine Finset.sum_eq_zero fun y₁ _ => ?_
      simp [w, hs']
    · intro h; exact (h (Finset.mem_univ _)).elim
  rwa [heq] at hnn

section HaarParseval

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private lemma hasSum_spectralKernel_prod {D : ℕ} {f : TorMom D → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ p, 0 ≤ f p) (y₁ y₂ : Fin D → ℤ) :
    HasSum (fun x : Fin D → ℤ =>
      star (spectralKernel f (x - y₁)) * spectralKernel f (x - y₂))
      (∫ p : TorMom D,
        (UnitAddTorus.mFourier (y₂ - y₁) p : ℂ) * ((f p : ℝ) : ℂ) ∂
        (Measure.pi fun _ : Fin D => (AddCircle.haarAddCircle : Measure UnitAddCircle))) := by
  let g (y : Fin D → ℤ) : C(UnitAddTorus (Fin D), ℂ) :=
    ⟨fun p => (UnitAddTorus.mFourier y p : ℂ) * ((Real.sqrt (f p) : ℝ) : ℂ),
      (UnitAddTorus.mFourier y).continuous.mul
        (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hf_cont))⟩
  have hcoeff : ∀ (y x : Fin D → ℤ),
      UnitAddTorus.mFourierCoeff ((g y).toLp 2 volume ℂ) x = spectralKernel f (x - y) := by
    intro y x
    rw [UnitAddTorus.mFourierCoeff_toLp]
    unfold UnitAddTorus.mFourierCoeff spectralKernel
    rw [torMom_volume_eq_haar]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    have hsub : -(x - y) = -x + y := by abel
    simp only [g, ContinuousMap.coe_mk, smul_eq_mul, hsub, UnitAddTorus.mFourier_add, mul_assoc]
  have hp := UnitAddTorus.hasSum_prod_mFourierCoeff
    ((g y₁).toLp 2 volume ℂ) ((g y₂).toLp 2 volume ℂ)
  simp_rw [hcoeff] at hp
  have hrhs : (∫ t : UnitAddTorus (Fin D),
      conj (((g y₁).toLp 2 volume ℂ) t) * (((g y₂).toLp 2 volume ℂ) t)) =
      ∫ p : TorMom D,
        (UnitAddTorus.mFourier (y₂ - y₁) p : ℂ) * ((f p : ℝ) : ℂ) ∂
        (Measure.pi fun _ : Fin D => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
    have hc1 := ContinuousMap.coeFn_toLp (p := 2)
      (μ := (volume : Measure (UnitAddTorus (Fin D)))) (𝕜 := ℂ) (g y₁)
    have hc2 := ContinuousMap.coeFn_toLp (p := 2)
      (μ := (volume : Measure (UnitAddTorus (Fin D)))) (𝕜 := ℂ) (g y₂)
    refine integral_congr_ae ?_
    filter_upwards [hc1, hc2] with p hp1 hp2
    rw [hp1, hp2]
    simp only [g, ContinuousMap.coe_mk, map_mul, Complex.conj_ofReal,
      ← UnitAddTorus.mFourier_neg]
    have hmul_f : ((Real.sqrt (f p) : ℝ) : ℂ) * ((Real.sqrt (f p) : ℝ) : ℂ) =
        ((f p : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hf_nn p)]
    have hsub : y₂ - y₁ = -y₁ + y₂ := by abel
    rw [hsub, UnitAddTorus.mFourier_add]
    calc ((UnitAddTorus.mFourier (-y₁) p : ℂ) * ((Real.sqrt (f p) : ℝ) : ℂ)) *
          ((UnitAddTorus.mFourier y₂ p : ℂ) * ((Real.sqrt (f p) : ℝ) : ℂ))
        = ((UnitAddTorus.mFourier (-y₁) p : ℂ) * (UnitAddTorus.mFourier y₂ p : ℂ)) *
          (((Real.sqrt (f p) : ℝ) : ℂ) * ((Real.sqrt (f p) : ℝ) : ℂ)) := by ring
      _ = ((UnitAddTorus.mFourier (-y₁) p : ℂ) * (UnitAddTorus.mFourier y₂ p : ℂ)) *
          ((f p : ℝ) : ℂ) := by rw [hmul_f]
  rw [← hrhs]
  simpa only [RCLike.star_def] using hp

end HaarParseval

theorem hasSum_localMomTrace {D : ℕ} {f : TorMom D → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ p, 0 ≤ f p) (Ω : Finset (Fin D → ℤ))
    (A : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    HasSum (localMomTrace f Ω A) (momTrace f Ω A) := by
  have : IsProbabilityMeasure (volume : Measure (TorMom D)) := by
    rw [torMom_volume_eq_haar]; infer_instance
  have hterm : ∀ (s : Fin 2) (y₁ y₂ : ↥Ω),
      HasSum (fun x : Fin D → ℤ =>
        (star (spectralKernel f (x - y₁.1)) * A (y₁, s) (y₂, s) *
          spectralKernel f (x - y₂.1)).re)
        (∫ p : TorMom D, f p *
          ((UnitAddTorus.mFourier (y₂.1 - y₁.1) p : ℂ) * A (y₁, s) (y₂, s)).re) := by
    intro s y₁ y₂
    have hp := (hasSum_spectralKernel_prod hf_cont hf_nn y₁.1 y₂.1).mul_left (A (y₁, s) (y₂, s))
    rw [← torMom_volume_eq_haar] at hp
    have hp' : HasSum (fun x : Fin D → ℤ =>
        star (spectralKernel f (x - y₁.1)) * A (y₁, s) (y₂, s) *
          spectralKernel f (x - y₂.1))
        (A (y₁, s) (y₂, s) * ∫ p : TorMom D,
          (UnitAddTorus.mFourier (y₂.1 - y₁.1) p : ℂ) * ((f p : ℝ) : ℂ)) :=
      hp.congr_fun fun x => by ring
    have hre := RCLike.hasSum_re ℂ hp'
    simp only [RCLike.re_to_complex] at hre
    have hint_c : Integrable (fun p : TorMom D =>
        A (y₁, s) (y₂, s) * ((UnitAddTorus.mFourier (y₂.1 - y₁.1) p : ℂ) * ((f p : ℝ) : ℂ))) :=
      (continuous_const.mul ((UnitAddTorus.mFourier (y₂.1 - y₁.1)).continuous.mul
        (Complex.continuous_ofReal.comp hf_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hrhs_eq : (A (y₁, s) (y₂, s) * ∫ p : TorMom D,
        (UnitAddTorus.mFourier (y₂.1 - y₁.1) p : ℂ) * ((f p : ℝ) : ℂ)).re =
        ∫ p : TorMom D, f p *
          ((UnitAddTorus.mFourier (y₂.1 - y₁.1) p : ℂ) * A (y₁, s) (y₂, s)).re := by
      rw [← integral_const_mul, ← RCLike.re_to_complex, ← integral_re hint_c]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp only [RCLike.re_to_complex]
      have hcomm : A (y₁, s) (y₂, s) *
          ((UnitAddTorus.mFourier (y₂.1 - y₁.1) p : ℂ) * ((f p : ℝ) : ℂ)) =
          ((f p : ℝ) : ℂ) * ((UnitAddTorus.mFourier (y₂.1 - y₁.1) p : ℂ) * A (y₁, s) (y₂, s)) := by
        ring
      rw [hcomm, Complex.re_ofReal_mul]
    rwa [hrhs_eq] at hre
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin 2))) fun s _ =>
    hasSum_sum (s := (Finset.univ : Finset ↥Ω)) fun y₁ _ =>
      hasSum_sum (s := (Finset.univ : Finset ↥Ω)) fun y₂ _ => hterm s y₁ y₂
  have hfun_eq : (fun x : Fin D → ℤ =>
      ∑ s : Fin 2, ∑ y₁ : ↥Ω, ∑ y₂ : ↥Ω,
        (star (spectralKernel f (x - y₁.1)) * A (y₁, s) (y₂, s) *
          spectralKernel f (x - y₂.1)).re) = localMomTrace f Ω A := by
    funext x
    unfold localMomTrace
    refine Finset.sum_congr rfl fun s _ => ?_
    simp_rw [Complex.re_sum]
  rw [hfun_eq] at hsum
  have hint_real : ∀ (s : Fin 2) (y₁ y₂ : ↥Ω),
      Integrable (fun p : TorMom D => f p *
        ((UnitAddTorus.mFourier (y₂.1 - y₁.1) p : ℂ) * A (y₁, s) (y₂, s)).re) := by
    intro s y₁ y₂
    exact (hf_cont.mul (Complex.continuous_re.comp
      ((UnitAddTorus.mFourier (y₂.1 - y₁.1)).continuous.mul continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmom_eq : (∑ s : Fin 2, ∑ y₁ : ↥Ω, ∑ y₂ : ↥Ω,
      ∫ p : TorMom D, f p *
        ((UnitAddTorus.mFourier (y₂.1 - y₁.1) p : ℂ) * A (y₁, s) (y₂, s)).re) =
      momTrace f Ω A := by
    unfold momTrace
    have h1 : ∀ (s : Fin 2) (y₁ : ↥Ω),
        (∑ y₂ : ↥Ω, ∫ p : TorMom D, f p *
          ((UnitAddTorus.mFourier (y₂.1 - y₁.1) p : ℂ) * A (y₁, s) (y₂, s)).re) =
        ∫ p : TorMom D, ∑ y₂ : ↥Ω, f p *
          ((UnitAddTorus.mFourier (y₂.1 - y₁.1) p : ℂ) * A (y₁, s) (y₂, s)).re :=
      fun s y₁ => (integral_finsetSum _ fun y₂ _ => hint_real s y₁ y₂).symm
    simp_rw [h1]
    have h2 : ∀ s : Fin 2,
        (∑ y₁ : ↥Ω, ∫ p : TorMom D, ∑ y₂ : ↥Ω, f p *
          ((UnitAddTorus.mFourier (y₂.1 - y₁.1) p : ℂ) * A (y₁, s) (y₂, s)).re) =
        ∫ p : TorMom D, ∑ y₁ : ↥Ω, ∑ y₂ : ↥Ω, f p *
          ((UnitAddTorus.mFourier (y₂.1 - y₁.1) p : ℂ) * A (y₁, s) (y₂, s)).re :=
      fun s => (integral_finsetSum _ fun y₁ _ =>
        integrable_finsetSum _ fun y₂ _ => hint_real s y₁ y₂).symm
    simp_rw [h2]
    rw [← integral_finsetSum _ fun s _ =>
      integrable_finsetSum _ fun y₁ _ =>
        integrable_finsetSum _ fun y₂ _ => hint_real s y₁ y₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [← Finset.mul_sum (a := f p), Complex.re_sum]
    congr 1
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))]
  rwa [hmom_eq] at hsum

/-- Local unit-cube rescaled shift oscillation of `magField Ω χ` at `x ∈ ℤ^d`. -/
def localOscillation (d : Dim) (R : ℝ) (Ω : Finset (Lattice d))
    (χ : Lattice d → Fin 2 → ℂ) (x : Lattice d) : ℝ :=
  (∑ y ∈ shifts d R, ∑ a : Fin 3, (magField Ω χ (x + y) a - magField Ω χ x a) ^ 2) /
    R ^ d.toNat

/-- Pointwise nonnegative local energy defect `D(x)` of equation (4.1) on `Lattice d`,
normalized so that `(∑' x, localDefect ... x) / R ^ d.toNat = integratedDefect ...`. -/
def localDefect (d : Dim) (R μ : ℝ) (n s : ℕ)
    (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) (x : Lattice d) : ℝ :=
  R ^ d.toNat * R ^ 2 *
    (localMomTrace (posPartE d n s μ) Ω Γ x +
      localMomTrace (negPartE d n s μ) Ω (projMat Ω χ - Γ) x) +
    localOscillation d R Ω χ x

lemma localOscillation_nonneg (d : Dim) {R : ℝ} (hR : 0 ≤ R)
    (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ) (x : Lattice d) :
    0 ≤ localOscillation d R Ω χ x := by
  unfold localOscillation
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (pow_nonneg hR _)

lemma localDefect_nonneg (d : Dim) {R : ℝ} (hR : 0 ≤ R) (μ : ℝ) (n s : ℕ)
    (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
    {Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ} (hΓ : IsAdmissibleGamma Ω χ Γ)
    (x : Lattice d) :
    0 ≤ localDefect d R μ n s Ω χ Γ x := by
  unfold localDefect
  have h1 := localMomTrace_nonneg (posPartE d n s μ) Ω hΓ.1 x
  have h2 := localMomTrace_nonneg (negPartE d n s μ) Ω hΓ.2 x
  have h3 := localOscillation_nonneg d hR Ω χ x
  have hRpow : 0 ≤ R ^ d.toNat * R ^ 2 := mul_nonneg (pow_nonneg hR _) (sq_nonneg R)
  exact add_nonneg (mul_nonneg hRpow (add_nonneg h1 h2)) h3

lemma localOscillation_le_localDefect (d : Dim) {R : ℝ} (hR : 0 ≤ R) (μ : ℝ) (n s : ℕ)
    (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
    {Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ} (hΓ : IsAdmissibleGamma Ω χ Γ)
    (x : Lattice d) :
    localOscillation d R Ω χ x ≤ localDefect d R μ n s Ω χ Γ x := by
  unfold localDefect
  have h1 := localMomTrace_nonneg (posPartE d n s μ) Ω hΓ.1 x
  have h2 := localMomTrace_nonneg (negPartE d n s μ) Ω hΓ.2 x
  have hRpow : 0 ≤ R ^ d.toNat * R ^ 2 := mul_nonneg (pow_nonneg hR _) (sq_nonneg R)
  exact le_add_of_nonneg_left (mul_nonneg hRpow (add_nonneg h1 h2))

lemma hasSum_localDefect (d : Dim) (R μ : ℝ) (n s : ℕ)
    (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    HasSum (fun x => localDefect d R μ n s Ω χ Γ x / R ^ d.toNat)
      (if R = 0 then 0 else integratedDefect d R μ n s Ω χ Γ) := by
  by_cases hR0 : R = 0
  · subst hR0
    have hd_ne : d.toNat ≠ 0 := by cases d <;> decide
    simp [zero_pow hd_ne, hasSum_zero]
  · rw [ite_eq_right hR0]
    have hRd_ne : R ^ d.toNat ≠ 0 := pow_ne_zero _ hR0
    have hpos_cont : Continuous (posPartE d n s μ) :=
      continuous_const.sup ((multiW_continuous d n s).sub continuous_const)
    have hneg_cont : Continuous (negPartE d n s μ) :=
      continuous_const.sup (continuous_const.sub (multiW_continuous d n s))
    have h1 := hasSum_localMomTrace hpos_cont (fun _ => le_max_left _ _) Ω Γ
    have h2 := hasSum_localMomTrace hneg_cont (fun _ => le_max_left _ _) Ω (projMat Ω χ - Γ)
    have h12 := (h1.add h2).mul_left (R ^ 2)
    have hosc_term : ∀ y ∈ shifts d R,
        HasSum (fun x : Lattice d =>
          ∑ a : Fin 3, (magField Ω χ (x + y) a - magField Ω χ x a) ^ 2)
          (∑' x : Lattice d,
            ∑ a : Fin 3, (magField Ω χ (x + y) a - magField Ω χ x a) ^ 2) := by
      intro y _
      let S : Finset (Lattice d) := Ω ∪ Ω.image (fun z => z - y)
      refine (summable_of_ne_finset_zero (s := S) fun x hx => ?_).hasSum
      have hx1 : x ∉ Ω := fun h => hx (Finset.mem_union_left _ h)
      have hx2 : x + y ∉ Ω := fun h =>
        hx (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x + y, h, by abel⟩))
      exact Finset.sum_eq_zero fun a _ => by simp [magField, hx1, hx2]
    have hosc_sum := (hasSum_sum hosc_term).div_const ((R ^ d.toNat) ^ 2)
    have htot := h12.add hosc_sum
    unfold integratedDefect
    refine htot.congr_fun fun x => ?_
    unfold localDefect localOscillation
    rw [add_div, mul_assoc (R ^ d.toNat), mul_div_cancel_left₀ _ hRd_ne]
    ring

theorem tsum_localDefect_div_eq_integratedDefect (d : Dim) {R : ℝ} (hR : 0 < R) (μ : ℝ) (n s : ℕ)
    (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    Summable (localDefect d R μ n s Ω χ Γ) ∧
    (∑' x : Lattice d, localDefect d R μ n s Ω χ Γ x) / R ^ d.toNat =
      integratedDefect d R μ n s Ω χ Γ := by
  have hs := hasSum_localDefect d R μ n s Ω χ Γ
  rw [ite_eq_right hR.ne'] at hs
  have hsum_div : Summable (fun x => localDefect d R μ n s Ω χ Γ x / R ^ d.toNat) := hs.summable
  have hsum : Summable (localDefect d R μ n s Ω χ Γ) := by
    have h1 := hsum_div.mul_right (R ^ d.toNat)
    refine h1.congr fun x => ?_
    exact div_mul_cancel₀ _ (pow_pos hR _).ne'
  rw [← tsum_div_const]
  exact ⟨hsum, hs.tsum_eq⟩

/-- Infinite-lattice `ℓ^∞` distance from `x` to a finite set `A ⊆ ℤ^D`. -/
def latSetDist {D : ℕ} (x : Fin D → ℤ) (A : Finset (Fin D → ℤ)) : ℕ :=
  if h : A.Nonempty then
    A.inf' h (fun y => Finset.univ.sup fun j : Fin D => (x j - y j).natAbs)
  else 0

/-- Polynomial decay weight `ϖ_A(x) = (1 + dist(x, A) / R)^(-4d)` on `ℤ^d`. -/
def latWeight {d : Dim} (R : ℝ) (A : Finset (Lattice d)) (x : Lattice d) : ℝ :=
  (1 + (latSetDist x A : ℝ) / R) ^ (-(4 * (d.toNat : ℝ)))

lemma latWeight_nonneg {d : Dim} {R : ℝ} (hR : 0 < R) (A : Finset (Lattice d)) (x : Lattice d) :
    0 ≤ latWeight R A x := by
  unfold latWeight
  exact Real.rpow_nonneg (by positivity) _

lemma latWeight_eq_one_of_mem {d : Dim} (R : ℝ) {A : Finset (Lattice d)} {x : Lattice d}
    (hx : x ∈ A) :
    latWeight R A x = 1 := by
  have hne : A.Nonempty := ⟨x, hx⟩
  have hd0 : latSetDist x A = 0 := by
    unfold latSetDist
    rw [dite_eq_left hne]
    apply Nat.eq_zero_of_le_zero
    refine (Finset.inf'_le _ hx).trans ?_
    exact Finset.sup_le fun j _ => by simp
  unfold latWeight
  rw [hd0, Nat.cast_zero, zero_div, add_zero, Real.one_rpow]

lemma magBoxOsc_le_weighted_localDefect {d : Dim} {R : ℝ} (hR : 0 < R) (μ : ℝ) (n s : ℕ)
    (B Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
    {Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ} (hΓ : IsAdmissibleGamma Ω χ Γ) :
    magBoxOsc d R B Ω χ ≤
      (∑' x : Lattice d, latWeight R B x * localDefect d R μ n s Ω χ Γ x) / R ^ d.toNat := by
  have hsum_D := (tsum_localDefect_div_eq_integratedDefect d hR μ n s Ω χ Γ).1
  have hle_B : magBoxOsc d R B Ω χ ≤
      (∑ x ∈ B, localDefect d R μ n s Ω χ Γ x) / R ^ d.toNat := by
    have hosc_le : magBoxOsc d R B Ω χ ≤
        (∑ x ∈ B, localOscillation d R Ω χ x) / R ^ d.toNat := by
      unfold magBoxOsc localOscillation
      rw [← Finset.sum_div, div_div, ← sq]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ =>
        Finset.sum_le_sum fun y _ => ?_) (sq_nonneg _)
      split_ifs
      · exact le_rfl
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine hosc_le.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact Finset.sum_le_sum fun x _ => localOscillation_le_localDefect d hR.le μ n s Ω χ hΓ x
  refine hle_B.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hrew : ∑ x ∈ B, localDefect d R μ n s Ω χ Γ x =
      ∑ x ∈ B, latWeight R B x * localDefect d R μ n s Ω χ Γ x :=
    Finset.sum_congr rfl fun x hx => by rw [latWeight_eq_one_of_mem R hx, one_mul]
  rw [hrew]
  have hw_le_one : ∀ x : Lattice d, latWeight R B x ≤ 1 := fun x => by
    unfold latWeight
    have h1 : (1 : ℝ) ≤ 1 + (latSetDist x B : ℝ) / R :=
      le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hR.le)
    have hexp : -(4 * (d.toNat : ℝ)) ≤ 0 := by
      have : (0 : ℝ) ≤ 4 * (d.toNat : ℝ) := by positivity
      linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 hexp
  have hsumm_w : Summable (fun x => latWeight R B x * localDefect d R μ n s Ω χ Γ x) :=
    Summable.of_nonneg_of_le
      (fun x => mul_nonneg (latWeight_nonneg hR B x)
        (localDefect_nonneg d hR.le μ n s Ω χ hΓ x))
      (fun x => mul_le_of_le_one_left (localDefect_nonneg d hR.le μ n s Ω χ hΓ x) (hw_le_one x))
      hsum_D
  exact hsumm_w.sum_le_tsum B fun x _ =>
    mul_nonneg (latWeight_nonneg hR B x) (localDefect_nonneg d hR.le μ n s Ω χ hΓ x)

/-! ### Bridge lemmas for `WeakExchange.Surface` (`Cells`, `enlarged`, `badCharge`, `emptyVolume`) -/

lemma enlarged_eq_threeCube {d : Dim} {L q : ℕ} [NeZero L]
    (hq : 0 < q) (hL : q ∣ L) {a : Sites d L} (ha : a ∈ corners d L q) :
    enlarged d L q a = threeCube d L q a := by
  unfold enlarged threeCube nearCube
  congr 1
  ext z
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hz, hdist⟩
    obtain ⟨k, hk, hzk⟩ := near_offset (r := 1) hq hL hz ha (by simpa [near] using hdist)
    exact Finset.mem_image.mpr ⟨k, Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_Icc.mpr (hk i), hzk.symm⟩
  · intro hz
    refine ⟨neighborhood_subset_corners 1 hL ha hz, ?_⟩
    rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
    have hd := step_distance (d := d) (q := q) (r := 1) a
      (fun i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk i))
    simpa [near] using hd

namespace Cells

variable {d : Dim} {L : ℕ} [NeZero L] {R w : ℝ} (K : Cells d L R w)

lemma box_subset_large (hR : 0 < R) (hw : 0 < w) (z : Sites d L) :
    K.box z ⊆ K.large z := by
  intro x hx
  rw [Cells.box, cube, Finset.mem_filter] at hx
  rw [Cells.large, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun j => ?_⟩
  let m : ℕ := (x j - z j).val
  have hm_lt : m < K.k := hx.2 j
  have hm_le : (m : ℝ) ≤ (K.k : ℝ) - 1 := by
    have : m + 1 ≤ K.k := hm_lt
    have hr : (m : ℝ) + 1 ≤ (K.k : ℝ) := by exact_mod_cast this
    linarith
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hk_hi : (K.k : ℝ) ≤ w * R / 4 := K.size.2
  have hwR : 0 < w * R := mul_pos hw hR
  refine ⟨(m : ℤ), ?_, ?_, ?_⟩
  · simp [m]
  · push_cast; linarith
  · push_cast; linarith

lemma origins_pairwiseDisjoint :
    ((K.origins : Finset (Sites d L)) : Set (Sites d L)).PairwiseDisjoint K.box := by
  intro z₁ hz₁ z₂ hz₂ hne
  rcases Finset.mem_image.mp hz₁ with ⟨c₁, hc₁, rfl⟩
  rcases Finset.mem_image.mp hz₂ with ⟨c₂, hc₂, rfl⟩
  have hc_ne : c₁ ≠ c₂ := fun h => hne (by rw [h])
  show Disjoint (cube K.k (c₁ + K.offset)) (cube K.k (c₂ + K.offset))
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have h1 : x - K.offset ∈ cube K.k c₁ := by
    rw [cube, Finset.mem_filter] at hx₁ ⊢
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    simpa [sub_add_eq_sub_sub, sub_right_comm] using hx₁.2 j
  have h2 : x - K.offset ∈ cube K.k c₂ := by
    rw [cube, Finset.mem_filter] at hx₂ ⊢
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    simpa [sub_add_eq_sub_sub, sub_right_comm] using hx₂.2 j
  exact Finset.disjoint_left.mp (cells_pairwiseDisjoint K.pos K.divides hc₁ hc₂ hc_ne) h1 h2

lemma origins_biUnion_univ : K.origins.biUnion K.box = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  let c := cellCorner K.k (x - K.offset)
  have hc : c ∈ corners d L K.k := cellCorner_mem (x - K.offset)
  have hmem : x - K.offset ∈ cube K.k c :=
    (mem_cube_iff_cellCorner K.pos K.divides hc (x - K.offset)).mpr rfl
  refine ⟨c + K.offset, Finset.mem_image.mpr ⟨c, hc, rfl⟩, ?_⟩
  rw [cube, Finset.mem_filter] at hmem
  rw [Cells.box, cube, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun j => ?_⟩
  simpa [sub_add_eq_sub_sub, sub_right_comm] using hmem.2 j

lemma sum_univ_eq_sum_origins (g : Sites d L → ℝ) :
    ∑ x : Sites d L, g x = ∑ z ∈ K.origins, ∑ x ∈ K.box z, g x := by
  rw [← K.origins_biUnion_univ, Finset.sum_biUnion K.origins_pairwiseDisjoint]

lemma box_subset_enlarged_of_chi_ne_zero {q : ℕ} (D : Grid d L q)
    {a : Sites d L} (ha : a ∈ corners d L q) (hR : 0 < R)
    (hw_s₁ : w ≤ 3 * ((q : ℝ) / R)) {z x₀ : Sites d L}
    (hx₀ : x₀ ∈ K.box z) (hχ : D.χ a x₀ ≠ 0) :
    K.box z ⊆ enlarged d L q a := by
  rw [enlarged_eq_threeCube D.positive D.divides ha]
  have hqL : q ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) D.divides
  have hkL : K.k ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) K.divides
  have h4k_3q : 4 * K.k ≤ 3 * q := by
    have h1 : 4 * (K.k : ℝ) ≤ w * R := by linarith [K.size.2]
    have h2 : w * R ≤ 3 * (q : ℝ) := by
      have := mul_le_mul_of_nonneg_right hw_s₁ hR.le
      rwa [mul_assoc, div_mul_cancel₀ _ hR.ne'] at this
    have h3 : (4 * K.k : ℕ) ≤ (3 * q : ℕ) := by
      have hr : ((4 * K.k : ℕ) : ℝ) ≤ ((3 * q : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast hr
    exact h3
  obtain ⟨y, hy, hdist_x₀y⟩ := D.support a ha x₀ hχ
  intro x hx
  have hxx₀ : torusMaxDist x x₀ ≤ K.k - 1 := by
    refine Finset.sup_le fun j _ => ?_
    let u := (x j - z j).val
    let u₀ := (x₀ j - z j).val
    have hu : u < K.k := (Finset.mem_filter.mp hx).2 j
    have hu₀ : u₀ < K.k := (Finset.mem_filter.mp hx₀).2 j
    have hu_c : (u : ZMod L) = x j - z j := ZMod.natCast_zmod_val _
    have hu₀_c : (u₀ : ZMod L) = x₀ j - z j := ZMod.natCast_zmod_val _
    by_cases hle : u₀ ≤ u
    · have hdiff : x j - x₀ j = ((u - u₀ : ℕ) : ZMod L) := by
        rw [Nat.cast_sub hle, hu_c, hu₀_c]; ring
      have hltL : u - u₀ < L := lt_of_lt_of_le (by omega) hkL
      rw [hdiff, ZMod.val_natCast_of_lt hltL]
      exact (min_le_left _ _).trans (by omega)
    · have hle' : u ≤ u₀ := by omega
      have hdiff : x₀ j - x j = ((u₀ - u : ℕ) : ZMod L) := by
        rw [Nat.cast_sub hle', hu_c, hu₀_c]; ring
      have hltL : u₀ - u < L := lt_of_lt_of_le (by omega) hkL
      have hneg : x j - x₀ j = -(x₀ j - x j) := by ring
      have hsymm : min (x j - x₀ j).val (L - (x j - x₀ j).val) =
          min (x₀ j - x j).val (L - (x₀ j - x j).val) := by
        have hxy : torusMaxDist (fun _ : Fin 1 => x j) (fun _ : Fin 1 => x₀ j) =
            torusMaxDist (fun _ : Fin 1 => x₀ j) (fun _ : Fin 1 => x j) :=
          torusMaxDist_comm_cell _ _
        simpa [torusMaxDist] using hxy
      rw [hsymm, hdiff, ZMod.val_natCast_of_lt hltL]
      exact (min_le_left _ _).trans (by omega)
  have hxy : torusMaxDist x y ≤ q := by
    have htr := torusMaxDist_triangle x x₀ y
    have hk_pos := K.pos
    omega
  exact near_cube_subset_threeCube D.positive hqL hy hxy

lemma inside_enlarged_card_le {q : ℕ} (hq : 0 < q) (hL : q ∣ L)
    {a : Sites d L} (ha : a ∈ corners d L q) (hR : 0 < R) (hw : 1 ≤ w) :
    ((K.inside (enlarged d L q a)).card : ℝ) ≤
      (24 : ℝ) ^ d.toNat * ((q : ℝ) / R) ^ d.toNat := by
  have hkL : K.k ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) K.divides
  have hqL : q ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) hL
  let S := K.inside (enlarged d L q a)
  have hsub : S.biUnion K.box ⊆ threeCube d L q a := by
    rw [← enlarged_eq_threeCube hq hL ha]
    intro x hx
    obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hz).2 hxz
  have hdisj : ((S : Finset (Sites d L)) : Set (Sites d L)).PairwiseDisjoint K.box :=
    fun z₁ hz₁ z₂ hz₂ hne =>
      K.origins_pairwiseDisjoint (Finset.filter_subset _ _ hz₁)
        (Finset.filter_subset _ _ hz₂) hne
  have h3_card : (threeCube d L q a).card ≤ (3 * q) ^ d.toNat := by
    calc (threeCube d L q a).card
        ≤ ∑ z ∈ neighborhood d q 1 a, (cube q z).card := Finset.card_biUnion_le
      _ = (neighborhood d q 1 a).card * q ^ d.toNat := by
          simp_rw [cube_card q hqL, Finset.sum_const, smul_eq_mul]
      _ ≤ 3 ^ d.toNat * q ^ d.toNat :=
          Nat.mul_le_mul_right _ (by simpa using neighborhood_card (d := d) (q := q) (r := 1) a)
      _ = (3 * q) ^ d.toNat := (Nat.mul_pow 3 q d.toNat).symm
  have hpack : S.card * K.k ^ d.toNat ≤ (3 * q) ^ d.toNat := by
    have h1 := (Finset.card_le_card hsub).trans h3_card
    rw [Finset.card_biUnion hdisj] at h1
    simpa only [Cells.box, cube_card K.k hkL, Finset.sum_const, smul_eq_mul] using h1
  have hpack_r : (S.card : ℝ) * (K.k : ℝ) ^ d.toNat ≤ (3 * (q : ℝ)) ^ d.toNat := by
    exact_mod_cast hpack
  have hk_lo : R / 8 ≤ (K.k : ℝ) := by
    have := K.size.1
    nlinarith
  have hk_pow_lo : (R / 8) ^ d.toNat ≤ (K.k : ℝ) ^ d.toNat :=
    pow_le_pow_left₀ (by positivity) hk_lo _
  have h2 : (S.card : ℝ) * (R / 8) ^ d.toNat ≤ (3 * (q : ℝ)) ^ d.toNat :=
    (mul_le_mul_of_nonneg_left hk_pow_lo (Nat.cast_nonneg _)).trans hpack_r
  rw [← le_div_iff₀ (by positivity : (0 : ℝ) < (R / 8) ^ d.toNat), ← div_pow] at h2
  refine h2.trans (le_of_eq ?_)
  rw [← mul_pow]
  congr 1
  field_simp [hR.ne']
  ring

end Cells
end WeakExchange
