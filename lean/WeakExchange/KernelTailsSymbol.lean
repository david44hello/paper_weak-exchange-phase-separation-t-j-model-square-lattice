-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.KernelTailsOperators
import Mathlib

/-!
# Multiscale symbol coercivity and uniform `C^∞` derivative bounds

We establish the analytic properties of the rescaled multiscale dispersion
`h(q) = R² multiW(q / (2πR))` and vector symbol `G(q)` needed for Lemma 4.2:
- the quadratic dispersion factorization `‖G(t)‖² = R² multiW(t)`,
- coercivity of `R² multiW(t)` outside a physical momentum ball of radius
  independent of the number of dyadic blocks `n₀`,
- concrete smooth high-energy cutoffs `highEnergyCutoff` and `paperHighEnergyCutoff`
  together with the general `IsHighEnergyCutoff` interface,
- uniform `n₀, s₀, R, μ`-independent bounds on all rescaled directional
  derivatives `(i ∂_{q_a})^k` of `ϑ(h) (h - κ_R)^{-1/2}`,
  `ϑ(h) (h - κ_R)^{-1/2} G`, `1 - ϑ(h)`, and `(1 - ϑ(h)) G`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails

open HubbardCoexistence HubbardFerro HubbardSurface MeasureTheory
open scoped BigOperators ContDiff ENNReal InnerProductSpace

section DyadicScalesAndSymbols

/-- Flat finite index set of all `(i, s)` with `0 ≤ i < n₀` and `2^i s₀ ≤ s < 2^{i+1} s₀`. -/
def dyadicScales (n₀ s₀ : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range n₀).sigma fun i => Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀)

/-- Averaging weight `1 / (n₀ 2^i s₀)` of the `i`-th dyadic scale block. -/
def dyadicWeight (n₀ s₀ i : ℕ) : ℝ :=
  1 / ((n₀ : ℝ) * ((2 : ℝ) ^ i * (s₀ : ℝ)))

lemma dyadicWeight_nonneg (n₀ s₀ i : ℕ) : 0 ≤ dyadicWeight n₀ s₀ i := by
  unfold dyadicWeight
  positivity

lemma scaleAvg_eq_sum_dyadicScales (n₀ s₀ : ℕ) (φ : ℕ → ℝ) :
    scaleAvg n₀ s₀ φ = ∑ z ∈ dyadicScales n₀ s₀, dyadicWeight n₀ s₀ z.1 * φ z.2 := by
  unfold scaleAvg dyadicScales dyadicWeight
  rw [Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

lemma mem_dyadicScales_pos {n₀ s₀ : ℕ} (hs₀ : 1 ≤ s₀) {z : Σ _ : ℕ, ℕ}
    (hz : z ∈ dyadicScales n₀ s₀) :
    1 ≤ z.2 ∧ z.2 < 2 ^ n₀ * s₀ := by
  simp only [dyadicScales, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hz
  obtain ⟨hi, hlo, hhi⟩ := hz
  have hpow1 : 1 ≤ 2 ^ z.1 := Nat.one_le_pow z.1 2 (by decide)
  have hpow2 : 2 ^ (z.1 + 1) ≤ 2 ^ n₀ := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨le_trans (Nat.mul_le_mul hpow1 hs₀) hlo, lt_of_lt_of_le hhi (Nat.mul_le_mul_right s₀ hpow2)⟩

lemma scaleAvg_const {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (c : ℝ) :
    scaleAvg n₀ s₀ (fun _ => c) = c := by
  unfold scaleAvg
  have hn0 : (n₀ : ℝ) ≠ 0 := by exact_mod_cast (show n₀ ≠ 0 by omega)
  have hs0 : (s₀ : ℝ) ≠ 0 := by exact_mod_cast (show s₀ ≠ 0 by omega)
  have hinner : ∀ i ∈ Finset.range n₀,
      1 / ((2 : ℝ) ^ i * (s₀ : ℝ)) *
        ∑ _s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), c = c := by
    intro i _
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcard : ((2 ^ (i + 1) * s₀ - 2 ^ i * s₀ : ℕ) : ℝ) = (2 : ℝ) ^ i * (s₀ : ℝ) := by
      have hnat : 2 ^ (i + 1) * s₀ - 2 ^ i * s₀ = 2 ^ i * s₀ := by
        have hmul : 2 ^ (i + 1) * s₀ = 2 ^ i * s₀ + 2 ^ i * s₀ := by ring
        rw [hmul, Nat.add_sub_cancel]
      rw [hnat]
      push_cast
      rfl
    rw [hcard]
    have hden : (2 : ℝ) ^ i * (s₀ : ℝ) ≠ 0 := mul_ne_zero (pow_ne_zero i two_ne_zero) hs0
    field_simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

lemma scaleAvg_add (n₀ s₀ : ℕ) (φ ψ : ℕ → ℝ) :
    scaleAvg n₀ s₀ (fun s => φ s + ψ s) = scaleAvg n₀ s₀ φ + scaleAvg n₀ s₀ ψ := by
  simp only [scaleAvg_eq_sum_dyadicScales, mul_add, Finset.sum_add_distrib]

lemma scaleAvg_const_mul (n₀ s₀ : ℕ) (c : ℝ) (φ : ℕ → ℝ) :
    scaleAvg n₀ s₀ (fun s => c * φ s) = c * scaleAvg n₀ s₀ φ := by
  simp only [scaleAvg_eq_sum_dyadicScales, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => by ring

lemma scaleAvg_mono {n₀ s₀ : ℕ} {φ ψ : ℕ → ℝ}
    (h : ∀ z ∈ dyadicScales n₀ s₀, φ z.2 ≤ ψ z.2) :
    scaleAvg n₀ s₀ φ ≤ scaleAvg n₀ s₀ ψ := by
  simp only [scaleAvg_eq_sum_dyadicScales]
  exact Finset.sum_le_sum fun z hz =>
    mul_le_mul_of_nonneg_left (h z hz) (dyadicWeight_nonneg n₀ s₀ z.1)

lemma sum_dyadicWeight_eq_one {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) :
    ∑ z ∈ dyadicScales n₀ s₀, dyadicWeight n₀ s₀ z.1 = 1 := by
  have h := scaleAvg_const hn hs (1 : ℝ)
  rw [scaleAvg_eq_sum_dyadicScales] at h
  simpa using h

/-- Coordinate-scale index `(a, (i, s))` of the multiscale finite-difference fiber. -/
abbrev ScaleIdx (d : Dim) (n₀ s₀ : ℕ) :=
  Fin d.toNat × ↥(dyadicScales n₀ s₀)

/-- Finite-dimensional complex Hilbert fiber `ℂ^{d × |dyadicScales|}` equipped with the `ℓ²` norm. -/
abbrev ScaleFiber (d : Dim) (n₀ s₀ : ℕ) :=
  EuclideanSpace ℂ (ScaleIdx d n₀ s₀)

/-- Vector-valued lattice Hilbert space `ℓ²(ℤ^d; ScaleFiber d n₀ s₀)`. -/
abbrev ScaleLatticeL2 (d : Dim) (n₀ s₀ : ℕ) :=
  VectorLatticeL2 d (ScaleFiber d n₀ s₀)

/-- Rescaled physical kinetic symbol `h(q) = R² w(q / (2πR))` on `TorMom d`. -/
def rescaledDispersion (d : Dim) (R : ℝ) (n₀ s₀ : ℕ)
    (t : HubbardTexture.TorMom d.toNat) : ℝ :=
  R ^ 2 * multiW d n₀ s₀ t

lemma multiW_nonneg (d : Dim) (n₀ s₀ : ℕ) (t : HubbardTexture.TorMom d.toNat) :
    0 ≤ multiW d n₀ s₀ t := by
  unfold multiW
  refine Finset.sum_nonneg fun a _ => ?_
  rw [scaleAvg_eq_sum_dyadicScales]
  exact Finset.sum_nonneg fun z _ =>
    mul_nonneg (dyadicWeight_nonneg n₀ s₀ z.1) (by positivity)

lemma rescaledDispersion_nonneg (d : Dim) (R : ℝ) (n₀ s₀ : ℕ)
    (t : HubbardTexture.TorMom d.toNat) :
    0 ≤ rescaledDispersion d R n₀ s₀ t :=
  mul_nonneg (sq_nonneg R) (multiW_nonneg d n₀ s₀ t)

lemma continuous_multiW (d : Dim) (n₀ s₀ : ℕ) :
    Continuous (multiW d n₀ s₀) := by
  unfold multiW
  refine continuous_finsetSum _ fun a _ => ?_
  simp only [scaleAvg_eq_sum_dyadicScales]
  refine continuous_finsetSum _ fun z _ => ?_
  refine continuous_const.mul ?_
  exact (((UnitAddTorus.mFourier (Pi.single a (z.2 : ℤ))).continuous.sub
    continuous_const).norm.pow 2).div_const _

lemma continuous_rescaledDispersion (d : Dim) (R : ℝ) (n₀ s₀ : ℕ) :
    Continuous (rescaledDispersion d R n₀ s₀) :=
  continuous_const.mul (continuous_multiW d n₀ s₀)

/-- Weight coefficient `√(dyadicWeight) · (R / s)` of component `(a, z)` in the difference operator `D`. -/
def scaleCoeff (R : ℝ) (n₀ s₀ : ℕ) (z : ↥(dyadicScales n₀ s₀)) : ℝ :=
  Real.sqrt (dyadicWeight n₀ s₀ z.1.1) * (R / (z.1.2 : ℝ))

/-- Multiscale vector Fourier symbol `G : TorMom d → ScaleFiber d n₀ s₀` of the difference operator `D`. -/
def multiscaleVecSymbol (d : Dim) (R : ℝ) (n₀ s₀ : ℕ)
    (t : HubbardTexture.TorMom d.toNat) : ScaleFiber d n₀ s₀ :=
  WithLp.toLp 2 fun p : ScaleIdx d n₀ s₀ =>
    (scaleCoeff R n₀ s₀ p.2 : ℂ) *
      ((UnitAddTorus.mFourier (Pi.single p.1 (p.2.1.2 : ℤ)) t : ℂ) - 1)

@[simp]
lemma multiscaleVecSymbol_apply (d : Dim) (R : ℝ) (n₀ s₀ : ℕ)
    (t : HubbardTexture.TorMom d.toNat) (p : ScaleIdx d n₀ s₀) :
    multiscaleVecSymbol d R n₀ s₀ t p =
      (scaleCoeff R n₀ s₀ p.2 : ℂ) *
        ((UnitAddTorus.mFourier (Pi.single p.1 (p.2.1.2 : ℤ)) t : ℂ) - 1) := rfl

lemma continuous_multiscaleVecSymbol_coord (d : Dim) (R : ℝ) (n₀ s₀ : ℕ)
    (p : ScaleIdx d n₀ s₀) :
    Continuous (fun t : HubbardTexture.TorMom d.toNat => multiscaleVecSymbol d R n₀ s₀ t p) :=
  continuous_const.mul
    ((UnitAddTorus.mFourier (Pi.single p.1 (p.2.1.2 : ℤ))).continuous.sub continuous_const)

/-- Exact quadratic factorization `‖G(t)‖² = R² multiW(t) = rescaledDispersion(t)` corresponding to `D* D = h`. -/
theorem norm_sq_multiscaleVecSymbol (d : Dim) (R : ℝ) (n₀ s₀ : ℕ)
    (t : HubbardTexture.TorMom d.toNat) :
    ‖multiscaleVecSymbol d R n₀ s₀ t‖ ^ 2 = rescaledDispersion d R n₀ s₀ t := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  unfold rescaledDispersion multiW
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [scaleAvg_eq_sum_dyadicScales, Finset.mul_sum, ← Finset.sum_attach (dyadicScales n₀ s₀)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [multiscaleVecSymbol_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  unfold scaleCoeff
  rw [mul_pow, Real.sq_sqrt (dyadicWeight_nonneg n₀ s₀ z.1.1), div_pow]
  ring

end DyadicScalesAndSymbols

section MultiscaleCoercivity

lemma mFourier_single_eq_exp {D : ℕ} (a : Fin D) (s : ℤ)
    (t : HubbardTexture.TorMom D) {r : ℝ} (hr : (r : UnitAddCircle) = t a) :
    (UnitAddTorus.mFourier (Pi.single a s) t : ℂ) =
      Complex.exp (((2 * Real.pi * (s : ℝ) * r : ℝ) : ℂ) * Complex.I) := by
  have h1 : (UnitAddTorus.mFourier (Pi.single a s) t : ℂ) = fourier s (t a) := by
    change ∏ j : Fin D, (fourier ((Pi.single a s : Fin D → ℤ) j) (t j) : ℂ) = _
    rw [Finset.prod_eq_single a]
    · simp
    · intro b _ hba
      simp [Pi.single_eq_of_ne hba]
    · intro habs; exact (habs (Finset.mem_univ a)).elim
  rw [h1, ← hr, fourier_coe_apply]
  congr 1
  push_cast
  ring

lemma norm_sq_mFourier_single_sub_one {D : ℕ} (a : Fin D) (s : ℕ)
    (t : HubbardTexture.TorMom D) {r : ℝ} (hr : (r : UnitAddCircle) = t a) :
    ‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) t : ℂ) - 1‖ ^ 2 =
      2 - 2 * Real.cos ((s : ℝ) * (2 * Real.pi * r)) := by
  rw [mFourier_single_eq_exp a (s : ℤ) t hr, Complex.sq_norm, Complex.normSq_apply]
  simp only [Int.cast_natCast, Complex.sub_re, Complex.sub_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.one_re, Complex.one_im]
  have harg : 2 * Real.pi * (s : ℝ) * r = (s : ℝ) * (2 * Real.pi * r) := by ring
  rw [harg]
  nlinarith [Real.sin_sq_add_cos_sq ((s : ℝ) * (2 * Real.pi * r))]

/-- Elementary fourth-order cosine lower bound `y² - y⁴ / 12 ≤ 2 - 2 cos y` for all `y ∈ ℝ`. -/
lemma sq_sub_pow_four_div_twelve_le_two_sub_two_cos (y : ℝ) :
    y ^ 2 - y ^ 4 / 12 ≤ 2 - 2 * Real.cos y := by
  suffices hpos : ∀ x : ℝ, 0 ≤ x → x ^ 2 - x ^ 4 / 12 ≤ 2 - 2 * Real.cos x by
    rcases le_total 0 y with hy | hy
    · exact hpos y hy
    · have h := hpos (-y) (by linarith)
      have h2 : (-y) ^ 2 = y ^ 2 := by ring
      have h4 : (-y) ^ 4 = y ^ 4 := by ring
      rw [h2, h4, Real.cos_neg] at h
      exact h
  intro x hx
  -- Step 1: `1 - u^2 / 2 ≤ cos u` for `u ≥ 0`.
  have hcos_lower : ∀ u : ℝ, 0 ≤ u → 1 - u ^ 2 / 2 ≤ Real.cos u := by
    let f₂ : ℝ → ℝ := fun u => Real.cos u - (1 - u ^ 2 / 2)
    have hf₂_deriv : ∀ u : ℝ, HasDerivAt f₂ (u - Real.sin u) u := by
      intro u
      dsimp only [f₂]
      have hd1 : HasDerivAt Real.cos (-Real.sin u) u := Real.hasDerivAt_cos u
      have hd2 : HasDerivAt (fun v : ℝ => 1 - v ^ 2 / 2) (-u) u := by
        convert (hasDerivAt_const u (1 : ℝ)).sub (((hasDerivAt_pow 2 u).div_const 2)) using 1
        ring
      convert hd1.sub hd2 using 1
      ring
    have hmono₂ : MonotoneOn f₂ (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hf₂_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (hf₂_deriv u).differentiableAt.differentiableWithinAt) ?_
      intro u hu
      have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
      rw [(hf₂_deriv u).deriv]
      linarith [Real.sin_le hu0]
    intro u hu
    have h0 := hmono₂ (Set.mem_Ici.mpr le_rfl) hu hu
    dsimp only [f₂] at h0
    norm_num [Real.cos_zero] at h0
    linarith
  -- Step 2: `u - u^3 / 6 ≤ sin u` for `u ≥ 0`.
  have hsin_lower : ∀ u : ℝ, 0 ≤ u → u - u ^ 3 / 6 ≤ Real.sin u := by
    let f₃ : ℝ → ℝ := fun u => Real.sin u - (u - u ^ 3 / 6)
    have hf₃_deriv : ∀ u : ℝ, HasDerivAt f₃ (Real.cos u - (1 - u ^ 2 / 2)) u := by
      intro u
      dsimp only [f₃]
      have hd1 : HasDerivAt Real.sin (Real.cos u) u := Real.hasDerivAt_sin u
      have hd2 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 6) (1 - u ^ 2 / 2) u := by
        convert (hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).div_const 6) using 1
        ring
      exact hd1.sub hd2
    have hmono₃ : MonotoneOn f₃ (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hf₃_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (hf₃_deriv u).differentiableAt.differentiableWithinAt) ?_
      intro u hu
      have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
      rw [(hf₃_deriv u).deriv]
      linarith [hcos_lower u hu0]
    intro u hu
    have h0 := hmono₃ (Set.mem_Ici.mpr le_rfl) hu hu
    dsimp only [f₃] at h0
    norm_num [Real.sin_zero] at h0
    linarith
  -- Step 3: `cos x ≤ 1 - x^2 / 2 + x^4 / 24` for `x ≥ 0`.
  let f₄ : ℝ → ℝ := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u
  have hf₄_deriv : ∀ u : ℝ, HasDerivAt f₄ (Real.sin u - (u - u ^ 3 / 6)) u := by
    intro u
    dsimp only [f₄]
    have hd1 : HasDerivAt (fun v : ℝ => 1 - v ^ 2 / 2 + v ^ 4 / 24) (-u + u ^ 3 / 6) u := by
      convert ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24) using 1
      ring
    have hd2 : HasDerivAt Real.cos (-Real.sin u) u := Real.hasDerivAt_cos u
    convert hd1.sub hd2 using 1
    ring
  have hmono₄ : MonotoneOn f₄ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hf₄_deriv u).continuousAt.continuousWithinAt)
      (fun u _ => (hf₄_deriv u).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
    rw [(hf₄_deriv u).deriv]
    linarith [hsin_lower u hu0]
  have h0 := hmono₄ (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp only [f₄] at h0
  norm_num [Real.cos_zero] at h0
  linarith

private lemma torMom_centered_rep {D : ℕ} (t : HubbardTexture.TorMom D) (a : Fin D) :
    ∃ r : ℝ, r ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) ∧ (r : UnitAddCircle) = t a ∧
      dist (t a) (0 : UnitAddCircle) = |r| := by
  let r : ℝ := (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (t a)).1
  have hr_mem := Set.mem_Ioc.mp (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (t a)).2
  have hr_coe : (r : UnitAddCircle) = t a :=
    AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (-1 / 2 : ℝ))
  refine ⟨r, ⟨hr_mem.1, by linarith [hr_mem.2]⟩, hr_coe, ?_⟩
  rw [← hr_coe, dist_zero_right]
  refine (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr ?_
  rw [abs_one]
  exact abs_le.mpr ⟨by linarith [hr_mem.1], by linarith [hr_mem.2]⟩

/-- Small- and medium-momentum lower bound on `rescaledDispersion`:
`R² |2π t|² - ((2^{n₀} s₀ / R)² / 12) (R² |2π t|²)² ≤ R² multiW(t)`,
uniformly in `n₀ ≥ 1` and `s₀ ≥ 1`. -/
theorem rescaledDispersion_lower_quartic (d : Dim) {R : ℝ} (hR : 0 < R)
    {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (t : HubbardTexture.TorMom d.toNat) :
    R ^ 2 * torMomNormSq t -
      ((((2 : ℝ) ^ n₀ * (s₀ : ℝ)) / R) ^ 2 / 12) * (R ^ 2 * torMomNormSq t) ^ 2 ≤
      rescaledDispersion d R n₀ s₀ t := by
  let L : ℝ := (2 : ℝ) ^ n₀ * (s₀ : ℝ)
  have hcoord : ∀ a : Fin d.toNat,
      (2 * Real.pi * dist (t a) (0 : UnitAddCircle)) ^ 2 -
          L ^ 2 * (2 * Real.pi * dist (t a) (0 : UnitAddCircle)) ^ 4 / 12 ≤
        scaleAvg n₀ s₀ (fun s =>
          ‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) t : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2) := by
    intro a
    obtain ⟨r, -, hrcoe, hrdist⟩ := torMom_centered_rep t a
    let u : ℝ := 2 * Real.pi * r
    have hu_sq : (2 * Real.pi * dist (t a) (0 : UnitAddCircle)) ^ 2 = u ^ 2 := by
      rw [hrdist]
      dsimp only [u]
      rw [mul_pow (2 * Real.pi) |r|, sq_abs, ← mul_pow]
    have hu_four : (2 * Real.pi * dist (t a) (0 : UnitAddCircle)) ^ 4 = u ^ 4 := by
      have : (2 * Real.pi * dist (t a) (0 : UnitAddCircle)) ^ 4 =
          ((2 * Real.pi * dist (t a) (0 : UnitAddCircle)) ^ 2) ^ 2 := by ring
      rw [this, hu_sq]
      ring
    rw [hu_sq, hu_four, ← scaleAvg_const hn hs (u ^ 2 - L ^ 2 * u ^ 4 / 12)]
    refine scaleAvg_mono fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := mem_dyadicScales_pos hs hz
    have hs_pos : (0 : ℝ) < (z.2 : ℝ) := by exact_mod_cast hz1
    have hs_le_L : (z.2 : ℝ) ≤ L := by
      dsimp only [L]
      exact_mod_cast le_of_lt hz2
    rw [norm_sq_mFourier_single_sub_one a z.2 t hrcoe]
    have hcos := sq_sub_pow_four_div_twelve_le_two_sub_two_cos ((z.2 : ℝ) * u)
    have hdiv := div_le_div_of_nonneg_right hcos (sq_nonneg (z.2 : ℝ))
    refine le_trans ?_ hdiv
    have hident : (((z.2 : ℝ) * u) ^ 2 - ((z.2 : ℝ) * u) ^ 4 / 12) / (z.2 : ℝ) ^ 2 =
        u ^ 2 - (z.2 : ℝ) ^ 2 * u ^ 4 / 12 := by
      have hs_ne : (z.2 : ℝ) ≠ 0 := hs_pos.ne'
      field_simp
    rw [hident]
    have hsq_le : (z.2 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hs_pos.le hs_le_L 2
    have hu4_nn : 0 ≤ u ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsq_le hu4_nn]
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin d.toNat))) => hcoord a
  rw [Finset.sum_sub_distrib] at hsum
  have hfour_sum : ∑ a : Fin d.toNat,
        L ^ 2 * (2 * Real.pi * dist (t a) (0 : UnitAddCircle)) ^ 4 / 12 ≤
      L ^ 2 * (torMomNormSq t) ^ 2 / 12 := by
    have h1 : ∑ a : Fin d.toNat, (2 * Real.pi * dist (t a) (0 : UnitAddCircle)) ^ 4 ≤
        (torMomNormSq t) ^ 2 := by
      calc ∑ a : Fin d.toNat, (2 * Real.pi * dist (t a) (0 : UnitAddCircle)) ^ 4
          = ∑ a : Fin d.toNat,
              ((2 * Real.pi * dist (t a) (0 : UnitAddCircle)) ^ 2) *
                ((2 * Real.pi * dist (t a) (0 : UnitAddCircle)) ^ 2) := by
            refine Finset.sum_congr rfl fun a _ => by ring
        _ ≤ ∑ a : Fin d.toNat,
              ((2 * Real.pi * dist (t a) (0 : UnitAddCircle)) ^ 2) * torMomNormSq t := by
            refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            unfold torMomNormSq
            exact Finset.single_le_sum
              (f := fun j : Fin d.toNat => (2 * Real.pi * dist (t j) (0 : UnitAddCircle)) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
        _ = (torMomNormSq t) ^ 2 := by
            rw [← Finset.sum_mul]
            unfold torMomNormSq
            ring
    calc ∑ a : Fin d.toNat, L ^ 2 * (2 * Real.pi * dist (t a) (0 : UnitAddCircle)) ^ 4 / 12
        = (L ^ 2 / 12) * ∑ a : Fin d.toNat, (2 * Real.pi * dist (t a) (0 : UnitAddCircle)) ^ 4 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
      _ ≤ (L ^ 2 / 12) * (torMomNormSq t) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = L ^ 2 * (torMomNormSq t) ^ 2 / 12 := by ring
  unfold rescaledDispersion multiW
  have hmulti : torMomNormSq t - L ^ 2 * (torMomNormSq t) ^ 2 / 12 ≤
      ∑ a : Fin d.toNat, scaleAvg n₀ s₀ (fun s =>
        ‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) t : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2) := by
    unfold torMomNormSq at hfour_sum ⊢
    linarith
  have hmulR := mul_le_mul_of_nonneg_left hmulti (sq_nonneg R)
  refine le_trans (le_of_eq ?_) hmulR
  have hR_ne : R ≠ 0 := hR.ne'
  dsimp only [L]
  field_simp

/-- Large-momentum lower bound on `rescaledDispersion` from the top dyadic scale block `2^{n₀-1} s₀`. -/
lemma rescaledDispersion_lower_topBlock (d : Dim) {R : ℝ} (hR : 0 < R)
    {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (hN2 : 2 ≤ 2 ^ (n₀ - 1) * s₀)
    (t : HubbardTexture.TorMom d.toNat) :
    (1 / (18 * Real.pi ^ 2 * (n₀ : ℝ))) *
        min ((R ^ 2 * torMomNormSq t) / (4 * d.toReal))
          (1 / (((2 : ℝ) ^ n₀ * (s₀ : ℝ)) / R) ^ 2) ≤
      rescaledDispersion d R n₀ s₀ t := by
  let N : ℕ := 2 ^ (n₀ - 1) * s₀
  have hN_ge2 : 2 ≤ N := hN2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h2N : (2 : ℝ) ^ n₀ * (s₀ : ℝ) = 2 * (N : ℝ) := by
    have hnat : 2 ^ n₀ * s₀ = 2 * N := by
      dsimp only [N]
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
    exact_mod_cast hnat
  -- Choose coordinate `a` maximizing `(2π dist(t_a, 0))²`.
  obtain ⟨a, -, ha_max⟩ := Finset.exists_max_image Finset.univ
    (fun b : Fin d.toNat => (2 * Real.pi * dist (t b) (0 : UnitAddCircle)) ^ 2) (fin_d_nonempty d)
  have ha_ge : torMomNormSq t ≤ d.toReal * (2 * Real.pi * dist (t a) (0 : UnitAddCircle)) ^ 2 := by
    unfold torMomNormSq
    calc ∑ b : Fin d.toNat, (2 * Real.pi * dist (t b) (0 : UnitAddCircle)) ^ 2
        ≤ ∑ _b : Fin d.toNat, (2 * Real.pi * dist (t a) (0 : UnitAddCircle)) ^ 2 :=
          Finset.sum_le_sum fun b hb => ha_max b hb
      _ = d.toReal * (2 * Real.pi * dist (t a) (0 : UnitAddCircle)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          cases d <;> norm_num [Dim.toReal, Dim.toNat]
  obtain ⟨r, hr_mem, hrcoe, hrdist⟩ := torMom_centered_rep t a
  let u : ℝ := 2 * Real.pi * r
  have hu_abs : |u| ≤ Real.pi := by
    dsimp only [u]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hr_abs : |r| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hr_mem.1], hr_mem.2⟩
    nlinarith [Real.pi_pos]
  have hu_sq : (2 * Real.pi * dist (t a) (0 : UnitAddCircle)) ^ 2 = u ^ 2 := by
    rw [hrdist]
    dsimp only [u]
    rw [mul_pow (2 * Real.pi) |r|, sq_abs, ← mul_pow]
  -- Mean cosine lower bound on `[N, 2N)` with explicit constant `1 / (18 π²)`.
  obtain ⟨l, hl, hshift⟩ := HubbardTexture.exists_shift N |u| hN_ge2 (abs_nonneg u) hu_abs
  have hsum_cos := HubbardTexture.sum_cos_ge N l |u| hl
  have hcos_abs : ∀ s : ℕ, Real.cos ((s : ℝ) * |u|) = Real.cos ((s : ℝ) * u) := by
    intro s
    rcases abs_choice u with h | h
    · rw [h]
    · rw [h, mul_neg, Real.cos_neg]
  simp only [hcos_abs] at hsum_cos
  rw [mul_pow, sq_abs, ← mul_pow] at hshift
  have hmean : (1 / (18 * Real.pi ^ 2)) * min (((N : ℝ) * u) ^ 2) 1 ≤
      1 / (N : ℝ) * ∑ s ∈ Finset.Ico N (2 * N), (2 - 2 * Real.cos ((s : ℝ) * u)) := by
    rw [one_div_mul_eq_div (N : ℝ), le_div_iff₀ hN_pos]
    refine le_trans ?_ hsum_cos
    have h4 := mul_le_mul_of_nonneg_left hshift (by positivity : 0 ≤ (N : ℝ) / 2)
    refine le_trans (le_of_eq ?_) h4
    field_simp
    ring
  -- Restrict `multiW` to coordinate `a` and top block `i = n₀ - 1`.
  have hblock :
      1 / (n₀ : ℝ) * (1 / (N : ℝ) *
        ∑ s ∈ Finset.Ico N (2 * N),
          ‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) t : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2) ≤
      multiW d n₀ s₀ t := by
    have hnn : ∀ b : Fin d.toNat, ∀ i ∈ Finset.range n₀,
        0 ≤ 1 / ((2 : ℝ) ^ i * (s₀ : ℝ)) *
          ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀),
            ‖(UnitAddTorus.mFourier (Pi.single b (s : ℤ)) t : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2 :=
      fun _ _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun b : Fin d.toNat => scaleAvg n₀ s₀ fun s =>
        ‖(UnitAddTorus.mFourier (Pi.single b (s : ℤ)) t : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2)
      (fun b _ => mul_nonneg (by positivity) (Finset.sum_nonneg (hnn b))) (Finset.mem_univ a))
    unfold scaleAvg
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (le_of_eq ?_)
      (Finset.single_le_sum (hnn a) (Finset.mem_range.mpr (by omega : n₀ - 1 < n₀)))
    have h3 : 2 ^ (n₀ - 1 + 1) * s₀ = 2 * N := by
      dsimp only [N]
      rw [pow_succ]
      ring
    rw [h3]
    have hN_cast : (N : ℝ) = (2 : ℝ) ^ (n₀ - 1) * (s₀ : ℝ) := by
      dsimp only [N]
      push_cast
      rfl
    rw [hN_cast]
  have hsum_div :
      1 / (4 * (N : ℝ) ^ 2) * ∑ s ∈ Finset.Ico N (2 * N), (2 - 2 * Real.cos ((s : ℝ) * u)) ≤
        ∑ s ∈ Finset.Ico N (2 * N),
          ‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) t : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs' => ?_
    rw [Finset.mem_Ico] at hs'
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hs_le : (s : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hs'.2.le
    rw [norm_sq_mFourier_single_sub_one a s t hrcoe, one_div_mul_eq_div]
    refine div_le_div_of_nonneg_left ?_ (by positivity) ?_
    · rw [HubbardTexture.two_sub_cos]; positivity
    · nlinarith
  have hW :
      1 / (n₀ : ℝ) * (1 / (4 * (N : ℝ) ^ 2) *
        ((1 / (18 * Real.pi ^ 2)) * min (((N : ℝ) * u) ^ 2) 1)) ≤ multiW d n₀ s₀ t := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hblock
    have h1 := mul_le_mul_of_nonneg_left hmean (by positivity : 0 ≤ 1 / (4 * (N : ℝ) ^ 2))
    have h2 := mul_le_mul_of_nonneg_left hsum_div (by positivity : 0 ≤ 1 / (N : ℝ))
    refine (h1.trans (le_of_eq ?_)).trans h2
    ring
  unfold rescaledDispersion
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hW (sq_nonneg R))
  have hd_pos : 0 < d.toReal := Sec1.dim_toReal_pos d
  have hn_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn
  rw [h2N]
  have hmin_cmp :
      min ((R ^ 2 * torMomNormSq t) / (4 * d.toReal)) (1 / ((2 * (N : ℝ)) / R) ^ 2) ≤
        (R ^ 2 / (4 * (N : ℝ) ^ 2)) * min (((N : ℝ) * u) ^ 2) 1 := by
    rcases min_choice (((N : ℝ) * u) ^ 2) 1 with hmin | hmin
    · rw [hmin]
      refine (min_le_left _ _).trans ?_
      have hcancel : (R ^ 2 / (4 * (N : ℝ) ^ 2)) * ((N : ℝ) * u) ^ 2 = R ^ 2 * u ^ 2 / 4 := by
        have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
        field_simp
      rw [hcancel, div_le_div_iff₀ (by positivity) (by positivity)]
      rw [hu_sq] at ha_ge
      have hmul := mul_le_mul_of_nonneg_left ha_ge (sq_nonneg R)
      nlinarith
    · rw [hmin, mul_one]
      refine (min_le_right _ _).trans (le_of_eq ?_)
      have hR_ne : R ≠ 0 := hR.ne'
      have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
      field_simp
      norm_num
  have hc_pos : 0 ≤ 1 / (18 * Real.pi ^ 2 * (n₀ : ℝ)) := by positivity
  refine (mul_le_mul_of_nonneg_left hmin_cmp hc_pos).trans (le_of_eq ?_)
  ring

/-- **Multiscale sublevel-ball coercivity** (`[14, Lemma 11.1]`): for any `n₀ ≥ 1` and threshold
`A ≥ 0`, once `2^{n₀} s₀ / R ≤ ε₀(d, n₀, A)` and `2 ≤ 2^{n₀-1} s₀`, every `t ∈ TorMom d` with
`R² multiW(t) ≤ A` lies in the `n₀`-independent physical momentum ball `R² |2π t|² ≤ 2 A`
(and hence `≤ 4 A`). -/
theorem rescaledDispersion_sublevel_ball (d : Dim) (n₀ : ℕ) (hn : 1 ≤ n₀)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (R : ℝ) (s₀ : ℕ), 0 < R → 1 ≤ s₀ → 2 ≤ 2 ^ (n₀ - 1) * s₀ →
        ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) / R ≤ ε₀ →
        ∀ t : HubbardTexture.TorMom d.toNat,
          rescaledDispersion d R n₀ s₀ t ≤ A →
            R ^ 2 * torMomNormSq t ≤ 2 * A := by
  have hd_pos : 0 < d.toReal := Sec1.dim_toReal_pos d
  have hn_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn
  let c : ℝ := 1 / (18 * Real.pi ^ 2)
  have hc_pos : 0 < c := by unfold c; positivity
  let A₁ : ℝ := A + 1
  have hA₁_pos : 0 < A₁ := by unfold A₁; linarith
  let Qmid : ℝ := (8 * d.toReal * (n₀ : ℝ) * A₁) / c
  have hQmid_pos : 0 < Qmid := by unfold Qmid; positivity
  let ε₀ : ℝ := min (Real.sqrt (6 / Qmid)) (Real.sqrt (c / (2 * (n₀ : ℝ) * A₁)))
  have hε₀_pos : 0 < ε₀ := by
    unfold ε₀
    exact lt_min (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨ε₀, hε₀_pos, fun R s₀ hR hs hN2 hε t hdisp => ?_⟩
  let ε : ℝ := ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) / R
  have hε_pos : 0 < ε := by unfold ε; positivity
  let Q : ℝ := R ^ 2 * torMomNormSq t
  have hQ_nn : 0 ≤ Q := mul_nonneg (sq_nonneg R)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rcases le_or_gt Q Qmid with hQ_small | hQ_large
  · -- Small/medium momentum regime: quartic Taylor remainder is at most `Q / 2`.
    have hquart := rescaledDispersion_lower_quartic d hR hn hs t
    change Q - (ε ^ 2 / 12) * Q ^ 2 ≤ rescaledDispersion d R n₀ s₀ t at hquart
    have hε_sq : ε ^ 2 ≤ 6 / Qmid := by
      have h1 : ε ≤ Real.sqrt (6 / Qmid) := hε.trans (min_le_left _ _)
      refine (pow_le_pow_left₀ hε_pos.le h1 2).trans ?_
      rw [Real.sq_sqrt (by positivity)]
    have hrem : (ε ^ 2 / 12) * Q ≤ 1 / 2 := by
      calc (ε ^ 2 / 12) * Q
          ≤ ((6 / Qmid) / 12) * Qmid :=
            mul_le_mul (div_le_div_of_nonneg_right hε_sq (by norm_num)) hQ_small hQ_nn (by positivity)
        _ = 1 / 2 := by
            have hQ_ne : Qmid ≠ 0 := hQmid_pos.ne'
            field_simp
            norm_num
    have hremQ : (ε ^ 2 / 12) * Q ^ 2 ≤ Q / 2 := by
      have h := mul_le_mul_of_nonneg_right hrem hQ_nn
      nlinarith
    linarith
  · -- Large momentum regime: top dyadic block forces `rescaledDispersion ≥ 2 (A + 1) > A`.
    exfalso
    have htop := rescaledDispersion_lower_topBlock d hR hn hs hN2 t
    have h1 : (2 * (n₀ : ℝ) * A₁) / c ≤ Q / (4 * d.toReal) := by
      have hQmid_div : Qmid / (4 * d.toReal) = (2 * (n₀ : ℝ) * A₁) / c := by
        unfold Qmid
        have hd_ne : d.toReal ≠ 0 := hd_pos.ne'
        field_simp
        ring
      rw [← hQmid_div]
      exact div_le_div_of_nonneg_right hQ_large.le (by positivity)
    have h2 : (2 * (n₀ : ℝ) * A₁) / c ≤ 1 / ε ^ 2 := by
      have hε_le : ε ≤ Real.sqrt (c / (2 * (n₀ : ℝ) * A₁)) := hε.trans (min_le_right _ _)
      have hε_sq : ε ^ 2 ≤ c / (2 * (n₀ : ℝ) * A₁) :=
        (pow_le_pow_left₀ hε_pos.le hε_le 2).trans (Real.sq_sqrt (by positivity)).le
      rw [le_div_iff₀ (by positivity : 0 < 2 * (n₀ : ℝ) * A₁)] at hε_sq
      rw [div_le_iff₀ hc_pos, one_div_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hε_pos)]
      linarith
    have hmin_ge : (2 * (n₀ : ℝ) * A₁) / c ≤ min (Q / (4 * d.toReal)) (1 / ε ^ 2) :=
      le_min h1 h2
    have hcoeff_eq : 1 / (18 * Real.pi ^ 2 * (n₀ : ℝ)) = c / (n₀ : ℝ) := by
      unfold c
      ring
    rw [hcoeff_eq] at htop
    have hlow : 2 * A₁ ≤ rescaledDispersion d R n₀ s₀ t := by
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hmin_ge (by positivity)).trans htop)
      have hc_ne : c ≠ 0 := hc_pos.ne'
      have hn_ne : (n₀ : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
    dsimp only [A₁] at hlow
    linarith

/-- Admissible-regime (`η₀, μ₀`) formulation of `[14, Lemma 11.1]` matching the quantifier order
of `lemma_4_1`. -/
theorem rescaledDispersion_sublevel_ball_admissible (d : Dim) (n₀ : ℕ) (hn : 1 ≤ n₀)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ R : ℝ) (s₀ : ℕ),
        0 < μ → μ ≤ μ₀ → 0 < R → 1 ≤ s₀ →
        η / 2 ≤ Real.sqrt μ * ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) →
        Real.sqrt μ * ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) ≤ η →
        kappaConst d / 2 ≤ R ^ 2 * μ →
        ∀ t : HubbardTexture.TorMom d.toNat,
          rescaledDispersion d R n₀ s₀ t ≤ A →
            R ^ 2 * torMomNormSq t ≤ 4 * A := by
  obtain ⟨ε₀, hε₀, Hε⟩ := rescaledDispersion_sublevel_ball d n₀ hn hA
  have hκ : 0 < kappaConst d := Sec1.kappaConst_pos d
  let η₀ : ℝ := ε₀ * Real.sqrt (kappaConst d / 2)
  have hη₀ : 0 < η₀ := by unfold η₀; positivity
  refine ⟨η₀, hη₀, fun η hη hη_le => ⟨(η / 8) ^ 2, by positivity, ?_⟩⟩
  intro μ R s₀ hμ hμ_le hR hs hlo hhi hκ_lo t hdisp
  have hN2 : 2 ≤ 2 ^ (n₀ - 1) * s₀ := by
    let N : ℕ := 2 ^ (n₀ - 1) * s₀
    have h2N : (2 : ℝ) ^ n₀ * (s₀ : ℝ) = 2 * (N : ℝ) := by
      have : 2 ^ n₀ * s₀ = 2 * N := by
        dsimp only [N]
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
      exact_mod_cast this
    have hsq_le : Real.sqrt μ ≤ η / 8 := by
      rw [Real.sqrt_le_left (by positivity)]
      exact hμ_le
    rw [h2N] at hlo
    have hN_real : (2 : ℝ) ≤ (N : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hsq_le (by positivity : 0 ≤ 2 * (N : ℝ))
      nlinarith
    exact_mod_cast hN_real
  have hε : ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) / R ≤ ε₀ := by
    have hRμ : Real.sqrt (kappaConst d / 2) ≤ R * Real.sqrt μ := by
      have h1 := Real.sqrt_le_sqrt hκ_lo
      rwa [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le] at h1
    have hsqμ_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
    rw [div_le_iff₀ hR]
    have hmul1 : Real.sqrt μ * ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) ≤ ε₀ * (R * Real.sqrt μ) := by
      calc Real.sqrt μ * ((2 : ℝ) ^ n₀ * (s₀ : ℝ))
          ≤ η := hhi
        _ ≤ ε₀ * Real.sqrt (kappaConst d / 2) := hη_le
        _ ≤ ε₀ * (R * Real.sqrt μ) := mul_le_mul_of_nonneg_left hRμ hε₀.le
    nlinarith
  linarith [Hε R s₀ hR hs hN2 hε t hdisp]

end MultiscaleCoercivity

section HighEnergyCutoffs

/-- Specification of a smooth high-energy cutoff `ϑ : ℝ → ℝ` vanishing on `(-∞, b₀]`, equal to `1`
on `[b₁, ∞)`, and valued in `[0, 1]`, with `0 < b₀ < b₁`. -/
structure IsHighEnergyCutoff (ϑ : ℝ → ℝ) (b₀ b₁ : ℝ) : Prop where
  b₀_pos : 0 < b₀
  b₀_lt_b₁ : b₀ < b₁
  smooth : ContDiff ℝ ∞ ϑ
  nonneg : ∀ u, 0 ≤ ϑ u
  le_one : ∀ u, ϑ u ≤ 1
  eq_zero_of_le : ∀ u ≤ b₀, ϑ u = 0
  eq_one_of_ge : ∀ u, b₁ ≤ u → ϑ u = 1

/-- Smooth cutoff transitioning from `0` on `(-∞, b₀]` to `1` on `[2 b₀, ∞)` for any `b₀ > 0`. -/
def smoothCutoffFrom (b₀ : ℝ) (u : ℝ) : ℝ :=
  Real.smoothTransition ((u - b₀) / b₀)

lemma isHighEnergyCutoff_smoothCutoffFrom {b₀ : ℝ} (hb₀ : 0 < b₀) :
    IsHighEnergyCutoff (smoothCutoffFrom b₀) b₀ (2 * b₀) where
  b₀_pos := hb₀
  b₀_lt_b₁ := by linarith
  smooth := Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const b₀)
  nonneg _ := Real.smoothTransition.nonneg _
  le_one _ := Real.smoothTransition.le_one _
  eq_zero_of_le u hu :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hb₀.le)
  eq_one_of_ge u hu := by
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div hb₀]
    linarith

/-- Smooth high-energy cutoff `ϑ` vanishing on `(-∞, 2 κ_d + 1]` and equal to `1` on
`[4 κ_d + 2, ∞)`, separated by `δ₀ = 1` from the full `lemma_4_1` spectral window
`R² μ ∈ [κ_d / 2, 2 κ_d]`. -/
def highEnergyCutoff (d : Dim) : ℝ → ℝ :=
  smoothCutoffFrom (2 * kappaConst d + 1)

lemma isHighEnergyCutoff_highEnergyCutoff (d : Dim) :
    IsHighEnergyCutoff (highEnergyCutoff d) (2 * kappaConst d + 1) (4 * kappaConst d + 2) := by
  have hκ : 0 < kappaConst d := Sec1.kappaConst_pos d
  unfold highEnergyCutoff
  have h2 : 4 * kappaConst d + 2 = 2 * (2 * kappaConst d + 1) := by ring
  rw [h2]
  exact isHighEnergyCutoff_smoothCutoffFrom (by positivity)

/-- Smooth high-energy cutoff matching the display thresholds `(-∞, κ_d + 1]` and `[2 κ_d + 2, ∞)`
of Section 4.1 (applicable whenever `R² μ ≤ κ_d + 1/2`, as holds eventually when `κ_R → κ_d`). -/
def paperHighEnergyCutoff (d : Dim) : ℝ → ℝ :=
  smoothCutoffFrom (kappaConst d + 1)

lemma isHighEnergyCutoff_paperHighEnergyCutoff (d : Dim) :
    IsHighEnergyCutoff (paperHighEnergyCutoff d) (kappaConst d + 1) (2 * kappaConst d + 2) := by
  have hκ : 0 < kappaConst d := Sec1.kappaConst_pos d
  unfold paperHighEnergyCutoff
  have h2 : 2 * kappaConst d + 2 = 2 * (kappaConst d + 1) := by ring
  rw [h2]
  exact isHighEnergyCutoff_smoothCutoffFrom (by positivity)

/-- High-energy inverse-square-root profile `ϕ(u) = ϑ(u) (u - κ_R)^{-1/2}` (extended by `0` where
`ϑ(u) = 0`). -/
def highEnergyPhi (ϑ : ℝ → ℝ) (κR : ℝ) (u : ℝ) : ℝ :=
  if ϑ u = 0 then 0 else ϑ u * (u - κR) ^ (-(1 / 2 : ℝ))

lemma highEnergyPhi_eq_zero_of_le {ϑ : ℝ → ℝ} {b₀ b₁ : ℝ}
    (hϑ : IsHighEnergyCutoff ϑ b₀ b₁) (κR : ℝ) {u : ℝ} (hu : u ≤ b₀) :
    highEnergyPhi ϑ κR u = 0 := by
  simp [highEnergyPhi, hϑ.eq_zero_of_le u hu]

lemma highEnergyPhi_eq_mul_of_gt {ϑ : ℝ → ℝ} (κR : ℝ) (u : ℝ) :
    highEnergyPhi ϑ κR u = ϑ u * (u - κR) ^ (-(1 / 2 : ℝ)) := by
  unfold highEnergyPhi
  split_ifs with h0
  · simp [h0]
  · rfl

lemma contDiff_highEnergyPhi {ϑ : ℝ → ℝ} {b₀ b₁ κR δ₀ : ℝ}
    (hϑ : IsHighEnergyCutoff ϑ b₀ b₁) (hδ₀ : 0 < δ₀) (hκ : κR ≤ b₀ - δ₀) :
    ContDiff ℝ ∞ (highEnergyPhi ϑ κR) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  rcases lt_or_ge u b₀ with hu_lt | hu_ge
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hu_lt] with v hv
    exact highEnergyPhi_eq_zero_of_le hϑ κR hv.le
  · have hu_gt : b₀ - δ₀ / 2 < u := by linarith
    have hfun : ContDiffAt ℝ ∞ (fun v : ℝ => ϑ v * (v - κR) ^ (-(1 / 2 : ℝ))) u := by
      refine hϑ.smooth.contDiffAt.mul ?_
      exact (contDiffAt_id.sub contDiffAt_const).rpow_const_of_ne (by dsimp only [id]; linarith)
    refine hfun.congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall (highEnergyPhi_eq_mul_of_gt κR)

/-- Uniform weighted derivative bounds on `1 - ϑ`: for every `n`, there is `C_n ≥ 0` depending only
on `(ϑ, b₁, n)` such that `|(1 - ϑ)^{(j)}(u)| ≤ C_n (1 + u)^{-1/2 - j}` for all `j ≤ n` and `u ≥ 0`. -/
lemma one_sub_cutoff_weighted_deriv_bounds {ϑ : ℝ → ℝ} {b₀ b₁ : ℝ}
    (hϑ : IsHighEnergyCutoff ϑ b₀ b₁) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ j ≤ n, ∀ u : ℝ, 0 ≤ u →
        |iteratedDeriv j (fun v => 1 - ϑ v) u| ≤ C * (1 + u) ^ (-(1 / 2 : ℝ) - (j : ℝ)) := by
  have hb₁_pos : 0 < b₁ := lt_trans hϑ.b₀_pos hϑ.b₀_lt_b₁
  let g : ℝ → ℝ := fun v => 1 - ϑ v
  have hg_smooth : ContDiff ℝ ∞ g := contDiff_const.sub hϑ.smooth
  have heach : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ u : ℝ, 0 ≤ u →
      |iteratedDeriv j g u| ≤ Cj * (1 + u) ^ (-(1 / 2 : ℝ) - (j : ℝ)) := by
    intro j
    have hcont : Continuous (fun v : ℝ => |iteratedDeriv j g v|) := by
      have hd : ContDiff ℝ ∞ (iteratedDeriv j g) := by
        rw [iteratedDeriv_eq_iterate]
        exact hg_smooth.iterate_deriv j
      exact hd.continuous.abs
    obtain ⟨Mj, hMj⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (0 : ℝ) b₁) hcont.continuousOn
    let M' : ℝ := max Mj 0
    have hM'_nn : 0 ≤ M' := le_max_right _ _
    let Cj : ℝ := M' * (1 + b₁) ^ ((1 / 2 : ℝ) + (j : ℝ))
    refine ⟨Cj, by unfold Cj; positivity, fun u hu => ?_⟩
    rcases le_or_gt u b₁ with hu_le | hu_gt
    · have h1 : |iteratedDeriv j g u| ≤ M' := by
        have hmem : u ∈ Set.Icc (0 : ℝ) b₁ := ⟨hu, hu_le⟩
        have hb := hMj u hmem
        rw [Real.norm_of_nonneg (abs_nonneg _)] at hb
        exact hb.trans (le_max_left _ _)
      have hpow_ge : 1 ≤ (1 + b₁) ^ ((1 / 2 : ℝ) + (j : ℝ)) *
          (1 + u) ^ (-(1 / 2 : ℝ) - (j : ℝ)) := by
        have hdiv_ge : 1 ≤ (1 + b₁) / (1 + u) :=
          (one_le_div (by positivity)).mpr (by linarith)
        have hexp_nn : 0 ≤ (1 / 2 : ℝ) + (j : ℝ) := by positivity
        have hrpow := Real.rpow_le_rpow zero_le_one hdiv_ge hexp_nn
        rw [Real.one_rpow, Real.div_rpow (by positivity) (by positivity),
          div_eq_mul_inv, ← Real.rpow_neg (by positivity)] at hrpow
        have hexp : -((1 / 2 : ℝ) + (j : ℝ)) = -(1 / 2 : ℝ) - (j : ℝ) := by ring
        rwa [hexp] at hrpow
      calc |iteratedDeriv j g u|
          ≤ M' * 1 := by linarith
        _ ≤ M' * ((1 + b₁) ^ ((1 / 2 : ℝ) + (j : ℝ)) *
              (1 + u) ^ (-(1 / 2 : ℝ) - (j : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow_ge hM'_nn
        _ = Cj * (1 + u) ^ (-(1 / 2 : ℝ) - (j : ℝ)) := by unfold Cj; ring
    · have hzero_on : Set.EqOn g (fun _ => (0 : ℝ)) (Set.Ioi b₁) := by
        intro v hv
        dsimp only [g]
        rw [hϑ.eq_one_of_ge v (le_of_lt hv), sub_self]
      have hderiv_zero := hzero_on.iteratedDeriv_of_isOpen isOpen_Ioi j hu_gt
      have hconst_zero : iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) u = 0 := by
        cases j <;> simp
      rw [hderiv_zero, hconst_zero, abs_zero]
      have hCj_nn : 0 ≤ Cj := mul_nonneg hM'_nn (Real.rpow_nonneg (by positivity) _)
      exact mul_nonneg hCj_nn (Real.rpow_nonneg (by positivity) _)
  choose Cfn hCfn_nn hCfn using heach
  let C : ℝ := ∑ j ∈ Finset.range (n + 1), Cfn j
  refine ⟨C, Finset.sum_nonneg fun j _ => hCfn_nn j, fun j hj u hu => ?_⟩
  refine (hCfn j u hu).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
  exact Finset.single_le_sum (fun k _ => hCfn_nn k) (Finset.mem_range.mpr (by omega))

/-- Uniform weighted derivative bounds on `highEnergyPhi ϑ κR`: for every `n`, there is `C_n ≥ 0`
depending ONLY on `(ϑ, b₀, b₁, δ₀, n)` — completely independent of `κR ∈ [0, b₀ - δ₀]` — such
that `|(highEnergyPhi ϑ κR)^{(j)}(u)| ≤ C_n (1 + u)^{-1/2 - j}` for all `j ≤ n` and `u ≥ 0`. -/
lemma highEnergyPhi_weighted_deriv_bounds {ϑ : ℝ → ℝ} {b₀ b₁ δ₀ : ℝ}
    (hϑ : IsHighEnergyCutoff ϑ b₀ b₁) (hδ₀ : 0 < δ₀) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ κR : ℝ, 0 ≤ κR → κR ≤ b₀ - δ₀ →
        ∀ j ≤ n, ∀ u : ℝ, 0 ≤ u →
          |iteratedDeriv j (highEnergyPhi ϑ κR) u| ≤
            C * (1 + u) ^ (-(1 / 2 : ℝ) - (j : ℝ)) := by
  have hb₁_pos : 0 < b₁ := lt_trans hϑ.b₀_pos hϑ.b₀_lt_b₁
  -- Step 1: `κR`-independent bounds `|ϑ^{(i)}(u)| ≤ A_i (1 + u)^{-i}` for all `u ≥ 0`.
  have hϑ_bounds : ∀ i : ℕ, ∃ Ai : ℝ, 0 ≤ Ai ∧ ∀ u : ℝ, 0 ≤ u →
      |iteratedDeriv i ϑ u| ≤ Ai * (1 + u) ^ (-(i : ℝ)) := by
    intro i
    cases i with
    | zero =>
      refine ⟨1, zero_le_one, fun u _ => ?_⟩
      simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
      rw [abs_of_nonneg (hϑ.nonneg u)]
      exact hϑ.le_one u
    | succ k =>
      have hcont : Continuous (fun v : ℝ => |iteratedDeriv (k + 1) ϑ v|) := by
        have hd : ContDiff ℝ ∞ (iteratedDeriv (k + 1) ϑ) := by
          rw [iteratedDeriv_eq_iterate]
          exact hϑ.smooth.iterate_deriv (k + 1)
        exact hd.continuous.abs
      obtain ⟨Mi, hMi⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc (0 : ℝ) b₁) hcont.continuousOn
      let M' : ℝ := max Mi 0
      have hM'_nn : 0 ≤ M' := le_max_right _ _
      let Ai : ℝ := M' * (1 + b₁) ^ ((k + 1 : ℕ) : ℝ)
      have hAi_nn : 0 ≤ Ai := mul_nonneg hM'_nn (Real.rpow_nonneg (by positivity) _)
      refine ⟨Ai, hAi_nn, fun u hu => ?_⟩
      rcases le_or_gt u b₁ with hu_le | hu_gt
      · have h1 : |iteratedDeriv (k + 1) ϑ u| ≤ M' := by
          have hb := hMi u ⟨hu, hu_le⟩
          rw [Real.norm_of_nonneg (abs_nonneg _)] at hb
          exact hb.trans (le_max_left _ _)
        have hpow_ge : 1 ≤ (1 + b₁) ^ ((k + 1 : ℕ) : ℝ) * (1 + u) ^ (-((k + 1 : ℕ) : ℝ)) := by
          have hdiv_ge : 1 ≤ (1 + b₁) / (1 + u) :=
            (one_le_div (by positivity)).mpr (by linarith)
          have hrpow := Real.rpow_le_rpow zero_le_one hdiv_ge (Nat.cast_nonneg (k + 1))
          rw [Real.one_rpow, Real.div_rpow (by positivity) (by positivity),
            div_eq_mul_inv, ← Real.rpow_neg (by positivity)] at hrpow
          exact hrpow
        calc |iteratedDeriv (k + 1) ϑ u|
            ≤ M' * 1 := by linarith
          _ ≤ M' * ((1 + b₁) ^ ((k + 1 : ℕ) : ℝ) * (1 + u) ^ (-((k + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hpow_ge hM'_nn
          _ = Ai * (1 + u) ^ (-((k + 1 : ℕ) : ℝ)) := by dsimp only [Ai]; ring
      · have hone_on : Set.EqOn ϑ (fun _ => (1 : ℝ)) (Set.Ioi b₁) :=
          fun v hv => hϑ.eq_one_of_ge v (le_of_lt hv)
        simp only [hone_on.iteratedDeriv_of_isOpen isOpen_Ioi (k + 1) hu_gt,
          iteratedDeriv_const, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, abs_zero]
        exact mul_nonneg hAi_nn (Real.rpow_nonneg (by positivity) _)
  choose Afn hAfn_nn hAfn using hϑ_bounds
  -- Step 2: Explicit `κR`-independent constant for each `j`.
  let γ : ℝ := δ₀ / (1 + b₀)
  have hγ_pos : 0 < γ := div_pos hδ₀ (by linarith [hϑ.b₀_pos])
  let Bfn : ℕ → ℝ := fun m =>
    |(descPochhammer ℝ m).eval (-(1 / 2 : ℝ))| * γ ^ (-(1 / 2 : ℝ) - (m : ℝ))
  have hBfn_nn : ∀ m, 0 ≤ Bfn m := fun m =>
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hγ_pos.le _)
  let Cfn : ℕ → ℝ := fun j =>
    ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Afn i * Bfn (j - i)
  have hCfn_nn : ∀ j, 0 ≤ Cfn j := fun j =>
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hAfn_nn i)) (hBfn_nn _)
  let C : ℝ := ∑ j ∈ Finset.range (n + 1), Cfn j
  refine ⟨C, Finset.sum_nonneg fun j _ => hCfn_nn j, fun κR hκ0 hκ_hi j hj u hu => ?_⟩
  have hCj_le_C : Cfn j ≤ C :=
    Finset.single_le_sum (fun k _ => hCfn_nn k) (Finset.mem_range.mpr (by omega))
  suffices hpt : |iteratedDeriv j (highEnergyPhi ϑ κR) u| ≤
      Cfn j * (1 + u) ^ (-(1 / 2 : ℝ) - (j : ℝ)) by
    exact hpt.trans (mul_le_mul_of_nonneg_right hCj_le_C (Real.rpow_nonneg (by positivity) _))
  rcases lt_or_ge u b₀ with hu_lt | hu_ge
  · -- Below `b₀`, `highEnergyPhi ϑ κR` vanishes on the open interval `(-∞, b₀)`.
    have hzero_on : Set.EqOn (highEnergyPhi ϑ κR) (fun _ => (0 : ℝ)) (Set.Iio b₀) :=
      fun v hv => highEnergyPhi_eq_zero_of_le hϑ κR (le_of_lt hv)
    rw [hzero_on.iteratedDeriv_of_isOpen isOpen_Iio j hu_lt]
    have h0 : iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) u = 0 := by
      cases j <;> simp
    rw [h0, abs_zero]
    exact mul_nonneg (hCfn_nn j) (Real.rpow_nonneg (by positivity) _)
  · -- For `u ≥ b₀`, `u - κR ≥ γ (1 + u) > 0` and `highEnergyPhi` is the smooth product.
    have hlin : γ * (1 + u) ≤ u - κR := by
      dsimp only [γ]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hϑ.b₀_pos] : 0 < 1 + b₀)]
      have hb₀_sub_δ : 0 ≤ b₀ - δ₀ := by linarith
      have hident : (u - (b₀ - δ₀)) * (1 + b₀) - δ₀ * (1 + u) =
          (1 + (b₀ - δ₀)) * (u - b₀) := by ring
      have hprod_nn : 0 ≤ (1 + (b₀ - δ₀)) * (u - b₀) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hmul_eq : highEnergyPhi ϑ κR = fun v : ℝ => ϑ v * (v - κR) ^ (-(1 / 2 : ℝ)) :=
      funext (highEnergyPhi_eq_mul_of_gt κR)
    have hrpow_at : ContDiffAt ℝ (j : ℕ) (fun v : ℝ => (v - κR) ^ (-(1 / 2 : ℝ))) u :=
      (contDiffAt_id.sub contDiffAt_const).rpow_const_of_ne (by dsimp only [id]; linarith [hγ_pos, hlin])
    have hϑ_at : ContDiffAt ℝ (j : ℕ) ϑ u :=
      (hϑ.smooth.of_le (by simp)).contDiffAt
    rw [hmul_eq]
    change |iteratedDeriv j (ϑ * fun v : ℝ => (v - κR) ^ (-(1 / 2 : ℝ))) u| ≤ _
    rw [iteratedDeriv_mul hϑ_at hrpow_at]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    dsimp only [Cfn]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_le : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    let m : ℕ := j - i
    have hrpow_deriv : iteratedDeriv m (fun v : ℝ => (v - κR) ^ (-(1 / 2 : ℝ))) u =
        (descPochhammer ℝ m).eval (-(1 / 2 : ℝ)) * (u - κR) ^ (-(1 / 2 : ℝ) - (m : ℝ)) := by
      have hshift := congrFun
        (iteratedDeriv_comp_sub_const m (fun z : ℝ => z ^ (-(1 / 2 : ℝ))) κR) u
      rw [hshift, iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const]
    have hrpow_bound :
        |iteratedDeriv m (fun v : ℝ => (v - κR) ^ (-(1 / 2 : ℝ))) u| ≤
          Bfn m * (1 + u) ^ (-(1 / 2 : ℝ) - (m : ℝ)) := by
      rw [hrpow_deriv, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (by linarith [hγ_pos, hlin]) _)]
      dsimp only [Bfn]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hexp_neg : -(1 / 2 : ℝ) - (m : ℝ) ≤ 0 := by
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      have hanti := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < γ * (1 + u)) hlin hexp_neg
      rw [Real.mul_rpow hγ_pos.le (by positivity)] at hanti
      exact hanti
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (j.choose i))]
    calc (j.choose i : ℝ) * |iteratedDeriv i ϑ u| *
            |iteratedDeriv m (fun v : ℝ => (v - κR) ^ (-(1 / 2 : ℝ))) u|
        ≤ (j.choose i : ℝ) * (Afn i * (1 + u) ^ (-(i : ℝ))) *
            (Bfn m * (1 + u) ^ (-(1 / 2 : ℝ) - (m : ℝ))) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left (hAfn i u hu) (Nat.cast_nonneg _))
            hrpow_bound (abs_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (hAfn_nn i) (Real.rpow_nonneg (by positivity) _)))
      _ = (j.choose i : ℝ) * Afn i * Bfn m *
            ((1 + u) ^ (-(i : ℝ)) * (1 + u) ^ (-(1 / 2 : ℝ) - (m : ℝ))) := by ring
      _ = (j.choose i : ℝ) * Afn i * Bfn m * (1 + u) ^ (-(1 / 2 : ℝ) - (j : ℝ)) := by
          congr 1
          rw [← Real.rpow_add (by positivity : 0 < 1 + u)]
          congr 1
          have hm : (m : ℝ) = (j : ℝ) - (i : ℝ) := by
            dsimp only [m]
            exact Nat.cast_sub hi_le
          rw [hm]
          ring

end HighEnergyCutoffs

section OneDimWeightedCompositionAndProduct

lemma clm_iteratedDeriv_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (n : ℕ) {f : ℝ → E} (hf : ContDiff ℝ (n : ℕ) f) (x : ℝ) :
    iteratedDeriv n (fun w => L (f w)) x = L (iteratedDeriv n f x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hfn : ContDiff ℝ (n : ℕ) f := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have hcongr : iteratedDeriv n (fun w => L (f w)) = fun w => L (iteratedDeriv n f w) :=
      funext (ih hfn)
    rw [iteratedDeriv_succ, hcongr, iteratedDeriv_succ]
    have hdiff : ContDiff ℝ (1 : ℕ) (iteratedDeriv n f) := by
      rw [iteratedDeriv_eq_iterate]
      exact ContDiff.iterate_deriv' 1 n (by simpa [add_comm] using hf)
    exact (L.hasFDerivAt.comp_hasDerivAt x
      (hdiff.differentiable (by norm_num) x).hasDerivAt).deriv

lemma contDiff_iteratedDeriv_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × ℝ → E} (hΦ : ContDiff ℝ ∞ Φ) (k : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => iteratedDeriv k (fun u : ℝ => Φ (u, p.2)) p.1) := by
  induction k with
  | zero =>
    simpa using hΦ
  | succ k ih =>
    let Ψ : ℝ × ℝ → E := fun p => iteratedDeriv k (fun u : ℝ => Φ (u, p.2)) p.1
    have hEq : (fun p : ℝ × ℝ => iteratedDeriv (k + 1) (fun u : ℝ => Φ (u, p.2)) p.1) =
        fun p : ℝ × ℝ => (fderiv ℝ Ψ p : (ℝ × ℝ) →L[ℝ] E) ((1 : ℝ), (0 : ℝ)) := by
      funext p
      rw [iteratedDeriv_succ]
      change deriv (fun v : ℝ => Ψ (v, p.2)) p.1 = fderiv ℝ Ψ p ((1 : ℝ), (0 : ℝ))
      have hΨ_diff : DifferentiableAt ℝ Ψ (p.1, p.2) :=
        ih.differentiable (by simp) (p.1, p.2)
      have hγ : HasDerivAt (fun v : ℝ => (v, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact (hΨ_diff.hasFDerivAt.comp_hasDerivAt p.1 hγ).deriv
    rw [hEq]
    exact (ih.contDiff_fderiv_apply (m := ∞) (by simp)).comp
      (contDiff_id.prodMk (contDiff_const (c := ((1 : ℝ), (0 : ℝ)))))

/-- **Weighted 1D composition bound**: if `f : ℝ → ℝ` is `C^∞` with `f ≥ 0` and
`|f^{(k)}(w)| ≤ 2 (1 + f(w))` for all `k ≥ 1`, then for every `n : ℕ`, `α ∈ ℝ`, and `C^∞` function
`g : ℝ → ℝ` satisfying `|g^{(j)}(u)| ≤ C (1 + u)^{α - j}` on `[0, ∞)` (`j ≤ n`), we have
`|(g ∘ f)^{(n)}(w)| ≤ 2^{n²} C (1 + f(w))^α`. -/
theorem iteratedDeriv_comp_weighted_bound
    {f : ℝ → ℝ} (hf_smooth : ContDiff ℝ ∞ f) (hf_nn : ∀ w, 0 ≤ f w)
    (hf_deriv : ∀ k : ℕ, 1 ≤ k → ∀ w, |iteratedDeriv k f w| ≤ 2 * (1 + f w))
    (n : ℕ) :
    ∀ (α C : ℝ) (g : ℝ → ℝ), 0 ≤ C → ContDiff ℝ ∞ g →
      (∀ j ≤ n, ∀ u : ℝ, 0 ≤ u → |iteratedDeriv j g u| ≤ C * (1 + u) ^ (α - (j : ℝ))) →
      ∀ w : ℝ, |iteratedDeriv n (g ∘ f) w| ≤ (2 : ℝ) ^ (n ^ 2) * C * (1 + f w) ^ α := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      intro α C g _ _ hgb w
      have h0 := hgb 0 le_rfl (f w) (hf_nn w)
      simpa using h0
    | succ m =>
      intro α C g hC hg_smooth hgb w
      let g' : ℝ → ℝ := deriv g
      have hg'_smooth : ContDiff ℝ ∞ g' := (contDiff_infty_iff_deriv.mp hg_smooth).2
      have hf'_smooth : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf_smooth).2
      have hderiv_comp : deriv (g ∘ f) = (g' ∘ f) * deriv f := by
        funext v
        change deriv (g ∘ f) v = deriv g (f v) * deriv f v
        exact deriv_comp v (hg_smooth.differentiable (by simp) (f v))
          (hf_smooth.differentiable (by simp) v)
      rw [iteratedDeriv_succ', hderiv_comp]
      have h1_at : ContDiffAt ℝ (m : ℕ) (g' ∘ f) w :=
        ((hg'_smooth.comp hf_smooth).of_le (by simp)).contDiffAt
      have h2_at : ContDiffAt ℝ (m : ℕ) (deriv f) w :=
        (hf'_smooth.of_le (by simp)).contDiffAt
      rw [iteratedDeriv_mul h1_at h2_at]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1fw : 0 < 1 + f w := by linarith [hf_nn w]
      have hterm : ∀ i ∈ Finset.range (m + 1),
          |(m.choose i : ℝ) * iteratedDeriv i (g' ∘ f) w * iteratedDeriv (m - i) (deriv f) w| ≤
            (m.choose i : ℝ) * (2 * (2 : ℝ) ^ (m ^ 2) * C * (1 + f w) ^ α) := by
        intro i hi
        have hi_le : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have hi_lt : i < m + 1 := Nat.lt_succ_of_le hi_le
        have hg'_b : ∀ j ≤ i, ∀ u : ℝ, 0 ≤ u →
            |iteratedDeriv j g' u| ≤ C * (1 + u) ^ ((α - 1) - (j : ℝ)) := by
          intro j hj u hu
          change |iteratedDeriv j (deriv g) u| ≤ _
          rw [← iteratedDeriv_succ']
          have hsub : (α - 1) - (j : ℝ) = α - ((j + 1 : ℕ) : ℝ) := by
            push_cast
            ring
          rw [hsub]
          exact hgb (j + 1) (by omega) u hu
        have h_g'f := ih i hi_lt (α - 1) C g' hC hg'_smooth hg'_b w
        have h_f' : |iteratedDeriv (m - i) (deriv f) w| ≤ 2 * (1 + f w) := by
          rw [← iteratedDeriv_succ']
          exact hf_deriv (m - i + 1) (by omega) w
        have hpow_i : (2 : ℝ) ^ (i ^ 2) ≤ (2 : ℝ) ^ (m ^ 2) :=
          pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hi_le 2)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (m.choose i))]
        calc (m.choose i : ℝ) * |iteratedDeriv i (g' ∘ f) w| * |iteratedDeriv (m - i) (deriv f) w|
            ≤ (m.choose i : ℝ) * ((2 : ℝ) ^ (i ^ 2) * C * (1 + f w) ^ (α - 1)) *
                (2 * (1 + f w)) := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_left h_g'f (Nat.cast_nonneg _))
                h_f' (abs_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _)
                  (mul_nonneg (mul_nonneg (by positivity) hC) (Real.rpow_nonneg h1fw.le _)))
          _ ≤ (m.choose i : ℝ) * ((2 : ℝ) ^ (m ^ 2) * C * (1 + f w) ^ (α - 1)) *
                (2 * (1 + f w)) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hpow_i hC)
                    (Real.rpow_nonneg h1fw.le _))
                  (Nat.cast_nonneg _))
                (by positivity)
          _ = (m.choose i : ℝ) * (2 * (2 : ℝ) ^ (m ^ 2) * C *
                ((1 + f w) ^ (α - 1) * (1 + f w) ^ (1 : ℝ))) := by
              rw [Real.rpow_one]
              ring
          _ = (m.choose i : ℝ) * (2 * (2 : ℝ) ^ (m ^ 2) * C * (1 + f w) ^ α) := by
              rw [← Real.rpow_add h1fw, show (α - 1) + 1 = α by ring]
      calc ∑ i ∈ Finset.range (m + 1),
              |(m.choose i : ℝ) * iteratedDeriv i (g' ∘ f) w * iteratedDeriv (m - i) (deriv f) w|
          ≤ ∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * (2 * (2 : ℝ) ^ (m ^ 2) * C * (1 + f w) ^ α) :=
            Finset.sum_le_sum hterm
        _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) *
              (2 * (2 : ℝ) ^ (m ^ 2) * C * (1 + f w) ^ α) :=
            (Finset.sum_mul _ _ _).symm
        _ = (2 : ℝ) ^ (m ^ 2 + m + 1) * C * (1 + f w) ^ α := by
            have hchoose : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) = (2 : ℝ) ^ m := by
              exact_mod_cast Nat.sum_range_choose m
            rw [hchoose, pow_add, pow_add, pow_one]
            ring
        _ ≤ (2 : ℝ) ^ ((m + 1) ^ 2) * C * (1 + f w) ^ α := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ?_ hC) (Real.rpow_nonneg h1fw.le _)
            exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

private lemma abs_iteratedDeriv_cos_sin_le_one (k : ℕ) :
    (∀ x : ℝ, |iteratedDeriv k Real.cos x| ≤ 1) ∧
    (∀ x : ℝ, |iteratedDeriv k Real.sin x| ≤ 1) := by
  induction k with
  | zero =>
    exact ⟨fun x => by simpa using Real.abs_cos_le_one x,
      fun x => by simpa using Real.abs_sin_le_one x⟩
  | succ k ih =>
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [iteratedDeriv_succ', show deriv Real.cos = -Real.sin from funext fun _ => Real.deriv_cos,
        iteratedDeriv_neg, abs_neg]
      exact ih.2 x
    · rw [iteratedDeriv_succ', Real.deriv_sin]
      exact ih.1 x

private lemma iteratedDeriv_cexp_real_mul_I (k : ℕ) (r₀ : ℝ) :
    iteratedDeriv k (fun w : ℝ => Complex.exp (((r₀ * w : ℝ) : ℂ) * Complex.I)) =
      fun w : ℝ => ((r₀ : ℂ) * Complex.I) ^ k * Complex.exp (((r₀ * w : ℝ) : ℂ) * Complex.I) := by
  induction k with
  | zero =>
    funext w
    simp
  | succ k ih =>
    funext w
    rw [iteratedDeriv_succ, ih]
    have hd : HasDerivAt (fun v : ℝ => Complex.exp (((r₀ * v : ℝ) : ℂ) * Complex.I))
        (((r₀ : ℂ) * Complex.I) * Complex.exp (((r₀ * w : ℝ) : ℂ) * Complex.I)) w := by
      have hlin : HasDerivAt (fun v : ℝ => (((r₀ * v : ℝ) : ℂ) * Complex.I))
          ((r₀ : ℂ) * Complex.I) w := by
        have h1 : HasDerivAt (fun v : ℝ => (r₀ * v : ℝ)) r₀ w := by
          simpa using (hasDerivAt_id w).const_mul r₀
        have h2 : HasDerivAt (fun v : ℝ => ((r₀ * v : ℝ) : ℂ)) (r₀ : ℂ) w :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt w h1)
        simpa [mul_comm] using h2.mul_const Complex.I
      have hexp := hlin.cexp
      simpa [smul_eq_mul, mul_comm] using hexp
    rw [(hd.const_mul (((r₀ : ℂ) * Complex.I) ^ k)).deriv, ← mul_assoc, ← pow_succ]

private lemma iteratedDeriv_const_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (hk : 1 ≤ k) (c : E) (w : ℝ) :
    iteratedDeriv k (fun _ : ℝ => c) w = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [iteratedDeriv_succ', show deriv (fun _ : ℝ => c) = fun _ => (0 : E) from
    funext fun u => deriv_const u c]
  cases m <;> simp

end OneDimWeightedCompositionAndProduct

section PhysicalSliceRegularity

/-- Explicit 1D dispersion profile `R² scaleAvg(s ↦ (2 - 2 cos(2π s u)) / s²)` along one torus axis. -/
def axisDispersion1D (R : ℝ) (n₀ s₀ : ℕ) (u : ℝ) : ℝ :=
  R ^ 2 * scaleAvg n₀ s₀ fun s => (2 - 2 * Real.cos (2 * Real.pi * (s : ℝ) * u)) / (s : ℝ) ^ 2

/-- Sum of the remaining `d - 1` coordinate contributions to `rescaledDispersion` outside axis `a`. -/
def otherAxesDispersion (d : Dim) (R : ℝ) (n₀ s₀ : ℕ) (a : Fin d.toNat)
    (t : HubbardTexture.TorMom d.toNat) : ℝ :=
  R ^ 2 * ∑ b ∈ Finset.univ.erase a, scaleAvg n₀ s₀ fun s =>
    ‖(UnitAddTorus.mFourier (Pi.single b (s : ℤ)) t : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2

lemma otherAxesDispersion_nonneg (d : Dim) (R : ℝ) (n₀ s₀ : ℕ) (a : Fin d.toNat)
    (t : HubbardTexture.TorMom d.toNat) :
    0 ≤ otherAxesDispersion d R n₀ s₀ a t := by
  unfold otherAxesDispersion
  refine mul_nonneg (sq_nonneg R) (Finset.sum_nonneg fun b _ => ?_)
  rw [scaleAvg_eq_sum_dyadicScales]
  exact Finset.sum_nonneg fun z _ =>
    mul_nonneg (dyadicWeight_nonneg n₀ s₀ z.1) (by positivity)

lemma continuous_otherAxesDispersion (d : Dim) (R : ℝ) (n₀ s₀ : ℕ) (a : Fin d.toNat) :
    Continuous (otherAxesDispersion d R n₀ s₀ a) := by
  unfold otherAxesDispersion
  refine continuous_const.mul (continuous_finsetSum _ fun b _ => ?_)
  simp only [scaleAvg_eq_sum_dyadicScales]
  refine continuous_finsetSum _ fun z _ => continuous_const.mul ?_
  exact (((UnitAddTorus.mFourier (Pi.single b (z.2 : ℤ))).continuous.sub
    continuous_const).norm.pow 2).div_const _

lemma contDiff_axisDispersion1D (R : ℝ) (n₀ s₀ : ℕ) :
    ContDiff ℝ ∞ (axisDispersion1D R n₀ s₀) := by
  unfold axisDispersion1D
  simp only [scaleAvg_eq_sum_dyadicScales]
  refine contDiff_const.mul (ContDiff.sum fun z _ => contDiff_const.mul ?_)
  exact (contDiff_const.sub (contDiff_const.mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))).div_const _

lemma torusSlice_rescaledDispersion_eq (d : Dim) (R : ℝ) (n₀ s₀ : ℕ)
    (a : Fin d.toNat) (t : HubbardTexture.TorMom d.toNat) (u : ℝ) :
    torusSlice (rescaledDispersion d R n₀ s₀) a t u =
      axisDispersion1D R n₀ s₀ u + otherAxesDispersion d R n₀ s₀ a t := by
  unfold torusSlice rescaledDispersion multiW axisDispersion1D otherAxesDispersion
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), mul_add]
  congr 1
  · congr 1
    simp only [scaleAvg_eq_sum_dyadicScales]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    have hcoe : (u : UnitAddCircle) = (Function.update t a (u : UnitAddCircle)) a := by simp
    rw [norm_sq_mFourier_single_sub_one a z.2 _ hcoe]
    congr 2
    ring
  · congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    simp only [scaleAvg_eq_sum_dyadicScales]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hmF : UnitAddTorus.mFourier (Pi.single b (z.2 : ℤ))
        (Function.update t a (u : UnitAddCircle)) =
        UnitAddTorus.mFourier (Pi.single b (z.2 : ℤ)) t := by
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
      rw [Finset.prod_eq_single b, Finset.prod_eq_single b]
      · rw [Function.update_of_ne hba]
      · intro c _ hcb; simp [Pi.single_eq_of_ne hcb]
      · intro habs; exact (habs (Finset.mem_univ b)).elim
      · intro c _ hcb; simp [Pi.single_eq_of_ne hcb]
      · intro habs; exact (habs (Finset.mem_univ b)).elim
    rw [hmF]

lemma physicalSlice_rescaledDispersion_eq (d : Dim) {R : ℝ} (hR : R ≠ 0) (n₀ s₀ : ℕ)
    (a : Fin d.toNat) (t : HubbardTexture.TorMom d.toNat) (w : ℝ) :
    physicalSlice R (rescaledDispersion d R n₀ s₀) a t w =
      (∑ z ∈ dyadicScales n₀ s₀, dyadicWeight n₀ s₀ z.1 *
        (R ^ 2 * ((2 - 2 * Real.cos (((z.2 : ℝ) / R) * w)) / (z.2 : ℝ) ^ 2))) +
        otherAxesDispersion d R n₀ s₀ a t := by
  rw [physicalSlice_eq_torusSlice, torusSlice_rescaledDispersion_eq]
  congr 1
  unfold axisDispersion1D
  rw [scaleAvg_eq_sum_dyadicScales, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have harg : 2 * Real.pi * (z.2 : ℝ) * (1 / (2 * Real.pi * R) * w) =
      ((z.2 : ℝ) / R) * w := by
    field_simp
  rw [harg]
  ring

/-- Key uniform bound on all physical-slice derivatives of `rescaledDispersion`:
when `1 ≤ n₀`, `1 ≤ s₀`, and `2^{n₀} s₀ ≤ R`, every `k`-th physical derivative (`k ≥ 1`) is
bounded by `2 (1 + h̃(w))`, completely independently of `n₀, s₀, R, d`. -/
theorem iteratedDeriv_physicalSlice_rescaledDispersion_le
    (d : Dim) {R : ℝ} (hR : 0 < R) {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀)
    (hscale : (2 : ℝ) ^ n₀ * (s₀ : ℝ) ≤ R)
    (a : Fin d.toNat) (t : HubbardTexture.TorMom d.toNat)
    {k : ℕ} (hk : 1 ≤ k) (w : ℝ) :
    |iteratedDeriv k (physicalSlice R (rescaledDispersion d R n₀ s₀) a t) w| ≤
      2 * (1 + physicalSlice R (rescaledDispersion d R n₀ s₀) a t w) := by
  let ψ : (Σ _ : ℕ, ℕ) → ℝ → ℝ := fun z v =>
    dyadicWeight n₀ s₀ z.1 * (R ^ 2 * ((2 - 2 * Real.cos (((z.2 : ℝ) / R) * v)) / (z.2 : ℝ) ^ 2))
  have hψ_nn : ∀ z ∈ dyadicScales n₀ s₀, ∀ v, 0 ≤ ψ z v := by
    intro z _ v
    dsimp only [ψ]
    have hcos_nn : 0 ≤ 2 - 2 * Real.cos (((z.2 : ℝ) / R) * v) := by
      rw [HubbardTexture.two_sub_cos]; positivity
    exact mul_nonneg (dyadicWeight_nonneg n₀ s₀ z.1)
      (mul_nonneg (sq_nonneg R) (div_nonneg hcos_nn (sq_nonneg _)))
  have hψ_smooth : ∀ z : Σ _ : ℕ, ℕ, ContDiff ℝ ∞ (ψ z) := fun z =>
    contDiff_const.mul (contDiff_const.mul
      ((contDiff_const.sub (contDiff_const.mul
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))).div_const _))
  have hslice_eq : physicalSlice R (rescaledDispersion d R n₀ s₀) a t =
      fun v => (∑ z ∈ dyadicScales n₀ s₀, ψ z v) + otherAxesDispersion d R n₀ s₀ a t :=
    funext (physicalSlice_rescaledDispersion_eq d hR.ne' n₀ s₀ a t)
  have hsum_at : ContDiffAt ℝ (k : ℕ) (fun v => ∑ z ∈ dyadicScales n₀ s₀, ψ z v) w :=
    ((ContDiff.sum fun z _ => hψ_smooth z).of_le (by simp)).contDiffAt
  have hderiv_eq :
      iteratedDeriv k (physicalSlice R (rescaledDispersion d R n₀ s₀) a t) w =
        ∑ z ∈ dyadicScales n₀ s₀, iteratedDeriv k (ψ z) w := by
    rw [hslice_eq]
    change iteratedDeriv k ((fun v => ∑ z ∈ dyadicScales n₀ s₀, ψ z v) +
      fun _ => otherAxesDispersion d R n₀ s₀ a t) w = _
    rw [iteratedDeriv_add hsum_at contDiffAt_const]
    have hconst0 : iteratedDeriv k (fun _ : ℝ => otherAxesDispersion d R n₀ s₀ a t) w = 0 :=
      iteratedDeriv_const_of_pos hk _ w
    rw [hconst0, add_zero,
      iteratedDeriv_fun_sum fun z _ => ((hψ_smooth z).of_le (by simp)).contDiffAt]
  rw [hderiv_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  -- Bound each dyadic mode `z` by `2 * dyadicWeight z.1 + 2 * ψ z w`.
  have hmode : ∀ z ∈ dyadicScales n₀ s₀,
      |iteratedDeriv k (ψ z) w| ≤ 2 * dyadicWeight n₀ s₀ z.1 + 2 * ψ z w := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_dyadicScales_pos hs hz
    let r₀ : ℝ := (z.2 : ℝ) / R
    have hs_pos : (0 : ℝ) < (z.2 : ℝ) := by exact_mod_cast hz1
    have hω_pos : 0 < r₀ := div_pos hs_pos hR
    have hω_le_one : r₀ ≤ 1 := by
      dsimp only [r₀]
      rw [div_le_one hR]
      have hlt : (z.2 : ℝ) < (2 : ℝ) ^ n₀ * (s₀ : ℝ) := by exact_mod_cast hz2
      linarith
    have hψ_z_eq : ψ z = fun v =>
        (dyadicWeight n₀ s₀ z.1 * (2 / r₀ ^ 2)) -
          (dyadicWeight n₀ s₀ z.1 * (2 / r₀ ^ 2)) * Real.cos (r₀ * v) := by
      funext v
      dsimp only [ψ, r₀]
      have hs_ne : (z.2 : ℝ) ≠ 0 := hs_pos.ne'
      have hR_ne : R ≠ 0 := hR.ne'
      field_simp
    have hψ_z_deriv : iteratedDeriv k (ψ z) w =
        -(dyadicWeight n₀ s₀ z.1 * (2 / r₀ ^ 2)) *
          (r₀ ^ k * iteratedDeriv k Real.cos (r₀ * w)) := by
      rw [hψ_z_eq, iteratedDeriv_const_sub (by omega : 0 < k), iteratedDeriv_neg,
        iteratedDeriv_const_mul_field,
        congrFun (iteratedDeriv_comp_const_mul (Real.contDiff_cos : ContDiff ℝ (k : ℕ) Real.cos) r₀) w]
      ring
    have hc_nn : 0 ≤ dyadicWeight n₀ s₀ z.1 * (2 / r₀ ^ 2) :=
      mul_nonneg (dyadicWeight_nonneg n₀ s₀ z.1) (by positivity)
    have hψ_z_abs : |iteratedDeriv k (ψ z) w| =
        dyadicWeight n₀ s₀ z.1 * (2 / r₀ ^ 2) *
          (r₀ ^ k * |iteratedDeriv k Real.cos (r₀ * w)|) := by
      rw [hψ_z_deriv, abs_mul, abs_neg, abs_of_nonneg hc_nn, abs_mul,
        abs_of_pos (pow_pos hω_pos k)]
    rw [hψ_z_abs]
    by_cases hk1 : k = 1
    · subst hk1
      rw [pow_one, iteratedDeriv_one, Real.deriv_cos, abs_neg]
      have hsin_sq : (2 * |Real.sin (r₀ * w)| / r₀) ^ 2 ≤
          4 * ((2 - 2 * Real.cos (r₀ * w)) / r₀ ^ 2) := by
        rw [div_pow, mul_pow, sq_abs,
          show 4 * ((2 - 2 * Real.cos (r₀ * w)) / r₀ ^ 2) =
            (4 * (2 - 2 * Real.cos (r₀ * w))) / r₀ ^ 2 by ring]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg r₀)
        nlinarith [Real.sin_sq_add_cos_sq (r₀ * w), sq_nonneg (1 - Real.cos (r₀ * w))]
      have hsin_le : 2 * |Real.sin (r₀ * w)| / r₀ ≤
          1 + (2 - 2 * Real.cos (r₀ * w)) / r₀ ^ 2 := by
        nlinarith [sq_nonneg (2 * |Real.sin (r₀ * w)| / r₀ - 2), hsin_sq]
      have hsimp : dyadicWeight n₀ s₀ z.1 * (2 / r₀ ^ 2) * (r₀ * |Real.sin (r₀ * w)|) =
          dyadicWeight n₀ s₀ z.1 * (2 * |Real.sin (r₀ * w)| / r₀) := by
        have hω_ne : r₀ ≠ 0 := hω_pos.ne'
        field_simp
      have hψ_ω : ψ z w = dyadicWeight n₀ s₀ z.1 * ((2 - 2 * Real.cos (r₀ * w)) / r₀ ^ 2) := by
        dsimp only [ψ, r₀]
        have hs_ne : (z.2 : ℝ) ≠ 0 := hs_pos.ne'
        have hR_ne : R ≠ 0 := hR.ne'
        field_simp
      rw [hsimp, hψ_ω]
      have hmul := mul_le_mul_of_nonneg_left hsin_le (dyadicWeight_nonneg n₀ s₀ z.1)
      have hdw_nn := dyadicWeight_nonneg n₀ s₀ z.1
      have hψw_nn := hψ_nn z hz w
      rw [hψ_ω] at hψw_nn
      linarith
    · have hk2 : 2 ≤ k := by omega
      have hpow_cancel : (2 / r₀ ^ 2) * r₀ ^ k = 2 * r₀ ^ (k - 2) := by
        have hk_split : k = (k - 2) + 2 := by omega
        nth_rw 1 [hk_split]
        rw [pow_add]
        have hω_ne : r₀ ≠ 0 := hω_pos.ne'
        field_simp
      have hω_pow_le : r₀ ^ (k - 2) ≤ 1 := pow_le_one₀ hω_pos.le hω_le_one
      have hcos_le : |iteratedDeriv k Real.cos (r₀ * w)| ≤ 1 :=
        (abs_iteratedDeriv_cos_sin_le_one k).1 (r₀ * w)
      have h1 : dyadicWeight n₀ s₀ z.1 * (2 / r₀ ^ 2) * (r₀ ^ k * |iteratedDeriv k Real.cos (r₀ * w)|) =
          dyadicWeight n₀ s₀ z.1 * (2 * r₀ ^ (k - 2) * |iteratedDeriv k Real.cos (r₀ * w)|) := by
        calc dyadicWeight n₀ s₀ z.1 * (2 / r₀ ^ 2) * (r₀ ^ k * |iteratedDeriv k Real.cos (r₀ * w)|)
            = dyadicWeight n₀ s₀ z.1 * (((2 / r₀ ^ 2) * r₀ ^ k) * |iteratedDeriv k Real.cos (r₀ * w)|) := by
              ring
          _ = _ := by rw [hpow_cancel]
      rw [h1]
      have hprod_le : 2 * r₀ ^ (k - 2) * |iteratedDeriv k Real.cos (r₀ * w)| ≤ 2 := by
        calc 2 * r₀ ^ (k - 2) * |iteratedDeriv k Real.cos (r₀ * w)|
            ≤ 2 * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hω_pow_le zero_le_two)
                hcos_le (abs_nonneg _) (by norm_num)
          _ = 2 := by ring
      have h2 := mul_le_mul_of_nonneg_left hprod_le (dyadicWeight_nonneg n₀ s₀ z.1)
      have hψw_nn := hψ_nn z hz w
      linarith
  calc ∑ z ∈ dyadicScales n₀ s₀, |iteratedDeriv k (ψ z) w|
      ≤ ∑ z ∈ dyadicScales n₀ s₀, (2 * dyadicWeight n₀ s₀ z.1 + 2 * ψ z w) :=
        Finset.sum_le_sum hmode
    _ = 2 * (∑ z ∈ dyadicScales n₀ s₀, dyadicWeight n₀ s₀ z.1) +
          2 * (∑ z ∈ dyadicScales n₀ s₀, ψ z w) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 2 + 2 * (∑ z ∈ dyadicScales n₀ s₀, ψ z w) := by
        rw [sum_dyadicWeight_eq_one hn hs, mul_one]
    _ ≤ 2 * (1 + physicalSlice R (rescaledDispersion d R n₀ s₀) a t w) := by
        rw [hslice_eq]
        linarith [otherAxesDispersion_nonneg d R n₀ s₀ a t]

/-- Uniform bound on all higher physical-slice derivatives (`m ≥ 1`) of `multiscaleVecSymbol`:
`‖G̃^{(m)}(w)‖ ≤ 1`, completely independent of `n₀, s₀, R, d`. -/
theorem norm_iteratedDeriv_physicalSlice_multiscaleVecSymbol_le
    (d : Dim) {R : ℝ} (hR : 0 < R) {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀)
    (hscale : (2 : ℝ) ^ n₀ * (s₀ : ℝ) ≤ R)
    (a : Fin d.toNat) (t : HubbardTexture.TorMom d.toNat) :
    ContDiff ℝ ∞ (torusSlice (multiscaleVecSymbol d R n₀ s₀) a t) ∧
    ContDiff ℝ ∞ (physicalSlice R (multiscaleVecSymbol d R n₀ s₀) a t) ∧
    ∀ {m : ℕ}, 1 ≤ m → ∀ w : ℝ,
      ‖iteratedDeriv m (physicalSlice R (multiscaleVecSymbol d R n₀ s₀) a t) w‖ ≤ 1 := by
  let S := torusSlice (multiscaleVecSymbol d R n₀ s₀) a t
  let P := physicalSlice R (multiscaleVecSymbol d R n₀ s₀) a t
  have hcoord_torus : ∀ p : ScaleIdx d n₀ s₀, ContDiff ℝ ∞ (fun u : ℝ => S u p) := by
    intro p
    by_cases hpa : p.1 = a
    · have heq : (fun u : ℝ => S u p) = fun u : ℝ =>
          (scaleCoeff R n₀ s₀ p.2 : ℂ) *
            (Complex.exp (((2 * Real.pi * (p.2.1.2 : ℝ) * u : ℝ) : ℂ) * Complex.I) - 1) := by
        funext u
        dsimp only [S, torusSlice, multiscaleVecSymbol_apply]
        congr 1
        have hcoe : (u : UnitAddCircle) = (Function.update t a (u : UnitAddCircle)) p.1 := by
          rw [hpa]; simp
        rw [mFourier_single_eq_exp p.1 (p.2.1.2 : ℤ) _ hcoe]
        simp
      rw [heq]
      refine contDiff_const.mul (ContDiff.sub ?_ contDiff_const)
      refine ContDiff.cexp ?_
      exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const
    · have heq : (fun u : ℝ => S u p) = fun _ : ℝ => multiscaleVecSymbol d R n₀ s₀ t p := by
        funext u
        dsimp only [S, torusSlice, multiscaleVecSymbol_apply]
        congr 2
        simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
        rw [Finset.prod_eq_single p.1, Finset.prod_eq_single p.1]
        · rw [Function.update_of_ne hpa]
        · intro c _ hcp; simp [Pi.single_eq_of_ne hcp]
        · intro habs; exact (habs (Finset.mem_univ p.1)).elim
        · intro c _ hcp; simp [Pi.single_eq_of_ne hcp]
        · intro habs; exact (habs (Finset.mem_univ p.1)).elim
      rw [heq]
      exact contDiff_const
  have hS_basis : S = fun u : ℝ =>
      ∑ p : ScaleIdx d n₀ s₀, (S u p) •
        (EuclideanSpace.single p (1 : ℂ) : ScaleFiber d n₀ s₀) := by
    funext u; ext q
    have hproj : (∑ p : ScaleIdx d n₀ s₀, (S u p) •
        (EuclideanSpace.single p (1 : ℂ) : ScaleFiber d n₀ s₀)) q =
        ∑ p : ScaleIdx d n₀ s₀, ((S u p) •
          (EuclideanSpace.single p (1 : ℂ) : ScaleFiber d n₀ s₀)) q :=
      map_sum (EuclideanSpace.proj q : ScaleFiber d n₀ s₀ →L[ℂ] ℂ) _ Finset.univ
    rw [hproj, Finset.sum_eq_single q]
    · simp [EuclideanSpace.single]
    · intro p _ hpq
      have hqp : q ≠ p := Ne.symm hpq
      simp [EuclideanSpace.single, hqp]
    · intro habs; exact (habs (Finset.mem_univ q)).elim
  have hS_smooth : ContDiff ℝ ∞ S := by
    rw [hS_basis]
    exact ContDiff.sum fun p _ => (hcoord_torus p).smul contDiff_const
  have hP_smooth : ContDiff ℝ ∞ P := by
    have hP_eq : P = fun w : ℝ => S ((1 / (2 * Real.pi * R)) * w) :=
      funext (physicalSlice_eq_torusSlice R (multiscaleVecSymbol d R n₀ s₀) a t)
    rw [hP_eq]
    exact hS_smooth.comp (contDiff_const.mul contDiff_id)
  refine ⟨hS_smooth, hP_smooth, ?_⟩
  intro m hm w
  suffices hsq : ‖iteratedDeriv m P w‖ ^ 2 ≤ 1 by
    nlinarith [norm_nonneg (iteratedDeriv m P w)]
  rw [EuclideanSpace.norm_sq_eq]
  have hproj_deriv : ∀ p : ScaleIdx d n₀ s₀,
      (iteratedDeriv m P w) p = iteratedDeriv m (fun v : ℝ => P v p) w := by
    intro p
    let L : ScaleFiber d n₀ s₀ →L[ℝ] ℂ :=
      (EuclideanSpace.proj p : ScaleFiber d n₀ s₀ →L[ℂ] ℂ).restrictScalars ℝ
    exact (clm_iteratedDeriv_comp L m (hP_smooth.of_le (by simp)) w).symm
  simp_rw [hproj_deriv]
  rw [Fintype.sum_prod_type]
  have hoff : ∀ b : Fin d.toNat, b ≠ a →
      ∑ z : ↥(dyadicScales n₀ s₀), ‖iteratedDeriv m (fun v : ℝ => P v (b, z)) w‖ ^ 2 = 0 := by
    intro b hba
    refine Finset.sum_eq_zero fun z _ => ?_
    have hconst : (fun v : ℝ => P v (b, z)) =
        fun _ : ℝ => multiscaleVecSymbol d R n₀ s₀ t (b, z) := by
      funext v
      dsimp only [P, physicalSlice, multiscaleVecSymbol_apply]
      congr 2
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
      rw [Finset.prod_eq_single b, Finset.prod_eq_single b]
      · rw [Function.update_of_ne hba]
      · intro c _ hcb; simp [Pi.single_eq_of_ne hcb]
      · intro habs; exact (habs (Finset.mem_univ b)).elim
      · intro c _ hcb; simp [Pi.single_eq_of_ne hcb]
      · intro habs; exact (habs (Finset.mem_univ b)).elim
    rw [hconst, iteratedDeriv_const_of_pos hm _ w]
    simp
  rw [Finset.sum_eq_single a (fun b _ hba => hoff b hba)
    (fun habs => (habs (Finset.mem_univ a)).elim)]
  calc ∑ z : ↥(dyadicScales n₀ s₀), ‖iteratedDeriv m (fun v : ℝ => P v (a, z)) w‖ ^ 2
      ≤ ∑ z : ↥(dyadicScales n₀ s₀), dyadicWeight n₀ s₀ z.1.1 := by
        refine Finset.sum_le_sum fun z _ => ?_
        obtain ⟨hz1, hz2⟩ := mem_dyadicScales_pos hs z.2
        let r₀ : ℝ := (z.1.2 : ℝ) / R
        have hs_pos : (0 : ℝ) < (z.1.2 : ℝ) := by exact_mod_cast hz1
        have hω_pos : 0 < r₀ := div_pos hs_pos hR
        have hω_le_one : r₀ ≤ 1 := by
          dsimp only [r₀]
          rw [div_le_one hR]
          have hlt : (z.1.2 : ℝ) < (2 : ℝ) ^ n₀ * (s₀ : ℝ) := by exact_mod_cast hz2
          linarith
        have hcoord_eq : (fun v : ℝ => P v (a, z)) = fun v : ℝ =>
            (scaleCoeff R n₀ s₀ z : ℂ) *
              Complex.exp (((r₀ * v : ℝ) : ℂ) * Complex.I) -
            (scaleCoeff R n₀ s₀ z : ℂ) := by
          funext v
          dsimp only [P, physicalSlice, multiscaleVecSymbol_apply]
          have hcoe : ((v / (2 * Real.pi * R) : ℝ) : UnitAddCircle) =
              (Function.update t a ((v / (2 * Real.pi * R) : ℝ) : UnitAddCircle)) a := by simp
          rw [mFourier_single_eq_exp a (z.1.2 : ℤ) _ hcoe, mul_sub, mul_one]
          congr 3
          dsimp only [r₀]
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          have hR_ne : R ≠ 0 := hR.ne'
          push_cast
          field_simp
        rw [hcoord_eq]
        have hexp_smooth : ContDiff ℝ ∞ (fun v : ℝ =>
            (scaleCoeff R n₀ s₀ z : ℂ) * Complex.exp (((r₀ * v : ℝ) : ℂ) * Complex.I)) :=
          contDiff_const.mul (ContDiff.cexp
            ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const))
        change ‖iteratedDeriv m
          ((fun v : ℝ => (scaleCoeff R n₀ s₀ z : ℂ) *
            Complex.exp (((r₀ * v : ℝ) : ℂ) * Complex.I)) -
            fun _ : ℝ => (scaleCoeff R n₀ s₀ z : ℂ)) w‖ ^ 2 ≤ _
        rw [iteratedDeriv_sub (hexp_smooth.of_le (by simp)).contDiffAt contDiffAt_const]
        have hconst0 : iteratedDeriv m (fun _ : ℝ => (scaleCoeff R n₀ s₀ z : ℂ)) w = 0 :=
          iteratedDeriv_const_of_pos hm _ w
        rw [hconst0, sub_zero, iteratedDeriv_const_mul_field,
          congrFun (iteratedDeriv_cexp_real_mul_I m r₀) w,
          norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
          Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_pos hω_pos]
        have hsc_nn : 0 ≤ scaleCoeff R n₀ s₀ z := by
          unfold scaleCoeff
          exact mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hR.le hs_pos.le)
        rw [abs_of_nonneg hsc_nn]
        have hsc_mul : scaleCoeff R n₀ s₀ z * r₀ ^ m =
            Real.sqrt (dyadicWeight n₀ s₀ z.1.1) * r₀ ^ (m - 1) := by
          unfold scaleCoeff
          have hm_split : m = (m - 1) + 1 := by omega
          nth_rw 1 [hm_split]
          rw [pow_add, pow_one]
          dsimp only [r₀]
          have hs_ne : (z.1.2 : ℝ) ≠ 0 := hs_pos.ne'
          have hR_ne : R ≠ 0 := hR.ne'
          field_simp
        rw [hsc_mul, mul_pow, Real.sq_sqrt (dyadicWeight_nonneg n₀ s₀ z.1.1)]
        have hω_pow_le : (r₀ ^ (m - 1)) ^ 2 ≤ 1 :=
          pow_le_one₀ (pow_nonneg hω_pos.le _) (pow_le_one₀ hω_pos.le hω_le_one)
        exact mul_le_of_le_one_right (dyadicWeight_nonneg n₀ s₀ z.1.1) hω_pow_le
    _ = ∑ z ∈ dyadicScales n₀ s₀, dyadicWeight n₀ s₀ z.1 :=
        Finset.sum_attach (dyadicScales n₀ s₀) (fun z => dyadicWeight n₀ s₀ z.1)
    _ = 1 := sum_dyadicWeight_eq_one hn hs

/-- Master regularity theorem for ANY `C^∞` profile `g : ℝ → ℝ` obeying
`|g^{(j)}(u)| ≤ C_k (1 + u)^{-1/2 - j}` on `[0, ∞)`: yields slice smoothness, measurability of
all rescaled directional derivatives, and `n₀, s₀, R`-independent `L^∞` bounds on both the scalar
symbol `g(h)` and the vector symbol `g(h) • G`. -/
theorem profile_multiscale_symbol_regularity
    (d : Dim) {R : ℝ} (hR : 0 < R) {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀)
    (hscale : (2 : ℝ) ^ n₀ * (s₀ : ℝ) ≤ R)
    {g : ℝ → ℝ} (hg_smooth : ContDiff ℝ ∞ g) (k : ℕ)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hgb : ∀ j ≤ k, ∀ u : ℝ, 0 ≤ u →
      |iteratedDeriv j g u| ≤ Cg * (1 + u) ^ (-(1 / 2 : ℝ) - (j : ℝ))) :
    let mSym : HubbardTexture.TorMom d.toNat → ℂ :=
      fun t => (g (rescaledDispersion d R n₀ s₀ t) : ℂ)
    let MSym : HubbardTexture.TorMom d.toNat → ScaleFiber d n₀ s₀ :=
      fun t => (g (rescaledDispersion d R n₀ s₀ t) : ℂ) • multiscaleVecSymbol d R n₀ s₀ t
    (∀ a : Fin d.toNat, ∀ t, ContDiff ℝ ∞ (torusSlice mSym a t)) ∧
    (∀ a : Fin d.toNat, ∀ t, ContDiff ℝ ∞ (torusSlice MSym a t)) ∧
    (∀ a : Fin d.toNat, ∀ j ≤ k,
      AEStronglyMeasurable (rescaledTorusDeriv R j a mSym)
        (volume : Measure (HubbardTexture.TorMom d.toNat))) ∧
    (∀ a : Fin d.toNat, ∀ j ≤ k, ∀ p : ScaleIdx d n₀ s₀,
      AEStronglyMeasurable (fun t => rescaledTorusDeriv R j a MSym t p)
        (volume : Measure (HubbardTexture.TorMom d.toNat))) ∧
    (∀ a : Fin d.toNat, ∀ j ≤ k, ∀ t,
      ‖rescaledTorusDeriv R j a mSym t‖ ≤ (2 : ℝ) ^ (k ^ 2) * Cg) ∧
    (∀ a : Fin d.toNat, ∀ j ≤ k, ∀ t,
      ‖rescaledTorusDeriv R j a MSym t‖ ≤ (2 : ℝ) ^ (k ^ 2 + k) * Cg) := by
  intro mSym MSym
  -- Step 1: Slice smoothness of `mSym` and `MSym`.
  have hm_slice_smooth : ∀ a : Fin d.toNat, ∀ t, ContDiff ℝ ∞ (torusSlice mSym a t) := by
    intro a t
    have heq : torusSlice mSym a t = fun u : ℝ =>
        (g (axisDispersion1D R n₀ s₀ u + otherAxesDispersion d R n₀ s₀ a t) : ℂ) := by
      funext u
      change (g (torusSlice (rescaledDispersion d R n₀ s₀) a t u) : ℂ) = _
      rw [torusSlice_rescaledDispersion_eq]
    rw [heq]
    exact Complex.ofRealCLM.contDiff.comp
      (hg_smooth.comp ((contDiff_axisDispersion1D R n₀ s₀).add contDiff_const))
  have hM_slice_smooth : ∀ a : Fin d.toNat, ∀ t, ContDiff ℝ ∞ (torusSlice MSym a t) := by
    intro a t
    have heq : torusSlice MSym a t = fun u : ℝ =>
        torusSlice mSym a t u • torusSlice (multiscaleVecSymbol d R n₀ s₀) a t u := rfl
    rw [heq]
    exact (hm_slice_smooth a t).smul
      (norm_iteratedDeriv_physicalSlice_multiscaleVecSymbol_le d hR hn hs hscale a t).1
  -- Step 2: Measurability of `rescaledTorusDeriv` via `ℝ × ℝ` bivariate parameter lift.
  have hu₀_meas : ∀ a : Fin d.toNat,
      Measurable (fun t : HubbardTexture.TorMom d.toNat =>
        (AddCircle.equivIoc (1 : ℝ) (0 : ℝ) (t a)).1) := by
    intro a
    exact (measurable_subtype_coe.comp
      (AddCircle.measurableEquivIoc (1 : ℝ) (0 : ℝ)).measurable).comp (measurable_pi_apply a)
  let Φm : ℝ × ℝ → ℂ := fun q => (g (axisDispersion1D R n₀ s₀ q.1 + q.2) : ℂ)
  have hΦm_smooth : ContDiff ℝ ∞ Φm :=
    Complex.ofRealCLM.contDiff.comp
      (hg_smooth.comp (((contDiff_axisDispersion1D R n₀ s₀).comp contDiff_fst).add contDiff_snd))
  have hm_partial_meas : ∀ a : Fin d.toNat, ∀ j : ℕ,
      Measurable (torusPartial j a mSym) := by
    intro a j
    have heq : torusPartial j a mSym = fun t =>
        (fun q : ℝ × ℝ => iteratedDeriv j (fun u => Φm (u, q.2)) q.1)
          ((AddCircle.equivIoc (1 : ℝ) (0 : ℝ) (t a)).1, otherAxesDispersion d R n₀ s₀ a t) := by
      funext t
      unfold torusPartial
      congr 1
      funext u
      change (g (torusSlice (rescaledDispersion d R n₀ s₀) a t u) : ℂ) = _
      rw [torusSlice_rescaledDispersion_eq]
    rw [heq]
    exact (contDiff_iteratedDeriv_fst hΦm_smooth j).continuous.measurable.comp
      ((hu₀_meas a).prodMk (continuous_otherAxesDispersion d R n₀ s₀ a).measurable)
  have hm_meas : ∀ a : Fin d.toNat, ∀ j ≤ k,
      AEStronglyMeasurable (rescaledTorusDeriv R j a mSym)
        (volume : Measure (HubbardTexture.TorMom d.toNat)) := by
    intro a j _
    have heq : rescaledTorusDeriv R j a mSym =
        ((Complex.I / (2 * (Real.pi : ℂ) * (R : ℂ))) ^ j) • torusPartial j a mSym := rfl
    rw [heq]
    exact ((hm_partial_meas a j).const_smul _).aestronglyMeasurable
  have hM_meas : ∀ a : Fin d.toNat, ∀ j ≤ k, ∀ p : ScaleIdx d n₀ s₀,
      AEStronglyMeasurable (fun t => rescaledTorusDeriv R j a MSym t p)
        (volume : Measure (HubbardTexture.TorMom d.toNat)) := by
    intro a j _ p
    suffices hpart : Measurable (fun t => torusPartial j a MSym t p) by
      have heq : (fun t => rescaledTorusDeriv R j a MSym t p) =
          fun t => (Complex.I / (2 * (Real.pi : ℂ) * (R : ℂ))) ^ j *
            (torusPartial j a MSym t p) := rfl
      rw [heq]
      exact (hpart.const_mul _).aestronglyMeasurable
    have hproj_part : ∀ t, torusPartial j a MSym t p =
        iteratedDeriv j (fun u : ℝ => torusSlice MSym a t u p)
          (AddCircle.equivIoc (1 : ℝ) (0 : ℝ) (t a)).1 := by
      intro t
      unfold torusPartial
      let L : ScaleFiber d n₀ s₀ →L[ℝ] ℂ :=
        (EuclideanSpace.proj p : ScaleFiber d n₀ s₀ →L[ℂ] ℂ).restrictScalars ℝ
      exact (clm_iteratedDeriv_comp L j ((hM_slice_smooth a t).of_le (by simp)) _).symm
    simp_rw [hproj_part]
    by_cases hpa : p.1 = a
    · let Φp : ℝ × ℝ → ℂ := fun q =>
        Φm q * ((scaleCoeff R n₀ s₀ p.2 : ℂ) *
          (Complex.exp (((2 * Real.pi * (p.2.1.2 : ℝ) * q.1 : ℝ) : ℂ) * Complex.I) - 1))
      have hΦp_smooth : ContDiff ℝ ∞ Φp := by
        refine hΦm_smooth.mul (contDiff_const.mul (ContDiff.sub ?_ contDiff_const))
        exact ContDiff.cexp
          ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul contDiff_const)
      have heq : (fun t => iteratedDeriv j (fun u : ℝ => torusSlice MSym a t u p)
            (AddCircle.equivIoc (1 : ℝ) (0 : ℝ) (t a)).1) =
          fun t => (fun q : ℝ × ℝ => iteratedDeriv j (fun u => Φp (u, q.2)) q.1)
            ((AddCircle.equivIoc (1 : ℝ) (0 : ℝ) (t a)).1, otherAxesDispersion d R n₀ s₀ a t) := by
        funext t
        congr 1
        funext u
        dsimp only [MSym, Φp, Φm, torusSlice]
        rw [PiLp.smul_apply, smul_eq_mul]
        change (g (torusSlice (rescaledDispersion d R n₀ s₀) a t u) : ℂ) *
            multiscaleVecSymbol d R n₀ s₀ (Function.update t a (u : UnitAddCircle)) p = _
        rw [torusSlice_rescaledDispersion_eq]
        congr 1
        dsimp only [multiscaleVecSymbol_apply]
        congr 1
        have hcoe : (u : UnitAddCircle) = (Function.update t a (u : UnitAddCircle)) p.1 := by
          rw [hpa]; simp
        rw [mFourier_single_eq_exp p.1 (p.2.1.2 : ℤ) _ hcoe]
        simp
      rw [heq]
      exact (contDiff_iteratedDeriv_fst hΦp_smooth j).continuous.measurable.comp
        ((hu₀_meas a).prodMk (continuous_otherAxesDispersion d R n₀ s₀ a).measurable)
    · have heq : (fun t => iteratedDeriv j (fun u : ℝ => torusSlice MSym a t u p)
            (AddCircle.equivIoc (1 : ℝ) (0 : ℝ) (t a)).1) =
          fun t => torusPartial j a mSym t * multiscaleVecSymbol d R n₀ s₀ t p := by
        funext t
        have hslice_p : (fun u : ℝ => torusSlice MSym a t u p) =
            fun u : ℝ => torusSlice mSym a t u * multiscaleVecSymbol d R n₀ s₀ t p := by
          funext u
          have hmF : UnitAddTorus.mFourier (Pi.single p.1 (p.2.1.2 : ℤ))
              (Function.update t a (u : UnitAddCircle)) =
              UnitAddTorus.mFourier (Pi.single p.1 (p.2.1.2 : ℤ)) t := by
            simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
            rw [Finset.prod_eq_single p.1, Finset.prod_eq_single p.1]
            · rw [Function.update_of_ne hpa]
            · intro c _ hcp; simp [Pi.single_eq_of_ne hcp]
            · intro habs; exact (habs (Finset.mem_univ p.1)).elim
            · intro c _ hcp; simp [Pi.single_eq_of_ne hcp]
            · intro habs; exact (habs (Finset.mem_univ p.1)).elim
          dsimp only [MSym, mSym, torusSlice]
          rw [PiLp.smul_apply, smul_eq_mul]
          simp only [multiscaleVecSymbol_apply, hmF]
        rw [hslice_p, iteratedDeriv_mul_const_field]
        rfl
      rw [heq]
      exact (hm_partial_meas a j).mul (continuous_multiscaleVecSymbol_coord d R n₀ s₀ p).measurable
  -- Step 3: Uniform `L^∞` bounds on `rescaledTorusDeriv` of `mSym` and `MSym`.
  have hcomp_bound : ∀ (a : Fin d.toNat) (t : HubbardTexture.TorMom d.toNat)
      (i : ℕ), i ≤ k → ∀ w : ℝ,
      |iteratedDeriv i (g ∘ physicalSlice R (rescaledDispersion d R n₀ s₀) a t) w| ≤
        (2 : ℝ) ^ (i ^ 2) * Cg *
          (1 + physicalSlice R (rescaledDispersion d R n₀ s₀) a t w) ^ (-(1 / 2 : ℝ)) := by
    intro a t i hi w
    let f := physicalSlice R (rescaledDispersion d R n₀ s₀) a t
    have hf_smooth : ContDiff ℝ ∞ f := by
      have hf_eq : f = fun v => torusSlice (rescaledDispersion d R n₀ s₀) a t
          ((1 / (2 * Real.pi * R)) * v) :=
        funext (physicalSlice_eq_torusSlice R (rescaledDispersion d R n₀ s₀) a t)
      rw [hf_eq]
      have ht_eq : torusSlice (rescaledDispersion d R n₀ s₀) a t =
          fun u => axisDispersion1D R n₀ s₀ u + otherAxesDispersion d R n₀ s₀ a t :=
        funext (torusSlice_rescaledDispersion_eq d R n₀ s₀ a t)
      rw [ht_eq]
      exact ((contDiff_axisDispersion1D R n₀ s₀).add contDiff_const).comp
        (contDiff_const.mul contDiff_id)
    have hf_nn : ∀ v, 0 ≤ f v := fun v => rescaledDispersion_nonneg d R n₀ s₀ _
    have hf_deriv : ∀ m : ℕ, 1 ≤ m → ∀ v, |iteratedDeriv m f v| ≤ 2 * (1 + f v) :=
      fun m hm v => iteratedDeriv_physicalSlice_rescaledDispersion_le d hR hn hs hscale a t hm v
    exact iteratedDeriv_comp_weighted_bound hf_smooth hf_nn hf_deriv i (-(1 / 2 : ℝ)) Cg g
      hCg hg_smooth (fun l hl u hu => hgb l (le_trans hl hi) u hu) w
  have hm_bdd : ∀ a : Fin d.toNat, ∀ j ≤ k, ∀ t,
      ‖rescaledTorusDeriv R j a mSym t‖ ≤ (2 : ℝ) ^ (k ^ 2) * Cg := by
    intro a j hj t
    obtain ⟨w, -, hw_eq⟩ := norm_rescaledTorusDeriv_eq_norm_physicalSlice hR.ne' j a mSym t
      ((hm_slice_smooth a t).of_le (by simp))
    rw [hw_eq]
    let f := physicalSlice R (rescaledDispersion d R n₀ s₀) a t
    have hf_smooth : ContDiff ℝ ∞ (g ∘ f) := by
      have hf_eq : f = fun v =>
          (axisDispersion1D R n₀ s₀ ((1 / (2 * Real.pi * R)) * v) +
            otherAxesDispersion d R n₀ s₀ a t) := by
        funext v
        dsimp only [f]
        rw [physicalSlice_eq_torusSlice, torusSlice_rescaledDispersion_eq]
      rw [hf_eq]
      exact hg_smooth.comp
        (((contDiff_axisDispersion1D R n₀ s₀).comp (contDiff_const.mul contDiff_id)).add
          contDiff_const)
    have hcast : physicalSlice R mSym a t = fun v => Complex.ofRealCLM ((g ∘ f) v) := rfl
    rw [hcast, clm_iteratedDeriv_comp Complex.ofRealCLM j (hf_smooth.of_le (by simp)) w]
    change ‖((iteratedDeriv j (g ∘ f) w : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hb := hcomp_bound a t j hj w
    have hfw_nn : 0 ≤ f w := rescaledDispersion_nonneg d R n₀ s₀ _
    have h1f : 1 ≤ 1 + f w := by linarith
    have hrpow_le : (1 + f w) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1f (by norm_num)
    have hpow_le : (2 : ℝ) ^ (j ^ 2) ≤ (2 : ℝ) ^ (k ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hj 2)
    calc |iteratedDeriv j (g ∘ f) w|
        ≤ (2 : ℝ) ^ (j ^ 2) * Cg * (1 + f w) ^ (-(1 / 2 : ℝ)) := hb
      _ ≤ (2 : ℝ) ^ (j ^ 2) * Cg * 1 :=
          mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg (by positivity) hCg)
      _ ≤ (2 : ℝ) ^ (k ^ 2) * Cg := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right hpow_le hCg
  have hM_bdd : ∀ a : Fin d.toNat, ∀ j ≤ k, ∀ t,
      ‖rescaledTorusDeriv R j a MSym t‖ ≤ (2 : ℝ) ^ (k ^ 2 + k) * Cg := by
    intro a j hj t
    obtain ⟨w, -, hw_eq⟩ := norm_rescaledTorusDeriv_eq_norm_physicalSlice hR.ne' j a MSym t
      ((hM_slice_smooth a t).of_le (by simp))
    rw [hw_eq]
    let f := physicalSlice R (rescaledDispersion d R n₀ s₀) a t
    let Pm := physicalSlice R mSym a t
    let PG := physicalSlice R (multiscaleVecSymbol d R n₀ s₀) a t
    have hPm_smooth : ContDiff ℝ ∞ Pm := by
      have heq : Pm = fun v => torusSlice mSym a t ((1 / (2 * Real.pi * R)) * v) :=
        funext (physicalSlice_eq_torusSlice R mSym a t)
      rw [heq]
      exact (hm_slice_smooth a t).comp (contDiff_const.mul contDiff_id)
    have hPG_reg := norm_iteratedDeriv_physicalSlice_multiscaleVecSymbol_le d hR hn hs hscale a t
    have hPM_eq : physicalSlice R MSym a t = Pm • PG := rfl
    rw [hPM_eq, ← iteratedDerivWithin_univ,
      iteratedDerivWithin_smul (Set.mem_univ w) uniqueDiffOn_univ
        ((hPm_smooth.of_le (by simp)).contDiffAt.contDiffWithinAt)
        ((hPG_reg.2.1.of_le (by simp)).contDiffAt.contDiffWithinAt)]
    simp only [iteratedDerivWithin_univ]
    refine (norm_sum_le _ _).trans ?_
    have h1f : 0 < 1 + f w := by
      have : 0 ≤ f w := rescaledDispersion_nonneg d R n₀ s₀ _
      linarith
    have h1f_ge : 1 ≤ 1 + f w := by
      have : 0 ≤ f w := rescaledDispersion_nonneg d R n₀ s₀ _
      linarith
    have hgf_smooth : ContDiff ℝ ∞ (g ∘ f) := by
      have hf_eq : f = fun v =>
          (axisDispersion1D R n₀ s₀ ((1 / (2 * Real.pi * R)) * v) +
            otherAxesDispersion d R n₀ s₀ a t) := by
        funext v
        dsimp only [f]
        rw [physicalSlice_eq_torusSlice, torusSlice_rescaledDispersion_eq]
      rw [hf_eq]
      exact hg_smooth.comp
        (((contDiff_axisDispersion1D R n₀ s₀).comp (contDiff_const.mul contDiff_id)).add
          contDiff_const)
    have hle_each : ∀ i ∈ Finset.range (j + 1),
        ‖j.choose i • iteratedDeriv i Pm w • iteratedDeriv (j - i) PG w‖ ≤
          (j.choose i : ℝ) * ((2 : ℝ) ^ (j ^ 2) * Cg) := by
      intro i hi
      have hi_le : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      refine (norm_nsmul_le).trans ?_
      rw [norm_smul]
      have hPm_i : ‖iteratedDeriv i Pm w‖ ≤ (2 : ℝ) ^ (j ^ 2) * Cg * (1 + f w) ^ (-(1 / 2 : ℝ)) := by
        have hcast : Pm = fun v => Complex.ofRealCLM ((g ∘ f) v) := rfl
        rw [hcast, clm_iteratedDeriv_comp Complex.ofRealCLM i (hgf_smooth.of_le (by simp)) w]
        change ‖((iteratedDeriv i (g ∘ f) w : ℝ) : ℂ)‖ ≤ _
        rw [Complex.norm_real, Real.norm_eq_abs]
        refine (hcomp_bound a t i (le_trans hi_le hj) w).trans ?_
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hi_le 2)) hCg)
          (Real.rpow_nonneg h1f.le _)
      by_cases hij : i = j
      · subst hij
        rw [Nat.sub_self, iteratedDeriv_zero]
        have hPG0 : ‖PG w‖ ≤ (1 + f w) ^ (1 / 2 : ℝ) := by
          have hsq : ‖PG w‖ ^ 2 = f w := norm_sq_multiscaleVecSymbol d R n₀ s₀ _
          have hle : ‖PG w‖ ≤ Real.sqrt (1 + f w) := by
            rw [← Real.sqrt_sq (norm_nonneg (PG w)), hsq]
            exact Real.sqrt_le_sqrt (by linarith)
          rwa [Real.sqrt_eq_rpow] at hle
        calc (i.choose i : ℝ) * (‖iteratedDeriv i Pm w‖ * ‖PG w‖)
            ≤ (i.choose i : ℝ) *
                (((2 : ℝ) ^ (i ^ 2) * Cg * (1 + f w) ^ (-(1 / 2 : ℝ))) *
                  (1 + f w) ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hPm_i hPG0 (norm_nonneg _)
                  (mul_nonneg (mul_nonneg (by positivity) hCg) (Real.rpow_nonneg h1f.le _)))
                (Nat.cast_nonneg _)
          _ = (i.choose i : ℝ) * ((2 : ℝ) ^ (i ^ 2) * Cg) := by
              rw [mul_assoc ((2 : ℝ) ^ (i ^ 2) * Cg), ← Real.rpow_add h1f,
                show -(1 / 2 : ℝ) + (1 / 2 : ℝ) = 0 by ring, Real.rpow_zero, mul_one]
      · have hsub_pos : 1 ≤ j - i := by omega
        have hPGm : ‖iteratedDeriv (j - i) PG w‖ ≤ 1 := hPG_reg.2.2 hsub_pos w
        have hrpow_le : (1 + f w) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos h1f_ge (by norm_num)
        calc (j.choose i : ℝ) * (‖iteratedDeriv i Pm w‖ * ‖iteratedDeriv (j - i) PG w‖)
            ≤ (j.choose i : ℝ) *
                (((2 : ℝ) ^ (j ^ 2) * Cg * (1 + f w) ^ (-(1 / 2 : ℝ))) * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hPm_i hPGm (norm_nonneg _)
                  (mul_nonneg (mul_nonneg (by positivity) hCg) (Real.rpow_nonneg h1f.le _)))
                (Nat.cast_nonneg _)
          _ ≤ (j.choose i : ℝ) * ((2 : ℝ) ^ (j ^ 2) * Cg) := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left
                (mul_le_of_le_one_right (mul_nonneg (by positivity) hCg) hrpow_le)
                (Nat.cast_nonneg _)
    calc ∑ i ∈ Finset.range (j + 1),
            ‖j.choose i • iteratedDeriv i Pm w • iteratedDeriv (j - i) PG w‖
        ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((2 : ℝ) ^ (j ^ 2) * Cg) :=
          Finset.sum_le_sum hle_each
      _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * ((2 : ℝ) ^ (j ^ 2) * Cg) :=
          (Finset.sum_mul _ _ _).symm
      _ = (2 : ℝ) ^ (j ^ 2 + j) * Cg := by
          have hchoose : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ) ^ j := by
            exact_mod_cast Nat.sum_range_choose j
          rw [hchoose, pow_add]
          ring
      _ ≤ (2 : ℝ) ^ (k ^ 2 + k) * Cg := by
          refine mul_le_mul_of_nonneg_right ?_ hCg
          exact pow_le_pow_right₀ (by norm_num)
            (Nat.add_le_add (Nat.pow_le_pow_left hj 2) hj)
  exact ⟨hm_slice_smooth, hM_slice_smooth, hm_meas, hM_meas, hm_bdd, hM_bdd⟩

/-- Support vanishing of `1 - ϑ(h)` and `(1 - ϑ(h)) • G` and all their rescaled directional
derivatives outside the physical momentum ball `{R² |2π t|² ≤ 4 b₁}` whenever
`{R² multiW(t) ≤ b₁} ⊆ {R² |2π t|² ≤ 4 b₁}`. -/
theorem low_energy_symbol_support_vanishing
    (d : Dim) (R : ℝ) (n₀ s₀ : ℕ)
    {ϑ : ℝ → ℝ} {b₀ b₁ : ℝ} (hϑ : IsHighEnergyCutoff ϑ b₀ b₁)
    (hcoerc : ∀ t : HubbardTexture.TorMom d.toNat,
      rescaledDispersion d R n₀ s₀ t ≤ b₁ → R ^ 2 * torMomNormSq t ≤ 4 * b₁)
    (N : ℕ) :
    let mLow : HubbardTexture.TorMom d.toNat → ℂ :=
      fun t => ((1 - ϑ (rescaledDispersion d R n₀ s₀ t) : ℝ) : ℂ)
    let MLow : HubbardTexture.TorMom d.toNat → ScaleFiber d n₀ s₀ :=
      fun t => ((1 - ϑ (rescaledDispersion d R n₀ s₀ t) : ℝ) : ℂ) • multiscaleVecSymbol d R n₀ s₀ t
    (∀ t, 4 * b₁ < R ^ 2 * torMomNormSq t → mLow t = 0) ∧
    (∀ a t, 4 * b₁ < R ^ 2 * torMomNormSq t → rescaledTorusDeriv R N a mLow t = 0) ∧
    (∀ t, 4 * b₁ < R ^ 2 * torMomNormSq t → MLow t = 0) ∧
    (∀ a t, 4 * b₁ < R ^ 2 * torMomNormSq t → rescaledTorusDeriv R N a MLow t = 0) := by
  intro mLow MLow
  have hgt_b₁ : ∀ t : HubbardTexture.TorMom d.toNat,
      4 * b₁ < R ^ 2 * torMomNormSq t → b₁ < rescaledDispersion d R n₀ s₀ t := by
    intro t ht
    by_contra hle
    push Not at hle
    linarith [hcoerc t hle]
  have hm0 : ∀ t, 4 * b₁ < R ^ 2 * torMomNormSq t → mLow t = 0 := by
    intro t ht
    dsimp only [mLow]
    rw [hϑ.eq_one_of_ge _ (le_of_lt (hgt_b₁ t ht)), sub_self, Complex.ofReal_zero]
  have hM0 : ∀ t, 4 * b₁ < R ^ 2 * torMomNormSq t → MLow t = 0 := by
    intro t ht
    change mLow t • multiscaleVecSymbol d R n₀ s₀ t = 0
    rw [hm0 t ht, zero_smul]
  have hslice_ev : ∀ (a : Fin d.toNat) (t : HubbardTexture.TorMom d.toNat),
      4 * b₁ < R ^ 2 * torMomNormSq t →
      ∀ᶠ u : ℝ in nhds (AddCircle.equivIoc (1 : ℝ) (0 : ℝ) (t a)).1,
        b₁ < torusSlice (rescaledDispersion d R n₀ s₀) a t u := by
    intro a t ht
    let u₀ : ℝ := (AddCircle.equivIoc (1 : ℝ) (0 : ℝ) (t a)).1
    have hu₀ : (u₀ : UnitAddCircle) = t a :=
      AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (0 : ℝ))
    have hval : torusSlice (rescaledDispersion d R n₀ s₀) a t u₀ =
        rescaledDispersion d R n₀ s₀ t := by
      unfold torusSlice
      rw [hu₀, Function.update_eq_self]
    have hcont : Continuous (torusSlice (rescaledDispersion d R n₀ s₀) a t) := by
      have heq := funext (torusSlice_rescaledDispersion_eq d R n₀ s₀ a t)
      rw [heq]
      exact (contDiff_axisDispersion1D R n₀ s₀).continuous.add continuous_const
    exact hcont.continuousAt.eventually (lt_mem_nhds (by rw [hval]; exact hgt_b₁ t ht))
  have hmN : ∀ a t, 4 * b₁ < R ^ 2 * torMomNormSq t → rescaledTorusDeriv R N a mLow t = 0 := by
    intro a t ht
    unfold rescaledTorusDeriv torusPartial
    have hev : torusSlice mLow a t =ᶠ[nhds (AddCircle.equivIoc (1 : ℝ) (0 : ℝ) (t a)).1]
        fun _ => (0 : ℂ) := by
      filter_upwards [hslice_ev a t ht] with u hu
      dsimp only [torusSlice, mLow]
      change ((1 - ϑ (torusSlice (rescaledDispersion d R n₀ s₀) a t u) : ℝ) : ℂ) = 0
      rw [hϑ.eq_one_of_ge _ (le_of_lt hu), sub_self, Complex.ofReal_zero]
    rw [hev.iteratedDeriv_eq N]
    cases N <;> simp
  have hMN : ∀ a t, 4 * b₁ < R ^ 2 * torMomNormSq t → rescaledTorusDeriv R N a MLow t = 0 := by
    intro a t ht
    unfold rescaledTorusDeriv torusPartial
    have hev : torusSlice MLow a t =ᶠ[nhds (AddCircle.equivIoc (1 : ℝ) (0 : ℝ) (t a)).1]
        fun _ => (0 : ScaleFiber d n₀ s₀) := by
      filter_upwards [hslice_ev a t ht] with u hu
      dsimp only [torusSlice, MLow]
      change ((1 - ϑ (torusSlice (rescaledDispersion d R n₀ s₀) a t u) : ℝ) : ℂ) •
        multiscaleVecSymbol d R n₀ s₀ (Function.update t a (u : UnitAddCircle)) = 0
      rw [hϑ.eq_one_of_ge _ (le_of_lt hu), sub_self, Complex.ofReal_zero, zero_smul]
    rw [hev.iteratedDeriv_eq N]
    cases N <;> simp
  exact ⟨hm0, hmN, hM0, hMN⟩

end PhysicalSliceRegularity

end WeakExchange.Tails
