-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.OneBody
public import WeakExchange.Local
public import WeakExchange.TextureMatrix
public import WeakExchange.TextureSpin
import Mathlib

/-!
# The spin texture, contraction `T_ω`, Lemma 10.1, and Lemma 10.2 deterministic bounds

This module develops the finite-dimensional formalization of Section 10 on the
periodic lattice `Sites d L = Site d.toNat L` (`d ∈ {2, 3}`), exposing only the
exact inputs from the Whitney averaging operator `𝒮` (Section 9.1) and the
stopping-path difference estimate (Section 9.2), with all universal constants
explicit and independent of the cell and lattice scales:

1. **Averaging kernel interface (`IsAveragingKernel`, `avgOp`)**:
   Symmetric nonnegative sub-stochastic kernels `S` supported on `E ⊆ Sites d L`,
   their quadratic Jensen inequality `‖(𝒮 F)(x)‖² ≤ (𝒮 ‖F‖²)(x)`, `ℓ²(E)`
   contraction `‖𝒮 F‖_{ℓ²(E)} ≤ ‖F‖_{ℓ²(E)}`, and boundary identity `IsIdentityAt`.
2. **Section 10 texture fields (`textureN`, `siteTextureMat`, `textureG`, `textureT`)**:
   * `N_ω = 𝒮 n_ω` valued in the unit ball `‖N_ω(x)‖ ≤ 1` of `ℝ³`;
   * admissible unit spinor fields `ξ_ω` (`IsTextureSpinorField`, `mkTextureSpinor`)
     matching `N_ω(x) / ‖N_ω(x)‖` where `‖N_ω(x)‖ > 1/2` and `χ(x)` near the
     boundary `r(x) < ς⁻¹`;
   * the contraction matrix `M_ω(x) = ϑ(‖N_ω(x)‖) |ξ̄_ω(x)⟩⟨ξ̄_ω(x)|` (`siteTextureMat`,
     `siteTextureM`), independent of arbitrary spinor phases/choices;
   * `G_ω = M_ω 𝒮 F_ω` (`textureG`) and `(T_ω g)(x) = ϑ(‖N_ω(x)‖) ⟨ξ̄_ω(x), (𝒮 χ̄ g)(x)⟩`
     (`textureT`, Equation (10.1)), with `G_ω = ξ̄_ω ⊗ T_ω f_ω`, `ℓ²(E)` contraction
     `‖T_ω g‖_{ℓ²(E)} ≤ ‖g‖_{ℓ²(E)}`, and `(T_ω g)(x) = g(x)` on the boundary strip.
3. **Lemma 10.1 (`lemma_10_1_matrix_opNorm`, `lemma_10_1_pointwise`, `lemma_10_1`)**:
   * `‖M_ω(x) - M_ω(y)‖ ≤ (Lϑ + 2) ‖N_ω(x) - N_ω(y)‖` (`18` for `textureCutoff`);
   * for every `E₁ ⊆ E`, Equation (10.2):
     `∑_{⟨x,y⟩ ⊂ E₁} ‖G_ω(x) - G_ω(y)‖² ≤ 2 ∑_{⟨x,y⟩ ⊂ E₁} ‖𝒮 F_ω(x) - 𝒮 F_ω(y)‖² + C ∑_{⟨x,y⟩ ⊂ E₁} ‖N_ω(x) - N_ω(y)‖² (𝒮 ‖F_ω‖²)(x)`
     with universal constant `C = 2 (Lϑ + 2)²` (`648` for `textureCutoff`);
   * `lemma_10_1_with_stopping_paths` combining Equation (10.2) with the exact
     Section 9.2 stopping-path bound.
4. **Deterministic Whitney-to-cell-pair inequalities behind Lemma 10.2**:
   * sharp local bond-preserving and hole-centered reductions of
     `∑_{⟨x,y⟩ ⊂ E₁} ‖N(x) - N(y)‖² (𝒮 ‖F‖²)(x)` to local ball averages of
     `b(x')⁻² ‖n(z) - n(z')‖² ‖F(x')‖²` (preserving `z = x'`, `z' ∼ x'` at `b = 1`);
   * deterministic `ω`-label integral bound combining this reduction with
     Equation (10.3) (`ampl_blochDir_sub_sq_integral_le` from `WeakExchange.TextureSpin`).
5. **`WeakExchange.OneBody.Pair` texture and Lemma 15.2(c)**:
   * `Pair.blochDir_sub_mul_row_le`: `‖n(x) - n(y)‖ ‖F(x)‖ ≤ 2 ‖F(x) - F(y)‖`;
   * `Pair.texturePair`: smoothed one-body `Pair d L` with factor `G = M 𝒮 F`
     satisfying `0 ≤ G Gᴴ ≤ spinProjection E ξ`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence HubbardFerro HubbardFerro.Holes HubbardSurface HubbardDoping.Spin
open HubbardDoping.Body HubbardTexture MeasureTheory
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-! ## Section 1: Exact Whitney averaging kernel inputs (Section 9.1 interface) -/

section AveragingKernel

variable {d : Dim} {L : ℕ}

/-- Action `(𝒮 f)(x) = ∑_{y ∈ E} S(x, y) • f(y)` of a real kernel `S` on `E ⊆ Sites d L`
on functions taking values in any real module `H`. -/
def avgOp {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (f : Sites d L → H) (x : Sites d L) : H :=
  ∑ y ∈ E, S x y • f y

/-- Exact Section 9.1(a) kernel hypotheses used by Section 10: `S` is nonnegative,
symmetric, vanishes for `x ∉ E`, and has row sums at most `1` on `E`. -/
structure IsAveragingKernel (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ S x y
  symm : ∀ x y, S x y = S y x
  zero_left : ∀ x, x ∉ E → ∀ y, S x y = 0
  row_sum_le_one : ∀ x ∈ E, ∑ y ∈ E, S x y ≤ 1

/-- Markov / constant-preserving averaging kernel (`𝒮 1 = 1` on `E`). -/
structure IsMarkovKernel (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ) : Prop
    extends IsAveragingKernel E S where
  row_sum_eq_one : ∀ x ∈ E, ∑ y ∈ E, S x y = 1

/-- Boundary identity condition at site `x ∈ E` (satisfied by the Whitney kernel
whenever `r(x) < ς⁻¹`, Lemma 9.1(a)): `S(x, y) = δ_{x, y}` for `y ∈ E`. -/
def IsIdentityAt [DecidableEq (Sites d L)] (E : Finset (Sites d L))
    (S : Sites d L → Sites d L → ℝ) (x : Sites d L) : Prop :=
  x ∈ E ∧ ∀ y ∈ E, S x y = if y = x then 1 else 0

lemma avgOp_eq_zero_of_notMem {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ}
    (hS : IsAveragingKernel E S) (f : Sites d L → H) {x : Sites d L} (hx : x ∉ E) :
    avgOp E S f x = 0 := by
  unfold avgOp
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [hS.zero_left x hx y, zero_smul]

lemma avgOp_add {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (f g : Sites d L → H) (x : Sites d L) :
    avgOp E S (f + g) x = avgOp E S f x + avgOp E S g x := by
  simp only [avgOp, Pi.add_apply, smul_add, Finset.sum_add_distrib]

lemma avgOp_sub {H : Type*} [AddCommGroup H] [Module ℝ H]
    (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (f g : Sites d L → H) (x : Sites d L) :
    avgOp E S (f - g) x = avgOp E S f x - avgOp E S g x := by
  simp only [avgOp, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

lemma avgOp_const {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ}
    (hS : IsMarkovKernel E S) (c : H) {x : Sites d L} (hx : x ∈ E) :
    avgOp E S (fun _ => c) x = c := by
  unfold avgOp
  rw [← Finset.sum_smul, hS.row_sum_eq_one x hx, one_smul]

lemma avgOp_eq_self_of_isIdentityAt [DecidableEq (Sites d L)]
    {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ}
    {x : Sites d L} (hid : IsIdentityAt E S x) (f : Sites d L → H) :
    avgOp E S f x = f x := by
  unfold avgOp
  have hcongr : ∑ y ∈ E, S x y • f y = ∑ y ∈ E, (if y = x then (1 : ℝ) else 0) • f y :=
    Finset.sum_congr rfl fun y hy => by rw [hid.2 y hy]
  rw [hcongr]
  simp [hid.1]

private lemma weighted_sq_sum_le {α : Type*} (T : Finset α) (w a : α → ℝ)
    (hw : ∀ y ∈ T, 0 ≤ w y) :
    (∑ y ∈ T, w y * a y) ^ 2 ≤ (∑ y ∈ T, w y) * ∑ y ∈ T, w y * (a y) ^ 2 := by
  have h0 : 0 ≤ ∑ y ∈ T, ∑ z ∈ T, w y * w z * (a y - a z) ^ 2 :=
    Finset.sum_nonneg fun y hy => Finset.sum_nonneg fun z hz =>
      mul_nonneg (mul_nonneg (hw y hy) (hw z hz)) (sq_nonneg _)
  have hid : ∑ y ∈ T, ∑ z ∈ T, w y * w z * (a y - a z) ^ 2 =
      2 * ((∑ y ∈ T, w y) * (∑ z ∈ T, w z * (a z) ^ 2) - (∑ y ∈ T, w y * a y) ^ 2) := by
    have hinner : ∀ y ∈ T, ∑ z ∈ T, w y * w z * (a y - a z) ^ 2 =
        w y * (a y) ^ 2 * (∑ z ∈ T, w z) -
          2 * (w y * a y) * (∑ z ∈ T, w z * a z) +
          w y * (∑ z ∈ T, w z * (a z) ^ 2) := by
      intro y _
      have hc : ∑ z ∈ T, w y * w z * (a y - a z) ^ 2 =
          ∑ z ∈ T, (w y * (a y) ^ 2 * w z - 2 * (w y * a y) * (w z * a z) +
            w y * (w z * (a z) ^ 2)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- Pointwise quadratic Jensen bound `‖(𝒮 f)(x)‖² ≤ (𝒮 ‖f‖²)(x)` used in Lemma 10.1. -/
theorem norm_avgOp_sq_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ}
    (hS : IsAveragingKernel E S) (f : Sites d L → H) (x : Sites d L) :
    ‖avgOp E S f x‖ ^ 2 ≤ avgOp E S (fun y => ‖f y‖ ^ 2) x := by
  by_cases hx : x ∈ E
  · have h1 : ‖avgOp E S f x‖ ≤ ∑ y ∈ E, S x y * ‖f y‖ := by
      unfold avgOp
      refine (norm_sum_le E _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [norm_smul, Real.norm_of_nonneg (hS.nonneg x y)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine hsq.trans ?_
    refine (weighted_sq_sum_le E (S x) (fun y => ‖f y‖) (fun y _ => hS.nonneg x y)).trans ?_
    have hsum_nn : 0 ≤ ∑ y ∈ E, S x y * ‖f y‖ ^ 2 :=
      Finset.sum_nonneg fun y _ => mul_nonneg (hS.nonneg x y) (sq_nonneg _)
    simpa only [avgOp, smul_eq_mul, one_mul] using
      mul_le_mul_of_nonneg_right (hS.row_sum_le_one x hx) hsum_nn
  · rw [avgOp_eq_zero_of_notMem hS f hx, avgOp_eq_zero_of_notMem hS _ hx]
    simp

/-- `ℓ²(E)` contraction bound `∑_{x ∈ E} ‖(𝒮 f)(x)‖² ≤ ∑_{x ∈ E} ‖f(x)‖²`. -/
theorem avgOp_l2_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ}
    (hS : IsAveragingKernel E S) (f : Sites d L → H) :
    ∑ x ∈ E, ‖avgOp E S f x‖ ^ 2 ≤ ∑ x ∈ E, ‖f x‖ ^ 2 := by
  calc
    ∑ x ∈ E, ‖avgOp E S f x‖ ^ 2
      ≤ ∑ x ∈ E, avgOp E S (fun y => ‖f y‖ ^ 2) x :=
        Finset.sum_le_sum fun x _ => norm_avgOp_sq_le hS f x
    _ = ∑ y ∈ E, (∑ x ∈ E, S y x) * ‖f y‖ ^ 2 := by
        simp only [avgOp, smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [hS.symm x y]
    _ ≤ ∑ y ∈ E, 1 * ‖f y‖ ^ 2 :=
        Finset.sum_le_sum fun y hy =>
          mul_le_mul_of_nonneg_right (hS.row_sum_le_one y hy) (sq_nonneg _)
    _ = ∑ y ∈ E, ‖f y‖ ^ 2 := by simp

end AveragingKernel

/-! ## Section 2: Texture fields `N_ω`, `ξ_ω`, `M_ω`, `G_ω`, and contraction `T_ω` -/

section TextureFields

variable {d : Dim} {L : ℕ}

/-- Local Bloch direction field `n(x) = blochDir (χ x) ∈ ℝ³`. -/
def siteBloch (χ : Sites d L → Spinor) (x : Sites d L) : BlochDir :=
  blochDir (χ x)

/-- Smoothed Bloch vector field `N(x) = (𝒮 n)(x)` on `Sites d L`. -/
def textureN (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (χ : Sites d L → Spinor) (x : Sites d L) : BlochDir :=
  avgOp E S (siteBloch χ) x

/-- `N = 𝒮 n` takes values in the closed unit ball `‖N(x)‖ ≤ 1` of `ℝ³`. -/
theorem norm_textureN_le_one {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ}
    (hS : IsAveragingKernel E S) {χ : Sites d L → Spinor}
    (hχ : ∀ x ∈ E, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) (x : Sites d L) :
    ‖textureN E S χ x‖ ≤ 1 := by
  have hsq : ‖textureN E S χ x‖ ^ 2 ≤ 1 := by
    refine (norm_avgOp_sq_le hS (siteBloch χ) x).trans ?_
    by_cases hx : x ∈ E
    · unfold avgOp
      have h1 : ∑ y ∈ E, S x y • ‖siteBloch χ y‖ ^ 2 = ∑ y ∈ E, S x y := by
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [siteBloch, norm_blochDir_of_unit (hχ y hy), one_pow, smul_eq_mul, mul_one]
      rw [h1]
      exact hS.row_sum_le_one x hx
    · rw [avgOp_eq_zero_of_notMem hS _ hx]
      exact zero_le_one
  nlinarith [norm_nonneg (textureN E S χ x)]

lemma textureN_eq_siteBloch_of_isIdentityAt [DecidableEq (Sites d L)]
    {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ}
    (χ : Sites d L → Spinor) {x : Sites d L} (hid : IsIdentityAt E S x) :
    textureN E S χ x = siteBloch χ x :=
  avgOp_eq_self_of_isIdentityAt hid (siteBloch χ)

/-- Section 10 admissibility condition for a spinor field `ξ` associated to `N = 𝒮 n`
and a boundary subset `B₀ ⊆ E` (where `r(x) < ς⁻¹` so `N(x) = n(x)`):
* `ξ(x)` is a unit vector in `ℂ²` everywhere;
* where `‖N(x)‖ > 1/2` on `E`, `ξ(x)` has Bloch direction `N(x) / ‖N(x)‖`;
* on `B₀`, `ξ(x) = χ(x)`. -/
structure IsTextureSpinorField (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (χ : Sites d L → Spinor) (B₀ : Finset (Sites d L)) (ξ : Sites d L → Spinor) : Prop where
  unit : ∀ x : Sites d L, ∑ i : Fin 2, ‖ξ x i‖ ^ 2 = 1
  direction : ∀ x ∈ E, 1 / 2 < ‖textureN E S χ x‖ →
    blochDir (ξ x) = ‖textureN E S χ x‖⁻¹ • textureN E S χ x
  boundary : ∀ x ∈ B₀, ξ x = χ x

/-- Canonical construction of an admissible Section 10 spinor field `ξ_ω`:
`χ(x)` on `B₀` and `canonicalDirSpinor (N(x))` elsewhere. -/
def mkTextureSpinor [DecidableEq (Sites d L)]
    (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (χ : Sites d L → Spinor) (B₀ : Finset (Sites d L)) (x : Sites d L) : Spinor :=
  if x ∈ B₀ then χ x else canonicalDirSpinor (textureN E S χ x)

theorem isTextureSpinorField_mkTextureSpinor [DecidableEq (Sites d L)]
    {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ}
    {χ : Sites d L → Spinor} (hχ : ∀ x : Sites d L, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    {B₀ : Finset (Sites d L)}
    (hB₀ : ∀ x ∈ B₀, textureN E S χ x = siteBloch χ x) :
    IsTextureSpinorField E S χ B₀ (mkTextureSpinor E S χ B₀) where
  unit x := by
    unfold mkTextureSpinor
    split_ifs
    · exact hχ x
    · exact canonicalDirSpinor_unit _
  direction x _ hgt := by
    unfold mkTextureSpinor
    by_cases hxB : x ∈ B₀
    · rw [ite_eq_left hxB, hB₀ x hxB, siteBloch, norm_blochDir_of_unit (hχ x), inv_one, one_smul]
    · rw [ite_eq_right hxB]
      have hne : textureN E S χ x ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hgt
        linarith
      exact blochDir_canonicalDirSpinor hne
  boundary x hxB := by
    simp [mkTextureSpinor, hxB]

/-- Site-level contraction matrix `M_ω(x) = textureMat ϑ (N_ω(x))` on `ℂ²`. -/
def siteTextureMat (ϑ : ℝ → ℝ) (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (χ : Sites d L → Spinor) (x : Sites d L) : Matrix (Fin 2) (Fin 2) ℂ :=
  textureMat ϑ (textureN E S χ x)

/-- Canonical Section 10 contraction matrix `M_ω(x)` using `textureCutoff`. -/
def siteTextureM (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (χ : Sites d L → Spinor) (x : Sites d L) : Matrix (Fin 2) (Fin 2) ℂ :=
  siteTextureMat textureCutoff E S χ x

/-- For *every* admissible spinor field `ξ` (`IsTextureSpinorField`),
`M_ω(x) = ϑ(‖N_ω(x)‖) |ξ̄_ω(x)⟩⟨ξ̄_ω(x)|` at every site `x ∈ E`. -/
theorem siteTextureMat_eq_spinor_proj {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ}
    {χ : Sites d L → Spinor} {B₀ : Finset (Sites d L)} {ξ : Sites d L → Spinor}
    (hξ : IsTextureSpinorField E S χ B₀ ξ) {x : Sites d L} (hx : x ∈ E) :
    siteTextureMat ϑ E S χ x =
      ((ϑ ‖textureN E S χ x‖ : ℝ) : ℂ) • rankOneProj (star (ξ x)) :=
  (textureMat_eq_of_spinor hϑ (textureN E S χ x) (hξ.unit x) (hξ.direction x hx)).symm

theorem siteTextureMat_loewner {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (χ : Sites d L → Spinor) (x : Sites d L) :
    (siteTextureMat ϑ E S χ x).PosSemidef ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) - siteTextureMat ϑ E S χ x).PosSemidef :=
  textureMat_loewner hϑ (textureN E S χ x)

theorem opNorm_siteTextureMat_le_one {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (χ : Sites d L → Spinor) (x : Sites d L) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (siteTextureMat ϑ E S χ x)‖ ≤ 1 :=
  opNorm_textureMat_le_one hϑ (textureN E S χ x)

/-- Tensor embedding `(η ⊗ v)_i = η_i • v` into `SpinorVec H = PiLp 2 (Fin 2 → H)`. -/
def embedSpinor {H : Type*} [AddCommMonoid H] [Module ℂ H]
    (η : Spinor) (v : H) : SpinorVec H :=
  WithLp.toLp 2 fun i : Fin 2 => η i • v

/-- Section 8.3 spinor-amplitude field `F_ω(x) = χ̄(x) ⊗ g(x)`. -/
def embedConjSpinor {H : Type*} [AddCommMonoid H] [Module ℂ H]
    (χ : Sites d L → Spinor) (g : Sites d L → H) (x : Sites d L) : SpinorVec H :=
  embedSpinor (star (χ x)) (g x)

/-- Spinor inner product `⟨η, w⟩ = ∑_{j=0}^1 η̄_j • w_j`, conjugate-linear in `η` and
linear in `w` (matching `HubbardDoping.Spin.ip` for `H = ℂ`). -/
def spinorInner {H : Type*} [AddCommMonoid H] [Module ℂ H]
    (η : Spinor) (w : SpinorVec H) : H :=
  ∑ j : Fin 2, star (η j) • w j

lemma norm_embedSpinor_sq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {η : Spinor} (hη : ∑ i : Fin 2, ‖η i‖ ^ 2 = 1) (v : H) :
    ‖embedSpinor η v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [embedSpinor, norm_smul, mul_pow]
  rw [← Finset.sum_mul, hη, one_mul]

/-- Equation (10.1), first part: `G_ω(x) = M_ω(x) (𝒮 F_ω)(x)`. -/
def textureG {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (ϑ : ℝ → ℝ) (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (χ : Sites d L → Spinor) (F : Sites d L → SpinorVec H) (x : Sites d L) : SpinorVec H :=
  matActSpinor (siteTextureMat ϑ E S χ x) (avgOp E S F x)

/-- Canonical `G_ω = M_ω 𝒮 F_ω` using `textureCutoff`. -/
def textureGM {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (χ : Sites d L → Spinor) (F : Sites d L → SpinorVec H) (x : Sites d L) : SpinorVec H :=
  textureG textureCutoff E S χ F x

/-- Equation (10.1), second part:
`(T_ω g)(x) = ϑ(‖N_ω(x)‖) ⟨ξ̄_ω(x), (𝒮 (χ̄ ⊗ g))(x)⟩`. -/
def textureT {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (ϑ : ℝ → ℝ) (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (χ ξ : Sites d L → Spinor) (g : Sites d L → H) (x : Sites d L) : H :=
  ((ϑ ‖textureN E S χ x‖ : ℝ) : ℂ) •
    spinorInner (star (ξ x)) (avgOp E S (embedConjSpinor χ g) x)

/-- Canonical scalar/spinless operator `T_ω` using `textureCutoff`. -/
def textureTM {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (χ ξ : Sites d L → Spinor) (g : Sites d L → H) (x : Sites d L) : H :=
  textureT textureCutoff E S χ ξ g x

/-- **Exact factorization `G_ω = ξ̄_ω ⊗ T_ω f_ω` (Section 10, after Equation (10.1))**. -/
theorem textureG_eq_star_spinor_smul_textureT
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ}
    {χ : Sites d L → Spinor} {B₀ : Finset (Sites d L)} {ξ : Sites d L → Spinor}
    (hξ : IsTextureSpinorField E S χ B₀ ξ)
    (g : Sites d L → H) {x : Sites d L} (hx : x ∈ E) :
    textureG ϑ E S χ (embedConjSpinor χ g) x =
      embedSpinor (star (ξ x)) (textureT ϑ E S χ ξ g x) := by
  unfold textureG textureT embedSpinor spinorInner
  rw [siteTextureMat_eq_spinor_proj hϑ hξ hx]
  ext i
  simp only [matActSpinor_apply, Matrix.smul_apply, rankOneProj, Matrix.of_apply, smul_eq_mul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  ring

/-- **`T_ω` is a contraction on `ℓ²(E)` (and on `ℓ²(E; H)` for any complex normed space `H`)**:
`∑_{x ∈ E} ‖(T_ω g)(x)‖² ≤ ∑_{x ∈ E} ‖g(x)‖²`. -/
theorem textureT_l2_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ}
    (hS : IsAveragingKernel E S)
    {χ : Sites d L → Spinor} (hχ : ∀ x ∈ E, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    {B₀ : Finset (Sites d L)} {ξ : Sites d L → Spinor}
    (hξ : IsTextureSpinorField E S χ B₀ ξ) (g : Sites d L → H) :
    ∑ x ∈ E, ‖textureT ϑ E S χ ξ g x‖ ^ 2 ≤ ∑ x ∈ E, ‖g x‖ ^ 2 := by
  calc
    ∑ x ∈ E, ‖textureT ϑ E S χ ξ g x‖ ^ 2
      = ∑ x ∈ E, ‖embedSpinor (star (ξ x)) (textureT ϑ E S χ ξ g x)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [norm_embedSpinor_sq (star_spinor_unit (hξ.unit x))]
    _ = ∑ x ∈ E, ‖textureG ϑ E S χ (embedConjSpinor χ g) x‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [textureG_eq_star_spinor_smul_textureT hϑ hξ g hx]
    _ ≤ ∑ x ∈ E, ‖avgOp E S (embedConjSpinor χ g) x‖ ^ 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          unfold textureG siteTextureMat
          exact pow_le_pow_left₀ (norm_nonneg _)
            (norm_textureMat_act_le hϑ (textureN E S χ x) _) 2
    _ ≤ ∑ x ∈ E, ‖embedConjSpinor χ g x‖ ^ 2 :=
          avgOp_l2_le hS (embedConjSpinor χ g)
    _ = ∑ x ∈ E, ‖g x‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          unfold embedConjSpinor
          exact norm_embedSpinor_sq (star_spinor_unit (hχ x hx)) (g x)

/-- **Boundary identity `(T_ω g)(x) = g(x)` when `r(x) < ς⁻¹` (Section 10, after Equation (10.1))**. -/
theorem textureT_eq_self_of_boundary [DecidableEq (Sites d L)]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ}
    {χ : Sites d L → Spinor} (hχ : ∀ x ∈ E, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    {B₀ : Finset (Sites d L)} {ξ : Sites d L → Spinor}
    (hξ : IsTextureSpinorField E S χ B₀ ξ)
    {x : Sites d L} (hxB : x ∈ B₀) (hid : IsIdentityAt E S x)
    (g : Sites d L → H) :
    textureT ϑ E S χ ξ g x = g x := by
  unfold textureT spinorInner
  rw [textureN_eq_siteBloch_of_isIdentityAt χ hid, siteBloch,
    norm_blochDir_of_unit (hχ x hid.1), hϑ.at_one, Complex.ofReal_one, one_smul,
    hξ.boundary x hxB, avgOp_eq_self_of_isIdentityAt hid (embedConjSpinor χ g)]
  simp only [embedConjSpinor, embedSpinor, Pi.star_apply, star_star]
  have hsum : ∑ j : Fin 2, (χ x j) • (star (χ x j) • g x) =
      (∑ j : Fin 2, χ x j * star (χ x j)) • g x := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _
  rw [hsum]
  have h1 : ∑ j : Fin 2, χ x j * star (χ x j) = 1 := by
    have hre : ∑ j : Fin 2, χ x j * star (χ x j) = ∑ j : Fin 2, ((‖χ x j‖ ^ 2 : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun j _ => by
        rw [mul_comm, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hre, ← Complex.ofReal_sum, hχ x hid.1, Complex.ofReal_one]
  rw [h1, one_smul]

end TextureFields

/-! ## Section 3: Lemma 10.1 (differences of `M_ω` and of `G_ω = M_ω 𝒮 F_ω`) -/

section Lemma10_1

variable {d : Dim} {L : ℕ}

/-- **Lemma 10.1, Part 1 (operator-norm form)**:
`‖M_ω(x) - M_ω(y)‖_op ≤ (Lϑ + 2) ‖N_ω(x) - N_ω(y)‖` for all sites `x, y` (in particular
for neighbors), with universal constant `Lϑ + 2` (`18` for `textureCutoff`). -/
theorem lemma_10_1_matrix_opNorm {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (χ : Sites d L → Spinor) (x y : Sites d L) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (siteTextureMat ϑ E S χ x - siteTextureMat ϑ E S χ y)‖ ≤
      (Lϑ + 2) * ‖textureN E S χ x - textureN E S χ y‖ :=
  opNorm_textureMat_sub_le hϑ (textureN E S χ x) (textureN E S χ y)

/-- **Lemma 10.1, Part 1 (Hilbert-Schmidt form)**:
`matHS (M_ω(x) - M_ω(y)) ≤ (Lϑ + 2) ‖N_ω(x) - N_ω(y)‖`. -/
theorem lemma_10_1_matrix_HS {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (χ : Sites d L → Spinor) (x y : Sites d L) :
    matHS (siteTextureMat ϑ E S χ x - siteTextureMat ϑ E S χ y) ≤
      (Lϑ + 2) * ‖textureN E S χ x - textureN E S χ y‖ :=
  matHS_textureMat_sub_le hϑ (textureN E S χ x) (textureN E S χ y)

/-- Canonical Lemma 10.1, Part 1 with `textureCutoff` (universal constant `18`). -/
theorem lemma_10_1_matrix_canonical
    (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (χ : Sites d L → Spinor) (x y : Sites d L) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (siteTextureM E S χ x - siteTextureM E S χ y)‖ ≤
      18 * ‖textureN E S χ x - textureN E S χ y‖ :=
  opNorm_textureM_sub_le (textureN E S χ x) (textureN E S χ y)

/-- **Lemma 10.1, pointwise pair difference bound** (valid for any pair `(x, y)` of sites,
used both on nearest-neighbor bonds in Section 10 and on axis shifts in Section 15.3):
`‖G_ω(x) - G_ω(y)‖² ≤ 2 ‖(𝒮 F_ω)(x) - (𝒮 F_ω)(y)‖² + 2 (Lϑ + 2)² ‖N_ω(x) - N_ω(y)‖² (𝒮 ‖F_ω‖²)(x)`. -/
theorem lemma_10_1_pointwise {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ}
    (hS : IsAveragingKernel E S)
    (χ : Sites d L → Spinor) (F : Sites d L → SpinorVec H)
    (x y : Sites d L) :
    ‖textureG ϑ E S χ F x - textureG ϑ E S χ F y‖ ^ 2 ≤
      2 * ‖avgOp E S F x - avgOp E S F y‖ ^ 2 +
        (2 * (Lϑ + 2) ^ 2) *
          (‖textureN E S χ x - textureN E S χ y‖ ^ 2 *
            avgOp E S (fun z => ‖F z‖ ^ 2) x) := by
  have hsplit : textureG ϑ E S χ F x - textureG ϑ E S χ F y =
      matActSpinor (siteTextureMat ϑ E S χ y) (avgOp E S F x - avgOp E S F y) +
        matActSpinor (siteTextureMat ϑ E S χ x - siteTextureMat ϑ E S χ y) (avgOp E S F x) := by
    unfold textureG
    rw [matActSpinor_sub_right, matActSpinor_sub_left]
    abel
  rw [hsplit]
  set u := matActSpinor (siteTextureMat ϑ E S χ y) (avgOp E S F x - avgOp E S F y)
  set w := matActSpinor (siteTextureMat ϑ E S χ x - siteTextureMat ϑ E S χ y) (avgOp E S F x)
  have hpar : ‖u + w‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u w) 2
    nlinarith [sq_nonneg (‖u‖ - ‖w‖)]
  refine hpar.trans (add_le_add ?_ ?_)
  · have hu : ‖u‖ ≤ ‖avgOp E S F x - avgOp E S F y‖ :=
      norm_textureMat_act_le hϑ (textureN E S χ y) _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) zero_le_two
  · have hw : ‖w‖ ≤ (Lϑ + 2) * ‖textureN E S χ x - textureN E S χ y‖ * ‖avgOp E S F x‖ :=
      norm_textureMat_sub_act_le hϑ (textureN E S χ x) (textureN E S χ y) _
    have hw_sq : ‖w‖ ^ 2 ≤
        (Lϑ + 2) ^ 2 * ‖textureN E S χ x - textureN E S χ y‖ ^ 2 * ‖avgOp E S F x‖ ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hw 2).trans (le_of_eq ?_)
      ring
    have hjensen := norm_avgOp_sq_le hS F x
    calc
      2 * ‖w‖ ^ 2
        ≤ 2 * ((Lϑ + 2) ^ 2 * ‖textureN E S χ x - textureN E S χ y‖ ^ 2 *
            ‖avgOp E S F x‖ ^ 2) := mul_le_mul_of_nonneg_left hw_sq zero_le_two
      _ ≤ 2 * ((Lϑ + 2) ^ 2 * ‖textureN E S χ x - textureN E S χ y‖ ^ 2 *
            avgOp E S (fun z => ‖F z‖ ^ 2) x) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hjensen (by positivity)) zero_le_two
      _ = (2 * (Lϑ + 2) ^ 2) *
            (‖textureN E S χ x - textureN E S χ y‖ ^ 2 *
              avgOp E S (fun z => ‖F z‖ ^ 2) x) := by ring

/-- **Lemma 10.1, Equation (10.2)**:
For every `E₁ ⊆ E` (and more generally any `E₁ : Finset (Sites d L)`), summing over
nearest-neighbor bonds `⟨x, y⟩ ⊂ E₁` (`bonds d L E₁`):
`∑_{⟨x,y⟩ ⊂ E₁} ‖G_ω(x) - G_ω(y)‖² ≤ 2 ∑_{⟨x,y⟩ ⊂ E₁} ‖(𝒮 F_ω)(x) - (𝒮 F_ω)(y)‖² + 2 (Lϑ + 2)² ∑_{⟨x,y⟩ ⊂ E₁} ‖N_ω(x) - N_ω(y)‖² (𝒮 ‖F_ω‖²)(x)`. -/
theorem lemma_10_1 [NeZero L] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ}
    (hS : IsAveragingKernel E S)
    (χ : Sites d L → Spinor) (F : Sites d L → SpinorVec H)
    (E₁ : Finset (Sites d L)) :
    ∑ e ∈ bonds d L E₁, ‖textureG ϑ E S χ F e.1 - textureG ϑ E S χ F e.2‖ ^ 2 ≤
      2 * ∑ e ∈ bonds d L E₁, ‖avgOp E S F e.1 - avgOp E S F e.2‖ ^ 2 +
        (2 * (Lϑ + 2) ^ 2) * ∑ e ∈ bonds d L E₁,
          ‖textureN E S χ e.1 - textureN E S χ e.2‖ ^ 2 *
            avgOp E S (fun z => ‖F z‖ ^ 2) e.1 := by
  refine (Finset.sum_le_sum fun e _ => lemma_10_1_pointwise hϑ hS χ F e.1 e.2).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Canonical Equation (10.2) of Lemma 10.1 using `textureCutoff`, with universal
constants `2` and `648 = 2 * 18 ^ 2` independent of all cell and lattice scales. -/
theorem lemma_10_1_canonical [NeZero L] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ}
    (hS : IsAveragingKernel E S)
    (χ : Sites d L → Spinor) (F : Sites d L → SpinorVec H)
    (E₁ : Finset (Sites d L)) :
    ∑ e ∈ bonds d L E₁, ‖textureGM E S χ F e.1 - textureGM E S χ F e.2‖ ^ 2 ≤
      2 * ∑ e ∈ bonds d L E₁, ‖avgOp E S F e.1 - avgOp E S F e.2‖ ^ 2 +
        648 * ∑ e ∈ bonds d L E₁,
          ‖textureN E S χ e.1 - textureN E S χ e.2‖ ^ 2 *
            avgOp E S (fun z => ‖F z‖ ^ 2) e.1 := by
  simpa only [textureGM, (by norm_num : 2 * ((16 : ℝ) + 2) ^ 2 = 648)] using
    lemma_10_1 (d := d) (L := L) isTextureCutoff_textureCutoff hS χ F E₁

/-- Chained form of Lemma 10.1 exposing the exact Section 9.2 stopping-path input
`∑_{⟨x,y⟩ ⊂ E₁} ‖(𝒮 F)(x) - (𝒮 F)(y)‖² ≤ pathBound`. -/
theorem lemma_10_1_with_stopping_paths [NeZero L]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ}
    (hS : IsAveragingKernel E S)
    (χ : Sites d L → Spinor) (F : Sites d L → SpinorVec H)
    (E₁ : Finset (Sites d L)) {pathBound : ℝ}
    (hpaths : ∑ e ∈ bonds d L E₁, ‖avgOp E S F e.1 - avgOp E S F e.2‖ ^ 2 ≤ pathBound) :
    ∑ e ∈ bonds d L E₁, ‖textureG ϑ E S χ F e.1 - textureG ϑ E S χ F e.2‖ ^ 2 ≤
      2 * pathBound +
        (2 * (Lϑ + 2) ^ 2) * ∑ e ∈ bonds d L E₁,
          ‖textureN E S χ e.1 - textureN E S χ e.2‖ ^ 2 *
            avgOp E S (fun z => ‖F z‖ ^ 2) e.1 :=
  (lemma_10_1 hϑ hS χ F E₁).trans
    (add_le_add (mul_le_mul_of_nonneg_left hpaths zero_le_two) le_rfl)

end Lemma10_1

/-! ## Section 4: Deterministic Whitney-to-cell-pair inequalities behind Lemma 10.2 -/

section Lemma10_2Deterministic

open Classical

variable {d : Dim} {L : ℕ} [NeZero L]

private lemma torusGraph_deg_le_two_mul_dim (x : Sites d L) :
    (((Finset.univ : Finset (Sites d L)).filter
      fun y => (torusGraph d.toNat L).Adj x y).card : ℝ) ≤ 2 * (d.toNat : ℝ) := by
  let pos : Finset (Sites d L) :=
    (Finset.univ : Finset (Fin d.toNat)).image fun j => x + Pi.single j 1
  let neg : Finset (Sites d L) :=
    (Finset.univ : Finset (Fin d.toNat)).image fun j => x - Pi.single j 1
  have hsub : ((Finset.univ : Finset (Sites d L)).filter
      fun y => (torusGraph d.toNat L).Adj x y) ⊆ pos ∪ neg := by
    intro y hy
    obtain ⟨_, j, h | h⟩ := (Finset.mem_filter.mp hy).2
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h.symm⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩)
      rw [h, add_sub_cancel_right]
  have hcard : ((Finset.univ : Finset (Sites d L)).filter
      fun y => (torusGraph d.toNat L).Adj x y).card ≤ 2 * d.toNat := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le pos neg).trans ?_)
    have hp : pos.card ≤ d.toNat := Finset.card_image_le.trans (by simp)
    have hn : neg.card ≤ d.toNat := Finset.card_image_le.trans (by simp)
    omega
  exact_mod_cast hcard

private lemma torusMaxDist_le_one_of_adj {x y : Sites d L}
    (hadj : (torusGraph d.toNat L).Adj x y) :
    torusMaxDist x y ≤ 1 := by
  have aux : ∀ v : ZMod L, v = 1 ∨ v = -1 → min v.val (L - v.val) ≤ 1 := by
    intro v hv
    by_cases hL1 : L = 1
    · subst hL1
      have : v.val < 1 := ZMod.val_lt v
      omega
    · have hL2 : 2 ≤ L := by have := NeZero.pos L; omega
      have hone : (1 : ZMod L).val = 1 := ZMod.val_one_eq_one_mod L ▸ Nat.mod_eq_of_lt hL2
      rcases hv with rfl | rfl
      · rw [hone]; exact min_le_left _ _
      · by_cases h0 : (1 : ZMod L) = 0
        · simp [h0] at hone
        · let _ : NeZero (1 : ZMod L) := ⟨h0⟩
          rw [ZMod.val_neg_of_ne_zero, hone, Nat.sub_sub_self (show 1 ≤ L by omega)]
          exact min_le_right _ _
  unfold torusMaxDist
  refine Finset.sup_le fun i _ => ?_
  rcases hadj with ⟨_, j, hstep | hstep⟩
  · by_cases hij : i = j
    · subst hij
      have hdiff : x i - y i = -1 := by
        rw [hstep, Pi.add_apply, Pi.single_eq_same]; ring
      rw [hdiff]
      exact aux (-1) (Or.inr rfl)
    · have hdiff : x i - y i = 0 := by
        rw [hstep, Pi.add_apply, Pi.single_eq_of_ne hij, add_zero, sub_self]
      rw [hdiff, ZMod.val_zero]
      omega
  · by_cases hij : i = j
    · subst hij
      have hdiff : x i - y i = 1 := by
        rw [hstep, Pi.add_apply, Pi.single_eq_same]; ring
      rw [hdiff]
      exact aux 1 (Or.inl rfl)
    · have hdiff : x i - y i = 0 := by
        rw [hstep, Pi.add_apply, Pi.single_eq_of_ne hij, add_zero, sub_self]
      rw [hdiff, ZMod.val_zero]
      omega

private lemma torusMaxDist_triangle_local (x y z : Sites d L) :
    torusMaxDist x z ≤ torusMaxDist x y + torusMaxDist y z := by
  have ctri : ∀ a b : ZMod L,
      min (a + b).val (L - (a + b).val) ≤
        min a.val (L - a.val) + min b.val (L - b.val) := by
    intro a b
    have neg_min : ∀ w : ZMod L, min (-w).val (L - (-w).val) = min w.val (L - w.val) := by
      intro w
      by_cases hw : w = 0
      · simp [hw]
      · let _ : NeZero w := ⟨hw⟩
        rw [ZMod.val_neg_of_ne_zero]
        have := ZMod.val_lt w
        omega
    have add_le : ∀ u v : ZMod L, min (u + v).val (L - (u + v).val) ≤ u.val + v.val := by
      intro u v
      rw [ZMod.val_add]
      exact (min_le_left _ _).trans (Nat.mod_le _ _)
    have sub_le : ∀ u v : ZMod L, min (u - v).val (L - (u - v).val) ≤ u.val + v.val := by
      intro u v
      rcases le_total v.val u.val with hvu | huv
      · have hcast : ((u.val - v.val : ℕ) : ZMod L) = u - v := by
          rw [Nat.cast_sub hvu, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        have hlt : u.val - v.val < L := by have := ZMod.val_lt u; omega
        have hval : (u - v).val = u.val - v.val := by
          rw [← hcast, ZMod.val_natCast_of_lt hlt]
        exact (min_le_left _ _).trans (by omega)
      · rw [show u - v = -(v - u) by ring, neg_min]
        have hcast : ((v.val - u.val : ℕ) : ZMod L) = v - u := by
          rw [Nat.cast_sub huv, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        have hlt : v.val - u.val < L := by have := ZMod.val_lt v; omega
        have hval : (v - u).val = v.val - u.val := by
          rw [← hcast, ZMod.val_natCast_of_lt hlt]
        exact (min_le_left _ _).trans (by omega)
    by_cases ha : a.val ≤ L - a.val
    · rw [Nat.min_eq_left ha]
      by_cases hb : b.val ≤ L - b.val
      · rw [Nat.min_eq_left hb]; exact add_le a b
      · rw [Nat.min_eq_right (le_of_not_ge hb)]
        have hb0 : b ≠ 0 := by intro h; simp [h] at hb
        let _ : NeZero b := ⟨hb0⟩
        rw [← ZMod.val_neg_of_ne_zero b, show a + b = a - (-b) by ring]
        exact sub_le a (-b)
    · rw [Nat.min_eq_right (le_of_not_ge ha)]
      have ha0 : a ≠ 0 := by intro h; simp [h] at ha
      let _ : NeZero a := ⟨ha0⟩
      by_cases hb : b.val ≤ L - b.val
      · rw [Nat.min_eq_left hb, ← ZMod.val_neg_of_ne_zero a,
          show a + b = b - (-a) by ring, add_comm]
        exact sub_le b (-a)
      · rw [Nat.min_eq_right (le_of_not_ge hb)]
        have hb0 : b ≠ 0 := by intro h; simp [h] at hb
        let _ : NeZero b := ⟨hb0⟩
        rw [← ZMod.val_neg_of_ne_zero a, ← ZMod.val_neg_of_ne_zero b,
          show a + b = -((-a) + (-b)) by ring, neg_min]
        exact add_le (-a) (-b)
  unfold torusMaxDist
  refine Finset.sup_le fun i _ => ?_
  have h1 : x i - z i = (x i - y i) + (y i - z i) := by ring
  rw [h1]
  refine (ctri (x i - y i) (y i - z i)).trans (Nat.add_le_add ?_ ?_)
  · exact Finset.le_sup (f := fun j => min (x j - y j).val (L - (x j - y j).val))
      (Finset.mem_univ i)
  · exact Finset.le_sup (f := fun j => min (y j - z j).val (L - (y j - z j).val))
      (Finset.mem_univ i)

private lemma torusMaxDist_comm_local (x y : Sites d L) :
    torusMaxDist x y = torusMaxDist y x := by
  unfold torusMaxDist
  refine Finset.sup_congr rfl fun i _ => ?_
  set v := x i - y i
  have hneg : y i - x i = -v := by unfold v; ring
  rw [hneg]
  by_cases hv : v = 0
  · simp [hv]
  · let _ : NeZero v := ⟨hv⟩
    rw [ZMod.val_neg_of_ne_zero]
    have := ZMod.val_lt v
    omega

/-- Exact Section 9.1 Whitney scale and gradient-averaging inputs consumed by the
deterministic first paragraph of Lemma 10.2:
* `b(x) ≥ 1`, `b(y) ≤ 2 b(x)` for neighbors, and `(1/2) b(x') ≤ b(x) ≤ 2 b(x')`
  when `dist(x, x') < b(x)`;
* `S(x, x') = 0` when `dist(x, x') ≥ b(x)`;
* along every nearest-neighbor bond `⟨x, y⟩ ⊂ E`, Cauchy-Schwarz over separating
  Whitney shifts and double cube averaging bounds `‖(𝒮 n)(x) - (𝒮 n)(y)‖²` by
  `C_W b(x)^{-(2 + 2d)}` times the sum of `‖n(z) - n(z')‖²` over `z ∈ E` with
  `dist(x, z) < b(x)` and `z' ∈ E` with `dist(y, z') < b(y)` (note `C_W = 16 · 32^d`
  from Lemma 9.1(b),(c), and when `b(x) = b(y) = 1` the strict inequalities force
  `z = x` and `z' = y`). -/
structure IsWhitneyTextureInput (E : Finset (Sites d L))
    (S : Sites d L → Sites d L → ℝ) (b : Sites d L → ℝ) (CW : ℝ) : Prop
    extends IsAveragingKernel E S where
  c_nonneg : 0 ≤ CW
  one_le_scale : ∀ x, 1 ≤ b x
  scale_adj : ∀ x y, (torusGraph d.toNat L).Adj x y → b y ≤ 2 * b x
  scale_local : ∀ x x', (torusMaxDist x x' : ℝ) < b x →
    (1 / 2 : ℝ) * b x' ≤ b x ∧ b x ≤ 2 * b x'
  kernel_range : ∀ x x', b x ≤ (torusMaxDist x x' : ℝ) → S x x' = 0
  bond_diff_sq : ∀ {x y : Sites d L}, x ∈ E → y ∈ E → (torusGraph d.toNat L).Adj x y →
    ∀ n : Sites d L → BlochDir,
      ‖avgOp E S n x - avgOp E S n y‖ ^ 2 ≤
        (CW / (b x) ^ (2 + 2 * d.toNat)) *
          ∑ z ∈ E.filter (fun z => (torusMaxDist x z : ℝ) < b x),
            ∑ z' ∈ E.filter (fun z' => (torusMaxDist y z' : ℝ) < b y),
              ‖n z - n z'‖ ^ 2

/-- **Sharp bond-preserving deterministic reduction behind Lemma 10.2**:
Preserves the exact strict-ball supports `dist(x, z) < b(x)`, `dist(y, z') < b(y)`,
and `dist(x, x') < b(x)` so that at `b(x) = b(y) = 1` only `x' = x`, `z = x'`, and
`z' = y` (a neighbor of `x'` in `E`) appear. -/
theorem lemma_10_2_deterministic_bond_sum {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ} {b : Sites d L → ℝ} {CW : ℝ}
    (hW : IsWhitneyTextureInput E S b CW)
    (χ : Sites d L → Spinor) (F : Sites d L → SpinorVec H)
    {E₁ : Finset (Sites d L)} (hE₁ : E₁ ⊆ E) :
    ∑ e ∈ bonds d L E₁,
      ‖textureN E S χ e.1 - textureN E S χ e.2‖ ^ 2 *
        avgOp E S (fun x' => ‖F x'‖ ^ 2) e.1 ≤
      CW * ∑ x' ∈ E, ‖F x'‖ ^ 2 *
        ∑ e ∈ (bonds d L E₁).filter (fun e => (torusMaxDist e.1 x' : ℝ) < b e.1),
          (S e.1 x' / (b e.1) ^ (2 + 2 * d.toNat)) *
            ∑ z ∈ E.filter (fun z => (torusMaxDist e.1 z : ℝ) < b e.1),
              ∑ z' ∈ E.filter (fun z' => (torusMaxDist e.2 z' : ℝ) < b e.2),
                ‖siteBloch χ z - siteBloch χ z'‖ ^ 2 := by
  have hbond : ∀ e ∈ bonds d L E₁,
      ‖textureN E S χ e.1 - textureN E S χ e.2‖ ^ 2 *
        avgOp E S (fun x' => ‖F x'‖ ^ 2) e.1 ≤
      ∑ x' ∈ E, ‖F x'‖ ^ 2 *
        (if (torusMaxDist e.1 x' : ℝ) < b e.1 then
          CW * ((S e.1 x' / (b e.1) ^ (2 + 2 * d.toNat)) *
            ∑ z ∈ E.filter (fun z => (torusMaxDist e.1 z : ℝ) < b e.1),
              ∑ z' ∈ E.filter (fun z' => (torusMaxDist e.2 z' : ℝ) < b e.2),
                ‖siteBloch χ z - siteBloch χ z'‖ ^ 2)
        else 0) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨he_prod, hadj⟩
    rcases Finset.mem_product.mp he_prod with ⟨he1, he2⟩
    have hdiff := hW.bond_diff_sq (hE₁ he1) (hE₁ he2) hadj (siteBloch χ)
    have havg_nn : 0 ≤ avgOp E S (fun x' => ‖F x'‖ ^ 2) e.1 :=
      Finset.sum_nonneg fun x' _ => mul_nonneg (hW.nonneg e.1 x') (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_right hdiff havg_nn).trans (le_of_eq ?_)
    unfold avgOp
    simp only [smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    by_cases hlt : (torusMaxDist e.1 x' : ℝ) < b e.1
    · rw [ite_eq_left hlt]
      ring
    · rw [ite_eq_right hlt, hW.kernel_range e.1 x' (le_of_not_gt hlt)]
      ring
  refine (Finset.sum_le_sum hbond).trans (le_of_eq ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_filter, ← Finset.mul_sum]
  ring

/-- **Hole-centered deterministic reduction behind Lemma 10.2** (collapsing the
bond sum via `∑_{x ∈ E₁} S(x, x') ≤ 1` and `deg(x) ≤ 2 d`, as in the first paragraph
of the proof of Lemma 10.2):
For every `E₁ ⊆ E`, with `C_d = (2 d) · 2^{2 + 2d} · C_W`,
`∑_{⟨x,y⟩ ⊂ E₁} ‖N(x) - N(y)‖² (𝒮 ‖F‖²)(x) ≤ C_d ∑_{x' ∈ E : dist(x', E₁) < 2 b(x')} ‖F(x')‖² b(x')^{-(2 + 2d)} ∑_{z, z' ∈ E ∩ B(x', 7 b(x'))} ‖n(z) - n(z')‖²`. -/
theorem lemma_10_2_deterministic_hole_sum {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ} {b : Sites d L → ℝ} {CW : ℝ}
    (hW : IsWhitneyTextureInput E S b CW)
    (χ : Sites d L → Spinor) (F : Sites d L → SpinorVec H)
    {E₁ : Finset (Sites d L)} (hE₁ : E₁ ⊆ E) :
    ∑ e ∈ bonds d L E₁,
      ‖textureN E S χ e.1 - textureN E S χ e.2‖ ^ 2 *
        avgOp E S (fun x' => ‖F x'‖ ^ 2) e.1 ≤
      ((2 * (d.toNat : ℝ)) * (2 : ℝ) ^ (2 + 2 * d.toNat) * CW) *
        ∑ x' ∈ E.filter (fun x' => ∃ x ∈ E₁, (torusMaxDist x x' : ℝ) < 2 * b x'),
          (‖F x'‖ ^ 2 / (b x') ^ (2 + 2 * d.toNat)) *
            ∑ z ∈ E.filter (fun z => (torusMaxDist x' z : ℝ) ≤ 7 * b x'),
              ∑ z' ∈ E.filter (fun z' => (torusMaxDist x' z' : ℝ) ≤ 7 * b x'),
                ‖siteBloch χ z - siteBloch χ z'‖ ^ 2 := by
  refine (lemma_10_2_deterministic_bond_sum hW χ F hE₁).trans ?_
  set Kexp : ℕ := 2 + 2 * d.toNat
  let Dsum (x' : Sites d L) : ℝ :=
    ∑ z ∈ E.filter (fun z => (torusMaxDist x' z : ℝ) ≤ 7 * b x'),
      ∑ z' ∈ E.filter (fun z' => (torusMaxDist x' z' : ℝ) ≤ 7 * b x'),
        ‖siteBloch χ z - siteBloch χ z'‖ ^ 2
  have hD_nn : ∀ x', 0 ≤ Dsum x' := fun x' =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpt_x' : ∀ x' ∈ E,
      ∑ e ∈ (bonds d L E₁).filter (fun e => (torusMaxDist e.1 x' : ℝ) < b e.1),
        (S e.1 x' / (b e.1) ^ Kexp) *
          ∑ z ∈ E.filter (fun z => (torusMaxDist e.1 z : ℝ) < b e.1),
            ∑ z' ∈ E.filter (fun z' => (torusMaxDist e.2 z' : ℝ) < b e.2),
              ‖siteBloch χ z - siteBloch χ z'‖ ^ 2 ≤
      if ∃ x ∈ E₁, (torusMaxDist x x' : ℝ) < 2 * b x' then
        ((2 * (d.toNat : ℝ)) * (2 : ℝ) ^ Kexp / (b x') ^ Kexp) * Dsum x'
      else 0 := by
    intro x' hx'E
    by_cases hex : ∃ x ∈ E₁, (torusMaxDist x x' : ℝ) < 2 * b x'
    · rw [ite_eq_left hex]
      have hbx'_pos : 0 < b x' := zero_lt_one.trans_le (hW.one_le_scale x')
      have h1_bx' : 1 ≤ b x' := hW.one_le_scale x'
      have hbond_le : ∀ e ∈ (bonds d L E₁).filter (fun e => (torusMaxDist e.1 x' : ℝ) < b e.1),
          (S e.1 x' / (b e.1) ^ Kexp) *
            ∑ z ∈ E.filter (fun z => (torusMaxDist e.1 z : ℝ) < b e.1),
              ∑ z' ∈ E.filter (fun z' => (torusMaxDist e.2 z' : ℝ) < b e.2),
                ‖siteBloch χ z - siteBloch χ z'‖ ^ 2 ≤
          S e.1 x' * (((2 : ℝ) ^ Kexp / (b x') ^ Kexp) * Dsum x') := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨he_bond, hlt_x'⟩
        rcases Finset.mem_filter.mp he_bond with ⟨_, hadj⟩
        have hcomp := hW.scale_local e.1 x' hlt_x'
        have hbe_pos : 0 < b e.1 := zero_lt_one.trans_le (hW.one_le_scale e.1)
        have hscale_inv : 1 / (b e.1) ^ Kexp ≤ (2 : ℝ) ^ Kexp / (b x') ^ Kexp := by
          have hpow := pow_le_pow_left₀ (by positivity) hcomp.1 Kexp
          rw [div_le_div_iff₀ (pow_pos hbe_pos Kexp) (pow_pos hbx'_pos Kexp)]
          calc
            1 * (b x') ^ Kexp = (2 : ℝ) ^ Kexp * ((1 / 2 : ℝ) * b x') ^ Kexp := by
              rw [mul_pow, ← mul_assoc, ← mul_pow]; norm_num
            _ ≤ (2 : ℝ) ^ Kexp * (b e.1) ^ Kexp :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
        have hsub_z : E.filter (fun z => (torusMaxDist e.1 z : ℝ) < b e.1) ⊆
            E.filter (fun z => (torusMaxDist x' z : ℝ) ≤ 7 * b x') := by
          intro z hz
          rcases Finset.mem_filter.mp hz with ⟨hzE, hdz⟩
          refine Finset.mem_filter.mpr ⟨hzE, ?_⟩
          have htri : (torusMaxDist x' z : ℝ) ≤
              (torusMaxDist x' e.1 : ℝ) + (torusMaxDist e.1 z : ℝ) := by
            exact_mod_cast torusMaxDist_triangle_local x' e.1 z
          rw [torusMaxDist_comm_local x' e.1] at htri
          linarith [hcomp.2]
        have hsub_z' : E.filter (fun z' => (torusMaxDist e.2 z' : ℝ) < b e.2) ⊆
            E.filter (fun z' => (torusMaxDist x' z' : ℝ) ≤ 7 * b x') := by
          intro z' hz'
          rcases Finset.mem_filter.mp hz' with ⟨hz'E, hdz'⟩
          refine Finset.mem_filter.mpr ⟨hz'E, ?_⟩
          have hadj_le : (torusMaxDist e.1 e.2 : ℝ) ≤ 1 := by
            exact_mod_cast torusMaxDist_le_one_of_adj hadj
          have htri1 : torusMaxDist x' z' ≤
              torusMaxDist x' e.1 + torusMaxDist e.1 e.2 + torusMaxDist e.2 z' := by
            have t1 := torusMaxDist_triangle_local x' e.1 z'
            have t2 := torusMaxDist_triangle_local e.1 e.2 z'
            omega
          have htri_r : (torusMaxDist x' z' : ℝ) ≤
              (torusMaxDist e.1 x' : ℝ) + (torusMaxDist e.1 e.2 : ℝ) +
                (torusMaxDist e.2 z' : ℝ) := by
            rw [torusMaxDist_comm_local e.1 x']
            exact_mod_cast htri1
          have hbe2 : b e.2 ≤ 2 * b e.1 := hW.scale_adj e.1 e.2 hadj
          linarith [hcomp.2, h1_bx']
        have hsum_sub :
            (∑ z ∈ E.filter (fun z => (torusMaxDist e.1 z : ℝ) < b e.1),
              ∑ z' ∈ E.filter (fun z' => (torusMaxDist e.2 z' : ℝ) < b e.2),
                ‖siteBloch χ z - siteBloch χ z'‖ ^ 2) ≤ Dsum x' := by
          dsimp only [Dsum]
          refine (Finset.sum_le_sum fun z _ =>
            Finset.sum_le_sum_of_subset_of_nonneg hsub_z' fun _ _ _ => sq_nonneg _).trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_z fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc
          (S e.1 x' / (b e.1) ^ Kexp) *
              ∑ z ∈ E.filter (fun z => (torusMaxDist e.1 z : ℝ) < b e.1),
                ∑ z' ∈ E.filter (fun z' => (torusMaxDist e.2 z' : ℝ) < b e.2),
                  ‖siteBloch χ z - siteBloch χ z'‖ ^ 2
            = S e.1 x' * ((1 / (b e.1) ^ Kexp) *
                ∑ z ∈ E.filter (fun z => (torusMaxDist e.1 z : ℝ) < b e.1),
                  ∑ z' ∈ E.filter (fun z' => (torusMaxDist e.2 z' : ℝ) < b e.2),
                    ‖siteBloch χ z - siteBloch χ z'‖ ^ 2) := by ring
          _ ≤ S e.1 x' * (((2 : ℝ) ^ Kexp / (b x') ^ Kexp) * Dsum x') :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hscale_inv hsum_sub
                  (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
                  (by positivity))
                (hW.nonneg e.1 x')
      refine (Finset.sum_le_sum hbond_le).trans ?_
      rw [← Finset.sum_mul]
      have hsumS : ∑ e ∈ (bonds d L E₁).filter (fun e => (torusMaxDist e.1 x' : ℝ) < b e.1),
          S e.1 x' ≤ 2 * (d.toNat : ℝ) := by
        have hsubB : (bonds d L E₁).filter (fun e => (torusMaxDist e.1 x' : ℝ) < b e.1) ⊆
            E ×ˢ (Finset.univ : Finset (Sites d L)) := by
          intro e he
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp he).1 with ⟨hp, _⟩
          exact Finset.mem_product.mpr ⟨hE₁ (Finset.mem_product.mp hp).1, Finset.mem_univ _⟩
        calc
          ∑ e ∈ (bonds d L E₁).filter (fun e => (torusMaxDist e.1 x' : ℝ) < b e.1), S e.1 x'
            ≤ ∑ e ∈ (E ×ˢ (Finset.univ : Finset (Sites d L))).filter
                (fun e => (torusGraph d.toNat L).Adj e.1 e.2), S e.1 x' := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hW.nonneg e.1 x')
              intro e he
              exact Finset.mem_filter.mpr ⟨hsubB he,
                (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩
          _ = ∑ x ∈ E, S x x' *
                (((Finset.univ : Finset (Sites d L)).filter
                  fun y => (torusGraph d.toNat L).Adj x y).card : ℝ) := by
              rw [Finset.sum_filter, Finset.sum_product]
              refine Finset.sum_congr rfl fun x _ => ?_
              dsimp only
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ E, S x' x * (2 * (d.toNat : ℝ)) :=
              Finset.sum_le_sum fun x _ => by
                rw [hW.symm x x']
                exact mul_le_mul_of_nonneg_left
                  (torusGraph_deg_le_two_mul_dim x) (hW.nonneg x' x)
          _ = (∑ x ∈ E, S x' x) * (2 * (d.toNat : ℝ)) := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * (2 * (d.toNat : ℝ)) :=
              mul_le_mul_of_nonneg_right (hW.row_sum_le_one x' hx'E) (by positivity)
          _ = 2 * (d.toNat : ℝ) := one_mul _
      calc
        (∑ e ∈ (bonds d L E₁).filter (fun e => (torusMaxDist e.1 x' : ℝ) < b e.1), S e.1 x') *
            (((2 : ℝ) ^ Kexp / (b x') ^ Kexp) * Dsum x')
          ≤ (2 * (d.toNat : ℝ)) * (((2 : ℝ) ^ Kexp / (b x') ^ Kexp) * Dsum x') :=
            mul_le_mul_of_nonneg_right hsumS (mul_nonneg (by positivity) (hD_nn x'))
        _ = ((2 * (d.toNat : ℝ)) * (2 : ℝ) ^ Kexp / (b x') ^ Kexp) * Dsum x' := by ring
    · rw [ite_eq_right hex]
      have hemp : (bonds d L E₁).filter (fun e => (torusMaxDist e.1 x' : ℝ) < b e.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he hlt
        rcases Finset.mem_product.mp (Finset.mem_filter.mp he).1 with ⟨he1, _⟩
        have hcomp := hW.scale_local e.1 x' hlt
        exact hex ⟨e.1, he1, hlt.trans_le hcomp.2⟩
      rw [hemp, Finset.sum_empty]
  have hstep : CW * ∑ x' ∈ E, ‖F x'‖ ^ 2 *
      ∑ e ∈ (bonds d L E₁).filter (fun e => (torusMaxDist e.1 x' : ℝ) < b e.1),
        (S e.1 x' / (b e.1) ^ Kexp) *
          ∑ z ∈ E.filter (fun z => (torusMaxDist e.1 z : ℝ) < b e.1),
            ∑ z' ∈ E.filter (fun z' => (torusMaxDist e.2 z' : ℝ) < b e.2),
              ‖siteBloch χ z - siteBloch χ z'‖ ^ 2 ≤
      CW * ∑ x' ∈ E, ‖F x'‖ ^ 2 *
        (if ∃ x ∈ E₁, (torusMaxDist x x' : ℝ) < 2 * b x' then
          ((2 * (d.toNat : ℝ)) * (2 : ℝ) ^ Kexp / (b x') ^ Kexp) * Dsum x'
        else 0) :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x' hx' => mul_le_mul_of_nonneg_left (hpt_x' x' hx') (sq_nonneg _))
      hW.c_nonneg
  refine hstep.trans (le_of_eq ?_)
  simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  dsimp only [Dsum, Kexp]
  ring

/-- **Deterministic `ω`-label integral bound behind Lemma 10.2**:
Combines `lemma_10_2_deterministic_hole_sum` with Equation (10.3)
(`ampl_blochDir_sub_sq_integral_le` from `WeakExchange.TextureSpin`) for any cell
partition `cell : Sites d L → ι`, fixed non-active hole positions `X̂`, and hole
family `Ψ : Sites d L → Cfg (Sites d L) → ℂ` with dummy spins on `insert x' X̂`
and spin threshold `m ≥ 1` (e.g. `m = ⌈l³ / 2⌉`), with all universal constants
explicit and independent of `L`, `R`, `l`, `w`, and the cell partition. -/
theorem lemma_10_2_deterministic_label_integral
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ} {b : Sites d L → ℝ} {CW : ℝ}
    (hW : IsWhitneyTextureInput E S b CW)
    (cell : Sites d L → ι) (Xhat : Finset (Sites d L))
    (Ψ : Sites d L → Cfg (Sites d L) → ℂ)
    (hDummy : ∀ x' ∈ E, Dummy (insert x' Xhat) (Ψ x'))
    {E₁ : Finset (Sites d L)} (hE₁ : E₁ ⊆ E)
    {m : ℕ} (hm1 : 1 ≤ m) :
    let χ_ω (ω : ι → Label (Sites d L)) (z : Sites d L) : Spinor := dirVec (ω (cell z)).1
    let F_ω (ω : ι → Label (Sites d L)) (x' : Sites d L) : SpinorVec ℂ :=
      embedConjSpinor (χ_ω ω) (fun y => ampl cell (insert y Xhat) ω (Ψ y)) x'
    ∫ ω : ι → Label (Sites d L),
      (∑ e ∈ bonds d L E₁,
        ‖textureN E S (χ_ω ω) e.1 - textureN E S (χ_ω ω) e.2‖ ^ 2 *
          avgOp E S (fun x' => ‖F_ω ω x'‖ ^ 2) e.1)
      ∂(allMeasure (Sites d L) ι) ≤
    ((2 * (d.toNat : ℝ)) * (2 : ℝ) ^ (2 + 2 * d.toNat) * CW) *
      ∑ x' ∈ E.filter (fun x' => ∃ x ∈ E₁, (torusMaxDist x x' : ℝ) < 2 * b x'),
        ((1 / (b x') ^ (2 + 2 * d.toNat)) *
          ∑ z ∈ E.filter (fun z => (torusMaxDist x' z : ℝ) ≤ 7 * b x'),
            ∑ z' ∈ E.filter (fun z' => (torusMaxDist x' z' : ℝ) ≤ 7 * b x'),
              if cell z = cell z' then 0
              else (16 / (m : ℝ)) * sqn (Ψ x') +
                (80 / (m : ℝ) ^ 2) *
                  pairSum (cellSites cell (insert x' Xhat) (cell z) ∪
                    cellSites cell (insert x' Xhat) (cell z')) (Ψ x') +
                (if (cellSites cell (insert x' Xhat) (cell z)).card < m ∨
                    (cellSites cell (insert x' Xhat) (cell z')).card < m then
                  4 * sqn (Ψ x') else 0)) := by
  intro χ_ω F_ω
  have hunit_ω : ∀ ω z, ∑ j : Fin 2, ‖χ_ω ω z j‖ ^ 2 = 1 := fun ω z => by
    have h := dirVec_normSq (ω (cell z)).1
    simpa only [χ_ω, Fin.sum_univ_two, Complex.normSq_eq_norm_sq] using h
  have hnorm_F : ∀ ω x', ‖F_ω ω x'‖ ^ 2 = ‖ampl cell (insert x' Xhat) ω (Ψ x')‖ ^ 2 :=
    fun ω x' => norm_embedSpinor_sq (star_spinor_unit (hunit_ω ω x')) _
  let S_act := E.filter (fun x' => ∃ x ∈ E₁, (torusMaxDist x x' : ℝ) < 2 * b x')
  let B7 (x' : Sites d L) := E.filter (fun z => (torusMaxDist x' z : ℝ) ≤ 7 * b x')
  set C_d : ℝ := (2 * (d.toNat : ℝ)) * (2 : ℝ) ^ (2 + 2 * d.toNat) * CW
  have hC_nn : 0 ≤ C_d := by
    have := hW.c_nonneg
    positivity
  let rhs_ω (ω : ι → Label (Sites d L)) : ℝ :=
    C_d * ∑ x' ∈ S_act, (1 / (b x') ^ (2 + 2 * d.toNat)) *
      ∑ z ∈ B7 x', ∑ z' ∈ B7 x',
        ‖blochDir (dirVec (ω (cell z)).1) - blochDir (dirVec (ω (cell z')).1)‖ ^ 2 *
          ‖ampl cell (insert x' Xhat) ω (Ψ x')‖ ^ 2
  have hpt_le : ∀ ω,
      (∑ e ∈ bonds d L E₁,
        ‖textureN E S (χ_ω ω) e.1 - textureN E S (χ_ω ω) e.2‖ ^ 2 *
          avgOp E S (fun x' => ‖F_ω ω x'‖ ^ 2) e.1) ≤ rhs_ω ω := by
    intro ω
    refine (lemma_10_2_deterministic_hole_sum hW (χ_ω ω) (F_ω ω) hE₁).trans (le_of_eq ?_)
    dsimp only [rhs_ω, C_d, S_act, B7]
    congr 1
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [hnorm_F, div_eq_mul_inv, mul_comm (‖ampl cell (insert x' Xhat) ω (Ψ x')‖ ^ 2),
      one_div, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z' _ => ?_
    dsimp only [siteBloch, χ_ω]
    ring
  have hint_pair : ∀ x' ∈ S_act, ∀ z ∈ B7 x', ∀ z' ∈ B7 x',
      Integrable (fun ω : ι → Label (Sites d L) =>
        ‖blochDir (dirVec (ω (cell z)).1) - blochDir (dirVec (ω (cell z')).1)‖ ^ 2 *
          ‖ampl cell (insert x' Xhat) ω (Ψ x')‖ ^ 2)
        (allMeasure (Sites d L) ι) := fun x' hx' z _ z' _ =>
    (ampl_blochDir_sub_sq_integral_le cell (insert x' Xhat) (Ψ x')
      (hDummy x' (Finset.mem_filter.mp hx').1) (cell z) (cell z') hm1).1
  have hint_rhs : Integrable rhs_ω (allMeasure (Sites d L) ι) := by
    refine Integrable.const_mul ?_ C_d
    refine integrable_finsetSum S_act fun x' hx' => Integrable.const_mul ?_ _
    refine integrable_finsetSum (B7 x') fun z hz =>
      integrable_finsetSum (B7 x') fun z' hz' => hint_pair x' hx' z hz z' hz'
  have hlhs_nn : ∀ ω, 0 ≤ ∑ e ∈ bonds d L E₁,
      ‖textureN E S (χ_ω ω) e.1 - textureN E S (χ_ω ω) e.2‖ ^ 2 *
        avgOp E S (fun x' => ‖F_ω ω x'‖ ^ 2) e.1 := fun ω =>
    Finset.sum_nonneg fun e _ => mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun x' _ => mul_nonneg (hW.nonneg e.1 x') (sq_nonneg _))
  -- Use `integral_mono_of_nonneg` once we verify measurability of LHS!
  have hmeas_lhs : Measurable (fun ω : ι → Label (Sites d L) =>
      ∑ e ∈ bonds d L E₁,
        ‖textureN E S (χ_ω ω) e.1 - textureN E S (χ_ω ω) e.2‖ ^ 2 *
          avgOp E S (fun x' => ‖F_ω ω x'‖ ^ 2) e.1) := by
    have hm_bloch : ∀ (z : Sites d L) (a : Fin 3),
        Measurable (fun ω : ι → Label (Sites d L) => blochVec (χ_ω ω z) a) := by
      intro z a
      have hcoord (i : Fin 2) : Measurable (fun ω : ι → Label (Sites d L) => χ_ω ω z i) :=
        (measurable_dirVec_label i).comp (measurable_pi_apply (cell z))
      have heq : (fun ω : ι → Label (Sites d L) => blochVec (χ_ω ω z) a) =
          fun ω => (∑ i : Fin 2, conj (χ_ω ω z i) * ∑ j : Fin 2, pauli a i j * χ_ω ω z j).re := by
        funext ω
        simp [blochVec, dotProduct, Matrix.mulVec]
      rw [heq]
      refine Complex.continuous_re.measurable.comp
        (Finset.measurable_sum Finset.univ fun i _ => ?_)
      exact (Complex.continuous_conj.measurable.comp (hcoord i)).mul
        (Finset.measurable_sum Finset.univ fun j _ => measurable_const.mul (hcoord j))
    have hm_N : ∀ (x : Sites d L) (a : Fin 3),
        Measurable (fun ω : ι → Label (Sites d L) => textureN E S (χ_ω ω) x a) := by
      intro x a
      have heq : (fun ω : ι → Label (Sites d L) => textureN E S (χ_ω ω) x a) =
          fun ω => ∑ y ∈ E, S x y * blochVec (χ_ω ω y) a := by
        funext ω
        simp [textureN, avgOp, siteBloch]
      rw [heq]
      exact Finset.measurable_sum E fun y _ => measurable_const.mul (hm_bloch y a)
    have hm_Ndiff : ∀ x y : Sites d L,
        Measurable (fun ω : ι → Label (Sites d L) =>
          ‖textureN E S (χ_ω ω) x - textureN E S (χ_ω ω) y‖ ^ 2) := by
      intro x y
      have heq : (fun ω : ι → Label (Sites d L) =>
          ‖textureN E S (χ_ω ω) x - textureN E S (χ_ω ω) y‖ ^ 2) =
          fun ω => ∑ a : Fin 3, (textureN E S (χ_ω ω) x a - textureN E S (χ_ω ω) y a) ^ 2 := by
        funext ω
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun a _ => by simp [Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun a _ => ((hm_N x a).sub (hm_N y a)).pow_const 2
    have hm_ampl : ∀ x' : Sites d L,
        Measurable (fun ω : ι → Label (Sites d L) =>
          ‖ampl cell (insert x' Xhat) ω (Ψ x')‖ ^ 2) := by
      intro x'
      unfold ampl
      refine (Measurable.norm ?_).pow_const 2
      refine Finset.measurable_sum Finset.univ fun σ _ => ?_
      refine (Complex.continuous_conj.measurable.comp ?_).mul measurable_const
      exact Finset.measurable_prod Finset.univ fun k _ =>
        (measurable_cellVec_label (cellSites cell (insert x' Xhat) k) σ).comp
          (measurable_pi_apply k)
    refine Finset.measurable_sum (bonds d L E₁) fun e _ => (hm_Ndiff e.1 e.2).mul ?_
    have heq_avg : (fun ω : ι → Label (Sites d L) =>
        avgOp E S (fun x' => ‖F_ω ω x'‖ ^ 2) e.1) =
        fun ω => ∑ x' ∈ E, S e.1 x' * ‖ampl cell (insert x' Xhat) ω (Ψ x')‖ ^ 2 := by
      funext ω
      simp [avgOp, hnorm_F]
    rw [heq_avg]
    exact Finset.measurable_sum E fun x' _ => measurable_const.mul (hm_ampl x')
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall hlhs_nn) hint_rhs
    (Filter.Eventually.of_forall hpt_le)).trans ?_
  dsimp only [rhs_ω]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hC_nn
  rw [integral_finsetSum S_act fun x' hx' =>
    Integrable.const_mul (integrable_finsetSum (B7 x') fun z hz =>
      integrable_finsetSum (B7 x') fun z' hz' => hint_pair x' hx' z hz z' hz') _]
  refine Finset.sum_le_sum fun x' hx' => ?_
  have hbx'_pos : 0 < b x' := zero_lt_one.trans_le (hW.one_le_scale x')
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [integral_finsetSum (B7 x') fun z hz =>
    integrable_finsetSum (B7 x') fun z' hz' => hint_pair x' hx' z hz z' hz']
  refine Finset.sum_le_sum fun z _ => ?_
  rw [integral_finsetSum (B7 x') fun z' hz' => hint_pair x' hx' _ ‹_› z' hz']
  refine Finset.sum_le_sum fun z' _ => ?_
  exact (ampl_blochDir_sub_sq_integral_le cell (insert x' Xhat) (Ψ x')
    (hDummy x' (Finset.mem_filter.mp hx').1) (cell z) (cell z') hm1).2

end Lemma10_2Deterministic

/-! ## Section 5: `WeakExchange.OneBody.Pair` texture and Lemma 15.2(c) -/

namespace Pair

variable {d : Dim} {L : ℕ} [NeZero L] (p : Pair d L)

/-- Every column `k` of `p.F` at site `x` lies in the range of `rankOneProj (p.χ x)`
(and vanishes when `x ∉ p.Ω`). -/
theorem row_eq_zero_of_notMem {x : Sites d L} (hx : x ∉ p.Ω) (i : Fin 2) (k : Orb d L) :
    p.F (x, i) k = 0 := by
  have hdiag := (Complex.nonneg_iff.mp (p.cap.diag_nonneg (i := (x, i)))).1
  simp only [Matrix.sub_apply, spinProjection, hx, and_false, ↓reduceIte, Matrix.of_apply,
    zero_sub, Complex.neg_re, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum] at hdiag
  have hsum : ∑ k' : Orb d L, ‖p.F (x, i) k'‖ ^ 2 ≤ 0 := by
    have heq : ∑ k' : Orb d L, (p.F (x, i) k' * star (p.F (x, i) k')).re =
        ∑ k' : Orb d L, ‖p.F (x, i) k'‖ ^ 2 :=
      Finset.sum_congr rfl fun k' _ => by
        rw [mul_comm, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  have hsingle : ‖p.F (x, i) k‖ ^ 2 ≤ ∑ k' : Orb d L, ‖p.F (x, i) k'‖ ^ 2 :=
    Finset.single_le_sum (f := fun k' : Orb d L => ‖p.F (x, i) k'‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have h0 : ‖p.F (x, i) k‖ = 0 := by nlinarith [norm_nonneg (p.F (x, i) k)]
  exact norm_eq_zero.mp h0

theorem row_carried (x : Sites d L) (k : Orb d L) :
    rankOneProj (p.χ x) *ᵥ (fun i => p.F (x, i) k) = (fun i => p.F (x, i) k) := by
  by_cases hx : x ∈ p.Ω
  · let Qx : Matrix (Fin 2) (Fin 2) ℂ := 1 - rankOneProj (p.χ x)
    have hQh : Qxᴴ = Qx := by
      dsimp only [Qx]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, rankOneProj_conjTranspose_self]
    have hQ2 : Qx * Qx = Qx := by
      dsimp only [Qx]
      rw [sub_mul, one_mul, mul_sub, mul_one, rankOneProj_mul_self_of_unit (p.unit x),
        sub_self, sub_zero]
    have hQP : Qx * rankOneProj (p.χ x) = 0 := by
      dsimp only [Qx]
      rw [sub_mul, one_mul, rankOneProj_mul_self_of_unit (p.unit x), sub_self]
    let E_x : Matrix (Fin 2) (Orb d L) ℂ :=
      Matrix.of fun i j => if j.1 = x then Qx i j.2 else 0
    have hpsd := p.cap.mul_mul_conjTranspose_same E_x
    have hEP : E_x * spinProjection (d := d) p.Ω p.χ * E_xᴴ = 0 := by
      ext i₁ i₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, E_x, spinProjection,
        Matrix.of_apply, Matrix.zero_apply]
      have h1 : ∀ m : Orb d L,
          (∑ l : Orb d L, (if l.1 = x then Qx i₁ l.2 else 0) *
            (if l.1 = m.1 ∧ l.1 ∈ p.Ω then rankOneProj (p.χ l.1) l.2 m.2 else 0)) =
          if m.1 = x then (Qx * rankOneProj (p.χ x)) i₁ m.2 else 0 := by
        intro m
        rw [Fintype.sum_prod_type]
        by_cases hmx : m.1 = x
        · subst hmx
          rw [Finset.sum_eq_single m.1]
          · simp [hx, Matrix.mul_apply]
          · intro y _ hy; simp [hy]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        · rw [ite_eq_right hmx]
          refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun s _ => ?_
          by_cases hyx : y = x
          · subst hyx; simp [Ne.symm hmx]
          · simp [hyx]
      simp_rw [h1, hQP, Matrix.zero_apply, ite_self, zero_mul]
      simp
    rw [Matrix.mul_sub, Matrix.sub_mul, hEP, zero_sub] at hpsd
    have hEF : ∀ i : Fin 2, ∀ k' : Orb d L,
        (E_x * p.F) i k' = (Qx *ᵥ fun j => p.F (x, j) k') i := by
      intro i k'
      simp only [Matrix.mul_apply, E_x, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · simp [Matrix.mulVec, dotProduct]
      · intro y _ hy; simp [hy]
      · intro hnot; exact (hnot (Finset.mem_univ x)).elim
    have hzero_vec : Qx *ᵥ (fun j => p.F (x, j) k) = 0 := by
      funext i
      have hdiag := (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := i))).1
      have hexp : ((-(E_x * (p.F * p.Fᴴ) * E_xᴴ)) i i).re =
          -∑ k' : Orb d L, ‖(Qx *ᵥ fun j => p.F (x, j) k') i‖ ^ 2 := by
        have hassoc : E_x * (p.F * p.Fᴴ) * E_xᴴ = (E_x * p.F) * (E_x * p.F)ᴴ := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
        rw [Matrix.neg_apply, hassoc, Complex.neg_re, Matrix.mul_apply, Complex.re_sum]
        congr 1
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Matrix.conjTranspose_apply, hEF i k', mul_comm, RCLike.star_def,
          Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hexp] at hdiag
      have hsingle : ‖(Qx *ᵥ fun j => p.F (x, j) k) i‖ ^ 2 ≤
          ∑ k' : Orb d L, ‖(Qx *ᵥ fun j => p.F (x, j) k') i‖ ^ 2 :=
        Finset.single_le_sum (f := fun k' : Orb d L => ‖(Qx *ᵥ fun j => p.F (x, j) k') i‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      have h0 : ‖(Qx *ᵥ fun j => p.F (x, j) k) i‖ = 0 := by
        nlinarith [norm_nonneg ((Qx *ᵥ fun j => p.F (x, j) k) i)]
      exact norm_eq_zero.mp h0
    dsimp only [Qx] at hzero_vec
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hzero_vec
    exact hzero_vec.symm
  · have hz : (fun i => p.F (x, i) k) = 0 := funext fun i => p.row_eq_zero_of_notMem hx i k
    rw [hz, Matrix.mulVec_zero]

/-- **Lemma 15.2(c) for `WeakExchange.OneBody.Pair`**:
`‖blochDir (p.χ x) - blochDir (p.χ y)‖² ∑_k ‖F_k(x)‖² ≤ 4 ∑_k ‖F_k(x) - F_k(y)‖²`
for all sites `x, y : Sites d L`, with universal constant `4` (`2²`). -/
theorem blochDir_sub_mul_row_le (x y : Sites d L) :
    ‖blochDir (p.χ x) - blochDir (p.χ y)‖ ^ 2 *
      (∑ k : Orb d L, sq2 (fun i => p.F (x, i) k)) ≤
      4 * ∑ k : Orb d L, sq2 (fun i => p.F (x, i) k - p.F (y, i) k) := by
  rw [norm_blochDir_sub_sq_eq_four_mul_angle (p.unit x) (p.unit y), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 4)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  set u : Spinor := fun i => p.F (x, i) k
  set v : Spinor := fun i => p.F (y, i) k
  have hu : rankOneProj (p.χ x) *ᵥ u = u := p.row_carried x k
  have hv : rankOneProj (p.χ y) *ᵥ v = v := p.row_carried y k
  let Py := rankOneProj (p.χ y)
  have hPy_proj : IsProj Py :=
    ⟨rankOneProj_conjTranspose_self _, rankOneProj_mul_self_of_unit (p.unit y)⟩
  have hpyth_diff : sq2 ((1 - Py) *ᵥ (u - v)) ≤ sq2 (u - v) := by
    have hsplit := HubbardPlane.sq2_sub_proj hPy_proj (u - v)
    have hnn : 0 ≤ sq2 (Py *ᵥ (u - v)) := sq2_nonneg _
    have heq1 : (1 - Py) *ᵥ (u - v) = (u - v) - Py *ᵥ (u - v) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [heq1]
    change HubbardPlane.sq2 ((u - v) - Py *ᵥ (u - v)) ≤ sq2 (u - v)
    rw [hsplit]
    change sq2 (u - v) - sq2 (Py *ᵥ (u - v)) ≤ sq2 (u - v)
    linarith
  have hv_kill : (1 - Py) *ᵥ (u - v) = (1 - Py) *ᵥ u := by
    have hv' : Py *ᵥ v = v := hv
    have hz : (1 - Py) *ᵥ v = 0 := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv', sub_self]
    rw [Matrix.mulVec_sub, hz, sub_zero]
  rw [hv_kill] at hpyth_diff
  refine le_trans ?_ hpyth_diff
  have hu_line : u = (ip (p.χ x) u) • p.χ x := by
    conv_lhs => rw [← hu]
    funext i
    simp [rankOneProj, Matrix.mulVec, dotProduct, ip, mul_comm]
    ring
  have hpyth_u : sq2 ((1 - Py) *ᵥ u) = sq2 u - sq2 (Py *ᵥ u) := by
    have hsplit := HubbardPlane.sq2_sub_proj hPy_proj u
    have heq1 : (1 - Py) *ᵥ u = u - Py *ᵥ u := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [heq1]
    exact hsplit
  have hsq_u : sq2 u = ‖ip (p.χ x) u‖ ^ 2 := by
    conv_lhs => rw [hu_line]
    unfold sq2
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [← Finset.mul_sum, p.unit x, mul_one]
  have hsq_Py_u : sq2 (Py *ᵥ u) = ‖ip (p.χ y) (p.χ x)‖ ^ 2 * ‖ip (p.χ x) u‖ ^ 2 := by
    have hPy_vec : Py *ᵥ u = (ip (p.χ x) u * ip (p.χ y) (p.χ x)) • p.χ y := by
      conv_lhs => rw [hu_line, Matrix.mulVec_smul]
      funext i
      simp only [Py, rankOneProj, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul]
      have hip_yx : ip (p.χ y) (p.χ x) = ∑ j : Fin 2, star (p.χ y j) * p.χ x j := rfl
      have hsum_eq : ∑ j : Fin 2, p.χ y i * star (p.χ y j) * p.χ x j =
          (∑ j : Fin 2, star (p.χ y j) * p.χ x j) * p.χ y i := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hip_yx, hsum_eq]
      ring
    rw [hPy_vec]
    unfold sq2
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [← Finset.mul_sum, p.unit y, mul_one, mul_comm]
  have hip_symm : ‖ip (p.χ y) (p.χ x)‖ = ‖ip (p.χ x) (p.χ y)‖ := by
    have hconj : ip (p.χ y) (p.χ x) = star (ip (p.χ x) (p.χ y)) := by
      simp [ip, dotProduct, Fin.sum_univ_two]
      ring
    rw [hconj, norm_star]
  rw [hpyth_u, hsq_u, hsq_Py_u, hip_symm]
  unfold angle
  linarith

/-- Averaging operator lifted to a block-scalar `Kernel d L` on `E × Fin 2`. -/
def avgKernel (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ) : Kernel d L :=
  Matrix.of fun i j => if i.1 ∈ E ∧ j.1 ∈ E ∧ i.2 = j.2 then (S i.1 j.1 : ℂ) else 0

/-- Site-diagonal `Kernel d L` applying `directBlochMat ϑ ((𝒮 n)(x))` on `E`. -/
def directTextureBlock (ϑ : ℝ → ℝ) (E : Finset (Sites d L))
    (S : Sites d L → Sites d L → ℝ) : Kernel d L :=
  Matrix.of fun i j =>
    if i.1 = j.1 ∧ i.1 ∈ E then directBlochMat ϑ (textureN E S p.χ i.1) i.2 j.2 else 0

/-- Smoothed square factor `G = M 𝒮 F` of `p : Pair d L` on `E` (Section 15.2). -/
def textureFactor (ϑ : ℝ → ℝ) (E : Finset (Sites d L))
    (S : Sites d L → Sites d L → ℝ) : Kernel d L :=
  p.directTextureBlock ϑ E S * avgKernel E S * p.F

private lemma one_sub_spinProjection_posSemidef (Ω : Finset (Sites d L))
    {χ : Sites d L → Spinor} (hχ : ∀ x, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) :
    ((1 : Kernel d L) - spinProjection (d := d) Ω χ).PosSemidef := by
  have hsq : ((1 : Kernel d L) - spinProjection (d := d) Ω χ)ᴴ *
      ((1 : Kernel d L) - spinProjection (d := d) Ω χ) =
      (1 : Kernel d L) - spinProjection (d := d) Ω χ := by
    have hPh : (spinProjection (d := d) Ω χ)ᴴ = spinProjection (d := d) Ω χ := by
      ext i j
      rcases i with ⟨x, s⟩
      rcases j with ⟨y, t⟩
      by_cases hxy : x = y
      · subst hxy
        by_cases hx : x ∈ Ω
        · simp [spinProjection, hx, rankOneProj, mul_comm]
        · simp [spinProjection, hx]
      · simp [spinProjection, hxy, Ne.symm hxy]
    have hP2 : spinProjection (d := d) Ω χ * spinProjection (d := d) Ω χ =
        spinProjection (d := d) Ω χ := by
      ext i j
      rcases i with ⟨x, s⟩
      rcases j with ⟨y, t⟩
      simp only [Matrix.mul_apply, spinProjection, Matrix.of_apply, Fintype.sum_prod_type]
      by_cases hxy : x = y
      · subst hxy
        by_cases hx : x ∈ Ω
        · rw [Finset.sum_eq_single x]
          · simp only [hx, and_self, ↓reduceIte]
            have hm := congrFun (congrFun (rankOneProj_mul_self_of_unit (hχ x)) s) t
            simpa [Matrix.mul_apply] using hm
          · intro z _ hzx; simp [Ne.symm hzx]
          · intro hnot; exact (hnot (Finset.mem_univ x)).elim
        · simp [hx]
      · simp only [hxy, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun u _ => ?_
        by_cases hxz : x = z
        · subst hxz; simp [hxy]
        · simp [hxz]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh,
      sub_mul, one_mul, mul_sub, mul_one, hP2, sub_self, sub_zero]
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma one_sub_avgKernel_sq_posSemidef {E : Finset (Sites d L)}
    {S : Sites d L → Sites d L → ℝ} (hS : IsAveragingKernel E S) :
    ((1 : Kernel d L) - avgKernel E S * (avgKernel E S)ᴴ).PosSemidef := by
  let A := avgKernel E S
  have hAh : Aᴴ = A := by
    ext i j
    simp only [A, avgKernel, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h : j.1 ∈ E ∧ i.1 ∈ E ∧ j.2 = i.2
    · rcases h with ⟨hj, hi, hs⟩
      rw [ite_eq_left ⟨hj, hi, hs⟩, ite_eq_left ⟨hi, hj, hs.symm⟩, hS.symm j.1 i.1,
        Complex.star_def, Complex.conj_ofReal]
    · have h' : ¬ (i.1 ∈ E ∧ j.1 ∈ E ∧ i.2 = j.2) := fun ⟨hi, hj, hs⟩ => h ⟨hj, hi, hs.symm⟩
      rw [ite_eq_right h, ite_eq_right h', star_zero]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_one.sub (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian)
    fun v => ?_
  have hquad : star v ⬝ᵥ ((1 : Kernel d L) - A * Aᴴ) *ᵥ v =
      (((∑ i : Orb d L, ‖v i‖ ^ 2) - ∑ i : Orb d L, ‖(A *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
    nth_rw 1 [← hAh]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    simp only [dotProduct, Pi.star_apply]
    rw [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by
        rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    · exact Finset.sum_congr rfl fun i _ => by
        rw [hAh, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hle : ∑ i : Orb d L, ‖(A *ᵥ v) i‖ ^ 2 ≤ ∑ i : Orb d L, ‖v i‖ ^ 2 := by
    have hswap1 : ∑ i : Orb d L, ‖(A *ᵥ v) i‖ ^ 2 =
        ∑ s : Fin 2, ∑ x : Sites d L, ‖(A *ᵥ v) (x, s)‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hswap2 : ∑ i : Orb d L, ‖v i‖ ^ 2 =
        ∑ s : Fin 2, ∑ x : Sites d L, ‖v (x, s)‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hswap1, hswap2]
    refine Finset.sum_le_sum fun s _ => ?_
    have hA_val : ∀ x : Sites d L,
        (A *ᵥ v) (x, s) =
          if x ∈ E then avgOp E S (fun y => v (y, s)) x else 0 := by
      intro x
      simp only [A, avgKernel, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
      by_cases hx : x ∈ E
      · rw [ite_eq_left hx, avgOp, ← Finset.sum_subset (Finset.subset_univ E)]
        · refine Finset.sum_congr rfl fun y hy => ?_
          rw [Finset.sum_eq_single s]
          · simp [hx, hy, Complex.real_smul]
          · intro t _ hts; simp [Ne.symm hts]
          · intro hnot; exact (hnot (Finset.mem_univ s)).elim
        · intro y _ hyE
          exact Finset.sum_eq_zero fun t _ => by simp [hyE]
      · rw [ite_eq_right hx]
        exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun t _ => by simp [hx]
    simp_rw [hA_val]
    have hlhs : ∑ x : Sites d L, ‖if x ∈ E then avgOp E S (fun y => v (y, s)) x else 0‖ ^ 2 =
        ∑ x ∈ E, ‖avgOp E S (fun y => v (y, s)) x‖ ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ E)]
      · exact Finset.sum_congr rfl fun x hx => by simp [hx]
      · intro x _ hx; simp [hx]
    rw [hlhs]
    exact (avgOp_l2_le hS (fun y => v (y, s))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) fun _ _ _ => sq_nonneg _)
  rw [hquad]
  exact Complex.nonneg_iff.mpr ⟨by simpa only [Complex.ofReal_re, sub_nonneg] using hle, by rw [Complex.ofReal_im]⟩

private def siteDiag (E : Finset (Sites d L))
    (B : Sites d L → Matrix (Fin 2) (Fin 2) ℂ) : Kernel d L :=
  Matrix.of fun i j => if i.1 = j.1 ∧ i.1 ∈ E then B i.1 i.2 j.2 else 0

omit [NeZero L] in
private lemma siteDiag_sub (E : Finset (Sites d L))
    (B₁ B₂ : Sites d L → Matrix (Fin 2) (Fin 2) ℂ) :
    siteDiag E B₁ - siteDiag E B₂ = siteDiag E (fun x => B₁ x - B₂ x) := by
  ext i j
  simp only [siteDiag, Matrix.sub_apply, Matrix.of_apply]
  split_ifs <;> simp

private lemma siteDiag_mul_conjTranspose (E : Finset (Sites d L))
    (B : Sites d L → Matrix (Fin 2) (Fin 2) ℂ) :
    siteDiag E B * (siteDiag E B)ᴴ = siteDiag E (fun x => B x * (B x)ᴴ) := by
  ext i j
  rcases i with ⟨x, s⟩
  rcases j with ⟨y, t⟩
  simp only [siteDiag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type]
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x ∈ E
    · rw [Finset.sum_eq_single x]
      · simp [hx]
      · intro z _ hzx; simp [Ne.symm hzx]
      · intro hnot; exact (hnot (Finset.mem_univ x)).elim
    · simp [hx]
  · simp only [hxy, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun u _ => ?_
    by_cases hxz : x = z
    · subst hxz; simp [Ne.symm hxy]
    · simp [hxz]

/-- Loewner cap `0 ≤ G Gᴴ ≤ spinProjection E ξ` for the smoothed one-body factor
`G = p.textureFactor ϑ E S = M 𝒮 F` (Section 15.2). -/
theorem textureCap {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ}
    (hS : IsAveragingKernel E S)
    {B₀ : Finset (Sites d L)} {ξ : Sites d L → Spinor}
    (hξ : IsTextureSpinorField E S p.χ B₀ ξ) :
    (spinProjection (d := d) E ξ -
      p.textureFactor ϑ E S * (p.textureFactor ϑ E S)ᴴ).PosSemidef := by
  let M : Kernel d L := p.directTextureBlock ϑ E S
  let A : Kernel d L := avgKernel E S
  let P₀ : Kernel d L := spinProjection (d := d) p.Ω p.χ
  let P₁ : Kernel d L := spinProjection (d := d) E ξ
  have h1F : ((1 : Kernel d L) - p.F * p.Fᴴ).PosSemidef := by
    have hsum := (one_sub_spinProjection_posSemidef (d := d) p.Ω p.unit).add p.cap
    have heq : ((1 : Kernel d L) - P₀) + (P₀ - p.F * p.Fᴴ) = (1 : Kernel d L) - p.F * p.Fᴴ := by
      abel
    simpa only [P₀, heq] using hsum
  have hstep3 : (M * (A * Aᴴ) * Mᴴ -
      p.textureFactor ϑ E S * (p.textureFactor ϑ E S)ᴴ).PosSemidef := by
    have hc := h1F.mul_mul_conjTranspose_same (M * A)
    have heq : (M * A) * ((1 : Kernel d L) - p.F * p.Fᴴ) * (M * A)ᴴ =
        M * (A * Aᴴ) * Mᴴ - p.textureFactor ϑ E S * (p.textureFactor ϑ E S)ᴴ := by
      dsimp only [textureFactor, M, A]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rwa [heq] at hc
  have hstep2 : (M * Mᴴ - M * (A * Aᴴ) * Mᴴ).PosSemidef := by
    have hc := (one_sub_avgKernel_sq_posSemidef hS).mul_mul_conjTranspose_same M
    have heq : M * ((1 : Kernel d L) - A * Aᴴ) * Mᴴ = M * Mᴴ - M * (A * Aᴴ) * Mᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    rwa [heq] at hc
  have hstep1 : (P₁ - M * Mᴴ).PosSemidef := by
    let D : Kernel d L := siteDiag E fun x =>
      ((Real.sqrt (1 - (ϑ ‖textureN E S p.χ x‖) ^ 2) : ℝ) : ℂ) • rankOneProj (ξ x)
    have hDD : P₁ - M * Mᴴ = D * Dᴴ := by
      have hP₁ : P₁ = siteDiag E (fun x => rankOneProj (ξ x)) := rfl
      have hM : M = siteDiag E (fun x => directBlochMat ϑ (textureN E S p.χ x)) := rfl
      rw [hP₁, hM, siteDiag_mul_conjTranspose, siteDiag_sub, siteDiag_mul_conjTranspose]
      ext i j
      simp only [siteDiag, Matrix.of_apply]
      by_cases h : i.1 = j.1 ∧ i.1 ∈ E
      · rw [ite_eq_left h, ite_eq_left h]
        set x := i.1
        have hx : x ∈ E := h.2
        have hMx : directBlochMat ϑ (textureN E S p.χ x) =
            ((ϑ ‖textureN E S p.χ x‖ : ℝ) : ℂ) • rankOneProj (ξ x) :=
          (directBlochMat_eq_of_spinor hϑ (textureN E S p.χ x) (hξ.unit x)
            (hξ.direction x hx)).symm
        set c : ℝ := ϑ ‖textureN E S p.χ x‖
        have hc0 : 0 ≤ c := hϑ.nonneg _
        have hc1 : c ≤ 1 := hϑ.le_one _
        have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
        have hP_proj : rankOneProj (ξ x) * (rankOneProj (ξ x))ᴴ = rankOneProj (ξ x) := by
          rw [rankOneProj_conjTranspose_self, rankOneProj_mul_self_of_unit (hξ.unit x)]
        have hM_sq : directBlochMat ϑ (textureN E S p.χ x) *
            (directBlochMat ϑ (textureN E S p.χ x))ᴴ =
            ((c ^ 2 : ℝ) : ℂ) • rankOneProj (ξ x) := by
          rw [hMx, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
            hP_proj, smul_smul, Complex.star_def, Complex.conj_ofReal]
          congr 1
          push_cast
          ring
        have hD_sq : (((Real.sqrt (1 - c ^ 2) : ℝ) : ℂ) • rankOneProj (ξ x)) *
            (((Real.sqrt (1 - c ^ 2) : ℝ) : ℂ) • rankOneProj (ξ x))ᴴ =
            ((1 - c ^ 2 : ℝ) : ℂ) • rankOneProj (ξ x) := by
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
            hP_proj, smul_smul, Complex.star_def, Complex.conj_ofReal,
            ← Complex.ofReal_mul, ← sq, Real.sq_sqrt h1c]
        change (rankOneProj (ξ x) - directBlochMat ϑ (textureN E S p.χ x) *
          (directBlochMat ϑ (textureN E S p.χ x))ᴴ) i.2 j.2 =
          ((((Real.sqrt (1 - c ^ 2) : ℝ) : ℂ) • rankOneProj (ξ x)) *
            (((Real.sqrt (1 - c ^ 2) : ℝ) : ℂ) • rankOneProj (ξ x))ᴴ) i.2 j.2
        rw [hM_sq, hD_sq]
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.ofReal_sub, Complex.ofReal_one]
        ring
      · simp [h]
    rw [hDD]
    exact Matrix.posSemidef_self_mul_conjTranspose D
  have hsum := (hstep1.add hstep2).add hstep3
  have htel : (P₁ - M * Mᴴ) + (M * Mᴴ - M * (A * Aᴴ) * Mᴴ) +
      (M * (A * Aᴴ) * Mᴴ - p.textureFactor ϑ E S * (p.textureFactor ϑ E S)ᴴ) =
      P₁ - p.textureFactor ϑ E S * (p.textureFactor ϑ E S)ᴴ := by
    abel
  rwa [htel] at hsum

/-- Smoothed one-body `Pair d L` supported on `(E, ξ)` with factor `G = M 𝒮 F`
(Section 15.2). -/
def texturePair {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (hS : IsAveragingKernel E S)
    (B₀ : Finset (Sites d L)) (ξ : Sites d L → Spinor)
    (hξ : IsTextureSpinorField E S p.χ B₀ ξ) : Pair d L where
  Ω := E
  χ := ξ
  unit := hξ.unit
  F := p.textureFactor ϑ E S
  cap := p.textureCap hϑ hS hξ

/-- Column `k` of `p.F` viewed as a `SpinorVec ℂ` field on `Sites d L`. -/
def colSpinor (k : Orb d L) (x : Sites d L) : SpinorVec ℂ :=
  WithLp.toLp 2 fun i : Fin 2 => p.F (x, i) k

/-- Explicit site-spinor representation of `p.textureFactor ϑ E S`:
`(M 𝒮 F)_{(x, i), k} = (directBlochMat ϑ (N(x)) · (𝒮 F_k)(x))_i`. -/
theorem textureFactor_apply (ϑ : ℝ → ℝ)
    {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ}
    (hS : IsAveragingKernel E S) (x : Sites d L) (i : Fin 2) (k : Orb d L) :
    p.textureFactor ϑ E S (x, i) k =
      matActSpinor (directBlochMat ϑ (textureN E S p.χ x))
        (avgOp E S (p.colSpinor k) x) i := by
  let B : Kernel d L := avgKernel E S * p.F
  have hAF : ∀ z ∈ E, ∀ j : Fin 2,
      B (z, j) k = avgOp E S (p.colSpinor k) z j := by
    intro z hz j
    simp only [B, avgKernel, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    have havg : avgOp E S (p.colSpinor k) z j = ∑ y ∈ E, (S z y : ℂ) * p.F (y, j) k := by
      simp [avgOp, colSpinor, Complex.real_smul]
    rw [havg, ← Finset.sum_subset (Finset.subset_univ E)]
    · refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.sum_eq_single j]
      · simp [hz, hy]
      · intro t _ htj; simp [Ne.symm htj]
      · intro hnot; exact (hnot (Finset.mem_univ j)).elim
    · intro y _ hyE
      exact Finset.sum_eq_zero fun t _ => by simp [hyE]
  have hmulB : p.textureFactor ϑ E S = p.directTextureBlock ϑ E S * B := by
    unfold textureFactor
    exact Matrix.mul_assoc _ _ _
  rw [hmulB]
  simp only [Matrix.mul_apply, directTextureBlock, Matrix.of_apply, Fintype.sum_prod_type,
    matActSpinor_apply, smul_eq_mul]
  by_cases hx : x ∈ E
  · rw [Finset.sum_eq_single x]
    · simp only [true_and, hx, ↓reduceIte]
      exact Finset.sum_congr rfl fun j _ =>
        congrArg (directBlochMat ϑ (textureN E S p.χ x) i j * ·) (hAF x hx j)
    · intro z _ hzx; simp [Ne.symm hzx]
    · intro hnot; exact (hnot (Finset.mem_univ x)).elim
  · rw [avgOp_eq_zero_of_notMem hS (p.colSpinor k) hx]
    have hrhs : ∑ j : Fin 2, directBlochMat ϑ (textureN E S p.χ x) i j * (0 : SpinorVec ℂ) j = 0 := by
      simp
    rw [hrhs]
    exact Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun j _ => by simp [hx]

/-- **One-body `Pair` Lemma 10.1 / Section 15.3 difference bound** for `p.textureFactor ϑ E S`
between any two sites `x, y : Sites d L` (including both nearest-neighbor bonds and
axis shifts `y = x + t e_a` in `Pair.shifted`). -/
theorem textureFactor_delta_sq_sum_le {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsTextureCutoff ϑ Lϑ)
    {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ}
    (hS : IsAveragingKernel E S) (x y : Sites d L) :
    ∑ k : Orb d L, sq2 (fun i => p.textureFactor ϑ E S (y, i) k -
        p.textureFactor ϑ E S (x, i) k) ≤
      2 * ∑ k : Orb d L, ‖avgOp E S (p.colSpinor k) x - avgOp E S (p.colSpinor k) y‖ ^ 2 +
        (2 * (Lϑ + 2) ^ 2) *
          (‖textureN E S p.χ x - textureN E S p.χ y‖ ^ 2 *
            avgOp E S (fun z => ∑ k : Orb d L, sq2 (fun i => p.F (z, i) k)) x) := by
  have hcol : ∀ k : Orb d L,
      sq2 (fun i => p.textureFactor ϑ E S (y, i) k - p.textureFactor ϑ E S (x, i) k) ≤
        2 * ‖avgOp E S (p.colSpinor k) x - avgOp E S (p.colSpinor k) y‖ ^ 2 +
          (2 * (Lϑ + 2) ^ 2) *
            (‖textureN E S p.χ x - textureN E S p.χ y‖ ^ 2 *
              avgOp E S (fun z => sq2 (fun i => p.F (z, i) k)) x) := by
    intro k
    let gx : SpinorVec ℂ :=
      matActSpinor (directBlochMat ϑ (textureN E S p.χ x)) (avgOp E S (p.colSpinor k) x)
    let gy : SpinorVec ℂ :=
      matActSpinor (directBlochMat ϑ (textureN E S p.χ y)) (avgOp E S (p.colSpinor k) y)
    have hsq_eq : sq2 (fun i => p.textureFactor ϑ E S (y, i) k -
        p.textureFactor ϑ E S (x, i) k) = ‖gx - gy‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      unfold sq2
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      have hsub_eq : p.textureFactor ϑ E S (y, i) k - p.textureFactor ϑ E S (x, i) k =
          gy i - gx i :=
        congrArg₂ Sub.sub (p.textureFactor_apply ϑ hS y i k) (p.textureFactor_apply ϑ hS x i k)
      rw [hsub_eq, PiLp.sub_apply, norm_sub_rev]
    rw [hsq_eq]
    have hsplit : gx - gy =
        matActSpinor (directBlochMat ϑ (textureN E S p.χ y))
          (avgOp E S (p.colSpinor k) x - avgOp E S (p.colSpinor k) y) +
        matActSpinor (directBlochMat ϑ (textureN E S p.χ x) -
            directBlochMat ϑ (textureN E S p.χ y))
          (avgOp E S (p.colSpinor k) x) := by
      dsimp only [gx, gy]
      rw [matActSpinor_sub_right, matActSpinor_sub_left]
      abel
    rw [hsplit]
    set u := matActSpinor (directBlochMat ϑ (textureN E S p.χ y))
      (avgOp E S (p.colSpinor k) x - avgOp E S (p.colSpinor k) y)
    set w := matActSpinor (directBlochMat ϑ (textureN E S p.χ x) -
        directBlochMat ϑ (textureN E S p.χ y))
      (avgOp E S (p.colSpinor k) x)
    have hpar : ‖u + w‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u w) 2
      nlinarith [sq_nonneg (‖u‖ - ‖w‖)]
    refine hpar.trans (add_le_add ?_ ?_)
    · have hu : ‖u‖ ≤ ‖avgOp E S (p.colSpinor k) x - avgOp E S (p.colSpinor k) y‖ :=
        norm_directBlochMat_act_le hϑ (textureN E S p.χ y) _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) zero_le_two
    · have hw : ‖w‖ ≤ (Lϑ + 2) * ‖textureN E S p.χ x - textureN E S p.χ y‖ *
          ‖avgOp E S (p.colSpinor k) x‖ :=
        norm_directBlochMat_sub_act_le hϑ (textureN E S p.χ x) (textureN E S p.χ y) _
      have hw_sq : ‖w‖ ^ 2 ≤
          (Lϑ + 2) ^ 2 * ‖textureN E S p.χ x - textureN E S p.χ y‖ ^ 2 *
            ‖avgOp E S (p.colSpinor k) x‖ ^ 2 := by
        refine (pow_le_pow_left₀ (norm_nonneg _) hw 2).trans (le_of_eq ?_)
        ring
      have hjensen : ‖avgOp E S (p.colSpinor k) x‖ ^ 2 ≤
          avgOp E S (fun z => sq2 (fun i => p.F (z, i) k)) x := by
        have hj := norm_avgOp_sq_le hS (p.colSpinor k) x
        have heq : (fun z => ‖p.colSpinor k z‖ ^ 2) = fun z => sq2 (fun i => p.F (z, i) k) := by
          funext z
          rw [PiLp.norm_sq_eq_of_L2]
          rfl
        rwa [heq] at hj
      calc
        2 * ‖w‖ ^ 2
          ≤ 2 * ((Lϑ + 2) ^ 2 * ‖textureN E S p.χ x - textureN E S p.χ y‖ ^ 2 *
              ‖avgOp E S (p.colSpinor k) x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hw_sq zero_le_two
        _ ≤ 2 * ((Lϑ + 2) ^ 2 * ‖textureN E S p.χ x - textureN E S p.χ y‖ ^ 2 *
              avgOp E S (fun z => sq2 (fun i => p.F (z, i) k)) x) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hjensen (by positivity)) zero_le_two
        _ = (2 * (Lϑ + 2) ^ 2) *
              (‖textureN E S p.χ x - textureN E S p.χ y‖ ^ 2 *
                avgOp E S (fun z => sq2 (fun i => p.F (z, i) k)) x) := by ring
  refine (Finset.sum_le_sum fun k _ => hcol k).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 3
  unfold avgOp
  simp only [smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm

end Pair
end WeakExchange
