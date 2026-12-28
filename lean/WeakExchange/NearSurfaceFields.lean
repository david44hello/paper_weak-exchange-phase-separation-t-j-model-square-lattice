-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.OneBody
public import WeakExchange.Truncate
public import WeakExchange.Whitney
public import WeakExchange.SingleSpin
public import WeakExchange.Surface
import Mathlib

/-!
# Finite geometric fields, texture matrix, and spin-difference bounds

For any one-body `Pair d L` (`d ∈ {.d2, .d3}`) and interior region `I ⊆ Sites d L`
with exterior `E = Iᶜ`, we develop finite definitions of the Section 9, 10, and 15.2
geometric fields:
* the local Bloch direction `spinDir p x = blochVec (p.χ x)` (`n(x)`),
* the Whitney-averaged direction `whitneyDir ς kc I p = 𝒮 n` (`N(x)`),
* the cutoff class `IsTextureCutoff` and concrete cutoff `textureCutoff`,
* the `2 × 2` texture matrix `textureMatrix ϑ N = ϑ(|N|) blochProj(N / |N|)` (`M(x)`),
  its contraction and global Lipschitz bounds (Lemma 10.1), and its exact carrier
  identity on the columns of `p.F`,
* the Whitney-averaged field `whitneyField = 𝒮 F`, the projected exterior field
  `textureField = M 𝒮 F` (`G`), and the combined field `nearSurfaceField` (`F¹`),
* Lemma 15.2(c) (`spinDir_sub_sq_mul_siteNormSq_le`): `|n(x) - n(y)|² ‖F(x)‖² ≤ 4 ‖F(x) - F(y)‖²`,
* componentwise Whitney local-ball and axis-separation inequalities for `N` and `𝒮 F`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace NearSurface

open HubbardCoexistence HubbardFerro HubbardSurface
open HubbardTexture (sq2 IsProj)
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-! ### Euclidean geometry on `Fin 3 → ℝ` -/

/-- Squared Euclidean norm `∑ a, (v a)²` of a vector in `ℝ³`. -/
def vecNormSq (v : Fin 3 → ℝ) : ℝ :=
  ∑ a : Fin 3, (v a) ^ 2

/-- Euclidean norm `|v|` of a vector in `ℝ³`. -/
def vecNorm (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (vecNormSq v)

/-- Normalized direction `|v|⁻¹ v` in `ℝ³` (`0` at the origin). -/
def dirOf (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun a => (vecNorm v)⁻¹ * v a

lemma vecNormSq_nonneg (v : Fin 3 → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vecNorm_nonneg (v : Fin 3 → ℝ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

lemma vecNorm_sq (v : Fin 3 → ℝ) : (vecNorm v) ^ 2 = vecNormSq v :=
  Real.sq_sqrt (vecNormSq_nonneg v)

lemma vecNorm_of_unit {v : Fin 3 → ℝ} (hv : vecNormSq v = 1) : vecNorm v = 1 := by
  unfold vecNorm
  rw [hv, Real.sqrt_one]

lemma dirOf_of_unit {v : Fin 3 → ℝ} (hv : vecNormSq v = 1) : dirOf v = v := by
  funext a
  rw [dirOf, vecNorm_of_unit hv, inv_one, one_mul]

lemma vecNormSq_dirOf {v : Fin 3 → ℝ} (hv : 0 < vecNorm v) :
    vecNormSq (dirOf v) = 1 := by
  unfold vecNormSq dirOf
  have hne : vecNorm v ≠ 0 := hv.ne'
  have hpull : ∑ a : Fin 3, ((vecNorm v)⁻¹ * v a) ^ 2 =
      ((vecNorm v)⁻¹) ^ 2 * vecNormSq v := by
    unfold vecNormSq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hpull, ← vecNorm_sq v]
  field_simp

lemma sum_mul_sq_le_vecNormSq (u v : Fin 3 → ℝ) :
    (∑ a : Fin 3, u a * v a) ^ 2 ≤ vecNormSq u * vecNormSq v := by
  have hdiff : vecNormSq u * vecNormSq v - (∑ a : Fin 3, u a * v a) ^ 2 =
      (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 1 * v 2 - u 2 * v 1) ^ 2 +
        (u 2 * v 0 - u 0 * v 2) ^ 2 := by
    simp only [vecNormSq, Fin.sum_univ_three]
    ring
  have hnn : 0 ≤ (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 1 * v 2 - u 2 * v 1) ^ 2 +
      (u 2 * v 0 - u 0 * v 2) ^ 2 := by positivity
  linarith

lemma sum_mul_le_vecNorm (u v : Fin 3 → ℝ) :
    ∑ a : Fin 3, u a * v a ≤ vecNorm u * vecNorm v := by
  have hsq : (∑ a : Fin 3, u a * v a) ^ 2 ≤ (vecNorm u * vecNorm v) ^ 2 := by
    rw [mul_pow, vecNorm_sq, vecNorm_sq]
    exact sum_mul_sq_le_vecNormSq u v
  exact (abs_le_of_sq_le_sq' hsq
    (mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v))).2

lemma abs_vecNorm_sub_le (u v : Fin 3 → ℝ) :
    |vecNorm u - vecNorm v| ≤ vecNorm (u - v) := by
  have hexp : vecNormSq (u - v) =
      vecNormSq u + vecNormSq v - 2 * ∑ a : Fin 3, u a * v a := by
    simp only [vecNormSq, Pi.sub_apply, Fin.sum_univ_three]
    ring
  have hcs := sum_mul_le_vecNorm u v
  have hsq : (vecNorm u - vecNorm v) ^ 2 ≤ (vecNorm (u - v)) ^ 2 := by
    rw [vecNorm_sq, hexp]
    have hu := vecNorm_sq u
    have hv := vecNorm_sq v
    linarith
  exact (abs_le_of_sq_le_sq' hsq (vecNorm_nonneg (u - v))).2 |> fun h =>
    abs_le.mpr ⟨(abs_le_of_sq_le_sq' hsq (vecNorm_nonneg (u - v))).1, h⟩

/-! ### Spinor `sq2` triangle inequalities and texture cutoff `ϑ` -/

lemma sq2_add_le_two (u v : Spinor) :
    sq2 (u + v) ≤ 2 * sq2 u + 2 * sq2 v := by
  have hnn : 0 ≤ sq2 (u - v) := HubbardTexture.sq2_nonneg (u - v)
  have h1 := sq2_sub_eq u v
  have h2 : sq2 (u + v) = sq2 u + sq2 v + 2 * (HubbardDoping.Spin.ip v u).re := by
    have h := sq2_real_sub 1 (-1) u v
    simpa [sub_neg_eq_add] using h
  linarith

lemma sq2_sub_le_two (u v : Spinor) :
    sq2 (u - v) ≤ 2 * sq2 u + 2 * sq2 v := by
  have h : u - v = u + (-v) := sub_eq_add_neg u v
  have hneg : sq2 (-v) = sq2 v := by
    simpa using sq2_smul (-1 : ℂ) v
  rw [h, ← hneg]
  exact sq2_add_le_two u (-v)

lemma sq2_three_sum_le (u v w : Spinor) :
    sq2 (u + v + w) ≤ 3 * sq2 u + 3 * sq2 v + 3 * sq2 w := by
  -- Use `|a + b + c|² ≤ 3(|a|² + |b|² + |c|²)` componentwise on real and imaginary parts
  have h1d : ∀ a b c : ℂ, ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
    intro a b c
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (b.re - c.re), sq_nonneg (c.re - a.re),
      sq_nonneg (a.im - b.im), sq_nonneg (b.im - c.im), sq_nonneg (c.im - a.im)]
  simp only [sq2, Pi.add_apply, Fin.sum_univ_two]
  linarith [h1d (u 0) (v 0) (w 0), h1d (u 1) (v 1) (w 1)]

/-- Specification for the radial cutoff `ϑ` in Section 10: `0 ≤ ϑ ≤ 1`,
`ϑ(t) = 0` for `t ≤ 1/2`, `ϑ(t) = 1` for `t ≥ 3/4`, and `L_ϑ`-Lipschitz on `ℝ`. -/
structure IsTextureCutoff (ϑ : ℝ → ℝ) (L_ϑ : ℝ) : Prop where
  nonneg_lip : 0 ≤ L_ϑ
  nonneg : ∀ t, 0 ≤ ϑ t
  le_one : ∀ t, ϑ t ≤ 1
  eq_zero_of_le_half : ∀ t, t ≤ 1 / 2 → ϑ t = 0
  eq_one_of_three_fourths_le : ∀ t, 3 / 4 ≤ t → ϑ t = 1
  lipschitz : ∀ s t, |ϑ s - ϑ t| ≤ L_ϑ * |s - t|

/-- Canonical finite piecewise-linear cutoff `ϑ(t) = min(1, max(0, 4t - 2))` on `[1/2, 3/4]`. -/
def textureCutoff (t : ℝ) : ℝ :=
  min 1 (max 0 (4 * t - 2))

lemma isTextureCutoff_textureCutoff : IsTextureCutoff textureCutoff 4 where
  nonneg_lip := by norm_num
  nonneg t := le_min (by norm_num) (le_max_left _ _)
  le_one t := min_le_left _ _
  eq_zero_of_le_half t ht := by
    unfold textureCutoff
    rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
  eq_one_of_three_fourths_le t ht := by
    unfold textureCutoff
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  lipschitz s t := by
    have hmax : |max (0 : ℝ) (4 * s - 2) - max (0 : ℝ) (4 * t - 2)| ≤ 4 * |s - t| := by
      rw [abs_le]
      rcases le_total (0 : ℝ) (4 * s - 2) with hs | hs <;>
        rcases le_total (0 : ℝ) (4 * t - 2) with ht | ht
      all_goals
        try rw [max_eq_right hs]
        try rw [max_eq_left hs]
        try rw [max_eq_right ht]
        try rw [max_eq_left ht]
        constructor <;> linarith [le_abs_self (s - t), neg_le_abs (s - t)]
    unfold textureCutoff
    refine (?_ : |min 1 (max 0 (4 * s - 2)) - min 1 (max 0 (4 * t - 2))| ≤
      |max 0 (4 * s - 2) - max 0 (4 * t - 2)|).trans hmax
    rw [abs_le]
    set a := max (0 : ℝ) (4 * s - 2)
    set b := max (0 : ℝ) (4 * t - 2)
    rcases le_total (1 : ℝ) a with ha | ha <;> rcases le_total (1 : ℝ) b with hb | hb
    all_goals
      try rw [min_eq_left ha]
      try rw [min_eq_right ha]
      try rw [min_eq_left hb]
      try rw [min_eq_right hb]
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]

/-! ### The `2 × 2` texture matrix `M(N)` and Lemma 10.1 Lipschitz & contraction bounds -/

/-- The `2 × 2` matrix `M(N) = ϑ(|N|) blochProj(|N|⁻¹ N)` of Section 10
(in the hole-spinor convention of `OneBody.lean`). -/
def textureMatrix (ϑ : ℝ → ℝ) (N : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (ϑ (vecNorm N) : ℂ) • blochProj (dirOf N)

lemma blochProj_contracts {n : Fin 3 → ℝ} (hn : vecNormSq n = 1) (v : Spinor) :
    sq2 (blochProj n *ᵥ v) ≤ sq2 v := by
  have h := HubbardPlane.sq2_sub_proj (blochProj_isProj hn) v
  apply sub_nonneg.mp
  change 0 ≤ HubbardPlane.sq2 v - HubbardPlane.sq2 (blochProj n *ᵥ v)
  rw [← h]
  exact HubbardTexture.sq2_nonneg _

lemma sq2_textureMatrix_mulVec_le {ϑ : ℝ → ℝ} {L_ϑ : ℝ} (hϑ : IsTextureCutoff ϑ L_ϑ)
    (N : Fin 3 → ℝ) (v : Spinor) :
    sq2 (textureMatrix ϑ N *ᵥ v) ≤ sq2 v := by
  unfold textureMatrix
  rw [Matrix.smul_mulVec, sq2_smul, Complex.norm_real, Real.norm_of_nonneg (hϑ.nonneg _)]
  by_cases hr : vecNorm N ≤ 1 / 2
  · rw [hϑ.eq_zero_of_le_half _ hr]
    simp [HubbardTexture.sq2_nonneg v]
  · have hr_pos : 0 < vecNorm N := by linarith
    have hunit : vecNormSq (dirOf N) = 1 := vecNormSq_dirOf hr_pos
    have hle1 : (ϑ (vecNorm N)) ^ 2 ≤ 1 := by
      nlinarith [hϑ.nonneg (vecNorm N), hϑ.le_one (vecNorm N)]
    calc
      (ϑ (vecNorm N)) ^ 2 * sq2 (blochProj (dirOf N) *ᵥ v)
        ≤ 1 * sq2 (blochProj (dirOf N) *ᵥ v) :=
          mul_le_mul_of_nonneg_right hle1 (HubbardTexture.sq2_nonneg _)
      _ ≤ sq2 v := by rw [one_mul]; exact blochProj_contracts hunit v

lemma textureMatrix_of_unit {ϑ : ℝ → ℝ} {L_ϑ : ℝ} (hϑ : IsTextureCutoff ϑ L_ϑ)
    {n : Fin 3 → ℝ} (hn : vecNormSq n = 1) :
    textureMatrix ϑ n = blochProj n := by
  unfold textureMatrix
  rw [vecNorm_of_unit hn, dirOf_of_unit hn,
    hϑ.eq_one_of_three_fourths_le 1 (by norm_num), Complex.ofReal_one, one_smul]

/-- **Lemma 10.1 (matrix Lipschitz bound)**: for all `N, N' ∈ ℝ³` and `v : Spinor`,
`‖(M(N) - M(N')) v‖² ≤ (2 L_ϑ² + 8) |N - N'|² ‖v‖²`. -/
theorem sq2_textureMatrix_sub_mulVec_le {ϑ : ℝ → ℝ} {L_ϑ : ℝ} (hϑ : IsTextureCutoff ϑ L_ϑ)
    (N N' : Fin 3 → ℝ) (v : Spinor) :
    sq2 ((textureMatrix ϑ N - textureMatrix ϑ N') *ᵥ v) ≤
      (2 * L_ϑ ^ 2 + 8) * vecNormSq (N - N') * sq2 v := by
  -- Auxiliary ordered version assuming `vecNorm N' ≤ vecNorm N`
  have hord : ∀ A B : Fin 3 → ℝ, vecNorm B ≤ vecNorm A →
      sq2 ((textureMatrix ϑ A - textureMatrix ϑ B) *ᵥ v) ≤
        (2 * L_ϑ ^ 2 + 8) * vecNormSq (A - B) * sq2 v := by
    intro A B hBA
    set rA := vecNorm A
    set rB := vecNorm B
    have hdr : |rA - rB| ≤ vecNorm (A - B) := abs_vecNorm_sub_le A B
    have hdr_sq : (rA - rB) ^ 2 ≤ vecNormSq (A - B) := by
      rw [← sq_abs, ← vecNorm_sq (A - B)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdr 2
    by_cases hrA : rA ≤ 1 / 2
    · have hrB : rB ≤ 1 / 2 := hBA.trans hrA
      have h0A : textureMatrix ϑ A = 0 := by
        unfold textureMatrix; rw [hϑ.eq_zero_of_le_half rA hrA]; simp
      have h0B : textureMatrix ϑ B = 0 := by
        unfold textureMatrix; rw [hϑ.eq_zero_of_le_half rB hrB]; simp
      rw [h0A, h0B, sub_self, Matrix.zero_mulVec, (sq2_eq_zero_iff 0).mpr rfl]
      have := vecNormSq_nonneg (A - B)
      have := HubbardTexture.sq2_nonneg v
      positivity
    · have hrA_gt : 1 / 2 < rA := lt_of_not_ge hrA
      have hrA_pos : 0 < rA := by linarith
      have huA : vecNormSq (dirOf A) = 1 := vecNormSq_dirOf hrA_pos
      have hsplit : (textureMatrix ϑ A - textureMatrix ϑ B) *ᵥ v =
          (((ϑ rA - ϑ rB : ℝ) : ℂ) • (blochProj (dirOf A) *ᵥ v)) +
            ((ϑ rB : ℂ) • (blochProj (dirOf A) *ᵥ v - blochProj (dirOf B) *ᵥ v)) := by
        simp only [textureMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec]
        funext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub]
        ring
      rw [hsplit]
      refine (sq2_add_le_two _ _).trans ?_
      have hterm1 : sq2 (((ϑ rA - ϑ rB : ℝ) : ℂ) • (blochProj (dirOf A) *ᵥ v)) ≤
          L_ϑ ^ 2 * vecNormSq (A - B) * sq2 v := by
        rw [sq2_smul, Complex.norm_real, Real.norm_eq_abs]
        have hlip := hϑ.lipschitz rA rB
        have hlip_sq : |ϑ rA - ϑ rB| ^ 2 ≤ L_ϑ ^ 2 * vecNormSq (A - B) := by
          calc
            |ϑ rA - ϑ rB| ^ 2 ≤ (L_ϑ * |rA - rB|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hlip 2
            _ = L_ϑ ^ 2 * (rA - rB) ^ 2 := by rw [mul_pow, sq_abs]
            _ ≤ L_ϑ ^ 2 * vecNormSq (A - B) :=
              mul_le_mul_of_nonneg_left hdr_sq (sq_nonneg _)
        exact mul_le_mul hlip_sq (blochProj_contracts huA v)
          (HubbardTexture.sq2_nonneg _) (by have := vecNormSq_nonneg (A - B); positivity)
      have hterm2 : sq2 ((ϑ rB : ℂ) • (blochProj (dirOf A) *ᵥ v - blochProj (dirOf B) *ᵥ v)) ≤
          4 * vecNormSq (A - B) * sq2 v := by
        by_cases hrB : rB ≤ 1 / 2
        · rw [hϑ.eq_zero_of_le_half rB hrB, Complex.ofReal_zero, zero_smul,
            (sq2_eq_zero_iff 0).mpr rfl]
          have := vecNormSq_nonneg (A - B)
          have := HubbardTexture.sq2_nonneg v
          positivity
        · have hrB_gt : 1 / 2 < rB := lt_of_not_ge hrB
          have hrB_pos : 0 < rB := by linarith
          rw [sq2_smul, Complex.norm_real, Real.norm_of_nonneg (hϑ.nonneg rB),
            sq2_blochProj_sub_mulVec]
          have hϑ1 : (ϑ rB) ^ 2 ≤ 1 := by nlinarith [hϑ.nonneg rB, hϑ.le_one rB]
          -- Bound `∑ a, (dirOf A a - dirOf B a)^2 ≤ 16 * vecNormSq (A - B)`
          have hdir_diff : ∀ a : Fin 3,
              dirOf A a - dirOf B a =
                rA⁻¹ * (A a - B a) + ((rB - rA) / (rA * rB)) * B a := by
            intro a
            dsimp [dirOf, rA, rB]
            have hA0 : vecNorm A ≠ 0 := hrA_pos.ne'
            have hB0 : vecNorm B ≠ 0 := hrB_pos.ne'
            field_simp
            ring
          have hdir_sq : ∑ a : Fin 3, (dirOf A a - dirOf B a) ^ 2 ≤
              16 * vecNormSq (A - B) := by
            have hpt : ∀ a : Fin 3, (dirOf A a - dirOf B a) ^ 2 ≤
                2 * (rA⁻¹) ^ 2 * (A a - B a) ^ 2 +
                  2 * ((rB - rA) / (rA * rB)) ^ 2 * (B a) ^ 2 := by
              intro a
              rw [hdir_diff a]
              have h2 : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y => by
                nlinarith [sq_nonneg (x - y)]
              refine (h2 _ _).trans (le_of_eq ?_)
              ring
            calc
              ∑ a : Fin 3, (dirOf A a - dirOf B a) ^ 2
                ≤ ∑ a : Fin 3, (2 * (rA⁻¹) ^ 2 * (A a - B a) ^ 2 +
                    2 * ((rB - rA) / (rA * rB)) ^ 2 * (B a) ^ 2) :=
                  Finset.sum_le_sum fun a _ => hpt a
              _ = 2 * (rA⁻¹) ^ 2 * vecNormSq (A - B) +
                    2 * ((rB - rA) / (rA * rB)) ^ 2 * vecNormSq B := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                  rfl
              _ = 2 * (rA⁻¹) ^ 2 * vecNormSq (A - B) +
                    2 * (rA⁻¹) ^ 2 * (rA - rB) ^ 2 := by
                  have hBsq : vecNormSq B = rB ^ 2 := (vecNorm_sq B).symm
                  rw [hBsq]
                  have hA0 : rA ≠ 0 := hrA_pos.ne'
                  have hB0 : rB ≠ 0 := hrB_pos.ne'
                  field_simp
                  ring
              _ ≤ 2 * 4 * vecNormSq (A - B) + 2 * 4 * vecNormSq (A - B) := by
                  have hinv_le : (rA⁻¹) ^ 2 ≤ 4 := by
                    rw [inv_pow]
                    have hr2 : (1 / 4 : ℝ) ≤ rA ^ 2 := by nlinarith
                    exact (inv_anti₀ (by norm_num) hr2).trans (by norm_num)
                  have hnn1 := vecNormSq_nonneg (A - B)
                  have hnn2 := sq_nonneg (rA - rB)
                  have h1 : 2 * (rA⁻¹) ^ 2 * vecNormSq (A - B) ≤ 2 * 4 * vecNormSq (A - B) := by
                    nlinarith
                  have h2 : 2 * (rA⁻¹) ^ 2 * (rA - rB) ^ 2 ≤ 2 * 4 * vecNormSq (A - B) := by
                    have ha : (rA⁻¹) ^ 2 * (rA - rB) ^ 2 ≤ 4 * (rA - rB) ^ 2 := by nlinarith
                    nlinarith
                  linarith
              _ = 16 * vecNormSq (A - B) := by ring
          have hsv := HubbardTexture.sq2_nonneg v
          have h1 : (1 / 4 : ℝ) * (∑ a : Fin 3, (dirOf A a - dirOf B a) ^ 2) * sq2 v ≤
              4 * vecNormSq (A - B) * sq2 v := by
            nlinarith
          calc
            (ϑ rB) ^ 2 * ((1 / 4 : ℝ) * (∑ a : Fin 3, (dirOf A a - dirOf B a) ^ 2) * sq2 v)
              ≤ 1 * ((1 / 4 : ℝ) * (∑ a : Fin 3, (dirOf A a - dirOf B a) ^ 2) * sq2 v) :=
                mul_le_mul_of_nonneg_right hϑ1 (by positivity)
            _ ≤ 4 * vecNormSq (A - B) * sq2 v := by rw [one_mul]; exact h1
      linarith
  rcases le_total (vecNorm N') (vecNorm N) with hle | hge
  · exact hord N N' hle
  · have hsym_mat : sq2 ((textureMatrix ϑ N - textureMatrix ϑ N') *ᵥ v) =
        sq2 ((textureMatrix ϑ N' - textureMatrix ϑ N) *ᵥ v) := by
      have hneg : (textureMatrix ϑ N - textureMatrix ϑ N') *ᵥ v =
          (-1 : ℂ) • ((textureMatrix ϑ N' - textureMatrix ϑ N) *ᵥ v) := by
        funext i
        simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hneg, sq2_smul]
      simp
    have hsym_vec : vecNormSq (N - N') = vecNormSq (N' - N) := by
      unfold vecNormSq
      exact Finset.sum_congr rfl fun a _ => by simp only [Pi.sub_apply]; ring
    rw [hsym_mat, hsym_vec]
    exact hord N' N hge

/-! ### Carrier identity and Lemma 15.2(c) for `Pair d L` -/

section PairFields
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Column spinor `j ↦ F (x, j) k` at site `x` and orbital column `k`. -/
def col (F : Kernel d L) (x : Sites d L) (k : Orb d L) : Spinor :=
  fun j => F (x, j) k

/-- Local squared Hilbert--Schmidt norm `‖F(x)‖² = ∑_k sq2 (col F x k)` at site `x`. -/
def siteNormSq (F : Kernel d L) (x : Sites d L) : ℝ :=
  ∑ k : Orb d L, sq2 (col F x k)

lemma siteNormSq_nonneg (F : Kernel d L) (x : Sites d L) : 0 ≤ siteNormSq F x :=
  Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _

lemma siteNormSq_eq_diag_re (p : Pair d L) (x : Sites d L) :
    siteNormSq p.F x = ∑ i : Fin 2, (p.Γ (x, i) (x, i)).re :=
  p.row_identity x

lemma sum_siteNormSq_eq_localTrace (p : Pair d L) (Z : Region d L) :
    ∑ x ∈ Z, siteNormSq p.F x = p.localTrace Z := by
  unfold Pair.localTrace
  exact Finset.sum_congr rfl fun x _ => siteNormSq_eq_diag_re p x

lemma localTrace_nonneg (p : Pair d L) (Z : Region d L) : 0 ≤ p.localTrace Z := by
  rw [← sum_siteNormSq_eq_localTrace]
  exact Finset.sum_nonneg fun x _ => siteNormSq_nonneg p.F x

lemma localTrace_mono (p : Pair d L) {Z₁ Z₂ : Region d L} (h : Z₁ ⊆ Z₂) :
    p.localTrace Z₁ ≤ p.localTrace Z₂ := by
  rw [← sum_siteNormSq_eq_localTrace, ← sum_siteNormSq_eq_localTrace]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => siteNormSq_nonneg p.F x

/-- Local Bloch spin direction `n(x) = blochVec (p.χ x)` of a `Pair d L`. -/
def spinDir (p : Pair d L) (x : Sites d L) : Fin 3 → ℝ :=
  blochVec (p.χ x)

lemma spinDir_unit (p : Pair d L) (x : Sites d L) :
    vecNormSq (spinDir p x) = 1 := by
  unfold vecNormSq spinDir
  rw [blochVec_norm_sq, sq2_eq_sum_norm_sq, p.unit x, one_pow]

/-- From `p.cap : (spinProjection p.Ω p.χ - p.F * p.Fᴴ).PosSemidef`, every column of `p.F`
vanishes outside `p.Ω` and lies in the range of `rankOneProj (p.χ x)` everywhere. -/
theorem pair_col_carrier (p : Pair d L) (x : Sites d L) (k : Orb d L) :
    rankOneProj (p.χ x) *ᵥ col p.F x k = col p.F x k ∧
      (x ∉ p.Ω → col p.F x k = 0) := by
  have hχ : sq2 (p.χ x) = 1 := p.unit x
  have hP_eq : rankOneProj (p.χ x) = blochProj (spinDir p x) :=
    rankOneProj_eq_blochProj hχ
  have hP_proj : IsProj (rankOneProj (p.χ x)) := by
    rw [hP_eq]
    exact blochProj_isProj (spinDir_unit p x)
  let Q : Matrix (Fin 2) (Fin 2) ℂ :=
    if x ∈ p.Ω then (1 : Matrix (Fin 2) (Fin 2) ℂ) - rankOneProj (p.χ x) else 1
  have hQh : Qᴴ = Q := by
    dsimp [Q]
    split_ifs
    · simp [Matrix.conjTranspose_sub, hP_proj.1]
    · simp
  let B : Kernel d L :=
    Matrix.of fun q₁ q₂ => if q₁.1 = x ∧ q₂.1 = x then Q q₁.2 q₂.2 else 0
  have hpsd := p.cap.mul_mul_conjTranspose_same B
  have hQP : ∀ i : Fin 2, (B * spinProjection (d := d) p.Ω p.χ * Bᴴ) (x, i) (x, i) = 0 := by
    intro i
    by_cases hx : x ∈ p.Ω
    · have hQ_ann : Q * rankOneProj (p.χ x) = 0 := by
        simp only [Q, hx, ↓reduceIte, sub_mul, one_mul, hP_proj.2, sub_self]
      have hBP : ∀ j : Orb d L, (B * spinProjection (d := d) p.Ω p.χ) (x, i) j = 0 := by
        rintro ⟨y, a⟩
        rw [Matrix.mul_apply]
        by_cases hyx : y = x
        · subst y
          have hsum : ∑ m : Orb d L, B (x, i) m * spinProjection p.Ω p.χ m (x, a) =
              ∑ b : Fin 2, Q i b * rankOneProj (p.χ x) b a := by
            rw [Fintype.sum_prod_type]
            rw [Finset.sum_eq_single x]
            · refine Finset.sum_congr rfl fun b _ => ?_
              simp [B, spinProjection, hx]
            · intro z _ hzx
              exact Finset.sum_eq_zero fun b _ => by simp [B, hzx]
            · intro hnot; exact (hnot (Finset.mem_univ x)).elim
          rw [hsum]
          exact congrFun (congrFun hQ_ann i) a
        · refine Finset.sum_eq_zero fun ⟨z, b⟩ _ => ?_
          by_cases hzx : z = x
          · subst hzx; simp [spinProjection, Ne.symm hyx]
          · simp [B, hzx]
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun j _ => by rw [hBP j, zero_mul]
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun ⟨z, b⟩ _ => ?_
      rw [Matrix.mul_apply]
      have h0 : ∑ m : Orb d L, B (x, i) m * spinProjection p.Ω p.χ m (z, b) = 0 := by
        refine Finset.sum_eq_zero fun ⟨w, c⟩ _ => ?_
        by_cases hwx : w = x
        · subst hwx; simp [spinProjection, hx]
        · simp [B, hwx]
      rw [h0, zero_mul]
  have hQF_zero : ∀ i : Fin 2, (Q *ᵥ col p.F x k) i = 0 := by
    intro i
    have hdiag := (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := (x, i)))).1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, hQP i, zero_sub, Complex.neg_re] at hdiag
    have hBF_entry : ∀ m : Orb d L, (B * p.F) (x, i) m = (Q *ᵥ col p.F x m) i := by
      intro m
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · simp [B, Matrix.mulVec, dotProduct, col]
      · intro z _ hzx
        exact Finset.sum_eq_zero fun b _ => by simp [B, hzx]
      · intro hnot; exact (hnot (Finset.mem_univ x)).elim
    have hBB : ((B * (p.F * p.Fᴴ) * Bᴴ) (x, i) (x, i)).re =
        ∑ m : Orb d L, ‖(Q *ᵥ col p.F x m) i‖ ^ 2 := by
      have hassoc : B * (p.F * p.Fᴴ) * Bᴴ = (B * p.F) * (B * p.F)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      rw [hassoc, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.conjTranspose_apply, hBF_entry m]
      simp [Complex.sq_norm, Complex.normSq_apply]
    rw [hBB] at hdiag
    have hle : ‖(Q *ᵥ col p.F x k) i‖ ^ 2 ≤ 0 := by
      have hsingle : ‖(Q *ᵥ col p.F x k) i‖ ^ 2 ≤ ∑ m : Orb d L, ‖(Q *ᵥ col p.F x m) i‖ ^ 2 :=
        Finset.single_le_sum (f := fun m : Orb d L => ‖(Q *ᵥ col p.F x m) i‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      linarith
    have hnorm0 : ‖(Q *ᵥ col p.F x k) i‖ = 0 := by nlinarith [norm_nonneg ((Q *ᵥ col p.F x k) i)]
    exact norm_eq_zero.mp hnorm0
  have hQvec : Q *ᵥ col p.F x k = 0 := funext hQF_zero
  by_cases hx : x ∈ p.Ω
  · simp only [Q, hx, ↓reduceIte, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hQvec
    exact ⟨hQvec.symm, fun hnot => (hnot hx).elim⟩
  · simp only [Q, hx, ↓reduceIte, Matrix.one_mulVec] at hQvec
    exact ⟨by rw [hQvec, Matrix.mulVec_zero], fun _ => hQvec⟩

lemma textureMatrix_mulVec_col {ϑ : ℝ → ℝ} {L_ϑ : ℝ} (hϑ : IsTextureCutoff ϑ L_ϑ)
    (p : Pair d L) (x : Sites d L) (k : Orb d L) :
    textureMatrix ϑ (spinDir p x) *ᵥ col p.F x k = col p.F x k := by
  rw [textureMatrix_of_unit hϑ (spinDir_unit p x), spinDir,
    ← rankOneProj_eq_blochProj (p.unit x)]
  exact (pair_col_carrier p x k).1

/-- **Lemma 15.2(c)** (column form): for every `p : Pair d L`, `x y : Sites d L`, and `k`,
`|n(x) - n(y)|² ‖F_k(x)‖² ≤ 4 ‖F_k(y) - F_k(x)‖²`. -/
theorem spinDir_sub_sq_mul_col_le (p : Pair d L) (x y : Sites d L) (k : Orb d L) :
    vecNormSq (spinDir p x - spinDir p y) * sq2 (col p.F x k) ≤
      4 * sq2 (p.deltaColumn x y k) := by
  set u := col p.F x k
  set w := col p.F y k
  have hu : blochProj (spinDir p x) *ᵥ u = u := by
    rw [spinDir, ← rankOneProj_eq_blochProj (p.unit x)]
    exact (pair_col_carrier p x k).1
  have hw : blochProj (spinDir p y) *ᵥ w = w := by
    rw [spinDir, ← rankOneProj_eq_blochProj (p.unit y)]
    exact (pair_col_carrier p y k).1
  have hPy_proj : IsProj (blochProj (spinDir p y)) :=
    blochProj_isProj (spinDir_unit p y)
  have horth_le : sq2 ((u - w) - blochProj (spinDir p y) *ᵥ (u - w)) ≤ sq2 (u - w) := by
    have hpyth := HubbardPlane.sq2_sub_proj hPy_proj (u - w)
    have hnn : 0 ≤ HubbardPlane.sq2 (blochProj (spinDir p y) *ᵥ (u - w)) :=
      HubbardTexture.sq2_nonneg _
    change HubbardPlane.sq2 ((u - w) - blochProj (spinDir p y) *ᵥ (u - w)) ≤
      HubbardPlane.sq2 (u - w)
    linarith
  have horth_eq : (u - w) - blochProj (spinDir p y) *ᵥ (u - w) =
      blochProj (spinDir p x) *ᵥ u - blochProj (spinDir p y) *ᵥ u := by
    rw [Matrix.mulVec_sub, hw, hu]
    abel
  rw [horth_eq, sq2_blochProj_sub_mulVec] at horth_le
  have hdelta : sq2 (u - w) = sq2 (p.deltaColumn x y k) := by
    have hneg : u - w = (-1 : ℂ) • p.deltaColumn x y k := by
      funext j
      simp [u, w, col, Pair.deltaColumn]
    rw [hneg, sq2_smul]
    simp
  rw [hdelta] at horth_le
  have hvec : (∑ a : Fin 3, (spinDir p x a - spinDir p y a) ^ 2) =
      vecNormSq (spinDir p x - spinDir p y) := rfl
  rw [hvec] at horth_le
  linarith

/-- **Lemma 15.2(c)** (site Hilbert--Schmidt form): for every `p : Pair d L` and `x y : Sites d L`,
`|n(x) - n(y)|² ‖F(x)‖² ≤ 4 ∑_k ‖F_k(y) - F_k(x)‖²`. -/
theorem spinDir_sub_sq_mul_siteNormSq_le (p : Pair d L) (x y : Sites d L) :
    vecNormSq (spinDir p x - spinDir p y) * siteNormSq p.F x ≤
      4 * ∑ k : Orb d L, sq2 (p.deltaColumn x y k) := by
  unfold siteNormSq
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => spinDir_sub_sq_mul_col_le p x y k

/-! ### Finite definitions of `N = 𝒮 n`, `𝒮 F`, `G = M 𝒮 F`, and `F¹` -/

/-- Whitney-averaged spin direction `N = 𝒮 n` on the exterior `E = Iᶜ`. -/
def whitneyDir (ς : ℝ) (kc : ℕ) (I : Region d L) (p : Pair d L) :
    Sites d L → Fin 3 → ℝ :=
  Whitney.whitneyS d L ς kc Iᶜ (spinDir p)

/-- Whitney-averaged column factor `𝒮 F : Kernel d L` on the exterior `E = Iᶜ`. -/
def whitneyField (ς : ℝ) (kc : ℕ) (I : Region d L) (p : Pair d L) : Kernel d L :=
  Matrix.of fun q₁ k =>
    Whitney.whitneyS d L ς kc Iᶜ (fun y => p.F (y, q₁.2) k) q₁.1

/-- Projected texture field `G = M 𝒮 F : Kernel d L` on the exterior `E = Iᶜ` (Section 10). -/
def textureField (ϑ : ℝ → ℝ) (ς : ℝ) (kc : ℕ) (I : Region d L) (p : Pair d L) :
    Kernel d L :=
  Matrix.of fun q₁ k =>
    (textureMatrix ϑ (whitneyDir ς kc I p q₁.1) *ᵥ col (whitneyField ς kc I p) q₁.1 k) q₁.2

/-- Combined Section 15.2 field `F¹`: equal to `p.F` on `I` and to `G = M 𝒮 F` on `E = Iᶜ`. -/
def nearSurfaceField (ϑ : ℝ → ℝ) (ς : ℝ) (kc : ℕ) (I : Region d L) (p : Pair d L) :
    Kernel d L :=
  Matrix.of fun q₁ k =>
    if q₁.1 ∈ I then p.F q₁ k else textureField ϑ ς kc I p q₁ k

lemma col_nearSurfaceField_of_mem {ϑ : ℝ → ℝ} {ς : ℝ} {kc : ℕ}
    {I : Region d L} {p : Pair d L} {x : Sites d L} (hx : x ∈ I) (k : Orb d L) :
    col (nearSurfaceField ϑ ς kc I p) x k = col p.F x k := by
  funext j
  simp [col, nearSurfaceField, hx]

lemma col_nearSurfaceField_of_notMem {ϑ : ℝ → ℝ} {ς : ℝ} {kc : ℕ}
    {I : Region d L} {p : Pair d L} {x : Sites d L} (hx : x ∉ I) (k : Orb d L) :
    col (nearSurfaceField ϑ ς kc I p) x k = col (textureField ϑ ς kc I p) x k := by
  funext j
  simp [col, nearSurfaceField, hx]

lemma col_textureField (ϑ : ℝ → ℝ) (ς : ℝ) (kc : ℕ) (I : Region d L) (p : Pair d L)
    (x : Sites d L) (k : Orb d L) :
    col (textureField ϑ ς kc I p) x k =
      textureMatrix ϑ (whitneyDir ς kc I p x) *ᵥ col (whitneyField ς kc I p) x k :=
  rfl

lemma whitneyDir_apply (ς : ℝ) (kc : ℕ) (I : Region d L) (p : Pair d L)
    (x : Sites d L) (a : Fin 3) :
    whitneyDir ς kc I p x a =
      Whitney.whitneyS d L ς kc Iᶜ (fun y => spinDir p y a) x := by
  simp only [whitneyDir, Whitney.whitneyS_eq_sum_kernel, Finset.sum_apply, Pi.smul_apply]

lemma whitneyField_eq_sum_kernel (ς : ℝ) (kc : ℕ) (I : Region d L) (p : Pair d L)
    (x : Sites d L) (k : Orb d L) (j : Fin 2) :
    col (whitneyField ς kc I p) x k j =
      ∑ y ∈ Iᶜ, Whitney.whitneyKernel d L ς kc Iᶜ x y • p.F (y, j) k := by
  simp [col, whitneyField, Whitney.whitneyS_eq_sum_kernel]

/-! ### Componentwise Whitney inequalities lifted to `whitneyDir` and `whitneyField` -/

omit [NeZero L] in
private lemma sum_swap_three {α β γ : Type*} (S₁ : Finset α) (S₂ : Finset β) (S₃ : Finset γ)
    (f : α → β → γ → ℝ) :
    (∑ a ∈ S₁, ∑ b ∈ S₂, ∑ c ∈ S₃, f a b c) =
      ∑ c ∈ S₃, ∑ a ∈ S₁, ∑ b ∈ S₂, f a b c := by
  have h1 : ∀ a ∈ S₁, (∑ b ∈ S₂, ∑ c ∈ S₃, f a b c) = ∑ c ∈ S₃, ∑ b ∈ S₂, f a b c :=
    fun _ _ => Finset.sum_comm
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]

omit [NeZero L] in
private lemma sum_swap_four {α β γ δ : Type*}
    (S₁ : Finset α) (S₂ : Finset β) (S₃ : Finset γ) (S₄ : Finset δ)
    (f : α → β → γ → δ → ℝ) :
    (∑ a ∈ S₁, ∑ b ∈ S₂, ∑ c ∈ S₃, ∑ d' ∈ S₄, f a b c d') =
      ∑ c ∈ S₃, ∑ d' ∈ S₄, ∑ a ∈ S₁, ∑ b ∈ S₂, f a b c d' := by
  rw [sum_swap_three S₁ S₂ S₃]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact sum_swap_three S₁ S₂ S₄ fun a b d' => f a b c d'

/-- Pointwise Jensen bound `‖(𝒮 F)(x)‖² ≤ (𝒮 ‖F‖²)(x)` summed over spin and orbital indices. -/
theorem siteNormSq_whitneyField_le {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (I : Region d L) (p : Pair d L) (x : Sites d L) :
    siteNormSq (whitneyField ς kc I p) x ≤
      Whitney.whitneyS d L ς kc Iᶜ (siteNormSq p.F) x := by
  have hIc : Iᶜᶜ = I := compl_compl I
  unfold siteNormSq
  simp only [sq2, col, whitneyField, Matrix.of_apply]
  have hpt : ∀ (k : Orb d L) (j : Fin 2),
      ‖Whitney.whitneyS d L ς kc Iᶜ (fun y => p.F (y, j) k) x‖ ^ 2 ≤
        Whitney.whitneyS d L ς kc Iᶜ (fun y => ‖p.F (y, j) k‖ ^ 2) x :=
    fun k j => Whitney.norm_whitneyS_sq_le hL Iᶜ (fun y => p.F (y, j) k) x
  calc
    ∑ k : Orb d L, ∑ j : Fin 2,
        ‖Whitney.whitneyS d L ς kc Iᶜ (fun y => p.F (y, j) k) x‖ ^ 2
      ≤ ∑ k : Orb d L, ∑ j : Fin 2,
          Whitney.whitneyS d L ς kc Iᶜ (fun y => ‖p.F (y, j) k‖ ^ 2) x :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hpt k j
    _ = Whitney.whitneyS d L ς kc Iᶜ (fun y => ∑ k : Orb d L, ∑ j : Fin 2, ‖p.F (y, j) k‖ ^ 2) x := by
        simp only [Whitney.whitneyS_eq_sum_kernel, smul_eq_mul, Finset.mul_sum]
        exact sum_swap_three Finset.univ Finset.univ Iᶜ
          (fun k j y => Whitney.whitneyKernel d L ς kc Iᶜ x y * ‖p.F (y, j) k‖ ^ 2)
    _ = Whitney.whitneyS d L ς kc Iᶜ (siteNormSq p.F) x := rfl

/-- Local-ball deviation bound for `𝒮 F(x) - F(x)` (Lemma 15.3, Case 1). -/
theorem whitneyField_sub_self_le {ς : ℝ} (hς₀ : 0 < ς) (hς₁ : ς ≤ 1)
    {kc : ℕ} (hL : 2 ^ kc ∣ L) {I : Region d L} (hI : I.Nonempty)
    {x : Sites d L} (hx : x ∈ Iᶜ) (p : Pair d L) :
    (∑ k : Orb d L, sq2 (col (whitneyField ς kc I p) x k - col p.F x k)) ≤
      ((4 : ℝ) ^ d.toNat / (Whitney.whitneyScale ς kc I x) ^ d.toNat) *
        ∑ y ∈ Iᶜ.filter (fun y => (torusMaxDist x y : ℝ) < Whitney.whitneyScale ς kc I x),
          ∑ k : Orb d L, sq2 (p.deltaColumn x y k) := by
  have hIc : Iᶜᶜ = I := compl_compl I
  have hI' : Iᶜᶜ.Nonempty := hIc.symm ▸ hI
  have hpt : ∀ (k : Orb d L) (j : Fin 2),
      ‖Whitney.whitneyS d L ς kc Iᶜ (fun y => p.F (y, j) k) x - p.F (x, j) k‖ ^ 2 ≤
        ((4 : ℝ) ^ d.toNat / (Whitney.whitneyScale ς kc I x) ^ d.toNat) *
          ∑ y ∈ Iᶜ.filter (fun y => (torusMaxDist x y : ℝ) < Whitney.whitneyScale ς kc I x),
            ‖p.F (y, j) k - p.F (x, j) k‖ ^ 2 := by
    intro k j
    simpa only [hIc] using
      Whitney.norm_whitneyS_sub_self_sq_le hς₀ hς₁ hL hI' hx (fun y => p.F (y, j) k)
  calc
    (∑ k : Orb d L, sq2 (col (whitneyField ς kc I p) x k - col p.F x k))
      = ∑ k : Orb d L, ∑ j : Fin 2,
          ‖Whitney.whitneyS d L ς kc Iᶜ (fun y => p.F (y, j) k) x - p.F (x, j) k‖ ^ 2 := rfl
    _ ≤ ∑ k : Orb d L, ∑ j : Fin 2,
          (((4 : ℝ) ^ d.toNat / (Whitney.whitneyScale ς kc I x) ^ d.toNat) *
            ∑ y ∈ Iᶜ.filter (fun y => (torusMaxDist x y : ℝ) < Whitney.whitneyScale ς kc I x),
              ‖p.F (y, j) k - p.F (x, j) k‖ ^ 2) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hpt k j
    _ = ((4 : ℝ) ^ d.toNat / (Whitney.whitneyScale ς kc I x) ^ d.toNat) *
          ∑ y ∈ Iᶜ.filter (fun y => (torusMaxDist x y : ℝ) < Whitney.whitneyScale ς kc I x),
            ∑ k : Orb d L, sq2 (p.deltaColumn x y k) := by
        unfold sq2 Pair.deltaColumn
        simp_rw [← Finset.mul_sum]
        congr 1
        exact sum_swap_three Finset.univ Finset.univ _
          (fun k j y => ‖p.F (y, j) k - p.F (x, j) k‖ ^ 2)

/-- Local-ball deviation bound for `N(x) - n(x)` (Lemma 15.3, Case 1). -/
theorem whitneyDir_sub_self_le {ς : ℝ} (hς₀ : 0 < ς) (hς₁ : ς ≤ 1)
    {kc : ℕ} (hL : 2 ^ kc ∣ L) {I : Region d L} (hI : I.Nonempty)
    {x : Sites d L} (hx : x ∈ Iᶜ) (p : Pair d L) :
    vecNormSq (whitneyDir ς kc I p x - spinDir p x) ≤
      ((4 : ℝ) ^ d.toNat / (Whitney.whitneyScale ς kc I x) ^ d.toNat) *
        ∑ y ∈ Iᶜ.filter (fun y => (torusMaxDist x y : ℝ) < Whitney.whitneyScale ς kc I x),
          vecNormSq (spinDir p y - spinDir p x) := by
  have hIc : Iᶜᶜ = I := compl_compl I
  have hI' : Iᶜᶜ.Nonempty := hIc.symm ▸ hI
  have hpt : ∀ a : Fin 3,
      (whitneyDir ς kc I p x a - spinDir p x a) ^ 2 ≤
        ((4 : ℝ) ^ d.toNat / (Whitney.whitneyScale ς kc I x) ^ d.toNat) *
          ∑ y ∈ Iᶜ.filter (fun y => (torusMaxDist x y : ℝ) < Whitney.whitneyScale ς kc I x),
            (spinDir p y a - spinDir p x a) ^ 2 := by
    intro a
    rw [whitneyDir_apply]
    have h := Whitney.norm_whitneyS_sub_self_sq_le hς₀ hς₁ hL hI' hx (fun y => spinDir p y a)
    simpa only [hIc, Real.norm_eq_abs, sq_abs] using h
  calc
    vecNormSq (whitneyDir ς kc I p x - spinDir p x)
      = ∑ a : Fin 3, (whitneyDir ς kc I p x a - spinDir p x a) ^ 2 := rfl
    _ ≤ ∑ a : Fin 3,
          (((4 : ℝ) ^ d.toNat / (Whitney.whitneyScale ς kc I x) ^ d.toNat) *
            ∑ y ∈ Iᶜ.filter (fun y => (torusMaxDist x y : ℝ) < Whitney.whitneyScale ς kc I x),
              (spinDir p y a - spinDir p x a) ^ 2) :=
        Finset.sum_le_sum fun a _ => hpt a
    _ = ((4 : ℝ) ^ d.toNat / (Whitney.whitneyScale ς kc I x) ^ d.toNat) *
          ∑ y ∈ Iᶜ.filter (fun y => (torusMaxDist x y : ℝ) < Whitney.whitneyScale ς kc I x),
            vecNormSq (spinDir p y - spinDir p x) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        rfl

/-- Pointwise Case-1 bound on `‖G(y) - F(y)‖²` for `y ∈ Iᶜ` in terms of `F(z) - F(y)`
over `|z - y| < b(y)`, combining `whitneyField_sub_self_le`, `whitneyDir_sub_self_le`,
Lemma 10.1 (`sq2_textureMatrix_sub_mulVec_le`), and Lemma 15.2(c). -/
theorem textureField_sub_self_le {ϑ : ℝ → ℝ} {L_ϑ : ℝ} (hϑ : IsTextureCutoff ϑ L_ϑ)
    {ς : ℝ} (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {I : Region d L} (hI : I.Nonempty) {y : Sites d L} (hy : y ∈ Iᶜ) (p : Pair d L) :
    (∑ k : Orb d L, sq2 (col (textureField ϑ ς kc I p) y k - col p.F y k)) ≤
      ((2 + 8 * (2 * L_ϑ ^ 2 + 8)) * (4 : ℝ) ^ d.toNat /
          (Whitney.whitneyScale ς kc I y) ^ d.toNat) *
        ∑ z ∈ Finset.univ.filter (fun z => (torusMaxDist y z : ℝ) < Whitney.whitneyScale ς kc I y),
          ∑ k : Orb d L, sq2 (p.deltaColumn y z k) := by
  -- Split `G(y) - F(y) = M(N(y))(𝒮 F(y) - F(y)) + (M(N(y)) - M(n(y))) F(y)`
  have hcol_le : ∀ k : Orb d L,
      sq2 (col (textureField ϑ ς kc I p) y k - col p.F y k) ≤
        2 * sq2 (col (whitneyField ς kc I p) y k - col p.F y k) +
          2 * (2 * L_ϑ ^ 2 + 8) * vecNormSq (whitneyDir ς kc I p y - spinDir p y) *
            sq2 (col p.F y k) := by
    intro k
    have hid : col (textureField ϑ ς kc I p) y k - col p.F y k =
        (textureMatrix ϑ (whitneyDir ς kc I p y) *ᵥ
          (col (whitneyField ς kc I p) y k - col p.F y k)) +
        ((textureMatrix ϑ (whitneyDir ς kc I p y) - textureMatrix ϑ (spinDir p y)) *ᵥ
          col p.F y k) := by
      rw [col_textureField, Matrix.mulVec_sub, Matrix.sub_mulVec,
        textureMatrix_mulVec_col hϑ p y k]
      abel
    rw [hid]
    refine (sq2_add_le_two _ _).trans ?_
    have h1 := sq2_textureMatrix_mulVec_le hϑ (whitneyDir ς kc I p y)
      (col (whitneyField ς kc I p) y k - col p.F y k)
    have h2 := sq2_textureMatrix_sub_mulVec_le hϑ (whitneyDir ς kc I p y) (spinDir p y)
      (col p.F y k)
    linarith
  have hsum_split : (∑ k : Orb d L, sq2 (col (textureField ϑ ς kc I p) y k - col p.F y k)) ≤
      2 * (∑ k : Orb d L, sq2 (col (whitneyField ς kc I p) y k - col p.F y k)) +
        2 * (2 * L_ϑ ^ 2 + 8) * vecNormSq (whitneyDir ς kc I p y - spinDir p y) *
          siteNormSq p.F y := by
    refine (Finset.sum_le_sum fun k _ => hcol_le k).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  set B_E := Iᶜ.filter (fun z => (torusMaxDist y z : ℝ) < Whitney.whitneyScale ς kc I y)
  set B_all := Finset.univ.filter (fun z => (torusMaxDist y z : ℝ) < Whitney.whitneyScale ς kc I y)
  have hsub_B : B_E ⊆ B_all := fun z hz =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩
  have hF_part := whitneyField_sub_self_le hς₀ hς₁ hL hI hy p
  have hN_part := whitneyDir_sub_self_le hς₀ hς₁ hL hI hy p
  have hN_mul : vecNormSq (whitneyDir ς kc I p y - spinDir p y) * siteNormSq p.F y ≤
      ((4 : ℝ) ^ d.toNat / (Whitney.whitneyScale ς kc I y) ^ d.toNat) *
        (4 * ∑ z ∈ B_E, ∑ k : Orb d L, sq2 (p.deltaColumn y z k)) := by
    calc
      vecNormSq (whitneyDir ς kc I p y - spinDir p y) * siteNormSq p.F y
        ≤ (((4 : ℝ) ^ d.toNat / (Whitney.whitneyScale ς kc I y) ^ d.toNat) *
            ∑ z ∈ B_E, vecNormSq (spinDir p z - spinDir p y)) * siteNormSq p.F y :=
          mul_le_mul_of_nonneg_right hN_part (siteNormSq_nonneg p.F y)
      _ = ((4 : ℝ) ^ d.toNat / (Whitney.whitneyScale ς kc I y) ^ d.toNat) *
            ∑ z ∈ B_E, vecNormSq (spinDir p y - spinDir p z) * siteNormSq p.F y := by
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun z _ => ?_
          congr 1
          unfold vecNormSq
          exact Finset.sum_congr rfl fun a _ => by simp only [Pi.sub_apply]; ring
      _ ≤ ((4 : ℝ) ^ d.toNat / (Whitney.whitneyScale ς kc I y) ^ d.toNat) *
            ∑ z ∈ B_E, (4 * ∑ k : Orb d L, sq2 (p.deltaColumn y z k)) := by
          have hb_pos := Whitney.whitneyScale_pos ς kc I y
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun z _ => spinDir_sub_sq_mul_siteNormSq_le p y z)
            (by positivity)
      _ = ((4 : ℝ) ^ d.toNat / (Whitney.whitneyScale ς kc I y) ^ d.toNat) *
            (4 * ∑ z ∈ B_E, ∑ k : Orb d L, sq2 (p.deltaColumn y z k)) := by
          rw [← Finset.mul_sum]
  have hBE_le_Ball : ∑ z ∈ B_E, ∑ k : Orb d L, sq2 (p.deltaColumn y z k) ≤
      ∑ z ∈ B_all, ∑ k : Orb d L, sq2 (p.deltaColumn y z k) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_B fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
  have hb_pos := Whitney.whitneyScale_pos ς kc I y
  have hK_nn : 0 ≤ (4 : ℝ) ^ d.toNat / (Whitney.whitneyScale ς kc I y) ^ d.toNat := by
    positivity
  have hC_nn : 0 ≤ 2 * (2 * L_ϑ ^ 2 + 8) := by positivity
  calc
    (∑ k : Orb d L, sq2 (col (textureField ϑ ς kc I p) y k - col p.F y k))
      ≤ 2 * (((4 : ℝ) ^ d.toNat / (Whitney.whitneyScale ς kc I y) ^ d.toNat) *
          ∑ z ∈ B_E, ∑ k : Orb d L, sq2 (p.deltaColumn y z k)) +
        2 * (2 * L_ϑ ^ 2 + 8) * (((4 : ℝ) ^ d.toNat / (Whitney.whitneyScale ς kc I y) ^ d.toNat) *
          (4 * ∑ z ∈ B_E, ∑ k : Orb d L, sq2 (p.deltaColumn y z k))) := by
        refine hsum_split.trans (add_le_add (mul_le_mul_of_nonneg_left hF_part (by norm_num)) ?_)
        rw [mul_assoc (2 * (2 * L_ϑ ^ 2 + 8))]
        exact mul_le_mul_of_nonneg_left hN_mul hC_nn
    _ = ((2 + 8 * (2 * L_ϑ ^ 2 + 8)) * (4 : ℝ) ^ d.toNat /
          (Whitney.whitneyScale ς kc I y) ^ d.toNat) *
          ∑ z ∈ B_E, ∑ k : Orb d L, sq2 (p.deltaColumn y z k) := by ring
    _ ≤ ((2 + 8 * (2 * L_ϑ ^ 2 + 8)) * (4 : ℝ) ^ d.toNat /
          (Whitney.whitneyScale ς kc I y) ^ d.toNat) *
          ∑ z ∈ B_all, ∑ k : Orb d L, sq2 (p.deltaColumn y z k) := by
        refine mul_le_mul_of_nonneg_left hBE_le_Ball ?_
        have : 0 ≤ 2 + 8 * (2 * L_ϑ ^ 2 + 8) := by positivity
        positivity

/-- Scalar `I`-free axis-separation bound for any real-valued field `g : Sites d L → ℝ`
when `x, x' = x + s e_a ∈ Iᶜ`, `0 < ς ≤ 1/4`, `s < 2 * b(x)`:
`|(𝒮 g)(x) - (𝒮 g)(x')|² ≤ 16 * 32^d * s² / b(x)^{2d + 2} * ∑_{|z - x| < b(x)} ∑_{|z' - x| < 4 b(x)} (g z - g z')²`. -/
theorem whitneyS_real_axis_sub_sq_le {ς : ℝ} (hς₀ : 0 < ς) (hς₄ : ς ≤ 1 / 4)
    {kc : ℕ} (hL : 2 ^ kc ∣ L) {I : Region d L} (hI : I.Nonempty)
    {x : Sites d L} (hx : x ∈ Iᶜ) (a : Fin d.toNat) {s : ℕ}
    (hx' : x + Pi.single a (s : ZMod L) ∈ Iᶜ)
    (hsb : (s : ℝ) < 2 * Whitney.whitneyScale ς kc I x)
    (g : Sites d L → ℝ) :
    (Whitney.whitneyS d L ς kc Iᶜ g x -
        Whitney.whitneyS d L ς kc Iᶜ g (x + Pi.single a (s : ZMod L))) ^ 2 ≤
      (16 * (32 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 /
          (Whitney.whitneyScale ς kc I x) ^ (2 * d.toNat + 2)) *
        ∑ z ∈ Finset.univ.filter (fun z => (torusMaxDist x z : ℝ) < Whitney.whitneyScale ς kc I x),
          ∑ z' ∈ Finset.univ.filter
              (fun z' => (torusMaxDist x z' : ℝ) < 4 * Whitney.whitneyScale ς kc I x),
            (g z - g z') ^ 2 := by
  have hς₁ : ς ≤ 1 := by linarith
  have hIc : Iᶜᶜ = I := compl_compl I
  have hI' : Iᶜᶜ.Nonempty := hIc.symm ▸ hI
  set x' : Sites d L := x + Pi.single a (s : ZMod L)
  set bx : ℝ := Whitney.whitneyScale ς kc I x
  set bx' : ℝ := Whitney.whitneyScale ς kc I x'
  have hbx_pos : 0 < bx := Whitney.whitneyScale_pos ς kc I x
  have hdist_xx' : (torusMaxDist x x' : ℝ) ≤ (s : ℝ) := by
    have hnat : torusMaxDist x x' ≤ s := by
      rw [Whitney.torusMaxDist_eq_sup_coordDist]
      refine Finset.sup_le fun j _ => ?_
      by_cases hja : j = a
      · subst hja
        dsimp [x']
        rw [Pi.single_eq_same, Whitney.coordDist_comm]
        unfold Whitney.coordDist
        rw [add_sub_cancel_left]
        exact (min_le_left _ _).trans ((ZMod.val_natCast L s).le.trans (Nat.mod_le s L))
      · dsimp [x']
        rw [Pi.single_eq_of_ne hja, add_zero, Whitney.coordDist_self]
        exact Nat.zero_le s
    exact_mod_cast hnat
  have hbx'_bounds : (1 / 2 : ℝ) * bx ≤ bx' ∧ bx' ≤ (3 / 2 : ℝ) * bx := by
    have hlip := Whitney.abs_whitneyScale_sub_le hς₀.le kc I x x'
    have hmul : ς * (torusMaxDist x x' : ℝ) ≤ (1 / 2 : ℝ) * bx := by
      calc
        ς * (torusMaxDist x x' : ℝ) ≤ ς * (s : ℝ) :=
          mul_le_mul_of_nonneg_left hdist_xx' hς₀.le
        _ ≤ (1 / 4 : ℝ) * (2 * bx) :=
          mul_le_mul hς₄ hsb.le (Nat.cast_nonneg _) (by norm_num)
        _ = (1 / 2 : ℝ) * bx := by ring
    have habs := abs_le.mp (hlip.trans hmul)
    dsimp [bx, bx'] at habs ⊢
    constructor <;> linarith
  -- Bound `‖cubeMean W g - cubeMean W' g‖²` uniformly across all `u ∈ sepShifts`
  set B₁ := Finset.univ.filter (fun z => (torusMaxDist x z : ℝ) < bx)
  set B₂ := Finset.univ.filter (fun z' => (torusMaxDist x z' : ℝ) < 4 * bx)
  set M_sum : ℝ := ∑ z ∈ B₁, ∑ z' ∈ B₂, (g z - g z') ^ 2
  have hM_nn : 0 ≤ M_sum :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcube_bound : ∀ u ∈ Whitney.sepShifts d L ς kc Iᶜ x x',
      (Whitney.whitneyProj d L ς kc Iᶜ u g x - Whitney.whitneyProj d L ς kc Iᶜ u g x') ^ 2 ≤
        ((32 : ℝ) ^ d.toNat / bx ^ (2 * d.toNat)) * M_sum := by
    intro u _
    rw [Whitney.whitneyProj_eq_cubeMean_cubeOf hL g hx,
      Whitney.whitneyProj_eq_cubeMean_cubeOf hL g hx']
    set W := Whitney.whitneyCubeOf d L ς kc Iᶜ u x
    set W' := Whitney.whitneyCubeOf d L ς kc Iᶜ u x'
    have hW_mem : W ∈ Whitney.whitneyCubes d L ς kc Iᶜ u := Whitney.whitneyCubeOf_mem hL hx
    have hW'_mem : W' ∈ Whitney.whitneyCubes d L ς kc Iᶜ u := Whitney.whitneyCubeOf_mem hL hx'
    have hxW : x ∈ W := Whitney.self_mem_whitneyCubeOf hL hx
    have hx'W' : x' ∈ W' := Whitney.self_mem_whitneyCubeOf hL hx'
    have hcm := Whitney.norm_cubeMean_sub_sq_le
      (Whitney.whitneyCubes_nonempty hW_mem) (Whitney.whitneyCubes_nonempty hW'_mem) g
    simp only [Real.norm_eq_abs, sq_abs] at hcm
    -- Card lower bounds
    have hcW : ((1 / 4 : ℝ) * bx) ^ d.toNat ≤ (W.card : ℝ) := by
      simpa only [hIc, bx] using (Whitney.whitney_card_bounds hς₀ hς₁ hL hI' hW_mem hxW).1
    have hcW' : ((1 / 8 : ℝ) * bx) ^ d.toNat ≤ (W'.card : ℝ) := by
      have h1 : ((1 / 4 : ℝ) * bx') ^ d.toNat ≤ (W'.card : ℝ) := by
        simpa only [hIc, bx'] using (Whitney.whitney_card_bounds hς₀ hς₁ hL hI' hW'_mem hx'W').1
      have h2 : (1 / 8 : ℝ) * bx ≤ (1 / 4 : ℝ) * bx' := by linarith [hbx'_bounds.1]
      exact (pow_le_pow_left₀ (by positivity) h2 _).trans h1
    have hcard_inv : ((W.card : ℝ) * (W'.card : ℝ))⁻¹ ≤
        (32 : ℝ) ^ d.toNat / bx ^ (2 * d.toNat) := by
      have hprod_lo : ((1 / 4 : ℝ) * bx) ^ d.toNat * ((1 / 8 : ℝ) * bx) ^ d.toNat ≤
          (W.card : ℝ) * (W'.card : ℝ) :=
        mul_le_mul hcW hcW' (by positivity) (Nat.cast_nonneg _)
      have hlo_pos : 0 < ((1 / 4 : ℝ) * bx) ^ d.toNat * ((1 / 8 : ℝ) * bx) ^ d.toNat := by
        positivity
      refine (inv_anti₀ hlo_pos hprod_lo).trans (le_of_eq ?_)
      rw [← mul_pow]
      have hbase : (1 / 4 : ℝ) * bx * ((1 / 8 : ℝ) * bx) = bx ^ 2 / 32 := by ring
      rw [hbase, div_pow, inv_div, ← pow_mul, mul_comm 2 d.toNat]
    -- Inclusion `W ⊆ B₁` and `W' ⊆ B₂`
    have hW_sub : W ⊆ B₁ := by
      intro z hzW
      obtain ⟨k, hkle, hkgrid, _⟩ := Whitney.whitneyCubes_mem_dyadicGrid hW_mem
      have hLk : 2 ^ k ∣ L := (Nat.pow_dvd_pow 2 hkle).trans hL
      have hqL : 2 ^ k ≤ L := Nat.le_of_dvd (NeZero.pos L) hLk
      rcases Finset.mem_image.mp hkgrid with ⟨c, _, hWcube⟩
      have hlt : torusMaxDist x z < 2 ^ k :=
        Whitney.torusMaxDist_lt_of_mem_cube (by positivity) hqL (hWcube ▸ hxW) (hWcube ▸ hzW)
      have hhi : ((2 ^ k : ℕ) : ℝ) ≤ bx := by
        simpa only [hIc, bx] using Whitney.whitney_level_le_scale hL hI' hW_mem hkle hkgrid hxW
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
        (show (torusMaxDist x z : ℝ) < ((2 ^ k : ℕ) : ℝ) by exact_mod_cast hlt).trans_le hhi⟩
    have hW'_sub : W' ⊆ B₂ := by
      intro z' hz'W'
      obtain ⟨k', hk'le, hk'grid, _⟩ := Whitney.whitneyCubes_mem_dyadicGrid hW'_mem
      have hLk' : 2 ^ k' ∣ L := (Nat.pow_dvd_pow 2 hk'le).trans hL
      have hqL' : 2 ^ k' ≤ L := Nat.le_of_dvd (NeZero.pos L) hLk'
      rcases Finset.mem_image.mp hk'grid with ⟨c', _, hW'cube⟩
      have hlt' : torusMaxDist x' z' < 2 ^ k' :=
        Whitney.torusMaxDist_lt_of_mem_cube (by positivity) hqL' (hW'cube ▸ hx'W') (hW'cube ▸ hz'W')
      have hhi' : ((2 ^ k' : ℕ) : ℝ) ≤ bx' := by
        simpa only [hIc, bx'] using Whitney.whitney_level_le_scale hL hI' hW'_mem hk'le hk'grid hx'W'
      have htri : (torusMaxDist x z' : ℝ) ≤ (torusMaxDist x x' : ℝ) + (torusMaxDist x' z' : ℝ) := by
        exact_mod_cast Whitney.torusMaxDist_triangle x x' z'
      have hx'z' : (torusMaxDist x' z' : ℝ) < ((2 ^ k' : ℕ) : ℝ) := by exact_mod_cast hlt'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z', by linarith [hbx'_bounds.2]⟩
    have hsum_sub : ∑ z ∈ W, ∑ z' ∈ W', (g z - g z') ^ 2 ≤ M_sum := by
      refine (Finset.sum_le_sum fun z _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hW'_sub fun _ _ _ => sq_nonneg _).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg hW_sub fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact hcm.trans (mul_le_mul hcard_inv hsum_sub
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity))
  have hcs := Whitney.norm_whitneyS_sub_sq_le_sepProb (ς := ς) hL Iᶜ g x x'
  simp only [Real.norm_eq_abs, sq_abs] at hcs
  have hprob : Whitney.sepProb d L ς kc Iᶜ x x' ≤ 4 * (s : ℝ) / bx := by
    simpa only [hIc, bx] using Whitney.sepProb_axis_le hς₀ hς₁ hL hI' hx a s
  have hprob_nn := Whitney.sepProb_nonneg (d := d) (L := L) ς kc Iᶜ x x'
  calc
    (Whitney.whitneyS d L ς kc Iᶜ g x - Whitney.whitneyS d L ς kc Iᶜ g x') ^ 2
      ≤ Whitney.sepProb d L ς kc Iᶜ x x' *
          (((Whitney.dyadicShifts d kc).card : ℝ)⁻¹ *
            ∑ u ∈ Whitney.sepShifts d L ς kc Iᶜ x x',
              (Whitney.whitneyProj d L ς kc Iᶜ u g x -
                Whitney.whitneyProj d L ς kc Iᶜ u g x') ^ 2) := hcs
    _ ≤ Whitney.sepProb d L ς kc Iᶜ x x' *
          (((Whitney.dyadicShifts d kc).card : ℝ)⁻¹ *
            ∑ _u ∈ Whitney.sepShifts d L ς kc Iᶜ x x',
              (((32 : ℝ) ^ d.toNat / bx ^ (2 * d.toNat)) * M_sum)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcube_bound) (by positivity))
          hprob_nn
    _ = (Whitney.sepProb d L ς kc Iᶜ x x') ^ 2 *
          (((32 : ℝ) ^ d.toNat / bx ^ (2 * d.toNat)) * M_sum) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        unfold Whitney.sepProb
        rw [div_eq_mul_inv]
        ring
    _ ≤ (4 * (s : ℝ) / bx) ^ 2 * (((32 : ℝ) ^ d.toNat / bx ^ (2 * d.toNat)) * M_sum) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hprob_nn hprob 2) (by positivity)
    _ = (16 * (32 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 / bx ^ (2 * d.toNat + 2)) * M_sum := by
        rw [div_pow, pow_add, pow_two]
        ring

/-- Complex scalar version of `whitneyS_real_axis_sub_sq_le` via real and imaginary parts. -/
lemma whitneyS_complex_axis_sub_sq_le {ς : ℝ} (hς₀ : 0 < ς) (hς₄ : ς ≤ 1 / 4)
    {kc : ℕ} (hL : 2 ^ kc ∣ L) {I : Region d L} (hI : I.Nonempty)
    {x : Sites d L} (hx : x ∈ Iᶜ) (a : Fin d.toNat) {s : ℕ}
    (hx' : x + Pi.single a (s : ZMod L) ∈ Iᶜ)
    (hsb : (s : ℝ) < 2 * Whitney.whitneyScale ς kc I x)
    (g : Sites d L → ℂ) :
    ‖Whitney.whitneyS d L ς kc Iᶜ g x -
        Whitney.whitneyS d L ς kc Iᶜ g (x + Pi.single a (s : ZMod L))‖ ^ 2 ≤
      (16 * (32 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 /
          (Whitney.whitneyScale ς kc I x) ^ (2 * d.toNat + 2)) *
        ∑ z ∈ Finset.univ.filter (fun z => (torusMaxDist x z : ℝ) < Whitney.whitneyScale ς kc I x),
          ∑ z' ∈ Finset.univ.filter
              (fun z' => (torusMaxDist x z' : ℝ) < 4 * Whitney.whitneyScale ς kc I x),
            ‖g z - g z'‖ ^ 2 := by
  have hre_comm : ∀ y : Sites d L,
      (Whitney.whitneyS d L ς kc Iᶜ g y).re =
        Whitney.whitneyS d L ς kc Iᶜ (fun z => (g z).re) y := by
    intro y
    simp [Whitney.whitneyS_eq_sum_kernel, Complex.re_sum]
  have him_comm : ∀ y : Sites d L,
      (Whitney.whitneyS d L ς kc Iᶜ g y).im =
        Whitney.whitneyS d L ς kc Iᶜ (fun z => (g z).im) y := by
    intro y
    simp [Whitney.whitneyS_eq_sum_kernel, Complex.im_sum]
  have hre := whitneyS_real_axis_sub_sq_le hς₀ hς₄ hL hI hx a hx' hsb (fun z => (g z).re)
  have him := whitneyS_real_axis_sub_sq_le hς₀ hς₄ hL hI hx a hx' hsb (fun z => (g z).im)
  have hnorm : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hnorm, Complex.sub_re, Complex.sub_im, hre_comm, hre_comm, him_comm, him_comm]
  refine (add_le_add hre him).trans (le_of_eq ?_)
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z' _ => ?_
  rw [hnorm (g z - g z'), Complex.sub_re, Complex.sub_im]

/-- Pointwise Case-2 bound on `‖G(x + s e_a) - G(x)‖²` when `x, x + s e_a ∈ Iᶜ`,
`0 < ς ≤ 1/4`, and `s < 2 * b(x)`, completely eliminating `I` once `b(x)` is fixed! -/
theorem textureField_axis_sub_le {ϑ : ℝ → ℝ} {L_ϑ : ℝ} (hϑ : IsTextureCutoff ϑ L_ϑ)
    {ς : ℝ} (hς₀ : 0 < ς) (hς₄ : ς ≤ 1 / 4) {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {I : Region d L} (hI : I.Nonempty) {x : Sites d L} (hx : x ∈ Iᶜ)
    (a : Fin d.toNat) {s : ℕ} (hx' : x + Pi.single a (s : ZMod L) ∈ Iᶜ)
    (hsb : (s : ℝ) < 2 * Whitney.whitneyScale ς kc I x) (p : Pair d L) :
    let bx := Whitney.whitneyScale ς kc I x
    let B₁ := Finset.univ.filter (fun z => (torusMaxDist x z : ℝ) < bx)
    let B₂ := Finset.univ.filter (fun z' => (torusMaxDist x z' : ℝ) < 4 * bx)
    (∑ k : Orb d L,
        sq2 (col (textureField ϑ ς kc I p) (x + Pi.single a (s : ZMod L)) k -
          col (textureField ϑ ς kc I p) x k)) ≤
      (32 * (32 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 / bx ^ (2 * d.toNat + 2)) *
        (∑ z ∈ B₁, ∑ z' ∈ B₂, ∑ k : Orb d L, sq2 (p.deltaColumn z z' k)) +
      (256 * (2 * L_ϑ ^ 2 + 8) * (128 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 /
          bx ^ (3 * d.toNat + 2)) *
        (∑ y ∈ B₁, ∑ z ∈ B₁, ∑ z' ∈ B₂,
          ((∑ k : Orb d L, sq2 (p.deltaColumn y z k)) +
            (∑ k : Orb d L, sq2 (p.deltaColumn y z' k)))) := by
  have hς₁ : ς ≤ 1 := by linarith
  have hIc : Iᶜᶜ = I := compl_compl I
  have hI' : Iᶜᶜ.Nonempty := hIc.symm ▸ hI
  dsimp only
  set x' : Sites d L := x + Pi.single a (s : ZMod L)
  set bx : ℝ := Whitney.whitneyScale ς kc I x
  set B₁ := Finset.univ.filter (fun z => (torusMaxDist x z : ℝ) < bx)
  set B₂ := Finset.univ.filter (fun z' => (torusMaxDist x z' : ℝ) < 4 * bx)
  have hbx_pos : 0 < bx := Whitney.whitneyScale_pos ς kc I x
  -- Step 1: Lemma 10.1 split `G(x') - G(x) = M(N(x'))(𝒮 F(x') - 𝒮 F(x)) + (M(N(x')) - M(N(x))) 𝒮 F(x)`
  have hsplit : (∑ k : Orb d L,
      sq2 (col (textureField ϑ ς kc I p) x' k - col (textureField ϑ ς kc I p) x k)) ≤
      2 * (∑ k : Orb d L,
        sq2 (col (whitneyField ς kc I p) x' k - col (whitneyField ς kc I p) x k)) +
      2 * (2 * L_ϑ ^ 2 + 8) * vecNormSq (whitneyDir ς kc I p x' - whitneyDir ς kc I p x) *
        siteNormSq (whitneyField ς kc I p) x := by
    have hcol : ∀ k : Orb d L,
        sq2 (col (textureField ϑ ς kc I p) x' k - col (textureField ϑ ς kc I p) x k) ≤
          2 * sq2 (col (whitneyField ς kc I p) x' k - col (whitneyField ς kc I p) x k) +
          2 * (2 * L_ϑ ^ 2 + 8) * vecNormSq (whitneyDir ς kc I p x' - whitneyDir ς kc I p x) *
            sq2 (col (whitneyField ς kc I p) x k) := by
      intro k
      have hid : col (textureField ϑ ς kc I p) x' k - col (textureField ϑ ς kc I p) x k =
          (textureMatrix ϑ (whitneyDir ς kc I p x') *ᵥ
            (col (whitneyField ς kc I p) x' k - col (whitneyField ς kc I p) x k)) +
          ((textureMatrix ϑ (whitneyDir ς kc I p x') - textureMatrix ϑ (whitneyDir ς kc I p x)) *ᵥ
            col (whitneyField ς kc I p) x k) := by
        simp only [col_textureField, Matrix.mulVec_sub, Matrix.sub_mulVec]
        abel
      rw [hid]
      refine (sq2_add_le_two _ _).trans ?_
      have h1 := sq2_textureMatrix_mulVec_le hϑ (whitneyDir ς kc I p x')
        (col (whitneyField ς kc I p) x' k - col (whitneyField ς kc I p) x k)
      have h2 := sq2_textureMatrix_sub_mulVec_le hϑ
        (whitneyDir ς kc I p x') (whitneyDir ς kc I p x)
        (col (whitneyField ς kc I p) x k)
      linarith
    refine (Finset.sum_le_sum fun k _ => hcol k).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  -- Step 2: Bound `∑_k sq2 (𝒮 F(x') - 𝒮 F(x))` via `whitneyS_complex_axis_sub_sq_le`
  have hSF : (∑ k : Orb d L,
      sq2 (col (whitneyField ς kc I p) x' k - col (whitneyField ς kc I p) x k)) ≤
      (16 * (32 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 / bx ^ (2 * d.toNat + 2)) *
        ∑ z ∈ B₁, ∑ z' ∈ B₂, ∑ k : Orb d L, sq2 (p.deltaColumn z z' k) := by
    have hpt : ∀ (k : Orb d L) (j : Fin 2),
        ‖Whitney.whitneyS d L ς kc Iᶜ (fun y => p.F (y, j) k) x' -
            Whitney.whitneyS d L ς kc Iᶜ (fun y => p.F (y, j) k) x‖ ^ 2 ≤
          (16 * (32 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 / bx ^ (2 * d.toNat + 2)) *
            ∑ z ∈ B₁, ∑ z' ∈ B₂, ‖p.F (z', j) k - p.F (z, j) k‖ ^ 2 := by
      intro k j
      rw [norm_sub_rev]
      refine (whitneyS_complex_axis_sub_sq_le hς₀ hς₄ hL hI hx a hx' hsb
        (fun y => p.F (y, j) k)).trans (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
      rw [norm_sub_rev]
    calc
      (∑ k : Orb d L, sq2 (col (whitneyField ς kc I p) x' k - col (whitneyField ς kc I p) x k))
        = ∑ k : Orb d L, ∑ j : Fin 2,
            ‖Whitney.whitneyS d L ς kc Iᶜ (fun y => p.F (y, j) k) x' -
              Whitney.whitneyS d L ς kc Iᶜ (fun y => p.F (y, j) k) x‖ ^ 2 := rfl
      _ ≤ ∑ k : Orb d L, ∑ j : Fin 2,
            ((16 * (32 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 / bx ^ (2 * d.toNat + 2)) *
              ∑ z ∈ B₁, ∑ z' ∈ B₂, ‖p.F (z', j) k - p.F (z, j) k‖ ^ 2) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hpt k j
      _ = (16 * (32 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 / bx ^ (2 * d.toNat + 2)) *
            ∑ z ∈ B₁, ∑ z' ∈ B₂, ∑ k : Orb d L, sq2 (p.deltaColumn z z' k) := by
          unfold sq2 Pair.deltaColumn
          simp_rw [← Finset.mul_sum]
          congr 1
          exact sum_swap_four Finset.univ Finset.univ B₁ B₂
            (fun k j z z' => ‖p.F (z', j) k - p.F (z, j) k‖ ^ 2)
  -- Step 3: Bound `|N(x') - N(x)|²` via `whitneyS_real_axis_sub_sq_le`
  have hSN : vecNormSq (whitneyDir ς kc I p x' - whitneyDir ς kc I p x) ≤
      (16 * (32 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 / bx ^ (2 * d.toNat + 2)) *
        ∑ z ∈ B₁, ∑ z' ∈ B₂, vecNormSq (spinDir p z - spinDir p z') := by
    have hpt : ∀ c : Fin 3,
        (whitneyDir ς kc I p x' c - whitneyDir ς kc I p x c) ^ 2 ≤
          (16 * (32 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 / bx ^ (2 * d.toNat + 2)) *
            ∑ z ∈ B₁, ∑ z' ∈ B₂, (spinDir p z c - spinDir p z' c) ^ 2 := by
      intro c
      rw [whitneyDir_apply, whitneyDir_apply,
        show (Whitney.whitneyS d L ς kc Iᶜ (fun y => spinDir p y c) x' -
          Whitney.whitneyS d L ς kc Iᶜ (fun y => spinDir p y c) x) ^ 2 =
          (Whitney.whitneyS d L ς kc Iᶜ (fun y => spinDir p y c) x -
          Whitney.whitneyS d L ς kc Iᶜ (fun y => spinDir p y c) x') ^ 2 by ring]
      exact whitneyS_real_axis_sub_sq_le hς₀ hς₄ hL hI hx a hx' hsb (fun y => spinDir p y c)
    calc
      vecNormSq (whitneyDir ς kc I p x' - whitneyDir ς kc I p x)
        = ∑ c : Fin 3, (whitneyDir ς kc I p x' c - whitneyDir ς kc I p x c) ^ 2 := rfl
      _ ≤ ∑ c : Fin 3,
            ((16 * (32 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 / bx ^ (2 * d.toNat + 2)) *
              ∑ z ∈ B₁, ∑ z' ∈ B₂, (spinDir p z c - spinDir p z' c) ^ 2) :=
          Finset.sum_le_sum fun c _ => hpt c
      _ = (16 * (32 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 / bx ^ (2 * d.toNat + 2)) *
            ∑ z ∈ B₁, ∑ z' ∈ B₂, vecNormSq (spinDir p z - spinDir p z') := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]
          rfl
  -- Step 4: Bound `siteNormSq (whitneyField ...) x ≤ (4^d / bx^d) * ∑_{y ∈ B₁} siteNormSq p.F y`
  have hSnorm : siteNormSq (whitneyField ς kc I p) x ≤
      ((4 : ℝ) ^ d.toNat / bx ^ d.toNat) * ∑ y ∈ B₁, siteNormSq p.F y := by
    refine (siteNormSq_whitneyField_le hL I p x).trans ?_
    rw [Whitney.whitneyS_eq_sum_kernel]
    simp only [smul_eq_mul]
    have hsupp : ∑ y ∈ Iᶜ, Whitney.whitneyKernel d L ς kc Iᶜ x y * siteNormSq p.F y ≤
        ∑ y ∈ B₁, ((4 : ℝ) ^ d.toNat / bx ^ d.toNat) * siteNormSq p.F y := by
      have hfilt : ∑ y ∈ Iᶜ, Whitney.whitneyKernel d L ς kc Iᶜ x y * siteNormSq p.F y =
          ∑ y ∈ Iᶜ.filter (fun y => (torusMaxDist x y : ℝ) < bx),
            Whitney.whitneyKernel d L ς kc Iᶜ x y * siteNormSq p.F y := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun y => (torusMaxDist x y : ℝ) < bx) Iᶜ)]
        intro y hyE hnot
        have hge : Whitney.whitneyScale ς kc Iᶜᶜ x ≤ (torusMaxDist x y : ℝ) := by
          rw [hIc]
          by_contra hlt
          exact hnot (Finset.mem_filter.mpr ⟨hyE, lt_of_not_ge hlt⟩)
        rw [Whitney.whitneyKernel_eq_zero_of_dist_ge hL hI' hge, zero_mul]
      rw [hfilt]
      refine (Finset.sum_le_sum fun y _ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2⟩)
          fun _ _ _ => mul_nonneg (by positivity) (siteNormSq_nonneg p.F _))
      refine mul_le_mul_of_nonneg_right ?_ (siteNormSq_nonneg p.F y)
      simpa only [hIc, bx] using Whitney.whitneyKernel_le hς₀ hς₁ hL hI' x y
    exact hsupp.trans (le_of_eq (Finset.mul_sum _ _ _).symm)
  -- Step 5: Combine `hSN * hSnorm` and apply Lemma 15.2(c)
  have hspin_pair : ∀ y z z' : Sites d L,
      vecNormSq (spinDir p z - spinDir p z') * siteNormSq p.F y ≤
        8 * ((∑ k : Orb d L, sq2 (p.deltaColumn y z k)) +
          (∑ k : Orb d L, sq2 (p.deltaColumn y z' k))) := by
    intro y z z'
    have htri_vec : vecNormSq (spinDir p z - spinDir p z') ≤
        2 * vecNormSq (spinDir p y - spinDir p z) +
          2 * vecNormSq (spinDir p y - spinDir p z') := by
      unfold vecNormSq
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg ((spinDir p y c - spinDir p z c) + (spinDir p y c - spinDir p z' c))]
    calc
      vecNormSq (spinDir p z - spinDir p z') * siteNormSq p.F y
        ≤ (2 * vecNormSq (spinDir p y - spinDir p z) +
            2 * vecNormSq (spinDir p y - spinDir p z')) * siteNormSq p.F y :=
          mul_le_mul_of_nonneg_right htri_vec (siteNormSq_nonneg p.F y)
      _ = 2 * (vecNormSq (spinDir p y - spinDir p z) * siteNormSq p.F y) +
            2 * (vecNormSq (spinDir p y - spinDir p z') * siteNormSq p.F y) := by ring
      _ ≤ 2 * (4 * ∑ k : Orb d L, sq2 (p.deltaColumn y z k)) +
            2 * (4 * ∑ k : Orb d L, sq2 (p.deltaColumn y z' k)) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (spinDir_sub_sq_mul_siteNormSq_le p y z) (by norm_num))
            (mul_le_mul_of_nonneg_left (spinDir_sub_sq_mul_siteNormSq_le p y z') (by norm_num))
      _ = 8 * ((∑ k : Orb d L, sq2 (p.deltaColumn y z k)) +
            (∑ k : Orb d L, sq2 (p.deltaColumn y z' k))) := by ring
  have hprod_bound :
      vecNormSq (whitneyDir ς kc I p x' - whitneyDir ς kc I p x) *
        siteNormSq (whitneyField ς kc I p) x ≤
      (128 * (128 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 / bx ^ (3 * d.toNat + 2)) *
        ∑ y ∈ B₁, ∑ z ∈ B₁, ∑ z' ∈ B₂,
          ((∑ k : Orb d L, sq2 (p.deltaColumn y z k)) +
            (∑ k : Orb d L, sq2 (p.deltaColumn y z' k))) := by
    have h1 := mul_le_mul hSN hSnorm (siteNormSq_nonneg _ x)
      (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => vecNormSq_nonneg _))
    refine h1.trans ?_
    have hpre_eq :
        (16 * (32 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 / bx ^ (2 * d.toNat + 2)) *
          ((4 : ℝ) ^ d.toNat / bx ^ d.toNat) =
        (16 * (128 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 / bx ^ (3 * d.toNat + 2)) := by
      have h128 : (32 : ℝ) ^ d.toNat * (4 : ℝ) ^ d.toNat = (128 : ℝ) ^ d.toNat := by
        rw [← mul_pow]; norm_num
      have hpow : bx ^ (2 * d.toNat + 2) * bx ^ d.toNat = bx ^ (3 * d.toNat + 2) := by
        rw [← pow_add]; congr 1; omega
      calc
        (16 * (32 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 / bx ^ (2 * d.toNat + 2)) *
            ((4 : ℝ) ^ d.toNat / bx ^ d.toNat)
          = (16 * ((32 : ℝ) ^ d.toNat * (4 : ℝ) ^ d.toNat) * (s : ℝ) ^ 2) /
              (bx ^ (2 * d.toNat + 2) * bx ^ d.toNat) := by ring
        _ = (16 * (128 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 / bx ^ (3 * d.toNat + 2)) := by
            rw [h128, hpow]
    have hmul_sums :
        (∑ z ∈ B₁, ∑ z' ∈ B₂, vecNormSq (spinDir p z - spinDir p z')) *
          (∑ y ∈ B₁, siteNormSq p.F y) ≤
        8 * ∑ y ∈ B₁, ∑ z ∈ B₁, ∑ z' ∈ B₂,
          ((∑ k : Orb d L, sq2 (p.deltaColumn y z k)) +
            (∑ k : Orb d L, sq2 (p.deltaColumn y z' k))) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.sum_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun z' _ => hspin_pair y z z'
    calc
      ((16 * (32 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 / bx ^ (2 * d.toNat + 2)) *
          ∑ z ∈ B₁, ∑ z' ∈ B₂, vecNormSq (spinDir p z - spinDir p z')) *
          (((4 : ℝ) ^ d.toNat / bx ^ d.toNat) * ∑ y ∈ B₁, siteNormSq p.F y)
        = ((16 * (32 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 / bx ^ (2 * d.toNat + 2)) *
            ((4 : ℝ) ^ d.toNat / bx ^ d.toNat)) *
          ((∑ z ∈ B₁, ∑ z' ∈ B₂, vecNormSq (spinDir p z - spinDir p z')) *
            (∑ y ∈ B₁, siteNormSq p.F y)) := by ring
      _ ≤ (16 * (128 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 / bx ^ (3 * d.toNat + 2)) *
            (8 * ∑ y ∈ B₁, ∑ z ∈ B₁, ∑ z' ∈ B₂,
              ((∑ k : Orb d L, sq2 (p.deltaColumn y z k)) +
                (∑ k : Orb d L, sq2 (p.deltaColumn y z' k)))) := by
          rw [hpre_eq]
          exact mul_le_mul_of_nonneg_left hmul_sums (by positivity)
      _ = (128 * (128 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 / bx ^ (3 * d.toNat + 2)) *
            ∑ y ∈ B₁, ∑ z ∈ B₁, ∑ z' ∈ B₂,
              ((∑ k : Orb d L, sq2 (p.deltaColumn y z k)) +
                (∑ k : Orb d L, sq2 (p.deltaColumn y z' k))) := by ring
  have hC_nn : 0 ≤ 2 * (2 * L_ϑ ^ 2 + 8) := by positivity
  calc
    (∑ k : Orb d L,
        sq2 (col (textureField ϑ ς kc I p) x' k - col (textureField ϑ ς kc I p) x k))
      ≤ 2 * ((16 * (32 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 / bx ^ (2 * d.toNat + 2)) *
          ∑ z ∈ B₁, ∑ z' ∈ B₂, ∑ k : Orb d L, sq2 (p.deltaColumn z z' k)) +
        2 * (2 * L_ϑ ^ 2 + 8) *
          ((128 * (128 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 / bx ^ (3 * d.toNat + 2)) *
            ∑ y ∈ B₁, ∑ z ∈ B₁, ∑ z' ∈ B₂,
              ((∑ k : Orb d L, sq2 (p.deltaColumn y z k)) +
                (∑ k : Orb d L, sq2 (p.deltaColumn y z' k)))) := by
        refine hsplit.trans (add_le_add (mul_le_mul_of_nonneg_left hSF (by norm_num)) ?_)
        rw [mul_assoc (2 * (2 * L_ϑ ^ 2 + 8))]
        exact mul_le_mul_of_nonneg_left hprod_bound hC_nn
    _ = (32 * (32 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 / bx ^ (2 * d.toNat + 2)) *
          (∑ z ∈ B₁, ∑ z' ∈ B₂, ∑ k : Orb d L, sq2 (p.deltaColumn z z' k)) +
        (256 * (2 * L_ϑ ^ 2 + 8) * (128 : ℝ) ^ d.toNat * (s : ℝ) ^ 2 /
          bx ^ (3 * d.toNat + 2)) *
          (∑ y ∈ B₁, ∑ z ∈ B₁, ∑ z' ∈ B₂,
            ((∑ k : Orb d L, sq2 (p.deltaColumn y z k)) +
              (∑ k : Orb d L, sq2 (p.deltaColumn y z' k)))) := by ring

/-! ### Texture spinor `ξ` and boundary identity for `r(x) < ς⁻¹` -/

/-- Unit hole-spinor field `ξ(x)` of Section 10: equal to `p.χ x` on `I` (and wherever
`dirOf (N x) = spinDir p x` or `|N x| ≤ 1/2`), and carrying Bloch direction `N(x) / |N(x)|`
wherever `|N(x)| > 1/2` on `Iᶜ`. -/
def textureSpinor (ς : ℝ) (kc : ℕ) (I : Region d L) (p : Pair d L) (x : Sites d L) : Spinor :=
  open Classical in
  if x ∈ I then p.χ x
  else if h : 1 / 2 < vecNorm (whitneyDir ς kc I p x) then
    if dirOf (whitneyDir ς kc I p x) = spinDir p x then p.χ x
    else (exists_unit_spinor_blochVec
      (vecNormSq_dirOf (by linarith : 0 < vecNorm (whitneyDir ς kc I p x)))).choose
  else p.χ x

lemma textureSpinor_unit (ς : ℝ) (kc : ℕ) (I : Region d L) (p : Pair d L) (x : Sites d L) :
    ∑ i : Fin 2, ‖textureSpinor ς kc I p x i‖ ^ 2 = 1 := by
  unfold textureSpinor
  split_ifs with h1 h2 h3
  · exact p.unit x
  · exact p.unit x
  · exact (exists_unit_spinor_blochVec
      (vecNormSq_dirOf (by linarith : 0 < vecNorm (whitneyDir ς kc I p x)))).choose_spec.1
  · exact p.unit x

lemma textureSpinor_of_mem {ς : ℝ} {kc : ℕ} {I : Region d L} {p : Pair d L}
    {x : Sites d L} (hx : x ∈ I) :
    textureSpinor ς kc I p x = p.χ x := by
  simp [textureSpinor, hx]

lemma blochVec_textureSpinor_of_gt {ς : ℝ} {kc : ℕ} {I : Region d L} {p : Pair d L}
    {x : Sites d L} (hx : x ∉ I) (hgt : 1 / 2 < vecNorm (whitneyDir ς kc I p x)) :
    blochVec (textureSpinor ς kc I p x) = dirOf (whitneyDir ς kc I p x) := by
  unfold textureSpinor
  simp only [hx, ↓reduceIte, hgt, ↓reduceDIte]
  split_ifs with heq
  · exact heq.symm
  · exact (exists_unit_spinor_blochVec
      (vecNormSq_dirOf (by linarith : 0 < vecNorm (whitneyDir ς kc I p x)))).choose_spec.2

lemma textureMatrix_eq_rankOneProj_textureSpinor {ϑ : ℝ → ℝ} {L_ϑ : ℝ}
    (hϑ : IsTextureCutoff ϑ L_ϑ) {ς : ℝ} {kc : ℕ} {I : Region d L} {p : Pair d L}
    {x : Sites d L} (hx : x ∉ I) :
    textureMatrix ϑ (whitneyDir ς kc I p x) =
      (ϑ (vecNorm (whitneyDir ς kc I p x)) : ℂ) •
        rankOneProj (textureSpinor ς kc I p x) := by
  by_cases hle : vecNorm (whitneyDir ς kc I p x) ≤ 1 / 2
  · unfold textureMatrix
    rw [hϑ.eq_zero_of_le_half _ hle, Complex.ofReal_zero, zero_smul, zero_smul]
  · have hgt : 1 / 2 < vecNorm (whitneyDir ς kc I p x) := lt_of_not_ge hle
    have hunit : sq2 (textureSpinor ς kc I p x) = 1 := textureSpinor_unit ς kc I p x
    rw [rankOneProj_eq_blochProj hunit, blochVec_textureSpinor_of_gt hx hgt]
    rfl

theorem whitneyDir_eq_spinDir_of_dist_lt_inv {ς : ℝ} (hς₀ : 0 < ς) {kc : ℕ}
    {I : Region d L} (hI : I.Nonempty) {x : Sites d L} (hx : x ∈ Iᶜ)
    (hr : (Whitney.torusDist I x : ℝ) < ς⁻¹) (p : Pair d L) :
    whitneyDir ς kc I p x = spinDir p x := by
  have hIc : Iᶜᶜ = I := compl_compl I
  have hI' : Iᶜᶜ.Nonempty := hIc.symm ▸ hI
  have hr' : (Whitney.torusDist Iᶜᶜ x : ℝ) < ς⁻¹ := hIc.symm ▸ hr
  exact Whitney.whitneyS_eq_self_of_dist_lt_inv hς₀ hI' hx hr' (spinDir p)

theorem col_textureField_eq_of_dist_lt_inv {ϑ : ℝ → ℝ} {L_ϑ : ℝ} (hϑ : IsTextureCutoff ϑ L_ϑ)
    {ς : ℝ} (hς₀ : 0 < ς) {kc : ℕ}
    {I : Region d L} (hI : I.Nonempty) {x : Sites d L} (hx : x ∈ Iᶜ)
    (hr : (Whitney.torusDist I x : ℝ) < ς⁻¹) (p : Pair d L) (k : Orb d L) :
    col (textureField ϑ ς kc I p) x k = col p.F x k := by
  have hIc : Iᶜᶜ = I := compl_compl I
  have hI' : Iᶜᶜ.Nonempty := hIc.symm ▸ hI
  have hr' : (Whitney.torusDist Iᶜᶜ x : ℝ) < ς⁻¹ := hIc.symm ▸ hr
  have hSF : col (whitneyField ς kc I p) x k = col p.F x k := by
    funext j
    exact Whitney.whitneyS_eq_self_of_dist_lt_inv hς₀ hI' hx hr' (fun y => p.F (y, j) k)
  rw [col_textureField, whitneyDir_eq_spinDir_of_dist_lt_inv hς₀ hI hx hr p, hSF,
    textureMatrix_mulVec_col hϑ p x k]

end PairFields

end NearSurface
end WeakExchange
