-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.OneBody
public import WeakExchange.Surface
public import WeakExchange.Local
public import WeakExchange.Collar
public import WeakExchange.Ellipticity
public import WeakExchange.SingleSpin
import Mathlib

/-!
# Shift, trace and spin-direction bounds on dyadic blocks (Section 15.2, Lemma 15.2)

For a one-body pair `p : Pair d L` on the periodic lattice `Sites d L` (`d ∈ {2, 3}`)
satisfying `0 ≤ p.Γ = p.F * p.Fᴴ ≤ spinProjection p.Ω p.χ`, this module proves:
* exact support of `p.F` and `p.Γ` on the local spin lines `rankOneProj (p.χ x)` and
  `p.siteP x` from `p.cap`, together with `0 ≤ p.Γ ≤ 1` and the box-average trace bound,
* individual dyadic-block energies `qStart` and `qBlock`, their mean decomposition into
  `Pair.q`, block selection, monotonicity, and superadditivity across disjoint regions,
* **Lemma 15.2(a)**: shifted `L²`-difference bounds for `p.F` under arbitrary lattice
  displacements in terms of a single dyadic block on a thickened region,
* **Lemma 15.2(b)**: local trace bounds on rectangular torus boxes, cubes, cells, and
  unit-scale box tilings in terms of `Pair.q` and rescaled `vol`,
* **Lemma 15.2(c)**: Bloch-direction difference bounds `|n(x) - n(y)| ‖F(x)‖ ≤ 2 ‖F(x) - F(y)‖`
  at both the spinor and full column-summed `Pair` levels.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence HubbardFerro HubbardSurface
open HubbardDoping.Spin (ip)
open HubbardTexture (sq2 IsProj)
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace ShiftBounds

/-! ## Section 1: Local spin-line support, variance identity, and Lemma 15.2(c) -/

section SpinSupport
variable {d : Dim} {L : ℕ}

/-- Row spinor `F(x, ·)_k ∈ ℂ²` of `p.F` at site `x` and column index `k`. -/
def rowSpinor [NeZero L] (p : Pair d L) (x : Sites d L) (k : Orb d L) : Spinor :=
  fun i => p.F (x, i) k

/-- Mean spinor `|Y|⁻¹ ∑_{x ∈ Y} F_k(x)` of column `k` over a finite set of sites `Y`. -/
def boxMeanSpinor [NeZero L] (p : Pair d L) (Y : Finset (Sites d L)) (k : Orb d L) : Spinor :=
  fun i => (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x ∈ Y, p.F (x, i) k

/-- Squared Euclidean norm `|n(χ₁) - n(χ₂)|²` of the Bloch-direction difference in `ℝ³`. -/
def blochDistSq (χ₁ χ₂ : Spinor) : ℝ :=
  ∑ a : Fin 3, (blochVec χ₁ a - blochVec χ₂ a) ^ 2

/-- Euclidean norm `|n(χ₁) - n(χ₂)|` of the Bloch-direction difference in `ℝ³`. -/
def blochDist (χ₁ χ₂ : Spinor) : ℝ :=
  Real.sqrt (blochDistSq χ₁ χ₂)

/-- Squared Hilbert-Schmidt row norm `‖F(x)‖² = ∑_k ‖F_k(x)‖²`. -/
def siteNormSq [NeZero L] (p : Pair d L) (x : Sites d L) : ℝ :=
  ∑ k : Orb d L, sq2 (rowSpinor p x k)

/-- Hilbert-Schmidt row norm `‖F(x)‖`. -/
def siteNorm [NeZero L] (p : Pair d L) (x : Sites d L) : ℝ :=
  Real.sqrt (siteNormSq p x)

/-- Squared Hilbert-Schmidt difference `‖F(x) - F(y)‖² = ∑_k ‖F_k(x) - F_k(y)‖²`. -/
def diffNormSq [NeZero L] (p : Pair d L) (x y : Sites d L) : ℝ :=
  ∑ k : Orb d L, sq2 (p.deltaColumn y x k)

/-- Hilbert-Schmidt difference `‖F(x) - F(y)‖`. -/
def diffNorm [NeZero L] (p : Pair d L) (x y : Sites d L) : ℝ :=
  Real.sqrt (diffNormSq p x y)

lemma blochDistSq_nonneg (χ₁ χ₂ : Spinor) : 0 ≤ blochDistSq χ₁ χ₂ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma blochDistSq_comm (χ₁ χ₂ : Spinor) : blochDistSq χ₁ χ₂ = blochDistSq χ₂ χ₁ :=
  Finset.sum_congr rfl fun _ _ => by ring

lemma blochDist_nonneg (χ₁ χ₂ : Spinor) : 0 ≤ blochDist χ₁ χ₂ :=
  Real.sqrt_nonneg _

lemma blochDist_comm (χ₁ χ₂ : Spinor) : blochDist χ₁ χ₂ = blochDist χ₂ χ₁ := by
  simp only [blochDist, blochDistSq_comm]

lemma blochDistSq_triangle_two (χ₁ χ₂ χ₃ : Spinor) :
    blochDistSq χ₁ χ₃ ≤ 2 * blochDistSq χ₁ χ₂ + 2 * blochDistSq χ₂ χ₃ := by
  unfold blochDistSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  nlinarith [sq_nonneg ((blochVec χ₁ a - blochVec χ₂ a) - (blochVec χ₂ a - blochVec χ₃ a))]

lemma sq2_neg (v : Spinor) : sq2 (-v) = sq2 v := by
  simp [sq2]

lemma sq2_sub_comm (u v : Spinor) : sq2 (u - v) = sq2 (v - u) := by
  rw [← sq2_neg (u - v), neg_sub]

lemma sq2_add_le_two (u v : Spinor) : sq2 (u + v) ≤ 2 * sq2 u + 2 * sq2 v := by
  unfold sq2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]
  have h1 : ‖u i + v i‖ ≤ ‖u i‖ + ‖v i‖ := norm_add_le _ _
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖u i‖ - ‖v i‖)]

lemma sq2_sub_le_two (u v : Spinor) : sq2 (u - v) ≤ 2 * sq2 u + 2 * sq2 v := by
  simpa only [sub_eq_add_neg, sq2_neg] using sq2_add_le_two u (-v)

lemma rankOneProj_conjTranspose (χ : Spinor) :
    (rankOneProj χ)ᴴ = rankOneProj χ := by
  ext i j
  simp [rankOneProj, Matrix.conjTranspose_apply, mul_comm]

lemma rankOneProj_mul_self {χ : Spinor} (hχ : sq2 χ = 1) :
    rankOneProj χ * rankOneProj χ = rankOneProj χ := by
  have hn : ∑ a : Fin 3, (blochVec χ a) ^ 2 = 1 := by
    rw [blochVec_norm_sq, hχ, one_pow]
  rw [rankOneProj_eq_blochProj hχ]
  exact blochProj_mul_self hn

lemma rankOneProj_isProj {χ : Spinor} (hχ : sq2 χ = 1) :
    IsProj (rankOneProj χ) :=
  ⟨rankOneProj_conjTranspose χ, rankOneProj_mul_self hχ⟩

lemma one_sub_isProj {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : IsProj P) :
    IsProj ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.1]
  · rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hP.2]
    abel

/-! ### Finite-chain Cauchy-Schwarz and scalar variance helpers -/

lemma sq_chain_le (g : ℕ → ℝ) (N : ℕ) :
    (g N - g 0) ^ 2 ≤ (N : ℝ) * ∑ r ∈ Finset.range N, (g (r + 1) - g r) ^ 2 := by
  have htel : ∀ m : ℕ, g m - g 0 = ∑ r ∈ Finset.range m, (g (r + 1) - g r) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun r => g (r + 1) - g r) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hcs
  rw [htel N]
  linarith

lemma complex_norm_sq_chain_le (g : ℕ → ℂ) (N : ℕ) :
    ‖g N - g 0‖ ^ 2 ≤ (N : ℝ) * ∑ r ∈ Finset.range N, ‖g (r + 1) - g r‖ ^ 2 := by
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre := sq_chain_le (fun r => (g r).re) N
  have him := sq_chain_le (fun r => (g r).im) N
  rw [hnorm, Complex.sub_re, Complex.sub_im]
  have hsum : ∑ r ∈ Finset.range N, ‖g (r + 1) - g r‖ ^ 2 =
      (∑ r ∈ Finset.range N, ((g (r + 1)).re - (g r).re) ^ 2) +
        ∑ r ∈ Finset.range N, ((g (r + 1)).im - (g r).im) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hnorm, Complex.sub_re, Complex.sub_im]
  rw [hsum, mul_add]
  linarith

lemma sq2_chain_le (u : ℕ → Spinor) (N : ℕ) :
    sq2 (u N - u 0) ≤ (N : ℝ) * ∑ r ∈ Finset.range N, sq2 (u (r + 1) - u r) := by
  unfold sq2
  simp only [Pi.sub_apply]
  calc
    ∑ i : Fin 2, ‖u N i - u 0 i‖ ^ 2
      ≤ ∑ i : Fin 2, (N : ℝ) * ∑ r ∈ Finset.range N, ‖u (r + 1) i - u r i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => complex_norm_sq_chain_le (fun r => u r i) N
    _ = (N : ℝ) * ∑ r ∈ Finset.range N, ∑ i : Fin 2, ‖u (r + 1) i - u r i‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]

lemma real_double_sum_sub_sq {α : Type*} (Y : Finset α) (g : α → ℝ) :
    ∑ x ∈ Y, ∑ y ∈ Y, (g x - g y) ^ 2 =
      2 * (Y.card : ℝ) * (∑ x ∈ Y, g x ^ 2) - 2 * (∑ x ∈ Y, g x) ^ 2 := by
  have hexp : ∑ x ∈ Y, ∑ y ∈ Y, (g x - g y) ^ 2 =
      ∑ x ∈ Y, ∑ y ∈ Y, (g x ^ 2 + g y ^ 2 - 2 * (g x * g y)) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hexp]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

lemma complex_double_sum_sub_sq {α : Type*} (Y : Finset α) (f : α → ℂ) :
    ∑ x ∈ Y, ∑ y ∈ Y, ‖f x - f y‖ ^ 2 =
      2 * (Y.card : ℝ) * (∑ x ∈ Y, ‖f x‖ ^ 2) - 2 * ‖∑ x ∈ Y, f x‖ ^ 2 := by
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre := real_double_sum_sub_sq Y (fun x => (f x).re)
  have him := real_double_sum_sub_sq Y (fun x => (f x).im)
  have hL : ∑ x ∈ Y, ∑ y ∈ Y, ‖f x - f y‖ ^ 2 =
      (∑ x ∈ Y, ∑ y ∈ Y, ((f x).re - (f y).re) ^ 2) +
        ∑ x ∈ Y, ∑ y ∈ Y, ((f x).im - (f y).im) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hnorm, Complex.sub_re, Complex.sub_im]
  have hR1 : ∑ x ∈ Y, ‖f x‖ ^ 2 =
      (∑ x ∈ Y, (f x).re ^ 2) + ∑ x ∈ Y, (f x).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => hnorm (f x)
  have hR2 : ‖∑ x ∈ Y, f x‖ ^ 2 =
      (∑ x ∈ Y, (f x).re) ^ 2 + (∑ x ∈ Y, (f x).im) ^ 2 := by
    rw [hnorm, Complex.re_sum, Complex.im_sum]
  rw [hL, hre, him, hR1, hR2]
  ring

lemma sq2_double_sum_sub {α : Type*} (Y : Finset α) (u : α → Spinor) :
    ∑ x ∈ Y, ∑ y ∈ Y, sq2 (u x - u y) =
      2 * (Y.card : ℝ) * (∑ x ∈ Y, sq2 (u x)) -
        2 * sq2 (fun i => ∑ x ∈ Y, u x i) := by
  have htwo : ∀ v : Spinor, sq2 v = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := fun v => by
    simp [sq2, Fin.sum_univ_two]
  simp_rw [htwo, Pi.sub_apply, Finset.sum_add_distrib]
  have h0 := complex_double_sum_sub_sq Y (fun x => u x 0)
  have h1 := complex_double_sum_sub_sq Y (fun x => u x 1)
  linarith

lemma real_sum_sub_mean_sq {α : Type*} {Y : Finset α} (hY : Y.Nonempty) (g : α → ℝ) :
    ∑ x ∈ Y, (g x - (Y.card : ℝ)⁻¹ * ∑ y ∈ Y, g y) ^ 2 =
      (∑ x ∈ Y, g x ^ 2) - (Y.card : ℝ) * ((Y.card : ℝ)⁻¹ * ∑ y ∈ Y, g y) ^ 2 := by
  set μ := (Y.card : ℝ)⁻¹ * ∑ y ∈ Y, g y
  have hpos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
  have hsum_g : ∑ x ∈ Y, g x = (Y.card : ℝ) * μ := by
    dsimp only [μ]; field_simp [hpos.ne']
  have hexp : ∑ x ∈ Y, (g x - μ) ^ 2 = ∑ x ∈ Y, (g x ^ 2 - 2 * μ * g x + μ ^ 2) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, hsum_g]
  ring

lemma complex_sum_sub_mean_sq {α : Type*} {Y : Finset α} (hY : Y.Nonempty) (f : α → ℂ) :
    ∑ x ∈ Y, ‖f x - (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y, f y‖ ^ 2 =
      (∑ x ∈ Y, ‖f x‖ ^ 2) -
        (Y.card : ℝ) * ‖(((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y, f y‖ ^ 2 := by
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  set μ : ℂ := (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y, f y
  have hμ_re : μ.re = (Y.card : ℝ)⁻¹ * ∑ y ∈ Y, (f y).re := by
    dsimp only [μ]; simp [Complex.mul_re, Complex.re_sum]
  have hμ_im : μ.im = (Y.card : ℝ)⁻¹ * ∑ y ∈ Y, (f y).im := by
    dsimp only [μ]; simp [Complex.mul_im, Complex.im_sum]
  have hL : ∑ x ∈ Y, ‖f x - μ‖ ^ 2 =
      (∑ x ∈ Y, ((f x).re - μ.re) ^ 2) + ∑ x ∈ Y, ((f x).im - μ.im) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hnorm, Complex.sub_re, Complex.sub_im]
  have hR1 : ∑ x ∈ Y, ‖f x‖ ^ 2 =
      (∑ x ∈ Y, (f x).re ^ 2) + ∑ x ∈ Y, (f x).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => hnorm (f x)
  rw [hL, hR1, hnorm μ, hμ_re, hμ_im,
    real_sum_sub_mean_sq hY (fun x => (f x).re),
    real_sum_sub_mean_sq hY (fun x => (f x).im)]
  ring

section WithNeZero
variable [NeZero L]

lemma deltaColumn_eq_sub (p : Pair d L) (x y : Sites d L) (k : Orb d L) :
    p.deltaColumn x y k = rowSpinor p y k - rowSpinor p x k :=
  rfl

lemma sq2_deltaColumn_comm (p : Pair d L) (x y : Sites d L) (k : Orb d L) :
    sq2 (p.deltaColumn x y k) = sq2 (p.deltaColumn y x k) := by
  simpa only [deltaColumn_eq_sub] using sq2_sub_comm (rowSpinor p y k) (rowSpinor p x k)

lemma siteNormSq_nonneg (p : Pair d L) (x : Sites d L) : 0 ≤ siteNormSq p x :=
  Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _

lemma siteNorm_nonneg (p : Pair d L) (x : Sites d L) : 0 ≤ siteNorm p x :=
  Real.sqrt_nonneg _

lemma siteNormSq_eq_diag_re (p : Pair d L) (x : Sites d L) :
    siteNormSq p x = ∑ i : Fin 2, (p.Γ (x, i) (x, i)).re :=
  p.row_identity x

lemma siteNormSq_le_one (p : Pair d L) (x : Sites d L) : siteNormSq p x ≤ 1 :=
  (siteNormSq_eq_diag_re p x).le.trans (p.row_mass x)

lemma sum_siteNormSq_eq_localTrace (p : Pair d L) (Y : Finset (Sites d L)) :
    ∑ x ∈ Y, siteNormSq p x = p.localTrace Y :=
  Finset.sum_congr rfl fun x _ => siteNormSq_eq_diag_re p x

lemma diffNormSq_nonneg (p : Pair d L) (x y : Sites d L) : 0 ≤ diffNormSq p x y :=
  Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _

lemma diffNorm_nonneg (p : Pair d L) (x y : Sites d L) : 0 ≤ diffNorm p x y :=
  Real.sqrt_nonneg _

lemma diffNormSq_self (p : Pair d L) (x : Sites d L) : diffNormSq p x x = 0 := by
  simp [diffNormSq, Pair.deltaColumn, sq2]

lemma diffNormSq_comm (p : Pair d L) (x y : Sites d L) :
    diffNormSq p x y = diffNormSq p y x :=
  Finset.sum_congr rfl fun k _ => sq2_deltaColumn_comm p y x k

lemma diffNorm_comm (p : Pair d L) (x y : Sites d L) :
    diffNorm p x y = diffNorm p y x := by
  simp only [diffNorm, diffNormSq_comm]

lemma diffNormSq_eq_sum_deltaColumn (p : Pair d L) (x y : Sites d L) :
    diffNormSq p x y = ∑ k : Orb d L, sq2 (p.deltaColumn x y k) :=
  Finset.sum_congr rfl fun k _ => sq2_deltaColumn_comm p y x k

lemma diffNormSq_triangle_two (p : Pair d L) (x y z : Sites d L) :
    diffNormSq p x z ≤ 2 * diffNormSq p x y + 2 * diffNormSq p y z := by
  unfold diffNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h : p.deltaColumn z x k = p.deltaColumn y x k + p.deltaColumn z y k := by
    funext i; simp [Pair.deltaColumn]
  rw [h]
  exact sq2_add_le_two _ _

lemma diffNormSq_chain_le (p : Pair d L) (c : ℕ → Sites d L) (N : ℕ) :
    diffNormSq p (c 0) (c N) ≤
      (N : ℝ) * ∑ r ∈ Finset.range N, diffNormSq p (c r) (c (r + 1)) := by
  have hrow : ∀ x y : Sites d L, diffNormSq p x y =
      ∑ k : Orb d L, sq2 (rowSpinor p y k - rowSpinor p x k) := by
    intro x y
    rw [diffNormSq_eq_sum_deltaColumn]
    rfl
  simp_rw [hrow]
  calc
    ∑ k : Orb d L, sq2 (rowSpinor p (c N) k - rowSpinor p (c 0) k)
      ≤ ∑ k : Orb d L, (N : ℝ) *
          ∑ r ∈ Finset.range N, sq2 (rowSpinor p (c (r + 1)) k - rowSpinor p (c r) k) :=
        Finset.sum_le_sum fun k _ => sq2_chain_le (fun r => rowSpinor p (c r) k) N
    _ = (N : ℝ) * ∑ r ∈ Finset.range N,
          ∑ k : Orb d L, sq2 (rowSpinor p (c (r + 1)) k - rowSpinor p (c r) k) := by
        rw [← Finset.mul_sum, Finset.sum_comm]

omit [NeZero L] in
lemma spinProjection_conjTranspose (Ω : Finset (Sites d L)) (χ : Sites d L → Spinor) :
    (spinProjection (d := d) Ω χ)ᴴ = spinProjection (d := d) Ω χ := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [spinProjection, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x ∈ Ω
    · simp only [hx, and_self, ↓reduceIte]
      exact congrFun (congrFun (rankOneProj_conjTranspose (χ x)) i) j
    · simp [hx]
  · have hyx : ¬ y = x := fun h => hxy h.symm
    simp [hxy, hyx]

lemma spinProjection_mul_self (Ω : Finset (Sites d L)) (χ : Sites d L → Spinor)
    (hχ : ∀ x, sq2 (χ x) = 1) :
    spinProjection (d := d) Ω χ * spinProjection (d := d) Ω χ =
      spinProjection (d := d) Ω χ := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [Matrix.mul_apply, spinProjection, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x ∈ Ω
    · rw [Finset.sum_eq_single x]
      · simp only [hx, and_self, ↓reduceIte]
        exact congrFun (congrFun (rankOneProj_mul_self (hχ x)) i) j
      · intro z _ hzx
        have hxz : ¬ x = z := fun h => hzx h.symm
        simp [hxz]
      · intro hxU; exact (hxU (Finset.mem_univ x)).elim
    · simp [hx]
  · simp only [hxy, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun (z : Sites d L) _ =>
      Finset.sum_eq_zero fun (m : Fin 2) _ => ?_
    by_cases hxz : x = z
    · subst hxz
      simp [hxy]
    · simp [hxz]

lemma one_sub_spinProjection_posSemidef (Ω : Finset (Sites d L)) (χ : Sites d L → Spinor)
    (hχ : ∀ x, sq2 (χ x) = 1) :
    ((1 : Kernel d L) - spinProjection (d := d) Ω χ).PosSemidef := by
  let P := spinProjection (d := d) Ω χ
  let Q : Kernel d L := 1 - P
  have hQ_herm : Qᴴ = Q := by
    dsimp only [Q, P]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, spinProjection_conjTranspose]
  have hQ_idem : Q * Q = Q := by
    dsimp only [Q, P]
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, spinProjection_mul_self Ω χ hχ]
    abel
  have hfac : Q = Qᴴ * Q := by rw [hQ_herm, hQ_idem]
  change Q.PosSemidef
  rw [hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self Q

/-- From `0 ≤ p.Γ ≤ spinProjection p.Ω p.χ ≤ 1`, the density matrix `p.Γ` is a contraction. -/
theorem one_sub_gamma_posSemidef (p : Pair d L) :
    ((1 : Kernel d L) - p.Γ).PosSemidef := by
  have h1 := one_sub_spinProjection_posSemidef p.Ω p.χ p.unit
  have hsum := h1.add p.cap
  unfold Pair.Γ
  convert hsum using 1
  abel

/-! ### Exact support of `p.F` and `p.Γ` on the local spin lines from `p.cap` -/

private lemma eq_zero_of_neg_mul_conjTranspose_posSemidef {A : Kernel d L}
    (hneg : (-(A * Aᴴ)).PosSemidef) : A = 0 := by
  ext idx k
  have hdiag := (Complex.nonneg_iff.mp (hneg.diag_nonneg (i := idx))).1
  have hentry : ((-(A * Aᴴ)) idx idx).re = - ∑ m : Orb d L, ‖A idx m‖ ^ 2 := by
    simp [Matrix.mul_apply, Complex.re_sum, Complex.sq_norm, Complex.normSq_apply]
  rw [hentry] at hdiag
  have hle : ‖A idx k‖ ^ 2 ≤ ∑ m : Orb d L, ‖A idx m‖ ^ 2 :=
    Finset.single_le_sum (f := fun m => ‖A idx m‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have h0 : ‖A idx k‖ = 0 := by nlinarith [norm_nonneg (A idx k)]
  exact norm_eq_zero.mp h0

/-- Exact matrix support identity `spinProjection p.Ω p.χ * p.F = p.F` deduced from `p.cap`. -/
theorem spinProjection_mul_F (p : Pair d L) :
    spinProjection (d := d) p.Ω p.χ * p.F = p.F := by
  let P := spinProjection (d := d) p.Ω p.χ
  let Q : Kernel d L := 1 - P
  have hQ_herm : Qᴴ = Q := by
    dsimp only [Q, P]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, spinProjection_conjTranspose]
  have hQP : Q * P = 0 := by
    dsimp only [Q, P]
    rw [sub_mul, one_mul, spinProjection_mul_self p.Ω p.χ p.unit, sub_self]
  have hpsd := p.cap.mul_mul_conjTranspose_same Q
  have hrew : Q * (P - p.F * p.Fᴴ) * Qᴴ = -((Q * p.F) * (Q * p.F)ᴴ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hQP, zero_mul, zero_sub,
      Matrix.conjTranspose_mul, hQ_herm]
    simp only [Matrix.mul_assoc]
  rw [hrew] at hpsd
  have hQF : Q * p.F = 0 := eq_zero_of_neg_mul_conjTranspose_posSemidef hpsd
  dsimp only [Q] at hQF
  rw [sub_mul, one_mul] at hQF
  exact (sub_eq_zero.mp hQF).symm

/-- Every row spinor of `p.F` is fixed by the site projection `p.siteP x`. -/
theorem siteP_mulVec_rowSpinor (p : Pair d L) (x : Sites d L) (k : Orb d L) :
    p.siteP x *ᵥ rowSpinor p x k = rowSpinor p x k := by
  funext i
  have hF := congrFun (congrFun (spinProjection_mul_F p) (x, i)) k
  change (p.siteP x *ᵥ rowSpinor p x k) i = p.F (x, i) k
  rw [← hF]
  simp only [Matrix.mul_apply, spinProjection, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · by_cases hx : x ∈ p.Ω
    · simp [Pair.siteP, hx, rowSpinor, Matrix.mulVec, dotProduct]
    · simp [Pair.siteP, hx, Matrix.mulVec, dotProduct]
  · intro y _ hyx
    have hxy : ¬ x = y := fun h => hyx h.symm
    simp [hxy]
  · intro hxU; exact (hxU (Finset.mem_univ x)).elim

/-- Outside `p.Ω`, every row spinor of `p.F` vanishes. -/
theorem rowSpinor_eq_zero_of_notMem (p : Pair d L) {x : Sites d L} (hx : x ∉ p.Ω)
    (k : Orb d L) : rowSpinor p x k = 0 := by
  rw [← siteP_mulVec_rowSpinor p x k]
  simp [Pair.siteP, hx]

/-- Outside `p.Ω`, all entries of `p.F` vanish. -/
theorem F_eq_zero_of_notMem (p : Pair d L) {x : Sites d L} (hx : x ∉ p.Ω)
    (i : Fin 2) (k : Orb d L) : p.F (x, i) k = 0 :=
  congrFun (rowSpinor_eq_zero_of_notMem p hx k) i

theorem gamma_eq_zero_of_notMem_left (p : Pair d L) {x : Sites d L} (hx : x ∉ p.Ω)
    (y : Sites d L) (i j : Fin 2) : p.Γ (x, i) (y, j) = 0 := by
  simp [Pair.Γ, Matrix.mul_apply, F_eq_zero_of_notMem p hx i]

theorem gamma_eq_zero_of_notMem_right (p : Pair d L) (x : Sites d L) {y : Sites d L}
    (hy : y ∉ p.Ω) (i j : Fin 2) : p.Γ (x, i) (y, j) = 0 := by
  simp [Pair.Γ, Matrix.mul_apply, F_eq_zero_of_notMem p hy j]

/-- For every site `x : Sites d L` (both inside and outside `p.Ω`), the row spinor of `p.F`
lies on the complex line spanned by `p.χ x`. -/
theorem rankOneProj_mulVec_rowSpinor (p : Pair d L) (x : Sites d L) (k : Orb d L) :
    rankOneProj (p.χ x) *ᵥ rowSpinor p x k = rowSpinor p x k := by
  by_cases hx : x ∈ p.Ω
  · simpa [Pair.siteP, hx] using siteP_mulVec_rowSpinor p x k
  · simp [rowSpinor_eq_zero_of_notMem p hx k]

/-- Every row spinor of `p.F` is fixed by `p.line x` in both dimensions `d ∈ {.d2, .d3}`. -/
theorem line_mulVec_rowSpinor (p : Pair d L) (x : Sites d L) (k : Orb d L) :
    p.line x *ᵥ rowSpinor p x k = rowSpinor p x k := by
  unfold Pair.line
  split_ifs
  · exact rankOneProj_mulVec_rowSpinor p x k
  · exact siteP_mulVec_rowSpinor p x k

/-- Explicit scalar multiple decomposition `F_k(x) = ⟨p.χ x, F_k(x)⟩ p.χ x` at every site. -/
theorem rowSpinor_eq_ip_smul (p : Pair d L) (x : Sites d L) (k : Orb d L) :
    rowSpinor p x k = (ip (p.χ x) (rowSpinor p x k)) • p.χ x := by
  conv_lhs => rw [← rankOneProj_mulVec_rowSpinor p x k]
  rw [rankOneProj_mulVec]

theorem spinProjection_mul_gamma (p : Pair d L) :
    spinProjection (d := d) p.Ω p.χ * p.Γ = p.Γ := by
  unfold Pair.Γ
  rw [← Matrix.mul_assoc, spinProjection_mul_F]

theorem gamma_mul_spinProjection (p : Pair d L) :
    p.Γ * spinProjection (d := d) p.Ω p.χ = p.Γ := by
  unfold Pair.Γ
  rw [← spinProjection_conjTranspose p.Ω p.χ, Matrix.mul_assoc,
    ← Matrix.conjTranspose_mul, spinProjection_mul_F]

/-! ### Constant-mode trace bound and finite-set variance identity from `0 ≤ p.Γ ≤ 1` -/

/-- Testing `0 ≤ 1 - p.Γ` against the constant spin-`i` indicator of `Y` bounds the squared
column sum `∑_k ‖∑_{x ∈ Y} F(x, i)_k‖² ≤ |Y|`. -/
theorem sum_norm_sq_sum_F_le_card (p : Pair d L) (Y : Finset (Sites d L)) (i : Fin 2) :
    ∑ k : Orb d L, ‖∑ x ∈ Y, p.F (x, i) k‖ ^ 2 ≤ (Y.card : ℝ) := by
  let B : Matrix Unit (Orb d L) ℂ :=
    Matrix.of fun _ z => if z.1 ∈ Y ∧ z.2 = i then 1 else 0
  have hpsd := (one_sub_gamma_posSemidef p).mul_mul_conjTranspose_same B
  have hdiag := (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := ()))).1
  have hBB : ((B * (1 : Kernel d L) * Bᴴ) () ()).re = (Y.card : ℝ) := by
    rw [Matrix.mul_one]
    simp only [B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type]
    have hsum : (∑ x : Sites d L, ∑ j : Fin 2,
        (if x ∈ Y ∧ j = i then (1 : ℂ) else 0) * star (if x ∈ Y ∧ j = i then (1 : ℂ) else 0)) =
        (Y.card : ℂ) := by
      calc
        _ = ∑ x : Sites d L, if x ∈ Y then (1 : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single i]
          · by_cases hx : x ∈ Y <;> simp [hx]
          · intro j _ hji; simp [hji]
          · intro hiU; exact (hiU (Finset.mem_univ i)).elim
        _ = (Y.card : ℂ) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum, Complex.natCast_re]
  have hBF_entry : ∀ k : Orb d L, (B * p.F) () k = ∑ x ∈ Y, p.F (x, i) k := by
    intro k
    simp only [B, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    calc
      (∑ x : Sites d L, ∑ j : Fin 2, (if x ∈ Y ∧ j = i then (1 : ℂ) else 0) * p.F (x, j) k)
        = ∑ x : Sites d L, if x ∈ Y then p.F (x, i) k else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single i]
          · by_cases hx : x ∈ Y <;> simp [hx]
          · intro j _ hji; simp [hji]
          · intro hiU; exact (hiU (Finset.mem_univ i)).elim
      _ = ∑ x ∈ Y, p.F (x, i) k := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hBΓB : ((B * p.Γ * Bᴴ) () ()).re = ∑ k : Orb d L, ‖∑ x ∈ Y, p.F (x, i) k‖ ^ 2 := by
    have hfac : B * p.Γ * Bᴴ = (B * p.F) * (B * p.F)ᴴ := by
      unfold Pair.Γ
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hfac]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, hBF_entry,
      Complex.sq_norm, Complex.normSq_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Complex.mul_re]
  have hsub : ((B * ((1 : Kernel d L) - p.Γ) * Bᴴ) () ()).re =
      ((B * (1 : Kernel d L) * Bᴴ) () ()).re - ((B * p.Γ * Bᴴ) () ()).re := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Complex.sub_re]
  rw [hsub, hBB, hBΓB] at hdiag
  linarith

/-- Summing over the two spin components bounds the total unnormalized mean spinor energy on `Y`
by `2 |Y|`. -/
theorem sum_sq2_sum_F_le_two_mul_card (p : Pair d L) (Y : Finset (Sites d L)) :
    ∑ k : Orb d L, sq2 (fun i => ∑ x ∈ Y, p.F (x, i) k) ≤ 2 * (Y.card : ℝ) := by
  unfold sq2
  rw [Finset.sum_comm]
  have h0 := sum_norm_sq_sum_F_le_card p Y 0
  have h1 := sum_norm_sq_sum_F_le_card p Y 1
  rw [Fin.sum_univ_two]
  linarith

/-- Normalized mean-spinor bound `|Y| ‖F_Y‖² ≤ 2` on every nonempty set `Y` (used in the proof
of Lemma 15.2(b)). -/
theorem card_mul_sum_sq2_boxMeanSpinor_le_two (p : Pair d L) {Y : Finset (Sites d L)}
    (hY : Y.Nonempty) :
    (Y.card : ℝ) * (∑ k : Orb d L, sq2 (boxMeanSpinor p Y k)) ≤ 2 := by
  have hpos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hY.card_pos
  have hrew : (Y.card : ℝ) * (∑ k : Orb d L, sq2 (boxMeanSpinor p Y k)) =
      (Y.card : ℝ)⁻¹ * ∑ k : Orb d L, sq2 (fun i => ∑ x ∈ Y, p.F (x, i) k) := by
    have hcard : ∀ k : Orb d L,
        sq2 (boxMeanSpinor p Y k) =
          ((Y.card : ℝ)⁻¹) ^ 2 * sq2 (fun i => ∑ x ∈ Y, p.F (x, i) k) := by
      intro k
      have hsmul : boxMeanSpinor p Y k =
          (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) • (fun i => ∑ x ∈ Y, p.F (x, i) k) := rfl
      rw [hsmul, sq2_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp_rw [hcard, ← Finset.mul_sum]
    field_simp [hpos.ne']
  rw [hrew]
  have hsum := sum_sq2_sum_F_le_two_mul_card p Y
  exact (inv_mul_le_iff₀ hpos).mpr (by linarith)

/-- Exact variance decomposition of `p.localTrace Y` into the box mean `boxMeanSpinor p Y` and
all pairwise differences on `Y`. -/
theorem localTrace_eq_boxMean_add_double_sum (p : Pair d L) {Y : Finset (Sites d L)}
    (hY : Y.Nonempty) :
    p.localTrace Y =
      (Y.card : ℝ) * (∑ k : Orb d L, sq2 (boxMeanSpinor p Y k)) +
        (1 / (2 * (Y.card : ℝ))) * ∑ z ∈ Y, ∑ z' ∈ Y, diffNormSq p z z' := by
  have hpos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hY.card_pos
  have hdouble : ∑ z ∈ Y, ∑ z' ∈ Y, diffNormSq p z z' =
      2 * (Y.card : ℝ) * p.localTrace Y -
        2 * ∑ k : Orb d L, sq2 (fun i => ∑ x ∈ Y, p.F (x, i) k) := by
    have hswap : ∑ z ∈ Y, ∑ z' ∈ Y, diffNormSq p z z' =
        ∑ k : Orb d L, ∑ z ∈ Y, ∑ z' ∈ Y, sq2 (rowSpinor p z k - rowSpinor p z' k) := by
      unfold diffNormSq
      calc
        ∑ z ∈ Y, ∑ z' ∈ Y, ∑ k : Orb d L, sq2 (p.deltaColumn z' z k)
          = ∑ z ∈ Y, ∑ k : Orb d L, ∑ z' ∈ Y, sq2 (rowSpinor p z k - rowSpinor p z' k) :=
            Finset.sum_congr rfl fun z _ => Finset.sum_comm
        _ = ∑ k : Orb d L, ∑ z ∈ Y, ∑ z' ∈ Y, sq2 (rowSpinor p z k - rowSpinor p z' k) :=
            Finset.sum_comm
    rw [hswap]
    simp_rw [sq2_double_sum_sub Y (fun z => rowSpinor p z _)]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have htr : ∑ k : Orb d L, ∑ x ∈ Y, sq2 (rowSpinor p x k) = p.localTrace Y := by
      rw [Finset.sum_comm]
      exact sum_siteNormSq_eq_localTrace p Y
    rw [htr]
    rfl
  have hmean : (Y.card : ℝ) * (∑ k : Orb d L, sq2 (boxMeanSpinor p Y k)) =
      (Y.card : ℝ)⁻¹ * ∑ k : Orb d L, sq2 (fun i => ∑ x ∈ Y, p.F (x, i) k) := by
    have hcard : ∀ k : Orb d L,
        sq2 (boxMeanSpinor p Y k) =
          ((Y.card : ℝ)⁻¹) ^ 2 * sq2 (fun i => ∑ x ∈ Y, p.F (x, i) k) := by
      intro k
      have hsmul : boxMeanSpinor p Y k =
          (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) • (fun i => ∑ x ∈ Y, p.F (x, i) k) := rfl
      rw [hsmul, sq2_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp_rw [hcard, ← Finset.mul_sum]
    field_simp [hpos.ne']
  rw [hmean, hdouble]
  field_simp [hpos.ne']
  ring

/-- Exact variance identity `(2 |Y|)⁻¹ ∑_{z, z' ∈ Y} ‖F(z) - F(z')‖² = ∑_{z ∈ Y} ‖F(z) - F_Y‖²`
from the proof of Lemma 15.2(b). -/
theorem sum_sq2_sub_boxMeanSpinor_eq_double_sum (p : Pair d L) {Y : Finset (Sites d L)}
    (hY : Y.Nonempty) :
    ∑ z ∈ Y, ∑ k : Orb d L, sq2 (rowSpinor p z k - boxMeanSpinor p Y k) =
      (1 / (2 * (Y.card : ℝ))) * ∑ z ∈ Y, ∑ z' ∈ Y, diffNormSq p z z' := by
  have htwo : ∀ v : Spinor, sq2 v = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := fun v => by
    simp [sq2, Fin.sum_univ_two]
  have hcol : ∀ k : Orb d L,
      ∑ z ∈ Y, sq2 (rowSpinor p z k - boxMeanSpinor p Y k) =
        (∑ z ∈ Y, sq2 (rowSpinor p z k)) - (Y.card : ℝ) * sq2 (boxMeanSpinor p Y k) := by
    intro k
    simp_rw [htwo, Pi.sub_apply, Finset.sum_add_distrib]
    have h0 := complex_sum_sub_mean_sq hY (fun z => p.F (z, 0) k)
    have h1 := complex_sum_sub_mean_sq hY (fun z => p.F (z, 1) k)
    dsimp only [rowSpinor, boxMeanSpinor]
    linarith
  rw [Finset.sum_comm]
  simp_rw [hcol]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have htr : ∑ z ∈ Y, ∑ k : Orb d L, sq2 (rowSpinor p z k) = p.localTrace Y :=
    sum_siteNormSq_eq_localTrace p Y
  rw [htr, localTrace_eq_boxMean_add_double_sum p hY]
  ring

/-- Mean-plus-variance decomposition `Tr(1_Y Γ) = |Y| ‖F_Y‖² + ∑_{z ∈ Y} ‖F(z) - F_Y‖²`. -/
theorem localTrace_eq_boxMean_add_variance (p : Pair d L) {Y : Finset (Sites d L)}
    (hY : Y.Nonempty) :
    p.localTrace Y =
      (Y.card : ℝ) * (∑ k : Orb d L, sq2 (boxMeanSpinor p Y k)) +
        ∑ z ∈ Y, ∑ k : Orb d L, sq2 (rowSpinor p z k - boxMeanSpinor p Y k) := by
  rw [sum_sq2_sub_boxMeanSpinor_eq_double_sum p hY]
  exact localTrace_eq_boxMean_add_double_sum p hY

/-- Universal finite-set trace-variance bound `Tr(1_Y Γ) ≤ 2 + (2 |Y|)⁻¹ ∑_{z, z' ∈ Y} ‖F(z) - F(z')‖²`
holding on every nonempty subset `Y ⊆ Sites d L`. -/
theorem localTrace_le_two_add_double_sum (p : Pair d L) {Y : Finset (Sites d L)}
    (hY : Y.Nonempty) :
    p.localTrace Y ≤
      2 + (1 / (2 * (Y.card : ℝ))) * ∑ z ∈ Y, ∑ z' ∈ Y, diffNormSq p z z' := by
  rw [localTrace_eq_boxMean_add_double_sum p hY]
  linarith [card_mul_sum_sq2_boxMeanSpinor_le_two p hY]

/-! ### Lemma 15.2(c): Bloch-direction difference vs. spinor difference -/

/-- Orthogonal-complement norm identity for two unit spinors:
`‖(1 - |χ₂⟩⟨χ₂|) χ₁‖² = |n(χ₁) - n(χ₂)|² / 4`. -/
lemma sq2_sub_rankOneProj_unit {χ₁ χ₂ : Spinor} (h₁ : sq2 χ₁ = 1) (h₂ : sq2 χ₂ = 1) :
    sq2 (χ₁ - rankOneProj χ₂ *ᵥ χ₁) = (1 / 4 : ℝ) * blochDistSq χ₁ χ₂ := by
  have hproj : sq2 (χ₁ - rankOneProj χ₂ *ᵥ χ₁) = sq2 χ₁ - sq2 (rankOneProj χ₂ *ᵥ χ₁) :=
    HubbardPlane.sq2_sub_proj (rankOneProj_isProj h₂) χ₁
  have hn₂ : ∑ a : Fin 3, (blochVec χ₂ a) ^ 2 = 1 := by
    rw [blochVec_norm_sq, h₂, one_pow]
  have hpar : sq2 (rankOneProj χ₂ *ᵥ χ₁) = 1 - (1 / 4 : ℝ) * blochDistSq χ₁ χ₂ := by
    rw [rankOneProj_eq_blochProj h₂, sq2_blochProj_mulVec_unit hn₂ h₁, blochDistSq_comm]
    rfl
  linarith [hproj, hpar, h₁]

/-- Spinor-level squared Lemma 15.2(c): if `u` lies on `rankOneProj χ₁` and `v` lies on
`rankOneProj χ₂` for unit spinors `χ₁, χ₂`, then `|n(χ₁) - n(χ₂)|² ‖u‖² ≤ 4 ‖u - v‖²`. -/
theorem blochDistSq_mul_sq2_le {χ₁ χ₂ u v : Spinor}
    (h₁ : sq2 χ₁ = 1) (h₂ : sq2 χ₂ = 1)
    (hu : rankOneProj χ₁ *ᵥ u = u) (hv : rankOneProj χ₂ *ᵥ v = v) :
    blochDistSq χ₁ χ₂ * sq2 u ≤ 4 * sq2 (u - v) := by
  let P₂ := rankOneProj χ₂
  have hP₂ : IsProj P₂ := rankOneProj_isProj h₂
  have hpyth : sq2 ((u - v) - P₂ *ᵥ (u - v)) = sq2 (u - v) - sq2 (P₂ *ᵥ (u - v)) :=
    HubbardPlane.sq2_sub_proj hP₂ (u - v)
  have hperp_le : sq2 ((u - v) - P₂ *ᵥ (u - v)) ≤ sq2 (u - v) := by
    linarith [HubbardTexture.sq2_nonneg (P₂ *ᵥ (u - v))]
  have hv_cancel : (u - v) - P₂ *ᵥ (u - v) = u - P₂ *ᵥ u := by
    rw [Matrix.mulVec_sub, hv]
    abel
  rw [hv_cancel] at hperp_le
  have hu_smul : u = (ip χ₁ u) • χ₁ := by
    conv_lhs => rw [← hu]
    rw [rankOneProj_mulVec]
  have hperp_u : sq2 (u - P₂ *ᵥ u) = (1 / 4 : ℝ) * blochDistSq χ₁ χ₂ * sq2 u := by
    conv_lhs => rw [hu_smul]
    rw [Matrix.mulVec_smul, ← smul_sub, sq2_smul, sq2_sub_rankOneProj_unit h₁ h₂]
    have hnorm_u : sq2 u = ‖ip χ₁ u‖ ^ 2 := by
      conv_lhs => rw [hu_smul]
      rw [sq2_smul, h₁, mul_one]
    rw [hnorm_u]
    ring
  linarith

/-- Spinor-level Lemma 15.2(c): `|n(χ₁) - n(χ₂)| ‖u‖ ≤ 2 ‖u - v‖` for `u, v` supported on the
lines of unit spinors `χ₁, χ₂`. -/
theorem blochDist_mul_sqrt_sq2_le {χ₁ χ₂ u v : Spinor}
    (h₁ : sq2 χ₁ = 1) (h₂ : sq2 χ₂ = 1)
    (hu : rankOneProj χ₁ *ᵥ u = u) (hv : rankOneProj χ₂ *ᵥ v = v) :
    blochDist χ₁ χ₂ * Real.sqrt (sq2 u) ≤ 2 * Real.sqrt (sq2 (u - v)) := by
  have hsq := blochDistSq_mul_sq2_le h₁ h₂ hu hv
  have h1 := blochDistSq_nonneg χ₁ χ₂
  rw [blochDist, ← Real.sqrt_mul h1, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2)]
  refine Real.sqrt_le_sqrt ?_
  linarith

/-- Columnwise squared Lemma 15.2(c) for `p : Pair d L`, valid for all `x, y : Sites d L`
(using `rankOneProj_mulVec_rowSpinor` from `p.cap`). -/
theorem lemma_15_2_c_column_sq (p : Pair d L) (x y : Sites d L) (k : Orb d L) :
    blochDistSq (p.χ x) (p.χ y) * sq2 (rowSpinor p x k) ≤
      4 * sq2 (p.deltaColumn y x k) :=
  blochDistSq_mul_sq2_le (p.unit x) (p.unit y)
    (rankOneProj_mulVec_rowSpinor p x k) (rankOneProj_mulVec_rowSpinor p y k)

/-- **Lemma 15.2(c), squared form**: `|n(x) - n(y)|² ‖F(x)‖² ≤ 4 ‖F(x) - F(y)‖²`
for all `x, y : Sites d L`. -/
theorem lemma_15_2_c_sq (p : Pair d L) (x y : Sites d L) :
    blochDistSq (p.χ x) (p.χ y) * siteNormSq p x ≤ 4 * diffNormSq p x y := by
  unfold siteNormSq diffNormSq
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => lemma_15_2_c_column_sq p x y k

/-- **Lemma 15.2(c), expanded squared form** directly in terms of `blochVec`, `p.F`, and
`p.deltaColumn x y`. -/
theorem lemma_15_2_c_sq_expanded (p : Pair d L) (x y : Sites d L) :
    (∑ a : Fin 3, (blochVec (p.χ x) a - blochVec (p.χ y) a) ^ 2) *
        (∑ k : Orb d L, sq2 (fun i => p.F (x, i) k)) ≤
      4 * ∑ k : Orb d L, sq2 (p.deltaColumn x y k) := by
  rw [← diffNormSq_eq_sum_deltaColumn]
  exact lemma_15_2_c_sq p x y

/-- **Lemma 15.2(c)**: `|n(x) - n(y)| ‖F(x)‖ ≤ 2 ‖F(x) - F(y)‖` for all `x, y : Sites d L`. -/
theorem lemma_15_2_c (p : Pair d L) (x y : Sites d L) :
    blochDist (p.χ x) (p.χ y) * siteNorm p x ≤ 2 * diffNorm p x y := by
  have hsq := lemma_15_2_c_sq p x y
  rw [blochDist, siteNorm, diffNorm, ← Real.sqrt_mul (blochDistSq_nonneg _ _),
    ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2)]
  refine Real.sqrt_le_sqrt ?_
  linarith

/-- Three-site consequence of Lemma 15.2(c) used in Section 15.2:
`|n(z) - n(z')|² ‖F(y)‖² ≤ 8 ‖F(z) - F(y)‖² + 8 ‖F(z') - F(y)‖²` for all `y, z, z'`. -/
theorem lemma_15_2_c_three_sq (p : Pair d L) (y z z' : Sites d L) :
    blochDistSq (p.χ z) (p.χ z') * siteNormSq p y ≤
      8 * diffNormSq p z y + 8 * diffNormSq p z' y := by
  have htri := mul_le_mul_of_nonneg_right
    (blochDistSq_triangle_two (p.χ z) (p.χ y) (p.χ z')) (siteNormSq_nonneg p y)
  have h1 := lemma_15_2_c_sq p y z
  have h2 := lemma_15_2_c_sq p y z'
  rw [blochDistSq_comm (p.χ y) (p.χ z), diffNormSq_comm p y z] at h1
  rw [diffNormSq_comm p y z'] at h2
  linarith

end WithNeZero
end SpinSupport

/-! ## Section 2: Individual dyadic blocks, `Pair.shifted`, and `Pair.q` -/

section DyadicBlocks
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Uniform average `S⁻¹ ∑_{t ∈ [S, 2S)} φ(t)` over the single dyadic block `[S, 2S)`. -/
def dyadicBlockAvg (S : ℕ) (φ : ℕ → ℝ) : ℝ :=
  1 / (S : ℝ) * ∑ t ∈ Finset.Ico S (2 * S), φ t

/-- Unprojected shifted-difference energy on `Y` averaged uniformly over the single dyadic
block `[S, 2S)` beginning at `S`. -/
def qStart (p : Pair d L) (S : ℕ) (R : ℝ) (Y : Region d L) : ℝ :=
  ∑ a : Fin d.toNat, dyadicBlockAvg S (p.shifted Y R (fun _ _ => sq2) a)

/-- Unprojected shifted-difference energy `q^{(m)}_Y` on the `m`-th dyadic block
`[2^m W.s, 2^{m+1} W.s)` of window `W`. -/
def qBlock (p : Pair d L) (W : Window) (m : ℕ) (R : ℝ) (Y : Region d L) : ℝ :=
  qStart p (2 ^ m * W.s) R Y

lemma dyadicBlockAvg_nonneg {S : ℕ} {φ : ℕ → ℝ} (h : ∀ t ∈ Finset.Ico S (2 * S), 0 ≤ φ t) :
    0 ≤ dyadicBlockAvg S φ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg h)

lemma dyadicBlockAvg_mono {S : ℕ} {φ ψ : ℕ → ℝ}
    (h : ∀ t ∈ Finset.Ico S (2 * S), φ t ≤ ψ t) :
    dyadicBlockAvg S φ ≤ dyadicBlockAvg S ψ :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

lemma scaleAvg_eq_mean_dyadicBlockAvg (n₀ s₀ : ℕ) (φ : ℕ → ℝ) :
    HubbardFerro.scaleAvg n₀ s₀ φ =
      1 / (n₀ : ℝ) * ∑ m ∈ Finset.range n₀, dyadicBlockAvg (2 ^ m * s₀) φ := by
  unfold HubbardFerro.scaleAvg dyadicBlockAvg
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 : 2 ^ (m + 1) * s₀ = 2 * (2 ^ m * s₀) := by rw [pow_succ']; ring
  have h2 : ((2 ^ m * s₀ : ℕ) : ℝ) = (2 : ℝ) ^ m * (s₀ : ℝ) := by push_cast; rfl
  rw [h1, h2]

/-- `p.q W R Y` is the arithmetic mean of its `W.n` individual dyadic-block forms `qBlock`. -/
theorem q_eq_mean_qBlock (p : Pair d L) (W : Window) (R : ℝ) (Y : Region d L) :
    p.q W R Y = 1 / (W.n : ℝ) * ∑ m ∈ Finset.range W.n, qBlock p W m R Y := by
  unfold Pair.q qBlock qStart
  simp_rw [scaleAvg_eq_mean_dyadicBlockAvg]
  rw [← Finset.mul_sum, Finset.sum_comm]

lemma shifted_sq2_nonneg (p : Pair d L) (Y : Region d L) (R : ℝ)
    (a : Fin d.toNat) (t : ℕ) :
    0 ≤ p.shifted Y R (fun _ _ => sq2) a t := by
  unfold Pair.shifted
  refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => ?_)
  dsimp only
  split
  · exact Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
  · exact le_rfl

lemma qStart_nonneg (p : Pair d L) (S : ℕ) (R : ℝ) (Y : Region d L) :
    0 ≤ qStart p S R Y :=
  Finset.sum_nonneg fun a _ =>
    dyadicBlockAvg_nonneg fun t _ => shifted_sq2_nonneg p Y R a t

lemma qBlock_nonneg (p : Pair d L) (W : Window) (m : ℕ) (R : ℝ) (Y : Region d L) :
    0 ≤ qBlock p W m R Y :=
  qStart_nonneg p _ R Y

lemma q_nonneg (p : Pair d L) (W : Window) (R : ℝ) (Y : Region d L) :
    0 ≤ p.q W R Y := by
  rw [q_eq_mean_qBlock]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => qBlock_nonneg p W m R Y)

/-- At least one dyadic block `m ∈ [0, W.n)` has block energy `qBlock p W m R Y ≤ p.q W R Y`. -/
theorem exists_qBlock_le_q (p : Pair d L) (W : Window) (R : ℝ) (Y : Region d L) :
    ∃ m ∈ Finset.range W.n, qBlock p W m R Y ≤ p.q W R Y := by
  have hne : (Finset.range W.n).Nonempty := ⟨0, Finset.mem_range.mpr W.blocks⟩
  obtain ⟨m₀, hm₀, hmin⟩ :=
    Finset.exists_min_image (Finset.range W.n) (fun m => qBlock p W m R Y) hne
  refine ⟨m₀, hm₀, ?_⟩
  have hn_pos : (0 : ℝ) < (W.n : ℝ) := by exact_mod_cast W.blocks
  have hsum : (W.n : ℝ) * qBlock p W m₀ R Y ≤
      ∑ m ∈ Finset.range W.n, qBlock p W m R Y := by
    calc
      (W.n : ℝ) * qBlock p W m₀ R Y
        = ∑ _m ∈ Finset.range W.n, qBlock p W m₀ R Y := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.range W.n, qBlock p W m R Y :=
          Finset.sum_le_sum fun m hm => hmin m hm
  rw [q_eq_mean_qBlock, one_div, inv_mul_eq_div, le_div_iff₀' hn_pos]
  exact hsum

/-- Every individual dyadic block in `W` is bounded by `W.n * p.q W R Y`. -/
theorem qBlock_le_mul_q (p : Pair d L) (W : Window) {m : ℕ} (hm : m ∈ Finset.range W.n)
    (R : ℝ) (Y : Region d L) :
    qBlock p W m R Y ≤ (W.n : ℝ) * p.q W R Y := by
  have hn_ne : W.n ≠ 0 := by have := Finset.mem_range.mp hm; omega
  have hn0 : (W.n : ℝ) ≠ 0 := by exact_mod_cast hn_ne
  rw [q_eq_mean_qBlock, ← mul_assoc, mul_one_div_cancel hn0, one_mul]
  exact Finset.single_le_sum (fun i _ => qBlock_nonneg p W i R Y) hm

/-- Monotonicity of `p.shifted` with respect to region inclusion `Y₁ ⊆ Y₂`. -/
lemma shifted_sq2_mono (p : Pair d L) {Y₁ Y₂ : Region d L} (hY : Y₁ ⊆ Y₂)
    (R : ℝ) (a : Fin d.toNat) (t : ℕ) :
    p.shifted Y₁ R (fun _ _ => sq2) a t ≤ p.shifted Y₂ R (fun _ _ => sq2) a t := by
  unfold Pair.shifted
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h1 : (∑ x ∈ Y₁,
      if x + Pi.single a (t : ZMod L) ∈ Y₁ then
        ∑ k, sq2 (p.deltaColumn x (x + Pi.single a (t : ZMod L)) k)
      else 0) ≤
      ∑ x ∈ Y₁,
      if x + Pi.single a (t : ZMod L) ∈ Y₂ then
        ∑ k, sq2 (p.deltaColumn x (x + Pi.single a (t : ZMod L)) k)
      else 0 := by
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x + Pi.single a (t : ZMod L) ∈ Y₁
    · simp [hx, hY hx]
    · simp only [hx, ↓reduceIte]
      split
      · exact Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
      · exact le_rfl
  refine h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hY fun x _ _ => ?_)
  split
  · exact Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
  · exact le_rfl

lemma qStart_mono (p : Pair d L) (S : ℕ) (R : ℝ) {Y₁ Y₂ : Region d L} (hY : Y₁ ⊆ Y₂) :
    qStart p S R Y₁ ≤ qStart p S R Y₂ :=
  Finset.sum_le_sum fun a _ =>
    dyadicBlockAvg_mono fun t _ => shifted_sq2_mono p hY R a t

lemma qBlock_mono (p : Pair d L) (W : Window) (m : ℕ) (R : ℝ)
    {Y₁ Y₂ : Region d L} (hY : Y₁ ⊆ Y₂) :
    qBlock p W m R Y₁ ≤ qBlock p W m R Y₂ :=
  qStart_mono p _ R hY

lemma q_mono (p : Pair d L) (W : Window) (R : ℝ) {Y₁ Y₂ : Region d L} (hY : Y₁ ⊆ Y₂) :
    p.q W R Y₁ ≤ p.q W R Y₂ := by
  rw [q_eq_mean_qBlock, q_eq_mean_qBlock]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun m _ => qBlock_mono p W m R hY) (by positivity)

/-- Superadditivity of `p.shifted` across pairwise disjoint subregions of `Y`. -/
theorem sum_shifted_sq2_le {α : Type*} (p : Pair d L)
    (𝒜 : Finset α) (f : α → Region d L) (Y : Region d L)
    (hd : (𝒜 : Set α).PairwiseDisjoint f) (hsub : ∀ i ∈ 𝒜, f i ⊆ Y)
    (R : ℝ) (a : Fin d.toNat) (t : ℕ) :
    ∑ i ∈ 𝒜, p.shifted (f i) R (fun _ _ => sq2) a t ≤
      p.shifted Y R (fun _ _ => sq2) a t := by
  unfold Pair.shifted
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  let g : Sites d L → ℝ := fun x =>
    if x + Pi.single a (t : ZMod L) ∈ Y then
      ∑ k, sq2 (p.deltaColumn x (x + Pi.single a (t : ZMod L)) k)
    else 0
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x => by
    dsimp only [g]
    split
    · exact Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
    · exact le_rfl
  calc
    (∑ i ∈ 𝒜, ∑ x ∈ f i,
        if x + Pi.single a (t : ZMod L) ∈ f i then
          ∑ k, sq2 (p.deltaColumn x (x + Pi.single a (t : ZMod L)) k)
        else 0)
      ≤ ∑ i ∈ 𝒜, ∑ x ∈ f i, g x := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun x _ => ?_
        by_cases hy : x + Pi.single a (t : ZMod L) ∈ f i
        · simp [g, hy, hsub i hi hy]
        · simp only [hy, ↓reduceIte]
          exact hg_nonneg x
    _ = ∑ x ∈ 𝒜.biUnion f, g x := (Finset.sum_biUnion hd).symm
    _ ≤ ∑ x ∈ Y, g x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hsub)
          (fun x _ _ => hg_nonneg x)

theorem sum_qStart_le {α : Type*} (p : Pair d L)
    (𝒜 : Finset α) (f : α → Region d L) (Y : Region d L)
    (hd : (𝒜 : Set α).PairwiseDisjoint f) (hsub : ∀ i ∈ 𝒜, f i ⊆ Y)
    (S : ℕ) (R : ℝ) :
    ∑ i ∈ 𝒜, qStart p S R (f i) ≤ qStart p S R Y := by
  unfold qStart dyadicBlockAvg
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun t _ => sum_shifted_sq2_le p 𝒜 f Y hd hsub R a t) (by positivity)

theorem sum_qBlock_le {α : Type*} (p : Pair d L)
    (𝒜 : Finset α) (f : α → Region d L) (Y : Region d L)
    (hd : (𝒜 : Set α).PairwiseDisjoint f) (hsub : ∀ i ∈ 𝒜, f i ⊆ Y)
    (W : Window) (m : ℕ) (R : ℝ) :
    ∑ i ∈ 𝒜, qBlock p W m R (f i) ≤ qBlock p W m R Y :=
  sum_qStart_le p 𝒜 f Y hd hsub _ R

theorem sum_q_le {α : Type*} (p : Pair d L)
    (𝒜 : Finset α) (f : α → Region d L) (Y : Region d L)
    (hd : (𝒜 : Set α).PairwiseDisjoint f) (hsub : ∀ i ∈ 𝒜, f i ⊆ Y)
    (W : Window) (R : ℝ) :
    ∑ i ∈ 𝒜, p.q W R (f i) ≤ p.q W R Y := by
  simp_rw [q_eq_mean_qBlock]
  rw [← Finset.mul_sum, Finset.sum_comm]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun m _ => sum_qBlock_le p 𝒜 f Y hd hsub W m R) (by positivity)

end DyadicBlocks

/-! ## Section 3: Periodic metric `torusMaxDist`, `windowCoord`, and `thicken` helpers -/

section TorusMetric
variable {d : Dim} {L : ℕ} [NeZero L]

private lemma min_val_neg_eq (v : ZMod L) :
    min (-v).val (L - (-v).val) = min v.val (L - v.val) := by
  by_cases hv : v = 0
  · simp [hv]
  · let _ : NeZero v := ⟨hv⟩
    rw [ZMod.val_neg_of_ne_zero]
    have hlt := ZMod.val_lt v
    omega

private lemma min_val_add_le_sum (u v : ZMod L) :
    min (u + v).val (L - (u + v).val) ≤ u.val + v.val := by
  rw [ZMod.val_add]
  exact (min_le_left _ _).trans (Nat.mod_le _ _)

private lemma min_val_sub_le_sum (u w : ZMod L) :
    min (u - w).val (L - (u - w).val) ≤ u.val + w.val := by
  rcases le_total w.val u.val with hwu | huw
  · have hcast : ((u.val - w.val : ℕ) : ZMod L) = u - w := by
      rw [Nat.cast_sub hwu, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hlt : u.val - w.val < L := by have := ZMod.val_lt u; omega
    have hval : (u - w).val = u.val - w.val := by
      rw [← hcast, ZMod.val_natCast_of_lt hlt]
    exact (min_le_left _ _).trans (by omega)
  · rw [show u - w = -(w - u) by ring, min_val_neg_eq]
    have hcast : ((w.val - u.val : ℕ) : ZMod L) = w - u := by
      rw [Nat.cast_sub huw, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hlt : w.val - u.val < L := by have := ZMod.val_lt w; omega
    have hval : (w - u).val = w.val - u.val := by
      rw [← hcast, ZMod.val_natCast_of_lt hlt]
    exact (min_le_left _ _).trans (by omega)

private lemma coord_dist_triangle (a b c : ZMod L) :
    min (a - c).val (L - (a - c).val) ≤
      min (a - b).val (L - (a - b).val) + min (b - c).val (L - (b - c).val) := by
  set u := a - b
  set v := b - c
  have hsum : a - c = u + v := by unfold u v; ring
  rw [hsum]
  by_cases hu : u.val ≤ L - u.val
  · rw [Nat.min_eq_left hu]
    by_cases hv : v.val ≤ L - v.val
    · rw [Nat.min_eq_left hv]
      exact min_val_add_le_sum u v
    · rw [Nat.min_eq_right (le_of_not_ge hv)]
      have hv0 : v ≠ 0 := by intro h; simp [h] at hv
      let _ : NeZero v := ⟨hv0⟩
      rw [← ZMod.val_neg_of_ne_zero v, show u + v = u - (-v) by ring]
      exact min_val_sub_le_sum u (-v)
  · rw [Nat.min_eq_right (le_of_not_ge hu)]
    have hu0 : u ≠ 0 := by intro h; simp [h] at hu
    let _ : NeZero u := ⟨hu0⟩
    by_cases hv : v.val ≤ L - v.val
    · rw [Nat.min_eq_left hv, ← ZMod.val_neg_of_ne_zero u,
        show u + v = v - (-u) by ring, add_comm]
      exact min_val_sub_le_sum v (-u)
    · rw [Nat.min_eq_right (le_of_not_ge hv)]
      have hv0 : v ≠ 0 := by intro h; simp [h] at hv
      let _ : NeZero v := ⟨hv0⟩
      rw [← ZMod.val_neg_of_ne_zero u, ← ZMod.val_neg_of_ne_zero v,
        show u + v = -((-u) + (-v)) by ring, min_val_neg_eq]
      exact min_val_add_le_sum (-u) (-v)

omit [NeZero L] in
lemma torusMaxDist_self_eq (x : Sites d L) : torusMaxDist x x = 0 := by
  simp [torusMaxDist]

lemma torusMaxDist_comm_eq (x y : Sites d L) : torusMaxDist x y = torusMaxDist y x := by
  unfold torusMaxDist
  refine Finset.sup_congr rfl fun j _ => ?_
  rw [show y j - x j = -(x j - y j) by ring, min_val_neg_eq]

lemma torusMaxDist_triangle_le (x y z : Sites d L) :
    torusMaxDist x z ≤ torusMaxDist x y + torusMaxDist y z := by
  unfold torusMaxDist
  refine Finset.sup_le fun j _ => (coord_dist_triangle (x j) (y j) (z j)).trans ?_
  exact Nat.add_le_add
    (Finset.le_sup (f := fun i => min (x i - y i).val (L - (x i - y i).val)) (Finset.mem_univ j))
    (Finset.le_sup (f := fun i => min (y i - z i).val (L - (y i - z i).val)) (Finset.mem_univ j))

omit [NeZero L] in
lemma torusMaxDist_add_right_eq (x y s : Sites d L) :
    torusMaxDist (x + s) (y + s) = torusMaxDist x y := by
  simp only [torusMaxDist, Pi.add_apply, add_sub_add_right_eq_sub]

omit [NeZero L] in
lemma torusMaxDist_add_self_left (x v : Sites d L) :
    torusMaxDist (x + v) x = torusMaxDist v 0 := by
  simp only [torusMaxDist, Pi.add_apply, Pi.zero_apply, add_sub_cancel_left, sub_zero]

omit [NeZero L] in
lemma torusMaxDist_single_nat_le (x : Sites d L) (a : Fin d.toNat) (t : ℕ) :
    torusMaxDist (x + Pi.single a (t : ZMod L)) x ≤ t := by
  unfold torusMaxDist
  refine Finset.sup_le fun j _ => ?_
  by_cases hja : j = a
  · subst hja
    simp only [Pi.add_apply, Pi.single_eq_same, add_sub_cancel_left]
    refine (min_le_left _ _).trans ?_
    rw [ZMod.val_natCast]
    exact Nat.mod_le t L
  · simp [Pi.add_apply, Pi.single_eq_of_ne hja]

lemma torusMaxDist_sub_single_nat_le (x : Sites d L) (a : Fin d.toNat) (t : ℕ) :
    torusMaxDist (x - Pi.single a (t : ZMod L)) x ≤ t := by
  have h := torusMaxDist_single_nat_le (x - Pi.single a (t : ZMod L)) a t
  rw [sub_add_cancel, torusMaxDist_comm_eq] at h
  exact h

lemma coordDist_intCast_le (w : ℤ) :
    min ((w : ZMod L)).val (L - ((w : ZMod L)).val) ≤ w.natAbs := by
  rcases Int.natAbs_eq w with hpos | hneg
  · conv_lhs => rw [hpos]
    rw [Int.cast_natCast]
    exact (min_le_left _ _).trans (ZMod.val_natCast L w.natAbs ▸ Nat.mod_le _ _)
  · conv_lhs => rw [hneg]
    rw [Int.cast_neg, Int.cast_natCast, min_val_neg_eq]
    exact (min_le_left _ _).trans (ZMod.val_natCast L w.natAbs ▸ Nat.mod_le _ _)

lemma windowCoord_cast_zmod (a : ZMod L) : (windowCoord a : ZMod L) = a := by
  unfold windowCoord
  split_ifs <;> simp

lemma natAbs_windowCoord_eq (a : ZMod L) :
    (windowCoord a).natAbs = min a.val (L - a.val) := by
  unfold windowCoord
  have hlt := ZMod.val_lt a
  split_ifs with h
  · rw [Int.natAbs_natCast, Nat.min_eq_left (by omega)]
  · have hsub : (a.val : ℤ) - (L : ℤ) = -((L - a.val : ℕ) : ℤ) := by omega
    rw [hsub, Int.natAbs_neg, Int.natAbs_natCast, Nat.min_eq_right (by omega)]

lemma natAbs_windowCoord_le_torusMaxDist (v : Sites d L) (j : Fin d.toNat) :
    (windowCoord (v j)).natAbs ≤ torusMaxDist v 0 := by
  rw [natAbs_windowCoord_eq]
  unfold torusMaxDist
  have hle := Finset.le_sup
    (f := fun i : Fin d.toNat => min (v i - (0 : Sites d L) i).val
      (L - (v i - (0 : Sites d L) i).val)) (Finset.mem_univ j)
  simpa only [Pi.zero_apply, sub_zero] using hle

lemma subset_thicken_self {r : ℝ} (hr : 0 ≤ r) (Y : Region d L) :
    Y ⊆ thicken d r Y := by
  intro x hx
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ x, x, hx, by simpa [torusMaxDist_self_eq] using hr⟩

lemma thicken_mono_radius {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (Y : Region d L) :
    thicken d r₁ Y ⊆ thicken d r₂ Y := by
  intro x hx
  obtain ⟨_, y, hy, hdist⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, y, hy, hdist.trans hr⟩

lemma thicken_mono_set (r : ℝ) {Y₁ Y₂ : Region d L} (hY : Y₁ ⊆ Y₂) :
    thicken d r Y₁ ⊆ thicken d r Y₂ := by
  intro x hx
  obtain ⟨_, y, hy, hdist⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, y, hY hy, hdist⟩

lemma thicken_thicken_subset (r₁ r₂ : ℝ) (Y : Region d L) :
    thicken d r₁ (thicken d r₂ Y) ⊆ thicken d (r₁ + r₂) Y := by
  intro x hx
  obtain ⟨_, w, hw, hxw⟩ := Finset.mem_filter.mp hx
  obtain ⟨_, y, hy, hwy⟩ := Finset.mem_filter.mp hw
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, y, hy, ?_⟩
  have htri : (torusMaxDist x y : ℝ) ≤ (torusMaxDist x w : ℝ) + (torusMaxDist w y : ℝ) := by
    exact_mod_cast torusMaxDist_triangle_le x w y
  linarith

end TorusMetric

/-! ## Section 4: Lemma 15.2(a) — General shift bound on a single dyadic block -/

section ShiftBoundPartA
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Abstract shifted sum `(R / t)² ∑_{x ∈ Y, x + t e_a ∈ Y} D(x, x + t e_a)`, used to prevent
kernel unfolding of `Pair` and `Orb` during finite-sum algebra. -/
def abstractShifted (D : Sites d L → Sites d L → ℝ) (Y : Region d L) (R : ℝ)
    (a : Fin d.toNat) (t : ℕ) : ℝ :=
  (R / (t : ℝ)) ^ 2 * ∑ x ∈ Y,
    let y := x + Pi.single a (t : ZMod L)
    if y ∈ Y then D x y else 0

lemma abstractShifted_eq_shifted (p : Pair d L) (Y : Region d L) (R : ℝ)
    (a : Fin d.toNat) (t : ℕ) :
    abstractShifted (diffNormSq p) Y R a t = p.shifted Y R (fun _ _ => sq2) a t := by
  unfold abstractShifted Pair.shifted
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  split
  · exact diffNormSq_eq_sum_deltaColumn p x _
  · rfl

omit [NeZero L] in
lemma abstractShifted_nonneg {D : Sites d L → Sites d L → ℝ}
    (hD_nn : ∀ x y, 0 ≤ D x y) (Y : Region d L) (R : ℝ) (a : Fin d.toNat) (t : ℕ) :
    0 ≤ abstractShifted D Y R a t := by
  unfold abstractShifted
  refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => ?_)
  dsimp only
  split
  · exact hD_nn _ _
  · exact le_rfl

omit [NeZero L] in
lemma abstractShifted_mono {D : Sites d L → Sites d L → ℝ}
    (hD_nn : ∀ x y, 0 ≤ D x y) {Y₁ Y₂ : Region d L} (hY : Y₁ ⊆ Y₂)
    (R : ℝ) (a : Fin d.toNat) (t : ℕ) :
    abstractShifted D Y₁ R a t ≤ abstractShifted D Y₂ R a t := by
  unfold abstractShifted
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h1 : (∑ x ∈ Y₁, if x + Pi.single a (t : ZMod L) ∈ Y₁ then
        D x (x + Pi.single a (t : ZMod L)) else 0) ≤
      ∑ x ∈ Y₁, if x + Pi.single a (t : ZMod L) ∈ Y₂ then
        D x (x + Pi.single a (t : ZMod L)) else 0 := by
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x + Pi.single a (t : ZMod L) ∈ Y₁
    · simp [hx, hY hx]
    · simp only [hx, ↓reduceIte]
      split <;> [exact hD_nn _ _; exact le_rfl]
  refine h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hY fun x _ _ => ?_)
  split <;> [exact hD_nn _ _; exact le_rfl]

omit [NeZero L] in
private lemma abstract_sum_mul_R_sq_le_shifted {D : Sites d L → Sites d L → ℝ}
    (hD_nn : ∀ x y, 0 ≤ D x y) {Z Z' : Region d L} (hsub : Z ⊆ Z')
    (a : Fin d.toNat) {S t : ℕ} (ht : t ∈ Finset.Ico S (2 * S))
    (hy : ∀ x ∈ Z, x + Pi.single a (t : ZMod L) ∈ Z') (R : ℝ) :
    R ^ 2 * (∑ x ∈ Z, D x (x + Pi.single a (t : ZMod L))) ≤
      4 * (S : ℝ) ^ 2 * abstractShifted D Z' R a t := by
  rcases Finset.mem_Ico.mp ht with ⟨ht1, ht2⟩
  by_cases hS0 : S = 0
  · subst hS0; simp at ht2
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : 1 ≤ t := Nat.le_trans (Nat.one_le_iff_ne_zero.mpr hS0) ht1
    exact_mod_cast this
  have ht_le : (t : ℝ) ≤ 2 * (S : ℝ) := by exact_mod_cast ht2.le
  have ht_sq : (t : ℝ) ^ 2 ≤ 4 * (S : ℝ) ^ 2 := by nlinarith
  have hsum_le : (∑ x ∈ Z, D x (x + Pi.single a (t : ZMod L))) ≤
      ∑ x ∈ Z', if x + Pi.single a (t : ZMod L) ∈ Z' then
        D x (x + Pi.single a (t : ZMod L)) else 0 := by
    calc
      (∑ x ∈ Z, D x (x + Pi.single a (t : ZMod L)))
        = ∑ x ∈ Z, if x + Pi.single a (t : ZMod L) ∈ Z' then
            D x (x + Pi.single a (t : ZMod L)) else 0 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp only [hy x hx, ↓reduceIte]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => by
          split <;> [exact hD_nn _ _; exact le_rfl]
  have hR_le := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg R)
  have hident : R ^ 2 * (∑ x ∈ Z', if x + Pi.single a (t : ZMod L) ∈ Z' then
        D x (x + Pi.single a (t : ZMod L)) else 0) =
      (t : ℝ) ^ 2 * abstractShifted D Z' R a t := by
    unfold abstractShifted
    rw [← mul_assoc]
    congr 1
    field_simp [ht_pos.ne']
  rw [hident] at hR_le
  exact hR_le.trans (mul_le_mul_of_nonneg_right ht_sq (abstractShifted_nonneg hD_nn Z' R a t))

omit [NeZero L] in
private lemma sum_translate_le (Z Z' : Region d L) (v : Sites d L)
    (hv : ∀ x ∈ Z, x + v ∈ Z') (f : Sites d L → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (∑ x ∈ Z, f (x + v)) ≤ ∑ y ∈ Z', f y := by
  have hinj : Set.InjOn (fun x : Sites d L => x + v) (Z : Set (Sites d L)) :=
    fun _ _ _ _ h => add_right_cancel h
  have himg : Z.image (fun x : Sites d L => x + v) ⊆ Z' := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact hv x hx
  rw [← Finset.sum_image (f := f) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg himg fun y _ _ => hf y

omit [NeZero L] in
/-- Abstract short positive axis-step bound on `[S, 2S)` given endpoint containment in `Z'`.
Works both for `thicken d (2S) Z ⊆ Z'` (Lemma 15.2(a)) and for `a`-shift-invariant `Z' = Z`
(wrap-around case of Lemma 15.2(b)). -/
lemma abstract_short_pos_axis_shift_le {D : Sites d L → Sites d L → ℝ}
    (hD_nn : ∀ x y, 0 ≤ D x y) (hD_self : ∀ x, D x x = 0)
    (hD_comm : ∀ x y, D x y = D y x)
    (hD_tri : ∀ x y z, D x z ≤ 2 * D x y + 2 * D y z)
    {S : ℕ} (hS : 1 ≤ S) (a : Fin d.toNat) {s' : ℕ} (hs' : s' ≤ max 1 (S / 2))
    (R : ℝ) {Z Z' : Region d L} (hZ_sub : Z ⊆ Z')
    (hmem_Z' : ∀ x ∈ Z, ∀ t : ℕ, t ≤ 2 * S → x + Pi.single a (t : ZMod L) ∈ Z') :
    R ^ 2 * (∑ x ∈ Z, D x (x + Pi.single a (s' : ZMod L))) ≤
      48 * (S : ℝ) ^ 2 * dyadicBlockAvg S (abstractShifted D Z' R a) := by
  by_cases hs0 : s' = 0
  · subst hs0
    simp only [Nat.cast_zero, Pi.single_zero, add_zero, hD_self, Finset.sum_const_zero, mul_zero]
    exact mul_nonneg (by positivity)
      (dyadicBlockAvg_nonneg fun t _ => abstractShifted_nonneg hD_nn Z' R a t)
  by_cases hS1 : S = 1
  · subst hS1
    have hs'1 : s' = 1 := by simp at hs'; omega
    subst hs'1
    have hmem1 : 1 ∈ Finset.Ico 1 (2 * 1) := by simp
    have h1 := abstract_sum_mul_R_sq_le_shifted hD_nn hZ_sub a hmem1
      (fun x hx => hmem_Z' x hx 1 (by norm_num)) R
    have havg : dyadicBlockAvg 1 (abstractShifted D Z' R a) = abstractShifted D Z' R a 1 := by
      simp [dyadicBlockAvg]
    rw [havg]
    have hnn := abstractShifted_nonneg hD_nn Z' R a 1
    push_cast at h1 ⊢
    linarith
  · have hhalf_pos : 1 ≤ S / 2 := by omega
    have hs'_le : s' ≤ S / 2 := by simpa [Nat.max_eq_right hhalf_pos] using hs'
    let J := Finset.Ico (2 * S - S / 2) (2 * S)
    have hJ_card : J.card = S / 2 := by
      dsimp only [J]; rw [Nat.card_Ico]; omega
    have hJ_pos : (0 : ℝ) < (J.card : ℝ) := by
      rw [hJ_card]; exact_mod_cast hhalf_pos
    have hS_le_3J : (S : ℝ) ≤ 3 * (J.card : ℝ) := by
      rw [hJ_card]
      have hnat : S ≤ 3 * (S / 2) := by omega
      exact_mod_cast hnat
    let v : Sites d L := Pi.single a (s' : ZMod L)
    let Zv : Region d L := Z.image (fun x => x + v)
    have hZv_sub : Zv ⊆ Z' := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact hmem_Z' x hx s' (by omega)
    have hstep_s : ∀ s ∈ J,
        R ^ 2 * (∑ x ∈ Z, D x (x + v)) ≤
          8 * (S : ℝ) ^ 2 * abstractShifted D Z' R a s +
            8 * (S : ℝ) ^ 2 * abstractShifted D Z' R a (s - s') := by
      intro s hsJ
      rcases Finset.mem_Ico.mp hsJ with ⟨hs_lo, hs_hi⟩
      have hs_mem : s ∈ Finset.Ico S (2 * S) := Finset.mem_Ico.mpr ⟨by omega, hs_hi⟩
      have hss'_mem : s - s' ∈ Finset.Ico S (2 * S) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hadd_eq : ∀ x : Sites d L,
          (x + v) + Pi.single a (((s - s' : ℕ) : ZMod L)) = x + Pi.single a (s : ZMod L) := by
        intro x
        dsimp only [v]
        rw [add_assoc, ← Pi.single_add, ← Nat.cast_add, Nat.add_sub_of_le (by omega)]
      have hpt : ∀ x ∈ Z,
          D x (x + v) ≤
            2 * D x (x + Pi.single a (s : ZMod L)) +
              2 * D (x + v) ((x + v) + Pi.single a (((s - s' : ℕ) : ZMod L))) := by
        intro x _
        have htri := hD_tri x (x + Pi.single a (s : ZMod L)) (x + v)
        have hcomm := hD_comm (x + Pi.single a (s : ZMod L)) (x + v)
        have heq : D (x + Pi.single a (s : ZMod L)) (x + v) =
            D (x + v) ((x + v) + Pi.single a (((s - s' : ℕ) : ZMod L))) := by
          rw [hcomm, hadd_eq x]
        linarith
      have hcomb := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hcomb
      have hRcomb := mul_le_mul_of_nonneg_left hcomb (sq_nonneg R)
      have hb1 := abstract_sum_mul_R_sq_le_shifted hD_nn hZ_sub a hs_mem
        (fun x hx => hmem_Z' x hx s hs_hi.le) R
      have hZv_end : ∀ y ∈ Zv, y + Pi.single a (((s - s' : ℕ) : ZMod L)) ∈ Z' := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        rw [hadd_eq x]
        exact hmem_Z' x hx s hs_hi.le
      have hsum_Zv : (∑ x ∈ Z, D (x + v) ((x + v) + Pi.single a (((s - s' : ℕ) : ZMod L)))) ≤
          ∑ y ∈ Zv, D y (y + Pi.single a (((s - s' : ℕ) : ZMod L))) :=
        sum_translate_le Z Zv v (fun x hx => Finset.mem_image_of_mem _ hx)
          (fun y => D y (y + Pi.single a (((s - s' : ℕ) : ZMod L))))
          (fun _ => hD_nn _ _)
      have hb2 := (mul_le_mul_of_nonneg_left hsum_Zv (sq_nonneg R)).trans
        (abstract_sum_mul_R_sq_le_shifted hD_nn hZv_sub a hss'_mem hZv_end R)
      linarith
    have hJ_sub : J ⊆ Finset.Ico S (2 * S) := by
      intro s hsJ
      rcases Finset.mem_Ico.mp hsJ with ⟨h1, h2⟩
      exact Finset.mem_Ico.mpr ⟨by omega, h2⟩
    have hsum_s1 : ∑ s ∈ J, abstractShifted D Z' R a s ≤
        ∑ t ∈ Finset.Ico S (2 * S), abstractShifted D Z' R a t :=
      Finset.sum_le_sum_of_subset_of_nonneg hJ_sub fun t _ _ => abstractShifted_nonneg hD_nn Z' R a t
    have hsum_s2 : ∑ s ∈ J, abstractShifted D Z' R a (s - s') ≤
        ∑ t ∈ Finset.Ico S (2 * S), abstractShifted D Z' R a t := by
      have hinj : Set.InjOn (fun s => s - s') (J : Set ℕ) := by
        intro s₁ hs₁ s₂ hs₂ heq
        dsimp only at heq
        have h1 := (Finset.mem_Ico.mp hs₁).1
        have h2 := (Finset.mem_Ico.mp hs₂).1
        omega
      have himg_sub : J.image (fun s => s - s') ⊆ Finset.Ico S (2 * S) := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨s, hsJ, rfl⟩
        rcases Finset.mem_Ico.mp hsJ with ⟨h1, h2⟩
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      rw [← Finset.sum_image (f := abstractShifted D Z' R a) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub
        fun t _ _ => abstractShifted_nonneg hD_nn Z' R a t
    have hJ_sum := Finset.sum_le_sum hstep_s
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at hJ_sum
    have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
    have htot_eq : ∑ t ∈ Finset.Ico S (2 * S), abstractShifted D Z' R a t =
        (S : ℝ) * dyadicBlockAvg S (abstractShifted D Z' R a) := by
      unfold dyadicBlockAvg
      field_simp [hS_pos.ne']
    have havg_nn : 0 ≤ dyadicBlockAvg S (abstractShifted D Z' R a) :=
      dyadicBlockAvg_nonneg fun t _ => abstractShifted_nonneg hD_nn Z' R a t
    have h16 : (J.card : ℝ) * (R ^ 2 * ∑ x ∈ Z, D x (x + v)) ≤
        16 * (S : ℝ) ^ 3 * dyadicBlockAvg S (abstractShifted D Z' R a) := by
      calc
        (J.card : ℝ) * (R ^ 2 * ∑ x ∈ Z, D x (x + v))
          ≤ 8 * (S : ℝ) ^ 2 * (∑ t ∈ Finset.Ico S (2 * S), abstractShifted D Z' R a t) +
              8 * (S : ℝ) ^ 2 * (∑ t ∈ Finset.Ico S (2 * S), abstractShifted D Z' R a t) := by
            nlinarith [hJ_sum, hsum_s1, hsum_s2]
        _ = 16 * (S : ℝ) ^ 3 * dyadicBlockAvg S (abstractShifted D Z' R a) := by
            rw [htot_eq]; ring
    have h48 : 16 * (S : ℝ) ^ 3 * dyadicBlockAvg S (abstractShifted D Z' R a) ≤
        (J.card : ℝ) * (48 * (S : ℝ) ^ 2 * dyadicBlockAvg S (abstractShifted D Z' R a)) := by
      have hmul := mul_le_mul_of_nonneg_right hS_le_3J
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 16 * (S : ℝ) ^ 2) havg_nn)
      linarith
    exact le_of_mul_le_mul_left (h16.trans h48) hJ_pos

omit [NeZero L] in
/-- Abstract short negative axis-step bound on `[S, 2S)`. -/
lemma abstract_short_neg_axis_shift_le {D : Sites d L → Sites d L → ℝ}
    (hD_nn : ∀ x y, 0 ≤ D x y) (hD_self : ∀ x, D x x = 0)
    (hD_comm : ∀ x y, D x y = D y x)
    (hD_tri : ∀ x y z, D x z ≤ 2 * D x y + 2 * D y z)
    {S : ℕ} (hS : 1 ≤ S) (a : Fin d.toNat) {s' : ℕ} (hs' : s' ≤ max 1 (S / 2))
    (R : ℝ) {Z Z_neg Z' : Region d L}
    (hZneg : ∀ x ∈ Z, x - Pi.single a (s' : ZMod L) ∈ Z_neg)
    (hZneg_sub : Z_neg ⊆ Z')
    (hmem_Z' : ∀ y ∈ Z_neg, ∀ t : ℕ, t ≤ 2 * S → y + Pi.single a (t : ZMod L) ∈ Z') :
    R ^ 2 * (∑ x ∈ Z, D x (x - Pi.single a (s' : ZMod L))) ≤
      48 * (S : ℝ) ^ 2 * dyadicBlockAvg S (abstractShifted D Z' R a) := by
  let v : Sites d L := Pi.single a (s' : ZMod L)
  have hrew : (∑ x ∈ Z, D x (x - v)) ≤ ∑ y ∈ Z_neg, D y (y + v) := by
    have h1 : (∑ x ∈ Z, D x (x - v)) = ∑ x ∈ Z, D (x + -v) ((x + -v) + v) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← sub_eq_add_neg, sub_add_cancel, hD_comm]
    rw [h1]
    exact sum_translate_le Z Z_neg (-v)
      (fun x hx => by simpa [sub_eq_add_neg, v] using hZneg x hx)
      (fun y => D y (y + v)) (fun _ => hD_nn _ _)
  exact (mul_le_mul_of_nonneg_left hrew (sq_nonneg R)).trans
    (abstract_short_pos_axis_shift_le hD_nn hD_self hD_comm hD_tri hS a hs' R hZneg_sub hmem_Z')

private lemma sum_range_const_mul_R_sq_le {L_val R_val C_val : ℝ} (K : ℕ) (f : ℕ → ℝ)
    (h1 : L_val ≤ (K : ℝ) * ∑ r ∈ Finset.range K, f r)
    (h2 : ∀ r ∈ Finset.range K, R_val ^ 2 * f r ≤ C_val) :
    R_val ^ 2 * L_val ≤ (K : ℝ) ^ 2 * C_val := by
  have hsum : ∑ r ∈ Finset.range K, (R_val ^ 2 * f r) ≤ (K : ℝ) * C_val := by
    refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hR : R_val ^ 2 * L_val ≤ (K : ℝ) * ∑ r ∈ Finset.range K, (R_val ^ 2 * f r) := by
    refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg R_val)).trans (le_of_eq ?_)
    rw [mul_left_comm, Finset.mul_sum]
  exact hR.trans ((mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg K)).trans (le_of_eq (by ring)))

private lemma step_count_sq_mul_48_le {S m : ℕ} {b : ℝ} (hm : (m : ℝ) ≤ b) :
    let M := max 1 (S / 2)
    let K := m / M + 1
    (K : ℝ) ^ 2 * (48 * (S : ℝ) ^ 2) ≤ 768 * (max b (S : ℝ)) ^ 2 := by
  intro M K
  let b' : ℝ := max b (S : ℝ)
  have hS_le_3M : (S : ℝ) ≤ 3 * (M : ℝ) := by
    have hnat : S ≤ 3 * M := by dsimp only [M]; omega
    exact_mod_cast hnat
  have hqM : ((m / M : ℕ) : ℝ) * (M : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self m M
  have hm_b' : (m : ℝ) ≤ b' := hm.trans (le_max_left b (S : ℝ))
  have hS_b' : (S : ℝ) ≤ b' := le_max_right b (S : ℝ)
  have hqS : ((m / M : ℕ) : ℝ) * (S : ℝ) ≤ 3 * b' := by
    have h1 := mul_le_mul_of_nonneg_left hS_le_3M (Nat.cast_nonneg (m / M))
    linarith
  have hKS_le : (K : ℝ) * (S : ℝ) ≤ 4 * b' := by
    have hK_cast : (K : ℝ) = ((m / M : ℕ) : ℝ) + 1 := by exact_mod_cast rfl
    rw [hK_cast, add_mul, one_mul]
    linarith
  have hnn : 0 ≤ (K : ℝ) * (S : ℝ) := by positivity
  have hsq := mul_le_mul hKS_le hKS_le hnn (by positivity)
  nlinarith

private def stepOff (S m r : ℕ) : ℕ := min m (r * max 1 (S / 2))

private def stepDiff (S m r : ℕ) : ℕ := stepOff S m (r + 1) - stepOff S m r

private lemma stepOff_zero (S m : ℕ) : stepOff S m 0 = 0 := by simp [stepOff]

private lemma stepOff_end (S m : ℕ) : stepOff S m (m / max 1 (S / 2) + 1) = m := by
  unfold stepOff
  apply Nat.min_eq_left
  have hM : 1 ≤ max 1 (S / 2) := le_max_left 1 (S / 2)
  have hdiv := Nat.div_add_mod m (max 1 (S / 2))
  have hmod := Nat.mod_lt m hM
  nlinarith

private lemma stepOff_succ (S m r : ℕ) :
    stepOff S m (r + 1) = stepOff S m r + stepDiff S m r := by
  unfold stepDiff stepOff
  have hle : min m (r * max 1 (S / 2)) ≤ min m ((r + 1) * max 1 (S / 2)) :=
    min_le_min_left m (Nat.mul_le_mul_right _ (Nat.le_succ r))
  omega

private lemma stepDiff_le (S m r : ℕ) : stepDiff S m r ≤ max 1 (S / 2) := by
  unfold stepDiff stepOff
  rw [add_mul, one_mul]
  omega

private lemma stepOff_le (S m r : ℕ) : stepOff S m r ≤ m := min_le_left m _

omit [NeZero L] in
private lemma abstract_pos_nat_axis_shift_le {D : Sites d L → Sites d L → ℝ}
    (hD_nn : ∀ x y, 0 ≤ D x y) (hD_self : ∀ x, D x x = 0)
    (hD_comm : ∀ x y, D x y = D y x)
    (hD_tri : ∀ x y z, D x z ≤ 2 * D x y + 2 * D y z)
    (hD_chain : ∀ (c : ℕ → Sites d L) (N : ℕ),
      D (c 0) (c N) ≤ (N : ℝ) * ∑ r ∈ Finset.range N, D (c r) (c (r + 1)))
    {S : ℕ} (hS : 1 ≤ S) (a : Fin d.toNat) (m : ℕ) {b : ℝ} (hm : (m : ℝ) ≤ b)
    (R : ℝ) {Z Z₁ Z₂ : Region d L}
    (hZ₁_pos : ∀ z ∈ Z, ∀ t : ℕ, t ≤ m → z + Pi.single a (t : ZMod L) ∈ Z₁)
    (hZ₁_sub : Z₁ ⊆ Z₂)
    (hZ₁_step_pos : ∀ y ∈ Z₁, ∀ t : ℕ, t ≤ 2 * S → y + Pi.single a (t : ZMod L) ∈ Z₂) :
    R ^ 2 * (∑ z ∈ Z, D z (z + Pi.single a (m : ZMod L))) ≤
      768 * (max b (S : ℝ)) ^ 2 * dyadicBlockAvg S (abstractShifted D Z₂ R a) := by
  let K : ℕ := m / max 1 (S / 2) + 1
  let f : ℕ → ℝ := fun r =>
    ∑ z ∈ Z, D (z + Pi.single a ((stepOff S m r : ℕ) : ZMod L))
      ((z + Pi.single a ((stepOff S m r : ℕ) : ZMod L)) +
        Pi.single a ((stepDiff S m r : ℕ) : ZMod L))
  have hchain_sum : (∑ z ∈ Z, D z (z + Pi.single a (m : ZMod L))) ≤
      (K : ℝ) * ∑ r ∈ Finset.range K, f r := by
    calc
      (∑ z ∈ Z, D z (z + Pi.single a (m : ZMod L)))
        ≤ ∑ z ∈ Z, (K : ℝ) * ∑ r ∈ Finset.range K,
            D (z + Pi.single a ((stepOff S m r : ℕ) : ZMod L))
              (z + Pi.single a ((stepOff S m (r + 1) : ℕ) : ZMod L)) := by
          refine Finset.sum_le_sum fun z _ => ?_
          have h := hD_chain (fun r => z + Pi.single a ((stepOff S m r : ℕ) : ZMod L)) K
          dsimp only [K] at h ⊢
          simpa only [stepOff_zero, Nat.cast_zero, Pi.single_zero, add_zero, stepOff_end] using h
      _ = (K : ℝ) * ∑ r ∈ Finset.range K, f r := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          refine congrArg ((K : ℝ) * ·) (Finset.sum_congr rfl fun r _ => ?_)
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [stepOff_succ S m r, Nat.cast_add, Pi.single_add, add_assoc]
  have hr_bound : ∀ r ∈ Finset.range K,
      R ^ 2 * f r ≤ 48 * (S : ℝ) ^ 2 * dyadicBlockAvg S (abstractShifted D Z₂ R a) := by
    intro r _
    have hsub_Z₁ : f r ≤ ∑ y ∈ Z₁, D y (y + Pi.single a ((stepDiff S m r : ℕ) : ZMod L)) :=
      sum_translate_le Z Z₁ (Pi.single a ((stepOff S m r : ℕ) : ZMod L))
        (fun z hz => hZ₁_pos z hz (stepOff S m r) (stepOff_le S m r))
        (fun y => D y (y + Pi.single a ((stepDiff S m r : ℕ) : ZMod L)))
        (fun _ => hD_nn _ _)
    exact (mul_le_mul_of_nonneg_left hsub_Z₁ (sq_nonneg R)).trans
      (abstract_short_pos_axis_shift_le hD_nn hD_self hD_comm hD_tri hS a (stepDiff_le S m r) R
        hZ₁_sub hZ₁_step_pos)
  have h1 := sum_range_const_mul_R_sq_le K f hchain_sum hr_bound
  have havg_nn : 0 ≤ dyadicBlockAvg S (abstractShifted D Z₂ R a) :=
    dyadicBlockAvg_nonneg fun t _ => abstractShifted_nonneg hD_nn Z₂ R a t
  have h2 := mul_le_mul_of_nonneg_right (step_count_sq_mul_48_le (S := S) hm) havg_nn
  exact (h1.trans (le_of_eq (by ring))).trans h2

omit [NeZero L] in
private lemma abstract_neg_nat_axis_shift_le {D : Sites d L → Sites d L → ℝ}
    (hD_nn : ∀ x y, 0 ≤ D x y) (hD_self : ∀ x, D x x = 0)
    (hD_comm : ∀ x y, D x y = D y x)
    (hD_tri : ∀ x y z, D x z ≤ 2 * D x y + 2 * D y z)
    (hD_chain : ∀ (c : ℕ → Sites d L) (N : ℕ),
      D (c 0) (c N) ≤ (N : ℝ) * ∑ r ∈ Finset.range N, D (c r) (c (r + 1)))
    {S : ℕ} (hS : 1 ≤ S) (a : Fin d.toNat) (m : ℕ) {b : ℝ} (hm : (m : ℝ) ≤ b)
    (R : ℝ) {Z Z₁ Z_neg Z₂ : Region d L}
    (hZ₁_neg : ∀ z ∈ Z, ∀ t : ℕ, t ≤ m → z - Pi.single a (t : ZMod L) ∈ Z₁)
    (hZ_neg_mem : ∀ y ∈ Z₁, ∀ s' : ℕ, s' ≤ S → y - Pi.single a (s' : ZMod L) ∈ Z_neg)
    (hZ_neg_sub : Z_neg ⊆ Z₂)
    (hZ_neg_step : ∀ y ∈ Z_neg, ∀ t : ℕ, t ≤ 2 * S → y + Pi.single a (t : ZMod L) ∈ Z₂) :
    R ^ 2 * (∑ z ∈ Z, D z (z - Pi.single a (m : ZMod L))) ≤
      768 * (max b (S : ℝ)) ^ 2 * dyadicBlockAvg S (abstractShifted D Z₂ R a) := by
  let K : ℕ := m / max 1 (S / 2) + 1
  let f : ℕ → ℝ := fun r =>
    ∑ z ∈ Z, D (z - Pi.single a ((stepOff S m r : ℕ) : ZMod L))
      ((z - Pi.single a ((stepOff S m r : ℕ) : ZMod L)) -
        Pi.single a ((stepDiff S m r : ℕ) : ZMod L))
  have hchain_sum : (∑ z ∈ Z, D z (z - Pi.single a (m : ZMod L))) ≤
      (K : ℝ) * ∑ r ∈ Finset.range K, f r := by
    calc
      (∑ z ∈ Z, D z (z - Pi.single a (m : ZMod L)))
        ≤ ∑ z ∈ Z, (K : ℝ) * ∑ r ∈ Finset.range K,
            D (z - Pi.single a ((stepOff S m r : ℕ) : ZMod L))
              (z - Pi.single a ((stepOff S m (r + 1) : ℕ) : ZMod L)) := by
          refine Finset.sum_le_sum fun z _ => ?_
          have h := hD_chain (fun r => z - Pi.single a ((stepOff S m r : ℕ) : ZMod L)) K
          dsimp only [K] at h ⊢
          simpa only [stepOff_zero, Nat.cast_zero, Pi.single_zero, sub_zero, stepOff_end] using h
      _ = (K : ℝ) * ∑ r ∈ Finset.range K, f r := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          refine congrArg ((K : ℝ) * ·) (Finset.sum_congr rfl fun r _ => ?_)
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [stepOff_succ S m r, Nat.cast_add, Pi.single_add, sub_add_eq_sub_sub]
  have hr_bound : ∀ r ∈ Finset.range K,
      R ^ 2 * f r ≤ 48 * (S : ℝ) ^ 2 * dyadicBlockAvg S (abstractShifted D Z₂ R a) := by
    intro r _
    have hsub_Z₁ : f r ≤ ∑ y ∈ Z₁, D y (y - Pi.single a ((stepDiff S m r : ℕ) : ZMod L)) := by
      simpa only [f, sub_eq_add_neg] using
        sum_translate_le Z Z₁ (-Pi.single a ((stepOff S m r : ℕ) : ZMod L))
          (fun z hz => by simpa [sub_eq_add_neg] using hZ₁_neg z hz (stepOff S m r) (stepOff_le S m r))
          (fun y => D y (y + -Pi.single a ((stepDiff S m r : ℕ) : ZMod L)))
          (fun _ => hD_nn _ _)
    have hs'_le_S : stepDiff S m r ≤ S := (stepDiff_le S m r).trans (by omega)
    exact (mul_le_mul_of_nonneg_left hsub_Z₁ (sq_nonneg R)).trans
      (abstract_short_neg_axis_shift_le hD_nn hD_self hD_comm hD_tri hS a (stepDiff_le S m r) R
        (fun y hy => hZ_neg_mem y hy (stepDiff S m r) hs'_le_S) hZ_neg_sub hZ_neg_step)
  have h1 := sum_range_const_mul_R_sq_le K f hchain_sum hr_bound
  have havg_nn : 0 ≤ dyadicBlockAvg S (abstractShifted D Z₂ R a) :=
    dyadicBlockAvg_nonneg fun t _ => abstractShifted_nonneg hD_nn Z₂ R a t
  have h2 := mul_le_mul_of_nonneg_right (step_count_sq_mul_48_le (S := S) hm) havg_nn
  exact (h1.trans (le_of_eq (by ring))).trans h2

omit [NeZero L] in
/-- Abstract single-axis arbitrary integer shift bound on `[S, 2S)`. -/
lemma abstract_single_axis_int_shift_le {D : Sites d L → Sites d L → ℝ}
    (hD_nn : ∀ x y, 0 ≤ D x y) (hD_self : ∀ x, D x x = 0)
    (hD_comm : ∀ x y, D x y = D y x)
    (hD_tri : ∀ x y z, D x z ≤ 2 * D x y + 2 * D y z)
    (hD_chain : ∀ (c : ℕ → Sites d L) (N : ℕ),
      D (c 0) (c N) ≤ (N : ℝ) * ∑ r ∈ Finset.range N, D (c r) (c (r + 1)))
    {S : ℕ} (hS : 1 ≤ S) (a : Fin d.toNat) (u : ℤ) {b : ℝ} (hu : (u.natAbs : ℝ) ≤ b)
    (R : ℝ) {Z Z₁ Z_neg Z₂ : Region d L}
    (hZ₁_pos : ∀ z ∈ Z, ∀ t : ℕ, t ≤ u.natAbs → z + Pi.single a (t : ZMod L) ∈ Z₁)
    (hZ₁_neg : ∀ z ∈ Z, ∀ t : ℕ, t ≤ u.natAbs → z - Pi.single a (t : ZMod L) ∈ Z₁)
    (hZ₁_sub : Z₁ ⊆ Z₂)
    (hZ₁_step_pos : ∀ y ∈ Z₁, ∀ t : ℕ, t ≤ 2 * S → y + Pi.single a (t : ZMod L) ∈ Z₂)
    (hZ_neg_mem : ∀ y ∈ Z₁, ∀ s' : ℕ, s' ≤ S → y - Pi.single a (s' : ZMod L) ∈ Z_neg)
    (hZ_neg_sub : Z_neg ⊆ Z₂)
    (hZ_neg_step : ∀ y ∈ Z_neg, ∀ t : ℕ, t ≤ 2 * S → y + Pi.single a (t : ZMod L) ∈ Z₂) :
    R ^ 2 * (∑ z ∈ Z, D z (z + Pi.single a (u : ZMod L))) ≤
      768 * (max b (S : ℝ)) ^ 2 * dyadicBlockAvg S (abstractShifted D Z₂ R a) := by
  rcases Int.natAbs_eq u with hu_pos | hu_neg
  · have hu_cast : (u : ZMod L) = ((u.natAbs : ℕ) : ZMod L) := by
      conv_lhs => rw [hu_pos]
      simp
    rw [hu_cast]
    exact abstract_pos_nat_axis_shift_le hD_nn hD_self hD_comm hD_tri hD_chain
      hS a u.natAbs hu R hZ₁_pos hZ₁_sub hZ₁_step_pos
  · have hu_cast : (u : ZMod L) = -((u.natAbs : ℕ) : ZMod L) := by
      conv_lhs => rw [hu_neg]
      simp
    have hsub_eq : (∑ z ∈ Z, D z (z + Pi.single a (u : ZMod L))) =
        ∑ z ∈ Z, D z (z - Pi.single a ((u.natAbs : ℕ) : ZMod L)) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hu_cast, Pi.single_neg, sub_eq_add_neg]
    rw [hsub_eq]
    exact abstract_neg_nat_axis_shift_le hD_nn hD_self hD_comm hD_tri hD_chain
      hS a u.natAbs hu R hZ₁_neg hZ_neg_mem hZ_neg_sub hZ_neg_step

private def partIntVec (u : Fin d.toNat → ℤ) (n : ℕ) : Sites d L :=
  ∑ j : Fin d.toNat, if j.val < n then Pi.single j (u j : ZMod L) else 0

omit [NeZero L] in
private lemma partIntVec_zero (u : Fin d.toNat → ℤ) : partIntVec (L := L) u 0 = 0 := by
  simp [partIntVec]

omit [NeZero L] in
private lemma partIntVec_dim (u : Fin d.toNat → ℤ) :
    partIntVec (L := L) u d.toNat = fun j => (u j : ZMod L) := by
  funext i
  simp only [partIntVec, Fin.is_lt, ↓reduceIte, Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
  · intro hiU; exact (hiU (Finset.mem_univ i)).elim

omit [NeZero L] in
private lemma partIntVec_succ (u : Fin d.toNat → ℤ) (n : ℕ) (hn : n < d.toNat) :
    partIntVec (L := L) u (n + 1) =
      partIntVec (L := L) u n + Pi.single (⟨n, hn⟩ : Fin d.toNat) (u ⟨n, hn⟩ : ZMod L) := by
  unfold partIntVec
  have hsplit : ∀ j : Fin d.toNat,
      (if j.val < n + 1 then Pi.single j (u j : ZMod L) else (0 : Sites d L)) =
        (if j.val < n then Pi.single j (u j : ZMod L) else 0) +
          (if j = ⟨n, hn⟩ then Pi.single j (u j : ZMod L) else 0) := by
    intro j
    by_cases hlt : j.val < n
    · have hne : j ≠ ⟨n, hn⟩ := fun h => by
        have hv : j.val = n := congrArg Fin.val h
        omega
      have hlt1 : j.val < n + 1 := by omega
      simp [hlt, hlt1, hne]
    · by_cases hjn : j.val = n
      · have heq : j = ⟨n, hn⟩ := Fin.ext hjn
        subst heq
        simp
      · have heq : j ≠ ⟨n, hn⟩ := fun h => hjn (congrArg Fin.val h)
        have hnlt1 : ¬ j.val < n + 1 := by omega
        simp [hlt, hnlt1, heq]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin d.toNat)]
  · simp
  · intro j _ hjn; simp [hjn]
  · intro hU; exact (hU (Finset.mem_univ _)).elim

private lemma partIntVec_dist_le (u : Fin d.toNat → ℤ) {b : ℝ}
    (hu : ∀ j : Fin d.toNat, ((u j).natAbs : ℝ) ≤ b) (n : ℕ) :
    (torusMaxDist (partIntVec (L := L) u n) 0 : ℝ) ≤ b := by
  let j₀ : Fin d.toNat := ⟨0, by cases d <;> decide⟩
  have hb_nn : 0 ≤ b := (Nat.cast_nonneg _).trans (hu j₀)
  have hcoord : ∀ j : Fin d.toNat,
      ((min ((partIntVec (L := L) u n) j - (0 : Sites d L) j).val
        (L - ((partIntVec (L := L) u n) j - (0 : Sites d L) j).val) : ℕ) : ℝ) ≤ b := by
    intro j
    have hpj : (partIntVec (L := L) u n) j = if j.val < n then (u j : ZMod L) else 0 := by
      simp only [partIntVec, Finset.sum_apply]
      rw [Finset.sum_eq_single j]
      · split_ifs <;> simp
      · intro k _ hkj
        split_ifs
        · exact Pi.single_eq_of_ne (Ne.symm hkj) _
        · rfl
      · intro hjU; exact (hjU (Finset.mem_univ j)).elim
    simp only [Pi.zero_apply, sub_zero, hpj]
    split_ifs
    · exact (Nat.cast_le.mpr (coordDist_intCast_le (u j))).trans (hu j)
    · simpa using hb_nn
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨j₀, Finset.mem_univ j₀⟩
    (fun j : Fin d.toNat => min ((partIntVec (L := L) u n) j - (0 : Sites d L) j).val
      (L - ((partIntVec (L := L) u n) j - (0 : Sites d L) j).val))
  unfold torusMaxDist
  rw [hj_max]
  exact hcoord j_max

private lemma mem_thicken_of_add_single_nat {r : ℝ} {Z Z' : Region d L} (h : thicken d r Z ⊆ Z')
    {z : Sites d L} (hz : z ∈ Z) (a : Fin d.toNat) {t : ℕ} (ht : (t : ℝ) ≤ r) :
    z + Pi.single a (t : ZMod L) ∈ Z' := by
  apply h
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, ?_⟩
  have hd : (torusMaxDist (z + Pi.single a (t : ZMod L)) z : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast torusMaxDist_single_nat_le z a t
  linarith

private lemma mem_thicken_of_sub_single_nat {r : ℝ} {Z Z' : Region d L} (h : thicken d r Z ⊆ Z')
    {z : Sites d L} (hz : z ∈ Z) (a : Fin d.toNat) {t : ℕ} (ht : (t : ℝ) ≤ r) :
    z - Pi.single a (t : ZMod L) ∈ Z' := by
  apply h
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, ?_⟩
  have hd : (torusMaxDist (z - Pi.single a (t : ZMod L)) z : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast torusMaxDist_sub_single_nat_le z a t
  linarith

set_option maxHeartbeats 600000 in
/-- Abstract multi-axis integer displacement bound on `[S, 2S)`. -/
private lemma abstract_int_shift_mul_R_sq_le {D : Sites d L → Sites d L → ℝ}
    (hD_nn : ∀ x y, 0 ≤ D x y) (hD_self : ∀ x, D x x = 0)
    (hD_comm : ∀ x y, D x y = D y x)
    (hD_tri : ∀ x y z, D x z ≤ 2 * D x y + 2 * D y z)
    (hD_chain : ∀ (c : ℕ → Sites d L) (N : ℕ),
      D (c 0) (c N) ≤ (N : ℝ) * ∑ r ∈ Finset.range N, D (c r) (c (r + 1)))
    {S : ℕ} (hS : 1 ≤ S)
    (u : Fin d.toNat → ℤ) {b : ℝ} (hu : ∀ j : Fin d.toNat, ((u j).natAbs : ℝ) ≤ b)
    (R : ℝ) {Y Y₁ Y₂ Y_neg Y₅ : Region d L}
    (hY₁ : thicken d b Y ⊆ Y₁) (hY₂ : thicken d b Y₁ ⊆ Y₂)
    (hY_neg : thicken d (S : ℝ) Y₂ ⊆ Y_neg)
    (hY₅_2 : thicken d (2 * (S : ℝ)) Y₂ ⊆ Y₅)
    (hY₅_neg : thicken d (2 * (S : ℝ)) Y_neg ⊆ Y₅) :
    R ^ 2 * (∑ x ∈ Y, D x (x + fun j => (u j : ZMod L))) ≤
      (768 * (d.toNat : ℝ)) * (max b (S : ℝ)) ^ 2 *
        ∑ a : Fin d.toNat, dyadicBlockAvg S (abstractShifted D Y₅ R a) := by
  have hchain : ∀ x ∈ Y,
      D x (x + fun j => (u j : ZMod L)) ≤
        (d.toNat : ℝ) * ∑ a : Fin d.toNat,
          D (x + partIntVec u a.val) ((x + partIntVec u a.val) + Pi.single a (u a : ZMod L)) := by
    intro x _
    have hc := hD_chain (fun n => x + partIntVec u n) d.toNat
    rw [partIntVec_zero, add_zero, partIntVec_dim] at hc
    refine hc.trans (le_of_eq ?_)
    congr 1
    rw [← Fin.sum_univ_eq_sum_range
      (fun n => D (x + partIntVec u n) (x + partIntVec u (n + 1))) d.toNat]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [partIntVec_succ u a.val a.isLt, add_assoc]
  have hY₂_sub : Y₂ ⊆ Y₅ := (subset_thicken_self (by positivity) Y₂).trans hY₅_2
  have hY_neg_sub : Y_neg ⊆ Y₅ := (subset_thicken_self (by positivity) Y_neg).trans hY₅_neg
  have haxis_bound : ∀ a : Fin d.toNat,
      R ^ 2 * (∑ x ∈ Y,
          D (x + partIntVec u a.val) ((x + partIntVec u a.val) + Pi.single a (u a : ZMod L))) ≤
        768 * (max b (S : ℝ)) ^ 2 * dyadicBlockAvg S (abstractShifted D Y₅ R a) := by
    intro a
    have hmem_Y₁ : ∀ x ∈ Y, x + partIntVec u a.val ∈ Y₁ := by
      intro x hx
      apply hY₁
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, ?_⟩
      rw [torusMaxDist_add_self_left]
      exact partIntVec_dist_le u hu a.val
    have hsub : (∑ x ∈ Y,
          D (x + partIntVec u a.val) ((x + partIntVec u a.val) + Pi.single a (u a : ZMod L))) ≤
        ∑ z ∈ Y₁, D z (z + Pi.single a (u a : ZMod L)) :=
      sum_translate_le Y Y₁ (partIntVec u a.val) hmem_Y₁
        (fun z => D z (z + Pi.single a (u a : ZMod L))) (fun _ => hD_nn _ _)
    refine (mul_le_mul_of_nonneg_left hsub (sq_nonneg R)).trans ?_
    exact abstract_single_axis_int_shift_le hD_nn hD_self hD_comm hD_tri hD_chain
      hS a (u a) (hu a) R
      (fun _ hz _ ht => mem_thicken_of_add_single_nat hY₂ hz a ((Nat.cast_le.mpr ht).trans (hu a)))
      (fun _ hz _ ht => mem_thicken_of_sub_single_nat hY₂ hz a ((Nat.cast_le.mpr ht).trans (hu a)))
      hY₂_sub
      (fun _ hy _ ht => mem_thicken_of_add_single_nat hY₅_2 hy a (by exact_mod_cast ht))
      (fun _ hy _ hs' => mem_thicken_of_sub_single_nat hY_neg hy a (by exact_mod_cast hs'))
      hY_neg_sub
      (fun _ hy _ ht => mem_thicken_of_add_single_nat hY₅_neg hy a (by exact_mod_cast ht))
  have hsum_Y := Finset.sum_le_sum hchain
  rw [← Finset.mul_sum, Finset.sum_comm] at hsum_Y
  have hR : R ^ 2 * (∑ x ∈ Y, D x (x + fun j => (u j : ZMod L))) ≤
      (d.toNat : ℝ) * ∑ a : Fin d.toNat,
        R ^ 2 * ∑ x ∈ Y,
          D (x + partIntVec u a.val) ((x + partIntVec u a.val) + Pi.single a (u a : ZMod L)) := by
    refine (mul_le_mul_of_nonneg_left hsum_Y (sq_nonneg R)).trans (le_of_eq ?_)
    rw [mul_left_comm, Finset.mul_sum]
  have hsum_a :
      (d.toNat : ℝ) * ∑ a : Fin d.toNat,
          (R ^ 2 * ∑ x ∈ Y,
            D (x + partIntVec u a.val) ((x + partIntVec u a.val) + Pi.single a (u a : ZMod L))) ≤
        (768 * (d.toNat : ℝ)) * (max b (S : ℝ)) ^ 2 *
          ∑ a : Fin d.toNat, dyadicBlockAvg S (abstractShifted D Y₅ R a) := by
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun a _ => haxis_bound a)
      (Nat.cast_nonneg d.toNat)).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
    ring
  exact hR.trans hsum_a

/-- Short positive axis-step bound on `[S, 2S)` for `s' ≤ max 1 (S / 2)` and any `S ≥ 1`. -/
lemma short_pos_axis_shift_le (p : Pair d L) {S : ℕ} (hS : 1 ≤ S)
    (a : Fin d.toNat) {s' : ℕ} (hs' : s' ≤ max 1 (S / 2))
    (R : ℝ) (Z : Region d L) :
    R ^ 2 * (∑ x ∈ Z, diffNormSq p x (x + Pi.single a (s' : ZMod L))) ≤
      48 * (S : ℝ) ^ 2 *
        dyadicBlockAvg S (p.shifted (thicken d (2 * (S : ℝ)) Z) R (fun _ _ => sq2) a) := by
  have heq : dyadicBlockAvg S (abstractShifted (diffNormSq p) (thicken d (2 * (S : ℝ)) Z) R a) =
      dyadicBlockAvg S (p.shifted (thicken d (2 * (S : ℝ)) Z) R (fun _ _ => sq2) a) := by
    unfold dyadicBlockAvg
    congr 1
    exact Finset.sum_congr rfl fun t _ => abstractShifted_eq_shifted p _ R a t
  rw [← heq]
  refine abstract_short_pos_axis_shift_le (diffNormSq_nonneg p) (diffNormSq_self p)
    (diffNormSq_comm p) (diffNormSq_triangle_two p) hS a hs' R
    (subset_thicken_self (by positivity) Z) ?_
  intro x hx t ht
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, ?_⟩
  have hd : (torusMaxDist (x + Pi.single a (t : ZMod L)) x : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast torusMaxDist_single_nat_le x a t
  have ht_2S : (t : ℝ) ≤ 2 * (S : ℝ) := by exact_mod_cast ht
  linarith

/-- **Lemma 15.2(a), integer-displacement `R²`-scaled form** on a block starting at `S ≥ 1`:
for any integer displacement `u : Fin d.toNat → ℤ` with `|u_j| ≤ b`,
`R² ∑_{x ∈ Y} ‖F(x + u) - F(x)‖² ≤ (768 d) b'² qStart(S, R, Y^{(5 b')})`, `b' = max(b, S)`. -/
theorem int_shift_mul_R_sq_le_qStart (p : Pair d L) {S : ℕ} (hS : 1 ≤ S)
    (u : Fin d.toNat → ℤ) {b : ℝ} (hu : ∀ j : Fin d.toNat, ((u j).natAbs : ℝ) ≤ b)
    (R : ℝ) (Y : Region d L) :
    let b' := max b (S : ℝ)
    R ^ 2 * (∑ x ∈ Y, diffNormSq p x (x + fun j => (u j : ZMod L))) ≤
      (768 * (d.toNat : ℝ)) * b' ^ 2 * qStart p S R (thicken d (5 * b') Y) := by
  intro b'
  have hb_b' : b ≤ b' := le_max_left b (S : ℝ)
  have hS_b' : (S : ℝ) ≤ b' := le_max_right b (S : ℝ)
  have hS_nn : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  have hY₂ : thicken d b (thicken d b Y) ⊆ thicken d (2 * b) Y :=
    (thicken_thicken_subset b b Y).trans (thicken_mono_radius (by linarith) Y)
  have hY_neg : thicken d (S : ℝ) (thicken d (2 * b) Y) ⊆ thicken d (2 * b + (S : ℝ)) Y :=
    (thicken_thicken_subset (S : ℝ) (2 * b) Y).trans (thicken_mono_radius (by linarith) Y)
  have hY₅_2 : thicken d (2 * (S : ℝ)) (thicken d (2 * b) Y) ⊆ thicken d (5 * b') Y :=
    (thicken_thicken_subset (2 * (S : ℝ)) (2 * b) Y).trans (thicken_mono_radius (by linarith) Y)
  have hY₅_neg : thicken d (2 * (S : ℝ)) (thicken d (2 * b + (S : ℝ)) Y) ⊆ thicken d (5 * b') Y :=
    (thicken_thicken_subset (2 * (S : ℝ)) (2 * b + (S : ℝ)) Y).trans
      (thicken_mono_radius (by linarith) Y)
  have hq : (∑ a : Fin d.toNat,
      dyadicBlockAvg S (abstractShifted (diffNormSq p) (thicken d (5 * b') Y) R a)) =
      qStart p S R (thicken d (5 * b') Y) := by
    unfold qStart dyadicBlockAvg
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun t _ => abstractShifted_eq_shifted p _ R a t
  rw [← hq]
  exact abstract_int_shift_mul_R_sq_le (diffNormSq_nonneg p) (diffNormSq_self p)
    (diffNormSq_comm p) (diffNormSq_triangle_two p) (diffNormSq_chain_le p)
    hS u hu R Finset.Subset.rfl hY₂ hY_neg hY₅_2 hY₅_neg

/-- **Lemma 15.2(a), torus-displacement `R²`-scaled form** on a block starting at `S ≥ 1`. -/
theorem shift_mul_R_sq_le_qStart (p : Pair d L) {S : ℕ} (hS : 1 ≤ S)
    (v : Sites d L) {b : ℝ} (hv : (torusMaxDist v 0 : ℝ) ≤ b)
    (R : ℝ) (Y : Region d L) :
    let b' := max b (S : ℝ)
    R ^ 2 * (∑ x ∈ Y, ∑ k : Orb d L, sq2 (p.deltaColumn x (x + v) k)) ≤
      (768 * (d.toNat : ℝ)) * b' ^ 2 * qStart p S R (thicken d (5 * b') Y) := by
  intro b'
  let u : Fin d.toNat → ℤ := fun j => windowCoord (v j)
  have hu_eq : (fun j => (u j : ZMod L)) = v := funext fun j => windowCoord_cast_zmod (v j)
  have hu_le : ∀ j : Fin d.toNat, ((u j).natAbs : ℝ) ≤ b := fun j =>
    (Nat.cast_le.mpr (natAbs_windowCoord_le_torusMaxDist v j)).trans hv
  have hsum : (∑ x ∈ Y, ∑ k : Orb d L, sq2 (p.deltaColumn x (x + v) k)) =
      ∑ x ∈ Y, diffNormSq p x (x + fun j => (u j : ZMod L)) := by
    rw [hu_eq]
    exact Finset.sum_congr rfl fun x _ => (diffNormSq_eq_sum_deltaColumn p x (x + v)).symm
  rw [hsum]
  exact int_shift_mul_R_sq_le_qStart p hS u hu_le R Y

/-- **Lemma 15.2(a), explicit `qStart` form** (`S ≥ 1`, `R ≠ 0`):
`∑_{x ∈ Y} ‖F(x + v) - F(x)‖² ≤ 2304 b'² R⁻² qStart(S, R, Y^{(5 b')})` with `b' = max(b, S)`. -/
theorem shift_le_qStart (p : Pair d L) {S : ℕ} (hS : 1 ≤ S)
    (v : Sites d L) {b : ℝ} (hv : (torusMaxDist v 0 : ℝ) ≤ b)
    {R : ℝ} (hR : R ≠ 0) (Y : Region d L) :
    let b' := max b (S : ℝ)
    ∑ x ∈ Y, ∑ k : Orb d L, sq2 (p.deltaColumn x (x + v) k) ≤
      2304 * b' ^ 2 * R⁻¹ ^ 2 * qStart p S R (thicken d (5 * b') Y) := by
  intro b'
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_ne_zero hR
  have hd_le : (d.toNat : ℝ) ≤ 3 := by cases d <;> norm_num [Dim.toNat]
  have hbase := shift_mul_R_sq_le_qStart p hS v hv R Y
  have hcoef : (768 * (d.toNat : ℝ)) * b' ^ 2 * qStart p S R (thicken d (5 * b') Y) ≤
      2304 * b' ^ 2 * qStart p S R (thicken d (5 * b') Y) := by
    have hnn : 0 ≤ b' ^ 2 * qStart p S R (thicken d (5 * b') Y) :=
      mul_nonneg (sq_nonneg _) (qStart_nonneg p S R _)
    nlinarith
  have hdiv := (le_div_iff₀' hR2_pos).mpr (hbase.trans hcoef)
  refine hdiv.trans (le_of_eq ?_)
  field_simp [hR]

/-- **Lemma 15.2(a), explicit `qBlock` form** for the `m`-th dyadic block of `W : Window`:
with `S = 2^m W.s` and `b' = max(b, S)`,
`∑_{x ∈ Y} ‖F(x + v) - F(x)‖² ≤ 2304 b'² R⁻² qBlock(W, m, R, Y^{(5 b')})`. -/
theorem lemma_15_2_a_explicit (p : Pair d L) (W : Window) (m : ℕ)
    (v : Sites d L) {b : ℝ} (hv : (torusMaxDist v 0 : ℝ) ≤ b)
    {R : ℝ} (hR : R ≠ 0) (Y : Region d L) :
    let b' := max b ((2 ^ m * W.s : ℕ) : ℝ)
    ∑ x ∈ Y, ∑ k : Orb d L, sq2 (p.deltaColumn x (x + v) k) ≤
      2304 * b' ^ 2 * R⁻¹ ^ 2 * qBlock p W m R (thicken d (5 * b') Y) := by
  have hS : 1 ≤ 2 ^ m * W.s := Nat.mul_le_mul Nat.one_le_two_pow W.first
  exact shift_le_qStart p hS v hv hR Y

/-- **Lemma 15.2(a), integer-displacement `qBlock` form**: for `u : Fin d.toNat → ℤ` with
`∀ j, |(u j : ℝ)| ≤ b`. -/
theorem lemma_15_2_a_int_explicit (p : Pair d L) (W : Window) (m : ℕ)
    (u : Fin d.toNat → ℤ) {b : ℝ} (hu : ∀ j : Fin d.toNat, |(u j : ℝ)| ≤ b)
    {R : ℝ} (hR : R ≠ 0) (Y : Region d L) :
    let b' := max b ((2 ^ m * W.s : ℕ) : ℝ)
    ∑ x ∈ Y, ∑ k : Orb d L, sq2 (p.deltaColumn x (x + fun j => (u j : ZMod L)) k) ≤
      2304 * b' ^ 2 * R⁻¹ ^ 2 * qBlock p W m R (thicken d (5 * b') Y) := by
  intro b'
  have hS : 1 ≤ 2 ^ m * W.s := Nat.mul_le_mul Nat.one_le_two_pow W.first
  have hu_nat : ∀ j : Fin d.toNat, ((u j).natAbs : ℝ) ≤ b := by
    intro j
    have hcases : ((u j).natAbs : ℤ) = u j ∨ ((u j).natAbs : ℤ) = -u j := by omega
    rcases hcases with h1 | h1
    · have h2 := congrArg (Int.cast : ℤ → ℝ) h1
      simp only [Int.cast_natCast] at h2
      linarith [le_abs_self (u j : ℝ), hu j]
    · have h2 := congrArg (Int.cast : ℤ → ℝ) h1
      simp only [Int.cast_natCast, Int.cast_neg] at h2
      linarith [neg_le_abs (u j : ℝ), hu j]
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_ne_zero hR
  have hd_le : (d.toNat : ℝ) ≤ 3 := by cases d <;> norm_num [Dim.toNat]
  have hbase := int_shift_mul_R_sq_le_qStart p hS u hu_nat R Y
  have hsum : (∑ x ∈ Y, ∑ k : Orb d L, sq2 (p.deltaColumn x (x + fun j => (u j : ZMod L)) k)) =
      ∑ x ∈ Y, diffNormSq p x (x + fun j => (u j : ZMod L)) :=
    Finset.sum_congr rfl fun x _ => (diffNormSq_eq_sum_deltaColumn p x _).symm
  rw [hsum]
  have hcoef : (768 * (d.toNat : ℝ)) * b' ^ 2 * qStart p (2 ^ m * W.s) R (thicken d (5 * b') Y) ≤
      2304 * b' ^ 2 * qBlock p W m R (thicken d (5 * b') Y) := by
    change (768 * (d.toNat : ℝ)) * b' ^ 2 * qStart p (2 ^ m * W.s) R (thicken d (5 * b') Y) ≤
      2304 * b' ^ 2 * qStart p (2 ^ m * W.s) R (thicken d (5 * b') Y)
    have hnn : 0 ≤ b' ^ 2 * qStart p (2 ^ m * W.s) R (thicken d (5 * b') Y) :=
      mul_nonneg (sq_nonneg _) (qStart_nonneg p _ R _)
    nlinarith
  have hdiv := (le_div_iff₀' hR2_pos).mpr (hbase.trans hcoef)
  refine hdiv.trans (le_of_eq ?_)
  field_simp [hR]

/-- **Lemma 15.2(a)** (existential universal constant `C > 0`, uniform in dimension, period,
window, block index, scale `R > 0`, region `Y`, and displacement `v`):
`∑_{x ∈ Y} ‖F(x + v) - F(x)‖² ≤ C b'² R⁻² q^{(m)}_{Y^{(C b')}}` with `b' = max(b, 2^m W.s)`. -/
theorem lemma_15_2_a (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] (p : Pair d L) (W : Window) (m : ℕ)
        (Y : Region d L) (v : Sites d L) (b R : ℝ),
        0 < R → (torusMaxDist v 0 : ℝ) ≤ b →
        let b' := max b ((2 ^ m * W.s : ℕ) : ℝ)
        ∑ x ∈ Y, ∑ k : Orb d L, sq2 (p.deltaColumn x (x + v) k) ≤
          C * b' ^ 2 * R⁻¹ ^ 2 * qBlock p W m R (thicken d (C * b') Y) := by
  refine ⟨2304, by norm_num, fun L _ p W m Y v b R hR hv => ?_⟩
  intro b'
  have hb'_nn : 0 ≤ b' := (Nat.cast_nonneg _).trans (le_max_right b _)
  refine (lemma_15_2_a_explicit p W m v hv hR.ne' Y).trans ?_
  have hsub : thicken d (5 * b') Y ⊆ thicken d (2304 * b') Y :=
    thicken_mono_radius (by linarith) Y
  exact mul_le_mul_of_nonneg_left (qBlock_mono p W m R hsub) (by positivity)

/-- Two-displacement consequence of Lemma 15.2(a) (used in Case 2 of Lemma 15.3):
for `v₁, v₂ : Sites d L` with `torusMaxDist v₁ 0 ≤ b` and `torusMaxDist v₂ 0 ≤ b`,
`∑_{x ∈ Y} ‖F(x + v₂) - F(x + v₁)‖² ≤ 9216 b'² R⁻² qBlock(W, m, R, Y^{(5 b')})`. -/
theorem lemma_15_2_a_two_shifts_explicit (p : Pair d L) (W : Window) (m : ℕ)
    (v₁ v₂ : Sites d L) {b : ℝ}
    (hv₁ : (torusMaxDist v₁ 0 : ℝ) ≤ b) (hv₂ : (torusMaxDist v₂ 0 : ℝ) ≤ b)
    {R : ℝ} (hR : R ≠ 0) (Y : Region d L) :
    let b' := max b ((2 ^ m * W.s : ℕ) : ℝ)
    ∑ x ∈ Y, ∑ k : Orb d L, sq2 (p.deltaColumn (x + v₁) (x + v₂) k) ≤
      9216 * b' ^ 2 * R⁻¹ ^ 2 * qBlock p W m R (thicken d (5 * b') Y) := by
  intro b'
  have hpt : ∀ x ∈ Y,
      (∑ k : Orb d L, sq2 (p.deltaColumn (x + v₁) (x + v₂) k)) ≤
        2 * (∑ k : Orb d L, sq2 (p.deltaColumn x (x + v₁) k)) +
          2 * (∑ k : Orb d L, sq2 (p.deltaColumn x (x + v₂) k)) := by
    intro x _
    simp only [← diffNormSq_eq_sum_deltaColumn]
    have h1 := diffNormSq_triangle_two p (x + v₁) x (x + v₂)
    rw [diffNormSq_comm p (x + v₁) x] at h1
    exact h1
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hb₁ := lemma_15_2_a_explicit p W m v₁ hv₁ hR Y
  have hb₂ := lemma_15_2_a_explicit p W m v₂ hv₂ hR Y
  linarith

end ShiftBoundPartA

/-! ## Section 5: Lemma 15.2(b) — Rectangular torus boxes and local trace bounds -/

section ShiftBoundPartB

/-! ### Part 5A: Pure 1D interval difference and all-pairs double-sum bounds -/

/-- Sum `∑_{k < m - t} g(k, k + t)` of `t`-shifted differences inside `[0, m)`. -/
def lineShifted (m : ℕ) (g : ℕ → ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m - t), g k (k + t)

lemma lineShifted_nonneg {m : ℕ} {g : ℕ → ℕ → ℝ} (hg : ∀ p q, 0 ≤ g p q) (t : ℕ) :
    0 ≤ lineShifted m g t :=
  Finset.sum_nonneg fun _ _ => hg _ _

private lemma line_term_mul_R_sq_le {m : ℕ} {g : ℕ → ℕ → ℝ} (hg : ∀ p q, 0 ≤ g p q)
    {S t : ℕ} (ht : t ∈ Finset.Ico S (2 * S)) (R : ℝ) :
    R ^ 2 * lineShifted m g t ≤
      4 * (S : ℝ) ^ 2 * ((R / (t : ℝ)) ^ 2 * lineShifted m g t) := by
  rcases Finset.mem_Ico.mp ht with ⟨ht1, ht2⟩
  by_cases hS0 : S = 0
  · subst hS0; simp at ht2
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : 1 ≤ t := Nat.le_trans (Nat.one_le_iff_ne_zero.mpr hS0) ht1
    exact_mod_cast this
  have ht_le : (t : ℝ) ≤ 2 * (S : ℝ) := by exact_mod_cast ht2.le
  have ht_sq : (t : ℝ) ^ 2 ≤ 4 * (S : ℝ) ^ 2 := by nlinarith
  have hident : R ^ 2 * lineShifted m g t =
      (t : ℝ) ^ 2 * ((R / (t : ℝ)) ^ 2 * lineShifted m g t) := by
    rw [← mul_assoc]
    congr 1
    field_simp [ht_pos.ne']
  rw [hident]
  exact mul_le_mul_of_nonneg_right ht_sq
    (mul_nonneg (sq_nonneg _) (lineShifted_nonneg hg t))

private lemma line_short_step_subcase_A {m S s s' : ℕ} {g : ℕ → ℕ → ℝ}
    (hg_nn : ∀ p q, 0 ≤ g p q) (hg_comm : ∀ p q, g p q = g q p)
    (hg_tri : ∀ p q r, g p r ≤ 2 * g p q + 2 * g q r)
    (hs_hi : s < 2 * S) (hs'_le : s' ≤ s) :
    ∑ k ∈ (Finset.range (m - s')).filter (fun k => k + 2 * S ≤ m), g k (k + s') ≤
      2 * lineShifted m g s + 2 * lineShifted m g (s - s') := by
  let A := (Finset.range (m - s')).filter (fun k => k + 2 * S ≤ m)
  have hpt : ∀ k ∈ A,
      g k (k + s') ≤ 2 * g k (k + s) + 2 * g (k + s') ((k + s') + (s - s')) := by
    intro k _
    have hadd : (k + s') + (s - s') = k + s := by omega
    linarith [hg_tri k (k + s) (k + s'), hg_comm (k + s) (k + s'),
      congrArg (g (k + s')) hadd]
  have hsum1 : ∑ k ∈ A, g k (k + s) ≤ lineShifted m g s := by
    have hsub : A ⊆ Finset.range (m - s) := by
      intro k hk
      have h2 := (Finset.mem_filter.mp hk).2
      exact Finset.mem_range.mpr (by omega)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg_nn _ _
  have hsum2 : ∑ k ∈ A, g (k + s') ((k + s') + (s - s')) ≤ lineShifted m g (s - s') := by
    have hinj : Set.InjOn (fun k => k + s') (A : Set ℕ) :=
      fun _ _ _ _ h => Nat.add_right_cancel h
    have himg : A.image (fun k => k + s') ⊆ Finset.range (m - (s - s')) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      have h2 := (Finset.mem_filter.mp hk).2
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_image (f := fun y => g y (y + (s - s'))) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => hg_nn _ _
  have hcomb := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hcomb
  linarith

private lemma line_short_step_subcase_B {m S s s' : ℕ} {g : ℕ → ℕ → ℝ}
    (hg_nn : ∀ p q, 0 ≤ g p q) (hg_comm : ∀ p q, g p q = g q p)
    (hg_tri : ∀ p q r, g p r ≤ 2 * g p q + 2 * g q r)
    (hm4S : 4 * S ≤ m) (hs_hi : s < 2 * S) (hs'_pos : 1 ≤ s') (hs'_le : s' ≤ s) :
    ∑ k ∈ (Finset.range (m - s')).filter (fun k => ¬ (k + 2 * S ≤ m)), g k (k + s') ≤
      2 * lineShifted m g s + 2 * lineShifted m g (s - s') := by
  let B := (Finset.range (m - s')).filter (fun k => ¬ (k + 2 * S ≤ m))
  have hpt : ∀ k ∈ B,
      g k (k + s') ≤
        2 * g (k + s' - s) ((k + s' - s) + s) +
          2 * g (k + s' - s) ((k + s' - s) + (s - s')) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hk_lt, hk_not⟩
    have hk_range := Finset.mem_range.mp hk_lt
    have h1 : (k + s' - s) + s = k + s' := by omega
    have h2 : (k + s' - s) + (s - s') = k := by omega
    have htri := hg_tri k (k + s' - s) (k + s')
    have hcomm := hg_comm k (k + s' - s)
    rw [h1, h2]
    linarith
  have hinj : Set.InjOn (fun k => k + s' - s) (B : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    have h1 := (Finset.mem_filter.mp hk₁).2
    have h2 := (Finset.mem_filter.mp hk₂).2
    omega
  have hsum1 : ∑ k ∈ B, g (k + s' - s) ((k + s' - s) + s) ≤ lineShifted m g s := by
    have himg : B.image (fun k => k + s' - s) ⊆ Finset.range (m - s) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      rcases Finset.mem_filter.mp hk with ⟨hk_lt, hk_not⟩
      have hk_r := Finset.mem_range.mp hk_lt
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_image (f := fun y => g y (y + s)) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => hg_nn _ _
  have hsum2 : ∑ k ∈ B, g (k + s' - s) ((k + s' - s) + (s - s')) ≤ lineShifted m g (s - s') := by
    have himg : B.image (fun k => k + s' - s) ⊆ Finset.range (m - (s - s')) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      rcases Finset.mem_filter.mp hk with ⟨hk_lt, hk_not⟩
      have hk_r := Finset.mem_range.mp hk_lt
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_image (f := fun y => g y (y + (s - s'))) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => hg_nn _ _
  have hcomb := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hcomb
  linarith

private lemma line_short_step_le {m S s' : ℕ} {g : ℕ → ℕ → ℝ}
    (hg_nn : ∀ p q, 0 ≤ g p q) (hg_comm : ∀ p q, g p q = g q p)
    (hg_tri : ∀ p q r, g p r ≤ 2 * g p q + 2 * g q r)
    (hS : 1 ≤ S) (hm4S : 4 * S ≤ m) (hs'_pos : 1 ≤ s') (hs' : s' ≤ max 1 (S / 2))
    (R : ℝ) :
    R ^ 2 * lineShifted m g s' ≤
      96 * (S : ℝ) ^ 2 * dyadicBlockAvg S (fun t => (R / (t : ℝ)) ^ 2 * lineShifted m g t) := by
  let φ : ℕ → ℝ := fun t => (R / (t : ℝ)) ^ 2 * lineShifted m g t
  have hφ_nn : ∀ t, 0 ≤ φ t := fun t => mul_nonneg (sq_nonneg _) (lineShifted_nonneg hg_nn t)
  by_cases hS1 : S = 1
  · subst hS1
    have hs'1 : s' = 1 := by simp at hs'; omega
    subst hs'1
    have h1 := line_term_mul_R_sq_le (m := m) hg_nn (S := 1) (t := 1) (by simp) R
    have havg : dyadicBlockAvg 1 φ = φ 1 := by simp [dyadicBlockAvg]
    rw [havg]
    have hnn := hφ_nn 1
    dsimp only [φ] at hnn ⊢
    push_cast at h1 hnn ⊢
    linarith
  · have hhalf_pos : 1 ≤ S / 2 := by omega
    have hs'_le : s' ≤ S / 2 := by simpa [Nat.max_eq_right hhalf_pos] using hs'
    let J := Finset.Ico (2 * S - S / 2) (2 * S)
    have hJ_card : J.card = S / 2 := by dsimp only [J]; rw [Nat.card_Ico]; omega
    have hJ_pos : (0 : ℝ) < (J.card : ℝ) := by rw [hJ_card]; exact_mod_cast hhalf_pos
    have hS_le_3J : (S : ℝ) ≤ 3 * (J.card : ℝ) := by
      rw [hJ_card]
      have hnat : S ≤ 3 * (S / 2) := by omega
      exact_mod_cast hnat
    have hstep_s : ∀ s ∈ J,
        R ^ 2 * lineShifted m g s' ≤ 16 * (S : ℝ) ^ 2 * φ s + 16 * (S : ℝ) ^ 2 * φ (s - s') := by
      intro s hsJ
      rcases Finset.mem_Ico.mp hsJ with ⟨hs_lo, hs_hi⟩
      have hs_mem : s ∈ Finset.Ico S (2 * S) := Finset.mem_Ico.mpr ⟨by omega, hs_hi⟩
      have hss'_mem : s - s' ∈ Finset.Ico S (2 * S) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range (m - s'))
        (fun k => k + 2 * S ≤ m) (fun k => g k (k + s'))).symm
      have hA := line_short_step_subcase_A (m := m) (S := S) (s := s) (s' := s')
        hg_nn hg_comm hg_tri hs_hi (by omega)
      have hB := line_short_step_subcase_B (m := m) (S := S) (s := s) (s' := s')
        hg_nn hg_comm hg_tri hm4S hs_hi hs'_pos (by omega)
      have h4 : lineShifted m g s' ≤ 4 * lineShifted m g s + 4 * lineShifted m g (s - s') := by
        unfold lineShifted at hA hB ⊢
        linarith
      have hR4 := mul_le_mul_of_nonneg_left h4 (sq_nonneg R)
      have hb1 := line_term_mul_R_sq_le (m := m) hg_nn hs_mem R
      have hb2 := line_term_mul_R_sq_le (m := m) hg_nn hss'_mem R
      dsimp only [φ]
      linarith
    have hJ_sub : J ⊆ Finset.Ico S (2 * S) := fun s hsJ =>
      Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hsJ).1; omega, (Finset.mem_Ico.mp hsJ).2⟩
    have hsum1 : ∑ s ∈ J, φ s ≤ ∑ t ∈ Finset.Ico S (2 * S), φ t :=
      Finset.sum_le_sum_of_subset_of_nonneg hJ_sub fun t _ _ => hφ_nn t
    have hsum2 : ∑ s ∈ J, φ (s - s') ≤ ∑ t ∈ Finset.Ico S (2 * S), φ t := by
      have hinj : Set.InjOn (fun s => s - s') (J : Set ℕ) := by
        intro s₁ hs₁ s₂ hs₂ heq; dsimp only at heq
        have := (Finset.mem_Ico.mp hs₁).1; have := (Finset.mem_Ico.mp hs₂).1; omega
      have himg : J.image (fun s => s - s') ⊆ Finset.Ico S (2 * S) := by
        intro t ht; rcases Finset.mem_image.mp ht with ⟨s, hsJ, rfl⟩
        rcases Finset.mem_Ico.mp hsJ with ⟨_, _⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      rw [← Finset.sum_image (f := φ) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg fun t _ _ => hφ_nn t
    have hJ_sum := Finset.sum_le_sum hstep_s
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at hJ_sum
    have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
    have htot : ∑ t ∈ Finset.Ico S (2 * S), φ t = (S : ℝ) * dyadicBlockAvg S φ := by
      unfold dyadicBlockAvg; field_simp [hS_pos.ne']
    have havg_nn : 0 ≤ dyadicBlockAvg S φ := dyadicBlockAvg_nonneg fun t _ => hφ_nn t
    have h32 : (J.card : ℝ) * (R ^ 2 * lineShifted m g s') ≤
        32 * (S : ℝ) ^ 3 * dyadicBlockAvg S φ := by
      nlinarith [hJ_sum, hsum1, hsum2, htot]
    have h96 : 32 * (S : ℝ) ^ 3 * dyadicBlockAvg S φ ≤
        (J.card : ℝ) * (96 * (S : ℝ) ^ 2 * dyadicBlockAvg S φ) := by
      have hmul := mul_le_mul_of_nonneg_right hS_le_3J
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 32 * (S : ℝ) ^ 2) havg_nn)
      linarith
    exact le_of_mul_le_mul_left (h32.trans h96) hJ_pos

private lemma line_upper_row_sum_le {m M r p : ℕ} {g : ℕ → ℕ → ℝ}
    (hg_nn : ∀ a b, 0 ≤ g a b) (hg_self : ∀ a, g a a = 0) :
    ∑ q ∈ Finset.range m,
        (if p ≤ q then g (min q (p + r * M)) (min q (p + (r + 1) * M)) else 0) ≤
      (m : ℝ) * (if p + r * M + M < m then g (p + r * M) (p + r * M + M) else 0) +
        ∑ s' ∈ Finset.Ico 1 M,
          (if p + r * M + s' < m then g (p + r * M) (p + r * M + s') else 0) := by
  let term : ℕ → ℝ := fun q =>
    if p ≤ q then g (min q (p + r * M)) (min q (p + (r + 1) * M)) else 0
  have hsplit1 := (Finset.sum_filter_add_sum_filter_not (Finset.range m)
    (fun q => q ≤ p + r * M) term).symm
  have hzero : ∑ q ∈ (Finset.range m).filter (fun q => q ≤ p + r * M), term q = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    have hle := (Finset.mem_filter.mp hq).2
    dsimp only [term]
    split_ifs with hpq
    · have h1 : min q (p + r * M) = q := Nat.min_eq_left hle
      have h2 : min q (p + (r + 1) * M) = q := Nat.min_eq_left (hle.trans (by rw [add_mul]; omega))
      rw [h1, h2, hg_self]
    · rfl
  let Rest := (Finset.range m).filter (fun q => ¬ (q ≤ p + r * M))
  have hsplit2 := (Finset.sum_filter_add_sum_filter_not Rest
    (fun q => p + (r + 1) * M ≤ q) term).symm
  have hfar : ∑ q ∈ Rest.filter (fun q => p + (r + 1) * M ≤ q), term q ≤
      (m : ℝ) * (if p + r * M + M < m then g (p + r * M) (p + r * M + M) else 0) := by
    have hpt : ∀ q ∈ Rest.filter (fun q => p + (r + 1) * M ≤ q),
        term q ≤ (if p + r * M + M < m then g (p + r * M) (p + r * M + M) else 0) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqR, hge⟩
      have hlt_m := Finset.mem_range.mp (Finset.mem_filter.mp hqR).1
      have hge' : p + r * M + M ≤ q := by rw [add_mul, one_mul] at hge; omega
      have hpq : p ≤ q := by omega
      have hlt' : p + r * M + M < m := by omega
      dsimp only [term]
      rw [ite_eq_left_iff.mpr fun h => (h hpq).elim,
        ite_eq_left_iff.mpr fun h => (h hlt').elim,
        Nat.min_eq_right (by omega),
        Nat.min_eq_right hge]
      rw [show p + (r + 1) * M = p + r * M + M by rw [add_mul, one_mul, add_assoc]]
    have hcard : ((Rest.filter (fun q => p + (r + 1) * M ≤ q)).card : ℝ) ≤ (m : ℝ) := by
      have hsub : Rest.filter (fun q => p + (r + 1) * M ≤ q) ⊆ Finset.range m :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hle_nat := (Finset.card_le_card hsub).trans (Finset.card_range m).le
      exact_mod_cast hle_nat
    have hval_nn : 0 ≤ (if p + r * M + M < m then g (p + r * M) (p + r * M + M) else 0) := by
      split <;> [exact hg_nn _ _; exact le_rfl]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard hval_nn
  let Mid := Rest.filter (fun q => ¬ (p + (r + 1) * M ≤ q))
  have hmid : ∑ q ∈ Mid, term q ≤
      ∑ s' ∈ Finset.Ico 1 M,
        (if p + r * M + s' < m then g (p + r * M) (p + r * M + s') else 0) := by
    let f_s : ℕ → ℝ := fun s' =>
      if p + r * M + s' < m then g (p + r * M) (p + r * M + s') else 0
    have hrew : ∑ q ∈ Mid, term q = ∑ q ∈ Mid, f_s (q - (p + r * M)) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rcases Finset.mem_filter.mp hq with ⟨hqR, hnot_ge⟩
      rcases Finset.mem_filter.mp hqR with ⟨hq_m, hgt⟩
      have hlt_m := Finset.mem_range.mp hq_m
      have hlt_step : q < p + r * M + M := by rw [add_mul, one_mul] at hnot_ge; omega
      have hpq : p ≤ q := by omega
      have hq_eq : p + r * M + (q - (p + r * M)) = q := by omega
      dsimp only [term, f_s]
      rw [ite_eq_left_iff.mpr fun h => (h hpq).elim, hq_eq,
        ite_eq_left_iff.mpr fun h => (h hlt_m).elim,
        Nat.min_eq_right (by omega),
        Nat.min_eq_left (by rw [add_mul, one_mul]; omega)]
    have hinj : Set.InjOn (fun q => q - (p + r * M)) (Mid : Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ heq; dsimp only at heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
      omega
    have himg : Mid.image (fun q => q - (p + r * M)) ⊆ Finset.Ico 1 M := by
      intro s' hs'
      rcases Finset.mem_image.mp hs' with ⟨q, hq, rfl⟩
      rcases Finset.mem_filter.mp hq with ⟨hqR, hnot_ge⟩
      have hgt := (Finset.mem_filter.mp hqR).2
      rw [add_mul, one_mul] at hnot_ge
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [hrew, ← Finset.sum_image (f := f_s) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun s' _ _ => by
      dsimp only [f_s]; split <;> [exact hg_nn _ _; exact le_rfl]
  linarith

private lemma line_shifted_p_sum_le {m offset s' : ℕ} {g : ℕ → ℕ → ℝ}
    (hg_nn : ∀ a b, 0 ≤ g a b) :
    ∑ p ∈ Finset.range m,
        (if p + offset + s' < m then g (p + offset) (p + offset + s') else 0) ≤
      lineShifted m g s' := by
  let P_ok := (Finset.range m).filter (fun p => p + offset + s' < m)
  have h1 : ∑ p ∈ Finset.range m,
        (if p + offset + s' < m then g (p + offset) (p + offset + s') else 0) =
      ∑ p ∈ P_ok, g (p + offset) ((p + offset) + s') := by
    rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun p => p + offset) (P_ok : Set ℕ) :=
    fun _ _ _ _ h => Nat.add_right_cancel h
  have himg : P_ok.image (fun p => p + offset) ⊆ Finset.range (m - s') := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    have hlt := (Finset.mem_filter.mp hp).2
    exact Finset.mem_range.mpr (by omega)
  rw [h1, ← Finset.sum_image (f := fun k => g k (k + s')) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => hg_nn _ _

private lemma line_double_sum_symm_le (m : ℕ) {g : ℕ → ℕ → ℝ}
    (hg_nn : ∀ a b, 0 ≤ g a b) (hg_comm : ∀ a b, g a b = g b a) :
    ∑ p ∈ Finset.range m, ∑ q ∈ Finset.range m, g p q ≤
      2 * ∑ p ∈ Finset.range m, ∑ q ∈ Finset.range m, (if p ≤ q then g p q else 0) := by
  have hpt : ∀ p ∈ Finset.range m, ∀ q ∈ Finset.range m,
      g p q ≤ (if p ≤ q then g p q else 0) + (if q ≤ p then g p q else 0) := by
    intro p _ q _
    rcases le_total p q with hpq | hqp
    · simp only [hpq, ↓reduceIte]
      exact le_add_of_nonneg_right (by split <;> [exact hg_nn _ _; exact le_rfl])
    · simp only [hqp, ↓reduceIte]
      exact le_add_of_nonneg_left (by split <;> [exact hg_nn _ _; exact le_rfl])
  have hsum : ∑ p ∈ Finset.range m, ∑ q ∈ Finset.range m, g p q ≤
      (∑ p ∈ Finset.range m, ∑ q ∈ Finset.range m, if p ≤ q then g p q else 0) +
        ∑ p ∈ Finset.range m, ∑ q ∈ Finset.range m, if q ≤ p then g p q else 0 := by
    refine (Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpt p hp q hq).trans ?_
    simp only [Finset.sum_add_distrib, le_rfl]
  have hswap : (∑ p ∈ Finset.range m, ∑ q ∈ Finset.range m, if q ≤ p then g p q else 0) =
      ∑ q ∈ Finset.range m, ∑ p ∈ Finset.range m, if q ≤ p then g q p else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rw [hg_comm p q]
  linarith

private lemma line_double_sum_le {m S : ℕ} {g : ℕ → ℕ → ℝ}
    (hg_nn : ∀ a b, 0 ≤ g a b) (hg_self : ∀ a, g a a = 0)
    (hg_comm : ∀ a b, g a b = g b a)
    (hg_tri : ∀ a b c, g a c ≤ 2 * g a b + 2 * g b c)
    (hg_chain : ∀ (c : ℕ → ℕ) (N : ℕ),
      g (c 0) (c N) ≤ (N : ℝ) * ∑ r ∈ Finset.range N, g (c r) (c (r + 1)))
    (hS : 1 ≤ S) (hm4S : 4 * S ≤ m) (R : ℝ) :
    R ^ 2 * ((1 / (m : ℝ)) * ∑ p ∈ Finset.range m, ∑ q ∈ Finset.range m, g p q) ≤
      6144 * (m : ℝ) ^ 2 *
        dyadicBlockAvg S (fun t => (R / (t : ℝ)) ^ 2 * lineShifted m g t) := by
  let M : ℕ := max 1 (S / 2)
  have hM_pos : 1 ≤ M := le_max_left 1 (S / 2)
  have hM_le_S : M ≤ S := by dsimp only [M]; omega
  let N : ℕ := m / M + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hupper_chain : ∀ p ∈ Finset.range m, ∀ q ∈ Finset.range m,
      (if p ≤ q then g p q else 0) ≤
        (N : ℝ) * ∑ r ∈ Finset.range N,
          (if p ≤ q then g (min q (p + r * M)) (min q (p + (r + 1) * M)) else 0) := by
    intro p _ q hq_mem
    have hqm : q < m := Finset.mem_range.mp hq_mem
    by_cases hpq : p ≤ q
    · simp only [hpq, ↓reduceIte]
      have h0 : min q (p + 0 * M) = p := by simp [Nat.min_eq_right hpq]
      have hN : min q (p + N * M) = q := by
        apply Nat.min_eq_left
        dsimp only [N]
        have hdiv := Nat.div_add_mod m M
        have hmod := Nat.mod_lt m hM_pos
        nlinarith
      have hc := hg_chain (fun r => min q (p + r * M)) N
      rwa [h0, hN] at hc
    · simp [hpq]
  have hr_sum : ∀ r ∈ Finset.range N,
      ∑ p ∈ Finset.range m, ∑ q ∈ Finset.range m,
          (if p ≤ q then g (min q (p + r * M)) (min q (p + (r + 1) * M)) else 0) ≤
        (m : ℝ) * lineShifted m g M + ∑ s' ∈ Finset.Ico 1 M, lineShifted m g s' := by
    intro r _
    calc
      (∑ p ∈ Finset.range m, ∑ q ∈ Finset.range m,
          (if p ≤ q then g (min q (p + r * M)) (min q (p + (r + 1) * M)) else 0))
        ≤ ∑ p ∈ Finset.range m,
            ((m : ℝ) * (if p + r * M + M < m then g (p + r * M) (p + r * M + M) else 0) +
              ∑ s' ∈ Finset.Ico 1 M,
                (if p + r * M + s' < m then g (p + r * M) (p + r * M + s') else 0)) :=
          Finset.sum_le_sum fun p _ => line_upper_row_sum_le hg_nn hg_self
      _ = (m : ℝ) * (∑ p ∈ Finset.range m,
            if p + r * M + M < m then g (p + r * M) (p + r * M + M) else 0) +
            ∑ s' ∈ Finset.Ico 1 M, ∑ p ∈ Finset.range m,
              (if p + r * M + s' < m then g (p + r * M) (p + r * M + s') else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (m : ℝ) * lineShifted m g M + ∑ s' ∈ Finset.Ico 1 M, lineShifted m g s' :=
          add_le_add
            (mul_le_mul_of_nonneg_left (line_shifted_p_sum_le hg_nn) (Nat.cast_nonneg m))
            (Finset.sum_le_sum fun s' _ => line_shifted_p_sum_le hg_nn)
  have hupper_tot : ∑ p ∈ Finset.range m, ∑ q ∈ Finset.range m, (if p ≤ q then g p q else 0) ≤
      (N : ℝ) ^ 2 * ((m : ℝ) * lineShifted m g M + ∑ s' ∈ Finset.Ico 1 M, lineShifted m g s') := by
    have h1 : ∑ p ∈ Finset.range m, ∑ q ∈ Finset.range m, (if p ≤ q then g p q else 0) ≤
        (N : ℝ) * ∑ r ∈ Finset.range N, ∑ p ∈ Finset.range m, ∑ q ∈ Finset.range m,
          (if p ≤ q then g (min q (p + r * M)) (min q (p + (r + 1) * M)) else 0) := by
      refine (Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq =>
        hupper_chain p hp q hq).trans (le_of_eq ?_)
      simp_rw [← Finset.mul_sum]
      congr 1
      calc
        (∑ p ∈ Finset.range m, ∑ q ∈ Finset.range m, ∑ r ∈ Finset.range N,
            if p ≤ q then g (min q (p + r * M)) (min q (p + (r + 1) * M)) else 0)
          = ∑ p ∈ Finset.range m, ∑ r ∈ Finset.range N, ∑ q ∈ Finset.range m,
              if p ≤ q then g (min q (p + r * M)) (min q (p + (r + 1) * M)) else 0 :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ r ∈ Finset.range N, ∑ p ∈ Finset.range m, ∑ q ∈ Finset.range m,
              if p ≤ q then g (min q (p + r * M)) (min q (p + (r + 1) * M)) else 0 :=
            Finset.sum_comm
    have h2 : ∑ r ∈ Finset.range N, ∑ p ∈ Finset.range m, ∑ q ∈ Finset.range m,
          (if p ≤ q then g (min q (p + r * M)) (min q (p + (r + 1) * M)) else 0) ≤
        (N : ℝ) * ((m : ℝ) * lineShifted m g M + ∑ s' ∈ Finset.Ico 1 M, lineShifted m g s') := by
      refine (Finset.sum_le_sum hr_sum).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)).trans (le_of_eq (by ring)))
  let B_avg := dyadicBlockAvg S (fun t => (R / (t : ℝ)) ^ 2 * lineShifted m g t)
  have hB_nn : 0 ≤ B_avg :=
    dyadicBlockAvg_nonneg fun t _ => mul_nonneg (sq_nonneg _) (lineShifted_nonneg hg_nn t)
  have hM_bound : R ^ 2 * lineShifted m g M ≤ 96 * (S : ℝ) ^ 2 * B_avg :=
    line_short_step_le hg_nn hg_comm hg_tri hS hm4S hM_pos le_rfl R
  have hIco_bound : R ^ 2 * (∑ s' ∈ Finset.Ico 1 M, lineShifted m g s') ≤
      (m : ℝ) * (96 * (S : ℝ) ^ 2 * B_avg) := by
    rw [Finset.mul_sum]
    have hs'_b : ∀ s' ∈ Finset.Ico 1 M, R ^ 2 * lineShifted m g s' ≤ 96 * (S : ℝ) ^ 2 * B_avg :=
      fun s' hs' => line_short_step_le hg_nn hg_comm hg_tri hS hm4S
        (Finset.mem_Ico.mp hs').1 (Finset.mem_Ico.mp hs').2.le R
    have hcard_le : ((Finset.Ico 1 M).card : ℝ) ≤ (m : ℝ) := by
      rw [Nat.card_Ico]
      have : M - 1 ≤ m := by omega
      exact_mod_cast this
    refine (Finset.sum_le_sum hs'_b).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
  have hNS_sq : (N : ℝ) ^ 2 * (S : ℝ) ^ 2 ≤ 16 * (m : ℝ) ^ 2 := by
    have hS_le_3M : (S : ℝ) ≤ 3 * (M : ℝ) := by
      have : S ≤ 3 * M := by dsimp only [M]; omega
      exact_mod_cast this
    have hqM : ((m / M : ℕ) : ℝ) * (M : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self m M
    have hS_le_m4 : 4 * (S : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4S
    have hNS : (N : ℝ) * (S : ℝ) ≤ 4 * (m : ℝ) := by
      have hN_cast : (N : ℝ) = ((m / M : ℕ) : ℝ) + 1 := by exact_mod_cast rfl
      have h1 := mul_le_mul_of_nonneg_left hS_le_3M (Nat.cast_nonneg (m / M))
      rw [hN_cast, add_mul, one_mul]
      linarith
    have hnn : 0 ≤ (N : ℝ) * (S : ℝ) := by positivity
    have hsq := mul_le_mul hNS hNS hnn (by positivity)
    nlinarith
  have hsym := line_double_sum_symm_le m hg_nn hg_comm
  have htot_R : R ^ 2 * ((1 / (m : ℝ)) * ∑ p ∈ Finset.range m, ∑ q ∈ Finset.range m, g p q) ≤
      (2 * (N : ℝ) ^ 2) * (192 * (S : ℝ) ^ 2 * B_avg) := by
    have h1 : (1 / (m : ℝ)) * (R ^ 2 * ((m : ℝ) * lineShifted m g M +
        ∑ s' ∈ Finset.Ico 1 M, lineShifted m g s')) ≤ 192 * (S : ℝ) ^ 2 * B_avg := by
      rw [mul_add, mul_left_comm (R ^ 2) (m : ℝ)]
      have hMm := mul_le_mul_of_nonneg_left hM_bound (Nat.cast_nonneg m)
      have hdiv : (1 / (m : ℝ)) * ((m : ℝ) * (R ^ 2 * lineShifted m g M) +
          R ^ 2 * ∑ s' ∈ Finset.Ico 1 M, lineShifted m g s') ≤
          (1 / (m : ℝ)) * ((m : ℝ) * (192 * (S : ℝ) ^ 2 * B_avg)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
      refine hdiv.trans (le_of_eq ?_)
      field_simp [hm_pos.ne']
    have h2 : R ^ 2 * ((1 / (m : ℝ)) * ∑ p ∈ Finset.range m, ∑ q ∈ Finset.range m, g p q) ≤
        (2 * (N : ℝ) ^ 2) * ((1 / (m : ℝ)) * (R ^ 2 * ((m : ℝ) * lineShifted m g M +
          ∑ s' ∈ Finset.Ico 1 M, lineShifted m g s'))) := by
      have hcomb : ∑ p ∈ Finset.range m, ∑ q ∈ Finset.range m, g p q ≤
          2 * (N : ℝ) ^ 2 * ((m : ℝ) * lineShifted m g M +
            ∑ s' ∈ Finset.Ico 1 M, lineShifted m g s') := by
        linarith [hsym, hupper_tot]
      have h3 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 1 / (m : ℝ))) (sq_nonneg R)
      exact h3.trans (le_of_eq (by ring))
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hfinal : (2 * (N : ℝ) ^ 2) * (192 * (S : ℝ) ^ 2 * B_avg) ≤
      6144 * (m : ℝ) ^ 2 * B_avg := by
    have hmul := mul_le_mul_of_nonneg_right hNS_sq hB_nn
    nlinarith
  exact htot_R.trans hfinal

/-! ### Part 5B: 1D torus lines (both non-wrapping segments and full periodic circles) -/

section TorusLines
variable {d : Dim} {L : ℕ} [NeZero L]

/-- One-dimensional segment `{x₀ + k e_a : 0 ≤ k < m}` on `Sites d L`. -/
def torusLine (x₀ : Sites d L) (a : Fin d.toNat) (m : ℕ) : Region d L :=
  (Finset.range m).image (fun k : ℕ => x₀ + Pi.single a (k : ZMod L))

omit [NeZero L] in
lemma torusLine_injOn (x₀ : Sites d L) (a : Fin d.toNat) {m : ℕ} (hm : m ≤ L) :
    Set.InjOn (fun k : ℕ => x₀ + Pi.single a (k : ZMod L)) (Finset.range m) := by
  intro k₁ hk₁ k₂ hk₂ heq
  dsimp only at heq
  have hlt₁ : k₁ < L := (Finset.mem_range.mp hk₁).trans_le hm
  have hlt₂ : k₂ < L := (Finset.mem_range.mp hk₂).trans_le hm
  have hsingle := add_left_cancel heq
  have hcoord : (k₁ : ZMod L) = (k₂ : ZMod L) := by
    simpa using congrFun hsingle a
  have hval := congrArg ZMod.val hcoord
  rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval

omit [NeZero L] in
private lemma lineShifted_le_abstractShifted {D : Sites d L → Sites d L → ℝ}
    (hD_nn : ∀ x y, 0 ≤ D x y) (x₀ : Sites d L) (a : Fin d.toNat)
    {m : ℕ} (hm : m ≤ L) (R : ℝ) (t : ℕ) :
    (R / (t : ℝ)) ^ 2 *
        lineShifted m (fun k₁ k₂ =>
          D (x₀ + Pi.single a (k₁ : ZMod L)) (x₀ + Pi.single a (k₂ : ZMod L))) t ≤
      abstractShifted D (torusLine x₀ a m) R a t := by
  unfold abstractShifted lineShifted
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  by_cases htm : m ≤ t
  · have hzero : m - t = 0 := Nat.sub_eq_zero_of_le htm
    rw [hzero, Finset.range_zero, Finset.sum_empty]
    exact Finset.sum_nonneg fun x _ => by
      dsimp only; split_ifs <;> [exact hD_nn _ _; exact le_rfl]
  · have hinj_sub : Set.InjOn (fun k : ℕ => x₀ + Pi.single a (k : ZMod L))
        (Finset.range (m - t)) :=
      (torusLine_injOn x₀ a hm).mono (Finset.coe_subset.mpr (Finset.range_mono (Nat.sub_le m t)))
    let T := torusLine x₀ a m
    let g_T : Sites d L → ℝ := fun x =>
      if x + Pi.single a (t : ZMod L) ∈ T then D x (x + Pi.single a (t : ZMod L)) else 0
    have hrew : (∑ k ∈ Finset.range (m - t),
          D (x₀ + Pi.single a (k : ZMod L)) (x₀ + Pi.single a (((k + t : ℕ) : ZMod L)))) =
        ∑ k ∈ Finset.range (m - t), g_T (x₀ + Pi.single a (k : ZMod L)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < m - t := Finset.mem_range.mp hk
      have hadd : (x₀ + Pi.single a (k : ZMod L)) + Pi.single a (t : ZMod L) =
          x₀ + Pi.single a (((k + t : ℕ) : ZMod L)) := by
        rw [add_assoc, ← Pi.single_add, Nat.cast_add]
      have hmem : (x₀ + Pi.single a (k : ZMod L)) + Pi.single a (t : ZMod L) ∈ T := by
        rw [hadd]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
      dsimp only [g_T]
      rw [ite_eq_left_iff.mpr fun h => (h hmem).elim, hadd]
    have himg : (Finset.range (m - t)).image (fun k : ℕ => x₀ + Pi.single a (k : ZMod L)) ⊆ T :=
      Finset.image_subset_image (Finset.range_mono (Nat.sub_le m t))
    rw [hrew, ← Finset.sum_image (f := g_T) hinj_sub]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun x _ _ => by
      dsimp only [g_T]; split <;> [exact hD_nn _ _; exact le_rfl]

private lemma torusLine_full_eq_univ_image (x₀ : Sites d L) (a : Fin d.toNat) :
    torusLine x₀ a L = Finset.univ.image (fun w : ZMod L => x₀ + Pi.single a w) := by
  ext y
  simp only [torusLine, Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, _, rfl⟩
    exact ⟨(k : ZMod L), rfl⟩
  · rintro ⟨w, rfl⟩
    refine ⟨w.val, ZMod.val_lt w, ?_⟩
    rw [ZMod.natCast_zmod_val]

private lemma torusLine_full_closed_add (x₀ : Sites d L) (a : Fin d.toNat)
    {y : Sites d L} (hy : y ∈ torusLine x₀ a L) (w : ZMod L) :
    y + Pi.single a w ∈ torusLine x₀ a L := by
  rw [torusLine_full_eq_univ_image] at hy ⊢
  rcases Finset.mem_image.mp hy with ⟨w₀, _, rfl⟩
  refine Finset.mem_image.mpr ⟨w₀ + w, Finset.mem_univ _, ?_⟩
  rw [add_assoc, ← Pi.single_add]

private lemma torusLine_full_closed_sub (x₀ : Sites d L) (a : Fin d.toNat)
    {y : Sites d L} (hy : y ∈ torusLine x₀ a L) (w : ZMod L) :
    y - Pi.single a w ∈ torusLine x₀ a L := by
  simpa only [sub_eq_add_neg, ← Pi.single_neg] using torusLine_full_closed_add x₀ a hy (-w)

omit [NeZero L] in
private lemma sum_abstractShifted_le {ι : Type*} {D : Sites d L → Sites d L → ℝ}
    (hD_nn : ∀ x y, 0 ≤ D x y) (s : Finset ι) (f : ι → Region d L) (Y : Region d L)
    (hd : (s : Set ι).PairwiseDisjoint f) (hsub : ∀ i ∈ s, f i ⊆ Y)
    (R : ℝ) (a : Fin d.toNat) (t : ℕ) :
    ∑ i ∈ s, abstractShifted D (f i) R a t ≤ abstractShifted D Y R a t := by
  unfold abstractShifted
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  let g_Y : Sites d L → ℝ := fun x =>
    if x + Pi.single a (t : ZMod L) ∈ Y then D x (x + Pi.single a (t : ZMod L)) else 0
  have hle_i : ∀ i ∈ s,
      (∑ x ∈ f i, if x + Pi.single a (t : ZMod L) ∈ f i then
        D x (x + Pi.single a (t : ZMod L)) else 0) ≤
        ∑ x ∈ f i, g_Y x := by
    intro i hi
    refine Finset.sum_le_sum fun x _ => ?_
    dsimp only [g_Y]
    by_cases hmem : x + Pi.single a (t : ZMod L) ∈ f i
    · have hmemY : x + Pi.single a (t : ZMod L) ∈ Y := hsub i hi hmem
      simp [hmem, hmemY]
    · simp only [hmem, ↓reduceIte]
      split_ifs <;> [exact hD_nn _ _; exact le_rfl]
  refine (Finset.sum_le_sum hle_i).trans ?_
  rw [← Finset.sum_biUnion hd]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hsub) fun x _ _ => by
    dsimp only [g_Y]; split_ifs <;> [exact hD_nn _ _; exact le_rfl]

private lemma torusLine_circle_double_sum_eq (D : Sites d L → Sites d L → ℝ)
    (x₀ : Sites d L) (a : Fin d.toNat) :
    (∑ k₁ ∈ Finset.range L, ∑ k₂ ∈ Finset.range L,
        D (x₀ + Pi.single a (k₁ : ZMod L)) (x₀ + Pi.single a (k₂ : ZMod L))) =
      ∑ w : ZMod L, ∑ y ∈ torusLine x₀ a L, D y (y + Pi.single a w) := by
  let C_set := torusLine x₀ a L
  have hinj_L := torusLine_injOn x₀ a le_rfl
  have hinner : ∀ y : Sites d L,
      (∑ k₂ ∈ Finset.range L, D y (x₀ + Pi.single a (k₂ : ZMod L))) =
        ∑ y' ∈ C_set, D y y' := by
    intro y
    exact (Finset.sum_image (f := fun y' => D y y') hinj_L).symm
  have h1 : (∑ k₁ ∈ Finset.range L, ∑ k₂ ∈ Finset.range L,
        D (x₀ + Pi.single a (k₁ : ZMod L)) (x₀ + Pi.single a (k₂ : ZMod L))) =
      ∑ y ∈ C_set, ∑ y' ∈ C_set, D y y' := by
    simp_rw [hinner]
    exact (Finset.sum_image (f := fun y => ∑ y' ∈ C_set, D y y') hinj_L).symm
  rw [h1]
  have hrow : ∀ y ∈ C_set,
      (∑ y' ∈ C_set, D y y') = ∑ w : ZMod L, D y (y + Pi.single a w) := by
    intro y hy
    have himg_y : Finset.univ.image (fun w : ZMod L => y + Pi.single a w) = C_set := by
      ext z
      constructor
      · intro hz
        rcases Finset.mem_image.mp hz with ⟨w, _, rfl⟩
        exact torusLine_full_closed_add x₀ a hy w
      · intro hz
        dsimp only [C_set] at hy hz
        rw [torusLine_full_eq_univ_image] at hy hz
        rcases Finset.mem_image.mp hy with ⟨w₁, _, rfl⟩
        rcases Finset.mem_image.mp hz with ⟨w₂, _, rfl⟩
        refine Finset.mem_image.mpr ⟨w₂ - w₁, Finset.mem_univ _, ?_⟩
        rw [add_assoc, ← Pi.single_add, add_sub_cancel]
    have hinj_w : Set.InjOn (fun w : ZMod L => y + Pi.single a w)
        ((Finset.univ : Finset (ZMod L)) : Set (ZMod L)) := by
      intro w₁ _ w₂ _ heq
      simpa using congrFun (add_left_cancel heq) a
    rw [← himg_y, Finset.sum_image (f := fun y' => D y y') hinj_w]
  rw [Finset.sum_congr rfl hrow, Finset.sum_comm]

private lemma torusLine_circle_shift_le {D : Sites d L → Sites d L → ℝ}
    (hD_nn : ∀ x y, 0 ≤ D x y) (hD_self : ∀ x, D x x = 0)
    (hD_comm : ∀ x y, D x y = D y x)
    (hD_tri : ∀ x y z, D x z ≤ 2 * D x y + 2 * D y z)
    (hD_chain : ∀ (c : ℕ → Sites d L) (N : ℕ),
      D (c 0) (c N) ≤ (N : ℝ) * ∑ r ∈ Finset.range N, D (c r) (c (r + 1)))
    (x₀ : Sites d L) (a : Fin d.toNat) {S : ℕ} (hS : 1 ≤ S)
    {b : ℝ} (hSb : 4 * (S : ℝ) ≤ b) (hLb : (L : ℝ) ≤ 2 * b)
    (R : ℝ) (w : ZMod L) :
    R ^ 2 * (∑ y ∈ torusLine x₀ a L, D y (y + Pi.single a w)) ≤
      3072 * b ^ 2 * dyadicBlockAvg S (abstractShifted D (torusLine x₀ a L) R a) := by
  let C_set := torusLine x₀ a L
  let u : ℤ := windowCoord w
  have hu_cast : (u : ZMod L) = w := windowCoord_cast_zmod w
  have hu_le : (u.natAbs : ℝ) ≤ 2 * b := by
    have h1 : u.natAbs ≤ L := by
      rw [natAbs_windowCoord_eq]
      exact (min_le_left _ _).trans (ZMod.val_lt w).le
    exact (Nat.cast_le.mpr h1).trans hLb
  have hmax : max (2 * b) (S : ℝ) = 2 * b :=
    max_eq_left (by have : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S; linarith)
  rw [← hu_cast]
  have hraw := abstract_single_axis_int_shift_le hD_nn hD_self hD_comm hD_tri hD_chain
    hS a u hu_le R
    (Z₁ := C_set) (Z_neg := C_set) (Z₂ := C_set)
    (fun z hz t _ => torusLine_full_closed_add x₀ a hz (t : ZMod L))
    (fun z hz t _ => torusLine_full_closed_sub x₀ a hz (t : ZMod L))
    Finset.Subset.rfl
    (fun y hy t _ => torusLine_full_closed_add x₀ a hy (t : ZMod L))
    (fun y hy s' _ => torusLine_full_closed_sub x₀ a hy (s' : ZMod L))
    Finset.Subset.rfl
    (fun y hy t _ => torusLine_full_closed_add x₀ a hy (t : ZMod L))
  rw [hmax] at hraw
  exact hraw.trans (le_of_eq (by ring))

private lemma torusLine_circle_double_sum_le {D : Sites d L → Sites d L → ℝ}
    (hD_nn : ∀ x y, 0 ≤ D x y) (hD_self : ∀ x, D x x = 0)
    (hD_comm : ∀ x y, D x y = D y x)
    (hD_tri : ∀ x y z, D x z ≤ 2 * D x y + 2 * D y z)
    (hD_chain : ∀ (c : ℕ → Sites d L) (N : ℕ),
      D (c 0) (c N) ≤ (N : ℝ) * ∑ r ∈ Finset.range N, D (c r) (c (r + 1)))
    (x₀ : Sites d L) (a : Fin d.toNat) {S : ℕ} (hS : 1 ≤ S)
    {b : ℝ} (hSb : 4 * (S : ℝ) ≤ b) (hLb : (L : ℝ) ≤ 2 * b) (R : ℝ) :
    R ^ 2 * ((1 / (L : ℝ)) * ∑ k₁ ∈ Finset.range L, ∑ k₂ ∈ Finset.range L,
        D (x₀ + Pi.single a (k₁ : ZMod L)) (x₀ + Pi.single a (k₂ : ZMod L))) ≤
      24576 * b ^ 2 * dyadicBlockAvg S (abstractShifted D (torusLine x₀ a L) R a) := by
  let C_set := torusLine x₀ a L
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have havg_nn : 0 ≤ dyadicBlockAvg S (abstractShifted D C_set R a) :=
    dyadicBlockAvg_nonneg fun t _ => abstractShifted_nonneg hD_nn C_set R a t
  rw [torusLine_circle_double_sum_eq D x₀ a]
  have hR_in : R ^ 2 * ((1 / (L : ℝ)) * ∑ w : ZMod L, ∑ y ∈ C_set, D y (y + Pi.single a w)) =
      (1 / (L : ℝ)) * ∑ w : ZMod L, (R ^ 2 * ∑ y ∈ C_set, D y (y + Pi.single a w)) := by
    rw [mul_left_comm, Finset.mul_sum]
  rw [hR_in]
  have hsum_w : (∑ w : ZMod L, (R ^ 2 * ∑ y ∈ C_set, D y (y + Pi.single a w))) ≤
      (L : ℝ) * (3072 * b ^ 2 * dyadicBlockAvg S (abstractShifted D C_set R a)) := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun w _ =>
      torusLine_circle_shift_le hD_nn hD_self hD_comm hD_tri hD_chain x₀ a hS hSb hLb R w).trans
      (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have h1 : (1 / (L : ℝ)) * (∑ w : ZMod L, (R ^ 2 * ∑ y ∈ C_set, D y (y + Pi.single a w))) ≤
      3072 * b ^ 2 * dyadicBlockAvg S (abstractShifted D C_set R a) := by
    refine (mul_le_mul_of_nonneg_left hsum_w (by positivity : 0 ≤ 1 / (L : ℝ))).trans (le_of_eq ?_)
    field_simp [hL_pos.ne']
  refine h1.trans ?_
  nlinarith [sq_nonneg b, havg_nn]

/-- Unified 1D torus-line double-sum bound for effective side `min ℓ_a L` whenever
`4 * S ≤ ℓ_a`, `4 * S ≤ b`, and `ℓ_a ≤ 2 * b`. -/
lemma torusLine_double_sum_le {D : Sites d L → Sites d L → ℝ}
    (hD_nn : ∀ x y, 0 ≤ D x y) (hD_self : ∀ x, D x x = 0)
    (hD_comm : ∀ x y, D x y = D y x)
    (hD_tri : ∀ x y z, D x z ≤ 2 * D x y + 2 * D y z)
    (hD_chain : ∀ (c : ℕ → Sites d L) (N : ℕ),
      D (c 0) (c N) ≤ (N : ℝ) * ∑ r ∈ Finset.range N, D (c r) (c (r + 1)))
    (x₀ : Sites d L) (a : Fin d.toNat) {S ℓ_a : ℕ} (hS : 1 ≤ S)
    {b : ℝ} (hSb : 4 * (S : ℝ) ≤ b) (h4S : 4 * S ≤ ℓ_a) (h2b : (ℓ_a : ℝ) ≤ 2 * b)
    (R : ℝ) :
    R ^ 2 * ((1 / ((min ℓ_a L : ℕ) : ℝ)) *
        ∑ k₁ ∈ Finset.range (min ℓ_a L), ∑ k₂ ∈ Finset.range (min ℓ_a L),
          D (x₀ + Pi.single a (k₁ : ZMod L)) (x₀ + Pi.single a (k₂ : ZMod L))) ≤
      24576 * b ^ 2 *
        dyadicBlockAvg S (abstractShifted D (torusLine x₀ a (min ℓ_a L)) R a) := by
  rcases le_total ℓ_a L with hle | hge
  · rw [Nat.min_eq_left hle]
    let g : ℕ → ℕ → ℝ := fun k₁ k₂ =>
      D (x₀ + Pi.single a (k₁ : ZMod L)) (x₀ + Pi.single a (k₂ : ZMod L))
    have hg_chain : ∀ (c : ℕ → ℕ) (N : ℕ),
        g (c 0) (c N) ≤ (N : ℝ) * ∑ r ∈ Finset.range N, g (c r) (c (r + 1)) :=
      fun c N => hD_chain (fun r => x₀ + Pi.single a (c r : ZMod L)) N
    have h1 := line_double_sum_le (m := ℓ_a) (g := g)
      (fun _ _ => hD_nn _ _) (fun _ => hD_self _) (fun _ _ => hD_comm _ _)
      (fun _ _ _ => hD_tri _ _ _) hg_chain hS h4S R
    have h2 : dyadicBlockAvg S (fun t => (R / (t : ℝ)) ^ 2 * lineShifted ℓ_a g t) ≤
        dyadicBlockAvg S (abstractShifted D (torusLine x₀ a ℓ_a) R a) :=
      dyadicBlockAvg_mono fun t _ => lineShifted_le_abstractShifted hD_nn x₀ a hle R t
    have havg_nn : 0 ≤ dyadicBlockAvg S (abstractShifted D (torusLine x₀ a ℓ_a) R a) :=
      dyadicBlockAvg_nonneg fun t _ => abstractShifted_nonneg hD_nn _ R a t
    have hsq : 6144 * (ℓ_a : ℝ) ^ 2 ≤ 24576 * b ^ 2 := by
      have hnn : (0 : ℝ) ≤ (ℓ_a : ℝ) := Nat.cast_nonneg ℓ_a
      have hm := mul_le_mul h2b h2b hnn (by have : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S; linarith)
      nlinarith
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans
      (mul_le_mul_of_nonneg_right hsq havg_nn))
  · rw [Nat.min_eq_right hge]
    have hLb : (L : ℝ) ≤ 2 * b := (Nat.cast_le.mpr hge).trans h2b
    exact torusLine_circle_double_sum_le hD_nn hD_self hD_comm hD_tri hD_chain
      x₀ a hS hSb hLb R

end TorusLines

/-! ### Part 5C: Rectangular torus boxes `rectBox` and fiber decomposition -/

section RectBoxes
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Half-open rectangular box `{y ∈ Sites d L : ∀ j, (y_j - z_j).val < ℓ_j}` on the periodic torus. -/
def rectBox (z : Sites d L) (ℓ : Fin d.toNat → ℕ) : Region d L :=
  Finset.univ.filter fun y => ∀ j, (y j - z j).val < ℓ j

lemma rectBox_const (q : ℕ) (z : Sites d L) : rectBox z (fun _ => q) = cube q z :=
  rfl

/-- Canonical coordinate bijection `(∀ j, Fin (min (ℓ j) L)) ≃ rectBox z ℓ`. -/
def rectBoxEquiv (z : Sites d L) (ℓ : Fin d.toNat → ℕ) :
    (∀ j : Fin d.toNat, Fin (min (ℓ j) L)) ≃ {y : Sites d L // y ∈ rectBox z ℓ} where
  toFun u := ⟨fun j => z j + ((u j).val : ZMod L), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
    simp only [add_sub_cancel_left]
    rw [ZMod.val_natCast_of_lt ((u j).isLt.trans_le (min_le_right _ _))]
    exact (u j).isLt.trans_le (min_le_left _ _)⟩⟩
  invFun y := fun j => ⟨(y.1 j - z j).val, lt_min ((Finset.mem_filter.mp y.2).2 j) (ZMod.val_lt _)⟩
  left_inv u := funext fun j => Fin.ext (by
    simp only [add_sub_cancel_left]
    exact ZMod.val_natCast_of_lt ((u j).isLt.trans_le (min_le_right _ _)))
  right_inv y := Subtype.ext (funext fun j => by
    simp only [ZMod.natCast_zmod_val, add_sub_cancel])

lemma rectBox_card_min (z : Sites d L) (ℓ : Fin d.toNat → ℕ) :
    (rectBox z ℓ).card = ∏ j : Fin d.toNat, min (ℓ j) L := by
  have h := Fintype.card_congr (rectBoxEquiv z ℓ)
  simp only [Fintype.card_pi, Fintype.card_fin, Fintype.card_coe] at h
  exact h.symm

lemma rectBox_card {z : Sites d L} {ℓ : Fin d.toNat → ℕ} (hℓ : ∀ j, ℓ j ≤ L) :
    (rectBox z ℓ).card = ∏ j : Fin d.toNat, ℓ j := by
  rw [rectBox_card_min]
  exact Finset.prod_congr rfl fun j _ => Nat.min_eq_left (hℓ j)

lemma rectBox_nonempty {z : Sites d L} {ℓ : Fin d.toNat → ℕ} (hℓ : ∀ j, 1 ≤ ℓ j) :
    (rectBox z ℓ).Nonempty :=
  ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun j => by
    have := hℓ j; simp only [sub_self, ZMod.val_zero]; omega⟩⟩

/-- Every non-wrapping integer box `latBox c ℓ` (`ℓ_j ≤ L`) projects onto `rectBox (c mod L) ℓ`. -/
lemma image_latBox_eq_rectBox (c : Fin d.toNat → ℤ) {ℓ : Fin d.toNat → ℕ}
    (hℓ : ∀ j, ℓ j ≤ L) :
    (HubbardCoexistence.Phys.latBox c ℓ).image
        (fun u : Fin d.toNat → ℤ => (fun j => (u j : ZMod L) : Sites d L)) =
      rectBox (fun j => (c j : ZMod L)) ℓ := by
  ext y
  simp only [Finset.mem_image, HubbardCoexistence.Phys.latBox, Fintype.mem_piFinset,
    Finset.mem_Ico, rectBox, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, rfl⟩
    intro j
    rcases hu j with ⟨hlo, hhi⟩
    let k : ℕ := (u j - c j).toNat
    have hk_lt : k < ℓ j := (Int.toNat_lt (by omega)).mpr (by omega)
    have hu_eq : (u j : ZMod L) - (c j : ZMod L) = (k : ZMod L) := by
      have h : u j - c j = (k : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      calc (u j : ZMod L) - (c j : ZMod L) = ((u j - c j : ℤ) : ZMod L) := by push_cast; ring
        _ = (k : ZMod L) := by rw [h]; simp
    rw [hu_eq, ZMod.val_natCast_of_lt (hk_lt.trans_le (hℓ j))]
    exact hk_lt
  · intro hy
    refine ⟨fun j => c j + ((y j - (c j : ZMod L)).val : ℤ), fun j => ?_, ?_⟩
    · dsimp only
      have hlt := hy j
      omega
    · funext j
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring

private def hybIdx {m : Fin d.toNat → ℕ} (n : ℕ)
    (u u' : ∀ j : Fin d.toNat, Fin (m j)) : ∀ j : Fin d.toNat, Fin (m j) :=
  fun j => if j.val < n then u' j else u j

private abbrev FiberIdx (m : Fin d.toNat → ℕ) (a : Fin d.toNat) : Type :=
  ∀ j : Fin d.toNat, Fin (if j = a then 1 else m j)

private def fiberExtend {m : Fin d.toNat → ℕ} (a : Fin d.toNat)
    (w : FiberIdx m a) (k : Fin (m a)) : ∀ j : Fin d.toNat, Fin (m j) :=
  fun j => ⟨if j = a then k.val else (w j).val, by
    by_cases h : j = a
    · subst h; simp
    · have hlt := (w j).isLt; simp only [h, ↓reduceIte] at hlt ⊢; exact hlt⟩

private def fiberProj {m : Fin d.toNat → ℕ} (a : Fin d.toNat)
    (u : ∀ j : Fin d.toNat, Fin (m j)) : FiberIdx m a :=
  fun j => ⟨if j = a then 0 else (u j).val, by
    by_cases h : j = a
    · simp [h]
    · simp [h, (u j).isLt]⟩

private def fiberMix {m : Fin d.toNat → ℕ} (a : Fin d.toNat)
    (w₁ w₂ : FiberIdx m a) : FiberIdx m a :=
  fun j => if j.val < a.val then w₂ j else w₁ j

private def fiberLineEquiv {m : Fin d.toNat → ℕ} (a : Fin d.toNat) :
    FiberIdx m a × Fin (m a) ≃ (∀ j : Fin d.toNat, Fin (m j)) where
  toFun wk := fiberExtend a wk.1 wk.2
  invFun u := (fiberProj a u, u a)
  left_inv := fun ⟨w, k⟩ => by
    apply Prod.ext
    · funext j; apply Fin.ext
      dsimp only [fiberProj, fiberExtend]
      by_cases h : j = a
      · subst h
        have hlt : (w j).val < 1 := by simpa using (w j).isLt
        simp only [↓reduceIte]; omega
      · simp [h]
    · apply Fin.ext; simp [fiberExtend]
  right_inv u := by
    funext j; apply Fin.ext
    dsimp only [fiberExtend, fiberProj]
    by_cases h : j = a
    · subst h; simp
    · simp [h]

private def pairSwapEquiv {m : Fin d.toNat → ℕ} (a : Fin d.toNat) :
    ((∀ j : Fin d.toNat, Fin (m j)) × (∀ j : Fin d.toNat, Fin (m j))) ≃
      (FiberIdx m a × FiberIdx m a) × (Fin (m a) × Fin (m a)) where
  toFun uu' :=
    ((fiberProj a (hybIdx a.val uu'.1 uu'.2),
      fiberProj a (hybIdx a.val uu'.2 uu'.1)),
     (uu'.1 a, uu'.2 a))
  invFun p :=
    (fiberExtend a (fiberMix a p.1.1 p.1.2) p.2.1,
     fiberExtend a (fiberMix a p.1.2 p.1.1) p.2.2)
  left_inv := fun ⟨u, u'⟩ => by
    apply Prod.ext <;>
      (funext j; apply Fin.ext; dsimp only [fiberExtend, fiberMix, fiberProj, hybIdx])
    · by_cases hja : j = a
      · subst hja; simp
      · simp only [hja, ↓reduceIte]
        by_cases hlt : j.val < a.val <;> simp [hlt]
    · by_cases hja : j = a
      · subst hja; simp
      · simp only [hja, ↓reduceIte]
        by_cases hlt : j.val < a.val <;> simp [hlt]
  right_inv := fun ⟨⟨w₁, w₂⟩, ⟨k₁, k₂⟩⟩ => by
    refine Prod.ext (Prod.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_))
      (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · dsimp only [fiberProj, hybIdx, fiberExtend, fiberMix]
      by_cases hja : j = a
      · subst hja
        have hlt : (w₁ j).val < 1 := by simpa using (w₁ j).isLt
        simp only [↓reduceIte]; omega
      · simp only [hja, ↓reduceIte]
        by_cases hlt : j.val < a.val <;> simp [hlt]
    · dsimp only [fiberProj, hybIdx, fiberExtend, fiberMix]
      by_cases hja : j = a
      · subst hja
        have hlt : (w₂ j).val < 1 := by simpa using (w₂ j).isLt
        simp only [↓reduceIte]; omega
      · simp only [hja, ↓reduceIte]
        by_cases hlt : j.val < a.val <;> simp [hlt]
    · simp [fiberExtend]
    · simp [fiberExtend]

omit [NeZero L] in
private def fiberBasePt {m : Fin d.toNat → ℕ} (z₀ : Sites d L) (a : Fin d.toNat)
    (w : FiberIdx m a) : Sites d L :=
  fun j => z₀ j + ((if j = a then 0 else (w j).val : ℕ) : ZMod L)

private lemma boxPt_fiberExtend {z₀ : Sites d L} {ℓ : Fin d.toNat → ℕ}
    (a : Fin d.toNat) (w : FiberIdx (fun j => min (ℓ j) L) a)
    (k : Fin (min (ℓ a) L)) :
    (rectBoxEquiv z₀ ℓ (fiberExtend a w k)).1 =
      fiberBasePt z₀ a w + Pi.single a ((k.val : ℕ) : ZMod L) := by
  funext j
  change z₀ j + (((fiberExtend a w k j).val : ℕ) : ZMod L) =
    fiberBasePt z₀ a w j + (Pi.single a ((k.val : ℕ) : ZMod L) : Sites d L) j
  dsimp only [fiberExtend, fiberBasePt]
  by_cases hja : j = a
  · subst hja; simp
  · simp [hja]

private lemma rectBox_lines_disjoint_and_subset (z₀ : Sites d L) (ℓ : Fin d.toNat → ℕ)
    (a : Fin d.toNat) :
    ((Finset.univ : Finset (FiberIdx (fun j => min (ℓ j) L) a)) :
        Set (FiberIdx (fun j => min (ℓ j) L) a)).PairwiseDisjoint
        (fun w => torusLine (fiberBasePt z₀ a w) a (min (ℓ a) L)) ∧
      ∀ w ∈ (Finset.univ : Finset (FiberIdx (fun j => min (ℓ j) L) a)),
        torusLine (fiberBasePt z₀ a w) a (min (ℓ a) L) ⊆ rectBox z₀ ℓ := by
  have hline_sub : ∀ w : FiberIdx (fun j => min (ℓ j) L) a,
      torusLine (fiberBasePt z₀ a w) a (min (ℓ a) L) ⊆ rectBox z₀ ℓ := by
    intro w y hy
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    let kf : Fin (min (ℓ a) L) := ⟨k, Finset.mem_range.mp hk⟩
    rw [← boxPt_fiberExtend (z₀ := z₀) (ℓ := ℓ) a w kf]
    exact (rectBoxEquiv z₀ ℓ (fiberExtend a w kf)).2
  refine ⟨?_, fun w _ => hline_sub w⟩
  intro w₁ _ w₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  rcases Finset.mem_image.mp hy₁ with ⟨k₁, hk₁, heq₁⟩
  rcases Finset.mem_image.mp hy₂ with ⟨k₂, hk₂, heq₂⟩
  let kf₁ : Fin (min (ℓ a) L) := ⟨k₁, Finset.mem_range.mp hk₁⟩
  let kf₂ : Fin (min (ℓ a) L) := ⟨k₂, Finset.mem_range.mp hk₂⟩
  rw [← boxPt_fiberExtend (z₀ := z₀) (ℓ := ℓ) a w₁ kf₁] at heq₁
  rw [← boxPt_fiberExtend (z₀ := z₀) (ℓ := ℓ) a w₂ kf₂] at heq₂
  have hsub_eq : rectBoxEquiv z₀ ℓ (fiberExtend a w₁ kf₁) =
      rectBoxEquiv z₀ ℓ (fiberExtend a w₂ kf₂) :=
    Subtype.ext (heq₁.trans heq₂.symm)
  have hupd_eq := (rectBoxEquiv z₀ ℓ).injective hsub_eq
  have hpair_eq : (w₁, kf₁) = (w₂, kf₂) :=
    (fiberLineEquiv (m := fun j => min (ℓ j) L) a).injective hupd_eq
  exact hne (congrArg Prod.fst hpair_eq)

private lemma rectBox_double_sum_axis_eq (D : Sites d L → Sites d L → ℝ)
    (z₀ : Sites d L) (ℓ : Fin d.toNat → ℕ)
    (hm_all : ∀ j : Fin d.toNat, 0 < min (ℓ j) L) (a : Fin d.toNat) :
    (1 / ((rectBox z₀ ℓ).card : ℝ)) *
        (∑ u : ∀ j, Fin (min (ℓ j) L), ∑ u' : ∀ j, Fin (min (ℓ j) L),
          D ((rectBoxEquiv z₀ ℓ (hybIdx a.val u u')).1)
            ((rectBoxEquiv z₀ ℓ (hybIdx (a.val + 1) u u')).1)) =
      ∑ w : FiberIdx (fun j => min (ℓ j) L) a, (1 / ((min (ℓ a) L : ℕ) : ℝ)) *
        ∑ k₁ ∈ Finset.range (min (ℓ a) L), ∑ k₂ ∈ Finset.range (min (ℓ a) L),
          D (fiberBasePt z₀ a w + Pi.single a (k₁ : ZMod L))
            (fiberBasePt z₀ a w + Pi.single a (k₂ : ZMod L)) := by
  let m : Fin d.toNat → ℕ := fun j => min (ℓ j) L
  let Φ : (∀ j, Fin (m j)) → Sites d L := fun u => (rectBoxEquiv z₀ ℓ u).1
  have hcard_eq : (rectBox z₀ ℓ).card = Fintype.card (FiberIdx m a) * m a := by
    rw [← Fintype.card_coe (rectBox z₀ ℓ)]
    have hc := Fintype.card_congr ((fiberLineEquiv (m := m) a).trans (rectBoxEquiv z₀ ℓ))
    simp only [Fintype.card_prod, Fintype.card_fin] at hc
    exact hc.symm
  have hm_pos : (0 : ℝ) < (m a : ℝ) := Nat.cast_pos.mpr (hm_all a)
  have hB_pos : (0 : ℝ) < (Fintype.card (FiberIdx m a) : ℝ) := by
    have : Nonempty (FiberIdx m a) :=
      ⟨fun j => ⟨0, by split_ifs <;> [exact Nat.zero_lt_one; exact hm_all j]⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hpair : (∑ u : ∀ j, Fin (m j), ∑ u' : ∀ j, Fin (m j),
        D (Φ (hybIdx a.val u u')) (Φ (hybIdx (a.val + 1) u u'))) =
      (Fintype.card (FiberIdx m a) : ℝ) *
        ∑ w : FiberIdx m a, ∑ k₁ : Fin (m a), ∑ k₂ : Fin (m a),
          D (fiberBasePt z₀ a w + Pi.single a ((k₁.val : ℕ) : ZMod L))
            (fiberBasePt z₀ a w + Pi.single a ((k₂.val : ℕ) : ZMod L)) := by
    rw [← Fintype.sum_prod_type']
    rw [← Equiv.sum_comp (pairSwapEquiv (m := m) a).symm]
    simp only [Fintype.sum_prod_type]
    have hterm : ∀ (w₁ w₂ : FiberIdx m a) (k₁ k₂ : Fin (m a)),
        (let uu' := (pairSwapEquiv (m := m) a).symm ((w₁, w₂), (k₁, k₂))
         D (Φ (hybIdx a.val uu'.1 uu'.2)) (Φ (hybIdx (a.val + 1) uu'.1 uu'.2))) =
        D (fiberBasePt z₀ a w₁ + Pi.single a ((k₁.val : ℕ) : ZMod L))
          (fiberBasePt z₀ a w₁ + Pi.single a ((k₂.val : ℕ) : ZMod L)) := by
      intro w₁ w₂ k₁ k₂
      dsimp only [pairSwapEquiv, Equiv.coe_fn_symm_mk]
      have h1 : hybIdx a.val (fiberExtend a (fiberMix a w₁ w₂) k₁)
          (fiberExtend a (fiberMix a w₂ w₁) k₂) = fiberExtend a w₁ k₁ := by
        funext j; apply Fin.ext
        dsimp only [hybIdx, fiberExtend, fiberMix]
        by_cases hja : j = a
        · subst hja; simp
        · simp only [hja, ↓reduceIte]
          by_cases hlt : j.val < a.val <;> simp [hlt]
      have h2 : hybIdx (a.val + 1) (fiberExtend a (fiberMix a w₁ w₂) k₁)
          (fiberExtend a (fiberMix a w₂ w₁) k₂) = fiberExtend a w₁ k₂ := by
        funext j; apply Fin.ext
        dsimp only [hybIdx, fiberExtend, fiberMix]
        by_cases hja : j = a
        · subst hja; simp
        · simp only [hja, ↓reduceIte]
          by_cases hlt : j.val < a.val
          · have hlt1 : j.val < a.val + 1 := by omega
            simp [hlt, hlt1]
          · have hne_val : j.val ≠ a.val := fun h => hja (Fin.ext h)
            have hnlt1 : ¬ j.val < a.val + 1 := by omega
            simp [hlt, hnlt1]
      rw [h1, h2]
      dsimp only [Φ]
      rw [boxPt_fiberExtend a w₁ k₁, boxPt_fiberExtend a w₁ k₂]
    simp_rw [hterm]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (FiberIdx m a)))]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (1 / ((rectBox z₀ ℓ).card : ℝ)) *
      (∑ u : ∀ j, Fin (m j), ∑ u' : ∀ j, Fin (m j),
        D (Φ (hybIdx a.val u u')) (Φ (hybIdx (a.val + 1) u u'))) = _
  rw [hpair, hcard_eq, Nat.cast_mul, ← Finset.mul_sum]
  have hcancel : (1 / ((Fintype.card (FiberIdx m a) : ℝ) * (m a : ℝ))) *
      ((Fintype.card (FiberIdx m a) : ℝ) *
        ∑ w : FiberIdx m a, ∑ k₁ : Fin (m a), ∑ k₂ : Fin (m a),
          D (fiberBasePt z₀ a w + Pi.single a ((k₁.val : ℕ) : ZMod L))
            (fiberBasePt z₀ a w + Pi.single a ((k₂.val : ℕ) : ZMod L))) =
      (1 / (m a : ℝ)) *
        ∑ w : FiberIdx m a, ∑ k₁ : Fin (m a), ∑ k₂ : Fin (m a),
          D (fiberBasePt z₀ a w + Pi.single a ((k₁.val : ℕ) : ZMod L))
            (fiberBasePt z₀ a w + Pi.single a ((k₂.val : ℕ) : ZMod L)) := by
    field_simp [hB_pos.ne', hm_pos.ne']
  rw [hcancel]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]

private lemma abstract_rectBox_axis_double_sum_le {D : Sites d L → Sites d L → ℝ}
    (hD_nn : ∀ x y, 0 ≤ D x y) (hD_self : ∀ x, D x x = 0)
    (hD_comm : ∀ x y, D x y = D y x)
    (hD_tri : ∀ x y z, D x z ≤ 2 * D x y + 2 * D y z)
    (hD_chain : ∀ (c : ℕ → Sites d L) (N : ℕ),
      D (c 0) (c N) ≤ (N : ℝ) * ∑ r ∈ Finset.range N, D (c r) (c (r + 1)))
    (z₀ : Sites d L) (ℓ : Fin d.toNat → ℕ)
    (hm_all : ∀ j : Fin d.toNat, 0 < min (ℓ j) L)
    {S : ℕ} (hS : 1 ≤ S) {b : ℝ} (hSb : 4 * (S : ℝ) ≤ b)
    (h4S : ∀ j : Fin d.toNat, 4 * S ≤ ℓ j) (h2b : ∀ j : Fin d.toNat, (ℓ j : ℝ) ≤ 2 * b)
    (R : ℝ) (a : Fin d.toNat) :
    R ^ 2 * ((1 / ((rectBox z₀ ℓ).card : ℝ)) *
        ∑ u : ∀ j, Fin (min (ℓ j) L), ∑ u' : ∀ j, Fin (min (ℓ j) L),
          D ((rectBoxEquiv z₀ ℓ (hybIdx a.val u u')).1)
            ((rectBoxEquiv z₀ ℓ (hybIdx (a.val + 1) u u')).1)) ≤
      24576 * b ^ 2 * dyadicBlockAvg S (abstractShifted D (rectBox z₀ ℓ) R a) := by
  rw [rectBox_double_sum_axis_eq D z₀ ℓ hm_all a, Finset.mul_sum]
  obtain ⟨hd_lines, hsub_lines⟩ := rectBox_lines_disjoint_and_subset z₀ ℓ a
  have hline_b : ∀ w : FiberIdx (fun j => min (ℓ j) L) a,
      R ^ 2 * ((1 / ((min (ℓ a) L : ℕ) : ℝ)) *
          ∑ k₁ ∈ Finset.range (min (ℓ a) L), ∑ k₂ ∈ Finset.range (min (ℓ a) L),
            D (fiberBasePt z₀ a w + Pi.single a (k₁ : ZMod L))
              (fiberBasePt z₀ a w + Pi.single a (k₂ : ZMod L))) ≤
        24576 * b ^ 2 *
          dyadicBlockAvg S (abstractShifted D
            (torusLine (fiberBasePt z₀ a w) a (min (ℓ a) L)) R a) :=
    fun w => torusLine_double_sum_le hD_nn hD_self hD_comm hD_tri hD_chain
      (fiberBasePt z₀ a w) a hS hSb (h4S a) (h2b a) R
  have hsum_lines : (∑ w : FiberIdx (fun j => min (ℓ j) L) a,
        dyadicBlockAvg S (abstractShifted D
          (torusLine (fiberBasePt z₀ a w) a (min (ℓ a) L)) R a)) ≤
      dyadicBlockAvg S (abstractShifted D (rectBox z₀ ℓ) R a) := by
    unfold dyadicBlockAvg
    rw [← Finset.mul_sum, Finset.sum_comm]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun t _ => sum_abstractShifted_le hD_nn Finset.univ
        (fun w => torusLine (fiberBasePt z₀ a w) a (min (ℓ a) L)) (rectBox z₀ ℓ)
        hd_lines hsub_lines R a t)
      (by positivity)
  refine (Finset.sum_le_sum (s := Finset.univ) fun w _ => hline_b w).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hsum_lines (by positivity)

private lemma abstract_rectBox_double_sum_mul_R_sq_le {D : Sites d L → Sites d L → ℝ}
    (hD_nn : ∀ x y, 0 ≤ D x y) (hD_self : ∀ x, D x x = 0)
    (hD_comm : ∀ x y, D x y = D y x)
    (hD_tri : ∀ x y z, D x z ≤ 2 * D x y + 2 * D y z)
    (hD_chain : ∀ (c : ℕ → Sites d L) (N : ℕ),
      D (c 0) (c N) ≤ (N : ℝ) * ∑ r ∈ Finset.range N, D (c r) (c (r + 1)))
    (z₀ : Sites d L) (ℓ : Fin d.toNat → ℕ) {S : ℕ} (hS : 1 ≤ S)
    {b : ℝ} (hSb : 4 * (S : ℝ) ≤ b)
    (h4S : ∀ j : Fin d.toNat, 4 * S ≤ ℓ j) (h2b : ∀ j : Fin d.toNat, (ℓ j : ℝ) ≤ 2 * b)
    (R : ℝ) :
    let B := rectBox z₀ ℓ
    R ^ 2 * ((1 / (2 * (B.card : ℝ))) * ∑ y ∈ B, ∑ y' ∈ B, D y y') ≤
      (12288 * (d.toNat : ℝ)) * b ^ 2 *
        ∑ a : Fin d.toNat, dyadicBlockAvg S (abstractShifted D B R a) := by
  intro B
  let m : Fin d.toNat → ℕ := fun j => min (ℓ j) L
  have hm_all : ∀ j : Fin d.toNat, 0 < m j := fun j => by
    dsimp only [m]; have := h4S j; have := NeZero.pos L; omega
  let Φ : (∀ j, Fin (m j)) → Sites d L := fun u => (rectBoxEquiv z₀ ℓ u).1
  have hsum_equiv : (∑ y ∈ B, ∑ y' ∈ B, D y y') =
      ∑ u : ∀ j, Fin (m j), ∑ u' : ∀ j, Fin (m j), D (Φ u) (Φ u') := by
    have h1 : ∀ y : Sites d L, (∑ y' ∈ B, D y y') = ∑ u' : ∀ j, Fin (m j), D y (Φ u') := by
      intro y; rw [← Finset.sum_coe_sort B]
      exact (Equiv.sum_comp (rectBoxEquiv z₀ ℓ) (fun y' => D y y'.1)).symm
    simp_rw [h1]; rw [← Finset.sum_coe_sort B]
    exact (Equiv.sum_comp (rectBoxEquiv z₀ ℓ) (fun y => ∑ u' : ∀ j, Fin (m j), D y.1 (Φ u'))).symm
  have hchain : ∀ (u u' : ∀ j, Fin (m j)),
      D (Φ u) (Φ u') ≤
        (d.toNat : ℝ) * ∑ a : Fin d.toNat,
          D (Φ (hybIdx a.val u u')) (Φ (hybIdx (a.val + 1) u u')) := by
    intro u u'
    have hc := hD_chain (fun n => Φ (hybIdx n u u')) d.toNat
    have h0 : hybIdx 0 u u' = u := by funext j; simp [hybIdx]
    have hD : hybIdx d.toNat u u' = u' := by funext j; simp [hybIdx, j.isLt]
    rw [h0, hD, ← Fin.sum_univ_eq_sum_range] at hc
    exact hc
  have hcomb_u : (∑ u : ∀ j, Fin (m j), ∑ u' : ∀ j, Fin (m j), D (Φ u) (Φ u')) ≤
      (d.toNat : ℝ) * ∑ a : Fin d.toNat,
        ∑ u : ∀ j, Fin (m j), ∑ u' : ∀ j, Fin (m j),
          D (Φ (hybIdx a.val u u')) (Φ (hybIdx (a.val + 1) u u')) := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun u _ =>
      Finset.sum_le_sum (s := Finset.univ) fun u' _ => hchain u u').trans (le_of_eq ?_)
    simp_rw [← Finset.mul_sum]; congr 1
    calc
      (∑ u : ∀ j, Fin (m j), ∑ u' : ∀ j, Fin (m j), ∑ a : Fin d.toNat,
          D (Φ (hybIdx a.val u u')) (Φ (hybIdx (a.val + 1) u u')))
        = ∑ u : ∀ j, Fin (m j), ∑ a : Fin d.toNat, ∑ u' : ∀ j, Fin (m j),
            D (Φ (hybIdx a.val u u')) (Φ (hybIdx (a.val + 1) u u')) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : Fin d.toNat, ∑ u : ∀ j, Fin (m j), ∑ u' : ∀ j, Fin (m j),
            D (Φ (hybIdx a.val u u')) (Φ (hybIdx (a.val + 1) u u')) := Finset.sum_comm
  rw [hsum_equiv]
  have hstep1 : R ^ 2 * ((1 / (2 * (B.card : ℝ))) *
        ∑ u : ∀ j, Fin (m j), ∑ u' : ∀ j, Fin (m j), D (Φ u) (Φ u')) ≤
      ((d.toNat : ℝ) / 2) * ∑ a : Fin d.toNat,
        (R ^ 2 * ((1 / (B.card : ℝ)) * ∑ u : ∀ j, Fin (m j), ∑ u' : ∀ j, Fin (m j),
          D (Φ (hybIdx a.val u u')) (Φ (hybIdx (a.val + 1) u u')))) := by
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hcomb_u (by positivity : 0 ≤ 1 / (2 * (B.card : ℝ))))
      (sq_nonneg R)
    refine h1.trans (le_of_eq ?_)
    have hfactor : R ^ 2 * ((1 / (2 * (B.card : ℝ))) * ((d.toNat : ℝ) *
        ∑ a : Fin d.toNat, ∑ u : ∀ j, Fin (m j), ∑ u' : ∀ j, Fin (m j),
          D (Φ (hybIdx a.val u u')) (Φ (hybIdx (a.val + 1) u u')))) =
        ((d.toNat : ℝ) / 2) * ((R ^ 2 * (1 / (B.card : ℝ))) *
          ∑ a : Fin d.toNat, ∑ u : ∀ j, Fin (m j), ∑ u' : ∀ j, Fin (m j),
            D (Φ (hybIdx a.val u u')) (Φ (hybIdx (a.val + 1) u u'))) := by ring
    rw [hfactor, Finset.mul_sum]
    refine congrArg (((d.toNat : ℝ) / 2) * ·) (Finset.sum_congr rfl fun _ _ => by ring)
  have hstep2 :
      ((d.toNat : ℝ) / 2) * ∑ a : Fin d.toNat,
          (R ^ 2 * ((1 / (B.card : ℝ)) * ∑ u : ∀ j, Fin (m j), ∑ u' : ∀ j, Fin (m j),
            D (Φ (hybIdx a.val u u')) (Φ (hybIdx (a.val + 1) u u')))) ≤
        (12288 * (d.toNat : ℝ)) * b ^ 2 *
          ∑ a : Fin d.toNat, dyadicBlockAvg S (abstractShifted D B R a) := by
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun a _ =>
        abstract_rectBox_axis_double_sum_le hD_nn hD_self hD_comm hD_tri hD_chain
          z₀ ℓ hm_all hS hSb h4S h2b R a)
      (by positivity : (0 : ℝ) ≤ (d.toNat : ℝ) / 2)).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
    ring
  exact hstep1.trans hstep2

/-- Double-average `L²`-difference bound on a rectangular torus box `B = rectBox z₀ ℓ`
for an individual dyadic block starting at `S ≥ 1` (`4 * S ≤ b`, `4 * S ≤ ℓ_j ≤ 2 * b`). -/
theorem rectBox_double_sum_mul_R_sq_le_qStart (p : Pair d L) (z₀ : Sites d L)
    (ℓ : Fin d.toNat → ℕ) {S : ℕ} (hS : 1 ≤ S) {b : ℝ} (hSb : 4 * (S : ℝ) ≤ b)
    (h4S : ∀ j : Fin d.toNat, 4 * S ≤ ℓ j) (h2b : ∀ j : Fin d.toNat, (ℓ j : ℝ) ≤ 2 * b)
    (R : ℝ) :
    let B := rectBox z₀ ℓ
    R ^ 2 * ((1 / (2 * (B.card : ℝ))) * ∑ y ∈ B, ∑ y' ∈ B, diffNormSq p y y') ≤
      (12288 * (d.toNat : ℝ)) * b ^ 2 * qStart p S R B := by
  intro B
  have hq : (∑ a : Fin d.toNat, dyadicBlockAvg S (abstractShifted (diffNormSq p) B R a)) =
      qStart p S R B := by
    unfold qStart dyadicBlockAvg
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun t _ => abstractShifted_eq_shifted p B R a t
  rw [← hq]
  exact abstract_rectBox_double_sum_mul_R_sq_le (diffNormSq_nonneg p) (diffNormSq_self p)
    (diffNormSq_comm p) (diffNormSq_triangle_two p) (diffNormSq_chain_le p)
    z₀ ℓ hS hSb h4S h2b R

/-- Single-block trace bound on `B = rectBox z₀ ℓ` (`S ≥ 1`, `4 * S ≤ b`, `4 * S ≤ ℓ_j ≤ 2 * b`):
`Tr(1_B Γ) ≤ 2 + 36864 b² R⁻² qStart(S, R, B)`. -/
theorem localTrace_rectBox_le_two_add_qStart (p : Pair d L) (z₀ : Sites d L)
    (ℓ : Fin d.toNat → ℕ) {S : ℕ} (hS : 1 ≤ S) {b : ℝ} (hSb : 4 * (S : ℝ) ≤ b)
    (h4S : ∀ j : Fin d.toNat, 4 * S ≤ ℓ j) (h2b : ∀ j : Fin d.toNat, (ℓ j : ℝ) ≤ 2 * b)
    {R : ℝ} (hR : R ≠ 0) :
    let B := rectBox z₀ ℓ
    p.localTrace B ≤ 2 + 36864 * b ^ 2 * R⁻¹ ^ 2 * qStart p S R B := by
  intro B
  have hB_ne : B.Nonempty := rectBox_nonempty fun j => by have := h4S j; omega
  have hvar := localTrace_le_two_add_double_sum p hB_ne
  have hd_le : (d.toNat : ℝ) ≤ 3 := by cases d <;> norm_num [Dim.toNat]
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_ne_zero hR
  have hbase := rectBox_double_sum_mul_R_sq_le_qStart p z₀ ℓ hS hSb h4S h2b R
  have hcoef : (12288 * (d.toNat : ℝ)) * b ^ 2 * qStart p S R B ≤
      36864 * b ^ 2 * qStart p S R B := by
    have hnn : 0 ≤ b ^ 2 * qStart p S R B :=
      mul_nonneg (sq_nonneg b) (qStart_nonneg p S R B)
    nlinarith
  have hdiv : (1 / (2 * (B.card : ℝ))) * ∑ y ∈ B, ∑ y' ∈ B, diffNormSq p y y' ≤
      36864 * b ^ 2 * R⁻¹ ^ 2 * qStart p S R B := by
    refine ((le_div_iff₀' hR2_pos).mpr (hbase.trans hcoef)).trans (le_of_eq ?_)
    field_simp [hR]
  linarith

/-- Single-block `qBlock` trace bound on `B = rectBox z₀ ℓ`. -/
theorem localTrace_rectBox_le_two_add_qBlock (p : Pair d L) (W : Window) (m : ℕ)
    (z₀ : Sites d L) (ℓ : Fin d.toNat → ℕ) {b : ℝ}
    (hSb : 4 * ((2 ^ m * W.s : ℕ) : ℝ) ≤ b)
    (h4S : ∀ j : Fin d.toNat, 4 * (2 ^ m * W.s) ≤ ℓ j)
    (h2b : ∀ j : Fin d.toNat, (ℓ j : ℝ) ≤ 2 * b) {R : ℝ} (hR : R ≠ 0) :
    let B := rectBox z₀ ℓ
    p.localTrace B ≤ 2 + 36864 * b ^ 2 * R⁻¹ ^ 2 * qBlock p W m R B := by
  have hS : 1 ≤ 2 ^ m * W.s := Nat.mul_le_mul Nat.one_le_two_pow W.first
  exact localTrace_rectBox_le_two_add_qStart p z₀ ℓ hS hSb h4S h2b hR

/-- Box-mean variance bound from the proof of Lemma 15.2(b): on `B = rectBox z₀ ℓ`
(`4 * (2^m W.s) ≤ b`, `4 * (2^m W.s) ≤ ℓ_j ≤ 2 * b`, `R ≠ 0`),
`∑_{z ∈ B} ‖F(z) - F_B‖² ≤ 36864 b² R⁻² qBlock(W, m, R, B)`. -/
theorem rectBox_variance_le_qBlock (p : Pair d L) (W : Window) (m : ℕ)
    (z₀ : Sites d L) (ℓ : Fin d.toNat → ℕ) {b : ℝ}
    (hSb : 4 * ((2 ^ m * W.s : ℕ) : ℝ) ≤ b)
    (h4S : ∀ j : Fin d.toNat, 4 * (2 ^ m * W.s) ≤ ℓ j)
    (h2b : ∀ j : Fin d.toNat, (ℓ j : ℝ) ≤ 2 * b) {R : ℝ} (hR : R ≠ 0) :
    let B := rectBox z₀ ℓ
    ∑ z ∈ B, ∑ k : Orb d L, sq2 (rowSpinor p z k - boxMeanSpinor p B k) ≤
      36864 * b ^ 2 * R⁻¹ ^ 2 * qBlock p W m R B := by
  intro B
  have hS : 1 ≤ 2 ^ m * W.s := Nat.mul_le_mul Nat.one_le_two_pow W.first
  have hB_ne : B.Nonempty := rectBox_nonempty fun j => by have := h4S j; omega
  rw [sum_sq2_sub_boxMeanSpinor_eq_double_sum p hB_ne]
  have hd_le : (d.toNat : ℝ) ≤ 3 := by cases d <;> norm_num [Dim.toNat]
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_ne_zero hR
  have hbase := rectBox_double_sum_mul_R_sq_le_qStart p z₀ ℓ hS hSb h4S h2b R
  have hcoef : (12288 * (d.toNat : ℝ)) * b ^ 2 * qStart p (2 ^ m * W.s) R B ≤
      36864 * b ^ 2 * qBlock p W m R B := by
    change (12288 * (d.toNat : ℝ)) * b ^ 2 * qStart p (2 ^ m * W.s) R B ≤
      36864 * b ^ 2 * qStart p (2 ^ m * W.s) R B
    have hnn : 0 ≤ b ^ 2 * qStart p (2 ^ m * W.s) R B :=
      mul_nonneg (sq_nonneg b) (qStart_nonneg p _ R B)
    nlinarith
  refine ((le_div_iff₀' hR2_pos).mpr (hbase.trans hcoef)).trans (le_of_eq ?_)
  field_simp [hR]

/-- **Lemma 15.2(b), sharp constant-`2` explicit form** on `B = rectBox z₀ ℓ` with sides in
`[b, 2b]` and `b ≥ 4 s_*` (`s_* = W.stop`):
`Tr(1_B Γ) ≤ 2 + 36864 b² R⁻² q_B`. -/
theorem lemma_15_2_b_le_two_add_explicit (p : Pair d L) (W : Window)
    (z₀ : Sites d L) (ℓ : Fin d.toNat → ℕ) {b : ℝ}
    (hb : 4 * (W.stop : ℝ) ≤ b)
    (hℓ : ∀ j : Fin d.toNat, b ≤ (ℓ j : ℝ) ∧ (ℓ j : ℝ) ≤ 2 * b)
    {R : ℝ} (hR : R ≠ 0) :
    let B := rectBox z₀ ℓ
    p.localTrace B ≤ 2 + 36864 * b ^ 2 * R⁻¹ ^ 2 * p.q W R B := by
  intro B
  obtain ⟨m, hm, hq_le⟩ := exists_qBlock_le_q p W R B
  have hm_lt : m < W.n := Finset.mem_range.mp hm
  have hS_le_stop : 2 ^ m * W.s ≤ W.stop := by
    unfold Window.stop
    exact Nat.mul_le_mul_right W.s (Nat.pow_le_pow_right (by norm_num) hm_lt.le)
  have hS_real : ((2 ^ m * W.s : ℕ) : ℝ) ≤ (W.stop : ℝ) := by exact_mod_cast hS_le_stop
  have hSb : 4 * ((2 ^ m * W.s : ℕ) : ℝ) ≤ b := by linarith
  have h4S : ∀ j : Fin d.toNat, 4 * (2 ^ m * W.s) ≤ ℓ j := by
    intro j
    have hreal : ((4 * (2 ^ m * W.s) : ℕ) : ℝ) ≤ (ℓ j : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact hSb.trans (hℓ j).1
    exact Nat.cast_le.mp hreal
  have h1 := localTrace_rectBox_le_two_add_qBlock p W m z₀ ℓ hSb h4S (fun j => (hℓ j).2) hR
  have h2 := mul_le_mul_of_nonneg_left hq_le (by positivity : (0 : ℝ) ≤ 36864 * b ^ 2 * R⁻¹ ^ 2)
  linarith

/-- **Lemma 15.2(b), explicit form** on `B = rectBox z₀ ℓ` with sides in `[b, 2b]` and `b ≥ 4 s_*`:
`Tr(1_B Γ) ≤ 4 + 36864 b² R⁻² q_B`. -/
theorem lemma_15_2_b_explicit (p : Pair d L) (W : Window)
    (z₀ : Sites d L) (ℓ : Fin d.toNat → ℕ) {b : ℝ}
    (hb : 4 * (W.stop : ℝ) ≤ b)
    (hℓ : ∀ j : Fin d.toNat, b ≤ (ℓ j : ℝ) ∧ (ℓ j : ℝ) ≤ 2 * b)
    {R : ℝ} (hR : R ≠ 0) :
    let B := rectBox z₀ ℓ
    p.localTrace B ≤ 4 + 36864 * b ^ 2 * R⁻¹ ^ 2 * p.q W R B := by
  intro B
  have h := lemma_15_2_b_le_two_add_explicit p W z₀ ℓ hb hℓ hR
  linarith

/-- **Lemma 15.2(b)** (existential universal constant `C > 0`, uniform in dimension, period,
window, scale `R > 0`, and rectangular box `B = rectBox z₀ ℓ` with sides in `[b, 2b]`, `b ≥ 4 s_*`):
`Tr(1_B Γ) ≤ 4 + C b² R⁻² q_B`. -/
theorem lemma_15_2_b (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] (p : Pair d L) (W : Window)
        (z₀ : Sites d L) (ℓ : Fin d.toNat → ℕ) (b R : ℝ),
        0 < R → 4 * (W.stop : ℝ) ≤ b →
        (∀ j : Fin d.toNat, b ≤ (ℓ j : ℝ) ∧ (ℓ j : ℝ) ≤ 2 * b) →
        let B := rectBox z₀ ℓ
        p.localTrace B ≤ 4 + C * b ^ 2 * R⁻¹ ^ 2 * p.q W R B :=
  ⟨36864, by norm_num, fun _ _ p W z₀ ℓ _ _ hR hb hℓ =>
    lemma_15_2_b_explicit p W z₀ ℓ hb hℓ hR.ne'⟩

end RectBoxes
end ShiftBoundPartB

/-! ## Section 6: Torus cubes, `Cells`, `enlarged`, volume tilings, and `Pair.qbar` bounds -/

section CubesCellsAndVolumeBounds

section PrelimNoNeZero
variable {d : Dim} {L : ℕ}

/-- Additivity of rescaled volume `vol d R` across pairwise disjoint regions. -/
lemma vol_biUnion {ι : Type*} (R : ℝ) (s : Finset ι) (f : ι → Region d L)
    (hd : (s : Set ι).PairwiseDisjoint f) :
    vol d R (s.biUnion f) = ∑ i ∈ s, vol d R (f i) := by
  unfold vol
  rw [Finset.card_biUnion hd, Nat.cast_sum, Finset.sum_div]

private def subOrigin (z : Sites d L) (b₀ : ℕ) {M : ℕ}
    (u : Fin d.toNat → Fin M) : Sites d L :=
  fun j => z j + (((u j).val * b₀ : ℕ) : ZMod L)

private def subSides (q b₀ : ℕ) {M : ℕ}
    (u : Fin d.toNat → Fin M) : Fin d.toNat → ℕ :=
  fun j => if (u j).val + 1 < M then b₀ else q - (u j).val * b₀

private lemma subSides_bounds {q b₀ : ℕ} (hb₀ : 1 ≤ b₀)
    (u : Fin d.toNat → Fin (q / b₀)) (j : Fin d.toNat) :
    b₀ ≤ subSides q b₀ u j ∧
      subSides q b₀ u j < 2 * b₀ ∧
      (u j).val * b₀ + subSides q b₀ u j ≤ q := by
  dsimp only [subSides]
  have hlt := (u j).isLt
  have hdiv := Nat.div_add_mod q b₀
  rw [mul_comm] at hdiv
  have hmod := Nat.mod_lt q (by omega : 0 < b₀)
  split_ifs with h
  · refine ⟨le_rfl, by omega, ?_⟩
    have h1 : (u j).val * b₀ + b₀ ≤ (q / b₀) * b₀ := by
      calc (u j).val * b₀ + b₀ = ((u j).val + 1) * b₀ := by ring
        _ ≤ (q / b₀) * b₀ := Nat.mul_le_mul_right b₀ h.le
    omega
  · have heq : (u j).val + 1 = q / b₀ := by omega
    have hmul : (u j).val * b₀ + b₀ = (q / b₀) * b₀ := by
      calc (u j).val * b₀ + b₀ = ((u j).val + 1) * b₀ := by ring
        _ = (q / b₀) * b₀ := by rw [heq]
    omega

end PrelimNoNeZero

section WithNeZero
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Additivity of `p.localTrace` across pairwise disjoint regions. -/
lemma localTrace_biUnion {ι : Type*} (p : Pair d L) (s : Finset ι) (f : ι → Region d L)
    (hd : (s : Set ι).PairwiseDisjoint f) :
    p.localTrace (s.biUnion f) = ∑ i ∈ s, p.localTrace (f i) := by
  simp_rw [← sum_siteNormSq_eq_localTrace]
  exact Finset.sum_biUnion hd

/-! ### Part 6A: Direct specializations of Lemma 15.2(b) to `cube` and `Cells.box` -/

/-- Sharp constant-`2` local trace bound on a torus cube `cube q z` (`4 * W.stop ≤ q`). -/
theorem localTrace_cube_le_two_add (p : Pair d L) (W : Window)
    {q : ℕ} (hq : 4 * (W.stop : ℝ) ≤ (q : ℝ)) (z : Sites d L)
    {R : ℝ} (hR : R ≠ 0) :
    p.localTrace (cube q z) ≤ 2 + 36864 * (q : ℝ) ^ 2 * R⁻¹ ^ 2 * p.q W R (cube q z) := by
  rw [← rectBox_const]
  refine lemma_15_2_b_le_two_add_explicit p W z (fun _ => q) hq (fun _ => ⟨le_rfl, ?_⟩) hR
  have hnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  linarith

/-- Local trace bound on a torus cube `cube q z` (`4 * W.stop ≤ q`):
`Tr(1_{cube q z} Γ) ≤ 4 + 36864 q² R⁻² q_{cube q z}`. -/
theorem localTrace_cube_le (p : Pair d L) (W : Window)
    {q : ℕ} (hq : 4 * (W.stop : ℝ) ≤ (q : ℝ)) (z : Sites d L)
    {R : ℝ} (hR : R ≠ 0) :
    p.localTrace (cube q z) ≤ 4 + 36864 * (q : ℝ) ^ 2 * R⁻¹ ^ 2 * p.q W R (cube q z) := by
  have h := localTrace_cube_le_two_add p W hq z hR
  linarith

/-- Sharp constant-`2` local trace bound on a small cell `K.box z` (`K : Cells d L R w`)
of rescaled side `≍ w` whenever `32 * W.stop ≤ w * R` and `0 < R`:
`Tr(1_{K.box z} Γ) ≤ 2 + 576 w² q_{K.box z}`. -/
theorem localTrace_cell_box_le_two_add (p : Pair d L) (W : Window)
    {R w : ℝ} (K : Cells d L R w) (hR : 0 < R)
    (hw : 32 * (W.stop : ℝ) ≤ w * R) (z : Sites d L) :
    p.localTrace (K.box z) ≤ 2 + 576 * w ^ 2 * p.q W R (K.box z) := by
  change p.localTrace (cube K.k z) ≤ 2 + 576 * w ^ 2 * p.q W R (cube K.k z)
  rw [← rectBox_const]
  have hb : 4 * (W.stop : ℝ) ≤ w * R / 8 := by linarith
  have hℓ : ∀ _ : Fin d.toNat, w * R / 8 ≤ (K.k : ℝ) ∧ (K.k : ℝ) ≤ 2 * (w * R / 8) :=
    fun _ => ⟨K.size.1, by linarith [K.size.2]⟩
  have h1 := lemma_15_2_b_le_two_add_explicit p W z (fun _ => K.k) hb hℓ hR.ne'
  refine h1.trans (le_of_eq ?_)
  have hcoef : 36864 * (w * R / 8) ^ 2 * R⁻¹ ^ 2 = 576 * w ^ 2 := by
    field_simp [hR.ne']
    ring
  rw [hcoef]

/-- Local trace bound on a small cell `K.box z` (`K : Cells d L R w`) whenever
`32 * W.stop ≤ w * R` and `0 < R`: `Tr(1_{K.box z} Γ) ≤ 4 + 576 w² q_{K.box z}`. -/
theorem localTrace_cell_box_le (p : Pair d L) (W : Window)
    {R w : ℝ} (K : Cells d L R w) (hR : 0 < R)
    (hw : 32 * (W.stop : ℝ) ≤ w * R) (z : Sites d L) :
    p.localTrace (K.box z) ≤ 4 + 576 * w ^ 2 * p.q W R (K.box z) := by
  have h := localTrace_cell_box_le_two_add p W K hR hw z
  linarith

/-! ### Part 6B: Unit-scale rectangular subdivision and rescaled volume bounds on `cube q z` -/

private def subBox (z : Sites d L) (q b₀ : ℕ)
    (u : Fin d.toNat → Fin (q / b₀)) : Region d L :=
  rectBox (subOrigin z b₀ u) (subSides q b₀ u)

private lemma mem_subBox_iff {z : Sites d L} {q b₀ : ℕ}
    (hb₀ : 1 ≤ b₀) (hqL : q ≤ L)
    (u : Fin d.toNat → Fin (q / b₀)) (y : Sites d L) :
    y ∈ subBox z q b₀ u ↔
      ∀ j : Fin d.toNat,
        (u j).val * b₀ ≤ (y j - z j).val ∧
          (y j - z j).val < (u j).val * b₀ + subSides q b₀ u j := by
  simp only [subBox, rectBox, Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall_congr' fun j => ?_
  obtain ⟨_, _, hsum_q⟩ := subSides_bounds hb₀ u j
  set s := (u j).val * b₀
  set ℓ_j := subSides q b₀ u j
  constructor
  · intro hlt
    set t := (y j - subOrigin z b₀ u j).val
    have ht_lt : t < ℓ_j := hlt
    have hdiff : y j - z j = ((s + t : ℕ) : ZMod L) := by
      have h1 : ((t : ℕ) : ZMod L) = y j - (z j + (s : ZMod L)) :=
        ZMod.natCast_zmod_val (y j - subOrigin z b₀ u j)
      rw [Nat.cast_add, h1]
      ring
    have hst_L : s + t < L := by omega
    rw [hdiff, ZMod.val_natCast_of_lt hst_L]
    omega
  · rintro ⟨hlo, hhi⟩
    set r := (y j - z j).val
    have hsub : y j - subOrigin z b₀ u j = ((r - s : ℕ) : ZMod L) := by
      dsimp only [subOrigin]
      rw [Nat.cast_sub hlo, ZMod.natCast_zmod_val]
      ring
    have hrs_L : r - s < L := by omega
    rw [hsub, ZMod.val_natCast_of_lt hrs_L]
    omega

private lemma subBox_pairwiseDisjoint {z : Sites d L} {q b₀ : ℕ}
    (hb₀ : 1 ≤ b₀) (hqL : q ≤ L) :
    ((Finset.univ : Finset (Fin d.toNat → Fin (q / b₀))) :
      Set (Fin d.toNat → Fin (q / b₀))).PairwiseDisjoint (subBox z q b₀) := by
  intro u₁ _ u₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  apply hne
  have hm₁ := (mem_subBox_iff hb₀ hqL u₁ y).mp hy₁
  have hm₂ := (mem_subBox_iff hb₀ hqL u₂ y).mp hy₂
  funext j
  apply Fin.ext
  by_contra hval_ne
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · have hlt_M : (u₁ j).val + 1 < q / b₀ := Nat.lt_of_le_of_lt hlt (u₂ j).isLt
    have hside₁ : subSides q b₀ u₁ j = b₀ := by simp [subSides, hlt_M]
    have hmul : (u₁ j).val * b₀ + b₀ ≤ (u₂ j).val * b₀ := by
      calc (u₁ j).val * b₀ + b₀ = ((u₁ j).val + 1) * b₀ := by ring
        _ ≤ (u₂ j).val * b₀ := Nat.mul_le_mul_right b₀ hlt
    have h1 := (hm₁ j).2
    have h2 := (hm₂ j).1
    rw [hside₁] at h1
    omega
  · have hlt_M : (u₂ j).val + 1 < q / b₀ := Nat.lt_of_le_of_lt hgt (u₁ j).isLt
    have hside₂ : subSides q b₀ u₂ j = b₀ := by simp [subSides, hlt_M]
    have hmul : (u₂ j).val * b₀ + b₀ ≤ (u₁ j).val * b₀ := by
      calc (u₂ j).val * b₀ + b₀ = ((u₂ j).val + 1) * b₀ := by ring
        _ ≤ (u₁ j).val * b₀ := Nat.mul_le_mul_right b₀ hgt
    have h1 := (hm₂ j).2
    have h2 := (hm₁ j).1
    rw [hside₂] at h1
    omega

private lemma biUnion_subBox_eq_cube {z : Sites d L} {q b₀ : ℕ}
    (hb₀ : 1 ≤ b₀) (hbq : b₀ ≤ q) (hqL : q ≤ L) :
    (Finset.univ : Finset (Fin d.toNat → Fin (q / b₀))).biUnion (subBox z q b₀) = cube q z := by
  have hM_pos : 0 < q / b₀ := Nat.div_pos hbq hb₀
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu⟩
    have hm := (mem_subBox_iff hb₀ hqL u y).mp hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, fun j => ?_⟩
    have hsum_q := (subSides_bounds hb₀ u j).2.2
    have hhi := (hm j).2
    omega
  · intro hy
    have hy_lt := (Finset.mem_filter.mp hy).2
    let u : Fin d.toNat → Fin (q / b₀) := fun j =>
      ⟨min ((y j - z j).val / b₀) (q / b₀ - 1), by omega⟩
    refine ⟨u, (mem_subBox_iff hb₀ hqL u y).mpr fun j => ?_⟩
    set r := (y j - z j).val
    have hr_lt : r < q := hy_lt j
    have hr_div := Nat.div_add_mod r b₀
    rw [mul_comm] at hr_div
    have hr_mod := Nat.mod_lt r (by omega : 0 < b₀)
    by_cases hcase : r / b₀ < q / b₀ - 1
    · have hu_val : (u j).val = r / b₀ := Nat.min_eq_left hcase.le
      have hlt_M : (u j).val + 1 < q / b₀ := by omega
      have hside : subSides q b₀ u j = b₀ := by simp [subSides, hlt_M]
      rw [hu_val, hside]
      omega
    · have hge : q / b₀ - 1 ≤ r / b₀ := Nat.le_of_not_lt hcase
      have hu_val : (u j).val = q / b₀ - 1 := Nat.min_eq_right hge
      have hnlt_M : ¬ ((u j).val + 1 < q / b₀) := by omega
      have hside : subSides q b₀ u j = q - (u j).val * b₀ := by simp [subSides, hnlt_M]
      have hmul_le : (q / b₀ - 1) * b₀ ≤ (r / b₀) * b₀ := Nat.mul_le_mul_right b₀ hge
      have hM_le_q : (q / b₀ - 1) * b₀ ≤ q :=
        (Nat.mul_le_mul_right b₀ (Nat.sub_le _ _)).trans (Nat.div_mul_le_self q b₀)
      rw [hside, hu_val]
      omega

/-- Unit-scale box-subdivision bound on `cube q z` (`q ≤ L`, `4 * W.stop + 1 ≤ R`, `R ≤ q`):
`Tr(1_{cube q z} Γ) ≤ (2 · 2^d) vol(cube q z) + 36864 q_{cube q z}`. -/
theorem localTrace_cube_le_two_pow_vol_add_q (p : Pair d L) (W : Window)
    {q : ℕ} (hqL : q ≤ L) {R : ℝ}
    (hR_stop : 4 * (W.stop : ℝ) + 1 ≤ R) (hRq : R ≤ (q : ℝ)) (z : Sites d L) :
    p.localTrace (cube q z) ≤
      (2 * (2 : ℝ) ^ d.toNat) * vol d R (cube q z) + 36864 * p.q W R (cube q z) := by
  have hstop_nn : (0 : ℝ) ≤ (W.stop : ℝ) := Nat.cast_nonneg W.stop
  have hR1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  set b₀ : ℕ := ⌊R⌋₊
  have hb₀_pos : 1 ≤ b₀ := Nat.floor_pos.mpr hR1
  have hb₀_le_R : (b₀ : ℝ) ≤ R := Nat.floor_le hR_pos.le
  have hR_lt_b₀ : R < (b₀ : ℝ) + 1 := Nat.lt_floor_add_one R
  have hb_stop : 4 * (W.stop : ℝ) ≤ (b₀ : ℝ) := by linarith
  have hbq : b₀ ≤ q := Nat.cast_le.mp (hb₀_le_R.trans hRq)
  have hd_sub := subBox_pairwiseDisjoint (z := z) hb₀_pos hqL
  have hbiU := biUnion_subBox_eq_cube (z := z) hb₀_pos hbq hqL
  have hsub_all : ∀ u ∈ (Finset.univ : Finset (Fin d.toNat → Fin (q / b₀))),
      subBox z q b₀ u ⊆ cube q z := by
    intro u hu
    rw [← hbiU]
    exact Finset.subset_biUnion_of_mem (subBox z q b₀) hu
  have hratio : (b₀ : ℝ) ^ 2 * R⁻¹ ^ 2 ≤ 1 := by
    have h1 : (b₀ : ℝ) * R⁻¹ ≤ 1 := by
      calc (b₀ : ℝ) * R⁻¹ ≤ R * R⁻¹ := mul_le_mul_of_nonneg_right hb₀_le_R (inv_nonneg.mpr hR_pos.le)
        _ = 1 := mul_inv_cancel₀ hR_pos.ne'
    have h0 : 0 ≤ (b₀ : ℝ) * R⁻¹ := by positivity
    nlinarith [mul_le_mul h1 h1 h0 (by norm_num)]
  have hcell : ∀ u : Fin d.toNat → Fin (q / b₀),
      p.localTrace (subBox z q b₀ u) ≤ 2 + 36864 * p.q W R (subBox z q b₀ u) := by
    intro u
    have hℓ : ∀ j : Fin d.toNat,
        (b₀ : ℝ) ≤ (subSides q b₀ u j : ℝ) ∧ (subSides q b₀ u j : ℝ) ≤ 2 * (b₀ : ℝ) := by
      intro j
      obtain ⟨hlo, hhi, _⟩ := subSides_bounds hb₀_pos u j
      exact ⟨Nat.cast_le.mpr hlo, by exact_mod_cast hhi.le⟩
    have hbase : p.localTrace (subBox z q b₀ u) ≤
        2 + 36864 * (b₀ : ℝ) ^ 2 * R⁻¹ ^ 2 * p.q W R (subBox z q b₀ u) :=
      lemma_15_2_b_le_two_add_explicit p W (subOrigin z b₀ u)
        (subSides q b₀ u) hb_stop hℓ hR_pos.ne'
    have hq_nn : 0 ≤ p.q W R (subBox z q b₀ u) := q_nonneg p W R _
    have hcoef : 36864 * (b₀ : ℝ) ^ 2 * R⁻¹ ^ 2 * p.q W R (subBox z q b₀ u) ≤
        36864 * p.q W R (subBox z q b₀ u) := by
      have hm := mul_le_mul_of_nonneg_right hratio hq_nn
      linarith
    exact hbase.trans (by linarith)
  have htrace_sum : p.localTrace (cube q z) ≤
      2 * ((q / b₀ : ℕ) : ℝ) ^ d.toNat + 36864 * p.q W R (cube q z) := by
    have htr_eq : p.localTrace (cube q z) =
        ∑ u : Fin d.toNat → Fin (q / b₀), p.localTrace (subBox z q b₀ u) := by
      rw [← hbiU, localTrace_biUnion p Finset.univ (subBox z q b₀) hd_sub]
    rw [htr_eq]
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun u _ => hcell u
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      ← Finset.mul_sum] at h1
    have hq_sum := sum_q_le p Finset.univ (subBox z q b₀) (cube q z) hd_sub hsub_all W R
    have h2 := mul_le_mul_of_nonneg_left hq_sum (by norm_num : (0 : ℝ) ≤ 36864)
    linarith
  have hcard_cube : (cube q z).card = q ^ d.toNat := by
    rw [← rectBox_const, rectBox_card (fun _ => hqL), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hvol_eq : vol d R (cube q z) = ((q : ℝ) / R) ^ d.toNat := by
    unfold vol
    rw [hcard_cube, Nat.cast_pow, div_pow]
  have hM_le : ((q / b₀ : ℕ) : ℝ) ≤ 2 * ((q : ℝ) / R) := by
    have hb₀_1 : (1 : ℝ) ≤ (b₀ : ℝ) := Nat.one_le_cast.mpr hb₀_pos
    have hR_le_2b : R ≤ 2 * (b₀ : ℝ) := by linarith
    have hMb_le_q : ((q / b₀ : ℕ) : ℝ) * (b₀ : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self q b₀
    have hMR : ((q / b₀ : ℕ) : ℝ) * R ≤ 2 * (q : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hR_le_2b (Nat.cast_nonneg (q / b₀))
      linarith
    rw [mul_div_assoc', le_div_iff₀ hR_pos]
    exact hMR
  have hpow : ((q / b₀ : ℕ) : ℝ) ^ d.toNat ≤ (2 : ℝ) ^ d.toNat * vol d R (cube q z) := by
    rw [hvol_eq, ← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le d.toNat
  linarith

/-- Dimension-uniform rescaled volume + `Pair.q` trace bound on `cube q z`
(`q ≤ L`, `4 * W.stop + 1 ≤ R`, `R ≤ q`):
`Tr(1_{cube q z} Γ) ≤ 16 vol(cube q z) + 36864 q_{cube q z}`. -/
theorem localTrace_cube_le_vol_add_q (p : Pair d L) (W : Window)
    {q : ℕ} (hqL : q ≤ L) {R : ℝ}
    (hR_stop : 4 * (W.stop : ℝ) + 1 ≤ R) (hRq : R ≤ (q : ℝ)) (z : Sites d L) :
    p.localTrace (cube q z) ≤ 16 * vol d R (cube q z) + 36864 * p.q W R (cube q z) := by
  have h1 := localTrace_cube_le_two_pow_vol_add_q p W hqL hR_stop hRq z
  have hd_pow : 2 * (2 : ℝ) ^ d.toNat ≤ 16 := by cases d <;> norm_num [Dim.toNat]
  have hR_pos : 0 < R := by
    have : (0 : ℝ) ≤ (W.stop : ℝ) := Nat.cast_nonneg W.stop
    linarith
  have hvol_nn : 0 ≤ vol d R (cube q z) := by unfold vol; positivity
  nlinarith

/-! ### Part 6C: Disjoint aligned `q`-cubes (`corners d L q`) and `enlarged d L q z` -/

/-- Aligned `q`-cubes indexed by distinct grid corners in `corners d L q` are disjoint (`q ∣ L`). -/
lemma disjoint_cube_of_corners {q : ℕ} (hL : q ∣ L) {a₁ a₂ : Sites d L}
    (ha₁ : a₁ ∈ corners d L q) (ha₂ : a₂ ∈ corners d L q) (hne : a₁ ≠ a₂) :
    Disjoint (cube q a₁) (cube q a₂) := by
  have hcorner_eq : ∀ {a y : Sites d L}, a ∈ corners d L q → y ∈ cube q a →
      ∀ j : Fin d.toNat, (a j).val = ((y j).val / q) * q := by
    intro a y ha hy j
    obtain ⟨m, hm⟩ := (Finset.mem_filter.mp ha).2 j
    obtain ⟨N, hN⟩ := hL
    have hlt_a : q * m < q * N := by rw [← hm, ← hN]; exact ZMod.val_lt (a j)
    have hmN : m + 1 ≤ N := Nat.lt_of_mul_lt_mul_left hlt_a
    have hr : (y j - a j).val < q := (Finset.mem_filter.mp hy).2 j
    have hq_pos : 0 < q := by omega
    have hsum_L : (a j).val + (y j - a j).val < L := by
      calc (a j).val + (y j - a j).val < q * m + q := by rw [hm]; omega
        _ = q * (m + 1) := by ring
        _ ≤ q * N := Nat.mul_le_mul_left q hmN
        _ = L := hN.symm
    have hy_val : (y j).val = (a j).val + (y j - a j).val := by
      have hcast : (((a j).val + (y j - a j).val : ℕ) : ZMod L) = y j := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_sub_cancel]
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt hsum_L] at hval
      exact hval.symm
    rw [hy_val, hm, Nat.mul_add_div hq_pos, Nat.div_eq_zero_iff.mpr (Or.inr hr),
      add_zero, mul_comm]
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  apply hne
  funext j
  exact ZMod.val_injective L ((hcorner_eq ha₁ hy₁ j).trans (hcorner_eq ha₂ hy₂ j).symm)

/-- Rescaled volume + `Pair.q` trace bound on any union `S.biUnion (cube q)` of aligned
`q`-cubes (`S ⊆ corners d L q`, `q ∣ L`, `4 * W.stop + 1 ≤ R`, `R ≤ q`). -/
theorem localTrace_biUnion_corners_le_vol_add_q (p : Pair d L) (W : Window)
    {q : ℕ} (hL : q ∣ L) {S : Finset (Sites d L)} (hS : S ⊆ corners d L q)
    {R : ℝ} (hR_stop : 4 * (W.stop : ℝ) + 1 ≤ R) (hRq : R ≤ (q : ℝ)) :
    let Y := S.biUnion (cube q)
    p.localTrace Y ≤ 16 * vol d R Y + 36864 * p.q W R Y := by
  intro Y
  have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hL
  have hd : (S : Set (Sites d L)).PairwiseDisjoint (cube q) :=
    fun _ ha₁ _ ha₂ hne => disjoint_cube_of_corners hL (hS ha₁) (hS ha₂) hne
  have hsub : ∀ a ∈ S, cube q a ⊆ Y :=
    fun _ ha => Finset.subset_biUnion_of_mem (cube q) ha
  rw [localTrace_biUnion p S (cube q) hd, vol_biUnion R S (cube q) hd]
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ S) =>
    localTrace_cube_le_vol_add_q p W hqL hR_stop hRq a
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hq_sum := mul_le_mul_of_nonneg_left (sum_q_le p S (cube q) Y hd hsub W R)
    (by norm_num : (0 : ℝ) ≤ 36864)
  linarith

/-- Rescaled volume + `Pair.q` trace bound on the Section 15.3 enlarged grid neighborhood
`Q⁺ = enlarged d L q z` (`q ∣ L`, `4 * W.stop + 1 ≤ R`, `R ≤ q`):
`Tr(1_{Q⁺} Γ) ≤ 16 vol(Q⁺) + 36864 q_{Q⁺}`. -/
theorem localTrace_enlarged_le_vol_add_q (p : Pair d L) (W : Window)
    {q : ℕ} (hL : q ∣ L) {R : ℝ}
    (hR_stop : 4 * (W.stop : ℝ) + 1 ≤ R) (hRq : R ≤ (q : ℝ)) (z : Sites d L) :
    p.localTrace (enlarged d L q z) ≤
      16 * vol d R (enlarged d L q z) + 36864 * p.q W R (enlarged d L q z) :=
  localTrace_biUnion_corners_le_vol_add_q p W hL (Finset.filter_subset _ _) hR_stop hRq

/-! ### Part 6D: `Pair.qbar` versions via `Ellipticity.qbar_bounds` -/

/-- Upper bound on `p.q` by `W.α⁻¹ * p.qbar` from `Pair.qbar_bounds`. -/
lemma q_le_inv_alpha_mul_qbar (p : Pair d L) (W : Window) (R : ℝ) (Y : Region d L) :
    p.q W R Y ≤ W.α⁻¹ * p.qbar W R Y := by
  have hα : 0 < W.α := W.elliptic
  have h := mul_le_mul_of_nonneg_left (p.qbar_bounds W R Y).1 (inv_nonneg.mpr hα.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at h

/-- **Lemma 15.2(b) in terms of `Pair.qbar`**, sharp constant-`2` form on `B = rectBox z₀ ℓ`. -/
theorem lemma_15_2_b_qbar_le_two_add_explicit (p : Pair d L) (W : Window)
    (z₀ : Sites d L) (ℓ : Fin d.toNat → ℕ) {b : ℝ}
    (hb : 4 * (W.stop : ℝ) ≤ b)
    (hℓ : ∀ j : Fin d.toNat, b ≤ (ℓ j : ℝ) ∧ (ℓ j : ℝ) ≤ 2 * b)
    {R : ℝ} (hR : R ≠ 0) :
    let B := rectBox z₀ ℓ
    p.localTrace B ≤ 2 + 36864 * W.α⁻¹ * b ^ 2 * R⁻¹ ^ 2 * p.qbar W R B := by
  intro B
  have h1 := lemma_15_2_b_le_two_add_explicit p W z₀ ℓ hb hℓ hR
  have hα : 0 ≤ W.α⁻¹ := inv_nonneg.mpr W.elliptic.le
  have h2 := mul_le_mul_of_nonneg_left (q_le_inv_alpha_mul_qbar p W R B)
    (by positivity : (0 : ℝ) ≤ 36864 * b ^ 2 * R⁻¹ ^ 2)
  linarith

/-- **Lemma 15.2(b) in terms of `Pair.qbar`** on `B = rectBox z₀ ℓ`. -/
theorem lemma_15_2_b_qbar_explicit (p : Pair d L) (W : Window)
    (z₀ : Sites d L) (ℓ : Fin d.toNat → ℕ) {b : ℝ}
    (hb : 4 * (W.stop : ℝ) ≤ b)
    (hℓ : ∀ j : Fin d.toNat, b ≤ (ℓ j : ℝ) ∧ (ℓ j : ℝ) ≤ 2 * b)
    {R : ℝ} (hR : R ≠ 0) :
    let B := rectBox z₀ ℓ
    p.localTrace B ≤ 4 + 36864 * W.α⁻¹ * b ^ 2 * R⁻¹ ^ 2 * p.qbar W R B := by
  intro B
  have h := lemma_15_2_b_qbar_le_two_add_explicit p W z₀ ℓ hb hℓ hR
  linarith

/-- Small-cell `K.box z` trace bound in terms of `Pair.qbar`. -/
theorem localTrace_cell_box_le_qbar (p : Pair d L) (W : Window)
    {R w : ℝ} (K : Cells d L R w) (hR : 0 < R)
    (hw : 32 * (W.stop : ℝ) ≤ w * R) (z : Sites d L) :
    p.localTrace (K.box z) ≤ 4 + 576 * W.α⁻¹ * w ^ 2 * p.qbar W R (K.box z) := by
  have h1 := localTrace_cell_box_le p W K hR hw z
  have hα : 0 ≤ W.α⁻¹ := inv_nonneg.mpr W.elliptic.le
  have h2 := mul_le_mul_of_nonneg_left (q_le_inv_alpha_mul_qbar p W R (K.box z))
    (by positivity : (0 : ℝ) ≤ 576 * w ^ 2)
  linarith

/-- Cube volume + `Pair.qbar` trace bound (`q ≤ L`, `4 * W.stop + 1 ≤ R`, `R ≤ q`). -/
theorem localTrace_cube_le_vol_add_qbar (p : Pair d L) (W : Window)
    {q : ℕ} (hqL : q ≤ L) {R : ℝ}
    (hR_stop : 4 * (W.stop : ℝ) + 1 ≤ R) (hRq : R ≤ (q : ℝ)) (z : Sites d L) :
    p.localTrace (cube q z) ≤
      16 * vol d R (cube q z) + 36864 * W.α⁻¹ * p.qbar W R (cube q z) := by
  have h1 := localTrace_cube_le_vol_add_q p W hqL hR_stop hRq z
  have hα : 0 ≤ W.α⁻¹ := inv_nonneg.mpr W.elliptic.le
  have h2 := mul_le_mul_of_nonneg_left (q_le_inv_alpha_mul_qbar p W R (cube q z))
    (by norm_num : (0 : ℝ) ≤ 36864)
  linarith

/-- Enlarged-cube `Q⁺ = enlarged d L q z` volume + `Pair.qbar` trace bound
(`q ∣ L`, `4 * W.stop + 1 ≤ R`, `R ≤ q`). -/
theorem localTrace_enlarged_le_vol_add_qbar (p : Pair d L) (W : Window)
    {q : ℕ} (hL : q ∣ L) {R : ℝ}
    (hR_stop : 4 * (W.stop : ℝ) + 1 ≤ R) (hRq : R ≤ (q : ℝ)) (z : Sites d L) :
    p.localTrace (enlarged d L q z) ≤
      16 * vol d R (enlarged d L q z) + 36864 * W.α⁻¹ * p.qbar W R (enlarged d L q z) := by
  have h1 := localTrace_enlarged_le_vol_add_q p W hL hR_stop hRq z
  have hα : 0 ≤ W.α⁻¹ := inv_nonneg.mpr W.elliptic.le
  have h2 := mul_le_mul_of_nonneg_left (q_le_inv_alpha_mul_qbar p W R (enlarged d L q z))
    (by norm_num : (0 : ℝ) ≤ 36864)
  linarith

end WithNeZero
end CubesCellsAndVolumeBounds

end ShiftBounds
end WeakExchange
