-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullCellsKernel
public import HubbardSurface.Sec7Palm
import Mathlib

/-!
# Trace-norm and derivative estimates for smoothed one-body vectors

Establishes:
* `ℓ²`-operator norm bounds (`OpBound`) and polar-contraction trace-norm duality
  (`matTraceNorm_mul_mul_le`, `sum_norm_diag_le_matTraceNorm`, `matTraceNorm_block_mono`),
  including `Pair.full.efull`;
* positive semidefiniteness and exact trace norm `ρ_* vol(B')` of the compressed
  reference Fermi ball `Pair.block B' (Pair.ballKernel d L R χ₀)` under `CommonLift B'`;
* Young's `ℓ¹ * ℓ² → ℓ²` operator bound on torus convolutions;
* trace-norm perturbation bounds for the smoothed density `M 𝒮 Γ' 𝒮 M`, its scaled
  lattice derivatives `(∇_a G)(∇_a G)ᴴ`, mixed terms `G (∇_a G)ᴴ`, and modulated
  derivatives `(∇_a (φ G))(∇_a (φ G))ᴴ`, together with uniform-in-`v` (`|v| ≤ 1`)
  weighted sum bounds and the arbitrary-cell simple bounds (equation (12.2)).
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface
open HubbardTexture (Mom sq2)
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-! ### `ℓ²` operator bounds and trace-norm duality -/

section TraceDuality

/-- `A` has `ℓ² → ℓ²` operator norm at most `c` (`c ≥ 0`). -/
def OpBound {n : Type*} [Fintype n] (A : Matrix n n ℂ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ w : n → ℂ, ∑ k : n, ‖(A *ᵥ w) k‖ ^ 2 ≤ c ^ 2 * ∑ k : n, ‖w k‖ ^ 2

lemma OpBound.nonneg {n : Type*} [Fintype n] {A : Matrix n n ℂ} {c : ℝ}
    (h : OpBound A c) : 0 ≤ c := h.1

lemma OpBound.mono {n : Type*} [Fintype n] {A : Matrix n n ℂ} {c₁ c₂ : ℝ}
    (h : OpBound A c₁) (hle : c₁ ≤ c₂) : OpBound A c₂ :=
  ⟨h.1.trans hle, fun w => (h.2 w).trans <|
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 hle 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩

lemma OpBound.one (n : Type*) [Fintype n] [DecidableEq n] :
    OpBound (1 : Matrix n n ℂ) 1 := by
  refine ⟨zero_le_one, fun w => ?_⟩
  simp [Matrix.one_mulVec]

lemma OpBound.zero (n : Type*) [Fintype n] :
    OpBound (0 : Matrix n n ℂ) 0 := by
  refine ⟨le_rfl, fun w => ?_⟩
  simp [Matrix.zero_mulVec]

lemma OpBound.mul {n : Type*} [Fintype n] {A B : Matrix n n ℂ} {cA cB : ℝ}
    (hA : OpBound A cA) (hB : OpBound B cB) :
    OpBound (A * B) (cA * cB) := by
  refine ⟨mul_nonneg hA.1 hB.1, fun w => ?_⟩
  have h1 : ∑ k : n, ‖((A * B) *ᵥ w) k‖ ^ 2 = ∑ k : n, ‖(A *ᵥ (B *ᵥ w)) k‖ ^ 2 := by
    simp only [← Matrix.mulVec_mulVec]
  rw [h1]
  calc ∑ k : n, ‖(A *ᵥ (B *ᵥ w)) k‖ ^ 2
      ≤ cA ^ 2 * ∑ k : n, ‖(B *ᵥ w) k‖ ^ 2 := hA.2 (B *ᵥ w)
    _ ≤ cA ^ 2 * (cB ^ 2 * ∑ k : n, ‖w k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hB.2 w) (sq_nonneg cA)
    _ = (cA * cB) ^ 2 * ∑ k : n, ‖w k‖ ^ 2 := by ring

lemma OpBound.neg {n : Type*} [Fintype n] {A : Matrix n n ℂ} {c : ℝ}
    (hA : OpBound A c) : OpBound (-A) c := by
  refine ⟨hA.1, fun w => ?_⟩
  simpa [Matrix.neg_mulVec] using hA.2 w

lemma OpBound.add {n : Type*} [Fintype n] {A B : Matrix n n ℂ} {cA cB : ℝ}
    (hA : OpBound A cA) (hB : OpBound B cB) :
    OpBound (A + B) (cA + cB) := by
  refine ⟨add_nonneg hA.1 hB.1, fun w => ?_⟩
  by_cases hcA0 : cA = 0
  · subst hcA0
    have hAw : ∀ k : n, (A *ᵥ w) k = 0 := by
      intro k
      have h0 := hA.2 w
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h0
      have hk : ‖(A *ᵥ w) k‖ ^ 2 ≤ ∑ j : n, ‖(A *ᵥ w) j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => ‖(A *ᵥ w) j‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      have hn0 : ‖(A *ᵥ w) k‖ = 0 := by nlinarith [norm_nonneg ((A *ᵥ w) k)]
      exact norm_eq_zero.mp hn0
    have heq : ∑ k : n, ‖((A + B) *ᵥ w) k‖ ^ 2 = ∑ k : n, ‖(B *ᵥ w) k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Matrix.add_mulVec, hAw k]
    rw [heq, zero_add]
    exact hB.2 w
  · by_cases hcB0 : cB = 0
    · subst hcB0
      have hBw : ∀ k : n, (B *ᵥ w) k = 0 := by
        intro k
        have h0 := hB.2 w
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h0
        have hk : ‖(B *ᵥ w) k‖ ^ 2 ≤ ∑ j : n, ‖(B *ᵥ w) j‖ ^ 2 :=
          Finset.single_le_sum (f := fun j => ‖(B *ᵥ w) j‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
        have hn0 : ‖(B *ᵥ w) k‖ = 0 := by nlinarith [norm_nonneg ((B *ᵥ w) k)]
        exact norm_eq_zero.mp hn0
      have heq : ∑ k : n, ‖((A + B) *ᵥ w) k‖ ^ 2 = ∑ k : n, ‖(A *ᵥ w) k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [Matrix.add_mulVec, hBw k]
      rw [heq, add_zero]
      exact hA.2 w
    · have hcAp : 0 < cA := lt_of_le_of_ne hA.1 (Ne.symm hcA0)
      have hcBp : 0 < cB := lt_of_le_of_ne hB.1 (Ne.symm hcB0)
      have hpt : ∑ k : n, ‖((A + B) *ᵥ w) k‖ ^ 2 ≤
          ((cA + cB) / cA) * (∑ k : n, ‖(A *ᵥ w) k‖ ^ 2) +
          ((cA + cB) / cB) * (∑ k : n, ‖(B *ᵥ w) k‖ ^ 2) := by
        simp only [Matrix.add_mulVec, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        have htri := pow_le_pow_left₀ (norm_nonneg _)
          (norm_add_le ((A *ᵥ w) k) ((B *ᵥ w) k)) 2
        have ham : (‖(A *ᵥ w) k‖ + ‖(B *ᵥ w) k‖) ^ 2 ≤
            ((cA + cB) / cA) * ‖(A *ᵥ w) k‖ ^ 2 + ((cA + cB) / cB) * ‖(B *ᵥ w) k‖ ^ 2 := by
          have hdiff : ((cA + cB) / cA) * ‖(A *ᵥ w) k‖ ^ 2 +
              ((cA + cB) / cB) * ‖(B *ᵥ w) k‖ ^ 2 -
              (‖(A *ᵥ w) k‖ + ‖(B *ᵥ w) k‖) ^ 2 =
              (cB / cA) * (‖(A *ᵥ w) k‖ - (cA / cB) * ‖(B *ᵥ w) k‖) ^ 2 := by
            field_simp
            ring
          have hnn : 0 ≤ (cB / cA) * (‖(A *ᵥ w) k‖ - (cA / cB) * ‖(B *ᵥ w) k‖) ^ 2 := by
            positivity
          linarith
        exact htri.trans ham
      calc ∑ k : n, ‖((A + B) *ᵥ w) k‖ ^ 2
          ≤ ((cA + cB) / cA) * (cA ^ 2 * ∑ k : n, ‖w k‖ ^ 2) +
              ((cA + cB) / cB) * (cB ^ 2 * ∑ k : n, ‖w k‖ ^ 2) :=
            hpt.trans (add_le_add
              (mul_le_mul_of_nonneg_left (hA.2 w) (by positivity))
              (mul_le_mul_of_nonneg_left (hB.2 w) (by positivity)))
        _ = (cA + cB) ^ 2 * ∑ k : n, ‖w k‖ ^ 2 := by field_simp

lemma OpBound.sub {n : Type*} [Fintype n] {A B : Matrix n n ℂ} {cA cB : ℝ}
    (hA : OpBound A cA) (hB : OpBound B cB) :
    OpBound (A - B) (cA + cB) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

/-- Adjoint invariance of `OpBound`: `‖A‖_{ℓ²→ℓ²} ≤ c` implies `‖Aᴴ‖_{ℓ²→ℓ²} ≤ c`. -/
lemma OpBound.conjTranspose {n : Type*} [Fintype n] {A : Matrix n n ℂ} {c : ℝ}
    (hA : OpBound A c) : OpBound Aᴴ c := by
  refine ⟨hA.1, fun v => ?_⟩
  let w : n → ℂ := Aᴴ *ᵥ v
  have hww : ∑ k : n, ‖w k‖ ^ 2 = (star v ⬝ᵥ (A *ᵥ w)).re := by
    have h1 : (star w ⬝ᵥ w).re = ∑ k : n, ‖w k‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [← h1]
    congr 1
    have h2 : star (Aᴴ *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (A *ᵥ w) := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
        Matrix.dotProduct_mulVec (star v) A w]
    exact h2
  have hcs1 : (star v ⬝ᵥ (A *ᵥ w)).re ≤ ∑ k : n, ‖v k‖ * ‖(A *ᵥ w) k‖ := by
    calc (star v ⬝ᵥ (A *ᵥ w)).re
        ≤ ‖star v ⬝ᵥ (A *ᵥ w)‖ := Complex.re_le_norm _
      _ ≤ ∑ k : n, ‖star (v k) * (A *ᵥ w) k‖ := norm_sum_le _ _
      _ = ∑ k : n, ‖v k‖ * ‖(A *ᵥ w) k‖ :=
          Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_star]
  have hww_nn : 0 ≤ ∑ k : n, ‖w k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs2 : (∑ k : n, ‖w k‖ ^ 2) ^ 2 ≤
      (∑ k : n, ‖v k‖ ^ 2) * (c ^ 2 * ∑ k : n, ‖w k‖ ^ 2) := by
    have ha : (∑ k : n, ‖w k‖ ^ 2) ^ 2 ≤ (∑ k : n, ‖v k‖ * ‖(A *ᵥ w) k‖) ^ 2 :=
      pow_le_pow_left₀ hww_nn (hww ▸ hcs1) 2
    have hb : (∑ k : n, ‖v k‖ * ‖(A *ᵥ w) k‖) ^ 2 ≤
        (∑ k : n, ‖v k‖ ^ 2) * (∑ k : n, ‖(A *ᵥ w) k‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖v k‖) (fun k => ‖(A *ᵥ w) k‖)
    exact (ha.trans hb).trans
      (mul_le_mul_of_nonneg_left (hA.2 w) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  by_cases hw0 : ∑ k : n, ‖w k‖ ^ 2 = 0
  · change ∑ k : n, ‖w k‖ ^ 2 ≤ _
    rw [hw0]
    exact mul_nonneg (sq_nonneg c) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have hw_pos : 0 < ∑ k : n, ‖w k‖ ^ 2 := lt_of_le_of_ne hww_nn (Ne.symm hw0)
    change ∑ k : n, ‖w k‖ ^ 2 ≤ _
    nlinarith

lemma opBound_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℂ) {c : ℝ} (hc : 0 ≤ c) (hd : ∀ i : n, ‖d i‖ ≤ c) :
    OpBound (Matrix.diagonal d) c := by
  refine ⟨hc, fun w => ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) (sq_nonneg _)

/-- Trace duality upper bound: `(U * B).trace.re ≤ c * matTraceNorm B` whenever `OpBound U c`. -/
theorem re_trace_mul_le_matTraceNorm_of_opBound {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} {c : ℝ} (hU : OpBound U c) (B : Matrix n n ℂ) :
    (U * B).trace.re ≤ c * Holes.matTraceNorm B := by
  have hUh := hU.conjTranspose
  let hBB := (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian
  let V := hBB.eigenvectorUnitary
  let Vm : Matrix n n ℂ := (V : Matrix n n ℂ)
  have hV_mul_r : Vm * Vmᴴ = 1 := Unitary.coe_mul_star_self V
  have hV_mul_l : Vmᴴ * Vm = 1 := Unitary.coe_star_mul_self V
  have htr : (U * B).trace = ∑ j : n, (Vmᴴ * U * B * Vm) j j := by
    have h1 : (U * B).trace = (Vmᴴ * U * B * Vm).trace := by
      calc (U * B).trace = (U * B * 1).trace := by rw [Matrix.mul_one]
        _ = ((U * B * Vm) * Vmᴴ).trace := by rw [← hV_mul_r]; simp only [Matrix.mul_assoc]
        _ = (Vmᴴ * (U * B * Vm)).trace := Matrix.trace_mul_comm _ _
        _ = (Vmᴴ * U * B * Vm).trace := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace]
    rfl
  rw [htr, Complex.re_sum, Holes.matTraceNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let v : n → ℂ := fun i => Vm i j
  let x : n → ℂ := Uᴴ *ᵥ v
  let y : n → ℂ := B *ᵥ v
  have hentry : (Vmᴴ * U * B * Vm) j j = star x ⬝ᵥ y := by
    have h1 : Vmᴴ * U * B * Vm = (Vmᴴ * U) * (B * Vm) := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp only [x, v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
      Pi.star_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hcs : ‖star x ⬝ᵥ y‖ ≤ Real.sqrt (∑ k : n, ‖x k‖ ^ 2) * Real.sqrt (∑ k : n, ‖y k‖ ^ 2) := by
    have h1 : ‖star x ⬝ᵥ y‖ ≤ ∑ k : n, ‖x k‖ * ‖y k‖ := by
      calc ‖∑ k : n, star (x k) * y k‖ ≤ ∑ k : n, ‖star (x k) * y k‖ := norm_sum_le _ _
        _ = ∑ k : n, ‖x k‖ * ‖y k‖ := Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_star]
    have h2 : (∑ k : n, ‖x k‖ * ‖y k‖) ^ 2 ≤ (∑ k : n, ‖x k‖ ^ 2) * (∑ k : n, ‖y k‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖x k‖) (fun k => ‖y k‖)
    have h3 : ∑ k : n, ‖x k‖ * ‖y k‖ ≤
        Real.sqrt (∑ k : n, ‖x k‖ ^ 2) * Real.sqrt (∑ k : n, ‖y k‖ ^ 2) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le h2
    exact h1.trans h3
  have hv_norm : ∑ k : n, ‖v k‖ ^ 2 = 1 := by
    have hvv1 : (star v ⬝ᵥ v).re = ∑ k : n, ‖v k‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    have hvv2 : star v ⬝ᵥ v = (Vmᴴ * Vm) j j := by
      simp [v, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [← hvv1, hvv2, hV_mul_l, Matrix.one_apply_eq, Complex.one_re]
  have hx_le : Real.sqrt (∑ k : n, ‖x k‖ ^ 2) ≤ c := by
    have h1 : ∑ k : n, ‖x k‖ ^ 2 ≤ c ^ 2 := by
      have := hUh.2 v
      rwa [hv_norm, mul_one] at this
    calc Real.sqrt (∑ k : n, ‖x k‖ ^ 2) ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt h1
      _ = c := Real.sqrt_sq hU.1
  have hy_eq : ∑ k : n, ‖y k‖ ^ 2 = hBB.eigenvalues j := by
    have hyy : (star y ⬝ᵥ y).re = ∑ k : n, ‖y k‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [← hyy]
    have h1 : star y ⬝ᵥ y = (Vmᴴ * (Bᴴ * B) * Vm) j j := by
      have h2 : star y ⬝ᵥ y = star v ⬝ᵥ (Bᴴ * B) *ᵥ v := by
        simp only [y]
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          Matrix.dotProduct_mulVec]
      rw [h2]
      have h3 : (Vmᴴ * (Bᴴ * B) * Vm) j j = (Vmᴴ * ((Bᴴ * B) * Vm)) j j := by
        rw [Matrix.mul_assoc]
      rw [h3, Matrix.mul_apply, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct]
    have hdiag : Vmᴴ * (Bᴴ * B) * Vm = Matrix.diagonal (RCLike.ofReal ∘ hBB.eigenvalues) := by
      simpa [Vm, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using
        hBB.conjStarAlgAut_star_eigenvectorUnitary
    rw [h1, hdiag, Matrix.diagonal_apply_eq]
    simp
  calc ((Vmᴴ * U * B * Vm) j j).re
      ≤ ‖(Vmᴴ * U * B * Vm) j j‖ := Complex.re_le_norm _
    _ = ‖star x ⬝ᵥ y‖ := by rw [hentry]
    _ ≤ Real.sqrt (∑ k : n, ‖x k‖ ^ 2) * Real.sqrt (∑ k : n, ‖y k‖ ^ 2) := hcs
    _ ≤ c * Real.sqrt (hBB.eigenvalues j) := by
        rw [hy_eq]
        exact mul_le_mul_of_nonneg_right hx_le (Real.sqrt_nonneg _)

/-- Polar contraction attaining `matTraceNorm A` with `OpBound U 1`. -/
theorem exists_opBound_trace_eq_matTraceNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    ∃ U : Matrix n n ℂ, OpBound U 1 ∧ (U * A).trace.re = Holes.matTraceNorm A := by
  let hAA := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  let W := hAA.eigenvectorUnitary
  let Wm : Matrix n n ℂ := (W : Matrix n n ℂ)
  let lam := hAA.eigenvalues
  let s : n → ℝ := fun j => Real.sqrt (lam j)
  let Ds : Matrix n n ℂ := Matrix.diagonal fun j => (s j : ℂ)
  let Dinv : Matrix n n ℂ := Matrix.diagonal fun j =>
    ((if s j = 0 then (0 : ℝ) else (s j)⁻¹ : ℝ) : ℂ)
  let Dp : Matrix n n ℂ := Matrix.diagonal fun j =>
    ((if s j = 0 then (0 : ℝ) else 1 : ℝ) : ℂ)
  let Aabs : Matrix n n ℂ := Wm * Ds * Wmᴴ
  let Apinv : Matrix n n ℂ := Wm * Dinv * Wmᴴ
  let P : Matrix n n ℂ := Wm * Dp * Wmᴴ
  let U : Matrix n n ℂ := Apinv * Aᴴ
  have hW_mul : Wmᴴ * Wm = 1 := Unitary.coe_star_mul_self W
  have hlam_nn : ∀ j, 0 ≤ lam j := (Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg
  have hconj_mul : ∀ X Y : Matrix n n ℂ,
      (Wm * X * Wmᴴ) * (Wm * Y * Wmᴴ) = Wm * (X * Y) * Wmᴴ := by
    intro X Y
    calc (Wm * X * Wmᴴ) * (Wm * Y * Wmᴴ) = Wm * X * ((Wmᴴ * Wm) * Y) * Wmᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Wm * (X * Y) * Wmᴴ := by rw [hW_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have hDs2 : Ds * Ds = Matrix.diagonal (RCLike.ofReal ∘ lam) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext j
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, s]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_nn j)]
  have hAA_eq : Aᴴ * A = Aabs * Aabs := by
    calc Aᴴ * A = Wm * Matrix.diagonal (RCLike.ofReal ∘ lam) * Wmᴴ := by
          simpa [Wm, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
            hAA.spectral_theorem
      _ = Wm * (Ds * Ds) * Wmᴴ := by rw [hDs2]
      _ = Aabs * Aabs := (hconj_mul Ds Ds).symm
  have hDinv_Ds : Dinv * Ds = Dp := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j
    by_cases hs : s j = 0 <;> simp [hs]
  have hDs_Dinv : Ds * Dinv = Dp := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j
    by_cases hs : s j = 0 <;> simp [hs]
  have hDp_Ds : Dp * Ds = Ds := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j
    by_cases hs : s j = 0 <;> simp [hs]
  have hDp_Dp : Dp * Dp = Dp := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j
    by_cases hs : s j = 0 <;> simp [hs]
  have hApinv_Aabs : Apinv * Aabs = P := by rw [hconj_mul Dinv Ds, hDinv_Ds]
  have hAabs_Apinv : Aabs * Apinv = P := by rw [hconj_mul Ds Dinv, hDs_Dinv]
  have hP_Aabs : P * Aabs = Aabs := by rw [hconj_mul Dp Ds, hDp_Ds]
  have hP_P : P * P = P := by rw [hconj_mul Dp Dp, hDp_Dp]
  have hDiag_real_h : ∀ f : n → ℝ,
      (Matrix.diagonal fun j => (f j : ℂ))ᴴ = Matrix.diagonal fun j => (f j : ℂ) := by
    intro f; ext i j
    by_cases h : i = j <;> simp [Matrix.conjTranspose_apply, h, eq_comm]
  have hApinv_h : Apinvᴴ = Apinv := by
    dsimp [Apinv]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hDiag_real_h, Matrix.mul_assoc]
  have hP_h : Pᴴ = P := by
    dsimp [P]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hDiag_real_h, Matrix.mul_assoc]
  have hUUh : U * Uᴴ = P := by
    calc U * Uᴴ = Apinv * (Aᴴ * A) * Apinvᴴ := by
          simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (Apinv * Aabs) * (Aabs * Apinv) := by rw [hAA_eq, hApinv_h]; simp only [Matrix.mul_assoc]
      _ = P := by rw [hApinv_Aabs, hAabs_Apinv, hP_P]
  have hP_psd : (1 - P).PosSemidef := by
    have h1 : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_h]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP_P]
      abel
    rw [← h1]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  have hUh_op : OpBound Uᴴ 1 := by
    refine ⟨zero_le_one, fun v => ?_⟩
    rw [one_pow, one_mul]
    have hx_eq : ∑ k : n, ‖(Uᴴ *ᵥ v) k‖ ^ 2 = (star v ⬝ᵥ (U * Uᴴ) *ᵥ v).re := by
      have hxx : (star (Uᴴ *ᵥ v) ⬝ᵥ (Uᴴ *ᵥ v)).re = ∑ k : n, ‖(Uᴴ *ᵥ v) k‖ ^ 2 := by
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [← hxx]
      congr 1
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
    have hvv : (star v ⬝ᵥ v).re = ∑ k : n, ‖v k‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    have hnn := hP_psd.re_dotProduct_nonneg v
    simp only [RCLike.re_to_complex, Matrix.sub_mulVec, Matrix.one_mulVec,
      dotProduct_sub, Complex.sub_re] at hnn
    rw [hx_eq, hUUh]
    linarith
  have hUA : U * A = Aabs := by
    calc U * A = Apinv * (Aᴴ * A) := by simp only [U, Matrix.mul_assoc]
      _ = (Apinv * Aabs) * Aabs := by rw [hAA_eq]; simp only [Matrix.mul_assoc]
      _ = Aabs := by rw [hApinv_Aabs, hP_Aabs]
  refine ⟨U, ?_, ?_⟩
  · simpa using hUh_op.conjTranspose
  · rw [hUA]
    have htr : Aabs.trace = ∑ j : n, (s j : ℂ) := by
      dsimp [Aabs]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW_mul, Matrix.one_mul, Matrix.trace_diagonal]
    rw [htr, Complex.re_sum]
    simp [Holes.matTraceNorm, s, lam]

/-- Ideal inequality `‖A D B‖₁ ≤ ‖A‖_op ‖B‖_op ‖D‖₁` for arbitrary square matrices. -/
theorem matTraceNorm_mul_mul_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} {cA cB : ℝ} (hA : OpBound A cA) (hB : OpBound B cB)
    (D : Matrix n n ℂ) :
    Holes.matTraceNorm (A * D * B) ≤ cA * cB * Holes.matTraceNorm D := by
  obtain ⟨U, hU, htr⟩ := exists_opBound_trace_eq_matTraceNorm (A * D * B)
  have hcyc : (U * (A * D * B)).trace = ((B * U * A) * D).trace := by
    have h1 : U * (A * D * B) = (U * A * D) * B := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hBUA : OpBound (B * U * A) (cA * cB) := by
    have h1 : OpBound (B * U * A) (cB * 1 * cA) := (hB.mul hU).mul hA
    simpa [mul_comm, mul_left_comm] using h1
  rw [← htr, hcyc]
  exact re_trace_mul_le_matTraceNorm_of_opBound hBUA D

lemma matTraceNorm_nonneg_full {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    0 ≤ Holes.matTraceNorm A :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- Sum of diagonal entry norms is bounded by the trace norm: `∑_i ‖B_{ii}‖ ≤ ‖B‖₁`. -/
theorem sum_norm_diag_le_matTraceNorm {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) :
    ∑ i : n, ‖B i i‖ ≤ Holes.matTraceNorm B := by
  let u : n → ℂ := fun i => if B i i = 0 then 1 else conj (B i i) / (‖B i i‖ : ℂ)
  let U : Matrix n n ℂ := Matrix.diagonal u
  have hu_norm : ∀ i : n, ‖u i‖ ≤ 1 := by
    intro i
    dsimp [u]
    split_ifs with hz
    · simp
    · have hpos : 0 < ‖B i i‖ := norm_pos_iff.mpr hz
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        div_self hpos.ne']
  have hU_op : OpBound U 1 := opBound_diagonal u zero_le_one hu_norm
  have hval : ∀ i : n, u i * B i i = (‖B i i‖ : ℂ) := by
    intro i
    dsimp [u]
    split_ifs with hz
    · simp [hz]
    · have hpos : 0 < ‖B i i‖ := norm_pos_iff.mpr hz
      have hne : (‖B i i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have hzz : conj (B i i) * B i i = ((‖B i i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      calc conj (B i i) / (‖B i i‖ : ℂ) * B i i = (conj (B i i) * B i i) / (‖B i i‖ : ℂ) := by
            ring
        _ = ((‖B i i‖ : ℂ) * (‖B i i‖ : ℂ)) / (‖B i i‖ : ℂ) := by
            rw [hzz]; push_cast; ring
        _ = (‖B i i‖ : ℂ) := mul_div_cancel_right₀ _ hne
  have htr : (U * B).trace.re = ∑ i : n, ‖B i i‖ := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [U, Matrix.diag_apply, Matrix.diagonal_mul, hval i, Complex.ofReal_re]
  rw [← htr]
  simpa using re_trace_mul_le_matTraceNorm_of_opBound hU_op B

/-- Master trace-norm perturbation bound for `A₁ Γ' B₁ᴴ - A₀ Γ₀ B₀ᴴ`. -/
theorem matTraceNorm_sandwich_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {A₁ B₁ A₀ B₀ : Matrix n n ℂ} {cA₁ cB₁ cA₀ cΔA cΔB : ℝ}
    (hA₁ : OpBound A₁ cA₁) (hB₁ : OpBound B₁ cB₁) (hA₀ : OpBound A₀ cA₀)
    (hΔA : OpBound (A₁ - A₀) cΔA) (hΔB : OpBound (B₁ - B₀) cΔB)
    (Γ' Γ₀ : Matrix n n ℂ) :
    Holes.matTraceNorm (A₁ * Γ' * B₁ᴴ - A₀ * Γ₀ * B₀ᴴ) ≤
      cA₁ * cB₁ * Holes.matTraceNorm (Γ' - Γ₀) +
        (cΔA * cB₁ + cA₀ * cΔB) * Holes.matTraceNorm Γ₀ := by
  have hsplit : A₁ * Γ' * B₁ᴴ - A₀ * Γ₀ * B₀ᴴ =
      (A₁ * (Γ' - Γ₀) * B₁ᴴ) + ((A₁ - A₀) * Γ₀ * B₁ᴴ + A₀ * Γ₀ * (B₁ - B₀)ᴴ) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.conjTranspose_sub]
    abel
  rw [hsplit]
  calc Holes.matTraceNorm ((A₁ * (Γ' - Γ₀) * B₁ᴴ) +
          ((A₁ - A₀) * Γ₀ * B₁ᴴ + A₀ * Γ₀ * (B₁ - B₀)ᴴ))
      ≤ Holes.matTraceNorm (A₁ * (Γ' - Γ₀) * B₁ᴴ) +
          Holes.matTraceNorm ((A₁ - A₀) * Γ₀ * B₁ᴴ + A₀ * Γ₀ * (B₁ - B₀)ᴴ) :=
        Holes.matTraceNorm_add_le _ _
    _ ≤ Holes.matTraceNorm (A₁ * (Γ' - Γ₀) * B₁ᴴ) +
          (Holes.matTraceNorm ((A₁ - A₀) * Γ₀ * B₁ᴴ) +
            Holes.matTraceNorm (A₀ * Γ₀ * (B₁ - B₀)ᴴ)) :=
        add_le_add le_rfl (Holes.matTraceNorm_add_le _ _)
    _ ≤ cA₁ * cB₁ * Holes.matTraceNorm (Γ' - Γ₀) +
          (cΔA * cB₁ * Holes.matTraceNorm Γ₀ + cA₀ * cΔB * Holes.matTraceNorm Γ₀) :=
        add_le_add (matTraceNorm_mul_mul_le hA₁ hB₁.conjTranspose _)
          (add_le_add (matTraceNorm_mul_mul_le hΔA hB₁.conjTranspose _)
            (matTraceNorm_mul_mul_le hA₀ hΔB.conjTranspose _))
    _ = cA₁ * cB₁ * Holes.matTraceNorm (Γ' - Γ₀) +
          (cΔA * cB₁ + cA₀ * cΔB) * Holes.matTraceNorm Γ₀ := by ring

end TraceDuality

/-! ### Abstract matrix localization helpers (avoiding concrete kernel unfolding) -/

section AbstractLocalize

private lemma localize_mul_three {n α : Type*} [Fintype n] [Fintype α]
    (PY PBE M S K : Matrix n n ℂ) (F : Matrix n α ℂ)
    (hcomm : PY * M = M * PY) (hloc : PY * S = PY * K * PBE) :
    PY * (M * (S * F)) = ((PY * M) * K) * (PBE * F) := by
  calc PY * (M * (S * F))
      = (PY * M) * S * F := by simp only [Matrix.mul_assoc]
    _ = M * (PY * S) * F := by rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = (M * PY) * K * (PBE * F) := by rw [hloc]; simp only [Matrix.mul_assoc]
    _ = ((PY * M) * K) * (PBE * F) := by rw [← hcomm]

private lemma localize_mul_four {n α : Type*} [Fintype n] [Fintype α]
    (PY PY1 PBE D M S K : Matrix n n ℂ) (F : Matrix n α ℂ)
    (hD : PY * D = PY * D * PY1) (hcomm1 : PY1 * M = M * PY1)
    (hloc1 : PY1 * S = PY1 * K * PBE) :
    PY * (D * (M * (S * F))) = (PY * D * M * K) * (PBE * F) := by
  calc PY * (D * (M * (S * F)))
      = (PY * D) * (M * (S * F)) := (Matrix.mul_assoc _ _ _).symm
    _ = ((PY * D) * PY1) * (M * (S * F)) := by congr 1
    _ = (PY * D) * (PY1 * (M * (S * F))) := Matrix.mul_assoc _ _ _
    _ = (PY * D) * ((PY1 * M) * K * (PBE * F)) := by
        rw [localize_mul_three PY1 PBE M S K F hcomm1 hloc1]
    _ = ((PY * D * PY1) * M * K) * (PBE * F) := by simp only [Matrix.mul_assoc]
    _ = (PY * D * M * K) * (PBE * F) := by rw [← hD]

private lemma block_mixed_eq {n α : Type*} [Fintype n] [Fintype α]
    (PY PBE A B : Matrix n n ℂ) (F G₁ G₂ : Matrix n α ℂ)
    (hPY : PYᴴ = PY) (hPBE : PBEᴴ = PBE)
    (h1 : PY * G₁ = A * (PBE * F)) (h2 : PY * G₂ = B * (PBE * F)) :
    PY * (G₁ * G₂ᴴ) * PY = A * (PBE * (F * Fᴴ) * PBE) * Bᴴ := by
  have lhs_eq : PY * (G₁ * G₂ᴴ) * PY = (PY * G₁) * (PY * G₂)ᴴ := by
    rw [Matrix.conjTranspose_mul, hPY]
    simp only [Matrix.mul_assoc]
  rw [lhs_eq, h1, h2, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPBE]
  simp only [Matrix.mul_assoc]

private lemma block_ref_eq {n : Type*} [Fintype n]
    (PY C₁ C₂ K Γ₀ : Matrix n n ℂ) (hPY : PYᴴ = PY) :
    PY * ((C₁ * K) * Γ₀ * (C₂ * K)ᴴ) * PY =
      (PY * C₁ * K) * Γ₀ * (PY * C₂ * K)ᴴ := by
  simp only [Matrix.conjTranspose_mul, hPY, Matrix.mul_assoc]

end AbstractLocalize

/-! ### Region projection, block trace-norm monotonicity, and `Pair.full.efull` -/

section BlockMono
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Orthogonal coordinate projection onto `Y × Fin 2` inside `Orb d L`. -/
def regionProj (d : Dim) (L : ℕ) (Y : Region d L) : Kernel d L :=
  Matrix.diagonal fun i => if i.1 ∈ Y then (1 : ℂ) else 0

omit [NeZero L] in
lemma regionProj_conjTranspose (Y : Region d L) :
    (regionProj d L Y)ᴴ = regionProj d L Y := by
  ext i j
  by_cases h : i = j
  · subst h; by_cases hi : i.1 ∈ Y <;> simp [regionProj, hi]
  · simp [regionProj, Matrix.conjTranspose_apply, h, eq_comm]

lemma regionProj_mul_self (Y : Region d L) :
    regionProj d L Y * regionProj d L Y = regionProj d L Y := by
  ext i j
  by_cases h : i = j
  · subst h; by_cases hi : i.1 ∈ Y <;> simp [regionProj, hi]
  · simp [regionProj, h]

lemma opBound_regionProj (Y : Region d L) : OpBound (regionProj d L Y) 1 := by
  refine opBound_diagonal _ zero_le_one fun i => ?_
  by_cases hi : i.1 ∈ Y <;> simp [hi]

lemma regionProj_mul_mul_eq_block (Y : Region d L) (A : Kernel d L) :
    regionProj d L Y * A * regionProj d L Y = Pair.block (d := d) Y A := by
  ext i j
  simp only [regionProj, Pair.block, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
  by_cases hi : i.1 ∈ Y <;> by_cases hj : j.1 ∈ Y <;> simp [hi, hj]

omit [NeZero L] in
lemma block_sub (Y : Region d L) (A B : Kernel d L) :
    Pair.block (d := d) Y (A - B) = Pair.block (d := d) Y A - Pair.block (d := d) Y B := by
  ext i j
  by_cases h : i.1 ∈ Y ∧ j.1 ∈ Y <;> simp [Pair.block, h]

lemma block_subset_eq_regionProj_mul {S T : Region d L} (hST : S ⊆ T) (A : Kernel d L) :
    Pair.block (d := d) S A =
      regionProj d L S * Pair.block (d := d) T A * regionProj d L S := by
  ext i j
  simp only [regionProj, Pair.block, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
  by_cases hi : i.1 ∈ S
  · have hiT : i.1 ∈ T := hST hi
    by_cases hj : j.1 ∈ S
    · have hjT : j.1 ∈ T := hST hj
      simp [hi, hj, hiT, hjT]
    · simp [hi, hj]
  · simp [hi]

theorem matTraceNorm_block_mono {S T : Region d L} (hST : S ⊆ T) (A : Kernel d L) :
    Holes.matTraceNorm (Pair.block (d := d) S A) ≤
      Holes.matTraceNorm (Pair.block (d := d) T A) := by
  rw [block_subset_eq_regionProj_mul hST A]
  simpa using matTraceNorm_mul_mul_le (opBound_regionProj S) (opBound_regionProj S)
    (Pair.block (d := d) T A)

/-- If a cell is `full` for `p : Pair d L` at tolerance `η` (with `0 ≤ R`), then it is `E`-full
on `B ∩ E` at the same tolerance `η` for every region `E` (Section 15.3). -/
theorem Pair.full.efull {p : Pair d L} {R η : ℝ} (hR : 0 ≤ R) {B : Region d L}
    (hf : p.full R η B) (E : Region d L) :
    p.efull R η B E := by
  obtain ⟨_, χ₀, hχ₀, hspin, htr⟩ := hf
  refine ⟨χ₀, hχ₀, ?_, (matTraceNorm_block_mono Finset.inter_subset_left _).trans htr⟩
  refine (div_le_div_of_nonneg_right ?_ (pow_nonneg hR _)).trans hspin
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
    fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end BlockMono

/-! ### Reference Fermi ball block positivity and trace norm -/

section BallKernelBlock
variable {d : Dim} {L : ℕ} [NeZero L]

private lemma fermiIntegrand_integrable_local (m : ℝ) (z : Fin d.toNat → ℝ) :
    Integrable (fun p : Mom d.toNat =>
      if ‖p‖ ^ 2 < m then
        Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * z j : ℝ) : ℂ))
      else 0) (HubbardPlane.momMeasure d.toNat) := by
  have hs : MeasurableSet {p : Mom d.toNat | ‖p‖ ^ 2 < m} :=
    (isOpen_Iio.preimage (continuous_norm.pow 2)).measurableSet
  have hcont : Continuous fun p : Mom d.toNat =>
      Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * z j : ℝ) : ℂ)) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_finsetSum Finset.univ fun j _ =>
          ((EuclideanSpace.proj j).continuous).mul continuous_const)))
  have hmeas : AEStronglyMeasurable (fun p : Mom d.toNat =>
      if ‖p‖ ^ 2 < m then
        Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * z j : ℝ) : ℂ))
      else 0) (HubbardPlane.momMeasure d.toNat) := by
    change AEStronglyMeasurable (Set.indicator {p : Mom d.toNat | ‖p‖ ^ 2 < m} _) _
    exact (hcont.measurable.indicator hs).aestronglyMeasurable
  have hdom : Integrable
      (Set.indicator (Metric.closedBall (0 : Mom d.toNat) (Real.sqrt (max m 0)))
        (fun _ => (1 : ℝ))) (HubbardPlane.momMeasure d.toNat) := by
    have h1 : IntegrableOn (fun _ : Mom d.toNat => (1 : ℝ))
        (Metric.closedBall (0 : Mom d.toNat) (Real.sqrt (max m 0))) volume :=
      continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
    exact (h1.integrable_indicator Metric.isClosed_closedBall.measurableSet).smul_measure
      ENNReal.ofReal_ne_top
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun p => ?_)
  by_cases hp : ‖p‖ ^ 2 < m
  · simp only [hp, ↓reduceIte, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, Real.exp_zero]
    have hmem : p ∈ Metric.closedBall (0 : Mom d.toNat) (Real.sqrt (max m 0)) := by
      rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg p)]
      exact Real.sqrt_le_sqrt (hp.le.trans (le_max_left _ _))
    rw [Set.indicator_of_mem hmem]
  · simp only [hp, ↓reduceIte, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) p

/-- Under `CommonLift B'`, the compressed Fermi-ball kernel `block B' (ballKernel d L R χ₀)`
is positive semidefinite. -/
theorem ballKernel_block_posSemidef {R : ℝ} (hR : 0 < R) (χ₀ : Spinor)
    {B' : Region d L} (hlift : CommonLift B') :
    (Pair.block (d := d) B' (Pair.ballKernel d L R χ₀)).PosSemidef := by
  rcases hlift with ⟨lift, hlift_eq⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Pair.block, Pair.ballKernel, Matrix.of_apply]
    by_cases hij : j.1 ∈ B' ∧ i.1 ∈ B'
    · rcases hij with ⟨hjB, hiB⟩
      simp only [hiB, hjB, and_self, ↓reduceIte]
      have hproj : star (rankOneProj χ₀ j.2 i.2) = rankOneProj χ₀ i.2 j.2 := by
        simp [rankOneProj, mul_comm]
      have hR_star : star ((R : ℂ) ^ d.toNat) = (R : ℂ) ^ d.toNat := by
        simp [← Complex.ofReal_pow]
      have hwc_ji : (fun a => (windowCoord (j.1 a - i.1 a) : ℝ) / R) =
          fun a => (((lift j.1 a - lift i.1 a : ℤ) : ℝ) / R) := by
        funext a; rw [hlift_eq j.1 hjB i.1 hiB a]
      have hwc_ij : (fun a => (windowCoord (i.1 a - j.1 a) : ℝ) / R) =
          fun a => (((lift i.1 a - lift j.1 a : ℤ) : ℝ) / R) := by
        funext a; rw [hlift_eq i.1 hiB j.1 hjB a]
      rw [star_div₀, star_mul', hproj, hR_star, hwc_ji, hwc_ij]
      congr 2
      unfold fermiKernel
      rw [RCLike.star_def, ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      by_cases hp : ‖p‖ ^ 2 < kappaConst d
      · simp only [hp, ↓reduceIte, ← Complex.exp_conj]
        congr 1
        have hneg : (∑ a : Fin d.toNat, p a * (((lift j.1 a - lift i.1 a : ℤ) : ℝ) / R)) =
            -(∑ a : Fin d.toNat, p a * (((lift i.1 a - lift j.1 a : ℤ) : ℝ) / R)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => by push_cast; ring
        rw [hneg]
        simp [Complex.conj_I]
      · simp [hp]
    · have hij' : ¬(i.1 ∈ B' ∧ j.1 ∈ B') := fun h => hij ⟨h.2, h.1⟩
      simp [hij, hij']
  · intro c
    let w (x : Sites d L) : ℂ :=
      if x ∈ B' then ∑ s : Fin 2, star (χ₀ s) * c (x, s) else 0
    have hxy : ∀ x y : Sites d L,
        (∑ s₁ : Fin 2, star (c (x, s₁)) *
          ∑ s₂ : Fin 2, Pair.block (d := d) B' (Pair.ballKernel d L R χ₀) (x, s₁) (y, s₂) *
            c (y, s₂)) =
        (((R ^ d.toNat)⁻¹ : ℝ) : ℂ) *
          (star (w x) * w y *
            fermiKernel d (kappaConst d)
              (fun a => ((lift x a : ℝ) - (lift y a : ℝ)) / R)) := by
      intro x y
      by_cases hmem : x ∈ B' ∧ y ∈ B'
      · rcases hmem with ⟨hx, hy⟩
        have hwc : (fun a => (windowCoord (x a - y a) : ℝ) / R) =
            fun a => ((lift x a : ℝ) - (lift y a : ℝ)) / R := by
          funext a; rw [hlift_eq x hx y hy a]; push_cast; ring
        simp only [Pair.block, Pair.ballKernel, Matrix.of_apply, hx, hy, and_self, ↓reduceIte]
        rw [hwc]
        set fk := fermiKernel d (kappaConst d) (fun a => ((lift x a : ℝ) - (lift y a : ℝ)) / R)
        simp only [w, hx, hy, ↓reduceIte, Fin.sum_univ_two, rankOneProj, Matrix.of_apply,
          RCLike.star_def, map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
          Complex.ofReal_inv, Complex.ofReal_pow, div_eq_mul_inv]
        ring
      · have hw0 : star (w x) * w y = 0 := by
          by_cases hx : x ∈ B'
          · have hy : y ∉ B' := fun hy => hmem ⟨hx, hy⟩
            simp [w, hy]
          · simp [w, hx]
        rw [hw0, zero_mul, mul_zero]
        simp [Pair.block, Matrix.of_apply, hmem]
    have h1 : star c ⬝ᵥ (Pair.block (d := d) B' (Pair.ballKernel d L R χ₀)) *ᵥ c =
        (((R ^ d.toNat)⁻¹ : ℝ) : ℂ) *
          ∑ x : Sites d L, ∑ y : Sites d L,
            star (w x) * w y *
              fermiKernel d (kappaConst d)
                (fun a => ((lift x a : ℝ) - (lift y a : ℝ)) / R) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      simp_rw [Fintype.sum_prod_type]
      calc (∑ x : Sites d L, ∑ s₁ : Fin 2, star (c (x, s₁)) *
              ∑ y : Sites d L, ∑ s₂ : Fin 2,
                Pair.block (d := d) B' (Pair.ballKernel d L R χ₀) (x, s₁) (y, s₂) * c (y, s₂))
          = ∑ x : Sites d L, ∑ y : Sites d L, ∑ s₁ : Fin 2, star (c (x, s₁)) *
              ∑ s₂ : Fin 2,
                Pair.block (d := d) B' (Pair.ballKernel d L R χ₀) (x, s₁) (y, s₂) * c (y, s₂) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
        _ = ∑ x : Sites d L, ∑ y : Sites d L,
              (((R ^ d.toNat)⁻¹ : ℝ) : ℂ) *
                (star (w x) * w y *
                  fermiKernel d (kappaConst d)
                    (fun a => ((lift x a : ℝ) - (lift y a : ℝ)) / R)) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hxy x y
        _ = (((R ^ d.toNat)⁻¹ : ℝ) : ℂ) *
              ∑ x : Sites d L, ∑ y : Sites d L,
                star (w x) * w y *
                  fermiKernel d (kappaConst d)
                    (fun a => ((lift x a : ℝ) - (lift y a : ℝ)) / R) := by
            simp_rw [← Finset.mul_sum]
    let f (x y : Sites d L) (p : Mom d.toNat) : ℂ :=
      star (w x) * w y *
        if ‖p‖ ^ 2 < kappaConst d then
          Complex.exp (Complex.I *
            ((∑ a : Fin d.toNat, p a * (((lift x a : ℝ) - (lift y a : ℝ)) / R) : ℝ) : ℂ))
        else 0
    have hf_int : ∀ x y : Sites d L, Integrable (f x y) (HubbardPlane.momMeasure d.toNat) :=
      fun x y => (fermiIntegrand_integrable_local (kappaConst d) _).const_mul (star (w x) * w y)
    have h2 : (∑ x : Sites d L, ∑ y : Sites d L,
          star (w x) * w y *
            fermiKernel d (kappaConst d)
              (fun a => ((lift x a : ℝ) - (lift y a : ℝ)) / R)) =
        ∫ p : Mom d.toNat, (∑ x : Sites d L, ∑ y : Sites d L, f x y p)
          ∂(HubbardPlane.momMeasure d.toNat) := by
      have hterm : ∀ x y : Sites d L,
          star (w x) * w y *
            fermiKernel d (kappaConst d)
              (fun a => ((lift x a : ℝ) - (lift y a : ℝ)) / R) =
          ∫ p : Mom d.toNat, f x y p ∂(HubbardPlane.momMeasure d.toNat) := by
        intro x y
        unfold fermiKernel f
        rw [← integral_const_mul]
      simp_rw [hterm]
      have hy_int : ∀ x : Sites d L,
          (∑ y : Sites d L, ∫ p : Mom d.toNat, f x y p ∂(HubbardPlane.momMeasure d.toNat)) =
            ∫ p : Mom d.toNat, (∑ y : Sites d L, f x y p) ∂(HubbardPlane.momMeasure d.toNat) :=
        fun x => (integral_finsetSum Finset.univ fun y _ => hf_int x y).symm
      simp_rw [hy_int]
      exact (integral_finsetSum Finset.univ fun x _ =>
        integrable_finsetSum Finset.univ fun y _ => hf_int x y).symm
    let ψ (p : Mom d.toNat) : ℂ :=
      ∑ y : Sites d L, w y *
        Complex.exp (-Complex.I *
          ((∑ a : Fin d.toNat, p a * ((lift y a : ℝ) / R) : ℝ) : ℂ))
    let g (p : Mom d.toNat) : ℝ :=
      if ‖p‖ ^ 2 < kappaConst d then ‖ψ p‖ ^ 2 else 0
    have hpt : ∀ p : Mom d.toNat,
        (∑ x : Sites d L, ∑ y : Sites d L, f x y p) = ((g p : ℝ) : ℂ) := by
      intro p
      dsimp only [f, g]
      by_cases hp : ‖p‖ ^ 2 < kappaConst d
      · simp only [hp, ↓reduceIte]
        have hψ : star (ψ p) * ψ p = ((‖ψ p‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [← hψ]
        dsimp only [ψ]
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [star_mul', RCLike.star_def, ← Complex.exp_conj]
        have hconj_arg : conj (-Complex.I *
            ((∑ a : Fin d.toNat, p a * ((lift x a : ℝ) / R) : ℝ) : ℂ)) =
            Complex.I * ((∑ a : Fin d.toNat, p a * ((lift x a : ℝ) / R) : ℝ) : ℂ) := by
          simp [Complex.conj_I]
        rw [hconj_arg]
        have hexp_eq : Complex.exp (Complex.I *
              ((∑ a : Fin d.toNat, p a * (((lift x a : ℝ) - (lift y a : ℝ)) / R) : ℝ) : ℂ)) =
            Complex.exp (Complex.I *
              ((∑ a : Fin d.toNat, p a * ((lift x a : ℝ) / R) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I *
              ((∑ a : Fin d.toNat, p a * ((lift y a : ℝ) / R) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          have hlin : (∑ a : Fin d.toNat, p a * (((lift x a : ℝ) - (lift y a : ℝ)) / R)) =
              (∑ a : Fin d.toNat, p a * ((lift x a : ℝ) / R)) -
              (∑ a : Fin d.toNat, p a * ((lift y a : ℝ) / R)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun a _ => by ring
          rw [hlin, Complex.ofReal_sub]
          ring
        rw [hexp_eq, ← RCLike.star_def]
        ring
      · simp [hp]
    rw [h1, h2]
    simp_rw [hpt]
    rw [integral_complex_ofReal, ← Complex.ofReal_mul, Complex.nonneg_iff]
    refine ⟨?_, (Complex.ofReal_im _).symm⟩
    rw [Complex.ofReal_re]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hR.le _))
      (integral_nonneg fun p => by dsimp [g]; split_ifs <;> positivity)

/-- Real trace of `block B' (ballKernel d L R χ₀)` for a normalized spinor `χ₀`. -/
theorem ballKernel_block_trace {R : ℝ} (hR : 0 < R) {χ₀ : Spinor}
    (hχ₀ : ∑ i : Fin 2, ‖χ₀ i‖ ^ 2 = 1) (B' : Region d L) :
    (Pair.block (d := d) B' (Pair.ballKernel d L R χ₀)).trace.re =
      rhoStarConst d * vol d R B' := by
  rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply]
  have hwc0 : (fun a : Fin d.toNat => (windowCoord ((0 : ZMod L)) : ℝ) / R) = 0 := by
    funext a
    simp [windowCoord]
  have hproj_tr : ∑ s : Fin 2, (rankOneProj χ₀ s s).re = 1 := by
    rw [← hχ₀]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [rankOneProj, Matrix.of_apply]
    rw [mul_comm, RCLike.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsite : ∀ x : Sites d L,
      (∑ s : Fin 2, (Pair.block (d := d) B' (Pair.ballKernel d L R χ₀) (x, s) (x, s)).re) =
        if x ∈ B' then rhoStarConst d / R ^ d.toNat else 0 := by
    intro x
    by_cases hx : x ∈ B'
    · simp only [Pair.block, Pair.ballKernel, Matrix.of_apply, hx, and_self, ↓reduceIte, sub_self]
      rw [hwc0, Sec7Palm.fermiKernel_zero_eq_rhoStar d]
      have hterm : ∀ s : Fin 2,
          (rankOneProj χ₀ s s * ((rhoStarConst d : ℝ) : ℂ) / (R : ℂ) ^ d.toNat).re =
            (rankOneProj χ₀ s s).re * (rhoStarConst d / R ^ d.toNat) := by
        intro s
        have hce : rankOneProj χ₀ s s * ((rhoStarConst d : ℝ) : ℂ) / (R : ℂ) ^ d.toNat =
            rankOneProj χ₀ s s * (((rhoStarConst d / R ^ d.toNat : ℝ) : ℂ)) := by
          push_cast; ring
        rw [hce, mul_comm (rankOneProj χ₀ s s), Complex.re_ofReal_mul, mul_comm]
      simp_rw [hterm, ← Finset.sum_mul, hproj_tr, one_mul]
    · simp [Pair.block, Matrix.of_apply, hx]
  simp_rw [hsite]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  unfold vol
  have hRne : R ^ d.toNat ≠ 0 := (pow_pos hR _).ne'
  field_simp

/-- Under `CommonLift B'`, the trace norm of `block B' (ballKernel d L R χ₀)` equals
`ρ_* vol(B')`. -/
theorem ballKernel_block_matTraceNorm {R : ℝ} (hR : 0 < R) {χ₀ : Spinor}
    (hχ₀ : ∑ i : Fin 2, ‖χ₀ i‖ ^ 2 = 1) {B' : Region d L} (hlift : CommonLift B') :
    Holes.matTraceNorm (Pair.block (d := d) B' (Pair.ballKernel d L R χ₀)) =
      rhoStarConst d * vol d R B' := by
  rw [Holes.matTraceNorm_of_posSemidef (ballKernel_block_posSemidef hR χ₀ hlift)]
  exact ballKernel_block_trace hR hχ₀ B'

end BallKernelBlock

/-! ### Matrix realizations of `𝒮`, `M`, scalar modulation, and lattice differences -/

lemma spinOscFactor_nonneg (d : Dim) (ς ζ : ℝ) : 0 ≤ spinOscFactor d ς ζ := by
  unfold spinOscFactor
  exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))

section SmoothedOperators
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Matrix realization of the Whitney averaging operator `𝒮 ⊗ I₂` on `Orb d L`. -/
def whitneyMatrix (d : Dim) (L : ℕ) [NeZero L] (ς : ℝ) (kc : ℕ) (E : Region d L) :
    Kernel d L :=
  Matrix.of fun i j => if i.2 = j.2 then (Whitney.whitneyKernel d L ς kc E i.1 j.1 : ℂ) else 0

/-- Matrix realization of a translation-invariant scalar torus convolution `f * ·` on `Orb d L`. -/
def torusConvMatrix (d : Dim) (L : ℕ) (f : Sites d L → ℝ) : Kernel d L :=
  Matrix.of fun i j => if i.2 = j.2 then (f (i.1 - j.1) : ℂ) else 0

/-- Site-diagonal `2 × 2` spin matrix operator `(M · ψ)(x) = M(x) ψ(x)` on `Orb d L`. -/
def spinBlockDiag (d : Dim) (L : ℕ) (M : Sites d L → Matrix (Fin 2) (Fin 2) ℂ) : Kernel d L :=
  Matrix.of fun i j => if i.1 = j.1 then M i.1 i.2 j.2 else 0

/-- Site-diagonal scalar multiplication `(φ · ψ)(x, s) = φ(x) ψ(x, s)` on `Orb d L`. -/
def scalarSiteDiag (d : Dim) (L : ℕ) (φ : Sites d L → ℝ) : Kernel d L :=
  Matrix.diagonal fun i => (φ i.1 : ℂ)

/-- Scaled forward lattice difference operator `(∇_a ψ)(x, s) = R (ψ(x + e_a, s) - ψ(x, s))`. -/
def scaledDiffMat (d : Dim) (L : ℕ) (a : Fin d.toNat) (R : ℝ) : Kernel d L :=
  Matrix.of fun i j =>
    if i.2 = j.2 then
      (if j.1 = i.1 + Pi.single a 1 then (R : ℂ) else 0) -
        (if j.1 = i.1 then (R : ℂ) else 0)
    else 0

/-- Smoothed one-body factor `G = M 𝒮 F` (equation (11.1) / Lemma 12.3). -/
def smoothedFactor (d : Dim) {L : ℕ} [NeZero L] {α : Type*} [Fintype α]
    (ς : ℝ) (kc : ℕ) (E : Region d L) (M : Sites d L → Matrix (Fin 2) (Fin 2) ℂ)
    (F : Matrix (Orb d L) α ℂ) : Matrix (Orb d L) α ℂ :=
  spinBlockDiag d L M * (whitneyMatrix d L ς kc E * F)

/-- Reference constant-direction smoothed Fermi-ball density `P_p 𝒮_c (1_{B'} Γ_p 1_{B'}) 𝒮_c P_p`
with `P_p = rankOneProj χ₀` and `𝒮_c = torusConvMatrix (whitneyConvKernel d L kc)`. -/
def refSmoothedMatrix (d : Dim) (L : ℕ) [NeZero L] (R : ℝ) (kc : ℕ)
    (B E : Region d L) (χ₀ : Spinor) : Kernel d L :=
  let P_op := spinBlockDiag d L (fun _ => rankOneProj χ₀)
  let K_op := torusConvMatrix d L (Whitney.whitneyConvKernel d L kc)
  let Γ₀ := Pair.block (d := d) (B ∩ E) (Pair.ballKernel d L R χ₀)
  (P_op * K_op) * Γ₀ * (P_op * K_op)ᴴ

omit [NeZero L] in
lemma spinBlockDiag_sub (M₁ M₂ : Sites d L → Matrix (Fin 2) (Fin 2) ℂ) :
    spinBlockDiag d L M₁ - spinBlockDiag d L M₂ = spinBlockDiag d L (fun x => M₁ x - M₂ x) := by
  ext i j
  by_cases h : i.1 = j.1 <;> simp [spinBlockDiag, h]

lemma spinBlockDiag_mul_apply {α : Type*} [Fintype α]
    (M : Sites d L → Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (Orb d L) α ℂ)
    (i : Orb d L) (k : α) :
    (spinBlockDiag d L M * A) i k = ∑ s : Fin 2, M i.1 i.2 s * A (i.1, s) k := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i.1]
  · simp [spinBlockDiag]
  · intro y _ hy
    simp [spinBlockDiag, Ne.symm hy]
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma whitneyMatrix_mulVec_apply (ς : ℝ) (kc : ℕ) (E : Region d L)
    (w : Orb d L → ℂ) (x : Sites d L) (s : Fin 2) :
    (whitneyMatrix d L ς kc E *ᵥ w) (x, s) =
      Whitney.whitneyS d L ς kc E (fun y => w (y, s)) x := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Whitney.whitneyS_eq_sum_univ_kernel]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single s]
  · simp [whitneyMatrix, Complex.real_smul]
  · intro s' _ hs'
    simp [whitneyMatrix, Ne.symm hs']
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Pointwise identity `(G(x, ·, k)) = M(x) (𝒮 F(·, ·, k))(x)` linking `smoothedFactor`
to `Whitney.whitneyS`. -/
theorem smoothedFactor_spinor_eq {α : Type*} [Fintype α]
    (ς : ℝ) (kc : ℕ) (E : Region d L) (M : Sites d L → Matrix (Fin 2) (Fin 2) ℂ)
    (F : Matrix (Orb d L) α ℂ) (x : Sites d L) (k : α) :
    (fun s : Fin 2 => smoothedFactor d ς kc E M F (x, s) k) =
      M x *ᵥ Whitney.whitneyS d L ς kc E (fun y s => F (y, s) k) x := by
  funext s
  unfold smoothedFactor
  rw [spinBlockDiag_mul_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun s' _ => ?_
  congr 1
  have hcol : (whitneyMatrix d L ς kc E * F) (x, s') k =
      (whitneyMatrix d L ς kc E *ᵥ (fun j => F j k)) (x, s') := rfl
  rw [hcol, whitneyMatrix_mulVec_apply, Whitney.whitneyS_eq_sum_univ_kernel,
    Whitney.whitneyS_eq_sum_univ_kernel, Finset.sum_apply]
  exact Finset.sum_congr rfl fun y _ => by simp [Complex.real_smul]

lemma torusConvMatrix_mulVec_apply (f : Sites d L → ℝ)
    (w : Orb d L → ℂ) (x : Sites d L) (s : Fin 2) :
    (torusConvMatrix d L f *ᵥ w) (x, s) =
      ∑ y : Sites d L, (f (x - y) : ℂ) * w (y, s) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single s]
  · simp [torusConvMatrix]
  · intro s' _ hs'
    simp [torusConvMatrix, Ne.symm hs']
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma scaledDiffMat_mul_apply {α : Type*} [Fintype α]
    (a : Fin d.toNat) (R : ℝ) (A : Matrix (Orb d L) α ℂ) (i : Orb d L) (k : α) :
    (scaledDiffMat d L a R * A) i k =
      (R : ℂ) * (A (i.1 + Pi.single a 1, i.2) k - A i k) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hs : ∀ y : Sites d L,
      (∑ s' : Fin 2, scaledDiffMat d L a R i (y, s') * A (y, s') k) =
        ((if y = i.1 + Pi.single a 1 then (R : ℂ) else 0) -
          (if y = i.1 then (R : ℂ) else 0)) * A (y, i.2) k := by
    intro y
    rw [Finset.sum_eq_single i.2]
    · simp [scaledDiffMat]
    · intro s' _ hs'
      simp [scaledDiffMat, Ne.symm hs']
    · intro h
      exact (h (Finset.mem_univ _)).elim
  simp_rw [hs, sub_mul]
  rw [Finset.sum_sub_distrib]
  simp [mul_sub]

/-- Discrete product rule `∇_a (φ ·) = (∇_a φ) · + φ(· + e_a) ∇_a` on `Orb d L`. -/
lemma scaledDiffMat_mul_scalarSiteDiag (a : Fin d.toNat) (R : ℝ) (φ : Sites d L → ℝ) :
    scaledDiffMat d L a R * scalarSiteDiag d L φ =
      scalarSiteDiag d L (fun x => R * (φ (x + Pi.single a 1) - φ x)) +
        scalarSiteDiag d L (fun x => φ (x + Pi.single a 1)) * scaledDiffMat d L a R := by
  ext ⟨x, s₁⟩ ⟨y, s₂⟩
  rw [scaledDiffMat_mul_apply]
  simp only [scalarSiteDiag, Matrix.add_apply, Matrix.diagonal_mul, Matrix.diagonal_apply,
    Prod.mk.injEq, scaledDiffMat, Matrix.of_apply, Complex.ofReal_mul, Complex.ofReal_sub]
  by_cases hs : s₁ = s₂
  · subst hs
    have hsym1 : (x + Pi.single a 1 = y) ↔ (y = x + Pi.single a 1) := eq_comm
    have hsym0 : (x = y) ↔ (y = x) := eq_comm
    simp only [hsym1, hsym0, and_true, ↓reduceIte]
    by_cases hy1 : y = x + Pi.single a 1 <;> by_cases hy0 : y = x <;>
      simp only [hy1, hy0, ↓reduceIte] <;> (try split_ifs) <;> ring
  · simp [hs]

/-- Discrete product rule `∇_a (M ·) = (∇_a M) · + M(· + e_a) ∇_a` on `Orb d L`. -/
lemma scaledDiffMat_mul_spinBlockDiag (a : Fin d.toNat) (R : ℝ)
    (M : Sites d L → Matrix (Fin 2) (Fin 2) ℂ) :
    scaledDiffMat d L a R * spinBlockDiag d L M =
      spinBlockDiag d L (fun x => (R : ℂ) • (M (x + Pi.single a 1) - M x)) +
        spinBlockDiag d L (fun x => M (x + Pi.single a 1)) * scaledDiffMat d L a R := by
  ext ⟨x, s₁⟩ ⟨y, s₂⟩
  rw [scaledDiffMat_mul_apply, Matrix.add_apply, spinBlockDiag_mul_apply]
  have hsum : (∑ s : Fin 2, M (x + Pi.single a 1) s₁ s * scaledDiffMat d L a R (x, s) (y, s₂)) =
      M (x + Pi.single a 1) s₁ s₂ *
        ((if y = x + Pi.single a 1 then (R : ℂ) else 0) -
          (if y = x then (R : ℂ) else 0)) := by
    rw [Finset.sum_eq_single s₂]
    · simp [scaledDiffMat]
    · intro s _ hs
      simp [scaledDiffMat, hs]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [hsum]
  simp only [spinBlockDiag, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  have hsym1 : (x + Pi.single a 1 = y) ↔ (y = x + Pi.single a 1) := eq_comm
  have hsym0 : (x = y) ↔ (y = x) := eq_comm
  simp only [hsym1, hsym0]
  by_cases hy1 : y = x + Pi.single a 1 <;> by_cases hy0 : y = x <;>
    simp only [hy1, hy0, ↓reduceIte] <;> (try split_ifs) <;> ring

/-- Scaled difference of a torus convolution equals convolution with the scaled difference. -/
lemma scaledDiffMat_mul_torusConvMatrix (a : Fin d.toNat) (R : ℝ) (f : Sites d L → ℝ) :
    scaledDiffMat d L a R * torusConvMatrix d L f =
      torusConvMatrix d L (fun z => R * (f (z + Pi.single a 1) - f z)) := by
  ext ⟨x, s₁⟩ ⟨y, s₂⟩
  rw [scaledDiffMat_mul_apply]
  by_cases hs : s₁ = s₂
  · subst hs
    have hshift : x + Pi.single a 1 - y = x - y + Pi.single a 1 := by abel
    simp [torusConvMatrix, hshift]
  · simp [torusConvMatrix, hs]

lemma regionProj_comm_spinBlockDiag (Y : Region d L)
    (M : Sites d L → Matrix (Fin 2) (Fin 2) ℂ) :
    regionProj d L Y * spinBlockDiag d L M = spinBlockDiag d L M * regionProj d L Y := by
  ext i j
  simp only [regionProj, spinBlockDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
  by_cases hij : i.1 = j.1 <;> simp [hij]

lemma regionProj_comm_scalarSiteDiag (Y : Region d L) (φ : Sites d L → ℝ) :
    regionProj d L Y * scalarSiteDiag d L φ = scalarSiteDiag d L φ * regionProj d L Y := by
  rw [regionProj, scalarSiteDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; ring

lemma regionProj_mul_scaledDiffMat_loc {Y Y₁ : Region d L} (a : Fin d.toNat) (R : ℝ)
    (hY : ∀ x ∈ Y, x ∈ Y₁ ∧ x + Pi.single a 1 ∈ Y₁) :
    regionProj d L Y * scaledDiffMat d L a R =
      regionProj d L Y * scaledDiffMat d L a R * regionProj d L Y₁ := by
  ext ⟨x, s₁⟩ ⟨y, s₂⟩
  simp only [regionProj, Matrix.diagonal_mul, Matrix.mul_diagonal, scaledDiffMat, Matrix.of_apply]
  by_cases hx : x ∈ Y
  · obtain ⟨hx1, hxa1⟩ := hY x hx
    by_cases hs : s₁ = s₂
    · subst hs
      by_cases hy1 : y = x + Pi.single a 1
      · subst hy1; simp [hx, hxa1]
      · by_cases hy0 : y = x
        · subst hy0; simp [hx, hx1]
        · simp [hx, hy1, hy0]
    · simp [hs]
  · simp [hx]

/-- Support radius of `whitneyKernel` on any cell: `whitneyKernel d L ς kc E x y = 0` whenever
`2^kc ≤ torusMaxDist x y` (no `Eᶜ.Nonempty` hypothesis required). -/
lemma whitneyKernel_eq_zero_of_torusMaxDist_ge {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (E : Region d L) {x y : Sites d L} (hdist : 2 ^ kc ≤ torusMaxDist x y) :
    Whitney.whitneyKernel d L ς kc E x y = 0 := by
  unfold Whitney.whitneyKernel Whitney.projKernel
  suffices h0 : (∑ u ∈ Whitney.dyadicShifts d kc,
      ∑ W ∈ Whitney.whitneyCubes d L ς kc E u,
        if x ∈ W ∧ y ∈ W then (W.card : ℝ)⁻¹ else 0) = 0 by
    rw [h0, mul_zero]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun W hW => ?_
  have hnot : ¬(x ∈ W ∧ y ∈ W) := by
    rintro ⟨hxW, hyW⟩
    obtain ⟨k, hkle, hkgrid, _⟩ := Whitney.whitneyCubes_mem_dyadicGrid hW
    have hLk : 2 ^ k ∣ L := (Nat.pow_dvd_pow 2 hkle).trans hL
    have hqL : 2 ^ k ≤ L := Nat.le_of_dvd (NeZero.pos L) hLk
    rcases Finset.mem_image.mp hkgrid with ⟨a, _, hWcube⟩
    have hx_cube : x ∈ cube (2 ^ k) (a + Whitney.shiftSite u) := hWcube ▸ hxW
    have hy_cube : y ∈ cube (2 ^ k) (a + Whitney.shiftSite u) := hWcube ▸ hyW
    have hlt : torusMaxDist x y < 2 ^ k :=
      Whitney.torusMaxDist_lt_of_mem_cube (by positivity) hqL hx_cube hy_cube
    have hpow : 2 ^ k ≤ 2 ^ kc := Nat.pow_le_pow_right (by norm_num) hkle
    omega
  simp [hnot]

/-- General localization of `whitneyMatrix` on any subset `Y ⊆ away d (2^kc) Bᶜ`: only inputs
from `B ∩ E` enter `(1_Y 𝒮)`. -/
lemma regionProj_mul_whitneyMatrix_loc {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {Y B E : Region d L} (hYB : Y ⊆ away d ((2 ^ kc : ℕ) : ℝ) Bᶜ) :
    regionProj d L Y * whitneyMatrix d L ς kc E =
      regionProj d L Y * whitneyMatrix d L ς kc E * regionProj d L (B ∩ E) := by
  ext ⟨x, s₁⟩ ⟨y, s₂⟩
  simp only [regionProj, Matrix.diagonal_mul, Matrix.mul_diagonal, whitneyMatrix, Matrix.of_apply]
  by_cases hx : x ∈ Y
  · by_cases hs : s₁ = s₂
    · subst hs
      by_cases hyBE : y ∈ B ∩ E
      · simp [hx, hyBE]
      · have h0 : Whitney.whitneyKernel d L ς kc E x y = 0 := by
          by_cases hyE : y ∈ E
          · have hyB : y ∉ B := fun hyB => hyBE (Finset.mem_inter.mpr ⟨hyB, hyE⟩)
            have hge : ((2 ^ kc : ℕ) : ℝ) ≤ (torusMaxDist x y : ℝ) :=
              (Finset.mem_filter.mp (hYB hx)).2 y (Finset.mem_compl.mpr hyB)
            exact whitneyKernel_eq_zero_of_torusMaxDist_ge hL E (by exact_mod_cast hge)
          · exact Whitney.whitneyKernel_eq_zero_of_notMem_right x hyE
        simp [hx, hyBE, h0]
    · simp [hs]
  · simp [hx]

/-- Deep-interior localization: on `Y₁ ⊆ away d R Bᶜ ∩ away d (2 * ζ * R) Eᶜ` with
`2^kc ≤ ς * ζ * R` and `2^kc ≤ R` (and `2 * ζ * R ≥ 2^kc` when `ς ≤ 1`), `1_{Y₁} 𝒮` coincides
with `1_{Y₁} 𝒮_c 1_{B ∩ E}`. -/
lemma regionProj_mul_whitneyMatrix_eq_conv_loc {ς ζ R : ℝ}
    (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (hac : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hac_R : ((2 ^ kc : ℕ) : ℝ) ≤ R)
    {Y₁ B E : Region d L}
    (hY₁B : Y₁ ⊆ away d R Bᶜ) (hY₁E : Y₁ ⊆ away d (2 * ζ * R) Eᶜ) :
    regionProj d L Y₁ * whitneyMatrix d L ς kc E =
      regionProj d L Y₁ * torusConvMatrix d L (Whitney.whitneyConvKernel d L kc) *
        regionProj d L (B ∩ E) := by
  have hac_pos : (0 : ℝ) < ((2 ^ kc : ℕ) : ℝ) := by positivity
  have hζR_pos : 0 < ζ * R := by nlinarith
  ext ⟨x, s₁⟩ ⟨y, s₂⟩
  simp only [regionProj, Matrix.diagonal_mul, Matrix.mul_diagonal, whitneyMatrix,
    torusConvMatrix, Matrix.of_apply]
  by_cases hx : x ∈ Y₁
  · by_cases hs : s₁ = s₂
    · subst hs
      have hker := whitneyKernel_eq_convKernel_of_away hς₀ hς₁ hL hac (hY₁E hx) y
      rw [hker]
      by_cases hyBE : y ∈ B ∩ E
      · simp [hx, hyBE]
      · have h0 : Whitney.whitneyConvKernel d L kc (x - y) = 0 := by
          by_contra hne
          have hlt_nat : torusMaxDist x y < 2 ^ kc :=
            torusMaxDist_lt_of_whitneyConvKernel_ne_zero hne
          have hlt : (torusMaxDist x y : ℝ) < ((2 ^ kc : ℕ) : ℝ) := by exact_mod_cast hlt_nat
          have hyB : y ∈ B := mem_of_away_compl_of_dist_lt (hY₁B hx) (hlt.trans_le hac_R)
          have hyE : y ∈ E := mem_of_away_compl_of_dist_lt (hY₁E hx) (by nlinarith)
          exact hyBE (Finset.mem_inter.mpr ⟨hyB, hyE⟩)
        simp [hx, hyBE, h0]
    · simp [hs]
  · simp [hx]

/-- `OpBound (whitneyMatrix d L ς kc E) 1` from `Whitney.whitneyS_l2_le`. -/
lemma opBound_whitneyMatrix {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L) (E : Region d L) :
    OpBound (whitneyMatrix d L ς kc E) 1 := by
  refine ⟨zero_le_one, fun w => ?_⟩
  rw [one_pow, one_mul, Fintype.sum_prod_type, Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun s _ => ?_
  simp_rw [whitneyMatrix_mulVec_apply]
  have hsupp : (∑ x : Sites d L, ‖Whitney.whitneyS d L ς kc E (fun y => w (y, s)) x‖ ^ 2) =
      ∑ x ∈ E, ‖Whitney.whitneyS d L ς kc E (fun y => w (y, s)) x‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ E) fun x _ hxE => ?_
    simp [Whitney.whitneyS_eq_zero_of_notMem _ hxE]
  rw [hsupp]
  exact (Whitney.whitneyS_l2_le hL E (fun y => w (y, s))).trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)

/-- Young's `ℓ¹ * ℓ² → ℓ²` operator norm bound on `(ℤ / Lℤ)^d × Fin 2`. -/
theorem opBound_torusConvMatrix (f : Sites d L → ℝ) :
    OpBound (torusConvMatrix d L f) (∑ z : Sites d L, |f z|) := by
  let c : ℝ := ∑ z : Sites d L, |f z|
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨hc, fun w => ?_⟩
  have hsub_l : ∀ (x : Sites d L) (g : Sites d L → ℝ),
      (∑ y : Sites d L, g (x - y)) = ∑ z : Sites d L, g z := by
    intro x g
    refine Finset.sum_bij (fun (y : Sites d L) _ => x - y)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => sub_right_injective h)
      (fun z _ => ⟨x - z, Finset.mem_univ _, sub_sub_self x z⟩) (fun _ _ => rfl)
  have hsub_r : ∀ (y : Sites d L) (g : Sites d L → ℝ),
      (∑ x : Sites d L, g (x - y)) = ∑ z : Sites d L, g z := by
    intro y g
    refine Finset.sum_bij (fun (x : Sites d L) _ => x - y)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => sub_left_injective h)
      (fun z _ => ⟨z + y, Finset.mem_univ _, add_sub_cancel_right z y⟩) (fun _ _ => rfl)
  have hpt : ∀ (x : Sites d L) (s : Fin 2),
      ‖(torusConvMatrix d L f *ᵥ w) (x, s)‖ ^ 2 ≤
        c * ∑ y : Sites d L, |f (x - y)| * ‖w (y, s)‖ ^ 2 := by
    intro x s
    rw [torusConvMatrix_mulVec_apply]
    have htri : ‖∑ y : Sites d L, (f (x - y) : ℂ) * w (y, s)‖ ≤
        ∑ y : Sites d L, |f (x - y)| * ‖w (y, s)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hrew : (∑ y : Sites d L, |f (x - y)| * ‖w (y, s)‖) =
        ∑ y : Sites d L,
          Real.sqrt |f (x - y)| * (Real.sqrt |f (x - y)| * ‖w (y, s)‖) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y : Sites d L => Real.sqrt |f (x - y)|)
      (fun y : Sites d L => Real.sqrt |f (x - y)| * ‖w (y, s)‖)
    rw [← hrew] at hcs
    refine hsq.trans (hcs.trans (le_of_eq ?_))
    have h1 : (∑ y : Sites d L, (Real.sqrt |f (x - y)|) ^ 2) = c := by
      have hs : (∑ y : Sites d L, (Real.sqrt |f (x - y)|) ^ 2) =
          ∑ y : Sites d L, |f (x - y)| :=
        Finset.sum_congr rfl fun y _ => Real.sq_sqrt (abs_nonneg _)
      rw [hs, hsub_l x (fun z => |f z|)]
    have h2 : (∑ y : Sites d L, (Real.sqrt |f (x - y)| * ‖w (y, s)‖) ^ 2) =
        ∑ y : Sites d L, |f (x - y)| * ‖w (y, s)‖ ^ 2 :=
      Finset.sum_congr rfl fun y _ => by rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
    rw [h1, h2]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  calc ∑ x : Sites d L, ∑ s : Fin 2, ‖(torusConvMatrix d L f *ᵥ w) (x, s)‖ ^ 2
      ≤ ∑ x : Sites d L, ∑ s : Fin 2, c * ∑ y : Sites d L, |f (x - y)| * ‖w (y, s)‖ ^ 2 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun s _ => hpt x s
    _ = ∑ y : Sites d L, ∑ s : Fin 2,
          c * ((∑ x : Sites d L, |f (x - y)|) * ‖w (y, s)‖ ^ 2) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
        calc (∑ s : Fin 2, ∑ x : Sites d L, ∑ y : Sites d L,
                c * (|f (x - y)| * ‖w (y, s)‖ ^ 2))
            = ∑ s : Fin 2, ∑ y : Sites d L, ∑ x : Sites d L,
                c * (|f (x - y)| * ‖w (y, s)‖ ^ 2) :=
              Finset.sum_congr rfl fun s _ => Finset.sum_comm
          _ = ∑ y : Sites d L, ∑ s : Fin 2, ∑ x : Sites d L,
                c * (|f (x - y)| * ‖w (y, s)‖ ^ 2) := Finset.sum_comm
          _ = ∑ y : Sites d L, ∑ s : Fin 2,
                c * ((∑ x : Sites d L, |f (x - y)|) * ‖w (y, s)‖ ^ 2) := by
              refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => ?_
              rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = c ^ 2 * ∑ y : Sites d L, ∑ s : Fin 2, ‖w (y, s)‖ ^ 2 := by
        simp_rw [hsub_r _ (fun z => |f z|)]
        change (∑ y : Sites d L, ∑ s : Fin 2, c * (c * ‖w (y, s)‖ ^ 2)) = _
        simp_rw [← mul_assoc, ← sq, ← Finset.mul_sum]

lemma opBound_whitneyConvMatrix (kc : ℕ) :
    OpBound (torusConvMatrix d L (Whitney.whitneyConvKernel d L kc)) 1 := by
  have h1 : (∑ z : Sites d L, |Whitney.whitneyConvKernel d L kc z|) = 1 := by
    have hnn : ∀ z : Sites d L, |Whitney.whitneyConvKernel d L kc z| =
        Whitney.whitneyConvKernel d L kc z :=
      fun z => abs_of_nonneg (Whitney.whitneyConvKernel_nonneg kc z)
    simp_rw [hnn]
    exact Whitney.sum_whitneyConvKernel_eq_one kc
  simpa [h1] using opBound_torusConvMatrix (d := d) (L := L) (Whitney.whitneyConvKernel d L kc)

lemma opBound_whitneyConvGradMatrix {kc : ℕ} (hL : 2 ^ kc ∣ L) {R : ℝ} (hR : 0 ≤ R)
    (a : Fin d.toNat) :
    OpBound (torusConvMatrix d L (fun z =>
      R * (Whitney.whitneyConvKernel d L kc (z + Pi.single a 1) -
        Whitney.whitneyConvKernel d L kc z)))
      ((2 : ℝ) ^ d.toNat * R / ((2 ^ kc : ℕ) : ℝ)) := by
  refine (opBound_torusConvMatrix _).mono ?_
  have habs : (∑ z : Sites d L,
      |R * (Whitney.whitneyConvKernel d L kc (z + Pi.single a 1) -
        Whitney.whitneyConvKernel d L kc z)|) =
      ∑ z : Sites d L,
        R * |Whitney.whitneyConvKernel d L kc (z + Pi.single a 1) -
          Whitney.whitneyConvKernel d L kc z| :=
    Finset.sum_congr rfl fun z _ => by rw [abs_mul, abs_of_nonneg hR]
  rw [habs]
  exact sum_abs_whitneyConvKernel_grad_le hL hR a

/-- Operator norm bound for `regionProj Y * spinBlockDiag M` from pointwise `2 × 2` spinor bounds
on `Y`. -/
lemma opBound_regionProj_mul_spinBlockDiag (Y : Region d L)
    (M : Sites d L → Matrix (Fin 2) (Fin 2) ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ x ∈ Y, ∀ ψ : Spinor, sq2 (M x *ᵥ ψ) ≤ c ^ 2 * sq2 ψ) :
    OpBound (regionProj d L Y * spinBlockDiag d L M) c := by
  refine ⟨hc, fun w => ?_⟩
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hvec : ∀ s : Fin 2,
      ((regionProj d L Y * spinBlockDiag d L M) *ᵥ w) (x, s) =
        if x ∈ Y then (M x *ᵥ (fun s' => w (x, s'))) s else 0 := by
    intro s
    rw [← Matrix.mulVec_mulVec, regionProj, Matrix.mulVec_diagonal]
    by_cases hx : x ∈ Y
    · simp only [hx, ↓reduceIte, one_mul]
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · simp [spinBlockDiag, Matrix.mulVec, dotProduct]
      · intro y _ hy; simp [spinBlockDiag, Ne.symm hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [hx]
  simp_rw [hvec]
  by_cases hx : x ∈ Y
  · simp only [hx, ↓reduceIte]
    exact hM x hx (fun s' => w (x, s'))
  · simp only [hx, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]
    exact mul_nonneg (sq_nonneg c) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma opBound_regionProj_mul_scalarSiteDiag (Y : Region d L)
    (φ : Sites d L → ℝ) {c : ℝ} (hc : 0 ≤ c) (hφ : ∀ x ∈ Y, |φ x| ≤ c) :
    OpBound (regionProj d L Y * scalarSiteDiag d L φ) c := by
  rw [regionProj, scalarSiteDiag, Matrix.diagonal_mul_diagonal]
  refine opBound_diagonal _ hc fun i => ?_
  by_cases hi : i.1 ∈ Y
  · simp [hi, Complex.norm_real, Real.norm_eq_abs, hφ i.1 hi]
  · simp [hi, hc]

end SmoothedOperators

/-! ### Abstract product-rule operator decomposition for modulated gradients -/

section AbstractProductRule

private lemma expand_modulated_diff_prod {n : Type*} [Fintype n]
    (PY Da Φ ΔΦ Φ1 M ΔM M1 K ΔK : Matrix n n ℂ)
    (hPY : PY * PY = PY)
    (hcomm_ΔΦ : PY * ΔΦ = ΔΦ * PY) (hcomm_Φ1 : PY * Φ1 = Φ1 * PY)
    (hDaΦ : Da * Φ = ΔΦ + Φ1 * Da)
    (hDaM : Da * M = ΔM + M1 * Da)
    (hDaK : Da * K = ΔK) :
    PY * (Da * Φ) * M * K =
      (PY * ΔΦ) * (PY * M) * K +
        (PY * Φ1) * (PY * ΔM) * K +
        (PY * Φ1) * (PY * M1) * ΔK := by
  have h1 : PY * ΔΦ * M = (PY * ΔΦ) * (PY * M) := by
    calc (PY * ΔΦ) * M = ((PY * PY) * ΔΦ) * M := by rw [hPY]
      _ = (PY * (PY * ΔΦ)) * M := by rw [Matrix.mul_assoc PY PY ΔΦ]
      _ = (PY * (ΔΦ * PY)) * M := by rw [hcomm_ΔΦ]
      _ = (PY * ΔΦ) * (PY * M) := by simp only [Matrix.mul_assoc]
  have h2 : ∀ X : Matrix n n ℂ, PY * Φ1 * X = (PY * Φ1) * (PY * X) := by
    intro X
    calc (PY * Φ1) * X = ((PY * PY) * Φ1) * X := by rw [hPY]
      _ = (PY * (PY * Φ1)) * X := by rw [Matrix.mul_assoc PY PY Φ1]
      _ = (PY * (Φ1 * PY)) * X := by rw [hcomm_Φ1]
      _ = (PY * Φ1) * (PY * X) := by simp only [Matrix.mul_assoc]
  calc PY * (Da * Φ) * M * K
      = PY * (ΔΦ + Φ1 * Da) * M * K := by rw [hDaΦ]
    _ = (PY * ΔΦ * M) * K + PY * Φ1 * (Da * M) * K := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = (PY * ΔΦ) * (PY * M) * K +
          ((PY * Φ1 * ΔM) * K + (PY * Φ1 * M1) * (Da * K)) := by
        rw [h1, hDaM]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = (PY * ΔΦ) * (PY * M) * K +
          (PY * Φ1) * (PY * ΔM) * K +
          (PY * Φ1) * (PY * M1) * ΔK := by
        rw [h2 ΔM, h2 M1, hDaK, ← add_assoc]

private lemma sub_modulated_diff_prod {n : Type*} [Fintype n]
    (AΔΦ AΦ1 BM BP BΔM BM1 K ΔK : Matrix n n ℂ) :
    (AΔΦ * BM * K + AΦ1 * BΔM * K + AΦ1 * BM1 * ΔK) -
      (AΔΦ * BP * K + AΦ1 * 0 * K + AΦ1 * BP * ΔK) =
      AΔΦ * (BM - BP) * K + AΦ1 * BΔM * K + AΦ1 * (BM1 - BP) * ΔK := by
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_sub, Matrix.sub_mul]
  abel

end AbstractProductRule

/-! ### Trace-norm perturbation bounds and arbitrary-cell simple bounds (Lemma 12.3 & eq. (12.2)) -/

section TraceEstimates
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Weighted diagonal sum bound: for any scalar test function `v` on `Y` with `|v(x)| ≤ 1`,
`‖∑_{x ∈ Y} v(x) ∑_s A((x,s),(x,s))‖ ≤ matTraceNorm (block Y A)` (uniformly in `v`). -/
theorem norm_weighted_diag_sum_le_matTraceNorm (Y : Region d L) (A : Kernel d L)
    (v : Sites d L → ℝ) (hv : ∀ x ∈ Y, |v x| ≤ 1) :
    ‖∑ x ∈ Y, (v x : ℂ) * ∑ s : Fin 2, A (x, s) (x, s)‖ ≤
      Holes.matTraceNorm (Pair.block (d := d) Y A) := by
  calc ‖∑ x ∈ Y, (v x : ℂ) * ∑ s : Fin 2, A (x, s) (x, s)‖
      ≤ ∑ x ∈ Y, ‖(v x : ℂ) * ∑ s : Fin 2, A (x, s) (x, s)‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ Y, ∑ s : Fin 2, ‖A (x, s) (x, s)‖ := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |v x| * ‖∑ s : Fin 2, A (x, s) (x, s)‖
            ≤ 1 * ∑ s : Fin 2, ‖A (x, s) (x, s)‖ :=
              mul_le_mul (hv x hx) (norm_sum_le _ _) (norm_nonneg _) zero_le_one
          _ = ∑ s : Fin 2, ‖A (x, s) (x, s)‖ := one_mul _
    _ = ∑ i : Orb d L, ‖Pair.block (d := d) Y A i i‖ := by
        rw [Fintype.sum_prod_type]
        have h1 : ∀ x : Sites d L,
            (∑ s : Fin 2, ‖Pair.block (d := d) Y A (x, s) (x, s)‖) =
              if x ∈ Y then ∑ s : Fin 2, ‖A (x, s) (x, s)‖ else 0 := by
          intro x
          by_cases hx : x ∈ Y <;> simp [Pair.block, hx]
        simp_rw [h1]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ ≤ Holes.matTraceNorm (Pair.block (d := d) Y A) :=
        sum_norm_diag_le_matTraceNorm _

theorem abs_weighted_re_diag_sum_le_matTraceNorm (Y : Region d L) (A : Kernel d L)
    (v : Sites d L → ℝ) (hv : ∀ x ∈ Y, |v x| ≤ 1) :
    |∑ x ∈ Y, v x * ∑ s : Fin 2, (A (x, s) (x, s)).re| ≤
      Holes.matTraceNorm (Pair.block (d := d) Y A) := by
  have hre : (∑ x ∈ Y, v x * ∑ s : Fin 2, (A (x, s) (x, s)).re) =
      (∑ x ∈ Y, (v x : ℂ) * ∑ s : Fin 2, A (x, s) (x, s)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Complex.mul_re]
  rw [hre]
  exact (Complex.abs_re_le_norm _).trans (norm_weighted_diag_sum_le_matTraceNorm Y A v hv)

private lemma rankOneProj_contracts_unit {χ₀ : Spinor}
    (hχ₀ : ∑ i : Fin 2, ‖χ₀ i‖ ^ 2 = 1) (ψ : Spinor) :
    sq2 (rankOneProj χ₀ *ᵥ ψ) ≤ sq2 ψ := by
  rw [rankOneProj_eq_blochProj hχ₀]
  have h1 : ∑ j : Fin 3, (blochVec χ₀ j) ^ 2 = 1 := by
    rw [← euclidNorm3_sq, euclidNorm3_blochVec_unit hχ₀, one_pow]
  exact blochProj_contracts_unit h1 ψ

/-- Trace-norm bound comparing the smoothed density `G Gᴴ` to `refSmoothedMatrix` on any
`Y ⊆ away d R Bᶜ ∩ away d (3 * ζ * R) Eᶜ` inside an `E`-full cell. -/
theorem traceNorm_smoothed_density_sub_le {α : Type*} [Fintype α]
    {ς ζ R η' : ℝ} (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) (hζ : 0 < ζ) (hR : 0 < R)
    (hζR : 1 ≤ ζ * R) {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (hac_lo : ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ))
    (hac_hi : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hac_R : ((2 ^ kc : ℕ) : ℝ) + 1 ≤ R)
    {B E Y : Region d L} (hlift : CommonLift (B ∩ E))
    (hYB : Y ⊆ away d R Bᶜ) (hYE : Y ⊆ away d (3 * ζ * R) Eᶜ)
    {n : Sites d L → Fin 3 → ℝ} {F : Matrix (Orb d L) α ℂ} {χ₀ : Spinor}
    (hefull : IsEFull d R η' B E n (F * Fᴴ) χ₀)
    (hη_small : spinOscFactor d ς ζ * Real.sqrt (max 0 η') ≤ 1 / 4)
    {M : Sites d L → Matrix (Fin 2) (Fin 2) ℂ}
    (hM_eq : ∀ x ∈ Y, (3 / 4 : ℝ) ≤ euclidNorm3 (Whitney.whitneyS d L ς kc E n x) →
      M x = blochProj (unitVec3 (Whitney.whitneyS d L ς kc E n x))) :
    let G := smoothedFactor d ς kc E M F
    let δN := spinOscFactor d ς ζ * Real.sqrt (max 0 η')
    Holes.matTraceNorm
        (Pair.block (d := d) Y (G * Gᴴ - refSmoothedMatrix d L R kc B E χ₀)) ≤
      η' + ((8 / 3 : ℝ) * δN) * (rhoStarConst d * vol d R (B ∩ E)) := by
  intro G δN
  obtain ⟨hχ₀, hspin, htr_diff⟩ := hefull
  have hδN_nn : 0 ≤ δN := mul_nonneg (spinOscFactor_nonneg d ς ζ) (Real.sqrt_nonneg _)
  let N := Whitney.whitneyS d L ς kc E n
  have hN_on_Y : ∀ x ∈ Y,
      euclidNorm3 (N x - blochVec χ₀) ≤ δN ∧ (3 / 4 : ℝ) ≤ euclidNorm3 (N x) ∧
        M x = blochProj (unitVec3 (N x)) := by
    intro x hx
    have hbd := mean_spin_and_grad_le_uniform hς₀ hς₁ hζ hR hζR hL hac_lo hac_hi hac_R
      hspin (hYB hx) (hYE hx)
    have hsum_nn : 0 ≤ ∑ a : Fin d.toNat, euclidNorm3 (scaledGrad a R N x) :=
      Finset.sum_nonneg fun _ _ => euclidNorm3_nonneg _
    have hdiff_le : euclidNorm3 (N x - blochVec χ₀) ≤ δN := by linarith
    have hge : (3 / 4 : ℝ) ≤ euclidNorm3 (N x) :=
      euclidNorm3_ge_three_quarters_of_sub_le (euclidNorm3_blochVec_unit hχ₀)
        (hdiff_le.trans hη_small)
    exact ⟨hdiff_le, hge, hM_eq x hx hge⟩
  let PY := regionProj d L Y
  let PBE := regionProj d L (B ∩ E)
  let M_op := spinBlockDiag d L M
  let P_op := spinBlockDiag d L (fun _ => rankOneProj χ₀)
  let S_op := whitneyMatrix d L ς kc E
  let K_op := torusConvMatrix d L (Whitney.whitneyConvKernel d L kc)
  let Γ' := Pair.block (d := d) (B ∩ E) (F * Fᴴ)
  let Γ₀ := Pair.block (d := d) (B ∩ E) (Pair.ballKernel d L R χ₀)
  have hYE2 : Y ⊆ away d (2 * ζ * R) Eᶜ :=
    hYE.trans (away_mono_dist (by linarith) Eᶜ)
  have hlocS : PY * S_op = PY * K_op * PBE :=
    regionProj_mul_whitneyMatrix_eq_conv_loc hς₀ hς₁ hL hac_hi (by linarith) hYB hYE2
  have hPYG : PY * G = ((PY * M_op) * K_op) * (PBE * F) :=
    localize_mul_three PY PBE M_op S_op K_op F (regionProj_comm_spinBlockDiag Y M) hlocS
  have hGG : Pair.block (d := d) Y (G * Gᴴ) =
      ((PY * M_op) * K_op) * Γ' * ((PY * M_op) * K_op)ᴴ := by
    dsimp only [Γ']
    rw [← regionProj_mul_mul_eq_block, ← regionProj_mul_mul_eq_block (B ∩ E) (F * Fᴴ)]
    exact block_mixed_eq PY PBE ((PY * M_op) * K_op) ((PY * M_op) * K_op) F G G
      (regionProj_conjTranspose Y) (regionProj_conjTranspose (B ∩ E)) hPYG hPYG
  have href : Pair.block (d := d) Y (refSmoothedMatrix d L R kc B E χ₀) =
      ((PY * P_op) * K_op) * Γ₀ * ((PY * P_op) * K_op)ᴴ := by
    rw [← regionProj_mul_mul_eq_block]
    exact block_ref_eq PY P_op P_op K_op Γ₀ (regionProj_conjTranspose Y)
  have hblock_sub : Pair.block (d := d) Y (G * Gᴴ - refSmoothedMatrix d L R kc B E χ₀) =
      Pair.block (d := d) Y (G * Gᴴ) -
        Pair.block (d := d) Y (refSmoothedMatrix d L R kc B E χ₀) :=
    block_sub Y _ _
  have hΓ_sub : Γ' - Γ₀ = Pair.block (d := d) (B ∩ E) (F * Fᴴ - Pair.ballKernel d L R χ₀) :=
    (block_sub (B ∩ E) _ _).symm
  have hOpK : OpBound K_op 1 := opBound_whitneyConvMatrix kc
  have hOpM : OpBound (PY * M_op) 1 := by
    refine opBound_regionProj_mul_spinBlockDiag Y M zero_le_one fun x hx ψ => ?_
    obtain ⟨_, hge, hMx⟩ := hN_on_Y x hx
    rw [one_pow, one_mul, hMx]
    exact blochProj_contracts_unit (unitVec3_norm_sq (by linarith)) ψ
  have hOpP : OpBound (PY * P_op) 1 := by
    refine opBound_regionProj_mul_spinBlockDiag Y _ zero_le_one fun _ _ ψ => ?_
    rw [one_pow, one_mul]
    exact rankOneProj_contracts_unit hχ₀ ψ
  have hOpΔM : OpBound (PY * M_op - PY * P_op) ((4 / 3 : ℝ) * δN) := by
    rw [← Matrix.mul_sub, spinBlockDiag_sub]
    refine opBound_regionProj_mul_spinBlockDiag Y _ (mul_nonneg (by norm_num) hδN_nn) fun x hx ψ => ?_
    obtain ⟨hdiff_le, hge, hMx⟩ := hN_on_Y x hx
    rw [hMx]
    refine (sq2_blochProj_unitVec3_sub_rankOneProj_le hχ₀ hge ψ).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (HubbardTexture.sq2_nonneg ψ)
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (euclidNorm3_nonneg _))
      (mul_le_mul_of_nonneg_left hdiff_le (by norm_num)) 2
  have hOpA₁ : OpBound ((PY * M_op) * K_op) 1 := by simpa using hOpM.mul hOpK
  have hOpA₀ : OpBound ((PY * P_op) * K_op) 1 := by simpa using hOpP.mul hOpK
  have hOpΔA : OpBound ((PY * M_op) * K_op - (PY * P_op) * K_op) ((4 / 3 : ℝ) * δN) := by
    rw [← Matrix.sub_mul]
    simpa using hOpΔM.mul hOpK
  rw [hblock_sub, hGG, href]
  have hmaster := matTraceNorm_sandwich_sub_le hOpA₁ hOpA₁ hOpA₀ hOpΔA hOpΔA Γ' Γ₀
  rw [hΓ_sub, ballKernel_block_matTraceNorm hR hχ₀ hlift] at hmaster
  refine hmaster.trans ?_
  have htr_le : Holes.matTraceNorm (Pair.block (d := d) (B ∩ E)
      (F * Fᴴ - Pair.ballKernel d L R χ₀)) ≤ η' := htr_diff
  have hρ_nn : 0 ≤ rhoStarConst d * vol d R (B ∩ E) :=
    mul_nonneg (Sec1.rhoStarConst_pos d).le (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hR.le _))
  nlinarith

/-- Trace-norm bound comparing the modulated scaled lattice derivative
`(∇_a (φ G))(∇_a (φ G))ᴴ` to `(∇_a (φ ·)) refSmoothedMatrix (∇_a (φ ·))ᴴ` on any
`Y ⊆ away d (R + 1) Bᶜ ∩ away d (3 * ζ * R + 1) Eᶜ` inside an `E`-full cell.
Setting `φ ≡ 1` and `Cφ = 0` yields the pure derivative trace-norm estimate for `(∇_a G)(∇_a G)ᴴ`. -/
theorem traceNorm_modulated_grad_sub_le {α : Type*} [Fintype α]
    {ς ζ R η' Cφ : ℝ} (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) (hζ : 0 < ζ) (hR : 0 < R)
    (hζR : 1 ≤ ζ * R) (hCφ : 0 ≤ Cφ) {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (hac_lo : ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ))
    (hac_hi : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hac_R : ((2 ^ kc : ℕ) : ℝ) + 1 ≤ R)
    {B E Y : Region d L} (hlift : CommonLift (B ∩ E))
    (hYB : Y ⊆ away d (R + 1) Bᶜ) (hYE : Y ⊆ away d (3 * ζ * R + 1) Eᶜ)
    {n : Sites d L → Fin 3 → ℝ} {F : Matrix (Orb d L) α ℂ} {χ₀ : Spinor}
    (hefull : IsEFull d R η' B E n (F * Fᴴ) χ₀)
    (hη_small : spinOscFactor d ς ζ * Real.sqrt (max 0 η') ≤ 1 / 4)
    {M : Sites d L → Matrix (Fin 2) (Fin 2) ℂ}
    (hM_eq : ∀ x ∈ away d R Bᶜ ∩ away d (3 * ζ * R) Eᶜ,
      (3 / 4 : ℝ) ≤ euclidNorm3 (Whitney.whitneyS d L ς kc E n x) →
      M x = blochProj (unitVec3 (Whitney.whitneyS d L ς kc E n x)))
    (a : Fin d.toNat)
    {φ : Sites d L → ℝ}
    (hφ_bd : ∀ x ∈ Y, |φ (x + Pi.single a 1)| ≤ 1)
    (hφ_lip : ∀ x ∈ Y, |R * (φ (x + Pi.single a 1) - φ x)| ≤ Cφ) :
    let G := smoothedFactor d ς kc E M F
    let Dφ := scaledDiffMat d L a R * scalarSiteDiag d L φ
    let δN := spinOscFactor d ς ζ * Real.sqrt (max 0 η')
    let cK := (2 : ℝ) ^ (d.toNat + 1) / (ς * ζ)
    Holes.matTraceNorm
        (Pair.block (d := d) Y
          ((Dφ * G) * (Dφ * G)ᴴ - Dφ * refSmoothedMatrix d L R kc B E χ₀ * Dφᴴ)) ≤
      (Cφ + 1 + cK) ^ 2 * η' +
        ((8 / 3 : ℝ) * (Cφ + 1 + cK) ^ 2 * δN) * (rhoStarConst d * vol d R (B ∩ E)) := by
  intro G Dφ δN cK
  obtain ⟨hχ₀, hspin, htr_diff⟩ := hefull
  have hδN_nn : 0 ≤ δN := mul_nonneg (spinOscFactor_nonneg d ς ζ) (Real.sqrt_nonneg _)
  have hcK_nn : 0 ≤ cK := by dsimp [cK]; positivity
  let Y₁ : Region d L := away d R Bᶜ ∩ away d (3 * ζ * R) Eᶜ
  have hYY₁ : ∀ x ∈ Y, x ∈ Y₁ ∧ x + Pi.single a 1 ∈ Y₁ := by
    intro x hx
    have hxB1 := hYB hx
    have hxE1 := hYE hx
    refine ⟨Finset.mem_inter.mpr ⟨away_mono_dist (by linarith) Bᶜ hxB1,
        away_mono_dist (by linarith) Eᶜ hxE1⟩,
      Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · simpa using step_mem_away_of_away hxB1 a
    · simpa using step_mem_away_of_away hxE1 a
  let N := Whitney.whitneyS d L ς kc E n
  have hN_on_Y₁ : ∀ x ∈ Y₁,
      euclidNorm3 (N x - blochVec χ₀) ≤ δN ∧
        euclidNorm3 (scaledGrad a R N x) ≤ δN ∧
        (3 / 4 : ℝ) ≤ euclidNorm3 (N x) ∧
        M x = blochProj (unitVec3 (N x)) := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxB, hxE⟩
    have hbd := mean_spin_and_grad_le_uniform hς₀ hς₁ hζ hR hζR hL hac_lo hac_hi hac_R
      hspin hxB hxE
    have ha_le : euclidNorm3 (scaledGrad a R N x) ≤
        ∑ b : Fin d.toNat, euclidNorm3 (scaledGrad b R N x) :=
      Finset.single_le_sum (f := fun b => euclidNorm3 (scaledGrad b R N x))
        (fun _ _ => euclidNorm3_nonneg _) (Finset.mem_univ a)
    have hdiff_le : euclidNorm3 (N x - blochVec χ₀) ≤ δN := by
      linarith [euclidNorm3_nonneg (scaledGrad a R N x)]
    have hgrad_le : euclidNorm3 (scaledGrad a R N x) ≤ δN := by
      linarith [euclidNorm3_nonneg (N x - blochVec χ₀)]
    have hge : (3 / 4 : ℝ) ≤ euclidNorm3 (N x) :=
      euclidNorm3_ge_three_quarters_of_sub_le (euclidNorm3_blochVec_unit hχ₀)
        (hdiff_le.trans hη_small)
    exact ⟨hdiff_le, hgrad_le, hge, hM_eq x hx hge⟩
  let PY := regionProj d L Y
  let PY₁ := regionProj d L Y₁
  let PBE := regionProj d L (B ∩ E)
  let Da := scaledDiffMat d L a R
  let Φ := scalarSiteDiag d L φ
  let ΔΦ := scalarSiteDiag d L (fun x => R * (φ (x + Pi.single a 1) - φ x))
  let Φ1 := scalarSiteDiag d L (fun x => φ (x + Pi.single a 1))
  let M_op := spinBlockDiag d L M
  let M1_op := spinBlockDiag d L (fun x => M (x + Pi.single a 1))
  let ΔM_op := spinBlockDiag d L (fun x => (R : ℂ) • (M (x + Pi.single a 1) - M x))
  let P_op := spinBlockDiag d L (fun _ => rankOneProj χ₀)
  let S_op := whitneyMatrix d L ς kc E
  let K_op := torusConvMatrix d L (Whitney.whitneyConvKernel d L kc)
  let ΔK_op := torusConvMatrix d L (fun z =>
    R * (Whitney.whitneyConvKernel d L kc (z + Pi.single a 1) -
      Whitney.whitneyConvKernel d L kc z))
  let Γ' := Pair.block (d := d) (B ∩ E) (F * Fᴴ)
  let Γ₀ := Pair.block (d := d) (B ∩ E) (Pair.ballKernel d L R χ₀)
  have hY₁B : Y₁ ⊆ away d R Bᶜ := Finset.inter_subset_left
  have hY₁E2 : Y₁ ⊆ away d (2 * ζ * R) Eᶜ :=
    Finset.inter_subset_right.trans (away_mono_dist (by linarith) Eᶜ)
  have hlocS₁ : PY₁ * S_op = PY₁ * K_op * PBE :=
    regionProj_mul_whitneyMatrix_eq_conv_loc hς₀ hς₁ hL hac_hi (by linarith) hY₁B hY₁E2
  have hDφ_loc : PY * Dφ = PY * Dφ * PY₁ := by
    have hDa_loc : PY * Da = PY * Da * PY₁ := regionProj_mul_scaledDiffMat_loc a R hYY₁
    calc PY * (Da * Φ)
        = (PY * Da) * Φ := (Matrix.mul_assoc _ _ _).symm
      _ = ((PY * Da) * PY₁) * Φ := by congr 1
      _ = (PY * Da) * (PY₁ * Φ) := Matrix.mul_assoc _ _ _
      _ = (PY * Da) * (Φ * PY₁) := by rw [regionProj_comm_scalarSiteDiag Y₁ φ]
      _ = PY * (Da * Φ) * PY₁ := by simp only [Matrix.mul_assoc]
  have hPY_DφG : PY * (Dφ * G) = (PY * Dφ * M_op * K_op) * (PBE * F) :=
    localize_mul_four PY PY₁ PBE Dφ M_op S_op K_op F hDφ_loc
      (regionProj_comm_spinBlockDiag Y₁ M) hlocS₁
  have hDG : Pair.block (d := d) Y ((Dφ * G) * (Dφ * G)ᴴ) =
      (PY * Dφ * M_op * K_op) * Γ' * (PY * Dφ * M_op * K_op)ᴴ := by
    dsimp only [Γ']
    rw [← regionProj_mul_mul_eq_block, ← regionProj_mul_mul_eq_block (B ∩ E) (F * Fᴴ)]
    exact block_mixed_eq PY PBE (PY * Dφ * M_op * K_op) (PY * Dφ * M_op * K_op)
      F (Dφ * G) (Dφ * G) (regionProj_conjTranspose Y) (regionProj_conjTranspose (B ∩ E))
      hPY_DφG hPY_DφG
  have href : Pair.block (d := d) Y (Dφ * refSmoothedMatrix d L R kc B E χ₀ * Dφᴴ) =
      (PY * Dφ * P_op * K_op) * Γ₀ * (PY * Dφ * P_op * K_op)ᴴ := by
    rw [← regionProj_mul_mul_eq_block]
    change PY * (Dφ * ((P_op * K_op) * Γ₀ * (P_op * K_op)ᴴ) * Dφᴴ) * PY = _
    have hmid : Dφ * ((P_op * K_op) * Γ₀ * (P_op * K_op)ᴴ) * Dφᴴ =
        ((Dφ * P_op) * K_op) * Γ₀ * ((Dφ * P_op) * K_op)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmid]
    simpa only [Matrix.mul_assoc] using
      block_ref_eq PY (Dφ * P_op) (Dφ * P_op) K_op Γ₀ (regionProj_conjTranspose Y)
  have hA₁_exp : PY * Dφ * M_op * K_op =
      (PY * ΔΦ) * (PY * M_op) * K_op +
        (PY * Φ1) * (PY * ΔM_op) * K_op +
        (PY * Φ1) * (PY * M1_op) * ΔK_op :=
    expand_modulated_diff_prod PY Da Φ ΔΦ Φ1 M_op ΔM_op M1_op K_op ΔK_op
      (regionProj_mul_self Y) (regionProj_comm_scalarSiteDiag Y _)
      (regionProj_comm_scalarSiteDiag Y _)
      (scaledDiffMat_mul_scalarSiteDiag a R φ)
      (scaledDiffMat_mul_spinBlockDiag a R M)
      (scaledDiffMat_mul_torusConvMatrix a R _)
  have hDaP : Da * P_op = (0 : Kernel d L) + P_op * Da := by
    have h := scaledDiffMat_mul_spinBlockDiag (d := d) (L := L) a R (fun _ => rankOneProj χ₀)
    have h0 : spinBlockDiag d L (fun _ : Sites d L =>
        (R : ℂ) • (rankOneProj χ₀ - rankOneProj χ₀)) = 0 := by
      ext i j; simp [spinBlockDiag]
    rwa [h0] at h
  have hA₀_exp : PY * Dφ * P_op * K_op =
      (PY * ΔΦ) * (PY * P_op) * K_op +
        (PY * Φ1) * (PY * (0 : Kernel d L)) * K_op +
        (PY * Φ1) * (PY * P_op) * ΔK_op :=
    expand_modulated_diff_prod PY Da Φ ΔΦ Φ1 P_op 0 P_op K_op ΔK_op
      (regionProj_mul_self Y) (regionProj_comm_scalarSiteDiag Y _)
      (regionProj_comm_scalarSiteDiag Y _)
      (scaledDiffMat_mul_scalarSiteDiag a R φ) hDaP
      (scaledDiffMat_mul_torusConvMatrix a R _)
  have hOp_ΔΦ : OpBound (PY * ΔΦ) Cφ :=
    opBound_regionProj_mul_scalarSiteDiag Y _ hCφ hφ_lip
  have hOp_Φ1 : OpBound (PY * Φ1) 1 :=
    opBound_regionProj_mul_scalarSiteDiag Y _ zero_le_one hφ_bd
  have hOp_K : OpBound K_op 1 := opBound_whitneyConvMatrix kc
  have hOp_ΔK : OpBound ΔK_op cK := by
    refine (opBound_whitneyConvGradMatrix hL hR.le a).mono ?_
    dsimp only [cK]
    have hac_pos : (0 : ℝ) < ((2 ^ kc : ℕ) : ℝ) := by positivity
    have hςζ_pos : 0 < ς * ζ := mul_pos hς₀ hζ
    rw [div_le_div_iff₀ hac_pos hςζ_pos]
    have h1 : R * (ς * ζ) ≤ 2 * ((2 ^ kc : ℕ) : ℝ) := by linarith
    calc (2 : ℝ) ^ d.toNat * R * (ς * ζ)
        = (2 : ℝ) ^ d.toNat * (R * (ς * ζ)) := by ring
      _ ≤ (2 : ℝ) ^ d.toNat * (2 * ((2 ^ kc : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 : ℝ) ^ (d.toNat + 1) * ((2 ^ kc : ℕ) : ℝ) := by rw [pow_succ]; ring
  have hOp_M : OpBound (PY * M_op) 1 := by
    refine opBound_regionProj_mul_spinBlockDiag Y M zero_le_one fun x hx ψ => ?_
    obtain ⟨_, _, hge, hMx⟩ := hN_on_Y₁ x (hYY₁ x hx).1
    rw [one_pow, one_mul, hMx]
    exact blochProj_contracts_unit (unitVec3_norm_sq (by linarith)) ψ
  have hOp_M1 : OpBound (PY * M1_op) 1 := by
    refine opBound_regionProj_mul_spinBlockDiag Y _ zero_le_one fun x hx ψ => ?_
    obtain ⟨_, _, hge, hMx⟩ := hN_on_Y₁ (x + Pi.single a 1) (hYY₁ x hx).2
    rw [one_pow, one_mul, hMx]
    exact blochProj_contracts_unit (unitVec3_norm_sq (by linarith)) ψ
  have hOp_P : OpBound (PY * P_op) 1 := by
    refine opBound_regionProj_mul_spinBlockDiag Y _ zero_le_one fun _ _ ψ => ?_
    rw [one_pow, one_mul]
    exact rankOneProj_contracts_unit hχ₀ ψ
  have hOp_ΔM : OpBound (PY * ΔM_op) ((4 / 3 : ℝ) * δN) := by
    refine opBound_regionProj_mul_spinBlockDiag Y _ (mul_nonneg (by norm_num) hδN_nn) fun x hx ψ => ?_
    obtain ⟨_, hgrad_le, hge0, hMx0⟩ := hN_on_Y₁ x (hYY₁ x hx).1
    obtain ⟨_, _, hge1, hMx1⟩ := hN_on_Y₁ (x + Pi.single a 1) (hYY₁ x hx).2
    rw [hMx0, hMx1]
    refine (sq2_blochProj_unitVec3_grad_le R hge0 hge1 ψ).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (HubbardTexture.sq2_nonneg ψ)
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (euclidNorm3_nonneg _))
      (mul_le_mul_of_nonneg_left hgrad_le (by norm_num)) 2
  have hOp_MP : OpBound (PY * M_op - PY * P_op) ((4 / 3 : ℝ) * δN) := by
    rw [← Matrix.mul_sub, spinBlockDiag_sub]
    refine opBound_regionProj_mul_spinBlockDiag Y _ (mul_nonneg (by norm_num) hδN_nn) fun x hx ψ => ?_
    obtain ⟨hdiff_le, _, hge, hMx⟩ := hN_on_Y₁ x (hYY₁ x hx).1
    rw [hMx]
    refine (sq2_blochProj_unitVec3_sub_rankOneProj_le hχ₀ hge ψ).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (HubbardTexture.sq2_nonneg ψ)
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (euclidNorm3_nonneg _))
      (mul_le_mul_of_nonneg_left hdiff_le (by norm_num)) 2
  have hOp_M1P : OpBound (PY * M1_op - PY * P_op) ((4 / 3 : ℝ) * δN) := by
    rw [← Matrix.mul_sub, spinBlockDiag_sub]
    refine opBound_regionProj_mul_spinBlockDiag Y _ (mul_nonneg (by norm_num) hδN_nn) fun x hx ψ => ?_
    obtain ⟨hdiff_le, _, hge, hMx⟩ := hN_on_Y₁ (x + Pi.single a 1) (hYY₁ x hx).2
    rw [hMx]
    refine (sq2_blochProj_unitVec3_sub_rankOneProj_le hχ₀ hge ψ).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (HubbardTexture.sq2_nonneg ψ)
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (euclidNorm3_nonneg _))
      (mul_le_mul_of_nonneg_left hdiff_le (by norm_num)) 2
  have hOpA₁ : OpBound (PY * Dφ * M_op * K_op) (Cφ + 1 + cK) := by
    rw [hA₁_exp]
    have h1 : OpBound ((PY * ΔΦ) * (PY * M_op) * K_op) Cφ := by
      simpa using (hOp_ΔΦ.mul hOp_M).mul hOp_K
    have h2 : OpBound ((PY * Φ1) * (PY * ΔM_op) * K_op) 1 := by
      refine ((hOp_Φ1.mul hOp_ΔM).mul hOp_K).mono ?_
      linarith [hη_small]
    have h3 : OpBound ((PY * Φ1) * (PY * M1_op) * ΔK_op) cK := by
      simpa using (hOp_Φ1.mul hOp_M1).mul hOp_ΔK
    exact (h1.add h2).add h3
  have hOpA₀ : OpBound (PY * Dφ * P_op * K_op) (Cφ + 1 + cK) := by
    rw [hA₀_exp]
    have h1 : OpBound ((PY * ΔΦ) * (PY * P_op) * K_op) Cφ := by
      simpa using (hOp_ΔΦ.mul hOp_P).mul hOp_K
    have h2 : OpBound ((PY * Φ1) * (PY * (0 : Kernel d L)) * K_op) 1 := by
      rw [Matrix.mul_zero, Matrix.mul_zero, Matrix.zero_mul]
      exact (OpBound.zero _).mono zero_le_one
    have h3 : OpBound ((PY * Φ1) * (PY * P_op) * ΔK_op) cK := by
      simpa using (hOp_Φ1.mul hOp_P).mul hOp_ΔK
    exact (h1.add h2).add h3
  have hOpΔA : OpBound (PY * Dφ * M_op * K_op - PY * Dφ * P_op * K_op)
      ((4 / 3 : ℝ) * (Cφ + 1 + cK) * δN) := by
    have hsub := sub_modulated_diff_prod (PY * ΔΦ) (PY * Φ1) (PY * M_op) (PY * P_op)
      (PY * ΔM_op) (PY * M1_op) K_op ΔK_op
    rw [hA₁_exp, hA₀_exp, Matrix.mul_zero, hsub]
    have h1 : OpBound ((PY * ΔΦ) * (PY * M_op - PY * P_op) * K_op)
        (Cφ * ((4 / 3 : ℝ) * δN)) := by
      simpa using (hOp_ΔΦ.mul hOp_MP).mul hOp_K
    have h2 : OpBound ((PY * Φ1) * (PY * ΔM_op) * K_op) ((4 / 3 : ℝ) * δN) := by
      simpa using (hOp_Φ1.mul hOp_ΔM).mul hOp_K
    have h3 : OpBound ((PY * Φ1) * (PY * M1_op - PY * P_op) * ΔK_op)
        ((4 / 3 : ℝ) * δN * cK) := by
      simpa [mul_assoc] using (hOp_Φ1.mul hOp_M1P).mul hOp_ΔK
    exact ((h1.add h2).add h3).mono (by linarith)
  have hblock_sub : Pair.block (d := d) Y
      ((Dφ * G) * (Dφ * G)ᴴ - Dφ * refSmoothedMatrix d L R kc B E χ₀ * Dφᴴ) =
      Pair.block (d := d) Y ((Dφ * G) * (Dφ * G)ᴴ) -
        Pair.block (d := d) Y (Dφ * refSmoothedMatrix d L R kc B E χ₀ * Dφᴴ) :=
    block_sub Y _ _
  have hΓ_sub : Γ' - Γ₀ = Pair.block (d := d) (B ∩ E) (F * Fᴴ - Pair.ballKernel d L R χ₀) :=
    (block_sub (B ∩ E) _ _).symm
  rw [hblock_sub, hDG, href]
  have hmaster := matTraceNorm_sandwich_sub_le hOpA₁ hOpA₁ hOpA₀ hOpΔA hOpΔA Γ' Γ₀
  rw [hΓ_sub, ballKernel_block_matTraceNorm hR hχ₀ hlift] at hmaster
  refine hmaster.trans ?_
  have htr_le : Holes.matTraceNorm (Pair.block (d := d) (B ∩ E)
      (F * Fᴴ - Pair.ballKernel d L R χ₀)) ≤ η' := htr_diff
  have hρ_nn : 0 ≤ rhoStarConst d * vol d R (B ∩ E) :=
    mul_nonneg (Sec1.rhoStarConst_pos d).le (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hR.le _))
  have hc_nn : 0 ≤ Cφ + 1 + cK := by linarith
  nlinarith [sq_nonneg (Cφ + 1 + cK)]

/-- Mixed trace-norm bound comparing `G (∇_a G)ᴴ` to `refSmoothedMatrix (∇_a)ᴴ` on
`Y ⊆ away d (R + 1) Bᶜ ∩ away d (3 * ζ * R + 1) Eᶜ` inside an `E`-full cell. -/
theorem traceNorm_mixed_grad_sub_le {α : Type*} [Fintype α]
    {ς ζ R η' : ℝ} (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) (hζ : 0 < ζ) (hR : 0 < R)
    (hζR : 1 ≤ ζ * R) {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (hac_lo : ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ))
    (hac_hi : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hac_R : ((2 ^ kc : ℕ) : ℝ) + 1 ≤ R)
    {B E Y : Region d L} (hlift : CommonLift (B ∩ E))
    (hYB : Y ⊆ away d (R + 1) Bᶜ) (hYE : Y ⊆ away d (3 * ζ * R + 1) Eᶜ)
    {n : Sites d L → Fin 3 → ℝ} {F : Matrix (Orb d L) α ℂ} {χ₀ : Spinor}
    (hefull : IsEFull d R η' B E n (F * Fᴴ) χ₀)
    (hη_small : spinOscFactor d ς ζ * Real.sqrt (max 0 η') ≤ 1 / 4)
    {M : Sites d L → Matrix (Fin 2) (Fin 2) ℂ}
    (hM_eq : ∀ x ∈ away d R Bᶜ ∩ away d (3 * ζ * R) Eᶜ,
      (3 / 4 : ℝ) ≤ euclidNorm3 (Whitney.whitneyS d L ς kc E n x) →
      M x = blochProj (unitVec3 (Whitney.whitneyS d L ς kc E n x)))
    (a : Fin d.toNat) :
    let G := smoothedFactor d ς kc E M F
    let Da := scaledDiffMat d L a R
    let δN := spinOscFactor d ς ζ * Real.sqrt (max 0 η')
    let cK := (2 : ℝ) ^ (d.toNat + 1) / (ς * ζ)
    Holes.matTraceNorm
        (Pair.block (d := d) Y
          (G * (Da * G)ᴴ - refSmoothedMatrix d L R kc B E χ₀ * Daᴴ)) ≤
      (1 + cK) * η' +
        ((8 / 3 : ℝ) * (1 + cK) * δN) * (rhoStarConst d * vol d R (B ∩ E)) := by
  intro G Da δN cK
  obtain ⟨hχ₀, hspin, htr_diff⟩ := hefull
  have hδN_nn : 0 ≤ δN := mul_nonneg (spinOscFactor_nonneg d ς ζ) (Real.sqrt_nonneg _)
  have hcK_nn : 0 ≤ cK := by dsimp [cK]; positivity
  let Y₁ : Region d L := away d R Bᶜ ∩ away d (3 * ζ * R) Eᶜ
  have hYY₁ : ∀ x ∈ Y, x ∈ Y₁ ∧ x + Pi.single a 1 ∈ Y₁ := by
    intro x hx
    refine ⟨Finset.mem_inter.mpr ⟨away_mono_dist (by linarith) Bᶜ (hYB hx),
        away_mono_dist (by linarith) Eᶜ (hYE hx)⟩,
      Finset.mem_inter.mpr ⟨by simpa using step_mem_away_of_away (hYB hx) a,
        by simpa using step_mem_away_of_away (hYE hx) a⟩⟩
  let N := Whitney.whitneyS d L ς kc E n
  have hN_on_Y₁ : ∀ x ∈ Y₁,
      euclidNorm3 (N x - blochVec χ₀) ≤ δN ∧
        euclidNorm3 (scaledGrad a R N x) ≤ δN ∧
        (3 / 4 : ℝ) ≤ euclidNorm3 (N x) ∧
        M x = blochProj (unitVec3 (N x)) := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxB, hxE⟩
    have hbd := mean_spin_and_grad_le_uniform hς₀ hς₁ hζ hR hζR hL hac_lo hac_hi hac_R
      hspin hxB hxE
    have ha_le : euclidNorm3 (scaledGrad a R N x) ≤
        ∑ b : Fin d.toNat, euclidNorm3 (scaledGrad b R N x) :=
      Finset.single_le_sum (f := fun b => euclidNorm3 (scaledGrad b R N x))
        (fun _ _ => euclidNorm3_nonneg _) (Finset.mem_univ a)
    have hdiff_le : euclidNorm3 (N x - blochVec χ₀) ≤ δN := by
      linarith [euclidNorm3_nonneg (scaledGrad a R N x)]
    have hgrad_le : euclidNorm3 (scaledGrad a R N x) ≤ δN := by
      linarith [euclidNorm3_nonneg (N x - blochVec χ₀)]
    have hge : (3 / 4 : ℝ) ≤ euclidNorm3 (N x) :=
      euclidNorm3_ge_three_quarters_of_sub_le (euclidNorm3_blochVec_unit hχ₀)
        (hdiff_le.trans hη_small)
    exact ⟨hdiff_le, hgrad_le, hge, hM_eq x hx hge⟩
  let PY := regionProj d L Y
  let PY₁ := regionProj d L Y₁
  let PBE := regionProj d L (B ∩ E)
  let M_op := spinBlockDiag d L M
  let M1_op := spinBlockDiag d L (fun x => M (x + Pi.single a 1))
  let ΔM_op := spinBlockDiag d L (fun x => (R : ℂ) • (M (x + Pi.single a 1) - M x))
  let P_op := spinBlockDiag d L (fun _ => rankOneProj χ₀)
  let S_op := whitneyMatrix d L ς kc E
  let K_op := torusConvMatrix d L (Whitney.whitneyConvKernel d L kc)
  let ΔK_op := torusConvMatrix d L (fun z =>
    R * (Whitney.whitneyConvKernel d L kc (z + Pi.single a 1) -
      Whitney.whitneyConvKernel d L kc z))
  let Γ' := Pair.block (d := d) (B ∩ E) (F * Fᴴ)
  let Γ₀ := Pair.block (d := d) (B ∩ E) (Pair.ballKernel d L R χ₀)
  have hYB0 : Y ⊆ away d R Bᶜ := hYB.trans (away_mono_dist (by linarith) Bᶜ)
  have hYE2 : Y ⊆ away d (2 * ζ * R) Eᶜ := hYE.trans (away_mono_dist (by linarith) Eᶜ)
  have hY₁B : Y₁ ⊆ away d R Bᶜ := Finset.inter_subset_left
  have hY₁E2 : Y₁ ⊆ away d (2 * ζ * R) Eᶜ :=
    Finset.inter_subset_right.trans (away_mono_dist (by linarith) Eᶜ)
  have hPYG : PY * G = ((PY * M_op) * K_op) * (PBE * F) :=
    localize_mul_three PY PBE M_op S_op K_op F (regionProj_comm_spinBlockDiag Y M)
      (regionProj_mul_whitneyMatrix_eq_conv_loc hς₀ hς₁ hL hac_hi (by linarith) hYB0 hYE2)
  have hPY_DaG : PY * (Da * G) = (PY * Da * M_op * K_op) * (PBE * F) :=
    localize_mul_four PY PY₁ PBE Da M_op S_op K_op F
      (regionProj_mul_scaledDiffMat_loc a R hYY₁)
      (regionProj_comm_spinBlockDiag Y₁ M)
      (regionProj_mul_whitneyMatrix_eq_conv_loc hς₀ hς₁ hL hac_hi (by linarith) hY₁B hY₁E2)
  have hmix : Pair.block (d := d) Y (G * (Da * G)ᴴ) =
      ((PY * M_op) * K_op) * Γ' * (PY * Da * M_op * K_op)ᴴ := by
    dsimp only [Γ']
    rw [← regionProj_mul_mul_eq_block, ← regionProj_mul_mul_eq_block (B ∩ E) (F * Fᴴ)]
    exact block_mixed_eq PY PBE ((PY * M_op) * K_op) (PY * Da * M_op * K_op)
      F G (Da * G) (regionProj_conjTranspose Y) (regionProj_conjTranspose (B ∩ E))
      hPYG hPY_DaG
  have href : Pair.block (d := d) Y (refSmoothedMatrix d L R kc B E χ₀ * Daᴴ) =
      ((PY * P_op) * K_op) * Γ₀ * (PY * Da * P_op * K_op)ᴴ := by
    rw [← regionProj_mul_mul_eq_block]
    change PY * (((P_op * K_op) * Γ₀ * (P_op * K_op)ᴴ) * Daᴴ) * PY = _
    have hmid : ((P_op * K_op) * Γ₀ * (P_op * K_op)ᴴ) * Daᴴ =
        (P_op * K_op) * Γ₀ * ((Da * P_op) * K_op)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmid]
    simpa only [Matrix.mul_assoc] using
      block_ref_eq PY P_op (Da * P_op) K_op Γ₀ (regionProj_conjTranspose Y)
  have hB₁_exp : PY * Da * M_op * K_op =
      (PY * ΔM_op) * K_op + (PY * M1_op) * ΔK_op := by
    calc PY * Da * M_op * K_op
        = PY * (Da * M_op) * K_op := by simp only [Matrix.mul_assoc]
      _ = PY * (ΔM_op + M1_op * Da) * K_op := by
          rw [scaledDiffMat_mul_spinBlockDiag a R M]
      _ = (PY * ΔM_op) * K_op + (PY * M1_op) * (Da * K_op) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = (PY * ΔM_op) * K_op + (PY * M1_op) * ΔK_op := by
          rw [scaledDiffMat_mul_torusConvMatrix a R _]
  have hB₀_exp : PY * Da * P_op * K_op = (PY * P_op) * ΔK_op := by
    have hDaP : Da * P_op = P_op * Da := by
      have h := scaledDiffMat_mul_spinBlockDiag (d := d) (L := L) a R (fun _ => rankOneProj χ₀)
      have h0 : spinBlockDiag d L (fun _ : Sites d L =>
          (R : ℂ) • (rankOneProj χ₀ - rankOneProj χ₀)) = 0 := by
        ext i j; simp [spinBlockDiag]
      rw [h0, zero_add] at h
      exact h
    calc PY * Da * P_op * K_op
        = PY * (Da * P_op) * K_op := by simp only [Matrix.mul_assoc]
      _ = (PY * P_op) * (Da * K_op) := by rw [hDaP]; simp only [Matrix.mul_assoc]
      _ = (PY * P_op) * ΔK_op := by rw [scaledDiffMat_mul_torusConvMatrix a R _]
  have hOp_K : OpBound K_op 1 := opBound_whitneyConvMatrix kc
  have hOp_ΔK : OpBound ΔK_op cK := by
    refine (opBound_whitneyConvGradMatrix hL hR.le a).mono ?_
    dsimp only [cK]
    have hac_pos : (0 : ℝ) < ((2 ^ kc : ℕ) : ℝ) := by positivity
    have hςζ_pos : 0 < ς * ζ := mul_pos hς₀ hζ
    rw [div_le_div_iff₀ hac_pos hςζ_pos]
    have h1 : R * (ς * ζ) ≤ 2 * ((2 ^ kc : ℕ) : ℝ) := by linarith
    calc (2 : ℝ) ^ d.toNat * R * (ς * ζ)
        = (2 : ℝ) ^ d.toNat * (R * (ς * ζ)) := by ring
      _ ≤ (2 : ℝ) ^ d.toNat * (2 * ((2 ^ kc : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 : ℝ) ^ (d.toNat + 1) * ((2 ^ kc : ℕ) : ℝ) := by rw [pow_succ]; ring
  have hOp_M : OpBound (PY * M_op) 1 := by
    refine opBound_regionProj_mul_spinBlockDiag Y M zero_le_one fun x hx ψ => ?_
    obtain ⟨_, _, hge, hMx⟩ := hN_on_Y₁ x (hYY₁ x hx).1
    rw [one_pow, one_mul, hMx]
    exact blochProj_contracts_unit (unitVec3_norm_sq (by linarith)) ψ
  have hOp_M1 : OpBound (PY * M1_op) 1 := by
    refine opBound_regionProj_mul_spinBlockDiag Y _ zero_le_one fun x hx ψ => ?_
    obtain ⟨_, _, hge, hMx⟩ := hN_on_Y₁ (x + Pi.single a 1) (hYY₁ x hx).2
    rw [one_pow, one_mul, hMx]
    exact blochProj_contracts_unit (unitVec3_norm_sq (by linarith)) ψ
  have hOp_P : OpBound (PY * P_op) 1 := by
    refine opBound_regionProj_mul_spinBlockDiag Y _ zero_le_one fun _ _ ψ => ?_
    rw [one_pow, one_mul]
    exact rankOneProj_contracts_unit hχ₀ ψ
  have hOp_ΔM : OpBound (PY * ΔM_op) ((4 / 3 : ℝ) * δN) := by
    refine opBound_regionProj_mul_spinBlockDiag Y _ (mul_nonneg (by norm_num) hδN_nn) fun x hx ψ => ?_
    obtain ⟨_, hgrad_le, hge0, hMx0⟩ := hN_on_Y₁ x (hYY₁ x hx).1
    obtain ⟨_, _, hge1, hMx1⟩ := hN_on_Y₁ (x + Pi.single a 1) (hYY₁ x hx).2
    rw [hMx0, hMx1]
    refine (sq2_blochProj_unitVec3_grad_le R hge0 hge1 ψ).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (HubbardTexture.sq2_nonneg ψ)
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (euclidNorm3_nonneg _))
      (mul_le_mul_of_nonneg_left hgrad_le (by norm_num)) 2
  have hOp_MP : OpBound (PY * M_op - PY * P_op) ((4 / 3 : ℝ) * δN) := by
    rw [← Matrix.mul_sub, spinBlockDiag_sub]
    refine opBound_regionProj_mul_spinBlockDiag Y _ (mul_nonneg (by norm_num) hδN_nn) fun x hx ψ => ?_
    obtain ⟨hdiff_le, _, hge, hMx⟩ := hN_on_Y₁ x (hYY₁ x hx).1
    rw [hMx]
    refine (sq2_blochProj_unitVec3_sub_rankOneProj_le hχ₀ hge ψ).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (HubbardTexture.sq2_nonneg ψ)
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (euclidNorm3_nonneg _))
      (mul_le_mul_of_nonneg_left hdiff_le (by norm_num)) 2
  have hOp_M1P : OpBound (PY * M1_op - PY * P_op) ((4 / 3 : ℝ) * δN) := by
    rw [← Matrix.mul_sub, spinBlockDiag_sub]
    refine opBound_regionProj_mul_spinBlockDiag Y _ (mul_nonneg (by norm_num) hδN_nn) fun x hx ψ => ?_
    obtain ⟨hdiff_le, _, hge, hMx⟩ := hN_on_Y₁ (x + Pi.single a 1) (hYY₁ x hx).2
    rw [hMx]
    refine (sq2_blochProj_unitVec3_sub_rankOneProj_le hχ₀ hge ψ).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (HubbardTexture.sq2_nonneg ψ)
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (euclidNorm3_nonneg _))
      (mul_le_mul_of_nonneg_left hdiff_le (by norm_num)) 2
  have hOpA₁ : OpBound ((PY * M_op) * K_op) 1 := by simpa using hOp_M.mul hOp_K
  have hOpA₀ : OpBound ((PY * P_op) * K_op) 1 := by simpa using hOp_P.mul hOp_K
  have hOpΔA : OpBound ((PY * M_op) * K_op - (PY * P_op) * K_op) ((4 / 3 : ℝ) * δN) := by
    rw [← Matrix.sub_mul]; simpa using hOp_MP.mul hOp_K
  have hOpB₁ : OpBound (PY * Da * M_op * K_op) (1 + cK) := by
    rw [hB₁_exp]
    have h1 : OpBound ((PY * ΔM_op) * K_op) 1 :=
      (hOp_ΔM.mul hOp_K).mono (by linarith [hη_small])
    have h2 : OpBound ((PY * M1_op) * ΔK_op) cK := by simpa using hOp_M1.mul hOp_ΔK
    exact h1.add h2
  have hOpΔB : OpBound (PY * Da * M_op * K_op - PY * Da * P_op * K_op)
      ((4 / 3 : ℝ) * (1 + cK) * δN) := by
    have hsub : ((PY * ΔM_op) * K_op + (PY * M1_op) * ΔK_op) - (PY * P_op) * ΔK_op =
        (PY * ΔM_op) * K_op + (PY * M1_op - PY * P_op) * ΔK_op := by
      simp only [Matrix.sub_mul]; abel
    rw [hB₁_exp, hB₀_exp, hsub]
    have h1 : OpBound ((PY * ΔM_op) * K_op) ((4 / 3 : ℝ) * δN) := by
      simpa using hOp_ΔM.mul hOp_K
    have h2 : OpBound ((PY * M1_op - PY * P_op) * ΔK_op) ((4 / 3 : ℝ) * δN * cK) := by
      exact hOp_M1P.mul hOp_ΔK
    exact (h1.add h2).mono (by linarith)
  have hblock_sub : Pair.block (d := d) Y
      (G * (Da * G)ᴴ - refSmoothedMatrix d L R kc B E χ₀ * Daᴴ) =
      Pair.block (d := d) Y (G * (Da * G)ᴴ) -
        Pair.block (d := d) Y (refSmoothedMatrix d L R kc B E χ₀ * Daᴴ) :=
    block_sub Y _ _
  have hΓ_sub : Γ' - Γ₀ = Pair.block (d := d) (B ∩ E) (F * Fᴴ - Pair.ballKernel d L R χ₀) :=
    (block_sub (B ∩ E) _ _).symm
  rw [hblock_sub, hmix, href]
  have hmaster := matTraceNorm_sandwich_sub_le hOpA₁ hOpB₁ hOpA₀ hOpΔA hOpΔB Γ' Γ₀
  rw [hΓ_sub, ballKernel_block_matTraceNorm hR hχ₀ hlift] at hmaster
  refine hmaster.trans ?_
  have htr_le : Holes.matTraceNorm (Pair.block (d := d) (B ∩ E)
      (F * Fᴴ - Pair.ballKernel d L R χ₀)) ≤ η' := htr_diff
  have hρ_nn : 0 ≤ rhoStarConst d * vol d R (B ∩ E) :=
    mul_nonneg (Sec1.rhoStarConst_pos d).le (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hR.le _))
  nlinarith

private lemma hsSq_on_region_le_of_opBound {α : Type*} [Fintype α]
    {Y B' : Region d L} {A : Kernel d L} {c : ℝ}
    (hA : OpBound A c) {H F : Matrix (Orb d L) α ℂ}
    (hloc : regionProj d L Y * H = A * (regionProj d L B' * F)) :
    ∑ x ∈ Y, ∑ s : Fin 2, ∑ k : α, ‖H (x, s) k‖ ^ 2 ≤
      c ^ 2 * (Pair.block (d := d) B' (F * Fᴴ)).trace.re := by
  have hcol : ∀ k : α,
      ∑ i : Orb d L, ‖(regionProj d L Y * H) i k‖ ^ 2 ≤
        c ^ 2 * ∑ i : Orb d L, ‖(regionProj d L B' * F) i k‖ ^ 2 := by
    intro k
    have hlhs : ∀ i : Orb d L, (regionProj d L Y * H) i k =
        (A *ᵥ (fun j => (regionProj d L B' * F) j k)) i := by
      intro i
      have : (regionProj d L Y * H) i k = (A * (regionProj d L B' * F)) i k := by rw [hloc]
      rw [this]; rfl
    simp_rw [hlhs]
    exact hA.2 (fun j => (regionProj d L B' * F) j k)
  have hlhs_eq : (∑ k : α, ∑ i : Orb d L, ‖(regionProj d L Y * H) i k‖ ^ 2) =
      ∑ x ∈ Y, ∑ s : Fin 2, ∑ k : α, ‖H (x, s) k‖ ^ 2 := by
    rw [Finset.sum_comm]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : Sites d L,
        (∑ s : Fin 2, ∑ k : α, ‖(regionProj d L Y * H) (x, s) k‖ ^ 2) =
          if x ∈ Y then ∑ s : Fin 2, ∑ k : α, ‖H (x, s) k‖ ^ 2 else 0 := by
      intro x
      by_cases hx : x ∈ Y <;> simp [regionProj, Matrix.diagonal_mul, hx]
    simp_rw [h1]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hrhs_eq : (∑ k : α, ∑ i : Orb d L, ‖(regionProj d L B' * F) i k‖ ^ 2) =
      (Pair.block (d := d) B' (F * Fᴴ)).trace.re := by
    rw [Finset.sum_comm, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [regionProj, Matrix.diagonal_mul]
    by_cases hi : i.1 ∈ B'
    · simp only [Pair.block, Matrix.of_apply, hi, and_self, ↓reduceIte, one_mul,
        Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm (F i k), RCLike.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    · simp [Pair.block, Matrix.of_apply, hi]
  rw [← hlhs_eq, ← hrhs_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => hcol k

/-- Arbitrary-cell simple mass bound (second inequality of equation (12.2), `g:eq:simple`):
`∫_{K ∩ E} ‖G‖_*² dx ≤ Tr(1_{B_K ∩ E} Γ 1_{B_K ∩ E})` whenever `Y ⊆ away d (2^kc) Bᶜ` and `M`
contracts spinors on `Y`. -/
theorem arbitrary_cell_mass_le {α : Type*} [Fintype α]
    {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {B E Y : Region d L} (hYB : Y ⊆ away d ((2 ^ kc : ℕ) : ℝ) Bᶜ)
    {M : Sites d L → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ x ∈ Y, ∀ ψ : Spinor, sq2 (M x *ᵥ ψ) ≤ sq2 ψ)
    (F : Matrix (Orb d L) α ℂ) :
    let G := smoothedFactor d ς kc E M F
    ∑ x ∈ Y, ∑ s : Fin 2, ∑ k : α, ‖G (x, s) k‖ ^ 2 ≤
      (Pair.block (d := d) (B ∩ E) (F * Fᴴ)).trace.re := by
  intro G
  let PY := regionProj d L Y
  let PBE := regionProj d L (B ∩ E)
  let M_op := spinBlockDiag d L M
  let S_op := whitneyMatrix d L ς kc E
  have hloc : PY * G = ((PY * M_op) * S_op) * (PBE * F) :=
    localize_mul_three PY PBE M_op S_op S_op F (regionProj_comm_spinBlockDiag Y M)
      (regionProj_mul_whitneyMatrix_loc hL hYB)
  have hOpM : OpBound (PY * M_op) 1 :=
    opBound_regionProj_mul_spinBlockDiag Y M zero_le_one fun x hx ψ => by
      simpa using hM x hx ψ
  have hOpA : OpBound ((PY * M_op) * S_op) 1 := by
    simpa using hOpM.mul (opBound_whitneyMatrix hL E)
  simpa using hsSq_on_region_le_of_opBound hOpA hloc

/-- Arbitrary-cell simple gradient bound (first inequality of equation (12.2), `g:eq:simple`):
on any cell (full, empty, or bad) with `|n(y)| ≤ 1` on `B ∩ E` and `M(x) = textureMatrix ϑ (𝒮 n x)`,
`∫_Y ‖∇ G‖_*² dx ≤ C_w Tr(1_{B ∩ E} Γ 1_{B ∩ E})` for `Y ⊆ away d (R + 1) Bᶜ ∩ away d (3 ζ R + 1) Eᶜ`. -/
theorem arbitrary_cell_grad_le {α : Type*} [Fintype α]
    {ς ζ R Lϑ : ℝ} (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) (hζ : 0 < ζ) (hR : 0 < R)
    (hζR : 1 ≤ ζ * R) (hLϑ : 0 ≤ Lϑ)
    {ϑ : ℝ → ℝ}
    (hϑ_range : ∀ u : ℝ, ϑ u ∈ Set.Icc (0 : ℝ) 1)
    (hϑ₀ : ∀ u : ℝ, u ≤ 1 / 2 → ϑ u = 0)
    (hϑ_lip : ∀ u₁ u₂ : ℝ, |ϑ u₁ - ϑ u₂| ≤ Lϑ * |u₁ - u₂|)
    {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (hac_lo : ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ))
    (hac_hi : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hac_R : ((2 ^ kc : ℕ) : ℝ) + 1 ≤ R)
    {B E Y : Region d L}
    (hYB : Y ⊆ away d (R + 1) Bᶜ) (hYE : Y ⊆ away d (3 * ζ * R + 1) Eᶜ)
    {n : Sites d L → Fin 3 → ℝ} (hn : ∀ y ∈ B ∩ E, euclidNorm3 (n y) ≤ 1)
    (F : Matrix (Orb d L) α ℂ) :
    let M := fun x => textureMatrix ϑ (Whitney.whitneyS d L ς kc E n x)
    let G := smoothedFactor d ς kc E M F
    let cK := (2 : ℝ) ^ (d.toNat + 1) / (ς * ζ)
    R ^ 2 * ∑ a : Fin d.toNat, ∑ x ∈ Y, ∑ s : Fin 2, ∑ k : α,
        ‖G (x + Pi.single a 1, s) k - G (x, s) k‖ ^ 2 ≤
      (d.toNat : ℝ) * ((Lϑ + 5) * cK) ^ 2 *
        (Pair.block (d := d) (B ∩ E) (F * Fᴴ)).trace.re := by
  intro M G cK
  have hcK_nn : 0 ≤ cK := by dsimp [cK]; positivity
  have hratio_cK : (2 : ℝ) ^ d.toNat * R / ((2 ^ kc : ℕ) : ℝ) ≤ cK := by
    dsimp only [cK]
    have hac_pos : (0 : ℝ) < ((2 ^ kc : ℕ) : ℝ) := by positivity
    have hςζ_pos : 0 < ς * ζ := mul_pos hς₀ hζ
    rw [div_le_div_iff₀ hac_pos hςζ_pos]
    have h1 : R * (ς * ζ) ≤ 2 * ((2 ^ kc : ℕ) : ℝ) := by linarith
    calc (2 : ℝ) ^ d.toNat * R * (ς * ζ)
        = (2 : ℝ) ^ d.toNat * (R * (ς * ζ)) := by ring
      _ ≤ (2 : ℝ) ^ d.toNat * (2 * ((2 ^ kc : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 : ℝ) ^ (d.toNat + 1) * ((2 ^ kc : ℕ) : ℝ) := by rw [pow_succ]; ring
  let Y₁ : Region d L := away d R Bᶜ ∩ away d (3 * ζ * R) Eᶜ
  have hYY₁ : ∀ a : Fin d.toNat, ∀ x ∈ Y, x ∈ Y₁ ∧ x + Pi.single a 1 ∈ Y₁ := by
    intro a x hx
    refine ⟨Finset.mem_inter.mpr ⟨away_mono_dist (by linarith) Bᶜ (hYB hx),
        away_mono_dist (by linarith) Eᶜ (hYE hx)⟩,
      Finset.mem_inter.mpr ⟨by simpa using step_mem_away_of_away (hYB hx) a,
        by simpa using step_mem_away_of_away (hYE hx) a⟩⟩
  have hgradN_le : ∀ a : Fin d.toNat, ∀ x ∈ Y,
      euclidNorm3 (scaledGrad a R (Whitney.whitneyS d L ς kc E n) x) ≤ cK := by
    intro a x hx
    let x' := x + Pi.single a 1
    rcases Finset.mem_inter.mp (hYY₁ a x hx).1 with ⟨hxB, hxE⟩
    rcases Finset.mem_inter.mp (hYY₁ a x hx).2 with ⟨hx'B, hx'E⟩
    have hxE2 : x ∈ away d (2 * ζ * R) Eᶜ := away_mono_dist (by linarith) Eᶜ hxE
    have hx'E2 : x' ∈ away d (2 * ζ * R) Eᶜ := away_mono_dist (by linarith) Eᶜ hx'E
    have hcx := whitneyS_eq_conv_of_away hς₀ hς₁ hL hac_hi hxE2 n
    have hcx' := whitneyS_eq_conv_of_away hς₀ hς₁ hL hac_hi hx'E2 n
    let K := Whitney.whitneyConvKernel d L kc
    let ΔK (y : Sites d L) : ℝ := R * (K (x' - y) - K (x - y))
    have hsupp : ∀ y : Sites d L, ΔK y ≠ 0 → y ∈ B ∩ E := by
      intro y hne
      have hor : K (x' - y) ≠ 0 ∨ K (x - y) ≠ 0 := by
        by_contra hboth
        push Not at hboth
        dsimp [ΔK] at hne
        rw [hboth.1, hboth.2, sub_self, mul_zero] at hne
        exact hne rfl
      rcases hor with h1 | h2
      · have hlt : (torusMaxDist x' y : ℝ) < ((2 ^ kc : ℕ) : ℝ) := by
          exact_mod_cast torusMaxDist_lt_of_whitneyConvKernel_ne_zero h1
        exact Finset.mem_inter.mpr ⟨mem_of_away_compl_of_dist_lt hx'B (by linarith),
          mem_of_away_compl_of_dist_lt hx'E (by nlinarith)⟩
      · have hlt : (torusMaxDist x y : ℝ) < ((2 ^ kc : ℕ) : ℝ) := by
          exact_mod_cast torusMaxDist_lt_of_whitneyConvKernel_ne_zero h2
        exact Finset.mem_inter.mpr ⟨mem_of_away_compl_of_dist_lt hxB (by linarith),
          mem_of_away_compl_of_dist_lt hxE (by nlinarith)⟩
    have hvec : scaledGrad a R (Whitney.whitneyS d L ς kc E n) x =
        ∑ y ∈ B ∩ E, fun j => ΔK y * n y j := by
      funext j
      unfold scaledGrad
      change R * (Whitney.whitneyS d L ς kc E n x' j -
        Whitney.whitneyS d L ς kc E n x j) = _
      rw [hcx', hcx, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.sum_apply]
      have hterm : (∑ y : Sites d L,
          R * ((K (x' - y) • n y) j - (K (x - y) • n y) j)) =
          ∑ y : Sites d L, ΔK y * n y j :=
        Finset.sum_congr rfl fun y _ => by dsimp [ΔK]; ring
      rw [hterm]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hyBE => ?_
      have h0 : ΔK y = 0 := by by_contra hne; exact hyBE (hsupp y hne)
      simp [h0]
    have hnorm_sum : ∀ S : Finset (Sites d L),
        euclidNorm3 (∑ y ∈ S, fun j => ΔK y * n y j) ≤
          ∑ y ∈ S, |ΔK y| * euclidNorm3 (n y) := by
      intro S
      classical
      refine Finset.induction_on S (by simp [euclidNorm3_zero]) fun y S hyS ih => ?_
      rw [Finset.sum_insert hyS, Finset.sum_insert hyS, ← euclidNorm3_smul]
      exact (euclidNorm3_add_le _ _).trans (add_le_add le_rfl ih)
    rw [hvec]
    calc euclidNorm3 (∑ y ∈ B ∩ E, fun j => ΔK y * n y j)
        ≤ ∑ y ∈ B ∩ E, |ΔK y| * euclidNorm3 (n y) := hnorm_sum (B ∩ E)
      _ ≤ ∑ y ∈ B ∩ E, |ΔK y| * 1 :=
          Finset.sum_le_sum fun y hy =>
            mul_le_mul_of_nonneg_left (hn y hy) (abs_nonneg _)
      _ ≤ ∑ y : Sites d L, |ΔK y| := by
          simp only [mul_one]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
      _ = ∑ z : Sites d L, R * |K (z + Pi.single a 1) - K z| := by
          refine Finset.sum_bij (fun (y : Sites d L) _ => x - y)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => sub_right_injective h)
            (fun z _ => ⟨x - z, Finset.mem_univ _, sub_sub_self x z⟩) fun y _ => ?_
          dsimp only [ΔK, x']
          have hsh : x + Pi.single a 1 - y = x - y + Pi.single a 1 := by abel
          rw [hsh, abs_mul, abs_of_nonneg hR.le]
      _ ≤ (2 : ℝ) ^ d.toNat * R / ((2 ^ kc : ℕ) : ℝ) :=
          sum_abs_whitneyConvKernel_grad_le hL hR.le a
      _ ≤ cK := hratio_cK
  have haxis : ∀ a : Fin d.toNat,
      R ^ 2 * ∑ x ∈ Y, ∑ s : Fin 2, ∑ k : α,
          ‖G (x + Pi.single a 1, s) k - G (x, s) k‖ ^ 2 ≤
        ((Lϑ + 5) * cK) ^ 2 * (Pair.block (d := d) (B ∩ E) (F * Fᴴ)).trace.re := by
    intro a
    let PY := regionProj d L Y
    let PY₁ := regionProj d L Y₁
    let PBE := regionProj d L (B ∩ E)
    let Da := scaledDiffMat d L a R
    let M_op := spinBlockDiag d L M
    let M1_op := spinBlockDiag d L (fun x => M (x + Pi.single a 1))
    let ΔM_op := spinBlockDiag d L (fun x => (R : ℂ) • (M (x + Pi.single a 1) - M x))
    let S_op := whitneyMatrix d L ς kc E
    let K_op := torusConvMatrix d L (Whitney.whitneyConvKernel d L kc)
    let ΔK_op := torusConvMatrix d L (fun z =>
      R * (Whitney.whitneyConvKernel d L kc (z + Pi.single a 1) -
        Whitney.whitneyConvKernel d L kc z))
    have hY₁B : Y₁ ⊆ away d R Bᶜ := Finset.inter_subset_left
    have hY₁E2 : Y₁ ⊆ away d (2 * ζ * R) Eᶜ :=
      Finset.inter_subset_right.trans (away_mono_dist (by linarith) Eᶜ)
    have hPY_DaG : PY * (Da * G) = (PY * Da * M_op * K_op) * (PBE * F) :=
      localize_mul_four PY PY₁ PBE Da M_op S_op K_op F
        (regionProj_mul_scaledDiffMat_loc a R (hYY₁ a))
        (regionProj_comm_spinBlockDiag Y₁ M)
        (regionProj_mul_whitneyMatrix_eq_conv_loc hς₀ hς₁ hL hac_hi (by linarith) hY₁B hY₁E2)
    have hA_exp : PY * Da * M_op * K_op =
        (PY * ΔM_op) * K_op + (PY * M1_op) * ΔK_op := by
      calc PY * Da * M_op * K_op
          = PY * (Da * M_op) * K_op := by simp only [Matrix.mul_assoc]
        _ = PY * (ΔM_op + M1_op * Da) * K_op := by
            rw [scaledDiffMat_mul_spinBlockDiag a R M]
        _ = (PY * ΔM_op) * K_op + (PY * M1_op) * (Da * K_op) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = (PY * ΔM_op) * K_op + (PY * M1_op) * ΔK_op := by
            rw [scaledDiffMat_mul_torusConvMatrix a R _]
    have hOp_ΔM : OpBound (PY * ΔM_op) ((Lϑ + 4) * cK) := by
      refine opBound_regionProj_mul_spinBlockDiag Y _
        (mul_nonneg (by linarith) hcK_nn) fun x hx ψ => ?_
      rw [Matrix.smul_mulVec, sq2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hlip := sq2_textureMatrix_sub_mulVec_le hLϑ hϑ_range hϑ₀ hϑ_lip
        (Whitney.whitneyS d L ς kc E n (x + Pi.single a 1))
        (Whitney.whitneyS d L ς kc E n x) ψ
      have hR_eq : R ^ 2 *
          (((Lϑ + 4) * euclidNorm3
              (Whitney.whitneyS d L ς kc E n (x + Pi.single a 1) -
                Whitney.whitneyS d L ς kc E n x)) ^ 2 * sq2 ψ) =
          ((Lϑ + 4) * euclidNorm3
              (scaledGrad a R (Whitney.whitneyS d L ς kc E n) x)) ^ 2 * sq2 ψ := by
        have hsm := euclidNorm3_smul R
          (Whitney.whitneyS d L ς kc E n (x + Pi.single a 1) -
            Whitney.whitneyS d L ς kc E n x)
        have hfn : scaledGrad a R (Whitney.whitneyS d L ς kc E n) x =
            fun j => R * (Whitney.whitneyS d L ς kc E n (x + Pi.single a 1) -
              Whitney.whitneyS d L ς kc E n x) j := rfl
        rw [hfn, hsm, mul_pow, mul_pow, mul_pow, sq_abs]
        ring
      calc R ^ 2 * sq2 ((M (x + Pi.single a 1) - M x) *ᵥ ψ)
          ≤ ((Lϑ + 4) * euclidNorm3
              (scaledGrad a R (Whitney.whitneyS d L ς kc E n) x)) ^ 2 * sq2 ψ := by
            rw [← hR_eq]
            exact mul_le_mul_of_nonneg_left hlip (sq_nonneg R)
        _ ≤ ((Lϑ + 4) * cK) ^ 2 * sq2 ψ := by
            refine mul_le_mul_of_nonneg_right ?_ (HubbardTexture.sq2_nonneg ψ)
            exact pow_le_pow_left₀ (mul_nonneg (by linarith) (euclidNorm3_nonneg _))
              (mul_le_mul_of_nonneg_left (hgradN_le a x hx) (by linarith)) 2
    have hOp_M1 : OpBound (PY * M1_op) 1 :=
      opBound_regionProj_mul_spinBlockDiag Y _ zero_le_one fun x _ ψ => by
        rw [one_pow, one_mul]
        exact textureMatrix_contracts hϑ_range hϑ₀ _ ψ
    have hOp_A : OpBound (PY * Da * M_op * K_op) ((Lϑ + 5) * cK) := by
      rw [hA_exp]
      have h1 : OpBound ((PY * ΔM_op) * K_op) ((Lϑ + 4) * cK) := by
        simpa using hOp_ΔM.mul (opBound_whitneyConvMatrix kc)
      have h2 : OpBound ((PY * M1_op) * ΔK_op) cK := by
        simpa using hOp_M1.mul ((opBound_whitneyConvGradMatrix hL hR.le a).mono hratio_cK)
      exact (h1.add h2).mono (by linarith)
    have hbd := hsSq_on_region_le_of_opBound hOp_A hPY_DaG
    have hlhs : R ^ 2 * (∑ x ∈ Y, ∑ s : Fin 2, ∑ k : α,
          ‖G (x + Pi.single a 1, s) k - G (x, s) k‖ ^ 2) =
        ∑ x ∈ Y, ∑ s : Fin 2, ∑ k : α, ‖(Da * G) (x, s) k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [scaledDiffMat_mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_pow]
    rwa [← hlhs] at hbd
  rw [Finset.mul_sum]
  calc ∑ a : Fin d.toNat, R ^ 2 * ∑ x ∈ Y, ∑ s : Fin 2, ∑ k : α,
          ‖G (x + Pi.single a 1, s) k - G (x, s) k‖ ^ 2
      ≤ ∑ _a : Fin d.toNat,
          ((Lϑ + 5) * cK) ^ 2 * (Pair.block (d := d) (B ∩ E) (F * Fᴴ)).trace.re :=
        Finset.sum_le_sum fun a _ => haxis a
    _ = (d.toNat : ℝ) * ((Lϑ + 5) * cK) ^ 2 *
          (Pair.block (d := d) (B ∩ E) (F * Fᴴ)).trace.re := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end TraceEstimates
end WeakExchange
