-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.OutsideCut2D
import Mathlib

/-!
# Step 4 Partition-of-Unity Localization for `Pair.qbar` on `T2 L` (`SquareTJ.PartitionQbar2D`)

Formalizes the Step 4 partition-of-unity bound of **Proposition 7.2 (`prop:reduction2`)**
directly on `Pair .d2 L`:

For any finite partition of unity `χ : ι → Sites .d2 L → ℝ` (`∑ j, (χ j x)² = 1`) that is
constant outside `S₃` and satisfies the gradient bound
`∑ j, (χ j x - χ j (x + t e_a))² ≤ t² B_lip` for all `1 ≤ t < W.stop`:
`|∑ j, (scalePair p (χ j) (hχ j)).qbar W R Finset.univ - p.qbar W R Finset.univ| ≤ 2 * R² * B_lip * p.localTrace S₃`.

Combines `SquareTJ.CutQ2.partition_unity_form_identity` with the exact Hermitian matrix
representation `bondFormMatrix p W x y` of `p.bondForm W x y` in `d = .d2`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.PartitionQbar2D

open WeakExchange WeakExchange.Outside SquareTJ.CutQ2 SquareTJ.OutsideCut2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardTexture (IsProj)
open scoped Matrix ComplexOrder BigOperators ComplexConjugate

variable {L : ℕ} [NeZero L]

/-- Hermitian `2 × 2` matrix representing `p.bondForm W x y` in `d = .d2`. -/
def bondFormMatrix (p : Pair .d2 L) (W : Window) (x y : Sites .d2 L) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if W.δ ^ 2 < HubbardPlane.projDist (p.line x) (p.line y) then
    (1 : Matrix (Fin 2) (Fin 2) ℂ)
  else
    (W.α : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (((1 - W.α) / 2 : ℝ) : ℂ) • (p.line x + p.line y)

lemma bondFormMatrix_conjTranspose (p : Pair .d2 L) (W : Window) (x y : Sites .d2 L) :
    (bondFormMatrix p W x y).conjTranspose = bondFormMatrix p W x y := by
  unfold bondFormMatrix
  split_ifs
  · exact Matrix.conjTranspose_one
  · rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.conjTranspose_add, (p.line_isProj x).1, (p.line_isProj y).1]
    simp [RCLike.star_def]

private lemma sq2_eq_dot_re (v : Fin 2 → ℂ) :
    CutQ2.sq2 v = (star v ⬝ᵥ v).re := by
  simp only [CutQ2.sq2, dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma sq2_proj_eq_dot_re {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : IsProj P) (v : Fin 2 → ℂ) :
    CutQ2.sq2 (P *ᵥ v) = (star v ⬝ᵥ (P *ᵥ v)).re := by
  rw [sq2_eq_dot_re]
  congr 1
  have h1 : star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = star v ⬝ᵥ ((Pᴴ * P) *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, Fin.sum_univ_two, star_add, star_mul']
    ring
  rw [h1, hP.1, hP.2]

lemma bondForm_eq_quadForm (p : Pair .d2 L) (W : Window) (x y : Sites .d2 L) (v : Spinor) :
    p.bondForm W x y v = (star v ⬝ᵥ (bondFormMatrix p W x y *ᵥ v)).re := by
  have hsq : ∀ u : Spinor, HubbardTexture.sq2 u = CutQ2.sq2 u := fun _ => rfl
  unfold Pair.bondForm bondFormMatrix
  by_cases hjump : W.δ ^ 2 < HubbardPlane.projDist (p.line x) (p.line y)
  · simp only [true_and, hjump, ↓reduceIte, hsq, Matrix.one_mulVec, sq2_eq_dot_re]
  · simp only [true_and, hjump, ↓reduceIte, hsq]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_add, Complex.add_re, smul_eq_mul, smul_eq_mul,
      Complex.mul_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re,
      ← sq2_eq_dot_re v, ← sq2_proj_eq_dot_re (p.line_isProj x) v,
      ← sq2_proj_eq_dot_re (p.line_isProj y) v]

lemma bondFormMatrix_quad_bounds (p : Pair .d2 L) (W : Window)
    (hα0 : 0 ≤ W.α) (hα1 : W.α ≤ 1) (x y : Sites .d2 L) (v : Spinor) :
    0 ≤ (star v ⬝ᵥ (bondFormMatrix p W x y *ᵥ v)).re ∧
      (star v ⬝ᵥ (bondFormMatrix p W x y *ᵥ v)).re ≤ CutQ2.sq2 v := by
  rw [← bondForm_eq_quadForm p W x y v]
  have hsq : ∀ u : Spinor, HubbardTexture.sq2 u = CutQ2.sq2 u := fun _ => rfl
  have hv_nn : 0 ≤ CutQ2.sq2 v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold Pair.bondForm
  split_ifs with hjump
  · simp only [hsq]; exact ⟨hv_nn, le_rfl⟩
  · simp only [hsq]
    have hx_le : CutQ2.sq2 (p.line x *ᵥ v) ≤ CutQ2.sq2 v := by
      have hsp := CutQ2.sq2_split_proj (p.line_isProj x).1 (p.line_isProj x).2 v
      have hnn : 0 ≤ CutQ2.sq2 ((1 - p.line x) *ᵥ v) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hy_le : CutQ2.sq2 (p.line y *ᵥ v) ≤ CutQ2.sq2 v := by
      have hsp := CutQ2.sq2_split_proj (p.line_isProj y).1 (p.line_isProj y).2 v
      have hnn : 0 ≤ CutQ2.sq2 ((1 - p.line y) *ᵥ v) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hx_nn : 0 ≤ CutQ2.sq2 (p.line x *ᵥ v) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hy_nn : 0 ≤ CutQ2.sq2 (p.line y *ᵥ v) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    constructor
    · nlinarith
    · nlinarith

lemma bondFormMatrix_cross_abs_le (p : Pair .d2 L) (W : Window)
    (hα0 : 0 ≤ W.α) (hα1 : W.α ≤ 1) (x y : Sites .d2 L) (v₁ v₂ : Spinor) :
    |(star v₁ ⬝ᵥ (bondFormMatrix p W x y *ᵥ v₂)).re| ≤
      (1 / 2 : ℝ) * (CutQ2.sq2 v₁ + CutQ2.sq2 v₂) := by
  set A := bondFormMatrix p W x y
  have hA : A.conjTranspose = A := bondFormMatrix_conjTranspose p W x y
  have hsym : (star v₂ ⬝ᵥ (A *ᵥ v₁)).re = (star v₁ ⬝ᵥ (A *ᵥ v₂)).re := by
    have hconj : star (star v₁ ⬝ᵥ (A *ᵥ v₂)) = star v₂ ⬝ᵥ (A *ᵥ v₁) := by
      simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', star_star, Pi.star_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have hij : star (A i j) = A j i := by
        have := congrFun (congrFun hA j) i
        simpa [Matrix.conjTranspose_apply] using this
      rw [hij]; ring
    rw [← hconj, Complex.star_def, Complex.conj_re]
  have hplus : 0 ≤ (star (v₁ + v₂) ⬝ᵥ (A *ᵥ (v₁ + v₂))).re :=
    (bondFormMatrix_quad_bounds p W hα0 hα1 x y (v₁ + v₂)).1
  have hminus : 0 ≤ (star (v₁ - v₂) ⬝ᵥ (A *ᵥ (v₁ - v₂))).re :=
    (bondFormMatrix_quad_bounds p W hα0 hα1 x y (v₁ - v₂)).1
  have hexp_p : (star (v₁ + v₂) ⬝ᵥ (A *ᵥ (v₁ + v₂))).re =
      (star v₁ ⬝ᵥ (A *ᵥ v₁)).re + (star v₂ ⬝ᵥ (A *ᵥ v₂)).re + 2 * (star v₁ ⬝ᵥ (A *ᵥ v₂)).re := by
    rw [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      Complex.add_re, Complex.add_re, Complex.add_re, hsym]
    ring
  have hexp_m : (star (v₁ - v₂) ⬝ᵥ (A *ᵥ (v₁ - v₂))).re =
      (star v₁ ⬝ᵥ (A *ᵥ v₁)).re + (star v₂ ⬝ᵥ (A *ᵥ v₂)).re - 2 * (star v₁ ⬝ᵥ (A *ᵥ v₂)).re := by
    rw [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      Complex.sub_re, Complex.sub_re, Complex.sub_re, hsym]
    ring
  have h1 := (bondFormMatrix_quad_bounds p W hα0 hα1 x y v₁).2
  have h2 := (bondFormMatrix_quad_bounds p W hα0 hα1 x y v₂).2
  rw [abs_le]
  constructor <;> linarith

/-- **Step 4 partition-of-unity localization for `Pair.qbar` on `T2 L`**:
for any finite partition of unity `∑ j, (χ j x)² = 1` constant outside `S₃` and satisfying the
gradient bound `∑ j, (χ j x - χ j (x + t e_a))² ≤ t² B_lip`,
`|∑ j, (scalePair p (χ j) (hχ j)).qbar W R Finset.univ - p.qbar W R Finset.univ| ≤ 2 * R² * B_lip * p.localTrace S₃`. -/
theorem qbar_partition_unity_2d {ι : Type*} [Fintype ι]
    (p : Pair .d2 L) (W : Window) (hα0 : 0 ≤ W.α) (hα1 : W.α ≤ 1)
    (R : ℝ) {B_lip : ℝ} (hB : 0 ≤ B_lip) (S₃ : Region .d2 L)
    (χ : ι → Sites .d2 L → ℝ)
    (hχ : ∀ j x, χ j x ∈ Set.Icc (0 : ℝ) 1)
    (hsum : ∀ x : Sites .d2 L, ∑ j : ι, (χ j x) ^ 2 = 1)
    (hconst : ∀ x, x ∉ S₃ → ∀ a : Fin Dim.d2.toNat, ∀ t : ℕ, t < W.stop → ∀ j : ι,
      χ j (x + (Pi.single a (t : ZMod L) : Sites .d2 L)) = χ j x ∧
      χ j (x - (Pi.single a (t : ZMod L) : Sites .d2 L)) = χ j x)
    (hlip : ∀ x : Sites .d2 L, ∀ a : Fin Dim.d2.toNat, ∀ t : ℕ, 1 ≤ t → t < W.stop →
      ∑ j : ι, (χ j x - χ j (x + (Pi.single a (t : ZMod L) : Sites .d2 L))) ^ 2 ≤
        (t : ℝ) ^ 2 * B_lip) :
    |(∑ j : ι, (scalePair p (χ j) (hχ j)).qbar W R Finset.univ) - p.qbar W R Finset.univ| ≤
      2 * R ^ 2 * B_lip * p.localTrace S₃ := by
  let m : Sites .d2 L → ℝ := fun x => ∑ i, (p.Γ (x, i) (x, i)).re
  have hm_nn : ∀ x, 0 ≤ m x := fun x =>
    Finset.sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp (p.positive.diag_nonneg (i := (x, i)))).1
  have hshift_each : ∀ (a : Fin Dim.d2.toNat) (t : ℕ), 1 ≤ t → t < W.stop →
      |(∑ j : ι, (scalePair p (χ j) (hχ j)).shifted Finset.univ R
          ((scalePair p (χ j) (hχ j)).bondForm W) a t) -
        p.shifted Finset.univ R (p.bondForm W) a t| ≤
      R ^ 2 * B_lip * p.localTrace S₃ := by
    intro a t ht1 ht_stop
    let v : Sites .d2 L := Pi.single a (t : ZMod L)
    let grad : Sites .d2 L → ℝ := fun x => ∑ j : ι, (χ j x - χ j (x + v)) ^ 2
    have hgrad_nn : ∀ x, 0 ≤ grad x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hgrad_le : ∀ x, grad x ≤ if x ∈ S₃ ∧ x + v ∈ S₃ then (t : ℝ) ^ 2 * B_lip else 0 := by
      intro x
      split_ifs with hx
      · exact hlip x a t ht1 ht_stop
      · have hzero : ∀ j : ι, χ j (x + v) = χ j x := fun j => by
          by_cases hx1 : x ∈ S₃
          · have hx2 : x + v ∉ S₃ := fun h => hx ⟨hx1, h⟩
            have h := (hconst (x + v) hx2 a t ht_stop j).2
            rw [add_sub_cancel_right] at h
            exact h.symm
          · exact (hconst x hx1 a t ht_stop j).1
        have hg0 : grad x = 0 := by
          dsimp only [grad]
          exact Finset.sum_eq_zero fun j _ => by rw [hzero j, sub_self, sq, zero_mul]
        rw [hg0]
    have hpt_id : ∀ x : Sites .d2 L, ∀ k : Orb .d2 L,
        (∑ j : ι, (scalePair p (χ j) (hχ j)).bondForm W x (x + v)
            ((scalePair p (χ j) (hχ j)).deltaColumn x (x + v) k)) -
          p.bondForm W x (x + v) (p.deltaColumn x (x + v) k) =
        grad x * (star (fun i => p.F (x + v, i) k) ⬝ᵥ
            (bondFormMatrix p W x (x + v) *ᵥ (fun i => p.F (x, i) k))).re := by
      intro x k
      have hbf : ∀ j : ι, (scalePair p (χ j) (hχ j)).bondForm W x (x + v)
            ((scalePair p (χ j) (hχ j)).deltaColumn x (x + v) k) =
          (star ((χ j (x + v) : ℂ) • (fun i => p.F (x + v, i) k) -
              (χ j x : ℂ) • (fun i => p.F (x, i) k)) ⬝ᵥ
            (bondFormMatrix p W x (x + v) *ᵥ
              ((χ j (x + v) : ℂ) • (fun i => p.F (x + v, i) k) -
                (χ j x : ℂ) • (fun i => p.F (x, i) k)))).re := fun j => by
        have hline_eq : bondFormMatrix (scalePair p (χ j) (hχ j)) W x (x + v) =
            bondFormMatrix p W x (x + v) := by
          unfold bondFormMatrix; rw [scalePair_line, scalePair_line]
        have hdel : (scalePair p (χ j) (hχ j)).deltaColumn x (x + v) k =
            (χ j (x + v) : ℂ) • (fun i => p.F (x + v, i) k) -
              (χ j x : ℂ) • (fun i => p.F (x, i) k) := by
          funext i; simp [Pair.deltaColumn, scalePair_F_apply]
        rw [bondForm_eq_quadForm, hline_eq, hdel]
      simp_rw [hbf]
      rw [bondForm_eq_quadForm]
      have hdel0 : p.deltaColumn x (x + v) k =
          (fun i => p.F (x + v, i) k) - (fun i => p.F (x, i) k) := rfl
      rw [hdel0]
      have hid := CutQ2.partition_unity_form_identity (fun j => χ j x) (fun j => χ j (x + v))
        (hsum x) (hsum (x + v)) (bondFormMatrix p W x (x + v))
        (bondFormMatrix_conjTranspose p W x (x + v))
        (fun i => p.F (x + v, i) k) (fun i => p.F (x, i) k)
      linarith
    have hdiff_eq : (∑ j : ι, (scalePair p (χ j) (hχ j)).shifted Finset.univ R
          ((scalePair p (χ j) (hχ j)).bondForm W) a t) -
        p.shifted Finset.univ R (p.bondForm W) a t =
        (R / (t : ℝ)) ^ 2 * ∑ x : Sites .d2 L, ∑ k : Orb .d2 L,
          grad x * (star (fun i => p.F (x + v, i) k) ⬝ᵥ
            (bondFormMatrix p W x (x + v) *ᵥ (fun i => p.F (x, i) k))).re := by
      unfold Pair.shifted
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [← Finset.mul_sum, ← mul_sub]
      congr 1
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => hpt_id x k
    rw [hdiff_eq, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hinner_abs : |∑ x : Sites .d2 L, ∑ k : Orb .d2 L,
          grad x * (star (fun i => p.F (x + v, i) k) ⬝ᵥ
            (bondFormMatrix p W x (x + v) *ᵥ (fun i => p.F (x, i) k))).re| ≤
        (t : ℝ) ^ 2 * B_lip * p.localTrace S₃ := by
      calc
        |∑ x : Sites .d2 L, ∑ k : Orb .d2 L,
            grad x * (star (fun i => p.F (x + v, i) k) ⬝ᵥ
              (bondFormMatrix p W x (x + v) *ᵥ (fun i => p.F (x, i) k))).re|
          ≤ ∑ x : Sites .d2 L, |∑ k : Orb .d2 L,
              grad x * (star (fun i => p.F (x + v, i) k) ⬝ᵥ
                (bondFormMatrix p W x (x + v) *ᵥ (fun i => p.F (x, i) k))).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : Sites .d2 L, ∑ k : Orb .d2 L,
              |grad x * (star (fun i => p.F (x + v, i) k) ⬝ᵥ
                (bondFormMatrix p W x (x + v) *ᵥ (fun i => p.F (x, i) k))).re| :=
            Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : Sites .d2 L, ∑ k : Orb .d2 L,
              grad x * ((1 / 2 : ℝ) * (CutQ2.sq2 (fun i => p.F (x + v, i) k) +
                CutQ2.sq2 (fun i => p.F (x, i) k))) := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_of_nonneg (hgrad_nn x)]
            exact mul_le_mul_of_nonneg_left
              (bondFormMatrix_cross_abs_le p W hα0 hα1 x (x + v) _ _) (hgrad_nn x)
        _ = ∑ x : Sites .d2 L, (1 / 2 : ℝ) * grad x * (m (x + v) + m x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hrow : ∀ z : Sites .d2 L, ∑ k : Orb .d2 L, CutQ2.sq2 (fun i => p.F (z, i) k) = m z :=
              fun z => p.row_identity z
            rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, hrow, hrow]
            ring
        _ ≤ ∑ x : Sites .d2 L, (1 / 2 : ℝ) * ((t : ℝ) ^ 2 * B_lip) *
              ((if x + v ∈ S₃ then m (x + v) else 0) + (if x ∈ S₃ then m x else 0)) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hg := hgrad_le x
            split_ifs at hg with h1
            · simp only [h1.1, h1.2, ↓reduceIte]
              have hnn : 0 ≤ m (x + v) + m x := add_nonneg (hm_nn _) (hm_nn _)
              nlinarith
            · have hg0 : grad x = 0 := le_antisymm hg (hgrad_nn x)
              rw [hg0, mul_zero, zero_mul]
              have hnn1 : 0 ≤ (if x + v ∈ S₃ then m (x + v) else 0) := by
                split_ifs <;> [exact hm_nn _; exact le_rfl]
              have hnn2 : 0 ≤ (if x ∈ S₃ then m x else 0) := by
                split_ifs <;> [exact hm_nn _; exact le_rfl]
              exact mul_nonneg (by positivity) (add_nonneg hnn1 hnn2)
        _ = (t : ℝ) ^ 2 * B_lip * p.localTrace S₃ := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
            have hs1 : ∑ x : Sites .d2 L, (if x ∈ S₃ then m x else 0) = p.localTrace S₃ := by
              unfold Pair.localTrace
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            have hs2 : ∑ x : Sites .d2 L, (if x + v ∈ S₃ then m (x + v) else 0) = p.localTrace S₃ :=
              (Equiv.sum_comp (Equiv.addRight v) (fun z => if z ∈ S₃ then m z else 0)).trans hs1
            rw [hs1, hs2]
            ring
    have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
    have hmul := mul_le_mul_of_nonneg_left hinner_abs (sq_nonneg (R / (t : ℝ)))
    refine hmul.trans (le_of_eq ?_)
    field_simp [ht_ne]
  have ha_each : ∀ a : Fin Dim.d2.toNat,
      |(∑ j : ι, HubbardFerro.scaleAvg W.n W.s
          ((scalePair p (χ j) (hχ j)).shifted Finset.univ R
            ((scalePair p (χ j) (hχ j)).bondForm W) a)) -
        HubbardFerro.scaleAvg W.n W.s (p.shifted Finset.univ R (p.bondForm W) a)| ≤
      R ^ 2 * B_lip * p.localTrace S₃ := by
    intro a
    have hsum_avg : (∑ j : ι, HubbardFerro.scaleAvg W.n W.s
          ((scalePair p (χ j) (hχ j)).shifted Finset.univ R
            ((scalePair p (χ j) (hχ j)).bondForm W) a)) -
        HubbardFerro.scaleAvg W.n W.s (p.shifted Finset.univ R (p.bondForm W) a) =
        HubbardFerro.scaleAvg W.n W.s (fun t =>
          (∑ j : ι, (scalePair p (χ j) (hχ j)).shifted Finset.univ R
              ((scalePair p (χ j) (hχ j)).bondForm W) a t) -
            p.shifted Finset.univ R (p.bondForm W) a t) := by
      unfold HubbardFerro.scaleAvg
      rw [← Finset.mul_sum, ← mul_sub]
      congr 1
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, ← mul_sub]
      congr 1
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    rw [hsum_avg]
    let C : ℝ := R ^ 2 * B_lip * p.localTrace S₃
    have hconst : C = HubbardTexture.scaleAvg W.n W.s (fun _ => C) := by
      have h := HubbardTexture.scaleAvg_affine W.n W.s W.blocks W.first (fun _ => 0) 0 C
      simpa using h.symm
    have hconst_neg : -C = HubbardTexture.scaleAvg W.n W.s (fun _ => -C) := by
      have h := HubbardTexture.scaleAvg_affine W.n W.s W.blocks W.first (fun _ => 0) 0 (-C)
      simpa using h.symm
    rw [abs_le]
    constructor
    · change -C ≤ HubbardTexture.scaleAvg W.n W.s _
      rw [hconst_neg]
      exact HubbardTexture.scaleAvg_mono W.n W.s fun t htlo hthi =>
        (abs_le.mp (hshift_each a t (W.first.trans htlo) hthi)).1
    · change HubbardTexture.scaleAvg W.n W.s _ ≤ C
      rw [hconst]
      exact HubbardTexture.scaleAvg_mono W.n W.s fun t htlo hthi =>
        (abs_le.mp (hshift_each a t (W.first.trans htlo) hthi)).2
  unfold Pair.qbar
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  calc
    |∑ a : Fin Dim.d2.toNat,
        ((∑ j : ι, HubbardFerro.scaleAvg W.n W.s
            ((scalePair p (χ j) (hχ j)).shifted Finset.univ R
              ((scalePair p (χ j) (hχ j)).bondForm W) a)) -
          HubbardFerro.scaleAvg W.n W.s (p.shifted Finset.univ R (p.bondForm W) a))|
      ≤ ∑ a : Fin Dim.d2.toNat,
          |(∑ j : ι, HubbardFerro.scaleAvg W.n W.s
              ((scalePair p (χ j) (hχ j)).shifted Finset.univ R
                ((scalePair p (χ j) (hχ j)).bondForm W) a)) -
            HubbardFerro.scaleAvg W.n W.s (p.shifted Finset.univ R (p.bondForm W) a)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin Dim.d2.toNat, (R ^ 2 * B_lip * p.localTrace S₃) :=
        Finset.sum_le_sum fun a _ => ha_each a
    _ = 2 * R ^ 2 * B_lip * p.localTrace S₃ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        change (2 : ℝ) * (R ^ 2 * B_lip * p.localTrace S₃) = _
        ring

end SquareTJ.PartitionQbar2D
