-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TruncatedPairWeights
public import WeakExchange.JointVariation
import Mathlib

/-! # One-body shortest arcs and a sea partition with controlled gradients -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface
open HubbardTexture (sq2)

variable {d : Dim} {L : ℕ} [NeZero L] {R w : ℝ}
    {I N : Region d L} {S : Sites d L → Sites d L → ℝ} {p : Pair d L} {u : Spinor}

omit [NeZero L] in
lemma intDist_eq (hi : I.Nonempty) (R w : ℝ) (x : Sites d L) :
    scaledIntDist R w I x = GluePrice.rescaledDist R I x := by
  rw [scaledIntDist,ite_eq_left hi]
  exact JointState.depth_eq hi R x

omit [NeZero L] in
lemma extTheta_eq (hi : I.Nonempty) (R w : ℝ) (x : Sites d L) :
    seaExtTheta R w I x = GluePrice.theta0 R w I I x := by
  rw [seaExtTheta,intDist_eq hi,GluePrice.theta0,GluePrice.deepAngle,min_self]
  rfl

lemma patch_eq (hi : I.Nonempty) (r : ℕ) (R w : ℝ) :
    seaCombinedTheta R w I (GluePrice.baseTheta r) = GluePrice.seaTheta r R w I I := by
  funext k x
  cases k with
  | none => exact extTheta_eq hi R w x
  | some a =>
    have he : 1 - (GluePrice.theta0 R w I I x)^2 = (GluePrice.kappa0 R w I I x)^2 :=
      by linarith only [GluePrice.theta0_sq_add_kappa0_sq R w I I x]
    rw [seaCombinedTheta,extTheta_eq hi,he,Real.sqrt_sq (GluePrice.kappa0_mem_Icc R w I I x).1]
    rfl

theorem patch_grad (hR : 0 < R) (hw : 0 < w) (hwR : 64 ≤ w*R) (hwL : w*R ≤ 32*L)
    (I : Region d L) {x y : Sites d L} (hxy : torusMaxDist x y ≤ 1) :
    let θ := seaCombinedTheta R w I (GluePrice.baseTheta ⌊w*R/32⌋₊)
    R^2 * (∑ k : Option (Sites d L), (θ k y - θ k x)^2) ≤ GluePrice.seaPartGradConst d / w^2 := by
  by_cases hi : I.Nonempty
  · rw [patch_eq hi]
    exact GluePrice.rescaled_sum_seaTheta_diff_sq_le hR hw hwR hwL I I hxy
  · have he (z : Sites d L) : seaExtTheta R w I z = 1 := by
      apply seaExtTheta_one hw
      rw [scaledIntDist,ite_eq_right hi]
      linarith
    intro θ
    have ht (k) : θ k y = θ k x := by cases k <;> simp [θ,seaCombinedTheta,he]
    have hp := GluePrice.seaPartGradConst_pos d
    simp only [ht, sub_self, sq, mul_zero, Finset.sum_const_zero]
    positivity

lemma arc_eq (hi : I.Nonempty) (hw : 0 < w) (hu : sq2 u = 1)
    (p : Pair d L) (S : Sites d L → Sites d L → ℝ) (R : ℝ) (x : Sites d L) :
    collarTurnDir R w I S p u x =
      GluePrice.turnedDirOne R w u I (collarTexDir I S p u) x := by
  have hn : ∀ z, GluePrice.vecNormSq (collarTexDir I S p u z) = 1 :=
    collarTexDir_norm_sq I S p hu
  simp only [collarTurnDir,intDist_eq hi]
  split
  · next h => exact (GluePrice.turnedDirOne_of_le_two_w hw hu hn h).symm
  · next h =>
    split
    · next h' => exact (GluePrice.turnedDirOne_of_three_w_le hw hu hn h').symm
    · rw [GluePrice.turnedDirOne,ite_eq_right (fun ht => h ht.1)]
      rfl

omit [NeZero L] in
lemma g_eq (R : ℝ) (N : Region d L) (x : Sites d L) :
    collarG R N x = GluePrice.gWeight R N x := by
  by_cases h : N.Nonempty
  · rw [collarG,scaledNonfullDist,ite_eq_left h,Whitney.torusDist_eq_inf' h,
      GluePrice.gWeight,dite_eq_left h]
    rfl
  simp only [collarG,scaledNonfullDist,ite_eq_right h,GluePrice.gWeight,dite_eq_right h]
  exact clampUnit_of_one_le (by norm_num)

lemma psi_eq (hi : I.Nonempty) (hw : 0 < w)
    (p : Pair d L) (S : Sites d L → Sites d L → ℝ) (u : Spinor)
    (N : Region d L) (R : ℝ) (x : Sites d L) :
    collarPsi R w I N S p u x =
      GluePrice.seaWeightOne R w (blochVec u) I N (collarTexDir I S p u) x := by
  by_cases hx : x ∈ Iᶜ
  · simp only [collarPsi,ite_eq_left hx,intDist_eq hi,g_eq,GluePrice.seaWeightOne]
    split
    · rw [mul_assoc]
      rfl
    · rfl
  have hxi : x ∈ I := by simpa using hx
  rw [collarPsi,ite_eq_right hx]
  exact (GluePrice.seaWeightOne_of_le_w hw _ _ _
    (by rw [GluePrice.rescaledDist_eq_zero_of_mem R hxi]; exact hw.le)).symm


variable (hR : 0 < R) (hw : 24 ≤ w) (hwR : 64 ≤ w*R) (hu : sq2 u = 1)
  (hs : JointState.SlowOn R w I N (collarTexDir I S p u))

include hR hw hwR hu hs in
lemma collar_patch_variation (z x y : Sites d L)
    (hx : collarPsi R w I N S p u x *
      seaCombinedTheta R w I (GluePrice.baseTheta ⌊w*R/32⌋₊) (some z) x ≠ 0)
    (hy : collarPsi R w I N S p u y *
      seaCombinedTheta R w I (GluePrice.baseTheta ⌊w*R/32⌋₊) (some z) y ≠ 0) :
    ∑ a, (collarTurnDir R w I S p u x a - collarTurnDir R w I S p u y a)^2 ≤ 1 := by
  have hw' : 0 < w := by linarith
  by_cases hi : I.Nonempty
  swap
  · have he : seaExtTheta R w I x = 1 := by
      apply seaExtTheta_one hw'
      rw [scaledIntDist,ite_eq_right hi]
      linarith
    simp [seaCombinedTheta,he] at hx
  rw [patch_eq hi,psi_eq hi hw'] at hx hy
  have hd := JointState.patch_diameter hR hwR (I := I) (J := I) (a := z) (x := x) (y := y)
    (right_ne_zero_of_mul hx) (right_ne_zero_of_mul hy)
  have hh := JointState.one_variation hR hw hu (collarTexDir_norm_sq I S p hu) hs
    (left_ne_zero_of_mul hx) (left_ne_zero_of_mul hy) hd
  have hh' := pow_le_pow_left₀ (GluePrice.vecNorm_nonneg _) hh 2
  rw [GluePrice.sq_vecNorm,one_pow] at hh'
  simp only [arc_eq hi hw' hu]
  exact hh'

/-- Actual radius-floor(wR/32) patches. The singleton partition of
defaultCollarDatum only witnesses existence without the gradient bound. -/
def patchCollar (hR : 0 < R) (hw : 24 ≤ w) (hwR : 64 ≤ w*R)
    (I N : Region d L) {S_hot : Region d L} (hot : S_hot ⊆ Iᶜ)
    (ϑ : ℝ → ℝ) (S : Sites d L → Sites d L → ℝ) (p : Pair d L)
    {u : Spinor} (hu : sq2 u = 1) (hs : JointState.SlowOn R w I N (collarTexDir I S p u)) :
    CollarDatum (ι := Option (Sites d L)) d L R w I ϑ S p :=
  mkConcreteCollarDatum hR (by linarith only [hw]) I N hot ϑ S p hu
    Finset.univ (GluePrice.baseTheta ⌊w*R/32⌋₊)
    (fun x _ _ => GluePrice.sum_baseTheta_sq _ x)
    (fun z _ => collar_patch_variation hR hw hwR hu hs z)

include hR hw hwR hu hs in
theorem patchCollar_grad {S_hot : Region d L} (hot : S_hot ⊆ Iᶜ)
    (ϑ : ℝ → ℝ) (hwL : w*R ≤ 32*L) {x y : Sites d L} (ha : torusMaxDist x y ≤ 1) :
    let C := patchCollar hR hw hwR I N hot ϑ S p hu hs
    R^2 * (∑ k ∈ C.K_patch, (C.θ k y - C.θ k x)^2) ≤ GluePrice.seaPartGradConst d / w^2 := by
  intro C
  refine le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C.K_patch)
      (fun _ _ _ => sq_nonneg _)) (sq_nonneg R)) ?_
  exact patch_grad hR (by linarith) hwR hwL I ha


end WeakExchange.TruncatedPair
