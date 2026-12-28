-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullCells
public import WeakExchange.DirectionBonds
import Mathlib

/-! # Direct and conjugated spin directions on full cells

Complex conjugation of a spinor reverses the second Pauli coordinate.
Thus the full-cell theorem written with a direct projection applies to
the conjugated spin-label projection by this reflection. -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardFerro HubbardSurface Whitney

def spinReflect (v : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => if i = 1 then -v i else v i

lemma blochVec_star (χ : Spinor) : blochVec (star χ) = spinReflect (blochVec χ) := by
  funext i
  fin_cases i <;> simp [spinReflect, blochVec_zero, blochVec_one, blochVec_two]
  ring

lemma spinReflect_sq (v w : Fin 3 → ℝ) (i : Fin 3) :
    (spinReflect v i - spinReflect w i) ^ 2 = (v i - w i) ^ 2 := by
  unfold spinReflect
  split <;> ring

lemma spinReflect_norm (v : Fin 3 → ℝ) : euclidNorm3 (spinReflect v) = euclidNorm3 v := by
  unfold euclidNorm3
  congr 1
  exact Finset.sum_congr rfl fun i _ => by unfold spinReflect; split <;> simp

lemma euclidNorm3_ofLp (v : BlochDir) : euclidNorm3 v.ofLp = ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg v), PiLp.norm_sq_eq_of_L2]
  simp [euclidNorm3, Real.norm_eq_abs, sq_abs]

lemma unitVec3_canonical {v : BlochDir} (hv : v ≠ 0) :
    unitVec3 v.ofLp = blochVec (canonicalDirSpinor v) := by
  funext i
  rw [← blochDir_apply, blochDir_canonicalDirSpinor hv]
  simp [unitVec3, euclidNorm3_ofLp, div_eq_inv_mul]

lemma textureMatrix_eq_direct {ϑ : ℝ → ℝ} (hϑ : ϑ 0 = 0) (v : BlochDir) :
    textureMatrix ϑ v.ofLp = directBlochMat ϑ v := by
  rw [textureMatrix, euclidNorm3_ofLp, directBlochMat_eq_smul_rankOneProj hϑ]
  by_cases hv : v = 0
  · simp [hv,hϑ]
  rw [rankOneProj_eq_blochProj (canonicalDirSpinor_unit v), unitVec3_canonical hv]

lemma textureMatrix_eq_conjugate {ϑ : ℝ → ℝ} (hϑ : ϑ 0 = 0) (v : BlochDir) :
    textureMatrix ϑ (spinReflect v.ofLp) = textureMat ϑ v := by
  rw [textureMatrix, spinReflect_norm, euclidNorm3_ofLp, textureMat_eq_smul_rankOneProj_star hϑ]
  by_cases hv : v = 0
  · simp [hv,hϑ]
  rw [rankOneProj_eq_blochProj (star_spinor_unit (canonicalDirSpinor_unit v)), blochVec_star,
    ← unitVec3_canonical hv]
  have he : unitVec3 (spinReflect v.ofLp) = spinReflect (unitVec3 v.ofLp) := by
    funext i
    simp only [unitVec3, spinReflect_norm]
    unfold spinReflect
    split <;> simp [unitVec3,neg_div]
  rw [he]

variable {d : Dim} {L : ℕ} [NeZero L]

lemma IsEFull.of_conjugate {R η : ℝ} {B E : Region d L} {n : Sites d L → Fin 3 → ℝ}
    {Γ : Kernel d L} {χ₀ : Spinor} (hχ₀ : ∑ i, ‖χ₀ i‖ ^ 2 = 1)
    (hn : (∑ x ∈ B ∩ E, ∑ j, (n x j - blochVec χ₀ j) ^ 2) / R ^ d.toNat ≤ η)
    (hΓ : Holes.matTraceNorm (Pair.block (d := d) (B ∩ E)
      (Γ - Pair.ballKernel d L R (star χ₀))) ≤ η) :
    IsEFull d R η B E (fun x => spinReflect (n x)) Γ (star χ₀) := by
  refine ⟨star_spinor_unit hχ₀, ?_, hΓ⟩
  simpa only [blochVec_star,spinReflect_sq] using hn

lemma spinReflect_whitney (ς : ℝ) (kc : ℕ) (E : Region d L)
    (n : Sites d L → Fin 3 → ℝ) (x : Sites d L) :
    whitneyS d L ς kc E (fun z => spinReflect (n z)) x =
      spinReflect (whitneyS d L ς kc E n x) := by
  funext i
  by_cases hi : i = 1 <;>
    simp [whitneyS_eq_sum_kernel, Finset.sum_apply, spinReflect,hi,Finset.sum_neg_distrib]

lemma textureN_ofLp (E : Region d L) (ς : ℝ) (kc : ℕ)
    (χ : Sites d L → Spinor) (x : Sites d L) :
    (textureN E (whitneyKernel d L ς kc E) χ x).ofLp =
      whitneyS d L ς kc E (fun z => blochVec (χ z)) x := by
  funext i
  simp [textureN, siteBloch, avgOp, whitneyS_eq_sum_kernel, Finset.sum_apply]

theorem conjugate_projection_whitney {ϑ : ℝ → ℝ} (hϑ : ϑ 0 = 0)
    (E : Region d L) (ς : ℝ) (kc : ℕ) (χ : Sites d L → Spinor) (x : Sites d L) :
    textureMatrix ϑ (whitneyS d L ς kc E (fun z => blochVec (star (χ z))) x) =
      siteTextureMat ϑ E (whitneyKernel d L ς kc E) χ x := by
  simp only [blochVec_star, spinReflect_whitney, siteTextureMat]
  rw [← textureMatrix_eq_conjugate hϑ, textureN_ofLp]

theorem whitneyMatrix_eq_avgKernel (ς : ℝ) (kc : ℕ) (E : Region d L) :
    whitneyMatrix d L ς kc E = Pair.avgKernel E (whitneyKernel d L ς kc E) := by
  ext ⟨x,i⟩ ⟨z,j⟩
  by_cases hx : x ∈ E
  · by_cases hz : z ∈ E
    · simp [whitneyMatrix, Pair.avgKernel, hx,hz]
    · simp [whitneyMatrix, Pair.avgKernel,hz,whitneyKernel_eq_zero_of_notMem_right _ hz]
  · simp [whitneyMatrix, Pair.avgKernel,hx,whitneyKernel_eq_zero_of_notMem_left hx]

theorem Pair.whitney_textureFactor (p : Pair d L) {ϑ : ℝ → ℝ} (hϑ : ϑ 0 = 0)
    (ς : ℝ) (kc : ℕ) (E : Region d L) :
    p.textureFactor ϑ E (whitneyKernel d L ς kc E) =
      smoothedFactor d ς kc E (fun x => textureMatrix ϑ
        (whitneyS d L ς kc E (fun y => blochVec (p.χ y)) x)) p.F := by
  rw [smoothedFactor, textureFactor, Matrix.mul_assoc, ← whitneyMatrix_eq_avgKernel]
  congr 1
  ext ⟨x,i⟩ ⟨z,j⟩
  simp only [directTextureBlock, spinBlockDiag, Matrix.of_apply,
    ← textureMatrix_eq_direct hϑ, textureN_ofLp]
  by_cases hx : x ∈ E
  · simp [hx]
  · rw [whitneyS_eq_zero_of_notMem _ hx]
    simp [hx,textureMatrix,euclidNorm3_zero,hϑ]

end WeakExchange
