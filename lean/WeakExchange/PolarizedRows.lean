-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SpectralComparison
import Mathlib

/-! # Spin alignment of the occupied low-energy modes -/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails
open HubbardCoexistence HubbardFerro HubbardFerro.Holes MeasureTheory Filter
open HubbardTexture (TorMom)
open scoped Matrix ComplexConjugate Topology

variable {d : Dim} {Ω : Finset (Lattice d)} {χ : Lattice d → Fin 2 → ℂ}
  {ξ : Fin 2 → ℂ} {m : TorMom d.toNat → ℝ}

lemma align_spin {χ₁ χ₂ : Fin 2 → ℂ} (hχ₁ : ∑ i, ‖χ₁ i‖ ^ 2 = 1)
    (hχ₂ : ∑ i, ‖χ₂ i‖ ^ 2 = 1) :
    ∃ ψ : Fin 2 → ℂ, (∑ i, ‖ψ i‖ ^ 2 = 1) ∧ rankOneProj ψ = rankOneProj χ₁ ∧
      (∑ i, ‖(ψ - χ₂) i‖ ^ 2) ≤ 2 ∧
      (∑ i, ‖(ψ - χ₂) i‖ ^ 2) ≤ ∑ j, (blochVec χ₁ j - blochVec χ₂ j)^2 := by
  obtain ⟨u, v, hu, hv, hv', huv, h1v⟩ := Holes.gauge_phase_bound χ₂ χ₁ hχ₂ hχ₁
  let ψ : Fin 2 → ℂ := u • χ₁
  have hψ_unit : ∑ i : Fin 2, ‖ψ i‖ ^ 2 = 1 := by
    simp only [ψ, Pi.smul_apply, smul_eq_mul, norm_mul, hu, one_mul, hχ₁]
  have hψ_proj : rankOneProj ψ = rankOneProj χ₁ := by
    ext i j
    have huu : u * star u = 1 := by
      rw [mul_comm, RCLike.star_def, Complex.conj_mul', hu]
      norm_num
    simp only [ψ, rankOneProj, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, star_mul']
    calc
      (u * χ₁ i) * (star u * star (χ₁ j)) = (u * star u) * (χ₁ i * star (χ₁ j)) := by ring
      _ = χ₁ i * star (χ₁ j) := by rw [huu, one_mul]
  have hdiff_sq : (∑ i : Fin 2, ‖(ψ - χ₂) i‖ ^ 2) = 2 * (1 - v) := by
    have hip : (star χ₂ ⬝ᵥ ψ).re = v := by
      have h1 : star χ₂ ⬝ᵥ ψ = u * (star χ₂ ⬝ᵥ χ₁) := by
        simp only [ψ, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]; ring
      rw [h1, huv, Complex.ofReal_re]
    have hre : ∀ z w : ℂ, ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (star w * z).re := fun z w => by
      simp only [Complex.sq_norm, Complex.normSq_apply, RCLike.star_def, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    calc
      (∑ i : Fin 2, ‖(ψ - χ₂) i‖ ^ 2) =
          (∑ i : Fin 2, ‖ψ i‖ ^ 2) + (∑ i : Fin 2, ‖χ₂ i‖ ^ 2) - 2 * (star χ₂ ⬝ᵥ ψ).re := by
        simp only [Fin.sum_univ_two, Pi.sub_apply, hre, dotProduct, Pi.star_apply, Complex.add_re]
        ring
      _ = 2 * (1 - v) := by rw [hψ_unit, hχ₂, hip]; ring
  exact ⟨ψ,hψ_unit,hψ_proj,by linarith,by linarith⟩

def seaFactor (A W : Finset (Lattice d)) (T : LatticeL2 d →L[ℂ] LatticeL2 d)
    (f : Lattice d → Fin 2 → ℂ) : Matrix (↥A × Fin 2) ↥W ℂ :=
  Matrix.of fun i y => operatorKernel T i.1.val y.val * f y.val i.2

def sea (A : Finset (Lattice d)) (m : TorMom d.toNat → ℝ) (ξ : Fin 2 → ℂ) :
    Matrix (↥A × Fin 2) (↥A × Fin 2) ℂ :=
  Matrix.of fun i j =>
    (∫ p, (UnitAddTorus.mFourier (i.1.val-j.1.val) p : ℂ) * (m p : ℂ)) *
      rankOneProj ξ i.2 j.2

variable (A W : Finset (Lattice d)) (T : LatticeL2 d →L[ℂ] LatticeL2 d)
  (f g : Lattice d → Fin 2 → ℂ)

lemma seaFactor_sub :
    seaFactor A W T f - seaFactor A W T g = seaFactor A W T (f-g) := by
  ext i j
  simp [seaFactor,mul_sub]

lemma seaFactor_sq :
    matHSSq (seaFactor A W T f) =
      ∑ x ∈ A, ∑ y ∈ W, ‖operatorKernel T x y‖^2 * ∑ a, ‖f y a‖^2 := by
  simp only [matHSSq,seaFactor,Matrix.of_apply,norm_mul,mul_pow,Fintype.sum_prod_type]
  rw [← Finset.sum_coe_sort A]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,← Finset.sum_coe_sort W]
  exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

lemma seaFactor_gram (i j : ↥A × Fin 2) :
    (seaFactor A W T f * (seaFactor A W T f)ᴴ) i j =
      ∑ y ∈ W, operatorKernel T i.1.val y * star (operatorKernel T j.1.val y) *
        rankOneProj (f y) i.2 j.2 := by
  rw [Matrix.mul_apply,← Finset.sum_coe_sort W]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [seaFactor,Matrix.of_apply,Matrix.conjTranspose_apply,rankOneProj,star_mul']
  ring

lemma seaFactor_compress (hW : Ω ⊆ W)
    (he : ∀ y ∈ Ω, rankOneProj (f y) = rankOneProj (χ y))
    (hz : ∀ y ∉ Ω, f y = 0) :
    seaFactor A W T f * (seaFactor A W T f)ᴴ = compress A T (projMat Ω χ) := by
  ext i j
  rw [seaFactor_gram,← Finset.sum_subset hW (fun y _ hy => by simp [hz y hy,rankOneProj]),
    ← Finset.sum_coe_sort Ω]
  simp only [compress,kernelRows,Matrix.mul_apply,Matrix.conjTranspose_apply,
    projMat,Matrix.of_apply,Fintype.sum_prod_type,ite_mul,mul_ite,zero_mul,mul_zero,
    apply_ite star,star_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [he y.val y.property,Finset.sum_eq_single y]
  · simp only [↓reduceIte,Finset.sum_ite_eq',Finset.mem_univ]
    ring
  · intro z _ hne
    simp [hne]
  · simp

lemma seaFactor_limit (hm : Continuous m) (ξ : Fin 2 → ℂ) :
    Tendsto (fun W => seaFactor A W (realMultiplier d m) (fun _ => ξ) *
      (seaFactor A W (realMultiplier d m) (fun _ => ξ))ᴴ)
      atTop (𝓝 (sea A (fun p => m p ^ 2) ξ)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [seaFactor_gram,sea,Matrix.of_apply]
  exact (row_product hm i.1.val j.1.val).mul_right (rankOneProj ξ i.2 j.2)

end WeakExchange.Tails
