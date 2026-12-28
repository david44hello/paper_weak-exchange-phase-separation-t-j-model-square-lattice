-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Outside
public import WeakExchange.TruncatedPairMatrix
public import HubbardTexture.Body.OneBody
import Mathlib

/-! # Exact identification with the signed 3D one-hole form at coefficient 0.653 -/

@[expose] public section
noncomputable section
namespace WeakExchange.FixedShift
open Outside TruncatedPair HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open HubbardTexture (sq2 formA T3 torQ torQbar cbar Flipped bracket)
open scoped Matrix ComplexOrder BigOperators ComplexConjugate

variable {L l : ℕ} [NeZero L]

lemma project (χ v : Spinor) (hχ : ∑ i, ‖χ i‖ ^ 2 = 1) :
    sq2 (rankOneProj χ *ᵥ v) = ‖ip χ v‖ ^ 2 := by
  have he (i) : (rankOneProj χ *ᵥ v) i = χ i * ip χ v := by
    simp only [Matrix.mulVec,rankOneProj,Matrix.of_apply,dotProduct,ip,Pi.star_apply,
      Finset.mul_sum,mul_assoc]
  unfold sq2
  simp_rw [he,norm_mul,mul_pow]
  rw [← Finset.sum_mul,hχ,one_mul]

lemma bond_eq (W : Window) (hα : W.α = HubbardTexture.alpha0)
    (p : Pair .d3 L) (hp : p.Ω = Finset.univ) (x y : Sites .d3 L) (v : Spinor) :
    p.bondForm W x y v = (formA (p.χ x) v + formA (p.χ y) v) / 2 := by
  simp only [Pair.bondForm,Pair.line,Pair.siteP,hp,Finset.mem_univ,show Dim.d3 ≠ Dim.d2 by decide,
    false_and,↓reduceIte,hα,project _ v (p.unit x),project _ v (p.unit y)]
  unfold formA HubbardTexture.alpha0 HubbardTexture.theta0
  ring

variable {κ : Type} [Fintype κ]

def tensor (χ : Sites .d3 L → Spinor) (β : κ → Sites .d3 L → ℂ) :
    Matrix (Orb .d3 L) κ ℂ := Matrix.of fun p k => χ p.1 p.2 * β k p.1

lemma factor_shift (W : Window) (hα : W.α = HubbardTexture.alpha0)
    (p : Pair .d3 L) (hp : p.Ω = Finset.univ) (R : ℝ)
    (β : κ → Sites .d3 L → ℂ) (a : Fin 3) (s : ℕ) :
    factorShifted (tensor p.χ β) Finset.univ R (p.bondForm W) a s =
      R^2 * ∑ k, torQ p.χ (fun x i => p.χ x i * β k x) a s := by
  unfold factorShifted torQ
  simp only [Finset.mem_univ,↓reduceIte,bond_eq W hα p hp]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset κ))]
  simp_rw [← Finset.sum_div]
  unfold factorDelta tensor
  simp only [Matrix.of_apply]
  have hv (x y : Spinor) : x - y = (fun j => x j - y j) := rfl
  simp only [hv]
  ring!

lemma factor_average (W : Window) (hα : W.α = HubbardTexture.alpha0)
    (p : Pair .d3 L) (hp : p.Ω = Finset.univ) (R : ℝ) (β : κ → Sites .d3 L → ℂ) :
    factorQbar W R p (tensor p.χ β) Finset.univ =
      R^2 * ∑ k, torQbar W.n W.s p.χ (fun x i => p.χ x i * β k x) := by
  unfold torQbar factorQbar
  rw [Finset.sum_comm (s := (Finset.univ : Finset κ)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he := funext (factor_shift W hα p hp R β a)
  rw [he,TruncatedPair.scaleAvg_const_mul]
  exact congrArg (R^2 * ·) (HubbardTexture.scaleAvg_sum W.n W.s Finset.univ
    (fun k => torQ p.χ (fun x i => p.χ x i * β k x) a))

def beta (l : ℕ) (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ)
    (ω : Sites .d3 L → Label (Sites .d3 L)) (Y : Finset (Sites .d3 L)) (x : Sites .d3 L) : ℂ :=
  (ϕ x : ℂ) * normOneHoleAmp .d3 L l v g ω Y x

lemma measured_factor (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ)
    (hϕ : ∀ x, ϕ x ∈ Set.Icc (0:ℝ) 1) (ω : Sites .d3 L → Label (Sites .d3 L)) :
    let p := scalePair (rawPair .d3 L l v g ω) ϕ hϕ
    let F := tensor p.χ (beta l v g ϕ ω)
    p.Γ = F * Fᴴ := by
  intro p F
  ext a b
  have he : p.χ = labelSpinor .d3 L l v ω := rfl
  unfold F
  rw [he]
  unfold p
  rw [scalePair_Γ_apply,rawPair_Γ]
  simp only [rawDensityMatrix,Matrix.of_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply,tensor,beta,
    Finset.mul_sum,Finset.sum_mul,star_mul',RCLike.star_def,Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem qbar_eq (W : Window) (hα : W.α = HubbardTexture.alpha0)
    (R : ℝ) (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ)
    (hϕ : ∀ x, ϕ x ∈ Set.Icc (0:ℝ) 1) (ω : Sites .d3 L → Label (Sites .d3 L)) :
    (scalePair (rawPair .d3 L l v g ω) ϕ hϕ).qbar W R Finset.univ =
      R^2 * ∑ Y, torQbar W.n W.s (cbar l v ω)
        (fun x i => cbar l v ω x i * beta l v g ϕ ω Y x) := by
  have h := measured_factor (l := l) v g ϕ hϕ ω
  dsimp only at h
  rw [pair_qbar_eq_kernelQbar,h,← factorQbar_eq_kernelQbar]
  exact factor_average W hα _ rfl R _

end WeakExchange.FixedShift
