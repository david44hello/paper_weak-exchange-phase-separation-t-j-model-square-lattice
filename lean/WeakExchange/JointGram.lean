-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointReadFactor
import Mathlib

/-! # The measured mass factor in the full-cell estimates -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory Whitney Reading
local instance instDecidableEqSitesJG {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

lemma weighted_gram_left {V α β : Type} [Fintype V] [Fintype α] [Fintype β]
    {F : Matrix V α ℂ} {G : Matrix V β ℂ} {c : ℝ}
    (h : F*Fᴴ = (c:ℂ) • (G*Gᴴ)) (D : Matrix V V ℂ) :
    (D * F) * (D * F)ᴴ = (c:ℂ) • ((D * G) * (D * G)ᴴ) := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,Matrix.mul_assoc,
    Matrix.mul_assoc D G, ← Matrix.mul_assoc F, ← Matrix.mul_assoc G,h,Matrix.smul_mul,Matrix.mul_smul]

namespace Side
variable (s : Side W τ P ι κ)

variable (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (Y : Region d L) (φ : Sites d L → ℝ)

theorem filtered_gram :
    let G := s.filtered ς kc ω
    let F := s.normalized ς kc ω
    G * Gᴴ = (s.mass ω : ℂ) • (F * Fᴴ) :=
  weighted_gram_left (weighted_gram_left (s.raw_gram ω) (whitneyMatrix d L ς kc Wᶜ))
    (spinBlockDiag d L (s.matrixField ς kc ω))

lemma mass_scale :
    smoothedMass d Y (scalarSiteDiag d L φ * s.filtered ς kc ω) =
      s.mass ω * smoothedMass d Y (scalarSiteDiag d L φ * s.normalized ς kc ω) := by
  rw [smoothedMass_modulated_eq,smoothedMass_modulated_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_left_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [s.filtered_gram ς kc ω,Matrix.smul_apply, smul_eq_mul,Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma energy_scale (hR : 0 ≤ R) :
    smoothedGradEnergy d R Y (scalarSiteDiag d L φ * s.filtered ς kc ω) =
      s.mass ω * smoothedGradEnergy d R Y (scalarSiteDiag d L φ * s.normalized ς kc ω) := by
  rw [smoothedGradEnergy_modulated_eq hR,smoothedGradEnergy_modulated_eq hR]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun i _ => ?_
  rw [weighted_gram_left (s.filtered_gram ς kc ω),Matrix.smul_apply,smul_eq_mul,Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

def measuredMass : ℝ :=
  ∑ x ∈ Y, ∑ ζ, ∑ i, ∑ T,
    sq2 (weightedG Wᶜ (whitneyKernel d L ς kc Wᶜ) (labelSpinor Wᶜ s.cell ω.2) φ (s.f ω i ζ) T x)

def measuredGrad (R : ℝ) : ℝ :=
  R^2 * ∑ a : Fin d.toNat, ∑ x ∈ Y,
    exteriorPair W (whitneyKernel d L ς kc Wᶜ) (labelSpinor Wᶜ s.cell ω.2) φ
      (s.f ω) x (x + Pi.single a 1)

theorem measuredMass_eq :
    s.measuredMass ς kc ω Y φ =
      s.mass ω * smoothedMass d Y (scalarSiteDiag d L φ * s.normalized ς kc ω) := by
  rw [← s.mass_scale ς kc ω Y φ,measuredMass,smoothedMass]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))]
  simp only [Fintype.sum_prod_type,filtered_column,sq2]

theorem measuredGrad_eq (hR : 0 ≤ R) :
    s.measuredGrad ς kc ω Y φ R =
      s.mass ω * smoothedGradEnergy d R Y (scalarSiteDiag d L φ * s.normalized ς kc ω) := by
  rw [← s.energy_scale ς kc ω Y φ hR,measuredGrad,smoothedGradEnergy]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_)
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))]
  simp only [Fintype.sum_prod_type,filtered_column,exteriorPair,sq2,Pi.sub_apply]

end Side
end WeakExchange.JointState
