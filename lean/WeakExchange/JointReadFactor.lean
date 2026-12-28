-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointReadPair
import Mathlib

/-! # The unsmoothed and smoothed columns of the measured exterior state -/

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
local instance instDecidableEqSitesJRFactor {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

namespace Side
variable (s : Side W τ P ι κ)


abbrev Column (W : Region d L) (κ : Type) := TJConf ↥W × κ × Finset ↥Wᶜ

def raw (ω : ReadSpace W τ P ι) : Matrix (Orb d L) (Column W κ) ℂ :=
  Matrix.of fun i t => s.χ ω i.1 i.2 *
    extendAmp Wᶜ (fun z => annihilate z (s.f ω t.2.1 t.1) t.2.2) i.1

lemma mass_off (ω : ReadSpace W τ P ι) (i j : Orb d L) (h : ¬(i.1 ∈ Wᶜ ∧ j.1 ∈ Wᶜ)) :
    (s.mass ω : ℂ) * (s.pair ω).Γ i j = 0 := by
  have he := congrArg (fun A : Kernel d L => A i j)
    (holeWeight_smul_pauliPair_Γ (stdSign _) Wᶜ (s.χ ω) (s.χ_unit ω) (s.embedded ω))
  simpa only [pair,weight_embedded,Matrix.smul_apply,smul_eq_mul,unnormHoleGamma,Matrix.of_apply,
    ite_eq_right h] using he

theorem raw_gram (ω : ReadSpace W τ P ι) :
    s.raw ω * (s.raw ω)ᴴ = (s.mass ω : ℂ) • (s.pair ω).Γ := by
  ext ⟨x,a⟩ ⟨y,b⟩
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases h : x ∈ Wᶜ ∧ y ∈ Wᶜ
  · rw [s.mass_pair ω ⟨x,h.1⟩ ⟨y,h.2⟩ a b]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,raw,Matrix.of_apply,extendAmp,
      dite_eq_left h.1,dite_eq_left h.2, Fintype.sum_prod_type,PiLp.inner_apply,
      RCLike.inner_apply, RCLike.star_def, map_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ζ _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun Y _ => ?_
    ring
  · rw [s.mass_off ω _ _ h,Matrix.mul_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    rcases not_and_or.mp h with hx|hy
    · simp only [raw,Matrix.of_apply,extendAmp,dite_eq_right hx,mul_zero,zero_mul]
    · simp only [raw,Matrix.of_apply,Matrix.conjTranspose_apply,extendAmp,dite_eq_right hy,mul_zero,star_zero]

def matrixField (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (x : Sites d L) :=
  textureMatrix textureCutoff
    (whitneyS d L ς kc Wᶜ (fun z => blochVec (s.χ ω z)) x)

omit [Fintype ι] [DecidableEq ι] in
lemma matrixField_eq (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (x : Sites d L) :
    s.matrixField ς kc ω x = siteTextureMat textureCutoff Wᶜ (whitneyKernel d L ς kc Wᶜ)
      (labelSpinor Wᶜ s.cell ω.2) x :=
  conjugate_projection_whitney (textureCutoff_eq_zero (by norm_num)) Wᶜ ς kc _ x

def filtered (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) :=
  smoothedFactor d ς kc Wᶜ (s.matrixField ς kc ω) (s.raw ω)

def normalized (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) :=
  smoothedFactor d ς kc Wᶜ (s.matrixField ς kc ω) (s.pair ω).F

theorem filtered_column (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι)
    (φ : Sites d L → ℝ) (x : Sites d L) (i : Fin 2) (t : Column W κ) :
    (scalarSiteDiag d L φ * s.filtered ς kc ω) (x,i) t =
      weightedG Wᶜ (whitneyKernel d L ς kc Wᶜ) (labelSpinor Wᶜ s.cell ω.2)
        φ (s.f ω t.2.1 t.1) t.2.2 x i := by
  rw [scalarSiteDiag, Matrix.diagonal_mul,filtered]
  have he := congrFun (smoothedFactor_spinor_eq ς kc Wᶜ (s.matrixField ς kc ω) (s.raw ω) x t) i
  change smoothedFactor d ς kc Wᶜ (s.matrixField ς kc ω) (s.raw ω) (x,i) t = _ at he
  rw [he,s.matrixField_eq,whitneyS_eq_sum_kernel]
  simp [weightedG,textureGM,textureG,matActSpinor,avgOp,Matrix.mulVec,dotProduct,
    embedConjSpinor,embedSpinor,raw,χ,Finset.sum_apply,Complex.real_smul,mul_add]

end Side
end WeakExchange.JointState
