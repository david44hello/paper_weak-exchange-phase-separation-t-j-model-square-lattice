-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Prop61FrameShiftCrude
import Mathlib

/-!
# The near-surface energy does not see a global sign (`SquareTJ.Prop61FrameSign`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open MeasureTheory WeakExchange WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.GlueCov2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open scoped BigOperators ComplexConjugate

local instance instDecidableEqSitesFrameSign {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L]

lemma norm_sign {s : ℝ} (hs : s * s = 1) : ‖(s : ℂ)‖ ^ 2 = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]; exact hs

lemma holeVec_real_smul (s : ℝ) (f : Wave .d2 L) (X : Finset (Sites .d2 L)) :
    holeVec (waveToComplex (fun η => s * f η)) X =
      fun σ => (s : ℂ) * holeVec (waveToComplex f) X σ := by
  funext σ
  unfold holeVec waveToComplex
  split_ifs
  · push_cast; ring
  · rw [mul_zero]

lemma sqn_sign {s : ℝ} (hs : s * s = 1) (f : Wave .d2 L) (X : Finset (Sites .d2 L)) :
    sqn (holeVec (waveToComplex (fun η => s * f η)) X) = sqn (holeVec (waveToComplex f) X) := by
  rw [holeVec_real_smul]
  unfold sqn
  exact Finset.sum_congr rfl fun σ _ => by rw [norm_mul, mul_pow, norm_sign hs, one_mul]

section General
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma partAmpl_mul (c : Sites .d2 L → ι) (ext : Finset ι) (X : Finset (Sites .d2 L))
    (ω : Wall.ExtLabel (Sites .d2 L) ext) (s : ℂ) (Ψ : Cfg (Sites .d2 L) → ℂ)
    (τ : Cfg (Sites .d2 L)) :
    Wall.partAmpl c ext X ω (fun σ => s * Ψ σ) τ = s * Wall.partAmpl c ext X ω Ψ τ := by
  unfold Wall.partAmpl Wall.partialInner
  split_ifs
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs
    · ring
    · rw [mul_zero]
  · rw [mul_zero]

lemma shAmp_real_smul (c : Sites .d2 L → ι) (ext : Finset ι) (s : ℝ) (f : Wave .d2 L)
    (ω : Wall.ExtLabel (Sites .d2 L) ext) (Y : Finset (Sites .d2 L)) (x : Sites .d2 L)
    (τ : Cfg (Sites .d2 L)) :
    shAmp c ext (fun η => s * f η) ω Y x τ = (s : ℂ) * shAmp c ext f ω Y x τ := by
  unfold shAmp
  split_ifs
  · simp
  · rw [holeVec_real_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, partAmpl_mul]
    ring

variable (E : Region .d2 L) (S : Sites .d2 L → Sites .d2 L → ℝ) (b : Sites .d2 L → ℝ)
  (B : Finset (Sites .d2 L × Sites .d2 L)) (c : Sites .d2 L → ι) (ext : Finset ι)

lemma gradInt_sign {s : ℝ} (hs : s * s = 1) (f : Wave .d2 L) (Y : Finset (Sites .d2 L))
    (ω : Wall.ExtLabel (Sites .d2 L) ext) :
    gradInt E S b B c ext (fun η => s * f η) Y ω = gradInt E S b B c ext f Y ω := by
  unfold gradInt
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun e _ => ?_
  have h : (fun x => shAmp c ext (fun η => s * f η) ω Y x τ) =
      fun x => (s : ℂ) • shAmp c ext f ω Y x τ :=
    funext fun x => shAmp_real_smul c ext s f ω Y x τ
  rw [h, directionG_smul, directionG_smul, ← smul_sub, norm_smul, mul_pow, norm_sign hs, one_mul]

lemma hopInt_sign {s : ℝ} (hs : s * s = 1) (f : Wave .d2 L) (Y : Finset (Sites .d2 L))
    (e : Sites .d2 L × Sites .d2 L) (ω : Wall.ExtLabel (Sites .d2 L) ext) :
    hopInt E S b c ext (fun η => s * f η) Y e ω = hopInt E S b c ext f Y e ω := by
  unfold hopInt
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h : (fun x => shAmp c ext (fun η => s * f η) ω Y x τ) =
      fun x => (s : ℂ) • shAmp c ext f ω Y x τ :=
    funext fun x => shAmp_real_smul c ext s f ω Y x τ
  have h2 : ∀ v : Spinor, Wall.tensorSpinAt e.1 v (shAmp c ext (fun η => s * f η) ω Y e.1) τ =
      (s : ℂ) • Wall.tensorSpinAt e.1 v (shAmp c ext f ω Y e.1) τ := fun v => by
    unfold Wall.tensorSpinAt
    rw [shAmp_real_smul, smul_eq_mul]; ring
  rw [h, directionT_smul, h2, ← smul_sub, norm_smul, mul_pow, norm_sign hs, one_mul]

end General

/-- The near-surface energy is the same for a wave and its negative. -/
theorem crudeQ2D_sign {p l : ℕ} [NeZero p] (ς ζ R : ℝ) (kc : ℕ) (P : PartDraw .d2 L p l)
    (I Y : Region .d2 L) {s : ℝ} (hs : s * s = 1) (f : Wave .d2 L) :
    crudeQ2D ς ζ R kc P I Y (fun η => s * f η) = crudeQ2D ς ζ R kc P I Y f := by
  have h1 : crudeQ2D_i ς ζ R kc P I Y (fun η => s * f η) = crudeQ2D_i ς ζ R kc P I Y f :=
    Finset.sum_congr rfl fun X _ => integral_congr_ae (Filter.Eventually.of_forall fun ω =>
      gradInt_sign Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ) (wideRadius2D ς ζ R I)
        (Crude.nearSurfaceBonds .d2 L I Y (4 * ζ * R)) (partCellOf P) (partExtCells P I) hs f X ω)
  have h2 : crudeQ2D_ii ς ζ R kc P I Y (fun η => s * f η) = crudeQ2D_ii ς ζ R kc P I Y f := by
    unfold crudeQ2D_ii
    refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun e _ => ?_
    refine if_congr Iff.rfl ?_ (if_congr Iff.rfl (sqn_sign hs f _)
      (if_congr Iff.rfl (sqn_sign hs f _) rfl))
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
      hopInt_sign Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ) (wideRadius2D ς ζ R I)
        (partCellOf P) (partExtCells P I) hs f X e ω)
  have h3 : crudeQ2D_iii ζ R I Y (fun η => s * f η) = crudeQ2D_iii ζ R I Y f := by
    unfold crudeQ2D_iii occupation
    refine congrArg (· / R ^ 2) (Finset.sum_congr rfl fun η _ => ?_)
    rw [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs, sq s, hs, one_mul]
  unfold crudeQ2D
  rw [h1, h2, h3]

end SquareTJ.Prop61Frame
