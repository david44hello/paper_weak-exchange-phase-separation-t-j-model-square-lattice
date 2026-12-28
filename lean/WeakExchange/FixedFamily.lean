-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FixedBound
public import WeakExchange.SpinWalls
public import HubbardTexture.Body.Bracket
import all HubbardTexture.Body.Window
import all HubbardTexture.Body.Bracket
import Mathlib

/-! # The weighted family of one-hole amplitudes and its quadratic energy -/

@[expose] public section
noncomputable section
namespace WeakExchange.FixedShift
open Outside TruncatedPair HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open HubbardTexture (sq2 formA T3 torQ torQbar cbar Flipped bracket)
open scoped Matrix ComplexOrder BigOperators ComplexConjugate

variable {L l : ℕ} [NeZero L]

variable (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ)
  (ϕ : Sites .d3 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0:ℝ) 1)
  (ω : Sites .d3 L → Label (Sites .d3 L))

def family (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ)
    (Y : Region .d3 L) (x : Sites .d3 L) : Cfg (Sites .d3 L) → ℂ :=
  (ϕ x:ℂ) • amp (stdSign _).sgn (holeVec g) Y x

lemma family_valid (Y : Region .d3 L) : IsHoleFamily Y (family g ϕ Y) := by
  obtain ⟨h1,h2⟩ := Wall.isHoleFamily_amp_holeVec (d := .d3) (stdSign _) g Y
  refine ⟨fun x hx => ?_,fun x σ hσ => ?_⟩
  · simp [family,h1 x hx]
  · simp [family,h2 x σ hσ]

lemma family_at (Y : Region .d3 L) (x : Sites .d3 L) :
    amplAt l v Y (family g ϕ Y) ω x =
    (ϕ x:ℂ) * amp (stdSign _).sgn (labelAmp .d3 L l v g ω) Y x := by
  unfold labelAmp
  rw [← amplAt_eq_amp]
  simp only [family,amplAt,ampl,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma beta_denormalize (Y : Region .d3 L) (x : Sites .d3 L) :
    amplAt l v Y (family g ϕ Y) ω x =
      (Real.sqrt (spinLabelWeight .d3 L l v g ω) : ℂ) * beta l v g ϕ ω Y x := by
  rw [family_at]
  unfold beta normOneHoleAmp
  split_ifs with h
  · have hz (X : Region .d3 L) : labelAmp .d3 L l v g ω X = 0 := by
      have hle : ‖labelAmp .d3 L l v g ω X‖^2 ≤ spinLabelWeight .d3 L l v g ω :=
        Finset.single_le_sum (f := fun X => ‖labelAmp .d3 L l v g ω X‖^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
      rw [h] at hle
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (labelAmp .d3 L l v g ω X)])
    simp [amp,hz]
  · have hn : (Real.sqrt (spinLabelWeight .d3 L l v g ω) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (lt_of_le_of_ne
        (spinLabelWeight_nonneg ..) (Ne.symm h))).ne'
    push_cast
    field_simp

lemma family_flip (Y : Region .d3 L) (x : Sites .d3 L) (hx : Flipped l v ω x) :
    amplAt l v Y (family g ϕ Y) ω x = 0 := by
  rw [beta_denormalize,beta_flip v g ϕ ω Y x hx,mul_zero]

lemma family_mass :
    ∑ Y : Region .d3 L, ∑ x, ‖amplAt l v Y (family g ϕ Y) ω x‖ ^ 2 =
      spinLabelWeight .d3 L l v g ω * (scalePair (rawPair .d3 L l v g ω) ϕ hϕ).localTrace
        Finset.univ := by
  rw [← beta_mass]
  simp_rw [beta_denormalize,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (spinLabelWeight_nonneg (l := l) v g ω),Finset.mul_sum]

lemma family_energy (W : Window) (hα : W.α = HubbardTexture.alpha0) (R : ℝ) :
    spinLabelWeight .d3 L l v g ω *
      (scalePair (rawPair .d3 L l v g ω) ϕ hϕ).qbar W R Finset.univ =
      R^2 * ∑ Y : Region .d3 L, torQbar W.n W.s (cbar l v ω)
        (fun x i => cbar l v ω x i * amplAt l v Y (family g ϕ Y) ω x) := by
  rw [qbar_eq W hα,mul_left_comm,Finset.mul_sum]
  refine congrArg (R^2 * ·) (Finset.sum_congr rfl fun Y _ => ?_)
  let c := (Real.sqrt (spinLabelWeight .d3 L l v g ω) : ℂ)
  let F := fun x i => cbar l v ω x i * beta l v g ϕ ω Y x
  have he : (fun x i => cbar l v ω x i * amplAt l v Y (family g ϕ Y) ω x) =
      fun x => c • F x := by
    funext x i
    erw [beta_denormalize v g ϕ ω Y x]
    simp only [F,c,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,HubbardTexture.torQbar_smul W.n W.s W.blocks W.first]
  have hn : ‖c‖^2 = spinLabelWeight .d3 L l v g ω := by
    simp [c,Real.sq_sqrt (spinLabelWeight_nonneg (l := l) v g ω)]
  rw [hn]

end WeakExchange.FixedShift
