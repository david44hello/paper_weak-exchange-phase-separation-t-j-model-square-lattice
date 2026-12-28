-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.BandRows
import Mathlib

/-! # Local trace estimate for a smoothed low-frequency sea -/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails
open HubbardCoexistence HubbardFerro HubbardFerro.Holes MeasureTheory
open HubbardTexture (TorMom)
open scoped Matrix ENNReal

variable {d : Dim} {Ω : Finset (Lattice d)} {χ : Lattice d → Fin 2 → ℂ}
  {R μ M δ b₀ b₁ : ℝ} {n s : ℕ} {ϑ : ℝ → ℝ}

lemma realMultiplier_sub {f g : TorMom d.toNat → ℝ} (hf : Continuous f) (hg : Continuous g) :
    realMultiplier d (fun p => f p - g p) = realMultiplier d f - realMultiplier d g := by
  simp only [realMultiplier, Complex.ofReal_sub]
  exact scalarFourierMultiplier_sub d
    (memLp_top_torus_of_continuous (Complex.continuous_ofReal.comp hf))
    (memLp_top_torus_of_continuous (Complex.continuous_ofReal.comp hg))

lemma realMultiplier_one (d : Dim) :
    realMultiplier d (fun _ => 1) = ContinuousLinearMap.id ℂ (LatticeL2 d) := by
  simp only [realMultiplier,Complex.ofReal_one,scalarFourierMultiplier_one]

lemma sum_two_HS {ι τ : Type*} [Fintype ι] [Fintype τ] (A B : Matrix ι τ ℂ) :
    matHSSq (A+B) ≤ 2 * matHSSq A + 2 * matHSSq B := by
  simp only [matHSSq, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖A i j‖ - ‖B i j‖)]

def stripProfile (d : Dim) (R : ℝ) (n s : ℕ) (ϑ : ℝ → ℝ) (M : ℝ)
    (p : TorMom d.toNat) : ℝ :=
  1 - ϑ (M - rescaledDispersion d R n s p) - ϑ (rescaledDispersion d R n s p)

def tailCost (d : Dim) (C : ℝ) : ℝ := (C * 2 ^ (2*d.toNat+1)) ^ 2

/-- Deleting the particles above the lower cutoff costs the high part of
the defect and a strip of momenta around the Fermi surface. -/
lemma drop_outside {C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hϑ : IsHighEnergyCutoff ϑ b₀ b₁) (hδ : 0 < δ) (hκ : R^2*μ ≤ b₀-δ)
    (ht : TailBound R C (thetaPosInvSqrtOp d R μ n s ϑ)) (M : ℝ)
    {Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ}
    (hΓ : IsAdmissibleGamma Ω χ Γ) (hχ : ∀ x ∈ Ω, ∑ i, ‖χ x i‖ ^ 2 = 1)
    (A : Finset (Lattice d)) :
    let I := ContinuousLinearMap.id ℂ (LatticeL2 d)
    let L := thetaOp d R n s (fun u => ϑ (M-u))
    let e := Real.sqrt (2 * tailCost d C * weightedDefect R μ n s A Ω χ Γ +
      4 * (A.card:ℝ) * (∫ p, stripProfile d R n s ϑ M p ^ 2))
    matTraceNorm (compress A I Γ - compress A L Γ) ≤
      2 * Real.sqrt (latTrace A Γ) * e + e^2 := by
  intro I L e
  let B := posSemidefFactor hΓ.1
  have hb : B * Bᴴ = Γ := posSemidefFactor_mul_conjTranspose _
  have hg : IsAdmissibleGamma Ω χ (B * Bᴴ) := by rwa [hb]
  let H := thetaOp d R n s ϑ
  let m := stripProfile d R n s ϑ M
  have hc := continuous_rescaledDispersion d R n s
  have hl := hϑ.smooth.continuous.comp (continuous_const.sub hc : Continuous (fun p => M -
    rescaledDispersion d R n s p))
  have hh := hϑ.smooth.continuous.comp hc
  have hm : Continuous m := (continuous_const.sub hl).sub hh
  have he : realMultiplier d m = I-L-H := by
    have hc1 : Continuous (fun _ : TorMom d.toNat => (1:ℝ)) := continuous_const
    refine (realMultiplier_sub (d := d) (hc1.sub hl) hh).trans ?_
    have he' := realMultiplier_sub (d := d) hc1 hl
    rw [realMultiplier_one] at he'
    exact congrArg (fun T => T - H) he'
  have hhi : matHSSq (localFactor A H B) ≤ tailCost d C * weightedDefect R μ n s A Ω χ Γ := by
    have ht' := high_columns hR hC ht μ n s B hg A
    unfold H
    rw [localFactor_sq, ← thetaPosInvSqrtOp_comp_posPartSqrtOp d R μ n s hϑ hδ hκ]
    rw [hb] at ht'
    exact ht'
  have hlo := band_HS hm B hg hχ A
  have hf : localFactor A (I-L) B =
      localFactor A H B + localFactor A (realMultiplier d m) B := by
    rw [he,localFactor_sub A (I-L)]
    abel
  have hsz : matHS (localFactor A (I-L) B) ≤ e := by
    rw [hf,matHS]
    apply Real.sqrt_le_sqrt
    refine (sum_two_HS _ _).trans ?_
    unfold m at hlo
    linarith only [hhi,hlo]
  have ht := gram_loss (localFactor A I B) (localFactor A (I-L) B)
  rw [localFactor_sub,sub_sub_cancel,← compress_gram,← compress_gram,localFactor_id,hb] at ht
  rw [localFactor_sub] at hsz
  exact ht.trans (add_le_add (mul_le_mul_of_nonneg_left hsz (by positivity))
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsz _))

/-- Simultaneous upper and lower estimates in a fixed gap. Constants precede
all scale and state parameters. The second compression contains the actual
site-dependent projection field. -/
theorem spectral_comparison (d : Dim) (hϑ : IsHighEnergyCutoff ϑ b₀ b₁)
    (hδ : 0 < δ) (hM : 0 < M) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ (n s : ℕ) (R μ : ℝ), 1 ≤ n → 1 ≤ s → 0 < R → (2:ℝ)^n * s ≤ R →
    0 ≤ R^2*μ → R^2*μ ≤ b₀-δ → 0 ≤ M-R^2*μ → M-R^2*μ ≤ b₀-δ →
    ∀ (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
      (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
    IsAdmissibleGamma Ω χ Γ → (∀ x ∈ Ω, ∑ i, ‖χ x i‖ ^ 2 = 1) →
    ∀ A : Finset (Lattice d),
      let I := ContinuousLinearMap.id ℂ (LatticeL2 d)
      let L := thetaOp d R n s (fun u => ϑ (M-u))
      let D := weightedDefect R μ n s A Ω χ Γ
      let e := Real.sqrt (2*C₁*D + 4*(A.card:ℝ)*(∫ p, stripProfile d R n s ϑ M p ^ 2))
      matTraceNorm (compress A I Γ - compress A L (projMat Ω χ)) ≤
        2 * Real.sqrt (latTrace A Γ) * e + e^2 + C₂ * D := by
  obtain ⟨Cp,hp,hp'⟩ := lemma_4_2_part_a_general d hϑ hδ (2*d.toNat+2)
  obtain ⟨Cm,hm,hm'⟩ := lowPhi_tail d hϑ hδ hM
  refine ⟨tailCost d Cp,tailCost d Cm,sq_nonneg _,sq_nonneg _,?_⟩
  intro n s R μ hn hs hR hscale hk₀ hk hk₁ hk' Ω χ Γ hg hχ A I L D e
  have hu := drop_outside hR hp.le hϑ hδ hk
    (n := n) (s := s) (fun U V => (hp' n s R μ hn hs hR hscale hk₀ hk U V).1) M hg hχ A
  have hl := fill_low hR hm (hm' n s R (R^2*μ) hn hs hR hscale hk₁ hk') μ n s hg A
  dsimp only at hl
  rw [lowPhi_comp d n s hϑ hδ hk'] at hl
  rw [show compress A I Γ - compress A L (projMat Ω χ) =
    (compress A I Γ - compress A L Γ) - (compress A L (projMat Ω χ) - compress A L Γ) by abel]
  exact (WeakExchange.matTraceNorm_sub_le _ _).trans (add_le_add hu hl)

end WeakExchange.Tails
