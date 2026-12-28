-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.LocalVacancies
import Mathlib

/-! # Uniform off-diagonal control below the Fermi energy

Reflect the profile, leaving the dispersion itself unchanged. The derivatives
needed for the commutator estimate then come from Lemma 4.2 on a bounded interval.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails

open HubbardCoexistence HubbardFerro HubbardSurface MeasureTheory
open scoped ContDiff ENNReal

variable {d : Dim} {b₀ b₁ δ M κ R μ : ℝ} {ϑ : ℝ → ℝ} {n s : ℕ}

lemma cut_between (hb : 0 < b₀) (hb' : b₀ < b₁) :
    ∃ ϑ, IsHighEnergyCutoff ϑ b₀ b₁ := by
  refine ⟨fun u => Real.smoothTransition ((u - b₀) / (b₁ - b₀)),hb,hb',?_,?_,?_,?_,?_⟩
  · exact Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const (b₁-b₀))
  · intro u
    exact Real.smoothTransition.nonneg _
  · intro u
    exact Real.smoothTransition.le_one _
  · intro u hu
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sub_nonneg.mpr hb'.le))
  · intro u hu
    exact Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.mpr hb')).mpr (by linarith))

lemma reflected_complement (hϑ : IsHighEnergyCutoff ϑ b₀ b₁) (hM : b₁ < M) :
    IsHighEnergyCutoff (fun u => 1 - ϑ (M-u)) (M-b₁) (M-b₀) where
  b₀_pos := sub_pos.mpr hM
  b₀_lt_b₁ := by linarith [hϑ.b₀_lt_b₁]
  smooth := contDiff_const.sub (hϑ.smooth.comp (contDiff_const.sub contDiff_id))
  nonneg u := sub_nonneg.mpr (hϑ.le_one _)
  le_one u := sub_le_self _ (hϑ.nonneg _)
  eq_zero_of_le u hu := sub_eq_zero.mpr (hϑ.eq_one_of_ge _ (by linarith)).symm
  eq_one_of_ge u hu := by rw [hϑ.eq_zero_of_le _ (by linarith),sub_zero]

def lowPhi (ϑ : ℝ → ℝ) (M κ u : ℝ) : ℝ := highEnergyPhi ϑ (M-κ) (M-u)

lemma lowPhi_smooth (hϑ : IsHighEnergyCutoff ϑ b₀ b₁) (hδ : 0 < δ)
    (hκ : M - κ ≤ b₀ - δ) : ContDiff ℝ ∞ (lowPhi ϑ M κ) :=
  (contDiff_highEnergyPhi hϑ hδ hκ).comp (contDiff_const.sub contDiff_id)

lemma lowPhi_bounds (hϑ : IsHighEnergyCutoff ϑ b₀ b₁) (hδ : 0 < δ) (hM : 0 < M)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℝ, 0 ≤ M-κ → M-κ ≤ b₀-δ →
      ∀ j ≤ k, ∀ u : ℝ, 0 ≤ u →
        |iteratedDeriv j (lowPhi ϑ M κ) u| ≤ C * (1+u) ^ (-(1/2:ℝ) - (j:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := highEnergyPhi_weighted_deriv_bounds hϑ hδ k
  refine ⟨C * (1+M) ^ ((1/2:ℝ) + (k:ℝ)), by positivity,?_⟩
  intro κ hκ hκ' j hj u hu
  rcases le_or_gt u M with h | h
  · have he : |iteratedDeriv j (lowPhi ϑ M κ) u| ≤ C := by
      unfold lowPhi
      simp only [iteratedDeriv_comp_const_sub, smul_eq_mul, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul]
      refine (hb _ hκ hκ' j hj (M-u) (by linarith)).trans ?_
      exact mul_le_of_le_one_right hC (Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j]))
    refine he.trans ?_
    rw [mul_assoc]
    apply le_mul_of_one_le_right hC
    have hp : (1 + u) ^ ((1/2:ℝ) + (j:ℝ)) ≤ (1 + M) ^ ((1/2:ℝ) + (k:ℝ)) := by
      exact (Real.rpow_le_rpow (by positivity) (by linarith : 1 + u ≤ 1 + M)
        (by positivity : 0 ≤ (1/2:ℝ) + (j:ℝ))).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by gcongr))
    rw [show -(1/2:ℝ) - (j:ℝ) = -((1/2:ℝ) + (j:ℝ)) by ring,
      Real.rpow_neg (by positivity), ← div_eq_mul_inv, one_le_div (by positivity)]
    exact hp
  · have he : Set.EqOn (lowPhi ϑ M κ) (fun _ => (0:ℝ)) (Set.Ioi M) := by
      intro v hv
      exact highEnergyPhi_eq_zero_of_le hϑ _ (by
        have : M < v := hv
        linarith [hϑ.b₀_pos])
    rw [he.iteratedDeriv_of_isOpen isOpen_Ioi j h,
      show iteratedDeriv j (fun _ : ℝ => (0:ℝ)) u = 0 by cases j <;> simp,abs_zero]
    positivity

/-- Uniform restricted inverse for the lower spectral window. -/
theorem lowPhi_tail (d : Dim) (hϑ : IsHighEnergyCutoff ϑ b₀ b₁)
    (hδ : 0 < δ) (hM : 0 < M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n s : ℕ) (R κ : ℝ), 1 ≤ n → 1 ≤ s → 0 < R → (2:ℝ)^n * s ≤ R →
        0 ≤ M-κ → M-κ ≤ b₀-δ → TailBound R C (thetaOp d R n s (lowPhi ϑ M κ)) := by
  let N := 2*d.toNat + 2
  let k := N + 2*d.toNat
  obtain ⟨Cg,hCg,hb⟩ := lowPhi_bounds hϑ hδ hM k
  let B := (2:ℝ) ^ (k^2) * Cg
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨(3:ℝ)^d.toNat * 4^k * (1 + Real.sqrt d.toReal)^N * B,by positivity,?_⟩
  intro n s R κ hn hs hR hscale hκ hκ' A A'
  obtain ⟨hsm,_,hmeas,_,hbdd,_⟩ :=
    profile_multiscale_symbol_regularity d hR hn hs hscale (lowPhi_smooth hϑ hδ hκ')
      k hCg (hb _ hκ hκ')
  exact scalarFourierMultiplier_offDiag_decay hR N _ hB hmeas
    (fun a t => (hsm a t).of_le
      (WithTop.coe_le_coe.mpr (le_top : ((k:ℕ) : ℕ∞) ≤ ⊤))) hbdd A A'

lemma lowPhi_mul_sqrt (hϑ : IsHighEnergyCutoff ϑ b₀ b₁)
    (hκ : M - R ^ 2 * μ ≤ b₀) (t : HubbardTexture.TorMom d.toNat) :
    lowPhi ϑ M (R^2 * μ) (rescaledDispersion d R n s t) *
        Real.sqrt (R ^ 2 * negPartE d n s μ t) =
      ϑ (M - rescaledDispersion d R n s t) := by
  unfold lowPhi
  rw [highEnergyPhi_eq_mul_of_gt]
  by_cases h0 : ϑ (M - rescaledDispersion d R n s t) = 0
  · simp [h0]
  have hgt : b₀ < M - rescaledDispersion d R n s t :=
    lt_of_not_ge fun h => h0 (hϑ.eq_zero_of_le _ h)
  have hd : 0 < R^2 * μ - rescaledDispersion d R n s t := by linarith
  have he : R^2 * negPartE d n s μ t = R^2 * μ - rescaledDispersion d R n s t := by
    unfold negPartE rescaledDispersion
    rw [mul_max_of_nonneg _ _ (sq_nonneg R),mul_zero,mul_sub]
    exact max_eq_right hd.le
  rw [show M - rescaledDispersion d R n s t - (M - R^2*μ) =
      R^2*μ - rescaledDispersion d R n s t by ring,
    he, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hd]
  norm_num

lemma lowPhi_comp (d : Dim) (n s : ℕ) (hϑ : IsHighEnergyCutoff ϑ b₀ b₁)
    (hδ : 0 < δ) (hκ : M - R^2*μ ≤ b₀ - δ) :
    (thetaOp d R n s (lowPhi ϑ M (R^2*μ))).comp (negPartSqrtOp d R μ n s) =
      thetaOp d R n s (fun u => ϑ (M-u)) := by
  have hm : MemLp (fun t : HubbardTexture.TorMom d.toNat =>
      (lowPhi ϑ M (R^2*μ) (rescaledDispersion d R n s t) : ℂ)) ∞ (TorusHaar d) :=
    memLp_top_torus_of_continuous (Complex.continuous_ofReal.comp
      ((lowPhi_smooth hϑ hδ hκ).continuous.comp (continuous_rescaledDispersion d R n s)))
  have hc : Continuous (negPartE d n s μ) :=
    continuous_const.max (continuous_const.sub (continuous_multiW d n s))
  have hn : MemLp (fun t : HubbardTexture.TorMom d.toNat =>
      (Real.sqrt (R^2 * negPartE d n s μ t) : ℂ)) ∞ (TorusHaar d) :=
    memLp_top_torus_of_continuous
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.mul hc)))
  unfold thetaOp negPartSqrtOp
  rw [scalarFourierMultiplier_comp d hm hn]
  congr 1
  funext t
  rw [← Complex.ofReal_mul, lowPhi_mul_sqrt hϑ (by linarith) t]

end WeakExchange.Tails
