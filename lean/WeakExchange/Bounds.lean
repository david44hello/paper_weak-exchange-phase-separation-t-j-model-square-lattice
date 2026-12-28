-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Finite
public import WeakExchange.Rounding
public import HubbardSurface.Sec1Joint
import Mathlib

/-!
# Leading bounds with the volume limit taken first

For the upper bound choose numbers of holes strictly below the finite
cutoff even when their limiting density is the cutoff itself. This removes
the surface contribution without introducing an error in the coefficient.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface

def costExp (d : Dim) : ℝ := 2 / (d.toReal + 2)
def densExp (d : Dim) : ℝ := d.toReal / (d.toReal + 2)

lemma cost_pos (d : Dim) : 0 < costExp d := by
  unfold costExp; have := Sec1.dim_toReal_pos d; positivity

lemma dens_pos (d : Dim) : 0 < densExp d := by
  unfold densExp; have := Sec1.dim_toReal_pos d; positivity

lemma cost_add_dens (d : Dim) : costExp d + densExp d = 1 := by
  unfold costExp densExp
  have := Sec1.dim_toReal_pos d
  rw [← add_div, add_comm (2:ℝ), div_self (by positivity)]

lemma scale_product (d : Dim) {J : ℝ} (hJ : 0 < J) :
    J ^ costExp d * J ^ densExp d = J := by
  rw [← Real.rpow_add hJ, cost_add_dens, Real.rpow_one]

lemma length_sq (d : Dim) {J : ℝ} (hJ : 0 < J) :
    polaronR d (4 / J) ^ 2 = (J ^ costExp d)⁻¹ := by
  unfold polaronR
  rw [exchange_of_inverse, ← Real.rpow_mul_natCast hJ.le, ← Real.rpow_neg hJ.le]
  congr 1
  unfold costExp
  push_cast
  ring

lemma length_vol (d : Dim) {J : ℝ} (hJ : 0 < J) :
    polaronR d (4 / J) ^ (-d.toReal) = J ^ densExp d := by
  unfold polaronR
  rw [exchange_of_inverse, ← Real.rpow_mul hJ.le]
  congr 1
  unfold densExp
  ring

/-- Increasing the exchange can increase the excess energy by at most
a times the change in exchange. The two volume limits are explicit. -/
theorem compare_exchange {d : Dim} {J K : ℝ} (hJ : 0 < J) (hJK : J ≤ K)
    (tj : HasEnergyLimit d J) (tk : HasEnergyLimit d K)
    {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    energy d K δ ≤ energy d J δ + (K - J) * exchangeDensity d.toNat := by
  have ha := (section_1_1_exchange_density d).1
  refine le_of_tendsto_of_tendsto (limit_rounded tk hδ)
    ((limit_rounded tj hδ).add (ha.const_mul (K - J))) (Eventually.of_forall fun n => ?_)
  have hcmp := finite_compare d (side n) (side_size n) _ (rounded_le d hδ n) hJ hJK
  simp only [torusSites, Nat.cast_pow] at hcmp
  exact hcmp

/-- Bounds on both sides of the volume limit, valid for each fixed
tolerance at all sufficiently small positive J. -/
def VolumeBounds (d : Dim) (J ζ : ℝ) : Prop :=
  (∀ δ ∈ Set.Icc (0:ℝ) 1, (kappaConst d - ζ) * δ ≤ (J ^ costExp d)⁻¹ * energy d J δ) ∧
  (∀ δ ∈ Set.Icc (0:ℝ) (rhoStarConst d * J ^ densExp d),
    (J ^ costExp d)⁻¹ * energy d J δ ≤ kappaConst d * δ)

theorem volume_bounds (d : Dim) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ J : ℝ in 𝓝[>] 0, HasEnergyLimit d J → VolumeBounds d J ζ := by
  obtain ⟨c, C, hc, _, hb⟩ := Sec5Main.theorem_1_1_proved d
  obtain ⟨U, B, hU, _, hfin⟩ := hb ζ hζ
  have small (x : ℝ) (hx : 0 < x) : ∀ᶠ J : ℝ in 𝓝[>] 0, J < x :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)
  filter_upwards [self_mem_nhdsWithin, small (4 / U) (by positivity),
    small 1 zero_lt_one] with J hJ hJU hJ₁
  change 0 < J at hJ
  have hu : U ≤ 4 / J := by
    rw [le_div_iff₀ hJ, mul_comm]
    exact ((lt_div_iff₀ hU).mp hJU).le
  have h4 : 4 ≤ 4 / J := by
    rw [le_div_iff₀ hJ]
    exact mul_le_of_le_one_right (by norm_num) (le_of_lt hJ₁)
  intro ht
  rw [VolumeBounds, ← length_sq d hJ, ← length_vol d hJ]
  constructor
  · intro δ hδ
    refine le_of_tendsto_of_tendsto ((density_rounded d hδ.1).const_mul (kappaConst d - ζ))
      ((limit_rounded ht hδ).const_mul _) ?_
    have hs : Tendsto (fun n => (side n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp side_top
    filter_upwards [hs.eventually_ge_atTop (B * polaronR d (4 / J))] with n hn
    let h := rounded d δ n
    change (kappaConst d - ζ) * holeDensity d (side n) h ≤
      polaronR d (4 / J) ^ 2 * finiteEnergy d J (side n) h
    by_cases hz : h = 0
    · simp [hz, holeDensity]
    have hlo := (hfin _ (4 / J) (side_size n) hu hn).1 h (by omega) (rounded_le d hδ n)
      (torusY d (side n) (4 / J) h) (Or.inr rfl)
    rw [holeDensity, finiteEnergy_eq, ← mul_div_assoc, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [sub_mul]
    have hnneg : 0 ≤ c * (h : ℝ) ^ (1 - 1 / d.toReal) := by positivity
    linarith
  · intro δ hδ
    obtain ⟨L, h, hL, hh, hp, hd⟩ :=
      Sec1.corollary_1_2_densities d (4 / J) h4 δ hδ.1 hδ.2
    have hδ₁ := hδ.2.trans (Sec1.density_cutoff_le_one d _ h4)
    have ht' := ht δ ⟨hδ.1, hδ₁⟩ L h (fun n => ⟨(hp n).1, (hp n).2.2.1⟩) hL hd
    have hpow : Tendsto (fun n => (h n : ℝ) ^ (-(1 / d.toReal))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by have := Sec1.dim_toReal_pos d; positivity)).comp
        (tendsto_natCast_atTop_atTop.comp hh)
    have hright := ((hpow.const_mul C).const_add (kappaConst d)).mul hd
    rw [mul_zero, add_zero] at hright
    refine le_of_tendsto_of_tendsto (ht'.const_mul _) hright ?_
    have hs : Tendsto (fun n => (L n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hL
    filter_upwards [hs.eventually_ge_atTop (B * polaronR d (4 / J))] with n hn
    obtain ⟨hsz, hpos, _, hcut⟩ := hp n
    let _ : NeZero (L n) := ⟨by have := hsz.1; omega⟩
    have hup := ((hfin _ (4 / J) hsz hu hn).2 (h n) hpos hcut).2
    have hp' : 0 < (h n : ℝ) := by exact_mod_cast hpos
    rw [finiteEnergy_eq, holeDensity, ← mul_div_assoc, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [sub_eq_add_neg, Real.rpow_add hp', Real.rpow_one] at hup
    linarith

end WeakExchange
