-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Sec7Volume

/-!
# Choice of scales and retained ensembles

The lower threshold depends on both the density and the energy tolerance.
The window width increases slowly enough that even its boundary contribution
vanishes after the average over centers.
-/

@[expose] public section
noncomputable section

namespace HubbardSurface.Sec7

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface.Sec1
open HubbardTexture (TorMom)
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ComplexConjugate ENNReal


private lemma density_rescale_error (d : Dim) {R t f : ℝ} (hR : 0 < R) (ht : 1 ≤ t)
    (k : ℕ)
    (hf : |f - fermiDensity d (kappaConst d * R ^ (-2 : ℤ))| ≤
      1 / (((k + 2 : ℕ) : ℝ) * (2 * t + 4) ^ d.toNat) *
      fermiDensity d (kappaConst d * R ^ (-2 : ℤ))) :
    |R ^ d.toNat * f - rhoStarConst d| ≤ 1 / ((k + 1 : ℕ) : ℝ) * rhoStarConst d := by
  have hN : 0 < R ^ d.toNat := by positivity
  have he : R ^ d.toNat * fermiDensity d (kappaConst d * R ^ (-2 : ℤ)) = rhoStarConst d := by
    rw [scaled_fermiDensity d hR, mul_left_comm, mul_inv_cancel₀ hN.ne', mul_one]
  have hm := mul_le_mul_of_nonneg_left hf hN.le
  rw [← abs_of_pos hN, ← abs_mul, mul_sub, he, abs_of_pos hN, mul_left_comm, he] at hm
  refine hm.trans (mul_le_mul_of_nonneg_right ?_ (rhoStarConst_pos d).le)
  apply one_div_le_one_div_of_le (by positivity)
  exact le_trans (by exact_mod_cast (show k + 1 ≤ k + 2 by omega))
    (le_mul_of_one_le_right (Nat.cast_nonneg (k + 2)) (one_le_pow₀ (by linarith)))

private lemma slow_width_growth (d : Dim) {ε t : ℕ → ℝ}
    (he : ∀ n, 0 < ε n) (ht : ∀ n, 1 ≤ t n) (he0 : Tendsto ε atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, t n ^ (2 * d.toNat + 6) * ε n ^ (1 / 4 : ℝ) ≤ 1) :
    Tendsto (fun n => t n ^ (d.toNat + 2) * ε n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => ε n ^ (3 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa using he0.rpow_const (by right; norm_num : (0 : ℝ) ≠ 0 ∨ 0 ≤ (3 / 4 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => mul_nonneg (pow_nonneg (zero_le_one.trans (ht n)) _) (he n).le) ?_
  filter_upwards [hc] with n hn
  have ht' := pow_le_pow_right₀ (ht n) (show d.toNat + 2 ≤ 2 * d.toNat + 6 by omega)
  have h1 := (mul_le_mul_of_nonneg_right ht' (Real.rpow_nonneg (he n).le (1 / 4 : ℝ))).trans hn
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (he n).le (3 / 4 : ℝ))
  rw [mul_assoc, ← Real.rpow_add (he n), show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num,
    Real.rpow_one, one_mul] at h2
  exact h2

set_option maxHeartbeats 800000 in
/-- Near-minimal sequences have a retained decomposition with the required
uniform estimates even when their scaled densities tend to zero. -/
theorem select_retained (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ) (lem_7_1 : Lem71Inputs d) :
    ∃ R₀ : ℝ → ℝ → ℝ, (∀ ε c, 0 < R₀ ε c) ∧
      ∀ (L : ℕ → ℕ) [∀ n, NeZero (L n)]
        (_hL : ∀ n, IsEvenTorusSize (L n))
        (U : ℕ → ℝ) (_hU : ∀ n, 0 < U n)
        (h : ℕ → ℕ) (_hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
        (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
        (_hpos : ∀ n, (ρ n).IsPositive)
        (_htr : ∀ n, LinearMap.trace ℂ _ (ρ n) = 1)
        (_hsupp : ∀ n, LinearMap.range (ρ n) ≤ projectedSpace (Site d.toNat (L n)) ⊓
          electronSector (Site d.toNat (L n) × Fin 2) (torusSites d (L n) - h n))
        (ε c : ℕ → ℝ)
        (_hε_pos : ∀ n, 0 < ε n ∧ ε n < 1)
        (_hε_lim : Tendsto ε atTop (𝓝 0))
        (_hc : ∀ n, 0 < c n ∧ c n ≤ rhoStarConst d / 2)
        (_hR : ∀ n, R₀ (ε n) (c n) ≤ polaronR d (U n))
        (_hLR : ∀ n, R₀ (ε n) (c n) * polaronR d (U n) ≤ (L n : ℝ))
        (_hdens : ∀ n, |((h n : ℝ) * polaronR d (U n) ^ d.toReal) /
            (torusSites d (L n) : ℝ) - c n| ≤ ε n * c n)
        (_henergy : ∀ n, stateDopingY d (L n) (U n) (h n) (ρ n) ≤
            (kappaConst d + ε n) * (h n : ℝ) * polaronR d (U n) ^ (-2 : ℤ)),
        let R := fun n => polaronR d (U n)
        Tendsto R atTop atTop ∧ Tendsto (fun n => (L n : ℝ) / R n) atTop atTop ∧
          ∃ A : ∀ n, Retained d (L n) (R n) (h n),
            (∀ n, (A n).ρ = ρ n) ∧ (∀ n, (A n).ξ ≤ ε n) ∧ RegularSequence d ℓ A := by
  obtain ⟨c₁, C₂, C₃, Rbase, hc₁, hC₂, hC₃, hbase_pos, hbase⟩ :=
    prop72_exists_R0 d ℓ hℓ lem_7_1
  let R₀ (ε c : ℝ) := max (Rbase ε c) ε⁻¹
  refine ⟨R₀, fun ε c => lt_of_lt_of_le (hbase_pos ε c) (le_max_left _ _), ?_⟩
  intro L inst hL U hU h hh ρ hpos htr hsupp ε c hε hε_lim hc hR hLR hdens henergy
  let R (n : ℕ) := polaronR d (U n)
  have hRp (n) : 0 < R n := polaronR_pos d (hU n)
  have hinv : Tendsto (fun n => (ε n)⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ε hε_lim
        (Eventually.of_forall fun n => (hε n).1))
  have hRt : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_right (Rbase (ε n) (c n)) _).trans (hR n)) hinv
  have hLRt : Tendsto (fun n => (L n : ℝ) / R n) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) hinv
    exact (le_max_right (Rbase (ε n) (c n)) _).trans ((le_div_iff₀ (hRp n)).mpr (hLR n))
  refine ⟨hRt, hLRt, ?_⟩
  let k (n : ℕ) := prop72_k_of_eps d ℓ (ε n)
  let t (n : ℕ) := prop72_lprime_seq d ℓ (k n)
  have ht (n) : 1 ≤ t n := by
    have hwidth : 4 * (ℓ + 3) ≤ t n := prop72_lprime_seq_ge_base d ℓ (k n)
    linarith
  have hex (n : ℕ) : ∃ A : Retained d (L n) (R n) (h n),
      A.ρ = ρ n ∧ A.ξ ≤ ε n ∧ A.ε = ε n ∧ A.t = t n ∧ A.c₁ = c₁ ∧ A.C₂ = C₂ ∧ A.C₃ = C₃ ∧
      |A.scaledDensity - rhoStarConst d| ≤ 1 / ((k n + 1 : ℕ) : ℝ) * rhoStarConst d ∧
      A.tail ≤ 1 / ((k n + 1 : ℕ) : ℝ) := by
    have hden : (h n : ℝ) * R n ^ d.toReal / (torusSites d (L n) : ℝ) ≤ rhoStarConst d := by
      have hb := (abs_le.mp (hdens n)).2
      unfold R
      linarith only [hb, (hc n).2, mul_le_mul_of_nonneg_right (hε n).2.le (hc n).1.le]
    have hY := (henergy n).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add (le_refl (kappaConst d)) (hε n).2.le) (Nat.cast_nonneg _))
      (zpow_nonneg (hRp n).le _))
    have hR₁ := (le_max_left (Rbase (ε n) (c n)) (ε n)⁻¹).trans (hR n)
    have hLR₁ := (mul_le_mul_of_nonneg_right (le_max_left (Rbase (ε n) (c n)) (ε n)⁻¹)
      (hRp n).le).trans (hLR n)
    have hsc := hbase (ε n) (c n) (hε n).1 (hε n).2 (hc n).1 (hc n).2
    obtain ⟨n₀, ηscale, hn, _, hnear⟩ := hsc
    obtain ⟨h4, _, _, hbig, hμ, hctrl, s₀, M, w, ρs, Ωs, nW, center, side, η, mL, pw, χ,
      Γ, Bflip, σ, nCell, cellOf, dirs, hs, hscale1, hscale2, hw, hw1, hstate, hmix, _,
      hspin, hout, hexc, hcells⟩ := hnear (L n) (hL n) (U n) (hU n) hR₁ hLR₁
        (h n) (hh n).1 (hh n).2 hden (ρ n) (hpos n) (htr n) (hsupp n) hY
    obtain ⟨hdensity, htail, hlocal⟩ := hctrl s₀ hs hscale1 hscale2
    obtain ⟨hx, _, hN, hX, hO⟩ := step1_xi_and_retained_excess_le d (L n) (hU n) (h n)
      (hε n).1 (hε n).2 (hc n).1 (hc n).2 (hdens n) (henergy n) hexc hout
    have hr := hRp n
    have hbig' : (2 * t n + 4) * R n < (L n : ℝ) / 2 := by
      have hb : 4 * (2 * t n + 4) * R n ≤ (L n : ℝ) := (le_div_iff₀ hr).mp hbig
      linarith [mul_pos (by linarith [ht n] : 0 < 2 * t n + 4) hr]
    have hd : d.toReal = (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toReal, Dim.toNat]
    rw [hd, Real.rpow_natCast] at hN
    let A : Retained d (L n) (R n) (h n) :=
      ⟨ρ n, ε n, (1 - ε n) * ε n * c n, t n, n₀, s₀, c₁, C₂, C₃, M, w, ρs, Ωs, nW, center,
        side, η, mL, pw, χ, Γ, Bflip, σ, nCell, cellOf, dirs, le_trans (by norm_num) h4,
        (hh n).1, (hε n).1, hx, hN, ht n, hbig', hn, hs, hc₁, hC₂, hC₃, hμ, hlocal,
        hw, hw1, hstate, hmix, hspin, hO, hX, hcells⟩
    refine ⟨A, rfl, ?_, rfl, rfl, rfl, rfl, rfl,
      density_rescale_error d hr (ht n) (k n) hdensity, htail⟩
    change (1 - ε n) * ε n * c n ≤ ε n
    have hp := (hε n).1
    have hc1 : c n ≤ 1 := by linarith [(hc n).2, rhoStar_lt_one d]
    exact (mul_le_mul_of_nonneg_right (show (1 - ε n) * ε n ≤ ε n by nlinarith)
      (hc n).1.le).trans (mul_le_of_le_one_right hp.le hc1)
  choose A hρ hξ he htA hcA hC2 hC3 hf htail using hex
  obtain ⟨hk, hslow⟩ := prop72_k_of_eps_tendsto d ℓ hℓ hε hε_lim
  have hcut : Tendsto (fun n => 1 / ((k n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => Nat.le_succ (k n)) hk))
  refine ⟨A, hρ, hξ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [htA]
    exact prop72_lprime_seq_ge_base d ℓ (k n)
  · have hl := hcut.mul_const (rhoStarConst d)
    rw [zero_mul] at hl
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
        (fun _ => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact hf n))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcut
      (fun n => (A n).tail_nonneg) htail
  · simp_rw [he]; exact hε_lim
  · simp_rw [htA, he]
    exact slow_width_growth d (fun n => (hε n).1) ht hε_lim hslow
  · intro n
    rw [hcA, hcA, hC2, hC2, hC3, hC3]
    exact ⟨rfl, rfl, rfl⟩

end HubbardSurface.Sec7
