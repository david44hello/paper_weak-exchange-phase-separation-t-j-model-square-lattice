-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.AbsorbDist
public import WeakExchange.DyadicLeaf
public import WeakExchange.AbsorbRadii
public import WeakExchange.AbsorbHot
public import WeakExchange.AbsorbGain
public import WeakExchange.Assembly
public import WeakExchange.Bulk
import Mathlib

/-!
# Quantitative absorption and proof of Proposition 3.5 (Section 6)

Combines all four steps of Section 6 of the paper into the final `LeafFloor`, `LeafBound`,
`LeafLaw`, and `JointLaw` conclusions:
* **Unit conversion and scaling** (`polaronR_sq_mul_exchange`, `rescaled_slope_le_kappa_add_one`,
  `localGrand_torusGrand_diff_le`, `leafFloor_of_rescaled_unit`, `leafFloor_of_normalized`):
  connects `localGrand d R (R² m) Finset.univ f` to `R² · torusGrand d L J m h f` up to the
  explicit finite-torus undoped background error `(4 d / L) V ‖f‖²`, bounds the rescaled supporting
  slope `R² m ≤ κ_d + 1`, converts `c_* b^((d-1)/d) s₁^(d-1) / R²` to `2 · gain d J b c_* q`, and
  lifts `LeafFloor` homogeneously from normalized states (`nsq f = 1`) to all `f : Wave d L`.
* **Step 1 (`step1_random_collar`, Equation (6.3))**: averages Equation (4.9), Proposition 5.1,
  Proposition 4.6, Proposition 5.2, and Equation (6.2) over `radiusLaw M hM` (`10 ≤ r ≤ M - 10`).
* **Steps 2 & 3 (`absorb_deterministic_rescaled`, `absorb_deterministic_unit_leafFloor`,
  `section6_leafFloor`)**: combines Step 1 (`step1_random_collar`), Step 2 (`step2_gain`), and
  Step 3 (`mean_collarBoundary_mul_nsq_le` + `mean_collarBoundary_charge_absorb`) into an explicit
  deterministic finite-torus theorem concluding `LeafFloor`.
* **Step 4 (`step4_b_sublinear`, `Section45Package`, `leafLaw_of_section45`,
  `jointLaw_of_read_and_section45`)**: executes the numerical parameter choices in the exact order
  `b, w, η, M, s₁ ∈ [s₀, S], δ, R, L` using `b ≪ b^((d-1)/d)` to prove `LeafLaw .d3`
  (Proposition 3.5) and `JointLaw .d3`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace Absorb

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

/-! ### Part 1: Unit conversion (`localGrand` vs `torusGrand`), slope bound, and `LeafFloor` scaling -/

section UnitConversion

/-- Exact scaling relation `R² · J = R⁻ᵈ` for `R = polaronR d (4 / J)` (`J > 0`). -/
lemma polaronR_sq_mul_exchange (d : Dim) {J : ℝ} (hJ : 0 < J) :
    polaronR d (4 / J) ^ 2 * J = (polaronR d (4 / J) ^ d.toNat)⁻¹ := by
  have hR_pos : 0 < polaronR d (4 / J) := polaronR_pos d (by positivity)
  have hsq := length_sq d hJ
  have hvol := length_vol d hJ
  have hprod := scale_product d hJ
  have hd : d.toReal = (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toReal, Dim.toNat]
  have hrpow : polaronR d (4 / J) ^ (-d.toReal) = (polaronR d (4 / J) ^ d.toNat)⁻¹ := by
    rw [hd, Real.rpow_neg hR_pos.le, Real.rpow_natCast]
  have hc_pos : 0 < J ^ costExp d := Real.rpow_pos_of_pos hJ _
  calc polaronR d (4 / J) ^ 2 * J
      = (J ^ costExp d)⁻¹ * (J ^ costExp d * J ^ densExp d) := by rw [hsq, hprod]
    _ = J ^ densExp d := inv_mul_cancel_left₀ hc_pos.ne' _
    _ = polaronR d (4 / J) ^ (-d.toReal) := hvol.symm
    _ = (polaronR d (4 / J) ^ d.toNat)⁻¹ := hrpow

/-- From Equation (2.4) (`Pressure.support_bounds`), any supporting slope `m` at
`cutoff d J (8 * b)` (`0 < b < 1 / 8`) satisfies `polaronR d (4 / J) ^ 2 * m ≤ kappaConst d + 1`
for all sufficiently large `polaronR d (4 / J)`. -/
lemma rescaled_slope_le_kappa_add_one (d : Dim) {b : ℝ} (hb0 : 0 < b) (hb8 : b < 1 / 8) :
    ∃ R_slope : ℝ, 1 ≤ R_slope ∧
      ∀ {J m : ℝ}, 0 < J → R_slope ≤ polaronR d (4 / J) →
      Supports (energy d J) (cutoff d J (8 * b)) m →
        polaronR d (4 / J) ^ 2 * m ≤ kappaConst d + 1 := by
  have hν0 : 0 < 8 * b := by linarith
  have hν1 : 8 * b < 1 := by linarith
  have hev : ∀ᶠ J : ℝ in 𝓝[>] 0, VolumeBounds d J (8 * b) ∧ J < 1 := by
    filter_upwards [volume_bounds d hν0,
      eventually_mem_nhdsWithin.mono fun J hJ => (thermodynamic d hJ).1,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with J hvb hth hJ1
    exact ⟨hvb hth, hJ1⟩
  obtain ⟨τ, hτ, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
  let τ₁ : ℝ := min τ 1
  have hτ₁_pos : 0 < τ₁ := lt_min hτ zero_lt_one
  have hτc_pos : 0 < τ₁ ^ costExp d := Real.rpow_pos_of_pos hτ₁_pos _
  let R_slope : ℝ := max 1 (Real.sqrt ((τ₁ ^ costExp d)⁻¹))
  refine ⟨R_slope, le_max_left _ _, ?_⟩
  intro J m hJ hR hm
  have hR_sqrt : Real.sqrt ((τ₁ ^ costExp d)⁻¹) ≤ polaronR d (4 / J) :=
    (le_max_right _ _).trans hR
  have hsq : (τ₁ ^ costExp d)⁻¹ ≤ (J ^ costExp d)⁻¹ := by
    calc (τ₁ ^ costExp d)⁻¹
        = (Real.sqrt ((τ₁ ^ costExp d)⁻¹)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ polaronR d (4 / J) ^ 2 := pow_le_pow_left₀ (by positivity) hR_sqrt 2
      _ = (J ^ costExp d)⁻¹ := length_sq d hJ
  have hJc_pos : 0 < J ^ costExp d := Real.rpow_pos_of_pos hJ _
  have hpow_le : J ^ costExp d ≤ τ₁ ^ costExp d :=
    (inv_le_inv₀ hτc_pos hJc_pos).mp hsq
  have hJ_le_τ₁ : J ≤ τ₁ := by
    by_contra hgt
    have hlt : τ₁ < J := lt_of_not_ge hgt
    exact not_lt_of_ge hpow_le (Real.rpow_lt_rpow hτ₁_pos.le hlt (cost_pos d))
  obtain ⟨hvb, hJ1⟩ := hsub ⟨hJ, hJ_le_τ₁.trans (min_le_left _ _)⟩
  have hcut : rhoStarConst d * J ^ densExp d ≤ 1 := by
    have h1 : J ^ densExp d ≤ 1 := Real.rpow_le_one hJ.le hJ1.le (dens_pos d).le
    have h2 : rhoStarConst d ≤ 1 := (Sec1.rhoStar_lt_one d).le
    nlinarith [Sec1.rhoStarConst_pos d]
  have hsb := (support_bounds hJ hν0 hν1 hν0 hcut hvb hm).2
  rw [← length_sq d hJ, div_self hν0.ne'] at hsb
  exact hsb

/-- Exact comparison between `localGrand d R (R² m) Finset.univ f` and `R² · torusGrand d L J m h f`
on an even torus (`4 ≤ L`, `Even L`) in fixed hole sector `h`: they differ only by the finite-torus
undoped background density error, bounded by `(4 d / L) · vol d R Finset.univ · nsq f`. -/
theorem localGrand_torusGrand_diff_le (d : Dim) {L h : ℕ} [NeZero L]
    (hL : IsEvenTorusSize L) {J : ℝ} (hJ : 0 < J) (m : ℝ)
    {f : Wave d L} (hf : sector d L h f) :
    let R := polaronR d (4 / J)
    |localGrand d R (R ^ 2 * m) Finset.univ f - R ^ 2 * torusGrand d L J m h f| ≤
      ((4 * d.toNat : ℝ) / L) * vol d R (Finset.univ : Region d L) * nsq f := by
  intro R
  have hL4 : 4 ≤ L := hL.1
  have hdim : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
  have hsos := kinetic_sos (stdSign (Sites d L)) (torusGraph d.toNat L) f
  have hdeg : ∑ η, (∑ x ∈ holes η,
      ((Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y).card : ℝ)) * ‖f η‖ ^ 2 =
      2 * d.toReal * h * nsq f := by
    have heach : ∀ η, (∑ x ∈ holes η,
        ((Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y).card : ℝ)) * ‖f η‖ ^ 2 =
        (2 * d.toReal * h) * ‖f η‖ ^ 2 := by
      intro η
      by_cases h0 : (holes η).card = h
      · simp_rw [torus_degree d.toNat L (by omega)]
        rw [Finset.sum_const, h0, nsmul_eq_mul, ← hdim]
        push_cast
        ring
      · rw [hf η h0]; simp
    simp_rw [heach, ← Finset.mul_sum]
    rfl
  have hqf_split : qf (tjMat (stdSign (Sites d L)) (torusGraph d.toNat L) J) f =
      qf (tjHopMat (stdSign (Sites d L)) (torusGraph d.toNat L)) f -
        J * qf (exchangeMat (torusGraph d.toNat L)) f := by
    rw [← qf_mul_mat, ← qf_sub_mat]; rfl
  have hRJ : R ^ 2 * J = (R ^ d.toNat)⁻¹ := polaronR_sq_mul_exchange d hJ
  have hkin := kinetic_univ d f
  have hsing := singlets_univ d f
  have hocc := occupation_univ (d := d) hf
  have hcard_univ : ((Finset.univ : Region d L).card : ℝ) = (L : ℝ) ^ d.toNat := by
    rw [Finset.card_univ, card_site]
    simp
  have hdiff_eq :
      localGrand d R (R ^ 2 * m) Finset.univ f - R ^ 2 * torusGrand d L J m h f =
        R ^ 2 * (L : ℝ) ^ d.toNat * nsq f *
          (torusF d L (4 / J) 0 / (L : ℝ) ^ d.toNat + J * exchangeDensity d.toNat) := by
    unfold localGrand torusGrand grand
    rw [hqf_split, hkin, ← hsos, hdeg, hsing, hocc, hcard_univ]
    have hL_pow_ne : (L : ℝ) ^ d.toNat ≠ 0 := by positivity
    have hsing_eq : qf (exchangeMat (torusGraph d.toNat L)) f / R ^ d.toNat =
        R ^ 2 * J * qf (exchangeMat (torusGraph d.toNat L)) f := by
      rw [hRJ, div_eq_inv_mul]
    have hex_eq : exchangeDensity d.toNat * (L : ℝ) ^ d.toNat / R ^ d.toNat =
        R ^ 2 * (L : ℝ) ^ d.toNat * (J * exchangeDensity d.toNat) := by
      calc exchangeDensity d.toNat * (L : ℝ) ^ d.toNat / R ^ d.toNat
          = (R ^ d.toNat)⁻¹ * (exchangeDensity d.toNat * (L : ℝ) ^ d.toNat) := by
              rw [div_eq_inv_mul]
        _ = (R ^ 2 * J) * (exchangeDensity d.toNat * (L : ℝ) ^ d.toNat) := by rw [← hRJ]
        _ = R ^ 2 * (L : ℝ) ^ d.toNat * (J * exchangeDensity d.toNat) := by ring
    have htor_eq : R ^ 2 * (L : ℝ) ^ d.toNat * (torusF d L (4 / J) 0 / (L : ℝ) ^ d.toNat) =
        R ^ 2 * torusF d L (4 / J) 0 := by
      field_simp [hL_pow_ne]
    rw [hsing_eq, hex_eq]
    linear_combination -nsq f * htor_eq
  rw [hdiff_eq, abs_mul]
  have hfac_nn : 0 ≤ R ^ 2 * (L : ℝ) ^ d.toNat * nsq f :=
    mul_nonneg (mul_nonneg (sq_nonneg R) (by positivity)) (nsq_nonneg f)
  rw [abs_of_nonneg hfac_nn]
  have hraw := raw_zero_bound d hJ hL
  rw [rawF, dite_eq_right (NeZero.ne L)] at hraw
  have hm := mul_le_mul_of_nonneg_left hraw hfac_nn
  refine hm.trans (le_of_eq ?_)
  unfold backgroundCost vol
  rw [hcard_univ]
  calc R ^ 2 * (L : ℝ) ^ d.toNat * nsq f * (J * (4 * (d.toNat : ℝ)) / (L : ℝ))
      = (R ^ 2 * J) * ((4 * (d.toNat : ℝ) / (L : ℝ)) * (L : ℝ) ^ d.toNat * nsq f) := by ring
    _ = (R ^ d.toNat)⁻¹ * ((4 * (d.toNat : ℝ) / (L : ℝ)) * (L : ℝ) ^ d.toNat * nsq f) := by
          rw [hRJ]
    _ = (4 * (d.toNat : ℝ) / (L : ℝ)) * ((L : ℝ) ^ d.toNat / R ^ d.toNat) * nsq f := by
          rw [div_eq_mul_inv]; ring

/-- Converts a rescaled lower bound on `localGrand d R (R² m) Finset.univ f` for a unit-norm state
`f` into `LeafFloor d L h q J (8 * b) m (gain d J b c_star q) η_leaf D u f`. -/
lemma leafFloor_of_rescaled_unit {d : Dim} {L h q : ℕ} [NeZero L]
    (hL : IsEvenTorusSize L) {J b m c_star η_leaf ξ_res : ℝ}
    (hJ : 0 < J) (D : Grid d L q) (u : Sites d L → Kind)
    {f : Wave d L} (hf : sector d L h f) (hnsq : nsq f = 1)
    (hres :
      let R := polaronR d (4 / J);
      let p := pressure (energy d J) (cutoff d J (8 * b)) m;
      -(R ^ 2 * p) * ((torusSites d L : ℝ) - Grid.nonfull d L q u) +
        c_star * b ^ ((d.toReal - 1) / d.toReal) * width d J q ^ (d.toNat - 1) *
          D.payment J u f -
        ξ_res * vol d R (Finset.univ : Region d L) ≤
      localGrand d R (R ^ 2 * m) Finset.univ f)
    (hη : J * (ξ_res + (4 * d.toNat : ℝ) / L) ≤ η_leaf) :
    LeafFloor d L h q J (8 * b) m (gain d J b c_star q) η_leaf D u f := by
  set R := polaronR d (4 / J)
  have hR_pos : 0 < R := polaronR_pos d (by positivity)
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR_pos
  have hRJ : R ^ 2 * J = (R ^ d.toNat)⁻¹ := polaronR_sq_mul_exchange d hJ
  have hdiff := (abs_le.mp (localGrand_torusGrand_diff_le d hL hJ m hf)).2
  rw [hnsq, mul_one] at hdiff
  have hcard_univ : ((Finset.univ : Region d L).card : ℝ) = (torusSites d L : ℝ) := by
    rw [Finset.card_univ, card_site]; rfl
  have hvol_eq : vol d R (Finset.univ : Region d L) =
      R ^ 2 * J * (torusSites d L : ℝ) := by
    unfold vol
    rw [hcard_univ, div_eq_inv_mul, ← hRJ]
  have hcomb :
      -(R ^ 2 * pressure (energy d J) (cutoff d J (8 * b)) m) *
          ((torusSites d L : ℝ) - Grid.nonfull d L q u) +
        c_star * b ^ ((d.toReal - 1) / d.toReal) * width d J q ^ (d.toNat - 1) *
          D.payment J u f -
        (ξ_res + (4 * d.toNat : ℝ) / L) * (R ^ 2 * J * (torusSites d L : ℝ)) ≤
      R ^ 2 * torusGrand d L J m h f := by
    have hr := hres
    dsimp only [R] at hr hdiff
    rw [hvol_eq] at hr hdiff
    linarith only [hr, hdiff]
  have hgain_eq :
      c_star * b ^ ((d.toReal - 1) / d.toReal) * width d J q ^ (d.toNat - 1) =
        R ^ 2 * (2 * gain d J b c_star q) := by
    have hR_ne : polaronR d (4 / J) ≠ 0 := hR_pos.ne'
    unfold gain
    dsimp only [R]
    field_simp [hR_ne]
  have herr_le :
      (ξ_res + (4 * d.toNat : ℝ) / L) * (R ^ 2 * J * (torusSites d L : ℝ)) ≤
        R ^ 2 * (η_leaf * (torusSites d L : ℝ)) := by
    have hN_nn : 0 ≤ (torusSites d L : ℝ) := Nat.cast_nonneg _
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hη hR2_pos.le) hN_nn
    have hid1 : (ξ_res + (4 * d.toNat : ℝ) / L) * (R ^ 2 * J * (torusSites d L : ℝ)) =
        R ^ 2 * (J * (ξ_res + (4 * d.toNat : ℝ) / L)) * (torusSites d L : ℝ) := by ring
    have hid2 : R ^ 2 * η_leaf * (torusSites d L : ℝ) =
        R ^ 2 * (η_leaf * (torusSites d L : ℝ)) := by ring
    linarith only [hm, hid1, hid2]
  rw [hgain_eq] at hcomb
  have hmul :
      R ^ 2 * ((-pressure (energy d J) (cutoff d J (8 * b)) m *
          ((torusSites d L : ℝ) - Grid.nonfull d L q u) -
          η_leaf * (torusSites d L : ℝ)) * 1 +
        2 * gain d J b c_star q * D.payment J u f) ≤
      R ^ 2 * torusGrand d L J m h f := by
    have hexp : R ^ 2 * ((-pressure (energy d J) (cutoff d J (8 * b)) m *
          ((torusSites d L : ℝ) - Grid.nonfull d L q u) -
          η_leaf * (torusSites d L : ℝ)) * 1 +
        2 * gain d J b c_star q * D.payment J u f) =
      -(R ^ 2 * pressure (energy d J) (cutoff d J (8 * b)) m) *
          ((torusSites d L : ℝ) - Grid.nonfull d L q u) +
        R ^ 2 * (2 * gain d J b c_star q) * D.payment J u f -
        R ^ 2 * (η_leaf * (torusSites d L : ℝ)) := by ring
    rw [hexp]
    linarith only [hcomb, herr_le]
  unfold LeafFloor
  rw [hnsq]
  exact le_of_mul_le_mul_left hmul hR2_pos

/-- Homogeneous scaling lifting `LeafFloor` from normalized states (`nsq g = 1`) to arbitrary
vectors `f : Wave d L`. -/
theorem leafFloor_of_normalized {d : Dim} {L h q M : ℕ} [NeZero L]
    {J ν m c η : ℝ} (D : Grid d L q) (u : Sites d L → Kind)
    (hunit : ∀ g : Wave d L, sector d L h g → D.allowed J (ν / 8) M u g →
      nsq g = 1 → LeafFloor d L h q J ν m c η D u g)
    {f : Wave d L} (hf_sec : sector d L h f) (hf_adm : D.allowed J (ν / 8) M u f) :
    LeafFloor d L h q J ν m c η D u f := by
  rcases (nsq_nonneg f).eq_or_lt with h0 | hpos
  · have hf_zero : ∀ ξ, f ξ = 0 := by
      intro ξ
      have hle : ‖f ξ‖ ^ 2 ≤ nsq f :=
        Finset.single_le_sum (f := fun η => ‖f η‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ ξ)
      rw [← h0] at hle
      have hn0 : ‖f ξ‖ = 0 := by nlinarith [norm_nonneg (f ξ)]
      exact norm_eq_zero.mp hn0
    have hf_eq0 : f = 0 := funext hf_zero
    subst hf_eq0
    unfold LeafFloor torusGrand grand Grid.payment nsq qf
    simp
  · let α : ℝ := (Real.sqrt (nsq f))⁻¹
    have hsqrt_pos : 0 < Real.sqrt (nsq f) := Real.sqrt_pos.mpr hpos
    have hα_sq : α ^ 2 * nsq f = 1 := by
      dsimp only [α]
      rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    let g : Wave d L := α • f
    have hg_sec : sector d L h g := by
      intro ξ hξ
      dsimp only [g, Pi.smul_apply, smul_eq_mul]
      rw [hf_sec ξ hξ, mul_zero]
    have hg_adm : D.allowed J (ν / 8) M u g := by
      refine ⟨fun ξ hξ a ha => hf_adm.1 ξ (fun h0 => hξ ?_) a ha, hf_adm.2⟩
      dsimp only [g, Pi.smul_apply, smul_eq_mul]
      rw [h0, mul_zero]
    have hg_nsq : nsq g = 1 := by
      have hsc : nsq g = α ^ 2 * nsq f := by
        unfold nsq
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        dsimp only [g, Pi.smul_apply, smul_eq_mul]
        rw [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [hsc, hα_sq]
    have hlf_g := hunit g hg_sec hg_adm hg_nsq
    unfold LeafFloor at hlf_g ⊢
    dsimp only at hlf_g ⊢
    rw [hg_nsq, mul_one] at hlf_g
    have hpay_g : D.payment J u g = α ^ 2 * D.payment J u f := by
      unfold Grid.payment
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      dsimp only [g, Pi.smul_apply, smul_eq_mul]
      rw [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc]
    have hgrand_g : torusGrand d L J m h g = α ^ 2 * torusGrand d L J m h f := by
      unfold torusGrand grand qf
      rw [hg_nsq]
      have hqf_sc :
          (∑ s, ∑ t, tjMat (stdSign (Site d.toNat L)) (torusGraph d.toNat L) J s t *
              inner ℝ (g s) (g t)) =
          α ^ 2 * ∑ s, ∑ t, tjMat (stdSign (Site d.toNat L)) (torusGraph d.toNat L) J s t *
              inner ℝ (f s) (f t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [g, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]
        ring
      rw [hqf_sc]
      linear_combination -(2 * d.toReal * (h : ℝ) - torusF d L (4 / J) 0 - m * (h : ℝ)) * hα_sq
    rw [hpay_g, hgrand_g] at hlf_g
    have hm := mul_le_mul_of_nonneg_left hlf_g hpos.le
    have hcancel : nsq f * α ^ 2 = 1 := by linarith only [hα_sq]
    have hid_l : nsq f * ((-pressure (energy d J) (cutoff d J ν) m *
          ((torusSites d L : ℝ) - Grid.nonfull d L q u) -
        η * (torusSites d L : ℝ)) + 2 * c * (α ^ 2 * D.payment J u f)) =
      (-pressure (energy d J) (cutoff d J ν) m *
          ((torusSites d L : ℝ) - Grid.nonfull d L q u) -
        η * (torusSites d L : ℝ)) * nsq f +
      2 * c * D.payment J u f := by
      calc nsq f * ((-pressure (energy d J) (cutoff d J ν) m *
              ((torusSites d L : ℝ) - Grid.nonfull d L q u) -
            η * (torusSites d L : ℝ)) + 2 * c * (α ^ 2 * D.payment J u f))
          = (-pressure (energy d J) (cutoff d J ν) m *
              ((torusSites d L : ℝ) - Grid.nonfull d L q u) -
            η * (torusSites d L : ℝ)) * nsq f +
            2 * c * ((nsq f * α ^ 2) * D.payment J u f) := by ring
        _ = _ := by rw [hcancel, one_mul]
    have hid_r : nsq f * (α ^ 2 * torusGrand d L J m h f) = torusGrand d L J m h f := by
      calc nsq f * (α ^ 2 * torusGrand d L J m h f)
          = (nsq f * α ^ 2) * torusGrand d L J m h f := by ring
        _ = torusGrand d L J m h f := by rw [hcancel, one_mul]
    linarith only [hm, hid_l, hid_r]

end UnitConversion

/-! ### Part 2: Step 1 Random-Collar Expectation (Equation (6.3)) -/

section Step1RandomCollar

variable {d : Dim} {L q : ℕ} [NeZero L]

private lemma pair_q_nonneg (p : Pair d L) (W : Window) (R : ℝ) (Y : Region d L) :
    0 ≤ p.q W R Y := by
  unfold Pair.q
  refine Finset.sum_nonneg fun dir _ => ?_
  unfold HubbardFerro.scaleAvg
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => ?_)
  unfold Pair.shifted
  refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => ?_)
  dsimp only
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

/-- Surface-gradient cube-weight bound: since every cube in `∂𝒪_r` is `.full` (`u Q = .full`),
any subset `S_φ ⊆ ∂𝒪_r` satisfies `cubeWeight D J f S_φ ≤ 4 · #∂𝒪_r · nsq f` (`b ≤ 1`). -/
lemma cubeWeight_subset_collarBoundary_le (D : Grid d L q)
    {J b : ℝ} (hJ : 0 < J) (hb1 : b ≤ 1) {M r : ℕ} (hr10 : 10 ≤ r) (hrM : r + 10 ≤ M)
    {u : Sites d L → Kind} {f : Wave d L} (hf : D.allowed J b M u f)
    {S_φ : Finset (Sites d L)}
    (hS : S_φ ⊆ collarBoundary d q (outerRegion d L q u r)) :
    cubeWeight D J f S_φ ≤
      4 * ((collarBoundary d q (outerRegion d L q u r)).card : ℝ) * nsq f := by
  have hmono := cubeWeight_mono D hJ f hS
  refine hmono.trans ?_
  set B_r := collarBoundary d q (outerRegion d L q u r)
  have heach : ∀ a ∈ B_r,
      nsq f + ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) ≤ 4 * nsq f := by
    intro a ha
    have hua : u a = .full :=
      full_near_collarBoundary D hr10 hrM hf ha (mem_neighborhood_self q 2 a)
    have hac : a ∈ corners d L q :=
      (Finset.mem_filter.mp (collarBoundary_subset_collar D.positive D.divides u
        (by omega : 4 ≤ r) ha)).1
    have hocc_le : ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) ≤ 3 * nsq f := by
      unfold nsq
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ξ _ => ?_
      by_cases h0 : f ξ = 0
      · simp [h0]
      · have hfit := hf.1 ξ h0 a hac
        rw [hua] at hfit
        have h3 : D.occ J a (holes ξ) ≤ 3 := hfit.2.trans (by linarith only [hb1])
        have hm := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖f ξ‖)
        linarith only [hm]
    linarith only [hocc_le]
  calc
    cubeWeight D J f B_r
      ≤ ∑ _a ∈ B_r, (4 * nsq f) := Finset.sum_le_sum heach
    _ = 4 * (B_r.card : ℝ) * nsq f := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Per-radius collar package encoding the exact Section 4.4 and Section 5 finite inequalities
on `𝒪_r = outerRegion d L q u r` for a unit-norm leaf state `f`.
The two collar bounds each receive half the combined constant `Cw` and may both use
the full paired charge, including the high-kinetic state contribution. -/
structure RadiusCollarInput {ι_σ : Type} [Fintype ι_σ]
    (D : Grid d L q) (W : Window)
    {R w : ℝ} (K : ι_σ → Cells d L R w)
    (J b m p_site μ η A C₁ C₂ Cw C_red1 C_red2 δ ε_star ξ_glue ξ_red ξ_one : ℝ)
    (M r : ℕ)
    (u : Sites d L → Kind) (f : Wave d L) (β : Sites d L → ℝ)
    (π_σ : Law ι_σ) (p_trunc : ι_σ → Pair d L)
    (π_I : Law (Region d L)) (p_rep : ι_σ → Region d L → Pair d L) : Prop where
  surface_law : SurfaceLaw d R w A q (outerRegion d L q u r) π_I
  interior_loc : ∀ I, 0 < π_I.weight I →
    I ⊆ thicken d (2 * (q : ℝ)) (outerRegion d L q u r)
  prop_glue :
    let O_r := outerRegion d L q u r;
    let B_r := collarBoundary d q O_r;
    let s₁ := (q : ℝ) / R;
    -(R ^ 2 * R ^ d.toNat * p_site) * vol d R O_r -
      C₁ * (1 / w + b) * s₁ ^ (d.toNat - 1) * ((B_r.card : ℝ) * nsq f) -
      (Cw / 2 / s₁) * (∑ Q ∈ B_r, pairedCharge d W K η C₂ q π_σ p_trunc β f Q) -
      ξ_glue * vol d R (Finset.univ : Region d L) ≤
    π_I.mean (fun I => localGrand d R (R ^ 2 * m) I f)
  prop_reduction :
    ∃ (S_φ S_ψ : Finset (Sites d L)),
      S_φ ⊆ collarBoundary d q (outerRegion d L q u r) ∧
      S_ψ ⊆ hotZone d L q M R C₂ u f r ∧
      let Ur := hotCore d L q M R C₂ u f r
      let ψ_r := psiHot q Ur
      let ψt_r := psiTildeHot q Ur
      let hψ_r : ∀ x, ψ_r x ∈ Set.Icc (0 : ℝ) 1 := fun x => psiHot_mem_Icc q Ur x
      let s₁ := (q : ℝ) / R
      π_I.mean (fun I => π_σ.mean (fun σ =>
          (1 - δ) * (scalePair (p_trunc σ) ψ_r hψ_r).excess W R μ Iᶜ +
          (δ / 4) * (scalePair (p_trunc σ) ψ_r hψ_r).q W R Iᶜ)) +
        weightedKinetic d R ψt_r f -
        (R ^ 2 * m) * weightedOccupation ψt_r f -
        C_red1 * δ * s₁ ^ d.toNat * cubeWeight D J f (active d L q M u) -
        C_red2 * s₁ ^ (d.toNat - 2) * cubeWeight D J f S_φ -
        C_red2 * s₁ ^ (d.toNat - 2) * cubeWeight D J f S_ψ -
        ξ_red * vol d R (Finset.univ : Region d L) ≤
      π_I.mean (fun I => exteriorGrand d R (R ^ 2 * m) Iᶜ f)
  prop_one_preserves :
    ∀ σ, 0 < π_σ.weight σ → ∀ I, 0 < π_I.weight I →
      Pair.preserves R
        (scalePair (p_trunc σ) (psiHot q (hotCore d L q M R C₂ u f r))
          (fun x => psiHot_mem_Icc q _ x))
        (p_rep σ I) Iᶜ
  prop_one_excess :
    let O_r := outerRegion d L q u r
    let B_r := collarBoundary d q O_r
    let Ur := hotCore d L q M R C₂ u f r
    let ψ_r := psiHot q Ur
    let hψ_r : ∀ x, ψ_r x ∈ Set.Icc (0 : ℝ) 1 := fun x => psiHot_mem_Icc q Ur x
    let s₁ := (q : ℝ) / R
    π_I.mean (fun I => π_σ.mean (fun σ => (p_rep σ I).excess W R μ Finset.univ)) ≤
      π_I.mean (fun I => π_σ.mean (fun σ =>
        (scalePair (p_trunc σ) ψ_r hψ_r).excess W R μ Iᶜ +
        ε_star * (scalePair (p_trunc σ) ψ_r hψ_r).q W R Iᶜ)) +
      C₁ * (1 / w + b) * s₁ ^ (d.toNat - 1) * ((B_r.card : ℝ) * nsq f) +
      (Cw / 2 / s₁) * (∑ Q ∈ B_r, pairedCharge d W K η C₂ q π_σ p_trunc β f Q) +
      ξ_one * vol d R (Finset.univ : Region d L)

/-- **Step 1 of Section 6 (Equation (6.3), `step1_random_collar`)**:
Averaging Equation (4.9), Proposition 5.1, Proposition 4.6, Proposition 5.2, and the hot-cube
excess inequality `(6.2)` over `r ~ radiusLaw M hM` (`20 ≤ M`) produces the exact random-collar
lower bound `(6.3)` on `localGrand d R (R² m) Finset.univ f`. -/
theorem step1_random_collar {ι_σ : Type} [Fintype ι_σ]
    (D : Grid d L q) (W : Window)
    {R w : ℝ} (K : ι_σ → Cells d L R w)
    {J b m p_site μ η A C₁ C₂ Cw C_red1 C_red2 c_hot δ ε_star ξ_glue ξ_red ξ_one : ℝ}
    {M : ℕ} (hM : 20 ≤ M)
    (hJ : 0 < J) (hR_eq : R = polaronR d (4 / J))
    (hR : 0 < R) (hw : 0 < w) (hA : 0 ≤ A)
    (hb_pos : 0 < b) (hb1 : b ≤ 1) (hp_nn : 0 ≤ p_site)
    (hC₁ : 0 ≤ C₁) (hCw : 0 ≤ Cw) (hCred2 : 0 ≤ C_red2)
    (hδ_nn : 0 ≤ δ) (hδ_le1 : δ ≤ 1) (hε_star : (1 - δ) * ε_star ≤ δ / 4)
    (hξ_one : 0 ≤ ξ_one)
    (hs₁_ge1 : 1 ≤ width d J q)
    {u : Sites d L → Kind} {f : Wave d L}
    (hf : D.allowed J b M u f)
    {β : Sites d L → ℝ} {π_σ : Law ι_σ} {p_trunc : ι_σ → Pair d L}
    (hβ : ∀ a, 0 ≤ β a)
    {π_I : Radii M → Law (Region d L)}
    {p_rep : Radii M → ι_σ → Region d L → Pair d L}
    (hcol : ∀ r : Radii M,
      RadiusCollarInput D W K J b m p_site μ η A C₁ C₂ Cw C_red1 C_red2 δ ε_star
        ξ_glue ξ_red ξ_one M r.1 u f β π_σ p_trunc (π_I r) (p_rep r))
    (hhot : ∀ r : Radii M, ∀ S_ψ : Finset (Sites d L),
      S_ψ ⊆ hotZone d L q M R C₂ u f r.1 →
      let Ur := hotCore d L q M R C₂ u f r.1
      c_hot * ∑ Q ∈ hotCubesAt d L q M R C₂ u f r.1, cubeKinetic d R q f Q ≤
        weightedKinetic d R (psiTildeHot q Ur) f -
          (R ^ 2 * m) * weightedOccupation (psiTildeHot q Ur) f -
          C_red2 * width d J q ^ (d.toNat - 2) * cubeWeight D J f S_ψ) :
    let s₁ := width d J q;
    let π_r := radiusLaw M hM;
    let B_r := fun r : Radii M => collarBoundary d q (outerRegion d L q u r.1);
    -(R ^ 2 * p_site) * ((torusSites d L : ℝ) - Grid.nonfull d L q u) +
      π_r.mean (fun r =>
        (1 - δ) * (π_I r).mean (fun I => π_σ.mean (fun σ =>
          (p_rep r σ I).excess W R μ Finset.univ)) +
        c_hot * ∑ Q ∈ hotCubesAt d L q M R C₂ u f r.1, cubeKinetic d R q f Q) -
      (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + d.toReal * A / R) *
        s₁ ^ (d.toNat - 1) * π_r.mean (fun r => ((B_r r).card : ℝ) * nsq f) -
      π_r.mean (fun r => (Cw / s₁) *
        ∑ Q ∈ B_r r, pairedCharge d W K η C₂ q π_σ p_trunc β f Q) -
      C_red1 * δ * s₁ ^ d.toNat * cubeWeight D J f (active d L q M u) -
      (ξ_glue + ξ_red + ξ_one) * vol d R (Finset.univ : Region d L) ≤
    localGrand d R (R ^ 2 * m) Finset.univ f := by
  intro s₁ π_r B_r
  have hs₁_eq : s₁ = (q : ℝ) / R := by dsimp only [s₁, width]; rw [← hR_eq]
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le zero_lt_one hs₁_ge1
  have h1d_nn : 0 ≤ 1 - δ := sub_nonneg.mpr hδ_le1
  have h1d_le1 : 1 - δ ≤ 1 := by linarith only [hδ_nn]
  have hper_r : ∀ r : Radii M, 0 < π_r.weight r →
      -(R ^ 2 * p_site) * ((torusSites d L : ℝ) - Grid.nonfull d L q u) +
        ((1 - δ) * (π_I r).mean (fun I => π_σ.mean (fun σ =>
            (p_rep r σ I).excess W R μ Finset.univ)) +
          c_hot * ∑ Q ∈ hotCubesAt d L q M R C₂ u f r.1, cubeKinetic d R q f Q) -
        (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + d.toReal * A / R) *
          s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) -
        ((Cw / s₁) * ∑ Q ∈ B_r r, pairedCharge d W K η C₂ q π_σ p_trunc β f Q) -
        C_red1 * δ * s₁ ^ d.toNat * cubeWeight D J f (active d L q M u) -
        (ξ_glue + ξ_red + ξ_one) * vol d R (Finset.univ : Region d L) ≤
      localGrand d R (R ^ 2 * m) Finset.univ f := by
    intro r _
    obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Icc.mp r.2
    have hcr := hcol r
    let O_r := outerRegion d L q u r.1
    have hcut_mean :
        (π_I r).mean (fun I => localGrand d R (R ^ 2 * m) I f) +
          (π_I r).mean (fun I => exteriorGrand d R (R ^ 2 * m) Iᶜ f) -
          (d.toReal * A / R) * s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) ≤
        localGrand d R (R ^ 2 * m) Finset.univ f := by
      have h1 := (π_I r).mean_le (g := fun _ => localGrand d R (R ^ 2 * m) Finset.univ f)
        fun I _ => exterior_grand_cut d R (R ^ 2 * m) hR I f
      rw [(π_I r).mean_const] at h1
      have hrw : (π_I r).mean (fun I =>
          localGrand d R (R ^ 2 * m) I f + exteriorGrand d R (R ^ 2 * m) Iᶜ f -
            (boundary d L I).card * nsq f / R ^ d.toNat) =
          (π_I r).mean (fun I => localGrand d R (R ^ 2 * m) I f) +
            (π_I r).mean (fun I => exteriorGrand d R (R ^ 2 * m) Iᶜ f) -
            (π_I r).mean (fun I => (boundary d L I).card * nsq f / R ^ d.toNat) := by
        simp only [sub_eq_add_neg, Law.mean_add,
          show ∀ g : Region d L → ℝ, (π_I r).mean (fun I => -g I) = -(π_I r).mean g from
            fun g => by simpa using (π_I r).mean_scale (-1) g]
      rw [hrw] at h1
      have hbnd := mean_boundary_cut_le D.positive D.divides hR hw.le hA hcr.surface_law f
      rw [← hs₁_eq] at hbnd
      have hsurf_sub : ((surfaceCubes d q O_r).card : ℝ) ≤ ((B_r r).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (surfaceCubes_subset_collarBoundary O_r)
      have hbnd2 : (d.toReal * A / R) *
          (s₁ ^ (d.toNat - 1) * ((surfaceCubes d q O_r).card : ℝ) * nsq f) ≤
          (d.toReal * A / R) * s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) := by
        have hd_nn := (Sec1.dim_toReal_pos d).le
        have hm := mul_le_mul_of_nonneg_right hsurf_sub (nsq_nonneg f)
        have hm2 := mul_le_mul_of_nonneg_left hm
          (show 0 ≤ (d.toReal * A / R) * s₁ ^ (d.toNat - 1) by positivity)
        have hid1 : (d.toReal * A / R) *
            (s₁ ^ (d.toNat - 1) * ((surfaceCubes d q O_r).card : ℝ) * nsq f) =
          ((d.toReal * A / R) * s₁ ^ (d.toNat - 1)) *
            (((surfaceCubes d q O_r).card : ℝ) * nsq f) := by ring
        have hid2 : ((d.toReal * A / R) * s₁ ^ (d.toNat - 1)) * (((B_r r).card : ℝ) * nsq f) =
            (d.toReal * A / R) * s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) := by ring
        linarith only [hm2, hid1, hid2]
      linarith only [h1, hbnd, hbnd2]
    have hvol_Or :
        -(R ^ 2 * p_site) * ((torusSites d L : ℝ) - Grid.nonfull d L q u) ≤
          -(R ^ 2 * R ^ d.toNat * p_site) * vol d R O_r := by
      have hv := outerRegion_vol_le D.positive D.divides hR u r.1
      have hm := mul_le_mul_of_nonneg_left hv
        (show 0 ≤ R ^ 2 * R ^ d.toNat * p_site by positivity)
      have hcancel : (R ^ 2 * R ^ d.toNat * p_site) *
          (((torusSites d L : ℝ) - Grid.nonfull d L q u) / R ^ d.toNat) =
          (R ^ 2 * p_site) * ((torusSites d L : ℝ) - Grid.nonfull d L q u) := by
        have hRd_ne : R ^ d.toNat ≠ 0 := (pow_pos hR _).ne'
        field_simp [hRd_ne]
      rw [hcancel] at hm
      dsimp only [O_r]
      linarith only [hm]
    obtain ⟨S_φ, S_ψ, hSφ_sub, hSψ_sub, hred⟩ := hcr.prop_reduction
    have hhot_r := hhot r S_ψ hSψ_sub
    have hSφ_pen :
        C_red2 * s₁ ^ (d.toNat - 2) * cubeWeight D J f S_φ ≤
          (4 * C_red2 / s₁) * s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) := by
      have hcw_φ := cubeWeight_subset_collarBoundary_le D hJ hb1
        hr_lo (by omega : r.1 + 10 ≤ M) hf hSφ_sub
      have hm := mul_le_mul_of_nonneg_left hcw_φ
        (show 0 ≤ C_red2 * s₁ ^ (d.toNat - 2) by positivity)
      refine hm.trans (le_of_eq ?_)
      have hs_pow : s₁ ^ (d.toNat - 1) = s₁ * s₁ ^ (d.toNat - 2) := by
        (cases d <;> simp [Dim.toNat]); ring
      rw [hs_pow]
      dsimp only [B_r]
      field_simp [hs₁_pos.ne']
    let Ur := hotCore d L q M R C₂ u f r.1
    let ψ_r := psiHot q Ur
    let hψ_r : ∀ x, ψ_r x ∈ Set.Icc (0 : ℝ) 1 := fun x => psiHot_mem_Icc q Ur x
    have hone_scaled :
        (1 - δ) * (π_I r).mean (fun I => π_σ.mean (fun σ =>
          (p_rep r σ I).excess W R μ Finset.univ)) ≤
        (π_I r).mean (fun I => π_σ.mean (fun σ =>
          (1 - δ) * (scalePair (p_trunc σ) ψ_r hψ_r).excess W R μ Iᶜ +
          (δ / 4) * (scalePair (p_trunc σ) ψ_r hψ_r).q W R Iᶜ)) +
        C₁ * (1 / w + b) * s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) +
        (Cw / 2 / s₁) * (∑ Q ∈ B_r r, pairedCharge d W K η C₂ q π_σ p_trunc β f Q) +
        ξ_one * vol d R (Finset.univ : Region d L) := by
      have ho := hcr.prop_one_excess
      dsimp only at ho
      rw [← hs₁_eq] at ho
      have hm := mul_le_mul_of_nonneg_left ho h1d_nn
      have hq_absorb :
          (1 - δ) * (π_I r).mean (fun I => π_σ.mean (fun σ =>
            (scalePair (p_trunc σ) ψ_r hψ_r).excess W R μ Iᶜ +
            ε_star * (scalePair (p_trunc σ) ψ_r hψ_r).q W R Iᶜ)) ≤
          (π_I r).mean (fun I => π_σ.mean (fun σ =>
            (1 - δ) * (scalePair (p_trunc σ) ψ_r hψ_r).excess W R μ Iᶜ +
            (δ / 4) * (scalePair (p_trunc σ) ψ_r hψ_r).q W R Iᶜ)) := by
        have hrw : (1 - δ) * (π_I r).mean (fun I => π_σ.mean (fun σ =>
            (scalePair (p_trunc σ) ψ_r hψ_r).excess W R μ Iᶜ +
            ε_star * (scalePair (p_trunc σ) ψ_r hψ_r).q W R Iᶜ)) =
            (π_I r).mean (fun I => π_σ.mean (fun σ =>
              (1 - δ) * (scalePair (p_trunc σ) ψ_r hψ_r).excess W R μ Iᶜ +
              ((1 - δ) * ε_star) * (scalePair (p_trunc σ) ψ_r hψ_r).q W R Iᶜ)) := by
          rw [← Law.mean_scale]
          refine congrArg (π_I r).mean (funext fun I => ?_)
          rw [← Law.mean_scale]
          exact congrArg π_σ.mean (funext fun σ => by ring)
        rw [hrw]
        refine (π_I r).mean_le fun I _ => π_σ.mean_le fun σ _ => ?_
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_right hε_star (pair_q_nonneg _ W R Iᶜ))
      have hnsq_nn := nsq_nonneg f
      have hC1_drop :
          (1 - δ) * (C₁ * (1 / w + b) * s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f)) ≤
            C₁ * (1 / w + b) * s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) :=
        mul_le_of_le_one_left (by positivity) h1d_le1
      have hCw_nn : 0 ≤ (Cw / 2 / s₁) * ∑ Q ∈ B_r r,
          pairedCharge d W K η C₂ q π_σ p_trunc β f Q := by
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun Q _ =>
          pairedCharge_nonneg W hR D.positive K η C₂ π_σ p_trunc hβ f Q)
      have hCw_drop := mul_le_of_le_one_left hCw_nn h1d_le1
      have hξ_drop : (1 - δ) * (ξ_one * vol d R (Finset.univ : Region d L)) ≤
          ξ_one * vol d R (Finset.univ : Region d L) :=
        mul_le_of_le_one_left (by unfold vol; positivity) h1d_le1
      simp only [mul_add] at hm
      linarith only [hm, hq_absorb, hC1_drop, hCw_drop, hξ_drop]
    have hglue := hcr.prop_glue
    dsimp only at hglue hred hhot_r
    rw [← hs₁_eq] at hglue hred
    have hpaired_sum :
        (Cw / 2 / s₁) * (∑ Q ∈ B_r r, pairedCharge d W K η C₂ q π_σ p_trunc β f Q) +
        (Cw / 2 / s₁) * (∑ Q ∈ B_r r, pairedCharge d W K η C₂ q π_σ p_trunc β f Q) =
        (Cw / s₁) * ∑ Q ∈ B_r r, pairedCharge d W K η C₂ q π_σ p_trunc β f Q := by ring
    have hsurf_comb :
        C₁ * (1 / w + b) * s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) +
        C₁ * (1 / w + b) * s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) +
        (4 * C_red2 / s₁) * s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) +
        (d.toReal * A / R) * s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) =
        (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + d.toReal * A / R) *
          s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) := by ring
    have hvol_comb :
        ξ_glue * vol d R (Finset.univ : Region d L) +
        ξ_red * vol d R (Finset.univ : Region d L) +
        ξ_one * vol d R (Finset.univ : Region d L) =
        (ξ_glue + ξ_red + ξ_one) * vol d R (Finset.univ : Region d L) := by ring
    have hw_eq : width d J q = (q : ℝ) / R := hs₁_eq
    dsimp only [s₁, O_r, B_r, Ur, ψ_r, hψ_r] at *
    simp only [hw_eq] at hcut_mean hvol_Or hglue hred hhot_r
    simp only [hw_eq] at hSφ_pen hone_scaled hpaired_sum hsurf_comb hvol_comb ⊢
    linarith only [hcut_mean, hvol_Or, hglue, hred, hhot_r, hSφ_pen, hone_scaled,
      hpaired_sum, hsurf_comb, hvol_comb]
  have hmean := π_r.mean_le hper_r
  rw [π_r.mean_const] at hmean
  refine le_trans (le_of_eq ?_) hmean
  simp only [sub_eq_add_neg, Law.mean_add, Law.mean_const,
    show ∀ g : Radii M → ℝ, π_r.mean (fun r => -g r) = -π_r.mean g from
      fun g => by simpa using π_r.mean_scale (-1) g]
  rw [← Law.mean_scale]

end Step1RandomCollar

/-! ### Part 3: Deterministic Section 6 Absorption Theorem (`section6_leafFloor`) -/

section DeterministicAbsorption

variable {d : Dim} {L h q : ℕ} [NeZero L]

/-- **Deterministic Section 6 rescaled absorption**:
Combines Step 1 (`step1_random_collar`), Step 2 (`step2_gain`), and Step 3
(`mean_collarBoundary_mul_nsq_le` + `mean_collarBoundary_charge_absorb`) on a fixed finite torus
for a normalized leaf state `f` (`nsq f = 1`), yielding the positive payment
`c_* b^((d-1)/d) s₁^(d-1) · D.payment J u f` whenever the three explicit numerical absorption
conditions (`hsurf_abs`, `hcharge_abs` + `htail_abs`, `hdelta_abs`) hold. -/
theorem absorb_deterministic_rescaled {ι_σ : Type} [Fintype ι_σ]
    (D : Grid d L q) (W : Window)
    {R w : ℝ} (K : ι_σ → Cells d L R w)
    {J b m p_site μ η A C₁ C₂ Cw C_β C_hz C_red1 C_red2
      c_T c_pay c_cell c_hot δ δ_out δ_β ε_star ξ_glue ξ_red ξ_one ξ_T : ℝ}
    {M : ℕ} (hM : 20 ≤ M)
    (hJ : 0 < J) (hR_eq : R = polaronR d (4 / J))
    (hR1 : 1 ≤ R) (hw1 : 1 ≤ w)
    (hRq : 4 * R ≤ (q : ℝ)) (h21 : 21 * w * R ≤ (q : ℝ))
    (hA : 0 ≤ A) (hb_pos : 0 < b) (hb1 : b ≤ 1) (hp_nn : 0 ≤ p_site)
    (hC₁ : 0 ≤ C₁) (hC₂ : 1 ≤ C₂) (hCw : 0 ≤ Cw)
    (hC_β : 0 ≤ C_β) (hC_hz : 0 < C_hz) (hCred1 : 0 ≤ C_red1) (hCred2 : 0 ≤ C_red2)
    (hc_T : 0 < c_T) (hc_pay : 0 < c_pay) (hc_cell : 0 < c_cell) (hc_hot : 0 < c_hot)
    (hδ_nn : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2)
    (hδ_out_nn : 0 ≤ δ_out) (hδ_β_nn : 0 ≤ δ_β)
    (hε_star : (1 - δ) * ε_star ≤ δ / 4)
    (hξ_one : 0 ≤ ξ_one) (hξ_T : 0 ≤ ξ_T)
    {u : Sites d L → Kind} {f : Wave d L}
    (hf : D.allowed J b M u f) (hnsq : nsq f = 1)
    {T : Pair d L → Sites d L → ℝ}
    (hT : CubeBudget D W K μ η C₂ b c_T c_pay c_cell ξ_T T)
    {β : Sites d L → ℝ} {π_σ : Law ι_σ} {p_raw p_trunc : ι_σ → Pair d L}
    (hσ : SpinLabelLaw D K J b η C₂ C_β δ_out δ_β M u f β π_σ p_raw p_trunc)
    {π_I : Radii M → Law (Region d L)}
    {p_rep : Radii M → ι_σ → Region d L → Pair d L}
    (hcol : ∀ r : Radii M,
      RadiusCollarInput D W K J b m p_site μ η A C₁ C₂ Cw C_red1 C_red2 δ ε_star
        ξ_glue ξ_red ξ_one M r.1 u f β π_σ p_trunc (π_I r) (p_rep r))
    (hhot : ∀ r : Radii M,
      (∀ S_ψ : Finset (Sites d L), S_ψ ⊆ hotZone d L q M R C₂ u f r.1 →
        let Ur := hotCore d L q M R C₂ u f r.1
        c_hot * ∑ Q ∈ hotCubesAt d L q M R C₂ u f r.1, cubeKinetic d R q f Q ≤
          weightedKinetic d R (psiTildeHot q Ur) f -
            (R ^ 2 * m) * weightedOccupation (psiTildeHot q Ur) f -
            C_red2 * width d J q ^ (d.toNat - 2) * cubeWeight D J f S_ψ) ∧
      (cubeWeight D J f (hotZone d L q M R C₂ u f r.1) ≤
        C_hz * (width d J q ^ d.toNat)⁻¹ *
          ∑ Q ∈ hotCubesAt d L q M R C₂ u f r.1, cubeKinetic d R q f Q))
    (hs₁_hot : 16 * ((c_T * c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1))) *
      ((3 : ℝ) ^ d.toNat + 2) * C_hz ≤ c_hot * width d J q)
    (hsurf_abs :
      let s₁ := width d J q
      let c_star := (c_T * c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1))
      61450 * (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + d.toReal * A / R) ≤
        c_star * b ^ ((d.toReal - 1) / d.toReal))
    (hcharge_abs :
      let s₁ := width d J q
      let cw_eff := min ((c_T * c_cell) / (4 * (C_β + 1)))
        ((c_hot * C₂) / (8 * (11 : ℝ) ^ d.toNat))
      147456 * Cw ≤ cw_eff * s₁)
    (htail_abs :
      let c_star := (c_T * c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1))
      147456 * (2 : ℝ) ^ 19 * Cw * ((2 : ℝ) * M + 1) ^ d.toNat * (1 / 2 : ℝ) ^ M ≤
        c_star * b ^ ((d.toReal - 1) / d.toReal))
    (hdelta_abs :
      let s₁ := width d J q
      let c_star := (c_T * c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1))
      let cw_eff := min ((c_T * c_cell) / (4 * (C_β + 1)))
        ((c_hot * C₂) / (8 * (11 : ℝ) ^ d.toNat))
      let t_thresh := min (b / 72) (1 / (64 * rhoStarConst d * s₁ ^ d.toNat))
      let C_t := 4 * c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) *
        (1 + 3 / t_thresh) * ((3 : ℝ) ^ d.toNat + 2)
      let C_err := C_t * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) * δ_out +
        cw_eff * ((2 : ℝ) * M + 1) ^ d.toNat * δ_β
      (C_red1 * δ * s₁ ^ d.toNat * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) +
        C_err) ≤
        c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1)) :
    let s₁ := width d J q;
    let c_star := (c_T * c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1));
    -(R ^ 2 * p_site) * ((torusSites d L : ℝ) - Grid.nonfull d L q u) +
      c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) * D.payment J u f -
      (ξ_glue + ξ_red + ξ_one + ξ_T) * vol d R (Finset.univ : Region d L) ≤
    localGrand d R (R ^ 2 * m) Finset.univ f := by
  intro s₁ c_star
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw1
  have hs₁_eq : s₁ = (q : ℝ) / R := by dsimp only [s₁, width]; rw [← hR_eq]
  have hs₁_ge4 : 4 ≤ s₁ := by rw [hs₁_eq, le_div_iff₀ hR_pos]; exact hRq
  have hs₁_ge1 : 1 ≤ s₁ := by linarith only [hs₁_ge4]
  have hpay_nn : 0 ≤ D.payment J u f := D.payment_nonneg hJ u f
  let π_r := radiusLaw M hM
  let cw_eff := min ((c_T * c_cell) / (4 * (C_β + 1)))
    ((c_hot * C₂) / (8 * (11 : ℝ) ^ d.toNat))
  have hcw_pos : 0 < cw_eff := lt_min (by positivity) (by positivity)
  let t_thresh := min (b / 72) (1 / (64 * rhoStarConst d * s₁ ^ d.toNat))
  let C_t := 4 * c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) *
    (1 + 3 / t_thresh) * ((3 : ℝ) ^ d.toNat + 2)
  let C_err := C_t * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) * δ_out +
    cw_eff * ((2 : ℝ) * M + 1) ^ d.toNat * δ_β
  let g_ch := pairedCharge d W K η C₂ q π_σ p_trunc β f
  -- 1. Step 1 (Equation (6.3)):
  have hstep1 := step1_random_collar D W K hM hJ hR_eq hR_pos hw_pos hA hb_pos hb1 hp_nn
    hC₁ hCw hCred2 hδ_nn (hδ_half.trans (by norm_num)) hε_star hξ_one hs₁_ge1 hf
    hσ.beta_nonneg hcol (fun r => (hhot r).1)
  -- 2. Step 2 (Equation (6.4)) averaged over `r ~ radiusLaw M hM`:
  have hstep2_mean :
      4 * c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) * D.payment J u f +
        π_r.mean (fun r => cw_eff *
          ∑ Q ∈ (collar d L q M u).filter (withinDist d L q u (r.1 - 9)), g_ch Q) -
        C_err * D.payment J u f -
        ξ_T * vol d R (Finset.univ : Region d L) ≤
      π_r.mean (fun r =>
        (1 - δ) * (π_I r).mean (fun I => π_σ.mean (fun σ =>
          (p_rep r σ I).excess W R μ Finset.univ)) +
        c_hot * ∑ Q ∈ hotCubesAt d L q M R C₂ u f r.1, cubeKinetic d R q f Q) := by
    have hper : ∀ r : Radii M, 0 < π_r.weight r →
        4 * c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) * D.payment J u f +
          cw_eff * ∑ Q ∈ (collar d L q M u).filter (withinDist d L q u (r.1 - 9)), g_ch Q -
          C_err * D.payment J u f -
          ξ_T * vol d R (Finset.univ : Region d L) ≤
        (1 - δ) * (π_I r).mean (fun I => π_σ.mean (fun σ =>
          (p_rep r σ I).excess W R μ Finset.univ)) +
          c_hot * ∑ Q ∈ hotCubesAt d L q M R C₂ u f r.1, cubeKinetic d R q f Q := by
      intro r _
      obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Icc.mp r.2
      exact step2_gain D W K hJ hR_eq hR1 hw1 hRq h21 hb_pos hb1 hC₂ hC_β hC_hz
        hc_T hc_pay hc_cell hc_hot hδ_nn hδ_half hδ_out_nn hδ_β_nn hξ_T
        hr_lo (by omega : r.1 + 10 ≤ M) hf hnsq (hhot r).2 hT hσ
        (hcol r).interior_loc (hcol r).prop_one_preserves hs₁_hot
    have hm := π_r.mean_le hper
    refine le_trans (le_of_eq ?_) hm
    simp only [sub_eq_add_neg, Law.mean_add, Law.mean_const]
  -- 3. Step 3a: Surface boundary expectation bound (first copy of `c_star b^((d-1)/d) s₁^(d-1) Pay`):
  have hstep3_surf :
      (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + d.toReal * A / R) * s₁ ^ (d.toNat - 1) *
          π_r.mean (fun r => ((collarBoundary d q (outerRegion d L q u r.1)).card : ℝ) * nsq f) ≤
        c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) * D.payment J u f := by
    have hmb := mean_collarBoundary_mul_nsq_le D hJ u f hM
    have hcoeff_nn : 0 ≤ (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + d.toReal * A / R) *
        s₁ ^ (d.toNat - 1) := by
      have := Sec1.dim_toReal_pos d; positivity
    have h1 := mul_le_mul_of_nonneg_left hmb hcoeff_nn
    have h2 : (61450 * (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + d.toReal * A / R)) *
        (s₁ ^ (d.toNat - 1) * D.payment J u f) ≤
        (c_star * b ^ ((d.toReal - 1) / d.toReal)) *
        (s₁ ^ (d.toNat - 1) * D.payment J u f) :=
      mul_le_mul_of_nonneg_right hsurf_abs (by positivity)
    have hid1 : (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + d.toReal * A / R) *
        s₁ ^ (d.toNat - 1) * (61450 * D.payment J u f) =
        (61450 * (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + d.toReal * A / R)) *
        (s₁ ^ (d.toNat - 1) * D.payment J u f) := by ring
    have hid2 : (c_star * b ^ ((d.toReal - 1) / d.toReal)) *
        (s₁ ^ (d.toNat - 1) * D.payment J u f) =
        c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) * D.payment J u f := by ring
    linarith only [h1, h2, hid1, hid2]
  -- 4. Step 3b: Dyadic collar charge absorption + outer tail (second copy):
  have hstep3_charge :
      π_r.mean (fun r => (Cw / s₁) *
          ∑ Q ∈ collarBoundary d q (outerRegion d L q u r.1), g_ch Q) ≤
        π_r.mean (fun r => cw_eff *
          ∑ Q ∈ (collar d L q M u).filter (withinDist d L q u (r.1 - 9)), g_ch Q) +
        c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) * D.payment J u f := by
    have hg_nn : ∀ a, 0 ≤ g_ch a :=
      pairedCharge_nonneg W hR_pos D.positive K η C₂ π_σ p_trunc hσ.beta_nonneg f
    have hg_cap : ∀ a ∈ collar d L q M u, g_ch a ≤ 2 * width d J q ^ d.toNat * nsq f := by
      intro a _
      have hc := pairedCharge_le_two_vol (q := q) W K η C₂ π_σ p_trunc β f a
      rwa [← hs₁_eq] at hc
    have hch := mean_collarBoundary_charge_absorb D hJ hCw hcw_pos.le u f hM
      g_ch hg_nn hg_cap hcharge_abs
    have htail := mul_le_mul_of_nonneg_right htail_abs
      (show 0 ≤ s₁ ^ (d.toNat - 1) * D.payment J u f by positivity)
    have hid : (c_star * b ^ ((d.toReal - 1) / d.toReal)) *
        (s₁ ^ (d.toNat - 1) * D.payment J u f) =
        c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) * D.payment J u f := by ring
    dsimp only [π_r, s₁] at hch ⊢
    linarith only [hch, htail, hid]
  -- 5. Step 3c: Small-`δ` active/truncation absorption (third copy):
  have hstep3_delta :
      C_red1 * δ * s₁ ^ d.toNat * cubeWeight D J f (active d L q M u) +
        C_err * D.payment J u f ≤
      c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) * D.payment J u f := by
    have hact := active_cubeWeight_le D hJ hb1 hf
    have h1 := mul_le_mul_of_nonneg_left hact
      (show 0 ≤ C_red1 * δ * s₁ ^ d.toNat by positivity)
    have h2 := mul_le_mul_of_nonneg_right hdelta_abs hpay_nn
    have hid : C_red1 * δ * s₁ ^ d.toNat *
        ((4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) * D.payment J u f) +
        C_err * D.payment J u f =
        (C_red1 * δ * s₁ ^ d.toNat * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) +
          C_err) * D.payment J u f := by ring
    dsimp only [s₁] at h1 ⊢
    linarith only [h1, h2, hid]
  have hvol_add :
      (ξ_glue + ξ_red + ξ_one) * vol d R (Finset.univ : Region d L) +
        ξ_T * vol d R (Finset.univ : Region d L) =
      (ξ_glue + ξ_red + ξ_one + ξ_T) * vol d R (Finset.univ : Region d L) := by ring
  dsimp only [π_r, s₁, g_ch] at hstep1 hstep2_mean hstep3_surf hstep3_charge hstep3_delta ⊢
  linarith only [hstep1, hstep2_mean, hstep3_surf, hstep3_charge, hstep3_delta, hvol_add]

/-- **Deterministic Section 6 `LeafFloor` theorem for normalized states (`nsq f = 1`)**:
converts the exact finite inequalities of Sections 4 and 5 on an even torus `(L, h, q, D, u)`
directly into `LeafFloor d L h q J (8 * b) m (gain d J b c_star q) η_leaf D u f`. -/
theorem absorb_deterministic_unit_leafFloor {ι_σ : Type} [Fintype ι_σ]
    (hL : IsEvenTorusSize L)
    (D : Grid d L q) (W : Window)
    {R w : ℝ} (K : ι_σ → Cells d L R w)
    {J b m μ η A C₁ C₂ Cw C_β C_hz C_red1 C_red2
      c_T c_pay c_cell c_hot δ δ_out δ_β ε_star ξ_glue ξ_red ξ_one ξ_T η_leaf : ℝ}
    {M : ℕ} (hM : 20 ≤ M)
    (hJ : 0 < J) (hR_eq : R = polaronR d (4 / J))
    (hR1 : 1 ≤ R) (hw1 : 1 ≤ w)
    (hRq : 4 * R ≤ (q : ℝ)) (h21 : 21 * w * R ≤ (q : ℝ))
    (hA : 0 ≤ A) (hb_pos : 0 < b) (hb1 : b ≤ 1)
    (hm_supp : Supports (energy d J) (cutoff d J (8 * b)) m)
    (hC₁ : 0 ≤ C₁) (hC₂ : 1 ≤ C₂) (hCw : 0 ≤ Cw)
    (hC_β : 0 ≤ C_β) (hC_hz : 0 < C_hz) (hCred1 : 0 ≤ C_red1) (hCred2 : 0 ≤ C_red2)
    (hc_T : 0 < c_T) (hc_pay : 0 < c_pay) (hc_cell : 0 < c_cell) (hc_hot : 0 < c_hot)
    (hδ_nn : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2)
    (hδ_out_nn : 0 ≤ δ_out) (hδ_β_nn : 0 ≤ δ_β)
    (hε_star : (1 - δ) * ε_star ≤ δ / 4)
    (hξ_one : 0 ≤ ξ_one) (hξ_T : 0 ≤ ξ_T)
    {u : Sites d L → Kind} {f : Wave d L}
    (hf_sec : sector d L h f) (hf_adm : D.allowed J b M u f) (hnsq : nsq f = 1)
    {T : Pair d L → Sites d L → ℝ}
    (hT : CubeBudget D W K μ η C₂ b c_T c_pay c_cell ξ_T T)
    {β : Sites d L → ℝ} {π_σ : Law ι_σ} {p_raw p_trunc : ι_σ → Pair d L}
    (hσ : SpinLabelLaw D K J b η C₂ C_β δ_out δ_β M u f β π_σ p_raw p_trunc)
    {π_I : Radii M → Law (Region d L)}
    {p_rep : Radii M → ι_σ → Region d L → Pair d L}
    (hcol : ∀ r : Radii M,
      RadiusCollarInput D W K J b m (pressure (energy d J) (cutoff d J (8 * b)) m)
        μ η A C₁ C₂ Cw C_red1 C_red2 δ ε_star
        ξ_glue ξ_red ξ_one M r.1 u f β π_σ p_trunc (π_I r) (p_rep r))
    (hhot : ∀ r : Radii M,
      (∀ S_ψ : Finset (Sites d L), S_ψ ⊆ hotZone d L q M R C₂ u f r.1 →
        let Ur := hotCore d L q M R C₂ u f r.1
        c_hot * ∑ Q ∈ hotCubesAt d L q M R C₂ u f r.1, cubeKinetic d R q f Q ≤
          weightedKinetic d R (psiTildeHot q Ur) f -
            (R ^ 2 * m) * weightedOccupation (psiTildeHot q Ur) f -
            C_red2 * width d J q ^ (d.toNat - 2) * cubeWeight D J f S_ψ) ∧
      (cubeWeight D J f (hotZone d L q M R C₂ u f r.1) ≤
        C_hz * (width d J q ^ d.toNat)⁻¹ *
          ∑ Q ∈ hotCubesAt d L q M R C₂ u f r.1, cubeKinetic d R q f Q))
    (hs₁_hot : 16 * ((c_T * c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1))) *
      ((3 : ℝ) ^ d.toNat + 2) * C_hz ≤ c_hot * width d J q)
    (hsurf_abs :
      let s₁ := width d J q
      let c_star := (c_T * c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1))
      61450 * (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + d.toReal * A / R) ≤
        c_star * b ^ ((d.toReal - 1) / d.toReal))
    (hcharge_abs :
      let s₁ := width d J q
      let cw_eff := min ((c_T * c_cell) / (4 * (C_β + 1)))
        ((c_hot * C₂) / (8 * (11 : ℝ) ^ d.toNat))
      147456 * Cw ≤ cw_eff * s₁)
    (htail_abs :
      let c_star := (c_T * c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1))
      147456 * (2 : ℝ) ^ 19 * Cw * ((2 : ℝ) * M + 1) ^ d.toNat * (1 / 2 : ℝ) ^ M ≤
        c_star * b ^ ((d.toReal - 1) / d.toReal))
    (hdelta_abs :
      let s₁ := width d J q
      let c_star := (c_T * c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1))
      let cw_eff := min ((c_T * c_cell) / (4 * (C_β + 1)))
        ((c_hot * C₂) / (8 * (11 : ℝ) ^ d.toNat))
      let t_thresh := min (b / 72) (1 / (64 * rhoStarConst d * s₁ ^ d.toNat))
      let C_t := 4 * c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) *
        (1 + 3 / t_thresh) * ((3 : ℝ) ^ d.toNat + 2)
      let C_err := C_t * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) * δ_out +
        cw_eff * ((2 : ℝ) * M + 1) ^ d.toNat * δ_β
      (C_red1 * δ * s₁ ^ d.toNat * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) +
        C_err) ≤
        c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1))
    (hη_leaf : J * ((ξ_glue + ξ_red + ξ_one + ξ_T) + (4 * d.toNat : ℝ) / L) ≤ η_leaf) :
    LeafFloor d L h q J (8 * b) m
      (gain d J b ((c_T * c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1))) q)
      η_leaf D u f := by
  have hres := absorb_deterministic_rescaled D W K hM hJ hR_eq hR1 hw1 hRq h21 hA
    hb_pos hb1 (pressure_nonneg hm_supp) hC₁ hC₂ hCw hC_β hC_hz hCred1 hCred2
    hc_T hc_pay hc_cell hc_hot hδ_nn hδ_half hδ_out_nn hδ_β_nn hε_star hξ_one hξ_T
    hf_adm hnsq hT hσ hcol hhot hs₁_hot hsurf_abs hcharge_abs htail_abs hdelta_abs
  rw [hR_eq] at hres
  exact leafFloor_of_rescaled_unit hL hJ D u hf_sec hnsq hres hη_leaf

/-- **Main Deterministic Section 6 `LeafFloor` Theorem (`section6_leafFloor`)** for states `f`
of arbitrary norm: given the finite Section 4–5 witnesses for unit-norm states in sector `h`,
every `f : Wave d L` satisfying `sector d L h f` and `D.allowed J ((8 * b) / 8) M u f` satisfies
`LeafFloor d L h q J (8 * b) m (gain d J b c_star q) η_leaf D u f`. -/
theorem section6_leafFloor
    (hL : IsEvenTorusSize L)
    (D : Grid d L q)
    {J b m A C₁ C₂ Cw C_β C_hz C_red1 C_red2
      c_T c_pay c_cell c_hot δ δ_out δ_β ε_star ξ_glue ξ_red ξ_one ξ_T η_leaf w : ℝ}
    {M : ℕ} (hM : 20 ≤ M)
    (hJ : 0 < J)
    (hR1 : 1 ≤ polaronR d (4 / J)) (hw1 : 1 ≤ w)
    (hRq : 4 * polaronR d (4 / J) ≤ (q : ℝ))
    (h21 : 21 * w * polaronR d (4 / J) ≤ (q : ℝ))
    (hA : 0 ≤ A) (hb_pos : 0 < b) (hb1 : b ≤ 1)
    (hm_supp : Supports (energy d J) (cutoff d J (8 * b)) m)
    (hC₁ : 0 ≤ C₁) (hC₂ : 1 ≤ C₂) (hCw : 0 ≤ Cw)
    (hC_β : 0 ≤ C_β) (hC_hz : 0 < C_hz) (hCred1 : 0 ≤ C_red1) (hCred2 : 0 ≤ C_red2)
    (hc_T : 0 < c_T) (hc_pay : 0 < c_pay) (hc_cell : 0 < c_cell) (hc_hot : 0 < c_hot)
    (hδ_nn : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2)
    (hδ_out_nn : 0 ≤ δ_out) (hδ_β_nn : 0 ≤ δ_β)
    (hε_star : (1 - δ) * ε_star ≤ δ / 4)
    (hξ_one : 0 ≤ ξ_one) (hξ_T : 0 ≤ ξ_T)
    (u : Sites d L → Kind)
    (hwitness : ∀ g : Wave d L, sector d L h g → D.allowed J b M u g → nsq g = 1 →
      let R := polaronR d (4 / J);
      ∃ (n_σ : ℕ) (W : Window) (μ η : ℝ)
        (K : Fin n_σ → Cells d L R w)
        (T : Pair d L → Sites d L → ℝ)
        (β : Sites d L → ℝ) (π_σ : Law (Fin n_σ)) (p_raw p_trunc : Fin n_σ → Pair d L)
        (π_I : Radii M → Law (Region d L))
        (p_rep : Radii M → Fin n_σ → Region d L → Pair d L),
        CubeBudget D W K μ η C₂ b c_T c_pay c_cell ξ_T T ∧
        SpinLabelLaw D K J b η C₂ C_β δ_out δ_β M u g β π_σ p_raw p_trunc ∧
        (∀ r : Radii M,
          RadiusCollarInput D W K J b m (pressure (energy d J) (cutoff d J (8 * b)) m)
            μ η A C₁ C₂ Cw C_red1 C_red2 δ ε_star
            ξ_glue ξ_red ξ_one M r.1 u g β π_σ p_trunc (π_I r) (p_rep r)) ∧
        (∀ r : Radii M,
          (∀ S_ψ : Finset (Sites d L), S_ψ ⊆ hotZone d L q M R C₂ u g r.1 →
            let Ur := hotCore d L q M R C₂ u g r.1
            c_hot * ∑ Q ∈ hotCubesAt d L q M R C₂ u g r.1, cubeKinetic d R q g Q ≤
              weightedKinetic d R (psiTildeHot q Ur) g -
                (R ^ 2 * m) * weightedOccupation (psiTildeHot q Ur) g -
                C_red2 * width d J q ^ (d.toNat - 2) * cubeWeight D J g S_ψ) ∧
          (cubeWeight D J g (hotZone d L q M R C₂ u g r.1) ≤
            C_hz * (width d J q ^ d.toNat)⁻¹ *
              ∑ Q ∈ hotCubesAt d L q M R C₂ u g r.1, cubeKinetic d R q g Q)))
    (hs₁_hot : 16 * ((c_T * c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1))) *
      ((3 : ℝ) ^ d.toNat + 2) * C_hz ≤ c_hot * width d J q)
    (hsurf_abs :
      let s₁ := width d J q
      let c_star := (c_T * c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1))
      61450 * (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + d.toReal * A / polaronR d (4 / J)) ≤
        c_star * b ^ ((d.toReal - 1) / d.toReal))
    (hcharge_abs :
      let s₁ := width d J q
      let cw_eff := min ((c_T * c_cell) / (4 * (C_β + 1)))
        ((c_hot * C₂) / (8 * (11 : ℝ) ^ d.toNat))
      147456 * Cw ≤ cw_eff * s₁)
    (htail_abs :
      let c_star := (c_T * c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1))
      147456 * (2 : ℝ) ^ 19 * Cw * ((2 : ℝ) * M + 1) ^ d.toNat * (1 / 2 : ℝ) ^ M ≤
        c_star * b ^ ((d.toReal - 1) / d.toReal))
    (hdelta_abs :
      let s₁ := width d J q
      let c_star := (c_T * c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1))
      let cw_eff := min ((c_T * c_cell) / (4 * (C_β + 1)))
        ((c_hot * C₂) / (8 * (11 : ℝ) ^ d.toNat))
      let t_thresh := min (b / 72) (1 / (64 * rhoStarConst d * s₁ ^ d.toNat))
      let C_t := 4 * c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) *
        (1 + 3 / t_thresh) * ((3 : ℝ) ^ d.toNat + 2)
      let C_err := C_t * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) * δ_out +
        cw_eff * ((2 : ℝ) * M + 1) ^ d.toNat * δ_β
      (C_red1 * δ * s₁ ^ d.toNat * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) +
        C_err) ≤
        c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1))
    (hη_leaf : J * ((ξ_glue + ξ_red + ξ_one + ξ_T) + (4 * d.toNat : ℝ) / L) ≤ η_leaf)
    {f : Wave d L} (hf_sec : sector d L h f)
    (hf_adm : D.allowed J ((8 * b) / 8) M u f) :
    LeafFloor d L h q J (8 * b) m
      (gain d J b ((c_T * c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1))) q)
      η_leaf D u f := by
  refine leafFloor_of_normalized (M := M) D u (fun g hg_sec hg_adm hg_nsq => ?_) hf_sec hf_adm
  have hb_div : (8 * b) / 8 = b := by ring
  rw [hb_div] at hg_adm
  obtain ⟨n_σ, W, μ, η, K, T, β, π_σ, p_raw, p_trunc, π_I, p_rep,
    hT, hσ, hcol, hhot⟩ := hwitness g hg_sec hg_adm hg_nsq
  exact absorb_deterministic_unit_leafFloor hL D W K hM hJ rfl hR1 hw1 hRq h21 hA
    hb_pos hb1 hm_supp hC₁ hC₂ hCw hC_β hC_hz hCred1 hCred2 hc_T hc_pay hc_cell hc_hot
    hδ_nn hδ_half hδ_out_nn hδ_β_nn hε_star hξ_one hξ_T hg_sec hg_adm hg_nsq
    hT hσ hcol hhot hs₁_hot hsurf_abs hcharge_abs htail_abs hdelta_abs hη_leaf

end DeterministicAbsorption

/-! ### Part 4: Step 4 Numerical Parameter Schedule and Proof of `LeafLaw` (Proposition 3.5) -/

section Step4LeafLaw

/-- Sublinear surface dominance `b ≪ b^((d - 1)/d)`: for any `K_b > 0` and `c_target > 0`,
there exists `b₀ ∈ (0, 1 / 8)` (`b₀ ≤ 1 / 16`) such that for all `0 < b ≤ b₀`,
`K_b * b ≤ c_target * b ^ ((d.toReal - 1) / d.toReal)`. -/
lemma step4_b_sublinear (d : Dim) {K_b c_target : ℝ}
    (hK : 0 < K_b) (hc : 0 < c_target) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ b₀ < 1 / 8 ∧
      ∀ {b : ℝ}, 0 < b → b ≤ b₀ →
        K_b * b ≤ c_target * b ^ ((d.toReal - 1) / d.toReal) := by
  let b₀ : ℝ := min (1 / 16) ((c_target / K_b) ^ d.toNat)
  refine ⟨b₀, lt_min (by norm_num) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  intro b hb hbr
  have hd_pos : 0 < d.toReal := Sec1.dim_toReal_pos d
  have hd_eq : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
  have hsplit : b = b ^ ((d.toReal - 1) / d.toReal) * b ^ (1 / d.toReal) := by
    conv_lhs => rw [← Real.rpow_one b]
    rw [← Real.rpow_add hb]
    congr 1
    field_simp [hd_pos.ne']
    ring
  have h1d : b ^ (1 / d.toReal) ≤ c_target / K_b := by
    have hpow : b ≤ (c_target / K_b) ^ d.toNat := hbr.trans (min_le_right _ _)
    have hrp := Real.rpow_le_rpow hb.le hpow (by positivity : 0 ≤ 1 / d.toReal)
    rw [← Real.rpow_natCast (c_target / K_b), ← Real.rpow_mul (by positivity),
      hd_eq, mul_one_div_cancel hd_pos.ne', Real.rpow_one] at hrp
    exact hrp
  conv_lhs => rw [hsplit]
  have hm := mul_le_mul_of_nonneg_left h1d
    (mul_nonneg hK.le (Real.rpow_pos_of_pos hb ((d.toReal - 1) / d.toReal)).le)
  have hid : K_b * (b ^ ((d.toReal - 1) / d.toReal) * (c_target / K_b)) =
      c_target * b ^ ((d.toReal - 1) / d.toReal) := by field_simp [hK.ne']
  have hid2 : K_b * (b ^ ((d.toReal - 1) / d.toReal) * b ^ (1 / d.toReal)) =
      (K_b * b ^ ((d.toReal - 1) / d.toReal)) * b ^ (1 / d.toReal) := by ring
  have hid3 : (K_b * b ^ ((d.toReal - 1) / d.toReal)) * (c_target / K_b) =
      K_b * (b ^ ((d.toReal - 1) / d.toReal) * (c_target / K_b)) := by ring
  linarith only [hm, hid, hid2, hid3]

/-- Three-dimensional quantifier-level Section 4–5 input package for Section 6 (`Proof of Proposition 3.5`),
respecting the exact dependency order `b, w, η, M, s₁ ∈ [s₀, S], δ_red/δ_out/δ_β, R, L`:
note that Equation `(6.2)` (`hot_kinetic_excess`) and the slope bound `R² m ≤ κ_d + 1`
(`rescaled_slope_le_kappa_add_one`) are proved internally. The planar problem needs an
additional defect charge, compensating gain and boundary cost and is outside this package. -/
structure Section45For (period : ℝ → ℝ → ℕ → Prop) where
  b_lim : ℝ
  c_T : ℝ
  c_pay : ℝ
  A : ℝ
  C₂_floor : ℝ
  C_β : ℝ
  C_red1 : ℝ
  C_red2 : ℝ
  hb_lim_pos : 0 < b_lim
  hb_lim_lt : b_lim ≤ 1 / 8
  hc_T : 0 < c_T
  hc_pay : 0 < c_pay
  hA : 0 ≤ A
  hC₂_floor : 1 ≤ C₂_floor
  hC_β : 0 ≤ C_β
  hCred1 : 0 ≤ C_red1
  hCred2 : 0 ≤ C_red2
  /-- Given `C₂ ≥ C₂_floor` (chosen via `hot_kinetic_excess`), `b ∈ (0, b_lim]`, and `w ≥ C₁`,
  there exist period parameter `ρ ∈ (0, 1/2]`, threshold `η₀ > 0`, and for any `η ∈ (0, η₀]`
  constants `Cw ≥ 1000 * w`, `c_cell > 0`, and lower scale `s_base ≥ 1` such that for any
  `M ≥ 20`, upper scale `S ≥ s_base`, and arbitrarily small `δ_red, δ_out, δ_β > 0`, for all
  `R ≥ R₀` and `L` eventually large, the finite Section 4–5 witnesses exist with total `o(1) V`
  error bounded by any prescribed `ξ_tot > 0`. -/
  inputs :
    ∀ (C₂ : ℝ), C₂_floor ≤ C₂ → ∃ C₁ : ℝ, 1 ≤ C₁ ∧
    ∀ (b : ℝ), 0 < b → b ≤ b_lim →
    ∀ (w : ℝ), C₁ ≤ w →
      ∃ (ρ η₀ : ℝ), 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 < η₀ ∧
        ∀ (η : ℝ), 0 < η → η ≤ η₀ →
          ∃ (Cw c_cell s_base : ℝ), 1000 * w ≤ Cw ∧ 0 < c_cell ∧ 1 ≤ s_base ∧
            ∀ (M : ℕ), 20 ≤ M →
            ∀ (S : ℝ), max s_base Cw ≤ S →
            ∀ (δ_red δ_out δ_β : ℝ), 0 < δ_red → δ_red ≤ 1 / 2 → 0 < δ_out → 0 < δ_β →
              ∃ R₀ : ℝ, 1 ≤ R₀ ∧
                ∀ (J : ℝ), 0 < J → R₀ ≤ polaronR Dim.d3 (4 / J) →
                ∀ (q : ℕ), 0 < q → period (polaronR Dim.d3 (4 / J)) ρ q →
                  width Dim.d3 J q ∈ Set.Icc (max s_base Cw) S →
                ∀ (m : ℝ), Supports (energy Dim.d3 J) (cutoff Dim.d3 J (8 * b)) m →
                ∀ (ξ_tot : ℝ), 0 < ξ_tot →
                  ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
                  ∀ (D : Grid Dim.d3 L q), ∀ h ≤ torusSites Dim.d3 L,
                  ∀ (u : Sites Dim.d3 L → Kind) (g : Wave Dim.d3 L),
                    sector Dim.d3 L h g → D.allowed J b M u g → nsq g = 1 →
                    let R := polaronR Dim.d3 (4 / J);
                    ∃ (n_σ : ℕ) (W : Window) (μ : ℝ)
                      (K : Fin n_σ → Cells Dim.d3 L R w)
                      (T : Pair Dim.d3 L → Sites Dim.d3 L → ℝ)
                      (β : Sites Dim.d3 L → ℝ) (π_σ : Law (Fin n_σ))
                      (p_raw p_trunc : Fin n_σ → Pair Dim.d3 L)
                      (π_I : Radii M → Law (Region Dim.d3 L))
                      (p_rep : Radii M → Fin n_σ → Region Dim.d3 L → Pair Dim.d3 L)
                      (ε_star ξ_glue ξ_red ξ_one ξ_T : ℝ),
                      (1 - δ_red) * ε_star ≤ δ_red / 4 ∧
                      0 ≤ ξ_one ∧ 0 ≤ ξ_T ∧
                      ξ_glue + ξ_red + ξ_one + ξ_T ≤ ξ_tot ∧
                      CubeBudget D W K μ η C₂ b c_T c_pay c_cell ξ_T T ∧
                      SpinLabelLaw D K J b η C₂ C_β δ_out δ_β M u g β π_σ p_raw p_trunc ∧
                      ∀ r : Radii M,
                        RadiusCollarInput D W K J b m
                          (pressure (energy Dim.d3 J) (cutoff Dim.d3 J (8 * b)) m)
                          μ η A C₁ C₂ Cw C_red1 C_red2 δ_red ε_star
                          ξ_glue ξ_red ξ_one M r.1 u g β π_σ p_trunc (π_I r) (p_rep r)

/-- **Period-dependent absorption (`leafFor_of_section45`)**:
Proves the leaf estimate at each supplied period by executing all four steps of Section 6, including
the internal proof of Equation `(6.2)` (`hot_kinetic_excess`), Equation `(2.4)`
(`rescaled_slope_le_kappa_add_one`), dyadic radius summation (`AbsorbRadii`), cube-budget
absorption (`step2_gain`), and the Step 4 numerical parameter schedule in the exact quantifier
order `b₀, c_*, b, w, η, M, s₀, ρ, S, δ, R₀, L`. -/
theorem leafFor_of_section45 {period : ℝ → ℝ → ℕ → Prop}
    (P : Section45For period) : LeafFor period .d3 := by
  let d := Dim.d3
  -- Fix `c_*` and `C₂` (via `hot_kinetic_excess` at `M_slope = kappaConst d + 1`) before `b, w, η`:
  let c_star : ℝ := (P.c_T * P.c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1))
  have hc_T := P.hc_T
  have hc_pay := P.hc_pay
  have hc_star_pos : 0 < c_star := by dsimp only [c_star]; positivity
  let c_hot : ℝ := 1 / (2 * (5 : ℝ) ^ d.toNat)
  have hc_hot_pos : 0 < c_hot := by dsimp only [c_hot]; positivity
  have hM_slope_nn : 0 ≤ kappaConst d + 1 := by
    have := Sec1.kappaConst_pos d; positivity
  obtain ⟨C₂, R_hot, C_hz, hC₂_ge_floor, hR_hot1, hC_hz_pos, hhot_thm⟩ :=
    hot_kinetic_excess d hM_slope_nn P.hCred2 P.hC₂_floor
  have hC₂_ge1 : 1 ≤ C₂ := P.hC₂_floor.trans hC₂_ge_floor
  obtain ⟨C₁,hC₁,inputs⟩ := P.inputs C₂ hC₂_ge_floor
  -- Step 4.1: Choose `b₀ ∈ (0, 1 / 8)` via `step4_b_sublinear` so `61450 * 2 * C₁ * b ≤ (c_* / 4) b^((d-1)/d)`:
  have hKb_pos : 0 < 122900 * C₁ := by linarith
  obtain ⟨b_sub, hb_sub_pos, hb_sub_lt, hb_sub_ineq⟩ :=
    step4_b_sublinear d hKb_pos (show 0 < c_star / 4 by positivity)
  let b₀ : ℝ := min b_sub (P.b_lim / 2)
  have hb₀_pos : 0 < b₀ := lt_min hb_sub_pos (by have := P.hb_lim_pos; positivity)
  have hb₀_lt : b₀ < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) hb_sub_lt
  refine ⟨b₀, c_star, hb₀_pos, hb₀_lt, hc_star_pos, ?_⟩
  intro b hb_pos hb_le_b₀
  have hb_lt8 : b < 1 / 8 := lt_of_le_of_lt hb_le_b₀ hb₀_lt
  have hb_le1 : b ≤ 1 := by linarith only [hb_lt8]
  have hb_le_lim : b ≤ P.b_lim :=
    (hb_le_b₀.trans (min_le_right _ _)).trans (by linarith [P.hb_lim_pos])
  have hb_rpow_pos : 0 < b ^ ((d.toReal - 1) / d.toReal) := Real.rpow_pos_of_pos hb_pos _
  have hsurf_b_quarter :
      61450 * (2 * C₁ * b) ≤ (c_star / 4) * b ^ ((d.toReal - 1) / d.toReal) := by
    have h1 := hb_sub_ineq hb_pos (hb_le_b₀.trans (min_le_left _ _))
    linarith only [h1]
  -- Step 4.2: Choose `w ≥ C₁` so `61450 * (2 * C₁ / w) ≤ (c_* / 4) b^((d-1)/d)`:
  let w : ℝ := max C₁ ((4 * 122900 * C₁) / (c_star * b ^ ((d.toReal - 1) / d.toReal)))
  have hw_ge_C1 : C₁ ≤ w := le_max_left _ _
  have hw_ge1 : 1 ≤ w := hC₁.trans hw_ge_C1
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw_ge1
  have hsurf_w_quarter :
      61450 * (2 * C₁ * (1 / w)) ≤ (c_star / 4) * b ^ ((d.toReal - 1) / d.toReal) := by
    have hw_hi : (4 * 122900 * C₁) / (c_star * b ^ ((d.toReal - 1) / d.toReal)) ≤ w :=
      le_max_right _ _
    have h1 : 61450 * (2 * C₁ * (1 / w)) = (122900 * C₁) / w := by ring
    rw [h1, div_le_iff₀ hw_pos]
    have hm := mul_le_mul_of_nonneg_left hw_hi
      (show 0 ≤ (c_star / 4) * b ^ ((d.toReal - 1) / d.toReal) by positivity)
    have hid : ((c_star / 4) * b ^ ((d.toReal - 1) / d.toReal)) *
        ((4 * 122900 * C₁) / (c_star * b ^ ((d.toReal - 1) / d.toReal))) =
        122900 * C₁ := by
      field_simp [hc_star_pos.ne', hb_rpow_pos.ne']
    linarith only [hm, hid]
  -- Step 4.3: Obtain `(ρ, η₀)` at `(C₂, b, w)` and choose `η := η₀`:
  obtain ⟨ρ, η₀, hρ_pos, hρ_half, hη₀_pos, hη_fn⟩ := inputs b hb_pos hb_le_lim w hw_ge_C1
  obtain ⟨Cw, c_cell, s_base, hCw_lo, hc_cell_pos, hs_base1, hM_fn⟩ :=
    hη_fn η₀ hη₀_pos le_rfl
  have hCw_pos : 0 < Cw := lt_of_lt_of_le (by positivity) hCw_lo
  have hC_β := P.hC_β
  let cw_eff : ℝ := min ((P.c_T * c_cell) / (4 * (P.C_β + 1)))
    ((c_hot * C₂) / (8 * (11 : ℝ) ^ d.toNat))
  have hcw_eff_pos : 0 < cw_eff := lt_min (by positivity) (by positivity)
  -- Step 4.4: Choose `M ≥ 20` via `exists_radius_cutoff` to absorb the outer dyadic tail:
  have htail_eps_pos : 0 < (c_star * b ^ ((d.toReal - 1) / d.toReal)) /
      (147456 * (2 : ℝ) ^ 19 * Cw) := by positivity
  obtain ⟨M, hM20, hM_decay⟩ := exists_radius_cutoff d htail_eps_pos
  have htail_abs :
      147456 * (2 : ℝ) ^ 19 * Cw * ((2 : ℝ) * M + 1) ^ d.toNat * (1 / 2 : ℝ) ^ M ≤
        c_star * b ^ ((d.toReal - 1) / d.toReal) := by
    have hm := mul_le_mul_of_nonneg_left hM_decay
      (show 0 ≤ 147456 * (2 : ℝ) ^ 19 * Cw by positivity)
    have hid1 : (147456 * (2 : ℝ) ^ 19 * Cw) *
        (((2 : ℝ) * M + 1) ^ d.toNat * (1 / 2 : ℝ) ^ M) =
        147456 * (2 : ℝ) ^ 19 * Cw * ((2 : ℝ) * M + 1) ^ d.toNat * (1 / 2 : ℝ) ^ M := by ring
    have hid2 : (147456 * (2 : ℝ) ^ 19 * Cw) *
        ((c_star * b ^ ((d.toReal - 1) / d.toReal)) / (147456 * (2 : ℝ) ^ 19 * Cw)) =
        c_star * b ^ ((d.toReal - 1) / d.toReal) := by
      field_simp [hCw_pos.ne']
    linarith only [hm, hid1, hid2]
  -- Step 4.5: Choose `s₀ ≥ max s_base Cw` satisfying all large-`s₁` absorption thresholds:
  have hCred2 := P.hCred2
  let s₀ : ℝ := max (max s_base Cw)
    (max ((147456 * Cw) / cw_eff)
      (max ((16 * c_star * ((3 : ℝ) ^ d.toNat + 2) * C_hz) / c_hot)
        ((4 * 61450 * 4 * P.C_red2) / (c_star * b ^ ((d.toReal - 1) / d.toReal)))))
  have hs₀_ge_base : max s_base Cw ≤ s₀ := le_max_left _ _
  have hs₀_ge1 : 1 ≤ s₀ := (hs_base1.trans (le_max_left _ _)).trans hs₀_ge_base
  refine ⟨M, s₀, ρ, by omega, hs₀_ge1, hρ_pos, hρ_half, ?_⟩
  -- Step 4.6: Given upper bound `S ≥ s₀`, choose `δ_red, δ_out, δ_β` uniformly on `s₁ ∈ [s₀, S]`:
  intro S hs₀S
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (hs₀_ge1.trans hs₀S)
  have hS_ge1 : 1 ≤ S := hs₀_ge1.trans hs₀S
  have hCred1 := P.hCred1
  have hρ_const := Sec1.rhoStarConst_pos d
  let V_act_S : ℝ := 4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * S ^ d.toNat
  have hV_act_pos : 0 < V_act_S := by dsimp only [V_act_S]; positivity
  let t_min_S : ℝ := min (b / 72) (1 / (64 * rhoStarConst d * S ^ d.toNat))
  have ht_min_pos : 0 < t_min_S := lt_min (by positivity) (by positivity)
  let C_t_S : ℝ := 4 * c_star * b ^ ((d.toReal - 1) / d.toReal) * S ^ (d.toNat - 1) *
    (1 + 3 / t_min_S) * ((3 : ℝ) ^ d.toNat + 2)
  have hCt_S_pos : 0 < C_t_S := by dsimp only [C_t_S]; positivity
  let target_pay : ℝ := c_star * b ^ ((d.toReal - 1) / d.toReal)
  have htarget_pos : 0 < target_pay := by dsimp only [target_pay]; positivity
  let δ_red : ℝ := min (1 / 2) ((target_pay / 3) / ((P.C_red1 + 1) * S ^ d.toNat * V_act_S))
  have hδ_red_pos : 0 < δ_red := lt_min (by norm_num) (by positivity)
  have hδ_red_half : δ_red ≤ 1 / 2 := min_le_left _ _
  let δ_out : ℝ := (target_pay / 3) / (C_t_S * V_act_S)
  have hδ_out_pos : 0 < δ_out := by dsimp only [δ_out]; positivity
  let δ_β : ℝ := (target_pay / 3) / (cw_eff * ((2 : ℝ) * M + 1) ^ d.toNat)
  have hδ_β_pos : 0 < δ_β := by dsimp only [δ_β]; positivity
  -- Obtain `R₀_in` from Section 4–5 and `R_slope` from `rescaled_slope_le_kappa_add_one`:
  obtain ⟨R₀_in, hR₀_in1, hR_fn⟩ :=
    hM_fn M hM20 S (hs₀_ge_base.trans hs₀S) δ_red δ_out δ_β
      hδ_red_pos hδ_red_half hδ_out_pos hδ_β_pos
  obtain ⟨R_slope, hR_slope1, hslope_bound⟩ := rescaled_slope_le_kappa_add_one d hb_pos hb_lt8
  have hA := P.hA
  let R₀ : ℝ := max (max R₀_in (max R_hot R_slope))
    ((4 * 61450 * d.toReal * P.A + 1) / (c_star * b ^ ((d.toReal - 1) / d.toReal)))
  have hR₀_ge1 : 1 ≤ R₀ := (hR₀_in1.trans (le_max_left _ _)).trans (le_max_left _ _)
  refine ⟨R₀, hR₀_ge1, ?_⟩
  intro J hJ hR₀_le q hq hperiod hs₁_Icc m hm_supp η_leaf hη_leaf
  set R := polaronR d (4 / J)
  set s₁ := width d J q
  have hR_ge_in : R₀_in ≤ R :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hR₀_le
  have hR_ge_hot : R_hot ≤ R :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hR₀_le
  have hR_ge_slope : R_slope ≤ R :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hR₀_le
  have hR1 : 1 ≤ R := hR₀_ge1.trans hR₀_le
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hs₁_lo : s₀ ≤ s₁ := hs₁_Icc.1
  have hs₁_hi : s₁ ≤ S := hs₁_Icc.2
  have hs₁_ge1 : 1 ≤ s₁ := hs₀_ge1.trans hs₁_lo
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le zero_lt_one hs₁_ge1
  have hs₁_Icc_base : s₁ ∈ Set.Icc (max s_base Cw) S :=
    ⟨hs₀_ge_base.trans hs₁_lo, hs₁_hi⟩
  have hs₁_Cw : Cw ≤ s₁ := (le_max_right _ _).trans hs₁_Icc_base.1
  have hq_eq : (q : ℝ) = s₁ * R := by
    dsimp only [s₁, width, R]
    exact (div_mul_cancel₀ _ hR_pos.ne').symm
  have h21 : 21 * w * R ≤ (q : ℝ) := by
    rw [hq_eq]
    have h1 : 21 * w ≤ 1000 * w := by linarith only [hw_pos]
    have h2 : 21 * w ≤ s₁ := (h1.trans hCw_lo).trans hs₁_Cw
    exact mul_le_mul_of_nonneg_right h2 hR_pos.le
  have hRq : 4 * R ≤ (q : ℝ) := by
    have h1 : 4 * R ≤ 21 * w * R := by nlinarith only [hw_ge1, hR_pos]
    exact h1.trans h21
  have hm_res_le : R ^ 2 * m ≤ kappaConst d + 1 :=
    hslope_bound hJ hR_ge_slope hm_supp
  -- Verify the four deterministic absorption conditions at `(b, w, M, s₁, R, δ_red, δ_out, δ_β)`:
  have hs₁_hot :
      16 * c_star * ((3 : ℝ) ^ d.toNat + 2) * C_hz ≤ c_hot * s₁ := by
    have h1 : (16 * c_star * ((3 : ℝ) ^ d.toNat + 2) * C_hz) / c_hot ≤ s₁ :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hs₁_lo
    have hm := (div_le_iff₀ hc_hot_pos).mp h1
    linarith only [hm]
  have hcharge_abs : 147456 * Cw ≤ cw_eff * s₁ := by
    have h1 : (147456 * Cw) / cw_eff ≤ s₁ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hs₁_lo
    have hm := (div_le_iff₀ hcw_eff_pos).mp h1
    linarith only [hm]
  have hsurf_s1_quarter :
      61450 * (4 * P.C_red2 / s₁) ≤ (c_star / 4) * b ^ ((d.toReal - 1) / d.toReal) := by
    rcases P.hCred2.eq_or_lt with h0 | hpos_c2
    · rw [← h0]; simp; positivity
    · have h1 : (4 * 61450 * 4 * P.C_red2) / (c_star * b ^ ((d.toReal - 1) / d.toReal)) ≤ s₁ :=
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hs₁_lo
      have hrew : 61450 * (4 * P.C_red2 / s₁) = (61450 * 4 * P.C_red2) / s₁ := by ring
      rw [hrew, div_le_iff₀ hs₁_pos]
      have hm := mul_le_mul_of_nonneg_left h1
        (show 0 ≤ (c_star / 4) * b ^ ((d.toReal - 1) / d.toReal) by positivity)
      have hid : ((c_star / 4) * b ^ ((d.toReal - 1) / d.toReal)) *
          ((4 * 61450 * 4 * P.C_red2) / (c_star * b ^ ((d.toReal - 1) / d.toReal))) =
          61450 * 4 * P.C_red2 := by
        field_simp [hc_star_pos.ne', hb_rpow_pos.ne']
      linarith only [hm, hid]
  have hsurf_R_quarter :
      61450 * (d.toReal * P.A / R) ≤ (c_star / 4) * b ^ ((d.toReal - 1) / d.toReal) := by
    have h1 : (4 * 61450 * d.toReal * P.A + 1) /
        (c_star * b ^ ((d.toReal - 1) / d.toReal)) ≤ R :=
      (le_max_right _ _).trans hR₀_le
    have hrew : 61450 * (d.toReal * P.A / R) = (61450 * d.toReal * P.A) / R := by ring
    rw [hrew, div_le_iff₀ hR_pos]
    have hm := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ (c_star / 4) * b ^ ((d.toReal - 1) / d.toReal) by positivity)
    have hid : ((c_star / 4) * b ^ ((d.toReal - 1) / d.toReal)) *
        ((4 * 61450 * d.toReal * P.A + 1) / (c_star * b ^ ((d.toReal - 1) / d.toReal))) =
        61450 * d.toReal * P.A + 1 / 4 := by
      field_simp [hc_star_pos.ne', hb_rpow_pos.ne']
    linarith only [hm, hid]
  have hsurf_abs :
      61450 * (2 * C₁ * (1 / w + b) + 4 * P.C_red2 / s₁ + d.toReal * P.A / R) ≤
        c_star * b ^ ((d.toReal - 1) / d.toReal) := by
    have hexp : 61450 * (2 * C₁ * (1 / w + b) + 4 * P.C_red2 / s₁ + d.toReal * P.A / R) =
        61450 * (2 * C₁ * (1 / w)) + 61450 * (2 * C₁ * b) +
          61450 * (4 * P.C_red2 / s₁) + 61450 * (d.toReal * P.A / R) := by ring
    linarith only [hexp, hsurf_w_quarter, hsurf_b_quarter, hsurf_s1_quarter, hsurf_R_quarter]
  have hdelta_abs :
      let t_thresh := min (b / 72) (1 / (64 * rhoStarConst d * s₁ ^ d.toNat))
      let C_t := 4 * c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) *
        (1 + 3 / t_thresh) * ((3 : ℝ) ^ d.toNat + 2)
      let C_err := C_t * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) * δ_out +
        cw_eff * ((2 : ℝ) * M + 1) ^ d.toNat * δ_β
      (P.C_red1 * δ_red * s₁ ^ d.toNat *
        (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) + C_err) ≤
        c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) := by
    intro t_thresh C_t C_err
    have hs_pow_le : s₁ ^ d.toNat ≤ S ^ d.toNat := pow_le_pow_left₀ hs₁_pos.le hs₁_hi _
    have hs_p1_le : s₁ ^ (d.toNat - 1) ≤ S ^ (d.toNat - 1) :=
      pow_le_pow_left₀ hs₁_pos.le hs₁_hi _
    have hs_p1_ge1 : (1 : ℝ) ≤ s₁ ^ (d.toNat - 1) := one_le_pow₀ hs₁_ge1
    have hV_le : 4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat ≤ V_act_S := by
      dsimp only [V_act_S]; linarith only [hs_pow_le]
    have ht_ge : t_min_S ≤ t_thresh := by
      refine min_le_min le_rfl ?_
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left hs_pow_le (by positivity))
    have ht_pos : 0 < t_thresh := lt_of_lt_of_le ht_min_pos ht_ge
    have hCt_le : C_t ≤ C_t_S := by
      dsimp only [C_t, C_t_S]
      have hdiv : 1 + 3 / t_thresh ≤ 1 + 3 / t_min_S :=
        add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) ht_min_pos ht_ge)
      have hm1 := mul_le_mul hs_p1_le hdiv (by positivity) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hm1
        (show 0 ≤ 4 * c_star * b ^ ((d.toReal - 1) / d.toReal) by positivity)
      have hm3 := mul_le_mul_of_nonneg_right hm2 (show 0 ≤ (3 : ℝ) ^ d.toNat + 2 by positivity)
      linarith [show (4 * c_star * b ^ ((d.toReal - 1) / d.toReal) *
          (s₁ ^ (d.toNat - 1) * (1 + 3 / t_thresh))) * ((3 : ℝ) ^ d.toNat + 2) =
        4 * c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) *
          (1 + 3 / t_thresh) * ((3 : ℝ) ^ d.toNat + 2) by ring,
        show (4 * c_star * b ^ ((d.toReal - 1) / d.toReal) *
          (S ^ (d.toNat - 1) * (1 + 3 / t_min_S))) * ((3 : ℝ) ^ d.toNat + 2) =
        4 * c_star * b ^ ((d.toReal - 1) / d.toReal) * S ^ (d.toNat - 1) *
          (1 + 3 / t_min_S) * ((3 : ℝ) ^ d.toNat + 2) by ring]
    have hd1 : P.C_red1 * δ_red * s₁ ^ d.toNat *
        (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) ≤ target_pay / 3 := by
      have hδr : δ_red ≤ (target_pay / 3) / ((P.C_red1 + 1) * S ^ d.toNat * V_act_S) :=
        min_le_right _ _
      have ha : P.C_red1 ≤ P.C_red1 + 1 := by linarith
      have hprod1 : P.C_red1 * s₁ ^ d.toNat ≤ (P.C_red1 + 1) * S ^ d.toNat :=
        mul_le_mul ha hs_pow_le (by positivity) (by positivity)
      have hprod2 : (P.C_red1 * s₁ ^ d.toNat) *
          (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) ≤
          ((P.C_red1 + 1) * S ^ d.toNat) * V_act_S :=
        mul_le_mul hprod1 hV_le (by positivity) (by positivity)
      calc
        P.C_red1 * δ_red * s₁ ^ d.toNat *
            (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat)
          = δ_red * ((P.C_red1 * s₁ ^ d.toNat) *
              (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat)) := by ring
        _ ≤ ((target_pay / 3) / ((P.C_red1 + 1) * S ^ d.toNat * V_act_S)) *
              (((P.C_red1 + 1) * S ^ d.toNat) * V_act_S) :=
            mul_le_mul hδr hprod2 (by positivity) (by positivity)
        _ = target_pay / 3 := by
            have hne1 : P.C_red1 + 1 ≠ 0 := by positivity
            have hne2 : S ^ d.toNat ≠ 0 := by positivity
            field_simp [hne1, hne2, hV_act_pos.ne']
    have hd2 : C_t * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) * δ_out ≤
        target_pay / 3 := by
      have hprod : C_t * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) ≤
          C_t_S * V_act_S :=
        mul_le_mul hCt_le hV_le (by positivity) hCt_S_pos.le
      calc
        C_t * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) * δ_out
          ≤ (C_t_S * V_act_S) * δ_out := mul_le_mul_of_nonneg_right hprod hδ_out_pos.le
        _ = target_pay / 3 := by
            dsimp only [δ_out]
            field_simp [hCt_S_pos.ne', hV_act_pos.ne']
    have hd3 : cw_eff * ((2 : ℝ) * M + 1) ^ d.toNat * δ_β = target_pay / 3 := by
      dsimp only [δ_β]
      have hMne : ((2 : ℝ) * M + 1) ^ d.toNat ≠ 0 := by positivity
      field_simp [hcw_eff_pos.ne', hMne]
    have hsum_d : P.C_red1 * δ_red * s₁ ^ d.toNat *
        (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) + C_err ≤ target_pay := by
      dsimp only [C_err]
      linarith only [hd1, hd2, hd3]
    refine hsum_d.trans ?_
    dsimp only [target_pay]
    calc c_star * b ^ ((d.toReal - 1) / d.toReal)
        = (c_star * b ^ ((d.toReal - 1) / d.toReal)) * 1 := (mul_one _).symm
      _ ≤ (c_star * b ^ ((d.toReal - 1) / d.toReal)) * s₁ ^ (d.toNat - 1) :=
          mul_le_mul_of_nonneg_left hs_p1_ge1 (by positivity)
  -- Step 4.7: Take `L → ∞` at fixed `(J, R, q, m)` for the prescribed `LeafBound` tolerance `η_leaf`:
  let ξ_tot : ℝ := η_leaf / (2 * J)
  have hξ_tot_pos : 0 < ξ_tot := by dsimp only [ξ_tot]; positivity
  have hL_bg : ∀ᶠ L : ℕ in atTop, J * ((4 * d.toNat : ℝ) / L) ≤ η_leaf / 2 := by
    have hlim : Tendsto (fun L : ℕ => J * ((4 * d.toNat : ℝ) / (L : ℝ))) atTop (𝓝 0) := by
      have h0 := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul
        (J * (4 * d.toNat : ℝ))
      rw [mul_zero] at h0
      refine h0.congr' (Eventually.of_forall fun L => ?_)
      simp only [Pi.inv_apply, div_eq_mul_inv]
      ring
    filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hη_leaf))] with L hlt
    exact hlt.le
  filter_upwards [hR_fn J hJ hR_ge_in q hq hperiod hs₁_Icc_base m hm_supp ξ_tot hξ_tot_pos,
    hL_bg] with L hL_sec45 hL_err
  intro _ hEven D h hh u f hf_sec hf_adm
  have hL3 : 3 ≤ L := by have := hEven.1; omega
  refine leafFloor_of_normalized (M := M) D u (fun g hg_sec hg_adm hg_nsq => ?_) hf_sec hf_adm
  have hb_div : (8 * b) / 8 = b := by ring
  rw [hb_div] at hg_adm
  obtain ⟨n_σ, W, μ, K, T, β, π_σ, p_raw, p_trunc, π_I, p_rep,
    ε_star, ξ_glue, ξ_red, ξ_one, ξ_T,
    hε_star, hξ_one, hξ_T, hξ_sum, hT, hσ, hcol⟩ :=
    hL_sec45 hEven D h hh u g hg_sec hg_adm hg_nsq
  have hhot_g : ∀ r : Radii M,
      (∀ S_ψ : Finset (Sites d L), S_ψ ⊆ hotZone d L q M R C₂ u g r.1 →
        let Ur := hotCore d L q M R C₂ u g r.1
        c_hot * ∑ Q ∈ hotCubesAt d L q M R C₂ u g r.1, cubeKinetic d R q g Q ≤
          weightedKinetic d R (psiTildeHot q Ur) g -
            (R ^ 2 * m) * weightedOccupation (psiTildeHot q Ur) g -
            P.C_red2 * width d J q ^ (d.toNat - 2) * cubeWeight D J g S_ψ) ∧
      (cubeWeight D J g (hotZone d L q M R C₂ u g r.1) ≤
        C_hz * (width d J q ^ d.toNat)⁻¹ *
          ∑ Q ∈ hotCubesAt d L q M R C₂ u g r.1, cubeKinetic d R q g Q) := by
    intro r
    obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Icc.mp r.2
    refine ⟨fun S_ψ hS => ?_, ?_⟩
    · exact (hhot_thm hL3 hr_lo (by omega : r.1 + 10 ≤ M) D hJ hb_le1 hm_res_le
        hR_ge_hot hs₁_ge1 hg_adm hS).1
    · exact (hhot_thm hL3 hr_lo (by omega : r.1 + 10 ≤ M) D hJ hb_le1 hm_res_le
        hR_ge_hot hs₁_ge1 hg_adm (Finset.Subset.refl _)).2
  have hη_comb : J * ((ξ_glue + ξ_red + ξ_one + ξ_T) + (4 * d.toNat : ℝ) / L) ≤ η_leaf := by
    have h1 : J * (ξ_glue + ξ_red + ξ_one + ξ_T) ≤ η_leaf / 2 := by
      have hm := mul_le_mul_of_nonneg_left hξ_sum hJ.le
      have hid : J * ξ_tot = η_leaf / 2 := by
        dsimp only [ξ_tot]; field_simp [hJ.ne']
      linarith only [hm, hid]
    have hexp : J * ((ξ_glue + ξ_red + ξ_one + ξ_T) + (4 * d.toNat : ℝ) / L) =
        J * (ξ_glue + ξ_red + ξ_one + ξ_T) + J * ((4 * d.toNat : ℝ) / L) := by ring
    linarith only [hexp, h1, hL_err]
  exact absorb_deterministic_unit_leafFloor hEven D W K hM20 hJ rfl hR1 hw_ge1
    hRq h21 P.hA hb_pos hb_le1 hm_supp (by linarith [hC₁]) hC₂_ge1 hCw_pos.le
    P.hC_β hC_hz_pos P.hCred1 P.hCred2 P.hc_T P.hc_pay hc_cell_pos hc_hot_pos
    hδ_red_pos.le hδ_red_half hδ_out_pos.le hδ_β_pos.le hε_star hξ_one hξ_T
    hg_sec hg_adm hg_nsq hT hσ hcol hhot_g hs₁_hot hsurf_abs hcharge_abs htail_abs
    hdelta_abs hη_comb

/-- The full statement, for all correct periods. -/
abbrev Section45Package := Section45For CorrectPeriod

theorem leafLaw_of_section45 (P : Section45Package) : LeafLaw .d3 :=
  leafFor_of_section45 P

/-- For the main conclusions it suffices to supply the package on dyadic base sides. -/
theorem three_dimensional_of_dyadic_sections (P : Section45For dyadicPeriod) :
    JointLaw .d3 ∧ AffineLaw .d3 ∧ LimitingLaw .d3 :=
  three_dimensional_of_dyadic_leaf (leafFor_of_section45 P)

/-- **Full contour-to-main-theorem assembly (`jointLaw_of_read_and_section45`)**:
combining the 3D reading estimates with the 3D finite Section 4–5 package. -/
theorem jointLaw_of_read_and_section45
    (hread : ReadEstimates .d3) (hsec45 : Section45Package) : JointLaw .d3 :=
  joint_of_contours .d3 hread (leafLaw_of_section45 hsec45)

end Step4LeafLaw

end Absorb
end WeakExchange
