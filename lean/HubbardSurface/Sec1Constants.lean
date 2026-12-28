-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Defs
public import HubbardCoexistence.Phys.TheoremThree
public import HubbardCoexistence.Phys.ExchangeDensity

/-!
# Section 1: Constants, Identities (1.1)/(1.7)/(1.8), Particle--Hole Symmetry, and Corollaries 1.2, 1.3, 1.6

Exports `L_one_mul_kappa_rpow_eq_a`, `volume_opt_eq_kappa`, `rhoStar_lt_one`,
`particle_hole_symm`, and the deductions of Corollaries 1.2, 1.3, and 1.6 from Theorem 1.1.
-/

@[expose] public section

noncomputable section

namespace HubbardSurface.Sec1

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface
open scoped BigOperators

/-! ### Positivity and basic algebraic identities for `a`, `L_{1,d}`, `K_d`, `κ_d`, `ρ_*` -/

lemma dim_toReal_pos (d : Dim) : 0 < d.toReal := by
  cases d <;> norm_num [Dim.toReal]

lemma unitBallVol_pos (d : Dim) : 0 < unitBallVol d := by
  cases d <;> unfold unitBallVol <;> positivity

lemma fermiL1_pos (d : Dim) : 0 < fermiL1 d := by
  unfold fermiL1
  have h1 := dim_toReal_pos d
  have h2 := unitBallVol_pos d
  positivity

lemma exchangeDensity_pos (d : Dim) : 0 < exchangeDensity d.toNat := by
  cases d with
  | d2 => exact (HubbardCoexistence.Phys.exchange_density_tendsto 2 (by decide)).2
  | d3 => exact (HubbardCoexistence.Phys.exchange_density_tendsto 3 (by decide)).2

lemma exchangeDensity_eq_boxDensity (d : Dim) :
    exchangeDensity d.toNat = HubbardCoexistence.Phys.ExDensity.boxDensity d.toNat := by
  have h1 := (HubbardCoexistence.Phys.exchange_density_tendsto d.toNat (by cases d <;> decide)).1
  have h2 := HubbardCoexistence.Phys.ExDensity.torus_density_tendsto d.toNat
  have hcongr : (fun n : ℕ => undopedMax (torusGraph d.toNat (2 * n + 4)) /
      ((2 * n + 4 : ℕ) : ℝ) ^ d.toNat) =
    (fun n : ℕ => HubbardCoexistence.Phys.exMax (torusGraph d.toNat (2 * n + 4)) /
      ((2 * n + 4 : ℕ) : ℝ) ^ d.toNat) := by
    funext n
    congr 1
    exact HubbardCoexistence.Phys.undopedMax_eq (torusGraph d.toNat (2 * n + 4))
      (HubbardCoexistence.Phys.torus_bipartite _ _ ⟨n + 2, by omega⟩)
  rw [hcongr] at h1
  exact tendsto_nhds_unique h1 h2

lemma exchangeDensity_le_two_dim (d : Dim) : exchangeDensity d.toNat ≤ 2 * d.toReal := by
  rw [exchangeDensity_eq_boxDensity]
  have hnat : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
  rw [← hnat]
  exact HubbardCoexistence.Phys.ExDensity.boxDensity_le

lemma kappaConst_pos (d : Dim) : 0 < kappaConst d := by
  unfold kappaConst
  exact Real.rpow_pos_of_pos (div_pos (exchangeDensity_pos d) (fermiL1_pos d)) _

lemma rhoStarConst_pos (d : Dim) : 0 < rhoStarConst d := by
  unfold rhoStarConst fermiDensity
  have h1 := unitBallVol_pos d
  have h2 := kappaConst_pos d
  positivity

lemma kinConstK_pos (d : Dim) : 0 < kinConstK d := by
  unfold kinConstK
  have h1 := dim_toReal_pos d
  have h2 := unitBallVol_pos d
  positivity

/-- **Hook E4 (part 1):** `L_{1,d} κ_d^{1 + d/2} = a` (equation (1.8)). -/
theorem L_one_mul_kappa_rpow_eq_a (d : Dim) :
    fermiL1 d * kappaConst d ^ (1 + d.toReal / 2) = exchangeDensity d.toNat := by
  unfold kappaConst
  have ha := exchangeDensity_pos d
  have hL := fermiL1_pos d
  have hd := dim_toReal_pos d
  rw [← Real.rpow_mul (div_nonneg ha.le hL.le)]
  have hexp : 2 / (d.toReal + 2) * (1 + d.toReal / 2) = 1 := by
    field_simp [(show d.toReal + 2 ≠ 0 by linarith)]
    ring
  rw [hexp, Real.rpow_one, mul_div_cancel₀ _ hL.ne']

/-- First identity of (1.8): `(1 + d/2) L_{1,d} κ_d^{d/2} = ρ_*`. -/
theorem one_add_half_d_mul_L_one_eq_rhoStar (d : Dim) :
    (1 + d.toReal / 2) * fermiL1 d * kappaConst d ^ (d.toReal / 2) = rhoStarConst d := by
  unfold rhoStarConst fermiDensity fermiL1
  have hd := dim_toReal_pos d
  have hne : (1 + d.toReal / 2 : ℝ) ≠ 0 := by linarith
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Exact formula `K_d ρ_*^{2/d} = (d / (d + 2)) κ_d`. -/
theorem kinConstK_mul_rhoStar_rpow (d : Dim) :
    kinConstK d * rhoStarConst d ^ ((2 : ℝ) / d.toReal) =
      (d.toReal / (d.toReal + 2)) * kappaConst d := by
  unfold kinConstK rhoStarConst fermiDensity
  have hvol := unitBallVol_pos d
  have hκ := kappaConst_pos d
  have hd := dim_toReal_pos d
  have h2pi : (0 : ℝ) < (2 * Real.pi) ^ d.toNat := by positivity
  rw [Real.mul_rpow (div_nonneg hvol.le h2pi.le) (Real.rpow_nonneg hκ.le _),
    Real.div_rpow hvol.le h2pi.le, ← Real.rpow_mul hκ.le]
  have hκexp : d.toReal / 2 * (2 / d.toReal) = 1 := by field_simp [hd.ne']
  rw [hκexp, Real.rpow_one]
  have hpi_pow : ((2 * Real.pi) ^ d.toNat) ^ ((2 : ℝ) / d.toReal) = (2 * Real.pi) ^ 2 := by
    have hnat : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
    rw [← Real.rpow_natCast, hnat, ← Real.rpow_mul (by positivity)]
    have hexp : d.toReal * (2 / d.toReal) = 2 := by field_simp [hd.ne']
    rw [hexp, Real.rpow_two]
  rw [hpi_pow]
  have hvol_cancel : unitBallVol d ^ (-(2 : ℝ) / d.toReal) * unitBallVol d ^ ((2 : ℝ) / d.toReal) = 1 := by
    rw [← Real.rpow_add hvol]
    have : -(2 : ℝ) / d.toReal + 2 / d.toReal = 0 := by ring
    rw [this, Real.rpow_zero]
  calc (d.toReal / (d.toReal + 2) * (2 * Real.pi) ^ 2 * unitBallVol d ^ (-(2 : ℝ) / d.toReal)) *
        (unitBallVol d ^ ((2 : ℝ) / d.toReal) / (2 * Real.pi) ^ 2 * kappaConst d)
      = (d.toReal / (d.toReal + 2)) * ((2 * Real.pi) ^ 2 / (2 * Real.pi) ^ 2) *
        (unitBallVol d ^ (-(2 : ℝ) / d.toReal) * unitBallVol d ^ ((2 : ℝ) / d.toReal)) *
        kappaConst d := by ring
    _ = (d.toReal / (d.toReal + 2)) * kappaConst d := by
        rw [div_self (by positivity), hvol_cancel, mul_one, mul_one]

/-- Exact formula `a / ρ_* = (2 / (d + 2)) κ_d`. -/
theorem exchangeDensity_div_rhoStar (d : Dim) :
    exchangeDensity d.toNat / rhoStarConst d = (2 / (d.toReal + 2)) * kappaConst d := by
  have hd := dim_toReal_pos d
  have hκ := kappaConst_pos d
  have hL := fermiL1_pos d
  have hρ := rhoStarConst_pos d
  rw [← L_one_mul_kappa_rpow_eq_a d, ← one_add_half_d_mul_L_one_eq_rhoStar d]
  have hsplit : kappaConst d ^ (1 + d.toReal / 2) = kappaConst d * kappaConst d ^ (d.toReal / 2) := by
    rw [Real.rpow_add hκ, Real.rpow_one]
  rw [hsplit]
  have hkp : kappaConst d ^ (d.toReal / 2) ≠ 0 := (Real.rpow_pos_of_pos hκ _).ne'
  field_simp [hL.ne', hkp, (show d.toReal + 2 ≠ 0 by linarith), (show 1 + d.toReal / 2 ≠ 0 by linarith)]
  ring

/-- Equation (1.1): `κ_d = K_d ρ_*^{2/d} + a / ρ_*`. -/
theorem kappa_eq_formula (d : Dim) :
    kappaConst d = kinConstK d * rhoStarConst d ^ ((2 : ℝ) / d.toReal) +
      exchangeDensity d.toNat / rhoStarConst d := by
  rw [kinConstK_mul_rhoStar_rpow, exchangeDensity_div_rhoStar]
  have hd := dim_toReal_pos d
  have hne : d.toReal + 2 ≠ 0 := by linarith
  field_simp [hne]

/-- Equation (1.1): `ρ_* = (a d / (2 K_d))^{d / (d + 2)}`. -/
theorem rhoStar_eq_formula (d : Dim) :
    rhoStarConst d =
      (exchangeDensity d.toNat * d.toReal / (2 * kinConstK d)) ^ (d.toReal / (d.toReal + 2)) := by
  have hd := dim_toReal_pos d
  have hρ := rhoStarConst_pos d
  have hK := kinConstK_pos d
  have ha := exchangeDensity_pos d
  have h1 : kinConstK d * rhoStarConst d ^ ((2 : ℝ) / d.toReal) * 2 =
      d.toReal * (exchangeDensity d.toNat / rhoStarConst d) := by
    rw [kinConstK_mul_rhoStar_rpow, exchangeDensity_div_rhoStar]
    ring
  have h2 : rhoStarConst d ^ ((d.toReal + 2) / d.toReal) =
      exchangeDensity d.toNat * d.toReal / (2 * kinConstK d) := by
    have hexp : (d.toReal + 2) / d.toReal = 1 + 2 / d.toReal := by field_simp [hd.ne']
    rw [hexp, Real.rpow_add hρ, Real.rpow_one]
    rw [eq_div_iff (by positivity : (2 * kinConstK d : ℝ) ≠ 0)]
    have h1' : (rhoStarConst d * rhoStarConst d ^ ((2 : ℝ) / d.toReal)) * (2 * kinConstK d) =
        rhoStarConst d * (kinConstK d * rhoStarConst d ^ ((2 : ℝ) / d.toReal) * 2) := by ring
    rw [h1', h1]
    field_simp [hρ.ne']
  rw [← h2, ← Real.rpow_mul hρ.le]
  have hexp : (d.toReal + 2) / d.toReal * (d.toReal / (d.toReal + 2)) = 1 := by
    field_simp [hd.ne', (show d.toReal + 2 ≠ 0 by linarith)]
  rw [hexp, Real.rpow_one]

/-- Strictly sub-unit optimal density `ρ_* < 1` for `d = 2` and `d = 3`. -/
theorem rhoStar_lt_one (d : Dim) : rhoStarConst d < 1 := by
  rw [rhoStar_eq_formula]
  have hd := dim_toReal_pos d
  have hK := kinConstK_pos d
  have ha_pos := exchangeDensity_pos d
  have ha_le := exchangeDensity_le_two_dim d
  have hbase_lt : exchangeDensity d.toNat * d.toReal / (2 * kinConstK d) < 1 := by
    rw [div_lt_one (by positivity)]
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    cases d with
    | d2 =>
      unfold kinConstK unitBallVol Dim.toReal
      rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
      have hK2 : 2 * ((2 : ℝ) / (2 + 2) * (2 * Real.pi) ^ 2 * Real.pi⁻¹) = 4 * Real.pi := by
        field_simp [Real.pi_pos.ne']; ring
      rw [hK2]
      simp only [Dim.toNat, Dim.toReal] at ha_le ⊢
      linarith
    | d3 =>
      have hcube : (18 : ℝ) ^ 3 < (2 * kinConstK .d3) ^ 3 := by
        have hK3_cube : (2 * kinConstK .d3) ^ 3 = (216 / 125 : ℝ) * 36 * Real.pi ^ 4 := by
          unfold kinConstK unitBallVol Dim.toReal
          have hvol_pos : (0 : ℝ) < 4 * Real.pi / 3 := by positivity
          have hpow3 : ((4 * Real.pi / 3) ^ (-(2 : ℝ) / 3)) ^ (3 : ℕ) = (4 * Real.pi / 3) ^ (-2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hvol_pos.le]
            norm_num
          rw [mul_pow, mul_pow, mul_pow, hpow3,
            show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hvol_pos.le,
            Real.rpow_natCast]
          field_simp [Real.pi_pos.ne']
          ring
        rw [hK3_cube]
        have hpi4 : (3.14 : ℝ) ^ 4 < Real.pi ^ 4 := by gcongr
        nlinarith
      have h18lt : (18 : ℝ) < 2 * kinConstK .d3 := by
        by_contra hle
        push_neg at hle
        have h3 : (2 * kinConstK .d3) ^ 3 ≤ (18 : ℝ) ^ 3 := by gcongr
        linarith
      simp only [Dim.toNat, Dim.toReal] at ha_le ⊢
      linarith
  exact Real.rpow_lt_one (by positivity) hbase_lt (by positivity)

/-- **Hook E4 (part 2):** Strict convexity / Young optimality of the volume energy:
for all `v > 0`, `K_d ρ_*^{2/d} v^{-2/d} + (a / ρ_*) v ≥ κ_d`, with equality iff `v = 1`. -/
theorem volume_opt_eq_kappa (d : Dim) (v : ℝ) (hv : 0 < v) :
    kappaConst d ≤
      kinConstK d * rhoStarConst d ^ ((2 : ℝ) / d.toReal) * v ^ (-(2 : ℝ) / d.toReal) +
        (exchangeDensity d.toNat / rhoStarConst d) * v ∧
    (kinConstK d * rhoStarConst d ^ ((2 : ℝ) / d.toReal) * v ^ (-(2 : ℝ) / d.toReal) +
        (exchangeDensity d.toNat / rhoStarConst d) * v = kappaConst d ↔ v = 1) := by
  rw [kinConstK_mul_rhoStar_rpow, exchangeDensity_div_rhoStar]
  have hd := dim_toReal_pos d
  have hκ := kappaConst_pos d
  set p : ℝ := d.toReal / (d.toReal + 2)
  set q : ℝ := 2 / (d.toReal + 2)
  have hp : 0 < p := by positivity
  have hq : 0 < q := by positivity
  have hpq : p + q = 1 := by
    simp only [p, q]
    field_simp [(show d.toReal + 2 ≠ 0 by linarith)]
  have hgeom : (v ^ (-(2 : ℝ) / d.toReal)) ^ p * v ^ q = 1 := by
    rw [← Real.rpow_mul hv.le, ← Real.rpow_add hv]
    have hexp : -(2 : ℝ) / d.toReal * p + q = 0 := by
      simp only [p, q]
      field_simp [hd.ne', (show d.toReal + 2 ≠ 0 by linarith)]
      ring
    rw [hexp, Real.rpow_zero]
  have hAMGM : 1 ≤ p * v ^ (-(2 : ℝ) / d.toReal) + q * v := by
    rw [← hgeom]
    exact Real.geom_mean_le_arith_mean2_weighted hp.le hq.le
      (Real.rpow_nonneg hv.le _) hv.le hpq
  have hrewrite : p * kappaConst d * v ^ (-(2 : ℝ) / d.toReal) + q * kappaConst d * v =
      kappaConst d * (p * v ^ (-(2 : ℝ) / d.toReal) + q * v) := by ring
  constructor
  · rw [hrewrite]
    nlinarith
  · rw [hrewrite]
    constructor
    · intro heq
      have h1 : p * v ^ (-(2 : ℝ) / d.toReal) + q * v = 1 := by nlinarith
      have h2 : p * v ^ (-(2 : ℝ) / d.toReal) + q * v = (v ^ (-(2 : ℝ) / d.toReal)) ^ p * v ^ q := by
        rw [h1, hgeom]
      have hveq : v ^ (-(2 : ℝ) / d.toReal) = v := by
        have hlog_le : ∀ t : ℝ, 0 < t → Real.log t ≤ t - 1 ∧ (Real.log t = t - 1 ↔ t = 1) := by
          intro t ht
          have h1 := Real.add_one_le_exp (Real.log t)
          rw [Real.exp_log ht] at h1
          refine ⟨by linarith, ⟨fun heq => ?_, fun ht1 => by subst ht1; simp⟩⟩
          by_contra hne
          have hlog_ne : Real.log t ≠ 0 := by
            intro h0
            have := congrArg Real.exp h0
            rw [Real.exp_log ht, Real.exp_zero] at this
            exact hne this
          have hlt := Real.add_one_lt_exp hlog_ne
          rw [Real.exp_log ht] at hlt
          linarith
        have hlog_sum : p * Real.log (v ^ (-(2 : ℝ) / d.toReal)) + q * Real.log v = 0 := by
          rw [Real.log_rpow hv]
          have : p * (-(2 : ℝ) / d.toReal) + q = 0 := by
            simp only [p, q]; field_simp [hd.ne', (show d.toReal + 2 ≠ 0 by linarith)]; ring
          calc p * (-(2 : ℝ) / d.toReal * Real.log v) + q * Real.log v
              = (p * (-(2 : ℝ) / d.toReal) + q) * Real.log v := by ring
            _ = 0 := by rw [this, zero_mul]
        have h1a := (hlog_le (v ^ (-(2 : ℝ) / d.toReal)) (Real.rpow_pos_of_pos hv _)).1
        have h1b := (hlog_le v hv).1
        have hsum_eq : p * (v ^ (-(2 : ℝ) / d.toReal) - 1) + q * (v - 1) = 0 := by
          have : p * v ^ (-(2 : ℝ) / d.toReal) + q * v - (p + q) = 0 := by linarith
          linarith
        have hlog_v_eq : Real.log v = v - 1 := by nlinarith
        have hv1 : v = 1 := (hlog_le v hv).2.mp hlog_v_eq
        subst hv1; simp
      by_contra hne
      have hlog_v : Real.log (v ^ (-(2 : ℝ) / d.toReal)) = Real.log v := congrArg Real.log hveq
      rw [Real.log_rpow hv] at hlog_v
      have hlog0 : Real.log v = 0 := by
        have hcoeff : -(2 : ℝ) / d.toReal - 1 ≠ 0 := by
          cases d <;> norm_num [Dim.toReal]
        have : (-(2 : ℝ) / d.toReal - 1) * Real.log v = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hcoeff
      have := congrArg Real.exp hlog0
      rw [Real.exp_log hv, Real.exp_zero] at this
      exact hne this
    · intro hv1
      subst hv1
      rw [Real.one_rpow, mul_one, mul_one, hpq, mul_one]

/-- Particle--hole symmetry on an even torus: `E_{-h} = E_h` for all `0 ≤ h ≤ N`. -/
theorem particle_hole_symm (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ)
    (hL : IsEvenTorusSize L) (hh : h ≤ torusSites d L) :
    torusEMinus d L U h = torusE d L U h := by
  have hcard : Fintype.card (Site d.toNat L) = torusSites d L :=
    HubbardCoexistence.Phys.card_site d.toNat L
  rw [HubbardCoexistence.Phys.torusE_eq]
  unfold torusEMinus
  rw [HubbardCoexistence.Phys.hubbardEnergy_eq, ← hcard]
  exact HubbardCoexistence.Phys.eHub_particle_hole _
    (HubbardCoexistence.Phys.torus_bipartite _ _ hL.2) U h (hcard.symm ▸ hh)

/-! ### Deductions of Corollaries 1.2, 1.3, and 1.6 from Theorem 1.1 -/

lemma polaronR_inv_sq (d : Dim) {U : ℝ} (hU : 0 < U) :
    polaronR d U ^ (-2 : ℤ) = (polaronR d U ^ 2)⁻¹ := by
  rw [zpow_neg, zpow_two, sq]

lemma corollary_1_2_of_main (d : Dim)
    (hmain : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ < C₀ ∧
      ∀ ζ : ℝ, 0 < ζ → ∃ U_ζ C_ζ : ℝ, 0 < U_ζ ∧ 0 < C_ζ ∧
        ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → U_ζ ≤ U →
          C_ζ * polaronR d U ≤ (L : ℝ) →
          (∀ h : ℕ, 1 ≤ h → h ≤ torusSites d L →
            ∀ Z : ℝ, Z = torusX d L U h ∨ Z = torusY d L U h →
              kappaConst d * (h : ℝ) + c₀ * (h : ℝ) ^ (1 - 1 / d.toReal) - ζ * (h : ℝ) ≤
                polaronR d U ^ 2 * Z) ∧
          (∀ h : ℕ, 1 ≤ h →
            (h : ℝ) < rhoStarConst d * polaronR d U ^ (-d.toReal) * (torusSites d L : ℝ) →
              polaronR d U ^ 2 * torusX d L U h ≤
                kappaConst d * (h : ℝ) + C₀ * (h : ℝ) ^ (1 - 1 / d.toReal) + ζ * (h : ℝ) ∧
              polaronR d U ^ 2 * torusY d L U h ≤
                kappaConst d * (h : ℝ) + C₀ * (h : ℝ) ^ (1 - 1 / d.toReal)))
    (hrho1 : rhoStarConst d < 1)
    (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ U_ζ : ℝ, 0 < U_ζ ∧ ∀ U : ℝ, U_ζ ≤ U →
      ∀ (L h : ℕ → ℕ) [∀ n, NeZero (L n)],
        (∀ n, IsEvenTorusSize (L n)) →
        Tendsto L atTop atTop →
        Tendsto h atTop atTop →
        (∀ n, 1 ≤ h n ∧
          (h n : ℝ) < rhoStarConst d * polaronR d U ^ (-d.toReal) * (torusSites d (L n) : ℝ)) →
        let fX := fun n => polaronR d U ^ 2 * torusX d (L n) U (h n) / (h n : ℝ)
        let fY := fun n => polaronR d U ^ 2 * torusY d (L n) U (h n) / (h n : ℝ)
        (Filter.IsBoundedUnder (· ≤ ·) atTop fX ∧ Filter.IsBoundedUnder (· ≥ ·) atTop fX ∧
          kappaConst d - ζ ≤ Filter.liminf fX atTop ∧
          Filter.liminf fX atTop ≤ Filter.limsup fX atTop ∧
          Filter.limsup fX atTop ≤ kappaConst d + ζ) ∧
        (Filter.IsBoundedUnder (· ≤ ·) atTop fY ∧ Filter.IsBoundedUnder (· ≥ ·) atTop fY ∧
          kappaConst d - ζ ≤ Filter.liminf fY atTop ∧
          Filter.liminf fY atTop ≤ Filter.limsup fY atTop ∧
          Filter.limsup fY atTop ≤ kappaConst d + ζ) := by
  obtain ⟨c₀, C₀, hc₀, hcC, hthm⟩ := hmain
  obtain ⟨U₁, C₁, hU₁, hC₁, hbound⟩ := hthm (ζ / 2) (by positivity)
  refine ⟨max U₁ 4, lt_max_of_lt_left hU₁, fun U hU L h _ hL hLtop hhtop hh => ?_⟩
  have hU_ge4 : 4 ≤ U := (le_max_right _ _).trans hU
  have hU_pos : 0 < U := by linarith
  have hR_ge1 : 1 ≤ polaronR d U := by
    unfold polaronR exchangeJ
    rw [show -(1 : ℝ) / (d.toReal + 2) = -((1 : ℝ) / (d.toReal + 2)) by ring,
      Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    exact Real.one_le_rpow (by rw [le_div_iff₀ (by norm_num)]; linarith) (by have := dim_toReal_pos d; positivity)
  have hR_neg_le1 : polaronR d U ^ (-d.toReal) ≤ 1 := by
    rw [Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hR_ge1 (dim_toReal_pos d).le)
  have hhN : ∀ n, h n ≤ torusSites d (L n) := fun n => by
    have hlt := (hh n).2
    have hle : rhoStarConst d * polaronR d U ^ (-d.toReal) * (torusSites d (L n) : ℝ) ≤
        (torusSites d (L n) : ℝ) := by
      have hprod : rhoStarConst d * polaronR d U ^ (-d.toReal) ≤ 1 := by
        calc rhoStarConst d * polaronR d U ^ (-d.toReal)
            ≤ rhoStarConst d * 1 := mul_le_mul_of_nonneg_left hR_neg_le1 (rhoStarConst_pos d).le
          _ ≤ 1 := by linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (torusSites d (L n))]
    have hlt' : (h n : ℝ) < (torusSites d (L n) : ℝ) := lt_of_lt_of_le hlt hle
    exact_mod_cast hlt'.le
  have hC₀_pos : 0 < C₀ := lt_trans hc₀ hcC
  have hev_L : ∀ᶠ n in atTop, C₁ * polaronR d U ≤ (L n : ℝ) := by
    filter_upwards [hLtop.eventually_ge_atTop (Nat.ceil (C₁ * polaronR d U))] with n hn
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hev_h : ∀ᶠ n in atTop, C₀ * (h n : ℝ) ^ (-(1 : ℝ) / d.toReal) ≤ ζ / 2 := by
    let H₀ : ℕ := Nat.ceil ((2 * C₀ / ζ) ^ d.toReal) + 1
    filter_upwards [hhtop.eventually_ge_atTop H₀] with n hn
    have hn_pos : (0 : ℝ) < (h n : ℝ) := by exact_mod_cast (hh n).1
    have hge : (2 * C₀ / ζ) ^ d.toReal ≤ (h n : ℝ) := by
      have h1 : Nat.ceil ((2 * C₀ / ζ) ^ d.toReal) ≤ h n := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hpow := Real.rpow_le_rpow (by positivity) hge (by have := dim_toReal_pos d; positivity : 0 ≤ (1 : ℝ) / d.toReal)
    rw [← Real.rpow_mul (by positivity)] at hpow
    have hexp : d.toReal * (1 / d.toReal) = 1 := by have := dim_toReal_pos d; field_simp [this.ne']
    rw [hexp, Real.rpow_one] at hpow
    rw [show -(1 : ℝ) / d.toReal = -((1 : ℝ) / d.toReal) by ring, Real.rpow_neg hn_pos.le]
    have hinv : ((h n : ℝ) ^ ((1 : ℝ) / d.toReal))⁻¹ ≤ (2 * C₀ / ζ)⁻¹ :=
      inv_anti₀ (by positivity) hpow
    calc C₀ * ((h n : ℝ) ^ ((1 : ℝ) / d.toReal))⁻¹
        ≤ C₀ * (2 * C₀ / ζ)⁻¹ := mul_le_mul_of_nonneg_left hinv hC₀_pos.le
      _ = ζ / 2 := by field_simp [hC₀_pos.ne', hζ.ne']
  have hcore : ∀ (f : ℕ → ℝ),
      (∀ᶠ n in atTop, kappaConst d - ζ ≤ f n ∧ f n ≤ kappaConst d + ζ) →
      Filter.IsBoundedUnder (· ≤ ·) atTop f ∧ Filter.IsBoundedUnder (· ≥ ·) atTop f ∧
        kappaConst d - ζ ≤ Filter.liminf f atTop ∧
        Filter.liminf f atTop ≤ Filter.limsup f atTop ∧
        Filter.limsup f atTop ≤ kappaConst d + ζ := by
    intro f hf
    have hbu : Filter.IsBoundedUnder (· ≤ ·) atTop f := ⟨kappaConst d + ζ, hf.mono fun _ h => h.2⟩
    have hbl : Filter.IsBoundedUnder (· ≥ ·) atTop f := ⟨kappaConst d - ζ, hf.mono fun _ h => h.1⟩
    refine ⟨hbu, hbl, ?_, Filter.liminf_le_limsup hbu hbl, ?_⟩
    · exact Filter.le_liminf_of_le (by exact hbu.isCoboundedUnder_ge) (hf.mono fun _ h => h.1)
    · exact Filter.limsup_le_of_le (by exact hbl.isCoboundedUnder_le) (hf.mono fun _ h => h.2)
  have hsub : ∀ n : ℕ, 1 ≤ h n → (h n : ℝ) ^ (1 - 1 / d.toReal) / (h n : ℝ) =
      (h n : ℝ) ^ (-(1 : ℝ) / d.toReal) := fun n hn => by
    have hpos : (0 : ℝ) < (h n : ℝ) := by exact_mod_cast hn
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hpos]
    congr 1; ring
  constructor
  · refine hcore _ ?_
    filter_upwards [hev_L, hev_h] with n hnL hnh
    have hb := hbound (L n) U (hL n) ((le_max_left _ _).trans hU) hnL
    have hlow := hb.1 (h n) (hh n).1 (hhN n) (torusX d (L n) U (h n)) (Or.inl rfl)
    have hup := (hb.2 (h n) (hh n).1 (hh n).2).1
    have hpos : (0 : ℝ) < (h n : ℝ) := by exact_mod_cast (hh n).1
    have h1 : 0 ≤ c₀ * (h n : ℝ) ^ (1 - 1 / d.toReal) := by positivity
    constructor
    · rw [le_div_iff₀ hpos]; nlinarith
    · rw [div_le_iff₀ hpos]
      have hCbound : C₀ * (h n : ℝ) ^ (1 - 1 / d.toReal) ≤ (ζ / 2) * (h n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hnh hpos.le
        rw [mul_assoc, ← hsub n (hh n).1, div_mul_cancel₀ _ hpos.ne'] at hmul
        exact hmul
      linarith
  · refine hcore _ ?_
    filter_upwards [hev_L, hev_h] with n hnL hnh
    have hb := hbound (L n) U (hL n) ((le_max_left _ _).trans hU) hnL
    have hlow := hb.1 (h n) (hh n).1 (hhN n) (torusY d (L n) U (h n)) (Or.inr rfl)
    have hup := (hb.2 (h n) (hh n).1 (hh n).2).2
    have hpos : (0 : ℝ) < (h n : ℝ) := by exact_mod_cast (hh n).1
    have h1 : 0 ≤ c₀ * (h n : ℝ) ^ (1 - 1 / d.toReal) := by positivity
    constructor
    · rw [le_div_iff₀ hpos]; nlinarith
    · rw [div_le_iff₀ hpos]
      have hCbound : C₀ * (h n : ℝ) ^ (1 - 1 / d.toReal) ≤ (ζ / 2) * (h n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hnh hpos.le
        rw [mul_assoc, ← hsub n (hh n).1, div_mul_cancel₀ _ hpos.ne'] at hmul
        exact hmul
      linarith

lemma corollary_1_3_of_main (d : Dim)
    (hmain : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ < C₀ ∧
      ∀ ζ : ℝ, 0 < ζ → ∃ U_ζ C_ζ : ℝ, 0 < U_ζ ∧ 0 < C_ζ ∧
        ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → U_ζ ≤ U →
          C_ζ * polaronR d U ≤ (L : ℝ) →
          (∀ h : ℕ, 1 ≤ h → h ≤ torusSites d L →
            ∀ Z : ℝ, Z = torusX d L U h ∨ Z = torusY d L U h →
              kappaConst d * (h : ℝ) + c₀ * (h : ℝ) ^ (1 - 1 / d.toReal) - ζ * (h : ℝ) ≤
                polaronR d U ^ 2 * Z) ∧
          (∀ h : ℕ, 1 ≤ h →
            (h : ℝ) < rhoStarConst d * polaronR d U ^ (-d.toReal) * (torusSites d L : ℝ) →
              polaronR d U ^ 2 * torusX d L U h ≤
                kappaConst d * (h : ℝ) + C₀ * (h : ℝ) ^ (1 - 1 / d.toReal) + ζ * (h : ℝ) ∧
              polaronR d U ^ 2 * torusY d L U h ≤
                kappaConst d * (h : ℝ) + C₀ * (h : ℝ) ^ (1 - 1 / d.toReal)))
    (hrho1 : rhoStarConst d < 1) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ < C₀ ∧
      ∀ (j : ℕ), 1 ≤ j →
        ∀ (L : ℕ → ℕ) [∀ n, NeZero (L n)] (U : ℕ → ℝ),
          (∀ n, IsEvenTorusSize (L n)) →
          (∀ n, 0 < U n) →
          Tendsto (fun n => polaronR d (U n)) atTop atTop →
          Tendsto (fun n => (L n : ℝ) / polaronR d (U n)) atTop atTop →
          let fX := fun n => polaronR d (U n) ^ 2 * torusX d (L n) (U n) j
          let fY := fun n => polaronR d (U n) ^ 2 * torusY d (L n) (U n) j
          (Filter.IsBoundedUnder (· ≤ ·) atTop fX ∧ Filter.IsBoundedUnder (· ≥ ·) atTop fX ∧
            kappaConst d * (j : ℝ) + c₀ * (j : ℝ) ^ (1 - 1 / d.toReal) ≤ Filter.liminf fX atTop ∧
            Filter.liminf fX atTop ≤ Filter.limsup fX atTop ∧
            Filter.limsup fX atTop ≤ kappaConst d * (j : ℝ) + C₀ * (j : ℝ) ^ (1 - 1 / d.toReal)) ∧
          (Filter.IsBoundedUnder (· ≤ ·) atTop fY ∧ Filter.IsBoundedUnder (· ≥ ·) atTop fY ∧
            kappaConst d * (j : ℝ) + c₀ * (j : ℝ) ^ (1 - 1 / d.toReal) ≤ Filter.liminf fY atTop ∧
            Filter.liminf fY atTop ≤ Filter.limsup fY atTop ∧
            Filter.limsup fY atTop ≤ kappaConst d * (j : ℝ) + C₀ * (j : ℝ) ^ (1 - 1 / d.toReal)) := by
  obtain ⟨c₀, C₀, hc₀, hcC, hthm⟩ := hmain
  refine ⟨c₀, C₀, hc₀, hcC, fun j hj L _ U hL hU hRtop hLRtop => ?_⟩
  have hUtop : Tendsto U atTop atTop := by
    rw [Filter.tendsto_atTop_atTop] at hRtop ⊢
    intro M
    let B : ℝ := max 1 ((max M 4 / 4) ^ ((1 : ℝ) / (d.toReal + 2)))
    obtain ⟨N, hN⟩ := hRtop B
    refine ⟨N, fun n hn => ?_⟩
    have hRn : B ≤ polaronR d (U n) := hN n hn
    have hRpos : 0 < polaronR d (U n) := polaronR_pos d (hU n)
    have hUeq : U n = 4 * polaronR d (U n) ^ (d.toReal + 2) := by
      unfold polaronR exchangeJ
      rw [← Real.rpow_mul (div_nonneg (by norm_num) (hU n).le)]
      have hexp : -(1 : ℝ) / (d.toReal + 2) * (d.toReal + 2) = -1 := by
        have := dim_toReal_pos d; field_simp [(show d.toReal + 2 ≠ 0 by linarith)]
      rw [hexp, Real.rpow_neg_one, inv_div]
      field_simp
    have hBge : (max M 4 / 4) ^ ((1 : ℝ) / (d.toReal + 2)) ≤ polaronR d (U n) :=
      (le_max_right _ _).trans hRn
    have hpow := Real.rpow_le_rpow (by positivity) hBge (by have := dim_toReal_pos d; positivity : 0 ≤ d.toReal + 2)
    rw [← Real.rpow_mul (by positivity)] at hpow
    have hexp : (1 : ℝ) / (d.toReal + 2) * (d.toReal + 2) = 1 := by
      have := dim_toReal_pos d; field_simp [(show d.toReal + 2 ≠ 0 by linarith)]
    rw [hexp, Real.rpow_one] at hpow
    rw [hUeq]
    have : max M 4 ≤ 4 * polaronR d (U n) ^ (d.toReal + 2) := by linarith
    exact (le_max_left M 4).trans this
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hev_small : ∀ᶠ n in atTop,
      j ≤ torusSites d (L n) ∧
      (j : ℝ) < rhoStarConst d * polaronR d (U n) ^ (-d.toReal) * (torusSites d (L n) : ℝ) := by
    let Mj : ℝ := ((j : ℝ) / rhoStarConst d) ^ ((1 : ℝ) / d.toReal) + 1
    filter_upwards [hLRtop.eventually_ge_atTop Mj, hRtop.eventually_ge_atTop 1] with n hnLR hnR
    have hRpos : 0 < polaronR d (U n) := polaronR_pos d (hU n)
    have hLRpos : 0 < (L n : ℝ) / polaronR d (U n) := by
      have : 0 < Mj := by have := rhoStarConst_pos d; positivity
      linarith
    have hpow : (j : ℝ) / rhoStarConst d < ((L n : ℝ) / polaronR d (U n)) ^ d.toReal := by
      have hlt : ((j : ℝ) / rhoStarConst d) ^ ((1 : ℝ) / d.toReal) < (L n : ℝ) / polaronR d (U n) := by
        linarith
      have h := Real.rpow_lt_rpow (by have := rhoStarConst_pos d; positivity) hlt (dim_toReal_pos d)
      rw [← Real.rpow_mul (by have := rhoStarConst_pos d; positivity)] at h
      have hexp : (1 : ℝ) / d.toReal * d.toReal = 1 := by have := dim_toReal_pos d; field_simp [this.ne']
      rwa [hexp, Real.rpow_one] at h
    have hrewrite : rhoStarConst d * polaronR d (U n) ^ (-d.toReal) * (torusSites d (L n) : ℝ) =
        rhoStarConst d * ((L n : ℝ) / polaronR d (U n)) ^ d.toReal := by
      unfold torusSites
      have hnat : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
      rw [Nat.cast_pow, ← Real.rpow_natCast, hnat, Real.div_rpow (Nat.cast_nonneg _) hRpos.le,
        Real.rpow_neg hRpos.le]
      ring
    have hlt2 : (j : ℝ) < rhoStarConst d * polaronR d (U n) ^ (-d.toReal) * (torusSites d (L n) : ℝ) := by
      rw [hrewrite, ← div_lt_iff₀' (rhoStarConst_pos d)]
      exact hpow
    have hRneg1 : polaronR d (U n) ^ (-d.toReal) ≤ 1 := by
      rw [Real.rpow_neg hRpos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hnR (dim_toReal_pos d).le)
    have hjN : (j : ℝ) ≤ (torusSites d (L n) : ℝ) := by
      have hprod : rhoStarConst d * polaronR d (U n) ^ (-d.toReal) ≤ 1 := by
        calc rhoStarConst d * polaronR d (U n) ^ (-d.toReal)
            ≤ rhoStarConst d * 1 := mul_le_mul_of_nonneg_left hRneg1 (rhoStarConst_pos d).le
          _ ≤ 1 := by linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (torusSites d (L n))]
    exact ⟨by exact_mod_cast hjN, hlt2⟩
  have hzeta_ev : ∀ ζ : ℝ, 0 < ζ → ∀ᶠ n in atTop,
      (kappaConst d * (j : ℝ) + c₀ * (j : ℝ) ^ (1 - 1 / d.toReal) - ζ * (j : ℝ) ≤
        polaronR d (U n) ^ 2 * torusX d (L n) (U n) j ∧
       polaronR d (U n) ^ 2 * torusX d (L n) (U n) j ≤
        kappaConst d * (j : ℝ) + C₀ * (j : ℝ) ^ (1 - 1 / d.toReal) + ζ * (j : ℝ)) ∧
      (kappaConst d * (j : ℝ) + c₀ * (j : ℝ) ^ (1 - 1 / d.toReal) - ζ * (j : ℝ) ≤
        polaronR d (U n) ^ 2 * torusY d (L n) (U n) j ∧
       polaronR d (U n) ^ 2 * torusY d (L n) (U n) j ≤
        kappaConst d * (j : ℝ) + C₀ * (j : ℝ) ^ (1 - 1 / d.toReal) + ζ * (j : ℝ)) := by
    intro ζ hζ
    obtain ⟨U_ζ, C_ζ, _, _, hb⟩ := hthm ζ hζ
    filter_upwards [hev_small, hUtop.eventually_ge_atTop U_ζ, hLRtop.eventually_ge_atTop C_ζ]
      with n ⟨hjN, hjlt⟩ hnU hnLR
    have hRpos := polaronR_pos d (hU n)
    have hLge : C_ζ * polaronR d (U n) ≤ (L n : ℝ) := (le_div_iff₀ hRpos).mp hnLR
    have hbn := hb (L n) (U n) (hL n) hnU hLge
    exact ⟨⟨hbn.1 j hj hjN _ (Or.inl rfl), (hbn.2 j hj hjlt).1⟩,
      ⟨hbn.1 j hj hjN _ (Or.inr rfl), (hbn.2 j hj hjlt).2.trans (by linarith [mul_pos hζ hjpos])⟩⟩
  have hfinish : ∀ (f : ℕ → ℝ),
      (∀ ζ > 0, ∀ᶠ n in atTop,
        kappaConst d * (j : ℝ) + c₀ * (j : ℝ) ^ (1 - 1 / d.toReal) - ζ * (j : ℝ) ≤ f n ∧
        f n ≤ kappaConst d * (j : ℝ) + C₀ * (j : ℝ) ^ (1 - 1 / d.toReal) + ζ * (j : ℝ)) →
      Filter.IsBoundedUnder (· ≤ ·) atTop f ∧ Filter.IsBoundedUnder (· ≥ ·) atTop f ∧
        kappaConst d * (j : ℝ) + c₀ * (j : ℝ) ^ (1 - 1 / d.toReal) ≤ Filter.liminf f atTop ∧
        Filter.liminf f atTop ≤ Filter.limsup f atTop ∧
        Filter.limsup f atTop ≤ kappaConst d * (j : ℝ) + C₀ * (j : ℝ) ^ (1 - 1 / d.toReal) := by
    intro f hf
    have h1 := hf 1 one_pos
    have hbu : Filter.IsBoundedUnder (· ≤ ·) atTop f := ⟨_, h1.mono fun _ h => h.2⟩
    have hbl : Filter.IsBoundedUnder (· ≥ ·) atTop f := ⟨_, h1.mono fun _ h => h.1⟩
    refine ⟨hbu, hbl, ?_, Filter.liminf_le_limsup hbu hbl, ?_⟩
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hle := Filter.le_liminf_of_le hbu.isCoboundedUnder_ge ((hf (ε / (j : ℝ)) (div_pos hε hjpos)).mono fun _ h => h.1)
      rw [div_mul_cancel₀ _ hjpos.ne'] at hle
      linarith
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hle := Filter.limsup_le_of_le hbl.isCoboundedUnder_le ((hf (ε / (j : ℝ)) (div_pos hε hjpos)).mono fun _ h => h.2)
      rw [div_mul_cancel₀ _ hjpos.ne'] at hle
      linarith
  exact ⟨hfinish _ fun ζ hζ => (hzeta_ev ζ hζ).mono fun _ h => h.1,
    hfinish _ fun ζ hζ => (hzeta_ev ζ hζ).mono fun _ h => h.2⟩

lemma corollary_1_6_of_fixed (d : Dim)
    (hfixed : ∀ ζ > 0, ∃ U_ζ : ℝ, 0 < U_ζ ∧ ∀ U : ℝ, U_ζ ≤ U →
      ∀ (L h : ℕ → ℕ) [∀ n, NeZero (L n)],
        (∀ n, IsEvenTorusSize (L n)) →
        Tendsto L atTop atTop →
        Tendsto h atTop atTop →
        (∀ n, 1 ≤ h n ∧
          (h n : ℝ) < rhoStarConst d * polaronR d U ^ (-d.toReal) * (torusSites d (L n) : ℝ)) →
        let fX := fun n => polaronR d U ^ 2 * torusX d (L n) U (h n) / (h n : ℝ)
        (Filter.IsBoundedUnder (· ≤ ·) atTop fX ∧ Filter.IsBoundedUnder (· ≥ ·) atTop fX ∧
          kappaConst d - ζ ≤ Filter.liminf fX atTop ∧
          Filter.liminf fX atTop ≤ Filter.limsup fX atTop ∧
          Filter.limsup fX atTop ≤ kappaConst d + ζ))
    (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ U_ζ : ℝ, 0 < U_ζ ∧ ∀ U : ℝ, U_ζ ≤ U →
      ∀ (L h : ℕ → ℕ) [∀ n, NeZero (L n)],
        (∀ n, IsEvenTorusSize (L n)) →
        Tendsto L atTop atTop →
        Tendsto h atTop atTop →
        Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 0) →
        ∀ᶠ n : ℕ in atTop,
          |(torusE d (L n) U (h n) + torusEMinus d (L n) U (h n) - 2 * torusE d (L n) U 0) /
              (h n : ℝ) -
            (U - 4 * d.toReal + 2 * kappaConst d * polaronR d U ^ (-2 : ℤ))| ≤
            3 * ζ * polaronR d U ^ (-2 : ℤ) := by
  obtain ⟨U_ζ, hU_ζ, hfix⟩ := hfixed ζ hζ
  refine ⟨U_ζ, hU_ζ, fun U hU L h _ hL hLtop hhtop hδ0 => ?_⟩
  have hUpos : 0 < U := lt_of_lt_of_le hU_ζ hU
  have hRpos : 0 < polaronR d U := polaronR_pos d hUpos
  have hcpos : 0 < rhoStarConst d * polaronR d U ^ (-d.toReal) := by
    have := rhoStarConst_pos d; positivity
  have hev : ∀ᶠ n in atTop, 1 ≤ h n ∧ h n ≤ torusSites d (L n) ∧
      (h n : ℝ) < rhoStarConst d * polaronR d U ^ (-d.toReal) * (torusSites d (L n) : ℝ) := by
    filter_upwards [hhtop.eventually_ge_atTop 1,
      (Metric.tendsto_atTop.mp hδ0) (min 1 (rhoStarConst d * polaronR d U ^ (-d.toReal)))
        (lt_min one_pos hcpos) |>.elim fun N hN =>
          Filter.eventually_ge_atTop N |>.mono fun n hn => hN n hn] with n hn1 hnd
    have hNpos : (0 : ℝ) < (torusSites d (L n) : ℝ) := by
      unfold torusSites; exact_mod_cast pow_pos (NeZero.pos (L n)) _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold holeDensity; exact div_nonneg (Nat.cast_nonneg _) hNpos.le)] at hnd
    have hlt1 : holeDensity d (L n) (h n) < 1 := lt_of_lt_of_le hnd (min_le_left _ _)
    have hlt2 : holeDensity d (L n) (h n) < rhoStarConst d * polaronR d U ^ (-d.toReal) :=
      lt_of_lt_of_le hnd (min_le_right _ _)
    unfold holeDensity at hlt1 hlt2
    rw [div_lt_iff₀ hNpos] at hlt1 hlt2
    exact ⟨hn1, by exact_mod_cast (by linarith : (h n : ℝ) ≤ (torusSites d (L n) : ℝ)), hlt2⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let L' : ℕ → ℕ := fun k => L (k + N₀)
  let h' : ℕ → ℕ := fun k => h (k + N₀)
  have hfix' := hfix U hU L' h' (fun k => hL (k + N₀))
    (hLtop.comp (tendsto_add_atTop_nat N₀))
    (hhtop.comp (tendsto_add_atTop_nat N₀))
    (fun k => ⟨(hN₀ (k + N₀) (by omega)).1, (hN₀ (k + N₀) (by omega)).2.2⟩)
  obtain ⟨hbu, hbl, hli, -, hls⟩ := hfix'
  have hev_lo : ∀ᶠ k in atTop,
      kappaConst d - (3 / 2 : ℝ) * ζ <
        polaronR d U ^ 2 * torusX d (L' k) U (h' k) / (h' k : ℝ) :=
    Filter.eventually_lt_of_lt_liminf (by linarith) hbl
  have hev_hi : ∀ᶠ k in atTop,
      polaronR d U ^ 2 * torusX d (L' k) U (h' k) / (h' k : ℝ) <
        kappaConst d + (3 / 2 : ℝ) * ζ :=
    Filter.eventually_lt_of_limsup_lt (by linarith) hbu
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hev_lo.and hev_hi)
  refine Filter.eventually_atTop.mpr ⟨N₀ + K₁, fun n hn => ?_⟩
  have hk := hK₁ (n - N₀) (by omega)
  have hidx : n - N₀ + N₀ = n := by omega
  simp only [L', h', hidx] at hk
  have hhN := (hN₀ n (by omega)).2.1
  have hh1 := (hN₀ n (by omega)).1
  have hhpos : (0 : ℝ) < (h n : ℝ) := by exact_mod_cast hh1
  have hph : torusEMinus d (L n) U (h n) = torusE d (L n) U (h n) :=
    particle_hole_symm d (L n) U (h n) (hL n) hhN
  have hRsq : 0 < polaronR d U ^ 2 := sq_pos_of_pos hRpos
  have hdiff :
      (torusE d (L n) U (h n) + torusEMinus d (L n) U (h n) - 2 * torusE d (L n) U 0) / (h n : ℝ) -
        (U - 4 * d.toReal + 2 * kappaConst d * polaronR d U ^ (-2 : ℤ)) =
      2 * (polaronR d U ^ 2 * torusX d (L n) U (h n) / (h n : ℝ) - kappaConst d) *
        polaronR d U ^ (-2 : ℤ) := by
    rw [hph, polaronR_inv_sq d hUpos]
    unfold torusX HubbardCoexistence.excessX
    field_simp [hhpos.ne', hRsq.ne']
    ring
  rw [hdiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by rw [polaronR_inv_sq d hUpos]; positivity : (0 : ℝ) < polaronR d U ^ (-2 : ℤ))]
  have habs : |polaronR d U ^ 2 * torusX d (L n) U (h n) / (h n : ℝ) - kappaConst d| ≤ (3 / 2 : ℝ) * ζ :=
    abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hinv_pos : 0 ≤ polaronR d U ^ (-2 : ℤ) := by rw [polaronR_inv_sq d hUpos]; positivity
  nlinarith

end HubbardSurface.Sec1
