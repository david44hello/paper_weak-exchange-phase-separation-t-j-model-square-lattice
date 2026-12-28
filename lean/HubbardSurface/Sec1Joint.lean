-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Sec5Main

/-!
# Shared constants in the energy bounds and the full range of limiting densities

We choose the constants simultaneously for Theorem 1.1 and Corollaries 1.2, 1.3 and 1.6.
The density construction includes both endpoints of the closed interval in Corollary 1.2.
-/

@[expose] public section
noncomputable section
namespace HubbardSurface.Sec1

open Filter Topology HubbardCoexistence HubbardFerro

/-- The upper cutoff on hole density is physical as soon as `U ≥ 4`. -/
lemma density_cutoff_le_one (d : Dim) (U : ℝ) (hU : 4 ≤ U) :
    rhoStarConst d * polaronR d U ^ (-d.toReal) ≤ 1 := by
  have hUpos : 0 < U := by linarith
  have hR : 1 ≤ polaronR d U := by
    unfold polaronR exchangeJ
    rw [show -(1 : ℝ) / (d.toReal + 2) = -((1 : ℝ) / (d.toReal + 2)) by ring,
      Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    exact Real.one_le_rpow (by rw [le_div_iff₀ (by norm_num)]; linarith)
      (by have := dim_toReal_pos d; positivity)
  rw [Real.rpow_neg (by linarith)]
  exact (mul_le_of_le_one_right (rhoStarConst_pos d).le
    (inv_le_one_of_one_le₀ (Real.one_le_rpow hR (dim_toReal_pos d).le))).trans
      (rhoStar_lt_one d).le

/-- Corollary 1.2, last sentence. Use at least L holes to force divergence even at zero
density. Subtract one before rounding down to keep the upper endpoint strictly admissible. -/
theorem corollary_1_2_densities (d : Dim) (U : ℝ) (hU : 4 ≤ U)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ rhoStarConst d * polaronR d U ^ (-d.toReal)) :
    ∃ L h : ℕ → ℕ, Tendsto L atTop atTop ∧ Tendsto h atTop atTop ∧
      (∀ n, IsEvenTorusSize (L n) ∧ 1 ≤ h n ∧ h n ≤ torusSites d (L n) ∧
        (h n : ℝ) < rhoStarConst d * polaronR d U ^ (-d.toReal) * (torusSites d (L n) : ℝ)) ∧
      Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 δ) := by
  let a := rhoStarConst d * polaronR d U ^ (-d.toReal)
  have ha : 0 < a := mul_pos (rhoStarConst_pos d)
    (Real.rpow_pos_of_pos (polaronR_pos d (by linarith : 0 < U)) _)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / a)
  let L (n : ℕ) := 2 * (n + k + 2)
  let N (n : ℕ) := (torusSites d (L n) : ℝ)
  let target (n : ℕ) := max (L n : ℝ) (δ * N n - 1)
  let h (n : ℕ) := ⌊target n⌋₊
  have size (n : ℕ) : IsEvenTorusSize (L n) :=
    ⟨by unfold L; omega, ⟨n + k + 2, by unfold L; omega⟩⟩
  have side (n : ℕ) : 4 ≤ (L n : ℝ) := by exact_mod_cast (size n).1
  have area (n : ℕ) : (L n : ℝ) ^ 2 ≤ N n := by
    unfold N torusSites
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ (by linarith [side n]) (by cases d <;> decide)
  have hN (n : ℕ) : 0 < N n := by nlinarith [side n, area n]
  have low (n : ℕ) : L n ≤ h n := Nat.le_floor (le_max_left _ _)
  have high (n : ℕ) : (h n : ℝ) ≤ target n :=
    Nat.floor_le (le_trans (Nat.cast_nonneg _) (le_max_left _ _))
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n => by
    change n ≤ L n
    unfold L
    omega) tendsto_id
  refine ⟨L, h, hL, tendsto_atTop_mono low hL, ?_, ?_⟩
  · intro n
    have hstrict : (h n : ℝ) < a * N n := by
      refine lt_of_le_of_lt (high n) (max_lt ?_ ?_)
      · have hkL : (k : ℝ) ≤ L n := by exact_mod_cast (by unfold L; omega : k ≤ L n)
        have hlarge := (div_lt_iff₀ ha).mp (hk.trans_le hkL)
        calc
          (L n : ℝ) < (L n : ℝ) * a * L n := by
            simpa only [one_mul] using mul_lt_mul_of_pos_right hlarge (by linarith [side n] : 0 < (L n : ℝ))
          _ = a * (L n : ℝ) ^ 2 := by ring
          _ ≤ a * N n := mul_le_mul_of_nonneg_left (area n) ha.le
      · exact (sub_lt_self _ one_pos).trans_le (mul_le_mul_of_nonneg_right hδ' (hN n).le)
    have hn : (h n : ℝ) ≤ (torusSites d (L n) : ℝ) :=
      hstrict.le.trans (mul_le_of_le_one_left (hN n).le (density_cutoff_le_one d U hU))
    exact ⟨size n, le_trans (by have := (size n).1; omega : 1 ≤ L n) (low n),
      by exact_mod_cast hn, hstrict⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hL' : Tendsto (fun n => (L n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hL
    filter_upwards [hL'.eventually_gt_atTop (1 / ε)] with n hn
    have hlarge := (div_lt_iff₀ hε).mp hn
    have hbig : (L n : ℝ) < ε * N n := by
      calc
        (L n : ℝ) < (L n : ℝ) * ε * L n := by
          simpa only [one_mul] using mul_lt_mul_of_pos_right hlarge (by linarith [side n] : 0 < (L n : ℝ))
        _ = ε * (L n : ℝ) ^ 2 := by ring
        _ ≤ ε * N n := mul_le_mul_of_nonneg_left (area n) hε.le
    have hround : target n < (h n : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add]
    change -ε + δ < (h n : ℝ) / N n ∧ (h n : ℝ) / N n < ε + δ
    rw [lt_div_iff₀ (hN n), div_lt_iff₀ (hN n)]
    constructor
    · linarith [side n, (le_max_right (L n : ℝ) (δ * N n - 1)).trans_lt hround]
    · refine (high n).trans_lt (max_lt ?_ ?_) <;>
        linarith [mul_nonneg hδ (hN n).le, side n]

/-- A single choice of the constants in Theorem 1.1 and Corollaries 1.2, 1.3 and 1.6.
First take the smaller lower and larger upper surface constants. Then take the largest
repulsion threshold required at each tolerance. -/
theorem joint_energy_bounds (d : Dim) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ < C₀ ∧
      (∀ (j : ℕ), 1 ≤ j →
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
            Filter.limsup fY atTop ≤ kappaConst d * (j : ℝ) + C₀ * (j : ℝ) ^ (1 - 1 / d.toReal))) ∧
      ∀ ζ : ℝ, 0 < ζ → ∃ U_ζ C_ζ : ℝ, 0 < U_ζ ∧ 0 < C_ζ ∧
        (∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → U_ζ ≤ U →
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
                kappaConst d * (h : ℝ) + C₀ * (h : ℝ) ^ (1 - 1 / d.toReal))) ∧
        ∀ U : ℝ, U_ζ ≤ U →
          (∀ (L h : ℕ → ℕ) [∀ n, NeZero (L n)],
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
              Filter.limsup fY atTop ≤ kappaConst d + ζ)) ∧
          (∀ δ : ℝ, 0 ≤ δ → δ ≤ rhoStarConst d * polaronR d U ^ (-d.toReal) →
            ∃ L h : ℕ → ℕ, Tendsto L atTop atTop ∧ Tendsto h atTop atTop ∧
              (∀ n, IsEvenTorusSize (L n) ∧ 1 ≤ h n ∧ h n ≤ torusSites d (L n) ∧
                (h n : ℝ) < rhoStarConst d * polaronR d U ^ (-d.toReal) * (torusSites d (L n) : ℝ)) ∧
              Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 δ)) ∧
          (∀ (L h : ℕ → ℕ) [∀ n, NeZero (L n)],
            (∀ n, IsEvenTorusSize (L n)) →
            Tendsto L atTop atTop →
            Tendsto h atTop atTop →
            Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 0) →
            ∀ᶠ n : ℕ in atTop,
              |(torusE d (L n) U (h n) + torusEMinus d (L n) U (h n) - 2 * torusE d (L n) U 0) /
                  (h n : ℝ) -
                (U - 4 * d.toReal + 2 * kappaConst d * polaronR d U ^ (-2 : ℤ))| ≤
                3 * ζ * polaronR d U ^ (-2 : ℤ)) := by
  obtain ⟨a, A, ha, haA, hmain⟩ := Sec5Main.theorem_1_1_proved d
  obtain ⟨b, B, hb, hbB, hcount⟩ := Sec5Main.corollary_1_3_proved d
  refine ⟨min a b, max A B, lt_min ha hb,
    lt_of_le_of_lt (min_le_left _ _) (haA.trans_le (le_max_left _ _)), ?_, ?_⟩
  · intro j hj L _ U hL hU hR hLR
    obtain ⟨hx, hy⟩ := hcount j hj L U hL hU hR hLR
    have hjp : 0 ≤ (j : ℝ) ^ (1 - 1 / d.toReal) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hlo := add_le_add_right (mul_le_mul_of_nonneg_right (min_le_right a b) hjp)
      (kappaConst d * (j : ℝ))
    have hhi := add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right A B) hjp)
      (kappaConst d * (j : ℝ))
    exact ⟨⟨hx.1, hx.2.1, hlo.trans hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.trans hhi⟩,
      ⟨hy.1, hy.2.1, hlo.trans hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.trans hhi⟩⟩
  · intro ζ hζ
    obtain ⟨u, C, hu, hC, hv⟩ := hmain ζ hζ
    obtain ⟨v, _, hf⟩ := Sec5Main.corollary_1_2_proved d ζ hζ
    obtain ⟨w, _, hg⟩ := Sec5Main.corollary_1_6_proved d ζ hζ
    refine ⟨max u (max v (max 4 w)), C, lt_max_of_lt_left hu, hC, ?_, ?_⟩
    · intro L _ U hL hU hLR
      obtain ⟨lo, hi⟩ := hv L U hL ((le_max_left _ _).trans hU) hLR
      constructor
      · intro h hh hN Z hZ
        refine le_trans ?_ (lo h hh hN Z hZ)
        have hp : 0 ≤ (h : ℝ) ^ (1 - 1 / d.toReal) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        exact sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_right (min_le_left a b) hp)) le_rfl
      · intro h hh hsmall
        obtain ⟨hx, hy⟩ := hi h hh hsmall
        have hp : 0 ≤ (h : ℝ) ^ (1 - 1 / d.toReal) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        have hhi := add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left A B) hp)
          (kappaConst d * (h : ℝ))
        exact ⟨hx.trans (add_le_add hhi le_rfl), hy.trans hhi⟩
    · intro U hU
      obtain ⟨_, hU⟩ := max_le_iff.mp hU
      obtain ⟨hv, hU⟩ := max_le_iff.mp hU
      obtain ⟨h4, hw⟩ := max_le_iff.mp hU
      exact ⟨hf U hv, corollary_1_2_densities d U h4, hg U hw⟩

/-- After Corollary 1.6. The one-hole gap exceeds the dilute many-hole quotient
by a positive, dimension-dependent multiple of R⁻² on all sufficiently large tori
in the sequence. This statement uses finite-torus energies throughout. -/
theorem one_hole_gap_separation (d : Dim) :
    ∃ c U₀ : ℝ, 0 < c ∧ 0 < U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      ∀ (L h : ℕ → ℕ) [∀ n, NeZero (L n)],
        (∀ n, IsEvenTorusSize (L n)) →
        Tendsto L atTop atTop → Tendsto h atTop atTop →
        Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 0) →
        ∀ᶠ n : ℕ in atTop,
          (torusE d (L n) U (h n) + torusEMinus d (L n) U (h n) - 2 * torusE d (L n) U 0) /
              (h n : ℝ) + c * polaronR d U ^ (-2 : ℤ) ≤
            torusE d (L n) U 1 + torusEMinus d (L n) U 1 - 2 * torusE d (L n) U 0 := by
  obtain ⟨c, _, hc, _, _, hmain⟩ := joint_energy_bounds d
  obtain ⟨U₀, M, hU₀, _, hbound, hfixed⟩ := hmain (c / 5) (by positivity)
  refine ⟨c, U₀, hc, hU₀, ?_⟩
  intro U hU L h inst hL hLt hht hδ
  have hR := polaronR_pos d (hU₀.trans_le hU)
  have hL' : Tendsto (fun n => (L n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hLt
  filter_upwards [(hfixed U hU).2.2 L h hL hLt hht hδ,
    hL'.eventually_ge_atTop (M * polaronR d U)] with n hgap hsize
  have hN : 1 ≤ torusSites d (L n) := Nat.one_le_iff_ne_zero.mpr
    (pow_ne_zero _ (NeZero.ne (L n)))
  have hlo := (hbound (L n) U (hL n) hU hsize).1 1 le_rfl hN _ (Or.inl rfl)
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hlo
  have henergy : (kappaConst d + c - c / 5) * polaronR d U ^ (-2 : ℤ) ≤
      torusX d (L n) U 1 := by
    rw [polaronR_inv_sq d (hU₀.trans_le hU), ← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity : 0 < polaronR d U ^ 2)).mpr (by rwa [mul_comm])
  simp only [torusX, HubbardCoexistence.excessX, Nat.cast_one, one_mul] at henergy
  rw [particle_hole_symm d (L n) U 1 (hL n) hN]
  linarith only [henergy, (abs_le.mp hgap).2]

end HubbardSurface.Sec1
