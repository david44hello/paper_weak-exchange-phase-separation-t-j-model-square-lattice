-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Defs
public import HubbardSurface.Sec1Constants
public import HubbardSurface.Utility
public import HubbardDoping.Main.Trial
public import HubbardDoping.Main.PhasesUpper
public import HubbardCoexistence.Paper.Statements

/-!
# Section 6: Upper Bound (1.3) for `Y_h` and `X_h`

Combines Lemma 6.1 (`HubbardSurface.Utility.weyl_cube_dirichlet_eigenvalue_sum_bound`),
the ferromagnetic Dirichlet cube trial state (`HubbardDoping.eTJ_torus_le`), and the
Hubbard-to-`t-J` comparison (`HubbardCoexistence.theorem_1_2_uniform_comparison`)
to prove equation (1.3) (including omitting the `ζ h` term for `Y_h`).
-/

@[expose] public section

noncomputable section

namespace HubbardSurface.Sec6

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface
open HubbardSurface.Sec1 HubbardSurface.Utility
open scoped BigOperators

/-- Existence of `h` positive lattice modes `S ⊂ ℕ_+^d` with `k_j ≤ C_rad h^{1/d}` and
`π^2 ∑_{k ∈ S} |k|^2 ≤ K_d h^{1 + 2/d} + C_w h^{1 + 1/d}`. -/
lemma exists_weyl_modes (d : Dim) :
    ∃ C_rad C_w : ℝ, 0 < C_rad ∧ 0 < C_w ∧ ∀ h : ℕ, 1 ≤ h →
      ∃ S : Finset (Fin d.toNat → ℕ),
        S.card = h ∧
        (∀ k ∈ S, ∀ j : Fin d.toNat, 1 ≤ k j ∧ (k j : ℝ) ≤ C_rad * (h : ℝ) ^ ((1 : ℝ) / d.toReal)) ∧
        Real.pi ^ 2 * (∑ k ∈ S, ∑ j : Fin d.toNat, ((k j : ℕ) : ℝ) ^ 2) ≤
          kinConstK d * (h : ℝ) ^ (1 + 2 / d.toReal) + C_w * (h : ℝ) ^ (1 + 1 / d.toReal) := by
  classical
  obtain ⟨Cν, hCν_pos, hν⟩ := posBallPoints_card_ge d
  obtain ⟨C_w, hCw_pos, hweyl⟩ := weyl_cube_dirichlet_eigenvalue_sum_bound d
  let v : ℝ := (2 : ℝ) ^ (-(d.toNat : ℤ)) * unitBallVol d
  have hv_pos : 0 < v := by
    have := unitBallVol_pos d; positivity
  have hd_pos := dim_toReal_pos d
  have hnat : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
  let C_rad : ℝ := (2 * Cν / v + 1) + ((2 / v) ^ ((1 : ℝ) / d.toReal) + 1)
  refine ⟨C_rad, C_w, by positivity, hCw_pos, fun h hh => ?_⟩
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hh1 : (1 : ℝ) ≤ (h : ℝ) ^ ((1 : ℝ) / d.toReal) :=
    Real.one_le_rpow (by exact_mod_cast hh) (by positivity)
  let r₀ : ℝ := max (2 * Cν / v + 1) ((2 * (h : ℝ) / v) ^ ((1 : ℝ) / d.toReal) + 1)
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_le : r₀ ≤ C_rad * (h : ℝ) ^ ((1 : ℝ) / d.toReal) := by
    dsimp only [r₀, C_rad]
    have hpow : (2 * (h : ℝ) / v) ^ ((1 : ℝ) / d.toReal) =
        (2 / v) ^ ((1 : ℝ) / d.toReal) * (h : ℝ) ^ ((1 : ℝ) / d.toReal) := by
      rw [mul_div_right_comm, Real.mul_rpow (by positivity) hh_pos.le]
    rw [hpow]
    refine max_le ?_ ?_
    · have h1 : 0 < (2 / v) ^ ((1 : ℝ) / d.toReal) + 1 := by positivity
      have h2 : 0 < 2 * Cν / v + 1 := by positivity
      nlinarith
    · have h1 : 0 < 2 * Cν / v + 1 := by positivity
      have h2 : 0 < (2 / v) ^ ((1 : ℝ) / d.toReal) := by positivity
      nlinarith
  have hcard_r₀ : h ≤ (posBallPoints d.toNat r₀).card := by
    have h1 : v * r₀ ^ d.toNat - Cν * r₀ ^ (d.toNat - 1) ≤ ((posBallPoints d.toNat r₀).card : ℝ) := by
      simpa only [v] using hν r₀ hr₀_pos.le
    have hR1 : 2 * Cν / v ≤ r₀ := le_trans (by linarith) (le_max_left _ _)
    have hR2 : (2 * (h : ℝ) / v) ^ ((1 : ℝ) / d.toReal) ≤ r₀ := le_trans (by linarith) (le_max_right _ _)
    have hpow : r₀ ^ d.toNat = r₀ * r₀ ^ (d.toNat - 1) := by
      cases d <;> simp [Dim.toNat, pow_succ, mul_comm]
    have hCν_le : Cν * r₀ ^ (d.toNat - 1) ≤ (1 / 2 : ℝ) * v * r₀ ^ d.toNat := by
      rw [hpow]
      have : Cν ≤ (1 / 2 : ℝ) * v * r₀ := by
        have := (div_le_iff₀ hv_pos).mp hR1; linarith
      nlinarith [pow_nonneg hr₀_pos.le (d.toNat - 1)]
    have hvr_ge : 2 * (h : ℝ) ≤ v * r₀ ^ d.toNat := by
      have h2 := Real.rpow_le_rpow (by positivity) hR2 hd_pos.le
      rw [← Real.rpow_mul (by positivity)] at h2
      have hexp : (1 : ℝ) / d.toReal * d.toReal = 1 := by field_simp [hd_pos.ne']
      rw [hexp, Real.rpow_one, ← hnat, Real.rpow_natCast, div_le_iff₀ hv_pos] at h2
      linarith
    have : (h : ℝ) ≤ ((posBallPoints d.toNat r₀).card : ℝ) := by linarith
    exact_mod_cast this
  -- Pick `S ⊆ posBallPoints d.toNat r₀` of cardinality `h` minimizing `∑ k ∈ S, |k|^2`!
  let normSq : (Fin d.toNat → ℕ) → ℕ := fun k => ∑ j : Fin d.toNat, (k j) ^ 2
  let cands := (posBallPoints d.toNat r₀).powersetCard h
  have hcands_ne : cands.Nonempty := Finset.powersetCard_nonempty.mpr hcard_r₀
  obtain ⟨S, hS_mem, hS_min⟩ := cands.exists_min_image (fun T => ∑ k ∈ T, normSq k) hcands_ne
  obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp hS_mem
  -- Show `∑ k ∈ S, normSq k ≤ ∑ k ∈ T, normSq k` for ALL `h`-element `T ⊂ ℕ_+^d`!
  have hS_global_min : ∀ T : Finset (Fin d.toNat → ℕ),
      T.card = h → (∀ k ∈ T, ∀ j : Fin d.toNat, 1 ≤ k j) →
      ∑ k ∈ S, normSq k ≤ ∑ k ∈ T, normSq k := by
    intro T hT_card hT_ge1
    -- Replace any `k ∈ T \ posBallPoints d.toNat r₀` by an unused element of `posBallPoints d.toNat r₀`!
    -- Even simpler: by induction on `(T \ posBallPoints d.toNat r₀).card`!
    suffices ∀ m : ℕ, ∀ T : Finset (Fin d.toNat → ℕ),
        (T \ posBallPoints d.toNat r₀).card = m →
        T.card = h → (∀ k ∈ T, ∀ j : Fin d.toNat, 1 ≤ k j) →
        ∑ k ∈ S, normSq k ≤ ∑ k ∈ T, normSq k from
      this _ T rfl hT_card hT_ge1
    intro m
    induction m with
    | zero =>
      intro T hm hTc _
      have hsub : T ⊆ posBallPoints d.toNat r₀ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hm)
      exact hS_min T (Finset.mem_powersetCard.mpr ⟨hsub, hTc⟩)
    | succ m ih =>
      intro T hm hTc hTg
      have hne : (T \ posBallPoints d.toNat r₀).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨k_out, hk_out⟩ := hne
      obtain ⟨hk_T, hk_notB⟩ := Finset.mem_sdiff.mp hk_out
      have hlt_card : (T ∩ posBallPoints d.toNat r₀).card < (posBallPoints d.toNat r₀).card := by
        have h1 : (T ∩ posBallPoints d.toNat r₀).card + (T \ posBallPoints d.toNat r₀).card = T.card :=
          Finset.card_inter_add_card_sdiff T _
        omega
      obtain ⟨k_in, hk_inB, hk_notI⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
      have hk_notT : k_in ∉ T := fun hm => hk_notI (Finset.mem_inter.mpr ⟨hm, hk_inB⟩)
      have hk_in_le : (normSq k_in : ℝ) ≤ r₀ ^ 2 := by
        simpa [normSq] using ((mem_posBallPoints hr₀_pos.le).mp hk_inB).2
      have hk_out_gt : r₀ ^ 2 < (normSq k_out : ℝ) := by
        by_contra hle
        push_neg at hle
        exact hk_notB ((mem_posBallPoints hr₀_pos.le).mpr ⟨hTg k_out hk_T, by simpa [normSq] using hle⟩)
      have hk_lt : normSq k_in < normSq k_out := by exact_mod_cast hk_in_le.trans_lt hk_out_gt
      let T' := insert k_in (T.erase k_out)
      have hk_in_notE : k_in ∉ T.erase k_out := fun hm => hk_notT (Finset.mem_of_mem_erase hm)
      have hT'_sdiff : T' \ posBallPoints d.toNat r₀ = (T \ posBallPoints d.toNat r₀).erase k_out := by
        ext x
        simp only [T', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hne', hxT⟩, hxnotB⟩
          · exact absurd hk_inB hxnotB
          · exact ⟨hne', hxT, hxnotB⟩
        · rintro ⟨hne', hxT, hxnotB⟩
          exact ⟨Or.inr ⟨hne', hxT⟩, hxnotB⟩
      have hT'_scard : (T' \ posBallPoints d.toNat r₀).card = m := by
        rw [hT'_sdiff, Finset.card_erase_of_mem hk_out]; omega
      have hT'_card : T'.card = h := by
        rw [Finset.card_insert_of_notMem hk_in_notE, Finset.card_erase_of_mem hk_T]; omega
      have hT'_ge1 : ∀ k ∈ T', ∀ j : Fin d.toNat, 1 ≤ k j := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact ((mem_posBallPoints hr₀_pos.le).mp hk_inB).1
        · exact hTg k (Finset.mem_of_mem_erase hk')
      have hsum_le : ∑ k ∈ T', normSq k ≤ ∑ k ∈ T, normSq k := by
        rw [Finset.sum_insert hk_in_notE]
        have := Finset.add_sum_erase T normSq hk_T
        omega
      exact (ih T' hT'_scard hT'_card hT'_ge1).trans hsum_le
  -- Therefore `∑ k ∈ S, normSq k = weylEigSum d.toNat h`!
  have hS_eq_weyl : (∑ k ∈ S, ∑ j : Fin d.toNat, ((k j : ℕ) : ℝ) ^ 2) = weylEigSum d.toNat h := by
    have hS_cast : (∑ k ∈ S, ∑ j : Fin d.toNat, ((k j : ℕ) : ℝ) ^ 2) = (∑ k ∈ S, normSq k : ℝ) := by
      simp [normSq]
    rw [hS_cast]
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨_, S, hS_card, fun k hk => ((mem_posBallPoints hr₀_pos.le).mp (hS_sub hk)).1, rfl⟩ ?_
      rintro s ⟨T, hTc, hTg, rfl⟩
      have hnat_le := hS_global_min T hTc hTg
      have : ((∑ k ∈ S, normSq k : ℕ) : ℝ) ≤ ((∑ k ∈ T, normSq k : ℕ) : ℝ) := by exact_mod_cast hnat_le
      simpa [normSq] using this
    · refine csInf_le ⟨0, fun s ⟨T, _, _, hs⟩ => hs ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _⟩ ?_
      exact ⟨S, hS_card, fun k hk => ((mem_posBallPoints hr₀_pos.le).mp (hS_sub hk)).1, by simp [normSq]⟩
  refine ⟨S, hS_card, fun k hk j => ?_, ?_⟩
  · have hmem := (mem_posBallPoints hr₀_pos.le).mp (hS_sub hk)
    refine ⟨hmem.1 j, ?_⟩
    have hsq : ((k j : ℕ) : ℝ) ^ 2 ≤ r₀ ^ 2 :=
      (Finset.single_le_sum (fun i _ => sq_nonneg ((k i : ℕ) : ℝ)) (Finset.mem_univ j)).trans hmem.2
    have hle_r₀ : ((k j : ℕ) : ℝ) ≤ r₀ := by nlinarith [Nat.cast_nonneg (α := ℝ) (k j)]
    exact hle_r₀.trans hr₀_le
  · rw [hS_eq_weyl]
    exact hweyl h hh

set_option maxHeartbeats 600000 in
/-- **Upper bound (1.3) for `Y_h` (no `ζ h` error term!) and for `X_h` (with `+ ζ h`).** -/
theorem energy_upper_bound (d : Dim) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ ζ : ℝ, 0 < ζ → ∃ U_ζ C_ζ : ℝ, 0 < U_ζ ∧ 0 < C_ζ ∧
        ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → U_ζ ≤ U →
          C_ζ * polaronR d U ≤ (L : ℝ) →
          ∀ h : ℕ, 1 ≤ h →
            (h : ℝ) < rhoStarConst d * polaronR d U ^ (-d.toReal) * (torusSites d L : ℝ) →
            polaronR d U ^ 2 * torusX d L U h ≤
              kappaConst d * (h : ℝ) + C₀ * (h : ℝ) ^ (1 - 1 / d.toReal) + ζ * (h : ℝ) ∧
            polaronR d U ^ 2 * torusY d L U h ≤
              kappaConst d * (h : ℝ) + C₀ * (h : ℝ) ^ (1 - 1 / d.toReal) := by
  have hd1 : 1 ≤ d.toNat := by cases d <;> decide
  have hd_pos := dim_toReal_pos d
  have hnat : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
  have hρ_pos := rhoStarConst_pos d
  have hρ_lt1 := rhoStar_lt_one d
  have hK_pos := kinConstK_pos d
  obtain ⟨C_rad, C_w, hCrad_pos, hCw_pos, hmodes⟩ := exists_weyl_modes d
  obtain ⟨C_tr, hCtr_pos, htJ_upper⟩ := HubbardDoping.eTJ_torus_le d.toNat hd1
  obtain ⟨U_cmp, C_cmp, hUcmp_pos, hCcmp_pos, hcmp⟩ := HubbardCoexistence.theorem_1_2_uniform_comparison d
  -- Choose `C₀` depending only on `d`!
  let C₀ : ℝ :=
    8 * kinConstK d * rhoStarConst d ^ ((3 : ℝ) / d.toReal) +
    4 * C_w * rhoStarConst d ^ ((2 : ℝ) / d.toReal) +
    C_tr * rhoStarConst d ^ (-((d.toReal - 1) / d.toReal)) + 1
  refine ⟨C₀, by positivity, fun ζ hζ => ?_⟩
  -- Choose `R_min` large enough so:
  -- 1) `R ≥ 4`, `R * ρ_*^{-1/d} ≥ 4` (so `T = ⌊R (h/ρ_*)^{1/d}⌋ ≥ 4` and `T' = T - 1 ≥ 2`)
  -- 2) `C_rad * ρ_*^{1/d} ≤ R / 4` (so all modes `k ∈ S` satisfy `k j ≤ C_rad h^{1/d} ≤ T'`)
  -- 3) `C_cmp * R^2 * U^{-2/(d+1)} ≤ ζ` (since `R^2 U^{-2/(d+1)} = 4^{-2/(d+1)} R^{-2/(d+1)}`)
  let R_min : ℝ := max 4 (max (4 * C_rad * rhoStarConst d ^ ((1 : ℝ) / d.toReal) + 4)
    ((C_cmp / ζ) ^ ((d.toReal + 1) / 2) + 1))
  have hRmin_pos : 0 < R_min := by positivity
  let U_ζ : ℝ := max U_cmp (4 * R_min ^ (d.toReal + 2))
  refine ⟨U_ζ, 4, by positivity, by norm_num, fun L _ U hL hU hLR h hh1 hhlt => ?_⟩
  have hU_cmp : U_cmp ≤ U := (le_max_left _ _).trans hU
  have hU_pos : 0 < U := lt_of_lt_of_le hUcmp_pos hU_cmp
  have hJ_pos : 0 < exchangeJ U := div_pos (by norm_num) hU_pos
  have hR_pos : 0 < polaronR d U := polaronR_pos d hU_pos
  have hR_ge : R_min ≤ polaronR d U := by
    have h1 : 4 * R_min ^ (d.toReal + 2) ≤ U := (le_max_right _ _).trans hU
    have hUeq : U = 4 * polaronR d U ^ (d.toReal + 2) := by
      unfold polaronR exchangeJ
      rw [← Real.rpow_mul (div_nonneg (by norm_num) hU_pos.le)]
      have hexp : -(1 : ℝ) / (d.toReal + 2) * (d.toReal + 2) = -1 := by
        field_simp [(show d.toReal + 2 ≠ 0 by linarith)]
      rw [hexp, Real.rpow_neg_one, inv_div]; field_simp
    rw [hUeq] at h1
    have hpow : R_min ^ (d.toReal + 2) ≤ polaronR d U ^ (d.toReal + 2) := by linarith
    have h2 := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ (1 : ℝ) / (d.toReal + 2))
    rw [← Real.rpow_mul hRmin_pos.le, ← Real.rpow_mul hR_pos.le] at h2
    have hexp : (d.toReal + 2) * ((1 : ℝ) / (d.toReal + 2)) = 1 := by
      field_simp [(show d.toReal + 2 ≠ 0 by linarith)]
    rwa [hexp, Real.rpow_one, Real.rpow_one] at h2
  have hR_ge4 : 4 ≤ polaronR d U := (le_max_left _ _).trans hR_ge
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  have hRneg_le1 : polaronR d U ^ (-d.toReal) ≤ 1 := by
    rw [Real.rpow_neg hR_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hd_pos.le)
  have hhN : h ≤ torusSites d L := by
    have hprod : rhoStarConst d * polaronR d U ^ (-d.toReal) ≤ 1 := by
      calc rhoStarConst d * polaronR d U ^ (-d.toReal)
          ≤ rhoStarConst d * 1 := mul_le_mul_of_nonneg_left hRneg_le1 hρ_pos.le
        _ = rhoStarConst d := mul_one _
        _ ≤ 1 := hρ_lt1.le
    have : (h : ℝ) < (torusSites d L : ℝ) := hhlt.trans_le (by nlinarith [Nat.cast_nonneg (α := ℝ) (torusSites d L)])
    exact_mod_cast this.le
  -- Set `x = R (h / ρ_*)^{1/d} < L`, `T = ⌊x⌋₊ ≤ L - 1`, and `m = T - 1` so `2 ≤ m` and `m + 2 ≤ L`!
  let x : ℝ := polaronR d U * ((h : ℝ) / rhoStarConst d) ^ ((1 : ℝ) / d.toReal)
  have hx_pos : 0 < x := by positivity
  have hx_lt_L : x < (L : ℝ) := by
    have hpow : x ^ d.toReal < (L : ℝ) ^ d.toReal := by
      dsimp only [x]
      rw [Real.mul_rpow hR_pos.le (by positivity), ← Real.rpow_mul (by positivity)]
      have hexp : (1 : ℝ) / d.toReal * d.toReal = 1 := by field_simp [hd_pos.ne']
      rw [hexp, Real.rpow_one]
      have hN : (torusSites d L : ℝ) = (L : ℝ) ^ d.toReal := by
        unfold torusSites; rw [Nat.cast_pow, ← Real.rpow_natCast, hnat]
      rw [hN] at hhlt
      have hmul := mul_lt_mul_of_pos_left hhlt (Real.rpow_pos_of_pos hR_pos d.toReal)
      have hcancel : polaronR d U ^ d.toReal * (rhoStarConst d * polaronR d U ^ (-d.toReal) * (L : ℝ) ^ d.toReal) =
          rhoStarConst d * (L : ℝ) ^ d.toReal := by
        have h1 : polaronR d U ^ d.toReal * polaronR d U ^ (-d.toReal) = 1 := by
          rw [← Real.rpow_add hR_pos]; simp
        calc polaronR d U ^ d.toReal * (rhoStarConst d * polaronR d U ^ (-d.toReal) * (L : ℝ) ^ d.toReal)
            = rhoStarConst d * (polaronR d U ^ d.toReal * polaronR d U ^ (-d.toReal)) * (L : ℝ) ^ d.toReal := by ring
          _ = rhoStarConst d * (L : ℝ) ^ d.toReal := by rw [h1, mul_one]
      rw [hcancel] at hmul
      rw [mul_div_assoc', div_lt_iff₀ hρ_pos]
      linarith
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hx_pos.le _) hpow (by positivity : 0 < (1 : ℝ) / d.toReal)
    rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_mul (Nat.cast_nonneg _)] at h1
    have hexp : d.toReal * ((1 : ℝ) / d.toReal) = 1 := by field_simp [hd_pos.ne']
    rwa [hexp, Real.rpow_one, Real.rpow_one] at h1
  have hx_ge4 : 4 ≤ x := by
    have h1 : (1 : ℝ) ≤ ((h : ℝ) / rhoStarConst d) ^ ((1 : ℝ) / d.toReal) := by
      refine Real.one_le_rpow ?_ (by positivity)
      rw [one_le_div hρ_pos]
      have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
      linarith
    dsimp only [x]
    nlinarith
  let T : ℕ := Nat.floor x
  have hT_ge4 : 4 ≤ T := Nat.le_floor hx_ge4
  have hT_lt_L : T < L := by
    have : (T : ℝ) < (L : ℝ) := (Nat.floor_le hx_pos.le).trans_lt hx_lt_L
    exact_mod_cast this
  let m : ℕ := T - 1
  have hm_ge2 : 2 ≤ m := by omega
  have hm_add2_le_L : m + 2 ≤ L := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_le_x : (m : ℝ) ≤ x := by
    have h1 : (m : ℝ) ≤ (T : ℝ) := by exact_mod_cast (Nat.sub_le T 1)
    exact h1.trans (Nat.floor_le hx_pos.le)
  have hm_ge_xsub2 : x - 2 ≤ (m : ℝ) := by
    have h1 : x < (T : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : (m : ℝ) = (T : ℝ) - 1 := by
      dsimp only [m]; rw [Nat.cast_sub (by omega : 1 ≤ T)]; simp
    linarith
  have hm_ge_half_x : x / 2 ≤ (m : ℝ) := by linarith
  -- Obtain optimal Weyl modes `S` and verify every coordinate `k j ≤ m`!
  obtain ⟨S, hS_card, hS_bounds, hS_weyl⟩ := hmodes h hh1
  have hS_in_m : ∀ k ∈ S, ∀ j : Fin d.toNat, 1 ≤ k j ∧ k j ≤ m := by
    intro k hk j
    refine ⟨(hS_bounds k hk j).1, ?_⟩
    have h1 := (hS_bounds k hk j).2
    have hR_rad : 4 * C_rad * rhoStarConst d ^ ((1 : ℝ) / d.toReal) ≤ polaronR d U := by
      have := (le_max_right _ _).trans hR_ge
      have := (le_max_left _ _).trans this
      linarith
    have hCrad_le : C_rad * (h : ℝ) ^ ((1 : ℝ) / d.toReal) ≤ x / 2 := by
      dsimp only [x]
      rw [Real.div_rpow hh_pos.le hρ_pos.le]
      have hρp : 0 < rhoStarConst d ^ ((1 : ℝ) / d.toReal) := Real.rpow_pos_of_pos hρ_pos _
      have h2 : 2 * C_rad ≤ polaronR d U / rhoStarConst d ^ ((1 : ℝ) / d.toReal) := by
        rw [le_div_iff₀ hρp]; nlinarith
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hh_pos.le ((1 : ℝ) / d.toReal))
      have h4 : polaronR d U / rhoStarConst d ^ ((1 : ℝ) / d.toReal) * (h : ℝ) ^ ((1 : ℝ) / d.toReal) =
          polaronR d U * ((h : ℝ) ^ ((1 : ℝ) / d.toReal) / rhoStarConst d ^ ((1 : ℝ) / d.toReal)) := by ring
      linarith
    have : ((k j : ℕ) : ℝ) ≤ (m : ℝ) := (h1.trans hCrad_le).trans hm_ge_half_x
    exact_mod_cast this
  -- Apply `HubbardDoping.eTJ_torus_le` and elementary `2 (1 - cos θ) ≤ θ^2`!
  have htJ := htJ_upper L m (exchangeJ U) S hm_ge2 hm_add2_le_L hJ_pos.le hS_in_m
  have hcos : ∑ k ∈ S, ∑ j : Fin d.toNat, 2 * (1 - Real.cos (Real.pi * (k j : ℝ) / ((m : ℝ) + 1))) ≤
      Real.pi ^ 2 / (m : ℝ) ^ 2 * ∑ k ∈ S, ∑ j : Fin d.toNat, ((k j : ℕ) : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := @Real.one_sub_sq_div_two_le_cos (Real.pi * (k j : ℝ) / ((m : ℝ) + 1))
    have h2 : 2 * (1 - Real.cos (Real.pi * (k j : ℝ) / ((m : ℝ) + 1))) ≤
        (Real.pi * (k j : ℝ) / ((m : ℝ) + 1)) ^ 2 := by linarith
    have h3 : (Real.pi * (k j : ℝ) / ((m : ℝ) + 1)) ^ 2 ≤
        Real.pi ^ 2 / (m : ℝ) ^ 2 * ((k j : ℕ) : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    exact h2.trans h3
  have hY_eq : torusY d L U h =
      HubbardCoexistence.Phys.eTJ (torusGraph d.toNat L) (exchangeJ U) h -
        HubbardCoexistence.Phys.eTJ (torusGraph d.toNat L) (exchangeJ U) 0 +
        2 * d.toReal * (h : ℝ) :=
    HubbardDoping.torusY_eq d L hL U h hhN
  rw [hS_card] at htJ
  have hY_le : torusY d L U h ≤
      exchangeJ U * (exchangeDensity d.toNat * (m : ℝ) ^ d.toNat + C_tr * (m : ℝ) ^ d.toNat / (m : ℝ)) +
        Real.pi ^ 2 / (m : ℝ) ^ 2 * ∑ k ∈ S, ∑ j : Fin d.toNat, ((k j : ℕ) : ℝ) ^ 2 := by
    rw [hY_eq]
    have hnat_d : (d.toNat : ℝ) = d.toReal := hnat
    rw [hnat_d] at htJ
    linarith
  -- Multiply by `R^2` and use `R^2 * J = R^{-d}`, `m ≤ x`, `m ≥ x - 2 ≥ x / 2`!
  have hR2J : polaronR d U ^ 2 * exchangeJ U = polaronR d U ^ (-d.toReal) := by
    have hRpow : polaronR d U ^ (-(d.toReal + 2)) = exchangeJ U := by
      unfold polaronR
      rw [← Real.rpow_mul hJ_pos.le]
      have hexp : -(1 : ℝ) / (d.toReal + 2) * -(d.toReal + 2) = 1 := by
        field_simp [(show d.toReal + 2 ≠ 0 by linarith)]
      rw [hexp, Real.rpow_one]
    rw [← hRpow, ← Real.rpow_natCast (polaronR d U) 2, ← Real.rpow_add hR_pos]
    congr 1; push_cast; ring
  have hxd : (x : ℝ) ^ d.toNat = polaronR d U ^ d.toReal * ((h : ℝ) / rhoStarConst d) := by
    rw [← Real.rpow_natCast, hnat]
    dsimp only [x]
    rw [Real.mul_rpow hR_pos.le (by positivity), ← Real.rpow_mul (by positivity)]
    have hexp : (1 : ℝ) / d.toReal * d.toReal = 1 := by field_simp [hd_pos.ne']
    rw [hexp, Real.rpow_one]
  -- 1) Exchange term bound: `R^2 * J * a * m^d ≤ (a / ρ_*) * h`
  have hex_main : polaronR d U ^ 2 * exchangeJ U * (exchangeDensity d.toNat * (m : ℝ) ^ d.toNat) ≤
      (exchangeDensity d.toNat / rhoStarConst d) * (h : ℝ) := by
    rw [hR2J]
    have hmd : (m : ℝ) ^ d.toNat ≤ x ^ d.toNat := pow_le_pow_left₀ hm_pos.le hm_le_x _
    calc polaronR d U ^ (-d.toReal) * (exchangeDensity d.toNat * (m : ℝ) ^ d.toNat)
        ≤ polaronR d U ^ (-d.toReal) * (exchangeDensity d.toNat * x ^ d.toNat) := by
          gcongr; exact (exchangeDensity_pos d).le
      _ = (polaronR d U ^ (-d.toReal) * polaronR d U ^ d.toReal) *
            (exchangeDensity d.toNat / rhoStarConst d) * (h : ℝ) := by rw [hxd]; ring
      _ = (exchangeDensity d.toNat / rhoStarConst d) * (h : ℝ) := by
          rw [← Real.rpow_add hR_pos]; simp
  -- 2) Exchange boundary error: `R^2 * J * C_tr * m^{d-1} ≤ C_tr * ρ_*^{-(d-1)/d} * h^{1 - 1/d}`
  have hex_err : polaronR d U ^ 2 * exchangeJ U * (C_tr * (m : ℝ) ^ d.toNat / (m : ℝ)) ≤
      C_tr * rhoStarConst d ^ (-((d.toReal - 1) / d.toReal)) * (h : ℝ) ^ (1 - 1 / d.toReal) := by
    rw [hR2J]
    have hm_div : (m : ℝ) ^ d.toNat / (m : ℝ) ≤ x ^ (d.toReal - 1) := by
      have h1 : (m : ℝ) ^ d.toNat / (m : ℝ) = (m : ℝ) ^ (d.toReal - 1) := by
        rw [← Real.rpow_natCast, hnat, div_eq_mul_inv, ← Real.rpow_neg_one (m : ℝ),
          ← Real.rpow_add hm_pos, sub_eq_add_neg]
      rw [h1]
      exact Real.rpow_le_rpow hm_pos.le hm_le_x (by cases d <;> norm_num [Dim.toReal])
    have hxd1 : x ^ (d.toReal - 1) =
        polaronR d U ^ (d.toReal - 1) * (h : ℝ) ^ (1 - 1 / d.toReal) *
          rhoStarConst d ^ (-((d.toReal - 1) / d.toReal)) := by
      dsimp only [x]
      rw [Real.mul_rpow hR_pos.le (by positivity), ← Real.rpow_mul (by positivity),
        Real.div_rpow hh_pos.le hρ_pos.le, div_eq_mul_inv, ← Real.rpow_neg hρ_pos.le]
      have he1 : (1 : ℝ) / d.toReal * (d.toReal - 1) = 1 - 1 / d.toReal := by
        field_simp [hd_pos.ne']
      have he2 : -(1 - 1 / d.toReal) = -((d.toReal - 1) / d.toReal) := by
        field_simp [hd_pos.ne']
      rw [he1, he2]; ring
    have hRinv : polaronR d U ^ (-d.toReal) * polaronR d U ^ (d.toReal - 1) ≤ 1 := by
      rw [← Real.rpow_add hR_pos]
      have he : -d.toReal + (d.toReal - 1) = -1 := by ring
      rw [he, Real.rpow_neg_one]
      exact inv_le_one_of_one_le₀ (by linarith)
    calc polaronR d U ^ (-d.toReal) * (C_tr * (m : ℝ) ^ d.toNat / (m : ℝ))
        = C_tr * (polaronR d U ^ (-d.toReal) * ((m : ℝ) ^ d.toNat / (m : ℝ))) := by ring
      _ ≤ C_tr * (polaronR d U ^ (-d.toReal) * x ^ (d.toReal - 1)) := by
          gcongr
      _ = (polaronR d U ^ (-d.toReal) * polaronR d U ^ (d.toReal - 1)) *
            (C_tr * rhoStarConst d ^ (-((d.toReal - 1) / d.toReal)) * (h : ℝ) ^ (1 - 1 / d.toReal)) := by
          rw [hxd1]; ring
      _ ≤ 1 * (C_tr * rhoStarConst d ^ (-((d.toReal - 1) / d.toReal)) * (h : ℝ) ^ (1 - 1 / d.toReal)) := by
          exact mul_le_mul_of_nonneg_right hRinv (by positivity)
      _ = _ := one_mul _
  -- 3) Kinetic term bound: `R^2 / m^2 * (K_d h^{1+2/d} + C_w h^{1+1/d}) ≤ K_d ρ_*^{2/d} h + ... h^{1-1/d}`!
  have hkin_bound :
      polaronR d U ^ 2 * (Real.pi ^ 2 / (m : ℝ) ^ 2 * ∑ k ∈ S, ∑ j : Fin d.toNat, ((k j : ℕ) : ℝ) ^ 2) ≤
      kinConstK d * rhoStarConst d ^ ((2 : ℝ) / d.toReal) * (h : ℝ) +
        (8 * kinConstK d * rhoStarConst d ^ ((3 : ℝ) / d.toReal) +
          4 * C_w * rhoStarConst d ^ ((2 : ℝ) / d.toReal)) * (h : ℝ) ^ (1 - 1 / d.toReal) := by
    -- `1 / m^2 - 1 / x^2 = (x - m)(x + m) / (m^2 x^2) ≤ 2 * (2 x) / ((x/2)^2 x^2) = 16 / x^3`!
    -- Wait: `(x - m) ≤ 2`, `(x + m) ≤ 2 x`, `m ≥ x / 2` => `(x^2 - m^2) / (m^2 x^2) ≤ 4 x / (x^4 / 4) = 16 / x^3`,
    -- and `R^2 / x^3 = R^{-1} (ρ_*/h)^{3/d} ≤ (1/4) ρ_*^{3/d} h^{-3/d}`, so `16 * (1/4) = 4 ≤ 8`!
    have hinv_diff : 1 / (m : ℝ) ^ 2 ≤ 1 / x ^ 2 + 16 / x ^ 3 := by
      have h1 : x ^ 2 - (m : ℝ) ^ 2 ≤ 4 * x := by
        have h1a : (x - (m : ℝ)) * (x + (m : ℝ)) ≤ 2 * (2 * x) :=
          mul_le_mul (by linarith only [hm_ge_xsub2]) (by linarith only [hm_le_x])
            (by linarith only [hm_pos, hx_pos]) (by norm_num)
        linarith only [h1a, show (x - (m : ℝ)) * (x + (m : ℝ)) = x ^ 2 - (m : ℝ) ^ 2 by ring]
      have h2 : x ^ 4 / 4 ≤ (m : ℝ) ^ 2 * x ^ 2 := by
        have h2a : (x / 2) ^ 2 ≤ (m : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by linarith only [hx_pos]) hm_ge_half_x 2
        have h2b := mul_le_mul_of_nonneg_right h2a (sq_nonneg x)
        linarith only [h2b, show (x / 2) ^ 2 * x ^ 2 = x ^ 4 / 4 by ring]
      have h3 : (x ^ 2 - (m : ℝ) ^ 2) / ((m : ℝ) ^ 2 * x ^ 2) ≤ 16 / x ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h3a := mul_le_mul_of_nonneg_right h1 (pow_nonneg hx_pos.le 3)
        linarith only [h2, h3a, show 4 * x * x ^ 3 = 4 * x ^ 4 by ring]
      have h4 : 1 / (m : ℝ) ^ 2 - 1 / x ^ 2 = (x ^ 2 - (m : ℝ) ^ 2) / ((m : ℝ) ^ 2 * x ^ 2) := by
        field_simp [hm_pos.ne', hx_pos.ne']
      linarith only [h3, h4]
    have hinv_4 : 1 / (m : ℝ) ^ 2 ≤ 4 / x ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2a : (x / 2) ^ 2 ≤ (m : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hx_pos]) hm_ge_half_x 2
      linarith only [h2a, show (x / 2) ^ 2 = x ^ 2 / 4 by ring]
    have hR2_x2 : polaronR d U ^ 2 / x ^ 2 = rhoStarConst d ^ ((2 : ℝ) / d.toReal) * (h : ℝ) ^ (-(2 : ℝ) / d.toReal) := by
      dsimp only [x]
      rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity),
        Real.div_rpow hh_pos.le hρ_pos.le]
      have he1 : (1 : ℝ) / d.toReal * (2 : ℕ) = 2 / d.toReal := by push_cast; ring
      rw [he1, show -(2 : ℝ) / d.toReal = -(2 / d.toReal) by ring, Real.rpow_neg hh_pos.le]
      field_simp [hR_pos.ne', (Real.rpow_pos_of_pos hh_pos _).ne', (Real.rpow_pos_of_pos hρ_pos _).ne']
    have hR2_x3 : polaronR d U ^ 2 / x ^ 3 ≤
        (1 / 4 : ℝ) * rhoStarConst d ^ ((3 : ℝ) / d.toReal) * (h : ℝ) ^ (-(3 : ℝ) / d.toReal) := by
      have hsplit : polaronR d U ^ 2 / x ^ 3 = (polaronR d U ^ 2 / x ^ 2) / x := by ring
      rw [hsplit, hR2_x2]
      dsimp only [x]
      rw [Real.div_rpow hh_pos.le hρ_pos.le]
      have hRinv4 : (polaronR d U)⁻¹ ≤ 1 / 4 := by
        rw [inv_le_iff_one_le_mul₀ hR_pos]; linarith
      have heq : rhoStarConst d ^ ((2 : ℝ) / d.toReal) * (h : ℝ) ^ (-(2 : ℝ) / d.toReal) /
            (polaronR d U * ((h : ℝ) ^ ((1 : ℝ) / d.toReal) / rhoStarConst d ^ ((1 : ℝ) / d.toReal))) =
          (polaronR d U)⁻¹ * (rhoStarConst d ^ ((3 : ℝ) / d.toReal) * (h : ℝ) ^ (-(3 : ℝ) / d.toReal)) := by
        have hρ3 : rhoStarConst d ^ ((2 : ℝ) / d.toReal) * rhoStarConst d ^ ((1 : ℝ) / d.toReal) =
            rhoStarConst d ^ ((3 : ℝ) / d.toReal) := by
          rw [← Real.rpow_add hρ_pos]; congr 1; ring
        have hh3 : (h : ℝ) ^ (-(2 : ℝ) / d.toReal) / (h : ℝ) ^ ((1 : ℝ) / d.toReal) =
            (h : ℝ) ^ (-(3 : ℝ) / d.toReal) := by
          rw [← Real.rpow_sub hh_pos]; congr 1; ring
        rw [← hρ3, ← hh3]
        field_simp [hR_pos.ne', (Real.rpow_pos_of_pos hh_pos _).ne', (Real.rpow_pos_of_pos hρ_pos _).ne']
      rw [heq]
      have hmul_r := mul_le_mul_of_nonneg_right hRinv4
        (mul_nonneg (Real.rpow_nonneg hρ_pos.le ((3 : ℝ) / d.toReal))
          (Real.rpow_nonneg hh_pos.le (-(3 : ℝ) / d.toReal)))
      linarith only [hmul_r]
    have hpow_1 : (h : ℝ) ^ (-(2 : ℝ) / d.toReal) * (h : ℝ) ^ (1 + 2 / d.toReal) = (h : ℝ) := by
      rw [← Real.rpow_add hh_pos]; ring_nf; exact Real.rpow_one _
    have hpow_2 : (h : ℝ) ^ (-(3 : ℝ) / d.toReal) * (h : ℝ) ^ (1 + 2 / d.toReal) = (h : ℝ) ^ (1 - 1 / d.toReal) := by
      rw [← Real.rpow_add hh_pos]; congr 1; ring
    have hpow_3 : (h : ℝ) ^ (-(2 : ℝ) / d.toReal) * (h : ℝ) ^ (1 + 1 / d.toReal) = (h : ℝ) ^ (1 - 1 / d.toReal) := by
      rw [← Real.rpow_add hh_pos]; congr 1; ring
    have hstep1 :
        polaronR d U ^ 2 * (Real.pi ^ 2 / (m : ℝ) ^ 2 * ∑ k ∈ S, ∑ j : Fin d.toNat, ((k j : ℕ) : ℝ) ^ 2) ≤
        (polaronR d U ^ 2 * (1 / (m : ℝ) ^ 2)) *
          (kinConstK d * (h : ℝ) ^ (1 + 2 / d.toReal) + C_w * (h : ℝ) ^ (1 + 1 / d.toReal)) := by
      have heq : polaronR d U ^ 2 * (Real.pi ^ 2 / (m : ℝ) ^ 2 * ∑ k ∈ S, ∑ j : Fin d.toNat, ((k j : ℕ) : ℝ) ^ 2) =
          (polaronR d U ^ 2 * (1 / (m : ℝ) ^ 2)) *
            (Real.pi ^ 2 * ∑ k ∈ S, ∑ j : Fin d.toNat, ((k j : ℕ) : ℝ) ^ 2) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hS_weyl (by positivity)
    have hterm1 : (polaronR d U ^ 2 * (1 / (m : ℝ) ^ 2)) * (kinConstK d * (h : ℝ) ^ (1 + 2 / d.toReal)) ≤
        kinConstK d * rhoStarConst d ^ ((2 : ℝ) / d.toReal) * (h : ℝ) +
          8 * kinConstK d * rhoStarConst d ^ ((3 : ℝ) / d.toReal) * (h : ℝ) ^ (1 - 1 / d.toReal) := by
      have h1 : polaronR d U ^ 2 * (1 / (m : ℝ) ^ 2) ≤ polaronR d U ^ 2 / x ^ 2 + 16 * (polaronR d U ^ 2 / x ^ 3) := by
        have h1a := mul_le_mul_of_nonneg_left hinv_diff (sq_nonneg (polaronR d U))
        linarith only [h1a, show polaronR d U ^ 2 * (1 / x ^ 2 + 16 / x ^ 3) =
          polaronR d U ^ 2 / x ^ 2 + 16 * (polaronR d U ^ 2 / x ^ 3) by ring]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ kinConstK d * (h : ℝ) ^ (1 + 2 / d.toReal))
      have h3 : polaronR d U ^ 2 / x ^ 2 * (kinConstK d * (h : ℝ) ^ (1 + 2 / d.toReal)) =
          kinConstK d * rhoStarConst d ^ ((2 : ℝ) / d.toReal) * (h : ℝ) := by
        rw [hR2_x2]; calc _ = kinConstK d * rhoStarConst d ^ ((2 : ℝ) / d.toReal) *
          ((h : ℝ) ^ (-(2 : ℝ) / d.toReal) * (h : ℝ) ^ (1 + 2 / d.toReal)) := by ring
          _ = _ := by rw [hpow_1]
      have h4 : 16 * (polaronR d U ^ 2 / x ^ 3) * (kinConstK d * (h : ℝ) ^ (1 + 2 / d.toReal)) ≤
          4 * kinConstK d * rhoStarConst d ^ ((3 : ℝ) / d.toReal) * (h : ℝ) ^ (1 - 1 / d.toReal) := by
        have h4a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR2_x3 (by norm_num : (0 : ℝ) ≤ 16))
          (by positivity : 0 ≤ kinConstK d * (h : ℝ) ^ (1 + 2 / d.toReal))
        have h4b : 16 * ((1 / 4 : ℝ) * rhoStarConst d ^ ((3 : ℝ) / d.toReal) * (h : ℝ) ^ (-(3 : ℝ) / d.toReal)) *
            (kinConstK d * (h : ℝ) ^ (1 + 2 / d.toReal)) =
            4 * kinConstK d * rhoStarConst d ^ ((3 : ℝ) / d.toReal) * (h : ℝ) ^ (1 - 1 / d.toReal) := by
          calc _ = 4 * kinConstK d * rhoStarConst d ^ ((3 : ℝ) / d.toReal) *
                ((h : ℝ) ^ (-(3 : ℝ) / d.toReal) * (h : ℝ) ^ (1 + 2 / d.toReal)) := by ring
            _ = _ := by rw [hpow_2]
        linarith only [h4a, h4b]
      have hnn : 0 ≤ kinConstK d * rhoStarConst d ^ ((3 : ℝ) / d.toReal) * (h : ℝ) ^ (1 - 1 / d.toReal) := by positivity
      linarith only [h2, h3, h4, hnn,
        show (polaronR d U ^ 2 / x ^ 2 + 16 * (polaronR d U ^ 2 / x ^ 3)) *
          (kinConstK d * (h : ℝ) ^ (1 + 2 / d.toReal)) =
          polaronR d U ^ 2 / x ^ 2 * (kinConstK d * (h : ℝ) ^ (1 + 2 / d.toReal)) +
          16 * (polaronR d U ^ 2 / x ^ 3) * (kinConstK d * (h : ℝ) ^ (1 + 2 / d.toReal)) by ring]
    have hterm2 : (polaronR d U ^ 2 * (1 / (m : ℝ) ^ 2)) * (C_w * (h : ℝ) ^ (1 + 1 / d.toReal)) ≤
        4 * C_w * rhoStarConst d ^ ((2 : ℝ) / d.toReal) * (h : ℝ) ^ (1 - 1 / d.toReal) := by
      have h1 : polaronR d U ^ 2 * (1 / (m : ℝ) ^ 2) ≤ 4 * (polaronR d U ^ 2 / x ^ 2) := by
        have h1a := mul_le_mul_of_nonneg_left hinv_4 (sq_nonneg (polaronR d U))
        linarith only [h1a, show polaronR d U ^ 2 * (4 / x ^ 2) = 4 * (polaronR d U ^ 2 / x ^ 2) by ring]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ C_w * (h : ℝ) ^ (1 + 1 / d.toReal))
      have h3 : 4 * (polaronR d U ^ 2 / x ^ 2) * (C_w * (h : ℝ) ^ (1 + 1 / d.toReal)) =
          4 * C_w * rhoStarConst d ^ ((2 : ℝ) / d.toReal) * (h : ℝ) ^ (1 - 1 / d.toReal) := by
        rw [hR2_x2]
        calc _ = 4 * C_w * rhoStarConst d ^ ((2 : ℝ) / d.toReal) *
              ((h : ℝ) ^ (-(2 : ℝ) / d.toReal) * (h : ℝ) ^ (1 + 1 / d.toReal)) := by ring
          _ = _ := by rw [hpow_3]
      linarith only [h2, h3]
    linarith only [hstep1, hterm1, hterm2,
      show (polaronR d U ^ 2 * (1 / (m : ℝ) ^ 2)) *
        (kinConstK d * (h : ℝ) ^ (1 + 2 / d.toReal) + C_w * (h : ℝ) ^ (1 + 1 / d.toReal)) =
        (polaronR d U ^ 2 * (1 / (m : ℝ) ^ 2)) * (kinConstK d * (h : ℝ) ^ (1 + 2 / d.toReal)) +
        (polaronR d U ^ 2 * (1 / (m : ℝ) ^ 2)) * (C_w * (h : ℝ) ^ (1 + 1 / d.toReal)) by ring]
  -- Combine exchange + kinetic bounds for `Y_h`!
  have hY_final : polaronR d U ^ 2 * torusY d L U h ≤
      kappaConst d * (h : ℝ) + C₀ * (h : ℝ) ^ (1 - 1 / d.toReal) := by
    have hmul := mul_le_mul_of_nonneg_left hY_le (sq_nonneg (polaronR d U))
    have hκ := kappa_eq_formula d
    have hpow_nn : 0 ≤ (h : ℝ) ^ (1 - 1 / d.toReal) := Real.rpow_nonneg hh_pos.le _
    dsimp only [C₀]
    rw [hκ]
    have hsplit_ex :
        polaronR d U ^ 2 * (exchangeJ U * (exchangeDensity d.toNat * (m : ℝ) ^ d.toNat +
          C_tr * (m : ℝ) ^ d.toNat / (m : ℝ)) +
          Real.pi ^ 2 / (m : ℝ) ^ 2 * ∑ k ∈ S, ∑ j : Fin d.toNat, ((k j : ℕ) : ℝ) ^ 2) =
        polaronR d U ^ 2 * exchangeJ U * (exchangeDensity d.toNat * (m : ℝ) ^ d.toNat) +
        polaronR d U ^ 2 * exchangeJ U * (C_tr * (m : ℝ) ^ d.toNat / (m : ℝ)) +
        polaronR d U ^ 2 * (Real.pi ^ 2 / (m : ℝ) ^ 2 * ∑ k ∈ S, ∑ j : Fin d.toNat, ((k j : ℕ) : ℝ) ^ 2) := by ring
    have h_rhs :
        (exchangeDensity d.toNat / rhoStarConst d + kinConstK d * rhoStarConst d ^ ((2 : ℝ) / d.toReal)) * (h : ℝ) +
          (8 * kinConstK d * rhoStarConst d ^ ((3 : ℝ) / d.toReal) +
            4 * C_w * rhoStarConst d ^ ((2 : ℝ) / d.toReal) +
            C_tr * rhoStarConst d ^ (-((d.toReal - 1) / d.toReal)) + 1) * (h : ℝ) ^ (1 - 1 / d.toReal) =
        (exchangeDensity d.toNat / rhoStarConst d) * (h : ℝ) +
        kinConstK d * rhoStarConst d ^ ((2 : ℝ) / d.toReal) * (h : ℝ) +
        (8 * kinConstK d * rhoStarConst d ^ ((3 : ℝ) / d.toReal) +
          4 * C_w * rhoStarConst d ^ ((2 : ℝ) / d.toReal)) * (h : ℝ) ^ (1 - 1 / d.toReal) +
        C_tr * rhoStarConst d ^ (-((d.toReal - 1) / d.toReal)) * (h : ℝ) ^ (1 - 1 / d.toReal) +
        (h : ℝ) ^ (1 - 1 / d.toReal) := by ring
    linarith only [hmul, hsplit_ex, hex_main, hex_err, hkin_bound, hpow_nn, h_rhs]
  -- Transfer to `X_h` via `[G, Theorem 1.2]` (`theorem_1_2_uniform_comparison`)!
  have hX_final : polaronR d U ^ 2 * torusX d L U h ≤
      kappaConst d * (h : ℝ) + C₀ * (h : ℝ) ^ (1 - 1 / d.toReal) + ζ * (h : ℝ) := by
    have hdiff := hcmp L U h hL hU_cmp hh1 hhN
    have hXle : torusX d L U h ≤ torusY d L U h + C_cmp * (h : ℝ) * U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
      linarith [(abs_le.mp hdiff).2]
    have hR2U : polaronR d U ^ 2 * U ^ (-(2 : ℝ) / (d.toReal + 1)) ≤ polaronR d U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
      have hUeq : U = 4 * polaronR d U ^ (d.toReal + 2) := by
        unfold polaronR exchangeJ
        rw [← Real.rpow_mul (div_nonneg (by norm_num) hU_pos.le)]
        have hexp : -(1 : ℝ) / (d.toReal + 2) * (d.toReal + 2) = -1 := by
          field_simp [(show d.toReal + 2 ≠ 0 by linarith)]
        rw [hexp, Real.rpow_neg_one, inv_div]; field_simp
      have hUrpow : U ^ (-(2 : ℝ) / (d.toReal + 1)) =
          (4 : ℝ) ^ (-(2 : ℝ) / (d.toReal + 1)) *
            polaronR d U ^ ((d.toReal + 2) * (-(2 : ℝ) / (d.toReal + 1))) := by
        conv_lhs => rw [hUeq]
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hR_pos.le]
      rw [hUrpow]
      have h4le : (4 : ℝ) ^ (-(2 : ℝ) / (d.toReal + 1)) ≤ 1 := by
        rw [show -(2 : ℝ) / (d.toReal + 1) = -(2 / (d.toReal + 1)) by ring, Real.rpow_neg (by norm_num)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by positivity))
      have hexp : 2 + (d.toReal + 2) * (-(2 : ℝ) / (d.toReal + 1)) = -(2 : ℝ) / (d.toReal + 1) := by
        field_simp [(show d.toReal + 1 ≠ 0 by linarith)]; ring
      calc polaronR d U ^ 2 * ((4 : ℝ) ^ (-(2 : ℝ) / (d.toReal + 1)) * polaronR d U ^ ((d.toReal + 2) * (-(2 : ℝ) / (d.toReal + 1))))
          = (4 : ℝ) ^ (-(2 : ℝ) / (d.toReal + 1)) *
              (polaronR d U ^ (2 : ℝ) * polaronR d U ^ ((d.toReal + 2) * (-(2 : ℝ) / (d.toReal + 1)))) := by
            rw [Real.rpow_two]; ring
        _ = (4 : ℝ) ^ (-(2 : ℝ) / (d.toReal + 1)) * polaronR d U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
            rw [← Real.rpow_add hR_pos, hexp]
        _ ≤ 1 * polaronR d U ^ (-(2 : ℝ) / (d.toReal + 1)) :=
            mul_le_mul_of_nonneg_right h4le (Real.rpow_nonneg hR_pos.le _)
        _ = _ := one_mul _
    have hCcmp_err : C_cmp * polaronR d U ^ (-(2 : ℝ) / (d.toReal + 1)) ≤ ζ := by
      have hR_cmp : (C_cmp / ζ) ^ ((d.toReal + 1) / 2) ≤ polaronR d U := by
        have := (le_max_right _ _).trans hR_ge
        have := (le_max_right _ _).trans this
        linarith
      have hpow := Real.rpow_le_rpow (by positivity) hR_cmp (by positivity : 0 ≤ (2 : ℝ) / (d.toReal + 1))
      rw [← Real.rpow_mul (by positivity)] at hpow
      have hexp : (d.toReal + 1) / 2 * (2 / (d.toReal + 1)) = 1 := by
        field_simp [(show d.toReal + 1 ≠ 0 by linarith)]
      rw [hexp, Real.rpow_one] at hpow
      rw [show -(2 : ℝ) / (d.toReal + 1) = -(2 / (d.toReal + 1)) by ring, Real.rpow_neg hR_pos.le]
      have hinv : (polaronR d U ^ (2 / (d.toReal + 1)))⁻¹ ≤ (C_cmp / ζ)⁻¹ :=
        inv_anti₀ (by positivity) hpow
      calc C_cmp * (polaronR d U ^ (2 / (d.toReal + 1)))⁻¹
          ≤ C_cmp * (C_cmp / ζ)⁻¹ := mul_le_mul_of_nonneg_left hinv hCcmp_pos.le
        _ = ζ := by field_simp [hCcmp_pos.ne', hζ.ne']
    have hmul := mul_le_mul_of_nonneg_left hXle (sq_nonneg (polaronR d U))
    have herr : polaronR d U ^ 2 * (C_cmp * (h : ℝ) * U ^ (-(2 : ℝ) / (d.toReal + 1))) ≤ ζ * (h : ℝ) := by
      calc polaronR d U ^ 2 * (C_cmp * (h : ℝ) * U ^ (-(2 : ℝ) / (d.toReal + 1)))
          = C_cmp * (polaronR d U ^ 2 * U ^ (-(2 : ℝ) / (d.toReal + 1))) * (h : ℝ) := by ring
        _ ≤ C_cmp * polaronR d U ^ (-(2 : ℝ) / (d.toReal + 1)) * (h : ℝ) := by gcongr
        _ ≤ ζ * (h : ℝ) := mul_le_mul_of_nonneg_right hCcmp_err hh_pos.le
    linarith only [hmul, herr, hY_final,
      show polaronR d U ^ 2 * (torusY d L U h + C_cmp * (h : ℝ) * U ^ (-(2 : ℝ) / (d.toReal + 1))) =
        polaronR d U ^ 2 * torusY d L U h +
        polaronR d U ^ 2 * (C_cmp * (h : ℝ) * U ^ (-(2 : ℝ) / (d.toReal + 1))) by ring]
  exact ⟨hX_final, hY_final⟩

end HubbardSurface.Sec6
