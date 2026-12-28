-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Sec7TypicalBase

/-!
# Section 7.3 & 7.4: Near-Minimal Energy States (Proposition 7.2) and Main Theorem 1.5

For each plateau site the gauged one-particle density matrix satisfies local
impurity and trace-norm estimates in terms of the errors from Section 7.3.
-/

@[expose] public section

noncomputable section

namespace HubbardSurface.Sec7

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface
open HubbardSurface.Sec1
open HubbardFerro.Hooks
open HubbardTexture (TorMom Mom)
open HubbardDoping.Spin (Cfg Op Dir Label nvec dirVec)
open HubbardFerro.Holes (matTraceNorm matHS)
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder ENNReal BoundedContinuousFunction

set_option maxHeartbeats 1200000 in
/-- Core helper for Step 3 Part A parameterized by an abstract lifted subset `Ωzi` so `Γ`'s
matrix index type stays atomic during elaboration. -/
private lemma step3_single_window_bounds_core (d : Dim) (L : ℕ) [NeZero L]
    {n₀ s₀ : ℕ} (hn₀ : 1 ≤ n₀) (hs₀ : 1 ≤ s₀)
    {R ℓ ℓ' : ℝ} (hR1 : 1 ≤ R) (hℓ : 0 < ℓ)
    (hℓ'_ge : 4 * (ℓ + 3) ≤ ℓ') (hL_big : (2 * ℓ' + 4) * R < (L : ℝ) / 2)
    (hμ_pi : kappaConst d * R ^ (-2 : ℤ) ≤ Real.pi ^ 2 / 4)
    (center : Site d.toNat L) (side : ℝ) (hside : 0 < side ∧ side < (L : ℝ) / 2)
    (η : Site d.toNat L → ℝ) (_hη_01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1)
    (hη_supp : ∀ y, η y ≠ 0 → y ∈ windowBox d L R (side / R) center)
    (Ω : Finset (Site d.toNat L))
    (Ωzi : Finset (Fin d.toNat → ℤ))
    (hΩzi_eq : Ωzi = liftTorusBox d L center (Ω ∩ windowBox d L R (side / R) center))
    (χ_tor : Site d.toNat L → Fin 2 → ℂ)
    (hχ_unit : ∀ y, ∑ a : Fin 2, ‖χ_tor y a‖ ^ 2 = 1)
    (Γ : Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ)
    (hΓ_adm : IsAdmissibleGamma Ωzi (fun z => χ_tor (fun j => center j + (z j : ZMod L))) Γ)
    (ρ_hole : Module.End ℂ (Fock (Site d.toNat L)))
    (hρ_pos : ρ_hole.IsPositive) (hρ_tr : LinearMap.trace ℂ _ ρ_hole = 1)
    (hΓ_def : ∀ p q : ↥Ωzi × Fin 2,
      let xp : Site d.toNat L := fun j => center j + (p.1.1 j : ZMod L)
      let xq : Site d.toNat L := fun j => center j + (q.1.1 j : ZMod L)
      Γ p q =
        (η xp : ℂ) * χ_tor xp p.2 *
          LinearMap.trace ℂ (Fock (Site d.toNat L)) (create xq * annihilate xp * ρ_hole) *
          (η xq : ℂ) * conj (χ_tor xq q.2))
    (x : Site d.toNat L) (hxΩ : x ∈ Ω)
    (hplat : ∀ y ∈ windowBox d L R (2 * ℓ' + 4) x, η y = 1) :
    let μ := kappaConst d * R ^ (-2 : ℤ)
    let χ := fun z : Fin d.toNat → ℤ => χ_tor (fun j => center j + (z j : ZMod L))
    let W_0 := typicalWindowBox d L R (ℓ + 2) x
    let W' := windowBox d L R ℓ' x
    let zOf := fun y : Site d.toNat L => fun j : Fin d.toNat => torusCoord (y j - center j)
    let trOut := ∑ y ∈ W_0 \ Ω,
      (LinearMap.trace ℂ (Fock (Site d.toNat L)) (create y * annihilate y * ρ_hole)).re
    let locImp := ∑ z : ↥Ωzi,
      if (fun j => center j + (z.1 j : ZMod L)) ∈ W_0 then
        ∑ a : Fin 2, ((Γ - Γ * Γ) (z, a) (z, a)).re
      else 0
    let locHS := ∑ z : ↥Ωzi,
      if (fun j => center j + (z.1 j : ZMod L)) ∈ W_0 then
        ∑ a : Fin 2, ∑ q : ↥Ωzi × Fin 2,
          ‖(Γ - fermiMat d n₀ s₀ μ Ωzi * projMat Ωzi χ) (z, a) q‖ ^ 2
      else 0
    let locMag := ∑ y ∈ W', ∑ a : Fin 3,
      (magField Ωzi χ (zOf y) a - magField Ωzi χ (zOf x) a) ^ 2
    let tailF := R ^ d.toNat * ∑' w : Fin d.toNat → ℤ,
      if (ℓ' * R / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((w j : ℤ) : ℝ) ^ 2 then
        ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ w‖ ^ 2
      else 0
    let errY := 2 * locHS + 4 * fermiRho d n₀ s₀ μ * locMag +
      8 * (W_0.card : ℝ) * (R ^ d.toNat)⁻¹ * tailF
    let B_core := locImp +
      (2 * Real.sqrt ((W_0.card : ℝ) * fermiRho d n₀ s₀ μ) + Real.sqrt errY) * Real.sqrt errY +
      (fermiRho d n₀ s₀ μ * locMag + (W_0.card : ℝ) * (R ^ d.toNat)⁻¹ * tailF) +
      (2 * Real.sqrt ((W_0.card : ℝ) * fermiRho d n₀ s₀ μ) *
        Real.sqrt (fermiRho d n₀ s₀ μ * locMag) + fermiRho d n₀ s₀ μ * locMag) +
      (W_0.card : ℝ) * |fermiRho d n₀ s₀ μ - fermiDensity d μ|
    ∃ (hsub : W_0 ⊆ W') (u : ↥W' → ℂ),
      (∀ y : ↥W', ‖u y‖ = 1) ∧
      let γ : Matrix ↥W' ↥W' ℂ := Matrix.of fun y₁ y₂ =>
        star (u y₁) * u y₂ *
          LinearMap.trace ℂ (Fock (Site d.toNat L)) (create y₂.1 * annihilate y₁.1 * ρ_hole)
      let γ₀ : Matrix ↥W_0 ↥W_0 ℂ := Matrix.of fun y₁ y₂ =>
        γ ⟨y₁.1, hsub y₁.2⟩ ⟨y₂.1, hsub y₂.2⟩
      γ.PosSemidef ∧ (1 - γ).PosSemidef ∧
      (∑ y : ↥W_0, ((γ - γ * γ) ⟨y.1, hsub y.2⟩ ⟨y.1, hsub y.2⟩).re ≤
        trOut + locImp + 2 * locHS + 2 * (W_0.card : ℝ) * (R ^ d.toNat)⁻¹ * tailF) ∧
      (matTraceNorm (γ₀ - ballMat d L R (kappaConst d) x W_0) ≤
        B_core + 2 * Real.sqrt ((W_0.card : ℝ) * fermiDensity d μ + B_core + trOut) *
          Real.sqrt trOut + trOut) := by
  intro μ χ W_0 W' zOf trOut locImp locHS locMag tailF errY B_core
  let Qi := windowBox d L R (side / R) center
  have hR : 0 < R := lt_of_lt_of_le one_pos hR1
  have hκ : 0 < kappaConst d := kappaConst_pos d
  have hμ : 0 < μ := by dsimp [μ]; rw [zpow_neg, zpow_two]; positivity
  have hℓ'_pos : 0 < ℓ' := by linarith
  have hℓ'_mul : 4 * (ℓ + 3) * R ≤ ℓ' * R := mul_le_mul_of_nonneg_right hℓ'_ge hR.le
  have hℓ'L : ℓ' * R < (L : ℝ) / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hR.le) hL_big
  have hℓ2L : (ℓ + 2) * R < (L : ℝ) / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hR.le) hℓ'L
  have hsL : (side / R) * R < (L : ℝ) / 2 := by
    rw [div_mul_cancel₀ _ hR.ne']; exact hside.2
  have hsub : W_0 ⊆ W' :=
    typicalWindowBox_sub_windowBox d L hR (by linarith) (by linarith) hℓ'L x
  have hW'_sub_plat : W' ⊆ windowBox d L R (2 * ℓ' + 4) x := by
    intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    exact ((Finset.mem_filter.mp hy).2 j).trans (by nlinarith)
  have hη_W' : ∀ y ∈ W', η y = 1 := fun y hy => hplat y (hW'_sub_plat hy)
  have hW'_sub_Qi : W' ⊆ Qi := fun y hy => hη_supp y (by rw [hη_W' y hy]; exact one_ne_zero)
  have hxW' : x ∈ W' := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    rw [sub_self]
    have h0 : torusCoord (0 : ZMod L) = 0 := by
      simpa using torusCoord_eq_of_bounds (L := L) (z := 0)
        (by have := NeZero.pos L; omega) (by omega)
    rw [h0]; simp; positivity
  have hxQi : x ∈ Qi := hW'_sub_Qi hxW'
  obtain ⟨hinj_Qi, hinv_Qi⟩ := liftTorusBox_injOn_of_lt_half d L hsL center
  have hzOf_inv : ∀ y : Site d.toNat L, (fun j => center j + (zOf y j : ZMod L)) = y := by
    intro y; funext j; dsimp [zOf]; rw [torusCoord_coe_zmod, add_sub_cancel]
  have hzOf_mem_iff : ∀ y ∈ W', zOf y ∈ Ωzi ↔ y ∈ Ω := by
    intro y hy
    rw [hΩzi_eq]
    constructor
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨y', hy', heq⟩
      have hy'_eq : y' = y := hinj_Qi (Finset.mem_inter.mp hy').2 (hW'_sub_Qi hy) heq
      subst hy'_eq
      exact (Finset.mem_inter.mp hy').1
    · intro hyΩ
      exact Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hyΩ, hW'_sub_Qi hy⟩)
  have hzx_mem : zOf x ∈ Ωzi := (hzOf_mem_iff x hxW').mpr hxΩ
  have hbij_Ωzi : ∀ (g : ↥Ωzi → ℝ),
      (∑ y : ↥W_0, if hy : y.1 ∈ Ω then
        g ⟨zOf y.1, (hzOf_mem_iff y.1 (hsub y.2)).mpr hy⟩
      else 0) =
      ∑ z : ↥Ωzi, if (fun j => center j + (z.1 j : ZMod L)) ∈ W_0 then g z else 0 := by
    intro g
    let g_ext : (Fin d.toNat → ℤ) → ℝ := fun w => if hw : w ∈ Ωzi then g ⟨w, hw⟩ else 0
    let S_dom : Finset ↥W_0 := Finset.univ.filter (fun y : ↥W_0 => y.1 ∈ Ω)
    let T_cod : Finset ↥Ωzi := Finset.univ.filter (fun z : ↥Ωzi =>
      (fun j => center j + (z.1 j : ZMod L)) ∈ W_0)
    have hL : (∑ y : ↥W_0, if hy : y.1 ∈ Ω then
          g ⟨zOf y.1, (hzOf_mem_iff y.1 (hsub y.2)).mpr hy⟩
        else 0) =
        ∑ y ∈ S_dom, g_ext (zOf y.1) := by
      dsimp only [S_dom]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y.1 ∈ Ω
      · have hz : zOf y.1 ∈ Ωzi := (hzOf_mem_iff y.1 (hsub y.2)).mpr hy
        simp [hy, g_ext, hz]
      · simp [hy]
    have hR_eq : (∑ z : ↥Ωzi, if (fun j => center j + (z.1 j : ZMod L)) ∈ W_0 then g z else 0) =
        ∑ z ∈ T_cod, g_ext z.1 := by
      dsimp only [T_cod]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : (fun j => center j + (z.1 j : ZMod L)) ∈ W_0
      · simp [hz, g_ext, z.2]
      · simp [hz]
    rw [hL, hR_eq]
    refine Finset.sum_bij
      (fun (y : ↥W_0) (hy : y ∈ S_dom) =>
        (⟨zOf y.1, (hzOf_mem_iff y.1 (hsub y.2)).mpr (Finset.mem_filter.mp hy).2⟩ : ↥Ωzi))
      (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hzOf_inv y.1]; exact y.2⟩)
      (fun y₁ _ y₂ _ heq => by
        have hz_eq : zOf y₁.1 = zOf y₂.1 := congrArg Subtype.val heq
        exact Subtype.ext (hinj_Qi (hW'_sub_Qi (hsub y₁.2)) (hW'_sub_Qi (hsub y₂.2)) hz_eq))
      (fun z hz => by
        have hzW0 : (fun j => center j + (z.1 j : ZMod L)) ∈ W_0 := (Finset.mem_filter.mp hz).2
        have hz_mem : z.1 ∈ liftTorusBox d L center (Ω ∩ Qi) := hΩzi_eq ▸ z.2
        have hz_inv_c := (liftTorusBox_card_and_inv d L hsL center
          (Finset.inter_subset_right : Ω ∩ Qi ⊆ Qi)).2 z.1 hz_mem
        exact ⟨⟨fun j => center j + (z.1 j : ZMod L), hzW0⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hz_inv_c.1).1⟩,
          Subtype.ext (funext hz_inv_c.2)⟩)
      (fun _ _ => rfl)
  -- Gauge phases on `↥W'`
  have hgauge_ex : ∀ y : ↥W', ∃ (u_y : ℂ) (v_y : ℝ),
      ‖u_y‖ = 1 ∧ 0 ≤ v_y ∧ v_y ≤ 1 ∧
      u_y * (star (χ_tor x) ⬝ᵥ χ_tor y.1) = (v_y : ℂ) ∧
      1 - v_y ≤ (1 / 4 : ℝ) * ∑ a : Fin 3,
        (HubbardFerro.blochVec (χ_tor y.1) a - HubbardFerro.blochVec (χ_tor x) a) ^ 2 :=
    fun y => hook_D5_gauge_phase_bound (χ_tor x) (χ_tor y.1) (hχ_unit x) (hχ_unit y.1)
  choose u v hu_norm hv_nn hv_le huv hv_bloch using hgauge_ex
  let γ : Matrix ↥W' ↥W' ℂ := Matrix.of fun y₁ y₂ =>
    star (u y₁) * u y₂ *
      LinearMap.trace ℂ (Fock (Site d.toNat L)) (create y₂.1 * annihilate y₁.1 * ρ_hole)
  let γ₀ : Matrix ↥W_0 ↥W_0 ℂ := Matrix.of fun y₁ y₂ =>
    γ ⟨y₁.1, hsub y₁.2⟩ ⟨y₂.1, hsub y₂.2⟩
  obtain ⟨hγ_psd, h1γ_psd⟩ :=
    gauge_window_oneRDM_posSemidef_and_le_one W' u hu_norm ρ_hole hρ_pos hρ_tr
  have hγh : γᴴ = γ := hγ_psd.isHermitian
  -- Key distance helper: for `y ∈ W_0` and `w ∉ liftTorusBox d L center W'`, `|zOf y - w|_2^2 ≥ (ℓ' R / 4)^2`
  have hdist_out : ∀ (y : ↥W_0) (w : Fin d.toNat → ℤ),
      w ∉ liftTorusBox d L center W' →
      (ℓ' * R / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((zOf y.1 j - w j : ℤ) : ℝ) ^ 2 := by
    intro y w hw_not
    by_contra hlt_sq
    push Not at hlt_sq
    -- Every coordinate satisfies `|zOf y.1 j - w j| < ℓ' * R / 4`
    have hcoord_lt : ∀ j : Fin d.toNat, |((zOf y.1 j - w j : ℤ) : ℝ)| < ℓ' * R / 4 := by
      intro j
      have hj_le : ((zOf y.1 j - w j : ℤ) : ℝ) ^ 2 ≤
          ∑ k : Fin d.toNat, ((zOf y.1 k - w k : ℤ) : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin d.toNat => ((zOf y.1 k - w k : ℤ) : ℝ) ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      have hj_lt : ((zOf y.1 j - w j : ℤ) : ℝ) ^ 2 < (ℓ' * R / 4) ^ 2 :=
        lt_of_le_of_lt hj_le hlt_sq
      rw [← sq_abs ((zOf y.1 j - w j : ℤ) : ℝ)] at hj_lt
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hj_lt
    -- Then `yw := center + w` lies in `W'` AND lifts back to `w`, contradicting `w ∉ liftTorusBox W'`!
    let yw : Site d.toNat L := fun j => center j + (w j : ZMod L)
    have hy_bd := (Finset.mem_filter.mp y.2).2
    have hyw_in_W' : yw ∈ W' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      -- `yw j - x j` has integer representative `(w j - zOf y.1 j) + windowCoord (y.1 j - x j)`
      let dz : ℤ := (w j - zOf y.1 j) + windowCoord (y.1 j - x j)
      have hdz_cast : (dz : ZMod L) = yw j - x j := by
        dsimp [dz, yw, zOf]
        rw [Int.cast_add, Int.cast_sub, torusCoord_coe_zmod, windowCoord_coe_zmod]
        abel
      have hdz_abs : |(dz : ℝ)| ≤ ℓ' * R / 2 := by
        dsimp [dz]; push_cast
        have h1 := abs_lt.mp (hcoord_lt j)
        push_cast at h1
        have h2 := hy_bd j
        rw [abs_le]
        exact ⟨by linarith [h1.1, h1.2, h2.1, hℓ'_mul], by linarith [h1.1, h1.2, h2.2, hℓ'_mul]⟩
      have hdz_tc : torusCoord (yw j - x j) = dz := by
        rw [← hdz_cast]
        refine torusCoord_eq_of_bounds ?_ ?_
        · have : -(L : ℝ) < 2 * (dz : ℝ) := by linarith [(abs_le.mp hdz_abs).1, hℓ'L]
          exact_mod_cast this
        · have : 2 * (dz : ℝ) < (L : ℝ) := by linarith [(abs_le.mp hdz_abs).2, hℓ'L]
          exact (by exact_mod_cast this : 2 * dz < (L : ℤ)).le
      rw [hdz_tc]; exact hdz_abs
    have hzOf_yw : zOf yw = w := by
      funext j
      dsimp [zOf, yw]
      rw [add_sub_cancel_left]
      have hyQi : y.1 ∈ Qi := hW'_sub_Qi (hsub y.2)
      have hz_y := abs_le.mp ((Finset.mem_filter.mp hyQi).2 j)
      have h1 := abs_lt.mp (hcoord_lt j)
      push_cast at h1
      rw [div_mul_cancel₀ _ hR.ne'] at hz_y
      refine torusCoord_eq_of_bounds ?_ ?_
      · have : -(L : ℝ) < 2 * (w j : ℝ) := by linarith [hz_y.1, h1.1, h1.2, hside.2, hL_big, hR.le]
        exact_mod_cast this
      · have : 2 * (w j : ℝ) < (L : ℝ) := by linarith [hz_y.2, h1.1, h1.2, hside.2, hL_big, hR.le]
        exact (by exact_mod_cast this : 2 * w j < (L : ℤ)).le
    exact hw_not (hzOf_yw ▸ Finset.mem_image_of_mem zOf hyw_in_W')
  -- Tail sum bound for a single `y ∈ W_0`
  have htail_row : ∀ y : ↥W_0,
      ∑' w : Fin d.toNat → ℤ,
        (if w ∉ liftTorusBox d L center W' then
          ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - w)‖ ^ 2
        else 0) ≤ (R ^ d.toNat)⁻¹ * tailF := by
    intro y
    have hparseval := (hasSum_fermiLatKernel_sq_aux d n₀ s₀ μ).summable
    have hshift_eq :
        (∑' w : Fin d.toNat → ℤ,
          if w ∉ liftTorusBox d L center W' then
            ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - w)‖ ^ 2
          else 0) =
        ∑' u : Fin d.toNat → ℤ,
          if zOf y.1 - u ∉ liftTorusBox d L center W' then
            ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ u‖ ^ 2
          else 0 := by
      let eqv : (Fin d.toNat → ℤ) ≃ (Fin d.toNat → ℤ) :=
        { toFun := fun w => zOf y.1 - w
          invFun := fun u => zOf y.1 - u
          left_inv := fun w => sub_sub_cancel _ _
          right_inv := fun u => sub_sub_cancel _ _ }
      rw [← eqv.tsum_eq]
      congr 1; funext w
      have h1 : zOf y.1 - eqv w = w := sub_sub_cancel _ _
      rw [h1]; rfl
    rw [hshift_eq]
    have hdom_summable : Summable (fun u : Fin d.toNat → ℤ =>
        if (ℓ' * R / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((u j : ℤ) : ℝ) ^ 2 then
          ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ u‖ ^ 2
        else 0) :=
      Summable.of_nonneg_of_le (fun u => by split_ifs <;> positivity)
        (fun u => by
          by_cases hc : (ℓ' * R / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((u j : ℤ) : ℝ) ^ 2
          · rw [ite_eq_left hc]
          · rw [ite_eq_right hc]; exact sq_nonneg _) hparseval
    have hle_tsum :
        (∑' u : Fin d.toNat → ℤ,
          if zOf y.1 - u ∉ liftTorusBox d L center W' then
            ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ u‖ ^ 2
          else 0) ≤
        ∑' u : Fin d.toNat → ℤ,
          if (ℓ' * R / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((u j : ℤ) : ℝ) ^ 2 then
            ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ u‖ ^ 2
          else 0 := by
      refine Summable.tsum_le_tsum (fun u => ?_)
        (Summable.of_nonneg_of_le (fun u => by split_ifs <;> positivity)
          (fun u => by
            by_cases hc : zOf y.1 - u ∉ liftTorusBox d L center W'
            · rw [ite_eq_left hc]
            · rw [ite_eq_right hc]; exact sq_nonneg _) hparseval)
        hdom_summable
      by_cases hout : zOf y.1 - u ∉ liftTorusBox d L center W'
      · rw [ite_eq_left hout]
        have hd := hdist_out y (zOf y.1 - u) hout
        have heq_u : ∀ j, zOf y.1 j - (zOf y.1 - u) j = u j := fun j => sub_sub_cancel _ _
        simp_rw [heq_u] at hd
        rw [ite_eq_left hd]
      · rw [ite_eq_right hout]
        split_ifs <;> positivity
    calc _ ≤ _ := hle_tsum
      _ = (R ^ d.toNat)⁻¹ * tailF := by
          dsimp only [tailF]; rw [inv_mul_cancel_left₀ (pow_ne_zero _ hR.ne')]
  -- `locMag` bounds `|(liftTorusBox W') \ Ωzi|`!
  have hcard_out_W' : (((liftTorusBox d L center W') \ Ωzi).card : ℝ) ≤ locMag := by
    have hmag_x : ∑ a : Fin 3, (magField Ωzi χ (zOf x) a) ^ 2 = 1 := by
      have h1 : ∀ a : Fin 3, magField Ωzi χ (zOf x) a = HubbardFerro.blochVec (χ_tor x) a := by
        intro a; unfold magField
        rw [ite_eq_left hzx_mem]
        dsimp only [χ]; rw [hzOf_inv x]
      simp_rw [h1]
      -- Norm of Bloch vector of unit spinor `χ_tor x` is 1 (`gauge_phase_bound` at `χ = -χ` or direct!)
      have h0 := hχ_unit x
      have hnorm0 : (χ_tor x 0).re ^ 2 + (χ_tor x 0).im ^ 2 +
          ((χ_tor x 1).re ^ 2 + (χ_tor x 1).im ^ 2) = 1 := by
        have h0' : Complex.normSq (χ_tor x 0) + Complex.normSq (χ_tor x 1) = 1 := by
          simpa [Fin.sum_univ_two, Complex.sq_norm] using h0
        simp only [Complex.normSq_apply] at h0'
        linarith
      rw [Fin.sum_univ_three]
      have hb0 : HubbardFerro.blochVec (χ_tor x) 0 =
          2 * ((χ_tor x 0).re * (χ_tor x 1).re + (χ_tor x 0).im * (χ_tor x 1).im) := by
        simp [HubbardFerro.blochVec, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      have hb1 : HubbardFerro.blochVec (χ_tor x) 1 =
          2 * ((χ_tor x 0).re * (χ_tor x 1).im - (χ_tor x 0).im * (χ_tor x 1).re) := by
        simp [HubbardFerro.blochVec, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      have hb2 : HubbardFerro.blochVec (χ_tor x) 2 =
          (χ_tor x 0).re ^ 2 + (χ_tor x 0).im ^ 2 - ((χ_tor x 1).re ^ 2 + (χ_tor x 1).im ^ 2) := by
        simp [HubbardFerro.blochVec, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [hb0, hb1, hb2]
      calc (2 * ((χ_tor x 0).re * (χ_tor x 1).re + (χ_tor x 0).im * (χ_tor x 1).im)) ^ 2 +
            (2 * ((χ_tor x 0).re * (χ_tor x 1).im - (χ_tor x 0).im * (χ_tor x 1).re)) ^ 2 +
            ((χ_tor x 0).re ^ 2 + (χ_tor x 0).im ^ 2 -
              ((χ_tor x 1).re ^ 2 + (χ_tor x 1).im ^ 2)) ^ 2
          = ((χ_tor x 0).re ^ 2 + (χ_tor x 0).im ^ 2 +
              ((χ_tor x 1).re ^ 2 + (χ_tor x 1).im ^ 2)) ^ 2 := by ring
        _ = 1 := by rw [hnorm0]; norm_num
    have hinjW' : Set.InjOn zOf (W' : Set (Site d.toNat L)) := hinj_Qi.mono hW'_sub_Qi
    have hsum_img : locMag =
        ∑ z ∈ liftTorusBox d L center W', ∑ a : Fin 3,
          (magField Ωzi χ z a - magField Ωzi χ (zOf x) a) ^ 2 := by
      dsimp only [locMag, liftTorusBox]
      exact (Finset.sum_image
        (f := fun z => ∑ a : Fin 3, (magField Ωzi χ z a - magField Ωzi χ (zOf x) a) ^ 2)
        (fun y₁ hy₁ y₂ hy₂ h => hinjW' hy₁ hy₂ h)).symm
    rw [hsum_img]
    have hsub_sdiff : (liftTorusBox d L center W') \ Ωzi ⊆ liftTorusBox d L center W' :=
      Finset.sdiff_subset
    calc (((liftTorusBox d L center W') \ Ωzi).card : ℝ)
        = ∑ z ∈ (liftTorusBox d L center W') \ Ωzi, (1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ z ∈ (liftTorusBox d L center W') \ Ωzi,
            ∑ a : Fin 3, (magField Ωzi χ z a - magField Ωzi χ (zOf x) a) ^ 2 := by
            refine Finset.sum_congr rfl fun z hz => ?_
            have hz_not : z ∉ Ωzi := (Finset.mem_sdiff.mp hz).2
            have hm0 : ∀ a : Fin 3, magField Ωzi χ z a = 0 := fun a => by
              unfold magField; exact ite_eq_right hz_not
            simp_rw [hm0, zero_sub, neg_sq]
            exact hmag_x.symm
      _ ≤ ∑ z ∈ liftTorusBox d L center W',
            ∑ a : Fin 3, (magField Ωzi χ z a - magField Ωzi χ (zOf x) a) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_sdiff
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨hsub, u, hu_norm, hγ_psd, h1γ_psd, ?_, ?_⟩
  -- Part 1: Idempotency defect `∑_{y ∈ W_0} ((γ - γ^2) y y).re`
  · have himp_γ_psd : (γ - γ * γ).PosSemidef := by
      have h1γh : (1 - γ)ᴴ = 1 - γ := h1γ_psd.isHermitian
      have hid : γ - γ * γ = γᴴ * (1 - γ) * γ + (1 - γ)ᴴ * γ * (1 - γ) := by
        rw [hγh, h1γh]
        simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.mul_assoc]
        abel
      rw [hid]
      exact (h1γ_psd.conjTranspose_mul_mul_same γ).add (hγ_psd.conjTranspose_mul_mul_same (1 - γ))
    -- Split `y ∈ W_0` into `y.1 ∉ Ω` (`≤ (γ y y).re`) and `y.1 ∈ Ω`
    let F_Ω := fermiMat d n₀ s₀ μ Ωzi
    let P_Ω := projMat Ωzi χ
    have hΓh : Γᴴ = Γ := hΓ_adm.1.isHermitian
    have hχ_Ωzi : ∀ z ∈ Ωzi, ∑ a : Fin 2, ‖χ z a‖ ^ 2 = 1 := fun z _ => hχ_unit _
    have hpt_y : ∀ y : ↥W_0,
        ((γ - γ * γ) ⟨y.1, hsub y.2⟩ ⟨y.1, hsub y.2⟩).re ≤
          (if y.1 ∉ Ω then
            (LinearMap.trace ℂ (Fock (Site d.toNat L)) (create y.1 * annihilate y.1 * ρ_hole)).re
          else 0) +
          (if hy : y.1 ∈ Ω then
            let zy : ↥Ωzi := ⟨zOf y.1, (hzOf_mem_iff y.1 (hsub y.2)).mpr hy⟩
            (∑ a : Fin 2, ((Γ - Γ * Γ) (zy, a) (zy, a)).re) +
            2 * (∑ a : Fin 2, ∑ q : ↥Ωzi × Fin 2, ‖(Γ - F_Ω * P_Ω) (zy, a) q‖ ^ 2) +
            2 * (R ^ d.toNat)⁻¹ * tailF
          else 0) := by
      intro y
      let y' : ↥W' := ⟨y.1, hsub y.2⟩
      have hdiag_γ : (γ y' y').re =
          (LinearMap.trace ℂ (Fock (Site d.toNat L)) (create y.1 * annihilate y.1 * ρ_hole)).re := by
        dsimp only [γ, Matrix.of_apply, y']
        have hu1 : star (u y') * u y' = 1 := by
          rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            hu_norm y', one_pow, Complex.ofReal_one]
        rw [hu1, one_mul]
      have hdiag_γ2 : ((γ * γ) y' y').re =
          ∑ w : ↥W',
            ‖LinearMap.trace ℂ (Fock (Site d.toNat L)) (create w.1 * annihilate y.1 * ρ_hole)‖ ^ 2 := by
        rw [Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hsym : γ w y' = conj (γ y' w) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hγh w) y').symm
        rw [hsym, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        dsimp only [γ, Matrix.of_apply, y']
        rw [norm_mul, norm_mul, norm_star, hu_norm, hu_norm, one_mul, one_mul]
      by_cases hyΩ : y.1 ∈ Ω
      · have hnot : ¬ (y.1 ∉ Ω) := not_not.mpr hyΩ
        rw [ite_eq_right hnot, zero_add, dite_eq_left hyΩ]
        let zy : ↥Ωzi := ⟨zOf y.1, (hzOf_mem_iff y.1 (hsub y.2)).mpr hyΩ⟩
        -- Compute `∑ a, (Γ (zy, a) (zy, a)).re` and `∑ a, ((Γ * Γ) (zy, a) (zy, a)).re`
        have hΓ_diag : ∑ a : Fin 2, (Γ (zy, a) (zy, a)).re = (γ y' y').re := by
          rw [hdiag_γ]
          have ha : ∀ a : Fin 2, (Γ (zy, a) (zy, a)).re =
              ‖χ_tor y.1 a‖ ^ 2 *
                (LinearMap.trace ℂ (Fock (Site d.toNat L))
                  (create y.1 * annihilate y.1 * ρ_hole)).re := by
            intro a
            rw [hΓ_def (zy, a) (zy, a)]
            dsimp only [zy]
            rw [hzOf_inv y.1, hη_W' y.1 (hsub y.2)]
            let trz := LinearMap.trace ℂ (Fock (Site d.toNat L))
              (create y.1 * annihilate y.1 * ρ_hole)
            have hc : χ_tor y.1 a * conj (χ_tor y.1 a) = ((‖χ_tor y.1 a‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            have hm : (1 : ℝ) * χ_tor y.1 a * trz * (1 : ℝ) * conj (χ_tor y.1 a) =
                ((‖χ_tor y.1 a‖ ^ 2 : ℝ) : ℂ) * trz := by
              calc ((1 : ℝ) : ℂ) * χ_tor y.1 a * trz * ((1 : ℝ) : ℂ) * conj (χ_tor y.1 a)
                  = (χ_tor y.1 a * conj (χ_tor y.1 a)) * trz := by push_cast; ring
                _ = ((‖χ_tor y.1 a‖ ^ 2 : ℝ) : ℂ) * trz := by rw [hc]
            change (((1 : ℝ) : ℂ) * χ_tor y.1 a * trz * ((1 : ℝ) : ℂ) * conj (χ_tor y.1 a)).re = _
            rw [hm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          simp_rw [ha, ← Finset.sum_mul, hχ_unit y.1, one_mul]
        have hΓ2_entry : ∀ (z₃ : ↥Ωzi),
            (∑ a : Fin 2, ∑ b : Fin 2, ‖Γ (zy, a) (z₃, b)‖ ^ 2) =
              (η (fun j => center j + (z₃.1 j : ZMod L))) ^ 2 *
                ‖LinearMap.trace ℂ (Fock (Site d.toNat L))
                  (create (fun j => center j + (z₃.1 j : ZMod L)) *
                    annihilate y.1 * ρ_hole)‖ ^ 2 := by
          intro z₃
          let x₃ : Site d.toNat L := fun j => center j + (z₃.1 j : ZMod L)
          have hab : ∀ (a b : Fin 2), ‖Γ (zy, a) (z₃, b)‖ ^ 2 =
              (η x₃) ^ 2 *
                ‖LinearMap.trace ℂ (Fock (Site d.toNat L))
                  (create x₃ * annihilate y.1 * ρ_hole)‖ ^ 2 *
                (‖χ_tor y.1 a‖ ^ 2 * ‖χ_tor x₃ b‖ ^ 2) := by
            intro a b
            rw [hΓ_def (zy, a) (z₃, b)]
            change ‖(η (fun j => center j + (zOf y.1 j : ZMod L)) : ℂ) *
                χ_tor (fun j => center j + (zOf y.1 j : ZMod L)) a *
                LinearMap.trace ℂ (Fock (Site d.toNat L)) (create x₃ *
                  annihilate (fun j => center j + (zOf y.1 j : ZMod L)) * ρ_hole) *
                (η x₃ : ℂ) * conj (χ_tor x₃ b)‖ ^ 2 = _
            rw [hzOf_inv y.1, hη_W' y.1 (hsub y.2)]
            simp only [Complex.ofReal_one, one_mul, norm_mul, Complex.norm_conj,
              Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
            ring
          simp_rw [hab, ← mul_assoc, ← Finset.mul_sum, hχ_unit x₃, mul_one, ← Finset.mul_sum,
            hχ_unit y.1, mul_one]; rfl
        have hΓ2_diag : ∑ a : Fin 2, ((Γ * Γ) (zy, a) (zy, a)).re =
            ∑ z₃ : ↥Ωzi, ∑ a : Fin 2, ∑ b : Fin 2, ‖Γ (zy, a) (z₃, b)‖ ^ 2 := by
          have ha : ∀ a : Fin 2, ((Γ * Γ) (zy, a) (zy, a)).re =
              ∑ z₃ : ↥Ωzi, ∑ b : Fin 2, ‖Γ (zy, a) (z₃, b)‖ ^ 2 := by
            intro a
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Complex.re_sum]
            refine Finset.sum_congr rfl fun z₃ _ => ?_
            rw [Complex.re_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            have hsym : Γ (z₃, b) (zy, a) = conj (Γ (zy, a) (z₃, b)) := by
              rw [← RCLike.star_def]
              exact (congrFun (congrFun hΓh (z₃, b)) (zy, a)).symm
            rw [hsym, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
          simp_rw [ha]
          exact Finset.sum_comm
        -- For `z₃ ∈ Ωzi` with `center + z₃ ∈ W'`, the term is bounded by `((γ * γ) y' y').re`!
        have hW'_ge :
            (∑ z₃ : ↥Ωzi,
              if (fun j => center j + (z₃.1 j : ZMod L)) ∈ W' then
                ∑ a : Fin 2, ∑ b : Fin 2, ‖Γ (zy, a) (z₃, b)‖ ^ 2
              else 0) ≤ ((γ * γ) y' y').re := by
          rw [hdiag_γ2]
          simp_rw [hΓ2_entry]
          let f_tr : Site d.toNat L → ℝ := fun u_s =>
            ‖LinearMap.trace ℂ (Fock (Site d.toNat L)) (create u_s * annihilate y.1 * ρ_hole)‖ ^ 2
          -- Inject `z₃ ∈ Ωzi` with `center + z₃ ∈ W'` into `↥W'`
          have h1 : (∑ z₃ : ↥Ωzi,
                if (fun j => center j + (z₃.1 j : ZMod L)) ∈ W' then
                  (η (fun j => center j + (z₃.1 j : ZMod L))) ^ 2 *
                    f_tr (fun j => center j + (z₃.1 j : ZMod L))
                else 0) =
              ∑ z₃ ∈ Finset.univ.filter (fun z₃ : ↥Ωzi =>
                (fun j => center j + (z₃.1 j : ZMod L)) ∈ W'),
                f_tr (fun j => center j + (z₃.1 j : ZMod L)) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr rfl fun z₃ hz₃ => ?_
            have hmW' := (Finset.mem_filter.mp hz₃).2
            rw [hη_W' _ hmW', one_pow, one_mul]
          rw [h1]
          let toSite : ↥Ωzi → Site d.toNat L := fun z₃ => fun j => center j + (z₃.1 j : ZMod L)
          have hinj_emb : Set.InjOn toSite
              (↑(Finset.univ.filter (fun z₃ : ↥Ωzi => toSite z₃ ∈ W')) : Set ↥Ωzi) := by
            intro z₁ _ z₂ _ heq
            apply Subtype.ext
            have hinv_z := (liftTorusBox_card_and_inv d L hsL center
              (Finset.inter_subset_right : Ω ∩ Qi ⊆ Qi)).2
            funext j
            have h1 := congrFun heq j
            dsimp only [toSite] at h1
            have hz₁_m : z₁.1 ∈ liftTorusBox d L center (Ω ∩ Qi) := hΩzi_eq ▸ z₁.2
            have hz₂_m : z₂.1 ∈ liftTorusBox d L center (Ω ∩ Qi) := hΩzi_eq ▸ z₂.2
            have hc1 := (hinv_z z₁.1 hz₁_m).2 j
            have hc2 := (hinv_z z₂.1 hz₂_m).2 j
            rw [← hc1, ← hc2, h1]
          change (∑ z₃ ∈ Finset.univ.filter (fun z₃ : ↥Ωzi => toSite z₃ ∈ W'),
            f_tr (toSite z₃)) ≤ ∑ w : ↥W', f_tr w.1
          rw [← Finset.sum_image (f := f_tr) hinj_emb]
          conv_rhs => rw [Finset.univ_eq_attach, Finset.sum_attach W' f_tr]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun u hu => by
              rcases Finset.mem_image.mp hu with ⟨z₃, hz₃, rfl⟩
              exact (Finset.mem_filter.mp hz₃).2)
            (fun _ _ _ => sq_nonneg _)
        -- Outside `W'`, bound `∑_{z₃ ∉ W'} ‖Γ(zy, z₃)‖^2 ≤ 2 * locHS_y + 2 * R^{-d} * tailF`
        have hout_W' :
            (∑ z₃ : ↥Ωzi,
              if (fun j => center j + (z₃.1 j : ZMod L)) ∉ W' then
                ∑ a : Fin 2, ∑ b : Fin 2, ‖Γ (zy, a) (z₃, b)‖ ^ 2
              else 0) ≤
            2 * (∑ a : Fin 2, ∑ q : ↥Ωzi × Fin 2, ‖(Γ - F_Ω * P_Ω) (zy, a) q‖ ^ 2) +
              2 * (R ^ d.toNat)⁻¹ * tailF := by
          have hpt_z3 : ∀ z₃ : ↥Ωzi,
              (if (fun j => center j + (z₃.1 j : ZMod L)) ∉ W' then
                ∑ a : Fin 2, ∑ b : Fin 2, ‖Γ (zy, a) (z₃, b)‖ ^ 2
              else 0) ≤
              2 * (∑ a : Fin 2, ∑ b : Fin 2, ‖(Γ - F_Ω * P_Ω) (zy, a) (z₃, b)‖ ^ 2) +
              (if z₃.1 ∉ liftTorusBox d L center W' then
                2 * ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zy.1 - z₃.1)‖ ^ 2
              else 0) := by
            intro z₃
            by_cases hnotW' : (fun j => center j + (z₃.1 j : ZMod L)) ∉ W'
            · rw [ite_eq_left hnotW']
              have hnot_lift : z₃.1 ∉ liftTorusBox d L center W' := by
                intro hmem
                rcases Finset.mem_image.mp hmem with ⟨u_w, hu_w, heq⟩
                have hz₃_m : z₃.1 ∈ liftTorusBox d L center (Ω ∩ Qi) := hΩzi_eq ▸ z₃.2
                have hz_inv : zOf (fun j => center j + (z₃.1 j : ZMod L)) = z₃.1 := by
                  funext j
                  exact ((liftTorusBox_card_and_inv d L hsL center
                    (Finset.inter_subset_right : Ω ∩ Qi ⊆ Qi)).2 z₃.1 hz₃_m).2 j
                have heq_site : u_w = (fun j => center j + (z₃.1 j : ZMod L)) :=
                  hinj_Qi (hW'_sub_Qi hu_w)
                    (Finset.mem_inter.mp ((liftTorusBox_card_and_inv d L hsL center
                      Finset.inter_subset_right).2 z₃.1 hz₃_m).1).2
                    (heq.trans hz_inv.symm)
                exact hnotW' (heq_site ▸ hu_w)
              rw [ite_eq_left hnot_lift]
              have hineq : ∀ a b : Fin 2,
                  ‖Γ (zy, a) (z₃, b)‖ ^ 2 ≤
                    2 * ‖(Γ - F_Ω * P_Ω) (zy, a) (z₃, b)‖ ^ 2 +
                      2 * ‖(F_Ω * P_Ω) (zy, a) (z₃, b)‖ ^ 2 := fun a b => by
                have h1 : ‖Γ (zy, a) (z₃, b)‖ ≤
                    ‖(Γ - F_Ω * P_Ω) (zy, a) (z₃, b)‖ + ‖(F_Ω * P_Ω) (zy, a) (z₃, b)‖ := by
                  simpa [Matrix.sub_apply] using
                    norm_add_le ((Γ - F_Ω * P_Ω) (zy, a) (z₃, b)) ((F_Ω * P_Ω) (zy, a) (z₃, b))
                nlinarith [sq_nonneg (‖(Γ - F_Ω * P_Ω) (zy, a) (z₃, b)‖ -
                  ‖(F_Ω * P_Ω) (zy, a) (z₃, b)‖), norm_nonneg (Γ (zy, a) (z₃, b))]
              have hFP_sum : ∑ a : Fin 2, ∑ b : Fin 2, ‖(F_Ω * P_Ω) (zy, a) (z₃, b)‖ ^ 2 =
                  ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zy.1 - z₃.1)‖ ^ 2 := by
                have hentry : ∀ a b : Fin 2,
                    (F_Ω * P_Ω) (zy, a) (z₃, b) =
                      HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zy.1 - z₃.1) *
                        (χ z₃.1 a * star (χ z₃.1 b)) := by
                  intro a b
                  simp only [Matrix.mul_apply, Fintype.sum_prod_type, F_Ω, fermiMat, P_Ω,
                    projMat, Matrix.of_apply, rankOneProj]
                  rw [Finset.sum_eq_single z₃]
                  · simp only [↓reduceIte]
                    rw [Finset.sum_eq_single a]
                    · rw [ite_eq_left rfl]
                    · intro c _ hca; rw [ite_eq_right hca.symm, zero_mul]
                    · intro h; exact absurd (Finset.mem_univ a) h
                  · intro w _ hwz
                    exact Finset.sum_eq_zero fun c _ => by rw [ite_eq_right hwz, mul_zero]
                  · intro h; exact absurd (Finset.mem_univ z₃) h
                simp_rw [hentry, norm_mul, norm_star, mul_pow, ← mul_assoc,
                  ← Finset.mul_sum, hχ_Ωzi z₃.1 z₃.2, mul_one, ← Finset.mul_sum,
                  hχ_Ωzi z₃.1 z₃.2, mul_one]
              calc ∑ a : Fin 2, ∑ b : Fin 2, ‖Γ (zy, a) (z₃, b)‖ ^ 2
                  ≤ ∑ a : Fin 2, ∑ b : Fin 2,
                      (2 * ‖(Γ - F_Ω * P_Ω) (zy, a) (z₃, b)‖ ^ 2 +
                        2 * ‖(F_Ω * P_Ω) (zy, a) (z₃, b)‖ ^ 2) :=
                    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hineq a b
                _ = 2 * (∑ a : Fin 2, ∑ b : Fin 2, ‖(Γ - F_Ω * P_Ω) (zy, a) (z₃, b)‖ ^ 2) +
                      2 * (∑ a : Fin 2, ∑ b : Fin 2, ‖(F_Ω * P_Ω) (zy, a) (z₃, b)‖ ^ 2) := by
                    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
                _ = _ := by rw [hFP_sum]
            · rw [ite_eq_right hnotW']
              have hnn1 : 0 ≤ 2 * ∑ a : Fin 2, ∑ b : Fin 2,
                  ‖(Γ - F_Ω * P_Ω) (zy, a) (z₃, b)‖ ^ 2 :=
                mul_nonneg zero_le_two
                  (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              have hnn2 : 0 ≤ if z₃.1 ∉ liftTorusBox d L center W' then
                  2 * ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zy.1 - z₃.1)‖ ^ 2
                else 0 := by split_ifs <;> positivity
              linarith
          calc _ ≤ ∑ z₃ : ↥Ωzi,
                (2 * (∑ a : Fin 2, ∑ b : Fin 2, ‖(Γ - F_Ω * P_Ω) (zy, a) (z₃, b)‖ ^ 2) +
                (if z₃.1 ∉ liftTorusBox d L center W' then
                  2 * ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zy.1 - z₃.1)‖ ^ 2
                else 0)) := Finset.sum_le_sum fun z₃ _ => hpt_z3 z₃
            _ = 2 * (∑ a : Fin 2, ∑ q : ↥Ωzi × Fin 2, ‖(Γ - F_Ω * P_Ω) (zy, a) q‖ ^ 2) +
                  2 * ∑ z₃ : ↥Ωzi,
                    (if z₃.1 ∉ liftTorusBox d L center W' then
                      ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zy.1 - z₃.1)‖ ^ 2
                    else 0) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
                congr 1
                · congr 1
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ =>
                    (Fintype.sum_prod_type fun q : ↥Ωzi × Fin 2 =>
                      ‖(Γ - F_Ω * P_Ω) (zy, a) q‖ ^ 2).symm
                · rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun z₃ _ => by split_ifs <;> ring
            _ ≤ 2 * (∑ a : Fin 2, ∑ q : ↥Ωzi × Fin 2, ‖(Γ - F_Ω * P_Ω) (zy, a) q‖ ^ 2) +
                  2 * ((R ^ d.toNat)⁻¹ * tailF) := by
                refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) _
                dsimp only [zy]
                rw [Finset.univ_eq_attach, Finset.sum_attach Ωzi (fun w =>
                  if w ∉ liftTorusBox d L center W' then
                    ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - w)‖ ^ 2
                  else 0)]
                have hparseval := (hasSum_fermiLatKernel_sq_aux d n₀ s₀ μ).summable
                have hs_sub : Summable (fun w : Fin d.toNat → ℤ =>
                    if w ∉ liftTorusBox d L center W' then
                      ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - w)‖ ^ 2
                    else 0) := by
                  let eqv : (Fin d.toNat → ℤ) ≃ (Fin d.toNat → ℤ) :=
                    { toFun := fun w => zOf y.1 - w
                      invFun := fun u => zOf y.1 - u
                      left_inv := fun w => sub_sub_cancel _ _
                      right_inv := fun u => sub_sub_cancel _ _ }
                  refine eqv.summable_iff.mp ?_
                  refine Summable.of_nonneg_of_le
                    (fun u => by dsimp [Function.comp]; split_ifs <;> positivity)
                    (fun u => ?_) hparseval
                  dsimp [Function.comp, eqv]
                  by_cases hc : zOf y.1 - u ∉ liftTorusBox d L center W'
                  · rw [ite_eq_left hc, sub_sub_cancel]
                  · rw [ite_eq_right hc]; exact sq_nonneg _
                exact (hs_sub.sum_le_tsum Ωzi (fun _ _ => by split_ifs <;> positivity)).trans
                  (htail_row y)
            _ = _ := by ring
        have hsplit_Γ2 : ∑ a : Fin 2, ((Γ * Γ) (zy, a) (zy, a)).re =
            (∑ z₃ : ↥Ωzi,
              if (fun j => center j + (z₃.1 j : ZMod L)) ∈ W' then
                ∑ a : Fin 2, ∑ b : Fin 2, ‖Γ (zy, a) (z₃, b)‖ ^ 2
              else 0) +
            (∑ z₃ : ↥Ωzi,
              if (fun j => center j + (z₃.1 j : ZMod L)) ∉ W' then
                ∑ a : Fin 2, ∑ b : Fin 2, ‖Γ (zy, a) (z₃, b)‖ ^ 2
              else 0) := by
          rw [hΓ2_diag, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z₃ _ => by
            by_cases hm : (fun j => center j + (z₃.1 j : ZMod L)) ∈ W' <;> simp [hm]
        have hsub_Γ : ∑ a : Fin 2, ((Γ - Γ * Γ) (zy, a) (zy, a)).re =
            (∑ a : Fin 2, (Γ (zy, a) (zy, a)).re) -
              ∑ a : Fin 2, ((Γ * Γ) (zy, a) (zy, a)).re := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => by simp [Matrix.sub_apply]
        have hsub_γ : ((γ - γ * γ) y' y').re = (γ y' y').re - ((γ * γ) y' y').re := by
          simp [Matrix.sub_apply]
        linarith
      · rw [ite_eq_left hyΩ, dite_eq_right hyΩ, add_zero]
        have hnn_γ2 : 0 ≤ ((γ * γ) y' y').re := by
          rw [hdiag_γ2]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hsub_γ : ((γ - γ * γ) y' y').re = (γ y' y').re - ((γ * γ) y' y').re := by
          simp [Matrix.sub_apply]
        linarith
    calc ∑ y : ↥W_0, ((γ - γ * γ) ⟨y.1, hsub y.2⟩ ⟨y.1, hsub y.2⟩).re
        ≤ ∑ y : ↥W_0,
            ((if y.1 ∉ Ω then
              (LinearMap.trace ℂ (Fock (Site d.toNat L))
                (create y.1 * annihilate y.1 * ρ_hole)).re
            else 0) +
            (if hy : y.1 ∈ Ω then
              let zy : ↥Ωzi := ⟨zOf y.1, (hzOf_mem_iff y.1 (hsub y.2)).mpr hy⟩
              (∑ a : Fin 2, ((Γ - Γ * Γ) (zy, a) (zy, a)).re) +
              2 * (∑ a : Fin 2, ∑ q : ↥Ωzi × Fin 2, ‖(Γ - F_Ω * P_Ω) (zy, a) q‖ ^ 2) +
              2 * (R ^ d.toNat)⁻¹ * tailF
            else 0)) := Finset.sum_le_sum fun y _ => hpt_y y
      _ ≤ trOut + (locImp + 2 * locHS + 2 * (W_0.card : ℝ) * (R ^ d.toNat)⁻¹ * tailF) := by
          rw [Finset.sum_add_distrib]
          refine add_le_add ?_ ?_
          · have h1 : (∑ y : ↥W_0,
                if y.1 ∉ Ω then
                  (LinearMap.trace ℂ (Fock (Site d.toNat L))
                    (create y.1 * annihilate y.1 * ρ_hole)).re
                else 0) = trOut := by
              rw [Finset.univ_eq_attach, Finset.sum_attach W_0 (fun u =>
                if u ∉ Ω then
                  (LinearMap.trace ℂ (Fock (Site d.toNat L))
                    (create u * annihilate u * ρ_hole)).re
                else 0), ← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext u; simp [Finset.mem_sdiff]
            exact h1.le
          · -- Split the `dite (y.1 ∈ Ω)` sum into its 3 pieces
            have hdite_split : ∀ y : ↥W_0,
                (if hy : y.1 ∈ Ω then
                  let zy : ↥Ωzi := ⟨zOf y.1, (hzOf_mem_iff y.1 (hsub y.2)).mpr hy⟩
                  (∑ a : Fin 2, ((Γ - Γ * Γ) (zy, a) (zy, a)).re) +
                  2 * (∑ a : Fin 2, ∑ q : ↥Ωzi × Fin 2, ‖(Γ - F_Ω * P_Ω) (zy, a) q‖ ^ 2) +
                  2 * (R ^ d.toNat)⁻¹ * tailF
                else 0) =
                (if hy : y.1 ∈ Ω then
                  ∑ a : Fin 2,
                    ((Γ - Γ * Γ) (⟨zOf y.1, (hzOf_mem_iff y.1 (hsub y.2)).mpr hy⟩, a)
                      (⟨zOf y.1, (hzOf_mem_iff y.1 (hsub y.2)).mpr hy⟩, a)).re
                else 0) +
                2 * (if hy : y.1 ∈ Ω then
                  ∑ a : Fin 2, ∑ q : ↥Ωzi × Fin 2,
                    ‖(Γ - F_Ω * P_Ω)
                      (⟨zOf y.1, (hzOf_mem_iff y.1 (hsub y.2)).mpr hy⟩, a) q‖ ^ 2
                else 0) +
                (if y.1 ∈ Ω then 2 * (R ^ d.toNat)⁻¹ * tailF else 0) := fun y => by
              by_cases hy : y.1 ∈ Ω <;> simp [hy]
            simp_rw [hdite_split, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hbij_Ωzi (fun z => ∑ a : Fin 2, ((Γ - Γ * Γ) (z, a) (z, a)).re),
              hbij_Ωzi (fun z => ∑ a : Fin 2, ∑ q : ↥Ωzi × Fin 2,
                ‖(Γ - F_Ω * P_Ω) (z, a) q‖ ^ 2)]
            refine add_le_add_right ?_ _
            have htail_nn : 0 ≤ 2 * (R ^ d.toNat)⁻¹ * tailF := by
              refine mul_nonneg (mul_nonneg zero_le_two (by positivity)) ?_
              exact mul_nonneg (by positivity)
                (tsum_nonneg fun _ => by split_ifs <;> positivity)
            calc (∑ y : ↥W_0, if y.1 ∈ Ω then 2 * (R ^ d.toNat)⁻¹ * tailF else 0)
                ≤ ∑ _y : ↥W_0, (2 * (R ^ d.toNat)⁻¹ * tailF) :=
                  Finset.sum_le_sum fun y _ => by split_ifs <;> [exact le_rfl; exact htail_nn]
              _ = 2 * (W_0.card : ℝ) * (R ^ d.toNat)⁻¹ * tailF := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
      _ = _ := by ring
  -- Part 2: 1-RDM trace-norm proximity `matTraceNorm (γ₀ - ballMat)` on `W_0`
  · let S : Finset ↥W_0 := Finset.univ.filter fun y : ↥W_0 => y.1 ∈ Ω
    let γ₀S : Matrix ↥W_0 ↥W_0 ℂ := Matrix.of fun y₁ y₂ =>
      if y₁ ∈ S ∧ y₂ ∈ S then γ₀ y₁ y₂ else 0
    let K_F := fermiScalarMat d L n₀ s₀ μ x W_0
    let K_FS : Matrix ↥W_0 ↥W_0 ℂ := Matrix.of fun y₁ y₂ =>
      if y₁ ∈ S ∧ y₂ ∈ S then K_F y₁ y₂ else 0
    let K_0 := ballMat d L R (kappaConst d) x W_0
    have hγ₀_psd : γ₀.PosSemidef := by
      have hpad : γ₀ = (Matrix.of fun (y : ↥W_0) (w : ↥W') =>
          if (⟨y.1, hsub y.2⟩ : ↥W') = w then (1 : ℂ) else 0) * γ *
        (Matrix.of fun (y : ↥W_0) (w : ↥W') =>
          if (⟨y.1, hsub y.2⟩ : ↥W') = w then (1 : ℂ) else 0)ᴴ := by
        ext y₁ y₂
        simp only [γ₀, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
        rw [Finset.sum_eq_single ⟨y₂.1, hsub y₂.2⟩]
        · simp only [↓reduceIte, star_one, mul_one]
          rw [Finset.sum_eq_single ⟨y₁.1, hsub y₁.2⟩]
          · simp
          · intro w _ hne; rw [ite_eq_right hne.symm, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro w _ hne; rw [ite_eq_right hne.symm, star_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hpad]
      exact hγ_psd.mul_mul_conjTranspose_same _
    -- Define `P_S, Y_S : Matrix ↥W_0 (↥Ωzi × Fin 2) ℂ`
    let P_S : Matrix ↥W_0 (↥Ωzi × Fin 2) ℂ := Matrix.of fun y p =>
      if y.1 ∈ Ω ∧ p.1.1 = zOf y.1 then star (u ⟨y.1, hsub y.2⟩ * χ_tor y.1 p.2) else 0
    let Y_S : Matrix ↥W_0 (↥Ωzi × Fin 2) ℂ := Matrix.of fun y p =>
      if y.1 ∈ Ω then
        HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - p.1.1) * star (χ_tor x p.2)
      else 0
    have hP_Γ_P : P_S * Γ * P_Sᴴ = γ₀S := by
      ext y₁ y₂
      simp only [γ₀S, γ₀, γ, P_S, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.conjTranspose_apply, Matrix.of_apply, S, Finset.mem_filter, Finset.mem_univ,
        true_and]
      by_cases hy₁ : y₁.1 ∈ Ω
      · by_cases hy₂ : y₂.1 ∈ Ω
        · simp only [hy₁, hy₂, and_self, true_and, ↓reduceIte]
          let z₁ : ↥Ωzi := ⟨zOf y₁.1, (hzOf_mem_iff y₁.1 (hsub y₁.2)).mpr hy₁⟩
          let z₂ : ↥Ωzi := ⟨zOf y₂.1, (hzOf_mem_iff y₂.1 (hsub y₂.2)).mpr hy₂⟩
          rw [Finset.sum_eq_single z₂]
          · simp only [z₂, ↓reduceIte, star_star]
            have hinner_sum : ∀ b : Fin 2,
                (∑ z : ↥Ωzi, ∑ a : Fin 2,
                  (if z.1 = zOf y₁.1 then star (u ⟨y₁.1, hsub y₁.2⟩ * χ_tor y₁.1 a) else 0) *
                    Γ (z, a) (z₂, b)) =
                ∑ a : Fin 2, star (u ⟨y₁.1, hsub y₁.2⟩ * χ_tor y₁.1 a) * Γ (z₁, a) (z₂, b) := by
              intro b
              rw [Finset.sum_eq_single z₁]
              · dsimp only [z₁]; simp only [↓reduceIte]
              · intro z _ hne
                have hne_val : z.1 ≠ zOf y₁.1 := fun h => hne (Subtype.ext h)
                exact Finset.sum_eq_zero fun a _ => by rw [ite_eq_right hne_val, zero_mul]
              · intro h; exact absurd (Finset.mem_univ z₁) h
            have hΓ12 : ∀ a b : Fin 2,
                Γ (z₁, a) (z₂, b) =
                  χ_tor y₁.1 a *
                    LinearMap.trace ℂ (Fock (Site d.toNat L))
                      (create y₂.1 * annihilate y₁.1 * ρ_hole) *
                    conj (χ_tor y₂.1 b) := fun a b => by
              have h := hΓ_def (z₁, a) (z₂, b)
              dsimp only [z₁, z₂] at h
              rw [hzOf_inv y₁.1, hzOf_inv y₂.1, hη_W' y₁.1 (hsub y₁.2),
                hη_W' y₂.1 (hsub y₂.2), Complex.ofReal_one, one_mul, mul_one] at h
              exact h
            have hrew_b : ∀ b : Fin 2,
                (∑ z : ↥Ωzi, ∑ a : Fin 2,
                  (if z.1 = zOf y₁.1 then star (u ⟨y₁.1, hsub y₁.2⟩ * χ_tor y₁.1 a) else 0) *
                    Γ (z, a) (z₂, b)) =
                ∑ a : Fin 2, star (u ⟨y₁.1, hsub y₁.2⟩ * χ_tor y₁.1 a) *
                  (χ_tor y₁.1 a *
                    LinearMap.trace ℂ (Fock (Site d.toNat L))
                      (create y₂.1 * annihilate y₁.1 * ρ_hole) *
                    conj (χ_tor y₂.1 b)) := fun b => by
              rw [hinner_sum b]
              refine Finset.sum_congr rfl fun a _ => by rw [hΓ12 a b]
            have hsum_b :
                (∑ b : Fin 2,
                  (∑ z : ↥Ωzi, ∑ a : Fin 2,
                    (if z.1 = zOf y₁.1 then star (u ⟨y₁.1, hsub y₁.2⟩ * χ_tor y₁.1 a) else 0) *
                      Γ (z, a) (z₂, b)) * (u ⟨y₂.1, hsub y₂.2⟩ * χ_tor y₂.1 b)) =
                ∑ b : Fin 2,
                  (∑ a : Fin 2, star (u ⟨y₁.1, hsub y₁.2⟩ * χ_tor y₁.1 a) *
                    (χ_tor y₁.1 a *
                      LinearMap.trace ℂ (Fock (Site d.toNat L))
                        (create y₂.1 * annihilate y₁.1 * ρ_hole) *
                      conj (χ_tor y₂.1 b))) * (u ⟨y₂.1, hsub y₂.2⟩ * χ_tor y₂.1 b) :=
              Finset.sum_congr rfl fun b _ => by rw [hrew_b b]
            rw [hsum_b]
            let trz := LinearMap.trace ℂ (Fock (Site d.toNat L))
              (create y₂.1 * annihilate y₁.1 * ρ_hole)
            have hnorm1 : (∑ a : Fin 2, star (χ_tor y₁.1 a) * χ_tor y₁.1 a) = 1 := by
              have h1 : ∀ a : Fin 2, star (χ_tor y₁.1 a) * χ_tor y₁.1 a =
                  ((‖χ_tor y₁.1 a‖ ^ 2 : ℝ) : ℂ) := fun a => by
                rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
              simp_rw [h1]; exact_mod_cast hχ_unit y₁.1
            have hnorm2 : (∑ b : Fin 2, conj (χ_tor y₂.1 b) * χ_tor y₂.1 b) = 1 := by
              have h1 : ∀ b : Fin 2, conj (χ_tor y₂.1 b) * χ_tor y₂.1 b =
                  ((‖χ_tor y₂.1 b‖ ^ 2 : ℝ) : ℂ) := fun b => by
                rw [Complex.conj_mul', Complex.ofReal_pow]
              simp_rw [h1]; exact_mod_cast hχ_unit y₂.1
            calc ∑ b : Fin 2,
                    (∑ a : Fin 2, star (u ⟨y₁.1, hsub y₁.2⟩ * χ_tor y₁.1 a) *
                      (χ_tor y₁.1 a * trz * conj (χ_tor y₂.1 b))) *
                      (u ⟨y₂.1, hsub y₂.2⟩ * χ_tor y₂.1 b)
                = star (u ⟨y₁.1, hsub y₁.2⟩) * u ⟨y₂.1, hsub y₂.2⟩ * trz *
                    (∑ a : Fin 2, star (χ_tor y₁.1 a) * χ_tor y₁.1 a) *
                    (∑ b : Fin 2, conj (χ_tor y₂.1 b) * χ_tor y₂.1 b) := by
                    simp_rw [star_mul', Finset.mul_sum, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun b _ =>
                      Finset.sum_congr rfl fun a _ => by ring
              _ = star (u ⟨y₁.1, hsub y₁.2⟩) * u ⟨y₂.1, hsub y₂.2⟩ * trz := by
                  rw [hnorm1, hnorm2, mul_one, mul_one]
          · intro z _ hne
            have hne_val : z.1 ≠ zOf y₂.1 := fun h => hne (Subtype.ext h)
            exact Finset.sum_eq_zero fun b _ => by rw [ite_eq_right hne_val, star_zero, mul_zero]
          · intro h; exact absurd (Finset.mem_univ z₂) h
        · simp [hy₂]
      · simp [hy₁]
    -- Apply `hook_D5_abstract_sec42_traceNorm` (both parts!)
    obtain ⟨_, _, h1P_Ω⟩ := projMat_herm_and_idem Ωzi χ (fun z _ => hχ_unit _)
    have h1Γ : (1 - Γ).PosSemidef := by
      have heq : (1 : Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ) - Γ =
          (1 - projMat Ωzi χ) + (projMat Ωzi χ - Γ) := by abel
      rw [heq]; exact h1P_Ω.add hΓ_adm.2
    have hsec42_1 := (hook_D5_abstract_sec42_traceNorm Γ hΓ_adm.1 h1Γ P_S Y_S γ₀ hγ₀_psd S).1
    have hsec42_2 := (hook_D5_abstract_sec42_traceNorm Γ hΓ_adm.1 h1Γ P_S Y_S γ₀ hγ₀_psd S).2
    -- Bound `(P_S * (Γ - Γ * Γ) * P_Sᴴ).trace.re ≤ locImp`
    have hP_imp_le : (P_S * (Γ - Γ * Γ) * P_Sᴴ).trace.re ≤ locImp := by
      have hcyc : (P_S * (Γ - Γ * Γ) * P_Sᴴ).trace = ((P_Sᴴ * P_S) * (Γ - Γ * Γ)).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      -- Note `P_Sᴴ * P_S` is block-diagonal with rank-1 projections `≤ 1_{W_0}` on `Ωzi × Fin 2`!
      let Q_W0 : Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ :=
        Matrix.diagonal fun p =>
          if (fun j => center j + (p.1.1 j : ZMod L)) ∈ W_0 then 1 else 0
      have hdiff_proj : (Q_W0 - P_Sᴴ * P_S).PosSemidef := by
        -- `Q_W0 - P_Sᴴ * P_S = R_perpᴴ * R_perp` or check `dotProduct_mulVec` blockwise!
        have hQh : (Q_W0 - P_Sᴴ * P_S).IsHermitian := by
          ext p q
          simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]
          have hQd : Q_W0ᴴ = Q_W0 := by
            ext r s; by_cases h : r = s <;> simp [Q_W0, Matrix.conjTranspose_apply, h, eq_comm]
          rw [hQd]
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨hQh, fun w => ?_⟩
        -- Compare `star w ⬝ᵥ (P_Sᴴ * P_S) *ᵥ w = ∑ y, ‖(P_S *ᵥ w) y‖^2` with `∑_{z ∈ W_0} ∑_a ‖w (z, a)‖^2`
        have h1 : star w ⬝ᵥ (Q_W0 *ᵥ w) =
            (((∑ z : ↥Ωzi, if (fun j => center j + (z.1 j : ZMod L)) ∈ W_0 then
              ∑ a : Fin 2, ‖w (z, a)‖ ^ 2 else 0) : ℝ) : ℂ) := by
          simp only [dotProduct, Matrix.mulVec_diagonal, Q_W0, Fintype.sum_prod_type,
            Pi.star_apply, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : (fun j => center j + (z.1 j : ZMod L)) ∈ W_0
          · simp only [hz, ↓reduceIte, one_mul, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
          · simp [hz]
        have h2 : star w ⬝ᵥ ((P_Sᴴ * P_S) *ᵥ w) =
            (((∑ y : ↥W_0, ‖(P_S *ᵥ w) y‖ ^ 2) : ℝ) : ℂ) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
            dotProduct, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
        have hsub_w : star w ⬝ᵥ ((Q_W0 - P_Sᴴ * P_S) *ᵥ w) =
            star w ⬝ᵥ (Q_W0 *ᵥ w) - star w ⬝ᵥ ((P_Sᴴ * P_S) *ᵥ w) := by
          simp only [dotProduct, Matrix.sub_mulVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        rw [hsub_w, h1, h2, ← Complex.ofReal_sub, Complex.nonneg_iff]
        refine ⟨?_, (Complex.ofReal_im _).symm⟩
        simp only [Complex.ofReal_re, sub_nonneg]
        -- Bound `‖(P_S *ᵥ w) y‖^2 ≤ ∑ a, ‖w (zy, a)‖^2` by Cauchy-Schwarz on `Fin 2`
        have hpt_w : ∀ y : ↥W_0,
            ‖(P_S *ᵥ w) y‖ ^ 2 ≤
              if hy : y.1 ∈ Ω then
                ∑ a : Fin 2, ‖w (⟨zOf y.1, (hzOf_mem_iff y.1 (hsub y.2)).mpr hy⟩, a)‖ ^ 2
              else 0 := by
          intro y
          by_cases hy : y.1 ∈ Ω
          · simp only [hy, ↓reduceDIte]
            let zy : ↥Ωzi := ⟨zOf y.1, (hzOf_mem_iff y.1 (hsub y.2)).mpr hy⟩
            have hval : (P_S *ᵥ w) y =
                ∑ a : Fin 2, star (u ⟨y.1, hsub y.2⟩ * χ_tor y.1 a) * w (zy, a) := by
              simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, P_S, Matrix.of_apply,
                hy, true_and]
              rw [Finset.sum_eq_single zy]
              · dsimp only [zy]; simp only [↓reduceIte]
              · intro z _ hne
                have hne_val : z.1 ≠ zOf y.1 := fun h => hne (Subtype.ext h)
                exact Finset.sum_eq_zero fun a _ => by rw [ite_eq_right hne_val, zero_mul]
              · intro h; exact absurd (Finset.mem_univ zy) h
            rw [hval]
            have hcs1 : ‖∑ a : Fin 2, star (u ⟨y.1, hsub y.2⟩ * χ_tor y.1 a) * w (zy, a)‖ ^ 2 ≤
                (∑ a : Fin 2, ‖star (u ⟨y.1, hsub y.2⟩ * χ_tor y.1 a)‖ ^ 2) *
                  (∑ a : Fin 2, ‖w (zy, a)‖ ^ 2) := by
              have hle1 : ‖∑ a : Fin 2, star (u ⟨y.1, hsub y.2⟩ * χ_tor y.1 a) * w (zy, a)‖ ≤
                  ∑ a : Fin 2, ‖star (u ⟨y.1, hsub y.2⟩ * χ_tor y.1 a)‖ * ‖w (zy, a)‖ :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_mul _ _).le)
              exact (pow_le_pow_left₀ (norm_nonneg _) hle1 2).trans
                (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
            have hu_chi : ∑ a : Fin 2, ‖star (u ⟨y.1, hsub y.2⟩ * χ_tor y.1 a)‖ ^ 2 = 1 := by
              simp_rw [norm_star, norm_mul, hu_norm, one_mul]; exact hχ_unit y.1
            rw [hu_chi, one_mul] at hcs1
            exact hcs1
          · simp only [hy, ↓reduceDIte]
            have h0 : (P_S *ᵥ w) y = 0 := by
              simp [Matrix.mulVec, dotProduct, P_S, hy]
            simp [h0]
        exact (Finset.sum_le_sum fun y _ => hpt_w y).trans_eq
          (hbij_Ωzi fun z => ∑ a : Fin 2, ‖w (z, a)‖ ^ 2)
      have himp_Γ_psd : (Γ - Γ * Γ).PosSemidef := by
        have hΓh : Γᴴ = Γ := hΓ_adm.1.isHermitian
        have h1Γh : (1 - Γ)ᴴ = 1 - Γ := h1Γ.isHermitian
        have hid : Γ - Γ * Γ = Γᴴ * (1 - Γ) * Γ + (1 - Γ)ᴴ * Γ * (1 - Γ) := by
          rw [hΓh, h1Γh]
          simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.mul_assoc]; abel
        rw [hid]
        exact (h1Γ.conjTranspose_mul_mul_same Γ).add (hΓ_adm.1.conjTranspose_mul_mul_same (1 - Γ))
      -- `Tr((Q_W0 - P_Sᴴ P_S)(Γ - Γ^2)) ≥ 0` via spectral decomposition of `Γ - Γ^2`
      have htr_diff_nn : 0 ≤ ((Q_W0 - P_Sᴴ * P_S) * (Γ - Γ * Γ)).trace.re := by
        let hH := himp_Γ_psd.isHermitian
        let V := (hH.eigenvectorUnitary : Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ)
        have hHV : Γ - Γ * Γ = V * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Vᴴ := by
          simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
            using hH.spectral_theorem
        have htr_cyc : ((Q_W0 - P_Sᴴ * P_S) * (Γ - Γ * Γ)).trace =
            ((Vᴴ * (Q_W0 - P_Sᴴ * P_S) * V) *
              Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)).trace := by
          conv_lhs => rw [hHV]
          calc ((Q_W0 - P_Sᴴ * P_S) *
                  (V * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Vᴴ)).trace
              = (((Q_W0 - P_Sᴴ * P_S) *
                  (V * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues))) * Vᴴ).trace := by
                  simp only [Matrix.mul_assoc]
            _ = (Vᴴ * ((Q_W0 - P_Sᴴ * P_S) *
                  (V * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)))).trace :=
                  Matrix.trace_mul_comm _ _
            _ = ((Vᴴ * (Q_W0 - P_Sᴴ * P_S) * V) *
                  Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)).trace := by
                  simp only [Matrix.mul_assoc]
        rw [htr_cyc, Matrix.trace, Complex.re_sum]
        refine Finset.sum_nonneg fun p _ => ?_
        simp only [Matrix.diag_apply, Matrix.mul_diagonal, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
        have hpsd_V := hdiff_proj.conjTranspose_mul_mul_same V
        have hd := hpsd_V.re_dotProduct_nonneg (Pi.single p (1 : ℂ))
        have hs : star (Pi.single p (1 : ℂ)) ⬝ᵥ
            ((Vᴴ * (Q_W0 - P_Sᴴ * P_S) * V) *ᵥ Pi.single p (1 : ℂ)) =
            (Vᴴ * (Q_W0 - P_Sᴴ * P_S) * V) p p := by
          rw [dotProduct, Finset.sum_eq_single p]
          · rw [Pi.star_apply, Pi.single_eq_same, star_one, one_mul, Matrix.mulVec, dotProduct,
              Finset.sum_eq_single p]
            · rw [Pi.single_eq_same, mul_one]
            · intro q _ hqp; rw [Pi.single_eq_of_ne hqp, mul_zero]
            · intro h; exact absurd (Finset.mem_univ p) h
          · intro q _ hqp; rw [Pi.star_apply, Pi.single_eq_of_ne hqp, star_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ p) h
        have hd_nn : 0 ≤ ((Vᴴ * (Q_W0 - P_Sᴴ * P_S) * V) p p).re := by
          simpa only [RCLike.re_to_complex, hs] using hd
        exact mul_nonneg hd_nn (himp_Γ_psd.eigenvalues_nonneg p)
      have hQ_tr : (Q_W0 * (Γ - Γ * Γ)).trace.re = locImp := by
        rw [Matrix.trace, Fintype.sum_prod_type, Complex.re_sum]
        dsimp only [locImp]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Complex.re_sum]
        by_cases hz : (fun j => center j + (z.1 j : ZMod L)) ∈ W_0
        · simp [Q_W0, Matrix.diag_apply, Matrix.diagonal_mul, hz]
        · simp [Q_W0, Matrix.diag_apply, Matrix.diagonal_mul, hz]
      rw [hcyc]
      rw [sub_mul, Matrix.trace_sub, Complex.sub_re, hQ_tr] at htr_diff_nn
      linarith
    -- Next, bound `matHS Y_S ≤ Real.sqrt ((W_0.card : ℝ) * fermiRho d n₀ s₀ μ)` and `matHSSq (P_S * Γ - Y_S) ≤ errY`
    have hρF_nn : 0 ≤ fermiRho d n₀ s₀ μ := by
      unfold fermiRho; refine integral_nonneg fun t => ?_; unfold fermiInd; split_ifs <;> norm_num
    have hYS_hssq : HubbardFerro.Holes.matHSSq Y_S ≤ (W_0.card : ℝ) * fermiRho d n₀ s₀ μ := by
      unfold HubbardFerro.Holes.matHSSq
      have hrow : ∀ y : ↥W_0,
          ∑ p : ↥Ωzi × Fin 2, ‖Y_S y p‖ ^ 2 ≤ fermiRho d n₀ s₀ μ := by
        intro y
        rw [Fintype.sum_prod_type]
        dsimp only [Y_S, Matrix.of_apply]
        by_cases hy : y.1 ∈ Ω
        · simp only [hy, ↓reduceIte, norm_mul, norm_star, mul_pow, ← Finset.mul_sum,
            hχ_unit x, mul_one]
          rw [Finset.univ_eq_attach, Finset.sum_attach Ωzi (fun w =>
            ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - w)‖ ^ 2)]
          have hp := hasSum_fermiLatKernel_sq_aux d n₀ s₀ μ
          let eqv : (Fin d.toNat → ℤ) ≃ (Fin d.toNat → ℤ) :=
            { toFun := fun w => zOf y.1 - w
              invFun := fun u => zOf y.1 - u
              left_inv := fun w => sub_sub_cancel _ _
              right_inv := fun u => sub_sub_cancel _ _ }
          have hp' : HasSum (fun w : Fin d.toNat → ℤ =>
              ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - w)‖ ^ 2)
              (fermiRho d n₀ s₀ μ) := eqv.hasSum_iff.mpr hp
          rw [← hp'.tsum_eq]
          exact hp'.summable.sum_le_tsum Ωzi (fun _ _ => sq_nonneg _)
        · simp [hy, hρF_nn]
      calc ∑ y : ↥W_0, ∑ p : ↥Ωzi × Fin 2, ‖Y_S y p‖ ^ 2
          ≤ ∑ _y : ↥W_0, fermiRho d n₀ s₀ μ := Finset.sum_le_sum fun y _ => hrow y
        _ = (W_0.card : ℝ) * fermiRho d n₀ s₀ μ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hYS_hs : matHS Y_S ≤ Real.sqrt ((W_0.card : ℝ) * fermiRho d n₀ s₀ μ) :=
      Real.sqrt_le_sqrt hYS_hssq
    -- Bound `matHSSq (P_S * Γ - Y_S) ≤ errY`
    let F_Ω := fermiMat d n₀ s₀ μ Ωzi
    let P_Ω := projMat Ωzi χ
    have herr_hssq : HubbardFerro.Holes.matHSSq (P_S * Γ - Y_S) ≤ errY := by
      have htri_sq : HubbardFerro.Holes.matHSSq (P_S * Γ - Y_S) ≤
          2 * HubbardFerro.Holes.matHSSq (P_S * (Γ - F_Ω * P_Ω)) +
            2 * HubbardFerro.Holes.matHSSq (P_S * (F_Ω * P_Ω) - Y_S) := by
        unfold HubbardFerro.Holes.matHSSq
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun q _ => ?_
        have hsplit : (P_S * Γ - Y_S) y q =
            (P_S * (Γ - F_Ω * P_Ω)) y q + (P_S * (F_Ω * P_Ω) - Y_S) y q := by
          have : P_S * Γ - Y_S = P_S * (Γ - F_Ω * P_Ω) + (P_S * (F_Ω * P_Ω) - Y_S) := by
            rw [Matrix.mul_sub]; abel
          rw [this, Matrix.add_apply]
        rw [hsplit]
        have h1 := norm_add_le ((P_S * (Γ - F_Ω * P_Ω)) y q) ((P_S * (F_Ω * P_Ω) - Y_S) y q)
        nlinarith [sq_nonneg (‖(P_S * (Γ - F_Ω * P_Ω)) y q‖ -
          ‖(P_S * (F_Ω * P_Ω) - Y_S) y q‖),
          norm_nonneg ((P_S * (Γ - F_Ω * P_Ω)) y q + (P_S * (F_Ω * P_Ω) - Y_S) y q)]
      -- First piece: `matHSSq (P_S * (Γ - F_Ω * P_Ω)) ≤ locHS`
      have hpiece1 : HubbardFerro.Holes.matHSSq (P_S * (Γ - F_Ω * P_Ω)) ≤ locHS := by
        unfold HubbardFerro.Holes.matHSSq
        have hpt1 : ∀ y : ↥W_0,
            ∑ q : ↥Ωzi × Fin 2, ‖(P_S * (Γ - F_Ω * P_Ω)) y q‖ ^ 2 ≤
              if hy : y.1 ∈ Ω then
                ∑ a : Fin 2, ∑ q : ↥Ωzi × Fin 2,
                  ‖(Γ - F_Ω * P_Ω) (⟨zOf y.1, (hzOf_mem_iff y.1 (hsub y.2)).mpr hy⟩, a) q‖ ^ 2
              else 0 := by
          intro y
          by_cases hy : y.1 ∈ Ω
          · simp only [hy, ↓reduceDIte]
            rw [Finset.sum_comm]
            let zy : ↥Ωzi := ⟨zOf y.1, (hzOf_mem_iff y.1 (hsub y.2)).mpr hy⟩
            refine Finset.sum_le_sum fun q _ => ?_
            have hentry : (P_S * (Γ - F_Ω * P_Ω)) y q =
                ∑ a : Fin 2, star (u ⟨y.1, hsub y.2⟩ * χ_tor y.1 a) *
                  (Γ - F_Ω * P_Ω) (zy, a) q := by
              simp only [Matrix.mul_apply, Fintype.sum_prod_type, P_S, Matrix.of_apply, hy,
                true_and]
              rw [Finset.sum_eq_single zy]
              · dsimp only [zy]; simp only [↓reduceIte]
              · intro z _ hne
                have hne_val : z.1 ≠ zOf y.1 := fun h => hne (Subtype.ext h)
                exact Finset.sum_eq_zero fun a _ => by rw [ite_eq_right hne_val, zero_mul]
              · intro h; exact absurd (Finset.mem_univ zy) h
            rw [hentry]
            have hcs1 : ‖∑ a : Fin 2, star (u ⟨y.1, hsub y.2⟩ * χ_tor y.1 a) *
                (Γ - F_Ω * P_Ω) (zy, a) q‖ ^ 2 ≤
              (∑ a : Fin 2, ‖star (u ⟨y.1, hsub y.2⟩ * χ_tor y.1 a)‖ ^ 2) *
                (∑ a : Fin 2, ‖(Γ - F_Ω * P_Ω) (zy, a) q‖ ^ 2) := by
              have hle1 := (norm_sum_le _ _).trans
                (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
                  (norm_mul (star (u ⟨y.1, hsub y.2⟩ * χ_tor y.1 a))
                    ((Γ - F_Ω * P_Ω) (zy, a) q)).le)
              exact (pow_le_pow_left₀ (norm_nonneg _) hle1 2).trans
                (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
            have hu_chi : ∑ a : Fin 2, ‖star (u ⟨y.1, hsub y.2⟩ * χ_tor y.1 a)‖ ^ 2 = 1 := by
              simp_rw [norm_star, norm_mul, hu_norm, one_mul]; exact hχ_unit y.1
            rwa [hu_chi, one_mul] at hcs1
          · simp only [hy, ↓reduceDIte]
            have h0 : ∀ q, (P_S * (Γ - F_Ω * P_Ω)) y q = 0 := fun q => by
              simp [Matrix.mul_apply, P_S, hy]
            simp [h0]
        exact (Finset.sum_le_sum fun y _ => hpt1 y).trans_eq
          (hbij_Ωzi fun z => ∑ a : Fin 2, ∑ q : ↥Ωzi × Fin 2, ‖(Γ - F_Ω * P_Ω) (z, a) q‖ ^ 2)
      -- Second piece: `matHSSq (P_S * (F_Ω * P_Ω) - Y_S) ≤ 2 * fermiRho * locMag + 4 * |W_0| * R^{-d} * tailF`
      have hpiece2 : HubbardFerro.Holes.matHSSq (P_S * (F_Ω * P_Ω) - Y_S) ≤
          2 * fermiRho d n₀ s₀ μ * locMag + 4 * (W_0.card : ℝ) * (R ^ d.toNat)⁻¹ * tailF := by
        unfold HubbardFerro.Holes.matHSSq
        simp_rw [Fintype.sum_prod_type]
        have hentry_diff : ∀ (y : ↥W_0) (z : ↥Ωzi) (b : Fin 2),
            (P_S * (F_Ω * P_Ω) - Y_S) y (z, b) =
              if y.1 ∈ Ω then
                HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - z.1) *
                  ((∑ a : Fin 2, star (u ⟨y.1, hsub y.2⟩ * χ_tor y.1 a) * χ z.1 a) *
                    star (χ z.1 b) - star (χ_tor x b))
              else 0 := by
          intro y z b
          simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, P_S, Y_S, F_Ω,
            fermiMat, P_Ω, projMat, Matrix.of_apply, rankOneProj]
          by_cases hy : y.1 ∈ Ω
          · simp only [hy, true_and, ↓reduceIte]
            let zy : ↥Ωzi := ⟨zOf y.1, (hzOf_mem_iff y.1 (hsub y.2)).mpr hy⟩
            rw [Finset.sum_eq_single zy]
            · simp only [zy, ↓reduceIte]
              have hinner : ∀ a : Fin 2,
                  (∑ z' : ↥Ωzi, ∑ c : Fin 2,
                    (if a = c then
                      HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - z'.1)
                    else 0) * (if z' = z then χ z'.1 c * star (χ z'.1 b) else 0)) =
                  HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - z.1) *
                    (χ z.1 a * star (χ z.1 b)) := by
                intro a
                rw [Finset.sum_eq_single z]
                · simp only [↓reduceIte]
                  rw [Finset.sum_eq_single a]
                  · rw [ite_eq_left rfl]
                  · intro c _ hca; rw [ite_eq_right hca.symm, zero_mul]
                  · intro h; exact absurd (Finset.mem_univ a) h
                · intro z' _ hne
                  exact Finset.sum_eq_zero fun c _ => by rw [ite_eq_right hne, mul_zero]
                · intro h; exact absurd (Finset.mem_univ z) h
              simp_rw [hinner]
              have hpull : (∑ a : Fin 2, star (u ⟨y.1, hsub y.2⟩ * χ_tor y.1 a) *
                    (HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - z.1) *
                      (χ z.1 a * star (χ z.1 b)))) =
                  HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - z.1) *
                    ((∑ a : Fin 2, star (u ⟨y.1, hsub y.2⟩ * χ_tor y.1 a) * χ z.1 a) *
                      star (χ z.1 b)) := by
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => by ring
              rw [hpull, ← mul_sub]
            · intro z' _ hne
              have hne_val : z'.1 ≠ zOf y.1 := fun h => hne (Subtype.ext h)
              exact Finset.sum_eq_zero fun a _ => by rw [ite_eq_right hne_val, zero_mul]
            · intro h; exact absurd (Finset.mem_univ zy) h
          · simp [hy]
        -- Spinor mismatch bound `≤ 4` everywhere and `≤ |m(y) - m(x)|^2 + |m(z) - m(x)|^2` when `y ∈ Ω, z ∈ Ωzi`
        have hspin_bd : ∀ (y : ↥W_0) (hy : y.1 ∈ Ω) (z : ↥Ωzi),
            (∑ b : Fin 2,
              ‖(∑ a : Fin 2, star (u ⟨y.1, hsub y.2⟩ * χ_tor y.1 a) * χ z.1 a) *
                star (χ z.1 b) - star (χ_tor x b)‖ ^ 2 ≤ 4) ∧
            (∑ b : Fin 2,
              ‖(∑ a : Fin 2, star (u ⟨y.1, hsub y.2⟩ * χ_tor y.1 a) * χ z.1 a) *
                star (χ z.1 b) - star (χ_tor x b)‖ ^ 2 ≤
              (∑ a : Fin 3, (magField Ωzi χ (zOf y.1) a - magField Ωzi χ (zOf x) a) ^ 2) +
              (∑ a : Fin 3, (magField Ωzi χ z.1 a - magField Ωzi χ (zOf x) a) ^ 2)) := by
          intro y hy z
          let ψ_y : Fin 2 → ℂ := fun a => u ⟨y.1, hsub y.2⟩ * χ_tor y.1 a
          let χ_z : Fin 2 → ℂ := χ z.1
          let χ_0 : Fin 2 → ℂ := χ_tor x
          have hψ_unit : ∑ a : Fin 2, ‖ψ_y a‖ ^ 2 = 1 := by
            dsimp [ψ_y]; simp_rw [norm_mul, hu_norm, one_mul]; exact hχ_unit y.1
          have hχz_unit : ∑ a : Fin 2, ‖χ_z a‖ ^ 2 = 1 := hχ_unit _
          have hχ0_unit : ∑ a : Fin 2, ‖χ_0 a‖ ^ 2 = 1 := hχ_unit x
          -- Rewrite `∑_b ‖(star ψ_y ⬝ᵥ χ_z) * star (χ_z b) - star (χ_0 b)‖^2 = ∑_b ‖(star χ_z ⬝ᵥ ψ_y) * χ_z b - χ_0 b‖^2`
          have hconj_eq :
              (∑ b : Fin 2,
                ‖(∑ a : Fin 2, star (ψ_y a) * χ_z a) * star (χ_z b) - star (χ_0 b)‖ ^ 2) =
              ∑ b : Fin 2, ‖(star χ_z ⬝ᵥ ψ_y) * χ_z b - χ_0 b‖ ^ 2 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← norm_star, star_sub, star_mul', star_star, star_star, star_sum]
            congr 3
            simp only [dotProduct, Pi.star_apply, star_mul', star_star]
            congr 1
            refine Finset.sum_congr rfl fun a _ => mul_comm _ _
          change (∑ b : Fin 2, ‖(∑ a : Fin 2, star (ψ_y a) * χ_z a) * star (χ_z b) - star (χ_0 b)‖ ^ 2 ≤ 4) ∧ _
          rw [hconj_eq]
          have hcs_z : ∀ w : Fin 2 → ℂ, ‖star χ_z ⬝ᵥ w‖ ^ 2 ≤ ∑ b : Fin 2, ‖w b‖ ^ 2 := by
            intro w
            have hle := (norm_sum_le Finset.univ (fun a => star (χ_z a) * w a)).trans
              (Finset.sum_le_sum fun a _ => le_of_eq (by rw [norm_mul, norm_star]))
            have hsq := (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
              (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => ‖χ_z a‖) (fun a => ‖w a‖))
            rwa [hχz_unit, one_mul] at hsq
          -- Bound 1: `≤ 4` (`(‖u_1‖ + ‖u_2‖)^2 ≤ 2 ‖u_1‖^2 + 2 ‖u_2‖^2 = 2 |⟨χ_z, ψ_y⟩|^2 + 2 ≤ 4`)
          have hle4 : ∑ b : Fin 2, ‖(star χ_z ⬝ᵥ ψ_y) * χ_z b - χ_0 b‖ ^ 2 ≤ 4 := by
            have hb : ∀ b : Fin 2,
                ‖(star χ_z ⬝ᵥ ψ_y) * χ_z b - χ_0 b‖ ^ 2 ≤
                  2 * (‖star χ_z ⬝ᵥ ψ_y‖ ^ 2 * ‖χ_z b‖ ^ 2) + 2 * ‖χ_0 b‖ ^ 2 := fun b => by
              have h1 := norm_sub_le ((star χ_z ⬝ᵥ ψ_y) * χ_z b) (χ_0 b)
              rw [norm_mul] at h1
              nlinarith [sq_nonneg (‖star χ_z ⬝ᵥ ψ_y‖ * ‖χ_z b‖ - ‖χ_0 b‖),
                norm_nonneg ((star χ_z ⬝ᵥ ψ_y) * χ_z b - χ_0 b)]
            calc ∑ b : Fin 2, ‖(star χ_z ⬝ᵥ ψ_y) * χ_z b - χ_0 b‖ ^ 2
                ≤ ∑ b : Fin 2, (2 * (‖star χ_z ⬝ᵥ ψ_y‖ ^ 2 * ‖χ_z b‖ ^ 2) + 2 * ‖χ_0 b‖ ^ 2) :=
                  Finset.sum_le_sum fun b _ => hb b
              _ = 2 * ‖star χ_z ⬝ᵥ ψ_y‖ ^ 2 * (∑ b : Fin 2, ‖χ_z b‖ ^ 2) +
                    2 * (∑ b : Fin 2, ‖χ_0 b‖ ^ 2) := by
                  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
              _ ≤ 2 * 1 * 1 + 2 * 1 := by
                  rw [hχz_unit, hχ0_unit]
                  have h1 := (hcs_z ψ_y).trans_eq hψ_unit
                  linarith
              _ = 4 := by norm_num
          -- Bound 2: split `(star χ_z ⬝ᵥ (ψ_y - χ_0)) * χ_z + ((star χ_z ⬝ᵥ χ_0) * χ_z - χ_0)`
          refine ⟨hle4, ?_⟩
          have hsplit_b : ∀ b : Fin 2,
              ‖(star χ_z ⬝ᵥ ψ_y) * χ_z b - χ_0 b‖ ^ 2 ≤
                2 * (‖star χ_z ⬝ᵥ (ψ_y - χ_0)‖ ^ 2 * ‖χ_z b‖ ^ 2) +
                  2 * ‖(star χ_z ⬝ᵥ χ_0) * χ_z b - χ_0 b‖ ^ 2 := fun b => by
            have heq : (star χ_z ⬝ᵥ ψ_y) * χ_z b - χ_0 b =
                (star χ_z ⬝ᵥ (ψ_y - χ_0)) * χ_z b + ((star χ_z ⬝ᵥ χ_0) * χ_z b - χ_0 b) := by
              rw [dotProduct_sub]; ring
            rw [heq]
            have h1 := norm_add_le ((star χ_z ⬝ᵥ (ψ_y - χ_0)) * χ_z b)
              ((star χ_z ⬝ᵥ χ_0) * χ_z b - χ_0 b)
            rw [norm_mul] at h1
            nlinarith [sq_nonneg (‖star χ_z ⬝ᵥ (ψ_y - χ_0)‖ * ‖χ_z b‖ -
              ‖(star χ_z ⬝ᵥ χ_0) * χ_z b - χ_0 b‖),
              norm_nonneg ((star χ_z ⬝ᵥ (ψ_y - χ_0)) * χ_z b +
                ((star χ_z ⬝ᵥ χ_0) * χ_z b - χ_0 b))]
          -- First term: `∑_b ‖ψ_y b - χ_0 b‖^2 = 2 * (1 - v ⟨y.1, hsub y.2⟩) ≤ (1/2) |m(y) - m(x)|^2`
          have hdiff_ψ : ∑ b : Fin 2, ‖ψ_y b - χ_0 b‖ ^ 2 = 2 * (1 - v ⟨y.1, hsub y.2⟩) := by
            have hnorm_sub : ∀ b : Fin 2, ‖ψ_y b - χ_0 b‖ ^ 2 =
                ‖ψ_y b‖ ^ 2 + ‖χ_0 b‖ ^ 2 - 2 * (star (χ_0 b) * ψ_y b).re := fun b => by
              rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
                ← Complex.normSq_eq_norm_sq]
              simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
                Complex.mul_re, RCLike.star_def, Complex.conj_re, Complex.conj_im]
              ring
            simp_rw [hnorm_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              hψ_unit, hχ0_unit, ← Finset.mul_sum, ← Complex.re_sum]
            have hdot_v : (∑ b : Fin 2, star (χ_0 b) * ψ_y b) = (v ⟨y.1, hsub y.2⟩ : ℂ) := by
              dsimp only [ψ_y, χ_0]
              have h1 : (∑ b : Fin 2, star (χ_tor x b) * (u ⟨y.1, hsub y.2⟩ * χ_tor y.1 b)) =
                  u ⟨y.1, hsub y.2⟩ * (star (χ_tor x) ⬝ᵥ χ_tor y.1) := by
                rw [dotProduct, Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => by rw [Pi.star_apply]; ring
              rw [h1, huv ⟨y.1, hsub y.2⟩]
            rw [hdot_v, Complex.ofReal_re]; ring
          -- Second term: `∑_b ‖(star χ_z ⬝ᵥ χ_0) * χ_z b - χ_0 b‖^2 = 1 - ‖star χ_z ⬝ᵥ χ_0‖^2 ≤ (1/2) |m(z) - m(x)|^2`
          have hproj_z : ∑ b : Fin 2, ‖(star χ_z ⬝ᵥ χ_0) * χ_z b - χ_0 b‖ ^ 2 =
              1 - ‖star χ_z ⬝ᵥ χ_0‖ ^ 2 := by
            have hnorm_sub : ∀ b : Fin 2, ‖(star χ_z ⬝ᵥ χ_0) * χ_z b - χ_0 b‖ ^ 2 =
                ‖star χ_z ⬝ᵥ χ_0‖ ^ 2 * ‖χ_z b‖ ^ 2 + ‖χ_0 b‖ ^ 2 -
                  2 * (star (χ_0 b) * ((star χ_z ⬝ᵥ χ_0) * χ_z b)).re := fun b => by
              rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
                ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
                Complex.normSq_sub, Complex.normSq_mul, RCLike.star_def]
              simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
              ring
            simp_rw [hnorm_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, hχz_unit, hχ0_unit, mul_one, ← Complex.re_sum]
            have hinner_sq : (∑ b : Fin 2, star (χ_0 b) * ((star χ_z ⬝ᵥ χ_0) * χ_z b)) =
                ((‖star χ_z ⬝ᵥ χ_0‖ ^ 2 : ℝ) : ℂ) := by
              have hpull : (∑ b : Fin 2, star (χ_0 b) * ((star χ_z ⬝ᵥ χ_0) * χ_z b)) =
                  (star χ_z ⬝ᵥ χ_0) * star (star χ_z ⬝ᵥ χ_0) := by
                rw [dotProduct, star_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => by
                  simp only [Pi.star_apply, star_mul', star_star]; ring
              rw [hpull, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                Complex.ofReal_pow]
            rw [hinner_sq, Complex.ofReal_re]; ring
          obtain ⟨u_z, v_z, huz_norm, hvz_nn, hvz_le, huz_v, hvz_bloch⟩ :=
            hook_D5_gauge_phase_bound χ_0 χ_z hχ0_unit hχz_unit
          have hvz_eq : ‖star χ_z ⬝ᵥ χ_0‖ = v_z := by
            have h1 : star (star χ_0 ⬝ᵥ χ_z) = star χ_z ⬝ᵥ χ_0 := by
              simp [dotProduct, mul_comm]
            rw [← h1, norm_star]
            have h2 := congrArg norm huz_v
            rw [norm_mul, huz_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg hvz_nn] at h2
            exact h2
          have hmag_y : ∑ a : Fin 3,
              (HubbardFerro.blochVec (χ_tor y.1) a - HubbardFerro.blochVec (χ_tor x) a) ^ 2 =
              ∑ a : Fin 3, (magField Ωzi χ (zOf y.1) a - magField Ωzi χ (zOf x) a) ^ 2 := by
            have hy_mem : zOf y.1 ∈ Ωzi := (hzOf_mem_iff y.1 (hsub y.2)).mpr hy
            refine Finset.sum_congr rfl fun a _ => ?_
            unfold magField
            rw [ite_eq_left hy_mem, ite_eq_left hzx_mem]
            dsimp only [χ]; rw [hzOf_inv y.1, hzOf_inv x]
          have hmag_z : ∑ a : Fin 3,
              (HubbardFerro.blochVec χ_z a - HubbardFerro.blochVec χ_0 a) ^ 2 =
              ∑ a : Fin 3, (magField Ωzi χ z.1 a - magField Ωzi χ (zOf x) a) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            unfold magField
            rw [ite_eq_left z.2, ite_eq_left hzx_mem]
            dsimp only [χ, χ_z, χ_0]; rw [hzOf_inv x]
          calc ∑ b : Fin 2, ‖(star χ_z ⬝ᵥ ψ_y) * χ_z b - χ_0 b‖ ^ 2
              ≤ ∑ b : Fin 2,
                  (2 * (‖star χ_z ⬝ᵥ (ψ_y - χ_0)‖ ^ 2 * ‖χ_z b‖ ^ 2) +
                    2 * ‖(star χ_z ⬝ᵥ χ_0) * χ_z b - χ_0 b‖ ^ 2) :=
                Finset.sum_le_sum fun b _ => hsplit_b b
            _ = 2 * ‖star χ_z ⬝ᵥ (ψ_y - χ_0)‖ ^ 2 * (∑ b : Fin 2, ‖χ_z b‖ ^ 2) +
                  2 * (∑ b : Fin 2, ‖(star χ_z ⬝ᵥ χ_0) * χ_z b - χ_0 b‖ ^ 2) := by
                simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
            _ ≤ 2 * (∑ b : Fin 2, ‖ψ_y b - χ_0 b‖ ^ 2) * 1 + 2 * (1 - v_z ^ 2) := by
                rw [hχz_unit, hproj_z, hvz_eq]
                have hcs_sub : ‖star χ_z ⬝ᵥ (ψ_y - χ_0)‖ ^ 2 ≤
                    ∑ b : Fin 2, ‖ψ_y b - χ_0 b‖ ^ 2 := hcs_z (ψ_y - χ_0)
                linarith
            _ ≤ (∑ a : Fin 3, (magField Ωzi χ (zOf y.1) a - magField Ωzi χ (zOf x) a) ^ 2) +
                  (∑ a : Fin 3, (magField Ωzi χ z.1 a - magField Ωzi χ (zOf x) a) ^ 2) := by
                rw [hdiff_ψ]
                have hvy := hv_bloch ⟨y.1, hsub y.2⟩
                rw [hmag_y] at hvy
                rw [hmag_z] at hvz_bloch
                have hvz2 : 1 - v_z ^ 2 ≤ 2 * (1 - v_z) := by nlinarith
                linarith
        -- Sum over `y : ↥W_0` and `z : ↥Ωzi` splitting `z.1 ∈ liftTorusBox W'` vs `z.1 ∉ liftTorusBox W'`
        have hpt_yz : ∀ (y : ↥W_0) (z : ↥Ωzi),
            ∑ b : Fin 2, ‖(P_S * (F_Ω * P_Ω) - Y_S) y (z, b)‖ ^ 2 ≤
              (if y.1 ∈ Ω ∧ z.1 ∈ liftTorusBox d L center W' then
                ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - z.1)‖ ^ 2 *
                  ((∑ a : Fin 3, (magField Ωzi χ (zOf y.1) a - magField Ωzi χ (zOf x) a) ^ 2) +
                    (∑ a : Fin 3, (magField Ωzi χ z.1 a - magField Ωzi χ (zOf x) a) ^ 2))
              else 0) +
              (if z.1 ∉ liftTorusBox d L center W' then
                4 * ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - z.1)‖ ^ 2
              else 0) := by
          intro y z
          simp_rw [hentry_diff y z]
          by_cases hy : y.1 ∈ Ω
          · simp_rw [ite_eq_left hy, norm_mul, mul_pow, ← Finset.mul_sum]
            by_cases hzW' : z.1 ∈ liftTorusBox d L center W'
            · simp only [hy, hzW', and_self, ↓reduceIte, not_true_eq_false, add_zero]
              exact mul_le_mul_of_nonneg_left (hspin_bd y hy z).2 (sq_nonneg _)
            · simp only [hzW', and_false, ↓reduceIte, not_false_eq_true, zero_add]
              rw [mul_comm 4]
              exact mul_le_mul_of_nonneg_left (hspin_bd y hy z).1 (sq_nonneg _)
          · simp_rw [ite_eq_right hy, norm_zero, sq, mul_zero, Finset.sum_const_zero]
            refine add_nonneg ?_ ?_
            · split_ifs
              · exact mul_nonneg (mul_self_nonneg _)
                  (add_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
                    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
              · exact le_rfl
            · split_ifs <;> positivity
        have hF_row_y : ∀ y : ↥W_0,
            ∑ z : ↥Ωzi, ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - z.1)‖ ^ 2 ≤
              fermiRho d n₀ s₀ μ := by
          intro y
          rw [Finset.univ_eq_attach, Finset.sum_attach Ωzi (fun w =>
            ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - w)‖ ^ 2)]
          let eqv : (Fin d.toNat → ℤ) ≃ (Fin d.toNat → ℤ) :=
            { toFun := fun w => zOf y.1 - w
              invFun := fun u => zOf y.1 - u
              left_inv := fun w => sub_sub_cancel _ _
              right_inv := fun u => sub_sub_cancel _ _ }
          have hp := eqv.hasSum_iff.mpr (hasSum_fermiLatKernel_sq_aux d n₀ s₀ μ)
          rw [← hp.tsum_eq]
          exact hp.summable.sum_le_tsum Ωzi (fun _ _ => sq_nonneg _)
        have hF_col_z : ∀ z : ↥Ωzi,
            ∑ y : ↥W_0, ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - z.1)‖ ^ 2 ≤
              fermiRho d n₀ s₀ μ := by
          intro z
          have hinj_W0 : Set.InjOn (fun y : ↥W_0 => zOf y.1) (↑(Finset.univ : Finset ↥W_0) : Set ↥W_0) := by
            intro y₁ _ y₂ _ heq
            apply Subtype.ext
            exact hinj_Qi (hW'_sub_Qi (hsub y₁.2)) (hW'_sub_Qi (hsub y₂.2)) heq
          rw [← Finset.sum_image (f := fun w =>
            ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (w - z.1)‖ ^ 2) hinj_W0]
          let eqv : (Fin d.toNat → ℤ) ≃ (Fin d.toNat → ℤ) :=
            { toFun := fun w => w - z.1
              invFun := fun u => u + z.1
              left_inv := fun w => sub_add_cancel _ _
              right_inv := fun u => add_sub_cancel_right _ _ }
          have hp := eqv.hasSum_iff.mpr (hasSum_fermiLatKernel_sq_aux d n₀ s₀ μ)
          rw [← hp.tsum_eq]
          exact hp.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)
        calc ∑ y : ↥W_0, ∑ z : ↥Ωzi, ∑ b : Fin 2, ‖(P_S * (F_Ω * P_Ω) - Y_S) y (z, b)‖ ^ 2
            ≤ ∑ y : ↥W_0, ∑ z : ↥Ωzi,
                ((if y.1 ∈ Ω ∧ z.1 ∈ liftTorusBox d L center W' then
                  ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - z.1)‖ ^ 2 *
                    ((∑ a : Fin 3, (magField Ωzi χ (zOf y.1) a - magField Ωzi χ (zOf x) a) ^ 2) +
                      (∑ a : Fin 3, (magField Ωzi χ z.1 a - magField Ωzi χ (zOf x) a) ^ 2))
                else 0) +
                (if z.1 ∉ liftTorusBox d L center W' then
                  4 * ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - z.1)‖ ^ 2
                else 0)) :=
              Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => hpt_yz y z
          _ ≤ (fermiRho d n₀ s₀ μ * locMag + fermiRho d n₀ s₀ μ * locMag) +
                4 * (W_0.card : ℝ) * (R ^ d.toNat)⁻¹ * tailF := by
              simp_rw [Finset.sum_add_distrib]
              refine add_le_add ?_ ?_
              · -- Split `|m(y) - m(x)|^2 + |m(z) - m(x)|^2`
                have hsplit_m : ∀ (y : ↥W_0) (z : ↥Ωzi),
                    (if y.1 ∈ Ω ∧ z.1 ∈ liftTorusBox d L center W' then
                      ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - z.1)‖ ^ 2 *
                        ((∑ a : Fin 3, (magField Ωzi χ (zOf y.1) a - magField Ωzi χ (zOf x) a) ^ 2) +
                          (∑ a : Fin 3, (magField Ωzi χ z.1 a - magField Ωzi χ (zOf x) a) ^ 2))
                    else 0) ≤
                    ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - z.1)‖ ^ 2 *
                      (∑ a : Fin 3, (magField Ωzi χ (zOf y.1) a - magField Ωzi χ (zOf x) a) ^ 2) +
                    (if z.1 ∈ liftTorusBox d L center W' then
                      ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - z.1)‖ ^ 2 *
                        (∑ a : Fin 3, (magField Ωzi χ z.1 a - magField Ωzi χ (zOf x) a) ^ 2)
                    else 0) := fun y z => by
                  by_cases hy : y.1 ∈ Ω <;> by_cases hz : z.1 ∈ liftTorusBox d L center W'
                  · simp [hy, hz, mul_add]
                  · simp only [hy, hz, and_false, ↓reduceIte, add_zero]
                    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                  · simp only [hy, hz, false_and, ↓reduceIte]
                    exact add_nonneg
                      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                  · simp only [hy, hz, false_and, ↓reduceIte, add_zero]
                    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => hsplit_m y z).trans ?_
                simp_rw [Finset.sum_add_distrib]
                refine add_le_add ?_ ?_
                · calc ∑ y : ↥W_0, ∑ z : ↥Ωzi,
                        ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - z.1)‖ ^ 2 *
                          (∑ a : Fin 3, (magField Ωzi χ (zOf y.1) a - magField Ωzi χ (zOf x) a) ^ 2)
                      ≤ ∑ y : ↥W_0, fermiRho d n₀ s₀ μ *
                          (∑ a : Fin 3, (magField Ωzi χ (zOf y.1) a - magField Ωzi χ (zOf x) a) ^ 2) := by
                        refine Finset.sum_le_sum fun y _ => ?_
                        rw [← Finset.sum_mul]
                        exact mul_le_mul_of_nonneg_right (hF_row_y y)
                          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                    _ ≤ fermiRho d n₀ s₀ μ * locMag := by
                        rw [← Finset.mul_sum]
                        refine mul_le_mul_of_nonneg_left ?_ hρF_nn
                        rw [Finset.univ_eq_attach, Finset.sum_attach W_0 (fun u =>
                          ∑ a : Fin 3, (magField Ωzi χ (zOf u) a - magField Ωzi χ (zOf x) a) ^ 2)]
                        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
                          (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
                · rw [Finset.sum_comm]
                  calc ∑ z : ↥Ωzi, ∑ y : ↥W_0,
                        (if z.1 ∈ liftTorusBox d L center W' then
                          ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - z.1)‖ ^ 2 *
                            (∑ a : Fin 3, (magField Ωzi χ z.1 a - magField Ωzi χ (zOf x) a) ^ 2)
                        else 0)
                      ≤ ∑ z : ↥Ωzi,
                          (if z.1 ∈ liftTorusBox d L center W' then
                            fermiRho d n₀ s₀ μ *
                              (∑ a : Fin 3, (magField Ωzi χ z.1 a - magField Ωzi χ (zOf x) a) ^ 2)
                          else 0) := by
                        refine Finset.sum_le_sum fun z _ => ?_
                        by_cases hz : z.1 ∈ liftTorusBox d L center W'
                        · simp only [hz, ↓reduceIte, ← Finset.sum_mul]
                          exact mul_le_mul_of_nonneg_right (hF_col_z z)
                            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                        · simp [hz]
                    _ ≤ fermiRho d n₀ s₀ μ * locMag := by
                        have hinjW' : Set.InjOn zOf (W' : Set (Site d.toNat L)) :=
                          hinj_Qi.mono hW'_sub_Qi
                        have hloc_eq : locMag = ∑ w ∈ liftTorusBox d L center W',
                            ∑ a : Fin 3, (magField Ωzi χ w a - magField Ωzi χ (zOf x) a) ^ 2 := by
                          dsimp only [locMag, liftTorusBox]
                          symm
                          exact Finset.sum_image (f := fun w =>
                            ∑ a : Fin 3, (magField Ωzi χ w a - magField Ωzi χ (zOf x) a) ^ 2)
                            (fun y₁ hy₁ y₂ hy₂ h => hinjW' hy₁ hy₂ h)
                        rw [hloc_eq, Finset.mul_sum, Finset.univ_eq_attach,
                          Finset.sum_attach Ωzi (fun w =>
                            if w ∈ liftTorusBox d L center W' then
                              fermiRho d n₀ s₀ μ *
                                (∑ a : Fin 3, (magField Ωzi χ w a - magField Ωzi χ (zOf x) a) ^ 2)
                            else 0), ← Finset.sum_filter]
                        refine Finset.sum_le_sum_of_subset_of_nonneg
                          (fun w hw => (Finset.mem_filter.mp hw).2)
                          (fun _ _ _ => mul_nonneg hρF_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _))
              · -- Tail sum over `y ∈ W_0` and `z ∉ liftTorusBox W'`
                calc ∑ y : ↥W_0, ∑ z : ↥Ωzi,
                      (if z.1 ∉ liftTorusBox d L center W' then
                        4 * ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - z.1)‖ ^ 2
                      else 0)
                    ≤ ∑ _y : ↥W_0, 4 * ((R ^ d.toNat)⁻¹ * tailF) := by
                      refine Finset.sum_le_sum fun y _ => ?_
                      have h1 : (∑ z : ↥Ωzi,
                            if z.1 ∉ liftTorusBox d L center W' then
                              4 * ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - z.1)‖ ^ 2
                            else 0) =
                          4 * ∑ z : ↥Ωzi,
                            if z.1 ∉ liftTorusBox d L center W' then
                              ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - z.1)‖ ^ 2
                            else 0 := by
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
                      rw [h1]
                      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                      rw [Finset.univ_eq_attach, Finset.sum_attach Ωzi (fun w =>
                        if w ∉ liftTorusBox d L center W' then
                          ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - w)‖ ^ 2
                        else 0)]
                      have hparseval := (hasSum_fermiLatKernel_sq_aux d n₀ s₀ μ).summable
                      let eqv : (Fin d.toNat → ℤ) ≃ (Fin d.toNat → ℤ) :=
                        { toFun := fun w => zOf y.1 - w
                          invFun := fun u => zOf y.1 - u
                          left_inv := fun w => sub_sub_cancel _ _
                          right_inv := fun u => sub_sub_cancel _ _ }
                      have hs_sub : Summable (fun w : Fin d.toNat → ℤ =>
                          if w ∉ liftTorusBox d L center W' then
                            ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - w)‖ ^ 2
                          else 0) :=
                        eqv.summable_iff.mp <|
                          Summable.of_nonneg_of_le
                            (fun u => by dsimp [Function.comp]; split_ifs <;> positivity)
                            (fun u => by
                              dsimp [Function.comp, eqv]
                              by_cases hc : zOf y.1 - u ∉ liftTorusBox d L center W'
                              · rw [ite_eq_left hc, sub_sub_cancel]
                              · rw [ite_eq_right hc]; exact sq_nonneg _) hparseval
                      exact (hs_sub.sum_le_tsum Ωzi (fun _ _ => by split_ifs <;> positivity)).trans
                        (htail_row y)
                  _ = 4 * (W_0.card : ℝ) * (R ^ d.toNat)⁻¹ * tailF := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
          _ = _ := by ring
      dsimp only [errY]; linarith
    -- Triangle inequality for `matHS (P_S * Γ) ≤ matHS Y_S + matHS (P_S * Γ - Y_S)`
    have hPSΓ_hs : matHS (P_S * Γ) ≤ matHS Y_S + matHS (P_S * Γ - Y_S) := by
      have hsq : HubbardFerro.Holes.matHSSq (P_S * Γ) ≤
          (matHS Y_S + matHS (P_S * Γ - Y_S)) ^ 2 := by
        have h1 : ∀ y q, ‖(P_S * Γ) y q‖ ≤ ‖Y_S y q‖ + ‖(P_S * Γ - Y_S) y q‖ := fun y q => by
          have h := norm_add_le (Y_S y q) ((P_S * Γ - Y_S) y q)
          rwa [Matrix.sub_apply, add_sub_cancel] at h
        have h2 : ∑ p : ↥W_0 × (↥Ωzi × Fin 2), ‖(P_S * Γ) p.1 p.2‖ ^ 2 ≤
            (∑ p : ↥W_0 × (↥Ωzi × Fin 2), ‖Y_S p.1 p.2‖ ^ 2) +
            2 * (∑ p : ↥W_0 × (↥Ωzi × Fin 2), ‖Y_S p.1 p.2‖ * ‖(P_S * Γ - Y_S) p.1 p.2‖) +
            (∑ p : ↥W_0 × (↥Ωzi × Fin 2), ‖(P_S * Γ - Y_S) p.1 p.2‖ ^ 2) := by
          have hpt : ∀ p : ↥W_0 × (↥Ωzi × Fin 2),
              ‖(P_S * Γ) p.1 p.2‖ ^ 2 ≤
                ‖Y_S p.1 p.2‖ ^ 2 + 2 * (‖Y_S p.1 p.2‖ * ‖(P_S * Γ - Y_S) p.1 p.2‖) +
                  ‖(P_S * Γ - Y_S) p.1 p.2‖ ^ 2 := fun p => by
            nlinarith [h1 p.1 p.2, norm_nonneg ((P_S * Γ) p.1 p.2)]
          refine (Finset.sum_le_sum fun p _ => hpt p).trans_eq ?_
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun p : ↥W_0 × (↥Ωzi × Fin 2) => ‖Y_S p.1 p.2‖)
          (fun p : ↥W_0 × (↥Ωzi × Fin 2) => ‖(P_S * Γ - Y_S) p.1 p.2‖)
        have hA : (∑ p : ↥W_0 × (↥Ωzi × Fin 2), ‖Y_S p.1 p.2‖ ^ 2) =
            HubbardFerro.Holes.matHSSq Y_S := by rw [Fintype.sum_prod_type]; rfl
        have hB : (∑ p : ↥W_0 × (↥Ωzi × Fin 2), ‖(P_S * Γ - Y_S) p.1 p.2‖ ^ 2) =
            HubbardFerro.Holes.matHSSq (P_S * Γ - Y_S) := by rw [Fintype.sum_prod_type]; rfl
        have hC : (∑ p : ↥W_0 × (↥Ωzi × Fin 2), ‖(P_S * Γ) p.1 p.2‖ ^ 2) =
            HubbardFerro.Holes.matHSSq (P_S * Γ) := by rw [Fintype.sum_prod_type]; rfl
        rw [hA, hB] at hcs h2
        rw [hC] at h2
        unfold matHS
        have hA_nn : 0 ≤ HubbardFerro.Holes.matHSSq Y_S :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hB_nn : 0 ≤ HubbardFerro.Holes.matHSSq (P_S * Γ - Y_S) :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp : (Real.sqrt (HubbardFerro.Holes.matHSSq Y_S) +
              Real.sqrt (HubbardFerro.Holes.matHSSq (P_S * Γ - Y_S))) ^ 2 =
            HubbardFerro.Holes.matHSSq Y_S +
              2 * (Real.sqrt (HubbardFerro.Holes.matHSSq Y_S) *
                Real.sqrt (HubbardFerro.Holes.matHSSq (P_S * Γ - Y_S))) +
              HubbardFerro.Holes.matHSSq (P_S * Γ - Y_S) := by
          nlinarith [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
        linarith
      unfold matHS at hsq ⊢
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      exact Real.sqrt_le_sqrt hsq
    have hstep_γS_YY : matTraceNorm (γ₀S - Y_S * Y_Sᴴ) ≤
        locImp + (2 * Real.sqrt ((W_0.card : ℝ) * fermiRho d n₀ s₀ μ) + Real.sqrt errY) *
          Real.sqrt errY := by
      rw [← hP_Γ_P]
      have herr_hs : matHS (P_S * Γ - Y_S) ≤ Real.sqrt errY := Real.sqrt_le_sqrt herr_hssq
      refine hsec42_1.trans (add_le_add hP_imp_le ?_)
      refine mul_le_mul ?_ herr_hs (Real.sqrt_nonneg _)
        (add_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      linarith [hPSΓ_hs, hYS_hs, herr_hs]
    -- Next, `K_FS - Y_S * Y_Sᴴ` is PSD of trace `≤ fermiRho * locMag + |W_0| * R^{-d} * tailF`!
    have hstep_YY_KFS : matTraceNorm (Y_S * Y_Sᴴ - K_FS) ≤
        fermiRho d n₀ s₀ μ * locMag + (W_0.card : ℝ) * (R ^ d.toNat)⁻¹ * tailF := by
      rw [← matTraceNorm_neg, neg_sub]
      -- Prove `(K_FS - Y_S * Y_Sᴴ).PosSemidef` via Fourier integral on `TorMom d.toNat`!
      have hvol_eq : (volume : Measure (TorMom d.toNat)) =
          Measure.pi (fun _ : Fin d.toNat => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
        have h1 : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
          simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
        change Measure.pi (fun _ : Fin d.toNat => (volume : Measure UnitAddCircle)) = _
        rw [h1]
      have : IsProbabilityMeasure (volume : Measure (TorMom d.toNat)) := by
        rw [hvol_eq]; infer_instance
      have hw_cont : Continuous (multiW d n₀ s₀) := by
        unfold multiW scaleAvg
        refine continuous_finsetSum _ fun a _ => continuous_const.mul <|
          continuous_finsetSum _ fun i _ => continuous_const.mul <|
            continuous_finsetSum _ fun s _ => ?_
        exact ((((UnitAddTorus.mFourier (Pi.single a (s : ℤ))).continuous).sub
          continuous_const).norm.pow 2).div_const _
      have hF_meas : Measurable (fermiInd d n₀ s₀ μ) := by
        unfold fermiInd
        exact Measurable.ite (isOpen_lt hw_cont continuous_const).measurableSet
          measurable_const measurable_const
      -- Notice `K_FS y₁ y₂ = fermiLatKernel (zOf y₁ - zOf y₂)` on `S × S` (by `windowCoord_sub_eq_torusCoord_sub`!),
      -- while `(Y_S * Y_Sᴴ) y₁ y₂ = ∑_{z ∈ Ωzi} fermiLatKernel (zOf y₁ - z) * conj(fermiLatKernel (zOf y₂ - z))`!
      have hYY_entry : ∀ y₁ y₂ : ↥W_0,
          (Y_S * Y_Sᴴ) y₁ y₂ =
            if y₁ ∈ S ∧ y₂ ∈ S then
              ∑ z : ↥Ωzi, HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y₁.1 - z.1) *
                star (HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y₂.1 - z.1))
            else 0 := by
        intro y₁ y₂
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
          Y_S, Matrix.of_apply, S, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hy₁ : y₁.1 ∈ Ω <;> by_cases hy₂ : y₂.1 ∈ Ω
        · simp only [hy₁, hy₂, and_self, ↓reduceIte, star_mul', star_star]
          refine Finset.sum_congr rfl fun z _ => ?_
          have h1 : ∑ b : Fin 2,
              (HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y₁.1 - z.1) * star (χ_tor x b)) *
                (star (HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y₂.1 - z.1)) * χ_tor x b) =
              (HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y₁.1 - z.1) *
                star (HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y₂.1 - z.1))) *
              (∑ b : Fin 2, star (χ_tor x b) * χ_tor x b) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
          have h2 : (∑ b : Fin 2, star (χ_tor x b) * χ_tor x b) = 1 := by
            have hb : ∀ b : Fin 2, star (χ_tor x b) * χ_tor x b = ((‖χ_tor x b‖ ^ 2 : ℝ) : ℂ) :=
              fun b => by
                rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
            have hsum : (∑ b : Fin 2, star (χ_tor x b) * χ_tor x b) =
                ∑ b : Fin 2, ((‖χ_tor x b‖ ^ 2 : ℝ) : ℂ) :=
              Finset.sum_congr rfl fun b _ => hb b
            rw [hsum]; exact_mod_cast hχ_unit x
          rw [h1, h2, mul_one]
        · simp [hy₁, hy₂]
        · simp [hy₁, hy₂]
        · simp [hy₁, hy₂]
      have hKFS_entry : ∀ y₁ y₂ : ↥W_0,
          K_FS y₁ y₂ =
            if y₁ ∈ S ∧ y₂ ∈ S then
              HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y₁.1 - zOf y₂.1)
            else 0 := by
        intro y₁ y₂
        dsimp only [K_FS, K_F, fermiScalarMat, Matrix.of_apply]
        by_cases hS : y₁ ∈ S ∧ y₂ ∈ S
        · rw [ite_eq_left hS, ite_eq_left hS]
          congr 1
          exact windowCoord_sub_eq_torusCoord_sub d L hℓ2L hsL x center y₁.2 y₂.2
            (hW'_sub_Qi (hsub y₁.2)) (hW'_sub_Qi (hsub y₂.2))
        · rw [ite_eq_right hS, ite_eq_right hS]
      have hdiff_psd : (K_FS - Y_S * Y_Sᴴ).PosSemidef := by
        -- By Parseval on `TorMom d.toNat`, for any `c : ↥W_0 → ℂ`,
        -- `star c ⬝ᵥ K_FS *ᵥ c = ∫ ‖g_c‖^2` and `star c ⬝ᵥ (Y_S Y_Sᴴ) *ᵥ c = ∑_{z ∈ Ωzi} |mFourierCoeff g_c (-z)|^2`!
        have hH : (K_FS - Y_S * Y_Sᴴ).IsHermitian := by
          ext y₁ y₂
          simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, hKFS_entry, hYY_entry]
          by_cases hS : y₂ ∈ S ∧ y₁ ∈ S
          · have hS' : y₁ ∈ S ∧ y₂ ∈ S := ⟨hS.2, hS.1⟩
            rw [ite_eq_left hS, ite_eq_left hS, ite_eq_left hS', ite_eq_left hS',
              star_sub, star_sum]
            congr 1
            · rw [RCLike.star_def, ← fermiLatKernel_neg]
              congr 1; exact neg_sub (zOf y₂.1) (zOf y₁.1)
            · refine Finset.sum_congr rfl fun z _ => ?_
              rw [star_mul', star_star, mul_comm]
          · have hS' : ¬(y₁ ∈ S ∧ y₂ ∈ S) := fun h => hS ⟨h.2, h.1⟩
            rw [ite_eq_right hS, ite_eq_right hS, ite_eq_right hS', ite_eq_right hS',
              sub_self, star_zero]
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨hH, fun c => ?_⟩
        let μH : Measure (TorMom d.toNat) :=
          Measure.pi (fun _ : Fin d.toNat => (AddCircle.haarAddCircle : Measure UnitAddCircle))
        have : IsProbabilityMeasure μH := by
          change IsProbabilityMeasure
            (Measure.pi fun _ : Fin d.toNat => (AddCircle.haarAddCircle : Measure UnitAddCircle))
          infer_instance
        let g_c : TorMom d.toNat → ℂ := fun p =>
          ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) *
            ∑ y ∈ S, c y * (UnitAddTorus.mFourier (-zOf y.1) p : ℂ)
        have hg_meas : AEStronglyMeasurable g_c μH :=
          ((Complex.continuous_ofReal.measurable.comp hF_meas).mul
            (Finset.measurable_sum _ fun y _ =>
              measurable_const.mul (UnitAddTorus.mFourier _).continuous.measurable)).aestronglyMeasurable
        have hg_lp : MemLp g_c 2 μH := by
          refine MemLp.of_bound hg_meas (∑ y ∈ S, ‖c y‖) (Filter.Eventually.of_forall fun p => ?_)
          dsimp only [g_c]; rw [norm_mul]
          have h1 : ‖((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)‖ ≤ 1 := by
            unfold fermiInd; split_ifs <;> simp
          have h2 : ‖∑ y ∈ S, c y * (UnitAddTorus.mFourier (-zOf y.1) p : ℂ)‖ ≤ ∑ y ∈ S, ‖c y‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => by
              rw [norm_mul]; simp [UnitAddTorus.mFourier, fourier_apply])
          nlinarith [norm_nonneg (∑ y ∈ S, c y * (UnitAddTorus.mFourier (-zOf y.1) p : ℂ))]
        have hdot1 : star c ⬝ᵥ (K_FS *ᵥ c) =
            (((∫ p : TorMom d.toNat, ‖g_c p‖ ^ 2 ∂μH) : ℝ) : ℂ) := by
          have hexp : star c ⬝ᵥ (K_FS *ᵥ c) =
              ∑ y₁ ∈ S, ∑ y₂ ∈ S, star (c y₁) * c y₂ *
                HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y₁.1 - zOf y₂.1) := by
            have hS_eq : (Finset.univ : Finset ↥W_0).filter (· ∈ S) = S := by ext; simp
            rw [← hS_eq, Finset.sum_filter]
            simp only [dotProduct, Matrix.mulVec, hKFS_entry, Pi.star_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            by_cases hy₁ : y₁ ∈ S
            · rw [ite_eq_left hy₁, Finset.sum_filter]
              refine Finset.sum_congr rfl fun y₂ _ => ?_
              by_cases hy₂ : y₂ ∈ S
              · rw [ite_eq_left ⟨hy₁, hy₂⟩, ite_eq_left hy₂]; ring
              · rw [ite_eq_right (fun h => hy₂ h.2), ite_eq_right hy₂, zero_mul, mul_zero]
            · rw [ite_eq_right hy₁]
              exact Finset.sum_eq_zero fun y₂ _ => by
                rw [ite_eq_right (fun h => hy₁ h.1), zero_mul, mul_zero]
          have hint_ofReal : (((∫ p : TorMom d.toNat, ‖g_c p‖ ^ 2 ∂μH) : ℝ) : ℂ) =
              ∫ p : TorMom d.toNat, ((‖g_c p‖ ^ 2 : ℝ) : ℂ) ∂μH :=
            (integral_ofReal (f := fun p => ‖g_c p‖ ^ 2)).symm
          rw [hexp, hint_ofReal]
          have hnorm_gc : ∀ p : TorMom d.toNat,
              ((‖g_c p‖ ^ 2 : ℝ) : ℂ) =
                ∑ y₁ ∈ S, ∑ y₂ ∈ S, star (c y₁) * c y₂ *
                  ((UnitAddTorus.mFourier (zOf y₁.1 - zOf y₂.1) p : ℂ) *
                    ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)) := by
            intro p
            dsimp only [g_c]
            rw [norm_mul, mul_pow, Complex.ofReal_mul]
            have hFsq : ((‖((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
                ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) := by
              unfold fermiInd; split_ifs <;> simp
            rw [hFsq]
            let Sp : ℂ := ∑ y ∈ S, c y * (UnitAddTorus.mFourier (-zOf y.1) p : ℂ)
            have hSp : ((‖Sp‖ ^ 2 : ℝ) : ℂ) = star Sp * Sp := by
              rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                Complex.ofReal_pow]
            change ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) * ((‖Sp‖ ^ 2 : ℝ) : ℂ) = _
            rw [hSp]
            dsimp only [Sp]
            rw [star_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y₂ _ => ?_
            have hsub_z : zOf y₁.1 - zOf y₂.1 = zOf y₁.1 + (-zOf y₂.1) := sub_eq_add_neg _ _
            rw [hsub_z, UnitAddTorus.mFourier_add, star_mul']
            have hm1 : star (UnitAddTorus.mFourier (-zOf y₁.1) p : ℂ) =
                (UnitAddTorus.mFourier (zOf y₁.1) p : ℂ) := by
              rw [RCLike.star_def, ← UnitAddTorus.mFourier_neg, neg_neg]
            rw [hm1]; ring
          have hterm_int : ∀ y₁ y₂ : ↥W_0,
              Integrable (fun p : TorMom d.toNat =>
                star (c y₁) * c y₂ *
                  ((UnitAddTorus.mFourier (zOf y₁.1 - zOf y₂.1) p : ℂ) *
                    ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ))) μH := by
            intro y₁ y₂
            refine Integrable.const_mul ?_ _
            refine Integrable.of_bound
              (((UnitAddTorus.mFourier _).continuous.measurable.mul
                (Complex.continuous_ofReal.measurable.comp hF_meas))).aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun p => ?_)
            rw [norm_mul]
            have hm1 : ‖(UnitAddTorus.mFourier (zOf y₁.1 - zOf y₂.1) p : ℂ)‖ = 1 := by
              simp [UnitAddTorus.mFourier, fourier_apply]
            rw [hm1, one_mul]; unfold fermiInd; split_ifs <;> simp
          change _ = ∫ p : TorMom d.toNat, ((‖g_c p‖ ^ 2 : ℝ) : ℂ) ∂μH
          simp_rw [hnorm_gc]
          rw [integral_finsetSum _ fun y₁ _ => integrable_finsetSum _ fun y₂ _ => hterm_int y₁ y₂]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [integral_finsetSum _ fun y₂ _ => hterm_int y₁ y₂]
          refine Finset.sum_congr rfl fun y₂ _ => ?_
          rw [integral_const_mul]; dsimp only [μH]; rw [← hvol_eq]; rfl
        have hdot2 : star c ⬝ᵥ ((Y_S * Y_Sᴴ) *ᵥ c) =
            (((∑ z : ↥Ωzi,
              ‖∫ p : TorMom d.toNat, (UnitAddTorus.mFourier z.1 p : ℂ) * g_c p ∂μH‖ ^ 2) : ℝ) : ℂ) := by
          have hcoeff_z : ∀ z : ↥Ωzi,
              (∑ y ∈ S, star (c y) *
                HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - z.1)) =
              star (∫ p : TorMom d.toNat, (UnitAddTorus.mFourier z.1 p : ℂ) * g_c p ∂μH) := by
            intro z
            have hterm : ∀ y : ↥W_0,
                Integrable (fun p : TorMom d.toNat =>
                  c y * ((UnitAddTorus.mFourier (z.1 - zOf y.1) p : ℂ) *
                    ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ))) μH := by
              intro y
              refine Integrable.const_mul ?_ _
              refine Integrable.of_bound
                (((UnitAddTorus.mFourier _).continuous.measurable.mul
                  (Complex.continuous_ofReal.measurable.comp hF_meas))).aestronglyMeasurable 1
                (Filter.Eventually.of_forall fun p => ?_)
              rw [norm_mul]
              have hm1 : ‖(UnitAddTorus.mFourier (z.1 - zOf y.1) p : ℂ)‖ = 1 := by
                simp [UnitAddTorus.mFourier, fourier_apply]
              rw [hm1, one_mul]; unfold fermiInd; split_ifs <;> simp
            have hrew : (fun p : TorMom d.toNat => (UnitAddTorus.mFourier z.1 p : ℂ) * g_c p) =
                fun p => ∑ y ∈ S, c y *
                  ((UnitAddTorus.mFourier (z.1 - zOf y.1) p : ℂ) *
                    ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)) := by
              funext p; dsimp only [g_c]
              rw [← mul_assoc, mul_comm (UnitAddTorus.mFourier z.1 p : ℂ), mul_assoc,
                Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              have hsub_z : z.1 - zOf y.1 = z.1 + (-zOf y.1) := sub_eq_add_neg _ _
              rw [hsub_z, UnitAddTorus.mFourier_add]; ring
            rw [hrew, integral_finsetSum _ fun y _ => hterm y, star_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [integral_const_mul, star_mul', RCLike.star_def]
            dsimp only [μH]
            rw [← hvol_eq]
            congr 1
            have hneg_z : zOf y.1 - z.1 = -(z.1 - zOf y.1) := (neg_sub _ _).symm
            rw [hneg_z, fermiLatKernel_neg]
            rfl
          have hexp : star c ⬝ᵥ ((Y_S * Y_Sᴴ) *ᵥ c) =
              ∑ z : ↥Ωzi,
                (∑ y₁ ∈ S, star (c y₁) *
                  HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y₁.1 - z.1)) *
                star (∑ y₂ ∈ S, star (c y₂) *
                  HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y₂.1 - z.1)) := by
            simp only [dotProduct, Matrix.mulVec, hYY_entry, Pi.star_apply, Finset.mul_sum]
            have h1 : (∑ y₁ : ↥W_0, ∑ y₂ : ↥W_0,
                  star (c y₁) * ((if y₁ ∈ S ∧ y₂ ∈ S then
                    ∑ z : ↥Ωzi, HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y₁.1 - z.1) *
                      star (HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y₂.1 - z.1))
                  else 0) * c y₂)) =
                ∑ y₁ ∈ S, ∑ y₂ ∈ S, ∑ z : ↥Ωzi,
                  (star (c y₁) *
                    HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y₁.1 - z.1)) *
                  (c y₂ *
                    star (HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y₂.1 - z.1))) := by
              have hS_sum : ∀ f : ↥W_0 → ℂ, ∑ y ∈ S, f y =
                  ∑ y : ↥W_0, if y ∈ S then f y else 0 := fun f => by
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext y; simp
              rw [hS_sum]
              refine Finset.sum_congr rfl fun y₁ _ => ?_
              by_cases hy₁ : y₁ ∈ S
              · rw [ite_eq_left hy₁, hS_sum]
                refine Finset.sum_congr rfl fun y₂ _ => ?_
                by_cases hy₂ : y₂ ∈ S
                · rw [ite_eq_left ⟨hy₁, hy₂⟩, ite_eq_left hy₂, Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun z _ => by ring
                · rw [ite_eq_right (fun h => hy₂ h.2), ite_eq_right hy₂, zero_mul, mul_zero]
              · rw [ite_eq_right hy₁]
                exact Finset.sum_eq_zero fun y₂ _ => by
                  rw [ite_eq_right (fun h => hy₁ h.1), zero_mul, mul_zero]
            rw [h1]
            have hswap1 : ∀ y₁ ∈ S,
                (∑ y₂ ∈ S, ∑ z : ↥Ωzi,
                  (star (c y₁) * HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y₁.1 - z.1)) *
                  (c y₂ * star (HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y₂.1 - z.1)))) =
                ∑ z : ↥Ωzi, ∑ y₂ ∈ S,
                  (star (c y₁) * HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y₁.1 - z.1)) *
                  (c y₂ * star (HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y₂.1 - z.1))) :=
              fun _ _ => Finset.sum_comm
            rw [Finset.sum_congr rfl hswap1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y₂ _ => by rw [star_mul', star_star]
          rw [hexp, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [hcoeff_z z, star_star, RCLike.star_def, mul_comm, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        have hsub_c : star c ⬝ᵥ ((K_FS - Y_S * Y_Sᴴ) *ᵥ c) =
            star c ⬝ᵥ (K_FS *ᵥ c) - star c ⬝ᵥ ((Y_S * Y_Sᴴ) *ᵥ c) := by
          simp only [dotProduct, Matrix.sub_mulVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        rw [hsub_c, hdot1, hdot2, ← Complex.ofReal_sub, Complex.nonneg_iff]
        refine ⟨?_, (Complex.ofReal_im _).symm⟩
        simp only [Complex.ofReal_re, sub_nonneg]
        let gLp : Lp ℂ 2 μH := hg_lp.toLp g_c
        have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff gLp
        have hcoeff : ∀ w : Fin d.toNat → ℤ,
            UnitAddTorus.mFourierCoeff gLp w =
              ∫ p : TorMom d.toNat, (UnitAddTorus.mFourier (-w) p : ℂ) * g_c p ∂μH := by
          intro w; unfold UnitAddTorus.mFourierCoeff
          refine integral_congr_ae ?_
          filter_upwards [hg_lp.coeFn_toLp] with p hp
          rw [hp, smul_eq_mul]
        have hint_n : (∫ p : TorMom d.toNat, ‖gLp p‖ ^ 2 ∂μH) =
            ∫ p : TorMom d.toNat, ‖g_c p‖ ^ 2 ∂μH := by
          refine integral_congr_ae ?_
          filter_upwards [hg_lp.coeFn_toLp] with p hp
          rw [hp]
        simp_rw [hcoeff] at hparseval
        change HasSum (fun w : Fin d.toNat → ℤ =>
          ‖∫ p : TorMom d.toNat, (UnitAddTorus.mFourier (-w) p : ℂ) * g_c p ∂μH‖ ^ 2)
          (∫ p : TorMom d.toNat, ‖gLp p‖ ^ 2 ∂μH) at hparseval
        rw [hint_n] at hparseval
        have hp' : HasSum (fun w : Fin d.toNat → ℤ =>
            ‖∫ p : TorMom d.toNat, (UnitAddTorus.mFourier w p : ℂ) * g_c p ∂μH‖ ^ 2)
            (∫ p : TorMom d.toNat, ‖g_c p‖ ^ 2 ∂μH) :=
          (Equiv.neg (Fin d.toNat → ℤ)).hasSum_iff.mp hparseval
        rw [Finset.univ_eq_attach, Finset.sum_attach Ωzi (fun w =>
          ‖∫ p : TorMom d.toNat, (UnitAddTorus.mFourier w p : ℂ) * g_c p ∂μH‖ ^ 2),
          ← hp'.tsum_eq]
        exact hp'.summable.sum_le_tsum Ωzi (fun _ _ => sq_nonneg _)
      rw [HubbardFerro.Holes.matTraceNorm_of_posSemidef hdiff_psd]
      -- Compute `(K_FS - Y_S * Y_Sᴴ).trace.re = ∑_{y ∈ S} (fermiRho - ∑_{z ∈ Ωzi} ‖F(zOf y - z)‖^2) = ∑_{y ∈ S} ∑'_{w ∉ Ωzi} ‖F(zOf y - w)‖^2`!
      rw [Matrix.trace, Complex.re_sum]
      have hdiag_diff : ∀ y : ↥W_0,
          ((K_FS - Y_S * Y_Sᴴ).diag y).re ≤
            (∑ w ∈ (liftTorusBox d L center W') \ Ωzi,
              ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - w)‖ ^ 2) +
            (R ^ d.toNat)⁻¹ * tailF := by
        intro y
        simp only [Matrix.diag_apply, Matrix.sub_apply, hKFS_entry, hYY_entry, and_self]
        by_cases hyS : y ∈ S
        · simp only [hyS, ↓reduceIte, sub_self, Complex.sub_re]
          have hKF0 : (HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ 0).re =
              fermiRho d n₀ s₀ μ := by
            unfold HubbardFerro.Excess.fermiLatKernel fermiRho
            have h0 : ∀ t : TorMom d.toNat,
                (UnitAddTorus.mFourier (0 : Fin d.toNat → ℤ) t : ℂ) *
                  ((fermiInd d n₀ s₀ μ t : ℝ) : ℂ) = ((fermiInd d n₀ s₀ μ t : ℝ) : ℂ) := fun t => by
              simp only [UnitAddTorus.mFourier_zero, ContinuousMap.coe_one, Pi.one_apply, one_mul]
            simp_rw [h0]
            have hint : Integrable (fun t : TorMom d.toNat => ((fermiInd d n₀ s₀ μ t : ℝ) : ℂ)) := by
              refine Integrable.of_bound
                (Complex.continuous_ofReal.measurable.comp hF_meas).aestronglyMeasurable 1
                (Filter.Eventually.of_forall fun t => ?_)
              unfold fermiInd; split_ifs <;> simp
            exact (Complex.reCLM.integral_comp_comm hint).symm
          have hYY_re : (∑ z : ↥Ωzi,
                HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - z.1) *
                  star (HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - z.1))).re =
              ∑ w ∈ Ωzi, ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - w)‖ ^ 2 := by
            rw [Complex.re_sum, Finset.univ_eq_attach, Finset.sum_attach Ωzi (fun w =>
              (HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - w) *
                star (HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - w))).re)]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
          rw [hKF0, hYY_re]
          let eqv : (Fin d.toNat → ℤ) ≃ (Fin d.toNat → ℤ) :=
            { toFun := fun w => zOf y.1 - w
              invFun := fun u => zOf y.1 - u
              left_inv := fun w => sub_sub_cancel _ _
              right_inv := fun u => sub_sub_cancel _ _ }
          have hp := eqv.hasSum_iff.mpr (hasSum_fermiLatKernel_sq_aux d n₀ s₀ μ)
          -- Decompose `tsum = ∑_{w ∈ Ωzi} + ∑'_{w ∉ Ωzi}`
          let f_w : (Fin d.toNat → ℤ) → ℝ := fun w =>
            ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - w)‖ ^ 2
          have hin_has : HasSum (fun w : Fin d.toNat → ℤ => if w ∈ Ωzi then f_w w else 0)
              (∑ w ∈ Ωzi, f_w w) := by
            have hsum_eq : (∑ w ∈ Ωzi, if w ∈ Ωzi then f_w w else 0) = ∑ w ∈ Ωzi, f_w w :=
              Finset.sum_congr rfl fun w hw => ite_eq_left hw
            rw [← hsum_eq]
            exact hasSum_sum_of_ne_finset_zero fun w hw => ite_eq_right hw
          have hdiff_has : HasSum (fun w : Fin d.toNat → ℤ =>
              f_w w - if w ∈ Ωzi then f_w w else 0)
              (fermiRho d n₀ s₀ μ - ∑ w ∈ Ωzi, f_w w) := hp.sub hin_has
          have hsdiff_has : HasSum (fun w : Fin d.toNat → ℤ =>
              if w ∈ (liftTorusBox d L center W') \ Ωzi then f_w w else 0)
              (∑ w ∈ (liftTorusBox d L center W') \ Ωzi, f_w w) := by
            have hsum_eq :
                (∑ w ∈ (liftTorusBox d L center W') \ Ωzi,
                  if w ∈ (liftTorusBox d L center W') \ Ωzi then f_w w else 0) =
                ∑ w ∈ (liftTorusBox d L center W') \ Ωzi, f_w w :=
              Finset.sum_congr rfl fun w hw => ite_eq_left hw
            rw [← hsum_eq]
            exact hasSum_sum_of_ne_finset_zero fun w hw => ite_eq_right hw
          have hout_sum : Summable (fun w : Fin d.toNat → ℤ =>
              if w ∉ liftTorusBox d L center W' then f_w w else 0) :=
            Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
              (fun w => by
                by_cases hc : w ∉ liftTorusBox d L center W'
                · rw [ite_eq_left hc]; exact le_rfl
                · rw [ite_eq_right hc]; exact sq_nonneg _) hp.summable
          have hpt_w : ∀ w : Fin d.toNat → ℤ,
              f_w w - (if w ∈ Ωzi then f_w w else 0) ≤
                (if w ∈ (liftTorusBox d L center W') \ Ωzi then f_w w else 0) +
                (if w ∉ liftTorusBox d L center W' then f_w w else 0) := fun w => by
            by_cases hwΩ : w ∈ Ωzi
            · rw [ite_eq_left hwΩ, sub_self]
              exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
            · rw [ite_eq_right hwΩ, sub_zero]
              by_cases hwW' : w ∈ liftTorusBox d L center W'
              · have hmem : w ∈ (liftTorusBox d L center W') \ Ωzi :=
                  Finset.mem_sdiff.mpr ⟨hwW', hwΩ⟩
                have hnot : ¬(w ∉ liftTorusBox d L center W') := not_not.mpr hwW'
                rw [ite_eq_left hmem, ite_eq_right hnot, add_zero]
              · have hnotm : w ∉ (liftTorusBox d L center W') \ Ωzi :=
                  fun h => hwW' (Finset.mem_sdiff.mp h).1
                rw [ite_eq_right hnotm, ite_eq_left hwW', zero_add]
          have htsum_le := Summable.tsum_le_tsum hpt_w hdiff_has.summable
            (hsdiff_has.summable.add hout_sum)
          rw [hdiff_has.tsum_eq, hsdiff_has.summable.tsum_add hout_sum,
            hsdiff_has.tsum_eq] at htsum_le
          exact htsum_le.trans (add_le_add le_rfl (htail_row y))
        · simp only [hyS, ↓reduceIte, sub_zero, Complex.zero_re]
          exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (mul_nonneg (by positivity)
              (mul_nonneg (by positivity) (tsum_nonneg fun _ => by split_ifs <;> positivity)))
      have hcol_w : ∀ w : Fin d.toNat → ℤ,
          ∑ y : ↥W_0, ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - w)‖ ^ 2 ≤
            fermiRho d n₀ s₀ μ := fun w => by
        have hinj_W0 : Set.InjOn (fun y : ↥W_0 => zOf y.1)
            (↑(Finset.univ : Finset ↥W_0) : Set ↥W_0) := by
          intro y₁ _ y₂ _ heq
          apply Subtype.ext
          exact hinj_Qi (hW'_sub_Qi (hsub y₁.2)) (hW'_sub_Qi (hsub y₂.2)) heq
        rw [← Finset.sum_image (f := fun z =>
          ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (z - w)‖ ^ 2) hinj_W0]
        let eqv : (Fin d.toNat → ℤ) ≃ (Fin d.toNat → ℤ) :=
          { toFun := fun z => z - w
            invFun := fun u => u + w
            left_inv := fun z => sub_add_cancel _ _
            right_inv := fun u => add_sub_cancel_right _ _ }
        have hp := eqv.hasSum_iff.mpr (hasSum_fermiLatKernel_sq_aux d n₀ s₀ μ)
        rw [← hp.tsum_eq]
        exact hp.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)
      calc ∑ y : ↥W_0, ((K_FS - Y_S * Y_Sᴴ).diag y).re
          ≤ ∑ y : ↥W_0,
              ((∑ w ∈ (liftTorusBox d L center W') \ Ωzi,
                ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - w)‖ ^ 2) +
              (R ^ d.toNat)⁻¹ * tailF) := Finset.sum_le_sum fun y _ => hdiag_diff y
        _ = (∑ w ∈ (liftTorusBox d L center W') \ Ωzi,
              ∑ y : ↥W_0, ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - w)‖ ^ 2) +
            (W_0.card : ℝ) * ((R ^ d.toNat)⁻¹ * tailF) := by
            rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_univ,
              Fintype.card_coe, nsmul_eq_mul]
        _ ≤ (((liftTorusBox d L center W') \ Ωzi).card : ℝ) * fermiRho d n₀ s₀ μ +
              (W_0.card : ℝ) * (R ^ d.toNat)⁻¹ * tailF := by
            refine add_le_add ?_ (by ring_nf; exact le_rfl)
            calc ∑ w ∈ (liftTorusBox d L center W') \ Ωzi,
                    ∑ y : ↥W_0, ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ (zOf y.1 - w)‖ ^ 2
                ≤ ∑ _w ∈ (liftTorusBox d L center W') \ Ωzi, fermiRho d n₀ s₀ μ :=
                  Finset.sum_le_sum fun w _ => hcol_w w
              _ = (((liftTorusBox d L center W') \ Ωzi).card : ℝ) * fermiRho d n₀ s₀ μ := by
                  rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ fermiRho d n₀ s₀ μ * locMag + (W_0.card : ℝ) * (R ^ d.toNat)⁻¹ * tailF := by
            have := mul_le_mul_of_nonneg_left hcard_out_W' hρF_nn
            linarith
    -- Now bound `matTraceNorm (K_FS - K_F)` and `matTraceNorm (K_F - K_0)`
    obtain ⟨hK0_psd, _, hK0_tr⟩ :=
      ballMat_posSemidef_and_le_one d L hκ hR hμ_pi x W_0 hℓ2L (Finset.Subset.refl _)
    obtain ⟨hKFK0_psd, hKF_tr, hstep_KF_K0_eq⟩ :=
      matTraceNorm_fermiScalarMat_sub_ballMat d L hn₀ hs₀ hκ hR hμ_pi x W_0
    have hKF_psd : K_F.PosSemidef := by
      have heq : K_F = K_0 + (K_F - K_0) := by abel
      rw [heq]; exact hK0_psd.add hKFK0_psd
    have hstep_KF_K0 : matTraceNorm (K_F - K_0) ≤
        (W_0.card : ℝ) * |fermiRho d n₀ s₀ μ - fermiDensity d μ| := by
      dsimp only [K_F, K_0, μ]
      rw [hstep_KF_K0_eq]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
    have hstep_KFS_KF : matTraceNorm (K_FS - K_F) ≤
        2 * Real.sqrt ((W_0.card : ℝ) * fermiRho d n₀ s₀ μ) *
          Real.sqrt (fermiRho d n₀ s₀ μ * locMag) + fermiRho d n₀ s₀ μ * locMag := by
      rw [← matTraceNorm_neg, neg_sub]
      have hrest := HubbardFerro.Holes.traceNorm_sub_restrict_le K_F hKF_psd S
      have hSc_card : (Sᶜ.card : ℝ) ≤ (((liftTorusBox d L center W') \ Ωzi).card : ℝ) := by
        exact_mod_cast Finset.card_le_card_of_injOn
          (fun y : ↥W_0 => zOf y.1)
          (fun y hy => by
            have hy_not : y.1 ∉ Ω := by
              simpa [S, Finset.mem_compl, Finset.mem_filter] using hy
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem zOf (hsub y.2), ?_⟩
            intro hz
            exact hy_not ((hzOf_mem_iff y.1 (hsub y.2)).mp hz))
          (fun y₁ _ y₂ _ heq =>
            Subtype.ext (hinj_Qi (hW'_sub_Qi (hsub y₁.2)) (hW'_sub_Qi (hsub y₂.2)) heq))
      have hSc_tr : ∑ y ∈ Sᶜ, (K_F y y).re ≤ fermiRho d n₀ s₀ μ * locMag := by
        have hd : ∀ y : ↥W_0, (K_F y y).re = fermiRho d n₀ s₀ μ := fun y => by
          simp only [K_F, fermiScalarMat, Matrix.of_apply, sub_self]
          unfold HubbardFerro.Excess.fermiLatKernel fermiRho
          have h0 : ∀ t : TorMom d.toNat,
              (UnitAddTorus.mFourier (0 : Fin d.toNat → ℤ) t : ℂ) *
                ((fermiInd d n₀ s₀ μ t : ℝ) : ℂ) = ((fermiInd d n₀ s₀ μ t : ℝ) : ℂ) := fun t => by
            simp only [UnitAddTorus.mFourier_zero, ContinuousMap.coe_one, Pi.one_apply, one_mul]
          have hz0 : (fun _ : Fin d.toNat => (0 : ℤ)) = (0 : Fin d.toNat → ℤ) := rfl
          rw [hz0]; simp_rw [h0]
          have hw_cont' : Continuous (multiW d n₀ s₀) := by
            unfold multiW scaleAvg
            refine continuous_finsetSum _ fun a _ => continuous_const.mul <|
              continuous_finsetSum _ fun i _ => continuous_const.mul <|
                continuous_finsetSum _ fun s _ => ?_
            exact ((((UnitAddTorus.mFourier (Pi.single a (s : ℤ))).continuous).sub
              continuous_const).norm.pow 2).div_const _
          have hF_meas' : Measurable (fermiInd d n₀ s₀ μ) := by
            unfold fermiInd
            exact Measurable.ite (isOpen_lt hw_cont' continuous_const).measurableSet
              measurable_const measurable_const
          have hint : Integrable (fun t : TorMom d.toNat => ((fermiInd d n₀ s₀ μ t : ℝ) : ℂ)) := by
            refine Integrable.of_bound
              (Complex.continuous_ofReal.measurable.comp hF_meas').aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun t => ?_)
            unfold fermiInd; split_ifs <;> simp
          exact (Complex.reCLM.integral_comp_comm hint).symm
        simp_rw [hd, Finset.sum_const, nsmul_eq_mul]
        calc (Sᶜ.card : ℝ) * fermiRho d n₀ s₀ μ
            ≤ (((liftTorusBox d L center W') \ Ωzi).card : ℝ) * fermiRho d n₀ s₀ μ :=
              mul_le_mul_of_nonneg_right hSc_card hρF_nn
          _ ≤ locMag * fermiRho d n₀ s₀ μ :=
              mul_le_mul_of_nonneg_right hcard_out_W' hρF_nn
          _ = fermiRho d n₀ s₀ μ * locMag := mul_comm _ _
      refine hrest.trans ?_
      dsimp only [K_F]
      rw [hKF_tr]
      refine add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSc_tr)
        (mul_nonneg zero_le_two (Real.sqrt_nonneg _))) hSc_tr
    have hstep_γS_K0 : matTraceNorm (γ₀S - K_0) ≤ B_core := by
      have hsplit : γ₀S - K_0 =
          ((γ₀S - Y_S * Y_Sᴴ) + (Y_S * Y_Sᴴ - K_FS)) + ((K_FS - K_F) + (K_F - K_0)) := by abel
      rw [hsplit]
      refine (HubbardFerro.Holes.matTraceNorm_add_le _ _).trans ?_
      refine (add_le_add (HubbardFerro.Holes.matTraceNorm_add_le _ _)
        (HubbardFerro.Holes.matTraceNorm_add_le _ _)).trans ?_
      dsimp only [B_core]
      linarith [hstep_γS_YY, hstep_YY_KFS, hstep_KFS_KF, hstep_KF_K0]
    -- Bound `∑ y ∈ Sᶜ, (γ₀ y y).re = trOut` and `γ₀.trace.re ≤ (W_0.card : ℝ) * fermiDensity d μ + B_core + trOut`
    have hγ₀_Sc : ∑ y ∈ Sᶜ, (γ₀ y y).re = trOut := by
      have hd : ∀ y : ↥W_0, (γ₀ y y).re =
          (LinearMap.trace ℂ (Fock (Site d.toNat L))
            (create y.1 * annihilate y.1 * ρ_hole)).re := fun y => by
        dsimp only [γ₀, γ, Matrix.of_apply]
        have hu1 : star (u ⟨y.1, hsub y.2⟩) * u ⟨y.1, hsub y.2⟩ = 1 := by
          rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            hu_norm _, one_pow, Complex.ofReal_one]
        rw [hu1, one_mul]
      simp_rw [hd]
      have hSc_eq : Sᶜ = Finset.univ.filter (fun y : ↥W_0 => y.1 ∉ Ω) := by
        ext y; simp [S]
      rw [hSc_eq, Finset.sum_filter, Finset.univ_eq_attach, Finset.sum_attach W_0 (fun z =>
        if z ∉ Ω then
          (LinearMap.trace ℂ (Fock (Site d.toNat L)) (create z * annihilate z * ρ_hole)).re
        else 0), ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext z; simp [Finset.mem_sdiff]
    have hγ₀_tr_le : γ₀.trace.re ≤ (W_0.card : ℝ) * fermiDensity d μ + B_core + trOut := by
      have htr_split : γ₀.trace.re = γ₀S.trace.re + ∑ y ∈ Sᶜ, (γ₀ y y).re := by
        rw [Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum]
        have h1 : (∑ y : ↥W_0, (γ₀S.diag y).re) = ∑ y ∈ S, (γ₀ y y).re := by
          have hS_eq : Finset.univ.filter (· ∈ S) = S := by ext; simp
          conv_rhs => rw [← hS_eq, Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => by
            simp only [Matrix.diag_apply, γ₀S, Matrix.of_apply, and_self]
            by_cases hy : y ∈ S <;> simp [hy]
        rw [h1]
        exact (Finset.sum_add_sum_compl S fun y => (γ₀ y y).re).symm
      have hγS_tr : γ₀S.trace.re ≤ K_0.trace.re + matTraceNorm (γ₀S - K_0) := by
        have hγ₀S_h : γ₀S.IsHermitian := by
          rw [← hP_Γ_P]
          exact (hΓ_adm.1.mul_mul_conjTranspose_same P_S).isHermitian
        have hdiff_tr : (γ₀S - K_0).trace.re ≤ matTraceNorm (γ₀S - K_0) := by
          have h1 := abs_re_trace_proj_mul_le_matTraceNorm
            (Q := (1 : Matrix ↥W_0 ↥W_0 ℂ)) (H := γ₀S - K_0)
            Matrix.conjTranspose_one (one_mul 1) (hγ₀S_h.sub hK0_psd.isHermitian)
          rw [Matrix.one_mul] at h1
          exact (le_abs_self _).trans h1
        rw [Matrix.trace_sub, Complex.sub_re] at hdiff_tr
        linarith
      rw [htr_split, hγ₀_Sc]
      dsimp only [K_0, μ] at hK0_tr ⊢
      linarith [hγS_tr, hK0_tr, hstep_γS_K0]
    have hstep_γ_γS : matTraceNorm (γ₀ - γ₀S) ≤
        2 * Real.sqrt ((W_0.card : ℝ) * fermiDensity d μ + B_core + trOut) *
          Real.sqrt trOut + trOut := by
      refine hsec42_2.trans ?_
      rw [hγ₀_Sc]
      exact add_le_add
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγ₀_tr_le) zero_le_two)
          (Real.sqrt_nonneg _)) le_rfl
    have hsplit_all : γ₀ - K_0 = (γ₀ - γ₀S) + (γ₀S - K_0) := by abel
    rw [hsplit_all]
    linarith [HubbardFerro.Holes.matTraceNorm_add_le (γ₀ - γ₀S) (γ₀S - K_0),
      hstep_γ_γS, hstep_γS_K0]

/-- **Step 3 Part A (single-window 1-RDM trace-norm and idempotency bounds on `W_0`):**
For any plateau center `x ∈ Ω` (`η ≡ 1` on `W_{2 ℓ' + 4}(x)`), constructs unit gauge phases
`u : ↥W' → ℂ` on `W' = windowBox d L R ℓ' x` and bounds both `Tr_{W_0}(γ - γ^2)` and
`matTraceNorm (γ₀ - ballMat)` on `W_0 = typicalWindowBox d L R (ℓ + 2) x`. -/
lemma step3_single_window_bounds (d : Dim) (L : ℕ) [NeZero L]
    {n₀ s₀ : ℕ} (hn₀ : 1 ≤ n₀) (hs₀ : 1 ≤ s₀)
    {R ℓ ℓ' : ℝ} (hR1 : 1 ≤ R) (hℓ : 0 < ℓ)
    (hℓ'_ge : 4 * (ℓ + 3) ≤ ℓ') (hL_big : (2 * ℓ' + 4) * R < (L : ℝ) / 2)
    (hμ_pi : kappaConst d * R ^ (-2 : ℤ) ≤ Real.pi ^ 2 / 4)
    (center : Site d.toNat L) (side : ℝ) (hside : 0 < side ∧ side < (L : ℝ) / 2)
    (η : Site d.toNat L → ℝ) (hη_01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1)
    (hη_supp : ∀ y, η y ≠ 0 → y ∈ windowBox d L R (side / R) center)
    (Ω : Finset (Site d.toNat L))
    (χ_tor : Site d.toNat L → Fin 2 → ℂ)
    (hχ_unit : ∀ y, ∑ a : Fin 2, ‖χ_tor y a‖ ^ 2 = 1)
    (Γ : Matrix (↥(liftTorusBox d L center (Ω ∩ windowBox d L R (side / R) center)) × Fin 2)
      (↥(liftTorusBox d L center (Ω ∩ windowBox d L R (side / R) center)) × Fin 2) ℂ)
    (hΓ_adm : IsAdmissibleGamma
      (liftTorusBox d L center (Ω ∩ windowBox d L R (side / R) center))
      (fun z => χ_tor (fun j => center j + (z j : ZMod L))) Γ)
    (ρ_hole : Module.End ℂ (Fock (Site d.toNat L)))
    (hρ_pos : ρ_hole.IsPositive) (hρ_tr : LinearMap.trace ℂ _ ρ_hole = 1)
    (hΓ_def : ∀ p q :
      ↥(liftTorusBox d L center (Ω ∩ windowBox d L R (side / R) center)) × Fin 2,
      let xp : Site d.toNat L := fun j => center j + (p.1.1 j : ZMod L)
      let xq : Site d.toNat L := fun j => center j + (q.1.1 j : ZMod L)
      Γ p q =
        (η xp : ℂ) * χ_tor xp p.2 *
          LinearMap.trace ℂ (Fock (Site d.toNat L)) (create xq * annihilate xp * ρ_hole) *
          (η xq : ℂ) * conj (χ_tor xq q.2))
    (x : Site d.toNat L) (hxΩ : x ∈ Ω)
    (hplat : ∀ y ∈ windowBox d L R (2 * ℓ' + 4) x, η y = 1) :
    let μ := kappaConst d * R ^ (-2 : ℤ)
    let Qi := windowBox d L R (side / R) center
    let Ωzi := liftTorusBox d L center (Ω ∩ Qi)
    let χ := fun z : Fin d.toNat → ℤ => χ_tor (fun j => center j + (z j : ZMod L))
    let W_0 := typicalWindowBox d L R (ℓ + 2) x
    let W' := windowBox d L R ℓ' x
    let zOf := fun y : Site d.toNat L => fun j : Fin d.toNat => torusCoord (y j - center j)
    let trOut := ∑ y ∈ W_0 \ Ω,
      (LinearMap.trace ℂ (Fock (Site d.toNat L)) (create y * annihilate y * ρ_hole)).re
    let locImp := ∑ z : ↥Ωzi,
      if (fun j => center j + (z.1 j : ZMod L)) ∈ W_0 then
        ∑ a : Fin 2, ((Γ - Γ * Γ) (z, a) (z, a)).re
      else 0
    let locHS := ∑ z : ↥Ωzi,
      if (fun j => center j + (z.1 j : ZMod L)) ∈ W_0 then
        ∑ a : Fin 2, ∑ q : ↥Ωzi × Fin 2,
          ‖(Γ - fermiMat d n₀ s₀ μ Ωzi * projMat Ωzi χ) (z, a) q‖ ^ 2
      else 0
    let locMag := ∑ y ∈ W', ∑ a : Fin 3,
      (magField Ωzi χ (zOf y) a - magField Ωzi χ (zOf x) a) ^ 2
    let tailF := R ^ d.toNat * ∑' w : Fin d.toNat → ℤ,
      if (ℓ' * R / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((w j : ℤ) : ℝ) ^ 2 then
        ‖HubbardFerro.Excess.fermiLatKernel d n₀ s₀ μ w‖ ^ 2
      else 0
    let errY := 2 * locHS + 4 * fermiRho d n₀ s₀ μ * locMag +
      8 * (W_0.card : ℝ) * (R ^ d.toNat)⁻¹ * tailF
    let B_core := locImp +
      (2 * Real.sqrt ((W_0.card : ℝ) * fermiRho d n₀ s₀ μ) + Real.sqrt errY) * Real.sqrt errY +
      (fermiRho d n₀ s₀ μ * locMag + (W_0.card : ℝ) * (R ^ d.toNat)⁻¹ * tailF) +
      (2 * Real.sqrt ((W_0.card : ℝ) * fermiRho d n₀ s₀ μ) *
        Real.sqrt (fermiRho d n₀ s₀ μ * locMag) + fermiRho d n₀ s₀ μ * locMag) +
      (W_0.card : ℝ) * |fermiRho d n₀ s₀ μ - fermiDensity d μ|
    ∃ (hsub : W_0 ⊆ W') (u : ↥W' → ℂ),
      (∀ y : ↥W', ‖u y‖ = 1) ∧
      let γ : Matrix ↥W' ↥W' ℂ := Matrix.of fun y₁ y₂ =>
        star (u y₁) * u y₂ *
          LinearMap.trace ℂ (Fock (Site d.toNat L)) (create y₂.1 * annihilate y₁.1 * ρ_hole)
      let γ₀ : Matrix ↥W_0 ↥W_0 ℂ := Matrix.of fun y₁ y₂ =>
        γ ⟨y₁.1, hsub y₁.2⟩ ⟨y₂.1, hsub y₂.2⟩
      γ.PosSemidef ∧ (1 - γ).PosSemidef ∧
      (∑ y : ↥W_0, ((γ - γ * γ) ⟨y.1, hsub y.2⟩ ⟨y.1, hsub y.2⟩).re ≤
        trOut + locImp + 2 * locHS + 2 * (W_0.card : ℝ) * (R ^ d.toNat)⁻¹ * tailF) ∧
      (matTraceNorm (γ₀ - ballMat d L R (kappaConst d) x W_0) ≤
        B_core + 2 * Real.sqrt ((W_0.card : ℝ) * fermiDensity d μ + B_core + trOut) *
          Real.sqrt trOut + trOut) :=
  step3_single_window_bounds_core d L hn₀ hs₀ hR1 hℓ hℓ'_ge hL_big hμ_pi center side hside
    η hη_01 hη_supp Ω (liftTorusBox d L center (Ω ∩ windowBox d L R (side / R) center)) rfl
    χ_tor hχ_unit Γ hΓ_adm ρ_hole hρ_pos hρ_tr hΓ_def x hxΩ hplat


end HubbardSurface.Sec7
