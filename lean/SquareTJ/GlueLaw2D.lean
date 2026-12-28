-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GlueHelpers2D
public import SquareTJ.Prop61FrameDefs
import all SquareTJ.GlueHelpers2D
import Mathlib

/-!
# Physical 2D Gluing Law at the Balanced Torus Scale (`SquareTJ.GlueLaw2D`)

Proves the gluing comparison at the balanced torus scale from `Theorem_3_1_Physical α`,
`Prop_6_1_Dyadic α c₀` (or the stronger `Prop_6_1_General α c₀`) and `Absorb.torus_cube_budgets .d2`,
with the helpers of `SquareTJ.GlueHelpers2D`. The statement `Gluing2DEstimate2D` is not proved here
and is not used.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.GlueLaw2D

open Filter Topology MeasureTheory
open WeakExchange WeakExchange.Absorb WeakExchange.Outside CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D
open SquareTJ.ReductionStep1_2D SquareTJ.ReductionLaw2D
open SquareTJ.GlueRef2D SquareTJ.GlueCov2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

section GluingOfCubeBudgets

private lemma vol_nonneg_2d {L : ℕ} [NeZero L] {R : ℝ} (hR : 0 ≤ R) (Y : Region .d2 L) :
    0 ≤ vol .d2 R Y :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg hR _)

private lemma rho_mul_vol_nonneg_2d {L : ℕ} [NeZero L] {R : ℝ} (hR : 0 ≤ R) (Y : Region .d2 L) :
    0 ≤ rhoStarConst .d2 * vol .d2 R Y :=
  mul_nonneg (Sec1.rhoStarConst_pos .d2).le (vol_nonneg_2d hR Y)

set_option maxHeartbeats 800000 in
/-- **Complete 2D Gluing Theorem at the Balanced Torus Scale, dyadic periods
(`gluing_at_balanced_scale_2d_of_dyadic`)**:
discharges the entire 2D gluing comparison directly from ONLY:
* `Statements2D.Theorem_3_1_Coeff α a₃₁` with any `a₃₁ > 0`,
* `Prop61Frame.Prop_6_1_Dyadic α c₀` (Proposition 6.1 for `CorrectPeriod R ρ q` only), and
* `WeakExchange.Absorb.torus_cube_budgets .d2` (`s n`, `hbud`). -/
theorem gluing_at_balanced_scale_2d_of_dyadic_coeff {α a₃₁ c₀ : ℝ}
    (hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1 / 100) (hα : alphaMin2D ≤ α) (hα_lt : α < alphaMax2D)
    (ha₃₁ : 0 < a₃₁) (h31 : Theorem_3_1_Coeff α a₃₁)
    (h61 : Prop61Frame.Prop_6_1_Dyadic α c₀)
    {H_T cT b₀ cp : ℝ} (_hHT : 0 < H_T) (hcT : 0 < cT) (_hb₀ : 0 < b₀) (_hb₈ : b₀ ≤ 1 / 8)
    {s : ℕ → ℝ → ℕ}
    (hs : ∀ n : ℕ, 1 ≤ n →
      Balanced.SlowScale n (s n) ∧ Tendsto (s n) atTop atTop ∧
      Tendsto (fun R : ℝ => ((2 ^ n * s n R : ℕ) : ℝ) / R) atTop (𝓝 0) ∧
      (∀ R, ∃ m : ℕ, s n R = 2 ^ m) ∧
      Tendsto (fun R : ℝ => R ^ 2 * Balanced.balancedMu .d2 R n (s n R)) atTop (𝓝 (kappaConst .d2)) ∧
      Tendsto (fun R : ℝ => R ^ Dim.d2.toNat * fermiRho .d2 n (s n R) (Balanced.balancedMu .d2 R n (s n R)))
        atTop (𝓝 (rhoStarConst .d2)))
    (hbud : ∀ b : ℝ, 0 < b → b ≤ b₀ → ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ η w : ℝ, 0 < η → η ≤ η₀ → 1 ≤ w →
      ∃ c_cell S_bud : ℝ, 0 < c_cell ∧ 1 ≤ S_bud ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ᶠ R : ℝ in atTop, ∀ (μ : ℝ) (W : Window), W.n = n → W.s = s n R →
        1 - thetaVal .d2 ≤ W.α → balanced .d2 R μ W.n W.s →
      ∀ q : ℕ, 0 < q → S_bud ≤ (q : ℝ) / R → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (K : Cells .d2 L R w) (D : Grid .d2 L q),
        K.offset = 0 → ∀ (C : ℝ), (3 : ℝ) ^ Dim.d2.toNat * H_T ≤ C →
        ∀ (ι : Type), CubeBudget D W (fun _ : ι => K) μ η C b cT cp c_cell ε
          (fun p => Period.budget p K W μ η H_T c_cell q)) :
    ∃ H B C_nb : ℝ, 1 ≤ H ∧ 0 ≤ B ∧ 0 ≤ C_nb ∧
      ∀ C₂ : ℝ, H ≤ C₂ → ∃ a : ℝ, 1 ≤ a ∧
        ∀ b : ℝ, 0 < b → b ≤ b₀ → b < 1 / 8 → ∀ w : ℝ, a ≤ w →
        ∃ ρ η₀ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 < η₀ ∧
        ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ c : ℝ, 1000 * w ≤ c ∧
        ∃ n_glue : ℕ, 1 ≤ n_glue ∧ c ≤ (n_glue : ℝ) ∧
        ∀ M : ℕ, 20 ≤ M → ∀ S : ℝ, c ≤ S →
        ∀ n : ℕ, n_glue ≤ n →
        ∀ ε_τ : ℝ, 0 < ε_τ → ∃ τ_glue : ℝ, 0 < τ_glue ∧ τ_glue ≤ ε_τ ∧
        ∀ τ : ℝ, 0 < τ → τ ≤ τ_glue →
        ∀ᶠ R : ℝ in atTop,
          let l := smallCellSide2D R;
          let l₁ := largeCellSide2D R c₀ w;
          ∀ {J m : ℝ}, 0 < J → R = polaronR .d2 (4 / J) →
            Supports (energy .d2 J) (cutoff .d2 J (8 * b)) m →
          ∀ (q : ℕ) (hq : 2 ≤ q), CorrectPeriod R ρ q → (q : ℝ) / R ∈ Set.Icc c S →
            NoReadGeometry2D R w q l l₁ →
          ∀ (W : Window), W.n = n → W.s = s n R → W.α = α → W.δ = 1 / 16 →
          ∀ ξ : ℝ, 0 < ξ →
          ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
          ∀ (D : Grid .d2 L q) (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
          ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
          ∀ h ≤ torusSites .d2 L, ∀ (u : Sites .d2 L → Kind) (g : Wave .d2 L),
            sector .d2 L h g → D.allowed J b M u g → nsq g = 1 →
          ∀ r : ℕ, 10 ≤ r → r + 10 ≤ M →
            let O_r := Absorb.outerRegion .d2 L q u r;
            let QO := surfaceCubes .d2 q O_r;
            let B_r := Absorb.collarBoundary .d2 q O_r;
            let s₁ := (q : ℝ) / R;
            let Z := Outside.nonVoidZone .d2 L q u;
            let β := betaNoRead2D p l q K τ η Z g;
            let V_empty := vEmptyNoRead2D p l q K τ η Z g;
            let γ₂ := fun z => β z + max 0 (Absorb.cubeKinetic .d2 R q g z - C₂ * s₁ ^ 2) +
              D_pos_phys p₁ l₁ q W R g z;
            let p_site := pressure (energy .d2 J) (cutoff .d2 J (8 * b)) m;
            let π_I := Exterior.law hq p l O_r;
            ∃ Φ : Wave .d2 L, nsq Φ = 1 ∧
              nuEmpty2D p l q K τ η Φ ≤ 16 * b ∧
              c * nuBad2D p l q K τ η Φ ≤ 1 / (2 * w) ∧
              c * nuD2D p₁ l₁ q W R Φ ≤ 1 / (2 * w) ∧
              (∑ Q ∈ QO, V_empty Q ≤
                B * b * s₁ ^ 2 * (B_r.card : ℝ) + C_nb * ∑ Q ∈ B_r, min (γ₂ Q) (s₁ ^ 2)) ∧
              (-(R ^ 2 * R ^ Dim.d2.toNat * p_site) * vol .d2 R O_r -
                ξ * vol .d2 R (Finset.univ : Region .d2 L) -
                (a / w + a * nuEmpty2D p l q K τ η Φ + c * nuBad2D p l q K τ η Φ +
                  c * nuD2D p₁ l₁ q W R Φ) * s₁ * (QO.card : ℝ) -
                (a / s₁) * (∑ Q ∈ QO, V_empty Q) -
                (c / s₁) * (∑ Q ∈ QO, min (γ₂ Q) (s₁ ^ 2)) ≤
                π_I.mean (fun I => localGrand .d2 R (R ^ 2 * m) I g)) := by
  have hα_th : 1 - thetaVal .d2 ≤ α := by
    have : (0.466 : ℝ) ≤ α := hα; norm_num [thetaVal]; linarith
  have hα_pos : 0 < α := by have : (0.466 : ℝ) ≤ α := hα; linarith
  have hα1 : α ≤ 1 := by
    have : α < 0.875 / 1.875 := by simpa [alphaMax2D, HubbardPlane.alpha2] using hα_lt
    linarith
  obtain ⟨C_31, hC31, h31_all⟩ := h31
  obtain ⟨C₂_floor, hC₂f, h61_all⟩ := h61
  obtain ⟨B_e, C_nb_e, hBe, hCnbe, hempty⟩ := GlueRef2D.empty_sum_bound_2d
  let H : ℝ := max C₂_floor ((3 : ℝ) ^ Dim.d2.toNat * H_T)
  have hH1 : 1 ≤ H := hC₂f.trans (le_max_left _ _)
  refine ⟨H, B_e, C_nb_e, hH1, hBe.le, hCnbe.le, ?_⟩
  intro C₂ hC₂
  have hC₂_61 : C₂_floor ≤ C₂ := (le_max_left _ _).trans hC₂
  have hC₂_HT : (3 : ℝ) ^ Dim.d2.toNat * H_T ≤ C₂ := (le_max_right _ _).trans hC₂
  obtain ⟨a, ha1, h61_w⟩ := h61_all C₂ hC₂_61
  refine ⟨a, ha1, ?_⟩
  intro b hb hb_b₀ hb8 w hw
  have hw1 : 1 ≤ w := ha1.trans hw
  have hw0 : 0 < w := zero_lt_one.trans_le hw1
  obtain ⟨ρ_61, η_61, hρ61, hρ61_half, hη61, h61_η⟩ := h61_w w hw
  obtain ⟨η_bud, hηbud, hbud_η⟩ := hbud b hb hb_b₀
  let η₀ : ℝ := min (min η_61 η_bud) (min (b / 2) (rhoStarConst .d2 * b / 64))
  have hρ_pos : 0 < rhoStarConst .d2 := Sec1.rhoStarConst_pos .d2
  have hη₀_pos : 0 < η₀ := by
    dsimp only [η₀]
    exact lt_min (lt_min hη61 hηbud) (lt_min (by positivity) (by positivity))
  refine ⟨ρ_61, η₀, hρ61, hρ61_half, hη₀_pos, ?_⟩
  intro η hη hη_le
  have hη_61 : η ≤ η_61 := hη_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη_bud : η ≤ η_bud := hη_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h2η_b : 2 * η ≤ b := by
    have := hη_le.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hη_emp : 128 * η / rhoStarConst .d2 ≤ 2 * b := by
    have h1 : η ≤ rhoStarConst .d2 * b / 64 := hη_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [div_le_iff₀ hρ_pos]; linarith
  obtain ⟨Cw_61, δμ_61, hCw61_w, hδμ61, h61_n⟩ := h61_η η hη hη_61
  obtain ⟨c_cell, S_bud, hc_cell, hS_bud, hbud_n⟩ := hbud_η η w hη hη_bud hw1
  -- Choose `c` large enough for `Cw_61`, `S_bud`, `1000 * w`, AND killing the Step-4 `352 / s₁²` term!
  let c : ℝ := max (max Cw_61 S_bud) (max (1000 * w) (441 * 352 * 16 * rhoStarConst .d2 * w))
  have hc_Cw61 : Cw_61 ≤ c := (le_max_left _ _).trans (le_max_left _ _)
  have hc_Sbud : S_bud ≤ c := (le_max_right _ _).trans (le_max_left _ _)
  have hc_1000 : 1000 * w ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hc_D352 : 441 * 352 * 16 * rhoStarConst .d2 * w ≤ c :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hc_pos : 0 < c := by linarith
  clear_value c
  -- Target error budget `η_err` small enough for BOTH `nuBad2D` AND `nuD2D`!
  let B_bad_target : ℝ := min (1 / (2 * w * c)) (2 * b * rhoStarConst .d2)
  have hB_bad_pos : 0 < B_bad_target := lt_min (by positivity) (by positivity)
  have hB_bad_le1 : B_bad_target ≤ 1 / (2 * w * c) := min_le_left _ _
  have hB_bad_le2 : B_bad_target ≤ 2 * b * rhoStarConst .d2 := min_le_right _ _
  clear_value B_bad_target
  let B_D_target : ℝ := 1 / (2 * w * c)
  have hB_D_pos : 0 < B_D_target := by positivity
  have hB_D_eq : B_D_target = 1 / (2 * w * c) := rfl
  clear_value B_D_target
  -- Unified small-error target `err_unit` such that:
  --   `10 * err_unit / (cT * c_cell) ≤ B_bad_target / 2`  and  `441 * 10 * err_unit ≤ B_D_target / 2`
  let err_unit : ℝ := min (B_bad_target * (cT * c_cell) / 20) (B_D_target / 8820)
  have herr_unit_pos : 0 < err_unit := lt_min (by positivity) (by positivity)
  have herr_bad : err_unit ≤ B_bad_target * (cT * c_cell) / 20 := min_le_left _ _
  have herr_D : err_unit ≤ B_D_target / 8820 := min_le_right _ _
  clear_value err_unit
  -- Choose `δ_31 ∈ (0, 1/4]` for BOTH `χ = 1` (`nuBad2D`) and `χ_rem` (`nuD2D` Step 4)!
  let C_kin := C_kin_ref
  have hCkin_pos : 0 < C_kin := C_kin_ref_pos
  let δ_31 : ℝ := min (1 / 4) (min (err_unit / (2 * C_31 * (C_kin + 2 * rhoStarConst .d2 + 1)))
    (err_unit / (2 * (C_31 + 1) * (C_kin + 2 * rhoStarConst .d2 + 1))))
  have hδ31_pos : 0 < δ_31 := by
    dsimp only [δ_31]
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ31_le : δ_31 ≤ 1 / 4 := min_le_left _ _
  have hδ31_err : δ_31 ≤ err_unit / (2 * C_31 * (C_kin + 2 * rhoStarConst .d2 + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  clear_value δ_31
  -- Choose `δ' ∈ (0, 1/2]` for truncation Young inequality!
  let δ' : ℝ := min (1 / 2) (err_unit / C_kin)
  have hδ'_pos : 0 < δ' := lt_min (by norm_num) (by positivity)
  have hδ'_le : δ' ≤ 1 / 2 := min_le_left _ _
  have hδ'_err : δ' ≤ err_unit / C_kin := min_le_right _ _
  clear_value δ'
  -- Choose `n_glue` so `1 ≤ n_glue`, `c ≤ n_glue`, AND `1 ≤ δ_31 ^ 3 * n_glue`!
  let n_glue : ℕ := max 1 (max ⌈c⌉₊ ⌈(δ_31 ^ 3)⁻¹⌉₊)
  have hn_glue1 : 1 ≤ n_glue := le_max_left _ _
  have hc_nglue : c ≤ (n_glue : ℝ) :=
    (Nat.le_ceil c).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
  have hδ31_nglue : 1 ≤ δ_31 ^ 3 * (n_glue : ℝ) := by
    have h1 : (δ_31 ^ 3)⁻¹ ≤ (n_glue : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hδ31_pos.le 3)
    rwa [mul_inv_cancel₀ (pow_ne_zero 3 hδ31_pos.ne')] at h2
  clear_value n_glue
  refine ⟨c, hc_1000, n_glue, hn_glue1, hc_nglue, ?_⟩
  intro M hM S hS n hn ε_τ hε_τ
  -- Choose `τ_glue` small enough for `step1ExConst2D * τ ≤ min (1 / 4) err_unit`!
  let τ_glue : ℝ := min ε_τ (min (1 / (4 * step1ExConst2D)) (err_unit / (4 * step1ExConst2D)))
  have hτg_pos : 0 < τ_glue := by
    have := step1ExConst2D_pos
    exact lt_min hε_τ (lt_min (by positivity) (by positivity))
  have hτg_le_ε : τ_glue ≤ ε_τ := min_le_left _ _
  have hτg_le_14 : τ_glue ≤ 1 / (4 * step1ExConst2D) := (min_le_right _ _).trans (min_le_left _ _)
  have hτg_le_err : τ_glue ≤ err_unit / (4 * step1ExConst2D) := (min_le_right _ _).trans (min_le_right _ _)
  clear_value τ_glue
  refine ⟨τ_glue, hτg_pos, hτg_le_ε, ?_⟩
  intro τ hτ hτ_le
  have hτ_step1_4 : step1ExConst2D * τ ≤ 1 / 4 := by
    have h1 : τ ≤ 1 / (4 * step1ExConst2D) := hτ_le.trans hτg_le_14
    have h2 := mul_le_mul_of_nonneg_left h1 step1ExConst2D_pos.le
    have h3 : step1ExConst2D * (1 / (4 * step1ExConst2D)) = 1 / 4 := by
      field_simp [step1ExConst2D_pos.ne']
    linarith only [h2, h3]
  have hτ_err : step1ExConst2D * τ ≤ err_unit / 4 := by
    have h1 : τ ≤ err_unit / (4 * step1ExConst2D) := hτ_le.trans hτg_le_err
    have h2 := mul_le_mul_of_nonneg_left h1 step1ExConst2D_pos.le
    have h3 : step1ExConst2D * (err_unit / (4 * step1ExConst2D)) = err_unit / 4 := by
      field_simp [step1ExConst2D_pos.ne']
    linarith only [h2, h3]
  -- Instantiate `h31_all` at `c₁ = 1 / 10`, `C_lip = 16`, `δ = δ_31` (covers BOTH `χ = 1` and `partStep4Chi`!)
  obtain ⟨b₀_31, _, h31_b⟩ := h31_all (1 / 10) (by norm_num) 16 (by norm_num) δ_31 hδ31_pos hδ31_le
  have h31_ev := h31_b b₀_31 le_rfl
  -- Instantiate `h61_n` at `n`, `τ`, `S`
  have hn_Cw61 : Cw_61 ≤ (n : ℝ) := hc_Cw61.trans (hc_nglue.trans (Nat.cast_le.mpr hn))
  have hS_Cw61 : Cw_61 ≤ S := hc_Cw61.trans hS
  have h61_ev := h61_n n hn_Cw61 τ hτ S hS_Cw61
  -- Instantiate `hbud_n` at `n`
  have hn1 : 1 ≤ n := hn_glue1.trans hn
  have hbud_ev := hbud_n n hn1
  obtain ⟨hslow, hs_top, hstop_zero, _, hbalMu_lim, _⟩ := hs n hn1
  have heq31_s : Eq31Scales (1 / 10) n (s n) :=
    eq31Scales_of_slowScale (by norm_num) hslow hs_top hstop_zero
  -- Target slope tolerance `δ_m` for BOTH `|R² m - κ| ≤ δμ_61` AND `|R² m - R² μ| * ρ_* ≤ err_unit`!
  let δ_m : ℝ := min (min δμ_61 1) (err_unit / (2 * rhoStarConst .d2))
  have hδm_pos : 0 < δ_m := lt_min (lt_min hδμ61 zero_lt_one) (by positivity)
  have hδm_61 : δ_m ≤ δμ_61 := (min_le_left _ _).trans (min_le_left _ _)
  have hδm_1 : δ_m ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδm_err : δ_m ≤ err_unit / (2 * rhoStarConst .d2) := min_le_right _ _
  clear_value δ_m
  have hslope_ev := rescaled_slope_near_kappa hb hb8 hδm_pos
  have hpress_ev := pressure_rescaled_small hb hb8 (show 0 < 1 / (2 * w ^ 2) by positivity)
  have hbalMu_ev : ∀ᶠ R : ℝ in atTop, |R ^ 2 * Balanced.balancedMu .d2 R n (s n R) - kappaConst .d2| ≤ δ_m := by
    have hmem : Metric.closedBall (kappaConst .d2) δ_m ∈ 𝓝 (kappaConst .d2) :=
      Metric.closedBall_mem_nhds _ hδm_pos
    filter_upwards [hbalMu_lim.eventually hmem] with R hR
    simpa [Metric.mem_closedBall, Real.dist_eq] using hR
  -- Eventual large-`R` bounds for `smallCellSide2D R` and `largeCellSide2D R c₀ w`
  have hsides_ev := cellSides_rpow_eventually hc₀ hw0
  -- Eventual smallness of `1 / l`, `l / q`, `l₁ / q`, `(l / W.s)²`, `(l₁ / W.s)²`, `(l / R)²`, `(l₁ / R)²`
  have hloss_R_ev : ∀ᶠ R : ℝ in atTop,
      let l := smallCellSide2D R;
      let l₁ := largeCellSide2D R c₀ w;
      let μ := Balanced.balancedMu .d2 R n (s n R);
      let lc := (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * C_kin;
      let lc₁ := (partLossConst / τ ^ 2) * ((l₁ : ℝ) / R) ^ 2 * C_kin;
      (8 * (1 + 1 / δ') * (R / (s n R : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) * lc ≤ err_unit ∧
      (8 * (1 + 1 / δ') * (R / (s n R : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) * lc₁ ≤ err_unit ∧
      (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) * lc ≤ B_bad_target / 2 ∧
      step1ExConst2D * (1 / (l : ℝ) + (l : ℝ) / (c * R)) ≤ min (1 / 4) (err_unit / 4) ∧
      step1ExConst2D * (1 / (l₁ : ℝ) + (l₁ : ℝ) / (c * R)) ≤ min (1 / 4) (err_unit / 4) ∧
      ((2 ^ n * s n R : ℕ) : ℝ) ≤ c * R ∧
      1 ≤ s n R ∧ 1 ≤ w * R := by
    let M_loss : ℝ := (8 * (1 + 1 / δ') + (kappaConst .d2 + 2)) * (partLossConst / τ ^ 2) * C_kin
    have hM_loss : 0 < M_loss := by
      have := Sec1.kappaConst_pos .d2; have := partLossConst_pos; positivity
    let M_bad : ℝ := (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
      (partLossConst / τ ^ 2) * C_kin
    have hM_bad : 0 < M_bad := by
      have := Outside.one_le_cellBadConst .d2 hw0.le (by positivity : 0 < 2 * η); have := partLossConst_pos; positivity
    let t_s1 : ℝ := min (1 / 4) (err_unit / 4)
    have ht_s1 : 0 < t_s1 := lt_min (by norm_num) (by positivity)
    let R_cut : ℝ := max (max 2 (1 / w))
      (max ((M_loss / err_unit + 1) ^ 10)
        (max ((2 * M_bad / B_bad_target + 1) ^ 10)
          ((2 * step1ExConst2D / t_s1 + 2 * step1ExConst2D / (c * t_s1) + 1) ^ 10)))
    filter_upwards [heq31_s.lower_upper, hsides_ev, hbalMu_ev,
      hstop_zero.eventually (gt_mem_nhds hc_pos), hs_top.eventually_ge_atTop 1,
      eventually_ge_atTop R_cut]
      with R hs_lu hsidesR hμ_near hstop_c hs1 hR_cut
    obtain ⟨hl_lo, hl_hi, hl1_lo, hl1_hi⟩ := hsidesR
    have hl1_lu : R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ (largeCellSide2D R c₀ w : ℝ) ∧
        (largeCellSide2D R c₀ w : ℝ) ≤ R ^ ((1 : ℝ) - 1 / 10) := ⟨hl1_lo, hl1_hi⟩
    have hR2 : 2 ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR_cut)
    have hR1 : 1 ≤ R := by linarith only [hR2]
    have hR0 : 0 < R := by linarith only [hR1]
    have h1wR : 1 ≤ w * R := by
      have h1 : 1 / w ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR_cut)
      have := mul_le_mul_of_nonneg_left h1 hw0.le
      rwa [mul_one_div_cancel hw0.ne'] at this
    have hs_pos : (0 : ℝ) < (s n R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hR10_ge : ∀ K : ℝ, 0 ≤ K → K ^ 10 ≤ R → K ≤ R ^ ((1 : ℝ) / 10) := fun K hK hKR => by
      have := Real.rpow_le_rpow (by positivity) hKR (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK] at this
      simpa [show (10 : ℝ) * (1 / 10) = 1 by norm_num] using this
    have hR10_pos : 0 < R ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos hR0 _
    -- Common decay bound for any `l' ∈ [R^{13/30}, R^{9/10}]`
    have hdecay : ∀ l' : ℕ, R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ (l' : ℝ) → (l' : ℝ) ≤ R ^ ((1 : ℝ) - 1 / 10) →
        ((l' : ℝ) / (s n R : ℝ)) ^ 2 ≤ (R ^ ((1 : ℝ) / 10))⁻¹ ∧
        ((l' : ℝ) / R) ^ 2 ≤ (R ^ ((1 : ℝ) / 10))⁻¹ ∧
        1 / (l' : ℝ) ≤ (R ^ ((1 : ℝ) / 10))⁻¹ ∧
        (l' : ℝ) / (c * R) ≤ (c * R ^ ((1 : ℝ) / 10))⁻¹ := by
      intro l' hlo' hhi'
      have hl'_pos : (0 : ℝ) < l' := lt_of_lt_of_le (Real.rpow_pos_of_pos hR0 _) hlo'
      have h1 : (l' : ℝ) / (s n R : ℝ) ≤ R ^ (-(1 : ℝ) / 20) := by
        rw [div_le_iff₀ hs_pos]
        have hs_lo : R ^ ((19 : ℝ) / 20) ≤ (s n R : ℝ) := by
          have := hs_lu.1
          rwa [show (1 : ℝ) - 1 / 10 / 2 = 19 / 20 by norm_num] at this
        calc (l' : ℝ) ≤ R ^ ((1 : ℝ) - 1 / 10) := hhi'
          _ = R ^ (-(1 : ℝ) / 20) * R ^ ((19 : ℝ) / 20) := by
                rw [← Real.rpow_add hR0]; congr 1; norm_num
          _ ≤ R ^ (-(1 : ℝ) / 20) * (s n R : ℝ) :=
                mul_le_mul_of_nonneg_left hs_lo (Real.rpow_nonneg hR0.le _)
      have h1sq : ((l' : ℝ) / (s n R : ℝ)) ^ 2 ≤ (R ^ ((1 : ℝ) / 10))⁻¹ := by
        calc ((l' : ℝ) / (s n R : ℝ)) ^ 2
            ≤ (R ^ (-(1 : ℝ) / 20)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          _ = R ^ (-(1 : ℝ) / 10) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; congr 1; norm_num
          _ = (R ^ ((1 : ℝ) / 10))⁻¹ := by
                rw [show -(1 : ℝ) / 10 = -((1 : ℝ) / 10) by ring, Real.rpow_neg hR0.le]
      have h2sq : ((l' : ℝ) / R) ^ 2 ≤ (R ^ ((1 : ℝ) / 10))⁻¹ := by
        have hle : (l' : ℝ) / R ≤ (l' : ℝ) / (s n R : ℝ) :=
          div_le_div_of_nonneg_left hl'_pos.le hs_pos hs_lu.2
        exact (pow_le_pow_left₀ (by positivity) hle 2).trans h1sq
      have h3 : 1 / (l' : ℝ) ≤ (R ^ ((1 : ℝ) / 10))⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hR10_pos ((Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)).trans hlo')
      have h4 : (l' : ℝ) / (c * R) ≤ (c * R ^ ((1 : ℝ) / 10))⁻¹ := by
        rw [div_le_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        have hmul : (l' : ℝ) * (c * R ^ ((1 : ℝ) / 10)) ≤ R ^ ((1 : ℝ) - 1 / 10) * (c * R ^ ((1 : ℝ) / 10)) :=
          mul_le_mul_of_nonneg_right hhi' (by positivity)
        have heq : R ^ ((1 : ℝ) - 1 / 10) * (c * R ^ ((1 : ℝ) / 10)) = c * R := by
          rw [mul_left_comm, ← Real.rpow_add hR0, show (1 : ℝ) - 1 / 10 + 1 / 10 = 1 by norm_num, Real.rpow_one]
        linarith only [hmul, heq]
      exact ⟨h1sq, h2sq, h3, h4⟩
    have hμ_le : max 0 (R ^ 2 * Balanced.balancedMu .d2 R n (s n R)) ≤ kappaConst .d2 + 2 := by
      have h1 : R ^ 2 * Balanced.balancedMu .d2 R n (s n R) ≤ kappaConst .d2 + δ_m :=
        (le_abs_self _).trans hμ_near |> fun h => by linarith
      have h2 : δ_m ≤ 1 := hδm_1
      exact max_le (by have := Sec1.kappaConst_pos .d2; linarith) (by linarith)
    have hcomb_loss : ∀ l' : ℕ, R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ (l' : ℝ) → (l' : ℝ) ≤ R ^ ((1 : ℝ) - 1 / 10) →
        (8 * (1 + 1 / δ') * (R / (s n R : ℝ)) ^ 2 + max 0 (R ^ 2 * Balanced.balancedMu .d2 R n (s n R))) *
          ((partLossConst / τ ^ 2) * ((l' : ℝ) / R) ^ 2 * C_kin) ≤ err_unit := by
      intro l' hlo' hhi'
      obtain ⟨h1sq, h2sq, _, _⟩ := hdecay l' hlo' hhi'
      have hcancel : (R / (s n R : ℝ)) ^ 2 * ((l' : ℝ) / R) ^ 2 = ((l' : ℝ) / (s n R : ℝ)) ^ 2 := by
        field_simp [hR0.ne', hs_pos.ne']
      have hbd1 : (8 * (1 + 1 / δ') * (R / (s n R : ℝ)) ^ 2 + max 0 (R ^ 2 * Balanced.balancedMu .d2 R n (s n R))) *
          ((partLossConst / τ ^ 2) * ((l' : ℝ) / R) ^ 2 * C_kin) ≤
          M_loss * (R ^ ((1 : ℝ) / 10))⁻¹ := by
        have hstep : (8 * (1 + 1 / δ') * (R / (s n R : ℝ)) ^ 2 + max 0 (R ^ 2 * Balanced.balancedMu .d2 R n (s n R))) *
            ((partLossConst / τ ^ 2) * ((l' : ℝ) / R) ^ 2 * C_kin) =
            8 * (1 + 1 / δ') * ((partLossConst / τ ^ 2) * C_kin) * ((l' : ℝ) / (s n R : ℝ)) ^ 2 +
            max 0 (R ^ 2 * Balanced.balancedMu .d2 R n (s n R)) * ((partLossConst / τ ^ 2) * C_kin) * ((l' : ℝ) / R) ^ 2 := by
          rw [← hcancel]; ring
        rw [hstep]
        have hpc_nn : 0 ≤ (partLossConst / τ ^ 2) * C_kin := by have := partLossConst_pos; positivity
        have ha : 8 * (1 + 1 / δ') * ((partLossConst / τ ^ 2) * C_kin) * ((l' : ℝ) / (s n R : ℝ)) ^ 2 ≤
            8 * (1 + 1 / δ') * ((partLossConst / τ ^ 2) * C_kin) * (R ^ ((1 : ℝ) / 10))⁻¹ :=
          mul_le_mul_of_nonneg_left h1sq (by positivity)
        have hb' : max 0 (R ^ 2 * Balanced.balancedMu .d2 R n (s n R)) * ((partLossConst / τ ^ 2) * C_kin) * ((l' : ℝ) / R) ^ 2 ≤
            (kappaConst .d2 + 2) * ((partLossConst / τ ^ 2) * C_kin) * (R ^ ((1 : ℝ) / 10))⁻¹ := by
          calc max 0 (R ^ 2 * Balanced.balancedMu .d2 R n (s n R)) * ((partLossConst / τ ^ 2) * C_kin) * ((l' : ℝ) / R) ^ 2
              ≤ (kappaConst .d2 + 2) * ((partLossConst / τ ^ 2) * C_kin) * ((l' : ℝ) / R) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμ_le hpc_nn) (sq_nonneg _)
            _ ≤ (kappaConst .d2 + 2) * ((partLossConst / τ ^ 2) * C_kin) * (R ^ ((1 : ℝ) / 10))⁻¹ :=
                mul_le_mul_of_nonneg_left h2sq (by have := Sec1.kappaConst_pos .d2; positivity)
        dsimp only [M_loss]; linarith only [ha, hb']
      have hM_le : M_loss / err_unit ≤ R ^ ((1 : ℝ) / 10) := by
        have h1 : M_loss / err_unit + 1 ≤ R ^ ((1 : ℝ) / 10) :=
          hR10_ge _ (by positivity) ((le_max_left _ _).trans ((le_max_right _ _).trans hR_cut))
        linarith
      have hinv : M_loss * (R ^ ((1 : ℝ) / 10))⁻¹ ≤ err_unit := by
        rw [mul_inv_le_iff₀ hR10_pos]
        exact (div_le_iff₀ herr_unit_pos).mp hM_le |> fun h => by linarith
      exact hbd1.trans hinv
    have hbad_decay : (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
        ((partLossConst / τ ^ 2) * ((smallCellSide2D R : ℝ) / R) ^ 2 * C_kin) ≤ B_bad_target / 2 := by
      have h2sq := (hdecay (smallCellSide2D R) hl_lo hl_hi).2.1
      have hbd : (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
          ((partLossConst / τ ^ 2) * ((smallCellSide2D R : ℝ) / R) ^ 2 * C_kin) ≤
          M_bad * (R ^ ((1 : ℝ) / 10))⁻¹ := by
        have heq : (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
            ((partLossConst / τ ^ 2) * ((smallCellSide2D R : ℝ) / R) ^ 2 * C_kin) =
            M_bad * ((smallCellSide2D R : ℝ) / R) ^ 2 := by dsimp only [M_bad]; ring
        rw [heq]; exact mul_le_mul_of_nonneg_left h2sq hM_bad.le
      have hM_le : 2 * M_bad / B_bad_target ≤ R ^ ((1 : ℝ) / 10) := by
        have h1 : 2 * M_bad / B_bad_target + 1 ≤ R ^ ((1 : ℝ) / 10) :=
          hR10_ge _ (by positivity) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hR_cut)))
        linarith
      have hinv : M_bad * (R ^ ((1 : ℝ) / 10))⁻¹ ≤ B_bad_target / 2 := by
        rw [mul_inv_le_iff₀ hR10_pos]
        have h1 := (div_le_iff₀ hB_bad_pos).mp hM_le
        linarith
      exact hbd.trans hinv
    have hstep1_decay : ∀ l' : ℕ, R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ (l' : ℝ) → (l' : ℝ) ≤ R ^ ((1 : ℝ) - 1 / 10) →
        step1ExConst2D * (1 / (l' : ℝ) + (l' : ℝ) / (c * R)) ≤ t_s1 := by
      intro l' hlo' hhi'
      obtain ⟨_, _, h3, h4⟩ := hdecay l' hlo' hhi'
      have hM_le : 2 * step1ExConst2D / t_s1 + 2 * step1ExConst2D / (c * t_s1) ≤ R ^ ((1 : ℝ) / 10) := by
        have h1 : 2 * step1ExConst2D / t_s1 + 2 * step1ExConst2D / (c * t_s1) + 1 ≤ R ^ ((1 : ℝ) / 10) :=
          hR10_ge _ (by have := step1ExConst2D_pos; positivity)
            ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hR_cut)))
        linarith
      have h3' : step1ExConst2D * (1 / (l' : ℝ)) ≤ t_s1 / 2 := by
        have ha : step1ExConst2D * (1 / (l' : ℝ)) ≤ step1ExConst2D * (R ^ ((1 : ℝ) / 10))⁻¹ :=
          mul_le_mul_of_nonneg_left h3 step1ExConst2D_pos.le
        have hb' : step1ExConst2D * (R ^ ((1 : ℝ) / 10))⁻¹ ≤ t_s1 / 2 := by
          rw [mul_inv_le_iff₀ hR10_pos]
          have h1 : 2 * step1ExConst2D / t_s1 ≤ R ^ ((1 : ℝ) / 10) := by
            have := step1ExConst2D_pos; linarith [show 0 ≤ 2 * step1ExConst2D / (c * t_s1) by positivity]
          linarith [(div_le_iff₀ ht_s1).mp h1]
        exact ha.trans hb'
      have h4' : step1ExConst2D * ((l' : ℝ) / (c * R)) ≤ t_s1 / 2 := by
        have ha : step1ExConst2D * ((l' : ℝ) / (c * R)) ≤ step1ExConst2D * (c * R ^ ((1 : ℝ) / 10))⁻¹ :=
          mul_le_mul_of_nonneg_left h4 step1ExConst2D_pos.le
        have hb' : step1ExConst2D * (c * R ^ ((1 : ℝ) / 10))⁻¹ ≤ t_s1 / 2 := by
          rw [mul_inv_le_iff₀ (by positivity)]
          have h1 : 2 * step1ExConst2D / (c * t_s1) ≤ R ^ ((1 : ℝ) / 10) := by
            have := step1ExConst2D_pos; linarith [show 0 ≤ 2 * step1ExConst2D / t_s1 by positivity]
          have h2 := (div_le_iff₀ (mul_pos hc_pos ht_s1)).mp h1
          linarith [show t_s1 / 2 * (c * R ^ ((1 : ℝ) / 10)) = (c * t_s1 * R ^ ((1 : ℝ) / 10)) / 2 by ring]
        exact ha.trans hb'
      linarith only [h3', h4', mul_add step1ExConst2D (1 / (l' : ℝ)) ((l' : ℝ) / (c * R))]
    have hstop_le : ((2 ^ n * s n R : ℕ) : ℝ) ≤ c * R :=
      (div_le_iff₀ hR0).mp hstop_c.le
    exact ⟨hcomb_loss (smallCellSide2D R) hl_lo hl_hi,
      hcomb_loss (largeCellSide2D R c₀ w) hl1_lu.1 hl1_lu.2,
      hbad_decay,
      hstep1_decay (smallCellSide2D R) hl_lo hl_hi,
      hstep1_decay (largeCellSide2D R c₀ w) hl1_lu.1 hl1_lu.2,
      hstop_le, hs1, h1wR⟩
  -- Combine all `∀ᶠ R` filters!
  filter_upwards [h31_ev, h61_ev, hbud_ev, hslope_ev, hpress_ev, hbalMu_ev,
    hsides_ev, hloss_R_ev,
    heq31_s.lower_upper, eventually_ge_atTop (16 : ℝ)]
    with R h31R h61R hbudR hslopeR hpressR hbalMuR hsidesR hlossR hs_lu hR16
  obtain ⟨hl_lo, hl_hi, hl1_lo, hl1_hi⟩ := hsidesR
  have hl1_lu : R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ (largeCellSide2D R c₀ w : ℝ) ∧
      (largeCellSide2D R c₀ w : ℝ) ≤ R ^ ((1 : ℝ) - 1 / 10) := ⟨hl1_lo, hl1_hi⟩
  intro l l₁ J m hJ hRJ hm q hq hper hqIcc hgeo W hWn hWs hWα hWδ ξ hξ
  have hR0 : 0 < R := by linarith only [hR16]
  have hq_ge_c : c * R ≤ (q : ℝ) := (le_div_iff₀ hR0).mp hqIcc.1
  have hq_ge_R : R ≤ (q : ℝ) := by nlinarith only [hc_1000, hw1, hq_ge_c, hR0]
  have hq_pos : 0 < q := by omega
  have hq_Sbud : S_bud ≤ (q : ℝ) / R := hc_Sbud.trans hqIcc.1
  have hq_Icc61 : (q : ℝ) / R ∈ Set.Icc Cw_61 S := ⟨hc_Cw61.trans hqIcc.1, hqIcc.2⟩
  let μ : ℝ := Balanced.balancedMu .d2 R n (s n R)
  have hbal : balanced .d2 R μ W.n W.s := by
    rw [hWn, hWs]; exact Balanced.balanced_balancedMu .d2 hR0 n (s n R)
  have hWα_th : 1 - thetaVal .d2 ≤ W.α := by rw [hWα]; exact hα_th
  have hWα0 : 0 ≤ W.α := by rw [hWα]; exact hα_pos.le
  have hWα1 : W.α ≤ 1 := by rw [hWα]; exact hα1
  obtain ⟨hloss_sm, hloss_lg, hbad_sm, hstep1_sm, hstep1_lg, hstop_c, hs1, h1wR⟩ := hlossR
  have hWstop_q : W.stop ≤ q := by
    have h1 : (W.stop : ℝ) = ((2 ^ n * s n R : ℕ) : ℝ) := by
      unfold Window.stop; rw [hWn, hWs]
    have h2 : (W.stop : ℝ) ≤ (q : ℝ) := h1 ▸ hstop_c.trans hq_ge_c
    exact_mod_cast h2
  have hm_near : |R ^ 2 * m - kappaConst .d2| ≤ δ_m := hslopeR hJ hRJ hm
  have hm_61 : |R ^ 2 * m - kappaConst .d2| ≤ δμ_61 :=
    hm_near.trans hδm_61
  have hm_kap1 : R ^ 2 * m ≤ kappaConst .d2 + 1 := by
    have h1 : δ_m ≤ 1 := hδm_1
    linarith only [(le_abs_self _).trans hm_near, h1]
  have hm_μ_err : |R ^ 2 * m - R ^ 2 * μ| * rhoStarConst .d2 ≤ err_unit := by
    have htri : |R ^ 2 * m - R ^ 2 * μ| ≤ 2 * δ_m := by
      have h1 : R ^ 2 * m - R ^ 2 * μ = (R ^ 2 * m - kappaConst .d2) - (R ^ 2 * μ - kappaConst .d2) := by ring
      rw [h1]
      linarith only [abs_sub (R ^ 2 * m - kappaConst .d2) (R ^ 2 * μ - kappaConst .d2), hm_near, hbalMuR]
    have h2 : 2 * δ_m * rhoStarConst .d2 ≤ err_unit := by
      have hdm : δ_m ≤ err_unit / (2 * rhoStarConst .d2) := hδm_err
      have := mul_le_mul_of_nonneg_right hdm (by positivity : 0 ≤ 2 * rhoStarConst .d2)
      rw [div_mul_cancel₀ _ (by positivity)] at this
      linarith only [this]
    exact (mul_le_mul_of_nonneg_right htri hρ_pos.le).trans h2
  obtain ⟨hcut_le, hpress_lt⟩ := hpressR hJ hRJ hm
  -- Reference state tolerance `ε_ref` small enough for `p_L ≤ 1 / w²`, `2 * ε_ref ≤ ξ`, AND `ε_ref ≤ err_unit`!
  let ε_ref : ℝ := min (min (ξ / 2) (min (1 / (2 * w ^ 2)) 1)) err_unit
  have hε_ref_pos : 0 < ε_ref :=
    lt_min (lt_min (by positivity) (lt_min (by positivity) zero_lt_one)) herr_unit_pos
  have hε_ref_le1 : ε_ref ≤ 1 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hε_ref_err : ε_ref ≤ err_unit := min_le_right _ _
  have hε_ref_ξ : 2 * ε_ref ≤ ξ := by
    have h1 : ε_ref ≤ ξ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith only [h1]
  have hε_ref_w : ε_ref ≤ 1 / (2 * w ^ 2) := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  clear_value ε_ref
  -- CubeBudget tolerance `ξ_T := err_unit`
  have hL_bud := hbudR μ W hWn hWs hWα_th hbal q hq_pos hq_Sbud err_unit herr_unit_pos
  have hL_61 := h61R (s n R) q hq hper hq_Icc61 W hWn hWs hWα hWδ
  have hL_ref := GlueRef2D.exists_ref_state_2d hJ hb hb8 hcut_le hm hε_ref_pos
  -- Large-`L` threshold for `14 * q ≤ L`, `100 * l + 6 < L`, `100 * l₁ + 6 < L`, `8 / L ≤ min (1/4) (err_unit / 4)`, `Eq31Pointwise`, and `1 / (ρ_* * V) ≤ 4 * b`
  let L_floor : ℕ := max (max (max 20 (14 * q)) (max (100 * l + 7) (100 * l₁ + 7)))
    (max (⌈max 32 (32 / err_unit)⌉₊ + 1)
      (max (⌈R * Real.sqrt (1 / (4 * b * rhoStarConst .d2))⌉₊ + 1)
        (2 ^ (n + 3) * s n R)))
  filter_upwards [hL_bud, hL_61, hL_ref, eventually_ge_atTop L_floor]
    with L hbudL h61L hrefL hLbig
  intro _ hEven D K hkq hk0 p p₁ _ _ hp hp₁ h hh u g _hsec hg hunit r hr hrM
  -- Extract reference state `(p_L, Φ)` from `hrefL`
  obtain ⟨p_L, Φ, hleast, hpL_le, hΦ_sec, hΦ_unit, hΦ_pL, hΦ_ε⟩ := hrefL hEven
  rw [← hRJ] at hleast hpL_le hΦ_pL hΦ_ε
  have hL4 : 4 ≤ L := le_trans (by omega) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hLbig)))
  have hL14 : 14 * q ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hLbig))
  have hL_sm : 100 * l + 6 < L := by
    have := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hLbig)); omega
  have hL_lg : 100 * l₁ + 6 < L := by
    have := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hLbig)); omega
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have h8L_sm : 8 / (L : ℝ) ≤ min (1 / 4) (err_unit / 4) := by
    have h1 : max 32 (32 / err_unit) ≤ (L : ℝ) := by
      have h2 : ⌈max 32 (32 / err_unit)⌉₊ ≤ L := by
        have := (le_max_left _ _).trans ((le_max_right _ _).trans hLbig); omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h2)
    refine le_min ?_ ?_
    · rw [div_le_iff₀ hL_pos]; linarith only [le_max_left (32 : ℝ) (32 / err_unit), h1]
    · rw [div_le_iff₀ hL_pos]
      have h2 : 32 / err_unit ≤ (L : ℝ) := (le_max_right _ _).trans h1
      have h3 := (div_le_iff₀ herr_unit_pos).mp h2
      linarith only [h3]
  have hV_big : 1 / (rhoStarConst .d2 * vol .d2 R (Finset.univ : Region .d2 L)) ≤ 4 * b := by
    have h1 : R * Real.sqrt (1 / (4 * b * rhoStarConst .d2)) ≤ (L : ℝ) := by
      have h2 : ⌈R * Real.sqrt (1 / (4 * b * rhoStarConst .d2))⌉₊ ≤ L := by
        have := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLbig)); omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h2)
    have hsq : R ^ 2 * (1 / (4 * b * rhoStarConst .d2)) ≤ (L : ℝ) ^ 2 := by
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
      exact h2
    have hvol_eq : vol .d2 R (Finset.univ : Region .d2 L) = (L : ℝ) ^ 2 / R ^ 2 := by
      unfold vol; rw [Finset.card_univ, card_site]; simp only [Dim.toNat, Nat.cast_pow]
    rw [hvol_eq, div_le_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ (by positivity : 0 < 4 * b * rhoStarConst .d2)).mp
      (show 1 / (4 * b * rhoStarConst .d2) ≤ (L : ℝ) ^ 2 / R ^ 2 by
        rw [le_div_iff₀ (sq_pos_of_pos hR0)]; linarith only [hsq])
    linarith only [hmul, show 4 * b * (rhoStarConst .d2 * ((L : ℝ) ^ 2 / R ^ 2)) =
      (L : ℝ) ^ 2 / R ^ 2 * (4 * b * rhoStarConst .d2) by ring]
  have heq31_pt : Eq31Pointwise (1 / 10) R n (s n R) L := by
    have hL_eq31_sz : 2 ^ (n + 3) * s n R ≤ L :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLbig))
    exact ⟨hn1, hs1, hs_lu.1, hs_lu.2, hL_eq31_sz⟩
  clear_value L_floor
  have h2l : 2 * l ≤ q := by have := hgeo.fine_small; omega
  have h2l₁ : 2 * l₁ ≤ q := by have := hgeo.fine_large; omega
  have h2lL : 2 * l ≤ L := h2l.trans (Nat.le_of_dvd (NeZero.pos L) D.divides)
  have h2l₁L : 2 * l₁ ≤ L := h2l₁.trans (Nat.le_of_dvd (NeZero.pos L) D.divides)
  have hcb : CubeBudget D W (fun _ : Unit => K) μ η C₂ b cT cp c_cell err_unit
      (fun p => Period.budget p K W μ η H_T c_cell q) :=
    hbudL K D hk0 C₂ hC₂_HT Unit
  -- Per-shift properties of `T_a Φ`
  have hΦ_occ_bd : ∀ a : Sites .d2 L,
      occupation .d2 Finset.univ (translateWave a Φ) ≤
        rhoStarConst .d2 * vol .d2 R (Finset.univ : Region .d2 L) := fun a => by
    have hsec_a := sector_translateWave a hΦ_sec
    have hunit_a : nsq (translateWave a Φ) = 1 := (nsq_translateWave a Φ).trans hΦ_unit
    rw [occupation_univ_of_sector hsec_a hunit_a]
    have hfl : (⌊cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ)⌋₊ : ℝ) ≤
        cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ) :=
      Nat.floor_le (by
        have := (below_edge .d2 hJ (by linarith only [hb] : 0 < 8 * b) (by linarith only [hb8] : 8 * b < 1)).1
        positivity)
    have hvol_pow : J ^ densExp .d2 = (R ^ 2)⁻¹ := by
      have h1 := WeakExchange.length_vol .d2 hJ
      rw [← hRJ] at h1
      have hd : (Dim.d2.toReal : ℝ) = 2 := by norm_num [Dim.toReal]
      rw [hd, Real.rpow_neg hR0.le, Real.rpow_two] at h1
      exact h1.symm
    have hV_eq : vol .d2 R (Finset.univ : Region .d2 L) = (torusSites .d2 L : ℝ) / R ^ 2 := by
      unfold vol torusSites; rw [Finset.card_univ, card_site]; rfl
    have hcut_eq : cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ) =
        (1 - 8 * b) * (rhoStarConst .d2 * vol .d2 R (Finset.univ : Region .d2 L)) := by
      unfold cutoff
      have hde : Dim.d2.toReal / (Dim.d2.toReal + 2) = densExp .d2 := rfl
      rw [hde, hvol_pow, hV_eq]; ring
    rw [hcut_eq] at hfl ⊢
    have hnn : 0 ≤ rhoStarConst .d2 * vol .d2 R (Finset.univ : Region .d2 L) :=
      rho_mul_vol_nonneg_2d hR0.le _
    nlinarith only [hfl, hnn, hb]
  have hΦ_E_bd : ∀ a : Sites .d2 L,
      surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ (translateWave a Φ) ≤
        ε_ref * vol .d2 R (Finset.univ : Region .d2 L) := fun a => by
    rw [surfaceEnergy_univ_translateWave hL4]; exact hΦ_ε
  have hΦ_kin_bd : ∀ a : Sites .d2 L,
      R ^ 2 * kinetic .d2 Finset.univ (translateWave a Φ) ≤
        C_kin_ref * vol .d2 R (Finset.univ : Region .d2 L) := fun a => by
    have herr1 : step1ExConst2D * (τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) + 8 / (L : ℝ) ≤ 1 := by
      have hq_le : (l : ℝ) / (q : ℝ) ≤ (l : ℝ) / (c * R) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hc_pos hR0) hq_ge_c
      have h1 : step1ExConst2D * (1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hq_le) step1ExConst2D_pos.le).trans
          (hstep1_sm.trans (min_le_left _ _))
      have h2 : 8 / (L : ℝ) ≤ 1 / 4 := h8L_sm.trans (min_le_left _ _)
      linarith only [hτ_step1_4, h1, h2,
        show step1ExConst2D * (τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) =
          step1ExConst2D * τ + step1ExConst2D * (1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) by ring]
    have hV_nn : 0 ≤ vol .d2 R (Finset.univ : Region .d2 L) := vol_nonneg_2d hR0.le _
    exact kinetic_univ_le_of_surfaceEnergy hEven hL4 D hp h2l (by omega) hτ.le hR0 herr1 hm_kap1
      ((nsq_translateWave a Φ).trans hΦ_unit) (hΦ_occ_bd a)
      ((hΦ_E_bd a).trans (mul_le_of_le_one_left hV_nn hε_ref_le1))
  have hn_δ31 : 1 ≤ δ_31 ^ 3 * (n : ℝ) :=
    hδ31_nglue.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (pow_nonneg hδ31_pos.le 3))
  have hs1_inv_le : (((q : ℝ) / R)⁻¹) ^ 2 ≤ 1 := by
    have hs1_ge1 : 1 ≤ (q : ℝ) / R := by linarith only [hqIcc.1, hc_1000, hw1]
    have hinv1 : ((q : ℝ) / R)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1_ge1
    have hinv0 : 0 ≤ ((q : ℝ) / R)⁻¹ := inv_nonneg.mpr (by linarith only [hs1_ge1])
    nlinarith only [hinv1, hinv0]
  -- 1. Prove `nuBad2D p l q K τ η Φ ≤ B_bad_target` (which gives BOTH `c * nuBad2D ≤ 1 / (2 * w)` AND `nuBad2D / ρ_* ≤ 2 * b`!)
  have hnuBad_le : nuBad2D p l q K τ η Φ ≤ B_bad_target := by
    refine nuBad2D_le_of_per_shift hR0 hq_pos hp h2lL D.divides K hkq hk0 Φ fun a => ?_
    let ψ := translateWave a Φ
    have hψ_unit : nsq ψ = 1 := (nsq_translateWave a Φ).trans hΦ_unit
    let one : Sites .d2 L → ℝ := fun _ => (1 : ℝ)
    let hone : ∀ x : Sites .d2 L, one x ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
    have hD_lb : -(err_unit / 2) * vol .d2 R (Finset.univ : Region .d2 L) ≤
        D_chi p l W R one hone ψ := by
      have h31_a := h31R n (s n R) l q hn_δ31 hgeo.pos_small hq_pos hl_lo hl_hi hq_ge_R
        W hWn hWs hWα hWδ L hEven heq31_pt p hp one hone
        (fun _ _ _ => by rw [sub_self, abs_zero]; exact div_nonneg (by norm_num) (Nat.cast_nonneg q)) ψ
      dsimp only at h31_a
      have hrem_nn : 0 ≤ a₃₁ * R ^ 2 *
          partRemainderXMean2D p l b₀_31 one ψ :=
        mul_nonneg (mul_nonneg ha₃₁.le (sq_nonneg R))
          (partRemainderXMean2D_nonneg p l b₀_31 _ _)
      have hwk1 : Absorb.weightedKinetic .d2 R one ψ = R ^ 2 * kinetic .d2 Finset.univ ψ :=
        weightedKinetic_const_one R ψ
      have hwo1 : Absorb.weightedOccupation one ψ = occupation .d2 Finset.univ ψ :=
        weightedOccupation_const_one ψ
      have hocc_sub : occupation .d2 (thicken .d2 R (Finset.univ.filter fun x : Sites .d2 L => one x ≠ 0)) ψ ≤
          occupation .d2 Finset.univ ψ := by
        unfold occupation
        refine Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left (Finset.subset_univ _))
      have hV_nn : 0 ≤ vol .d2 R (Finset.univ : Region .d2 L) := vol_nonneg_2d hR0.le _
      have hsum_le : Absorb.weightedKinetic .d2 R one ψ + Absorb.weightedOccupation one ψ +
          (((q : ℝ) / R)⁻¹) ^ 2 * occupation .d2 (thicken .d2 R (Finset.univ.filter fun x : Sites .d2 L => one x ≠ 0)) ψ ≤
          (C_kin + 2 * rhoStarConst .d2 + 1) * vol .d2 R (Finset.univ : Region .d2 L) := by
        have h1 : Absorb.weightedKinetic .d2 R one ψ ≤ C_kin_ref * vol .d2 R (Finset.univ : Region .d2 L) :=
          hwk1.le.trans (hΦ_kin_bd a)
        have h2 : Absorb.weightedOccupation one ψ ≤ rhoStarConst .d2 * vol .d2 R (Finset.univ : Region .d2 L) :=
          hwo1.le.trans (hΦ_occ_bd a)
        have h3 : (((q : ℝ) / R)⁻¹) ^ 2 * occupation .d2 (thicken .d2 R (Finset.univ.filter fun x : Sites .d2 L => one x ≠ 0)) ψ ≤
            1 * (rhoStarConst .d2 * vol .d2 R (Finset.univ : Region .d2 L)) :=
          mul_le_mul hs1_inv_le (hocc_sub.trans (hΦ_occ_bd a))
            (by unfold occupation; exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
            zero_le_one
        linarith only [h1, h2, h3, hV_nn]
      have hCδ : C_31 * δ_31 * (C_kin + 2 * rhoStarConst .d2 + 1) ≤ err_unit / 2 := by
        have hden_pos : 0 < C_kin + 2 * rhoStarConst .d2 + 1 := by linarith only [hCkin_pos, hρ_pos]
        have h2 := mul_le_mul_of_nonneg_left hδ31_err (mul_pos hC31 hden_pos).le
        have h3 : C_31 * (C_kin + 2 * rhoStarConst .d2 + 1) *
            (err_unit / (2 * C_31 * (C_kin + 2 * rhoStarConst .d2 + 1))) = err_unit / 2 := by
          field_simp [hC31.ne', hden_pos.ne']
        linarith only [h2, h3]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hC31.le hδ31_pos.le)
      have hmul2 := mul_le_mul_of_nonneg_right hCδ hV_nn
      have htot : -(err_unit / 2) * vol .d2 R (Finset.univ : Region .d2 L) ≤
          a₃₁ * R ^ 2 * partRemainderXMean2D p l b₀_31 one ψ -
          C_31 * δ_31 * (Absorb.weightedKinetic .d2 R one ψ + Absorb.weightedOccupation one ψ +
            (((q : ℝ) / R)⁻¹) ^ 2 * occupation .d2 (thicken .d2 R (Finset.univ.filter fun x : Sites .d2 L => one x ≠ 0)) ψ) := by
        linarith only [hrem_nn, hmul, hmul2,
          neg_mul (err_unit / 2) (vol .d2 R (Finset.univ : Region .d2 L)),
          mul_assoc (C_31 * δ_31) (C_kin + 2 * rhoStarConst .d2 + 1) (vol .d2 R (Finset.univ : Region .d2 L))]
      exact htot.trans (by convert h31_a)
    have hper := per_shift_untruncBadCharge_le hEven hL4 D hp h2l hL_sm W K hkq hk0
      hR0 hw0 h1wR hτ hη hcT hc_cell hδ'_pos hcb hψ_unit (hΦ_E_bd a) (hΦ_kin_bd a) (hΦ_occ_bd a) hD_lb
    dsimp only at hper
    have hV_nn : 0 ≤ vol .d2 R (Finset.univ : Region .d2 L) := vol_nonneg_2d hR0.le _
    have hδ'_kin : δ' * C_kin_ref ≤ err_unit :=
      (le_div_iff₀ hCkin_pos).mp hδ'_err
    have hs1_sm_err : step1ExConst2D * (τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) + 8 / (L : ℝ) ≤ err_unit := by
      have hq_le : (l : ℝ) / (q : ℝ) ≤ (l : ℝ) / (c * R) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hc_pos hR0) hq_ge_c
      have h1 : step1ExConst2D * (1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) ≤ err_unit / 4 :=
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hq_le) step1ExConst2D_pos.le).trans
          (hstep1_sm.trans (min_le_right _ _))
      have h2 : 8 / (L : ℝ) ≤ err_unit / 4 := h8L_sm.trans (min_le_right _ _)
      linarith only [hτ_err, h1, h2, herr_unit_pos,
        show step1ExConst2D * (τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) =
          step1ExConst2D * τ + step1ExConst2D * (1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) by ring]
    have hloss_sm' : (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) *
        ((partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * C_kin_ref) ≤ err_unit := by
      rw [hWs]; exact hloss_sm
    have hex_err_le : ε_ref + err_unit + (1 + δ') * (err_unit / 2) + δ' * C_kin_ref +
        (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) *
          ((partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * C_kin_ref) +
        |R ^ 2 * m - R ^ 2 * μ| * rhoStarConst .d2 +
        (step1ExConst2D * (τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) + 8 / (L : ℝ)) ≤
        10 * err_unit := by
      have h1d : (1 + δ') * (err_unit / 2) ≤ err_unit := by nlinarith only [hδ'_le, herr_unit_pos]
      linarith only [hε_ref_err, h1d, hδ'_kin, hloss_sm', hm_μ_err, hs1_sm_err, herr_unit_pos]
    have hdiv_le : (10 * err_unit) / (cT * c_cell) ≤ B_bad_target / 2 := by
      rw [div_le_iff₀ (mul_pos hcT hc_cell)]
      linarith only [herr_bad]
    have hcoef_le : (ε_ref + err_unit + (1 + δ') * (err_unit / 2) + δ' * C_kin_ref +
        (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) *
          ((partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * C_kin_ref) +
        |R ^ 2 * m - R ^ 2 * μ| * rhoStarConst .d2 +
        (step1ExConst2D * (τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) + 8 / (L : ℝ))) / (cT * c_cell) +
        (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
          ((partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * C_kin_ref) ≤ B_bad_target := by
      have h1 := (div_le_div_of_nonneg_right hex_err_le (mul_pos hcT hc_cell).le).trans hdiv_le
      linarith only [h1, hbad_sm]
    exact hper.trans (mul_le_mul_of_nonneg_right hcoef_le hV_nn)
  have hc_nuBad : c * nuBad2D p l q K τ η Φ ≤ 1 / (2 * w) := by
    have h1 : nuBad2D p l q K τ η Φ ≤ 1 / (2 * w * c) := hnuBad_le.trans hB_bad_le1
    have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
    have h3 : c * (1 / (2 * w * c)) = 1 / (2 * w) := by field_simp [hc_pos.ne', hw0.ne']
    linarith only [h2, h3]
  -- 2. Prove `c * nuD2D p₁ l₁ q W R Φ ≤ 1 / (2 * w)`
  have hnuD_le : nuD2D p₁ l₁ q W R Φ ≤ B_D_target := by
    refine nuD2D_le_of_per_shift hR0 hq_pos hp₁ h2l₁L D.divides W Φ fun a => ?_
    let ψ := translateWave a Φ
    have hψ_unit : nsq ψ = 1 := (nsq_translateWave a Φ).trans hΦ_unit
    let δ_rem : ℝ := C_31 * δ_31
    have hδrem0 : 0 ≤ δ_rem := mul_nonneg hC31.le hδ31_pos.le
    have hδrem1 : δ_rem ≤ 1 := by
      have hden_pos : 0 < C_kin + 2 * rhoStarConst .d2 + 1 := by linarith only [hCkin_pos, hρ_pos]
      have h2 : C_31 * δ_31 ≤ err_unit / (2 * (C_kin + 2 * rhoStarConst .d2 + 1)) := by
        have := mul_le_mul_of_nonneg_left hδ31_err hC31.le
        have heq : C_31 * (err_unit / (2 * C_31 * (C_kin + 2 * rhoStarConst .d2 + 1))) =
            err_unit / (2 * (C_kin + 2 * rhoStarConst .d2 + 1)) := by
          field_simp [hC31.ne', hden_pos.ne']
        linarith only [this, heq]
      have herr1 : err_unit ≤ 1 := by
        have h4 : B_D_target ≤ 1 := by
          rw [hB_D_eq, div_le_one (mul_pos (mul_pos (by norm_num) hw0) hc_pos)]
          nlinarith only [hw1, hc_1000]
        linarith only [herr_D, h4]
      have hden : 1 ≤ 2 * (C_kin + 2 * rhoStarConst .d2 + 1) := by linarith only [hCkin_pos, hρ_pos]
      exact h2.trans (div_le_one_of_le₀ (by linarith only [herr1, hden]) (by linarith only [hden]))
    have hDrem : ∀ (A' : Finset (Sites .d2 L)), A' ⊆ corners .d2 L q →
        (∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 7 * q ≤ torusMaxDist Q₁ Q₂) →
        let χ_rem : Sites .d2 L → ℝ := partStep4Chi q A' none;
        let hrem : ∀ x, (1 : ℝ) * χ_rem x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
          simpa only [one_mul] using partStep4Chi_mem_Icc q A' none x;
        (-δ_rem) * (Absorb.weightedKinetic .d2 R (fun x => (1 : ℝ) * χ_rem x) ψ +
            (2 : ℝ) * occupation .d2 Finset.univ ψ) ≤
          D_chi p₁ l₁ W R (fun x => (1 : ℝ) * χ_rem x) hrem ψ := by
      intro A' hA' hsep7 χ_rem hrem
      have hlip : ∀ x y, (torusGraph 2 L).Adj x y → |(1 : ℝ) * χ_rem x - (1 : ℝ) * χ_rem y| ≤ 16 / (q : ℝ) := by
        intro x y hadj
        simp only [one_mul]
        exact (partStep4Chi_none_lipschitz D hA' hsep7 hadj).trans
          (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg q))
      have h31_a := h31R n (s n R) l₁ q hn_δ31 hgeo.pos_large hq_pos hl1_lu.1 hl1_lu.2 hq_ge_R
        W hWn hWs hWα hWδ L hEven heq31_pt p₁ hp₁ (fun x => (1 : ℝ) * χ_rem x) hrem hlip ψ
      dsimp only at h31_a
      have hrem_nn : 0 ≤ a₃₁ * R ^ 2 *
          partRemainderXMean2D p₁ l₁ b₀_31 (fun x => (1 : ℝ) * χ_rem x) ψ :=
        mul_nonneg (mul_nonneg ha₃₁.le (sq_nonneg R))
          (partRemainderXMean2D_nonneg p₁ l₁ b₀_31 _ _)
      have hwocc_le : Absorb.weightedOccupation (fun x => (1 : ℝ) * χ_rem x) ψ ≤
          occupation .d2 Finset.univ ψ :=
        weightedOccupation_le_occupation_univ (fun x => (1 : ℝ) * χ_rem x) hrem ψ
      have hocc_sub : occupation .d2 (thicken .d2 R (Finset.univ.filter fun x => (1 : ℝ) * χ_rem x ≠ 0)) ψ ≤
          occupation .d2 Finset.univ ψ := by
        unfold occupation
        refine Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left (Finset.subset_univ _))
      have hocc_nn : 0 ≤ occupation .d2 Finset.univ ψ := by
        unfold occupation; exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      have hinv_occ : (((q : ℝ) / R)⁻¹) ^ 2 *
          occupation .d2 (thicken .d2 R (Finset.univ.filter fun x => (1 : ℝ) * χ_rem x ≠ 0)) ψ ≤
          occupation .d2 Finset.univ ψ := by
        calc (((q : ℝ) / R)⁻¹) ^ 2 *
              occupation .d2 (thicken .d2 R (Finset.univ.filter fun x => (1 : ℝ) * χ_rem x ≠ 0)) ψ
            ≤ 1 * occupation .d2 Finset.univ ψ :=
              mul_le_mul hs1_inv_le hocc_sub
                (by unfold occupation; exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
                zero_le_one
          _ = occupation .d2 Finset.univ ψ := one_mul _
      have hsum_le := add_le_add
        (add_le_add (le_refl (Absorb.weightedKinetic .d2 R (fun x => (1 : ℝ) * χ_rem x) ψ)) hwocc_le)
        hinv_occ
      have hmul := mul_le_mul_of_nonneg_left hsum_le hδrem0
      dsimp only [δ_rem] at hmul ⊢
      have htot : -(C_31 * δ_31) * (Absorb.weightedKinetic .d2 R (fun x => (1 : ℝ) * χ_rem x) ψ +
          (2 : ℝ) * occupation .d2 Finset.univ ψ) ≤
          a₃₁ * R ^ 2 * partRemainderXMean2D p₁ l₁ b₀_31 (fun x => (1 : ℝ) * χ_rem x) ψ -
          C_31 * δ_31 * (Absorb.weightedKinetic .d2 R (fun x => (1 : ℝ) * χ_rem x) ψ +
            Absorb.weightedOccupation (fun x => (1 : ℝ) * χ_rem x) ψ +
            (((q : ℝ) / R)⁻¹) ^ 2 * occupation .d2 (thicken .d2 R (Finset.univ.filter fun x => (1 : ℝ) * χ_rem x ≠ 0)) ψ) := by
        linarith only [hrem_nn, hmul,
          neg_mul (C_31 * δ_31) (Absorb.weightedKinetic .d2 R (fun x => (1 : ℝ) * χ_rem x) ψ +
            (2 : ℝ) * occupation .d2 Finset.univ ψ),
          show C_31 * δ_31 * (Absorb.weightedKinetic .d2 R (fun x => (1 : ℝ) * χ_rem x) ψ +
            occupation .d2 Finset.univ ψ + occupation .d2 Finset.univ ψ) =
          C_31 * δ_31 * (Absorb.weightedKinetic .d2 R (fun x => (1 : ℝ) * χ_rem x) ψ +
            2 * occupation .d2 Finset.univ ψ) by ring]
      exact htot.trans (by convert h31_a)
    have hper := per_shift_sum_D_pos_phys_le hEven hL4 hL14 D hp₁ h2l₁ hL_lg W hWα0 hWα1 hWstop_q
      K hR0 hτ hcT hδ'_pos hδrem0 hδrem1 (by norm_num) hε_ref_pos.le herr_unit_pos.le
      hcb hψ_unit (hΦ_E_bd a) (hΦ_kin_bd a) (hΦ_occ_bd a) hDrem
    dsimp only at hper
    have hV_nn : 0 ≤ vol .d2 R (Finset.univ : Region .d2 L) := vol_nonneg_2d hR0.le _
    have hδ'_kin : δ' * C_kin_ref ≤ err_unit :=
      (le_div_iff₀ hCkin_pos).mp hδ'_err
    have hs1_lg_err : step1ExConst2D * (τ + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) + 8 / (L : ℝ) ≤ err_unit := by
      have hq_le : (l₁ : ℝ) / (q : ℝ) ≤ (l₁ : ℝ) / (c * R) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hc_pos hR0) hq_ge_c
      have h1 : step1ExConst2D * (1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) ≤ err_unit / 4 :=
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hq_le) step1ExConst2D_pos.le).trans
          (hstep1_lg.trans (min_le_right _ _))
      have h2 : 8 / (L : ℝ) ≤ err_unit / 4 := h8L_sm.trans (min_le_right _ _)
      linarith only [hτ_err, h1, h2, herr_unit_pos,
        show step1ExConst2D * (τ + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) =
          step1ExConst2D * τ + step1ExConst2D * (1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) by ring]
    have hloss_lg' : (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) *
        ((partLossConst / τ ^ 2) * ((l₁ : ℝ) / R) ^ 2 * C_kin_ref) ≤ err_unit := by
      rw [hWs]; exact hloss_lg
    have hrem_err : δ_rem * C_kin_ref + 2 * δ_rem * rhoStarConst .d2 ≤ err_unit := by
      have hden_pos : 0 < C_kin + 2 * rhoStarConst .d2 + 1 := by linarith only [hCkin_pos, hρ_pos]
      have h2 := mul_le_mul_of_nonneg_left hδ31_err (mul_pos hC31 hden_pos).le
      have h3 : C_31 * (C_kin + 2 * rhoStarConst .d2 + 1) *
          (err_unit / (2 * C_31 * (C_kin + 2 * rhoStarConst .d2 + 1))) = err_unit / 2 := by
        field_simp [hC31.ne', hden_pos.ne']
      dsimp only [δ_rem]
      nlinarith only [h2, h3, hC31, hδ31_pos, herr_unit_pos]
    have h352_err : 441 * ((352 / ((q : ℝ) / R) ^ 2) * rhoStarConst .d2) ≤ B_D_target / 2 := by
      have hs1_ge_c : c ≤ (q : ℝ) / R := hqIcc.1
      have hinv_sq : 1 / ((q : ℝ) / R) ^ 2 ≤ 1 / c ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hc_pos) (pow_le_pow_left₀ hc_pos.le hs1_ge_c 2)
      have h1 : 441 * ((352 / ((q : ℝ) / R) ^ 2) * rhoStarConst .d2) ≤
          441 * 352 * rhoStarConst .d2 / c ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hinv_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 441 * 352) hρ_pos.le)
        linarith only [hm, show 441 * 352 * rhoStarConst .d2 * (1 / ((q : ℝ) / R) ^ 2) =
          441 * ((352 / ((q : ℝ) / R) ^ 2) * rhoStarConst .d2) by ring,
          show 441 * 352 * rhoStarConst .d2 * (1 / c ^ 2) = 441 * 352 * rhoStarConst .d2 / c ^ 2 by ring]
      have h2 : 441 * 352 * rhoStarConst .d2 / c ^ 2 ≤ 1 / (4 * w * c) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hc_pos) (mul_pos (mul_pos (by norm_num) hw0) hc_pos)]
        have := mul_le_mul_of_nonneg_right hc_D352 hc_pos.le
        nlinarith only [this, hρ_pos, hw0, hc_pos]
      rw [hB_D_eq]
      linarith only [h1, h2, show 1 / (2 * w * c) / 2 = 1 / (4 * w * c) by ring]
    have hmain_err : 441 * (ε_ref + err_unit + δ' * C_kin_ref +
        (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) *
          ((partLossConst / τ ^ 2) * ((l₁ : ℝ) / R) ^ 2 * C_kin_ref) +
        |R ^ 2 * m - R ^ 2 * μ| * rhoStarConst .d2 +
        (step1ExConst2D * (τ + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) + 8 / (L : ℝ)) +
        δ_rem * C_kin_ref + 2 * δ_rem * rhoStarConst .d2) ≤ B_D_target / 2 := by
      linarith only [hε_ref_err, hδ'_kin, hloss_lg', hm_μ_err, hs1_lg_err, hrem_err, herr_D, herr_unit_pos]
    have hcoef_D : 441 * (ε_ref + err_unit + δ' * C_kin_ref +
        (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) *
          ((partLossConst / τ ^ 2) * ((l₁ : ℝ) / R) ^ 2 * C_kin_ref) +
        |R ^ 2 * m - R ^ 2 * μ| * rhoStarConst .d2 +
        (step1ExConst2D * (τ + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) + 8 / (L : ℝ)) +
        δ_rem * C_kin_ref + 2 * δ_rem * rhoStarConst .d2 +
        (352 / ((q : ℝ) / R) ^ 2) * rhoStarConst .d2) ≤ B_D_target := by
      linarith only [hmain_err, h352_err]
    exact hper.trans (mul_le_mul_of_nonneg_right hcoef_D hV_nn)
  have hc_nuD : c * nuD2D p₁ l₁ q W R Φ ≤ 1 / (2 * w) := by
    have h1 := mul_le_mul_of_nonneg_left hnuD_le hc_pos.le
    have h2 : c * B_D_target = 1 / (2 * w) := by rw [hB_D_eq]; field_simp [hc_pos.ne', hw0.ne']
    linarith only [h1, h2]
  -- 3. Prove `nuEmpty2D p l q K τ η Φ ≤ 16 * b`
  have hnuEmpty : nuEmpty2D p l q K τ η Φ ≤ 16 * b := by
    have hbad_emp : nuBad2D p l q K τ η Φ / rhoStarConst .d2 ≤ 2 * b :=
      (div_le_iff₀ hρ_pos).mpr (hnuBad_le.trans hB_bad_le2)
    exact nuEmpty2D_le_of_sector hJ hRJ hR0 hw1 hb hb8 hη hq_pos hp h2lL D.divides
      K hkq hk0 hΦ_unit hΦ_sec hη_emp hbad_emp hV_big
  -- 4. Boundary empty-cell sum bound from `GlueRef2D.empty_sum_bound_2d`
  have hw3 : w ≤ 3 * ((q : ℝ) / R) := by linarith only [hqIcc.1, hc_1000, hw1]
  have hempty_g := hempty (p₁ := p₁) (l₁ := l₁) (τ := τ) (C₂ := C₂)
    D W K hp h2l u g hJ hRJ hR0 hw1 hw3 hb.le hη.le h2η_b hr hrM hg hunit
  -- 5. Apply `Prop_6_1_Dyadic` (`h61L`) on `O_r` and translate `surfaceEnergy` → `localGrand`, `Z` ↔ `univ`!
  let O_r := Absorb.outerRegion .d2 L q u r
  let QO := surfaceCubes .d2 q O_r
  let s₁ := (q : ℝ) / R
  let Z := Outside.nonVoidZone .d2 L q u
  let π_I := Exterior.law hq p l O_r
  have hO_union : ∃ S_O ⊆ corners .d2 L q, O_r = S_O.biUnion (cube q) :=
    ⟨Absorb.outerCorners .d2 L q u r, Finset.filter_subset _ _, rfl⟩
  have hsurf_O : SurfaceLaw .d2 R w 10 q O_r π_I :=
    Exterior.shape D hp hgeo.fine_small hgeo.surface u r
  have hpL_w2 : p_L ≤ 1 / w ^ 2 := by
    linarith only [hpL_le, hpress_lt, hε_ref_w,
      show 1 / (2 * w ^ 2) + 1 / (2 * w ^ 2) = 1 / w ^ 2 by ring]
  have h61_main := h61L hEven D.divides heq31_pt K hkq hk0 p p₁ hp hp₁ O_r hO_union hsurf_O
    m p_L ε_ref hm_61 hpL_w2 hε_ref_pos.le hε_ref_le1 hleast g Φ hunit hΦ_unit hΦ_pL
  -- Expected volume `π_I.mean (vol .d2 R) = vol .d2 R O_r`
  have hmean_vol : π_I.mean (fun I => vol .d2 R I) = vol .d2 R O_r :=
    CellSurface.section8Law_mean_vol (d := .d2) hp h2lL R (quarticShiftWeights_valid Dim.d2.toNat hq) O_r
  -- `surfaceEnergy ≤ localGrand`
  have hsurf_le_loc : π_I.mean (fun I => surfaceEnergy .d2 R (R ^ 2 * m) I g) ≤
      π_I.mean (fun I => localGrand .d2 R (R ^ 2 * m) I g) :=
    π_I.mean_le fun I _ => WeakExchange.surface_le_local .d2 hL4 hR0 (R ^ 2 * m) g I
  -- `(-p_L) * vol O_r ≥ -(R² * R² * p_site) * vol O_r - ε_ref * vol univ`
  have hvol_O_le : vol .d2 R O_r ≤ vol .d2 R (Finset.univ : Region .d2 L) := by
    unfold vol
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ _)))
      (pow_nonneg hR0.le _)
  have hvol_O_nn : 0 ≤ vol .d2 R O_r := vol_nonneg_2d hR0.le O_r
  have hvol_univ_nn : 0 ≤ vol .d2 R (Finset.univ : Region .d2 L) := vol_nonneg_2d hR0.le _
  have hpL_vol : -(R ^ 2 * R ^ Dim.d2.toNat * pressure (energy .d2 J) (cutoff .d2 J (8 * b)) m) * vol .d2 R O_r -
      ε_ref * vol .d2 R (Finset.univ : Region .d2 L) ≤ (-p_L) * vol .d2 R O_r := by
    have h1 : (-p_L) * vol .d2 R O_r ≥
        -(R ^ 2 * R ^ Dim.d2.toNat * pressure (energy .d2 J) (cutoff .d2 J (8 * b)) m + ε_ref) * vol .d2 R O_r := by
      nlinarith only [hpL_le, hvol_O_nn]
    have h2 : ε_ref * vol .d2 R O_r ≤ ε_ref * vol .d2 R (Finset.univ : Region .d2 L) :=
      mul_le_mul_of_nonneg_left hvol_O_le hε_ref_pos.le
    linarith only [h1, h2]
  -- Exact agreement on `QO` between `Z` and `Finset.univ` for `vEmptyNoRead2D` and `gamma2D_phys`
  have h1000_q : 1000 * w * R ≤ (q : ℝ) := by
    have := mul_le_mul_of_nonneg_right hc_1000 hR0.le
    linarith only [this, hq_ge_c]
  have hvE_eq : ∑ Q ∈ QO, vEmptyNoRead2D p l q K τ η Finset.univ g Q =
      ∑ Q ∈ QO, vEmptyNoRead2D p l q K τ η Z g Q :=
    Finset.sum_congr rfl fun Q hQ =>
      (vEmptyNoRead2D_eq_univ_on_QO D K hp h2l hR0 hw0 h1000_q hr hrM hg hQ).symm
  have hgam_eq : ∑ Q ∈ QO, min (gamma2D_phys p p₁ l l₁ q W K τ η C₂ Finset.univ g Q) (s₁ ^ 2) =
      ∑ Q ∈ QO, min (betaNoRead2D p l q K τ η Z g Q +
        max 0 (Absorb.cubeKinetic .d2 R q g Q - C₂ * s₁ ^ 2) +
        D_pos_phys p₁ l₁ q W R g Q) (s₁ ^ 2) := by
    refine Finset.sum_congr rfl fun Q hQ => ?_
    unfold gamma2D_phys
    rw [← betaNoRead2D_eq_univ_on_QO D K hp h2l hR0 hw0 h1000_q hr hrM hg hQ]
  -- Monotonicity in `Cw_61 ≤ c` for `nuBad2D`, `nuD2D`, and `∑ min (γ₂ Q) (s₁²)`
  have hnuB_nn : 0 ≤ nuBad2D p l q K τ η Φ := by
    unfold nuBad2D Law.mean partSingleMean2D Outside.untruncBadCharge
    exact Finset.sum_nonneg fun a _ => mul_nonneg ((Outside.unifSiteLaw .d2 L).nonnegative a)
      (div_nonneg (Finset.sum_nonneg fun P _ => mul_nonneg ((uniformLaw _).nonnegative P)
        (integral_nonneg fun ω => mul_nonneg (partSpinLabelWeight_nonneg P _ ω)
          (Finset.sum_nonneg fun z _ => by
            split_ifs
            · exact add_nonneg zero_le_one (Finset.sum_nonneg fun x _ => Absorb.site_diag_nonneg _ x)
            · exact le_rfl)))
        (sq_nonneg _))
  have hnuD_nn : 0 ≤ nuD2D p₁ l₁ q W R Φ := by
    unfold nuD2D Law.mean
    exact Finset.sum_nonneg fun a _ => mul_nonneg ((Outside.unifSiteLaw .d2 L).nonnegative a)
      (div_nonneg (D_pos_phys_nonneg p₁ l₁ q W R _ 0) (sq_nonneg _))
  have hmin_nn : 0 ≤ ∑ Q ∈ QO, min (betaNoRead2D p l q K τ η Z g Q +
      max 0 (Absorb.cubeKinetic .d2 R q g Q - C₂ * s₁ ^ 2) +
      D_pos_phys p₁ l₁ q W R g Q) (s₁ ^ 2) := by
    refine Finset.sum_nonneg fun Q _ => le_min ?_ (sq_nonneg s₁)
    linarith only [betaNoRead2D_nonneg p l q K τ η Z g Q,
      le_max_left (0 : ℝ) (Absorb.cubeKinetic .d2 R q g Q - C₂ * s₁ ^ 2),
      D_pos_phys_nonneg p₁ l₁ q W R g Q]
  have hs1_pos : 0 < s₁ := div_pos (Nat.cast_pos.mpr hq_pos) hR0
  have hCw_mono1 : (a / w + a * nuEmpty2D p l q K τ η Φ + Cw_61 * nuBad2D p l q K τ η Φ +
      Cw_61 * nuD2D p₁ l₁ q W R Φ) * s₁ * (QO.card : ℝ) ≤
      (a / w + a * nuEmpty2D p l q K τ η Φ + c * nuBad2D p l q K τ η Φ +
      c * nuD2D p₁ l₁ q W R Φ) * s₁ * (QO.card : ℝ) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hs1_pos.le) (Nat.cast_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right hc_Cw61 hnuB_nn, mul_le_mul_of_nonneg_right hc_Cw61 hnuD_nn]
  have hCw_mono2 : (Cw_61 / s₁) * (∑ Q ∈ QO, min (betaNoRead2D p l q K τ η Z g Q +
      max 0 (Absorb.cubeKinetic .d2 R q g Q - C₂ * s₁ ^ 2) +
      D_pos_phys p₁ l₁ q W R g Q) (s₁ ^ 2)) ≤
      (c / s₁) * (∑ Q ∈ QO, min (betaNoRead2D p l q K τ η Z g Q +
      max 0 (Absorb.cubeKinetic .d2 R q g Q - C₂ * s₁ ^ 2) +
      D_pos_phys p₁ l₁ q W R g Q) (s₁ ^ 2)) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc_Cw61 hs1_pos.le) hmin_nn
  have h2ε_V : 2 * ε_ref * vol .d2 R (Finset.univ : Region .d2 L) ≤
      ξ * vol .d2 R (Finset.univ : Region .d2 L) :=
    mul_le_mul_of_nonneg_right hε_ref_ξ hvol_univ_nn
  refine ⟨Φ, hΦ_unit, hnuEmpty, hc_nuBad, hc_nuD, hempty_g, ?_⟩
  change (-p_L) * π_I.mean (fun I => vol .d2 R I) -
      ε_ref * vol .d2 R (Finset.univ : Region .d2 L) -
      (a / w + a * nuEmpty2D p l q K τ η Φ + Cw_61 * nuBad2D p l q K τ η Φ +
        Cw_61 * nuD2D p₁ l₁ q W R Φ) * s₁ * (QO.card : ℝ) -
      (a / s₁) * (∑ Q ∈ QO, vEmptyNoRead2D p l q K τ η Finset.univ g Q) -
      (Cw_61 / s₁) * (∑ Q ∈ QO, min (gamma2D_phys p p₁ l l₁ q W K τ η C₂ Finset.univ g Q) (s₁ ^ 2)) ≤
    π_I.mean (fun I => surfaceEnergy .d2 R (R ^ 2 * m) I g) at h61_main
  rw [hmean_vol, hvE_eq, hgam_eq] at h61_main
  change -(R ^ 2 * R ^ Dim.d2.toNat * pressure (energy .d2 J) (cutoff .d2 J (8 * b)) m) * vol .d2 R O_r -
      ξ * vol .d2 R (Finset.univ : Region .d2 L) -
      (a / w + a * nuEmpty2D p l q K τ η Φ + c * nuBad2D p l q K τ η Φ +
        c * nuD2D p₁ l₁ q W R Φ) * s₁ * (QO.card : ℝ) -
      (a / s₁) * (∑ Q ∈ QO, vEmptyNoRead2D p l q K τ η Z g Q) -
      (c / s₁) * (∑ Q ∈ QO, min (betaNoRead2D p l q K τ η Z g Q +
        max 0 (Absorb.cubeKinetic .d2 R q g Q - C₂ * s₁ ^ 2) +
        D_pos_phys p₁ l₁ q W R g Q) (s₁ ^ 2)) ≤
    π_I.mean (fun I => localGrand .d2 R (R ^ 2 * m) I g)
  linarith only [h61_main, hsurf_le_loc, hpL_vol, hCw_mono1, hCw_mono2, h2ε_V]

/-- The gluing theorem from `Statements2D.Theorem_3_1_Physical α`, the case
`a₃₁ = 1 / (π - 1) - α`. -/
theorem gluing_at_balanced_scale_2d_of_dyadic {α c₀ : ℝ}
    (hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1 / 100) (hα : alphaMin2D ≤ α) (hα_lt : α < alphaMax2D)
    (h31 : Theorem_3_1_Physical α)
    (h61 : Prop61Frame.Prop_6_1_Dyadic α c₀)
    {H_T cT b₀ cp : ℝ} (_hHT : 0 < H_T) (hcT : 0 < cT) (_hb₀ : 0 < b₀) (_hb₈ : b₀ ≤ 1 / 8)
    {s : ℕ → ℝ → ℕ}
    (hs : ∀ n : ℕ, 1 ≤ n →
      Balanced.SlowScale n (s n) ∧ Tendsto (s n) atTop atTop ∧
      Tendsto (fun R : ℝ => ((2 ^ n * s n R : ℕ) : ℝ) / R) atTop (𝓝 0) ∧
      (∀ R, ∃ m : ℕ, s n R = 2 ^ m) ∧
      Tendsto (fun R : ℝ => R ^ 2 * Balanced.balancedMu .d2 R n (s n R)) atTop (𝓝 (kappaConst .d2)) ∧
      Tendsto (fun R : ℝ => R ^ Dim.d2.toNat * fermiRho .d2 n (s n R) (Balanced.balancedMu .d2 R n (s n R)))
        atTop (𝓝 (rhoStarConst .d2)))
    (hbud : ∀ b : ℝ, 0 < b → b ≤ b₀ → ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ η w : ℝ, 0 < η → η ≤ η₀ → 1 ≤ w →
      ∃ c_cell S_bud : ℝ, 0 < c_cell ∧ 1 ≤ S_bud ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ᶠ R : ℝ in atTop, ∀ (μ : ℝ) (W : Window), W.n = n → W.s = s n R →
        1 - thetaVal .d2 ≤ W.α → balanced .d2 R μ W.n W.s →
      ∀ q : ℕ, 0 < q → S_bud ≤ (q : ℝ) / R → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (K : Cells .d2 L R w) (D : Grid .d2 L q),
        K.offset = 0 → ∀ (C : ℝ), (3 : ℝ) ^ Dim.d2.toNat * H_T ≤ C →
        ∀ (ι : Type), CubeBudget D W (fun _ : ι => K) μ η C b cT cp c_cell ε
          (fun p => Period.budget p K W μ η H_T c_cell q)) :
    ∃ H B C_nb : ℝ, 1 ≤ H ∧ 0 ≤ B ∧ 0 ≤ C_nb ∧
      ∀ C₂ : ℝ, H ≤ C₂ → ∃ a : ℝ, 1 ≤ a ∧
        ∀ b : ℝ, 0 < b → b ≤ b₀ → b < 1 / 8 → ∀ w : ℝ, a ≤ w →
        ∃ ρ η₀ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 < η₀ ∧
        ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ c : ℝ, 1000 * w ≤ c ∧
        ∃ n_glue : ℕ, 1 ≤ n_glue ∧ c ≤ (n_glue : ℝ) ∧
        ∀ M : ℕ, 20 ≤ M → ∀ S : ℝ, c ≤ S →
        ∀ n : ℕ, n_glue ≤ n →
        ∀ ε_τ : ℝ, 0 < ε_τ → ∃ τ_glue : ℝ, 0 < τ_glue ∧ τ_glue ≤ ε_τ ∧
        ∀ τ : ℝ, 0 < τ → τ ≤ τ_glue →
        ∀ᶠ R : ℝ in atTop,
          let l := smallCellSide2D R;
          let l₁ := largeCellSide2D R c₀ w;
          ∀ {J m : ℝ}, 0 < J → R = polaronR .d2 (4 / J) →
            Supports (energy .d2 J) (cutoff .d2 J (8 * b)) m →
          ∀ (q : ℕ) (hq : 2 ≤ q), CorrectPeriod R ρ q → (q : ℝ) / R ∈ Set.Icc c S →
            NoReadGeometry2D R w q l l₁ →
          ∀ (W : Window), W.n = n → W.s = s n R → W.α = α → W.δ = 1 / 16 →
          ∀ ξ : ℝ, 0 < ξ →
          ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
          ∀ (D : Grid .d2 L q) (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
          ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
          ∀ h ≤ torusSites .d2 L, ∀ (u : Sites .d2 L → Kind) (g : Wave .d2 L),
            sector .d2 L h g → D.allowed J b M u g → nsq g = 1 →
          ∀ r : ℕ, 10 ≤ r → r + 10 ≤ M →
            let O_r := Absorb.outerRegion .d2 L q u r;
            let QO := surfaceCubes .d2 q O_r;
            let B_r := Absorb.collarBoundary .d2 q O_r;
            let s₁ := (q : ℝ) / R;
            let Z := Outside.nonVoidZone .d2 L q u;
            let β := betaNoRead2D p l q K τ η Z g;
            let V_empty := vEmptyNoRead2D p l q K τ η Z g;
            let γ₂ := fun z => β z + max 0 (Absorb.cubeKinetic .d2 R q g z - C₂ * s₁ ^ 2) +
              D_pos_phys p₁ l₁ q W R g z;
            let p_site := pressure (energy .d2 J) (cutoff .d2 J (8 * b)) m;
            let π_I := Exterior.law hq p l O_r;
            ∃ Φ : Wave .d2 L, nsq Φ = 1 ∧
              nuEmpty2D p l q K τ η Φ ≤ 16 * b ∧
              c * nuBad2D p l q K τ η Φ ≤ 1 / (2 * w) ∧
              c * nuD2D p₁ l₁ q W R Φ ≤ 1 / (2 * w) ∧
              (∑ Q ∈ QO, V_empty Q ≤
                B * b * s₁ ^ 2 * (B_r.card : ℝ) + C_nb * ∑ Q ∈ B_r, min (γ₂ Q) (s₁ ^ 2)) ∧
              (-(R ^ 2 * R ^ Dim.d2.toNat * p_site) * vol .d2 R O_r -
                ξ * vol .d2 R (Finset.univ : Region .d2 L) -
                (a / w + a * nuEmpty2D p l q K τ η Φ + c * nuBad2D p l q K τ η Φ +
                  c * nuD2D p₁ l₁ q W R Φ) * s₁ * (QO.card : ℝ) -
                (a / s₁) * (∑ Q ∈ QO, V_empty Q) -
                (c / s₁) * (∑ Q ∈ QO, min (γ₂ Q) (s₁ ^ 2)) ≤
                π_I.mean (fun I => localGrand .d2 R (R ^ 2 * m) I g)) := by
  have hα2_gt : α < 1 / (Real.pi - 1) := by
    have hlt : α < 0.875 / 1.875 := by simpa [alphaMax2D, HubbardPlane.alpha2] using hα_lt
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hpi1 : (0 : ℝ) < Real.pi - 1 := by linarith [Real.pi_gt_three]
    have hfrac : (0.875 : ℝ) / 1.875 < 1 / (Real.pi - 1) := by
      rw [div_lt_div_iff₀ (by norm_num) hpi1]; linarith
    linarith
  exact gluing_at_balanced_scale_2d_of_dyadic_coeff hc₀ _hc₀1 hα hα_lt
    (sub_pos.mpr hα2_gt) (theorem_3_1_coeff_of_physical h31) h61 _hHT hcT _hb₀ _hb₈ hs hbud

/-- The same gluing theorem from the general statement `Statements2D.Prop_6_1_General α c₀`, which
contains the dyadic one. -/
theorem gluing_at_balanced_scale_2d {α c₀ : ℝ}
    (hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1 / 100) (hα : alphaMin2D ≤ α) (hα_lt : α < alphaMax2D)
    (h31 : Theorem_3_1_Physical α)
    (h61 : Prop_6_1_General α c₀)
    {H_T cT b₀ cp : ℝ} (_hHT : 0 < H_T) (hcT : 0 < cT) (_hb₀ : 0 < b₀) (_hb₈ : b₀ ≤ 1 / 8)
    {s : ℕ → ℝ → ℕ}
    (hs : ∀ n : ℕ, 1 ≤ n →
      Balanced.SlowScale n (s n) ∧ Tendsto (s n) atTop atTop ∧
      Tendsto (fun R : ℝ => ((2 ^ n * s n R : ℕ) : ℝ) / R) atTop (𝓝 0) ∧
      (∀ R, ∃ m : ℕ, s n R = 2 ^ m) ∧
      Tendsto (fun R : ℝ => R ^ 2 * Balanced.balancedMu .d2 R n (s n R)) atTop (𝓝 (kappaConst .d2)) ∧
      Tendsto (fun R : ℝ => R ^ Dim.d2.toNat * fermiRho .d2 n (s n R) (Balanced.balancedMu .d2 R n (s n R)))
        atTop (𝓝 (rhoStarConst .d2)))
    (hbud : ∀ b : ℝ, 0 < b → b ≤ b₀ → ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ η w : ℝ, 0 < η → η ≤ η₀ → 1 ≤ w →
      ∃ c_cell S_bud : ℝ, 0 < c_cell ∧ 1 ≤ S_bud ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ᶠ R : ℝ in atTop, ∀ (μ : ℝ) (W : Window), W.n = n → W.s = s n R →
        1 - thetaVal .d2 ≤ W.α → balanced .d2 R μ W.n W.s →
      ∀ q : ℕ, 0 < q → S_bud ≤ (q : ℝ) / R → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (K : Cells .d2 L R w) (D : Grid .d2 L q),
        K.offset = 0 → ∀ (C : ℝ), (3 : ℝ) ^ Dim.d2.toNat * H_T ≤ C →
        ∀ (ι : Type), CubeBudget D W (fun _ : ι => K) μ η C b cT cp c_cell ε
          (fun p => Period.budget p K W μ η H_T c_cell q)) :
    ∃ H B C_nb : ℝ, 1 ≤ H ∧ 0 ≤ B ∧ 0 ≤ C_nb ∧
      ∀ C₂ : ℝ, H ≤ C₂ → ∃ a : ℝ, 1 ≤ a ∧
        ∀ b : ℝ, 0 < b → b ≤ b₀ → b < 1 / 8 → ∀ w : ℝ, a ≤ w →
        ∃ ρ η₀ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 < η₀ ∧
        ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ c : ℝ, 1000 * w ≤ c ∧
        ∃ n_glue : ℕ, 1 ≤ n_glue ∧ c ≤ (n_glue : ℝ) ∧
        ∀ M : ℕ, 20 ≤ M → ∀ S : ℝ, c ≤ S →
        ∀ n : ℕ, n_glue ≤ n →
        ∀ ε_τ : ℝ, 0 < ε_τ → ∃ τ_glue : ℝ, 0 < τ_glue ∧ τ_glue ≤ ε_τ ∧
        ∀ τ : ℝ, 0 < τ → τ ≤ τ_glue →
        ∀ᶠ R : ℝ in atTop,
          let l := smallCellSide2D R;
          let l₁ := largeCellSide2D R c₀ w;
          ∀ {J m : ℝ}, 0 < J → R = polaronR .d2 (4 / J) →
            Supports (energy .d2 J) (cutoff .d2 J (8 * b)) m →
          ∀ (q : ℕ) (hq : 2 ≤ q), CorrectPeriod R ρ q → (q : ℝ) / R ∈ Set.Icc c S →
            NoReadGeometry2D R w q l l₁ →
          ∀ (W : Window), W.n = n → W.s = s n R → W.α = α → W.δ = 1 / 16 →
          ∀ ξ : ℝ, 0 < ξ →
          ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
          ∀ (D : Grid .d2 L q) (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
          ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
          ∀ h ≤ torusSites .d2 L, ∀ (u : Sites .d2 L → Kind) (g : Wave .d2 L),
            sector .d2 L h g → D.allowed J b M u g → nsq g = 1 →
          ∀ r : ℕ, 10 ≤ r → r + 10 ≤ M →
            let O_r := Absorb.outerRegion .d2 L q u r;
            let QO := surfaceCubes .d2 q O_r;
            let B_r := Absorb.collarBoundary .d2 q O_r;
            let s₁ := (q : ℝ) / R;
            let Z := Outside.nonVoidZone .d2 L q u;
            let β := betaNoRead2D p l q K τ η Z g;
            let V_empty := vEmptyNoRead2D p l q K τ η Z g;
            let γ₂ := fun z => β z + max 0 (Absorb.cubeKinetic .d2 R q g z - C₂ * s₁ ^ 2) +
              D_pos_phys p₁ l₁ q W R g z;
            let p_site := pressure (energy .d2 J) (cutoff .d2 J (8 * b)) m;
            let π_I := Exterior.law hq p l O_r;
            ∃ Φ : Wave .d2 L, nsq Φ = 1 ∧
              nuEmpty2D p l q K τ η Φ ≤ 16 * b ∧
              c * nuBad2D p l q K τ η Φ ≤ 1 / (2 * w) ∧
              c * nuD2D p₁ l₁ q W R Φ ≤ 1 / (2 * w) ∧
              (∑ Q ∈ QO, V_empty Q ≤
                B * b * s₁ ^ 2 * (B_r.card : ℝ) + C_nb * ∑ Q ∈ B_r, min (γ₂ Q) (s₁ ^ 2)) ∧
              (-(R ^ 2 * R ^ Dim.d2.toNat * p_site) * vol .d2 R O_r -
                ξ * vol .d2 R (Finset.univ : Region .d2 L) -
                (a / w + a * nuEmpty2D p l q K τ η Φ + c * nuBad2D p l q K τ η Φ +
                  c * nuD2D p₁ l₁ q W R Φ) * s₁ * (QO.card : ℝ) -
                (a / s₁) * (∑ Q ∈ QO, V_empty Q) -
                (c / s₁) * (∑ Q ∈ QO, min (γ₂ Q) (s₁ ^ 2)) ≤
                π_I.mean (fun I => localGrand .d2 R (R ^ 2 * m) I g)) :=
  gluing_at_balanced_scale_2d_of_dyadic hc₀ _hc₀1 hα hα_lt h31
    (Prop61Frame.prop_6_1_dyadic_of_general h61) _hHT hcT _hb₀ _hb₈ hs hbud

end GluingOfCubeBudgets

end SquareTJ.GlueLaw2D
