-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Exterior2D
public import SquareTJ.Statements2D
public import SquareTJ.NoReadLaw2D
public import SquareTJ.ReductionLaw2D
public import SquareTJ.GlueLaw2D
public import WeakExchange.AbsorbBudget
public import WeakExchange.ExteriorAssembly
import Mathlib

/-!
# End-to-end 2D exterior assembly (`SquareTJ.Assembly2D`)

Planar (`d = .d2`) analogue of `WeakExchange.ExteriorAssembly`: constructs `Section7Package2D`
and proves all four headline results of the paper
(`Proposition_2_1`, `Theorems_1_1_and_1_3`, `Theorem_1_1`, `Corollary_1_2`) using the exact
physical the paper interfaces from `SquareTJ.Statements2D` (zero `readings R` dependency):
1. `WeakExchange.Absorb.torus_cube_budgets .d2` (Section 6 torus cube budgets at `n = max n_red n_glue`
   and eq. `(3.1)` slow scales `s n`),
2. `Statements2D.NoReadSpinLaw2D` (Section 7.1 no-reading 50/50 small+large `[J] §8.1` `PartDraw`
   spin-label law with both `X.Cubes` and `X.ExactCosts`, NO `readWave`/`readings`),
3. `WeakExchange.Exterior.aligned_cells .d2` (aligned cells dividing any correct period),
4. `WeakExchange.Exterior.shape` & `snapped_loc` (Section 8 quartic random surfaces),
5. `SquareTJ.Exterior2D.join_radius_2D` (gluing + reduction + one-body collar join),
6. `SquareTJ.Leaf2D.prop_2_1_of_section7` & `SquareTJ.Main` (Section 8 → Theorems 1.1, 1.3 & Cor. 1.2),

conditional ONLY on:
* `Statements2D.Reduction2DEstimate2D α c₀` (Proposition 7.2 with 50/50 `PartDraw` mixture,
  `X.Cubes ∧ X.ExactCosts`, `n₀ ≥ δ⁻³`, `τ₀ ≤ δ`, and physical `D_pos_phys`),
* `Statements2D.Gluing2DEstimate2D α c₀` (Propositions 6.1 & 7.3 with `n₀ ≥ C_w`, `Eq31Scales`,
  physical `D_pos_phys`, and signed fermionic translated reference state `Φ`), and
* `WeakExchange.OneBodyLaw .d2` (cited `[J]`, Prop. 15.1, taken strictly as an explicit typed
  hypothesis, never an external postulate),
with `Statements2D.NoReadSpinLaw2D c₀` completely proved and discharged via
`SquareTJ.NoReadLaw2D.noReadSpinLaw2D`!
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Assembly2D

open Filter Topology WeakExchange WeakExchange.Absorb WeakExchange.Exterior CellSurface
open SquareTJ SquareTJ.Leaf2D SquareTJ.OneBody2D SquareTJ.Glue2D SquareTJ.Exterior2D
open SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface
open scoped BigOperators

/-! ### 2D no-reading two-size geometry (zero `readings R` dependency) and aligned cells -/

lemma noread_geometry_2D {R c₀ w S : ℝ} {q : ℕ}
    (hc₀ : 0 < c₀) (hR : 1600 ≤ R) (hRw : 1600 * w / c₀ ≤ R) (hw : 1 ≤ w)
    (hr : 2 ≤ root R) (hrS : 2 * S ≤ root R)
    (hq : 1000 * w ≤ (q : ℝ) / R) (hS : (q : ℝ) / R ≤ S) :
    NoReadGeometry2D R w q (smallCellSide2D R) (largeCellSide2D R c₀ w) := by
  have hp : 0 < R := by linarith
  have hw0 : 0 < w := by linarith
  have ht : 0 < root R := by linarith
  have h1 : 1 ≤ root R := by linarith
  have hcb := ceil_bounds h1 9
  have hl : 1 ≤ smallCellSide2D R := by
    unfold smallCellSide2D Exterior.side
    exact_mod_cast (one_le_pow₀ h1).trans hcb.1
  have hside_ratio : (smallCellSide2D R : ℝ) / R ≤ 2 / root R := by
    unfold smallCellSide2D Exterior.side
    rw [div_le_div_iff₀ hp ht]
    have hpow : root R ^ 20 = R := root_pow hp.le
    have h10 : root R ^ 9 * root R = root R ^ 10 := by ring
    have h10_le : root R ^ 10 ≤ root R ^ 20 := pow_le_pow_right₀ h1 (by norm_num)
    calc (⌈root R ^ 9⌉₊ : ℝ) * root R ≤ (2 * root R ^ 9) * root R :=
          mul_le_mul_of_nonneg_right hcb.2 ht.le
      _ = 2 * (root R ^ 10) := by ring
      _ ≤ 2 * (root R ^ 20) := by linarith
      _ = 2 * R := by rw [hpow]
  have hsqrt_pos : 0 < Real.sqrt (w * R / c₀) := Real.sqrt_pos.mpr (by positivity)
  have hceil1 : 1 ≤ ⌈Real.sqrt (w * R / c₀)⌉₊ := Nat.one_le_ceil_iff.mpr hsqrt_pos
  have hl₁ : 1 ≤ largeCellSide2D R c₀ w := by
    unfold largeCellSide2D; omega
  have hlo : (smallCellSide2D R : ℝ) ≤ R := by
    have := hside_ratio.trans (div_le_one_of_le₀ hr ht.le)
    linarith [(div_le_iff₀ hp).mp this]
  have hsqrt_le : Real.sqrt (w * R / c₀) ≤ R / 40 := by
    have hsq : w * R / c₀ ≤ (R / 40) ^ 2 := by
      have h1' : 1600 * (w / c₀) ≤ R := by linarith [show 1600 * w / c₀ = 1600 * (w / c₀) by ring]
      have h2' := mul_le_mul_of_nonneg_right h1' hp.le
      nlinarith [show 1600 * (w / c₀) * R = 1600 * (w * R / c₀) by ring]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hlo₁ : (largeCellSide2D R c₀ w : ℝ) ≤ R := by
    unfold largeCellSide2D
    push_cast
    have hc : (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) ≤ Real.sqrt (w * R / c₀) + 1 :=
      (Nat.ceil_lt_add_one hsqrt_pos.le).le
    linarith
  have hhi : 1000 * w * R ≤ (q : ℝ) := (le_div_iff₀ hp).mp hq
  have hR' : R ≤ w * R := le_mul_of_one_le_left hp.le hw
  refine ⟨hl, hl₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (by linarith : 8 * (smallCellSide2D R : ℝ) ≤ q)
  · exact_mod_cast (by linarith : 8 * (largeCellSide2D R c₀ w : ℝ) ≤ q)
  · unfold loopLen Dim.toNat
    push_cast
    linarith
  · unfold loopLen Dim.toNat
    push_cast
    linarith
  · linarith
  · refine (mul_le_mul hside_ratio hS (by positivity) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ ht]
    linarith

lemma aligned_eventually_2D {w ρ : ℝ} (hw : 0 < w) (hρ : 0 < ρ) (S : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ {L q : ℕ} [NeZero L], w ≤ (q : ℝ) / R → (q : ℝ) / R ≤ S →
      CorrectPeriod R ρ q → q ∣ L →
      ∃ K : Cells .d2 L R w, K.k ∣ q ∧ K.offset = 0 := by
  filter_upwards [eventually_ge_atTop (8 * S / w / ρ), eventually_gt_atTop (0 : ℝ)] with R h hr
  intro L q _ hlo hhi hp hl
  exact aligned_cells .d2 hr hw hlo hhi (by rw [mul_comm ρ]; exact (div_le_iff₀ hρ).mp h) hp hl

/-! ### Main 2D exterior assembly theorem (`B1–B3` fixed: `PartDraw` 50/50, `ExactCosts`, `n = max`, `τ ≤ δ`, `D_pos_phys`) -/

set_option maxHeartbeats 1600000 in
private theorem package_of_balanced_2D {α c₀ : ℝ}
    (hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1 / 100) (hα : alphaMin2D ≤ α) (hα_lt : α < alphaMax2D)
    (hred2 : Reduction2DEstimate2D α c₀)
    {H_T cT b₀ cp : ℝ} (_hHT : 0 < H_T) (hcT : 0 < cT) (hb₀ : 0 < b₀) (hb₈ : b₀ ≤ 1 / 8) (hcp : 0 < cp)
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
          (fun p => Period.budget p K W μ η H_T c_cell q))
    (hglue_bal :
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
                  π_I.mean (fun I => localGrand .d2 R (R ^ 2 * m) I g)))
    (hone2 : ∀ C₂ : ℝ, 1 ≤ C₂ → OneBodyLaw .d2 α (1 / 16) 10 C₂) :
    Nonempty Section7Package2D := by
  have hα1 : α ≤ 1 := by
    have : α < 0.875 / 1.875 := by simpa [alphaMax2D, HubbardPlane.alpha2] using hα_lt
    linarith
  have hα_th : 1 - thetaVal .d2 ≤ α := by
    have : (0.466 : ℝ) ≤ α := hα
    norm_num [thetaVal]; linarith
  have hα_pos : 0 < α := by
    have : (0.466 : ℝ) ≤ α := hα
    linarith
  obtain ⟨B', C', hB', hC', hjoin⟩ := join_radius_2D
  obtain ⟨C_red1, C_red2, C_red3, c_D, hCred1, hCred2, hCred3, hcD, hred⟩ := hred2
  obtain ⟨H_m, B, C_nb, hHm, hB, hCnb, hmany⟩ := hglue_bal
  let H₀ : ℝ := max H_m ((3 : ℝ) ^ Dim.d2.toNat * H_T)
  have hH₀ : 1 ≤ H₀ := hHm.trans (le_max_left _ _)
  refine ⟨⟨b₀ / 2, cT, cp, 10, H₀, 2, C_red1, C_red2, C_red3, c_D,
    by positivity, by linarith, hcT, hcp, by norm_num, hH₀, by norm_num,
    hCred1, hCred2, hCred3, hcD, ?_⟩⟩
  intro C₂ hC₂
  have hC₂_ge1 : 1 ≤ C₂ := hH₀.trans hC₂
  have hthr : (3 : ℝ) ^ Dim.d2.toNat * H_T ≤ C₂ := (le_max_right _ _).trans hC₂
  obtain ⟨a, ha, hga⟩ := hmany C₂ ((le_max_left _ _).trans hC₂)
  obtain ⟨a', ha', hoa⟩ := hone2 (9 * C₂) (by linarith)
  let C₁ : ℝ := max (max a a') (max ((a + 1) * (1 + 16 + B)) (a' * (1 + B')))
  have h₁ : a ≤ C₁ := (le_max_left _ _).trans (le_max_left _ _)
  have h₁' : a' ≤ C₁ := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C₁, ha.trans h₁, ?_⟩
  intro b hb hb_lim w hw
  have hb8 : b < 1 / 8 := by linarith
  have hw1 : 1 ≤ w := (ha.trans h₁).trans hw
  have hw0 : 0 < w := zero_lt_one.trans_le hw1
  obtain ⟨ηT, hηT, hbt⟩ := hbud b hb (by linarith)
  obtain ⟨ρg, ηg, hρg, hρg', hηg, hgt⟩ := hga b hb (by linarith) hb8 w (h₁.trans hw)
  obtain ⟨ρo, hρo, hρo', ηo, hηo, hot⟩ := hoa w (h₁'.trans hw)
  refine ⟨max ρo ρg, min (min ηT ηg) (min ηo (b / 2)), lt_max_of_lt_left hρo,
    max_le hρo' hρg', by positivity, ?_⟩
  intro η hη he
  obtain ⟨h₀, h₀'⟩ := le_min_iff.mp he
  obtain ⟨c_cell, S₀, hc_cell, hS₀, hbt'⟩ := hbt η w hη (le_min_iff.mp h₀).1 hw1
  obtain ⟨c, hc, n_glue, hn_glue1, _, hgc⟩ := hgt η hη (le_min_iff.mp h₀).2
  obtain ⟨c', hc', hoc⟩ := hot η hη (le_min_iff.mp h₀').1
  have hηb : η ≤ b := by linarith [(le_min_iff.mp h₀').2]
  let Cw : ℝ := max (max c c') (2 * max (a * C_nb + c) (a' * C' * 3 ^ Dim.d2.toNat + c'))
  have hcw : c ≤ Cw := (le_max_left _ _).trans (le_max_left _ _)
  have hcw' : c' ≤ Cw := (le_max_right _ _).trans (le_max_left _ _)
  have hfees : Fees2D B C_nb B' C' a c a' c' C₁ Cw := by
    have hd : max (a * C_nb + c) (a' * C' * 3 ^ Dim.d2.toNat + c') ≤ Cw / 2 :=
      (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mpr (le_max_right _ _)
    exact ⟨(le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _),
      (le_max_left _ _).trans hd,
      (le_max_right _ _).trans hd⟩
  refine ⟨Cw, c_cell, S₀, hc.trans hcw, hc_cell, hS₀, ?_⟩
  intro M hM S hS δ_red δ_out δ_β hδ_red hδ_half hδ_out hδ_β
  have hcS : c ≤ S := hcw.trans ((le_max_right _ _).trans hS)
  have hcS' : c' ≤ S := hcw'.trans ((le_max_right _ _).trans hS)
  have h1000S : 1000 * w ≤ S := hc.trans hcS
  -- Choose `n = max n_red n_glue` (`≥ δ_red⁻³` and `≥ C_w`) and `τ = τ_glue ≤ τ_red ≤ δ_red`:
  obtain ⟨n_red, τ_red, hn_red1, _, hτ_red_pos, _, hred_nt⟩ :=
    hred C₂ hC₂_ge1 b hb hb8 w hw1 η hη M hM S h1000S δ_red hδ_red hδ_half
  let n : ℕ := max n_red n_glue
  have hn1 : 1 ≤ n := hn_red1.trans (le_max_left _ _)
  have hn_red_le : n_red ≤ n := le_max_left _ _
  have hn_glue_le : n_glue ≤ n := le_max_right _ _
  obtain ⟨hslow, hs_top, hstop, _, _, _⟩ := hs n hn1
  have heq31 : Eq31Scales (1 / 10) n (s n) :=
    eq31Scales_of_slowScale (by norm_num) hslow hs_top hstop
  obtain ⟨τ, hτ_pos, hτ_le_red, hcmp_τ⟩ := hgc M hM S hcS n hn_glue_le τ_red hτ_red_pos
  have hcmp := hcmp_τ τ hτ_pos le_rfl
  have hred_ev := hred_nt n hn_red_le τ hτ_pos hτ_le_red (s n) heq31
  have hspin_ev := NoReadLaw2D.noReadSpinLaw2D hc₀ (C₂ + 1) (by linarith) b hb hb8 w hw1 η hη M hM S h1000S τ
    δ_red (min δ_out b) δ_β hτ_pos hδ_red hδ_half (lt_min hδ_out hb) hδ_β
  obtain ⟨Ro, hRo, hrep⟩ := hoc S hcS' (δ_red / 4) (by positivity)
  let μ : ℝ → ℝ := fun R => Balanced.balancedMu .d2 R n (s n R)
  have hRo0 : 0 < Ro := zero_lt_one.trans_le hRo
  have hsen : ∀ᶠ R : ℝ in atTop, Ro ≤ (s n R : ℝ) := by
    obtain ⟨j, hj⟩ := exists_nat_gt Ro
    filter_upwards [hs_top.eventually_ge_atTop j] with R h
    exact hj.le.trans (Nat.cast_le.mpr h)
  obtain ⟨R₀, h₀R⟩ := eventually_atTop.1
    ((((((((((hbt' n hn1).and hcmp).and hred_ev).and hspin_ev).and
      (aligned_eventually_2D hw0 hρo S)).and hsen).and
      (hstop.eventually (gt_mem_nhds (one_div_pos.mpr hRo0)))).and
      (eventually_ge_atTop (max Ro (max 1600 (1600 * w / c₀))))).and
      (root_grows.eventually_ge_atTop (max 2 (2 * S)))).and
      (slow_window hslow))
  refine ⟨max (max 1 (max (1 / ρo) (1 / ρg))) R₀, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro J hJ hlarge q hq hp hwid m hm ξ_tot hξ_tot
  let R := polaronR .d2 (4 / J)
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hT, hG⟩, hRed⟩, hSpin⟩, hK⟩, hsR⟩, hWend⟩, hR_max⟩, hroot_max⟩, _⟩ :=
    h₀R R ((le_max_right _ _).trans hlarge)
  have hR_Ro : Ro ≤ R := (le_max_left _ _).trans hR_max
  have hR_1600 : 1600 ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR_max)
  have hR_1600w : 1600 * w / c₀ ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR_max)
  have hR1 : 1 ≤ R := hRo.trans hR_Ro
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hmin : max (1 / ρo) (1 / ρg) ≤ R :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hlarge)
  have hpo : CorrectPeriod R ρo q := hp.mono hR0.le (le_max_left _ _)
    ((div_le_iff₀' hρo).mp ((le_max_left _ _).trans hmin))
  have hpg : CorrectPeriod R ρg q := hp.mono hR0.le (le_max_right _ _)
    ((div_le_iff₀' hρg).mp ((le_max_right _ _).trans hmin))
  have hs1 : 1 ≤ s n R := by exact_mod_cast hRo.trans hsR
  let W : Window := ⟨n, s n R, hn1, hs1, α, hα_pos, hα1, 1 / 16, by norm_num, by norm_num⟩
  have hbal : balanced .d2 R (μ R) W.n W.s := Balanced.balanced_balancedMu .d2 hR0 n _
  have hsmall : S₀ ≤ (q : ℝ) / R := (le_max_left _ _).trans hwid.1
  have hwide : Cw ≤ (q : ℝ) / R := (le_max_right _ _).trans hwid.1
  have h1000 : 1000 * w ≤ (q : ℝ) / R := (hc.trans hcw).trans hwide
  have hsmax : (q : ℝ) / R ≤ S := hwid.2
  have h42 : 42 * w * R ≤ (q : ℝ) := (le_div_iff₀ hR0).mp (by linarith)
  have hr2 : 2 ≤ root R := (le_max_left _ _).trans hroot_max
  have hrS : 2 * S ≤ root R := (le_max_right _ _).trans hroot_max
  have hgeo := noread_geometry_2D hc₀ hR_1600 hR_1600w hw1 hr2 hrS h1000 hsmax
  have hq2 : 2 ≤ q := by have := hgeo.fine_small; have := hgeo.pos_small; omega
  let l := smallCellSide2D R
  let l₁ := largeCellSide2D R c₀ w
  let x : ℝ := ξ_tot / 4
  have hx : 0 < x := by dsimp only [x]; positivity
  have hcut := hrep R hR_Ro q hpo ⟨hcw'.trans hwide, hsmax⟩ W rfl rfl hsR
    (le_of_lt hWend) (μ R) (Balanced.balancedMu_pos .d2 hR0 _ _) hbal x hx
  have hG_ev := hG hJ rfl hm q hq2 hpg ⟨hcw.trans hwide, hsmax⟩ hgeo W rfl rfl rfl rfl x hx
  have hRed_ev := hRed hJ rfl hm q hq2 ⟨h1000, hsmax⟩ hgeo W rfl rfl rfl rfl x hx
  have hSpin_ev := hSpin hJ rfl q hq2 ⟨h1000, hsmax⟩ hgeo W (μ R)
  filter_upwards [hT (μ R) W rfl rfl hα_th hbal q hq hsmall x hx, hG_ev, hRed_ev, hSpin_ev, hcut,
    eventually_ge_atTop (max 20 (max (20 * (2 * l + 2)) (20 * (2 * l₁ + 2))))]
    with L hbudget hcompare hreduce hspinL hreplace hL
  intro _ hEven D h hh u g hg hf hu
  obtain ⟨K, hk, hk0⟩ := hK (by linarith) hsmax hpo D.divides
  have hL_small : 20 * (2 * l + 2) ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL_large : 20 * (2 * l₁ + 2) ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  obtain ⟨p, hp'⟩ := exists_cellParams hgeo.pos_small (by omega : 17 * l ≤ L)
  obtain ⟨p₁, hp₁'⟩ := exists_cellParams hgeo.pos_large (by omega : 17 * l₁ ≤ L)
  have : NeZero p := ⟨by have := hp'.m_pos; omega⟩
  have : NeZero p₁ := ⟨by have := hp₁'.m_pos; omega⟩
  obtain ⟨X, hcubes, hexact, hσ⟩ := hspinL hEven D K hk hk0 p p₁ hp' hp₁' u g hf hu
  have hred_all := hreduce hEven D K hk hk0 p p₁ hp' hp₁' u g hf hu X hcubes hexact
  let Z := Outside.nonVoidZone .d2 L q u
  let β := betaNoRead2D p l q K τ η Z g
  let Dp := D_pos_phys p₁ l₁ q W R g
  have hD_nn : ∀ a, 0 ≤ Dp a := fun a => D_pos_phys_nonneg p₁ l₁ q W R g a
  let psite := pressure (energy .d2 J) (cutoff .d2 J (8 * b)) m
  let π_I : Radii M → Law (Region .d2 L) :=
    fun r => law hq2 p l (outerRegion .d2 L q u r.1)
  have hrg (r : Radii M) :
      ∃ p_rep : Fin X.n → Region .d2 L → Pair .d2 L,
        RadiusCollarInput2D D W (fun _ => K) J b m psite (μ R) η 10 C₁ C₂ Cw
          C_red1 C_red2 C_red3 c_D δ_red (δ_red / 4) x x x M r.1 u g β Dp
          X.ν (X.cut τ) (π_I r) p_rep := by
    obtain ⟨hr, hr'⟩ := Finset.mem_Icc.mp r.2
    have hrM : r.1 + 10 ≤ M := by omega
    let O_r := outerRegion .d2 L q u r.1
    let B_r := collarBoundary .d2 q O_r
    let s₁ := (q : ℝ) / R
    let Ur := hotCore .d2 L q M R C₂ u g r.1
    let ψ_r := psiHot q Ur
    let hψ_r : ∀ y, ψ_r y ∈ Set.Icc (0 : ℝ) 1 := fun y => psiHot_mem_Icc q Ur y
    let γ₂ := fun z => β z + max 0 (cubeKinetic .d2 R q g z - C₂ * s₁ ^ 2) + Dp z
    have hsurf : SurfaceLaw .d2 R w 10 q O_r (π_I r) :=
      shape D hp' hgeo.fine_small hgeo.surface u r.1
    have hloc : ∀ I, 0 < (π_I r).weight I → I ⊆ thicken .d2 (2 * (q : ℝ)) O_r :=
      fun I hI => (snapped_loc hp' hgeo.fine_small (Nat.le_of_dvd (NeZero.pos L) D.divides) hI).1
    obtain ⟨Φ, _, hνe, hνb, hνD, hVempty, hglue61⟩ :=
      hcompare hEven D K hk hk0 p p₁ hp' hp₁' h hh u g hg hf hu r.1 hr hrM
    have hred_r := hred_all r.1 hr hrM
    have hrep_r : ∀ σ : Fin X.n,
        Pair.Replacement W K (μ R) η a' (9 * C₂) c' (δ_red / 4) x q O_r (π_I r).complRegion
          (scalePair (X.cut τ σ) ψ_r hψ_r) := fun σ =>
      hreplace hEven D.divides K O_r (π_I r).complRegion (surfaceLaw_complRegion hsurf) _
    let t_loss (σ : Fin X.n) (y : Sites .d2 L) : ℝ :=
      (X.raw σ).cubeOcc D R y - (X.cut τ σ).cubeOcc D R y
    have ht_fit : ∀ σ : Fin X.n, 0 < X.ν.weight σ → ∀ y ∈ B_r,
        0 ≤ t_loss σ y ∧ 1 - b - t_loss σ y ≤ (scalePair (X.cut τ σ) ψ_r hψ_r).cubeOcc D R y := by
      intro σ hσw y hy
      have hc_y : y ∈ corners .d2 L q := collarBoundary_subset_corners D.divides O_r hy
      have hfull : u y = Kind.full :=
        full_near_collarBoundary D hr hrM hf hy (WeakExchange.mem_neighborhood_self q 2 y)
      have hraw := hσ.raw_fits σ hσw y hc_y
      rw [hfull] at hraw
      have hinv := (boundary_invariant (M := M) (C₂ := C₂) (f := g) D hr hR0 hw0 h42 hy
        K W η (X.cut τ σ)).1
      refine ⟨sub_nonneg.mpr (hσ.trunc_le_raw σ hσw y hc_y).1, ?_⟩
      change 1 - b - ((X.raw σ).cubeOcc D R y - (X.cut τ σ).cubeOcc D R y) ≤ _
      have heq_occ : (scalePair (X.cut τ σ) ψ_r hψ_r).cubeOcc D R y = (X.cut τ σ).cubeOcc D R y :=
        hinv
      rw [heq_occ]
      have hraw1 : 1 - b ≤ (X.raw σ).cubeOcc D R y := hraw.1
      linarith only [hraw1]
    have ht_mean : ∀ y ∈ B_r, γ₂ y < s₁ ^ 2 → X.ν.mean (fun σ => t_loss σ y) ≤ b := by
      intro y hy hγ_lt
      have hc_y : y ∈ corners .d2 L q := collarBoundary_subset_corners D.divides O_r hy
      have hfull : u y = Kind.full :=
        full_near_collarBoundary D hr hrM hf hy (WeakExchange.mem_neighborhood_self q 2 y)
      have hin := (collarBoundary_outerRegion_dist D.positive D.divides u (by omega) hy).1
      have ha' : y ∈ active .d2 L q M u := mem_active_iff.mpr
        ⟨hc_y, by simp [hfull], withinDist_mono (by omega : r.1 + 4 ≤ M) hin⟩
      have hk_le : cubeKinetic .d2 R q g y ≤ (C₂ + 1) * ((q : ℝ) / R) ^ Dim.d2.toNat * nsq g := by
        rw [hu, mul_one]
        have hβ_nn : 0 ≤ β y := hσ.beta_nonneg y
        have hD_y : 0 ≤ Dp y := hD_nn y
        have hmax_le : cubeKinetic .d2 R q g y - C₂ * s₁ ^ 2 ≤
            max 0 (cubeKinetic .d2 R q g y - C₂ * s₁ ^ 2) := le_max_right _ _
        dsimp only [γ₂, s₁, Dim.toNat] at hγ_lt hmax_le ⊢
        linarith
      exact (hσ.outside_le y ha' hk_le).trans (min_le_right _ _)
    exact hjoin D W K u g β Dp X.ν (X.cut τ) t_loss (vEmptyNoRead2D p l q K τ η Z g) (π_I r)
      hR0 hw1 h42 hr hb.le hη.le hηb (by linarith) (by linarith) (by linarith) (by linarith)
      hB hCnb (by linarith) (by linarith) (by positivity) hu hσ.beta_nonneg hD_nn hfees
      hsurf hloc hνe hνb hνD hVempty hglue61 hred_r hrep_r ht_fit ht_mean
  choose p_rep hp_rep using hrg
  have hσ_relaxed : SpinLabelLaw D (fun _ => K) J b η C₂ 2 δ_out δ_β M u g β X.ν X.raw (X.cut τ) := by
    refine ⟨hσ.beta_nonneg, hσ.raw_fits, hσ.mean_occ_le, hσ.trunc_le_raw, ?_, ?_⟩
    · intro a ha hk
      have hk1 : cubeKinetic .d2 R q g a ≤ (C₂ + 1) * ((q : ℝ) / R) ^ Dim.d2.toNat * nsq g := by
        have hnn : 0 ≤ ((q : ℝ) / R) ^ Dim.d2.toNat * nsq g :=
          mul_nonneg (by positivity) (nsq_nonneg g)
        linarith
      exact (hσ.outside_le a ha hk1).trans (min_le_left _ _)
    · intro a ha hk
      have hk1 : cubeKinetic .d2 R q g a ≤ (C₂ + 1) * ((q : ℝ) / R) ^ Dim.d2.toNat * nsq g := by
        have hnn : 0 ≤ ((q : ℝ) / R) ^ Dim.d2.toNat * nsq g :=
          mul_nonneg (by positivity) (nsq_nonneg g)
        linarith
      exact hσ.beta_le a ha hk1
  refine ⟨X.n, W, μ R, fun _ => K, fun y => Period.budget y K W (μ R) η H_T c_cell q,
    β, Dp, X.ν, X.raw, X.cut τ, π_I, p_rep, δ_red / 4, x, x, x, x,
    hD_nn, by nlinarith [sq_nonneg δ_red], hx.le, hx.le, by dsimp only [x]; linarith,
    hbudget K D hk0 C₂ hthr (Fin X.n), hσ_relaxed, hp_rep⟩

/-- **Constructing `Section7Package2D` from the physical 2D comparison estimates and `OneBodyLaw .d2`**:
uses:
* `n := max n_red n_glue` (satisfying BOTH `n ≥ δ_red⁻³` and `n ≥ C_w`),
* `τ := τ_glue ≤ τ_red ≤ δ_red`,
* `s n` satisfying `Eq31Scales (1 / 10) n (s n)`,
* the 50/50 `[J] §8.1` `PartDraw` no-reading spin-label sample `NoReadSample2D p p₁ l l₁` with
  BOTH `X.Cubes` and `X.ExactCosts W q R (μ R) δ_red τ`,
* physical `D_pos_phys p₁ l₁ q W R g`, and
* signed fermionic translated reference-state observables `nuEmpty2D`, `nuBad2D`, `nuD2D` of `Φ`. -/
theorem package_of_comparisons_2D {α c₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1 / 100) (hα : alphaMin2D ≤ α) (hα_lt : α < alphaMax2D)
    (hred2 : Reduction2DEstimate2D α c₀)
    (hglue2 : Gluing2DEstimate2D α c₀)
    (hone2 : ∀ C₂ : ℝ, 1 ≤ C₂ → OneBodyLaw .d2 α (1 / 16) 10 C₂) :
    Nonempty Section7Package2D := by
  obtain ⟨H_T, cT, b₀, cp, hHT, hcT, hb₀, hb₈, hcp, s, hs, hbud⟩ := torus_cube_budgets .d2
  obtain ⟨H_m, B, C_nb, hHm, hB, hCnb, hmany⟩ := hglue2
  refine package_of_balanced_2D hc₀ hc₀1 hα hα_lt hred2 hHT hcT hb₀ hb₈ hcp hs hbud ?_ hone2
  refine ⟨H_m, B, C_nb, hHm, hB, hCnb, fun C₂ hC₂ => ?_⟩
  obtain ⟨a, ha, hga⟩ := hmany C₂ hC₂
  refine ⟨a, ha, fun b hb _ hb8 w hw => ?_⟩
  obtain ⟨ρg, ηg, hρg, hρg', hηg, hgt⟩ := hga b hb hb8 w hw
  refine ⟨ρg, ηg, hρg, hρg', hηg, fun η hη hηg' => ?_⟩
  obtain ⟨c, hc, n_glue, hn_glue1, hc_ng, hgc⟩ := hgt η hη hηg'
  refine ⟨c, hc, n_glue, hn_glue1, hc_ng, fun M hM S hS n hn ε_τ hε_τ => ?_⟩
  obtain ⟨hslow, hs_top, hstop, _, _, _⟩ := hs n (hn_glue1.trans hn)
  exact hgc M hM S hS n hn (s n) (eq31Scales_of_slowScale (by norm_num) hslow hs_top hstop) ε_τ hε_τ

/-- **All four headline results of the paper from the physical 2D comparison estimates
and `OneBodyLaw .d2`**:
proves Proposition 2.1 (`prop:leaf2`), Theorems 1.1 & 1.3 (`thm:main`, `thm:space`),
Theorem 1.1 (`thm:main`), and Corollary 1.2 (`cor:limit`). -/
theorem two_dimensional_of_comparisons {α c₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1 / 100) (hα : alphaMin2D ≤ α) (hα_lt : α < alphaMax2D)
    (hred2 : Reduction2DEstimate2D α c₀)
    (hglue2 : Gluing2DEstimate2D α c₀)
    (hone2 : ∀ C₂ : ℝ, 1 ≤ C₂ → OneBodyLaw .d2 α (1 / 16) 10 C₂) :
    Proposition_2_1 ∧ Theorems_1_1_and_1_3 ∧ Theorem_1_1 ∧ Corollary_1_2 := by
  obtain ⟨P⟩ := package_of_comparisons_2D hc₀ hc₀1 hα hα_lt hred2 hglue2 hone2
  exact main_theorems_of_section7 P

/-- **Constructing `Section7Package2D` with `Reduction2DEstimate2D` completely discharged**:
reduces `Section7Package2D` directly to `Theorem_3_1_Physical α` (via
`ReductionLaw2D.reduction2DEstimate2D_of_theorem_3_1`), `Gluing2DEstimate2D α c₀`,
and `OneBodyLaw .d2`. -/
theorem package_of_theorem_3_1_and_gluing {α c₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1 / 100) (hα : alphaMin2D ≤ α) (hα_lt : α < alphaMax2D)
    (h31 : Theorem_3_1_Physical α)
    (hglue2 : Gluing2DEstimate2D α c₀)
    (hone2 : ∀ C₂ : ℝ, 1 ≤ C₂ → OneBodyLaw .d2 α (1 / 16) 10 C₂) :
    Nonempty Section7Package2D :=
  package_of_comparisons_2D hc₀ hc₀1 hα hα_lt
    (ReductionLaw2D.reduction2DEstimate2D_of_theorem_3_1 hc₀ hc₀1 hα hα_lt h31)
    hglue2 hone2

/-- **All four headline results of the paper from `Theorem_3_1_Physical α`,
`Gluing2DEstimate2D α c₀`, and `OneBodyLaw .d2`** (`Reduction2DEstimate2D` completely proved
and discharged via `SquareTJ.ReductionLaw2D`). -/
theorem two_dimensional_of_theorem_3_1_and_gluing {α c₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1 / 100) (hα : alphaMin2D ≤ α) (hα_lt : α < alphaMax2D)
    (h31 : Theorem_3_1_Physical α)
    (hglue2 : Gluing2DEstimate2D α c₀)
    (hone2 : ∀ C₂ : ℝ, 1 ≤ C₂ → OneBodyLaw .d2 α (1 / 16) 10 C₂) :
    Proposition_2_1 ∧ Theorems_1_1_and_1_3 ∧ Theorem_1_1 ∧ Corollary_1_2 := by
  obtain ⟨P⟩ := package_of_theorem_3_1_and_gluing hc₀ hc₀1 hα hα_lt h31 hglue2 hone2
  exact main_theorems_of_section7 P

/-- **Constructing `Section7Package2D` with BOTH `Reduction2DEstimate2D` AND `Gluing2DEstimate2D`
completely discharged**: reduces `Section7Package2D` directly to ONLY
`Theorem_3_1_Physical α` (Sections 3–5), `Prop_6_1_General α c₀` (Section 6),
and `OneBodyLaw .d2` (`[J]`, Prop. 15.1). -/
theorem package_of_theorem_3_1_and_prop_6_1 {α c₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1 / 100) (hα : alphaMin2D ≤ α) (hα_lt : α < alphaMax2D)
    (h31 : Theorem_3_1_Physical α)
    (h61 : Prop_6_1_General α c₀)
    (hone2 : ∀ C₂ : ℝ, 1 ≤ C₂ → OneBodyLaw .d2 α (1 / 16) 10 C₂) :
    Nonempty Section7Package2D := by
  obtain ⟨H_T, cT, b₀, cp, hHT, hcT, hb₀, hb₈, hcp, s, hs, hbud⟩ := torus_cube_budgets .d2
  exact package_of_balanced_2D hc₀ hc₀1 hα hα_lt
    (ReductionLaw2D.reduction2DEstimate2D_of_theorem_3_1 hc₀ hc₀1 hα hα_lt h31)
    hHT hcT hb₀ hb₈ hcp hs hbud
    (GlueLaw2D.gluing_at_balanced_scale_2d hc₀ hc₀1 hα hα_lt h31 h61 hHT hcT hb₀ hb₈ hs hbud)
    hone2

/-- **All four headline results of the paper from ONLY `Theorem_3_1_Physical α`,
`Prop_6_1_General α c₀`, and `OneBodyLaw .d2`**: BOTH `Reduction2DEstimate2D` (`SquareTJ.ReductionLaw2D`)
AND `Gluing2DEstimate2D` (`SquareTJ.GlueLaw2D`) are 100% proved and discharged. -/
theorem two_dimensional_of_theorem_3_1_and_prop_6_1 {α c₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1 / 100) (hα : alphaMin2D ≤ α) (hα_lt : α < alphaMax2D)
    (h31 : Theorem_3_1_Physical α)
    (h61 : Prop_6_1_General α c₀)
    (hone2 : ∀ C₂ : ℝ, 1 ≤ C₂ → OneBodyLaw .d2 α (1 / 16) 10 C₂) :
    Proposition_2_1 ∧ Theorems_1_1_and_1_3 ∧ Theorem_1_1 ∧ Corollary_1_2 := by
  obtain ⟨P⟩ := package_of_theorem_3_1_and_prop_6_1 hc₀ hc₀1 hα hα_lt h31 h61 hone2
  exact main_theorems_of_section7 P

end SquareTJ.Assembly2D
