-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.ReductionStep1_2D
public import SquareTJ.Theorem31Coeff
public import SquareTJ.OutsideCut2D
public import SquareTJ.PartitionKinetic2D
public import SquareTJ.Reduction2D
public import WeakExchange.ExteriorShape
public import WeakExchange.ExteriorSupport
public import WeakExchange.ExteriorSlope
public import WeakExchange.ExteriorLengths
public import WeakExchange.ExteriorCost
import Mathlib

/-!
# The reduction (Proposition 7.2) from Theorem 3.1, for the regions of Section 8

Proved here: `Statements2D.Reduction2DEstimate2D α c₀`, for `0 < c₀ ≤ 1 / 100` and
`alphaMin2D ≤ α < alphaMax2D`.

Hypothesis: `Statements2D.Theorem_3_1_Physical α`, that is Theorem 3.1. It is not proved in this
repository.

Missing from the printed Proposition 7.2: general regions `𝒪`, cut-offs `ψ` and sets `𝒜`. Here they
are the regions `outerRegion`, the cut-offs `psiHot` and the sets `activeExcessCubes` of Section 8,
and the cost of `𝒮₃` appears as a multiple of `M² Pay`.

Steps:

1. **Part 1 — `PartDraw` trace identities, integrability, and Fubini (`partSingleMean2D`)**:
   - Exact trace expectations `partSingleMean2D_rawPair_localTrace` and
     `partSingleMean2D_scalePair_rawPair_localTrace_univ`.
   - `allMeasure` integrability for `partSpinLabelWeight * {localTrace, q, qbar, excess}` of both
     `partRawPair` and `partTruncPair` (via `NoReadLaw2D.measurable_part_pair_family_2d` and
     `NoReadLaw2D.integrable_part_by_region`).
2. **Part 2 — Step 4 exact `Statements2D.chiHatQ` partition of unity (`partStep4Chi`)**:
   - `some Q ↦ chiHatQ q Q.1`, `none ↦ fun x => ∏ Q ∈ A', chiHatQCompl q Q.1 x` on
     `7 * q`-separated `A' ⊆ activeExcessCubes` (`step4_select_7q_separated_cubes`, factor `1 / 441`).
   - Exact `∑ j, (χ j x)² = 1`, `∑ j, (χ j x - χ j y)² ≤ 44 * t² / q²`, constancy outside
     `S₃_sites = (A'.biUnion (neighborhood .d2 q 3)).biUnion (cube q)`, and `3 / q`-Lipschitz
     bound on `partStep4Chi q A' none` for adjacent sites.
   - `step4_excess_gain_part_2d`: proves Eq. `(7.9)` directly on `Statements2D.D_chi`
     and `Statements2D.D_pos_phys`.
3. **Part 3 — Finite-torus 2D Proposition 7.2 assembly (`prop_7_2_finite_2d`)**:
   - Combines Step 1 (`ReductionStep1_2D.noRead_exterior_exchange_step1_2d`),
     Step 2 (`Outside.mean_kineticTouching_ge_cutoffs` + `OutsideCut2D.qbar_exterior_section8_2d`),
     Step 3 (`qbar_scalePair_partTruncPair_le_partRawPair_2d` + zero-Lipschitz-error
     `partSingleMean2D_weighted_traceLoss_le` + `Reduction2D.step3_halves_inequality`),
     Step 4 (`step4_excess_gain_part_2d` + `activeExcessCubes_S3_occupation_le`), and
     Step 5 (`Reduction2D.prop_7_2_reduction2_assembly`).
4. **Part 4 — Main asymptotic theorem (`reduction2DEstimate2D_of_theorem_3_1`)**:
   - Instantiates `Theorem_3_1_Physical α` at `c₁ = 1 / 10`, `C_lip = 1810`, `δ₃₁ = min (δ' / max C_31 1) (1 / 4)`,
     verifies all asymptotic scale inequalities for `smallCellSide2D R` and `largeCellSide2D R c₀ w`,
     and produces `Statements2D.Reduction2DEstimate2D α c₀`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.ReductionLaw2D

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Leaf2D SquareTJ.Statements2D SquareTJ.NoReadLaw2D
open SquareTJ.ReductionStep1_2D SquareTJ.OutsideCut2D SquareTJ.PartitionQbar2D
open SquareTJ.PartitionKinetic2D SquareTJ.CubeColoring2D SquareTJ.Reduction2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

/-! ### Part 1: `PartDraw` trace identities, integrability, and Fubini -/

section PartDrawIntegrability

variable {L p l : ℕ} [NeZero L] [NeZero p]

private lemma absorb_scalePair_eq_out (pf : Pair .d2 L) (u : Sites .d2 L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) :
    Absorb.scalePair pf u hu = Outside.scalePair pf u hu := rfl

private lemma measurable_part_pair_family_2d (P : PartDraw .d2 L p l)
    (pfam : (CellIndex .d2 p → Label (Sites .d2 L)) → Pair .d2 L)
    (Ω₀ : Region .d2 L) (hΩ : ∀ ω, (pfam ω).Ω = Ω₀)
    (hχ : ∀ ω, (pfam ω).χ = partLabelSpinor P ω)
    (hΓ : ∀ a b : Orb .d2 L, Measurable fun ω => (pfam ω).Γ a b)
    (W : Window) (R μ : ℝ) (Y : Region .d2 L) :
    Measurable (fun ω => (pfam ω).localTrace Y) ∧
    Measurable (fun ω => (pfam ω).q W R Y) ∧
    Measurable (fun ω => (pfam ω).qbar W R Y) ∧
    Measurable (fun ω => (pfam ω).excess W R μ Y) := by
  have hre : ∀ a b : Orb .d2 L, Measurable fun ω => ((pfam ω).Γ a b).re := fun a b =>
    Complex.continuous_re.measurable.comp (hΓ a b)
  have htr : Measurable fun ω => (pfam ω).localTrace Y := by
    unfold Pair.localTrace
    exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun i _ => hre (x, i) (x, i)
  have hline_meas : ∀ (z : Sites .d2 L) (i j : Fin 2),
      Measurable fun ω => (pfam ω).line z i j := by
    intro z i j
    have heq : (fun ω => (pfam ω).line z i j) =
        fun ω => rankOneProj (partLabelSpinor P ω z) i j := by
      funext ω; simp [Pair.line, hχ ω]
    rw [heq]
    unfold rankOneProj
    simp only [Matrix.of_apply, RCLike.star_def]
    exact (measurable_partLabelSpinor P z i).mul
      (Complex.continuous_conj.measurable.comp (measurable_partLabelSpinor P z j))
  have hprojDist_meas : ∀ x y : Sites .d2 L,
      Measurable fun ω => HubbardPlane.projDist ((pfam ω).line x) ((pfam ω).line y) := by
    intro x y
    unfold HubbardPlane.projDist
    refine measurable_const.sub (Complex.continuous_re.measurable.comp ?_)
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
      (hline_meas x i k).mul (hline_meas y k i)
  have hmulVec_meas : ∀ (M : (CellIndex .d2 p → Label (Sites .d2 L)) → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i j, Measurable fun ω => M ω i j) →
      ∀ x y : Sites .d2 L,
        Measurable fun ω => ∑ k : Orb .d2 L, HubbardTexture.sq2 (M ω *ᵥ (pfam ω).deltaColumn x y k) := by
    intro M hM x y
    have heq : (fun ω => ∑ k : Orb .d2 L, HubbardTexture.sq2 (M ω *ᵥ (pfam ω).deltaColumn x y k)) =
        fun ω => ∑ i : Fin 2, (∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
          M ω i j₁ * star (M ω i j₂) *
            ((pfam ω).Γ (y, j₁) (y, j₂) - (pfam ω).Γ (y, j₁) (x, j₂) -
             (pfam ω).Γ (x, j₁) (y, j₂) + (pfam ω).Γ (x, j₁) (x, j₂))).re := by
      funext ω; exact Outside.sum_sq2_mulVec_deltaColumn (pfam ω) (M ω) x y
    rw [heq]
    refine Finset.measurable_sum _ fun i _ => Complex.continuous_re.measurable.comp ?_
    refine Finset.measurable_sum _ fun j₁ _ => Finset.measurable_sum _ fun j₂ _ => ?_
    refine ((hM i j₁).mul (Complex.continuous_conj.measurable.comp (hM i j₂))).mul ?_
    exact (((hΓ (y, j₁) (y, j₂)).sub (hΓ (y, j₁) (x, j₂))).sub (hΓ (x, j₁) (y, j₂))).add
      (hΓ (x, j₁) (x, j₂))
  have hsq2_meas : ∀ x y : Sites .d2 L,
      Measurable fun ω => ∑ k : Orb .d2 L, HubbardTexture.sq2 ((pfam ω).deltaColumn x y k) := by
    intro x y
    simpa using hmulVec_meas (fun _ => 1) (fun _ _ => measurable_const) x y
  have hbf_meas : ∀ x y : Sites .d2 L,
      Measurable fun ω => ∑ k : Orb .d2 L,
        (pfam ω).bondForm W x y ((pfam ω).deltaColumn x y k) := by
    intro x y
    have heq : (fun ω => ∑ k : Orb .d2 L, (pfam ω).bondForm W x y ((pfam ω).deltaColumn x y k)) =
        fun ω =>
          if W.δ ^ 2 < HubbardPlane.projDist ((pfam ω).line x) ((pfam ω).line y) then
            ∑ k, HubbardTexture.sq2 ((pfam ω).deltaColumn x y k)
          else
            W.α * (∑ k, HubbardTexture.sq2 ((pfam ω).deltaColumn x y k)) +
              (1 - W.α) / 2 *
                ((∑ k, HubbardTexture.sq2 ((pfam ω).line x *ᵥ (pfam ω).deltaColumn x y k)) +
                 (∑ k, HubbardTexture.sq2 ((pfam ω).line y *ᵥ (pfam ω).deltaColumn x y k))) := by
      funext ω
      unfold Pair.bondForm
      by_cases hc : W.δ ^ 2 < HubbardPlane.projDist ((pfam ω).line x) ((pfam ω).line y)
      · simp only [true_and, ite_eq_left hc]
      · simp only [true_and, ite_eq_right hc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [heq]
    refine Measurable.ite (measurableSet_lt measurable_const (hprojDist_meas x y)) (hsq2_meas x y) ?_
    exact (measurable_const.mul (hsq2_meas x y)).add
      (measurable_const.mul ((hmulVec_meas (fun ω => (pfam ω).line x) (hline_meas x) x y).add
        (hmulVec_meas (fun ω => (pfam ω).line y) (hline_meas y) x y)))
  have hq : Measurable fun ω => (pfam ω).q W R Y := by
    unfold Pair.q HubbardFerro.scaleAvg Pair.shifted
    refine Finset.measurable_sum _ fun a _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun t _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun x _ => ?_
    by_cases hy : x + Pi.single a (t : ZMod L) ∈ Y
    · simp only [hy, ↓reduceIte]; exact hsq2_meas x _
    · simp only [hy, ↓reduceIte]; exact measurable_const
  have hqbar : Measurable fun ω => (pfam ω).qbar W R Y := by
    unfold Pair.qbar HubbardFerro.scaleAvg Pair.shifted
    refine Finset.measurable_sum _ fun a _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun t _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun x _ => ?_
    by_cases hy : x + Pi.single a (t : ZMod L) ∈ Y
    · simp only [hy, ↓reduceIte]; exact hbf_meas x _
    · simp only [hy, ↓reduceIte]; exact measurable_const
  have hexcess : Measurable fun ω => (pfam ω).excess W R μ Y := by
    have heq : (fun ω => (pfam ω).excess W R μ Y) =
        fun ω => (pfam ω).qbar W R Y - R ^ 2 * μ * (pfam ω).localTrace Y +
          exchangeDensity Dim.d2.toNat * ((Ω₀ ∩ Y).card : ℝ) / R ^ Dim.d2.toNat := by
      funext ω; unfold Pair.excess; rw [hΩ ω]
    rw [heq]
    exact (hqbar.sub (measurable_const.mul htr)).add measurable_const
  exact ⟨htr, hq, hqbar, hexcess⟩

private lemma pair_localTrace_nonneg_le_2d (pf : Pair .d2 L) (Y : Region .d2 L) :
    0 ≤ pf.localTrace Y ∧ pf.localTrace Y ≤ (Y.card : ℝ) := by
  refine ⟨Finset.sum_nonneg fun x _ => Absorb.site_diag_nonneg pf x, ?_⟩
  calc pf.localTrace Y ≤ ∑ _x ∈ Y, (1 : ℝ) := Finset.sum_le_sum fun x _ => pf.row_mass x
    _ = (Y.card : ℝ) := by simp

private lemma pair_q_nonneg_le_2d (pf : Pair .d2 L) (W : Window) (R : ℝ) (Y : Region .d2 L) :
    0 ≤ pf.q W R Y ∧ pf.q W R Y ≤ 4 * Dim.d2.toReal * R ^ 2 * (Y.card : ℝ) := by
  have hshift_bd : ∀ (a : Fin Dim.d2.toNat) (t : ℕ), 1 ≤ t →
      0 ≤ pf.shifted Y R (fun _ _ => HubbardTexture.sq2) a t ∧
      pf.shifted Y R (fun _ _ => HubbardTexture.sq2) a t ≤ 4 * R ^ 2 * (Y.card : ℝ) := by
    intro a t ht
    refine ⟨mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => by
      dsimp only; split_ifs
      · exact Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
      · exact le_rfl), ?_⟩
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hRt : (R / (t : ℝ)) ^ 2 ≤ R ^ 2 := by
      rw [div_pow]; exact div_le_self (sq_nonneg R) (one_le_pow₀ ht1)
    have hper_x : ∀ x y : Sites .d2 L,
        ∑ k : Orb .d2 L, HubbardTexture.sq2 (pf.deltaColumn x y k) ≤ 4 := by
      intro x y
      calc ∑ k, HubbardTexture.sq2 (pf.deltaColumn x y k)
          ≤ ∑ k, (2 * HubbardTexture.sq2 (fun j => pf.F (y, j) k) +
              2 * HubbardTexture.sq2 (fun j => pf.F (x, j) k)) :=
            Finset.sum_le_sum fun k _ => by
              unfold Pair.deltaColumn HubbardTexture.sq2
              have h0 : ‖pf.F (y, 0) k - pf.F (x, 0) k‖ ^ 2 ≤
                  2 * ‖pf.F (y, 0) k‖ ^ 2 + 2 * ‖pf.F (x, 0) k‖ ^ 2 := by
                have h1 := norm_sub_le (pf.F (y, 0) k) (pf.F (x, 0) k)
                nlinarith [sq_nonneg (‖pf.F (y, 0) k‖ - ‖pf.F (x, 0) k‖),
                  norm_nonneg (pf.F (y, 0) k - pf.F (x, 0) k)]
              have h1 : ‖pf.F (y, 1) k - pf.F (x, 1) k‖ ^ 2 ≤
                  2 * ‖pf.F (y, 1) k‖ ^ 2 + 2 * ‖pf.F (x, 1) k‖ ^ 2 := by
                have h2 := norm_sub_le (pf.F (y, 1) k) (pf.F (x, 1) k)
                nlinarith [sq_nonneg (‖pf.F (y, 1) k‖ - ‖pf.F (x, 1) k‖),
                  norm_nonneg (pf.F (y, 1) k - pf.F (x, 1) k)]
              simp only [Fin.sum_univ_two]
              linarith
        _ = 2 * (∑ i, (pf.Γ (y, i) (y, i)).re) + 2 * (∑ i, (pf.Γ (x, i) (x, i)).re) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              pf.row_identity, pf.row_identity]
        _ ≤ 2 * 1 + 2 * 1 := by linarith [pf.row_mass y, pf.row_mass x]
        _ = 4 := by norm_num
    unfold Pair.shifted
    calc
      (R / (t : ℝ)) ^ 2 * ∑ x ∈ Y,
          (if x + (Pi.single a (t : ZMod L) : Sites .d2 L) ∈ Y then
            ∑ k, HubbardTexture.sq2 (pf.deltaColumn x (x + (Pi.single a (t : ZMod L) : Sites .d2 L)) k) else 0)
        ≤ R ^ 2 * ∑ _x ∈ Y, (4 : ℝ) := by
          refine mul_le_mul hRt (Finset.sum_le_sum fun x _ => ?_)
            (Finset.sum_nonneg fun x _ => by
              split_ifs
              · exact Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
              · exact le_rfl) (sq_nonneg R)
          split_ifs
          · exact hper_x _ _
          · norm_num
      _ = 4 * R ^ 2 * (Y.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  constructor
  · unfold Pair.q
    refine Finset.sum_nonneg fun a _ => ?_
    change 0 ≤ HubbardTexture.scaleAvg W.n W.s _
    have h0 : (0 : ℝ) = HubbardTexture.scaleAvg W.n W.s (fun _ => (0 : ℝ)) := by
      have h := HubbardTexture.scaleAvg_affine W.n W.s W.blocks W.first (fun _ => (0 : ℝ)) 0 0
      simpa using h.symm
    rw [h0]
    exact HubbardTexture.scaleAvg_mono W.n W.s fun t htlo _ =>
      (hshift_bd a t (W.first.trans htlo)).1
  · unfold Pair.q
    calc
      ∑ a : Fin Dim.d2.toNat, HubbardFerro.scaleAvg W.n W.s
          (pf.shifted Y R (fun _ _ => HubbardTexture.sq2) a)
        ≤ ∑ _a : Fin Dim.d2.toNat, (4 * R ^ 2 * (Y.card : ℝ)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          change HubbardTexture.scaleAvg W.n W.s _ ≤ _
          have hconst : 4 * R ^ 2 * (Y.card : ℝ) =
              HubbardTexture.scaleAvg W.n W.s (fun _ => 4 * R ^ 2 * (Y.card : ℝ)) := by
            have h := HubbardTexture.scaleAvg_affine W.n W.s W.blocks W.first (fun _ => (0 : ℝ))
              0 (4 * R ^ 2 * (Y.card : ℝ))
            simpa using h.symm
          rw [hconst]
          exact HubbardTexture.scaleAvg_mono W.n W.s fun t htlo _ =>
            (hshift_bd a t (W.first.trans htlo)).2
      _ = 4 * Dim.d2.toReal * R ^ 2 * (Y.card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp [Dim.toReal, Dim.toNat]; ring

lemma pair_qbar_nonneg_le_2d (pf : Pair .d2 L) (W : Window) (R : ℝ) (Y : Region .d2 L) :
    0 ≤ pf.qbar W R Y ∧ pf.qbar W R Y ≤ 4 * Dim.d2.toReal * R ^ 2 * (Y.card : ℝ) := by
  have hq := pair_q_nonneg_le_2d pf W R Y
  have hqb := pf.qbar_bounds W R Y
  exact ⟨(mul_nonneg W.elliptic.le hq.1).trans hqb.1, hqb.2.trans hq.2⟩

lemma integrable_part_scalePair_rawPair_all (P : PartDraw .d2 L p l)
    (φ : TJConf (Sites .d2 L) → ℂ)
    (u : Sites .d2 L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (W : Window) (R μ : ℝ) (Y : Region .d2 L) :
    let pf := fun ω => Absorb.scalePair (partRawPair P φ ω) u hu
    let m := allMeasure (Sites .d2 L) (CellIndex .d2 p)
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).localTrace Y) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).q W R Y) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).qbar W R Y) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).excess W R μ Y) m := by
  intro pf m
  have hpf_Ω : ∀ ω, (pf ω).Ω = Finset.univ := fun _ => rfl
  have hpf_χ : ∀ ω, (pf ω).χ = partLabelSpinor P ω := fun _ => rfl
  have hm := measurable_part_pair_family_2d P pf Finset.univ hpf_Ω hpf_χ
    (fun a b => by
      have heq : (fun ω => (pf ω).Γ a b) =
          fun ω => (u a.1 : ℂ) * partRawDensityMatrix P φ ω a b * (u b.1 : ℂ) := by
        funext ω; dsimp only [pf]; rw [absorb_scalePair_eq_out, Outside.scalePair_Γ_apply, partRawPair_Γ]
      rw [heq]
      exact (measurable_const.mul (measurable_partRawDensityMatrix P φ a b)).mul measurable_const)
    W R μ Y
  have htr_i : Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).localTrace Y) m :=
    integrable_part_weighted_bounded P φ hm.1 fun ω => by
      rw [abs_of_nonneg (pair_localTrace_nonneg_le_2d (pf ω) Y).1]
      exact (pair_localTrace_nonneg_le_2d (pf ω) Y).2
  have hq_i : Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).q W R Y) m :=
    integrable_part_weighted_bounded P φ hm.2.1 fun ω => by
      rw [abs_of_nonneg (pair_q_nonneg_le_2d (pf ω) W R Y).1]
      exact (pair_q_nonneg_le_2d (pf ω) W R Y).2
  have hqb_i : Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).qbar W R Y) m :=
    integrable_part_weighted_bounded P φ hm.2.2.1 fun ω => by
      rw [abs_of_nonneg (pair_qbar_nonneg_le_2d (pf ω) W R Y).1]
      exact (pair_qbar_nonneg_le_2d (pf ω) W R Y).2
  have hex_i : Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).excess W R μ Y) m := by
    have heq : (fun ω => partSpinLabelWeight P φ ω * (pf ω).excess W R μ Y) =
        fun ω => partSpinLabelWeight P φ ω * (pf ω).qbar W R Y -
          (R ^ 2 * μ) * (partSpinLabelWeight P φ ω * (pf ω).localTrace Y) +
          (exchangeDensity Dim.d2.toNat * ((Finset.univ ∩ Y).card : ℝ) / R ^ Dim.d2.toNat) *
            partSpinLabelWeight P φ ω := by
      funext ω; unfold Pair.excess; rw [hpf_Ω ω]; ring
    rw [heq]
    exact (hqb_i.sub (htr_i.const_mul _)).add
      (((integral_partSpinLabelWeight P φ).1).const_mul _)
  exact ⟨htr_i, hq_i, hqb_i, hex_i⟩

lemma integrable_part_scalePair_truncPair_all (P : PartDraw .d2 L p l) (Ω₀ : Region .d2 L)
    (φ : TJConf (Sites .d2 L) → ℂ)
    (u : Sites .d2 L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (W : Window) (R μ : ℝ) (Y : Region .d2 L) :
    let pf := fun ω => Absorb.scalePair (partTruncPair P Ω₀ φ ω) u hu
    let m := allMeasure (Sites .d2 L) (CellIndex .d2 p)
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).localTrace Y) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).q W R Y) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).qbar W R Y) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).excess W R μ Y) m := by
  intro pf m
  have hpf_Ω : ∀ ω, (pf ω).Ω = Ω₀ := fun ω => by
    dsimp only [pf]; rw [absorb_scalePair_eq_out, Outside.scalePair_Ω, partTruncPair_Ω]
  have hpf_χ : ∀ ω, (pf ω).χ = partLabelSpinor P ω := fun _ => rfl
  have hm := measurable_part_pair_family_2d P pf Ω₀ hpf_Ω hpf_χ
    (fun a b => by
      have heq : (fun ω => (pf ω).Γ a b) =
          fun ω => if a.1 ∈ Ω₀ ∧ b.1 ∈ Ω₀ then
            (u a.1 : ℂ) * partRawDensityMatrix P φ ω a b * (u b.1 : ℂ) else 0 := by
        funext ω; dsimp only [pf]
        rw [absorb_scalePair_eq_out, Outside.scalePair_Γ_apply, partTruncPair_Γ_apply]
        split_ifs <;> ring
      rw [heq]
      by_cases hab : a.1 ∈ Ω₀ ∧ b.1 ∈ Ω₀
      · simp only [hab, and_self, ↓reduceIte]
        exact (measurable_const.mul (measurable_partRawDensityMatrix P φ a b)).mul measurable_const
      · simp only [hab, ↓reduceIte]; exact measurable_const)
    W R μ Y
  have htr_i : Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).localTrace Y) m :=
    integrable_part_weighted_bounded P φ hm.1 fun ω => by
      rw [abs_of_nonneg (pair_localTrace_nonneg_le_2d (pf ω) Y).1]
      exact (pair_localTrace_nonneg_le_2d (pf ω) Y).2
  have hq_i : Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).q W R Y) m :=
    integrable_part_weighted_bounded P φ hm.2.1 fun ω => by
      rw [abs_of_nonneg (pair_q_nonneg_le_2d (pf ω) W R Y).1]
      exact (pair_q_nonneg_le_2d (pf ω) W R Y).2
  have hqb_i : Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).qbar W R Y) m :=
    integrable_part_weighted_bounded P φ hm.2.2.1 fun ω => by
      rw [abs_of_nonneg (pair_qbar_nonneg_le_2d (pf ω) W R Y).1]
      exact (pair_qbar_nonneg_le_2d (pf ω) W R Y).2
  have hex_i : Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).excess W R μ Y) m := by
    have heq : (fun ω => partSpinLabelWeight P φ ω * (pf ω).excess W R μ Y) =
        fun ω => partSpinLabelWeight P φ ω * (pf ω).qbar W R Y -
          (R ^ 2 * μ) * (partSpinLabelWeight P φ ω * (pf ω).localTrace Y) +
          (exchangeDensity Dim.d2.toNat * ((Ω₀ ∩ Y).card : ℝ) / R ^ Dim.d2.toNat) *
            partSpinLabelWeight P φ ω := by
      funext ω; unfold Pair.excess; rw [hpf_Ω ω]; ring
    rw [heq]
    exact (hqb_i.sub (htr_i.const_mul _)).add
      (((integral_partSpinLabelWeight P φ).1).const_mul _)
  exact ⟨htr_i, hq_i, hqb_i, hex_i⟩

lemma integrable_part_scalePair_noReadTrunc_all (τ : ℝ) (P : PartDraw .d2 L p l)
    (Z : Region .d2 L) (φ : TJConf (Sites .d2 L) → ℂ)
    (u : Sites .d2 L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (W : Window) (R μ : ℝ) (Y : Region .d2 L) :
    let pf := fun ω => Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ ω) u hu
    let m := allMeasure (Sites .d2 L) (CellIndex .d2 p)
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).localTrace Y) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).q W R Y) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).qbar W R Y) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).excess W R μ Y) m := by
  intro pf m
  refine ⟨integrable_part_by_region τ P Z (fun Ω₀ ω =>
      partSpinLabelWeight P φ ω * (Absorb.scalePair (partTruncPair P Ω₀ φ ω) u hu).localTrace Y)
      (fun Ω₀ => (integrable_part_scalePair_truncPair_all P Ω₀ φ u hu W R μ Y).1),
    integrable_part_by_region τ P Z (fun Ω₀ ω =>
      partSpinLabelWeight P φ ω * (Absorb.scalePair (partTruncPair P Ω₀ φ ω) u hu).q W R Y)
      (fun Ω₀ => (integrable_part_scalePair_truncPair_all P Ω₀ φ u hu W R μ Y).2.1),
    integrable_part_by_region τ P Z (fun Ω₀ ω =>
      partSpinLabelWeight P φ ω * (Absorb.scalePair (partTruncPair P Ω₀ φ ω) u hu).qbar W R Y)
      (fun Ω₀ => (integrable_part_scalePair_truncPair_all P Ω₀ φ u hu W R μ Y).2.2.1),
    integrable_part_by_region τ P Z (fun Ω₀ ω =>
      partSpinLabelWeight P φ ω * (Absorb.scalePair (partTruncPair P Ω₀ φ ω) u hu).excess W R μ Y)
      (fun Ω₀ => (integrable_part_scalePair_truncPair_all P Ω₀ φ u hu W R μ Y).2.2.2)⟩

lemma partSingleMean2D_scalePair_rawPair_localTrace_univ
    (ϕ : Sites .d2 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) (f : Wave .d2 L) :
    partSingleMean2D p l f
      (fun P ω => (Absorb.scalePair (partRawPair P (waveToComplex f) ω) ϕ hϕ).localTrace Finset.univ) =
    Absorb.weightedOccupation ϕ f := by
  unfold partSingleMean2D
  have hP : ∀ P : PartDraw .d2 L p l,
      (∫ ω, partSpinLabelWeight P (waveToComplex f) ω *
        (Absorb.scalePair (partRawPair P (waveToComplex f) ω) ϕ hϕ).localTrace Finset.univ
        ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) = Absorb.weightedOccupation ϕ f := by
    intro P
    let φ := waveToComplex f
    have htr : ∀ ω, partSpinLabelWeight P φ ω *
        (Absorb.scalePair (partRawPair P φ ω) ϕ hϕ).localTrace Finset.univ =
        ∑ X : Finset (Sites .d2 L), blockCount ϕ X * ‖partLabelAmp P φ ω X‖ ^ 2 := by
      intro ω
      rw [absorb_scalePair_eq_out, Outside.scalePair_localTrace]
      exact partSpinLabelWeight_mul_partRawPair_trace P φ ω (fun x => ϕ x ^ 2)
    rw [integral_congr_ae (Filter.Eventually.of_forall htr),
      (integral_partLabelAmp_holes_expect P φ (fun X => blockCount ϕ X)).2]
    change _ = Outside.weightedOccupation ϕ f
    rw [Outside.weightedOccupation_eq_blockCount]
    unfold blockCount
    refine Finset.sum_congr rfl fun η _ => ?_
    simp [φ, waveToComplex]
  have hmean : (uniformLaw (PartDraw .d2 L p l)).mean (fun P =>
      ∫ ω, partSpinLabelWeight P (waveToComplex f) ω *
        (Absorb.scalePair (partRawPair P (waveToComplex f) ω) ϕ hϕ).localTrace Finset.univ
        ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) =
      (uniformLaw (PartDraw .d2 L p l)).mean (fun _ => Absorb.weightedOccupation ϕ f) := by
    congr 1; funext P; exact hP P
  exact hmean.trans ((uniformLaw (PartDraw .d2 L p l)).mean_const _)

lemma partSingleMean2D_rawPair_localTrace (B : Region .d2 L) (f : Wave .d2 L) :
    partSingleMean2D p l f (fun P ω => (partRawPair P (waveToComplex f) ω).localTrace B) =
    occupation .d2 B f := by
  have h1 := partSingleMean2D_scalePair_rawPair_localTrace_univ (p := p) (l := l)
    (Outside.regionInd B) (Outside.regionInd_mem_Icc B) f
  have hlhs : partSingleMean2D p l f (fun P ω => (partRawPair P (waveToComplex f) ω).localTrace B) =
      partSingleMean2D p l f (fun P ω =>
        (Absorb.scalePair (partRawPair P (waveToComplex f) ω)
          (Outside.regionInd B) (Outside.regionInd_mem_Icc B)).localTrace Finset.univ) := by
    refine congrArg (partSingleMean2D p l f) (funext fun P => funext fun ω => ?_)
    rw [absorb_scalePair_eq_out, Outside.scalePair_localTrace]
    unfold Pair.localTrace
    have hcongr : (∑ x : Sites .d2 L, Outside.regionInd B x ^ 2 *
        ∑ i : Fin 2, ((partRawPair P (waveToComplex f) ω).Γ (x, i) (x, i)).re) =
        ∑ x : Sites .d2 L, if x ∈ B then
          ∑ i : Fin 2, ((partRawPair P (waveToComplex f) ω).Γ (x, i) (x, i)).re else 0 :=
      Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ B <;> simp [Outside.regionInd, hx]
    rw [hcongr, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hrhs : Absorb.weightedOccupation (Outside.regionInd B) f = occupation .d2 B f := by
    rw [← Absorb.sum_siteOccupation_eq B f]
    unfold Absorb.weightedOccupation
    have hcongr : (∑ x : Sites .d2 L, Outside.regionInd B x ^ 2 * Absorb.siteOccupation x f) =
        ∑ x : Sites .d2 L, if x ∈ B then Absorb.siteOccupation x f else 0 :=
      Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ B <;> simp [Outside.regionInd, hx]
    rw [hcongr, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hlhs, h1, hrhs]

lemma partSingleMean2D_scalePair_rawPair_localTrace_le (B : Region .d2 L)
    (ϕ : Sites .d2 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) (f : Wave .d2 L) :
    partSingleMean2D p l f
      (fun P ω => (Absorb.scalePair (partRawPair P (waveToComplex f) ω) ϕ hϕ).localTrace B) ≤
    occupation .d2 B f := by
  rw [← partSingleMean2D_rawPair_localTrace (p := p) (l := l) B f]
  unfold partSingleMean2D
  refine (uniformLaw (PartDraw .d2 L p l)).mean_le fun P _ => ?_
  have hi_sc := (integrable_part_scalePair_rawPair_all P (waveToComplex f) ϕ hϕ
    ⟨1, 1, le_rfl, le_rfl, 1 / 2, by norm_num, by norm_num, 1 / 16, by norm_num, by norm_num⟩ 1 0 B).1
  have h1_mem : ∀ x : Sites .d2 L, (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hi_raw : Integrable (fun ω => partSpinLabelWeight P (waveToComplex f) ω *
      (partRawPair P (waveToComplex f) ω).localTrace B)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
    have h1 := (integrable_part_scalePair_rawPair_all P (waveToComplex f) (fun _ => 1) h1_mem
      ⟨1, 1, le_rfl, le_rfl, 1 / 2, by norm_num, by norm_num, 1 / 16, by norm_num, by norm_num⟩ 1 0 B).1
    refine h1.congr (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [absorb_scalePair_eq_out, Outside.scalePair_localTrace]
    simp [Pair.localTrace]
  refine integral_mono hi_sc hi_raw fun ω => mul_le_mul_of_nonneg_left ?_
    (partSpinLabelWeight_nonneg P (waveToComplex f) ω)
  dsimp only
  rw [absorb_scalePair_eq_out]
  exact Outside.scalePair_localTrace_le _ ϕ hϕ B

lemma partSingleMean2D_scalePair_qbar_congr (f : Wave .d2 L)
    {u₁ u₂ : Sites .d2 L → ℝ}
    (hu₁ : ∀ x, u₁ x ∈ Set.Icc (0 : ℝ) 1) (hu₂ : ∀ x, u₂ x ∈ Set.Icc (0 : ℝ) 1)
    (heq : u₁ = u₂) (W : Window) (R : ℝ) (Y : Region .d2 L) :
    partSingleMean2D p l f (fun P ω =>
      (Absorb.scalePair (partRawPair P (waveToComplex f) ω) u₁ hu₁).qbar W R Y) =
    partSingleMean2D p l f (fun P ω =>
      (Absorb.scalePair (partRawPair P (waveToComplex f) ω) u₂ hu₂).qbar W R Y) := by
  subst heq; rfl

lemma partSingleMean2D_add (f : Wave .d2 L)
    (F G : PartDraw .d2 L p l → (CellIndex .d2 p → Label (Sites .d2 L)) → ℝ)
    (hF : ∀ P, Integrable (fun ω => partSpinLabelWeight P (waveToComplex f) ω * F P ω)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)))
    (hG : ∀ P, Integrable (fun ω => partSpinLabelWeight P (waveToComplex f) ω * G P ω)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p))) :
    partSingleMean2D p l f (fun P ω => F P ω + G P ω) =
      partSingleMean2D p l f F + partSingleMean2D p l f G := by
  unfold partSingleMean2D Law.mean
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hadd : (fun ω => partSpinLabelWeight P (waveToComplex f) ω * (F P ω + G P ω)) =
      fun ω => partSpinLabelWeight P (waveToComplex f) ω * F P ω +
        partSpinLabelWeight P (waveToComplex f) ω * G P ω := by
    funext ω; ring
  dsimp only
  rw [← mul_add]; congr 1
  rw [hadd]
  exact integral_add (hF P) (hG P)

lemma partSingleMean2D_sub (f : Wave .d2 L)
    (F G : PartDraw .d2 L p l → (CellIndex .d2 p → Label (Sites .d2 L)) → ℝ)
    (hF : ∀ P, Integrable (fun ω => partSpinLabelWeight P (waveToComplex f) ω * F P ω)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)))
    (hG : ∀ P, Integrable (fun ω => partSpinLabelWeight P (waveToComplex f) ω * G P ω)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p))) :
    partSingleMean2D p l f (fun P ω => F P ω - G P ω) =
      partSingleMean2D p l f F - partSingleMean2D p l f G := by
  unfold partSingleMean2D Law.mean
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hsub : (fun ω => partSpinLabelWeight P (waveToComplex f) ω * (F P ω - G P ω)) =
      fun ω => partSpinLabelWeight P (waveToComplex f) ω * F P ω -
        partSpinLabelWeight P (waveToComplex f) ω * G P ω := by
    funext ω; ring
  dsimp only
  rw [← mul_sub]; congr 1
  rw [hsub]
  exact integral_sub (hF P) (hG P)

lemma partSingleMean2D_scale (f : Wave .d2 L) (c : ℝ)
    (F : PartDraw .d2 L p l → (CellIndex .d2 p → Label (Sites .d2 L)) → ℝ) :
    partSingleMean2D p l f (fun P ω => c * F P ω) = c * partSingleMean2D p l f F := by
  unfold partSingleMean2D Law.mean
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hmul : (fun ω => partSpinLabelWeight P (waveToComplex f) ω * (c * F P ω)) =
      fun ω => c * (partSpinLabelWeight P (waveToComplex f) ω * F P ω) := by
    funext ω; ring
  dsimp only
  rw [hmul, integral_const_mul]; ring

lemma partSingleMean2D_mono (f : Wave .d2 L)
    (F G : PartDraw .d2 L p l → (CellIndex .d2 p → Label (Sites .d2 L)) → ℝ)
    (hF : ∀ P, Integrable (fun ω => partSpinLabelWeight P (waveToComplex f) ω * F P ω)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)))
    (hG : ∀ P, Integrable (fun ω => partSpinLabelWeight P (waveToComplex f) ω * G P ω)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)))
    (hle : ∀ P ω, F P ω ≤ G P ω) :
    partSingleMean2D p l f F ≤ partSingleMean2D p l f G := by
  unfold partSingleMean2D
  refine (uniformLaw (PartDraw .d2 L p l)).mean_le fun P _ =>
    integral_mono (hF P) (hG P) fun ω =>
      mul_le_mul_of_nonneg_left (hle P ω) (partSpinLabelWeight_nonneg P (waveToComplex f) ω)

lemma partSingleMean2D_comm_lawMean {α : Type} [Fintype α] (π : Law α) (f : Wave .d2 L)
    (F : α → PartDraw .d2 L p l → (CellIndex .d2 p → Label (Sites .d2 L)) → ℝ)
    (hF : ∀ a P, Integrable (fun ω => partSpinLabelWeight P (waveToComplex f) ω * F a P ω)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p))) :
    π.mean (fun a => partSingleMean2D p l f (F a)) =
      partSingleMean2D p l f (fun P ω => π.mean (fun a => F a P ω)) := by
  unfold partSingleMean2D Law.mean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hpush : (∑ a : α, π.weight a * ((uniformLaw (PartDraw .d2 L p l)).weight P *
        ∫ ω, partSpinLabelWeight P (waveToComplex f) ω * F a P ω
          ∂allMeasure (Sites .d2 L) (CellIndex .d2 p))) =
      (uniformLaw (PartDraw .d2 L p l)).weight P *
        ∑ a : α, ∫ ω, π.weight a * (partSpinLabelWeight P (waveToComplex f) ω * F a P ω)
          ∂allMeasure (Sites .d2 L) (CellIndex .d2 p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul]; ring
  refine hpush.trans ?_
  rw [← integral_finsetSum Finset.univ fun a _ => (hF a P).const_mul (π.weight a)]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  exact Finset.sum_congr rfl fun a _ => by ring

end PartDrawIntegrability

/-! ### Part 2: Step 4 exact `Statements2D.chiHatQ` partition of unity & Eq. `(7.9)` -/

section PhysicalChiHatStep4

variable {L q : ℕ} [NeZero L]

/-- Concrete Step 4 partition of unity using the exact physical `Statements2D.chiHatQ` cutoff:
* `some Q ↦ chiHatQ q Q.1` (`1` on `3Q`, vanishes outside `5Q`, `≤ 2 / q`-Lipschitz),
* `none   ↦ fun x => ∏ Q ∈ A', chiHatQCompl q Q.1 x` (`sin(θ_Q)` on the unique active cube, `1` elsewhere). -/
def partStep4Chi (q : ℕ) (A' : Finset (Sites .d2 L)) : Option A' → Sites .d2 L → ℝ
  | some Q => chiHatQ q Q.1
  | none => fun x => ∏ Q ∈ A', chiHatQCompl q Q x

lemma chiHatQCompl_mem_Icc (q : ℕ) (Q x : Sites .d2 L) :
    chiHatQCompl q Q x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := chiHatProfile_mem_Icc (chiHatParam_mem_Icc q Q x).1 (chiHatParam_mem_Icc q Q x).2
  unfold chiHatQCompl chiHatAngle
  exact ⟨Real.sin_nonneg_of_mem_Icc ⟨h0, by linarith [Real.pi_pos]⟩, Real.sin_le_one _⟩

lemma partStep4Chi_mem_Icc (q : ℕ) (A' : Finset (Sites .d2 L)) (j : Option A') (x : Sites .d2 L) :
    partStep4Chi q A' j x ∈ Set.Icc (0 : ℝ) 1 := by
  cases j with
  | some Q => exact chiHatQ_mem_Icc q Q.1 x
  | none =>
    refine ⟨Finset.prod_nonneg fun Q _ => (chiHatQCompl_mem_Icc q Q x).1, ?_⟩
    change (∏ Q ∈ A', chiHatQCompl q Q x) ≤ 1
    exact Finset.induction_on A' (by simp) fun a s ha ih => by
      rw [Finset.prod_insert ha]
      exact mul_le_one₀ (chiHatQCompl_mem_Icc q a x).2
        (Finset.prod_nonneg fun Q _ => (chiHatQCompl_mem_Icc q Q x).1) ih

lemma chiHatQCompl_eq_one_of_chiHatQ_eq_zero {Q x : Sites .d2 L}
    (h0 : chiHatQ q Q x = 0) : chiHatQCompl q Q x = 1 := by
  have hsq := chiHatQ_sq_add_compl_sq q Q x
  rw [h0, zero_pow two_ne_zero, zero_add] at hsq
  have hnn := (chiHatQCompl_mem_Icc q Q x).1
  nlinarith [sq_nonneg (chiHatQCompl q Q x - 1)]

lemma chiHatQ_ne_zero_corner_dist (hq : 0 < q) (hL : q ∣ L)
    {Q x : Sites .d2 L} (hQ : Q ∈ corners .d2 L q) (hne : chiHatQ q Q x ≠ 0) :
    torusMaxDist (Whitney.cornerOf q x) Q ≤ 2 * q := by
  have hlt_r : (Whitney.torusDist (enlarged .d2 L q Q) x : ℝ) < (3 * (q : ℝ)) / 4 := by
    by_contra hge
    exact hne (chiHatQ_eq_zero_of_far hq (le_of_not_gt hge))
  have hlt_nat : Whitney.torusDist (enlarged .d2 L q Q) x < q := by
    have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have : (Whitney.torusDist (enlarged .d2 L q Q) x : ℝ) < (q : ℝ) := by linarith only [hlt_r, hq0]
    exact_mod_cast this
  have hQ_cube : Q ∈ cube q Q :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ Q, fun _ => by simp [hq]⟩
  have hUne : (enlarged .d2 L q Q).Nonempty :=
    ⟨Q, Finset.mem_biUnion.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQ, by simp⟩, hQ_cube⟩⟩
  obtain ⟨z, hzU, hdz⟩ := Whitney.exists_mem_torusDist hUne x
  obtain ⟨b, hb_f, hzb⟩ := Finset.mem_biUnion.mp hzU
  obtain ⟨hbc, hbQ⟩ := Finset.mem_filter.mp hb_f
  have hxc : Whitney.cornerOf q x ∈ corners .d2 L q := Whitney.cornerOf_mem_corners x
  have hxz : torusMaxDist x z ≤ 1 * q := by
    rw [← hdz, one_mul]
    exact hlt_nat.le
  have hxb : torusMaxDist (Whitney.cornerOf q x) b ≤ 1 * q :=
    Absorb.torusMaxDist_corners_le_of_mem_cube hq hL hxc hbc
      (Whitney.mem_cube_cornerOf hq x) hzb hxz
  have htri := Whitney.torusMaxDist_triangle (Whitney.cornerOf q x) b Q
  omega

lemma mul_chiHatQ_eq (hq : 0 < q) (hL : q ∣ L)
    {Q : Sites .d2 L} (hQ : Q ∈ corners .d2 L q)
    {φ : Sites .d2 L → ℝ} (hφ1 : ∀ x, torusMaxDist (Whitney.cornerOf q x) Q ≤ 2 * q → φ x = 1)
    (x : Sites .d2 L) :
    φ x * chiHatQ q Q x = chiHatQ q Q x := by
  by_cases h0 : chiHatQ q Q x = 0
  · simp [h0]
  · rw [hφ1 x (chiHatQ_ne_zero_corner_dist hq hL hQ h0), one_mul]

lemma partStep4Chi_at_most_one (hq : 0 < q) (hL : q ∣ L)
    {A' : Finset (Sites .d2 L)} (hA' : A' ⊆ corners .d2 L q)
    (hsep : ∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 5 * q ≤ torusMaxDist Q₁ Q₂)
    (x : Sites .d2 L) {Q₁ Q₂ : Sites .d2 L} (hQ₁ : Q₁ ∈ A') (hQ₂ : Q₂ ∈ A')
    (h1 : chiHatQ q Q₁ x ≠ 0) (h2 : chiHatQ q Q₂ x ≠ 0) :
    Q₁ = Q₂ := by
  by_contra hne
  have hd1 := chiHatQ_ne_zero_corner_dist hq hL (hA' hQ₁) h1
  have hd2 := chiHatQ_ne_zero_corner_dist hq hL (hA' hQ₂) h2
  have h12 := hsep Q₁ hQ₁ Q₂ hQ₂ hne
  have htri := Whitney.torusMaxDist_triangle Q₁ (Whitney.cornerOf q x) Q₂
  rw [Whitney.torusMaxDist_comm Q₁ (Whitney.cornerOf q x)] at htri
  omega

theorem partStep4Chi_sum_sq (hq : 0 < q) (hL : q ∣ L)
    {A' : Finset (Sites .d2 L)} (hA' : A' ⊆ corners .d2 L q)
    (hsep : ∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 5 * q ≤ torusMaxDist Q₁ Q₂)
    (x : Sites .d2 L) :
    ∑ j : Option A', (partStep4Chi q A' j x) ^ 2 = 1 := by
  rw [Fintype.sum_option]
  by_cases hex : ∃ Q : A', chiHatQ q Q.1 x ≠ 0
  · obtain ⟨Q₀, hQ₀⟩ := hex
    have hother : ∀ Q ∈ A', Q ≠ Q₀.1 → chiHatQ q Q x = 0 := fun Q hQ hne => by
      by_contra hnz
      exact hne (partStep4Chi_at_most_one hq hL hA' hsep x hQ Q₀.2 hnz hQ₀)
    have hsum_some : ∑ Q : A', (partStep4Chi q A' (some Q) x) ^ 2 = chiHatQ q Q₀.1 x ^ 2 := by
      rw [Finset.sum_eq_single Q₀]
      · rfl
      · intro Q _ hne
        simp [partStep4Chi, hother Q.1 Q.2 (fun h => hne (Subtype.ext h))]
      · intro h; exact absurd (Finset.mem_univ Q₀) h
    have hprod_none : partStep4Chi q A' none x = chiHatQCompl q Q₀.1 x := by
      change (∏ Q ∈ A', chiHatQCompl q Q x) = chiHatQCompl q Q₀.1 x
      rw [Finset.prod_eq_single Q₀.1]
      · intro Q hQ hne; exact chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hother Q hQ hne)
      · intro h; exact absurd Q₀.2 h
    rw [hsum_some, hprod_none, add_comm]
    exact chiHatQ_sq_add_compl_sq q Q₀.1 x
  · push_neg at hex
    have hsum_some : ∑ Q : A', (partStep4Chi q A' (some Q) x) ^ 2 = 0 :=
      Finset.sum_eq_zero fun Q _ => by simp [partStep4Chi, hex Q]
    have hprod_none : partStep4Chi q A' none x = 1 :=
      Finset.prod_eq_one fun Q hQ => chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hex ⟨Q, hQ⟩)
    rw [hsum_some, hprod_none]; norm_num

lemma abs_chiHatQ_sub_le_dist (hq : 0 < q) (Q : Sites .d2 L) {x y : Sites .d2 L} {t : ℕ}
    (hxy : torusMaxDist x y ≤ t) :
    |chiHatQ q Q x - chiHatQ q Q y| ≤ 2 * (t : ℝ) / (q : ℝ) ∧
    |chiHatQCompl q Q x - chiHatQCompl q Q y| ≤ 3 * (t : ℝ) / (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hd : |(Whitney.torusDist (enlarged .d2 L q Q) x : ℝ) -
      (Whitney.torusDist (enlarged .d2 L q Q) y : ℝ)| ≤ (t : ℝ) :=
    (Whitney.abs_torusDist_sub_le (enlarged .d2 L q Q) x y).trans (by exact_mod_cast hxy)
  have hparam : |chiHatParam q Q x - chiHatParam q Q y| ≤ 4 * (t : ℝ) / (3 * (q : ℝ)) := by
    unfold chiHatParam
    calc |min 1 ((4 * (Whitney.torusDist (enlarged .d2 L q Q) x : ℝ)) / (3 * (q : ℝ))) -
          min 1 ((4 * (Whitney.torusDist (enlarged .d2 L q Q) y : ℝ)) / (3 * (q : ℝ)))|
        ≤ |(4 * (Whitney.torusDist (enlarged .d2 L q Q) x : ℝ)) / (3 * (q : ℝ)) -
            (4 * (Whitney.torusDist (enlarged .d2 L q Q) y : ℝ)) / (3 * (q : ℝ))| :=
          abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
      _ = (4 / (3 * (q : ℝ))) * |(Whitney.torusDist (enlarged .d2 L q Q) x : ℝ) -
            (Whitney.torusDist (enlarged .d2 L q Q) y : ℝ)| := by
          rw [show (4 * (Whitney.torusDist (enlarged .d2 L q Q) x : ℝ)) / (3 * (q : ℝ)) -
              (4 * (Whitney.torusDist (enlarged .d2 L q Q) y : ℝ)) / (3 * (q : ℝ)) =
              (4 / (3 * (q : ℝ))) * ((Whitney.torusDist (enlarged .d2 L q Q) x : ℝ) -
                (Whitney.torusDist (enlarged .d2 L q Q) y : ℝ)) by ring,
            abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ 4 * (t : ℝ) / (3 * (q : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 4 / (3 * (q : ℝ)))
          linarith [show 4 / (3 * (q : ℝ)) * (t : ℝ) = 4 * (t : ℝ) / (3 * (q : ℝ)) by ring]
  constructor
  · calc |chiHatQ q Q x - chiHatQ q Q y|
        ≤ (3 / 2 : ℝ) * |chiHatParam q Q x - chiHatParam q Q y| :=
          abs_cos_chiHatProfile_sub_le (chiHatParam_mem_Icc q Q x).1 (chiHatParam_mem_Icc q Q x).2
            (chiHatParam_mem_Icc q Q y).1 (chiHatParam_mem_Icc q Q y).2
      _ ≤ (3 / 2 : ℝ) * (4 * (t : ℝ) / (3 * (q : ℝ))) :=
          mul_le_mul_of_nonneg_left hparam (by positivity)
      _ = 2 * (t : ℝ) / (q : ℝ) := by field_simp [hq0.ne']; ring
  · calc |chiHatQCompl q Q x - chiHatQCompl q Q y|
        ≤ |chiHatAngle q Q x - chiHatAngle q Q y| := Real.abs_sin_sub_sin_le _ _
      _ ≤ 2 * |chiHatParam q Q x - chiHatParam q Q y| :=
          abs_chiHatProfile_sub_le (chiHatParam_mem_Icc q Q x).1 (chiHatParam_mem_Icc q Q x).2
            (chiHatParam_mem_Icc q Q y).1 (chiHatParam_mem_Icc q Q y).2
      _ ≤ 2 * (4 * (t : ℝ) / (3 * (q : ℝ))) :=
          mul_le_mul_of_nonneg_left hparam (by positivity)
      _ ≤ 3 * (t : ℝ) / (q : ℝ) := by
          have h1 : 2 * (4 * (t : ℝ) / (3 * (q : ℝ))) = (8 / 3 : ℝ) * ((t : ℝ) / (q : ℝ)) := by ring
          have h2 : 3 * (t : ℝ) / (q : ℝ) = 3 * ((t : ℝ) / (q : ℝ)) := by ring
          have hnn : 0 ≤ (t : ℝ) / (q : ℝ) := by positivity
          linarith

/-- On adjacent sites with `7 * q`-separated `A'`, `partStep4Chi q A' none` is `3 / q`-Lipschitz! -/
theorem partStep4Chi_none_lipschitz (D : Grid .d2 L q)
    {A' : Finset (Sites .d2 L)} (hA' : A' ⊆ corners .d2 L q)
    (hsep : ∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 7 * q ≤ torusMaxDist Q₁ Q₂)
    {x y : Sites .d2 L} (hadj : (torusGraph 2 L).Adj x y) :
    |partStep4Chi q A' none x - partStep4Chi q A' none y| ≤ 3 / (q : ℝ) := by
  have hsep5 : ∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 5 * q ≤ torusMaxDist Q₁ Q₂ :=
    fun Q₁ h1 Q₂ h2 hne => le_trans (by omega) (hsep Q₁ h1 Q₂ h2 hne)
  have hxy1 : torusMaxDist x y ≤ 1 := (Whitney.torusMaxDist_of_adj hadj).le
  have hprod_eq : ∀ z : Sites .d2 L, ∀ Q₀ ∈ A', chiHatQ q Q₀ z ≠ 0 →
      partStep4Chi q A' none z = chiHatQCompl q Q₀ z := fun z Q₀ hQ₀ hnz => by
    change (∏ Q ∈ A', chiHatQCompl q Q z) = chiHatQCompl q Q₀ z
    rw [Finset.prod_eq_single Q₀]
    · intro Q hQ hne
      exact chiHatQCompl_eq_one_of_chiHatQ_eq_zero (by
        by_contra h; exact hne (partStep4Chi_at_most_one D.positive D.divides hA' hsep5 z hQ hQ₀ h hnz))
    · intro h; exact absurd hQ₀ h
  by_cases hx : ∃ Q₁ ∈ A', chiHatQ q Q₁ x ≠ 0
  · obtain ⟨Q₁, hQ₁, hnz1⟩ := hx
    have hpx := hprod_eq x Q₁ hQ₁ hnz1
    by_cases hy : ∃ Q₂ ∈ A', chiHatQ q Q₂ y ≠ 0
    · obtain ⟨Q₂, hQ₂, hnz2⟩ := hy
      have hQeq : Q₁ = Q₂ := by
        by_contra hne
        have hq_pos := D.positive
        have hd1 := chiHatQ_ne_zero_corner_dist D.positive D.divides (hA' hQ₁) hnz1
        have hd2 := chiHatQ_ne_zero_corner_dist D.positive D.divides (hA' hQ₂) hnz2
        have hxy_c : torusMaxDist (Whitney.cornerOf q x) (Whitney.cornerOf q y) ≤ 1 * q :=
          WeakExchange.Exterior.corners_near D (k := 1) (by simpa using hxy1.trans D.positive)
        have h12 := hsep Q₁ hQ₁ Q₂ hQ₂ hne
        have t1 := Whitney.torusMaxDist_triangle Q₁ (Whitney.cornerOf q x) (Whitney.cornerOf q y)
        have t2 := Whitney.torusMaxDist_triangle Q₁ (Whitney.cornerOf q y) Q₂
        rw [Whitney.torusMaxDist_comm Q₁ (Whitney.cornerOf q x)] at t1
        omega
      subst hQeq
      rw [hpx, hprod_eq y Q₁ hQ₁ hnz2]
      exact chiHatQ_compl_lipschitz D.positive Q₁ hadj
    · push_neg at hy
      have hpy : partStep4Chi q A' none y = 1 :=
        Finset.prod_eq_one fun Q hQ => chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hy Q hQ)
      rw [hpx, hpy, ← chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hy Q₁ hQ₁)]
      exact chiHatQ_compl_lipschitz D.positive Q₁ hadj
  · push_neg at hx
    have hpx : partStep4Chi q A' none x = 1 :=
      Finset.prod_eq_one fun Q hQ => chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hx Q hQ)
    by_cases hy : ∃ Q₂ ∈ A', chiHatQ q Q₂ y ≠ 0
    · obtain ⟨Q₂, hQ₂, hnz2⟩ := hy
      rw [hpx, hprod_eq y Q₂ hQ₂ hnz2, ← chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hx Q₂ hQ₂)]
      exact chiHatQ_compl_lipschitz D.positive Q₂ hadj
    · push_neg at hy
      have hpy : partStep4Chi q A' none y = 1 :=
        Finset.prod_eq_one fun Q hQ => chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hy Q hQ)
      rw [hpx, hpy, sub_self, abs_zero]; positivity

theorem partStep4Chi_grad_sq_le (hq : 0 < q) (hL : q ∣ L)
    {A' : Finset (Sites .d2 L)} (hA' : A' ⊆ corners .d2 L q)
    (hsep : ∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 5 * q ≤ torusMaxDist Q₁ Q₂)
    (x y : Sites .d2 L) {t : ℕ} (hxy : torusMaxDist x y ≤ t) :
    ∑ j : Option A', (partStep4Chi q A' j x - partStep4Chi q A' j y) ^ 2 ≤
      (t : ℝ) ^ 2 * (44 / (q : ℝ) ^ 2) := by
  classical
  have hprod_eq : ∀ z : Sites .d2 L, ∀ Q₀ ∈ A', chiHatQ q Q₀ z ≠ 0 →
      partStep4Chi q A' none z = chiHatQCompl q Q₀ z := fun z Q₀ hQ₀ hnz => by
    change (∏ Q ∈ A', chiHatQCompl q Q z) = chiHatQCompl q Q₀ z
    rw [Finset.prod_eq_single Q₀]
    · intro Q hQ hne
      exact chiHatQCompl_eq_one_of_chiHatQ_eq_zero (by
        by_contra h; exact hne (partStep4Chi_at_most_one hq hL hA' hsep z hQ hQ₀ h hnz))
    · intro h; exact absurd hQ₀ h
  have hnone_abs : |partStep4Chi q A' none x - partStep4Chi q A' none y| ≤ 6 * (t : ℝ) / (q : ℝ) := by
    by_cases hx : ∃ Q₁ ∈ A', chiHatQ q Q₁ x ≠ 0
    · obtain ⟨Q₁, hQ₁, hnz1⟩ := hx
      rw [hprod_eq x Q₁ hQ₁ hnz1]
      by_cases hy : ∃ Q₂ ∈ A', chiHatQ q Q₂ y ≠ 0
      · obtain ⟨Q₂, hQ₂, hnz2⟩ := hy
        rw [hprod_eq y Q₂ hQ₂ hnz2]
        by_cases heq : Q₁ = Q₂
        · subst heq
          exact ((abs_chiHatQ_sub_le_dist hq Q₁ hxy).2).trans (by
            have : 0 ≤ (t : ℝ) / (q : ℝ) := by positivity
            linarith [show 3 * (t : ℝ) / (q : ℝ) = 3 * ((t : ℝ) / (q : ℝ)) by ring,
              show 6 * (t : ℝ) / (q : ℝ) = 6 * ((t : ℝ) / (q : ℝ)) by ring])
        · have h1y : chiHatQ q Q₁ y = 0 := by
            by_contra h; exact heq (partStep4Chi_at_most_one hq hL hA' hsep y hQ₁ hQ₂ h hnz2)
          have h2x : chiHatQ q Q₂ x = 0 := by
            by_contra h; exact heq (partStep4Chi_at_most_one hq hL hA' hsep x hQ₁ hQ₂ hnz1 h)
          have hc1 : chiHatQCompl q Q₁ y = 1 := chiHatQCompl_eq_one_of_chiHatQ_eq_zero h1y
          have hc2 : chiHatQCompl q Q₂ x = 1 := chiHatQCompl_eq_one_of_chiHatQ_eq_zero h2x
          calc |chiHatQCompl q Q₁ x - chiHatQCompl q Q₂ y|
              ≤ |chiHatQCompl q Q₁ x - 1| + |1 - chiHatQCompl q Q₂ y| := abs_sub_le _ 1 _
            _ = |chiHatQCompl q Q₁ x - chiHatQCompl q Q₁ y| +
                |chiHatQCompl q Q₂ x - chiHatQCompl q Q₂ y| := by rw [hc1, hc2]
            _ ≤ 3 * (t : ℝ) / (q : ℝ) + 3 * (t : ℝ) / (q : ℝ) :=
                add_le_add (abs_chiHatQ_sub_le_dist hq Q₁ hxy).2 (abs_chiHatQ_sub_le_dist hq Q₂ hxy).2
            _ = 6 * (t : ℝ) / (q : ℝ) := by ring
      · push_neg at hy
        have hpy : partStep4Chi q A' none y = 1 :=
          Finset.prod_eq_one fun Q hQ => chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hy Q hQ)
        rw [hpy, ← chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hy Q₁ hQ₁)]
        exact ((abs_chiHatQ_sub_le_dist hq Q₁ hxy).2).trans (by
          have : 0 ≤ (t : ℝ) / (q : ℝ) := by positivity
          linarith [show 3 * (t : ℝ) / (q : ℝ) = 3 * ((t : ℝ) / (q : ℝ)) by ring,
            show 6 * (t : ℝ) / (q : ℝ) = 6 * ((t : ℝ) / (q : ℝ)) by ring])
    · push_neg at hx
      have hpx : partStep4Chi q A' none x = 1 :=
        Finset.prod_eq_one fun Q hQ => chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hx Q hQ)
      rw [hpx]
      by_cases hy : ∃ Q₂ ∈ A', chiHatQ q Q₂ y ≠ 0
      · obtain ⟨Q₂, hQ₂, hnz2⟩ := hy
        rw [hprod_eq y Q₂ hQ₂ hnz2, ← chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hx Q₂ hQ₂)]
        exact ((abs_chiHatQ_sub_le_dist hq Q₂ hxy).2).trans (by
          have : 0 ≤ (t : ℝ) / (q : ℝ) := by positivity
          linarith [show 3 * (t : ℝ) / (q : ℝ) = 3 * ((t : ℝ) / (q : ℝ)) by ring,
            show 6 * (t : ℝ) / (q : ℝ) = 6 * ((t : ℝ) / (q : ℝ)) by ring])
      · push_neg at hy
        have hpy : partStep4Chi q A' none y = 1 :=
          Finset.prod_eq_one fun Q hQ => chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hy Q hQ)
        rw [hpy, sub_self, abs_zero]; positivity
  have hnone_sq : (partStep4Chi q A' none x - partStep4Chi q A' none y) ^ 2 ≤
      (6 * (t : ℝ) / (q : ℝ)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hnone_abs 2
  let Sx : Finset A' := Finset.univ.filter fun Q => chiHatQ q Q.1 x ≠ 0
  let Sy : Finset A' := Finset.univ.filter fun Q => chiHatQ q Q.1 y ≠ 0
  have hSx_card : Sx.card ≤ 1 := Finset.card_le_one.mpr fun Q₁ h1 Q₂ h2 =>
    Subtype.ext (partStep4Chi_at_most_one hq hL hA' hsep x Q₁.2 Q₂.2
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
  have hSy_card : Sy.card ≤ 1 := Finset.card_le_one.mpr fun Q₁ h1 Q₂ h2 =>
    Subtype.ext (partStep4Chi_at_most_one hq hL hA' hsep y Q₁.2 Q₂.2
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
  have hsome_le : ∑ Q : A', (partStep4Chi q A' (some Q) x - partStep4Chi q A' (some Q) y) ^ 2 ≤
      2 * (2 * (t : ℝ) / (q : ℝ)) ^ 2 := by
    calc ∑ Q : A', (partStep4Chi q A' (some Q) x - partStep4Chi q A' (some Q) y) ^ 2
        = ∑ Q ∈ Sx ∪ Sy, (partStep4Chi q A' (some Q) x - partStep4Chi q A' (some Q) y) ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun Q _ hnot => ?_
          have hx0 : chiHatQ q Q.1 x = 0 := by
            by_contra h; exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          have hy0 : chiHatQ q Q.1 y = 0 := by
            by_contra h; exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          simp [partStep4Chi, hx0, hy0]
      _ ≤ ∑ _Q ∈ Sx ∪ Sy, (2 * (t : ℝ) / (q : ℝ)) ^ 2 := Finset.sum_le_sum fun Q _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_chiHatQ_sub_le_dist hq Q.1 hxy).1 2
      _ = ((Sx ∪ Sy).card : ℝ) * (2 * (t : ℝ) / (q : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (2 * (t : ℝ) / (q : ℝ)) ^ 2 := by
          have hc : ((Sx ∪ Sy).card : ℝ) ≤ 2 := by
            exact_mod_cast ((Finset.card_union_le Sx Sy).trans (by omega))
          exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  rw [Fintype.sum_option]
  have hcalc : (6 * (t : ℝ) / (q : ℝ)) ^ 2 + 2 * (2 * (t : ℝ) / (q : ℝ)) ^ 2 =
      (t : ℝ) ^ 2 * (44 / (q : ℝ) ^ 2) := by ring
  linarith only [hnone_sq, hsome_le, hcalc]

theorem partStep4Chi_const_outside (D : Grid .d2 L q)
    {A' : Finset (Sites .d2 L)} (hA' : A' ⊆ corners .d2 L q)
    {x y : Sites .d2 L}
    (hx : x ∉ (A'.biUnion (neighborhood .d2 q 3)).biUnion (cube q))
    (hxy : torusMaxDist x y ≤ q) :
    ∀ j : Option A', partStep4Chi q A' j y = partStep4Chi q A' j x := by
  have hzero : ∀ z : Sites .d2 L, torusMaxDist x z ≤ q →
      ∀ Q ∈ A', chiHatQ q Q z = 0 := by
    intro z hxz Q hQ
    by_contra hne
    have hdQ := chiHatQ_ne_zero_corner_dist D.positive D.divides (hA' hQ) hne
    have hcx : Whitney.cornerOf q x ∈ corners .d2 L q := Whitney.cornerOf_mem_corners x
    have hxz_c : torusMaxDist (Whitney.cornerOf q x) (Whitney.cornerOf q z) ≤ 1 * q :=
      WeakExchange.Exterior.corners_near D (k := 1) (by simpa using hxz)
    have hxQ : torusMaxDist (Whitney.cornerOf q x) Q ≤ 3 * q := by
      have ht := Whitney.torusMaxDist_triangle (Whitney.cornerOf q x) (Whitney.cornerOf q z) Q
      omega
    exact hx (Finset.mem_biUnion.mpr ⟨Whitney.cornerOf q x,
      Finset.mem_biUnion.mpr ⟨Q, hQ, (Absorb.mem_neighborhood_iff D.positive D.divides (hA' hQ) hcx).mpr hxQ⟩,
      Whitney.mem_cube_cornerOf D.positive x⟩)
  have hx0 := hzero x (by simp [Whitney.torusMaxDist_self])
  have hy0 := hzero y hxy
  intro j
  cases j with
  | some Q => simp [partStep4Chi, hx0 Q.1 Q.2, hy0 Q.1 Q.2]
  | none =>
    change (∏ Q ∈ A', chiHatQCompl q Q y) = ∏ Q ∈ A', chiHatQCompl q Q x
    rw [Finset.prod_eq_one fun Q hQ => chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hy0 Q hQ),
      Finset.prod_eq_one fun Q hQ => chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hx0 Q hQ)]

private lemma scalePair_scalePair_qbar_eq_part (pf : Pair .d2 L)
    (φ χ : Sites .d2 L → ℝ) (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (hφχ : ∀ x, φ x * χ x ∈ Set.Icc (0 : ℝ) 1)
    (W : Window) (R : ℝ) (Y : Region .d2 L) :
    (Outside.scalePair (Outside.scalePair pf φ hφ) χ hχ).qbar W R Y =
      (Outside.scalePair pf (fun x => φ x * χ x) hφχ).qbar W R Y := by
  have hF : (Outside.scalePair (Outside.scalePair pf φ hφ) χ hχ).F =
      (Outside.scalePair pf (fun x => φ x * χ x) hφχ).F := by
    ext ⟨z, j⟩ k
    rw [Outside.scalePair_F_apply, Outside.scalePair_F_apply, Outside.scalePair_F_apply]
    push_cast; ring
  have hline : ∀ z, (Outside.scalePair (Outside.scalePair pf φ hφ) χ hχ).line z =
      (Outside.scalePair pf (fun x => φ x * χ x) hφχ).line z := fun _ => rfl
  unfold Pair.qbar HubbardFerro.scaleAvg Pair.shifted Pair.bondForm Pair.deltaColumn
  simp_rw [hF, hline]

/-- **Physical Step 4 `D_chi` localization onto `A'` + remainder `none` on `PartDraw .d2 L p₁ l₁`**. -/
theorem step4_D_chi_split_part_2d {p₁ l₁ : ℕ} [NeZero p₁] (D : Grid .d2 L q) (W : Window)
    (hα0 : 0 ≤ W.α) (hα1 : W.α ≤ 1) (hst : W.stop ≤ q) {R : ℝ} (hR : 0 < R)
    {A' : Finset (Sites .d2 L)} (hA' : A' ⊆ corners .d2 L q)
    (hsep : ∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 5 * q ≤ torusMaxDist Q₁ Q₂)
    (φ : Sites .d2 L → ℝ) (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hφ1 : ∀ Q ∈ A', ∀ x, torusMaxDist (Whitney.cornerOf q x) Q ≤ 2 * q → φ x = 1)
    (f : Wave .d2 L) :
    let S₃ : Region .d2 L := (A'.biUnion (neighborhood .d2 q 3)).biUnion (cube q);
    let χ_rem : Sites .d2 L → ℝ := partStep4Chi q A' none;
    let hrem : ∀ x, φ x * χ_rem x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
      ⟨mul_nonneg (hφ x).1 (partStep4Chi_mem_Icc q A' none x).1,
       (mul_le_of_le_one_right (hφ x).1 (partStep4Chi_mem_Icc q A' none x).2).trans (hφ x).2⟩;
    let s₁ : ℝ := (q : ℝ) / R;
    ((∑ Q ∈ A', D_Q_phys p₁ l₁ q W R f Q) +
        D_chi p₁ l₁ W R (fun x => φ x * χ_rem x) hrem f -
        (176 / s₁ ^ 2) * occupation .d2 S₃ f ≤
      D_chi p₁ l₁ W R φ hφ f) ∧
    (Absorb.weightedKinetic .d2 R (fun x => φ x * χ_rem x) f ≤
      Absorb.weightedKinetic .d2 R φ f + (88 / s₁ ^ 2) * occupation .d2 S₃ f) := by
  intro S₃ χ_rem hrem s₁
  have hq0 : (0 : ℝ) < q := by exact_mod_cast D.positive
  have hB : 0 ≤ (44 : ℝ) / (q : ℝ) ^ 2 := by positivity
  have hcoef : 2 * R ^ 2 * (44 / (q : ℝ) ^ 2) = 88 / s₁ ^ 2 := by
    dsimp only [s₁]; field_simp [hR.ne', hq0.ne']; ring
  let χ := partStep4Chi q A'
  let hχ := partStep4Chi_mem_Icc q A'
  have hsum := partStep4Chi_sum_sq D.positive D.divides hA' hsep
  have hφ_abs : ∀ x, |φ x| ≤ 1 := fun x => abs_le.mpr ⟨by linarith [(hφ x).1], (hφ x).2⟩
  have hφχ_mem : ∀ j : Option A', ∀ x, φ x * χ j x ∈ Set.Icc (0 : ℝ) 1 := fun j x =>
    ⟨mul_nonneg (hφ x).1 (hχ j x).1,
     (mul_le_of_le_one_right (hφ x).1 (hχ j x).2).trans (hφ x).2⟩
  -- 1. Kinetic localization
  have hkin := weightedKinetic_partition_unity_2d R hB S₃ φ hφ_abs χ hsum
    (fun x hx y hadj j =>
      partStep4Chi_const_outside D hA' hx ((Whitney.torusMaxDist_of_adj hadj).le.trans D.positive) j)
    (fun x y hadj => by
      have h1 := partStep4Chi_grad_sq_le D.positive D.divides hA' hsep x y (t := 1)
        (Whitney.torusMaxDist_of_adj hadj).le
      have hsym : ∑ j : Option A', (χ j y - χ j x) ^ 2 = ∑ j : Option A', (χ j x - χ j y) ^ 2 :=
        Finset.sum_congr rfl fun _ _ => by ring
      simpa [hsym] using h1)
    f
  rw [hcoef] at hkin
  have hkin_eq_abs : ∀ u : Sites .d2 L → ℝ,
      Outside.weightedKinetic .d2 R u f = Absorb.weightedKinetic .d2 R u f := fun _ => rfl
  simp_rw [hkin_eq_abs] at hkin
  have hkin_split :
      (∑ j : Option A', Absorb.weightedKinetic .d2 R (fun x => φ x * χ j x) f) =
      Absorb.weightedKinetic .d2 R (fun x => φ x * χ_rem x) f +
        ∑ Q ∈ A', Absorb.weightedKinetic .d2 R (chiHatQ q Q) f := by
    rw [Fintype.sum_option]
    congr 1
    rw [← Finset.sum_coe_sort A' (fun Q => Absorb.weightedKinetic .d2 R (chiHatQ q Q) f)]
    refine Finset.sum_congr rfl fun Q _ => ?_
    have hfun : (fun x => φ x * χ (some Q) x) = chiHatQ q Q.1 := funext fun x =>
      mul_chiHatQ_eq D.positive D.divides (hA' Q.2) (hφ1 Q.1 Q.2) x
    rw [hfun]
  have hkin_lo :
      Absorb.weightedKinetic .d2 R (fun x => φ x * χ_rem x) f +
        ∑ Q ∈ A', Absorb.weightedKinetic .d2 R (chiHatQ q Q) f -
        (88 / s₁ ^ 2) * occupation .d2 S₃ f ≤
      Absorb.weightedKinetic .d2 R φ f := by
    rw [← hkin_split]; linarith [(abs_le.mp hkin).2]
  have hkin_rem :
      Absorb.weightedKinetic .d2 R (fun x => φ x * χ_rem x) f ≤
      Absorb.weightedKinetic .d2 R φ f + (88 / s₁ ^ 2) * occupation .d2 S₃ f := by
    have hsum_nn : 0 ≤ ∑ Q ∈ A', Absorb.weightedKinetic .d2 R (chiHatQ q Q) f :=
      Finset.sum_nonneg fun Q _ => Outside.weightedKinetic_nonneg R (chiHatQ q Q) f
    linarith [hkin_lo, hsum_nn]
  -- 2. Integrated `qbar` localization on `PartDraw .d2 L p₁ l₁`
  let Qmean (u : Sites .d2 L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) : ℝ :=
    partSingleMean2D p₁ l₁ f fun P₁ ω₁ =>
      (Absorb.scalePair (partRawPair P₁ (waveToComplex f) ω₁) u hu).qbar W R Finset.univ
  have hqbar_mean :
      Qmean φ hφ - (88 / s₁ ^ 2) * occupation .d2 S₃ f ≤
      Qmean (fun x => φ x * χ_rem x) hrem +
        ∑ Q ∈ A', Qmean (chiHatQ q Q) (chiHatQ_mem_Icc q Q) := by
    have hpt : ∀ (P₁ : PartDraw .d2 L p₁ l₁) (ω₁ : CellIndex .d2 p₁ → Label (Sites .d2 L)),
        let p₀ := Outside.scalePair (partRawPair P₁ (waveToComplex f) ω₁) φ hφ
        p₀.qbar W R Finset.univ - (88 / s₁ ^ 2) * p₀.localTrace S₃ ≤
        ∑ j : Option A',
          (Outside.scalePair (partRawPair P₁ (waveToComplex f) ω₁)
            (fun x => φ x * χ j x) (hφχ_mem j)).qbar W R Finset.univ := by
      intro P₁ ω₁ p₀
      have hq := qbar_partition_unity_2d p₀ W hα0 hα1 R hB S₃ χ hχ hsum
        (fun x hx a t ht j => by
          have hax := WeakExchange.Exterior.axis_dist x a t
          exact ⟨partStep4Chi_const_outside D hA' hx (hax.1.trans (ht.le.trans hst)) j,
            partStep4Chi_const_outside D hA' hx (hax.2.trans (ht.le.trans hst)) j⟩)
        (fun x a t _ _ =>
          partStep4Chi_grad_sq_le D.positive D.divides hA' hsep x _ (WeakExchange.Exterior.axis_dist x a t).1)
      rw [hcoef] at hq
      have hsc : ∀ j : Option A',
          (Outside.scalePair p₀ (χ j) (hχ j)).qbar W R Finset.univ =
          (Outside.scalePair (partRawPair P₁ (waveToComplex f) ω₁)
            (fun x => φ x * χ j x) (hφχ_mem j)).qbar W R Finset.univ := fun j =>
        scalePair_scalePair_qbar_eq_part _ φ (χ j) hφ (hχ j) (hφχ_mem j) W R Finset.univ
      simp_rw [hsc] at hq
      linarith [(abs_le.mp hq).1]
    have hP_ineq : ∀ P₁ : PartDraw .d2 L p₁ l₁,
        (∫ ω₁, partSpinLabelWeight P₁ (waveToComplex f) ω₁ *
            (Absorb.scalePair (partRawPair P₁ (waveToComplex f) ω₁) φ hφ).qbar W R Finset.univ
          ∂allMeasure (Sites .d2 L) (CellIndex .d2 p₁)) -
        (88 / s₁ ^ 2) * (∫ ω₁, partSpinLabelWeight P₁ (waveToComplex f) ω₁ *
            (Absorb.scalePair (partRawPair P₁ (waveToComplex f) ω₁) φ hφ).localTrace S₃
          ∂allMeasure (Sites .d2 L) (CellIndex .d2 p₁)) ≤
        ∑ j : Option A', ∫ ω₁, partSpinLabelWeight P₁ (waveToComplex f) ω₁ *
            (Absorb.scalePair (partRawPair P₁ (waveToComplex f) ω₁)
              (fun x => φ x * χ j x) (hφχ_mem j)).qbar W R Finset.univ
          ∂allMeasure (Sites .d2 L) (CellIndex .d2 p₁) := by
      intro P₁
      have hi_φ := integrable_part_scalePair_rawPair_all P₁ (waveToComplex f) φ hφ W R 0 Finset.univ
      have hi_tr := (integrable_part_scalePair_rawPair_all P₁ (waveToComplex f) φ hφ W R 0 S₃).1
      have hi_j : ∀ j : Option A',
          Integrable (fun ω₁ => partSpinLabelWeight P₁ (waveToComplex f) ω₁ *
            (Absorb.scalePair (partRawPair P₁ (waveToComplex f) ω₁)
              (fun x => φ x * χ j x) (hφχ_mem j)).qbar W R Finset.univ)
            (allMeasure (Sites .d2 L) (CellIndex .d2 p₁)) := fun j =>
        (integrable_part_scalePair_rawPair_all P₁ (waveToComplex f)
          (fun x => φ x * χ j x) (hφχ_mem j) W R 0 Finset.univ).2.2.1
      rw [← integral_const_mul, ← integral_sub hi_φ.2.2.1 (hi_tr.const_mul _),
        ← integral_finset_sum Finset.univ (fun j _ => hi_j j)]
      refine integral_mono (hi_φ.2.2.1.sub (hi_tr.const_mul _))
        (integrable_finset_sum Finset.univ fun j _ => hi_j j) fun ω₁ => ?_
      have hw := partSpinLabelWeight_nonneg P₁ (waveToComplex f) ω₁
      have hm := mul_le_mul_of_nonneg_left (hpt P₁ ω₁) hw
      rw [Finset.mul_sum] at hm
      simp_rw [absorb_scalePair_eq_out]
      linarith
    have hmean := (uniformLaw (PartDraw .d2 L p₁ l₁)).mean_le fun P₁ _ => hP_ineq P₁
    have hlhs : (uniformLaw (PartDraw .d2 L p₁ l₁)).mean (fun P₁ =>
        (∫ ω₁, partSpinLabelWeight P₁ (waveToComplex f) ω₁ *
            (Absorb.scalePair (partRawPair P₁ (waveToComplex f) ω₁) φ hφ).qbar W R Finset.univ
          ∂allMeasure (Sites .d2 L) (CellIndex .d2 p₁)) -
        (88 / s₁ ^ 2) * (∫ ω₁, partSpinLabelWeight P₁ (waveToComplex f) ω₁ *
            (Absorb.scalePair (partRawPair P₁ (waveToComplex f) ω₁) φ hφ).localTrace S₃
          ∂allMeasure (Sites .d2 L) (CellIndex .d2 p₁))) =
        Qmean φ hφ - (88 / s₁ ^ 2) * partSingleMean2D p₁ l₁ f
          (fun P₁ ω₁ => (Absorb.scalePair (partRawPair P₁ (waveToComplex f) ω₁) φ hφ).localTrace S₃) := by
      unfold Qmean partSingleMean2D Law.mean
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    have hrhs : (uniformLaw (PartDraw .d2 L p₁ l₁)).mean (fun P₁ =>
        ∑ j : Option A', ∫ ω₁, partSpinLabelWeight P₁ (waveToComplex f) ω₁ *
            (Absorb.scalePair (partRawPair P₁ (waveToComplex f) ω₁)
              (fun x => φ x * χ j x) (hφχ_mem j)).qbar W R Finset.univ
          ∂allMeasure (Sites .d2 L) (CellIndex .d2 p₁)) =
        Qmean (fun x => φ x * χ_rem x) hrem +
          ∑ Q ∈ A', Qmean (chiHatQ q Q) (chiHatQ_mem_Icc q Q) := by
      have hswap : (uniformLaw (PartDraw .d2 L p₁ l₁)).mean (fun P₁ =>
          ∑ j : Option A', ∫ ω₁, partSpinLabelWeight P₁ (waveToComplex f) ω₁ *
              (Absorb.scalePair (partRawPair P₁ (waveToComplex f) ω₁)
                (fun x => φ x * χ j x) (hφχ_mem j)).qbar W R Finset.univ
            ∂allMeasure (Sites .d2 L) (CellIndex .d2 p₁)) =
          ∑ j : Option A', Qmean (fun x => φ x * χ j x) (hφχ_mem j) := by
        unfold Law.mean Qmean partSingleMean2D
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      rw [hswap, Fintype.sum_option]
      congr 1
      rw [← Finset.sum_coe_sort A' (fun Q => Qmean (chiHatQ q Q) (chiHatQ_mem_Icc q Q))]
      refine Finset.sum_congr rfl fun Q _ => ?_
      have hfun : (fun x => φ x * χ (some Q) x) = chiHatQ q Q.1 := funext fun x =>
        mul_chiHatQ_eq D.positive D.divides (hA' Q.2) (hφ1 Q.1 Q.2) x
      exact partSingleMean2D_scalePair_qbar_congr f
        (hφχ_mem (some Q)) (chiHatQ_mem_Icc q Q.1) hfun W R Finset.univ
    rw [hlhs, hrhs] at hmean
    have htr_le := partSingleMean2D_scalePair_rawPair_localTrace_le (p := p₁) (l := l₁) S₃ φ hφ f
    have hcoef_nn : 0 ≤ 88 / s₁ ^ 2 := by positivity
    nlinarith [hmean, htr_le, hcoef_nn]
  refine ⟨?_, hkin_rem⟩
  have hD_sum : ∑ Q ∈ A', D_Q_phys p₁ l₁ q W R f Q =
      (∑ Q ∈ A', Absorb.weightedKinetic .d2 R (chiHatQ q Q) f) -
      (∑ Q ∈ A', Qmean (chiHatQ q Q) (chiHatQ_mem_Icc q Q)) := by
    unfold D_Q_phys D_chi Qmean
    rw [Finset.sum_sub_distrib]
  have hD_rem : D_chi p₁ l₁ W R (fun x => φ x * χ_rem x) hrem f =
      Absorb.weightedKinetic .d2 R (fun x => φ x * χ_rem x) f -
      Qmean (fun x => φ x * χ_rem x) hrem := rfl
  have hD_phi : D_chi p₁ l₁ W R φ hφ f =
      Absorb.weightedKinetic .d2 R φ f - Qmean φ hφ := rfl
  rw [hD_sum, hD_rem, hD_phi]
  have h176 : (88 / s₁ ^ 2) * occupation .d2 S₃ f + (88 / s₁ ^ 2) * occupation .d2 S₃ f =
      (176 / s₁ ^ 2) * occupation .d2 S₃ f := by ring
  linarith [hkin_lo, hqbar_mean, h176]

/-- **Step 4, Equation `(7.9)`, for states on `PartDraw .d2 L p₁ l₁`**:
extracts a `7 * q`-separated subset `A' ⊆ A` (`1 / 441` weight) and yields `(7.9)` for
`Statements2D.D_chi` and `Statements2D.D_pos_phys`. -/
theorem step4_excess_gain_part_2d {p₁ l₁ : ℕ} [NeZero p₁] (D : Grid .d2 L q) (hL14 : 14 * q ≤ L)
    (W : Window) (hα0 : 0 ≤ W.α) (hα1 : W.α ≤ 1) (hst : W.stop ≤ q)
    {R δ' C_n n_φ : ℝ} (hR : 0 < R) (hδ'0 : 0 ≤ δ') (hδ'1 : δ' ≤ 1)
    {A : Finset (Sites .d2 L)} (hA : A ⊆ corners .d2 L q)
    (φ : Sites .d2 L → ℝ) (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hφ1 : ∀ Q ∈ A, ∀ x, torusMaxDist (Whitney.cornerOf q x) Q ≤ 2 * q → φ x = 1)
    (f : Wave .d2 L)
    (hDrem : ∀ (A' : Finset (Sites .d2 L)), A' ⊆ A →
      (∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 7 * q ≤ torusMaxDist Q₁ Q₂) →
      let χ_rem : Sites .d2 L → ℝ := partStep4Chi q A' none;
      let hrem : ∀ x, φ x * χ_rem x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
        ⟨mul_nonneg (hφ x).1 (partStep4Chi_mem_Icc q A' none x).1,
         (mul_le_of_le_one_right (hφ x).1 (partStep4Chi_mem_Icc q A' none x).2).trans (hφ x).2⟩;
      (-δ') * (Absorb.weightedKinetic .d2 R (fun x => φ x * χ_rem x) f + C_n * n_φ) ≤
        D_chi p₁ l₁ W R (fun x => φ x * χ_rem x) hrem f) :
    let S₃ : Region .d2 L := (A.biUnion (neighborhood .d2 q 3)).biUnion (cube q);
    let s₁ : ℝ := (q : ℝ) / R;
    (1 / 441 : ℝ) * ∑ Q ∈ A, D_pos_phys p₁ l₁ q W R f Q -
      δ' * Absorb.weightedKinetic .d2 R φ f -
      (C_n * δ') * n_φ -
      (352 / s₁ ^ 2) * occupation .d2 S₃ f ≤
    D_chi p₁ l₁ W R φ hφ f := by
  intro S₃ s₁
  obtain ⟨A₀, hA₀_sub, hsep7, hclass⟩ := step4_select_7q_separated_cubes D.positive D.divides
    hL14 A hA (D_pos_phys p₁ l₁ q W R f) (fun Q => D_pos_phys_nonneg p₁ l₁ q W R f Q)
  classical
  let A' : Finset (Sites .d2 L) := A₀.filter fun Q => 0 < D_Q_phys p₁ l₁ q W R f Q
  have hA'_sub_A₀ : A' ⊆ A₀ := Finset.filter_subset _ _
  have hA'_sub_A : A' ⊆ A := hA'_sub_A₀.trans hA₀_sub
  have hA'_sub_c : A' ⊆ corners .d2 L q := hA'_sub_A.trans hA
  have hsep7' : ∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 7 * q ≤ torusMaxDist Q₁ Q₂ :=
    fun Q₁ h1 Q₂ h2 hne => hsep7 Q₁ (hA'_sub_A₀ h1) Q₂ (hA'_sub_A₀ h2) hne
  have hsep5 : ∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 5 * q ≤ torusMaxDist Q₁ Q₂ :=
    fun Q₁ h1 Q₂ h2 hne => le_trans (by omega) (hsep7' Q₁ h1 Q₂ h2 hne)
  have hsum_A' : ∑ Q ∈ A', D_Q_phys p₁ l₁ q W R f Q = ∑ Q ∈ A₀, D_pos_phys p₁ l₁ q W R f Q := by
    have hrew : ∀ Q ∈ A₀, D_pos_phys p₁ l₁ q W R f Q =
        if 0 < D_Q_phys p₁ l₁ q W R f Q then D_Q_phys p₁ l₁ q W R f Q else 0 := fun Q _ => by
      unfold D_pos_phys
      by_cases hpos : 0 < D_Q_phys p₁ l₁ q W R f Q
      · simp [hpos, max_eq_right hpos.le]
      · simp [hpos, max_eq_left (le_of_not_gt hpos)]
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
  have hsplit := step4_D_chi_split_part_2d (p₁ := p₁) (l₁ := l₁) D W hα0 hα1 hst hR hA'_sub_c hsep5 φ hφ
    (fun Q hQ => hφ1 Q (hA'_sub_A hQ)) f
  have hS₃_sub : (A'.biUnion (neighborhood .d2 q 3)).biUnion (cube q) ⊆ S₃ := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨b, hb, hxb⟩
    rcases Finset.mem_biUnion.mp hb with ⟨Q, hQ, hbQ⟩
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_biUnion.mpr ⟨Q, hA'_sub_A hQ, hbQ⟩, hxb⟩
  have hocc_le : occupation .d2 ((A'.biUnion (neighborhood .d2 q 3)).biUnion (cube q)) f ≤
      occupation .d2 S₃ f := by
    unfold occupation
    refine Finset.sum_le_sum fun η _ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
        (Finset.inter_subset_inter_left hS₃_sub))) (sq_nonneg _)
  have hocc_nn : 0 ≤ occupation .d2 S₃ f := by
    unfold occupation; exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  let hrem_A' : ∀ x, φ x * partStep4Chi q A' none x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg (hφ x).1 (partStep4Chi_mem_Icc q A' none x).1,
     (mul_le_of_le_one_right (hφ x).1 (partStep4Chi_mem_Icc q A' none x).2).trans (hφ x).2⟩
  have hsplit1 : (∑ Q ∈ A', D_Q_phys p₁ l₁ q W R f Q) +
      D_chi p₁ l₁ W R (fun x => φ x * partStep4Chi q A' none x) hrem_A' f -
      (176 / s₁ ^ 2) * occupation .d2 S₃ f ≤ D_chi p₁ l₁ W R φ hφ f := by
    have hm := mul_le_mul_of_nonneg_left hocc_le (show 0 ≤ 176 / s₁ ^ 2 by positivity)
    linarith [hsplit.1, hm]
  have hsplit2 : Absorb.weightedKinetic .d2 R (fun x => φ x * partStep4Chi q A' none x) f ≤
      Absorb.weightedKinetic .d2 R φ f + (176 / s₁ ^ 2) * occupation .d2 S₃ f := by
    have hm := mul_le_mul_of_nonneg_left hocc_le (show 0 ≤ 88 / s₁ ^ 2 by positivity)
    have hnn : 0 ≤ (88 / s₁ ^ 2) * occupation .d2 S₃ f := mul_nonneg (by positivity) hocc_nn
    have h176 : (88 / s₁ ^ 2) * occupation .d2 S₃ f + (88 / s₁ ^ 2) * occupation .d2 S₃ f =
        (176 / s₁ ^ 2) * occupation .d2 S₃ f := by ring
    linarith [hsplit.2, hm, hnn, h176]
  have hgain := Reduction2D.step4_excess_gain_D hδ'0 hδ'1
    (show 0 ≤ 176 / s₁ ^ 2 by positivity) hocc_nn
    (hsum_A' ▸ hclass) hsplit1 (hDrem A' hA'_sub_A hsep7') hsplit2
  have h352 : 2 * (176 / s₁ ^ 2) = 352 / s₁ ^ 2 := by ring
  rwa [h352] at hgain

end PhysicalChiHatStep4

/-! ### Part 3: `activeExcessCubes` geometry & finite-torus 2D Proposition 7.2 assembly -/

section FiniteReduction2D

variable {L q M : ℕ} [NeZero L]

lemma activeExcessCubes_subset_corners (R C₂ : ℝ) (u : Sites .d2 L → Kind)
    (g : Wave .d2 L) (r : ℕ) :
    activeExcessCubes L q M R C₂ u g r ⊆ corners .d2 L q := by
  intro Q hQ
  have hc : Q ∈ collar .d2 L q M u :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
  exact (Absorb.mem_collar_iff.mp hc).1

/-- For every `Q ∈ activeExcessCubes L q M R C₂ u g r` (`r ≥ 10`) and every `x` with
`torusMaxDist (cornerOf q x) Q ≤ 2 * q`, both `extProfile π_I x = 1` and `psiHot q Ur x = 1`! -/
lemma activeExcessCubes_phi_psi_eq_one (D : Grid .d2 L q) {r : ℕ} (hr : 10 ≤ r)
    {R C₂ : ℝ} {u : Sites .d2 L → Kind} {g : Wave .d2 L}
    {π : Law (Region .d2 L)}
    (hloc : ∀ I, 0 < π.weight I → I ⊆ thicken .d2 (2 * (q : ℝ)) (Absorb.outerRegion .d2 L q u r))
    {Q : Sites .d2 L} (hQ : Q ∈ activeExcessCubes L q M R C₂ u g r)
    {x : Sites .d2 L} (hx : torusMaxDist (Whitney.cornerOf q x) Q ≤ 2 * q) :
    Outside.extProfile π x * Absorb.psiHot q (Absorb.hotCore .d2 L q M R C₂ u g r) x = 1 := by
  have hQ1 := Finset.mem_filter.mp hQ
  have hQ2 := Finset.mem_filter.mp hQ1.1
  have hQ_cor : Q ∈ corners .d2 L q := (Absorb.mem_collar_iff.mp hQ2.1).1
  have hQ_not_hz : Q ∉ Absorb.hotZone .d2 L q M R C₂ u g r := hQ1.2
  have hQ_dist : Absorb.withinDist .d2 L q u (r - 9) Q := hQ2.2.2
  have hxc : Whitney.cornerOf q x ∈ corners .d2 L q := Whitney.cornerOf_mem_corners x
  have hpsi : Absorb.psiHot q (Absorb.hotCore .d2 L q M R C₂ u g r) x = 1 := by
    refine (Absorb.psiHot_eq_one_outside_three D.positive D.divides ?_).1
    intro Q' hQ' hmem
    have hQ'c : Q' ∈ corners .d2 L q := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ').1).1
    have hxb : torusMaxDist (Whitney.cornerOf q x) Q' ≤ 3 * q :=
      (Absorb.mem_neighborhood_iff D.positive D.divides hQ'c hxc).mp hmem
    have hQa : torusMaxDist Q Q' ≤ 5 * q := by
      have h1 : torusMaxDist Q (Whitney.cornerOf q x) ≤ 2 * q := by
        rwa [Whitney.torusMaxDist_comm]
      have htri := Whitney.torusMaxDist_triangle Q (Whitney.cornerOf q x) Q'
      omega
    exact hQ_not_hz (Finset.mem_biUnion.mpr ⟨Q', hQ',
      (Absorb.mem_neighborhood_iff D.positive D.divides hQ'c hQ_cor).mpr hQa⟩)
  have hphi : Outside.extProfile π x = 1 := by
    have hQb : torusMaxDist (Whitney.cornerOf q x) Q ≤ 2 * q := hx
    have hxd : Absorb.withinDist .d2 L q u (r - 7) (Whitney.cornerOf q x) :=
      Absorb.withinDist_mono (by omega : (r - 9) + 2 ≤ r - 7)
        (Absorb.withinDist_step (by rwa [Whitney.torusMaxDist_comm]) hQ_dist)
    have hn : ∀ I, 0 < π.weight I → x ∉ I := by
      intro I hI hxI
      obtain ⟨_, y, hy, hxy⟩ := Finset.mem_filter.mp (hloc I hI hxI)
      have hxy_nat : torusMaxDist x y ≤ 2 * q := by
        have hcast : (torusMaxDist x y : ℝ) ≤ ((2 * q : ℕ) : ℝ) := by push_cast; exact hxy
        exact Nat.cast_le.mp hcast
      have hcn : torusMaxDist (Whitney.cornerOf q x) (Whitney.cornerOf q y) ≤ 2 * q :=
        WeakExchange.Exterior.corners_near D (k := 2) hxy_nat
      have hstep := Absorb.withinDist_step hcn hxd
      exact (Absorb.mem_outerRegion_iff D.positive D.divides u r y).mp hy
        (Absorb.withinDist_mono (by omega : (r - 7) + 2 ≤ r) hstep)
    have h1 : 1 ≤ Outside.extProfile π x ^ 2 := by
      rw [Outside.extProfile_sq]
      refine (π.mean_const 1).symm.le.trans (π.mean_le fun I hI => ?_)
      simp [hn I hI]
    nlinarith only [h1, Outside.extProfile_le_one π x, Outside.extProfile_nonneg π x]
  rw [hphi, hpsi, mul_one]

/-- Exact `S₃` payment bound: for `A = activeExcessCubes L q M R C₂ u g r` (`M ≥ 20`, `r + 10 ≤ M`,
`b < 1/8`), EVERY cube in `S₃_cubes = A.biUnion (neighborhood .d2 q 3)` belongs to `collar .d2 L q M u`
with `u b = .full`, hence `(1 / s₁²) * occupation .d2 S₃_sites g ≤ 144 * rhoStarConst .d2 * M² * D.payment J u g`! -/
lemma activeExcessCubes_S3_occupation_le (D : Grid .d2 L q)
    {J b R C₂ : ℝ} (hJ : 0 < J) (hRJ : R = polaronR .d2 (4 / J)) (hb1 : b ≤ 1)
    {u : Sites .d2 L → Kind} {g : Wave .d2 L} (hg : D.allowed J b M u g)
    (hM : 20 ≤ M) {r : ℕ} (hrM : r + 10 ≤ M) :
    let A := activeExcessCubes L q M R C₂ u g r;
    let S₃_sites : Region .d2 L := (A.biUnion (neighborhood .d2 q 3)).biUnion (cube q);
    let s₁ := (q : ℝ) / R;
    (1 / s₁ ^ 2) * occupation .d2 S₃_sites g ≤
      144 * rhoStarConst .d2 * (M : ℝ) ^ 2 * D.payment J u g := by
  intro A S₃_sites s₁
  have hR : 0 < R := hRJ ▸ polaronR_pos .d2 (by positivity)
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr D.positive
  have hs₁ : 0 < s₁ := div_pos hq0 hR
  set S₃_cubes : Finset (Sites .d2 L) := A.biUnion (neighborhood .d2 q 3)
  have hS₃_collar : S₃_cubes ⊆ collar .d2 L q M u := by
    intro c hc
    obtain ⟨Q, hQ, hcQ⟩ := Finset.mem_biUnion.mp hc
    have hQ2 := Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1
    have hQ_cor : Q ∈ corners .d2 L q := (Absorb.mem_collar_iff.mp hQ2.1).1
    have hQ_not5 : ¬ Absorb.withinDist .d2 L q u 5 Q := hQ2.2.1
    have hQ_in : Absorb.withinDist .d2 L q u (r - 9) Q := hQ2.2.2
    have hc_cor : c ∈ corners .d2 L q := Absorb.neighborhood_subset_corners D.divides hQ_cor hcQ
    have hcQ_d : torusMaxDist c Q ≤ 3 * q :=
      (Absorb.mem_neighborhood_iff D.positive D.divides hQ_cor hc_cor).mp hcQ
    have hc_not0 : ¬ Absorb.withinDist .d2 L q u 0 c := fun h0 =>
      hQ_not5 (Absorb.withinDist_mono (by omega : 0 + 3 ≤ 5) (Absorb.withinDist_step hcQ_d h0))
    have hc_rich : (u c).rich := by
      by_contra hnr
      exact hc_not0 ((Absorb.withinDist_zero_iff hc_cor).mpr hnr)
    have hc_inM : Absorb.withinDist .d2 L q u M c := by
      have hQc_d : torusMaxDist Q c ≤ 3 * q := by rw [Whitney.torusMaxDist_comm]; exact hcQ_d
      exact Absorb.withinDist_mono (by omega : (r - 9) + 3 ≤ M) (Absorb.withinDist_step hQc_d hQ_in)
    exact Absorb.mem_collar_iff.mpr ⟨hc_cor, hc_rich, hc_inM⟩
  have hS₃_full : ∀ c ∈ S₃_cubes, u c = .full := by
    intro c hc
    obtain ⟨hc_cor, hc_rich, hc_inM⟩ := Absorb.mem_collar_iff.mp (hS₃_collar hc)
    obtain ⟨y, hy_cor, hy_nr, hcy⟩ := hc_inM
    have hne_unread : u c ≠ .unread := by
      have hyc : torusMaxDist y c ≤ M * q := by rw [Whitney.torusMaxDist_comm]; exact hcy
      exact hg.2 y hy_cor hy_nr c hc_cor hyc
    rcases hc_rich with hfull | hunread
    · exact hfull
    · exact absurd hunread hne_unread
  have hS₃_cor : S₃_cubes ⊆ corners .d2 L q := fun c hc => (Absorb.mem_collar_iff.mp (hS₃_collar hc)).1
  have hocc_cw := Outside.occupation_biUnion_le_cubeWeight D hJ g hS₃_cor
  have hwidth_eq : width .d2 J q = s₁ := by unfold width; dsimp only [s₁]; rw [hRJ]
  rw [hwidth_eq] at hocc_cw
  change occupation .d2 (S₃_cubes.biUnion (cube q)) g ≤
      (2 : ℝ) ^ 2 * rhoStarConst .d2 * s₁ ^ 2 * Outside.cubeWeight D J g S₃_cubes at hocc_cw
  have hcw_le : Outside.cubeWeight D J g S₃_cubes ≤ 4 * (S₃_cubes.card : ℝ) * nsq g := by
    rw [WeakExchange.Exterior.weight_eq]
    unfold Absorb.cubeWeight
    calc ∑ a ∈ S₃_cubes, (nsq g + ∑ ξ, ‖g ξ‖ ^ 2 * D.occ J a (holes ξ))
        ≤ ∑ _a ∈ S₃_cubes, (4 * nsq g) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hocc_3 : ∑ ξ, ‖g ξ‖ ^ 2 * D.occ J a (holes ξ) ≤ 3 * nsq g := by
            unfold nsq; rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun ξ _ => ?_
            by_cases h0 : g ξ = 0
            · simp [h0]
            · have hfit := hg.1 ξ h0 a (hS₃_cor ha)
              rw [hS₃_full a ha] at hfit
              have hle3 : D.occ J a (holes ξ) ≤ 3 := by linarith [hfit.2]
              nlinarith [sq_nonneg ‖g ξ‖]
          linarith
      _ = 4 * (S₃_cubes.card : ℝ) * nsq g := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hcard_le : (S₃_cubes.card : ℝ) * nsq g ≤ 9 * (M : ℝ) ^ 2 * D.payment J u g := by
    have hsub_card : (S₃_cubes.card : ℝ) ≤ ((collar .d2 L q M u).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hS₃_collar)
    have hcol := Absorb.collar_card_mul_nsq_le D hJ u g M
    change ((collar .d2 L q M u).card : ℝ) * nsq g ≤ ((2 : ℝ) * M + 1) ^ 2 * D.payment J u g at hcol
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have hpoly : ((2 : ℝ) * M + 1) ^ 2 ≤ 9 * (M : ℝ) ^ 2 := by nlinarith
    have hpay_nn := D.payment_nonneg hJ u g
    calc (S₃_cubes.card : ℝ) * nsq g
        ≤ ((collar .d2 L q M u).card : ℝ) * nsq g := mul_le_mul_of_nonneg_right hsub_card (nsq_nonneg g)
      _ ≤ ((2 : ℝ) * M + 1) ^ 2 * D.payment J u g := hcol
      _ ≤ 9 * (M : ℝ) ^ 2 * D.payment J u g := mul_le_mul_of_nonneg_right hpoly hpay_nn
  have hρ_pos := Sec1.rhoStarConst_pos .d2
  have hstep1 : occupation .d2 S₃_sites g ≤ 16 * rhoStarConst .d2 * s₁ ^ 2 * ((S₃_cubes.card : ℝ) * nsq g) := by
    calc occupation .d2 S₃_sites g
        ≤ (2 : ℝ) ^ 2 * rhoStarConst .d2 * s₁ ^ 2 * Outside.cubeWeight D J g S₃_cubes := hocc_cw
      _ ≤ (2 : ℝ) ^ 2 * rhoStarConst .d2 * s₁ ^ 2 * (4 * (S₃_cubes.card : ℝ) * nsq g) :=
          mul_le_mul_of_nonneg_left hcw_le (by positivity)
      _ = 16 * rhoStarConst .d2 * s₁ ^ 2 * ((S₃_cubes.card : ℝ) * nsq g) := by ring
  calc (1 / s₁ ^ 2) * occupation .d2 S₃_sites g
      ≤ (1 / s₁ ^ 2) * (16 * rhoStarConst .d2 * s₁ ^ 2 * ((S₃_cubes.card : ℝ) * nsq g)) :=
        mul_le_mul_of_nonneg_left hstep1 (by positivity)
    _ = 16 * rhoStarConst .d2 * ((S₃_cubes.card : ℝ) * nsq g) := by field_simp [hs₁.ne']
    _ ≤ 16 * rhoStarConst .d2 * (9 * (M : ℝ) ^ 2 * D.payment J u g) :=
        mul_le_mul_of_nonneg_left hcard_le (by positivity)
    _ = 144 * rhoStarConst .d2 * (M : ℝ) ^ 2 * D.payment J u g := by ring

/-- Universal finite-torus Proposition 7.2 constants in 2D (`d = 2`). -/
def C_red1_2D : ℝ := 2 * step1ExConst2D + 30 * (4 * rhoStarConst .d2) * (kappaConst .d2 + 2) + 100
def C_red2_2D : ℝ :=
  step1ExConst2D + 2 * ((1800 / 2 + 2 * 1800 ^ 2 + 4 * 4 ^ 2 + 901) * (4 * rhoStarConst .d2))
def C_red3_2D : ℝ := 352 * (144 * rhoStarConst .d2)
def c_D_2D : ℝ := 1 / 1764

set_option maxHeartbeats 2800000 in
/-- **Finite-torus 2D Proposition 7.2 assembly**: combines Steps 1–5 at a single radius `r`
for the literal 50/50 two-size `PartDraw` sample `X : NoReadSample2D p p₁ l l₁ Z g`.
The bounds of Theorem 3.1 for both sizes of cells are the hypotheses `h31_small` and `h31_large`. -/
theorem prop_7_2_finite_2d {p p₁ l l₁ r : ℕ} [NeZero p] [NeZero p₁]
    (hL : IsEvenTorusSize L) (hL3 : 3 ≤ L) (hq : 2 ≤ q) (D : Grid .d2 L q)
    (hp : CellParams L p l) (hp₁ : CellParams L p₁ l₁)
    (W : Window) {J b w C₂ R m μ δ τ ξ : ℝ}
    (hα_lo : alphaMin2D ≤ W.α) (hα_hi : W.α ≤ 1)
    (hJ : 0 < J) (hRJ : R = polaronR .d2 (4 / J))
    (hb1 : b ≤ 1) (hw : 0 < w)
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hτ0 : 0 < τ) (hτ_le : τ ≤ δ) (hξ : 0 < ξ)
    (hM : 20 ≤ M) (hr : 10 ≤ r) (hrM : r + 10 ≤ M)
    (hR_le_q : R ≤ (q : ℝ)) (h8l : 8 * l ≤ q) (h2l₁ : 2 * l₁ ≤ q)
    (hsurf_q : 10 * w * R + 6 * (l : ℝ) ≤ (q : ℝ))
    (hWstop_q : W.stop ≤ q) (hL14q : 14 * q ≤ L)
    (hL_small : 100 * l + 6 < L) (hL_large : 100 * l₁ + 6 < L)
    -- Asymptotic smallness hypotheses at `(R, L)` with `δ' := δ / 100`:
    (hslope_diff : |R ^ 2 * m - R ^ 2 * μ| ≤ δ / 100)
    (hμ_bd : |R ^ 2 * μ| ≤ kappaConst .d2 + 1)
    (hstep1_small : 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ) ≤ δ)
    (hstep1_surf : 10 * (((l : ℝ) + (l₁ : ℝ)) / R) * ((q : ℝ) / R) ≤ 1)
    (hsec8_stop : (728 ^ 3 / (δ / 100) ^ 2 + 728) * ((W.stop : ℝ) / (q : ℝ)) ≤ 1)
    (htrunc_small : 8 * (1 + 1 / (δ / 100)) * (partLossConst / τ ^ 2) *
      (((l : ℝ) / (W.s : ℝ)) ^ 2 + ((l₁ : ℝ) / (W.s : ℝ)) ^ 2) ≤ δ / 100)
    (hchem_loss : (kappaConst .d2 + 2) * (partLossConst / τ ^ 2) *
      (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2) ≤ δ / 100)
    (hvol_xi : 8 / (L : ℝ) ≤ ξ)
    -- State & exact sample:
    {u : Sites .d2 L → Kind} {g : Wave .d2 L} (hg : D.allowed J b M u g) (hunit : nsq g = 1)
    (X : NoReadSample2D p p₁ l l₁ (Outside.nonVoidZone .d2 L q u) g)
    (hexact : X.ExactCosts W q R μ δ τ)
    -- Small-cell & large-cell Theorem 3.1 bounds on the cutoff wave functions:
    (h31_small : ∀ (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1),
      (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ 1810 / (q : ℝ)) →
      let s₁ := (q : ℝ) / R;
      let suppChi : Region .d2 L := Finset.univ.filter fun x => χ x ≠ 0;
      -(δ / 100) * (Absorb.weightedKinetic .d2 R χ g + Absorb.weightedOccupation χ g +
        s₁⁻¹ ^ 2 * occupation .d2 (thicken .d2 R suppChi) g) ≤
        D_chi p l W R χ hχ g)
    (h31_large : ∀ (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1),
      (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ 1810 / (q : ℝ)) →
      let s₁ := (q : ℝ) / R;
      let suppChi : Region .d2 L := Finset.univ.filter fun x => χ x ≠ 0;
      -(δ / 100) * (Absorb.weightedKinetic .d2 R χ g + Absorb.weightedOccupation χ g +
        s₁⁻¹ ^ 2 * occupation .d2 (thicken .d2 R suppChi) g) ≤
        D_chi p₁ l₁ W R χ hχ g) :
    let O_r := Absorb.outerRegion .d2 L q u r;
    let π_I := Exterior.law hq p l O_r;
    let Ur := Absorb.hotCore .d2 L q M R C₂ u g r;
    let ψ_r := Absorb.psiHot q Ur;
    let hψ_r : ∀ x, ψ_r x ∈ Set.Icc (0 : ℝ) 1 := fun x => Absorb.psiHot_mem_Icc q Ur x;
    let s₁ := (q : ℝ) / R;
    ∃ (S_φ S_ψ : Finset (Sites .d2 L)),
      S_φ ⊆ Absorb.collarBoundary .d2 q O_r ∧
      S_ψ ⊆ Absorb.hotZone .d2 L q M R C₂ u g r ∧
      π_I.mean (fun I => X.ν.mean (fun σ =>
          (1 - δ) * (Absorb.scalePair (X.cut τ σ) ψ_r hψ_r).excess W R μ Iᶜ +
          (δ / 4) * (Absorb.scalePair (X.cut τ σ) ψ_r hψ_r).q W R Iᶜ)) +
        Absorb.weightedKinetic .d2 R (Absorb.psiTildeHot q Ur) g -
        (R ^ 2 * m) * Absorb.weightedOccupation (Absorb.psiTildeHot q Ur) g +
        c_D_2D * ∑ Q ∈ activeExcessCubes L q M R C₂ u g r, D_pos_phys p₁ l₁ q W R g Q -
        C_red1_2D * δ * s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u) -
        C_red2_2D * Absorb.cubeWeight D J g S_φ -
        C_red2_2D * Absorb.cubeWeight D J g S_ψ -
        C_red3_2D * (M : ℝ) ^ 2 * D.payment J u g -
        ξ * vol .d2 R (Finset.univ : Region .d2 L) ≤
      π_I.mean (fun I => Absorb.exteriorGrand .d2 R (R ^ 2 * m) Iᶜ g) := by
  intro O_r π_I Ur ψ_r hψ_r s₁
  refine ⟨Absorb.collarBoundary .d2 q O_r, Absorb.hotZone .d2 L q M R C₂ u g r,
    Finset.Subset.refl _, Finset.Subset.refl _, ?_⟩
  have hR : 0 < R := hRJ ▸ polaronR_pos .d2 (by positivity)
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr D.positive
  have hs₁_pos : 0 < s₁ := div_pos hq0 hR
  have hs₁_ge1 : 1 ≤ s₁ := (one_le_div hR).mpr hR_le_q
  have hs₁R : s₁ * R = (q : ℝ) := div_mul_cancel₀ _ hR.ne'
  have hs₁_width : width .d2 J q = s₁ := by unfold width; dsimp only [s₁]; rw [hRJ]
  have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) D.divides
  have hα_pos : 0 < W.α := by have : (0.466 : ℝ) ≤ W.α := hα_lo; linarith
  let δ' : ℝ := δ / 100
  have hδ'0 : 0 < δ' := by dsimp only [δ']; positivity
  have hδ'1 : δ' ≤ 1 := by dsimp only [δ']; linarith
  let Z := Outside.nonVoidZone .d2 L q u
  let φ_C := waveToComplex g
  let S_φ := Absorb.collarBoundary .d2 q O_r
  let S_ψ := Absorb.hotZone .d2 L q M R C₂ u g r
  let S₂ := S_φ ∪ S_ψ
  let S₂_reg := S₂.biUnion (cube q)
  let S₁ := Outside.extNonVoidCubes .d2 L q π_I u
  let ψt_r := Absorb.psiTildeHot q Ur
  let ϕ : Sites .d2 L → ℝ := fun x => Outside.extProfile π_I x * ψ_r x
  have hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg (Outside.extProfile_nonneg π_I x) (hψ_r x).1,
     (mul_le_of_le_one_right (Outside.extProfile_nonneg π_I x) (hψ_r x).2).trans
       (Outside.extProfile_le_one π_I x)⟩
  -- Surface & cutoff geometry for `π_I = Exterior.law hq p l O_r`
  have hshape : SurfaceLaw .d2 R w 10 q O_r π_I :=
    Exterior.shape D hp h8l hsurf_q u r
  have hloc := fun I (hi : 0 < π_I.weight I) => Exterior.snapped_loc hp h8l hqL hi
  have hsup := Exterior.profile_hot (R := R) (M := M) (C₂ := C₂) (f := g) (r := r) D (by omega)
    (fun I hi => (hloc I hi).1)
  have hS₂_cor : S₂ ⊆ corners .d2 L q :=
    Finset.union_subset (Absorb.collarBoundary_subset_corners D.divides _) (Exterior.hotZone_subset D)
  obtain ⟨_, hφ_lip, _, hφ_lap⟩ := WeakExchange.Quartic.section8_profile (d := .d2) hL3 hq p l O_r
  have hprofile := Exterior.support_split D (by omega) hw hR hshape hWstop_q M r C₂ u g
  have hS₁_act : S₁ ⊆ active .d2 L q M u :=
    Exterior.ext_nonvoid D (fun I hi => (hloc I hi).2) (by omega : r + 3 ≤ M)
  have hM_occ_eq : (2 : ℝ) ^ Dim.d2.toNat * rhoStarConst .d2 = 4 * rhoStarConst .d2 := by
    norm_num [Dim.toNat]
  let M_occ : ℝ := 4 * rhoStarConst .d2
  have hM_occ_pos : 0 < M_occ := by dsimp only [M_occ]; linarith [Sec1.rhoStarConst_pos .d2]
  have hocc_S₂ : occupation .d2 S₂_reg g ≤ M_occ * s₁ ^ 2 * Absorb.cubeWeight D J g S₂ := by
    have h1 := Outside.occupation_biUnion_le_cubeWeight D hJ g hS₂_cor
    rw [hs₁_width, WeakExchange.Exterior.weight_eq] at h1
    change occupation .d2 S₂_reg g ≤ (2 : ℝ) ^ 2 * rhoStarConst .d2 * s₁ ^ 2 * Absorb.cubeWeight D J g S₂ at h1
    dsimp only [M_occ]; norm_num at h1; exact h1
  let A_supp : Region .d2 L := Finset.univ.filter fun x => ϕ x ≠ 0
  have hA_ext : ∀ x ∈ A_supp, Outside.extProfile π_I x ≠ 0 := fun x hx h0 =>
    (Finset.mem_filter.mp hx).2 (by dsimp only [ϕ]; rw [h0, zero_mul])
  obtain ⟨hocc_th_S₁, hocc_A_S₁⟩ := Outside.occupation_thicken_le_extNonVoidCubes D hqL hJ
    hR.le hR_le_q π_I hA_ext hg.1
  rw [hs₁_width, WeakExchange.Exterior.weight_eq] at hocc_th_S₁ hocc_A_S₁
  change occupation .d2 (thicken .d2 R A_supp) g ≤
      (2 : ℝ) ^ 2 * rhoStarConst .d2 * s₁ ^ 2 * Absorb.cubeWeight D J g S₁ at hocc_th_S₁
  change occupation .d2 A_supp g ≤
      (2 : ℝ) ^ 2 * rhoStarConst .d2 * s₁ ^ 2 * Absorb.cubeWeight D J g S₁ at hocc_A_S₁
  have hocc_A_S₁' : occupation .d2 A_supp g ≤ M_occ * s₁ ^ 2 * Absorb.cubeWeight D J g S₁ := by
    dsimp only [M_occ]; norm_num at hocc_A_S₁; exact hocc_A_S₁
  have hocc_th_S₁' : occupation .d2 (thicken .d2 R A_supp) g ≤
      M_occ * s₁ ^ 2 * Absorb.cubeWeight D J g S₁ := by
    dsimp only [M_occ]; norm_num at hocc_th_S₁; exact hocc_th_S₁
  have hcw_S₁_le : Absorb.cubeWeight D J g S₁ ≤ Absorb.cubeWeight D J g (active .d2 L q M u) :=
    Absorb.cubeWeight_mono D hJ g hS₁_act
  have hcw_act_nn : 0 ≤ Absorb.cubeWeight D J g (active .d2 L q M u) :=
    Absorb.cubeWeight_nonneg D hJ g _
  have hwo_ϕ_le : Absorb.weightedOccupation ϕ g ≤
      M_occ * s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u) := by
    have h1 := Outside.weightedOccupation_le_occupation_of_supp ϕ
      (fun x => by rw [abs_of_nonneg (hϕ x).1]; exact (hϕ x).2) A_supp
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩) g
    have h2 : M_occ * s₁ ^ 2 * Absorb.cubeWeight D J g S₁ ≤
        M_occ * s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u) :=
      mul_le_mul_of_nonneg_left hcw_S₁_le (by positivity)
    exact h1.trans (hocc_A_S₁'.trans h2)
  have hth_ϕ_le : s₁⁻¹ ^ 2 * occupation .d2 (thicken .d2 R A_supp) g ≤
      M_occ * s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u) := by
    have hinv_le : s₁⁻¹ ^ 2 ≤ 1 := by
      have h1 : s₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs₁_ge1
      nlinarith [inv_nonneg.mpr hs₁_pos.le]
    have h2 : occupation .d2 (thicken .d2 R A_supp) g ≤
        M_occ * s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u) :=
      hocc_th_S₁'.trans (mul_le_mul_of_nonneg_left hcw_S₁_le (by positivity))
    have hocc_nn : 0 ≤ occupation .d2 (thicken .d2 R A_supp) g := by
      unfold occupation; exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    exact (mul_le_of_le_one_left hocc_nn hinv_le).trans h2
  -- Lipschitz bound `≤ 1804 / q` for `ϕ = extProfile π_I * ψ_r`
  have hϕ_lip : ∀ x y : Sites .d2 L, (torusGraph 2 L).Adj x y → |ϕ x - ϕ y| ≤ 1804 / (q : ℝ) := by
    intro x y hadj
    have h1 : |Outside.extProfile π_I x - Outside.extProfile π_I y| ≤ 1800 / (q : ℝ) := by
      exact (hφ_lip y x hadj.symm).trans
        (div_le_div_of_nonneg_right (by norm_num : (1460 : ℝ) ≤ 1800) hq0.le)
    have h2 : |ψ_r x - ψ_r y| ≤ 4 / (q : ℝ) := (Absorb.psiHot_lipschitz D.positive Ur hadj).1
    have hdec : ϕ x - ϕ y =
        (Outside.extProfile π_I x - Outside.extProfile π_I y) * ψ_r x +
        Outside.extProfile π_I y * (ψ_r x - ψ_r y) := by dsimp only [ϕ]; ring
    rw [hdec]
    calc |(Outside.extProfile π_I x - Outside.extProfile π_I y) * ψ_r x +
            Outside.extProfile π_I y * (ψ_r x - ψ_r y)|
        ≤ |(Outside.extProfile π_I x - Outside.extProfile π_I y) * ψ_r x| +
          |Outside.extProfile π_I y * (ψ_r x - ψ_r y)| := abs_add_le _ _
      _ = |Outside.extProfile π_I x - Outside.extProfile π_I y| * |ψ_r x| +
          |Outside.extProfile π_I y| * |ψ_r x - ψ_r y| := by rw [abs_mul, abs_mul]
      _ ≤ (1800 / (q : ℝ)) * 1 + 1 * (4 / (q : ℝ)) := add_le_add
          (mul_le_mul h1 (by rw [abs_of_nonneg (hψ_r x).1]; exact (hψ_r x).2) (abs_nonneg _) (by positivity))
          (mul_le_mul (by rw [abs_of_nonneg (Outside.extProfile_nonneg π_I y)]; exact Outside.extProfile_le_one π_I y)
            h2 (abs_nonneg _) zero_le_one)
      _ = 1804 / (q : ℝ) := by ring
  -- Define the 50/50 expectations `H, q_E, n_E, A_vol, Q_star_trunc, Q_star_raw, loss_ϕ`
  let H : ℝ := π_I.mean (fun I => noReadLabelMean2D p p₁ l l₁ g (fun o =>
    (Absorb.scalePair (outcomeTruncPair τ Z φ_C o) ψ_r hψ_r).qbar W R Iᶜ))
  let q_E : ℝ := π_I.mean (fun I => noReadLabelMean2D p p₁ l l₁ g (fun o =>
    (Absorb.scalePair (outcomeTruncPair τ Z φ_C o) ψ_r hψ_r).q W R Iᶜ))
  let n_E : ℝ := π_I.mean (fun I => noReadLabelMean2D p p₁ l l₁ g (fun o =>
    (Absorb.scalePair (outcomeTruncPair τ Z φ_C o) ψ_r hψ_r).localTrace Iᶜ))
  let A_vol : ℝ := π_I.mean (fun I => noReadLabelMean2D p p₁ l l₁ g (fun o =>
    exchangeDensity 2 * (((outcomeRegion τ Z o) ∩ Iᶜ).card : ℝ) / R ^ 2))
  let loss_ϕ : ℝ := noReadLabelMean2D p p₁ l l₁ g (fun o =>
    (Absorb.scalePair (outcomeRawPair φ_C o) ϕ hϕ).localTrace (outcomeRegion τ Z o)ᶜ)
  -- Exact decomposition of the sample LHS using `hexact`
  have hX_eq : π_I.mean (fun I => X.ν.mean (fun σ =>
      (1 - δ) * (Absorb.scalePair (X.cut τ σ) ψ_r hψ_r).excess W R μ Iᶜ +
      (δ / 4) * (Absorb.scalePair (X.cut τ σ) ψ_r hψ_r).q W R Iᶜ)) =
      (1 - δ) * (H - (R ^ 2 * μ) * n_E + A_vol) + (δ / 4) * q_E := by
    have hper_I : ∀ I : Region .d2 L,
        X.ν.mean (fun σ =>
          (1 - δ) * (Absorb.scalePair (X.cut τ σ) ψ_r hψ_r).excess W R μ Iᶜ +
          (δ / 4) * (Absorb.scalePair (X.cut τ σ) ψ_r hψ_r).q W R Iᶜ) =
        (1 - δ) * (noReadLabelMean2D p p₁ l l₁ g (fun o =>
            (Absorb.scalePair (outcomeTruncPair τ Z φ_C o) ψ_r hψ_r).qbar W R Iᶜ) -
          (R ^ 2 * μ) * noReadLabelMean2D p p₁ l l₁ g (fun o =>
            (Absorb.scalePair (outcomeTruncPair τ Z φ_C o) ψ_r hψ_r).localTrace Iᶜ) +
          noReadLabelMean2D p p₁ l l₁ g (fun o =>
            exchangeDensity 2 * (((outcomeRegion τ Z o) ∩ Iᶜ).card : ℝ) / R ^ 2)) +
        (δ / 4) * noReadLabelMean2D p p₁ l l₁ g (fun o =>
          (Absorb.scalePair (outcomeTruncPair τ Z φ_C o) ψ_r hψ_r).q W R Iᶜ) := by
      intro I
      have he := hexact (Ur, I)
      change X.ν.mean (fun σ =>
          (1 - δ) * (Absorb.scalePair (X.cut τ σ) ψ_r hψ_r).excess W R μ Iᶜ +
          (δ / 4) * (Absorb.scalePair (X.cut τ σ) ψ_r hψ_r).q W R Iᶜ) =
        noReadLabelMean2D p p₁ l l₁ g (fun o =>
          (1 - δ) * (Absorb.scalePair (outcomeTruncPair τ Z φ_C o) ψ_r hψ_r).excess W R μ Iᶜ +
          (δ / 4) * (Absorb.scalePair (outcomeTruncPair τ Z φ_C o) ψ_r hψ_r).q W R Iᶜ) at he
      rw [he]
      have hsingle : ∀ (p' l' : ℕ) [NeZero p'],
          partSingleMean2D p' l' g (fun P ω =>
            (1 - δ) * (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).excess W R μ Iᶜ +
            (δ / 4) * (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).q W R Iᶜ) =
          (1 - δ) * (partSingleMean2D p' l' g (fun P ω =>
              (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ) -
            (R ^ 2 * μ) * partSingleMean2D p' l' g (fun P ω =>
              (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ) +
            partSingleMean2D p' l' g (fun P ω =>
              exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ) / R ^ 2)) +
          (δ / 4) * partSingleMean2D p' l' g (fun P ω =>
            (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).q W R Iᶜ) := by
        intro p' l' _
        have hi := fun (P : PartDraw .d2 L p' l') =>
          integrable_part_scalePair_noReadTrunc_all τ P Z φ_C ψ_r hψ_r W R μ Iᶜ
        have hi_ex : ∀ P : PartDraw .d2 L p' l', Integrable (fun ω => partSpinLabelWeight P φ_C ω *
            (exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ) / R ^ 2))
            (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
          integrable_part_by_region τ P Z (fun Ω₀ ω =>
            partSpinLabelWeight P φ_C ω * (exchangeDensity 2 * ((Ω₀ ∩ Iᶜ).card : ℝ) / R ^ 2))
            fun Ω₀ => ((integral_partSpinLabelWeight P φ_C).1).mul_const _
        have hrew : (fun (P : PartDraw .d2 L p' l') ω =>
            (1 - δ) * (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).excess W R μ Iᶜ +
            (δ / 4) * (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).q W R Iᶜ) =
            fun P ω =>
              (1 - δ) * ((Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ -
                (R ^ 2 * μ) * (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ +
                exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ) / R ^ 2) +
              (δ / 4) * (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).q W R Iᶜ := by
          funext P ω
          unfold Pair.excess
          have hΩ : (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).Ω =
              partNoReadRegion τ P Z ω := by
            rw [absorb_scalePair_eq_out, Outside.scalePair_Ω, partTruncPair_Ω]
          rw [hΩ]; rfl
        rw [hrew,
          partSingleMean2D_add (p := p') (l := l') g _ _
            (fun P => ((((hi P).2.2.1.sub (((hi P).1).const_mul (R ^ 2 * μ))).add (hi_ex P)).const_mul (1 - δ)).congr
              (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring))
            (fun P => (((hi P).2.1).const_mul (δ / 4)).congr
              (Filter.Eventually.of_forall fun ω => by dsimp only; ring)),
          partSingleMean2D_scale (p := p') (l := l') g (1 - δ),
          partSingleMean2D_scale (p := p') (l := l') g (δ / 4),
          partSingleMean2D_add (p := p') (l := l') g _ _
            (fun P => ((hi P).2.2.1.sub (((hi P).1).const_mul (R ^ 2 * μ))).congr
              (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.sub_apply]; ring))
            hi_ex,
          partSingleMean2D_sub (p := p') (l := l') g _ _ (fun P => (hi P).2.2.1)
            (fun P => (((hi P).1).const_mul (R ^ 2 * μ)).congr
              (Filter.Eventually.of_forall fun ω => by dsimp only; ring)),
          partSingleMean2D_scale (p := p') (l := l') g (R ^ 2 * μ)]
      unfold noReadLabelMean2D outcomeTruncPair outcomeRegion
      dsimp only
      rw [hsingle p l, hsingle p₁ l₁]
      ring
    have hmean_add : ∀ F G : Region .d2 L → ℝ,
        π_I.mean (fun I => F I + G I) = π_I.mean F + π_I.mean G := fun F G => by
      unfold Law.mean; simp_rw [mul_add, Finset.sum_add_distrib]
    have hmean_sub : ∀ F G : Region .d2 L → ℝ,
        π_I.mean (fun I => F I - G I) = π_I.mean F - π_I.mean G := fun F G => by
      unfold Law.mean; simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hmean_sc : ∀ (c : ℝ) (F : Region .d2 L → ℝ),
        π_I.mean (fun I => c * F I) = c * π_I.mean F := fun c F => by
      unfold Law.mean; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    simp_rw [hper_I]
    rw [hmean_add, hmean_sc, hmean_sc, hmean_add, hmean_sub, hmean_sc]
  -- Nonnegativity & `α * q_E ≤ H`
  have hq_nn : 0 ≤ q_E := by
    refine Finset.sum_nonneg fun I _ => mul_nonneg (π_I.nonnegative I) ?_
    refine add_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg (by norm_num) ?_) <;>
    · exact Finset.sum_nonneg fun P _ => mul_nonneg ((uniformLaw _).nonnegative P)
        (integral_nonneg fun ω => mul_nonneg (partSpinLabelWeight_nonneg P φ_C ω)
          (pair_q_nonneg_le_2d _ W R Iᶜ).1)
  have hHq : W.α * q_E ≤ H := by
    unfold H q_E
    rw [← π_I.mean_scale]
    refine π_I.mean_le fun I _ => ?_
    have hsm : ∀ (p' l' : ℕ) [NeZero p'],
        W.α * partSingleMean2D p' l' g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).q W R Iᶜ) ≤
        partSingleMean2D p' l' g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ) := by
      intro p' l' _
      rw [← partSingleMean2D_scale]
      exact partSingleMean2D_mono g _ _
        (fun P => (((integrable_part_scalePair_noReadTrunc_all τ P Z φ_C ψ_r hψ_r W R μ Iᶜ).2.1).const_mul _).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only; ring))
        (fun P => (integrable_part_scalePair_noReadTrunc_all τ P Z φ_C ψ_r hψ_r W R μ Iᶜ).2.2.1)
        (fun P ω => ((Absorb.scalePair _ ψ_r hψ_r).qbar_bounds W R Iᶜ).1)
    unfold noReadLabelMean2D outcomeTruncPair
    linarith [hsm p l, hsm p₁ l₁]
  have hH_nn : 0 ≤ H := (mul_nonneg hα_pos.le hq_nn).trans hHq
  have hA_nn : 0 ≤ A_vol := by
    refine Finset.sum_nonneg fun I _ => mul_nonneg (π_I.nonnegative I) ?_
    refine add_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg (by norm_num) ?_) <;>
    · exact Finset.sum_nonneg fun P _ => mul_nonneg ((uniformLaw _).nonnegative P)
        (integral_nonneg fun ω => mul_nonneg (partSpinLabelWeight_nonneg P φ_C ω)
          (div_nonneg (mul_nonneg (Sec1.exchangeDensity_pos .d2).le (Nat.cast_nonneg _)) (sq_nonneg R)))
  -- Exact trace split `n_E + loss_ϕ = weightedOccupation ϕ g`
  have htr_split : n_E + loss_ϕ = Absorb.weightedOccupation ϕ g := by
    have hsingle_tr : ∀ (p' l' : ℕ) [NeZero p'],
        π_I.mean (fun I => partSingleMean2D p' l' g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ)) +
        partSingleMean2D p' l' g (fun P ω =>
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ) =
        Absorb.weightedOccupation ϕ g := by
      intro p' l' _
      rw [partSingleMean2D_comm_lawMean π_I g _
        (fun I P => (integrable_part_scalePair_noReadTrunc_all τ P Z φ_C ψ_r hψ_r W R μ Iᶜ).1)]
      have hi1 : ∀ P : PartDraw .d2 L p' l',
          Integrable (fun ω => partSpinLabelWeight P φ_C ω *
            π_I.mean (fun I => (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ))
            (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P => by
        have heq : (fun ω => partSpinLabelWeight P φ_C ω *
            π_I.mean (fun I => (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ)) =
            fun ω => ∑ I : Region .d2 L, π_I.weight I *
              (partSpinLabelWeight P φ_C ω *
                (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ) := by
          funext ω; unfold Law.mean; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [heq]
        exact integrable_finsetSum _ fun I _ =>
          ((integrable_part_scalePair_noReadTrunc_all τ P Z φ_C ψ_r hψ_r W R μ Iᶜ).1).const_mul _
      have hi2 : ∀ P : PartDraw .d2 L p' l',
          Integrable (fun ω => partSpinLabelWeight P φ_C ω *
            (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ)
            (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
        integrable_part_by_region τ P Z (fun Ω₀ ω =>
          partSpinLabelWeight P φ_C ω * (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace Ω₀ᶜ)
          fun Ω₀ => (integrable_part_scalePair_rawPair_all P φ_C ϕ hϕ W R μ Ω₀ᶜ).1
      rw [← partSingleMean2D_add g _ _ hi1 hi2]
      have hpt : ∀ (P : PartDraw .d2 L p' l') (ω : CellIndex .d2 p' → Label (Sites .d2 L)),
          π_I.mean (fun I => (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ) +
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ =
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace Finset.univ := by
        intro P ω
        let Ω := partNoReadRegion τ P Z ω
        rw [absorb_scalePair_eq_out, Outside.mean_localTrace_compl π_I, Outside.scalePair_scalePair]
        change (Outside.scalePair (partTruncPair P Ω φ_C ω) ϕ hϕ).localTrace Finset.univ +
          (Outside.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace Ωᶜ =
          (Outside.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace Finset.univ
        rw [Outside.scalePair_localTrace, Outside.scalePair_localTrace, Outside.scalePair_localTrace]
        have hdiag : ∀ x : Sites .d2 L,
            ∑ i : Fin 2, ((partTruncPair P Ω φ_C ω).Γ (x, i) (x, i)).re =
              if x ∈ Ω then ∑ i : Fin 2, ((partRawPair P φ_C ω).Γ (x, i) (x, i)).re else 0 := fun x => by
          by_cases hx : x ∈ Ω
          · simp [partTruncPair_Γ_apply, partRawPair_Γ, hx]
          · simp [partTruncPair_Γ_apply, hx]
        simp_rw [hdiag]
        have hc_eq : (∑ x ∈ Ωᶜ, ϕ x ^ 2 * ∑ i : Fin 2, ((partRawPair P φ_C ω).Γ (x, i) (x, i)).re) =
            ∑ x : Sites .d2 L, ϕ x ^ 2 *
              (if x ∉ Ω then ∑ i : Fin 2, ((partRawPair P φ_C ω).Γ (x, i) (x, i)).re else 0) := by
          simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext x; simp
        rw [hc_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ Ω <;> simp [hx]
      have hfun : (fun (P : PartDraw .d2 L p' l') ω =>
          π_I.mean (fun I => (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ) +
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ) =
          fun P ω => (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace Finset.univ := by
        funext P ω; exact hpt P ω
      rw [hfun]
      exact partSingleMean2D_scalePair_rawPair_localTrace_univ ϕ hϕ g
    have hn_eq : n_E = (1 / 2 : ℝ) * π_I.mean (fun I => partSingleMean2D p l g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ)) +
        (1 / 2 : ℝ) * π_I.mean (fun I => partSingleMean2D p₁ l₁ g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ)) := by
      unfold n_E noReadLabelMean2D outcomeTruncPair Law.mean
      dsimp only
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1 <;> (rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
    rw [hn_eq]
    unfold loss_ϕ noReadLabelMean2D outcomeRawPair outcomeRegion
    linarith [hsingle_tr p l, hsingle_tr p₁ l₁]
  have hloss_nn : 0 ≤ loss_ϕ := by
    refine add_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg (by norm_num) ?_) <;>
    · exact Finset.sum_nonneg fun P _ => mul_nonneg ((uniformLaw _).nonnegative P)
        (integral_nonneg fun ω => mul_nonneg (partSpinLabelWeight_nonneg P φ_C ω)
          (pair_localTrace_nonneg_le_2d _ _).1)
  have hn_E_nn : 0 ≤ n_E := by
    refine Finset.sum_nonneg fun I _ => mul_nonneg (π_I.nonnegative I) ?_
    refine add_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg (by norm_num) ?_) <;>
    · exact Finset.sum_nonneg fun P _ => mul_nonneg ((uniformLaw _).nonnegative P)
        (integral_nonneg fun ω => mul_nonneg (partSpinLabelWeight_nonneg P φ_C ω)
          (pair_localTrace_nonneg_le_2d _ _).1)
  have hn_E_le : n_E ≤ M_occ * s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u) := by
    linarith [htr_split, hloss_nn, hwo_ϕ_le]
  -- Zero-Lipschitz-error `loss_ϕ` bound from `ReductionStep1_2D.partSingleMean2D_weighted_traceLoss_le`
  have hloss_le : loss_ϕ ≤
      (partLossConst / τ ^ 2) * (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2) *
        Absorb.weightedKinetic .d2 R ϕ g := by
    have h1 := partSingleMean2D_weighted_traceLoss_le D hg hp (by omega) hL_small hτ0 hR ϕ hϕ
    have h2 := partSingleMean2D_weighted_traceLoss_le D hg hp₁ h2l₁ hL_large hτ0 hR ϕ hϕ
    have hk_nn : 0 ≤ Absorb.weightedKinetic .d2 R ϕ g := Outside.weightedKinetic_nonneg R ϕ g
    have hcoeff_nn : 0 ≤ partLossConst / τ ^ 2 := by unfold partLossConst; have := Loops.loopConst_pos 2; positivity
    unfold loss_ϕ noReadLabelMean2D outcomeRawPair outcomeRegion
    dsimp only [φ_C]
    have hsum_le : (1 / 2 : ℝ) * (partLossConst / τ ^ 2 * ((l : ℝ) / R) ^ 2 * Absorb.weightedKinetic .d2 R ϕ g) +
        (1 / 2 : ℝ) * (partLossConst / τ ^ 2 * ((l₁ : ℝ) / R) ^ 2 * Absorb.weightedKinetic .d2 R ϕ g) ≤
        partLossConst / τ ^ 2 * (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2) * Absorb.weightedKinetic .d2 R ϕ g := by
      have hpos : 0 ≤ partLossConst / τ ^ 2 * (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2) *
          Absorb.weightedKinetic .d2 R ϕ g :=
        mul_nonneg (mul_nonneg hcoeff_nn (add_nonneg (sq_nonneg _) (sq_nonneg _))) hk_nn
      linarith only [hpos]
    linarith only [h1, h2, hsum_le]
  -- Step 1 exterior exchange averaged over `I ~ π_I`
  have hstep1_mean :
      A_vol - step1ExConst2D * (2 * δ) * s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u) -
        step1ExConst2D * Absorb.cubeWeight D J g S_φ -
        ξ * vol .d2 R (Finset.univ : Region .d2 L) ≤
      π_I.mean (fun I => exchangeDensity 2 * (Iᶜ.card : ℝ) / R ^ 2 * nsq g -
        singlets .d2 Iᶜ g / R ^ 2) := by
    have hper_I : ∀ I : Region .d2 L, 0 < π_I.weight I →
        noReadLabelMean2D p p₁ l l₁ g (fun o =>
          exchangeDensity 2 * (((outcomeRegion τ Z o) ∩ Iᶜ).card : ℝ) / R ^ 2) -
        step1ExConst2D * (2 * δ) * s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u) -
        step1ExConst2D * Absorb.cubeWeight D J g S_φ -
        ξ * vol .d2 R (Finset.univ : Region .d2 L) ≤
        exchangeDensity 2 * (Iᶜ.card : ℝ) / R ^ 2 * nsq g - singlets .d2 Iᶜ g / R ^ 2 := by
      intro I hI
      have hs1 := noRead_exterior_exchange_step1_2d hL D hp hp₁ (by omega) h2l₁ hqL
        (by omega) (by omega) hτ0.le (by norm_num : (0 : ℝ) ≤ 10) hR I S₁ S_φ
        (Outside.extNonVoidCubes_subset_nonVoidCubes π_I u)
        (Outside.inter_nonVoidZone_subset_extNonVoidCubes π_I u hI)
        (Absorb.collarBoundary_subset_corners D.divides _)
        (fun x hx => by
          have hz := Exterior.rim_corner D hw hR hshape hI hx
          have he := Whitney.eq_cornerOf_of_mem_cube D.divides
            (Outside.siteCorner_mem_corners D.positive x) (Outside.mem_cube_siteCorner D.positive x)
          rw [he]
          exact Absorb.surfaceCubes_subset_collarBoundary O_r hz)
        (fun z _ => (hshape.1 I hI).2.2.1 z) g
      have hcard_S₁ : (S₁.card : ℝ) * nsq g ≤ Absorb.cubeWeight D J g (active .d2 L q M u) :=
        (Absorb.card_mul_nsq_le_cubeWeight D hJ g S₁).trans hcw_S₁_le
      have hcard_Sφ : (S_φ.card : ℝ) * nsq g ≤ Absorb.cubeWeight D J g S_φ :=
        Absorb.card_mul_nsq_le_cubeWeight D hJ g S_φ
      have ht1 : (τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) *
          s₁ ^ 2 * (S₁.card : ℝ) * nsq g ≤
          (2 * δ) * s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u) := by
        have h1 : τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ) ≤ 2 * δ := by
          linarith
        calc (τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) *
              s₁ ^ 2 * (S₁.card : ℝ) * nsq g
            = (τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) *
              s₁ ^ 2 * ((S₁.card : ℝ) * nsq g) := by ring
          _ ≤ (2 * δ) * s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u) :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1 (sq_nonneg s₁)) hcard_S₁
                (mul_nonneg (Nat.cast_nonneg _) (nsq_nonneg g)) (by positivity)
      have ht2 : 10 * (((l : ℝ) + (l₁ : ℝ)) / R) * s₁ * (S_φ.card : ℝ) * nsq g ≤
          Absorb.cubeWeight D J g S_φ := by
        calc 10 * (((l : ℝ) + (l₁ : ℝ)) / R) * s₁ * (S_φ.card : ℝ) * nsq g
            = (10 * (((l : ℝ) + (l₁ : ℝ)) / R) * s₁) * ((S_φ.card : ℝ) * nsq g) := by ring
          _ ≤ 1 * Absorb.cubeWeight D J g S_φ :=
              mul_le_mul hstep1_surf hcard_Sφ (mul_nonneg (Nat.cast_nonneg _) (nsq_nonneg g)) zero_le_one
          _ = Absorb.cubeWeight D J g S_φ := one_mul _
      have ht3 : (8 * (L : ℝ) / R ^ 2) * nsq g ≤ ξ * vol .d2 R (Finset.univ : Region .d2 L) := by
        rw [hunit, mul_one]
        have hvol_eq : vol .d2 R (Finset.univ : Region .d2 L) = (L : ℝ) ^ 2 / R ^ 2 := by
          unfold vol
          have hc : (Finset.univ : Region .d2 L).card = L ^ 2 := by
            rw [Finset.card_univ]
            change Fintype.card (Fin 2 → ZMod L) = L ^ 2
            simp [Fintype.card_pi, ZMod.card]
          rw [hc, show Dim.d2.toNat = 2 from rfl]; push_cast; rfl
        rw [hvol_eq]
        have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
        have h1 : 8 * (L : ℝ) / R ^ 2 = (8 / (L : ℝ)) * ((L : ℝ) ^ 2 / R ^ 2) := by
          field_simp [hL0.ne', hR.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_right hvol_xi (by positivity)
      have hst_nn := step1ExConst2D_pos.le
      nlinarith only [hs1, ht1, ht2, ht3, hst_nn]
    have hm := π_I.mean_le hper_I
    unfold A_vol
    have hpull : π_I.mean (fun I =>
        noReadLabelMean2D p p₁ l l₁ g (fun o =>
          exchangeDensity 2 * (((outcomeRegion τ Z o) ∩ Iᶜ).card : ℝ) / R ^ 2) -
        step1ExConst2D * (2 * δ) * s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u) -
        step1ExConst2D * Absorb.cubeWeight D J g S_φ -
        ξ * vol .d2 R (Finset.univ : Region .d2 L)) =
        π_I.mean (fun I => noReadLabelMean2D p p₁ l l₁ g (fun o =>
          exchangeDensity 2 * (((outcomeRegion τ Z o) ∩ Iᶜ).card : ℝ) / R ^ 2)) -
        step1ExConst2D * (2 * δ) * s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u) -
        step1ExConst2D * Absorb.cubeWeight D J g S_φ -
        ξ * vol .d2 R (Finset.univ : Region .d2 L) := by
      unfold Law.mean
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, π_I.total, one_mul]
    rwa [hpull] at hm
  -- Step 2 many-body kinetic cutoff + absorbing `(R² m) * loss_ϕ`
  let K_phi := Absorb.weightedKinetic .d2 R ϕ g
  let K_tilde := Absorb.weightedKinetic .d2 R ψt_r g
  have hK_phi_nn : 0 ≤ K_phi := Outside.weightedKinetic_nonneg R ϕ g
  let C_kin_S2 : ℝ := (1800 / 2 + 2 * 1800 ^ 2 + 4 * 4 ^ 2) * M_occ
  have h2_kin :
      (1 - 3 * δ') * K_phi + K_tilde - C_kin_S2 * Absorb.cubeWeight D J g S₂ ≤
      π_I.mean (fun I => R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) - (R ^ 2 * m) * loss_ϕ := by
    have hk0 := Outside.mean_kineticTouching_ge_cutoffs π_I R hR hs₁_pos (by linarith : (0 : ℝ) ≤ 2 * δ')
      (C_φ := 1800) (C_ψ := 4) (by norm_num) (by norm_num) ψ_r ψt_r
      (Absorb.psiHot_sq_add_psiTildeHot_sq q Ur) hsup S₂_reg
      (fun x hx y hadj => (hprofile x hx).1 y hadj)
      (fun x _ y hadj => by rw [hs₁R]; exact (hφ_lip x y hadj).trans (div_le_div_of_nonneg_right (by norm_num) hq0.le))
      (fun x _ => by rw [hs₁R]; exact (hφ_lap x).trans (div_le_div_of_nonneg_right (by norm_num [Dim.toNat]) (sq_nonneg _)))
      (fun _ _ _ hadj => by rw [hs₁R]; exact Absorb.psiHot_lipschitz D.positive Ur hadj.symm) g
    have hd2 : Dim.d2.toReal = 2 := rfl
    rw [hd2] at hk0
    have hS₂_err : ((1800 / 2 + 2 * 1800 ^ 2 + 2 * 2 * 4 ^ 2) / s₁ ^ 2) * occupation .d2 S₂_reg g ≤
        C_kin_S2 * Absorb.cubeWeight D J g S₂ := by
      calc ((1800 / 2 + 2 * 1800 ^ 2 + 2 * 2 * 4 ^ 2) / s₁ ^ 2) * occupation .d2 S₂_reg g
          ≤ ((1800 / 2 + 2 * 1800 ^ 2 + 2 * 2 * 4 ^ 2) / s₁ ^ 2) *
              (M_occ * s₁ ^ 2 * Absorb.cubeWeight D J g S₂) :=
            mul_le_mul_of_nonneg_left hocc_S₂ (by positivity)
        _ = C_kin_S2 * Absorb.cubeWeight D J g S₂ := by
            dsimp only [C_kin_S2]; field_simp [hs₁_pos.ne']; ring
    have hm_abs : |R ^ 2 * m| ≤ kappaConst .d2 + 2 := by
      have h1 := abs_sub_abs_le_abs_sub (R ^ 2 * m) (R ^ 2 * μ)
      linarith [hslope_diff, hμ_bd, hδ'1]
    have hmloss : (R ^ 2 * m) * loss_ϕ ≤ δ' * K_phi := by
      have h1 : (R ^ 2 * m) * loss_ϕ ≤ (kappaConst .d2 + 2) * loss_ϕ :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans hm_abs) hloss_nn
      have h2 : (kappaConst .d2 + 2) * loss_ϕ ≤
          ((kappaConst .d2 + 2) * (partLossConst / τ ^ 2) *
            (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2)) * K_phi := by
        have hm := mul_le_mul_of_nonneg_left hloss_le (by linarith [Sec1.kappaConst_pos .d2] : 0 ≤ kappaConst .d2 + 2)
        have heq : (kappaConst .d2 + 2) *
            ((partLossConst / τ ^ 2) * (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2) * K_phi) =
          ((kappaConst .d2 + 2) * (partLossConst / τ ^ 2) *
            (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2)) * K_phi := by ring
        rwa [heq] at hm
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hchem_loss hK_phi_nn))
    have hk0' : (1 - 2 * δ') * K_phi + K_tilde -
        ((1800 / 2 + 2 * 1800 ^ 2 + 2 * 2 * 4 ^ 2) / s₁ ^ 2) * occupation .d2 S₂_reg g ≤
        π_I.mean (fun I => R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) := hk0
    linarith only [hk0', hS₂_err, hmloss]
  -- Step 2 `(7.7)` + Step 3c truncation + Step 3 halves `(7.8)`
  let D_phi := D_chi p₁ l₁ W R ϕ hϕ g
  let Q_star_raw := noReadLabelMean2D p p₁ l l₁ g (fun o =>
    (Absorb.scalePair (outcomeRawPair φ_C o) ϕ hϕ).qbar W R Finset.univ)
  let C_qbar_S2 : ℝ := 901 * M_occ
  have hstep3_comb :
      (1 - 6 * δ') * H + (1 / 2 : ℝ) * D_phi -
        (2 * M_occ) * δ * (s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u)) -
        C_qbar_S2 * Absorb.cubeWeight D J g S₂ ≤
      (1 + 3 * δ') * K_phi := by
    -- 2a: `qbar_exterior_section8_2d` averaged over `PartDraw` & `50/50`
    have hq_ext_single : ∀ (p' l' : ℕ) [NeZero p'],
        π_I.mean (fun I => partSingleMean2D p' l' g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ)) -
        C_qbar_S2 * Absorb.cubeWeight D J g S₂ ≤
        (1 + δ' / (2 * W.α)) * partSingleMean2D p' l' g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ϕ hϕ).qbar W R Finset.univ) := by
      intro p' l' _
      rw [partSingleMean2D_comm_lawMean π_I g _
        (fun I P => (integrable_part_scalePair_noReadTrunc_all τ P Z φ_C ψ_r hψ_r W R μ Iᶜ).2.2.1)]
      have hcoef_le : 900 / s₁ ^ 2 + ((728 ^ 3 / δ' ^ 2 + 728) / s₁ ^ 2) * ((W.stop : ℝ) / (q : ℝ)) ≤
          901 / s₁ ^ 2 := by
        have h1 : ((728 ^ 3 / δ' ^ 2 + 728) / s₁ ^ 2) * ((W.stop : ℝ) / (q : ℝ)) =
            ((728 ^ 3 / δ' ^ 2 + 728) * ((W.stop : ℝ) / (q : ℝ))) / s₁ ^ 2 := by ring
        rw [h1]
        have h2 := div_le_div_of_nonneg_right hsec8_stop (sq_nonneg s₁)
        linarith [show 900 / s₁ ^ 2 + 1 / s₁ ^ 2 = 901 / s₁ ^ 2 by ring]
      have hpt : ∀ (P : PartDraw .d2 L p' l') (ω : CellIndex .d2 p' → Label (Sites .d2 L)),
          π_I.mean (fun I => (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ) ≤
          (1 + δ' / (2 * W.α)) *
            (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ϕ hϕ).qbar W R Finset.univ +
          (901 / s₁ ^ 2) * (partRawPair P φ_C ω).localTrace S₂_reg := by
        intro P ω
        have hq8 := OutsideCut2D.qbar_exterior_section8_2d (q := q) (m := p) (l := l) hL3 hq O_r
          (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r W hα_pos hR hδ'0 S₂_reg
          (fun x hx a t ht => (hprofile x hx).2 a t ht)
        have htr_le : (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω).localTrace S₂_reg ≤
            (partRawPair P φ_C ω).localTrace S₂_reg := by
          unfold Pair.localTrace
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => ?_
          rw [partTruncPair_Γ_apply, partRawPair_Γ]
          split_ifs
          · exact le_rfl
          · simp only [Complex.zero_re]
            have hnn := (Complex.nonneg_iff.mp ((partRawPair P φ_C ω).positive.diag_nonneg (i := (x, i)))).1
            rwa [partRawPair_Γ] at hnn
        have hq8' : π_I.mean (fun I =>
              (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ) -
            (900 / s₁ ^ 2 + ((728 ^ 3 / δ' ^ 2 + 728) / s₁ ^ 2) * ((W.stop : ℝ) / (q : ℝ))) *
              (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω).localTrace S₂_reg ≤
            (1 + δ' / (2 * W.α)) *
              (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ϕ hϕ).qbar W R Finset.univ := hq8
        have htr_nn := (pair_localTrace_nonneg_le_2d (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) S₂_reg).1
        have h1 := mul_le_mul_of_nonneg_right hcoef_le htr_nn
        have h2 := mul_le_mul_of_nonneg_left htr_le (show 0 ≤ 901 / s₁ ^ 2 by positivity)
        linarith only [hq8', h1, h2]
      have hi_lhs : ∀ P : PartDraw .d2 L p' l',
          Integrable (fun ω => partSpinLabelWeight P φ_C ω *
            π_I.mean (fun I => (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ))
            (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P => by
        have heq : (fun ω => partSpinLabelWeight P φ_C ω *
            π_I.mean (fun I => (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ)) =
            fun ω => ∑ I : Region .d2 L, π_I.weight I *
              (partSpinLabelWeight P φ_C ω *
                (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ) := by
          funext ω; unfold Law.mean; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [heq]
        exact integrable_finsetSum _ fun I _ =>
          ((integrable_part_scalePair_noReadTrunc_all τ P Z φ_C ψ_r hψ_r W R μ Iᶜ).2.2.1).const_mul _
      have hi_rhs1 : ∀ P : PartDraw .d2 L p' l',
          Integrable (fun ω => partSpinLabelWeight P φ_C ω *
            ((1 + δ' / (2 * W.α)) * (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ϕ hϕ).qbar W R Finset.univ))
            (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
        (((integrable_part_scalePair_noReadTrunc_all τ P Z φ_C ϕ hϕ W R μ Finset.univ).2.2.1).const_mul (1 + δ' / (2 * W.α))).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only; ring)
      have hi_rhs2 : ∀ P : PartDraw .d2 L p' l',
          Integrable (fun ω => partSpinLabelWeight P φ_C ω *
            ((901 / s₁ ^ 2) * (partRawPair P φ_C ω).localTrace S₂_reg))
            (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P => by
        have h1_mem : ∀ x : Sites .d2 L, (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
        have h1 := ((integrable_part_scalePair_rawPair_all P φ_C (fun _ => 1) h1_mem W R 0 S₂_reg).1).const_mul (901 / s₁ ^ 2)
        refine h1.congr (Filter.Eventually.of_forall fun ω => ?_)
        dsimp only
        rw [absorb_scalePair_eq_out, Outside.scalePair_localTrace]
        simp only [one_pow, one_mul, Pair.localTrace]; ring
      have hm := partSingleMean2D_mono g _ _ hi_lhs
        (fun P => ((hi_rhs1 P).add (hi_rhs2 P)).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.add_apply]; ring)) hpt
      rw [partSingleMean2D_add g _ _ hi_rhs1 hi_rhs2, partSingleMean2D_scale, partSingleMean2D_scale,
        partSingleMean2D_rawPair_localTrace S₂_reg g] at hm
      have hS2_le : (901 / s₁ ^ 2) * occupation .d2 S₂_reg g ≤ C_qbar_S2 * Absorb.cubeWeight D J g S₂ := by
        calc (901 / s₁ ^ 2) * occupation .d2 S₂_reg g
            ≤ (901 / s₁ ^ 2) * (M_occ * s₁ ^ 2 * Absorb.cubeWeight D J g S₂) :=
              mul_le_mul_of_nonneg_left hocc_S₂ (by positivity)
          _ = C_qbar_S2 * Absorb.cubeWeight D J g S₂ := by dsimp only [C_qbar_S2]; field_simp [hs₁_pos.ne']
      linarith only [hm, hS2_le]
    -- 2b: Step 3c truncation on each cell size
    have htrunc_single : ∀ (p' l' : ℕ) [NeZero p'],
        partSingleMean2D p' l' g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ϕ hϕ).qbar W R Finset.univ) ≤
        (1 + δ') * partSingleMean2D p' l' g (fun P ω =>
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).qbar W R Finset.univ) +
        8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * partSingleMean2D p' l' g (fun P ω =>
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ) := by
      intro p' l' _
      have hi1 : ∀ P : PartDraw .d2 L p' l', Integrable (fun ω => partSpinLabelWeight P φ_C ω *
          ((1 + δ') * (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).qbar W R Finset.univ))
          (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
        (((integrable_part_scalePair_rawPair_all P φ_C ϕ hϕ W R μ Finset.univ).2.2.1).const_mul (1 + δ')).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only; ring)
      have hi2 : ∀ P : PartDraw .d2 L p' l', Integrable (fun ω => partSpinLabelWeight P φ_C ω *
          (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 *
            (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ))
          (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
        ((integrable_part_by_region τ P Z (fun Ω₀ ω =>
          partSpinLabelWeight P φ_C ω * (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace Ω₀ᶜ)
          fun Ω₀ => (integrable_part_scalePair_rawPair_all P φ_C ϕ hϕ W R μ Ω₀ᶜ).1).const_mul
            (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2)).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only; ring)
      have hm := partSingleMean2D_mono g _ _
        (fun P => (integrable_part_scalePair_noReadTrunc_all τ P Z φ_C ϕ hϕ W R μ Finset.univ).2.2.1)
        (fun P => ((hi1 P).add (hi2 P)).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.add_apply]; ring))
        (fun P ω => qbar_scalePair_partTruncPair_le_partRawPair_2d W R hδ'0 P _ φ_C ω ϕ hϕ)
      rwa [partSingleMean2D_add g _ _ hi1 hi2, partSingleMean2D_scale, partSingleMean2D_scale] at hm
    -- Combine 2a + 2b on the 50/50 mixture
    have hH_split : H = (1 / 2 : ℝ) * π_I.mean (fun I => partSingleMean2D p l g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ)) +
        (1 / 2 : ℝ) * π_I.mean (fun I => partSingleMean2D p₁ l₁ g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ)) := by
      unfold H noReadLabelMean2D outcomeTruncPair Law.mean
      dsimp only
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1 <;> (rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
    have hloss_Ws : 8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * loss_ϕ ≤ δ' * K_phi := by
      have hWs0 : (0 : ℝ) < W.s := Nat.cast_pos.mpr W.first
      have hcancel : (R / (W.s : ℝ)) ^ 2 * (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2) =
          ((l : ℝ) / (W.s : ℝ)) ^ 2 + ((l₁ : ℝ) / (W.s : ℝ)) ^ 2 := by
        field_simp [hR.ne', hWs0.ne']
      calc 8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * loss_ϕ
          ≤ 8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 *
              ((partLossConst / τ ^ 2) * (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2) * K_phi) :=
            mul_le_mul_of_nonneg_left hloss_le (by positivity)
        _ = (8 * (1 + 1 / δ') * (partLossConst / τ ^ 2) *
              (((l : ℝ) / (W.s : ℝ)) ^ 2 + ((l₁ : ℝ) / (W.s : ℝ)) ^ 2)) * K_phi := by
            rw [← hcancel]; ring
        _ ≤ δ' * K_phi := mul_le_mul_of_nonneg_right htrunc_small hK_phi_nn
    have hH_le_raw : H - C_qbar_S2 * Absorb.cubeWeight D J g S₂ ≤
        (1 + δ' / (2 * W.α)) * ((1 + δ') * Q_star_raw + δ' * K_phi) := by
      have h1 := hq_ext_single p l
      have h2 := hq_ext_single p₁ l₁
      have ht1 := htrunc_single p l
      have ht2 := htrunc_single p₁ l₁
      have hfac : 0 ≤ 1 + δ' / (2 * W.α) := by positivity
      have htr_avg : (1 / 2 : ℝ) * partSingleMean2D p l g (fun P ω =>
            (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ϕ hϕ).qbar W R Finset.univ) +
          (1 / 2 : ℝ) * partSingleMean2D p₁ l₁ g (fun P ω =>
            (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ϕ hϕ).qbar W R Finset.univ) ≤
          (1 + δ') * Q_star_raw + δ' * K_phi := by
        unfold Q_star_raw noReadLabelMean2D outcomeRawPair
        dsimp only
        have hloss_expand : 8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * loss_ϕ =
            (1 / 2 : ℝ) * (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * partSingleMean2D p l g (fun P ω =>
              (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ)) +
            (1 / 2 : ℝ) * (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * partSingleMean2D p₁ l₁ g (fun P ω =>
              (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ)) := by
          unfold loss_ϕ noReadLabelMean2D outcomeRawPair outcomeRegion; dsimp only; ring
        linarith only [ht1, ht2, hloss_Ws, hloss_expand]
      nlinarith only [hH_split, h1, h2, htr_avg, hfac]
    -- Convert `(1 + δ' / (2 * W.α)) * (1 + δ') ≤ 1 + 4 * δ'` and divide
    have hQ_raw_nn : 0 ≤ Q_star_raw := by
      refine add_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg (by norm_num) ?_) <;>
      · exact Finset.sum_nonneg fun P _ => mul_nonneg ((uniformLaw _).nonnegative P)
          (integral_nonneg fun ω => mul_nonneg (partSpinLabelWeight_nonneg P φ_C ω)
            (pair_qbar_nonneg_le_2d _ W R Finset.univ).1)
    have hα_third : (1 / 3 : ℝ) ≤ W.α := by
      have h0466 : (0.466 : ℝ) ≤ W.α := hα_lo
      linarith only [h0466]
    have h2α : δ' / (2 * W.α) ≤ (3 / 2 : ℝ) * δ' := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hα_third, hδ'0]
    have hδ'_sm : δ' ≤ 1 / 200 := by dsimp only [δ']; linarith only [hδ_half]
    have hprod_le : (1 + δ' / (2 * W.α)) * (1 + δ') ≤ 1 + 4 * δ' := by
      nlinarith only [h2α, hδ'0, hδ'_sm]
    have hcoef_K : (1 + δ' / (2 * W.α)) * δ' ≤ 2 * δ' := by
      nlinarith only [h2α, hδ'0, hδ'_sm]
    have hH_le_lin : H - C_qbar_S2 * Absorb.cubeWeight D J g S₂ ≤
        (1 + 4 * δ') * Q_star_raw + 2 * δ' * K_phi := by
      have h1 := mul_le_mul_of_nonneg_right hprod_le hQ_raw_nn
      have h2 := mul_le_mul_of_nonneg_right hcoef_K hK_phi_nn
      linarith only [hH_le_raw, h1, h2,
        show (1 + δ' / (2 * W.α)) * ((1 + δ') * Q_star_raw + δ' * K_phi) =
          (1 + δ' / (2 * W.α)) * (1 + δ') * Q_star_raw + (1 + δ' / (2 * W.α)) * δ' * K_phi by ring]
    have h14_pos : 0 < 1 + 4 * δ' := by linarith only [hδ'0]
    have hH_div : (1 - 6 * δ') * H - C_qbar_S2 * Absorb.cubeWeight D J g S₂ ≤
        Q_star_raw + 2 * δ' * K_phi := by
      have hinv1 : 1 - 6 * δ' ≤ 1 / (1 + 4 * δ') := by
        rw [le_div_iff₀ h14_pos]; nlinarith only [hδ'0, hδ'_sm]
      have hinv2 : 1 / (1 + 4 * δ') ≤ 1 := div_le_one_of_le₀ (by linarith only [hδ'0]) h14_pos.le
      have hm := mul_le_mul_of_nonneg_left hH_le_lin (show 0 ≤ 1 / (1 + 4 * δ') by positivity)
      have hcancel : 1 / (1 + 4 * δ') * ((1 + 4 * δ') * Q_star_raw + 2 * δ' * K_phi) =
          Q_star_raw + (1 / (1 + 4 * δ')) * (2 * δ' * K_phi) := by field_simp [h14_pos.ne']
      rw [hcancel] at hm
      have hS2_nn : 0 ≤ C_qbar_S2 * Absorb.cubeWeight D J g S₂ :=
        mul_nonneg (by positivity) (Absorb.cubeWeight_nonneg D hJ g S₂)
      have hm1 := mul_le_mul_of_nonneg_right hinv1 hH_nn
      have hm2 := mul_le_mul_of_nonneg_right hinv2 hS2_nn
      have hm3 := mul_le_mul_of_nonneg_right hinv2 (show 0 ≤ 2 * δ' * K_phi by positivity)
      linarith only [hm, hm1, hm2, hm3,
        show 1 / (1 + 4 * δ') * (H - C_qbar_S2 * Absorb.cubeWeight D J g S₂) =
          1 / (1 + 4 * δ') * H - 1 / (1 + 4 * δ') * (C_qbar_S2 * Absorb.cubeWeight D J g S₂) by ring]
    -- 2c: Step 3 halves `(7.8)` using `h31_small` on `ϕ`
    have h31_ϕ := h31_small ϕ hϕ (fun x y hadj => (hϕ_lip x y hadj).trans
      (div_le_div_of_nonneg_right (by norm_num) hq0.le))
    have hsmall_bd : partSingleMean2D p l g (fun P ω =>
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).qbar W R Finset.univ) -
        (2 * M_occ) * δ' * (s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u)) ≤
        (1 + δ') * K_phi := by
      unfold D_chi at h31_ϕ
      have hocc_sum : Absorb.weightedOccupation ϕ g +
          s₁⁻¹ ^ 2 * occupation .d2 (thicken .d2 R A_supp) g ≤
          2 * M_occ * (s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u)) := by
        linarith only [hwo_ϕ_le, hth_ϕ_le]
      have hm := mul_le_mul_of_nonneg_left hocc_sum hδ'0.le
      dsimp only [K_phi, φ_C, A_supp, δ', s₁] at *
      linarith only [h31_ϕ, hm]
    have hhalves := Reduction2D.step3_halves_inequality
      (Q_large := partSingleMean2D p₁ l₁ g (fun P₁ ω₁ =>
        (Absorb.scalePair (partRawPair P₁ φ_C ω₁) ϕ hϕ).qbar W R Finset.univ))
      hδ'0.le hK_phi_nn hsmall_bd
    have hQ_eq : (1 / 2 : ℝ) * partSingleMean2D p l g (fun P ω =>
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).qbar W R Finset.univ) +
        (1 / 2 : ℝ) * partSingleMean2D p₁ l₁ g (fun P₁ ω₁ =>
          (Absorb.scalePair (partRawPair P₁ φ_C ω₁) ϕ hϕ).qbar W R Finset.univ) = Q_star_raw := rfl
    have hD_eq : K_phi - partSingleMean2D p₁ l₁ g (fun P₁ ω₁ =>
          (Absorb.scalePair (partRawPair P₁ φ_C ω₁) ϕ hϕ).qbar W R Finset.univ) = D_phi := rfl
    dsimp only at hhalves
    rw [hQ_eq, hD_eq] at hhalves
    have hδ_dom : (2 * M_occ / 2) * δ' * (s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u)) ≤
        (2 * M_occ) * δ * (s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u)) := by
      have hnn : 0 ≤ s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u) := by positivity
      have hcoef : (2 * M_occ / 2) * δ' ≤ (2 * M_occ) * δ := by
        dsimp only [δ']; nlinarith only [hM_occ_pos, hδ0]
      exact mul_le_mul_of_nonneg_right hcoef hnn
    linarith only [hH_div, hhalves, hδ_dom]
  -- Step 4 excess gain `(7.9)` using `step4_excess_gain_part_2d` + `h31_large` + `activeExcessCubes_S3_occupation_le`
  let A_ex := activeExcessCubes L q M R C₂ u g r
  have hstep4_gain :
      (1 / 441 : ℝ) * ∑ Q ∈ A_ex, D_pos_phys p₁ l₁ q W R g Q -
        (3 * δ') * K_phi -
        (2 * M_occ) * δ * (s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u)) -
        C_red3_2D * ((M : ℝ) ^ 2 * D.payment J u g) ≤
      D_phi := by
    have hA_cor := activeExcessCubes_subset_corners (L := L) (q := q) (M := M) R C₂ u g r
    have hgain := step4_excess_gain_part_2d (p₁ := p₁) (l₁ := l₁) D hL14q W hα_pos.le hα_hi
      hWstop_q hR hδ'0.le hδ'1 hA_cor ϕ hϕ
      (fun Q hQ x hx => activeExcessCubes_phi_psi_eq_one D hr (fun I hi => (hloc I hi).1) hQ hx)
      g (C_n := 2 * M_occ) (n_φ := s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u))
      (fun A' hA' hsep7 => by
        let χ_rem := partStep4Chi q A' none
        let hrem : ∀ x, ϕ x * χ_rem x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
          ⟨mul_nonneg (hϕ x).1 (partStep4Chi_mem_Icc q A' none x).1,
           (mul_le_of_le_one_right (hϕ x).1 (partStep4Chi_mem_Icc q A' none x).2).trans (hϕ x).2⟩
        have hlip_rem : ∀ x y : Sites .d2 L, (torusGraph 2 L).Adj x y →
            |ϕ x * χ_rem x - ϕ y * χ_rem y| ≤ 1810 / (q : ℝ) := by
          intro x y hadj
          have h1 := hϕ_lip x y hadj
          have h2 := partStep4Chi_none_lipschitz D (hA'.trans hA_cor) hsep7 hadj
          have hdec : ϕ x * χ_rem x - ϕ y * χ_rem y =
              (ϕ x - ϕ y) * χ_rem x + ϕ y * (χ_rem x - χ_rem y) := by ring
          rw [hdec]
          calc |(ϕ x - ϕ y) * χ_rem x + ϕ y * (χ_rem x - χ_rem y)|
              ≤ |(ϕ x - ϕ y) * χ_rem x| + |ϕ y * (χ_rem x - χ_rem y)| := abs_add_le _ _
            _ = |ϕ x - ϕ y| * |χ_rem x| + |ϕ y| * |χ_rem x - χ_rem y| := by rw [abs_mul, abs_mul]
            _ ≤ (1804 / (q : ℝ)) * 1 + 1 * (3 / (q : ℝ)) := add_le_add
                (mul_le_mul h1 (by rw [abs_of_nonneg (partStep4Chi_mem_Icc q A' none x).1]; exact (partStep4Chi_mem_Icc q A' none x).2)
                  (abs_nonneg _) (by positivity))
                (mul_le_mul (by rw [abs_of_nonneg (hϕ y).1]; exact (hϕ y).2) h2 (abs_nonneg _) zero_le_one)
            _ ≤ 1810 / (q : ℝ) := by
                have : 1804 / (q : ℝ) * 1 + 1 * (3 / (q : ℝ)) = 1807 / (q : ℝ) := by ring
                rw [this]; exact div_le_div_of_nonneg_right (by norm_num) hq0.le
        have h31 := h31_large (fun x => ϕ x * χ_rem x) hrem hlip_rem
        have hsupp_sub : (Finset.univ.filter fun x : Sites .d2 L => ϕ x * χ_rem x ≠ 0) ⊆ A_supp := by
          intro x hx
          have hnz : ϕ x * χ_rem x ≠ 0 := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, left_ne_zero_of_mul hnz⟩
        have hwo_rem : Absorb.weightedOccupation (fun x => ϕ x * χ_rem x) g ≤
            M_occ * s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u) := by
          refine (Finset.sum_le_sum fun x _ => ?_).trans hwo_ϕ_le
          have hχ1 : χ_rem x ^ 2 ≤ 1 := by
            have hmem := partStep4Chi_mem_Icc q A' none x
            nlinarith only [hmem.1, hmem.2]
          have h1 : (ϕ x * χ_rem x) ^ 2 ≤ ϕ x ^ 2 := by
            rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) hχ1
          exact mul_le_mul_of_nonneg_right h1 (Absorb.siteOccupation_nonneg x g)
        have hth_rem : s₁⁻¹ ^ 2 * occupation .d2 (thicken .d2 R
            (Finset.univ.filter fun x : Sites .d2 L => ϕ x * χ_rem x ≠ 0)) g ≤
            M_occ * s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u) := by
          have hsub_th : thicken .d2 R (Finset.univ.filter fun x : Sites .d2 L => ϕ x * χ_rem x ≠ 0) ⊆
              thicken .d2 R A_supp := by
            intro z hz
            obtain ⟨_, w, hw, hzw⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, w, hsupp_sub hw, hzw⟩
          have hocc_mono : occupation .d2 (thicken .d2 R
              (Finset.univ.filter fun x : Sites .d2 L => ϕ x * χ_rem x ≠ 0)) g ≤
              occupation .d2 (thicken .d2 R A_supp) g := by
            unfold occupation
            exact Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_left hsub_th))) (sq_nonneg _)
          exact (mul_le_mul_of_nonneg_left hocc_mono (sq_nonneg _)).trans hth_ϕ_le
        have hsum_rem : Absorb.weightedOccupation (fun x => ϕ x * χ_rem x) g +
            s₁⁻¹ ^ 2 * occupation .d2 (thicken .d2 R
              (Finset.univ.filter fun x : Sites .d2 L => ϕ x * χ_rem x ≠ 0)) g ≤
            2 * M_occ * (s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u)) := by
          linarith only [hwo_rem, hth_rem]
        have hm := mul_le_mul_of_nonneg_left hsum_rem hδ'0.le
        dsimp only [δ'] at h31 hm ⊢
        linarith only [h31, hm])
    have hS3_occ := activeExcessCubes_S3_occupation_le (C₂ := C₂) D hJ hRJ hb1 hg hM hrM
    have hS3_mul : (352 / s₁ ^ 2) * occupation .d2 ((A_ex.biUnion (neighborhood .d2 q 3)).biUnion (cube q)) g ≤
        C_red3_2D * ((M : ℝ) ^ 2 * D.payment J u g) := by
      have hm := mul_le_mul_of_nonneg_left hS3_occ (by norm_num : (0 : ℝ) ≤ 352)
      dsimp only [C_red3_2D]
      linarith only [hm, show 352 * ((1 / s₁ ^ 2) * occupation .d2 ((A_ex.biUnion (neighborhood .d2 q 3)).biUnion (cube q)) g) =
        (352 / s₁ ^ 2) * occupation .d2 ((A_ex.biUnion (neighborhood .d2 q 3)).biUnion (cube q)) g by ring,
        show 352 * (144 * rhoStarConst .d2 * (M : ℝ) ^ 2 * D.payment J u g) =
        352 * (144 * rhoStarConst .d2) * ((M : ℝ) ^ 2 * D.payment J u g) by ring]
    have hδ_dom : (2 * M_occ * δ') * (s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u)) ≤
        (2 * M_occ) * δ * (s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u)) := by
      have hnn : 0 ≤ s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u) := by positivity
      have hcoef : 2 * M_occ * δ' ≤ (2 * M_occ) * δ := by
        dsimp only [δ']; nlinarith only [hM_occ_pos, hδ0]
      exact mul_le_mul_of_nonneg_right hcoef hnn
    linarith only [hgain, hS3_mul, hδ_dom, mul_nonneg hδ'0.le hK_phi_nn]
  -- Step 5: Assemble via `Reduction2D.prop_7_2_reduction2_assembly`!
  let S1_val := s₁ ^ 2 * Absorb.cubeWeight D J g (active .d2 L q M u)
  let S2_val := Absorb.cubeWeight D J g S₂
  let S3_val := (M : ℝ) ^ 2 * D.payment J u g
  let C_s1 : ℝ := (2 + (kappaConst .d2 + 1)) * M_occ
  let C_s2 : ℝ := C_kin_S2 + C_qbar_S2
  let C_ex : ℝ := 2 * step1ExConst2D + M_occ
  have hS1_nn : 0 ≤ S1_val := by dsimp only [S1_val]; positivity
  have hS2_nn : 0 ≤ S2_val := Absorb.cubeWeight_nonneg D hJ g S₂
  have hS3_nn : 0 ≤ S3_val := mul_nonneg (sq_nonneg _) (D.payment_nonneg hJ u g)
  have hCs1_nn : 0 ≤ C_s1 := by
    dsimp only [C_s1]
    have hκ := Sec1.kappaConst_pos .d2
    positivity
  have hCs2_nn : 0 ≤ C_s2 := by dsimp only [C_s2, C_kin_S2, C_qbar_S2]; positivity
  have hC3_nn : 0 ≤ C_red3_2D := by dsimp only [C_red3_2D]; linarith [Sec1.rhoStarConst_pos .d2]
  have hn_E_le_S1 : n_E ≤ M_occ * S1_val := by
    dsimp only [S1_val]; rw [← mul_assoc]; exact hn_E_le
  have hkn : (R ^ 2 * μ) * n_E ≤ C_s1 * S1_val := by
    have h1 : (R ^ 2 * μ) * n_E ≤ (kappaConst .d2 + 1) * n_E :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hμ_bd) hn_E_nn
    have h2 : (kappaConst .d2 + 1) * n_E ≤ (kappaConst .d2 + 1) * (M_occ * S1_val) :=
      mul_le_mul_of_nonneg_left hn_E_le_S1 (by linarith [Sec1.kappaConst_pos .d2])
    have h3 : (kappaConst .d2 + 1) * (M_occ * S1_val) ≤ C_s1 * S1_val := by
      have hcoef : (kappaConst .d2 + 1) * M_occ ≤ C_s1 := by
        dsimp only [C_s1]; linarith only [hM_occ_pos]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef hS1_nn
    exact h1.trans (h2.trans h3)
  -- Grand energy decomposition `hGE`
  let G_E' := π_I.mean (fun I => Absorb.exteriorGrand .d2 R (R ^ 2 * m) Iᶜ g) +
    step1ExConst2D * Absorb.cubeWeight D J g S_φ + ξ * vol .d2 R (Finset.univ : Region .d2 L)
  have hGE_rel :
      (π_I.mean (fun I => R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) - (R ^ 2 * m) * loss_ϕ) +
        A_vol - (R ^ 2 * μ) * n_E - (R ^ 2 * m) * Absorb.weightedOccupation ψt_r g -
        C_ex * δ * S1_val ≤ G_E' := by
    have hocc_split := Outside.mean_occupation_split π_I ψ_r ψt_r
      (Absorb.psiHot_sq_add_psiTildeHot_sq q Ur) hsup g
    have hgrand_exp : π_I.mean (fun I => Absorb.exteriorGrand .d2 R (R ^ 2 * m) Iᶜ g) =
        π_I.mean (fun I => R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) +
        π_I.mean (fun I => exchangeDensity 2 * (Iᶜ.card : ℝ) / R ^ 2 * nsq g -
          singlets .d2 Iᶜ g / R ^ 2) -
        (R ^ 2 * m) * (n_E + loss_ϕ) - (R ^ 2 * m) * Absorb.weightedOccupation ψt_r g := by
      have hI_eq : ∀ I : Region .d2 L, Absorb.exteriorGrand .d2 R (R ^ 2 * m) Iᶜ g =
          R ^ 2 * Outside.kineticTouching .d2 Iᶜ g +
          (exchangeDensity 2 * (Iᶜ.card : ℝ) / R ^ 2 * nsq g - singlets .d2 Iᶜ g / R ^ 2) -
          (R ^ 2 * m) * occupation .d2 Iᶜ g := fun I => by
        change R ^ 2 * Outside.kineticTouching .d2 Iᶜ g +
          exchangeDensity 2 * (Iᶜ.card : ℝ) / R ^ 2 * nsq g - singlets .d2 Iᶜ g / R ^ 2 -
          (R ^ 2 * m) * occupation .d2 Iᶜ g = _
        ring
      simp_rw [hI_eq]
      have hlin : π_I.mean (fun I =>
          R ^ 2 * Outside.kineticTouching .d2 Iᶜ g +
          (exchangeDensity 2 * (Iᶜ.card : ℝ) / R ^ 2 * nsq g - singlets .d2 Iᶜ g / R ^ 2) -
          (R ^ 2 * m) * occupation .d2 Iᶜ g) =
          π_I.mean (fun I => R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) +
          π_I.mean (fun I => exchangeDensity 2 * (Iᶜ.card : ℝ) / R ^ 2 * nsq g - singlets .d2 Iᶜ g / R ^ 2) -
          (R ^ 2 * m) * π_I.mean (fun I => occupation .d2 Iᶜ g) := by
        unfold Law.mean
        have hterm : ∀ I : Region .d2 L,
            π_I.weight I * (R ^ 2 * Outside.kineticTouching .d2 Iᶜ g +
              (exchangeDensity 2 * (Iᶜ.card : ℝ) / R ^ 2 * nsq g - singlets .d2 Iᶜ g / R ^ 2) -
              (R ^ 2 * m) * occupation .d2 Iᶜ g) =
            π_I.weight I * (R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) +
            π_I.weight I * (exchangeDensity 2 * (Iᶜ.card : ℝ) / R ^ 2 * nsq g - singlets .d2 Iᶜ g / R ^ 2) -
            (R ^ 2 * m) * (π_I.weight I * occupation .d2 Iᶜ g) := fun I => by ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hϕ_occ : Outside.weightedOccupation (fun x => Outside.extProfile π_I x * ψ_r x) g =
          n_E + loss_ϕ := htr_split.symm
      have hψt_occ : Outside.weightedOccupation ψt_r g = Absorb.weightedOccupation ψt_r g := rfl
      rw [hlin, hocc_split, hϕ_occ, hψt_occ]
      ring
    have hslope_err : (R ^ 2 * m - R ^ 2 * μ) * n_E ≤ M_occ * δ * S1_val := by
      have h1 : (R ^ 2 * m - R ^ 2 * μ) * n_E ≤ δ' * n_E :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans hslope_diff) hn_E_nn
      have h2 : δ' * n_E ≤ δ' * (M_occ * S1_val) :=
        mul_le_mul_of_nonneg_left hn_E_le_S1 hδ'0.le
      have hδ'_le : δ' ≤ δ := by dsimp only [δ']; linarith only [hδ0]
      have h3 : δ' * (M_occ * S1_val) ≤ δ * (M_occ * S1_val) :=
        mul_le_mul_of_nonneg_right hδ'_le (mul_nonneg hM_occ_pos.le hS1_nn)
      linarith only [h1, h2, h3, show δ * (M_occ * S1_val) = M_occ * δ * S1_val by ring]
    have hstep1_S1 : A_vol - 2 * step1ExConst2D * δ * S1_val -
        step1ExConst2D * Absorb.cubeWeight D J g S_φ -
        ξ * vol .d2 R (Finset.univ : Region .d2 L) ≤
        π_I.mean (fun I => exchangeDensity 2 * (Iᶜ.card : ℝ) / R ^ 2 * nsq g -
          singlets .d2 Iᶜ g / R ^ 2) := by
      dsimp only [S1_val]
      linarith only [hstep1_mean]
    have hGE_def : G_E' = π_I.mean (fun I => Absorb.exteriorGrand .d2 R (R ^ 2 * m) Iᶜ g) +
        step1ExConst2D * Absorb.cubeWeight D J g S_φ +
        ξ * vol .d2 R (Finset.univ : Region .d2 L) := rfl
    have hCex_def : C_ex * δ * S1_val = 2 * step1ExConst2D * δ * S1_val + M_occ * δ * S1_val := by
      dsimp only [C_ex]; ring
    linarith only [hgrand_exp, hstep1_S1, hslope_err, hGE_def, hCex_def]
  have hsumA_nn : 0 ≤ (1 / 441 : ℝ) * ∑ Q ∈ A_ex, D_pos_phys p₁ l₁ q W R g Q :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun Q _ => D_pos_phys_nonneg p₁ l₁ q W R g Q)
  have hstep3_weak :
      (1 - 2 * (3 * δ')) * H + (1 / 2 : ℝ) * D_phi - C_s1 * δ * S1_val - C_s2 * S2_val ≤
      (1 + 3 * δ') * K_phi := by
    have h1 : (2 * M_occ) * δ * S1_val ≤ C_s1 * δ * S1_val := by
      have hcoef : 2 * M_occ ≤ C_s1 := by
        dsimp only [C_s1]; have hκ := Sec1.kappaConst_pos .d2; nlinarith only [hκ, hM_occ_pos]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hδ0.le) hS1_nn
    have h2 : C_qbar_S2 * S2_val ≤ C_s2 * S2_val := by
      have hcoef : C_qbar_S2 ≤ C_s2 := by
        dsimp only [C_s2, C_kin_S2]; linarith only [hM_occ_pos]
      exact mul_le_mul_of_nonneg_right hcoef hS2_nn
    linarith only [hstep3_comb, h1, h2]
  have hstep4_weak :
      (1 / 441 : ℝ) * ∑ Q ∈ A_ex, D_pos_phys p₁ l₁ q W R g Q - (3 * δ') * K_phi -
        C_s1 * δ * S1_val - C_red3_2D * S3_val ≤ D_phi := by
    have h1 : (2 * M_occ) * δ * S1_val ≤ C_s1 * δ * S1_val := by
      have hcoef : 2 * M_occ ≤ C_s1 := by
        dsimp only [C_s1]; have hκ := Sec1.kappaConst_pos .d2; nlinarith only [hκ, hM_occ_pos]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hδ0.le) hS1_nn
    linarith only [hstep4_gain, h1]
  have hcut_k_weak :
      (1 - 3 * δ') * K_phi + K_tilde - C_s2 * S2_val ≤
      π_I.mean (fun I => R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) - (R ^ 2 * m) * loss_ϕ := by
    have h1 : C_kin_S2 * S2_val ≤ C_s2 * S2_val := by
      have hcoef : C_kin_S2 ≤ C_s2 := by
        dsimp only [C_s2, C_qbar_S2]; linarith only [hM_occ_pos]
      exact mul_le_mul_of_nonneg_right hcoef hS2_nn
    linarith only [h2_kin, h1]
  have hasm := Reduction2D.prop_7_2_reduction2_assembly
    (α := W.α) (δ := δ) (δ' := 3 * δ') (C_cut := 2) (c_cls := 1 / 441)
    (C₃ := C_red3_2D) (C_ex := C_ex) (C_s1 := C_s1) (C_s2 := C_s2)
    (κ_R := R ^ 2 * μ) (m := R ^ 2 * m)
    (kE := π_I.mean (fun I => R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) - (R ^ 2 * m) * loss_ϕ)
    (K_phi := K_phi) (K_tilde := K_tilde) (H := H) (q_E := q_E) (D_phi := D_phi)
    (sum_A := ∑ Q ∈ A_ex, D_pos_phys p₁ l₁ q W R g Q)
    (n_tilde := Absorb.weightedOccupation ψt_r g) (n_E := n_E) (A_vol := A_vol)
    (G_E := G_E') (S1 := S1_val) (S2 := S2_val) (S3 := S3_val)
    hα_lo hδ0 hδ_half (by positivity) (by dsimp only [δ']; linarith)
    (by norm_num) (by dsimp only [δ']; linarith)
    hK_phi_nn hq_nn hHq hH_nn hA_nn hS1_nn hS2_nn hS3_nn hsumA_nn hCs1_nn hCs2_nn hC3_nn
    hcut_k_weak hstep3_weak hstep4_weak hGE_rel hkn
  -- Match constants `(C_ex + 3 * C_s1) ≤ C_red1_2D`, `2 * C_s2 + step1ExConst2D ≤ C_red2_2D`, `(1/441)/4 = c_D_2D`
  have hC1_le : C_ex + 3 * C_s1 ≤ C_red1_2D := by
    dsimp only [C_ex, C_s1, C_red1_2D, M_occ]
    have hρ := Sec1.rhoStarConst_pos .d2
    have hκ := Sec1.kappaConst_pos .d2
    have hst := step1ExConst2D_pos
    nlinarith only [hρ, hκ, hst]
  have hC2_le : 2 * C_s2 * S2_val + step1ExConst2D * Absorb.cubeWeight D J g S_φ ≤
      C_red2_2D * Absorb.cubeWeight D J g S_φ + C_red2_2D * Absorb.cubeWeight D J g S_ψ := by
    have hun := Exterior.weight_union D hJ g S_φ S_ψ
    have hSφ_nn := Absorb.cubeWeight_nonneg D hJ g S_φ
    have hSψ_nn := Absorb.cubeWeight_nonneg D hJ g S_ψ
    have h2Cs2 : 2 * C_s2 = 2 * ((1800 / 2 + 2 * 1800 ^ 2 + 4 * 4 ^ 2 + 901) * (4 * rhoStarConst .d2)) := by
      dsimp only [C_s2, C_kin_S2, C_qbar_S2, M_occ]; ring
    dsimp only [S2_val, S₂, C_red2_2D]
    have hst := step1ExConst2D_pos.le
    nlinarith only [hun, h2Cs2, hSφ_nn, hSψ_nn, hCs2_nn, hst]
  have hcD_eq : (1 / 441 : ℝ) / 4 = c_D_2D := by norm_num [c_D_2D]
  have hS1_dom : (C_ex + 3 * C_s1) * δ * S1_val ≤ C_red1_2D * δ * S1_val :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1_le hδ0.le) hS1_nn
  rw [hX_eq]
  rw [hcD_eq] at hasm
  dsimp only [G_E', S1_val, S3_val, K_tilde, A_ex, ψt_r] at hasm hS1_dom ⊢
  linarith only [hasm, hS1_dom, hC2_le]

end FiniteReduction2D

/-! ### Part 4: Main asymptotic theorem `Theorem_3_1_Physical α → Reduction2DEstimate2D α c₀` -/

section AsymptoticReduction2D

private lemma alphaMax2D_lt_alpha2 : alphaMax2D < 1 / (Real.pi - 1) := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 3.1416 := Real.pi_lt_d4
  rw [lt_div_iff₀ (by linarith)]
  unfold alphaMax2D HubbardPlane.alpha2
  linarith

private lemma eventually_rpow_bounds_smallCell :
    ∀ᶠ R : ℝ in atTop,
      R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ (smallCellSide2D R : ℝ) ∧
      (smallCellSide2D R : ℝ) ≤ R ^ (1 - (1 : ℝ) / 10) := by
  have hR_large : ∀ᶠ R : ℝ in atTop, (2 : ℝ) ≤ R ^ ((9 : ℝ) / 20) ∧
      (2 : ℝ) ≤ R ^ ((9 : ℝ) / 20) := by
    have ht : Tendsto (fun R : ℝ => R ^ ((9 : ℝ) / 20)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    filter_upwards [ht.eventually_ge_atTop 2] with R hR
    exact ⟨hR, hR⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hR_large] with R hR1 ⟨h2, _⟩
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  rw [smallCellSide2D_eq_ceil_rpow hR0]
  constructor
  · exact (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)).trans (Nat.le_ceil _)
  · have hceil : (⌈R ^ ((9 : ℝ) / 20)⌉₊ : ℝ) ≤ R ^ ((9 : ℝ) / 20) + 1 :=
      (Nat.ceil_lt_add_one (Real.rpow_nonneg hR0 _)).le
    have h2le : R ^ ((9 : ℝ) / 20) + 1 ≤ 2 * R ^ ((9 : ℝ) / 20) := by linarith
    have hmul : 2 * R ^ ((9 : ℝ) / 20) ≤ R ^ ((9 : ℝ) / 20) * R ^ ((9 : ℝ) / 20) :=
      mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hR0 _)
    rw [← Real.rpow_add (zero_lt_one.trans_le hR1)] at hmul
    exact hceil.trans (h2le.trans (hmul.trans (by
      have : (9 : ℝ) / 20 + 9 / 20 = 1 - 1 / 10 := by norm_num
      rw [this])))

private lemma eventually_rpow_bounds_largeCell {c₀ w : ℝ} (hc₀ : 0 < c₀) (hw : 0 < w) :
    ∀ᶠ R : ℝ in atTop,
      R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ (largeCellSide2D R c₀ w : ℝ) ∧
      (largeCellSide2D R c₀ w : ℝ) ≤ R ^ (1 - (1 : ℝ) / 10) := by
  have ht1 : Tendsto (fun R : ℝ => R ^ ((1 : ℝ) / 15)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have ht2 : Tendsto (fun R : ℝ => R ^ ((2 : ℝ) / 5)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  let K : ℝ := 20 * (Real.sqrt (w / c₀) + 1)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    ht1.eventually_ge_atTop (1 / (20 * Real.sqrt (w / c₀))),
    ht2.eventually_ge_atTop K] with R hR1 hlo hhi
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hsqrt_eq : Real.sqrt (w * R / c₀) = Real.sqrt (w / c₀) * R ^ ((1 : ℝ) / 2) := by
    rw [show w * R / c₀ = (w / c₀) * R by ring, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow R]
  have hwc_pos : 0 < Real.sqrt (w / c₀) := Real.sqrt_pos.mpr (by positivity)
  unfold largeCellSide2D
  push_cast
  constructor
  · have h1 : 20 * Real.sqrt (w / c₀) * R ^ ((1 : ℝ) / 2) ≤
        20 * (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) := by
      rw [mul_assoc, ← hsqrt_eq]
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
    have h2 : 1 ≤ 20 * Real.sqrt (w / c₀) * R ^ ((1 : ℝ) / 15) := by
      have hm := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 20 * Real.sqrt (w / c₀))
      rwa [mul_div_cancel₀ _ (by positivity)] at hm
    have h3 : R ^ ((1 : ℝ) / 3 + 1 / 10) ≤
        (20 * Real.sqrt (w / c₀) * R ^ ((1 : ℝ) / 15)) * R ^ ((1 : ℝ) / 3 + 1 / 10) :=
      le_mul_of_one_le_left (Real.rpow_nonneg hR0.le _) h2
    have h4 : R ^ ((1 : ℝ) / 15) * R ^ ((1 : ℝ) / 3 + 1 / 10) = R ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hR0]; congr 1; norm_num
    linarith [h1, h3, show (20 * Real.sqrt (w / c₀) * R ^ ((1 : ℝ) / 15)) * R ^ ((1 : ℝ) / 3 + 1 / 10) =
      20 * Real.sqrt (w / c₀) * R ^ ((1 : ℝ) / 2) by rw [mul_assoc, h4]]
  · have hceil : (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) ≤ Real.sqrt (w * R / c₀) + 1 :=
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
    have h1 : 1 ≤ R ^ ((1 : ℝ) / 2) := Real.one_le_rpow hR1 (by norm_num)
    have h2 : 20 * (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) ≤ K * R ^ ((1 : ℝ) / 2) := by
      dsimp only [K]
      nlinarith [hceil, hsqrt_eq, h1, hwc_pos]
    have h3 : K * R ^ ((1 : ℝ) / 2) ≤ R ^ ((2 : ℝ) / 5) * R ^ ((1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hhi (Real.rpow_nonneg hR0.le _)
    rw [← Real.rpow_add hR0] at h3
    exact h2.trans (h3.trans (by
      have : (2 : ℝ) / 5 + 1 / 2 = 1 - 1 / 10 := by norm_num
      rw [this]))

private lemma tendsto_inv_smallCell :
    Tendsto (fun R : ℝ => 1 / (smallCellSide2D R : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun R : ℝ => R ^ ((9 : ℝ) / 20)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have h1 : Tendsto (fun R : ℝ => (smallCellSide2D R : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ht
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [smallCellSide2D_eq_ceil_rpow hR]
    exact Nat.le_ceil _
  simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1

private lemma tendsto_inv_largeCell {c₀ w : ℝ} (hc₀ : 0 < c₀) (hw : 0 < w) :
    Tendsto (fun R : ℝ => 1 / (largeCellSide2D R c₀ w : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun R : ℝ => Real.sqrt (w * R / c₀)) atTop atTop := by
    have hlin : Tendsto (fun R : ℝ => (w / c₀) * R) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_id
    have heq : (fun R : ℝ => Real.sqrt (w * R / c₀)) = fun R => Real.sqrt ((w / c₀) * R) :=
      funext fun R => by congr 1; ring
    rw [heq]
    exact Filter.tendsto_atTop.mpr fun B => by
      filter_upwards [hlin.eventually_ge_atTop ((max B 0) ^ 2)] with R hR
      have h1 : max B 0 ≤ Real.sqrt ((w / c₀) * R) :=
        Real.le_sqrt_of_sq_le hR
      exact (le_max_left B 0).trans h1
  have h1 : Tendsto (fun R : ℝ => (largeCellSide2D R c₀ w : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ht
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
    unfold largeCellSide2D; push_cast
    have hc : Real.sqrt (w * R / c₀) ≤ (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) := Nat.le_ceil _
    linarith [Real.sqrt_nonneg (w * R / c₀)]
  simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1

private lemma tendsto_smallCell_div_R :
    Tendsto (fun R : ℝ => (smallCellSide2D R : ℝ) / R) atTop (𝓝 0) := by
  have h0 : Tendsto (fun R : ℝ => 2 * R ^ (-((11 : ℝ) / 20))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 11 / 20)).const_mul 2
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
    have hR0 : 0 < R := zero_lt_one.trans_le hR1
    rw [smallCellSide2D_eq_ceil_rpow hR0.le]
    have hc : (⌈R ^ ((9 : ℝ) / 20)⌉₊ : ℝ) ≤ 2 * R ^ ((9 : ℝ) / 20) := by
      have h1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hR0.le ((9 : ℝ) / 20))).le
      have h2 : 1 ≤ R ^ ((9 : ℝ) / 20) := Real.one_le_rpow hR1 (by norm_num)
      linarith
    have hdiv : R ^ ((9 : ℝ) / 20) / R = R ^ (-((11 : ℝ) / 20)) := by
      conv_lhs => arg 2; rw [← Real.rpow_one R]
      rw [← Real.rpow_sub hR0]; congr 1; norm_num
    calc (⌈R ^ ((9 : ℝ) / 20)⌉₊ : ℝ) / R
        ≤ (2 * R ^ ((9 : ℝ) / 20)) / R := div_le_div_of_nonneg_right hc hR0.le
      _ = 2 * R ^ (-((11 : ℝ) / 20)) := by rw [mul_div_assoc, hdiv]

private lemma tendsto_largeCell_div_R {c₀ w : ℝ} (hc₀ : 0 < c₀) (hw : 0 < w) :
    Tendsto (fun R : ℝ => (largeCellSide2D R c₀ w : ℝ) / R) atTop (𝓝 0) := by
  let K : ℝ := 20 * (Real.sqrt (w / c₀) + 1)
  have h0 : Tendsto (fun R : ℝ => K * R ^ (-((1 : ℝ) / 2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
    have hR0 : 0 < R := zero_lt_one.trans_le hR1
    unfold largeCellSide2D; push_cast
    have hsqrt_eq : Real.sqrt (w * R / c₀) = Real.sqrt (w / c₀) * R ^ ((1 : ℝ) / 2) := by
      rw [show w * R / c₀ = (w / c₀) * R by ring, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow R]
    have hc : 20 * (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) ≤ K * R ^ ((1 : ℝ) / 2) := by
      have h1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (w * R / c₀))).le
      have h2 : 1 ≤ R ^ ((1 : ℝ) / 2) := Real.one_le_rpow hR1 (by norm_num)
      dsimp only [K]; nlinarith [h1, hsqrt_eq, h2, Real.sqrt_nonneg (w / c₀)]
    have hdiv : R ^ ((1 : ℝ) / 2) / R = R ^ (-((1 : ℝ) / 2)) := by
      conv_lhs => arg 2; rw [← Real.rpow_one R]
      rw [← Real.rpow_sub hR0]; congr 1; norm_num
    calc 20 * (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) / R
        ≤ (K * R ^ ((1 : ℝ) / 2)) / R := div_le_div_of_nonneg_right hc hR0.le
      _ = K * R ^ (-((1 : ℝ) / 2)) := by rw [mul_div_assoc, hdiv]

private lemma tendsto_cell_div_slow_sq {n : ℕ} {s₀ : ℝ → ℕ}
    (hslow : Balanced.SlowScale n s₀) {c₀ w : ℝ} (hc₀ : 0 < c₀) (hw : 0 < w) :
    Tendsto (fun R : ℝ => ((smallCellSide2D R : ℝ) / (s₀ R : ℝ)) ^ 2 +
      ((largeCellSide2D R c₀ w : ℝ) / (s₀ R : ℝ)) ^ 2) atTop (𝓝 0) := by
  let K : ℝ := 20 * (Real.sqrt (w / c₀) + 1)
  have h0 : Tendsto (fun R : ℝ => (4 + K ^ 2) * R ^ (-((9 : ℝ) / 10))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 10)).const_mul (4 + K ^ 2)
  refine squeeze_zero' ?_ ?_ h0
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ), Exterior.slow_window hslow] with R hR1 ⟨hs_lo, _⟩
    have hR0 : 0 < R := zero_lt_one.trans_le hR1
    have hroot : Exterior.root R ^ 19 = R ^ ((19 : ℝ) / 20) := by
      unfold Exterior.root
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; congr 1; norm_num
    rw [hroot] at hs_lo
    have hs_pos : 0 < (s₀ R : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hR0 _) hs_lo
    have hsm : ((smallCellSide2D R : ℝ) / (s₀ R : ℝ)) ^ 2 ≤ 4 * R ^ (-((9 : ℝ) / 10)) := by
      rw [smallCellSide2D_eq_ceil_rpow hR0.le]
      have hc : (⌈R ^ ((9 : ℝ) / 20)⌉₊ : ℝ) ≤ 2 * R ^ ((9 : ℝ) / 20) := by
        have h1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hR0.le ((9 : ℝ) / 20))).le
        have h2 : 1 ≤ R ^ ((9 : ℝ) / 20) := Real.one_le_rpow hR1 (by norm_num)
        linarith
      have hq : (⌈R ^ ((9 : ℝ) / 20)⌉₊ : ℝ) / (s₀ R : ℝ) ≤
          (2 * R ^ ((9 : ℝ) / 20)) / R ^ ((19 : ℝ) / 20) :=
        div_le_div₀ (by positivity) hc (Real.rpow_pos_of_pos hR0 _) hs_lo
      have hsq := pow_le_pow_left₀ (by positivity) hq 2
      refine hsq.trans ?_
      rw [mul_div_assoc, mul_pow, ← Real.rpow_sub hR0, ← Real.rpow_mul_natCast hR0.le]
      have hle : R ^ (((9 : ℝ) / 20 - 19 / 20) * (2 : ℕ)) ≤ R ^ (-((9 : ℝ) / 10)) :=
        Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
      linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
    have hlg : ((largeCellSide2D R c₀ w : ℝ) / (s₀ R : ℝ)) ^ 2 ≤ K ^ 2 * R ^ (-((9 : ℝ) / 10)) := by
      unfold largeCellSide2D; push_cast
      have hsqrt_eq : Real.sqrt (w * R / c₀) = Real.sqrt (w / c₀) * R ^ ((1 : ℝ) / 2) := by
        rw [show w * R / c₀ = (w / c₀) * R by ring, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow R]
      have hc : 20 * (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) ≤ K * R ^ ((1 : ℝ) / 2) := by
        have h1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (w * R / c₀))).le
        have h2 : 1 ≤ R ^ ((1 : ℝ) / 2) := Real.one_le_rpow hR1 (by norm_num)
        dsimp only [K]; nlinarith [h1, hsqrt_eq, h2, Real.sqrt_nonneg (w / c₀)]
      have hq : 20 * (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) / (s₀ R : ℝ) ≤
          (K * R ^ ((1 : ℝ) / 2)) / R ^ ((19 : ℝ) / 20) :=
        div_le_div₀ (by positivity) hc (Real.rpow_pos_of_pos hR0 _) hs_lo
      have hsq := pow_le_pow_left₀ (by positivity) hq 2
      refine hsq.trans (le_of_eq ?_)
      rw [mul_div_assoc, mul_pow, ← Real.rpow_sub hR0, ← Real.rpow_mul_natCast hR0.le]
      congr 2; norm_num
    linarith

set_option maxHeartbeats 1200000 in
/-- **The reduction from Theorem 3.1**: `Statements2D.Reduction2DEstimate2D α c₀` follows from the
hypothesis `Statements2D.Theorem_3_1_Coeff α a₃₁` with any `a₃₁ > 0`, for `0 < c₀ ≤ 1 / 100` and
`alphaMin2D ≤ α < alphaMax2D`. Theorem 3.1 itself is not proved in this repository. -/
theorem reduction2DEstimate2D_of_theorem_3_1_coeff {α a₃₁ c₀ : ℝ}
    (hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1 / 100) (hα : alphaMin2D ≤ α) (hα_lt : α < alphaMax2D)
    (ha₃₁ : 0 < a₃₁) (h31 : Theorem_3_1_Coeff α a₃₁) :
    Reduction2DEstimate2D α c₀ := by
  have hα_le1 : α ≤ 1 := by
    have : α < 0.875 / 1.875 := by simpa [alphaMax2D, HubbardPlane.alpha2] using hα_lt
    linarith
  obtain ⟨C31, hC31, h31_all⟩ := h31
  refine ⟨C_red1_2D, C_red2_2D, C_red3_2D, c_D_2D,
    by dsimp only [C_red1_2D]; have := step1ExConst2D_pos; have := Sec1.rhoStarConst_pos .d2; have := Sec1.kappaConst_pos .d2; nlinarith,
    by dsimp only [C_red2_2D]; have := step1ExConst2D_pos; have := Sec1.rhoStarConst_pos .d2; nlinarith,
    by dsimp only [C_red3_2D]; have := Sec1.rhoStarConst_pos .d2; nlinarith,
    by norm_num [c_D_2D], ?_⟩
  intro C₂ _hC₂ b hb hb8 w hw η _hη M hM S _hS δ hδ0 hδ_half
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  let δ' : ℝ := δ / 100
  have hδ'0 : 0 < δ' := by dsimp only [δ']; positivity
  let δ₃₁ : ℝ := min (δ' / max C31 1) (1 / 4)
  have hδ₃₁_pos : 0 < δ₃₁ := lt_min (div_pos hδ'0 (lt_max_of_lt_left hC31)) (by norm_num)
  have hδ₃₁_le : δ₃₁ ≤ 1 / 4 := min_le_right _ _
  have hC31_δ : C31 * δ₃₁ ≤ δ' := by
    have h1 : δ₃₁ ≤ δ' / max C31 1 := min_le_left _ _
    have hmax_pos : 0 < max C31 1 := lt_max_of_lt_left hC31
    calc C31 * δ₃₁ ≤ max C31 1 * δ₃₁ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ₃₁_pos.le
      _ ≤ max C31 1 * (δ' / max C31 1) := mul_le_mul_of_nonneg_left h1 hmax_pos.le
      _ = δ' := mul_div_cancel₀ _ hmax_pos.ne'
  obtain ⟨b₀, _, h31_b⟩ := h31_all (1 / 10) (by norm_num) 1810 (by norm_num) δ₃₁ hδ₃₁_pos hδ₃₁_le
  have h31_ev := h31_b b₀ le_rfl
  let n_red : ℕ := max 1 (max ⌈1 / δ ^ 3⌉₊ ⌈1 / δ₃₁ ^ 3⌉₊)
  have hn1 : 1 ≤ n_red := le_max_left _ _
  have hn_δ : 1 ≤ δ ^ 3 * (n_red : ℝ) := by
    have h1 : 1 / δ ^ 3 ≤ (n_red : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
    have := mul_le_mul_of_nonneg_left h1 (pow_pos hδ0 3).le
    rwa [mul_one_div_cancel (pow_pos hδ0 3).ne'] at this
  have hn_δ₃₁ : 1 ≤ δ₃₁ ^ 3 * (n_red : ℝ) := by
    have h1 : 1 / δ₃₁ ^ 3 ≤ (n_red : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
    have := mul_le_mul_of_nonneg_left h1 (pow_pos hδ₃₁_pos 3).le
    rwa [mul_one_div_cancel (pow_pos hδ₃₁_pos 3).ne'] at this
  refine ⟨n_red, δ, hn1, hn_δ, hδ0, le_rfl, ?_⟩
  intro n hn τ hτ0 hτ_le s₀ hs₀
  have hn1' : 1 ≤ n := hn1.trans hn
  have hn_δ₃₁' : 1 ≤ δ₃₁ ^ 3 * (n : ℝ) :=
    hn_δ₃₁.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (pow_pos hδ₃₁_pos 3).le)
  have hs_ge1 : ∀ᶠ R : ℝ in atTop, 1 ≤ s₀ R := hs₀.grows.eventually_ge_atTop 1
  have hμ_lim : Tendsto (fun R => R ^ 2 * Balanced.balancedMu .d2 R n (s₀ R)) atTop (𝓝 (kappaConst .d2)) :=
    Balanced.tendsto_balancedMu_rescaled .d2 hn1' tendsto_id hs_ge1 hs₀.sublinear
  have hslope_ev := Exterior.matching_slope .d2 hb hb8 hδ'0 (by dsimp only [δ']; linarith) hμ_lim
  have hstop_small : ∀ᶠ R : ℝ in atTop,
      ((2 ^ n * s₀ R : ℕ) : ℝ) / R ≤ min 1 (1 / (728 ^ 3 / δ' ^ 2 + 728)) :=
    hs₀.sublinear.eventually (ge_mem_nhds (lt_min zero_lt_one (by positivity)))
  have hinv_small : ∀ᶠ R : ℝ in atTop,
      1 / (smallCellSide2D R : ℝ) + (smallCellSide2D R : ℝ) / R +
      1 / (largeCellSide2D R c₀ w : ℝ) + (largeCellSide2D R c₀ w : ℝ) / R ≤
      min δ (1 / (10 * max S 1)) := by
    have ht : Tendsto (fun R : ℝ =>
        1 / (smallCellSide2D R : ℝ) + (smallCellSide2D R : ℝ) / R +
        1 / (largeCellSide2D R c₀ w : ℝ) + (largeCellSide2D R c₀ w : ℝ) / R) atTop (𝓝 0) := by
      have := ((tendsto_inv_smallCell.add tendsto_smallCell_div_R).add
        (tendsto_inv_largeCell hc₀ hw0)).add (tendsto_largeCell_div_R hc₀ hw0)
      simpa using this
    exact ht.eventually (ge_mem_nhds (lt_min hδ0 (by positivity)))
  have htrunc_ev : ∀ᶠ R : ℝ in atTop,
      8 * (1 + 1 / δ') * (partLossConst / τ ^ 2) *
        (((smallCellSide2D R : ℝ) / (s₀ R : ℝ)) ^ 2 +
         ((largeCellSide2D R c₀ w : ℝ) / (s₀ R : ℝ)) ^ 2) ≤ δ' := by
    have ht := (tendsto_cell_div_slow_sq hs₀.slow hc₀ hw0).const_mul
      (8 * (1 + 1 / δ') * (partLossConst / τ ^ 2))
    rw [mul_zero] at ht
    exact ht.eventually (ge_mem_nhds hδ'0)
  have hchem_ev : ∀ᶠ R : ℝ in atTop,
      (kappaConst .d2 + 2) * (partLossConst / τ ^ 2) *
        (((smallCellSide2D R : ℝ) / R) ^ 2 + ((largeCellSide2D R c₀ w : ℝ) / R) ^ 2) ≤ δ' := by
    have hsq1 : Tendsto (fun R : ℝ => ((smallCellSide2D R : ℝ) / R) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_smallCell_div_R.pow 2
    have hsq2 : Tendsto (fun R : ℝ => ((largeCellSide2D R c₀ w : ℝ) / R) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_largeCell_div_R hc₀ hw0).pow 2
    have ht := (hsq1.add hsq2).const_mul ((kappaConst .d2 + 2) * (partLossConst / τ ^ 2))
    rw [add_zero, mul_zero] at ht
    exact ht.eventually (ge_mem_nhds hδ'0)
  filter_upwards [h31_ev, eventually_ge_atTop (1 : ℝ), hs_ge1, hs₀.lower_upper,
    eventually_rpow_bounds_smallCell, eventually_rpow_bounds_largeCell hc₀ hw0,
    hslope_ev, hstop_small, hinv_small, htrunc_ev, hchem_ev]
    with R h31R hR1 hsR1 ⟨hs_lo, hs_hi⟩ ⟨hsm_lo, hsm_hi⟩ ⟨hlg_lo, hlg_hi⟩
      ⟨hμ_bd, hslope⟩ hstopR hinvR htruncR hchemR
  intro l l₁ J m hJ hRJ hsup q hq hqIcc hgeo W hWn hWs hWα hWδ ξ hξ
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hR_le_q : R ≤ (q : ℝ) := by
    have := (le_div_iff₀ hR0).mp hqIcc.1
    nlinarith
  have hWstop_q : W.stop ≤ q := by
    unfold Window.stop; rw [hWn, hWs]
    have h1 : ((2 ^ n * s₀ R : ℕ) : ℝ) ≤ R := by
      have hdiv := (div_le_iff₀ hR0).mp (hstopR.trans (min_le_left _ _))
      simpa using hdiv
    exact_mod_cast (h1.trans hR_le_q)
  have hsec8_stop : (728 ^ 3 / (δ / 100) ^ 2 + 728) * ((W.stop : ℝ) / (q : ℝ)) ≤ 1 := by
    have h1 : ((W.stop : ℝ) / (q : ℝ)) ≤ ((2 ^ n * s₀ R : ℕ) : ℝ) / R := by
      unfold Window.stop; rw [hWn, hWs]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hR0 hR_le_q
    have h2 : ((2 ^ n * s₀ R : ℕ) : ℝ) / R ≤ 1 / (728 ^ 3 / δ' ^ 2 + 728) :=
      hstopR.trans (min_le_right _ _)
    have hm := mul_le_mul_of_nonneg_left (h1.trans h2) (show 0 ≤ 728 ^ 3 / δ' ^ 2 + 728 by positivity)
    rwa [mul_one_div_cancel (by positivity)] at hm
  have hstep1_small : 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ) ≤ δ := by
    have h1 : (l : ℝ) / (q : ℝ) ≤ (l : ℝ) / R := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hR0 hR_le_q
    have h2 : (l₁ : ℝ) / (q : ℝ) ≤ (l₁ : ℝ) / R := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hR0 hR_le_q
    have hsum : 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ) ≤
        1 / (l : ℝ) + (l : ℝ) / R + 1 / (l₁ : ℝ) + (l₁ : ℝ) / R := by linarith
    exact hsum.trans (hinvR.trans (min_le_left _ _))
  have hstep1_surf : 10 * (((l : ℝ) + (l₁ : ℝ)) / R) * ((q : ℝ) / R) ≤ 1 := by
    have h1 : ((l : ℝ) + (l₁ : ℝ)) / R ≤ 1 / (10 * max S 1) := by
      have hpos1 : 0 ≤ 1 / (l : ℝ) := by positivity
      have hpos2 : 0 ≤ 1 / (l₁ : ℝ) := by positivity
      have := hinvR.trans (min_le_right _ _)
      linarith [show ((l : ℝ) + (l₁ : ℝ)) / R = (l : ℝ) / R + (l₁ : ℝ) / R by ring]
    have h2 : (q : ℝ) / R ≤ max S 1 := hqIcc.2.trans (le_max_left _ _)
    have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hm10 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 10)
    have hcancel : 10 * (1 / (10 * max S 1) * max S 1) = 1 := by
      have hne : max S 1 ≠ 0 := (lt_max_of_lt_right zero_lt_one).ne'
      field_simp [hne]
    linarith [hm10, hcancel]
  filter_upwards [eventually_ge_atTop (max (max 3 (max (14 * q) (2 ^ (n + 3) * s₀ R)))
      (max (max (100 * l + 7) (100 * l₁ + 7)) ⌈8 / ξ⌉₊))] with L hLbig
  intro _ hEven D K _ _ p p₁ _ _ hp hp₁ u g hg hunit X μ_let _ hexact r hr hrM
  have hL3 : 3 ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hLbig)
  have hL14q : 14 * q ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hLbig)
  have hL_eq31_sz : 2 ^ (n + 3) * s₀ R ≤ L :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hLbig)
  have hL_sm : 100 * l + 6 < L := by
    have : 100 * l + 7 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hLbig)
    omega
  have hL_lg : 100 * l₁ + 6 < L := by
    have : 100 * l₁ + 7 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hLbig)
    omega
  have hvol_xi : 8 / (L : ℝ) ≤ ξ := by
    have hL_ge : 8 / ξ ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hLbig)))
    have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    rw [div_le_iff₀ hL0]
    have := (div_le_iff₀ hξ).mp hL_ge
    linarith
  have heq31L : Eq31Pointwise (1 / 10) R n (s₀ R) L :=
    ⟨hn1', hsR1, hs_lo, hs_hi, hL_eq31_sz⟩
  have h31_apply : ∀ (p' l' : ℕ) [NeZero p'], 1 ≤ l' →
      R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ (l' : ℝ) → (l' : ℝ) ≤ R ^ (1 - (1 : ℝ) / 10) →
      CellParams L p' l' →
      ∀ (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1),
        (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ 1810 / (q : ℝ)) →
        let s₁ := (q : ℝ) / R;
        let suppChi : Region .d2 L := Finset.univ.filter fun x => χ x ≠ 0;
        -(δ / 100) * (Absorb.weightedKinetic .d2 R χ g + Absorb.weightedOccupation χ g +
          s₁⁻¹ ^ 2 * occupation .d2 (thicken .d2 R suppChi) g) ≤
          D_chi p' l' W R χ hχ g := by
    intro p' l' _ hl'1 hl'_lo hl'_hi hp' χ hχ hlip
    let T_val : ℝ := Absorb.weightedKinetic .d2 R χ g + Absorb.weightedOccupation χ g +
        ((q : ℝ) / R)⁻¹ ^ 2 * occupation .d2 (thicken .d2 R (Finset.univ.filter fun x => χ x ≠ 0)) g
    have hbound : a₃₁ * R ^ 2 * partRemainderXMean2D p' l' b₀ χ g -
        C31 * δ₃₁ * T_val ≤ D_chi p' l' W R χ hχ g :=
      h31R n (s₀ R) l' q hn_δ₃₁' hl'1 (by omega) hl'_lo hl'_hi hR_le_q
        W hWn hWs hWα hWδ L hEven heq31L p' hp' χ hχ hlip g
    have hrem_nn : 0 ≤ a₃₁ * R ^ 2 * partRemainderXMean2D p' l' b₀ χ g :=
      mul_nonneg (mul_nonneg ha₃₁.le (sq_nonneg R)) (partRemainderXMean2D_nonneg p' l' b₀ χ g)
    have hterm_nn : 0 ≤ T_val := by
      refine add_nonneg (add_nonneg (Outside.weightedKinetic_nonneg R χ g)
        (Absorb.weightedOccupation_nonneg χ g)) (mul_nonneg (sq_nonneg _) ?_)
      unfold occupation; exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hC_dom : C31 * δ₃₁ * T_val ≤ (δ / 100) * T_val :=
      mul_le_mul_of_nonneg_right hC31_δ hterm_nn
    change -(δ / 100) * T_val ≤ D_chi p' l' W R χ hχ g
    linarith only [hbound, hrem_nn, hC_dom]
  exact prop_7_2_finite_2d hEven hL3 hq D hp hp₁ W
    (hWα ▸ hα) (hWα ▸ hα_le1) hJ hRJ (by linarith) hw0 hδ0 hδ_half hτ0 hτ_le hξ
    hM hr hrM hR_le_q hgeo.fine_small (by have := hgeo.fine_large; omega) hgeo.surface
    hWstop_q hL14q hL_sm hL_lg (hslope hJ hRJ hsup) hμ_bd hstep1_small hstep1_surf
    hsec8_stop (by rwa [hWs]) hchemR hvol_xi hg hunit X hexact
    (h31_apply p l hgeo.pos_small hsm_lo hsm_hi hp)
    (h31_apply p₁ l₁ hgeo.pos_large hlg_lo hlg_hi hp₁)

/-- The reduction from `Statements2D.Theorem_3_1_Physical α`, the case
`a₃₁ = 1 / (π - 1) - α`. -/
theorem reduction2DEstimate2D_of_theorem_3_1 {α c₀ : ℝ}
    (hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1 / 100) (hα : alphaMin2D ≤ α) (hα_lt : α < alphaMax2D)
    (h31 : Theorem_3_1_Physical α) :
    Reduction2DEstimate2D α c₀ :=
  reduction2DEstimate2D_of_theorem_3_1_coeff hc₀ _hc₀1 hα hα_lt
    (sub_pos.mpr (hα_lt.trans alphaMax2D_lt_alpha2)) (theorem_3_1_coeff_of_physical h31)

end AsymptoticReduction2D

end SquareTJ.ReductionLaw2D
