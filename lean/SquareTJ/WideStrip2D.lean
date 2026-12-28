-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideStripPoint2D
import Mathlib

/-!
# 2D wide-window near-surface strip bound by `crudeQ2D` (`SquareTJ.WideStrip2D`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.WideStrip2D

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.Whitney WeakExchange.Reading
open WeakExchange.CellSurface WeakExchange.Wall WeakExchange.Crude
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.WideJoin2D SquareTJ.WideCells2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (holeVec mkConf holes_mkConf holeVec_eq holeVec_dummy)
open HubbardDoping.Body (allMeasure ampl cellSites)
open HubbardDoping.Spin (Cfg Label dirMeasure labelMeasure cellVec prodVec flipVec
  spinProj totSq spinA siteOp spinProj_facts dirVec dirVec_unit measurable_dirVec sqn ip)
open HubbardTexture (sq2)
open scoped BigOperators Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesWideStrip2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L]

/-! ### Part 5: `wide_strip_le_crudeQ2D` and `q`-cube decomposition of `crudeQ2D` -/

section WideStripBound

private lemma extCellSpinor_measurable {p l : ℕ} [NeZero p]
    (P : PartDraw .d2 L p l) (I : Region .d2 L) (x : Sites .d2 L) :
    Measurable fun ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) => extCellSpinor P I ω x := by
  by_cases hx : partCellOf P x ∈ partExtCells P I
  · simp only [extCellSpinor, dite_eq_left hx]
    exact measurable_dirVec.comp (measurable_fst.comp (measurable_pi_apply _))
  · simp only [extCellSpinor, dite_eq_right hx]
    exact measurable_const

private lemma partExtHoleAmp_measurable {p l : ℕ} [NeZero p]
    (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L)
    (Yhat : Finset (Sites .d2 L)) (x : Sites .d2 L) (τ : Cfg (Sites .d2 L)) :
    Measurable fun ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) =>
      partExtHoleAmp P I f ω Yhat x τ := by
  by_cases hx : x ∈ Yhat
  · simp [partExtHoleAmp, hx]
  · simp only [partExtHoleAmp, ite_eq_right hx, Pi.smul_apply, smul_eq_mul]
    exact measurable_const.mul
      (Wall.measurable_partAmpl_apply (partCellOf P) (partExtCells P I) (insert x Yhat)
        (holeVec (waveToComplex f) (insert x Yhat)) τ)

private lemma finset_prod_le_prod_nonneg {α : Type*} [DecidableEq α] (s : Finset α)
    {f g : α → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
          (fun b hb => hfg b (Finset.mem_insert_of_mem hb)))
      (Finset.prod_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma cellVec_norm_le_const {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (p : Label V) (σ : Cfg V), ‖cellVec A p σ‖ ≤ M := by
  have h1 : ∀ p : Label V, ∀ σ : Cfg V, ‖prodVec A (dirVec p.1) p.2 σ‖ ≤ 1 := by
    intro p σ
    unfold prodVec
    rw [norm_prod]
    have hpt : ∀ y ∈ A, ‖flipVec (dirVec p.1) p.2 y (σ y)‖ ≤ 1 := fun y _ => by
      have hunit : ∀ j : Fin 2, ‖dirVec p.1 j‖ ≤ 1 := fun j => by
        have hsq : ∑ i : Fin 2, ‖dirVec p.1 i‖ ^ 2 = 1 :=
          (sq2_eq_one_iff_ip _).mpr (dirVec_unit p.1)
        have hle := Finset.single_le_sum (f := fun i => ‖dirVec p.1 i‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        nlinarith [norm_nonneg (dirVec p.1 j)]
      unfold flipVec
      split_ifs
      · have hperp : ∀ j : Fin 2, ‖HubbardDoping.Spin.perp (dirVec p.1) j‖ ≤ 1 := fun j => by
          fin_cases j
          · simpa [HubbardDoping.Spin.perp] using hunit 1
          · simpa [HubbardDoping.Spin.perp] using hunit 0
        exact hperp (σ y)
      · exact hunit (σ y)
    exact (finset_prod_le_prod_nonneg A (fun y _ => norm_nonneg _) hpt).trans_eq (Finset.prod_const_one)
  let C : ℝ := Real.sqrt (A.card + 1) *
    ∑ ν ∈ Finset.range (A.card + 1), ∑ σ : Cfg V, ∑ τ : Cfg V, ‖spinProj A ν σ τ‖
  refine ⟨C, by positivity, fun p σ => ?_⟩
  unfold cellVec
  split_ifs with h
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Matrix.mulVec, dotProduct]
    have hsqrt : Real.sqrt ((A.card - 2 * p.2.card : ℕ) + 1) ≤ Real.sqrt (A.card + 1) := by
      apply Real.sqrt_le_sqrt; exact_mod_cast (by omega : A.card - 2 * p.2.card + 1 ≤ A.card + 1)
    have hmv : ‖∑ τ : Cfg V, spinProj A (A.card - 2 * p.2.card) σ τ *
        prodVec A (dirVec p.1) p.2 τ‖ ≤
        ∑ ν ∈ Finset.range (A.card + 1), ∑ σ' : Cfg V, ∑ τ : Cfg V, ‖spinProj A ν σ' τ‖ := by
      calc ‖∑ τ : Cfg V, spinProj A (A.card - 2 * p.2.card) σ τ * prodVec A (dirVec p.1) p.2 τ‖
          ≤ ∑ τ : Cfg V, ‖spinProj A (A.card - 2 * p.2.card) σ τ * prodVec A (dirVec p.1) p.2 τ‖ :=
            norm_sum_le _ _
        _ ≤ ∑ τ : Cfg V, ‖spinProj A (A.card - 2 * p.2.card) σ τ‖ :=
            Finset.sum_le_sum fun τ _ => by
              rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (h1 p τ)
        _ ≤ ∑ σ' : Cfg V, ∑ τ : Cfg V, ‖spinProj A (A.card - 2 * p.2.card) σ' τ‖ :=
            Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ σ)
        _ ≤ ∑ ν ∈ Finset.range (A.card + 1), ∑ σ' : Cfg V, ∑ τ : Cfg V, ‖spinProj A ν σ' τ‖ :=
            Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
              (Finset.mem_range.mpr (by omega))
    exact mul_le_mul hsqrt hmv (norm_nonneg _) (Real.sqrt_nonneg _)
  · simp; positivity

private lemma partExtHoleAmp_bounded {p l : ℕ} [NeZero p]
    (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L)
    (Yhat : Finset (Sites .d2 L)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ω x τ, ‖partExtHoleAmp P I f ω Yhat x τ‖ ≤ M := by
  have hcell : ∀ (x : Sites .d2 L) (j : ↥(partExtCells P I)),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ p_lab σ, ‖cellVec (HubbardDoping.Body.cellSites (partCellOf P) (insert x Yhat) j.1) p_lab σ‖ ≤ M :=
    fun x j => cellVec_norm_le_const _
  choose Mc hMc0 hMc using hcell
  let M : ℝ := ∑ x : Sites .d2 L, ∑ σ : Cfg (Sites .d2 L),
    (∏ j : ↥(partExtCells P I), Mc x j) * ‖holeVec (waveToComplex f) (insert x Yhat) σ‖
  refine ⟨M, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Finset.prod_nonneg fun _ _ => hMc0 _ _) (norm_nonneg _), fun ω x τ => ?_⟩
  unfold partExtHoleAmp
  split_ifs with hx
  · simp; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Finset.prod_nonneg fun _ _ => hMc0 _ _) (norm_nonneg _)
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real]
    have hs1 : ‖∏ z ∈ Yhat, (stdSign (Sites .d2 L)).sgn z x‖ = 1 := by
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_eq_one fun z _ => by
        have hsq := (stdSign (Sites .d2 L)).sq_one z x
        nlinarith [sq_abs ((stdSign (Sites .d2 L)).sgn z x), abs_nonneg ((stdSign (Sites .d2 L)).sgn z x)]
    rw [hs1, one_mul]
    unfold Wall.partAmpl Wall.partialInner Wall.extProdVec
    split_ifs with hτ
    · refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun σ _ => ?_).trans
        (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (Finset.prod_nonneg fun _ _ => hMc0 _ _) (norm_nonneg _)) (Finset.mem_univ x))
      split_ifs
      · rw [norm_mul, Complex.norm_conj, norm_prod]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact finset_prod_le_prod_nonneg Finset.univ (fun j _ => norm_nonneg _)
          (fun j _ => hMc x j (ω j) σ)
      · simp; exact mul_nonneg (Finset.prod_nonneg fun _ _ => hMc0 _ _) (norm_nonneg _)
    · simp; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (Finset.prod_nonneg fun _ _ => hMc0 _ _) (norm_nonneg _)

private lemma wideBlochDir_extCellSpinor_measurable {p l : ℕ} [NeZero p]
    (ς ζ R : ℝ) (P : PartDraw .d2 L p l) (I : Region .d2 L) (x : Sites .d2 L) :
    Measurable fun ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) =>
      wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω) x := by
  unfold wideBlochDir wideBloch
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp (measurable_pi_iff.mpr fun a => ?_)
  refine Finset.measurable_sum _ fun y _ => measurable_const.mul ?_
  have hc : Continuous (fun χ : Spinor => (blochDir χ).ofLp a) := by
    unfold blochDir
    simpa only [WithLp.ofLp_toLp] using continuous_blochVec_apply a
  exact hc.measurable.comp (extCellSpinor_measurable P I y)

private lemma crudeQ2D_i_integrand_integrable {p l : ℕ} [NeZero p]
    (ς ζ R : ℝ) (kc : ℕ) (P : PartDraw .d2 L p l) (I Y : Region .d2 L)
    (f : Wave .d2 L) (Yhat : Finset (Sites .d2 L)) :
    Integrable (fun ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) =>
      ∑ τ : Cfg (Sites .d2 L),
        ∑ e ∈ nearSurfaceBonds .d2 L I Y (4 * ζ * R),
          ‖directionG textureCutoff Iᶜ (whitneyKernel .d2 L ς kc Iᶜ)
              (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω))
              (embedConjSpinor (extCellSpinor P I ω) (fun x => partExtHoleAmp P I f ω Yhat x τ)) e.1 -
            directionG textureCutoff Iᶜ (whitneyKernel .d2 L ς kc Iᶜ)
              (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω))
              (embedConjSpinor (extCellSpinor P I ω) (fun x => partExtHoleAmp P I f ω Yhat x τ)) e.2‖ ^ 2)
      (Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)) := by
  obtain ⟨M, hM0, hM⟩ := partExtHoleAmp_bounded P I f Yhat
  have hc_cut : Continuous textureCutoff := (textureCutoff_contDiff (n := 1)).continuous
  have hG_meas : ∀ τ x j, Measurable fun ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) =>
      (directionG textureCutoff Iᶜ (whitneyKernel .d2 L ς kc Iᶜ)
        (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω))
        (embedConjSpinor (extCellSpinor P I ω) (fun z => partExtHoleAmp P I f ω Yhat z τ)) x).ofLp j := by
    intro τ x j
    simp only [directionG, matActSpinor_apply, avgOp, embedConjSpinor, embedSpinor,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, Finset.sum_apply,
      Complex.real_smul, smul_eq_mul, Pi.star_apply, RCLike.star_def]
    have hN := wideBlochDir_extCellSpinor_measurable ς ζ R P I x
    have hϑ : Measurable fun ω => textureCutoff ‖wideBlochDir Iᶜ (wideRadius2D ς ζ R I)
        (extCellSpinor P I ω) x‖ := hc_cut.measurable.comp hN.norm
    have hMmat : ∀ a b : Fin 2, Measurable fun ω =>
        textureMat textureCutoff (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω) x) a b := by
      intro a b
      simp_rw [textureMat_eq_conjPauli_sum, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul]
      refine ((Complex.continuous_ofReal.measurable.comp (hϑ.div_const 2)).mul measurable_const).add ?_
      refine Finset.measurable_sum _ fun k _ => ?_
      have hNk : Measurable fun ω => (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω) x).ofLp k :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).measurable.comp hN
      exact (Complex.continuous_ofReal.measurable.comp
        (hϑ.mul (hNk.div (measurable_const.mul hN.norm)))).mul measurable_const
    refine Finset.measurable_sum _ fun k _ => (hMmat j k).mul
      (Finset.measurable_sum _ fun y _ => measurable_const.mul
        ((Complex.continuous_conj.measurable.comp
          ((measurable_pi_apply k).comp (extCellSpinor_measurable P I y))).mul
          (partExtHoleAmp_measurable P I f Yhat y τ)))
  have hmeas : Measurable (fun ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) =>
      ∑ τ : Cfg (Sites .d2 L),
        ∑ e ∈ nearSurfaceBonds .d2 L I Y (4 * ζ * R),
          ‖directionG textureCutoff Iᶜ (whitneyKernel .d2 L ς kc Iᶜ)
              (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω))
              (embedConjSpinor (extCellSpinor P I ω) (fun x => partExtHoleAmp P I f ω Yhat x τ)) e.1 -
            directionG textureCutoff Iᶜ (whitneyKernel .d2 L ς kc Iᶜ)
              (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω))
              (embedConjSpinor (extCellSpinor P I ω) (fun x => partExtHoleAmp P I f ω Yhat x τ)) e.2‖ ^ 2) := by
    refine Finset.measurable_sum _ fun τ _ => Finset.measurable_sum _ fun e _ => ?_
    simp_rw [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply]
    exact Finset.measurable_sum _ fun j _ => ((hG_meas τ e.1 j).sub (hG_meas τ e.2 j)).norm.pow_const _
  -- Uniform bound using `IsFiniteMeasure (Wall.extLabelMeasure ...)`:
  let K_S : ℝ := ∑ x : Sites .d2 L, ∑ y : Sites .d2 L, |whitneyKernel .d2 L ς kc Iᶜ x y|
  have hbound : ∀ ω, ‖∑ τ : Cfg (Sites .d2 L),
        ∑ e ∈ nearSurfaceBonds .d2 L I Y (4 * ζ * R),
          ‖directionG textureCutoff Iᶜ (whitneyKernel .d2 L ς kc Iᶜ)
              (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω))
              (embedConjSpinor (extCellSpinor P I ω) (fun x => partExtHoleAmp P I f ω Yhat x τ)) e.1 -
            directionG textureCutoff Iᶜ (whitneyKernel .d2 L ς kc Iᶜ)
              (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω))
              (embedConjSpinor (extCellSpinor P I ω) (fun x => partExtHoleAmp P I f ω Yhat x τ)) e.2‖ ^ 2‖ ≤
      (Fintype.card (Cfg (Sites .d2 L)) : ℝ) *
        ((nearSurfaceBonds .d2 L I Y (4 * ζ * R)).card : ℝ) * (2 * K_S * M) ^ 2 := by
    intro ω
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hG_le : ∀ τ x, ‖directionG textureCutoff Iᶜ (whitneyKernel .d2 L ς kc Iᶜ)
        (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω))
        (embedConjSpinor (extCellSpinor P I ω) (fun z => partExtHoleAmp P I f ω Yhat z τ)) x‖ ≤
        K_S * M := fun τ x => by
      have hMle := norm_textureMat_act_le isTextureCutoff_textureCutoff
        (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω) x)
        (avgOp Iᶜ (whitneyKernel .d2 L ς kc Iᶜ)
          (embedConjSpinor (extCellSpinor P I ω) (fun z => partExtHoleAmp P I f ω Yhat z τ)) x)
      refine hMle.trans ?_
      unfold avgOp
      refine (norm_sum_le _ _).trans ?_
      have hstep : ∀ y ∈ Iᶜ, ‖(whitneyKernel .d2 L ς kc Iᶜ x y : ℝ) •
          embedConjSpinor (extCellSpinor P I ω) (fun z => partExtHoleAmp P I f ω Yhat z τ) y‖ ≤
          |whitneyKernel .d2 L ς kc Iᶜ x y| * M := fun y _ => by
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hunit : sq2 (extCellSpinor P I ω y) = 1 := by
          unfold extCellSpinor
          split_ifs
          · exact (sq2_eq_one_iff_ip _).mpr (dirVec_unit _)
          · simp [sq2, Fin.sum_univ_two]
        have hsq : ‖embedConjSpinor (extCellSpinor P I ω)
            (fun z => partExtHoleAmp P I f ω Yhat z τ) y‖ ^ 2 =
            ‖partExtHoleAmp P I f ω Yhat y τ‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          simp only [embedConjSpinor, embedSpinor, WithLp.ofLp_toLp, Pi.star_apply, RCLike.star_def,
            smul_eq_mul, norm_mul, Complex.norm_conj, mul_pow, ← Finset.sum_mul]
          change sq2 (extCellSpinor P I ω y) * _ = _
          rw [hunit, one_mul]
        have hn : ‖embedConjSpinor (extCellSpinor P I ω)
            (fun z => partExtHoleAmp P I f ω Yhat z τ) y‖ =
            ‖partExtHoleAmp P I f ω Yhat y τ‖ := by
          nlinarith [norm_nonneg (embedConjSpinor (extCellSpinor P I ω)
            (fun z => partExtHoleAmp P I f ω Yhat z τ) y),
            norm_nonneg (partExtHoleAmp P I f ω Yhat y τ)]
        rw [hn]; exact hM ω y τ
      refine (Finset.sum_le_sum hstep).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ hM0
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _).trans
        (Finset.single_le_sum (f := fun x' => ∑ y', |whitneyKernel .d2 L ς kc Iᶜ x' y'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x))
    calc ∑ τ : Cfg (Sites .d2 L), ∑ e ∈ nearSurfaceBonds .d2 L I Y (4 * ζ * R), _
        ≤ ∑ _τ : Cfg (Sites .d2 L), ∑ _e ∈ nearSurfaceBonds .d2 L I Y (4 * ζ * R), (2 * K_S * M) ^ 2 :=
          Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun e _ => by
            have hd : ‖directionG textureCutoff Iᶜ (whitneyKernel .d2 L ς kc Iᶜ)
                (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω))
                (embedConjSpinor (extCellSpinor P I ω) (fun z => partExtHoleAmp P I f ω Yhat z τ)) e.1 -
                directionG textureCutoff Iᶜ (whitneyKernel .d2 L ς kc Iᶜ)
                (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω))
                (embedConjSpinor (extCellSpinor P I ω) (fun z => partExtHoleAmp P I f ω Yhat z τ)) e.2‖ ≤
                2 * K_S * M := by
              calc _ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
                _ ≤ K_S * M + K_S * M := add_le_add (hG_le τ e.1) (hG_le τ e.2)
                _ = 2 * K_S * M := by ring
            exact pow_le_pow_left₀ (norm_nonneg _) hd 2
      _ = _ := by simp [mul_assoc]
  exact Integrable.of_bound hmeas.aestronglyMeasurable _ (ae_of_all _ hbound)

private lemma crudeQ2D_ii_integrand_integrable {p l : ℕ} [NeZero p]
    (ς ζ R : ℝ) (kc : ℕ) (P : PartDraw .d2 L p l) (I : Region .d2 L)
    (f : Wave .d2 L) (Yhat : Finset (Sites .d2 L)) (e : Sites .d2 L × Sites .d2 L) :
    Integrable (fun ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) =>
      let χ := extCellSpinor P I ω
      let N := wideBlochDir Iᶜ (wideRadius2D ς ζ R I) χ
      let ξ : Sites .d2 L → Spinor := fun z => canonicalDirSpinor (N z)
      ∑ τ : Cfg (Sites .d2 L),
        ‖wideTextureT textureCutoff Iᶜ ς kc (wideRadius2D ς ζ R I) χ ξ
            (fun z => partExtHoleAmp P I f ω Yhat z τ) e.2 -
          Wall.tensorSpinAt e.1 (ξ e.2) (partExtHoleAmp P I f ω Yhat e.1) τ‖ ^ 2)
      (Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)) := by
  obtain ⟨M, hM0, hM⟩ := partExtHoleAmp_bounded P I f Yhat
  have hc_cut : Continuous textureCutoff := (textureCutoff_contDiff (n := 1)).continuous
  have hξ_meas : ∀ z j, Measurable fun ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) =>
      canonicalDirSpinor (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω) z) j := by
    intro z j
    exact (measurable_canonicalDirSpinor j).comp (wideBlochDir_extCellSpinor_measurable ς ζ R P I z)
  have hmeas : Measurable (fun ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) =>
      let χ := extCellSpinor P I ω
      let N := wideBlochDir Iᶜ (wideRadius2D ς ζ R I) χ
      let ξ : Sites .d2 L → Spinor := fun z => canonicalDirSpinor (N z)
      ∑ τ : Cfg (Sites .d2 L),
        ‖wideTextureT textureCutoff Iᶜ ς kc (wideRadius2D ς ζ R I) χ ξ
            (fun z => partExtHoleAmp P I f ω Yhat z τ) e.2 -
          Wall.tensorSpinAt e.1 (ξ e.2) (partExtHoleAmp P I f ω Yhat e.1) τ‖ ^ 2) := by
    refine Finset.measurable_sum _ fun τ _ => ?_
    have hT : Measurable fun ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) =>
        wideTextureT textureCutoff Iᶜ ς kc (wideRadius2D ς ζ R I) (extCellSpinor P I ω)
          (fun z => canonicalDirSpinor (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω) z))
          (fun z => partExtHoleAmp P I f ω Yhat z τ) e.2 := by
      unfold wideTextureT directionT spinorInner avgOp embedConjSpinor embedSpinor
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, Finset.sum_apply,
        Complex.real_smul, smul_eq_mul, Pi.star_apply, star_star]
      have hϑ := Complex.continuous_ofReal.measurable.comp
        (hc_cut.measurable.comp (wideBlochDir_extCellSpinor_measurable ς ζ R P I e.2).norm)
      refine hϑ.mul (Finset.measurable_sum _ fun j _ =>
        (hξ_meas e.2 j).mul (Finset.measurable_sum _ fun y _ =>
          (measurable_const : Measurable fun _ => (whitneyKernel .d2 L ς kc Iᶜ e.2 y : ℂ)).mul
            ((Complex.continuous_conj.measurable.comp
              ((measurable_pi_apply j).comp (extCellSpinor_measurable P I y))).mul
              (partExtHoleAmp_measurable P I f Yhat y τ))))
    have hten : Measurable fun ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) =>
        Wall.tensorSpinAt e.1
          (canonicalDirSpinor (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω) e.2))
          (partExtHoleAmp P I f ω Yhat e.1) τ :=
      (hξ_meas e.2 (τ e.1)).mul (partExtHoleAmp_measurable P I f Yhat e.1 (Function.update τ e.1 0))
    exact (hT.sub hten).norm.pow_const _
  let K_S : ℝ := ∑ x : Sites .d2 L, ∑ y : Sites .d2 L, |whitneyKernel .d2 L ς kc Iᶜ x y|
  have hbound : ∀ ω, ‖∑ τ : Cfg (Sites .d2 L),
        let χ := extCellSpinor P I ω
        let N := wideBlochDir Iᶜ (wideRadius2D ς ζ R I) χ
        let ξ : Sites .d2 L → Spinor := fun z => canonicalDirSpinor (N z)
        ‖wideTextureT textureCutoff Iᶜ ς kc (wideRadius2D ς ζ R I) χ ξ
            (fun z => partExtHoleAmp P I f ω Yhat z τ) e.2 -
          Wall.tensorSpinAt e.1 (ξ e.2) (partExtHoleAmp P I f ω Yhat e.1) τ‖ ^ 2‖ ≤
      (Fintype.card (Cfg (Sites .d2 L)) : ℝ) * ((2 * K_S + 1) * M) ^ 2 := by
    intro ω
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    let χ := extCellSpinor P I ω
    let N := wideBlochDir Iᶜ (wideRadius2D ς ζ R I) χ
    let ξ : Sites .d2 L → Spinor := fun z => canonicalDirSpinor (N z)
    have hξu : ∀ z j, ‖ξ z j‖ ≤ 1 := fun z j => by
      have hsq : ∑ i : Fin 2, ‖ξ z i‖ ^ 2 = 1 := canonicalDirSpinor_unit (N z)
      have hle := Finset.single_le_sum (f := fun i => ‖ξ z i‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      nlinarith only [hle, hsq, norm_nonneg (ξ z j)]
    have hχu : ∀ y j, ‖χ y j‖ ≤ 1 := fun y j => by
      have hsq : ∑ i : Fin 2, ‖χ y i‖ ^ 2 = 1 := by
        dsimp only [χ]; unfold extCellSpinor; split_ifs
        · exact (sq2_eq_one_iff_ip _).mpr (dirVec_unit _)
        · simp [Fin.sum_univ_two]
      have hle := Finset.single_le_sum (f := fun i => ‖χ y i‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      nlinarith only [hle, hsq, norm_nonneg (χ y j)]
    have hKS_e2 : ∑ y ∈ Iᶜ, |whitneyKernel .d2 L ς kc Iᶜ e.2 y| ≤ K_S :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _).trans
        (Finset.single_le_sum (f := fun x' => ∑ y', |whitneyKernel .d2 L ς kc Iᶜ x' y'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ e.2))
    have hT_le : ∀ τ, ‖wideTextureT textureCutoff Iᶜ ς kc (wideRadius2D ς ζ R I) χ ξ
        (fun z => partExtHoleAmp P I f ω Yhat z τ) e.2‖ ≤ 2 * K_S * M := fun τ => by
      unfold wideTextureT directionT spinorInner avgOp embedConjSpinor embedSpinor
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, Finset.sum_apply,
        Complex.real_smul, smul_eq_mul, Pi.star_apply, star_star]
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (isTextureCutoff_textureCutoff.nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (isTextureCutoff_textureCutoff.le_one _)).trans ?_
      refine (norm_sum_le _ _).trans ?_
      have hcoord : ∀ j : Fin 2, ‖ξ e.2 j * ∑ y ∈ Iᶜ,
          (whitneyKernel .d2 L ς kc Iᶜ e.2 y : ℂ) *
            (star (χ y j) * partExtHoleAmp P I f ω Yhat y τ)‖ ≤ K_S * M := fun j => by
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hξu e.2 j)).trans ?_
        refine (norm_sum_le _ _).trans ?_
        have hstep : ∀ y ∈ Iᶜ, ‖(whitneyKernel .d2 L ς kc Iᶜ e.2 y : ℂ) *
            (star (χ y j) * partExtHoleAmp P I f ω Yhat y τ)‖ ≤
            |whitneyKernel .d2 L ς kc Iᶜ e.2 y| * M := fun y _ => by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_of_le_one_left (norm_nonneg _) (hχu y j)).trans (hM ω y τ)) (abs_nonneg _)
        exact (Finset.sum_le_sum hstep).trans (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hKS_e2 hM0)
      calc ∑ j : Fin 2, _ ≤ ∑ _j : Fin 2, K_S * M := Finset.sum_le_sum fun j _ => hcoord j
        _ = 2 * K_S * M := by simp; ring
    calc ∑ τ : Cfg (Sites .d2 L), _
        ≤ ∑ _τ : Cfg (Sites .d2 L), ((2 * K_S + 1) * M) ^ 2 := Finset.sum_le_sum fun τ _ => by
          have hten_le : ‖Wall.tensorSpinAt e.1 (ξ e.2) (partExtHoleAmp P I f ω Yhat e.1) τ‖ ≤ M := by
            unfold Wall.tensorSpinAt
            rw [norm_mul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (hξu e.2 (τ e.1))).trans (hM ω e.1 _)
          have hsub := (norm_sub_le _ _).trans (add_le_add (hT_le τ) hten_le)
          exact pow_le_pow_left₀ (norm_nonneg _) (by linarith only [hsub]) 2
      _ = _ := by simp
  exact Integrable.of_bound hmeas.aestronglyMeasurable _ (ae_of_all _ hbound)

/-! ### The integrated strip bound -/

section IntegratedStrip

variable {p l : ℕ} [NeZero p] (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l)
  {I : Region .d2 L} (hI_ne : I.Nonempty)
  (hI_cells : ∀ J : CellIndex .d2 p, partCell P J ⊆ I ∨ partCell P J ⊆ Iᶜ)

lemma stripTermI_integrable (ς ζ R : ℝ) (kc : ℕ) (f : Wave .d2 L) :
    Integrable (stripTermI ς ζ R kc P I f)
      (Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)) :=
  integrable_finsetSum _ fun Yhat _ =>
    crudeQ2D_i_integrand_integrable ς ζ R kc P I Finset.univ f Yhat

lemma stripBond_integrable (ς ζ R : ℝ) (kc : ℕ) (f : Wave .d2 L) (e : Sites .d2 L × Sites .d2 L)
    (Yhat : Finset (Sites .d2 L)) :
    Integrable (fun ω' => stripBond ς ζ R kc P I f ω' e Yhat)
      (Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)) := by
  unfold stripBond
  split_ifs
  · exact crudeQ2D_ii_integrand_integrable ς ζ R kc P I f Yhat e
  · exact (Wall.integral_sqn_partAmpl (partCellOf P) (partExtCells P I) (insert e.1 Yhat)
      (holeVec (waveToComplex f) (insert e.1 Yhat))).1
  · exact (Wall.integral_sqn_partAmpl (partCellOf P) (partExtCells P I) (insert e.2 Yhat)
      (holeVec (waveToComplex f) (insert e.2 Yhat))).1
  · exact integrable_zero _ _ _

lemma stripTermII_integrable (ς ζ R : ℝ) (kc : ℕ) (f : Wave .d2 L) :
    Integrable (stripTermII ς ζ R kc P I f)
      (Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)) :=
  integrable_finsetSum _ fun Yhat _ => integrable_finsetSum _ fun e _ =>
    stripBond_integrable P ς ζ R kc f e Yhat

lemma integral_stripTermI (ς ζ R : ℝ) (kc : ℕ) (f : Wave .d2 L) :
    (∫ ω', stripTermI ς ζ R kc P I f ω' ∂Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)) =
      crudeQ2D_i ς ζ R kc P I Finset.univ f :=
  integral_finsetSum _ fun Yhat _ =>
    crudeQ2D_i_integrand_integrable ς ζ R kc P I Finset.univ f Yhat

lemma integral_stripBond (ς ζ R : ℝ) (kc : ℕ) (f : Wave .d2 L) (e : Sites .d2 L × Sites .d2 L)
    (Yhat : Finset (Sites .d2 L)) :
    (∫ ω', stripBond ς ζ R kc P I f ω' e Yhat
        ∂Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)) =
      if e.1 ∉ Yhat ∧ e.2 ∉ Yhat then
        ∫ ω', ∑ τ : Cfg (Sites .d2 L), stripHop ς ζ R kc P I f ω' e (Yhat, τ)
          ∂Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)
      else if e.2 ∈ Yhat ∧ e.1 ∉ Yhat then sqn (holeVec (waveToComplex f) (insert e.1 Yhat))
      else if e.1 ∈ Yhat ∧ e.2 ∉ Yhat then sqn (holeVec (waveToComplex f) (insert e.2 Yhat))
      else 0 := by
  unfold stripBond
  split_ifs
  · rfl
  · exact (Wall.integral_sqn_partAmpl (partCellOf P) (partExtCells P I) (insert e.1 Yhat)
      (holeVec (waveToComplex f) (insert e.1 Yhat))).2
  · exact (Wall.integral_sqn_partAmpl (partCellOf P) (partExtCells P I) (insert e.2 Yhat)
      (holeVec (waveToComplex f) (insert e.2 Yhat))).2
  · exact integral_zero _ _

lemma integral_stripTermII (ς ζ R : ℝ) (kc : ℕ) (f : Wave .d2 L) :
    (∫ ω', stripTermII ς ζ R kc P I f ω' ∂Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)) =
      crudeQ2D_ii ς ζ R kc P I Finset.univ f := by
  unfold stripTermII crudeQ2D_ii
  rw [integral_finsetSum _ fun Yhat _ => integrable_finsetSum _ fun e _ =>
    stripBond_integrable P ς ζ R kc f e Yhat]
  refine Finset.sum_congr rfl fun Yhat _ => ?_
  rw [integral_finsetSum _ fun e _ => stripBond_integrable P ς ζ R kc f e Yhat]
  exact Finset.sum_congr rfl fun e _ => integral_stripBond P ς ζ R kc f e Yhat

include hp h2l hI_cells in
/-- Amplitudes vanish when a flipped set leaves its exterior cell. -/
lemma partAmpl_eq_zero_of_leaves (ω' : Wall.ExtLabel (Sites .d2 L) (partExtCells P I))
    (hex : ∃ j : ↥(partExtCells P I), ¬ (ω' j).2 ⊆ Iᶜ) (X : Finset (Sites .d2 L))
    (Ψ : Cfg (Sites .d2 L) → ℂ) :
    Wall.partAmpl (partCellOf P) (partExtCells P I) X ω' Ψ = 0 := by
  obtain ⟨j, hj⟩ := hex
  refine Wall.partAmpl_eq_zero_of_not_valid Ψ j fun h => hj ?_
  intro x hx
  have hx_c := h.1 hx
  rw [HubbardDoping.Body.cellSites, Finset.mem_filter] at hx_c
  rw [← mem_partExtCells_iff_mem_compl hp h2l P hI_cells, hx_c.2.1]
  exact j.2

include hp h2l hI_cells in
lemma partExtHoleAmp_eq_zero_of_leaves (f : Wave .d2 L)
    (ω' : Wall.ExtLabel (Sites .d2 L) (partExtCells P I))
    (hex : ∃ j : ↥(partExtCells P I), ¬ (ω' j).2 ⊆ Iᶜ) (Yhat : Finset (Sites .d2 L))
    (x : Sites .d2 L) : partExtHoleAmp P I f ω' Yhat x = 0 := by
  unfold partExtHoleAmp
  by_cases hx : x ∈ Yhat
  · rw [ite_eq_left hx]
  · rw [ite_eq_right hx]
    exact smul_eq_zero_of_right _ (partAmpl_eq_zero_of_leaves hp h2l P hI_cells ω' hex _ _)

include hp h2l hI_cells in
lemma stripTermI_eq_zero_of_leaves (ς ζ R : ℝ) (kc : ℕ) (f : Wave .d2 L)
    (ω' : Wall.ExtLabel (Sites .d2 L) (partExtCells P I))
    (hex : ∃ j : ↥(partExtCells P I), ¬ (ω' j).2 ⊆ Iᶜ) : stripTermI ς ζ R kc P I f ω' = 0 := by
  refine Finset.sum_eq_zero fun Yhat _ => Finset.sum_eq_zero fun τ _ =>
    Finset.sum_eq_zero fun e _ => ?_
  have hfield : ∀ z, stripField ς ζ R kc P I f ω' Yhat τ z = 0 := by
    intro z
    unfold stripField
    have h0 : embedConjSpinor (extCellSpinor P I ω')
        (fun x => partExtHoleAmp P I f ω' Yhat x τ) = 0 := by
      funext x
      ext j
      simp [embedConjSpinor, embedSpinor,
        partExtHoleAmp_eq_zero_of_leaves hp h2l P hI_cells f ω' hex Yhat x]
    rw [h0, directionG_zero_field]
  rw [hfield, hfield]
  simp

include hp h2l hI_cells in
lemma stripTermII_eq_zero_of_leaves (ς ζ R : ℝ) (kc : ℕ) (f : Wave .d2 L)
    (ω' : Wall.ExtLabel (Sites .d2 L) (partExtCells P I))
    (hex : ∃ j : ↥(partExtCells P I), ¬ (ω' j).2 ⊆ Iᶜ) : stripTermII ς ζ R kc P I f ω' = 0 := by
  have hamp : ∀ (Yhat : Finset (Sites .d2 L)) (z : Sites .d2 L) (τ : Cfg (Sites .d2 L)),
      partExtHoleAmp P I f ω' Yhat z τ = 0 := fun Yhat z τ => by
    rw [partExtHoleAmp_eq_zero_of_leaves hp h2l P hI_cells f ω' hex Yhat z]; rfl
  refine Finset.sum_eq_zero fun Yhat _ => Finset.sum_eq_zero fun e _ => ?_
  unfold stripBond
  split_ifs
  · refine Finset.sum_eq_zero fun τ _ => ?_
    unfold stripHop
    simp [wideTextureT, directionT, spinorInner, avgOp, embedConjSpinor, embedSpinor,
      Wall.tensorSpinAt, hamp]
  · unfold stripAmpl
    rw [partAmpl_eq_zero_of_leaves hp h2l P hI_cells ω' hex]; simp [sqn]
  · unfold stripAmpl
    rw [partAmpl_eq_zero_of_leaves hp h2l P hI_cells ω' hex]; simp [sqn]
  · rfl

/-- Pointwise strip bound for the sector lift of a real wave. -/
lemma sideWideStrip_le_terms {ς : ℝ} (hς : 0 < ς) (hς1 : ς < 1) (ζ R : ℝ) (kc : ℕ)
    {f : Wave .d2 L} (hf : nsq f = 1)
    (ω : ReadSpace I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family) :
    sideWideStrip ((exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).noRead 1
        ((realWaveSectorLift_nsq f).trans hf)) R ζ ς kc ω ≤
      stripTermI ς ζ R kc P I f (liftExtLabel hp h2l P hI_ne hI_cells ω.2) +
        stripTermII ς ζ R kc P I f (liftExtLabel hp h2l P hI_ne hI_cells ω.2) := by
  have hsec := sideWideStrip_realWaveSectorLift hp h2l P hI_ne hI_cells R ζ ς kc hf ω
  dsimp only at hsec
  rw [hsec]
  have hfock : ((exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).noRead 1
      ((realWaveLift_nsq f).trans hf)).f ω =
      partialLabelFock I (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω.2
        (realWaveLift f) := ExteriorBoxes.noRead_fock _ 1 _ ω
  have hχ := labelSpinor_eq_extCellSpinor hp h2l P hI_ne hI_cells ω.2
  have hspin : sideWideSpin ((exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).noRead 1
      ((realWaveLift_nsq f).trans hf)) ς ζ R ω =
      stripSpin ς ζ R P I (liftExtLabel hp h2l P hI_ne hI_cells ω.2) := by
    funext z
    change canonicalDirSpinor (wideBlochDir Iᶜ (wideRadius2D ς ζ R I)
      (labelSpinor Iᶜ (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω.2) z) = _
    rw [hχ]; rfl
  have hmult : sideWideMult ((exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).noRead 1
      ((realWaveLift_nsq f).trans hf)) ς ζ R ω =
      wideBoundaryMult Iᶜ (wideRadius2D ς ζ R I)
        (extCellSpinor P I (liftExtLabel hp h2l P hI_ne hI_cells ω.2)) := by
    funext z
    change wideBoundaryMult Iᶜ (wideRadius2D ς ζ R I)
      (labelSpinor Iᶜ (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω.2) z = _
    rw [hχ]
  unfold sideWideStrip
  rw [hfock, hspin, hmult]
  exact add_le_add (strip_gradient_le hp h2l P hI_ne hI_cells ς ζ R kc f ω.2)
    (strip_surface_le hp h2l P hI_ne hI_cells hς hς1 ζ R kc f ω.2)

lemma sideWideStrip_nonneg {τ : ℝ} {Q : Finset (Region .d2 L)} {ι κ : Type} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (s : Side I τ Q ι κ) (R ζ ς : ℝ) (kc : ℕ) (ω : ReadSpace I τ Q ι) :
    0 ≤ sideWideStrip s R ζ ς kc ω :=
  add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _)
    (scaledBoundarySum_nonneg _ (sideWideSpin_unit s ς ζ R ω) _)

lemma measurable_sideWideStrip {τ : ℝ} {Q : Finset (Region .d2 L)} {ι κ : Type} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (s : Side I τ Q ι κ) (R ζ ς : ℝ) (kc : ℕ) :
    Measurable (sideWideStrip s R ζ ς kc) := by
  unfold sideWideStrip
  refine Measurable.add ?_ (measurable_scaledBoundarySum (readFock_measurable I s.cell s.wave)
    (measurable_sideWideSpin s ς ζ R) (measurable_sideWideMult s ς ζ R))
  refine Finset.measurable_sum _ fun e _ => ?_
  unfold wideExteriorPair sq2
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun Y _ => Finset.measurable_sum _ fun j _ => ?_
  have hwgm : ∀ x, Measurable fun ω => wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I)
      (labelSpinor Iᶜ s.cell ω.2) (fun _ => 1) (s.f ω i a) Y x j := fun x => by
    by_cases hx : x ∈ Iᶜ
    · have hxL : x ∈ layer I (∅ : Region .d2 L) := by simp [layer, hx]
      have heq : (fun ω => wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I)
            (labelSpinor Iᶜ s.cell ω.2) (fun _ => 1) (s.f ω i a) Y x j) =
          fun ω => modTexVec (fun _ => 1) (sideWideT s (layer I ∅) ς ζ R kc ω)
            (sideWideSpin s ς ζ R ω) (s.f ω i a) Y ⟨x, hxL⟩ j := by
        funext ω
        exact (congrFun (modTexVec_wide_eq_wideWeightedG
          (by intro z hz; exact (Finset.mem_inter.mp hz).1)
          ς kc (wideRadius2D ς ζ R I) (labelSpinor Iᶜ s.cell ω.2) (fun _ => 1) (fun _ _ _ => rfl)
          (s.f ω i a) Y ⟨x, hxL⟩) j).symm
      rw [heq]
      exact measurable_modTexVec (readFock_measurable I s.cell s.wave)
        (measurable_sideWideSpin s ς ζ R) (fun _ => measurable_const)
        (measurable_sideWideT s (layer I ∅) ς ζ R kc) i a Y ⟨x, hxL⟩ j
    · have heq : (fun ω => wideWeightedG Iᶜ ς kc (wideRadius2D ς ζ R I)
            (labelSpinor Iᶜ s.cell ω.2) (fun _ => 1) (s.f ω i a) Y x j) = fun _ => 0 := by
        funext ω
        unfold wideWeightedG directionG
        have havg0 : avgOp Iᶜ (whitneyKernel .d2 L ς kc Iᶜ)
            (embedConjSpinor (labelSpinor Iᶜ s.cell ω.2)
              (extendAmp Iᶜ (fun z => annihilate z (s.f ω i a) Y))) x = 0 := by
          unfold avgOp
          refine Finset.sum_eq_zero fun y _ => ?_
          rw [Whitney.whitneyKernel_eq_zero_of_notMem_left hx y, zero_smul]
        rw [havg0]
        simp [matActSpinor_apply]
      rw [heq]; exact measurable_const
  exact ((hwgm e.2).sub (hwgm e.1)).norm.pow_const _

/-- **Wide-window strip bound**: the no-reading expectation of `sideWideStrip` for
`realWaveSectorLift f` is at most `crudeQ2D_i + crudeQ2D_ii` (the paper, §5.5 and §6 item (3)). -/
theorem wide_strip_le_crudeQ2D {R ζ ς : ℝ} (hς : 0 < ς) (hς1 : ς < 1) (kc : ℕ)
    {f : Wave .d2 L} (hf : nsq f = 1) :
    ∫ ω, sideWideStrip ((exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).noRead 1
          ((realWaveSectorLift_nsq f).trans hf)) R ζ ς kc ω
        ∂(readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family) ≤
      crudeQ2D_i ς ζ R kc P I Finset.univ f + crudeQ2D_ii ς ζ R kc P I Finset.univ f := by
  have hI := integral_partialLabelMeasure_eq_extLabelMeasure hp h2l P hI_ne hI_cells
    (stripTermI_integrable P ς ζ R kc f) (stripTermI_eq_zero_of_leaves hp h2l P hI_cells ς ζ R kc f)
  have hII := integral_partialLabelMeasure_eq_extLabelMeasure hp h2l P hI_ne hI_cells
    (stripTermII_integrable P ς ζ R kc f) (stripTermII_eq_zero_of_leaves hp h2l P hI_cells ς ζ R kc f)
  have hsum : Integrable (fun ω : ReadSpace I 1 ∅
        ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family =>
      stripTermI ς ζ R kc P I f (liftExtLabel hp h2l P hI_ne hI_cells ω.2) +
        stripTermII ς ζ R kc P I f (liftExtLabel hp h2l P hI_ne hI_cells ω.2))
      (readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family) :=
    integrable_read_prod fun _ => hI.1.add hII.1
  have hpt := sideWideStrip_le_terms hp h2l P hI_ne hI_cells hς hς1 ζ R kc hf
  have hint : Integrable (sideWideStrip ((exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).noRead 1
      ((realWaveSectorLift_nsq f).trans hf)) R ζ ς kc)
      (readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family) :=
    hsum.mono' (measurable_sideWideStrip _ R ζ ς kc).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sideWideStrip_nonneg _ R ζ ς kc ω)]; exact hpt ω)
  refine (integral_mono hint hsum hpt).trans (le_of_eq ?_)
  have := partialLabelMeasure_sigma I ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family
  rw [readMeasure, integral_prod _ hsum, integral_count]
  dsimp only
  have hcard : (Finset.univ : Finset (ReadOutcome .d2 L 1 ∅)).card = 1 :=
    ExteriorBoxes.noRead_card .d2 L 1
  rw [Finset.sum_const, hcard, one_smul, integral_add hI.1 hII.1, hI.2, hII.2,
    integral_stripTermI, integral_stripTermII]

end IntegratedStrip

/-! ### Part 6: Disjoint `q`-cube decomposition of `crudeQ2D_i` and `crudeQ2D_ii` -/

lemma nearSurfaceBonds_univ_eq_biUnion {q : ℕ} (hq : 0 < q) (I : Region .d2 L) (m : ℝ) :
    nearSurfaceBonds .d2 L I Finset.univ m =
      (corners .d2 L q).biUnion fun Q => nearSurfaceBonds .d2 L I (cube q Q) m := by
  ext e
  simp only [nearSurfaceBonds, Finset.mem_filter, Finset.mem_biUnion,
    Crude.mem_crudeLayer_iff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hb, h1, h2⟩
    have hx : e.1 ∈ (corners .d2 L q).biUnion (cube q) := by
      rw [GluePrice.corners_biUnion_cube hq]; exact Finset.mem_univ _
    obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_biUnion.mp hx
    exact ⟨Q, hQ, hb, hxQ, h1, h2⟩
  · rintro ⟨Q, _, hb, _, h1, h2⟩
    exact ⟨hb, h1, h2⟩

lemma nearSurfaceBonds_pairwiseDisjoint {q : ℕ} (hq : 0 < q) (hdvd : q ∣ L)
    (I : Region .d2 L) (m : ℝ) :
    (corners .d2 L q : Set (Sites .d2 L)).PairwiseDisjoint
      fun Q => nearSurfaceBonds .d2 L I (cube q Q) m := by
  intro Q₁ hQ₁ Q₂ hQ₂ hne
  refine Finset.disjoint_left.mpr fun e he₁ he₂ => ?_
  have h1 := (Crude.mem_crudeLayer_iff.mp (Finset.mem_filter.mp he₁).2).1
  have h2 := (Crude.mem_crudeLayer_iff.mp (Finset.mem_filter.mp he₂).2).1
  exact Finset.disjoint_left.mp (GluePrice.corners_cube_pairwiseDisjoint hq hdvd hQ₁ hQ₂ hne) h1 h2

lemma boundaryBondsIn_univ_eq_biUnion {q : ℕ} (hq : 0 < q) (I : Region .d2 L) :
    boundaryBondsIn .d2 L I Finset.univ =
      (corners .d2 L q).biUnion fun Q => boundaryBondsIn .d2 L I (cube q Q) := by
  ext e
  simp only [boundaryBondsIn, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, and_true]
  constructor
  · intro hb
    have hx : e.2 ∈ (corners .d2 L q).biUnion (cube q) := by
      rw [GluePrice.corners_biUnion_cube hq]; exact Finset.mem_univ _
    obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_biUnion.mp hx
    exact ⟨Q, hQ, hb, hxQ⟩
  · rintro ⟨_, _, hb, _⟩; exact hb

lemma boundaryBondsIn_pairwiseDisjoint {q : ℕ} (hq : 0 < q) (hdvd : q ∣ L)
    (I : Region .d2 L) :
    (corners .d2 L q : Set (Sites .d2 L)).PairwiseDisjoint
      fun Q => boundaryBondsIn .d2 L I (cube q Q) := by
  intro Q₁ hQ₁ Q₂ hQ₂ hne
  refine Finset.disjoint_left.mpr fun e he₁ he₂ => ?_
  have h1 := (Finset.mem_filter.mp he₁).2
  have h2 := (Finset.mem_filter.mp he₂).2
  exact Finset.disjoint_left.mp (GluePrice.corners_cube_pairwiseDisjoint hq hdvd hQ₁ hQ₂ hne) h1 h2

theorem crudeQ2D_i_univ_eq_sum_corners {p l q : ℕ} [NeZero p]
    (hq : 0 < q) (hdvd : q ∣ L) (ς ζ R : ℝ) (kc : ℕ)
    (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L) :
    crudeQ2D_i ς ζ R kc P I Finset.univ f =
      ∑ Q ∈ corners .d2 L q, crudeQ2D_i ς ζ R kc P I (cube q Q) f := by
  unfold crudeQ2D_i
  dsimp only
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Yhat _ => ?_
  have hpt : ∀ ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I),
      (∑ τ : Cfg (Sites .d2 L),
        ∑ e ∈ nearSurfaceBonds .d2 L I Finset.univ (4 * ζ * R),
          ‖directionG textureCutoff Iᶜ (whitneyKernel .d2 L ς kc Iᶜ)
              (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω))
              (embedConjSpinor (extCellSpinor P I ω) (fun x => partExtHoleAmp P I f ω Yhat x τ)) e.1 -
            directionG textureCutoff Iᶜ (whitneyKernel .d2 L ς kc Iᶜ)
              (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω))
              (embedConjSpinor (extCellSpinor P I ω) (fun x => partExtHoleAmp P I f ω Yhat x τ)) e.2‖ ^ 2) =
      ∑ Q ∈ corners .d2 L q, ∑ τ : Cfg (Sites .d2 L),
        ∑ e ∈ nearSurfaceBonds .d2 L I (cube q Q) (4 * ζ * R),
          ‖directionG textureCutoff Iᶜ (whitneyKernel .d2 L ς kc Iᶜ)
              (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω))
              (embedConjSpinor (extCellSpinor P I ω) (fun x => partExtHoleAmp P I f ω Yhat x τ)) e.1 -
            directionG textureCutoff Iᶜ (whitneyKernel .d2 L ς kc Iᶜ)
              (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω))
              (embedConjSpinor (extCellSpinor P I ω) (fun x => partExtHoleAmp P I f ω Yhat x τ)) e.2‖ ^ 2 := fun ω => by
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [nearSurfaceBonds_univ_eq_biUnion hq I (4 * ζ * R),
      Finset.sum_biUnion (nearSurfaceBonds_pairwiseDisjoint hq hdvd I (4 * ζ * R))]
  exact (integral_congr_ae (ae_of_all _ hpt)).trans
    (integral_finsetSum (corners .d2 L q) fun Q _ =>
      crudeQ2D_i_integrand_integrable ς ζ R kc P I (cube q Q) f Yhat)

theorem crudeQ2D_ii_univ_eq_sum_corners {p l q : ℕ} [NeZero p]
    (hq : 0 < q) (hdvd : q ∣ L) (ς ζ R : ℝ) (kc : ℕ)
    (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L) :
    crudeQ2D_ii ς ζ R kc P I Finset.univ f =
      ∑ Q ∈ corners .d2 L q, crudeQ2D_ii ς ζ R kc P I (cube q Q) f := by
  unfold crudeQ2D_ii
  dsimp only
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Yhat _ => ?_
  rw [boundaryBondsIn_univ_eq_biUnion hq I,
    Finset.sum_biUnion (boundaryBondsIn_pairwiseDisjoint hq hdvd I)]

/-- Complete `q`-cube-decomposed wide-strip bound connecting `sideWideStrip` directly to
`∑ Q ∈ corners .d2 L q, R² * crudeQ2D ς ζ R kc P I (cube q Q) f`! -/
theorem wide_strip_le_sum_crudeQ2D {p l q : ℕ} [NeZero p]
    (hp : CellParams L p l) (h2l : 2 * l ≤ L) (hq : 0 < q) (hdvd : q ∣ L)
    (P : PartDraw .d2 L p l) {I : Region .d2 L} (hI_ne : I.Nonempty)
    (hI_cells : ∀ J : CellIndex .d2 p, partCell P J ⊆ I ∨ partCell P J ⊆ Iᶜ)
    {R ζ ς : ℝ} (hς : 0 < ς) (hς1 : ς < 1) (kc : ℕ)
    {f : Wave .d2 L} (hf : nsq f = 1) :
    let B := exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells
    R ^ 2 * (∫ ω, sideWideStrip (B.noRead 1 ((realWaveSectorLift_nsq f).trans hf)) R ζ ς kc ω
        ∂(readMeasure I 1 ∅ ↥B.family)) ≤
      ∑ Q ∈ corners .d2 L q, R ^ 2 * crudeQ2D ς ζ R kc P I (cube q Q) f := by
  intro B
  have h0 := wide_strip_le_crudeQ2D (R := R) (ζ := ζ) hp h2l P hI_ne hI_cells hς hς1 kc hf
  have h1 := mul_le_mul_of_nonneg_left h0 (sq_nonneg R)
  rw [crudeQ2D_i_univ_eq_sum_corners hq hdvd, crudeQ2D_ii_univ_eq_sum_corners hq hdvd,
    ← Finset.sum_add_distrib, Finset.mul_sum] at h1
  refine h1.trans (Finset.sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg R))
  unfold crudeQ2D
  have h3 : 0 ≤ crudeQ2D_iii ζ R I (cube q Q) f :=
    div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  linarith

end WideStripBound

end SquareTJ.WideStrip2D
