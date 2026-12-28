-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55Defs
public import SquareTJ.WideStrip2D
import Mathlib

/-!
# Term (i) of Proposition 5.5 (`SquareTJ.Crude55TermI`)

For every draw, `crudeQ2D_i` is at most a constant times `gradSum + angleSum`. This is (10.2) of
the three-dimensional paper for the wide window.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Crude55

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (holeVec)
open HubbardDoping.Body HubbardDoping.Spin
open HubbardTexture (sq2)
open scoped BigOperators ComplexConjugate

variable {L : ℕ} [NeZero L] {p l : ℕ} [NeZero p]
variable (P : PartDraw .d2 L p l) (I : Region .d2 L)

lemma measurable_extCellSpinor (x : Sites .d2 L) :
    Measurable fun ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) => extCellSpinor P I ω x := by
  by_cases hx : partCellOf P x ∈ partExtCells P I
  · simp only [extCellSpinor, dite_eq_left hx]
    exact measurable_dirVec.comp (measurable_fst.comp (measurable_pi_apply _))
  · simp only [extCellSpinor, dite_eq_right hx]
    exact measurable_const

lemma measurable_partExtHoleAmp (f : Wave .d2 L) (Yhat : Finset (Sites .d2 L))
    (x : Sites .d2 L) (τ : Cfg (Sites .d2 L)) :
    Measurable fun ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) =>
      partExtHoleAmp P I f ω Yhat x τ := by
  by_cases hx : x ∈ Yhat
  · simp [partExtHoleAmp, hx]
  · simp only [partExtHoleAmp, ite_eq_right hx, Pi.smul_apply, smul_eq_mul]
    exact measurable_const.mul
      (Wall.measurable_partAmpl_apply (partCellOf P) (partExtCells P I) (insert x Yhat)
        (holeVec (waveToComplex f) (insert x Yhat)) τ)

lemma sum_extCellSpinor (ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) (x : Sites .d2 L) :
    ∑ i : Fin 2, ‖extCellSpinor P I ω x i‖ ^ 2 = 1 := by
  change sq2 (extCellSpinor P I ω x) = 1
  unfold extCellSpinor
  split_ifs
  · exact (sq2_eq_one_iff_ip _).mpr (dirVec_unit _)
  · simp [sq2, Fin.sum_univ_two]

lemma norm_sq_embed (f : Wave .d2 L) (ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I))
    (Yhat : Finset (Sites .d2 L)) (τ : Cfg (Sites .d2 L)) (z : Sites .d2 L) :
    ‖embedConjSpinor (extCellSpinor P I ω) (fun x => partExtHoleAmp P I f ω Yhat x τ) z‖ ^ 2 =
      ‖partExtHoleAmp P I f ω Yhat z τ‖ ^ 2 :=
  norm_embedSpinor_sq (star_spinor_unit (sum_extCellSpinor P I ω z)) _

lemma sgn_prod_norm (Yhat : Finset (Sites .d2 L)) (x : Sites .d2 L) :
    ‖((∏ z ∈ Yhat, (stdSign (Sites .d2 L)).sgn z x : ℝ) : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
  refine Finset.prod_eq_one fun z _ => ?_
  have hsq := (stdSign (Sites .d2 L)).sq_one z x
  nlinarith [sq_abs ((stdSign (Sites .d2 L)).sgn z x), abs_nonneg ((stdSign (Sites .d2 L)).sgn z x)]

/-- The amplitude at one position of the hole is square integrable over the labels. -/
lemma integrable_amp (f : Wave .d2 L) (Yhat : Finset (Sites .d2 L)) (x : Sites .d2 L) :
    Integrable (fun ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) =>
      ∑ τ : Cfg (Sites .d2 L), ‖partExtHoleAmp P I f ω Yhat x τ‖ ^ 2)
      (Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)) := by
  by_cases hx : x ∈ Yhat
  · have h0 : (fun ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) =>
        ∑ τ : Cfg (Sites .d2 L), ‖partExtHoleAmp P I f ω Yhat x τ‖ ^ 2) = fun _ => 0 := by
      funext ω
      simp [partExtHoleAmp, hx]
    rw [h0]
    exact integrable_zero _ _ _
  · have h0 : (fun ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) =>
        ∑ τ : Cfg (Sites .d2 L), ‖partExtHoleAmp P I f ω Yhat x τ‖ ^ 2) = fun ω =>
        sqn (Wall.partAmpl (partCellOf P) (partExtCells P I) (insert x Yhat) ω
          (holeVec (waveToComplex f) (insert x Yhat))) := by
      funext ω
      unfold sqn
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [partExtHoleAmp, ite_eq_right hx, Pi.smul_apply, smul_eq_mul, norm_mul,
        sgn_prod_norm, one_mul]
      rfl
    rw [h0]
    exact (Wall.integral_sqn_partAmpl (partCellOf P) (partExtCells P I) (insert x Yhat)
      (holeVec (waveToComplex f) (insert x Yhat))).1

/-- The weight of all positions of the hole, which dominates both integrands. -/
def ampWeight (f : Wave .d2 L) (Yhat : Finset (Sites .d2 L))
    (ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) : ℝ :=
  ∑ z ∈ Iᶜ, ∑ τ : Cfg (Sites .d2 L), ‖partExtHoleAmp P I f ω Yhat z τ‖ ^ 2

lemma integrable_ampWeight (f : Wave .d2 L) (Yhat : Finset (Sites .d2 L)) :
    Integrable (ampWeight P I f Yhat)
      (Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)) :=
  integrable_finsetSum _ fun z _ => integrable_amp P I f Yhat z

omit [NeZero L] in
lemma kernel_le_one {E : Region .d2 L} {S : Sites .d2 L → Sites .d2 L → ℝ}
    (hS : IsAveragingKernel E S) (x : Sites .d2 L) {z : Sites .d2 L} (hz : z ∈ E) :
    S x z ≤ 1 := by
  by_cases hx : x ∈ E
  · exact (Finset.single_le_sum (fun y _ => hS.nonneg x y) hz).trans (hS.row_sum_le_one x hx)
  · rw [hS.zero_left x hx z]
    exact zero_le_one

omit [NeZero L] in
lemma avg_le_sum {E : Region .d2 L} {S : Sites .d2 L → Sites .d2 L → ℝ}
    (hS : IsAveragingKernel E S) {g : Sites .d2 L → ℝ} (hg : ∀ z, 0 ≤ g z) (x : Sites .d2 L) :
    avgOp E S g x ≤ ∑ z ∈ E, g z :=
  Finset.sum_le_sum fun z hz => by
    rw [smul_eq_mul]
    exact mul_le_of_le_one_left (hg z) (kernel_le_one hS x hz)

lemma measurable_avg_embed (S : Sites .d2 L → Sites .d2 L → ℝ) (f : Wave .d2 L)
    (Yhat : Finset (Sites .d2 L)) (τ : Cfg (Sites .d2 L)) (x : Sites .d2 L) (j : Fin 2) :
    Measurable fun ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) =>
      (avgOp Iᶜ S (embedConjSpinor (extCellSpinor P I ω)
        (fun z => partExtHoleAmp P I f ω Yhat z τ)) x).ofLp j := by
  simp only [avgOp, embedConjSpinor, embedSpinor, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Pi.smul_apply, Finset.sum_apply, Complex.real_smul, smul_eq_mul, Pi.star_apply,
    RCLike.star_def]
  exact Finset.measurable_sum _ fun y _ => measurable_const.mul
    ((Complex.continuous_conj.measurable.comp
      ((measurable_pi_apply j).comp (measurable_extCellSpinor P I y))).mul
      (measurable_partExtHoleAmp P I f Yhat y τ))

/-- The integrand of `gradSum`. -/
def gradTerm (ς ζ R : ℝ) (kc : ℕ) (Y : Region .d2 L) (f : Wave .d2 L)
    (Yhat : Finset (Sites .d2 L)) (ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) : ℝ :=
  ∑ τ : Cfg (Sites .d2 L), ∑ e ∈ Crude.nearSurfaceBonds .d2 L I Y (4 * ζ * R),
    ‖avgOp Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ) (embedConjSpinor (extCellSpinor P I ω)
        (fun x => partExtHoleAmp P I f ω Yhat x τ)) e.1 -
      avgOp Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ) (embedConjSpinor (extCellSpinor P I ω)
        (fun x => partExtHoleAmp P I f ω Yhat x τ)) e.2‖ ^ 2

/-- The integrand of `angleSum`. -/
def angleTerm (ς ζ R : ℝ) (kc : ℕ) (Y : Region .d2 L) (f : Wave .d2 L)
    (Yhat : Finset (Sites .d2 L)) (ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) : ℝ :=
  ∑ τ : Cfg (Sites .d2 L), ∑ e ∈ Crude.nearSurfaceBonds .d2 L I Y (4 * ζ * R),
    ‖wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω) e.1 -
      wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω) e.2‖ ^ 2 *
      avgOp Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ)
        (fun z => ‖embedConjSpinor (extCellSpinor P I ω)
          (fun x => partExtHoleAmp P I f ω Yhat x τ) z‖ ^ 2) e.1

lemma integrable_gradTerm {ς : ℝ} {kc : ℕ} (hkc : 2 ^ kc ∣ L) (ζ R : ℝ) (Y : Region .d2 L)
    (f : Wave .d2 L) (Yhat : Finset (Sites .d2 L)) :
    Integrable (gradTerm P I ς ζ R kc Y f Yhat)
      (Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)) := by
  have hS := (whitney_markov hkc ς Iᶜ).toIsAveragingKernel
  have hmeas : Measurable (gradTerm P I ς ζ R kc Y f Yhat) := by
    unfold gradTerm
    refine Finset.measurable_sum _ fun τ _ => Finset.measurable_sum _ fun e _ => ?_
    simp_rw [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply]
    exact Finset.measurable_sum _ fun j _ =>
      ((measurable_avg_embed P I _ f Yhat τ e.1 j).sub
        (measurable_avg_embed P I _ f Yhat τ e.2 j)).norm.pow_const _
  set B := Crude.nearSurfaceBonds .d2 L I Y (4 * ζ * R)
  refine ((integrable_ampWeight P I f Yhat).const_mul (4 * (B.card : ℝ))).mono'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  have h0 : 0 ≤ gradTerm P I ς ζ R kc Y f Yhat ω :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_of_nonneg h0]
  unfold gradTerm ampWeight
  rw [Finset.sum_comm (s := Iᶜ), Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ => ?_
  set F := embedConjSpinor (extCellSpinor P I ω) (fun x => partExtHoleAmp P I f ω Yhat x τ)
  have hb : ∀ x, ‖avgOp Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ) F x‖ ^ 2 ≤
      ∑ z ∈ Iᶜ, ‖partExtHoleAmp P I f ω Yhat z τ‖ ^ 2 := fun x =>
    (norm_avgOp_sq_le hS F x).trans ((avg_le_sum hS (fun z => sq_nonneg ‖F z‖) x).trans
      (le_of_eq (Finset.sum_congr rfl fun z _ => norm_sq_embed P I f ω Yhat τ z)))
  calc _ ≤ ∑ _e ∈ B, 4 * ∑ z ∈ Iᶜ, ‖partExtHoleAmp P I f ω Yhat z τ‖ ^ 2 := by
        refine Finset.sum_le_sum fun e _ => ?_
        have h := norm_sub_le (avgOp Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ) F e.1)
          (avgOp Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ) F e.2)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
        nlinarith [hb e.1, hb e.2, sq_nonneg
          (‖avgOp Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ) F e.1‖ -
            ‖avgOp Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ) F e.2‖)]
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

lemma wideBlochDir_eq (E : Region .d2 L) (b' : Sites .d2 L → ℝ) (χ : Sites .d2 L → Spinor)
    (x : Sites .d2 L) :
    wideBlochDir E b' χ x = ∑ z ∈ E, wideWeight E b' x z • blochDir (χ z) := by
  ext a
  simp only [wideBlochDir, wideBloch, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]

lemma measurable_wideBlochDir (E : Region .d2 L) (b' : Sites .d2 L → ℝ) (x : Sites .d2 L) :
    Measurable fun ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) =>
      wideBlochDir E b' (extCellSpinor P I ω) x := by
  unfold wideBlochDir wideBloch
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun a => ?_)
  refine Finset.measurable_sum _ fun y _ => measurable_const.mul ?_
  have hc : Continuous (fun χ : Spinor => (blochDir χ).ofLp a) := by
    unfold blochDir
    simpa only [WithLp.ofLp_toLp] using continuous_blochVec_apply a
  exact hc.measurable.comp (measurable_extCellSpinor P I y)

lemma norm_wideBlochDir_le (E : Region .d2 L) (b' : Sites .d2 L → ℝ)
    (ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) (x : Sites .d2 L) :
    ‖wideBlochDir E b' (extCellSpinor P I ω) x‖ ≤ ∑ z ∈ E, |wideWeight E b' x z| := by
  rw [wideBlochDir_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, norm_blochDir_of_unit (sum_extCellSpinor P I ω z), mul_one]

lemma angleTerm_nonneg {ς : ℝ} {kc : ℕ} (hkc : 2 ^ kc ∣ L) (ζ R : ℝ) (Y : Region .d2 L)
    (f : Wave .d2 L) (Yhat : Finset (Sites .d2 L))
    (ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) :
    0 ≤ angleTerm P I ς ζ R kc Y f Yhat ω := by
  have hS := (whitney_markov hkc ς Iᶜ).toIsAveragingKernel
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun e _ => mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun z _ => mul_nonneg (hS.nonneg _ _) (sq_nonneg _))

lemma integrable_angleTerm {ς : ℝ} {kc : ℕ} (hkc : 2 ^ kc ∣ L) (ζ R : ℝ) (Y : Region .d2 L)
    (f : Wave .d2 L) (Yhat : Finset (Sites .d2 L)) :
    Integrable (angleTerm P I ς ζ R kc Y f Yhat)
      (Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)) := by
  have hS := (whitney_markov hkc ς Iᶜ).toIsAveragingKernel
  have hmeas : Measurable (angleTerm P I ς ζ R kc Y f Yhat) := by
    unfold angleTerm
    refine Finset.measurable_sum _ fun τ _ => Finset.measurable_sum _ fun e _ => ?_
    refine (((measurable_wideBlochDir P I _ _ e.1).sub
      (measurable_wideBlochDir P I _ _ e.2)).norm.pow_const _).mul ?_
    simp_rw [norm_sq_embed]
    simp only [avgOp, smul_eq_mul]
    exact Finset.measurable_sum _ fun z _ =>
      measurable_const.mul ((measurable_partExtHoleAmp P I f Yhat z τ).norm.pow_const 2)
  set B := Crude.nearSurfaceBonds .d2 L I Y (4 * ζ * R)
  let N₀ : ℝ := ∑ x : Sites .d2 L, ∑ z ∈ Iᶜ, |wideWeight Iᶜ (wideRadius2D ς ζ R I) x z|
  have hN₀ : 0 ≤ N₀ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hN : ∀ ω x, ‖wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω) x‖ ≤ N₀ :=
    fun ω x => (norm_wideBlochDir_le P I _ _ ω x).trans
      (Finset.single_le_sum (f := fun x => ∑ z ∈ Iᶜ, |wideWeight Iᶜ (wideRadius2D ς ζ R I) x z|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x))
  refine ((integrable_ampWeight P I f Yhat).const_mul ((B.card : ℝ) * (2 * N₀) ^ 2)).mono'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (angleTerm_nonneg P I hkc ζ R Y f Yhat ω)]
  unfold angleTerm ampWeight
  rw [Finset.sum_comm (s := Iᶜ), Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ => ?_
  simp_rw [norm_sq_embed]
  calc _ ≤ ∑ _e ∈ B, (2 * N₀) ^ 2 * ∑ z ∈ Iᶜ, ‖partExtHoleAmp P I f ω Yhat z τ‖ ^ 2 := by
        refine Finset.sum_le_sum fun e _ => ?_
        have h := (norm_sub_le (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω) e.1)
          (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω) e.2)).trans
            (add_le_add (hN ω e.1) (hN ω e.2))
        refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h.trans (by linarith)) 2)
          (avg_le_sum hS (fun z => sq_nonneg _) e.1) ?_ (sq_nonneg _)
        exact Finset.sum_nonneg fun z _ => mul_nonneg (hS.nonneg _ _) (sq_nonneg _)
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Term (i) for one draw: the differences of `𝒮 F` and the differences of the direction. -/
theorem crudeQ2D_i_le {ς : ℝ} {kc : ℕ} (hkc : 2 ^ kc ∣ L) (ζ R : ℝ) (Y : Region .d2 L)
    (f : Wave .d2 L) :
    crudeQ2D_i ς ζ R kc P I Y f ≤
      2 * gradSum ς ζ R kc P I Y f + 648 * angleSum ς ζ R kc P I Y f := by
  have hS := (whitney_markov hkc ς Iᶜ).toIsAveragingKernel
  unfold crudeQ2D_i gradSum angleSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun Yhat _ => ?_
  have hg := integrable_gradTerm P I hkc (ς := ς) ζ R Y f Yhat
  have ha := integrable_angleTerm P I hkc (ς := ς) ζ R Y f Yhat
  have hsum : (2 * ∫ ω, gradTerm P I ς ζ R kc Y f Yhat ω
        ∂(Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I))) +
      648 * ∫ ω, angleTerm P I ς ζ R kc Y f Yhat ω
        ∂(Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)) =
      ∫ ω, (2 * gradTerm P I ς ζ R kc Y f Yhat ω + 648 * angleTerm P I ς ζ R kc Y f Yhat ω)
        ∂(Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)) := by
    rw [integral_add (hg.const_mul 2) (ha.const_mul 648), integral_const_mul, integral_const_mul]
  refine le_trans ?_ (le_of_eq hsum.symm)
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ((hg.const_mul 2).add (ha.const_mul 648)) (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  unfold gradTerm angleTerm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  have h := direction_gradient isTextureCutoff_textureCutoff hS
    (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω))
    (embedConjSpinor (extCellSpinor P I ω) (fun x => partExtHoleAmp P I f ω Yhat x τ))
    (Crude.nearSurfaceBonds .d2 L I Y (4 * ζ * R))
  refine h.trans (le_of_eq ?_)
  norm_num

end SquareTJ.Crude55
