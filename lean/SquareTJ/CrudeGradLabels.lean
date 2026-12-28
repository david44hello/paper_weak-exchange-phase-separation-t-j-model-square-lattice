-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradDefs
public import SquareTJ.CrudeGradWhitney
public import WeakExchange.TypesSpin
import Mathlib

/-!
# The labels of the interior cells resolve the identity (`CrudeGradLabels`)

For two points outside of `I` the integral over the labels of the exterior cells of
`‖F_ω(x) - F_ω(y)‖²` is the same as the integral over the labels of all cells, where every
amplitude is a number (first remark in the proof of Lemma 5.2).
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open MeasureTheory
open WeakExchange CellSurface
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators ComplexConjugate

set_option linter.style.haveILetI false

variable {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]
  (c : Sites .d2 L → ι) (A : Finset ι)

/-- The amplitude of the interior labels for a vector of the interior spins. -/
def innerAmp (Y : Region .d2 L) (Φ : Cfg (Sites .d2 L) → ℂ)
    (ω : {i : ι // i ∉ A} → Label (Sites .d2 L)) : ℂ :=
  ∑ τ, conj (∏ i : {i : ι // i ∉ A}, cellVec (cellSites c Y i.1) (ω i) τ) * Φ τ

/-- The amplitude of all labels is the interior amplitude of the partial amplitude. -/
lemma ampl_factor {X Y : Region .d2 L} (hXY : ∀ z, c z ∉ A → (z ∈ X ↔ z ∈ Y))
    (ω : {i : ι // i ∈ A} → Label (Sites .d2 L)) (ω' : {i : ι // i ∉ A} → Label (Sites .d2 L))
    (Ψ : Cfg (Sites .d2 L) → ℂ) :
    ampl c X (joinSpinLabels A ω ω') Ψ =
      innerAmp c A Y (Wall.partAmpl c A X ω Ψ) ω' := by
  classical
  let T := Wall.extSpinSites c A X
  let clr : Cfg (Sites .d2 L) → Cfg (Sites .d2 L) := fun σ z => if z ∈ T then 0 else σ z
  have hsites (i : {i : ι // i ∉ A}) : cellSites c X i.1 = cellSites c Y i.1 := by
    ext z
    simp only [Body.cellSites, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun hz => not_congr (hXY z ?_)
    rw [hz]; exact i.2
  have hsplit (σ : Cfg (Sites .d2 L)) :
      ∏ i, cellVec (cellSites c X i) (joinSpinLabels A ω ω' i) σ =
        Wall.extProdVec c A X ω σ *
          ∏ i : {i : ι // i ∉ A}, cellVec (cellSites c Y i.1) (ω' i) σ := by
    rw [← Equiv.prod_comp (Equiv.sumCompl (· ∈ A)), Fintype.prod_sum_type]
    congr 1
    · unfold Wall.extProdVec
      exact Finset.prod_congr rfl fun i _ => by simp [i.2]
    · exact Finset.prod_congr rfl fun i _ => by simp [i.2, hsites i]
  have hclr (σ : Cfg (Sites .d2 L)) :
      ∏ i : {i : ι // i ∉ A}, cellVec (cellSites c Y i.1) (ω' i) σ =
        ∏ i : {i : ι // i ∉ A}, cellVec (cellSites c Y i.1) (ω' i) (clr σ) := by
    refine Finset.prod_congr rfl fun i _ => cellVec_agrees' _ _ _ _ fun z hz => ?_
    have hzi : c z = i.1 := (Finset.mem_filter.mp hz).2.1
    have hzT : z ∉ T := fun h => i.2 (hzi ▸ (Wall.mem_extSpinSites_iff.mp h).1)
    simp [clr, hzT]
  unfold ampl innerAmp
  calc _ = ∑ σ, ∑ τ, if τ = clr σ then
        conj (∏ i : {i : ι // i ∉ A}, cellVec (cellSites c Y i.1) (ω' i) τ) *
          (conj (Wall.extProdVec c A X ω σ) * Ψ σ) else 0 := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_ite_eq' Finset.univ (clr σ)]
        simp only [Finset.mem_univ, ite_true]
        rw [hsplit σ, map_mul, hclr σ]
        ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        unfold Wall.partAmpl Wall.partialInner
        by_cases h0 : ∀ z ∈ Wall.extSpinSites c A X, τ z = 0
        · rw [ite_eq_left h0, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          have hiff : τ = clr σ ↔ ∀ z, z ∉ Wall.extSpinSites c A X → σ z = τ z := by
            constructor
            · rintro rfl z hz; simp [clr, T, hz]
            · intro h; funext z
              by_cases hz : z ∈ Wall.extSpinSites c A X
              · simp [clr, T, hz, h0 z hz]
              · simp [clr, T, hz, h z hz]
          by_cases h : ∀ z, z ∉ Wall.extSpinSites c A X → σ z = τ z
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, mul_zero]
        · rw [ite_eq_right h0, mul_zero]
          refine Finset.sum_eq_zero fun σ _ => ite_eq_right fun h => h0 fun z hz => ?_
          rw [h]; simp [clr, T, hz]

/-- The amplitude of all labels at one position of the hole, times the direction of its cell. -/
def fullVec (Y : Region .d2 L) (g : CrudeApply.Sector .d2 L) (x : Sites .d2 L) (j : Fin 2)
    (ω : ι → Label (Sites .d2 L)) : ℂ :=
  conj (dirVec (ω (c x)).1 j) * ampl c (insert x Y) ω (g x)

lemma measurable_fullVec {Y : Region .d2 L} {g : CrudeApply.Sector .d2 L} (hg : IsHoleFamily Y g)
    (x : Sites .d2 L) (j : Fin 2) : Measurable (fullVec c Y g x j) := by
  have h1 : Measurable fun ω : ι → Label (Sites .d2 L) => ampl c (insert x Y) ω (g x) := by
    have h := Wall.measurable_partAmpl_apply c (Finset.univ : Finset ι) (insert x Y) (g x)
      (fun _ => 0)
    have hr : Measurable fun (ω : ι → Label (Sites .d2 L)) (i : ↥(Finset.univ : Finset ι)) =>
        ω i.1 := measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
    have he : (fun ω : ι → Label (Sites .d2 L) => ampl c (insert x Y) ω (g x)) = fun ω =>
        Wall.partAmpl c Finset.univ (insert x Y) (fun i => ω i.1) (g x) (fun _ => 0) :=
      funext fun ω =>
        (Wall.partAmpl_univ_eq_ampl c (insert x Y) (fun i => ω i.1) (g x) (hg.2 x)).1.symm
    rw [he]
    exact h.comp hr
  exact (Complex.continuous_conj.measurable.comp ((measurable_pi_apply j).comp
    (measurable_dirVec.comp (measurable_fst.comp (measurable_pi_apply (c x)))))).mul h1

lemma norm_dirVec_le (z : Dir) (j : Fin 2) : ‖dirVec z j‖ ≤ 1 := by
  have h := Wall.dirVec_norm_sq_sum z
  have h1 := Finset.single_le_sum (f := fun j : Fin 2 => ‖dirVec z j‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ j)
  rw [h] at h1
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp h1

lemma integrable_vecDiff {Y : Region .d2 L} {g : CrudeApply.Sector .d2 L}
    (hg : IsHoleFamily Y g) (x y : Sites .d2 L) (j : Fin 2) :
    Integrable (fun ω => ‖fullVec c Y g x j ω - fullVec c Y g y j ω‖ ^ 2)
      (allMeasure (Sites .d2 L) ι) := by
  have hx := (integral_ampl c (insert x Y) (g x) (hg.2 x)).1
  have hy := (integral_ampl c (insert y Y) (g y) (hg.2 y)).1
  refine ((hx.add hy).const_mul 2).mono' (((measurable_fullVec c hg x j).sub
    (measurable_fullVec c hg y j)).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change _ ≤ 2 * (‖ampl c (insert x Y) ω (g x)‖ ^ 2 + ‖ampl c (insert y Y) ω (g y)‖ ^ 2)
  have hb (z : Sites .d2 L) : ‖fullVec c Y g z j ω‖ ≤ ‖ampl c (insert z Y) ω (g z)‖ := by
    unfold fullVec
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_dirVec_le _ _)
  have h1 := (norm_sub_le (fullVec c Y g x j ω) (fullVec c Y g y j ω)).trans
    (add_le_add (hb x) (hb y))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖ampl c (insert x Y) ω (g x)‖ - ‖ampl c (insert y Y) ω (g y)‖)]

/-- **The interior labels resolve the identity**: for two exterior points the integral over the
exterior labels is an integral over all labels. -/
theorem diff_eq_full {Y : Region .d2 L} {g : CrudeApply.Sector .d2 L} (hg : IsHoleFamily Y g)
    {x y : Sites .d2 L} (hx : c x ∈ A) (hy : c y ∈ A) :
    (∫ ω, ‖CrudeApply.field c A Y g ω x - CrudeApply.field c A Y g ω y‖ ^ 2
        ∂CrudeApply.μ .d2 L A) =
      ∫ ω, ∑ j : Fin 2, ‖fullVec c Y g x j ω - fullVec c Y g y j ω‖ ^ 2
        ∂allMeasure (Sites .d2 L) ι := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Label (Sites .d2 L)) (· ∈ A)
  haveI : IsFiniteMeasure (labelMeasure (Sites .d2 L)) :=
    HubbardTexture.labelMeasure_finite
  let h : (ι → Label (Sites .d2 L)) → ℝ :=
    fun ω => ∑ j : Fin 2, ‖fullVec c Y g x j ω - fullVec c Y g y j ω‖ ^ 2
  have hint : Integrable h (allMeasure (Sites .d2 L) ι) :=
    integrable_finsetSum _ fun j _ => integrable_vecDiff c hg x y j
  have hmp : MeasurePreserving e (allMeasure (Sites .d2 L) ι)
      ((allMeasure (Sites .d2 L) {i : ι // i ∈ A}).prod
        (allMeasure (Sites .d2 L) {i : ι // i ∉ A})) := by
    have h0 := measurePreserving_piEquivPiSubtypeProd
      (fun _ : ι => labelMeasure (Sites .d2 L)) (· ∈ A)
    unfold allMeasure
    convert h0
  have h1 : ∫ ω, h ω ∂allMeasure (Sites .d2 L) ι =
      ∫ q, h (e.symm q) ∂((allMeasure (Sites .d2 L) {i : ι // i ∈ A}).prod
        (allMeasure (Sites .d2 L) {i : ι // i ∉ A})) := by
    rw [← hmp.integral_comp e.measurableEmbedding]
    simp only [MeasurableEquiv.symm_apply_apply]
  have hint2 : Integrable (fun q => h (e.symm q))
      ((allMeasure (Sites .d2 L) {i : ι // i ∈ A}).prod
        (allMeasure (Sites .d2 L) {i : ι // i ∉ A})) := by
    refine (hmp.integrable_comp_emb e.measurableEmbedding).mp ?_
    refine hint.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  haveI : SFinite (allMeasure (Sites .d2 L) {i : ι // i ∉ A}) := by
    unfold allMeasure; infer_instance
  haveI : SFinite (allMeasure (Sites .d2 L) {i : ι // i ∈ A}) := by
    unfold allMeasure; infer_instance
  change _ = ∫ ω, h ω ∂allMeasure (Sites .d2 L) ι
  rw [h1, integral_prod _ hint2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  -- the vectors of the interior spins
  let Φ (j : Fin 2) : Cfg (Sites .d2 L) → ℂ := fun τ =>
    Wall.extSpinorVec c A Y ω (g x) x j τ - Wall.extSpinorVec c A Y ω (g y) y j τ
  have hXY {z : Sites .d2 L} (hz : c z ∈ A) (w : Sites .d2 L) (hw : c w ∉ A) :
      w ∈ insert z Y ↔ w ∈ Y := by
    rw [Finset.mem_insert, or_iff_right]
    rintro rfl
    exact hw hz
  have hfull {z : Sites .d2 L} (hz : c z ∈ A) (j : Fin 2)
      (ω' : {i : ι // i ∉ A} → Label (Sites .d2 L)) :
      fullVec c Y g z j (e.symm (ω, ω')) =
        innerAmp c A Y (Wall.extSpinorVec c A Y ω (g z) z j) ω' := by
    change fullVec c Y g z j (joinSpinLabels A ω ω') = _
    unfold fullVec
    rw [ampl_factor c A (hXY hz) ω ω', joinSpinLabels_of_mem _ _ _ hz]
    unfold innerAmp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Wall.extSpinorVec, dite_eq_left hz]
    ring
  have hsub (j : Fin 2) (ω' : {i : ι // i ∉ A} → Label (Sites .d2 L)) :
      fullVec c Y g x j (e.symm (ω, ω')) - fullVec c Y g y j (e.symm (ω, ω')) =
        innerAmp c A Y (Φ j) ω' := by
    rw [hfull hx, hfull hy]
    unfold innerAmp
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun τ _ => (mul_sub _ _ _).symm
  have hE (z : Sites .d2 L) : z ∈ Wall.extRegion c A ↔ c z ∈ A := Wall.mem_extRegion_iff
  have hdum {z : Sites .d2 L} (j : Fin 2) :
      Dummy (Wall.extRegion c A ∪ Y) (Wall.extSpinorVec c A Y ω (g z) z j) := by
    intro τ hτ
    unfold Wall.extSpinorVec
    split_ifs with hz
    · obtain ⟨w, hw, hne⟩ := hτ
      rw [Wall.dummy_partAmpl (hg.2 z) τ ⟨w, ?_, hne⟩, mul_zero]
      rcases Finset.mem_union.mp hw with h' | h'
      · exact Finset.mem_union_left _ h'
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h')
    · rfl
  have hΦ (j : Fin 2) : Dummy (Wall.extRegion c A ∪ Y) (Φ j) := fun τ hτ => by
    change _ - _ = _
    rw [hdum j τ hτ, hdum j τ hτ, sub_zero]
  have hres (j : Fin 2) :
      Integrable (fun ω' => ‖innerAmp c A Y (Φ j) ω'‖ ^ 2)
        (allMeasure (Sites .d2 L) {i : ι // i ∉ A}) ∧
      (∫ ω', ‖innerAmp c A Y (Φ j) ω'‖ ^ 2 ∂allMeasure (Sites .d2 L) {i : ι // i ∉ A}) =
        sqn (Φ j) := by
    obtain ⟨hi, hv⟩ := integral_ampl_cellsI_inner (cell := c) (E := Wall.extRegion c A)
      (cellsE := A) hE Y (hΦ j) (hΦ j)
    have hsq (w : ℂ) : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    simp only [hsq] at hi hv
    refine ⟨?_, ?_⟩
    · refine hi.re.congr (Filter.Eventually.of_forall fun ω' => ?_)
      simp only [RCLike.re_to_complex, Complex.ofReal_re]
      rfl
    · rw [integral_complex_ofReal] at hv
      have hv' : ((∫ ω', ‖innerAmp c A Y (Φ j) ω'‖ ^ 2
          ∂allMeasure (Sites .d2 L) {i : ι // i ∉ A} : ℝ) : ℂ) = ((sqn (Φ j) : ℝ) : ℂ) := by
        refine hv.trans ?_
        unfold sqn
        push_cast
        rfl
      exact Complex.ofReal_injective hv'
  have hh (ω' : {i : ι // i ∉ A} → Label (Sites .d2 L)) :
      h (e.symm (ω, ω')) = ∑ j : Fin 2, ‖innerAmp c A Y (Φ j) ω'‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [hsub]
  simp only [hh]
  rw [integral_finsetSum _ fun j _ => (hres j).1]
  simp only [(hres _).2]
  simp only [CrudeApply.field, PiLp.norm_sq_eq_of_L2, PiLp.sub_apply]
  rfl

variable {p l : ℕ} [NeZero p]

/-- `diffAt` as an integral over the labels of all cells. -/
theorem diffAt_eq_full (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L)
    {x y : Sites .d2 L} (hx : Statements2D.partCellOf P x ∈ Statements2D.partExtCells P I)
    (hy : Statements2D.partCellOf P y ∈ Statements2D.partExtCells P I) :
    diffAt P I f x y = ∑ Y : Region .d2 L,
      ∫ ω, ∑ j : Fin 2,
        ‖fullVec (Statements2D.partCellOf P) Y
            (CrudeApply.sector (Statements2D.waveToComplex f) Y) x j ω -
          fullVec (Statements2D.partCellOf P) Y
            (CrudeApply.sector (Statements2D.waveToComplex f) Y) y j ω‖ ^ 2
        ∂allMeasure (Sites .d2 L) (CellSurface.CellIndex .d2 p) := by
  simp only [diffAt, CrudeApply.total, Finset.univ_unique, Finset.sum_singleton]
  exact Finset.sum_congr rfl fun Y _ =>
    diff_eq_full _ _ (CrudeApply.sector_valid (Statements2D.waveToComplex f) Y) hx hy

end SquareTJ.CrudeGrad
