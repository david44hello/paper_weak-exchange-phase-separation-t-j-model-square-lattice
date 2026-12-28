-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55TermI
import Mathlib

/-!
# The near-surface energy of a covered region (`SquareTJ.Prop61FrameSplit`)

`crudeQ2D` in a region is at most the sum over the parts of any cover of the region.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (holeVec)
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators ComplexConjugate

variable {L : ℕ} [NeZero L] {p l : ℕ} [NeZero p] {κ : Type*}

lemma sum_le_cover {ε : Type*} [DecidableEq ε] (s : Finset κ) {B : Finset ε} {B' : κ → Finset ε}
    (hB : ∀ e ∈ B, ∃ k ∈ s, e ∈ B' k) {g : ε → ℝ} (hg : ∀ e, 0 ≤ g e) :
    ∑ e ∈ B, g e ≤ ∑ k ∈ s, ∑ e ∈ B' k, g e := by
  calc ∑ e ∈ B, g e ≤ ∑ e ∈ B, ∑ k ∈ s, if e ∈ B' k then g e else 0 := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨k, hk, hek⟩ := hB e he
        refine le_trans (le_of_eq (ite_eq_left hek).symm)
          (Finset.single_le_sum (f := fun k => if e ∈ B' k then g e else 0) (fun k _ => ?_) hk)
        split_ifs
        · exact hg e
        · exact le_rfl
    _ = ∑ k ∈ s, ∑ e ∈ B, if e ∈ B' k then g e else 0 := Finset.sum_comm
    _ ≤ _ := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun e he => (Finset.mem_filter.mp he).2) fun e _ _ => hg e

/-- Integrand of term (i). -/
def texTerm (P : PartDraw .d2 L p l) (I : Region .d2 L) (ς ζ R : ℝ) (kc : ℕ) (Y : Region .d2 L)
    (f : Wave .d2 L) (X : Finset (Sites .d2 L))
    (ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I)) : ℝ :=
  ∑ τ : Cfg (Sites .d2 L), ∑ e ∈ Crude.nearSurfaceBonds .d2 L I Y (4 * ζ * R),
    ‖directionG textureCutoff Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ)
        (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω))
        (embedConjSpinor (extCellSpinor P I ω) (fun x => partExtHoleAmp P I f ω X x τ)) e.1 -
      directionG textureCutoff Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ)
        (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω))
        (embedConjSpinor (extCellSpinor P I ω) (fun x => partExtHoleAmp P I f ω X x τ)) e.2‖ ^ 2

lemma measurable_textureMat (i j : Fin 2) :
    Measurable fun N => textureMat textureCutoff N i j := by
  have hc : Continuous textureCutoff := by unfold textureCutoff; fun_prop
  have ht := hc.measurable.comp (measurable_id (α := BlochDir)).norm
  simp only [textureMat_eq_conjPauli_sum, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul]
  refine Measurable.add ((Complex.continuous_ofReal.measurable.comp
    (ht.div_const 2)).mul measurable_const) ?_
  refine Finset.measurable_sum _ fun a _ => ?_
  exact (Complex.continuous_ofReal.measurable.comp (ht.mul
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) a).measurable.div
    ((measurable_id (α := BlochDir)).norm.const_mul 2)))).mul measurable_const

variable (P : PartDraw .d2 L p l) (I : Region .d2 L)

lemma integrable_texTerm {ς : ℝ} {kc : ℕ} (hkc : 2 ^ kc ∣ L) (ζ R : ℝ) (Y : Region .d2 L)
    (f : Wave .d2 L) (X : Finset (Sites .d2 L)) :
    Integrable (texTerm P I ς ζ R kc Y f X)
      (Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)) := by
  have hS := (whitney_markov hkc ς Iᶜ).toIsAveragingKernel
  have hmG : ∀ (τ : Cfg (Sites .d2 L)) (x : Sites .d2 L) (i : Fin 2),
      Measurable fun ω : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) =>
        (directionG textureCutoff Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ)
          (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω))
          (embedConjSpinor (extCellSpinor P I ω)
            (fun x => partExtHoleAmp P I f ω X x τ)) x).ofLp i := fun τ x i => by
    unfold directionG
    simp only [matActSpinor_apply, smul_eq_mul]
    exact Finset.measurable_sum _ fun j _ =>
      ((measurable_textureMat i j).comp (measurable_wideBlochDir P I _ _ x)).mul
        (measurable_avg_embed P I _ f X τ x j)
  have hmeas : Measurable (texTerm P I ς ζ R kc Y f X) := by
    unfold texTerm
    refine Finset.measurable_sum _ fun τ _ => Finset.measurable_sum _ fun e _ => ?_
    simp_rw [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply]
    exact Finset.measurable_sum _ fun j _ => ((hmG τ e.1 j).sub (hmG τ e.2 j)).norm.pow_const _
  have hg := integrable_gradTerm P I hkc (ς := ς) ζ R Y f X
  have ha := integrable_angleTerm P I hkc (ς := ς) ζ R Y f X
  refine ((hg.const_mul 2).add (ha.const_mul 648)).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  have h0 : 0 ≤ texTerm P I ς ζ R kc Y f X ω :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_of_nonneg h0]
  change texTerm P I ς ζ R kc Y f X ω ≤
    2 * gradTerm P I ς ζ R kc Y f X ω + 648 * angleTerm P I ς ζ R kc Y f X ω
  unfold texTerm gradTerm angleTerm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  have h := direction_gradient isTextureCutoff_textureCutoff hS
    (wideBlochDir Iᶜ (wideRadius2D ς ζ R I) (extCellSpinor P I ω))
    (embedConjSpinor (extCellSpinor P I ω) (fun x => partExtHoleAmp P I f ω X x τ))
    (Crude.nearSurfaceBonds .d2 L I Y (4 * ζ * R))
  refine h.trans (le_of_eq ?_)
  norm_num

lemma hopBond_nonneg' (ς ζ R : ℝ) (kc : ℕ) (f : Wave .d2 L) (x y : Sites .d2 L) :
    0 ≤ hopBond ς ζ R kc P I f x y := by
  unfold hopBond
  refine Finset.sum_nonneg fun X _ => ?_
  split_ifs
  · exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

/-- **The near-surface energy of a covered region.** -/
theorem crudeQ2D_cover {ς : ℝ} {kc : ℕ} (hkc : 2 ^ kc ∣ L) (ζ R : ℝ) (s : Finset κ)
    {Y : Region .d2 L} {Z : κ → Region .d2 L} (hY : ∀ x ∈ Y, ∃ k ∈ s, x ∈ Z k) (f : Wave .d2 L) :
    crudeQ2D ς ζ R kc P I Y f ≤ ∑ k ∈ s, crudeQ2D ς ζ R kc P I (Z k) f := by
  have hlay : ∀ m : ℝ, ∀ x ∈ Crude.crudeLayer .d2 I Y m,
      ∃ k ∈ s, x ∈ Crude.crudeLayer .d2 I (Z k) m := fun m x hx => by
    have h := Crude.mem_crudeLayer_iff.mp hx
    obtain ⟨k, hk, hxk⟩ := hY x h.1
    exact ⟨k, hk, Crude.mem_crudeLayer_iff.mpr ⟨hxk, h.2⟩⟩
  have h1 : crudeQ2D_i ς ζ R kc P I Y f ≤ ∑ k ∈ s, crudeQ2D_i ς ζ R kc P I (Z k) f := by
    change (∑ X : Finset (Sites .d2 L), ∫ ω, texTerm P I ς ζ R kc Y f X ω ∂_) ≤
      ∑ k ∈ s, ∑ X : Finset (Sites .d2 L), ∫ ω, texTerm P I ς ζ R kc (Z k) f X ω ∂_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun X _ => ?_
    have hint := fun k => integrable_texTerm P I hkc (ς := ς) ζ R (Z k) f X
    refine le_trans ?_ (le_of_eq (integral_finsetSum s fun k _ => hint k))
    refine integral_mono (integrable_texTerm P I hkc ζ R Y f X)
      (integrable_finsetSum s fun k _ => hint k) fun ω => ?_
    dsimp only
    unfold texTerm
    rw [Finset.sum_comm (s := s)]
    refine Finset.sum_le_sum fun τ _ => sum_le_cover s (fun e he => ?_) fun e => sq_nonneg _
    have h := Finset.mem_filter.mp he
    obtain ⟨k, hk, hek⟩ := hlay _ _ h.2
    exact ⟨k, hk, Finset.mem_filter.mpr ⟨h.1, hek⟩⟩
  have hii : ∀ Y' : Region .d2 L, crudeQ2D_ii ς ζ R kc P I Y' f =
      ∑ e ∈ Crude.boundaryBondsIn .d2 L I Y', hopBond ς ζ R kc P I f e.1 e.2 := fun Y' => by
    unfold crudeQ2D_ii hopBond
    exact Finset.sum_comm
  have h2 : crudeQ2D_ii ς ζ R kc P I Y f ≤ ∑ k ∈ s, crudeQ2D_ii ς ζ R kc P I (Z k) f := by
    simp only [hii]
    refine sum_le_cover s (fun e he => ?_) fun e => hopBond_nonneg' P I ς ζ R kc f e.1 e.2
    have h := Finset.mem_filter.mp he
    obtain ⟨k, hk, hek⟩ := hY _ h.2
    exact ⟨k, hk, Finset.mem_filter.mpr ⟨h.1, hek⟩⟩
  have h3 : crudeQ2D_iii ζ R I Y f ≤ ∑ k ∈ s, crudeQ2D_iii ζ R I (Z k) f := by
    unfold crudeQ2D_iii
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg R)
    unfold occupation
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun η _ => ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hsub : holes η ∩ Crude.crudeLayer .d2 I Y (5 * ζ * R) ⊆
        s.biUnion fun k => holes η ∩ Crude.crudeLayer .d2 I (Z k) (5 * ζ * R) := fun x hx => by
      have h := Finset.mem_inter.mp hx
      obtain ⟨k, hk, hxk⟩ := hlay _ x h.2
      exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_inter.mpr ⟨h.1, hxk⟩⟩
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  unfold crudeQ2D
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  exact add_le_add (add_le_add h1 h2) h3

end SquareTJ.Prop61Frame
