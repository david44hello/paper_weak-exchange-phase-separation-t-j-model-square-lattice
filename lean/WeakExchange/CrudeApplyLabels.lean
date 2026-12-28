-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyBoxes
import Mathlib

/-! # Exact change of label measure to the exterior site subtype -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney
open scoped ComplexConjugate

variable {d : Dim} {L kc l : ℕ} [NeZero L] {ς : ℝ} {I : Region d L}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]


open JointState

section Change

variable {V : Type} [Fintype V] [DecidableEq V] (E : Finset V)

def upSet (E : Finset V) : Finset ↥E → Finset V :=
  Finset.map (Function.Embedding.subtype _)

def upLabel (E : Finset V) : Label ↥E → Label V := Prod.map id (upSet E)

def supported (E : Finset V) : Set (Label V) := Set.univ ×ˢ Set.range (upSet E)

omit [Fintype V] [DecidableEq V] in
lemma measurable_upSet : Measurable (upSet E) := fun _ _ => trivial

omit [Fintype V] [DecidableEq V] in
lemma measurable_upLabel : Measurable (upLabel E) :=
  measurable_id.prodMap (measurable_upSet E)

omit [Fintype V] [DecidableEq V] in
lemma count_upSet :
    (Measure.count : Measure (Finset ↥E)).map (upSet E) =
      Measure.count.restrict (Set.range (upSet E)) := by
  have h : Function.Injective (upSet E) := Finset.map_injective _
  ext s hs
  rw [Measure.map_apply (measurable_upSet E) hs, Measure.restrict_apply hs,
    Measure.count_apply (hs.preimage (measurable_upSet E)),
    Measure.count_apply (hs.inter (show MeasurableSet (Set.range (upSet E)) from trivial)),
    ← h.encard_image, Set.image_preimage_eq_inter_range]

lemma label_upLabel :
    (labelMeasure ↥E).map (upLabel E) = (labelMeasure V).restrict (supported E) := by
  unfold labelMeasure upLabel supported
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_upSet E),
    Measure.map_id, count_upSet, ← Measure.prod_restrict, Measure.restrict_univ]

def liftLabels (E : Finset V) {β : Type} (ω : β → Label ↥E) (i : β) :=
  upLabel E (ω i)

def good (E : Finset V) (β : Type) : Set (β → Label V) :=
  Set.univ.pi fun _ => supported E

variable {β : Type} [Fintype β]

omit [Fintype V] [Fintype β] [DecidableEq V] in
lemma measurable_liftLabels : Measurable (liftLabels (β := β) E) :=
  measurable_pi_iff.mpr fun i => (measurable_upLabel E).comp (measurable_pi_apply i)

lemma all_upLabel :
    (allMeasure ↥E β).map (liftLabels E) = (allMeasure V β).restrict (good E β) := by
  have : IsFiniteMeasure (labelMeasure ↥E) := HubbardTexture.labelMeasure_finite
  have : IsFiniteMeasure (labelMeasure V) := HubbardTexture.labelMeasure_finite
  unfold allMeasure good liftLabels
  rw [Measure.pi_map_pi (f := fun _ => upLabel E)
    (fun _ => (measurable_upLabel E).aemeasurable), Measure.restrict_pi_pi]
  simp only [label_upLabel]

/-- A full-site integrand vanishing on invalid flips can be integrated over
the exterior labels without any normalization factor. -/
theorem label_integral {f : (β → Label V) → ℝ} (hi : Integrable f (allMeasure V β))
    (hz : ∀ ω, ω ∉ good E β → f ω = 0) :
    Integrable (fun ω => f (liftLabels E ω)) (allMeasure ↥E β) ∧
      (∫ ω, f (liftLabels E ω) ∂allMeasure ↥E β) = ∫ ω, f ω ∂allMeasure V β := by
  have hm := (measurable_liftLabels (β := β) E).aemeasurable (μ := allMeasure ↥E β)
  have h : Integrable f ((allMeasure ↥E β).map (liftLabels E)) := by
    rw [all_upLabel]
    exact hi.mono_measure Measure.restrict_le_self
  refine ⟨h.comp_aemeasurable hm,?_⟩
  rw [← integral_map hm h.aestronglyMeasurable, all_upLabel]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hz

end Change

variable (c : Sites d L → ι) (A : Finset ι) (hE : ∀ x, x ∈ Iᶜ ↔ c x ∈ A)

include hE in
lemma part_bad (ω : Labels d L A) (hbad : ω ∉ good Iᶜ ↥A)
    (X : Region d L) (v : Cfg (Sites d L) → ℂ) :
    partAmpl c A X ω v = 0 := by
  by_contra hv
  apply hbad
  intro i _
  have hs : (ω i).2 ⊆ cellSites c X i.val := by
    by_contra hn
    exact hv (partAmpl_eq_zero_of_not_valid v i (fun h => hn h.1))
  have hs' : ∀ x ∈ (ω i).2, x ∈ Iᶜ := by
    intro x hx
    apply (hE x).mpr
    rw [(Finset.mem_filter.mp (hs hx)).2.1]
    exact i.property
  exact ⟨Set.mem_univ _,_,Finset.subtype_map_of_mem hs'⟩

include hE in
lemma field_bad (ω : Labels d L A) (hbad : ω ∉ good Iᶜ ↥A)
    (X : Region d L) (g : Sector d L) : field c A X g ω = 0 := by
  funext x
  ext j σ
  simp [field,extSpinorVec,part_bad c A hE ω hbad]

include hE in
theorem tex_lift (hL : 2^kc ∣ L) (ς : ℝ) (X : Region d L) (g : Sector d L)
    (x y : Sites d L) :
    Integrable (fun ω => tex c A I ς kc X g (liftLabels Iᶜ ω) x y) (partialLabelMeasure I ↥A) ∧
    (∫ ω, tex c A I ς kc X g (liftLabels Iᶜ ω) x y ∂partialLabelMeasure I ↥A) =
      ∫ ω, tex c A I ς kc X g ω x y ∂μ d L A := by
  refine label_integral Iᶜ (int_tex c A X g hE hL ς x y) fun ω hbad => ?_
  simp [tex,field_bad c A hE ω hbad,textureGM, textureG, avgOp,matActSpinor]

include hE in
theorem angle_lift (hL : 2^kc ∣ L) (ς : ℝ) (X : Region d L) (g : Sector d L)
    (x y : Sites d L) :
    Integrable (fun ω => angle c A I ς kc X g (liftLabels Iᶜ ω) x y) (partialLabelMeasure I ↥A) ∧
    (∫ ω, angle c A I ς kc X g (liftLabels Iᶜ ω) x y ∂partialLabelMeasure I ↥A) =
      ∫ ω, angle c A I ς kc X g ω x y ∂μ d L A := by
  refine label_integral Iᶜ (int_angle c A X g hE hL ς x y) fun ω hbad => ?_
  simp [angle,field_bad c A hE ω hbad,avgOp]

end WeakExchange.CrudeApply
