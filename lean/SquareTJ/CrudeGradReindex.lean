-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradLabels
import Mathlib

/-!
# Another numbering of the cells (`CrudeGradReindex`)

The cells of a draw are numbered by `CellIndex`, and those of a mesh by sites of the torus. The
integral over the exterior labels does not depend on the numbering.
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

variable {L : ℕ} [NeZero L] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (c : Sites .d2 L → ι) (A : Finset ι) {φ : ι → κ} (hφ : Function.Injective φ)

/-- The exterior cells in the two numberings. -/
def cellEquiv : ↥A ≃ ↥(A.image φ) :=
  Equiv.ofBijective (fun i => ⟨φ i.1, Finset.mem_image_of_mem φ i.2⟩)
    ⟨fun i j h => Subtype.ext (hφ (congrArg Subtype.val h)), fun j => by
      obtain ⟨i, hi, hj⟩ := Finset.mem_image.mp j.2
      exact ⟨⟨i, hi⟩, Subtype.ext hj⟩⟩

omit [NeZero L] [Fintype ι] [DecidableEq ι] [Fintype κ] in
include hφ in
lemma mem_image_iff (x : Sites .d2 L) : φ (c x) ∈ A.image φ ↔ c x ∈ A :=
  hφ.mem_finset_image

/-- The labels in the first numbering. -/
def pullLabel (ω : CrudeApply.Labels .d2 L (A.image φ)) : CrudeApply.Labels .d2 L A :=
  fun i => ω (cellEquiv A hφ i)

lemma partAmpl_reindex (X : Region .d2 L) (ω : CrudeApply.Labels .d2 L (A.image φ))
    (Ψ : Cfg (Sites .d2 L) → ℂ) :
    Wall.partAmpl (φ ∘ c) (A.image φ) X ω Ψ = Wall.partAmpl c A X (pullLabel A hφ ω) Ψ := by
  have h1 : Wall.extSpinSites (φ ∘ c) (A.image φ) X = Wall.extSpinSites c A X := by
    ext z
    rw [Wall.mem_extSpinSites_iff, Wall.mem_extSpinSites_iff]
    exact and_congr_left fun _ => mem_image_iff c A hφ z
  have h2 : Wall.extProdVec (φ ∘ c) (A.image φ) X ω =
      Wall.extProdVec c A X (pullLabel A hφ ω) := by
    funext σ
    unfold Wall.extProdVec
    rw [← Equiv.prod_comp (cellEquiv A hφ)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hs : Body.cellSites (φ ∘ c) X (cellEquiv A hφ i).1 = Body.cellSites c X i.1 := by
      ext z
      simp only [Body.cellSites, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_left fun _ => hφ.eq_iff
    rw [hs]
    rfl
  unfold Wall.partAmpl
  rw [h1, h2]

lemma field_reindex (Y : Region .d2 L) (g : CrudeApply.Sector .d2 L)
    (ω : CrudeApply.Labels .d2 L (A.image φ)) (x : Sites .d2 L) :
    CrudeApply.field (φ ∘ c) (A.image φ) Y g ω x =
      CrudeApply.field c A Y g (pullLabel A hφ ω) x := by
  ext j τ
  simp only [CrudeApply.field, Wall.extSpinorVec]
  by_cases hx : c x ∈ A
  · have hx' : (φ ∘ c) x ∈ A.image φ := (mem_image_iff c A hφ x).mpr hx
    rw [dite_eq_left hx, dite_eq_left hx', partAmpl_reindex c A hφ]
    rfl
  · have hx' : (φ ∘ c) x ∉ A.image φ := mt (mem_image_iff c A hφ x).mp hx
    rw [dite_eq_right hx, dite_eq_right hx']

include hφ in
/-- The integral does not depend on the numbering of the cells. -/
theorem integral_reindex (Y : Region .d2 L) (g : CrudeApply.Sector .d2 L) (x y : Sites .d2 L) :
    (∫ ω, ‖CrudeApply.field (φ ∘ c) (A.image φ) Y g ω x -
        CrudeApply.field (φ ∘ c) (A.image φ) Y g ω y‖ ^ 2 ∂CrudeApply.μ .d2 L (A.image φ)) =
      ∫ ω, ‖CrudeApply.field c A Y g ω x - CrudeApply.field c A Y g ω y‖ ^ 2
        ∂CrudeApply.μ .d2 L A := by
  haveI : IsFiniteMeasure (labelMeasure (Sites .d2 L)) := HubbardTexture.labelMeasure_finite
  let e := MeasurableEquiv.piCongrLeft (fun _ : ↥(A.image φ) => Label (Sites .d2 L))
    (cellEquiv A hφ)
  have hmp : MeasurePreserving e (CrudeApply.μ .d2 L A) (CrudeApply.μ .d2 L (A.image φ)) :=
    measurePreserving_piCongrLeft (fun _ : ↥(A.image φ) => labelMeasure (Sites .d2 L))
      (cellEquiv A hφ)
  rw [← hmp.integral_comp e.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have hp : pullLabel A hφ (e ω) = ω := by
    funext i
    exact Equiv.piCongrLeft_apply_apply (fun _ : ↥(A.image φ) => Label (Sites .d2 L))
      (cellEquiv A hφ) ω i
  dsimp only
  rw [field_reindex c A hφ, field_reindex c A hφ, hp]

variable {p l : ℕ} [NeZero p]

/-- `diffAt` as an integral over the labels of all cells, for any numbering of the cells. -/
theorem diffAt_eq_numbered (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L)
    {ψ : CellIndex .d2 p → κ} (hψ : Function.Injective ψ) {x y : Sites .d2 L}
    (hx : Statements2D.partCellOf P x ∈ Statements2D.partExtCells P I)
    (hy : Statements2D.partCellOf P y ∈ Statements2D.partExtCells P I) :
    diffAt P I f x y = ∑ Y : Region .d2 L,
      ∫ ω, ∑ j : Fin 2,
        ‖fullVec (ψ ∘ Statements2D.partCellOf P) Y
            (CrudeApply.sector (Statements2D.waveToComplex f) Y) x j ω -
          fullVec (ψ ∘ Statements2D.partCellOf P) Y
            (CrudeApply.sector (Statements2D.waveToComplex f) Y) y j ω‖ ^ 2
        ∂allMeasure (Sites .d2 L) κ := by
  simp only [diffAt, CrudeApply.total, Finset.univ_unique, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun Y _ => ?_
  refine (integral_reindex _ _ hψ Y _ x y).symm.trans ?_
  exact diff_eq_full _ _ (CrudeApply.sector_valid (Statements2D.waveToComplex f) Y)
    ((mem_image_iff _ _ hψ x).mpr hx) ((mem_image_iff _ _ hψ y).mpr hy)

end SquareTJ.CrudeGrad
