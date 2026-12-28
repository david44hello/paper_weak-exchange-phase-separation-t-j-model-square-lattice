-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradLongCut
public import SquareTJ.CrudeGradLongLayer
public import SquareTJ.CrudeGradEnergy
public import SquareTJ.Large31Bridge
import Mathlib

/-!
# From the draws of the partition to the shifts of one mesh (`CrudeGradLongDraw`)

`LongMesh` is Lemma 5.2 in the mean over the shifts, for every rectangular mesh, with the labels
numbered by the cells of the mesh. `longMean_of_mesh` proves `LongMean` from it.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Spin (Label)
open HubbardDoping.Body (allMeasure IsHoleFamily)
open HubbardPlane (T2)
open scoped BigOperators

section Reindex
variable {L : ℕ} [NeZero L] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The integral over all labels does not depend on the numbering of the cells. The numbering may
leave out some names. -/
theorem full_reindex (c : Sites .d2 L → ι) {ψ : ι → κ} (hψ : Function.Injective ψ)
    {Y : Region .d2 L} {g : CrudeApply.Sector .d2 L} (hg : IsHoleFamily Y g) (x y : Sites .d2 L) :
    (∫ ω, ∑ j : Fin 2, ‖fullVec (ψ ∘ c) Y g x j ω - fullVec (ψ ∘ c) Y g y j ω‖ ^ 2
        ∂allMeasure (Sites .d2 L) κ) =
      ∫ ω, ∑ j : Fin 2, ‖fullVec c Y g x j ω - fullVec c Y g y j ω‖ ^ 2
        ∂allMeasure (Sites .d2 L) ι := by
  have hm (z : Sites .d2 L) : (ψ ∘ c) z ∈ (Finset.univ : Finset ι).image ψ :=
    Finset.mem_image_of_mem ψ (Finset.mem_univ (c z))
  exact (diff_eq_full (ψ ∘ c) (Finset.univ.image ψ) hg (hm x) (hm y)).symm.trans
    ((integral_reindex c Finset.univ hψ Y g x y).trans
      (diff_eq_full c Finset.univ hg (Finset.mem_univ _) (Finset.mem_univ _)))

end Reindex

variable {L : ℕ} [NeZero L] {p l : ℕ} [NeZero p]

/-- `cutDiff` for the cells of a mesh with the shift `v`. -/
def meshDiff [Flex.Mesh] (l : ℕ) (v : T2 L) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (x y : Sites .d2 L) : ℝ :=
  ∑ Y : Region .d2 L, ∫ ω, ∑ j : Fin 2,
    ‖fullVec (Flex.cellIdx (d := 2) l v) Y (cutSector χ f Y) x j ω -
      fullVec (Flex.cellIdx (d := 2) l v) Y (cutSector χ f Y) y j ω‖ ^ 2
    ∂allMeasure (T2 L) (T2 L)

/-- The differences for one draw are the differences for its mesh and its shift. -/
theorem cutDiff_mesh (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l)
    (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (x y : Sites .d2 L) :
    cutDiff P χ f x y = @meshDiff L _ (drawMesh hp P) l (drawShift hp P) χ f x y := by
  have h (Y : Region .d2 L) := full_reindex (partCellOf P) (ψ := drawNum p L) (pad_injective hp)
    (cutSector_valid χ f Y) x y
  rw [drawCell_eq hp h2l P] at h
  exact Finset.sum_congr rfl fun Y _ => (h Y).symm

/-- **The mean over the draws from the sum over the shifts of every mesh.** -/
theorem cut_mean_le (hp : CellParams L p l) (h2l : 2 * l ≤ L) (χ : Sites .d2 L → ℝ)
    (f : Wave .d2 L) (w : Sites .d2 L) (B : ℝ)
    (h : ∀ M : Flex.Mesh, ∑ v : T2 L, ∑ z, @meshDiff L _ M l v χ f (z + w) z ≤ (L : ℝ) ^ 2 * B) :
    (uniformLaw (PartDraw .d2 L p l)).mean (fun P => ∑ z, cutDiff P χ f (z + w) z) ≤ B := by
  have e : (fun P : PartDraw .d2 L p l => ∑ z, cutDiff P χ f (z + w) z) = fun P =>
      ∑ z, @meshDiff L _ (drawMesh hp P) l (drawShift hp P) χ f (z + w) z := by
    funext P
    exact Finset.sum_congr rfl fun z _ => cutDiff_mesh hp h2l P χ f (z + w) z
  rw [e]
  exact Large31.draw_mean_le hp
    (fun M v => ∑ z, @meshDiff L _ M l v χ f (z + w) z) B h

/-- **Lemma 5.2 in the mean over the shifts of one mesh**, for the family with the cut-off. It has
no draws in it, and the energy and the weight are those of the family. -/
def LongMesh : Prop :=
  ∃ C₃ C : ℝ, 2 ≤ C₃ ∧ 0 < C ∧ ∃ l₀ : ℕ, ∀ [Flex.Mesh] (l s L : ℕ) [NeZero L],
    l₀ ≤ l → C₃ * l ≤ s → C₃ * s ≤ L →
    ∀ χ : Sites .d2 L → ℝ, (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (f : Wave .d2 L) (a : Fin Dim.d2.toNat),
      ∑ v : T2 L, ∑ z, meshDiff l v χ f (z + axis a s) z ≤
        (L : ℝ) ^ 2 * (C * (s : ℝ) ^ 2 *
          ((1 + (l : ℝ) ^ ((1 : ℝ) / 10) * (l : ℝ) ^ 2 / s) *
              (Large31.kinG (fun Y => cutSector χ f Y) +
              kinetic .d2 (thicken .d2 (C₃ * l) (Finset.univ.filter fun x => χ x ≠ 0)) f) +
            (1 / ((s : ℝ) * (l : ℝ) ^ 3) + 1 / (l : ℝ) ^ 5) *
              Large31.holeG (fun Y => cutSector χ f Y)))

/-- **`LongMean` from the statement for every mesh.** -/
theorem longMean_of_mesh (h : LongMesh) : LongMean := by
  obtain ⟨C₃, C, hC₃, hC, l₀, h⟩ := h
  refine ⟨C₃, C, by linarith, hC, max l₀ 1, ?_⟩
  intro l s p L _ _ hl hls hsL hp χ hχ f a
  have hl1 : 1 ≤ l := (le_max_right _ _).trans hl
  have hlr : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hs : 2 * (l : ℝ) ≤ s := by nlinarith
  have hL : 4 * (l : ℝ) ≤ L := by nlinarith
  have hL4 : 4 * l ≤ L := by exact_mod_cast hL
  refine cut_mean_le hp (by omega) χ f (axis a s) _ fun M => ?_
  have h1 := @h M l s L _ ((le_max_left _ _).trans hl) hls hsL χ hχ f a
  rw [kinG_cut (by omega) χ f, holeG_cut χ f] at h1
  exact h1

end SquareTJ.CrudeGrad
