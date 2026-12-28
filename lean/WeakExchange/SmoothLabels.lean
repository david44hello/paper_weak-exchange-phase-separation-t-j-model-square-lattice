-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SmoothSplit
public import WeakExchange.Types
import Mathlib

/-! # The smooth exchange windows in the conditional label estimate -/

@[expose] public section
noncomputable section
namespace WeakExchange.SpinMeasurementSetup
open HubbardCoexistence HubbardCoexistence.Phys HubbardCoexistence.Phys.Measurement Reading

variable {d : Dim} {L : ℕ} [NeZero L] {τ : ℝ} {ι κ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The measured cells are actual fibers of the cell partition. -/
structure ReadCells (d : Dim) (L : ℕ) [NeZero L] (ι : Type) [Fintype ι] [DecidableEq ι] where
  cell : Sites d L → ι
  extCells : Finset ι
  P : Finset (Region d L)
  tag : Region d L → ι
  fiber : ∀ D ∈ P, ∀ x, x ∈ D ↔ tag D = cell x

namespace ReadCells
variable (A : ReadCells d L ι)

def extRegion : Region d L := Finset.univ.filter fun x => A.cell x ∈ A.extCells

theorem disjoint : (A.P : Set (Region d L)).PairwiseDisjoint id := by
  intro D hD F hF hne
  refine Finset.disjoint_left.mpr fun x hx hx' => hne ?_
  have h : A.tag D = A.tag F :=
    ((A.fiber D hD x).mp hx).trans ((A.fiber F hF x).mp hx').symm
  ext y
  rw [A.fiber D hD, A.fiber F hF,h]

def setup (hτ : 0 < τ) (ψ : κ → Amp (Sites d L)) : SpinMeasurementSetup d L where
  ι := ι
  instFintypeCell := inferInstance
  instDecidableEqCell := inferInstance
  cell := A.cell
  E := A.extRegion
  cellsE := A.extCells
  mem_E_iff := fun x => by simp [extRegion]
  P₀ := ↥A.P
  instFintypeRead := inferInstance
  instDecidableEqRead := inferInstance
  cellOf D := A.tag D.1
  N := torusReadWindows τ
  instNeZeroN := inferInstance
  two_le_N := Nat.le_add_left _ _
  exterior := readSide hτ A.disjoint (fun D => A.tag D ∈ A.extCells) (by
    intro D hD hout x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (A.fiber D hD x).mp hx ▸ hout⟩)
  interior := readSide hτ A.disjoint (fun D => A.tag D ∉ A.extCells) (by
    intro D hD hin x hx
    apply Finset.mem_compl.mpr
    intro h
    exact hin (by rw [(A.fiber D hD x).mp hx]; exact (Finset.mem_filter.mp h).2))
  lowReading _ a := isLowWindow ((ZMod.finEquiv (torusReadWindows τ)).symm a) = true
  instDecidableLow _ _ := inferInstance
  sign := stdSign _
  κ := κ
  instFintypeAux := inferInstance
  ψ := ψ

def windowEquiv (τ : ℝ) :
    (↥A.P → ZMod (torusReadWindows τ)) ≃ ReadOutcome d L τ A.P :=
  Equiv.arrowCongr (Equiv.refl _) (ZMod.finEquiv (torusReadWindows τ)).symm.toEquiv

theorem fullOmega_eq (hτ : 0 < τ) (ψ : κ → Amp (Sites d L))
    (s : ↥A.P → ZMod (torusReadWindows τ)) :
    (A.setup hτ ψ).fullOmega s = lowExchangeRegion A.P (A.windowEquiv τ s) := by
  ext x
  simp only [fullOmega, lowExchangeRegion, Finset.mem_filter, Finset.mem_biUnion]
  change (x ∈ Finset.univ ∧ ∃ D : ↥A.P, A.tag D.1 = A.cell x ∧
    isLowWindow ((A.windowEquiv τ s) D) = true) ↔ _
  constructor
  · rintro ⟨_,D,hx,h⟩
    refine ⟨D.val, Finset.mem_filter.mpr ⟨D.property,?_⟩, (A.fiber _ D.property x).mpr hx⟩
    rwa [extendWindow_mem _ D.property]
  · rintro ⟨D,hD,hx⟩
    obtain ⟨hmem,hlow⟩ := Finset.mem_filter.mp hD
    refine ⟨Finset.mem_univ _,⟨D,hmem⟩,(A.fiber D hmem x).mp hx,?_⟩
    rwa [extendWindow_mem _ hmem] at hlow

theorem postRead_eq (hτ : 0 < τ) (ψ : κ → Amp (Sites d L))
    (s : ↥A.P → ZMod (torusReadWindows τ)) (r : κ) :
    ((A.setup hτ ψ).postRead s r).ofLp =
      readWave d τ A.P (A.windowEquiv τ s) (ψ r).ofLp := by
  let p := fun D => A.tag D ∈ A.extCells
  let sE := readSideEquiv τ A.P p (fun j => s j.1)
  let sI := readSideEquiv τ A.P (fun D => ¬p D) (fun j => s j.1)
  change (LocalReading.smoothOp τ (A.P.filter fun D => ¬p D) sI
    (LocalReading.smoothOp τ (A.P.filter p) sE (ψ r))).ofLp = _
  rw [LocalReading.smoothOp_apply, LocalReading.smoothOp_apply]
  unfold readWave
  rw [realMatAct_mul]
  exact congrArg (fun M => realMatAct M (ψ r).ofLp) (readConfMat_split A.disjoint p s).symm

/-- With only the exterior outcomes retained, the measured state is the
product of the windows on the exterior cells. -/
theorem postReadE_eq (hτ : 0 < τ) (ψ : κ → Amp (Sites d L))
    (s : {D : ↥A.P // A.tag D.1 ∈ A.extCells} → ZMod (torusReadWindows τ)) (r : κ) :
    ((A.setup hτ ψ).postReadE s r).ofLp =
      readWave d τ (A.P.filter fun D => A.tag D ∈ A.extCells)
        (readSideEquiv τ A.P (fun D => A.tag D ∈ A.extCells) s) (ψ r).ofLp :=
  LocalReading.smoothOp_apply _ _ _ _

theorem locOmega_eq (hτ : 0 < τ) (ψ : κ → Amp (Sites d L))
    (s : {D : ↥A.P // A.tag D.1 ∈ A.extCells} → ZMod (torusReadWindows τ)) :
    (A.setup hτ ψ).locOmega s =
      lowExchangeRegion (A.P.filter fun D => A.tag D ∈ A.extCells)
        (readSideEquiv τ A.P (fun D => A.tag D ∈ A.extCells) s) := by
  ext x
  simp only [locOmega, lowExchangeRegion, Finset.mem_filter, Finset.mem_biUnion]
  change (x ∈ A.extRegion ∧ ∃ D : {D : ↥A.P // A.tag D.1 ∈ A.extCells},
    A.tag D.1.1 = A.cell x ∧ isLowWindow ((ZMod.finEquiv (torusReadWindows τ)).symm
      (s D)) = true) ↔ _
  constructor
  · rintro ⟨_,D,hD,hl⟩
    have hm : D.1.val ∈ A.P.filter (fun D => A.tag D ∈ A.extCells) :=
      Finset.mem_filter.mpr ⟨D.1.property,D.property⟩
    refine ⟨D.1.val,Finset.mem_filter.mpr ⟨hm,?_⟩,(A.fiber _ D.1.property x).mpr hD⟩
    rw [extendWindow_mem _ hm]
    exact hl
  · rintro ⟨D,hD,hx⟩
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hD
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hm
    have hx' := (A.fiber D hp x).mp hx
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx' ▸ he⟩,⟨⟨D,hp⟩,he⟩,hx',?_⟩
    rw [extendWindow_mem _ hm] at hl
    exact hl

end ReadCells
end WeakExchange.SpinMeasurementSetup
