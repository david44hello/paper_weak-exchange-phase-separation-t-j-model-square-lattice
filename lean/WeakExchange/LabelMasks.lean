-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Types
import Mathlib

/-! # Conditional cell comparison for a mask determined by the spin labels

For the planar low-exchange set the decision on each cell is made solely
from the number of flipped spins. No exchange reading is needed. -/

@[expose] public section
noncomputable section
namespace WeakExchange.SpinMeasurementSetup
open HubbardCoexistence HubbardFerro HubbardDoping MeasureTheory

variable {d : Dim} {L : ℕ} [NeZero L] (M : SpinMeasurementSetup d L)

def cellSize (i : M.ι) : ℕ :=
  (Finset.univ.filter fun x => M.cell x = i).card

def smallFlip (τ : ℝ) (i : M.ι) (B : Finset (Sites d L)) : Prop :=
  (B.card : ℝ) ≤ τ * (M.cellSize i : ℝ)

open Classical in
def flipRegion (τ : ℝ) (σ : M.FullLabel) : Region d L :=
  Finset.univ.filter fun x => M.smallFlip τ (M.cell x) (σ.2 (M.cell x)).2

open Classical in
def locFlipRegion (τ : ℝ) (σ : M.LocLabel) : Region d L :=
  M.E.filter fun x => if h : M.cell x ∈ M.cellsE then
    M.smallFlip τ (M.cell x) (σ.2 ⟨M.cell x,h⟩).2 else False

lemma mem_flipRegion (τ : ℝ) (σ : M.FullLabel) (x : Sites d L) :
    x ∈ M.flipRegion τ σ ↔
      (((σ.2 (M.cell x)).2.card : ℝ) ≤ τ * (M.cellSize (M.cell x) : ℝ)) := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩

lemma flipRegion_join (τ : ℝ) (σ' : M.LocLabel) (σ'' : M.CompLabel) (x : Sites d L)
    (hx : x ∈ M.E) :
    x ∈ M.flipRegion τ (M.join σ' σ'') ↔ x ∈ M.locFlipRegion τ σ' := by
  have hi := (M.mem_E_iff x).mp hx
  classical
  rw [mem_flipRegion]
  simp only [locFlipRegion,join,Finset.mem_filter,hx,true_and,hi,↓reduceDIte,
    joinSpinLabels_of_mem _ _ _ hi]
  rfl

lemma measurable_flipRegion (τ : ℝ) (x : Sites d L) :
    MeasurableSet {σ : M.FullLabel | x ∈ M.flipRegion τ σ} := by
  have h : Measurable (fun σ : M.FullLabel => (σ.2 (M.cell x)).2) :=
    measurable_snd.comp ((measurable_pi_apply (M.cell x)).comp measurable_snd)
  simp only [flipRegion,Finset.mem_filter,Finset.mem_univ,true_and]
  exact h (show MeasurableSet {b : Finset (Sites d L) | M.smallFlip τ (M.cell x) b}
    from trivial)

lemma measurable_locFlipRegion (τ : ℝ) (x : Sites d L) :
    MeasurableSet {σ : M.LocLabel | x ∈ M.locFlipRegion τ σ} := by
  by_cases hx : x ∈ M.E
  · have hi := (M.mem_E_iff x).mp hx
    have h : Measurable (fun σ : M.LocLabel => (σ.2 ⟨M.cell x,hi⟩).2) :=
      measurable_snd.comp ((measurable_pi_apply (⟨M.cell x,hi⟩ : M.CellsE)).comp measurable_snd)
    simp only [locFlipRegion,Finset.mem_filter,hx,true_and,hi,↓reduceDIte]
    exact h (show MeasurableSet {b : Finset (Sites d L) | M.smallFlip τ (M.cell x) b}
      from trivial)
  · simp [locFlipRegion,hx]

theorem conditional_flipRegion (τ : ℝ) (B : Region d L) :
    ConditionalCellMeasurement M.fullMeasure M.locMeasure M.compMeasure M.join
      M.fullWeight M.locWeight M.fullPair (M.flipRegion τ) M.locPair (M.locFlipRegion τ)
      M.E B := by
  have h := M.conditionalCellMeasurement B
  refine ⟨h.weight_nonneg,h.measurable_weight,h.marginal_integrable,h.marginal_eq,
    h.locWeight_integrable,h.measurable_locWeight,h.measurable_join_right,
    ⟨h.measurable_full.measurable_χ,h.measurable_full.measurable_Γ,M.measurable_flipRegion τ⟩,
    ⟨h.measurable_loc.measurable_χ,h.measurable_loc.measurable_Γ,M.measurable_locFlipRegion τ⟩,
    h.tower_of_bound,h.bloch_determined,?_,h.cond_block_eq⟩
  intro σ' σ'' _
  ext x
  by_cases hx : x ∈ M.E
  · simp only [Finset.mem_inter, M.flipRegion_join τ σ' σ'' x hx]
  · simp [hx]

section WithoutReadings
open HubbardCoexistence.Phys HubbardCoexistence.Phys.Measurement

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- A single unaltered branch indexed by the unique empty tuple. -/
def trivialReading (U : Region d L) {J : Type} [Fintype J] [Unique J] : LocalReading U J where
  apply _ ψ := ψ
  norm_sq ψ := by simp
  preserves _ _ ψ := by simp

/-- No exchange readings. The set fullOmega is empty in this case. Use
conditional_flipRegion or conditional_zone_flips for spin-flip labels. -/
def noReadings (cell : Sites d L → ι) (cellsE : Finset ι) (ψ : κ → Amp (Sites d L)) :
    SpinMeasurementSetup d L where
  ι := ι
  instFintypeCell := inferInstance
  instDecidableEqCell := inferInstance
  cell := cell
  E := Finset.univ.filter fun x => cell x ∈ cellsE
  cellsE := cellsE
  mem_E_iff := fun _ => by simp
  P₀ := Empty
  instFintypeRead := inferInstance
  instDecidableEqRead := inferInstance
  cellOf := Empty.elim
  N := 2
  instNeZeroN := inferInstance
  two_le_N := le_rfl
  exterior := trivialReading _
  interior := trivialReading _
  lowReading _ _ := False
  instDecidableLow _ _ := inferInstance
  sign := stdSign _
  κ := κ
  instFintypeAux := inferInstance
  ψ := ψ

lemma postRead_noReadings (cell : Sites d L → ι) (cellsE : Finset ι) (ψ : κ → Amp (Sites d L))
    (s : Empty → ZMod 2) (r : κ) :
    (noReadings cell cellsE ψ).postRead s r = ψ r := rfl

end WithoutReadings

/-- Sites whose entire partition cell lies in the specified zone. -/
def cellsInside (Y : Region d L) : Region d L :=
  Finset.univ.filter fun x => ∀ z, M.cell z = M.cell x → z ∈ Y

def zoneFlips (τ : ℝ) (Y : Region d L) (σ : M.FullLabel) : Region d L :=
  M.flipRegion τ σ ∩ M.cellsInside Y

def locZoneFlips (τ : ℝ) (Y : Region d L) (σ : M.LocLabel) : Region d L :=
  M.locFlipRegion τ σ ∩ M.cellsInside Y

lemma mem_zoneFlips (τ : ℝ) (Y : Region d L) (σ : M.FullLabel) (x : Sites d L) :
    x ∈ M.zoneFlips τ Y σ ↔
      (((σ.2 (M.cell x)).2.card : ℝ) ≤ τ * (M.cellSize (M.cell x):ℝ)) ∧
      ∀ z, M.cell z = M.cell x → z ∈ Y := by
  simp only [zoneFlips,Finset.mem_inter,mem_flipRegion,cellsInside,Finset.mem_filter,
    Finset.mem_univ,true_and]

theorem conditional_zone_flips (τ : ℝ) (Y B : Region d L) :
    ConditionalCellMeasurement M.fullMeasure M.locMeasure M.compMeasure M.join
      M.fullWeight M.locWeight M.fullPair (M.zoneFlips τ Y) M.locPair (M.locZoneFlips τ Y)
      M.E B := by
  have h := M.conditional_flipRegion τ B
  refine ⟨h.weight_nonneg,h.measurable_weight,h.marginal_integrable,h.marginal_eq,
    h.locWeight_integrable,h.measurable_locWeight,h.measurable_join_right,
    ⟨h.measurable_full.measurable_χ,h.measurable_full.measurable_Γ,?_⟩,
    ⟨h.measurable_loc.measurable_χ,h.measurable_loc.measurable_Γ,?_⟩,
    h.tower_of_bound,h.bloch_determined,?_,h.cond_block_eq⟩
  · intro x
    by_cases hx : x ∈ M.cellsInside Y
    · simpa [zoneFlips,hx] using M.measurable_flipRegion τ x
    · simp [zoneFlips,hx]
  · intro x
    by_cases hx : x ∈ M.cellsInside Y
    · simpa [locZoneFlips,hx] using M.measurable_locFlipRegion τ x
    · simp [locZoneFlips,hx]
  · intro σ' σ'' _
    ext x
    by_cases hx : x ∈ M.E
    · simp only [zoneFlips,locZoneFlips,Finset.mem_inter,M.flipRegion_join τ σ' σ'' x hx]
    · simp [zoneFlips,locZoneFlips,hx]

/-- Comparison with the density compressed to small-flip cells wholly in Y. -/
theorem lemma_12_1_zone_flips
    {d : Dim} {L : ℕ} [NeZero L] (M : SpinMeasurementSetup d L) (τ : ℝ) (Y : Region d L)
    {B : Region d L} {V_B R η η' : ℝ}
    (hR : 0 < R) (hB : HasLatticeLift B)
    (hvol : 1 ≤ vol d R (B ∩ M.E)) (hVB : vol d R B ≤ V_B)
    (hη'0 : 0 < η') (hη'1 : 2 * η' < rhoStarConst d)
    (hη0 : 0 < η) (hη_le : η ≤ typesEta0 d V_B η') :
    open Classical in
    let pTrunc : M.FullLabel → Pair d L :=
      fun σ => (M.fullPair σ).restrictSupport (M.zoneFlips τ Y σ)
    let badTruncInt : ℝ :=
      ∫ σ : M.FullLabel, M.fullWeight σ *
        (if (pTrunc σ).bad R (η / 2) B then 1 + (pTrunc σ).localTrace B else 0) ∂M.fullMeasure
    let leakInt : ℝ :=
      ∫ σ : M.FullLabel, M.fullWeight σ *
        (M.fullPair σ).localTrace (B \ M.zoneFlips τ Y σ) ∂M.fullMeasure
    let empTruncInt : ℝ :=
      ∫ σ : M.FullLabel, M.fullWeight σ *
        (if (pTrunc σ).empty R η B then 1 else 0) ∂M.fullMeasure
    (∫ σ' : M.LocLabel, M.locWeight σ' *
        (if ¬(M.locPair σ').full R η' (B ∩ M.E) ∧ ¬(M.locPair σ').eEmpty η' M.E B then
          1 + (M.locPair σ').localTrace (B ∩ M.E) else 0) ∂M.locMeasure) ≤
      typesConst d V_B η *
        (badTruncInt + Pair.truncBadConst d R η B * leakInt) ∧
    (∫ σ' : M.LocLabel, M.locWeight σ' *
        (if (M.locPair σ').eEmpty η' M.E B then 1 else 0) ∂M.locMeasure) ≤
      2 * empTruncInt +
      typesConst d V_B η *
        (badTruncInt + Pair.truncBadConst d R η B * leakInt) := by
  exact lemma_12_1_truncated_of_mask M (M.conditional_zone_flips τ Y B)
    hR hB hvol hVB hη'0 hη'1 hη0 hη_le

end WeakExchange.SpinMeasurementSetup
