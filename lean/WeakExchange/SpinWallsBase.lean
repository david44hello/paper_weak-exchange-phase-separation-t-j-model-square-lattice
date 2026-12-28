-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Local
public import WeakExchange.OneBody
public import WeakExchange.Neighbors
public import HubbardDoping.Spin.Wall
public import HubbardDoping.Spin.OneCell
public import HubbardDoping.Spin.Angle
public import HubbardDoping.Body.Cells
public import HubbardDoping.Body.Labels
public import HubbardDoping.Main.Bridge
public import HubbardTexture.Angle.Parts
public import HubbardTexture.Angle.Align
public import HubbardTexture.Angle.Flip
public import HubbardTexture.Angle.TwoCells
import Mathlib

/-!
# Partial exterior spin labels, two-cell angle moments, and cell partitions

Foundational definitions and lemmas for Section 8.3 and Lemmas 8.3--8.5:
* partial spin resolutions `partAmpl` (`f_ω(X)`) over cells `D ⊆ E` outside an
  unlabeled region `I`, with values in the spin space on `I \ X`,
* exterior spinor-valued amplitudes `extSpinorVec` (`F_ω(X̂; x) = χ̄_D ⊗ f_ω(X̂; x)`),
* single-site spin insertion `tensorSpinAt` (`χ_D ⊗ f_ω(X̂; x)`) at a boundary site `x ∈ I`,
* marginalization of `extLabelMeasure` to zero, one, or two exterior cells and
  exact resolution of the identity `∫ ‖f_ω(X)‖² dω = ‖f(X)‖²`,
* the first-moment direction-mismatch estimate `angle_first_moment` for two disjoint
  spin sets and the phase-aligned spinor difference bound `spinor_phase_angle_le`,
* periodic cell partitions `IsCellPartition` and the local operator form `sigmaForm`
  (`⟨Ψ, Σ(x) Ψ⟩`) in dimensions two and three.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Wall

open Filter Topology MeasureTheory
open HubbardCoexistence HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open scoped BigOperators ComplexConjugate Matrix

/-! ## Partial exterior spin labels (Section 8.3) -/

section PartialLabels

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- Full cell `{z : V | cell z = i}` of a cell map `cell : V → ι`. -/
def cellOf (cell : V → ι) (i : ι) : Finset V :=
  Finset.univ.filter fun z => cell z = i

/-- The exterior region `E = ⋃_{i ∈ extCells} D_i` formed by the labeled cells. -/
def extRegion (cell : V → ι) (extCells : Finset ι) : Finset V :=
  Finset.univ.filter fun z => cell z ∈ extCells

/-- The unlabeled interior region `I = V \ E`. -/
def intRegion (cell : V → ι) (extCells : Finset ι) : Finset V :=
  (extRegion cell extCells)ᶜ

/-- A partial label `ω = (χ_D, B_D)_{D ⊆ E}` assigning a spin direction and flipped set
only to the exterior cells `extCells`. -/
abbrev ExtLabel (V : Type) {ι : Type} (extCells : Finset ι) : Type :=
  ↥extCells → Label V

/-- Product measure on exterior labels `ω : ExtLabel V extCells`, equal to
`HubbardDoping.Body.allMeasure V ↥extCells`. -/
def extLabelMeasure (V : Type) [Fintype V] [DecidableEq V] {ι : Type}
    (extCells : Finset ι) : Measure (ExtLabel V extCells) :=
  allMeasure V ↥extCells

instance isFiniteMeasure_extLabelMeasure (extCells : Finset ι) :
    IsFiniteMeasure (extLabelMeasure V extCells) := by
  haveI : IsFiniteMeasure (labelMeasure V) := labelMeasure_finite
  unfold extLabelMeasure allMeasure
  infer_instance

/-- Active spin sites `E \ X` in the exterior region when the holes are at `X`. -/
def extSpinSites (cell : V → ι) (extCells : Finset ι) (X : Finset V) : Finset V :=
  extRegion cell extCells \ X

/-- Product `⨂_{D ⊆ E} b_{χ_D, B_D}` of the signed cell vectors over all exterior cells. -/
def extProdVec (cell : V → ι) (extCells : Finset ι) (X : Finset V)
    (ω : ExtLabel V extCells) (σ : Cfg V) : ℂ :=
  ∏ i : ↥extCells, cellVec (cellSites cell X i.1) (ω i) σ

/-- Partial inner product `⟨ρ, Ψ⟩_T` over spin configurations on `T ⊆ V`, placing dummy
spin `0` on `T` and leaving spins outside `T` untouched. -/
def partialInner (T : Finset V) (ρ Ψ : Cfg V → ℂ) (τ : Cfg V) : ℂ :=
  if ∀ y ∈ T, τ y = 0 then
    ∑ σ : Cfg V, if ∀ y, y ∉ T → σ y = τ y then conj (ρ σ) * Ψ σ else 0
  else 0

/-- Equation (8.2): the partial label component
`f_ω(X) = ⟨⨂_{D ⊆ E} b_{χ_D, B_D}, Ψ⟩`, supported on configurations with dummy spin `0`
on `E ∪ X` (hence living in the spin space of `I \ X`). -/
def partAmpl (cell : V → ι) (extCells : Finset ι) (X : Finset V)
    (ω : ExtLabel V extCells) (Ψ : Cfg V → ℂ) : Cfg V → ℂ :=
  partialInner (extSpinSites cell extCells X) (extProdVec cell extCells X ω) Ψ

/-- Bloch direction `n_ω(x) ∈ ℝ³` of `χ_{D(x)}` for `x ∈ E`, and `0` outside `E`. -/
def extDir (cell : V → ι) (extCells : Finset ι) (ω : ExtLabel V extCells)
    (x : V) : Fin 3 → ℝ :=
  if hx : cell x ∈ extCells then nvec (dirVec (ω ⟨cell x, hx⟩).1) else 0

/-- Exterior spinor-valued amplitude `F_ω(X̂; x) = χ̄_D ⊗ f_ω(X̂; x)` for `x ∈ D ⊆ E`,
and `0` outside `E`. For fixed `Y` and `ω`, all values as `x ∈ E` varies lie in the
common spin space on `I \ Y` tensored with `ℂ²`. -/
def extSpinorVec (cell : V → ι) (extCells : Finset ι) (Y : Finset V)
    (ω : ExtLabel V extCells) (Ψ : Cfg V → ℂ) (x : V) (j : Fin 2) (τ : Cfg V) : ℂ :=
  if hx : cell x ∈ extCells then
    conj (dirVec (ω ⟨cell x, hx⟩).1 j) * partAmpl cell extCells (insert x Y) ω Ψ τ
  else 0

/-- Squared norm on `ℂ² ⊗ (Cfg V → ℂ)`. -/
def spinorSqn (Φ : Fin 2 → Cfg V → ℂ) : ℝ :=
  ∑ j : Fin 2, sqn (Φ j)

/-- Tensor product `χ ⊗_x φ` placing a spin state `χ : Fin 2 → ℂ` at an unlabeled site `x`
while reading the remaining spins from `φ` with dummy spin `0` at `x`. -/
def tensorSpinAt (x : V) (χ : Fin 2 → ℂ) (φ : Cfg V → ℂ) (τ : Cfg V) : ℂ :=
  χ (τ x) * φ (Function.update τ x 0)

/-- Difference `Φ - U_{yx} Ψ` for a hole hopping from `x` (state `Ψ`) to `y` (state `Φ`),
moving the spin at `y` to `x`. -/
def hopFromTo (Ψ Φ : Cfg V → ℂ) (x y : V) (σ : Cfg V) : ℂ :=
  Φ σ - Ψ (swapCfg x y σ)

/-! ### Basic identities for partial inner products and exterior spin sets -/

lemma mem_extRegion_iff {cell : V → ι} {extCells : Finset ι} {z : V} :
    z ∈ extRegion cell extCells ↔ cell z ∈ extCells := by
  simp [extRegion]

lemma mem_intRegion_iff {cell : V → ι} {extCells : Finset ι} {z : V} :
    z ∈ intRegion cell extCells ↔ cell z ∉ extCells := by
  simp [intRegion, extRegion]

lemma mem_extSpinSites_iff {cell : V → ι} {extCells : Finset ι} {X : Finset V} {z : V} :
    z ∈ extSpinSites cell extCells X ↔ cell z ∈ extCells ∧ z ∉ X := by
  simp [extSpinSites, extRegion]

lemma cellSites_disjoint_of_ne (cell : V → ι) (X : Finset V) {i j : ι} (hij : i ≠ j) :
    Disjoint (cellSites cell X i) (cellSites cell X j) := by
  rw [Finset.disjoint_left]
  intro z hi hj
  exact hij (((Finset.mem_filter.mp hi).2.1).symm.trans (Finset.mem_filter.mp hj).2.1)

lemma extSpinSites_eq_biUnion (cell : V → ι) (extCells : Finset ι) (X : Finset V) :
    extSpinSites cell extCells X =
      (Finset.univ : Finset ↥extCells).biUnion (fun i => cellSites cell X i.1) := by
  ext z
  simp only [mem_extSpinSites_iff, Finset.mem_biUnion, Finset.mem_univ, true_and,
    cellSites, Finset.mem_filter]
  constructor
  · rintro ⟨hz, hzX⟩
    exact ⟨⟨cell z, hz⟩, rfl, hzX⟩
  · rintro ⟨⟨i, hi⟩, rfl, hzX⟩
    exact ⟨hi, hzX⟩

lemma sqn_partialInner (T : Finset V) (ρ Ψ : Cfg V → ℂ) :
    sqn (partialInner T ρ Ψ) = partNorm T ρ Ψ := by
  unfold sqn partialInner partNorm
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs <;> simp

lemma sqn_partAmpl (cell : V → ι) (extCells : Finset ι) (X : Finset V)
    (ω : ExtLabel V extCells) (Ψ : Cfg V → ℂ) :
    sqn (partAmpl cell extCells X ω Ψ) =
      partNorm (extSpinSites cell extCells X) (extProdVec cell extCells X ω) Ψ :=
  sqn_partialInner _ _ _

lemma partialInner_zero_right (T : Finset V) (ρ : Cfg V → ℂ) :
    partialInner T ρ 0 = 0 := by
  funext τ
  unfold partialInner
  split_ifs <;> simp

lemma partialInner_zero_left (T : Finset V) (Ψ : Cfg V → ℂ) :
    partialInner T 0 Ψ = 0 := by
  funext τ
  unfold partialInner
  split_ifs <;> simp

lemma partialInner_sub (T : Finset V) (ρ Ψ Φ : Cfg V → ℂ) :
    partialInner T ρ (fun σ => Ψ σ - Φ σ) =
      fun τ => partialInner T ρ Ψ τ - partialInner T ρ Φ τ := by
  funext τ
  unfold partialInner
  split_ifs with hτ
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> ring
  · simp

lemma partialInner_smul_right (T : Finset V) (ρ : Cfg V → ℂ) (c : ℂ) (Ψ : Cfg V → ℂ) :
    partialInner T ρ (fun σ => c * Ψ σ) = fun τ => c * partialInner T ρ Ψ τ := by
  funext τ
  unfold partialInner
  split_ifs with hτ
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> ring
  · simp

lemma partAmpl_zero (cell : V → ι) (extCells : Finset ι) (X : Finset V)
    (ω : ExtLabel V extCells) :
    partAmpl cell extCells X ω 0 = 0 :=
  partialInner_zero_right _ _

lemma partAmpl_sub (cell : V → ι) (extCells : Finset ι) (X : Finset V)
    (ω : ExtLabel V extCells) (Ψ Φ : Cfg V → ℂ) :
    partAmpl cell extCells X ω (fun σ => Ψ σ - Φ σ) =
      fun τ => partAmpl cell extCells X ω Ψ τ - partAmpl cell extCells X ω Φ τ :=
  partialInner_sub _ _ _ _

/-- Commutation of `partAmpl` with the antisymmetrized hole evaluation `HubbardDoping.Body.amp`. -/
theorem partAmpl_amp (cell : V → ι) (extCells : Finset ι) (sg : V → V → ℝ)
    (F : Finset V → Cfg V → ℂ) (ω : ExtLabel V extCells) (Y : Finset V) (x : V) :
    partAmpl cell extCells (insert x Y) ω (amp sg F Y x) =
      amp sg (fun X => partAmpl cell extCells X ω (F X)) Y x := by
  by_cases hx : x ∈ Y
  · simp [amp, hx, partAmpl_zero]
  · funext τ
    simp only [amp, ite_eq_right hx, Pi.smul_apply, smul_eq_mul]
    exact congrFun (partialInner_smul_right (extSpinSites cell extCells (insert x Y))
      (extProdVec cell extCells (insert x Y) ω) ((∏ z ∈ Y, sg z x : ℝ) : ℂ) (F (insert x Y))) τ

lemma dummy_partialInner {T X : Finset V} {ρ Ψ : Cfg V → ℂ} (hΨ : Dummy X Ψ) :
    Dummy (T ∪ X) (partialInner T ρ Ψ) := by
  rintro τ ⟨z, hz, hne⟩
  unfold partialInner
  by_cases hτ : ∀ y ∈ T, τ y = 0
  · rw [if_pos hτ]
    have hzT : z ∉ T := fun hm => hne (hτ z hm)
    have hzX : z ∈ X := (Finset.mem_union.mp hz).resolve_left hzT
    refine Finset.sum_eq_zero fun σ _ => ?_
    by_cases hσ : ∀ y, y ∉ T → σ y = τ y
    · rw [if_pos hσ, hΨ σ ⟨z, hzX, fun h0 => hne ((hσ z hzT).symm.trans h0)⟩, mul_zero]
    · rw [if_neg hσ]
  · rw [if_neg hτ]

lemma dummy_partAmpl {cell : V → ι} {extCells : Finset ι} {X : Finset V}
    {ω : ExtLabel V extCells} {Ψ : Cfg V → ℂ} (hΨ : Dummy X Ψ) :
    Dummy (extRegion cell extCells ∪ X) (partAmpl cell extCells X ω Ψ) := by
  have heq : extSpinSites cell extCells X ∪ X = extRegion cell extCells ∪ X := by
    unfold extSpinSites
    exact Finset.sdiff_union_self_eq_union
  rw [← heq]
  exact dummy_partialInner hΨ

/-- When `extCells = Finset.univ` (`E = V`), `partAmpl` at the zero dummy configuration
coincides with the scalar full-torus amplitude `HubbardDoping.Body.ampl`, and its squared
norm `sqn` equals `‖ampl‖²`. -/
theorem partAmpl_univ_eq_ampl (cell : V → ι) (X : Finset V)
    (ω : ExtLabel V (Finset.univ : Finset ι)) (Ψ : Cfg V → ℂ) (hΨ : Dummy X Ψ) :
    partAmpl cell Finset.univ X ω Ψ (fun _ => 0) =
      ampl cell X (fun i => ω ⟨i, Finset.mem_univ i⟩) Ψ ∧
    sqn (partAmpl cell Finset.univ X ω Ψ) =
      ‖ampl cell X (fun i => ω ⟨i, Finset.mem_univ i⟩) Ψ‖ ^ 2 := by
  have hT : extSpinSites cell Finset.univ X = Xᶜ := by
    ext z; simp [extSpinSites, extRegion]
  have hprod : ∀ σ, extProdVec cell Finset.univ X ω σ =
      ∏ i : ι, cellVec (cellSites cell X i) (ω ⟨i, Finset.mem_univ i⟩) σ := by
    intro σ
    unfold extProdVec
    let e : ↥(Finset.univ : Finset ι) ≃ ι :=
      ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ i⟩, fun ⟨_, _⟩ => rfl, fun _ => rfl⟩
    exact Fintype.prod_equiv e
      (fun i => cellVec (cellSites cell X i.1) (ω i) σ)
      (fun i => cellVec (cellSites cell X i) (ω ⟨i, Finset.mem_univ i⟩) σ)
      (fun _ => rfl)
  have h0 : partAmpl cell Finset.univ X ω Ψ (fun _ => 0) =
      ampl cell X (fun i => ω ⟨i, Finset.mem_univ i⟩) Ψ := by
    unfold partAmpl partialInner ampl
    rw [hT, if_pos (fun _ _ => rfl)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : ∀ y, y ∉ Xᶜ → σ y = 0
    · rw [if_pos hσ, hprod σ]
    · push_neg at hσ
      obtain ⟨z, hz, hne⟩ := hσ
      have hzX : z ∈ X := by simpa using hz
      rw [if_neg (by intro h; exact hne (h z (by simpa using hzX))),
        hΨ σ ⟨z, hzX, hne⟩, mul_zero]
  refine ⟨h0, ?_⟩
  unfold sqn
  rw [Finset.sum_eq_single (fun _ => 0)]
  · rw [h0]
  · intro τ _ hne
    have hex : ∃ z, τ z ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hne (funext hall)
    obtain ⟨z, hz⟩ := hex
    have hd := dummy_partAmpl (cell := cell) (extCells := Finset.univ) (ω := ω) hΨ
    have hz' : z ∈ extRegion cell Finset.univ ∪ X :=
      Finset.mem_union_left _ (by simp [extRegion])
    rw [hd τ ⟨z, hz', hz⟩, norm_zero, sq, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma partAmpl_eq_zero_of_not_valid {cell : V → ι} {extCells : Finset ι} {X : Finset V}
    {ω : ExtLabel V extCells} (Ψ : Cfg V → ℂ) (i : ↥extCells)
    (hi : ¬ ((ω i).2 ⊆ cellSites cell X i.1 ∧
      2 * (ω i).2.card ≤ (cellSites cell X i.1).card)) :
    partAmpl cell extCells X ω Ψ = 0 := by
  have hprod : extProdVec cell extCells X ω = 0 := by
    funext σ
    unfold extProdVec
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [cellVec, hi]
  unfold partAmpl
  rw [hprod]
  exact partialInner_zero_left _ _

lemma extSpinorVec_eq_zero_of_flipped {cell : V → ι} {extCells : Finset ι} {Y : Finset V}
    {ω : ExtLabel V extCells} (Ψ : Cfg V → ℂ) {x : V} (hx : cell x ∈ extCells)
    (hB : x ∈ (ω ⟨cell x, hx⟩).2) :
    extSpinorVec cell extCells Y ω Ψ x = 0 := by
  have hnot : ¬ (ω ⟨cell x, hx⟩).2 ⊆ cellSites cell (insert x Y) (cell x) := by
    intro hsub
    have hmem := hsub hB
    simp [cellSites] at hmem
  have hp := partAmpl_eq_zero_of_not_valid (cell := cell) (extCells := extCells)
    (X := insert x Y) (ω := ω) Ψ ⟨cell x, hx⟩ (fun h => hnot h.1)
  funext j τ
  simp [extSpinorVec, hx, hp]

lemma dirVec_norm_sq_sum (z : Dir) : ∑ j : Fin 2, ‖dirVec z j‖ ^ 2 = 1 := by
  have h := dirVec_normSq z
  rw [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  exact h

lemma spinorSqn_extSpinorVec {cell : V → ι} {extCells : Finset ι} {Y : Finset V}
    {ω : ExtLabel V extCells} (Ψ : Cfg V → ℂ) {x : V} (hx : cell x ∈ extCells) :
    spinorSqn (extSpinorVec cell extCells Y ω Ψ x) =
      sqn (partAmpl cell extCells (insert x Y) ω Ψ) := by
  unfold spinorSqn extSpinorVec sqn
  simp only [dif_pos hx, norm_mul, RCLike.norm_conj, mul_pow, ← Finset.mul_sum,
    ← Finset.sum_mul, dirVec_norm_sq_sum, one_mul]

lemma spinorSqn_add_le (Φ₁ Φ₂ : Fin 2 → Cfg V → ℂ) :
    spinorSqn (fun j τ => Φ₁ j τ + Φ₂ j τ) ≤ 2 * spinorSqn Φ₁ + 2 * spinorSqn Φ₂ := by
  unfold spinorSqn sqn
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  dsimp only
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (Φ₁ j τ) (Φ₂ j τ)) 2
  nlinarith [sq_nonneg (‖Φ₁ j τ‖ - ‖Φ₂ j τ‖)]

lemma spinorSqn_sub_le (Φ₁ Φ₂ : Fin 2 → Cfg V → ℂ) :
    spinorSqn (fun j τ => Φ₁ j τ - Φ₂ j τ) ≤ 2 * spinorSqn Φ₁ + 2 * spinorSqn Φ₂ := by
  have h := spinorSqn_add_le Φ₁ (fun j τ => -Φ₂ j τ)
  have hneg : spinorSqn (fun j τ => -Φ₂ j τ) = spinorSqn Φ₂ := by
    simp [spinorSqn, sqn]
  simpa [sub_eq_add_neg, hneg] using h

lemma sqn_add_le (φ₁ φ₂ : Cfg V → ℂ) :
    sqn (fun τ => φ₁ τ + φ₂ τ) ≤ 2 * sqn φ₁ + 2 * sqn φ₂ := by
  unfold sqn
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  dsimp only
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (φ₁ τ) (φ₂ τ)) 2
  nlinarith [sq_nonneg (‖φ₁ τ‖ - ‖φ₂ τ‖)]

lemma sqn_sub_le (φ₁ φ₂ : Cfg V → ℂ) :
    sqn (fun τ => φ₁ τ - φ₂ τ) ≤ 2 * sqn φ₁ + 2 * sqn φ₂ := by
  have h := sqn_add_le φ₁ (fun τ => -φ₂ τ)
  have hneg : sqn (fun τ => -φ₂ τ) = sqn φ₂ := by simp [sqn]
  simpa [sub_eq_add_neg, hneg] using h

/-- `χ ⊗_x φ` is an isometry whenever `χ` is a unit spinor (`∑ j, ‖χ j‖² = 1`) and `φ`
carries dummy spin `0` at `x`. -/
theorem sqn_tensorSpinAt (x : V) (χ : Fin 2 → ℂ) (hχ : ∑ j : Fin 2, ‖χ j‖ ^ 2 = 1)
    (φ : Cfg V → ℂ) (hφ : ∀ τ : Cfg V, τ x ≠ 0 → φ τ = 0) :
    sqn (tensorSpinAt x χ φ) = sqn φ := by
  unfold sqn tensorSpinAt
  rw [sum_site_split x (fun τ => ‖χ (τ x) * φ (Function.update τ x 0)‖ ^ 2),
    sum_site_split x (fun τ => ‖φ τ‖ ^ 2)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases h0 : τ x = 0
  · rw [if_pos h0, if_pos h0]
    have hu0 : Function.update τ x 0 = τ := by
      funext w
      by_cases hw : w = x
      · subst hw; simp [h0]
      · simp [hw]
    have hu1 : Function.update (Function.update τ x 1) x 0 = τ := by
      rw [Function.update_idem]; exact hu0
    have hz1 : φ (Function.update τ x 1) = 0 :=
      hφ _ (by simp)
    simp only [Function.update_self, Function.update_idem, hu0, norm_mul, mul_pow, hz1,
      norm_zero, zero_pow two_ne_zero, add_zero]
    rw [Fin.sum_univ_two] at hχ
    rw [← add_mul, hχ, one_mul]
  · simp [h0]

lemma partNorm_empty_one (Ψ : Cfg V → ℂ) :
    partNorm (∅ : Finset V) (fun _ => 1) Ψ = sqn Ψ := by
  unfold partNorm sqn
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [if_pos (by simp)]
  have hsum : (∑ σ : Cfg V, if ∀ y, y ∉ (∅ : Finset V) → σ y = τ y then
      conj (1 : ℂ) * Ψ σ else 0) = Ψ τ := by
    rw [Finset.sum_eq_single τ]
    · simp
    · intro σ _ hne
      rw [if_neg]
      intro hall
      exact hne (funext fun y => hall y (Finset.notMem_empty y))
    · intro h; exact absurd (Finset.mem_univ τ) h
  rw [hsum]

/-! ### Marginalization over exterior cells -/

private lemma labelMeasure_sigmaFinite : SigmaFinite (labelMeasure V) := by
  unfold labelMeasure; infer_instance

private lemma lmarginal_extCells (cell : V → ι) (extCells : Finset ι) (X T : Finset V)
    (S : Finset ↥extCells)
    (hT : ∀ k ∈ S, Disjoint (cellSites cell X k.1) T) (ρ Ψ : Cfg V → ℂ) :
    lmarginal (fun _ : ↥extCells => labelMeasure V) S (fun ω => ENNReal.ofReal
      (partNorm (T ∪ S.biUnion (fun k => cellSites cell X k.1))
        (fun σ => ρ σ * ∏ k ∈ S, cellVec (cellSites cell X k.1) (ω k) σ) Ψ)) =
      fun _ => ENNReal.ofReal (partNorm T ρ Ψ) := by
  haveI : SigmaFinite (labelMeasure V) := labelMeasure_sigmaFinite
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k₀ S hk ih =>
    have hmeas : Measurable (fun ω : ExtLabel V extCells => ENNReal.ofReal
        (partNorm (T ∪ (insert k₀ S).biUnion (fun k => cellSites cell X k.1))
          (fun σ => ρ σ * ∏ k ∈ insert k₀ S, cellVec (cellSites cell X k.1) (ω k) σ) Ψ)) := by
      refine ENNReal.measurable_ofReal.comp
        (measurable_partNorm_fun _ (fun (ω : ExtLabel V extCells) σ =>
          ρ σ * ∏ k ∈ insert k₀ S, cellVec (cellSites cell X k.1) (ω k) σ) (fun σ => ?_) Ψ)
      exact measurable_const.mul (Finset.measurable_prod _ fun k _ =>
        (measurable_cellVec_label (cellSites cell X k.1) σ).comp (measurable_pi_apply k))
    rw [lmarginal_insert' _ hmeas hk]
    refine Eq.trans ?_ (ih fun k h => hT k (Finset.mem_insert_of_mem h))
    refine congrArg (lmarginal (fun _ : ↥extCells => labelMeasure V) S) ?_
    funext ω
    have hd : Disjoint (cellSites cell X k₀.1)
        (T ∪ S.biUnion (fun k => cellSites cell X k.1)) := by
      rw [Finset.disjoint_union_right, Finset.disjoint_biUnion_right]
      refine ⟨hT k₀ (Finset.mem_insert_self _ _), fun k h =>
        cellSites_disjoint_of_ne cell X ?_⟩
      intro heq
      exact hk (Subtype.ext heq ▸ h)
    rw [← lintegral_cell_fixed (cellSites cell X k₀.1) _ hd]
    refine lintegral_congr fun p => ?_
    have hU : T ∪ (insert k₀ S).biUnion (fun k => cellSites cell X k.1) =
        (T ∪ S.biUnion (fun k => cellSites cell X k.1)) ∪ cellSites cell X k₀.1 := by
      rw [Finset.biUnion_insert, Finset.union_comm (cellSites cell X k₀.1), Finset.union_assoc]
    have hv : (fun σ => ρ σ * ∏ k ∈ insert k₀ S,
          cellVec (cellSites cell X k.1) (Function.update ω k₀ p k) σ) =
        fun σ => (ρ σ * ∏ k ∈ S, cellVec (cellSites cell X k.1) (ω k) σ) *
          cellVec (cellSites cell X k₀.1) p σ := by
      funext σ
      have hp : ∏ k ∈ S, cellVec (cellSites cell X k.1) (Function.update ω k₀ p k) σ =
          ∏ k ∈ S, cellVec (cellSites cell X k.1) (ω k) σ := by
        refine Finset.prod_congr rfl fun k h => ?_
        have hne : k ≠ k₀ := fun he => hk (he ▸ h)
        rw [Function.update_of_ne hne]
      rw [Finset.prod_insert hk, Function.update_self, hp]
      ring
    rw [hU, hv]

private lemma lmarginal_extCells_cond (cell : V → ι) (extCells : Finset ι) (X T : Finset V)
    (S : Finset ↥extCells)
    (hT : ∀ k ∈ S, Disjoint (cellSites cell X k.1) T)
    (Ψ : Cfg V → ℂ) (R : ExtLabel V extCells → Cfg V → ℂ)
    (cc : ExtLabel V extCells → Prop) [DecidablePred cc]
    (hR : ∀ ω ω', (∀ k, k ∉ S → ω k = ω' k) → R ω = R ω')
    (hc : ∀ ω ω', (∀ k, k ∉ S → ω k = ω' k) → (cc ω ↔ cc ω')) :
    lmarginal (fun _ : ↥extCells => labelMeasure V) S (fun ω => ENNReal.ofReal
      (if cc ω then
        partNorm (T ∪ S.biUnion (fun k => cellSites cell X k.1))
          (fun σ => R ω σ * ∏ k ∈ S, cellVec (cellSites cell X k.1) (ω k) σ) Ψ
      else 0)) =
      fun ω => ENNReal.ofReal (if cc ω then partNorm T (R ω) Ψ else 0) := by
  funext ω
  have hup (y : ∀ _ : S, Label V) :
      ∀ k, k ∉ S → Function.updateFinset ω S y k = ω k := fun k hk => by
    simp only [Function.updateFinset, dif_neg hk]
  by_cases hω : cc ω
  · have h := congrFun (lmarginal_extCells cell extCells X T S hT (R ω) Ψ) ω
    rw [if_pos hω, ← h]
    unfold lmarginal
    refine lintegral_congr fun y => ?_
    dsimp only
    rw [if_pos ((hc _ _ (hup y)).mpr hω), hR _ _ (hup y)]
  · rw [if_neg hω, ENNReal.ofReal_zero]
    unfold lmarginal
    refine Eq.trans (lintegral_congr fun y => ?_) lintegral_zero
    dsimp only
    rw [if_neg (fun h => hω ((hc _ _ (hup y)).mp h)), ENNReal.ofReal_zero]

private lemma lintegral_ext_split (extCells : Finset ι) (K S : Finset ↥extCells)
    (hKS : K ∪ S = Finset.univ) (hd : Disjoint K S)
    (G : ExtLabel V extCells → ENNReal) (hG : Measurable G) :
    ∫⁻ ω, G ω ∂extLabelMeasure V extCells =
      lmarginal (fun _ : ↥extCells => labelMeasure V) K
        (lmarginal (fun _ : ↥extCells => labelMeasure V) S G)
        (fun _ => ((0 : Dir), (∅ : Finset V))) := by
  haveI : SigmaFinite (labelMeasure V) := labelMeasure_sigmaFinite
  unfold extLabelMeasure allMeasure
  rw [lintegral_eq_lmarginal_univ (fun _ : ↥extCells => ((0 : Dir), (∅ : Finset V))),
    ← hKS, lmarginal_union _ _ hG hd]

private lemma partNorm_uniform_bound (T : Finset V) (M : ℝ) (hM : 0 ≤ M) (Ψ : Cfg V → ℂ) :
    ∀ ρ : Cfg V → ℂ, (∀ σ, ‖ρ σ‖ ≤ M) →
      partNorm T ρ Ψ ≤ (Fintype.card (Cfg V) : ℝ) * (∑ σ : Cfg V, M * ‖Ψ σ‖) ^ 2 := by
  intro ρ hρ
  let B : ℝ := ∑ σ : Cfg V, M * ‖Ψ σ‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => mul_nonneg hM (norm_nonneg _)
  unfold partNorm
  calc
    (∑ τ : Cfg V, if ∀ y ∈ T, τ y = 0 then
        ‖∑ σ : Cfg V, if ∀ y, y ∉ T → σ y = τ y then conj (ρ σ) * Ψ σ else 0‖ ^ 2 else 0)
      ≤ ∑ _τ : Cfg V, B ^ 2 := by
        refine Finset.sum_le_sum fun τ _ => ?_
        split_ifs with hτ
        · have h1 : ‖∑ σ : Cfg V, if ∀ y, y ∉ T → σ y = τ y then conj (ρ σ) * Ψ σ else 0‖ ≤ B := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
            split_ifs
            · rw [norm_mul, RCLike.norm_conj]
              exact mul_le_mul_of_nonneg_right (hρ σ) (norm_nonneg _)
            · rw [norm_zero]; exact mul_nonneg hM (norm_nonneg _)
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        · exact sq_nonneg B
    _ = (Fintype.card (Cfg V) : ℝ) * B ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma integrable_ext_partNorm (cell : V → ι) (extCells : Finset ι)
    (X T_all : Finset V) (S : Finset ↥extCells) (Ψ : Cfg V → ℂ)
    (R : ExtLabel V extCells → Cfg V → ℂ)
    (cc : ExtLabel V extCells → Prop) [DecidablePred cc]
    (hR : ∀ σ, Measurable fun ω => R ω σ) (hRb : ∃ C : ℝ, ∀ ω σ, ‖R ω σ‖ ≤ C)
    (hcc : MeasurableSet {ω | cc ω}) :
    Measurable (fun ω : ExtLabel V extCells =>
      if cc ω then partNorm T_all
        (fun σ => R ω σ * ∏ k ∈ S, cellVec (cellSites cell X k.1) (ω k) σ) Ψ else 0) ∧
    Integrable (fun ω : ExtLabel V extCells =>
      if cc ω then partNorm T_all
        (fun σ => R ω σ * ∏ k ∈ S, cellVec (cellSites cell X k.1) (ω k) σ) Ψ else 0)
      (extLabelMeasure V extCells) := by
  have hm_fun : ∀ σ, Measurable fun ω : ExtLabel V extCells =>
      R ω σ * ∏ k ∈ S, cellVec (cellSites cell X k.1) (ω k) σ := fun σ =>
    (hR σ).mul (Finset.measurable_prod _ fun k _ =>
      (measurable_cellVec_label (cellSites cell X k.1) σ).comp (measurable_pi_apply k))
  have hm : Measurable (fun ω : ExtLabel V extCells =>
      if cc ω then partNorm T_all
        (fun σ => R ω σ * ∏ k ∈ S, cellVec (cellSites cell X k.1) (ω k) σ) Ψ else 0) :=
    Measurable.ite hcc (measurable_partNorm_fun T_all _ hm_fun Ψ) measurable_const
  refine ⟨hm, ?_⟩
  choose M hM0 hM using fun k : ↥extCells => cellVec_bounded (cellSites cell X k.1)
  obtain ⟨C, hC⟩ := hRb
  let Btot : ℝ := max C 0 * ∏ k ∈ S, M k
  have hBtot0 : 0 ≤ Btot := mul_nonneg (le_max_right _ _) (Finset.prod_nonneg fun k _ => hM0 k)
  have hbound := partNorm_uniform_bound T_all Btot hBtot0 Ψ
  refine Integrable.of_bound hm.aestronglyMeasurable
    ((Fintype.card (Cfg V) : ℝ) * (∑ σ : Cfg V, Btot * ‖Ψ σ‖) ^ 2)
    (Filter.Eventually.of_forall fun ω => ?_)
  split_ifs with hω
  · rw [Real.norm_of_nonneg (partNorm_nn _ _ _)]
    refine hbound _ fun σ => ?_
    rw [norm_mul]
    have hprod_le : ‖∏ k ∈ S, cellVec (cellSites cell X k.1) (ω k) σ‖ ≤ ∏ k ∈ S, M k := by
      clear hm_fun hm hbound Btot hBtot0
      induction S using Finset.induction_on with
      | empty => simp
      | @insert k₀ S' hk₀ ih =>
        rw [Finset.prod_insert hk₀, Finset.prod_insert hk₀, norm_mul]
        exact mul_le_mul (hM k₀ (ω k₀) σ) ih (norm_nonneg _) (hM0 k₀)
    exact mul_le_mul ((hC ω σ).trans (le_max_left _ _)) hprod_le
      (norm_nonneg _) (le_max_right _ _)
  · rw [norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Exact resolution of the identity for partial exterior labels (Section 8.3):
`∫ ‖f_ω(X)‖² dω = ‖f(X)‖²`. -/
theorem integral_sqn_partAmpl (cell : V → ι) (extCells : Finset ι) (X : Finset V)
    (Ψ : Cfg V → ℂ) :
    Integrable (fun ω => sqn (partAmpl cell extCells X ω Ψ)) (extLabelMeasure V extCells) ∧
    ∫ ω, sqn (partAmpl cell extCells X ω Ψ) ∂extLabelMeasure V extCells = sqn Ψ := by
  have hfun : (fun ω => sqn (partAmpl cell extCells X ω Ψ)) =
      fun ω => if True then partNorm (∅ ∪ (Finset.univ : Finset ↥extCells).biUnion
          (fun k => cellSites cell X k.1))
        (fun σ => (1 : ℂ) * ∏ k ∈ (Finset.univ : Finset ↥extCells),
          cellVec (cellSites cell X k.1) (ω k) σ) Ψ else 0 := by
    funext ω
    simp only [ite_true, Finset.empty_union, one_mul, sqn_partAmpl,
      extSpinSites_eq_biUnion]
    rfl
  obtain ⟨hm_raw, hi_raw⟩ := integrable_ext_partNorm cell extCells X
    (∅ ∪ (Finset.univ : Finset ↥extCells).biUnion (fun k => cellSites cell X k.1))
    Finset.univ Ψ (fun _ _ => 1) (fun _ => True) (fun _ => measurable_const)
    ⟨1, fun _ _ => by simp⟩ MeasurableSet.univ
  have hi' : Integrable (fun ω => sqn (partAmpl cell extCells X ω Ψ))
      (extLabelMeasure V extCells) := by
    rw [hfun]; exact hi_raw
  refine ⟨hi', ?_⟩
  have hnn : ∀ ω, 0 ≤ sqn (partAmpl cell extCells X ω Ψ) := fun _ => sqn_nn _
  have hm' : Measurable (fun ω => sqn (partAmpl cell extCells X ω Ψ)) := by
    rw [hfun]; exact hm_raw
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn) hm'.aestronglyMeasurable]
  have hlin : (∫⁻ ω, ENNReal.ofReal (sqn (partAmpl cell extCells X ω Ψ))
      ∂extLabelMeasure V extCells) = ENNReal.ofReal (sqn Ψ) := by
    have hcongr : (∫⁻ ω, ENNReal.ofReal (sqn (partAmpl cell extCells X ω Ψ))
        ∂extLabelMeasure V extCells) =
      ∫⁻ ω, ENNReal.ofReal (if True then partNorm (∅ ∪ (Finset.univ : Finset ↥extCells).biUnion
          (fun k => cellSites cell X k.1))
        (fun σ => (1 : ℂ) * ∏ k ∈ (Finset.univ : Finset ↥extCells),
          cellVec (cellSites cell X k.1) (ω k) σ) Ψ else 0)
        ∂extLabelMeasure V extCells := by
      refine lintegral_congr fun ω => ?_
      rw [congrFun hfun ω]
    rw [hcongr]
    have hsp := lintegral_ext_split extCells ∅ Finset.univ (by simp)
      (Finset.disjoint_empty_left _)
      (fun ω => ENNReal.ofReal (if True then partNorm (∅ ∪ (Finset.univ : Finset ↥extCells).biUnion
          (fun k => cellSites cell X k.1))
        (fun σ => (1 : ℂ) * ∏ k ∈ (Finset.univ : Finset ↥extCells),
          cellVec (cellSites cell X k.1) (ω k) σ) Ψ else 0))
      (ENNReal.measurable_ofReal.comp hm_raw)
    rw [hsp, lmarginal_extCells_cond cell extCells X ∅ Finset.univ
      (fun _ _ => Finset.disjoint_empty_right _) Ψ (fun _ _ => 1) (fun _ => True)
      (fun _ _ _ => rfl) (fun _ _ _ => Iff.rfl)]
    simp [partNorm_empty_one]
  rw [hlin, ENNReal.toReal_ofReal (sqn_nn Ψ)]

/-- An indicator-restricted integral of `‖f_ω(X)‖²` over any measurable exterior-label event
is integrable and at most `‖f(X)‖²`. -/
theorem restricted_partAmpl_integral (cell : V → ι) (extCells : Finset ι) (X : Finset V)
    (Ψ : Cfg V → ℂ) (P : ExtLabel V extCells → Prop) [DecidablePred P]
    (hP : MeasurableSet {ω | P ω}) :
    Integrable (fun ω => if P ω then sqn (partAmpl cell extCells X ω Ψ) else 0)
      (extLabelMeasure V extCells) ∧
    ∫ ω, (if P ω then sqn (partAmpl cell extCells X ω Ψ) else 0)
      ∂extLabelMeasure V extCells ≤ sqn Ψ := by
  obtain ⟨hi, heq⟩ := integral_sqn_partAmpl cell extCells X Ψ
  have hind : (fun ω => if P ω then sqn (partAmpl cell extCells X ω Ψ) else 0) =
      {ω | P ω}.indicator (fun ω => sqn (partAmpl cell extCells X ω Ψ)) := by
    funext ω; by_cases h : P ω <;> simp [Set.indicator, h]
  have hi' : Integrable (fun ω => if P ω then sqn (partAmpl cell extCells X ω Ψ) else 0)
      (extLabelMeasure V extCells) := by
    rw [hind]; exact hi.indicator hP
  refine ⟨hi', (integral_mono hi' hi fun ω => ?_).trans heq.le⟩
  split_ifs
  · exact le_rfl
  · exact sqn_nn _

/-- Marginalization over all exterior cells except one (`i₀ : ↥extCells`). -/
theorem integral_ext_one_cell (cell : V → ι) (extCells : Finset ι) (X T₀ : Finset V)
    (i₀ : ↥extCells)
    (hT₀ : ∀ k : ↥extCells, k ≠ i₀ → Disjoint (cellSites cell X k.1) T₀)
    (Ψ : Cfg V → ℂ) (ρ : Label V → Cfg V → ℂ)
    (hρ : ∀ σ, Measurable fun p => ρ p σ) (hρb : ∃ M : ℝ, ∀ p σ, ‖ρ p σ‖ ≤ M)
    (φ : Label V → Prop) [DecidablePred φ] (hφ : MeasurableSet {p | φ p}) :
    let S := (Finset.univ : Finset ↥extCells).erase i₀
    let T_all := T₀ ∪ S.biUnion (fun k => cellSites cell X k.1)
    Integrable (fun ω : ExtLabel V extCells =>
      if φ (ω i₀) then
        partNorm T_all (fun σ => ρ (ω i₀) σ *
          ∏ k ∈ S, cellVec (cellSites cell X k.1) (ω k) σ) Ψ
      else 0) (extLabelMeasure V extCells) ∧
    ∫ ω : ExtLabel V extCells,
      (if φ (ω i₀) then
        partNorm T_all (fun σ => ρ (ω i₀) σ *
          ∏ k ∈ S, cellVec (cellSites cell X k.1) (ω k) σ) Ψ
      else 0) ∂extLabelMeasure V extCells =
      ∫ p : Label V, (if φ p then partNorm T₀ (ρ p) Ψ else 0) ∂labelMeasure V := by
  intro S T_all
  obtain ⟨M, hM⟩ := hρb
  obtain ⟨hm, hi⟩ := integrable_ext_partNorm cell extCells X T_all S Ψ
    (fun ω => ρ (ω i₀)) (fun ω => φ (ω i₀))
    (fun σ => (hρ σ).comp (measurable_pi_apply i₀))
    ⟨M, fun ω σ => hM (ω i₀) σ⟩
    (hφ.preimage (measurable_pi_apply i₀))
  refine ⟨hi, ?_⟩
  have hm' : Measurable (fun p : Label V => if φ p then partNorm T₀ (ρ p) Ψ else 0) :=
    Measurable.ite hφ (measurable_partNorm_fun T₀ ρ hρ Ψ) measurable_const
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => by split_ifs <;> [exact partNorm_nn _ _ _; exact le_rfl])
      hm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun p => by split_ifs <;> [exact partNorm_nn _ _ _; exact le_rfl])
      hm'.aestronglyMeasurable]
  congr 1
  have hun : ({i₀} : Finset ↥extCells) ∪ S = Finset.univ := by
    rw [← Finset.insert_eq, Finset.insert_erase (Finset.mem_univ i₀)]
  have hd : Disjoint ({i₀} : Finset ↥extCells) S :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i₀ _)
  refine (lintegral_ext_split extCells {i₀} S hun hd _
    (ENNReal.measurable_ofReal.comp hm)).trans ?_
  have hmarg := lmarginal_extCells_cond cell extCells X T₀ S
    (fun k hk => hT₀ k (Finset.ne_of_mem_erase hk)) Ψ
    (fun ω => ρ (ω i₀)) (fun ω => φ (ω i₀))
    (fun ω ω' h => by rw [h i₀ (Finset.notMem_erase i₀ _)])
    (fun ω ω' h => by rw [h i₀ (Finset.notMem_erase i₀ _)])
  refine (congrFun (congrArg (lmarginal (fun _ : ↥extCells => labelMeasure V) {i₀}) hmarg) _).trans ?_
  rw [lmarginal_singleton]
  refine lintegral_congr fun p => ?_
  simp only [Function.update_self]

/-- Specialization of `integral_ext_one_cell` to `sqn (partAmpl ...)` for an event on one
exterior cell `i₀`. -/
theorem integral_partAmpl_one_cell (cell : V → ι) (extCells : Finset ι) (X : Finset V)
    (Ψ : Cfg V → ℂ) (i₀ : ↥extCells) (φ : Label V → Prop) [DecidablePred φ]
    (hφ : MeasurableSet {p | φ p}) :
    Integrable (fun ω : ExtLabel V extCells =>
      if φ (ω i₀) then sqn (partAmpl cell extCells X ω Ψ) else 0)
      (extLabelMeasure V extCells) ∧
    ∫ ω : ExtLabel V extCells,
      (if φ (ω i₀) then sqn (partAmpl cell extCells X ω Ψ) else 0)
      ∂extLabelMeasure V extCells =
      ∫ p : Label V,
        (if φ p then partNorm (cellSites cell X i₀.1)
          (cellVec (cellSites cell X i₀.1) p) Ψ else 0) ∂labelMeasure V := by
  obtain ⟨M, _, hM⟩ := cellVec_bounded (cellSites cell X i₀.1)
  have h := integral_ext_one_cell cell extCells X (cellSites cell X i₀.1) i₀
    (fun k hk => cellSites_disjoint_of_ne cell X (fun he => hk (Subtype.ext he)))
    Ψ (cellVec (cellSites cell X i₀.1))
    (measurable_cellVec_label (cellSites cell X i₀.1))
    ⟨M, hM⟩ φ hφ
  have hT : cellSites cell X i₀.1 ∪
      ((Finset.univ : Finset ↥extCells).erase i₀).biUnion (fun k => cellSites cell X k.1) =
      extSpinSites cell extCells X := by
    rw [extSpinSites_eq_biUnion]
    ext z
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ,
      and_true, true_and]
    constructor
    · rintro (h0 | ⟨k, _, hk⟩)
      · exact ⟨i₀, h0⟩
      · exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      by_cases hki : k = i₀
      · exact Or.inl (hki ▸ hk)
      · exact Or.inr ⟨k, hki, hk⟩
  have hprod : ∀ ω : ExtLabel V extCells,
      (fun σ => cellVec (cellSites cell X i₀.1) (ω i₀) σ *
        ∏ k ∈ (Finset.univ : Finset ↥extCells).erase i₀,
          cellVec (cellSites cell X k.1) (ω k) σ) =
      extProdVec cell extCells X ω := by
    intro ω; funext σ
    unfold extProdVec
    exact Finset.mul_prod_erase Finset.univ
      (fun k : ↥extCells => cellVec (cellSites cell X k.1) (ω k) σ) (Finset.mem_univ i₀)
  dsimp only at h
  have hfun_eq : (fun ω : ExtLabel V extCells =>
      if φ (ω i₀) then partNorm (cellSites cell X i₀.1 ∪
        ((Finset.univ : Finset ↥extCells).erase i₀).biUnion (fun k => cellSites cell X k.1))
        (fun σ => cellVec (cellSites cell X i₀.1) (ω i₀) σ *
          ∏ k ∈ (Finset.univ : Finset ↥extCells).erase i₀,
            cellVec (cellSites cell X k.1) (ω k) σ) Ψ else 0) =
      (fun ω : ExtLabel V extCells =>
        if φ (ω i₀) then sqn (partAmpl cell extCells X ω Ψ) else 0) := by
    funext ω
    rw [hT, hprod ω, sqn_partAmpl]
  rwa [← hfun_eq]

/-- Marginalization over all exterior cells except two distinct cells (`i₀ ≠ i₁ : ↥extCells`). -/
theorem integral_ext_two_cells (cell : V → ι) (extCells : Finset ι) (X T₀ : Finset V)
    (i₀ i₁ : ↥extCells) (hi : i₀ ≠ i₁)
    (hT₀ : ∀ k : ↥extCells, k ≠ i₀ → k ≠ i₁ → Disjoint (cellSites cell X k.1) T₀)
    (Ψ : Cfg V → ℂ) (ρ : Label V → Label V → Cfg V → ℂ)
    (hρ : ∀ σ, Measurable fun p : Label V × Label V => ρ p.1 p.2 σ)
    (hρb : ∃ M : ℝ, ∀ p p' σ, ‖ρ p p' σ‖ ≤ M)
    (φ : Label V → Label V → Prop) [∀ p p', Decidable (φ p p')]
    (hφ : MeasurableSet {p : Label V × Label V | φ p.1 p.2}) :
    let S := ((Finset.univ : Finset ↥extCells).erase i₀).erase i₁
    let T_all := T₀ ∪ S.biUnion (fun k => cellSites cell X k.1)
    Integrable (fun ω : ExtLabel V extCells =>
      if φ (ω i₀) (ω i₁) then
        partNorm T_all (fun σ => ρ (ω i₀) (ω i₁) σ *
          ∏ k ∈ S, cellVec (cellSites cell X k.1) (ω k) σ) Ψ
      else 0) (extLabelMeasure V extCells) ∧
    ∫ ω : ExtLabel V extCells,
      (if φ (ω i₀) (ω i₁) then
        partNorm T_all (fun σ => ρ (ω i₀) (ω i₁) σ *
          ∏ k ∈ S, cellVec (cellSites cell X k.1) (ω k) σ) Ψ
      else 0) ∂extLabelMeasure V extCells =
      ∫ p : Label V × Label V,
        (if φ p.1 p.2 then partNorm T₀ (ρ p.1 p.2) Ψ else 0)
        ∂((labelMeasure V).prod (labelMeasure V)) := by
  haveI : SigmaFinite (labelMeasure V) := labelMeasure_sigmaFinite
  intro S T_all
  have hi₀S : i₀ ∉ S := fun h => Finset.notMem_erase i₀ _ (Finset.mem_of_mem_erase h)
  have hi₁S : i₁ ∉ S := Finset.notMem_erase i₁ _
  have hpair : Measurable (fun ω : ExtLabel V extCells => (ω i₀, ω i₁)) :=
    (measurable_pi_apply i₀).prodMk (measurable_pi_apply i₁)
  obtain ⟨M, hM⟩ := hρb
  obtain ⟨hm, hint⟩ := integrable_ext_partNorm cell extCells X T_all S Ψ
    (fun ω => ρ (ω i₀) (ω i₁)) (fun ω => φ (ω i₀) (ω i₁))
    (fun σ => (hρ σ).comp hpair)
    ⟨M, fun ω σ => hM (ω i₀) (ω i₁) σ⟩
    (hφ.preimage hpair)
  refine ⟨hint, ?_⟩
  have hm' : Measurable (fun p : Label V × Label V =>
      if φ p.1 p.2 then partNorm T₀ (ρ p.1 p.2) Ψ else 0) :=
    Measurable.ite hφ
      (measurable_partNorm_fun T₀ (fun p : Label V × Label V => ρ p.1 p.2) hρ Ψ)
      measurable_const
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => by split_ifs <;> [exact partNorm_nn _ _ _; exact le_rfl])
      hm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun p => by split_ifs <;> [exact partNorm_nn _ _ _; exact le_rfl])
      hm'.aestronglyMeasurable]
  congr 1
  have hins : insert i₀ (insert i₁ S) = Finset.univ := by
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ _⟩),
      Finset.insert_erase (Finset.mem_univ i₀)]
  have hun : (insert i₀ {i₁} : Finset ↥extCells) ∪ S = Finset.univ := by
    rw [← hins, Finset.insert_union, ← Finset.insert_eq]
  have hd : Disjoint (insert i₀ {i₁} : Finset ↥extCells) S := by
    rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨hi₀S, hi₁S⟩
  refine (lintegral_ext_split extCells (insert i₀ {i₁}) S hun hd _
    (ENNReal.measurable_ofReal.comp hm)).trans ?_
  have hmarg := lmarginal_extCells_cond cell extCells X T₀ S
    (fun k hk => hT₀ k
      (fun he => hi₀S (he ▸ hk))
      (fun he => hi₁S (he ▸ hk))) Ψ
    (fun ω => ρ (ω i₀) (ω i₁)) (fun ω => φ (ω i₀) (ω i₁))
    (fun ω ω' h => by rw [h i₀ hi₀S, h i₁ hi₁S])
    (fun ω ω' h => by rw [h i₀ hi₀S, h i₁ hi₁S])
  refine (congrFun (congrArg (lmarginal (fun _ : ↥extCells => labelMeasure V)
    (insert i₀ {i₁})) hmarg) _).trans ?_
  have hH : Measurable (fun ω : ExtLabel V extCells => ENNReal.ofReal
      (if φ (ω i₀) (ω i₁) then partNorm T₀ (ρ (ω i₀) (ω i₁)) Ψ else 0)) :=
    ENNReal.measurable_ofReal.comp (hm'.comp hpair)
  rw [lmarginal_insert _ hH (by simpa using hi),
    lintegral_prod (fun p : Label V × Label V => ENNReal.ofReal
      (if φ p.1 p.2 then partNorm T₀ (ρ p.1 p.2) Ψ else 0))
      (ENNReal.measurable_ofReal.comp hm').aemeasurable]
  refine lintegral_congr fun p => ?_
  rw [lmarginal_singleton]
  refine lintegral_congr fun p' => ?_
  simp only [Function.update_self, Function.update_of_ne hi]

end PartialLabels

/-! ## Phase-aligned spinor difference and two-cell first-moment angle bound -/

section AngleMoment

/-- For unit spinors `χ, χ' : Fin 2 → ℂ`, aligning the conjugate spinors with
`π = wallPhase χ χ'` satisfies `‖π χ̄' - χ̄‖² ≤ 2 t(χ, χ')`. -/
theorem spinor_phase_angle_le (χ χ' : Fin 2 → ℂ) (hχ : ip χ χ = 1) (hχ' : ip χ' χ' = 1) :
    (∑ j : Fin 2, ‖wallPhase χ χ' * conj (χ' j) - conj (χ j)‖ ^ 2) ≤ 2 * angle χ χ' := by
  have hu : ‖χ 0‖ ^ 2 + ‖χ 1‖ ^ 2 = 1 := by
    have h := congrArg Complex.re hχ
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
      Complex.conj_mul'] at h
    exact_mod_cast h
  have hu' : ‖χ' 0‖ ^ 2 + ‖χ' 1‖ ^ 2 = 1 := by
    have h := congrArg Complex.re hχ'
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
      Complex.conj_mul'] at h
    exact_mod_cast h
  have hlag : ‖ip χ χ'‖ ^ 2 + ‖χ 0 * χ' 1 - χ 1 * χ' 0‖ ^ 2 = 1 := by
    have e : ‖ip χ χ'‖ ^ 2 + ‖χ 0 * χ' 1 - χ 1 * χ' 0‖ ^ 2 =
        (‖χ 0‖ ^ 2 + ‖χ 1‖ ^ 2) * (‖χ' 0‖ ^ 2 + ‖χ' 1‖ ^ 2) := by
      simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
        Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [e, hu, hu', one_mul]
  have hip_le : ‖ip χ χ'‖ ≤ 1 := by
    nlinarith [norm_nonneg (ip χ χ'), sq_nonneg ‖χ 0 * χ' 1 - χ 1 * χ' 0‖]
  have hexp : ∀ c : ℂ, ∑ j : Fin 2, ‖c * conj (χ' j) - conj (χ j)‖ ^ 2 =
      ‖c‖ ^ 2 + 1 - 2 * (c * conj (ip χ χ')).re := by
    intro c
    have h1 : ∀ u v : ℂ, ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u * conj v).re := by
      intro u v
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [Fin.sum_univ_two, h1, h1]
    simp only [norm_mul, RCLike.norm_conj, mul_pow, Complex.conj_conj, ip, dotProduct,
      Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, map_add, map_mul]
    have hre : (c * conj (χ' 0) * χ 0).re + (c * conj (χ' 1) * χ 1).re =
        (c * (χ 0 * conj (χ' 0) + χ 1 * conj (χ' 1))).re := by
      rw [← Complex.add_re]; congr 1; ring
    linear_combination ‖c‖ ^ 2 * hu' + hu - 2 * hre
  unfold wallPhase angle
  by_cases h0 : ip χ χ' = 0
  · rw [if_pos h0, hexp 1, h0]
    norm_num
  · rw [if_neg h0, hexp (ip χ χ' / (‖ip χ χ'‖ : ℂ))]
    have hnz : ‖ip χ χ'‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hpn : ‖ip χ χ' / (‖ip χ χ'‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hnz]
    have hpr : (ip χ χ' / (‖ip χ χ'‖ : ℂ) * conj (ip χ χ')).re = ‖ip χ χ'‖ := by
      have hc : ip χ χ' * conj (ip χ χ') = ((‖ip χ χ'‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hmul : ip χ χ' / (‖ip χ χ'‖ : ℂ) * conj (ip χ χ') = (‖ip χ χ'‖ : ℂ) := by
        rw [div_mul_eq_mul_div, hc]
        have hnzC : (‖ip χ χ'‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnz
        push_cast; field_simp
      rw [hmul, Complex.ofReal_re]
    rw [hpn, hpr]
    nlinarith [norm_nonneg (ip χ χ'), hip_le]

section SpinAngleFirstMoment

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma quad_add_aux (M N : Op V) (Ψ : Cfg V → ℂ) :
    quad (M + N) Ψ = quad M Ψ + quad N Ψ := by
  simp [quad, Matrix.mulVec, dotProduct, add_mul, mul_add, Finset.sum_add_distrib]

private lemma quad_sub_aux (M N : Op V) (Ψ : Cfg V → ℂ) :
    quad (M - N) Ψ = quad M Ψ - quad N Ψ := by
  simp [quad, Matrix.mulVec, dotProduct, sub_mul, mul_sub, Finset.sum_sub_distrib]

private lemma quad_sum_aux {ι : Type*} (s : Finset ι) (f : ι → Op V) (Ψ : Cfg V → ℂ) :
    quad (∑ i ∈ s, f i) Ψ = ∑ i ∈ s, quad (f i) Ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quad, Matrix.mulVec, dotProduct]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, quad_add_aux, ih]

private lemma quad_real_smul_aux (c : ℝ) (M : Op V) (Ψ : Cfg V → ℂ) :
    quad ((c : ℂ) • M) Ψ = c * quad M Ψ := by
  unfold quad
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

private lemma quad_one_aux (Ψ : Cfg V → ℂ) : quad (1 : Op V) Ψ = sqn Ψ := by
  unfold quad sqn
  rw [Matrix.one_mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma quad_mulVec_aux (G E : Op V) (Ψ : Cfg V → ℂ) :
    quad G (E *ᵥ Ψ) = quad (star E * G * E) Ψ := by
  unfold quad
  congr 1
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rfl

private lemma quad_proj_sqn (P : Op V) (h1 : IsSelfAdjoint P) (h2 : P * P = P)
    (Ψ : Cfg V → ℂ) : quad P Ψ = sqn (P *ᵥ Ψ) := by
  rw [← quad_one_aux, quad_mulVec_aux, mul_one, h1.star_eq, h2]

private lemma quad_pairs_eq_pairSum (T : Finset V) (Ψ : Cfg V → ℂ) :
    quad (∑ p ∈ T, ∑ q ∈ T.erase p, pairOp p q) Ψ = pairSum T Ψ := by
  rw [quad_sum_aux]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [quad_sum_aux]
  exact Finset.sum_congr rfl fun q hq =>
    (pairOp_proj (Finset.ne_of_mem_erase hq).symm).2.2 Ψ

private lemma totSq_union_disjoint {A A' : Finset V} (hd : Disjoint A A') :
    totSq (A ∪ A') = totSq A + totSq A' + (2 : ℂ) • ∑ a : Fin 3, spinA A a * spinA A' a := by
  have hspin : ∀ a : Fin 3, spinA (A ∪ A') a = spinA A a + spinA A' a := fun a => by
    unfold spinA; exact Finset.sum_union hd
  have hcomm : ∀ a : Fin 3, spinA A' a * spinA A a = spinA A a * spinA A' a :=
    fun a => (spinA_commute_of_disjoint hd a a).eq.symm
  unfold totSq
  rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hspin a, add_mul, mul_add, mul_add, hcomm a]
  module

private lemma continuous_nvec_coord (a : Fin 3) :
    Continuous fun χ : Fin 2 → ℂ => nvec χ a := by
  unfold nvec
  simp only [dotProduct, Matrix.mulVec]
  exact Complex.continuous_re.comp (continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).star).mul (continuous_finset_sum _ fun j _ =>
      continuous_const.mul (continuous_apply j)))

private lemma dirVec_mem_ball (z : Dir) :
    dirVec z ∈ Metric.closedBall (0 : Fin 2 → ℂ) 1 := by
  have h := dirVec_norm_sq_sum z
  rw [Fin.sum_univ_two] at h
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; fin_cases i
  · change ‖dirVec z 0‖ ≤ 1
    nlinarith [sq_nonneg ‖dirVec z 1‖, sq_nonneg (‖dirVec z 0‖ - 1)]
  · change ‖dirVec z 1‖ ≤ 1
    nlinarith [sq_nonneg ‖dirVec z 0‖, sq_nonneg (‖dirVec z 1‖ - 1)]

private lemma integrable_dir_cont {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (g : (Fin 2 → ℂ) → E) (hg : Continuous g) :
    Integrable (fun z : Dir => g (dirVec z)) dirMeasure := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin 2 → ℂ) 1).bddAbove_image
    hg.norm.continuousOn
  refine Integrable.of_bound (hg.measurable.comp measurable_dirVec).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun z => hM ⟨dirVec z, dirVec_mem_ball z, rfl⟩)

private lemma integral_dir_quad (M : (Fin 2 → ℂ) → Op V)
    (hM : ∀ σ τ, Continuous fun χ => M χ σ τ) (Ψ : Cfg V → ℂ) :
    (∫ z, quad (M (dirVec z)) Ψ ∂dirMeasure) =
      quad (Matrix.of fun σ τ => ∫ z, M (dirVec z) σ τ ∂dirMeasure) Ψ := by
  have hi : ∀ σ τ, Integrable (fun z : Dir => M (dirVec z) σ τ) dirMeasure :=
    fun σ τ => integrable_dir_cont _ (hM σ τ)
  have houter : ∀ σ, Integrable (fun z : Dir => conj (Ψ σ) *
      ∑ τ : Cfg V, M (dirVec z) σ τ * Ψ τ) dirMeasure :=
    fun σ => (integrable_finset_sum _ fun τ _ => (hi σ τ).mul_const (Ψ τ)).const_mul _
  have hall : Integrable (fun z : Dir => star Ψ ⬝ᵥ M (dirVec z) *ᵥ Ψ) dirMeasure :=
    integrable_finset_sum _ fun σ _ => houter σ
  unfold quad
  have hre : (∫ z, (star Ψ ⬝ᵥ M (dirVec z) *ᵥ Ψ).re ∂dirMeasure) =
      (∫ z, star Ψ ⬝ᵥ M (dirVec z) *ᵥ Ψ ∂dirMeasure).re :=
    integral_re hall
  rw [hre]
  apply congrArg Complex.re
  change (∫ z, ∑ σ : Cfg V, conj (Ψ σ) * ∑ τ : Cfg V, M (dirVec z) σ τ * Ψ τ ∂dirMeasure) =
    ∑ σ : Cfg V, conj (Ψ σ) * ∑ τ : Cfg V, (∫ z, M (dirVec z) σ τ ∂dirMeasure) * Ψ τ
  rw [integral_finset_sum _ fun σ _ => houter σ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_const_mul]
  congr 1
  rw [integral_finset_sum _ fun τ _ => (hi σ τ).mul_const (Ψ τ)]
  simp only [integral_mul_const]

private lemma av_topProj_zero (A : Finset V) (ν : ℕ) (hν : 2 * ν ≤ A.card) :
    (Matrix.of fun σ τ => ∫ z, topProj A (dirVec z) ν σ τ ∂dirMeasure) =
      (((((A.card - 2 * ν : ℕ) : ℝ) + 1)⁻¹ : ℝ) : ℂ) • spinProj A (A.card - 2 * ν) := by
  have hne : (((A.card - 2 * ν : ℕ) : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
  ext σ τ
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have h := integral_topProj A ν hν σ τ
  have hc : (((((A.card - 2 * ν : ℕ) : ℝ) + 1)⁻¹ : ℝ) : ℂ) =
      (((A.card - 2 * ν : ℕ) : ℂ) + 1)⁻¹ := by push_cast; rfl
  rw [hc, ← h, inv_mul_cancel_left₀ hne]

private lemma av_topProj_one (A : Finset V) (ν : ℕ) (hν : 2 * ν ≤ A.card) (a : Fin 3) :
    (Matrix.of fun σ τ => ∫ z, (nvec (dirVec z) a : ℂ) *
        topProj A (dirVec z) ν σ τ ∂dirMeasure) =
      ((((((A.card - 2 * ν : ℕ) : ℝ) + 1) *
        (((A.card - 2 * ν : ℕ) : ℝ) / 2 + 1))⁻¹ : ℝ) : ℂ) •
        (spinA A a * spinProj A (A.card - 2 * ν)) := by
  set k := A.card - 2 * ν
  have hk1 : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
  have hk2 : ((k : ℂ) / 2 + 1) ≠ 0 := by
    have hpos : (((k : ℝ) / 2 + 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    simpa using hpos
  have hne : ((k : ℂ) + 1) * ((k : ℂ) / 2 + 1) ≠ 0 := mul_ne_zero hk1 hk2
  ext σ τ
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have h := integral_topProj_one A ν hν a σ τ
  have hc : (((((k : ℝ) + 1) * ((k : ℝ) / 2 + 1))⁻¹ : ℝ) : ℂ) =
      (((k : ℂ) + 1) * ((k : ℂ) / 2 + 1))⁻¹ := by push_cast; rfl
  rw [hc, ← h, inv_mul_cancel_left₀ hne]

private lemma inv_add_inv_le {M x y : ℝ} (hM : 0 < M) (hx : M / 2 ≤ x) (hy : M / 2 ≤ y) :
    (x + y) / (x * y) ≤ 4 / M := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rw [div_le_div_iff₀ (mul_pos hx0 hy0) hM]
  have h1 : M / 2 * y ≤ x * y := mul_le_mul_of_nonneg_right hx hy0.le
  have h2 : x * (M / 2) ≤ x * y := mul_le_mul_of_nonneg_left hy hx0.le
  linarith

private lemma sector_angle_first_moment {A A' : Finset V} (hd : Disjoint A A')
    {ν ν' : ℕ} (hν : 2 * ν ≤ A.card) (hν' : 2 * ν' ≤ A'.card)
    {M : ℝ} (hM : 0 < M)
    (hkM : M / 2 ≤ ((A.card - 2 * ν : ℕ) : ℝ))
    (hkM' : M / 2 ≤ ((A'.card - 2 * ν' : ℕ) : ℝ))
    {Φ : Cfg V → ℂ}
    (hP : spinProj A (A.card - 2 * ν) *ᵥ Φ = Φ)
    (hP' : spinProj A' (A'.card - 2 * ν') *ᵥ Φ = Φ) :
    (((A.card - 2 * ν : ℕ) : ℝ) + 1) * (((A'.card - 2 * ν' : ℕ) : ℝ) + 1) *
      ∫ p : Dir × Dir, angle (dirVec p.1) (dirVec p.2) *
        quad (topProj A (dirVec p.1) ν * topProj A' (dirVec p.2) ν') Φ
        ∂(dirMeasure.prod dirMeasure) ≤
      4 / M * sqn Φ + 4 / M ^ 2 * pairSum (A ∪ A') Φ := by
  set k := A.card - 2 * ν
  set k' := A'.card - 2 * ν'
  have hcont_two : Continuous fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) =>
      ((1 - ∑ a : Fin 3, nvec p.1 a * nvec p.2 a) / 2) *
        quad (topProj A p.1 ν * topProj A' p.2 ν') Φ := by
    refine Continuous.mul ?_ ?_
    · exact (continuous_const.sub (continuous_finset_sum _ fun a _ =>
        ((continuous_nvec_coord a).comp continuous_fst).mul
        ((continuous_nvec_coord a).comp continuous_snd))).div_const 2
    · unfold quad
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply]
      exact Complex.continuous_re.comp (continuous_finset_sum _ fun σ _ =>
        continuous_const.mul (continuous_finset_sum _ fun τ _ =>
          (continuous_finset_sum _ fun α _ =>
            ((continuous_topProj A ν σ α).comp continuous_fst).mul
            ((continuous_topProj A' ν' α τ).comp continuous_snd)).mul continuous_const))
  have hint_prod : Integrable (fun p : Dir × Dir =>
      angle (dirVec p.1) (dirVec p.2) *
        quad (topProj A (dirVec p.1) ν * topProj A' (dirVec p.2) ν') Φ)
      (dirMeasure.prod dirMeasure) := by
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : Fin 2 → ℂ) 1).prod
      (isCompact_closedBall (0 : Fin 2 → ℂ) 1)).bddAbove_image hcont_two.norm.continuousOn
    have heq : (fun p : Dir × Dir => angle (dirVec p.1) (dirVec p.2) *
        quad (topProj A (dirVec p.1) ν * topProj A' (dirVec p.2) ν') Φ) =
      fun p : Dir × Dir => ((1 - ∑ a : Fin 3, nvec (dirVec p.1) a * nvec (dirVec p.2) a) / 2) *
        quad (topProj A (dirVec p.1) ν * topProj A' (dirVec p.2) ν') Φ := by
      funext p
      rw [angle_eq_nvec _ _ (dirVec_unit p.1) (dirVec_unit p.2)]
    rw [heq]
    refine Integrable.of_bound
      (hcont_two.measurable.comp (measurable_dirVec.prodMap measurable_dirVec)).aestronglyMeasurable
      B (Filter.Eventually.of_forall fun p =>
        hB ⟨(dirVec p.1, dirVec p.2), ⟨dirVec_mem_ball p.1, dirVec_mem_ball p.2⟩, rfl⟩)
  -- Evaluate the integral over `z` and `z'` via Fubini
  have hint0 : ∀ z : Dir,
      ∫ z' : Dir, quad (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') Φ ∂dirMeasure =
        (((k' : ℝ) + 1)⁻¹ : ℝ) * quad (topProj A (dirVec z) ν * spinProj A' k') Φ := by
    intro z
    rw [integral_dir_quad (fun χ' => topProj A (dirVec z) ν * topProj A' χ' ν')
      (fun σ τ => continuous_finset_sum _ fun α _ =>
        continuous_const.mul (continuous_topProj A' ν' α τ)) Φ]
    have hm : (Matrix.of fun σ τ =>
        ∫ z', (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') σ τ ∂dirMeasure) =
      topProj A (dirVec z) ν *
        (Matrix.of fun σ τ => ∫ z', topProj A' (dirVec z') ν' σ τ ∂dirMeasure) := by
      ext σ τ
      simp only [Matrix.of_apply, Matrix.mul_apply]
      rw [integral_finset_sum _ fun α _ =>
        (integrable_dir_cont _ (continuous_topProj A' ν' α τ)).const_mul _]
      exact Finset.sum_congr rfl fun α _ => integral_const_mul _ _
    rw [hm, av_topProj_zero A' ν' hν', mul_smul_comm, quad_real_smul_aux]
  have hint0_all :
      ∫ z : Dir, (∫ z' : Dir, quad (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') Φ
        ∂dirMeasure) ∂dirMeasure =
      (((k : ℝ) + 1)⁻¹ * ((k' : ℝ) + 1)⁻¹) * sqn Φ := by
    simp_rw [hint0]
    rw [integral_const_mul,
      integral_dir_quad (fun χ => topProj A χ ν * spinProj A' k')
        (fun σ τ => continuous_finset_sum _ fun α _ =>
          (continuous_topProj A ν σ α).mul continuous_const) Φ]
    have hm : (Matrix.of fun σ τ =>
        ∫ z, (topProj A (dirVec z) ν * spinProj A' k') σ τ ∂dirMeasure) =
      (Matrix.of fun σ τ => ∫ z, topProj A (dirVec z) ν σ τ ∂dirMeasure) * spinProj A' k' := by
      ext σ τ
      simp only [Matrix.of_apply, Matrix.mul_apply]
      rw [integral_finset_sum _ fun α _ =>
        (integrable_dir_cont _ (continuous_topProj A ν σ α)).mul_const _]
      exact Finset.sum_congr rfl fun α _ => integral_mul_const _ _
    rw [hm, av_topProj_zero A ν hν, smul_mul_assoc, quad_real_smul_aux]
    have hact : (spinProj A k * spinProj A' k') *ᵥ Φ = Φ := by
      rw [← Matrix.mulVec_mulVec, hP', hP]
    have hsq : quad (spinProj A k * spinProj A' k') Φ = sqn Φ := by
      unfold quad
      rw [hact, ← quad_one_aux]
      simp [quad]
    rw [hsq]; ring
  have hint1 : ∀ (a : Fin 3) (z : Dir),
      ∫ z' : Dir, (nvec (dirVec z) a * nvec (dirVec z') a) *
        quad (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') Φ ∂dirMeasure =
      ((((k' : ℝ) + 1) * ((k' : ℝ) / 2 + 1))⁻¹ : ℝ) *
        quad ((((nvec (dirVec z) a : ℂ) • topProj A (dirVec z) ν)) *
          (spinA A' a * spinProj A' k')) Φ := by
    intro a z
    have hq : ∀ z' : Dir, (nvec (dirVec z) a * nvec (dirVec z') a) *
        quad (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') Φ =
      quad ((((nvec (dirVec z) a : ℂ) • topProj A (dirVec z) ν)) *
        (((nvec (dirVec z') a : ℂ) • topProj A' (dirVec z') ν'))) Φ := by
      intro z'
      rw [smul_mul_smul_comm, ← Complex.ofReal_mul, quad_real_smul_aux]
    simp_rw [hq]
    rw [integral_dir_quad (fun χ' => (((nvec (dirVec z) a : ℂ) • topProj A (dirVec z) ν)) *
        (((nvec χ' a : ℂ) • topProj A' χ' ν')))
      (fun σ τ => continuous_finset_sum _ fun α _ => continuous_const.mul
        ((Complex.continuous_ofReal.comp (continuous_nvec_coord a)).mul
          (continuous_topProj A' ν' α τ))) Φ]
    have hm : (Matrix.of fun σ τ => ∫ z', ((((nvec (dirVec z) a : ℂ) • topProj A (dirVec z) ν)) *
          (((nvec (dirVec z') a : ℂ) • topProj A' (dirVec z') ν'))) σ τ ∂dirMeasure) =
        (((nvec (dirVec z) a : ℂ) • topProj A (dirVec z) ν)) *
          (Matrix.of fun σ τ => ∫ z', (nvec (dirVec z') a : ℂ) *
            topProj A' (dirVec z') ν' σ τ ∂dirMeasure) := by
      ext σ τ
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      rw [integral_finset_sum _ fun α _ => (integrable_dir_cont
        (fun χ' => (nvec χ' a : ℂ) * topProj A' χ' ν' α τ)
        (((Complex.continuous_ofReal.comp (continuous_nvec_coord a)).mul
          (continuous_topProj A' ν' α τ)))).const_mul _]
      exact Finset.sum_congr rfl fun α _ => integral_const_mul _ _
    rw [hm, av_topProj_one A' ν' hν' a, mul_smul_comm, quad_real_smul_aux]
  have hint1_all : ∀ a : Fin 3,
      ∫ z : Dir, (∫ z' : Dir, (nvec (dirVec z) a * nvec (dirVec z') a) *
        quad (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') Φ ∂dirMeasure) ∂dirMeasure =
      ((((k : ℝ) + 1) * ((k : ℝ) / 2 + 1))⁻¹ * (((k' : ℝ) + 1) * ((k' : ℝ) / 2 + 1))⁻¹) *
        quad (spinA A a * spinA A' a) Φ := by
    intro a
    simp_rw [hint1 a]
    rw [integral_const_mul,
      integral_dir_quad (fun χ => (((nvec χ a : ℂ) • topProj A χ ν)) *
        (spinA A' a * spinProj A' k'))
      (fun σ τ => continuous_finset_sum _ fun α _ =>
        (((Complex.continuous_ofReal.comp (continuous_nvec_coord a)).mul
          (continuous_topProj A ν σ α))).mul continuous_const) Φ]
    have hm : (Matrix.of fun σ τ => ∫ z, ((((nvec (dirVec z) a : ℂ) • topProj A (dirVec z) ν)) *
          (spinA A' a * spinProj A' k')) σ τ ∂dirMeasure) =
        (Matrix.of fun σ τ => ∫ z, (nvec (dirVec z) a : ℂ) *
          topProj A (dirVec z) ν σ τ ∂dirMeasure) * (spinA A' a * spinProj A' k') := by
      ext σ τ
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      rw [integral_finset_sum _ fun α _ => (integrable_dir_cont
        (fun χ => (nvec χ a : ℂ) * topProj A χ ν σ α)
        (((Complex.continuous_ofReal.comp (continuous_nvec_coord a)).mul
          (continuous_topProj A ν σ α)))).mul_const _]
      exact Finset.sum_congr rfl fun α _ => integral_mul_const _ _
    rw [hm, av_topProj_one A ν hν a, smul_mul_assoc, quad_real_smul_aux]
    have hcomA : spinProj A k * spinA A' a = spinA A' a * spinProj A k :=
      (spinProj_commute A k (spinA A' a) (by
        rw [commute_iff_eq]
        unfold totSq
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hc := (spinA_commute_of_disjoint hd b a).eq
        rw [mul_assoc, hc, ← mul_assoc, hc, mul_assoc])).eq
    have hact : ((spinA A a * spinProj A k) * (spinA A' a * spinProj A' k')) *ᵥ Φ =
        (spinA A a * spinA A' a) *ᵥ Φ := by
      have hm2 : (spinA A a * spinProj A k) * (spinA A' a * spinProj A' k') =
          (spinA A a * spinA A' a) * (spinProj A k * spinProj A' k') := by
        calc
          (spinA A a * spinProj A k) * (spinA A' a * spinProj A' k')
            = spinA A a * (spinProj A k * spinA A' a) * spinProj A' k' := by noncomm_ring
          _ = spinA A a * (spinA A' a * spinProj A k) * spinProj A' k' := by rw [hcomA]
          _ = (spinA A a * spinA A' a) * (spinProj A k * spinProj A' k') := by noncomm_ring
      have hfix : (spinProj A k * spinProj A' k') *ᵥ Φ = Φ := by
        rw [← Matrix.mulVec_mulVec, hP', hP]
      rw [hm2, ← Matrix.mulVec_mulVec, hfix]
    have hqeq : quad ((spinA A a * spinProj A k) * (spinA A' a * spinProj A' k')) Φ =
        quad (spinA A a * spinA A' a) Φ := by
      unfold quad; rw [hact]
    rw [hqeq]; ring
  -- Combine via Fubini and Casimir identity
  have hfub :
      ∫ p : Dir × Dir, angle (dirVec p.1) (dirVec p.2) *
        quad (topProj A (dirVec p.1) ν * topProj A' (dirVec p.2) ν') Φ
        ∂(dirMeasure.prod dirMeasure) =
      (((k : ℝ) + 1)⁻¹ * ((k' : ℝ) + 1)⁻¹ * sqn Φ -
        (((k : ℝ) + 1) * ((k : ℝ) / 2 + 1))⁻¹ * (((k' : ℝ) + 1) * ((k' : ℝ) / 2 + 1))⁻¹ *
          ∑ a : Fin 3, quad (spinA A a * spinA A' a) Φ) / 2 := by
    rw [MeasureTheory.integral_prod _ hint_prod]
    have hslice : ∀ z : Dir,
        ∫ z' : Dir, angle (dirVec z) (dirVec z') *
          quad (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') Φ ∂dirMeasure =
        ((∫ z' : Dir, quad (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') Φ ∂dirMeasure) -
          ∑ a : Fin 3, ∫ z' : Dir, (nvec (dirVec z) a * nvec (dirVec z') a) *
            quad (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') Φ ∂dirMeasure) / 2 := by
      intro z
      have hq_cont : Continuous fun χ' : Fin 2 → ℂ =>
          quad (topProj A (dirVec z) ν * topProj A' χ' ν') Φ := by
        unfold quad
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply]
        exact Complex.continuous_re.comp (continuous_finset_sum _ fun σ _ =>
          continuous_const.mul (continuous_finset_sum _ fun τ _ =>
            (continuous_finset_sum _ fun α _ =>
              continuous_const.mul (continuous_topProj A' ν' α τ)).mul continuous_const))
      have hq_int : Integrable (fun z' : Dir =>
          quad (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') Φ) dirMeasure :=
        integrable_dir_cont _ hq_cont
      have hn_int : ∀ a : Fin 3, Integrable (fun z' : Dir =>
          (nvec (dirVec z) a * nvec (dirVec z') a) *
            quad (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') Φ) dirMeasure :=
        fun a => integrable_dir_cont
          (fun χ' => (nvec (dirVec z) a * nvec χ' a) *
            quad (topProj A (dirVec z) ν * topProj A' χ' ν') Φ)
          ((continuous_const.mul (continuous_nvec_coord a)).mul hq_cont)
      have hpt : (fun z' : Dir => angle (dirVec z) (dirVec z') *
            quad (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') Φ) =
          fun z' : Dir => (quad (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') Φ -
            ∑ a : Fin 3, (nvec (dirVec z) a * nvec (dirVec z') a) *
              quad (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') Φ) / 2 := by
        funext z'
        rw [angle_eq_nvec _ _ (dirVec_unit z) (dirVec_unit z')]
        have hsum : (∑ a : Fin 3, nvec (dirVec z) a * nvec (dirVec z') a) *
            quad (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') Φ =
          ∑ a : Fin 3, (nvec (dirVec z) a * nvec (dirVec z') a) *
            quad (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') Φ := Finset.sum_mul _ _ _
        linarith
      rw [hpt, integral_div, integral_sub hq_int (integrable_finset_sum _ fun a _ => hn_int a),
        integral_finset_sum _ fun a _ => hn_int a]
    have houter0 : Integrable (fun z : Dir =>
        ∫ z' : Dir, quad (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') Φ
          ∂dirMeasure) dirMeasure := by
      simp_rw [hint0]
      refine (integrable_dir_cont (fun χ => quad (topProj A χ ν * spinProj A' k') Φ) ?_).const_mul _
      unfold quad
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply]
      exact Complex.continuous_re.comp (continuous_finset_sum _ fun σ _ =>
        continuous_const.mul (continuous_finset_sum _ fun τ _ =>
          (continuous_finset_sum _ fun α _ =>
            (continuous_topProj A ν σ α).mul continuous_const).mul continuous_const))
    have houter1 : ∀ a : Fin 3, Integrable (fun z : Dir =>
        ∫ z' : Dir, (nvec (dirVec z) a * nvec (dirVec z') a) *
          quad (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') Φ
          ∂dirMeasure) dirMeasure := by
      intro a
      simp_rw [hint1 a]
      refine (integrable_dir_cont
        (fun χ => quad ((((nvec χ a : ℂ) • topProj A χ ν)) * (spinA A' a * spinProj A' k')) Φ)
        ?_).const_mul _
      unfold quad
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      exact Complex.continuous_re.comp (continuous_finset_sum _ fun σ _ =>
        continuous_const.mul (continuous_finset_sum _ fun τ _ =>
          (continuous_finset_sum _ fun α _ =>
            ((Complex.continuous_ofReal.comp (continuous_nvec_coord a)).mul
              (continuous_topProj A ν σ α)).mul continuous_const).mul continuous_const))
    simp_rw [hslice]
    rw [integral_div, integral_sub houter0 (integrable_finset_sum _ fun a _ => houter1 a),
      integral_finset_sum _ fun a _ => houter1 a, hint0_all]
    simp_rw [hint1_all]
    rw [← Finset.mul_sum]
  have hcas : ∀ T : Finset V, pairSum T Φ =
      (T.card : ℝ) * ((T.card : ℝ) + 2) / 4 * sqn Φ - quad (totSq T) Φ := by
    intro T
    rw [← quad_pairs_eq_pairSum, sum_pairOp, quad_sub_aux]
    have hc : (((T.card : ℂ) * (T.card - 1)) / 4 + 3 * T.card / 4) =
        (((T.card : ℝ) * ((T.card : ℝ) + 2) / 4 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, quad_real_smul_aux, quad_one_aux]
  have heigA : quad (totSq A) Φ = ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1)) * sqn Φ := by
    have h1 : totSq A *ᵥ Φ = ((((k : ℝ) / 2 * ((k : ℝ) / 2 + 1) : ℝ)) : ℂ) • Φ := by
      conv_lhs => rw [← hP]
      rw [Matrix.mulVec_mulVec, ((spinProj_facts A).1 k).2.2, Matrix.smul_mulVec, hP]
    unfold quad
    rw [h1, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [← quad_one_aux]; simp [quad]
  have heigA' : quad (totSq A') Φ = ((k' : ℝ) / 2 * ((k' : ℝ) / 2 + 1)) * sqn Φ := by
    have h1 : totSq A' *ᵥ Φ = ((((k' : ℝ) / 2 * ((k' : ℝ) / 2 + 1) : ℝ)) : ℂ) • Φ := by
      conv_lhs => rw [← hP']
      rw [Matrix.mulVec_mulVec, ((spinProj_facts A').1 k').2.2, Matrix.smul_mulVec, hP']
    unfold quad
    rw [h1, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [← quad_one_aux]; simp [quad]
  have hdot : ∑ a : Fin 3, quad (spinA A a * spinA A' a) Φ =
      ((((A.card : ℝ) + A'.card) * ((A.card : ℝ) + A'.card + 2) / 4 -
        (k : ℝ) / 2 * ((k : ℝ) / 2 + 1) - (k' : ℝ) / 2 * ((k' : ℝ) / 2 + 1)) * sqn Φ -
          pairSum (A ∪ A') Φ) / 2 := by
    have h1 := hcas (A ∪ A')
    rw [Finset.card_union_of_disjoint hd, Nat.cast_add, totSq_union_disjoint hd,
      quad_add_aux, quad_add_aux, heigA, heigA',
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, quad_real_smul_aux, quad_sum_aux] at h1
    linarith
  rw [hfub, hdot]
  have hn : (k : ℝ) ≤ A.card := by exact_mod_cast (show k ≤ A.card by omega)
  have hn' : (k' : ℝ) ≤ A'.card := by exact_mod_cast (show k' ≤ A'.card by omega)
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h0' : (0 : ℝ) ≤ k' := Nat.cast_nonneg _
  have hS : 0 ≤ sqn Φ := sqn_nn Φ
  have hL : 0 ≤ pairSum (A ∪ A') Φ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by positivity
  dsimp only [k, k'] at hkM hkM' hn hn' h0 h0' ⊢
  generalize ((A.card - 2 * ν : ℕ) : ℝ) = x at *
  generalize ((A'.card - 2 * ν' : ℕ) : ℝ) = y at *
  generalize (A.card : ℝ) = n at *
  generalize (A'.card : ℝ) = n' at *
  generalize sqn Φ = S at *
  generalize pairSum (A ∪ A') Φ = L at *
  have hN : (x + y) * (x + y + 2) ≤ (n + n') * (n + n' + 2) := by nlinarith
  have e : (x + 1) * (y + 1) * (((x + 1)⁻¹ * (y + 1)⁻¹ * S -
      ((x + 1) * (x / 2 + 1))⁻¹ * ((y + 1) * (y / 2 + 1))⁻¹ *
        ((((n + n') * (n + n' + 2) / 4 - x / 2 * (x / 2 + 1) - y / 2 * (y / 2 + 1)) * S - L) /
          2)) / 2) =
      (x + y + 2) / ((x + 2) * (y + 2)) * S + (1 / ((x + 2) * (y + 2))) * L -
        (1 / ((x + 2) * (y + 2))) * ((((n + n') * (n + n' + 2) - (x + y) * (x + y + 2)) / 4) * S) := by
    field_simp
    ring
  rw [e]
  have b1 : (x + y + 2) / ((x + 2) * (y + 2)) ≤ 4 / M := by
    refine le_trans ?_ (inv_add_inv_le hM (show M / 2 ≤ x + 2 by linarith)
      (show M / 2 ≤ y + 2 by linarith))
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have b2 : 1 / ((x + 2) * (y + 2)) ≤ 4 / M ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul (show M / 2 ≤ x + 2 by linarith) (show M / 2 ≤ y + 2 by linarith)
      (by positivity) (by positivity)]
  have b3 : 0 ≤ (1 / ((x + 2) * (y + 2))) *
      ((((n + n') * (n + n' + 2) - (x + y) * (x + y + 2)) / 4) * S) := by
    have : 0 ≤ (n + n') * (n + n' + 2) - (x + y) * (x + y + 2) := by linarith
    positivity
  linarith [mul_le_mul_of_nonneg_right b1 hS, mul_le_mul_of_nonneg_right b2 hL]

private lemma two_labels_measure_eq :
    (labelMeasure V).prod (labelMeasure V) =
      ∑ B : Finset V, ∑ B' : Finset V,
        (dirMeasure.prod dirMeasure).map fun p : Dir × Dir => ((p.1, B), (p.2, B')) := by
  have h1 : labelMeasure V = Measure.sum fun B : Finset V => dirMeasure.map fun z => (z, B) := by
    unfold labelMeasure Measure.count
    rw [Measure.prod_sum_right]
    congr 1; funext B; exact Measure.prod_dirac _
  rw [h1, Measure.prod_sum, Measure.sum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun B' _ => ?_
  exact Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)

private lemma two_labels_integral_le {f : Label V × Label V → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (h : (∀ B B', Integrable (fun p : Dir × Dir => f ((p.1, B), (p.2, B')))
          (dirMeasure.prod dirMeasure)) →
      ∫ p : Dir × Dir, ∑ B : Finset V, ∑ B' : Finset V, f ((p.1, B), (p.2, B'))
        ∂(dirMeasure.prod dirMeasure) ≤ R) :
    ∫ p, f p ∂(labelMeasure V).prod (labelMeasure V) ≤ R := by
  by_cases hf : Integrable f ((labelMeasure V).prod (labelMeasure V))
  · rw [two_labels_measure_eq] at hf ⊢
    have hm : ∀ B B' : Finset V, Measurable fun p : Dir × Dir => ((p.1, B), (p.2, B')) :=
      fun B B' => by fun_prop
    have h1 := integrable_finset_sum_measure.1 hf
    have h2 := fun B => integrable_finset_sum_measure.1 (h1 B (Finset.mem_univ _))
    have h3 : ∀ B B', Integrable (fun p : Dir × Dir => f ((p.1, B), (p.2, B')))
        (dirMeasure.prod dirMeasure) := fun B B' =>
      (integrable_map_measure (h2 B B' (Finset.mem_univ _)).aestronglyMeasurable
        (hm B B').aemeasurable).1 (h2 B B' (Finset.mem_univ _))
    refine le_trans (le_of_eq ?_) (h h3)
    rw [integral_finset_sum_measure h1,
      integral_finset_sum _ fun B _ => integrable_finset_sum _ fun B' _ => h3 B B']
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [integral_finset_sum_measure (h2 B), integral_finset_sum _ fun B' _ => h3 B B']
    refine Finset.sum_congr rfl fun B' _ => ?_
    exact integral_map (hm B B').aemeasurable (h2 B B' (Finset.mem_univ _)).aestronglyMeasurable
  · rw [integral_undef hf]; exact hR

private def fewFlips (A : Finset V) : Finset ℕ :=
  (Finset.range (A.card / 2 + 1)).filter fun ν => 4 * ν ≤ A.card

private lemma sum_labels_few (A : Finset V) (f : Finset V → ℝ)
    (hf : ∀ B, ¬ (B ⊆ A ∧ 4 * B.card ≤ A.card) → f B = 0) :
    ∑ B : Finset V, f B = ∑ ν ∈ fewFlips A, ∑ B ∈ A.powersetCard ν, f B := by
  have h1 : ∑ B : Finset V, f B = ∑ B ∈ A.powerset, f B := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun B _ hB =>
      hf B fun h => hB (Finset.mem_powerset.2 h.1)
  rw [h1, Finset.sum_powerset]
  symm
  refine Finset.sum_subset ?_ fun ν hν hn => ?_
  · intro ν hν
    have := Finset.mem_range.1 (Finset.mem_filter.1 hν).1
    exact Finset.mem_range.2 (by omega)
  · refine Finset.sum_eq_zero fun B hB => hf B fun h => hn ?_
    have hc := (Finset.mem_powersetCard.1 hB).2
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by rw [← hc]; exact h.2⟩

private lemma sum_fewFlips_quad (A : Finset V) (L : Op V) (hL : Commute (totSq A) L)
    (h0 : ∀ Φ : Cfg V → ℂ, 0 ≤ quad L Φ) (Ψ : Cfg V → ℂ) :
    ∑ ν ∈ fewFlips A, quad L (spinProj A (A.card - 2 * ν) *ᵥ Ψ) ≤ quad L Ψ := by
  have hsum : ∑ ν ∈ Finset.range (A.card / 2 + 1),
      quad L (spinProj A (A.card - 2 * ν) *ᵥ Ψ) = quad L Ψ := by
    have h1 : ∀ k, quad L (spinProj A k *ᵥ Ψ) = quad (L * spinProj A k) Ψ := fun k => by
      rw [quad_mulVec_aux, ((spinProj_facts A).1 k).1.star_eq,
        (spinProj_commute A k L hL).eq, mul_assoc, ((spinProj_facts A).1 k).2.1]
    simp only [h1]
    rw [← quad_sum_aux, ← Finset.mul_sum, (spinProj_facts A).2.2.2, mul_one]
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => h0 _

private lemma sum_fewFlips_two_quad (A A' : Finset V) (L : Op V)
    (hL : Commute (totSq A) L) (hL' : Commute (totSq A') L)
    (h0 : ∀ Φ : Cfg V → ℂ, 0 ≤ quad L Φ) (Ψ : Cfg V → ℂ) :
    ∑ ν ∈ fewFlips A, ∑ ν' ∈ fewFlips A',
      quad L ((spinProj A (A.card - 2 * ν) * spinProj A' (A'.card - 2 * ν')) *ᵥ Ψ) ≤ quad L Ψ := by
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun ν' _ => ?_).trans (sum_fewFlips_quad A' L hL' h0 Ψ)
  simp only [← Matrix.mulVec_mulVec]
  exact sum_fewFlips_quad A L hL h0 _

private lemma topProj_commute_spinProj_disjoint {A A' : Finset V} (hd : Disjoint A A')
    (z : Dir) (ν k' : ℕ) (hν : 2 * ν ≤ A.card) :
    Commute (topProj A (dirVec z) ν) (spinProj A' k') := by
  by_cases hk' : spinProj A' k' = 0
  · rw [hk']; exact Commute.zero_right _
  · obtain ⟨hle, hpar⟩ := (spinProj_facts A').2.2.1 k' hk'
    set ν' := (A'.card - k') / 2
    have hν' : 2 * ν' ≤ A'.card := by omega
    have hk'_eq : A'.card - 2 * ν' = k' := by omega
    rw [← hk'_eq]
    have hne : (((A'.card - 2 * ν' : ℕ) : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
    have hav := av_topProj_zero A' ν' hν'
    have hsp : spinProj A' (A'.card - 2 * ν') =
        (((A'.card - 2 * ν' : ℕ) : ℂ) + 1) •
          Matrix.of (fun σ τ => ∫ z', topProj A' (dirVec z') ν' σ τ ∂dirMeasure) := by
      rw [hav, smul_smul]
      have hcr : (((((A'.card - 2 * ν' : ℕ) : ℝ) + 1)⁻¹ : ℝ) : ℂ) =
          (((A'.card - 2 * ν' : ℕ) : ℂ) + 1)⁻¹ := by push_cast; rfl
      have hc : (((A'.card - 2 * ν' : ℕ) : ℂ) + 1) *
          (((((A'.card - 2 * ν' : ℕ) : ℝ) + 1)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [hcr, mul_inv_cancel₀ hne]
      rw [hc, one_smul]
    rw [hsp]
    refine Commute.smul_right ?_ _
    rw [commute_iff_eq]
    ext σ τ
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have h1 : ∑ α : Cfg V, topProj A (dirVec z) ν σ α *
          (∫ z', topProj A' (dirVec z') ν' α τ ∂dirMeasure) =
        ∫ z', (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') σ τ ∂dirMeasure := by
      simp only [Matrix.mul_apply]
      rw [integral_finset_sum _ fun α _ =>
        (integrable_dir_cont _ (continuous_topProj A' ν' α τ)).const_mul _]
      exact Finset.sum_congr rfl fun α _ => (integral_const_mul _ _).symm
    have h2 : ∑ α : Cfg V, (∫ z', topProj A' (dirVec z') ν' σ α ∂dirMeasure) *
          topProj A (dirVec z) ν α τ =
        ∫ z', (topProj A' (dirVec z') ν' * topProj A (dirVec z) ν) σ τ ∂dirMeasure := by
      simp only [Matrix.mul_apply]
      rw [integral_finset_sum _ fun α _ =>
        (integrable_dir_cont _ (continuous_topProj A' ν' σ α)).mul_const _]
      exact Finset.sum_congr rfl fun α _ => (integral_mul_const _ _).symm
    rw [h1, h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z' =>
      congrFun (congrFun (topProj_commute_of_disjoint hd z z' ν ν' hν hν').eq σ) τ)

/-- First-moment bound for the spin direction mismatch `t(χ, χ') = angle χ χ'` between two
disjoint spin sets `A` and `A'` of cardinalities at least `m ≥ 1`, over labels with
`4 |B| ≤ |A|` and `4 |B'| ≤ |A'|` (Lemmas 3.3 and 3.4, used directly in Lemma 8.4). -/
theorem angle_first_moment (A A' : Finset V) (m : ℕ) (Ψ : Cfg V → ℂ)
    (hd : Disjoint A A') (hm : 1 ≤ m) (hn : m ≤ A.card) (hn' : m ≤ A'.card) :
    ∫ p : Label V × Label V,
      (if 4 * p.1.2.card ≤ A.card ∧ 4 * p.2.2.card ≤ A'.card then
        angle (dirVec p.1.1) (dirVec p.2.1) *
          partNorm (A ∪ A') (fun σ => cellVec A p.1 σ * cellVec A' p.2 σ) Ψ
      else 0) ∂((labelMeasure V).prod (labelMeasure V)) ≤
      4 / (m : ℝ) * sqn Ψ + 4 / (m : ℝ) ^ 2 * pairSum (A ∪ A') Ψ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hL_nn : ∀ Φ : Cfg V → ℂ, 0 ≤ pairSum (A ∪ A') Φ := fun _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by positivity
  have hR_nn : 0 ≤ 4 / (m : ℝ) * sqn Ψ + 4 / (m : ℝ) ^ 2 * pairSum (A ∪ A') Ψ :=
    add_nonneg (mul_nonneg (by positivity) (sqn_nn Ψ)) (mul_nonneg (by positivity) (hL_nn Ψ))
  refine two_labels_integral_le hR_nn fun hi => ?_
  let f : Finset V → Finset V → Dir × Dir → ℝ := fun B B' p =>
    if 4 * B.card ≤ A.card ∧ 4 * B'.card ≤ A'.card then
      angle (dirVec p.1) (dirVec p.2) *
        partNorm (A ∪ A') (fun σ => cellVec A (p.1, B) σ * cellVec A' (p.2, B') σ) Ψ
    else 0
  have hfi : ∀ B B', Integrable (f B B') (dirMeasure.prod dirMeasure) := hi
  change ∫ p, ∑ B, ∑ B', f B B' p ∂(dirMeasure.prod dirMeasure) ≤ _
  have hf_zeroL : ∀ (p : Dir × Dir) (B : Finset V),
      ¬ (B ⊆ A ∧ 4 * B.card ≤ A.card) → ∑ B' : Finset V, f B B' p = 0 := by
    intro p B hB
    refine Finset.sum_eq_zero fun B' _ => ?_
    dsimp only [f]
    by_cases hc : 4 * B.card ≤ A.card ∧ 4 * B'.card ≤ A'.card
    · have hnsub : ¬ B ⊆ A := fun hs => hB ⟨hs, hc.1⟩
      have hcv : (fun σ => cellVec A (p.1, B) σ * cellVec A' (p.2, B') σ) = 0 := by
        funext σ; simp [cellVec, hnsub]
      rw [if_pos hc, hcv]
      simp [partNorm]
    · rw [if_neg hc]
  have hf_zeroR : ∀ (p : Dir × Dir) (B B' : Finset V),
      ¬ (B' ⊆ A' ∧ 4 * B'.card ≤ A'.card) → f B B' p = 0 := by
    intro p B B' hB'
    dsimp only [f]
    by_cases hc : 4 * B.card ≤ A.card ∧ 4 * B'.card ≤ A'.card
    · have hnsub : ¬ B' ⊆ A' := fun hs => hB' ⟨hs, hc.2⟩
      have hcv : (fun σ => cellVec A (p.1, B) σ * cellVec A' (p.2, B') σ) = 0 := by
        funext σ; simp [cellVec, hnsub]
      rw [if_pos hc, hcv]
      simp [partNorm]
    · rw [if_neg hc]
  have hsplit : ∀ p : Dir × Dir, ∑ B, ∑ B', f B B' p =
      ∑ ν ∈ fewFlips A, ∑ ν' ∈ fewFlips A',
        ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', f B B' p := by
    intro p
    rw [sum_labels_few A _ (hf_zeroL p)]
    refine Finset.sum_congr rfl fun ν _ => ?_
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun B _ => sum_labels_few A' _ (hf_zeroR p B)
  simp only [hsplit]
  have hgi : ∀ ν ν', Integrable
      (fun p => ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', f B B' p)
      (dirMeasure.prod dirMeasure) :=
    fun ν ν' => integrable_finset_sum _ fun B _ => integrable_finset_sum _ fun B' _ => hfi B B'
  have hI : ∫ p, ∑ ν ∈ fewFlips A, ∑ ν' ∈ fewFlips A',
        ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', f B B' p
        ∂(dirMeasure.prod dirMeasure) =
      ∑ ν ∈ fewFlips A, ∑ ν' ∈ fewFlips A',
        ∫ p, ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', f B B' p
          ∂(dirMeasure.prod dirMeasure) := by
    rw [integral_finset_sum _ fun ν _ => integrable_finset_sum _ fun ν' _ => hgi ν ν']
    exact Finset.sum_congr rfl fun ν _ => integral_finset_sum _ fun ν' _ => hgi ν ν'
  rw [hI]
  have hsec : ∀ ν ∈ fewFlips A, ∀ ν' ∈ fewFlips A',
      ∫ p, ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', f B B' p
        ∂(dirMeasure.prod dirMeasure) ≤
      4 / (m : ℝ) * sqn ((spinProj A (A.card - 2 * ν) * spinProj A' (A'.card - 2 * ν')) *ᵥ Ψ) +
        4 / (m : ℝ) ^ 2 *
          pairSum (A ∪ A') ((spinProj A (A.card - 2 * ν) * spinProj A' (A'.card - 2 * ν')) *ᵥ Ψ) := by
    intro ν hν ν' hν'
    have h4 : 4 * ν ≤ A.card := (Finset.mem_filter.1 hν).2
    have h4' : 4 * ν' ≤ A'.card := (Finset.mem_filter.1 hν').2
    have h2 : 2 * ν ≤ A.card := by omega
    have h2' : 2 * ν' ≤ A'.card := by omega
    set k := A.card - 2 * ν
    set k' := A'.card - 2 * ν'
    set P := spinProj A k
    set P' := spinProj A' k'
    set Φ := (P * P') *ᵥ Ψ
    have hcPP : Commute P P' :=
      spinProj_commute A k P' (by
        have hcomA : ∀ a : Fin 3, Commute (spinA A a) P' := fun a =>
          (spinProj_commute A' k' (spinA A a) (by
            rw [commute_iff_eq]
            unfold totSq
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            have hc := (spinA_commute_of_disjoint hd.symm b a).eq
            rw [mul_assoc, hc, ← mul_assoc, hc, mul_assoc])).symm
        unfold totSq
        exact Commute.sum_left _ _ _ fun a _ => (hcomA a).mul_left (hcomA a))
    have hP : P *ᵥ Φ = Φ := by
      dsimp only [Φ]
      rw [Matrix.mulVec_mulVec, ← mul_assoc, ((spinProj_facts A).1 k).2.1]
    have hP' : P' *ᵥ Φ = Φ := by
      dsimp only [Φ]
      rw [Matrix.mulVec_mulVec, hcPP.eq, ← mul_assoc, ((spinProj_facts A').1 k').2.1]
    have hsum_eq : ∀ p : Dir × Dir,
        ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', f B B' p =
          (((k : ℝ) + 1) * ((k' : ℝ) + 1)) *
            (angle (dirVec p.1) (dirVec p.2) *
              quad (topProj A (dirVec p.1) ν * topProj A' (dirVec p.2) ν') Φ) := by
      intro p
      have heq1 : ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', f B B' p =
          angle (dirVec p.1) (dirVec p.2) *
            ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν',
              partNorm (A ∪ A') (fun σ => cellVec A (p.1, B) σ * cellVec A' (p.2, B') σ) Ψ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B' hB' => ?_
        dsimp only [f]
        rw [if_pos ⟨by rw [(Finset.mem_powersetCard.1 hB).2]; exact h4,
          by rw [(Finset.mem_powersetCard.1 hB').2]; exact h4'⟩]
      rw [heq1, sum_partNorm_cellVec_mul hd p.1 p.2 ν ν' h2 h2' Ψ]
      set F := topProj A (dirVec p.1) ν
      set F' := topProj A' (dirVec p.2) ν'
      have hPF : P * F = F := by
        dsimp only [F, topProj, P, k]
        rw [← mul_assoc, ((spinProj_facts A).1 (A.card - 2 * ν)).2.1]
      have hP'F' : P' * F' = F' := by
        dsimp only [F', topProj, P', k']
        rw [← mul_assoc, ((spinProj_facts A').1 (A'.card - 2 * ν')).2.1]
      have hcFP' : P' * F = F * P' :=
        (topProj_commute_spinProj_disjoint hd p.1 ν k' h2).eq.symm
      have hRFF' : (P * P') * (F * F') = F * F' := by
        calc
          (P * P') * (F * F') = P * (P' * F) * F' := by noncomm_ring
          _ = P * (F * P') * F' := by rw [hcFP']
          _ = (P * F) * (P' * F') := by noncomm_ring
          _ = F * F' := by rw [hPF, hP'F']
      have hRstar : star (P * P') = P * P' := by
        rw [star_mul, ((spinProj_facts A').1 k').1.star_eq,
          ((spinProj_facts A).1 k).1.star_eq, hcPP.eq]
      have hFF'star : star (F * F') = F * F' := by
        rw [star_mul, (topProj_facts A' _ (dirVec_unit p.2) ν' h2').1.star_eq,
          (topProj_facts A _ (dirVec_unit p.1) ν h2).1.star_eq,
          (topProj_commute_of_disjoint hd p.1 p.2 ν ν' h2 h2').eq]
      have hFF'R : (F * F') * (P * P') = F * F' := by
        have hs := congrArg star hRFF'
        rwa [star_mul, hRstar, hFF'star] at hs
      have hqΦ : quad (F * F') Φ = quad (F * F') Ψ := by
        dsimp only [Φ]
        rw [quad_mulVec_aux, hRstar, ← mul_assoc, hRFF', mul_assoc, hFF'R]
      rw [hqΦ]; ring
    simp_rw [hsum_eq]
    rw [integral_const_mul]
    have hk_lo : (m : ℝ) / 2 ≤ (k : ℝ) := by
      have : (m : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show m ≤ 2 * k by omega)
      linarith
    have hk'_lo : (m : ℝ) / 2 ≤ (k' : ℝ) := by
      have : (m : ℝ) ≤ 2 * (k' : ℝ) := by exact_mod_cast (show m ≤ 2 * k' by omega)
      linarith
    exact sector_angle_first_moment hd h2 h2' hm_pos hk_lo hk'_lo hP hP'
  refine (Finset.sum_le_sum fun ν hν => Finset.sum_le_sum fun ν' hν' => hsec ν hν ν' hν').trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have t1 : ∑ ν ∈ fewFlips A, ∑ ν' ∈ fewFlips A',
      sqn ((spinProj A (A.card - 2 * ν) * spinProj A' (A'.card - 2 * ν')) *ᵥ Ψ) ≤ sqn Ψ := by
    have h := sum_fewFlips_two_quad A A' 1 (Commute.one_right _) (Commute.one_right _)
      (fun Φ => by rw [quad_one_aux]; exact sqn_nn Φ) Ψ
    simpa only [quad_one_aux] using h
  have t2 : ∑ ν ∈ fewFlips A, ∑ ν' ∈ fewFlips A',
      pairSum (A ∪ A') ((spinProj A (A.card - 2 * ν) * spinProj A' (A'.card - 2 * ν')) *ᵥ Ψ) ≤
        pairSum (A ∪ A') Ψ := by
    let P_op : Op V := ∑ p ∈ A ∪ A', ∑ q ∈ (A ∪ A').erase p, pairOp p q
    have hcas_op : P_op =
        ((((A ∪ A').card : ℂ) * ((A ∪ A').card - 1)) / 4 + 3 * (A ∪ A').card / 4) •
          (1 : Op V) - totSq (A ∪ A') := sum_pairOp (A ∪ A')
    have hc : ∀ C : Finset V, C ⊆ A ∪ A' → Commute (totSq C) P_op := by
      intro C hC
      rw [hcas_op]
      refine ((Commute.one_right _).smul_right _).sub_right ?_
      unfold totSq
      exact Commute.sum_right _ _ _ fun a _ =>
        (totSq_commute_of_subset hC a).mul_right (totSq_commute_of_subset hC a)
    have h := sum_fewFlips_two_quad A A' P_op
      (hc A Finset.subset_union_left) (hc A' Finset.subset_union_right)
      (fun Φ => by rw [quad_pairs_eq_pairSum]; exact hL_nn Φ) Ψ
    dsimp only [P_op] at h
    simpa only [quad_pairs_eq_pairSum] using h
  exact add_le_add (mul_le_mul_of_nonneg_left t1 (by positivity))
    (mul_le_mul_of_nonneg_left t2 (by positivity))

end SpinAngleFirstMoment
end AngleMoment

/-! ## Torus cell partitions and the operator form `Σ(x)` (Section 8.4) -/

section TorusCells

/-- Equivalence between `HubbardDoping.Body.Near r x y` and `torusMaxDist x y ≤ r`
on `(ℤ / Lℤ)^d`. -/
theorem near_iff_torusMaxDist_le {d : Dim} {L : ℕ} [NeZero L] (r : ℕ) (x y : Sites d L) :
    Near r x y ↔ torusMaxDist x y ≤ r := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    unfold torusMaxDist
    apply Finset.sup_le
    intro j _
    obtain ⟨h1, h2⟩ := abs_le.mp (hu j)
    have heq : x j - (x + fun i => (u i : ZMod L)) j =
        ((1 : ℕ) : ZMod L) * ((-u j : ℤ) : ZMod L) := by
      simp
    rw [heq]
    simpa using distance_of_offset (L := L) (q := 1) (r := r) (-u j) (by omega) (by omega)
  · intro h
    have hr1 : torusMaxDist x y ≤ r * 1 := by rw [mul_one]; exact h
    have hcoord : ∀ j : Fin d.toNat,
        ∃ k : ℤ, -(r : ℤ) ≤ k ∧ k ≤ r ∧ x j - y j = ((1 : ℕ) : ZMod L) * (k : ZMod L) := fun j =>
      signed_offset (L := L) (q := 1) (r := r) (x j - y j) Nat.zero_lt_one (one_dvd L)
        (one_dvd _)
        ((Finset.le_sup (f := fun i => min (x i - y i).val (L - (x i - y i).val))
          (Finset.mem_univ j)).trans hr1)
    choose k hk1 hk2 hkeq using hcoord
    refine ⟨fun j => -k j, fun j => ?_, ?_⟩
    · rw [abs_neg, abs_le]
      exact ⟨hk1 j, hk2 j⟩
    · funext j
      have hj := hkeq j
      simp only [Nat.cast_one, one_mul] at hj
      simp only [Pi.add_apply, Int.cast_neg, ← hj]
      abel

lemma torusMaxDist_comm {d : Dim} {L : ℕ} [NeZero L] (x y : Sites d L) :
    torusMaxDist x y = torusMaxDist y x := by
  have hsym : ∀ (r : ℕ) (a b : Sites d L), Near r a b → Near r b a := by
    rintro r a b ⟨u, hu, rfl⟩
    refine ⟨fun j => -u j, fun j => by rw [abs_neg]; exact hu j, ?_⟩
    funext j; simp
  apply le_antisymm
  · exact (near_iff_torusMaxDist_le _ x y).mp
      (hsym _ y x ((near_iff_torusMaxDist_le _ y x).mpr le_rfl))
  · exact (near_iff_torusMaxDist_le _ y x).mp
      (hsym _ x y ((near_iff_torusMaxDist_le _ x y).mpr le_rfl))

lemma torusMaxDist_triangle {d : Dim} {L : ℕ} [NeZero L] (x y z : Sites d L) :
    torusMaxDist x z ≤ torusMaxDist x y + torusMaxDist y z := by
  obtain ⟨u₁, hu₁, rfl⟩ := (near_iff_torusMaxDist_le (torusMaxDist x y) x y).mpr le_rfl
  obtain ⟨u₂, hu₂, h2⟩ := (near_iff_torusMaxDist_le
    (torusMaxDist (x + fun j => (u₁ j : ZMod L)) z)
    (x + fun j => (u₁ j : ZMod L)) z).mpr le_rfl
  refine (near_iff_torusMaxDist_le _ x z).mp ⟨fun j => u₁ j + u₂ j, fun j => ?_, ?_⟩
  · refine (abs_add_le _ _).trans ?_
    exact_mod_cast add_le_add (hu₁ j) (hu₂ j)
  · rw [h2]; funext j; simp [add_assoc]

lemma torusMaxDist_self {d : Dim} {L : ℕ} [NeZero L] (x : Sites d L) :
    torusMaxDist x x = 0 := by
  refine Nat.eq_zero_of_le_zero ((near_iff_torusMaxDist_le 0 x x).mp ⟨0, ?_, ?_⟩)
  · intro j; simp
  · funext j; simp

lemma torusMaxDist_le_one_of_adj {d : Dim} {L : ℕ} [NeZero L] {x y : Sites d L}
    (h : (torusGraph d.toNat L).Adj x y) : torusMaxDist x y ≤ 1 := by
  obtain ⟨p, rfl⟩ := HubbardCoexistence.Phys.Crossover.exists_stepBy h
  refine (near_iff_torusMaxDist_le 1 x _).mp ⟨Pi.single p.1 (if p.2 then 1 else -1), ?_, ?_⟩
  · intro j
    by_cases hj : j = p.1
    · subst hj
      cases p.2 <;> simp
    · simp [hj]
  · funext j
    unfold HubbardCoexistence.Phys.Crossover.stepBy
    by_cases hj : j = p.1
    · subst hj
      cases p.2 <;> simp
    · simp [hj]

/-- A partition of `(ℤ / Lℤ)^d` into cells whose exterior boxes `D ⊆ E` have cardinalities
between `l^d` and `(2l)^d` and maximum-norm diameter at most `2l` (Section 8.3). -/
structure IsCellPartition (d : Dim) {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]
    (l : ℕ) (cell : Sites d L → ι) (extCells : Finset ι) : Prop where
  card_lo : ∀ x : Sites d L, cell x ∈ extCells → l ^ d.toNat ≤ (cellOf cell (cell x)).card
  card_hi : ∀ x : Sites d L, cell x ∈ extCells → (cellOf cell (cell x)).card ≤ (2 * l) ^ d.toNat
  diam_le : ∀ z w : Sites d L, cell z ∈ extCells → cell z = cell w → torusMaxDist z w ≤ 2 * l

/-- Every translated box partition `HubbardDoping.Body.cellIdx l v` with `1 ≤ l ≤ L` satisfies
`IsCellPartition` for any exterior cell family `extCells`. -/
theorem isCellPartition_cellIdx (d : Dim) {L : ℕ} [NeZero L] (l : ℕ)
    (hl : 1 ≤ l) (hL : l ≤ L) (v : Sites d L) (extCells : Finset (Sites d L)) :
    IsCellPartition d l (cellIdx l v) extCells where
  card_lo x _ := (card_fullCell l hl hL v x).1
  card_hi x _ := (card_fullCell l hl hL v x).2
  diam_le z w _ hzw := (near_iff_torusMaxDist_le (2 * l) z w).mp
    (near_of_same_cell l hl hL v z w hzw)

/-- Quadratic form `⟨Ψ, Σ(x) Ψ⟩` of Section 8.4 (with `|y - x|_∞ ≤ 1` in the first sum,
`2D` and `3D` scaling `l^{-d}` and `l^{-2d}`, and other holes `Y = X̂`):
`l^{-d} ∑_{|y - x| ≤ 1} ∑_{|p - x| ≤ 4l} P_{yp} + l^{-2d} ∑_{|p - x|, |p' - x| ≤ 4l} P_{pp'} + h_{4l}(x)`. -/
def sigmaForm (d : Dim) {L : ℕ} [NeZero L] (l : ℕ) (Y : Finset (Sites d L))
    (x : Sites d L) (Ψ : Cfg (Sites d L) → ℂ) : ℝ :=
  (∑ y : Sites d L, if torusMaxDist x y ≤ 1 then sitePairs l Y x y Ψ else 0) /
      (l : ℝ) ^ d.toNat +
    nearPairs l Y x Ψ / (l : ℝ) ^ (2 * d.toNat) +
    (if ∃ z ∈ Y, torusMaxDist x z ≤ 4 * l then sqn Ψ else 0)

/-- Nearest-neighbor version of `⟨Ψ, Σ(x) Ψ⟩`, summing the first term only over lattice
neighbors `y ~ x` of `x` in `torusGraph d.toNat L`. -/
def sigmaGraphForm (d : Dim) {L : ℕ} [NeZero L] (l : ℕ) (Y : Finset (Sites d L))
    (x : Sites d L) (Ψ : Cfg (Sites d L) → ℂ) : ℝ :=
  (∑ y : Sites d L, if (torusGraph d.toNat L).Adj x y then sitePairs l Y x y Ψ else 0) /
      (l : ℝ) ^ d.toNat +
    nearPairs l Y x Ψ / (l : ℝ) ^ (2 * d.toNat) +
    (if ∃ z ∈ Y, torusMaxDist x z ≤ 4 * l then sqn Ψ else 0)

lemma sitePairs_nonneg {d : Dim} {L : ℕ} [NeZero L] (l : ℕ) (Y : Finset (Sites d L))
    (x y : Sites d L) (Ψ : Cfg (Sites d L) → ℂ) :
    0 ≤ sitePairs l Y x y Ψ := by
  unfold sitePairs
  refine Finset.sum_nonneg fun q _ => ?_
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)
  · exact le_rfl

lemma nearPairs_nonneg {d : Dim} {L : ℕ} [NeZero L] (l : ℕ) (Y : Finset (Sites d L))
    (x : Sites d L) (Ψ : Cfg (Sites d L) → ℂ) :
    0 ≤ nearPairs l Y x Ψ := by
  unfold nearPairs
  refine Finset.sum_nonneg fun p _ => ?_
  split_ifs
  · exact sitePairs_nonneg l Y x p Ψ
  · exact le_rfl

lemma sigmaGraphForm_nonneg (d : Dim) {L : ℕ} [NeZero L] (l : ℕ) (Y : Finset (Sites d L))
    (x : Sites d L) (Ψ : Cfg (Sites d L) → ℂ) :
    0 ≤ sigmaGraphForm d l Y x Ψ := by
  unfold sigmaGraphForm
  refine add_nonneg (add_nonneg (div_nonneg (Finset.sum_nonneg fun y _ => ?_) (by positivity))
    (div_nonneg (nearPairs_nonneg l Y x Ψ) (by positivity))) ?_
  · split_ifs
    · exact sitePairs_nonneg l Y x y Ψ
    · exact le_rfl
  · split_ifs
    · exact sqn_nn Ψ
    · exact le_rfl

lemma sigmaGraphForm_le_sigmaForm (d : Dim) {L : ℕ} [NeZero L] (l : ℕ)
    (Y : Finset (Sites d L)) (x : Sites d L) (Ψ : Cfg (Sites d L) → ℂ) :
    sigmaGraphForm d l Y x Ψ ≤ sigmaForm d l Y x Ψ := by
  have hl : (0 : ℝ) ≤ (l : ℝ) ^ d.toNat := by positivity
  unfold sigmaGraphForm sigmaForm
  refine add_le_add (add_le_add (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun y _ => ?_) hl) le_rfl) le_rfl
  by_cases hadj : (torusGraph d.toNat L).Adj x y
  · rw [if_pos hadj, if_pos (torusMaxDist_le_one_of_adj hadj)]
  · rw [if_neg hadj]
    split_ifs
    · exact sitePairs_nonneg l Y x y Ψ
    · exact le_rfl

lemma sigmaForm_nonneg (d : Dim) {L : ℕ} [NeZero L] (l : ℕ) (Y : Finset (Sites d L))
    (x : Sites d L) (Ψ : Cfg (Sites d L) → ℂ) :
    0 ≤ sigmaForm d l Y x Ψ :=
  (sigmaGraphForm_nonneg d l Y x Ψ).trans (sigmaGraphForm_le_sigmaForm d l Y x Ψ)

end TorusCells

end WeakExchange.Wall
