-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55Defs
public import SquareTJ.SingletsGood
import Mathlib

/-!
# Proposition 4.1: the parts of the proof (`SquareTJ.CrudeSinglet`)

Statements only. `Crude55.SingletBound` follows from
* `HolePaths` and `MovePaths` ([III, Lemma 8.1] and Lemma 4.3, with the length bounded by the distance),
* `CellDense` (Lemma 4.2 and the dense labels, for the labels of one cell),
* `CellVar` (equation (4.3)),
* `CellSparse` (Section 4.4: the bound of `Y_D`),
* `CellBound` (`CellDense` and `CellSparse` together),
* `Transfer` (from one cell to the state on the torus, for one draw of the partition),
* `Crowded` (equation (3.2)).
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D
open SquareTJ.SingletsInside SquareTJ.SingletsMove SquareTJ.SingletsSmallSet
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Classical

/-! ### One cell -/

section OneCell

variable {L₁ L₂ : ℕ}

/-- The sides of a cell lie between `l` and `2 l`. -/
structure CellSize (l L₁ L₂ : ℕ) : Prop where
  three : 3 ≤ l
  lo₁ : l ≤ L₁
  hi₁ : L₁ ≤ 2 * l
  lo₂ : l ≤ L₂
  hi₂ : L₂ ≤ 2 * l

/-- What is used of the amplitudes `g_B(x)` of one hole in one cell: they vanish unless `x ∉ B` and
`2 |B| ≤ |D| - 1`, and the sum over the place of one flipped spin vanishes ([III, Lemma 8.4]). -/
structure CellAmp (g : LabelVertex L₁ L₂ → ℂ) : Prop where
  off : ∀ x B, x ∈ B ∨ L₁ * L₂ ≤ 2 * B.card → g (x, B) = 0
  zero : ∀ x B', x ∉ B' → ∑ s ∈ Finset.univ \ insert x B', g (x, insert s B') = 0

/-- The sum (4.2), for all four directions at once. -/
def cellSing (g : LabelVertex L₁ L₂ → ℂ) : ℝ :=
  ∑ B : Finset (CellPt L₁ L₂),
    ((∑ s ∈ B, ∑ x, if CellAdj x s then ‖g (x, B)‖ ^ 2 else 0) +
      (B.card : ℝ) / ((L₁ * L₂ : ℕ) : ℝ) * ∑ x, ‖g (x, B)‖ ^ 2)

/-- The part of `g` with a condition on the number of the flipped sites. -/
def cardCut (p : ℕ → Prop) (g : LabelVertex L₁ L₂ → ℂ) : LabelVertex L₁ L₂ → ℂ :=
  fun v => if p v.2.card then g v else 0

/-- The next site in the direction `a`, or the same site at the wall. -/
def up (a : Fin 2) (y : CellPt L₁ L₂) : CellPt L₁ L₂ :=
  if a = 0 then (⟨min (y.1.val + 1) (L₁ - 1), by have := y.1.isLt; omega⟩, y.2)
  else (y.1, ⟨min (y.2.val + 1) (L₂ - 1), by have := y.2.isLt; omega⟩)

/-- The previous site in the direction `a`, or the same site at the wall. -/
def dn (a : Fin 2) (y : CellPt L₁ L₂) : CellPt L₁ L₂ :=
  if a = 0 then (⟨y.1.val - 1, by have := y.1.isLt; omega⟩, y.2)
  else (y.1, ⟨y.2.val - 1, by have := y.2.isLt; omega⟩)

/-- `y` has a distance of more than `2 b` from the walls and from the other sites of `B'`. -/
def Iso (b : ℕ) (B' : Finset (CellPt L₁ L₂)) (y : CellPt L₁ L₂) : Prop :=
  2 * b ≤ y.1.val ∧ y.1.val + 2 * b < L₁ ∧ 2 * b ≤ y.2.val ∧ y.2.val + 2 * b < L₂ ∧
    ∀ z ∈ B', z ≠ y → 2 * b < cellDist y z

/-- `m^a_{B'}(y)` of [III, (5.6)]. -/
def cellM (g : LabelVertex L₁ L₂ → ℂ) (B' : Finset (CellPt L₁ L₂)) (a : Fin 2)
    (y : CellPt L₁ L₂) : ℂ :=
  (g (up a y, insert y B') + g (dn a y, insert y B')) / 2

/-- `G_D` of [III, (5.7)] with the sets `|B'| + 1 ≤ τ |D|`. -/
def cellG (b : ℕ) (τ : ℝ) (g : LabelVertex L₁ L₂ → ℂ) : ℝ :=
  ∑ B' : Finset (CellPt L₁ L₂), if (B'.card : ℝ) + 1 ≤ τ * ((L₁ * L₂ : ℕ) : ℝ) then
    ∑ a : Fin 2, ∑ y : CellPt L₁ L₂,
      if y ∉ B' ∧ up a y ∉ B' ∧ Iso b B' y ∧ Iso b B' (up a y) then
        ‖cellM g B' a (up a y) - cellM g B' a y‖ ^ 2 else 0
    else 0

/-- `4 κ²` with `κ = (log l)⁻³`. -/
def tau (l : ℕ) : ℝ := 4 * ((Real.log (l : ℝ))⁻¹ ^ 3) ^ 2

/-- **[III, Lemma 8.1]**: the hole goes from `x` to `x'`, and the flipped sites are the same at the
end. The length is bounded by the distance. -/
def HolePaths : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (l L₁ L₂ : ℕ), CellSize l L₁ L₂ → ∀ x x' : CellPt L₁ L₂,
    ∃ P : Finset (CellPt L₁ L₂) → List (LabelVertex L₁ L₂),
      (∀ B, x ∉ B → x' ∉ B →
        IsLabelPath (x, B) (x', B) (P B) ∧
        (pathEdges (P B)).length ≤ C * (1 + cellDist x x') ∧
        (∀ v ∈ P B, NearSeg (C : ℝ) x x' v.1) ∧
        (∀ v ∈ P B, ∀ b ∈ B, ∃ w ∈ insert v.1 v.2, cellDist b w ≤ C)) ∧
      ∀ e, (Finset.univ.filter fun B => x ∉ B ∧ x' ∉ B ∧ e ∈ pathEdges (P B)).card ≤ C

/-- **Lemma 4.3** with the length bounded by the distances. -/
def MovePaths : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (l L₁ L₂ : ℕ), CellSize l L₁ L₂ → ∀ x s s' : CellPt L₁ L₂,
    x ≠ s → x ≠ s' → s ≠ s' →
    ∃ P : Finset (CellPt L₁ L₂) → List (LabelVertex L₁ L₂),
      (∀ B', x ∉ B' → s ∉ B' → s' ∉ B' →
        IsLabelPath (x, insert s B') (x, insert s' B') (P B') ∧
        (pathEdges (P B')).length ≤ C * (1 + cellDist x s' + cellDist s' s) ∧
        (∀ v ∈ P B', NearSeg (C : ℝ) x s' v.1 ∨ NearSeg (C : ℝ) s' s v.1) ∧
        (∀ v ∈ P B', ∀ b ∈ B', ∃ w ∈ insert v.1 v.2, cellDist b w ≤ C)) ∧
      ∀ e, (Finset.univ.filter fun B' =>
        x ∉ B' ∧ s ∉ B' ∧ s' ∉ B' ∧ e ∈ pathEdges (P B')).card ≤ C

/-- Lemma 4.2 with (4.1), for the labels of one cell. Used for the dense labels. -/
def CellDense : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (l L₁ L₂ : ℕ), CellSize l L₁ L₂ → ∀ g : LabelVertex L₁ L₂ → ℂ, CellAmp g →
    cellSing g ≤ C * (l : ℝ) ^ 2 * labelEdgeKin g

/-- The mean of `g_B` over the positions of the hole. -/
def holeMean (g : LabelVertex L₁ L₂ → ℂ) (B : Finset (CellPt L₁ L₂)) : ℂ :=
  (1 / ((Finset.univ \ B).card : ℂ)) * ∑ x ∈ Finset.univ \ B, g (x, B)

/-- **Equation (4.3)** ([III, Corollary 8.3]), for sets of at most `ϑ |D|` flipped sites. -/
def CellVar : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (l L₁ L₂ : ℕ), CellSize l L₁ L₂ →
    ∀ ϑ : ℝ, 1 / (l : ℝ) ^ 2 ≤ ϑ → ϑ ≤ 1 / 2 → ∀ g : LabelVertex L₁ L₂ → ℂ,
    (∀ x B, x ∈ B → g (x, B) = 0) →
    (∀ x B, ϑ * ((L₁ * L₂ : ℕ) : ℝ) < (B.card : ℝ) → g (x, B) = 0) →
      ∑ B : Finset (CellPt L₁ L₂), ∑ x ∈ Finset.univ \ B, ‖g (x, B) - holeMean g B‖ ^ 2 ≤
        C * (l : ℝ) ^ 2 * labelEdgeKin g ∧
      ∑ B : Finset (CellPt L₁ L₂), ∑ s ∈ B, ∑ x ∈ Finset.univ \ B,
          (if CellAdj x s then ‖g (x, B) - holeMean g B‖ ^ 2 else 0) ≤
        C * Real.sqrt ϑ * (l : ℝ) ^ 2 * labelEdgeKin g

/-- Section 4.4 with the end of Section 4.1: labels with at most `4 κ² |D|` flipped sites. -/
def CellSparse : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ b₀ : ℕ, 1 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
    ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ L₁ L₂ : ℕ, CellSize l L₁ L₂ →
    ∀ g : LabelVertex L₁ L₂ → ℂ, CellAmp g →
    (∀ x B, tau l * ((L₁ * L₂ : ℕ) : ℝ) < (B.card : ℝ) → g (x, B) = 0) →
      cellSing g ≤ C * (l : ℝ) ^ 2 * (cellG b (tau l) g + δ * labelEdgeKin g)

/-- The bound for one cell with given constants. -/
def CellIneq (C δ : ℝ) (b l : ℕ) : Prop :=
  ∀ L₁ L₂ : ℕ, CellSize l L₁ L₂ → ∀ g : LabelVertex L₁ L₂ → ℂ, CellAmp g →
    cellSing g ≤ C * (l : ℝ) ^ 2 *
      (cellG b (tau l) g +
        labelEdgeKin (cardCut (fun n => tau l * ((L₁ * L₂ : ℕ) : ℝ) < (n : ℝ)) g) +
        δ * labelEdgeKin g)

/-- Proposition 4.1 for one cell. -/
def CellBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ b₀ : ℕ, 1 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
    ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → CellIneq C δ b l

end OneCell

/-! ### The torus -/

section Torus

variable {L : ℕ} [NeZero L]

/-- The singlets next to a hole that is alone in its cell `D`, with the weight `1 / |D|`. -/
def aloneSing {p l : ℕ} (P : PartDraw .d2 L p l) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) : ℝ :=
  ∑ J : CellIndex .d2 p, ∑ e ∈ bonds .d2 L (partCell P J),
    χ e.1 ^ 2 / ((partCell P J).card : ℝ) * ∑ z ∈ partCell P J,
      singletIn e.2 z (fun η => η e.1 = none ∧ (holes η ∩ partCell P J).card = 1) f

/-- From one cell to the state, for one draw of the partition. -/
def Transfer : Prop :=
  ∀ (C δ : ℝ) (b l : ℕ), 0 < C → 0 ≤ δ → 1 ≤ b → 3 ≤ l → CellIneq C δ b l →
    ∀ (p L : ℕ) [NeZero p] [NeZero L], CellParams L p l → 100 * l ≤ L →
    ∀ (χ : Sites .d2 L → ℝ), (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) → ∀ (f : Wave .d2 L)
      (P : PartDraw .d2 L p l),
      aloneSing P χ f ≤ 8 * C * (l : ℝ) ^ 2 *
        ((∫ ω, (partDenseKinetic p l P ((Real.log (l : ℝ))⁻¹ ^ 3) χ f ω +
            partRegularFlipG p l b P ((Real.log (l : ℝ))⁻¹ ^ 3) χ f ω)
              ∂(allMeasure (Sites .d2 L) (CellIndex .d2 p))) +
          δ * ∑ e ∈ bonds .d2 L Finset.univ, Absorb.weightedOrdCost (stdSign _) χ e.1 e.2 f)

/-- The weight of a hole at `x` with a second hole in the same cell. -/
def crowdedWt {p l : ℕ} (P : PartDraw .d2 L p l) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) : ℝ :=
  ∑ J : CellIndex .d2 p, ∑ x ∈ partCell P J, χ x ^ 2 *
    ∑ η, if η x = none ∧ 2 ≤ (holes η ∩ partCell P J).card then ‖f η‖ ^ 2 else 0

/-- **Equation (3.2)** for one draw of the partition. -/
def Crowded : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p l L : ℕ) [NeZero p] [NeZero L], 3 ≤ l → CellParams L p l → 100 * l ≤ L →
    ∀ (χ : Sites .d2 L → ℝ), (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (K : ℝ), 0 ≤ K → (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ K) →
    ∀ (f : Wave .d2 L) (P : PartDraw .d2 L p l),
      crowdedWt P χ f ≤ C * (l : ℝ) ^ 2 *
        (partCrowdedKinetic p l P χ f + K ^ 2 * occupation .d2
          (thicken .d2 (5 * (l : ℝ)) (Finset.univ.filter fun x => χ x ≠ 0)) f)

end Torus

end SquareTJ.CrudeSinglet
