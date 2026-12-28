-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradPaths
import Mathlib

/-!
# Differences over long distances: the statement (`CrudeGradDefs`)

`LongBound` is Lemma 5.2 (`h:lem:long`) for the concrete states, with its right side replaced by
the bounds (h:eq:before) that depend on the partition only through the wall bonds. It is a
statement about one draw, one distance `s` and one state. No mean occurs in it.

The bound of `W` in the paper has the indicator `π_y` of a site near a wall. We drop it. This
costs a factor `l` in front of the singlets. The factor `l ^ (1/10)` leaves room for the constant
`C_κ`, which is a power of `log l`. The wall bonds have the additional factor `l ^ (1/10) l / s`.
It is needed if a wall of weak type allows only `κ² l` flipped spins, as in [III], since then a
hole next to a wall that is not of weak type has a weight of the order `l` times the singlets.
The paper has `l⁻⁶ n` in the bound of `T`. We ask only for `l⁻⁵ n`, which `prop_A_2` gives.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

variable {L : ℕ} [NeZero L] {p l : ℕ} [NeZero p]

/-- The vector `s e_a`. -/
def axis (a : Fin Dim.d2.toNat) (s : ℕ) : Sites .d2 L := Pi.single a (s : ZMod L)

/-- The sum over the background and the labels of `‖F(x) - F(y)‖²`. -/
def diffAt (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L) (x y : Sites .d2 L) : ℝ :=
  CrudeApply.total (partExtCells P I) (cplx f)
    (fun Y g ω => ‖CrudeApply.field (partCellOf P) (partExtCells P I) Y g ω x -
      CrudeApply.field (partCellOf P) (partExtCells P I) Y g ω y‖ ^ 2)

/-- The price of one wall bond in `w + r + T` (second line of (h:eq:before)). -/
def longWall (l : ℕ) (x y : Sites .d2 L) (f : Wave .d2 L) : ℝ :=
  ordCost (stdSign _) x y f + ordCost (stdSign _) y x f +
    (Exclusion.siteWt f x + Exclusion.siteWt f y) / (l : ℝ) ^ 4 +
    (Crude.sigmaAt .d2 (2 * l) x f + Crude.sigmaAt .d2 (2 * l) y f)

/-- The right side of Lemma 5.2 after (h:eq:before), for one draw and the sites `U`. -/
def longPrice (P : PartDraw .d2 L p l) (s : ℕ) (U : Region .d2 L) (f : Wave .d2 L) : ℝ :=
  kinetic .d2 U f +
    (1 / (l : ℝ) + (l : ℝ) ^ ((1 : ℝ) / 10) * l / s) * (∑ e ∈ bonds .d2 L U,
      if CrudeApply.cross (partCellOf P) e.1 e.2 then longWall l e.1 e.2 f else 0) +
    (l : ℝ) ^ ((1 : ℝ) / 10) / s * (∑ x ∈ U, Crude.sigmaAt .d2 (2 * l) x f) +
    (1 / ((s : ℝ) * (l : ℝ) ^ 3) + 1 / (l : ℝ) ^ 5) * occupation .d2 U f

/-- **Lemma 5.2 (`h:lem:long`) with (h:eq:before)**, for one draw, one distance `s` and one state:
the differences of `F_ω` over the distance `s` in a direction `a`. -/
def LongBound : Prop :=
  ∃ C₃ C : ℝ, 1 ≤ C₃ ∧ 0 < C ∧ ∃ l₀ : ℕ, ∀ (l s p L : ℕ) [NeZero L] [NeZero p],
    l₀ ≤ l → C₃ * l ≤ s → C₃ * s ≤ L → CellParams L p l →
    ∀ (P : PartDraw .d2 L p l) (I : Region .d2 L), CellAdapted P I →
    ∀ Z : Region .d2 L, (∀ z ∈ Z, C₃ * s ≤ (Whitney.torusDist I z : ℝ)) →
    ∀ (f : Wave .d2 L) (a : Fin Dim.d2.toNat),
      ∑ z ∈ Z, diffAt P I f (z + axis a s) z ≤
        C * (s : ℝ) ^ 2 * longPrice P s (thicken .d2 (C₃ * s / 2) Z) f

lemma longWall_nonneg (l : ℕ) (x y : Sites .d2 L) (f : Wave .d2 L) : 0 ≤ longWall l x y f := by
  have h1 : 0 ≤ ordCost (stdSign _) x y f := Plaquette.ordCost_nonneg ..
  have h2 : 0 ≤ ordCost (stdSign _) y x f := Plaquette.ordCost_nonneg ..
  have h3 : 0 ≤ Crude.sigmaAt .d2 (2 * l) x f := Crude.sigmaAt_nonneg ..
  have h4 : 0 ≤ Crude.sigmaAt .d2 (2 * l) y f := Crude.sigmaAt_nonneg ..
  have h5 := Crude.siteWt_nonneg f x
  have h6 := Crude.siteWt_nonneg f y
  unfold longWall
  positivity

/-- The price grows with the set and falls with the distance. -/
lemma longPrice_mono (P : PartDraw .d2 L p l) {s t : ℕ} (ht : 0 < t) (hts : t ≤ s)
    {U V : Region .d2 L} (hUV : U ⊆ V) (f : Wave .d2 L) :
    longPrice P s U f ≤ longPrice P t V f := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hts' : (t : ℝ) ≤ s := by exact_mod_cast hts
  have hσ (x : Sites .d2 L) : 0 ≤ Crude.sigmaAt .d2 (2 * l) x f := Crude.sigmaAt_nonneg ..
  have hw (e : Sites .d2 L × Sites .d2 L) :
      0 ≤ if CrudeApply.cross (partCellOf P) e.1 e.2 then longWall l e.1 e.2 f else 0 := by
    split_ifs
    · exact longWall_nonneg ..
    · exact le_rfl
  have hO := Crude.occupation_nonneg .d2 U f
  unfold longPrice
  refine add_le_add (add_le_add (add_le_add (Crude.kinetic_mono hUV f) ?_) ?_) ?_
  · refine mul_le_mul (add_le_add le_rfl ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Crude.bonds_mono hUV) fun e _ _ => hw e) (Finset.sum_nonneg fun e _ => hw e) (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) ht0 hts'
  · refine mul_le_mul ?_ (Finset.sum_le_sum_of_subset_of_nonneg hUV fun x _ _ => hσ x)
      (Finset.sum_nonneg fun x _ => hσ x) (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) ht0 hts'
  · refine mul_le_mul ?_ (Crude.occupation_mono hUV f) hO (by positivity)
    refine add_le_add ?_ le_rfl
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · simp [h0]
    · have : (0 : ℝ) < l := by exact_mod_cast h0
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right hts' (by positivity))

end SquareTJ.CrudeGrad
