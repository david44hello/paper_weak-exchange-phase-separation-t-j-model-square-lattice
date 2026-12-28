-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from HubbardPlane to rectangular partitions with arbitrary interval lengths.
module

public import SquareTJ.Large31Coord
public import WeakExchange.FlexDefs
public import HubbardPlane.Body.LineVec
import Mathlib

/-!
# Observables of one label on a rectangular mesh in the plane (`SquareTJ.Large31Defs`)

The definitions of `HubbardPlane.Flip.Defs`, `HubbardPlane.Wall.Defs` and `HubbardPlane.Body.Defs` for the cells of
a `WeakExchange.Flex.Mesh`. The formulas are the same. The definitions that do not depend on the cells (`jumpOf`, `torQ`,
`cellAngle`, …) are those of `HubbardPlane`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open scoped ComplexConjugate Matrix

variable [Mesh] {L : ℕ} [NeZero L]

/-- The site `y` belongs to the set `B_D` of its cell. -/
def Flipped (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (y : T2 L) : Prop := y ∈ (ω (cellIdx l v y)).2

/-- The label with the additional flipped site `y`. -/
def addFlip (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (y : T2 L) : T2 L → Label (T2 L) :=
  Function.update ω (cellIdx l v y) ((ω (cellIdx l v y)).1, insert y (ω (cellIdx l v y)).2)

/-- `y` is isolated: all sites within distance `2b` of `y` belong to the cell of `y`, carry no hole of `Y`, and are not
flipped, apart from `y` itself. -/
def Isolated (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (y : T2 L) : Prop :=
  ∀ z, Near (2 * b) y z → cellIdx l v z = cellIdx l v y ∧ z ∉ Y ∧ (z ≠ y → ¬Flipped l v ω z)

open Classical in
/-- The energy on the free bonds inside the cells. -/
def freeE (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (β : T2 L → ℂ) : ℝ :=
  ∑ a, ∑ x, if freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0

open Classical in
/-- `∑_y ∑_a |β(y + e_a) - β(y - e_a)|²` over the isolated flipped sites. -/
def dipE (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (β : T2 L → ℂ) : ℝ :=
  ∑ y, if Flipped l v ω y ∧ Isolated b l v Y ω y then ∑ a, ‖β (y + ee a) - β (y - ee a)‖ ^ 2 else 0

/-- `m^a_B(y) = ½ (f_{B+y}(y + e_a) + f_{B+y}(y - e_a))`. -/
def meanM (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (a : Fin 2)
    (y : T2 L) : ℂ :=
  (amplAt l v Y g (addFlip l v ω y) (y + ee a) + amplAt l v Y g (addFlip l v ω y) (y - ee a)) / 2

open Classical in
/-- The integrand of `G`. -/
def gradM (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ a, ∑ y, if ¬Flipped l v ω y ∧ ¬Flipped l v ω (y + ee a) ∧ Isolated b l v Y ω y ∧ Isolated b l v Y ω (y + ee a) then
    ‖meanM l v Y g ω a (y + ee a) - meanM l v Y g ω a y‖ ^ 2 else 0

/-- The wall between the neighbouring cells `I` and `I'` is of weak type. -/
def WeakWall (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (I I' : T2 L) : Prop :=
  (∀ z ∈ Y, cellIdx l v z ≠ I ∧ cellIdx l v z ≠ I') ∧ ((ω I).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ∧
    ((ω I').2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ∧ cellAngle ω I I' ≤ κ ^ 2

/-- A weak bond: a bond across a wall of weak type whose ends are not flipped. -/
def WeakB (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (a : Fin 2) (x : T2 L) : Prop :=
  cellIdx l v x ≠ cellIdx l v (x + ee a) ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω (x + ee a) ∧
    WeakWall κ l v Y ω (cellIdx l v x) (cellIdx l v (x + ee a))

/-- All other bonds are dropped. -/
def DropB (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (a : Fin 2) (x : T2 L) : Prop :=
  ¬freeBond l v ω a x ∧ ¬WeakB κ l v Y ω a x

/-- A marked site: it is not flipped, and it is an end of a dropped bond whose other end is not an isolated flipped site. -/
def Marked (b : ℕ) (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (x : T2 L) : Prop :=
  ¬Flipped l v ω x ∧ ∃ a,
    (DropB κ l v Y ω a x ∧ ¬(Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a))) ∨
    (DropB κ l v Y ω a (x - ee a) ∧ ¬(Flipped l v ω (x - ee a) ∧ Isolated b l v Y ω (x - ee a)))

open Classical in
/-- The energy on the free bonds and on the bonds at the isolated flipped sites. -/
def freeStarE (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (β : T2 L → ℂ) : ℝ :=
  ∑ a, ∑ x, if freeBond l v ω a x ∨ (Flipped l v ω x ∧ Isolated b l v Y ω x) ∨
    (Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a)) then ‖β (x + ee a) - β x‖ ^ 2 else 0

/-- The complex conjugate of the direction of the cell of `x`. -/
def cbar (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (x : T2 L) (i : Fin 2) : ℂ := conj (dirVec (ω (cellIdx l v x)).1 i)

/-- The two cells at the wall that is nearest to `x` in the direction `a`. -/
def wallCell (l : ℕ) (v : T2 L) (a : Fin 2) (x : T2 L) (e : Bool) : T2 L :=
  if e then nxtCell l (wallL l v a x) a else wallL l v a x

open Classical in
/-- The energy of the jumps for given functions `g` and `N`. -/
def jumpSum (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (g : T2 L → ℂ) (N : T2 L → T2 L → ℂ) : ℝ :=
  ∑ a, ∑ x, if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) then
    ‖jumpOf ω g N (wallCell l v a x false) (wallCell l v a x true) x‖ ^ 2 / (gapLen l (wallL l v a x) a : ℝ) ^ 2 else 0

open Classical in
/-- The energy on the weak bonds. -/
def weakSum (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (g : T2 L → ℂ) : ℝ :=
  ∑ a, ∑ x, if WeakB κ l v Y ω a x then ‖g (x + ee a) - bondPhase l v ω a x * g x‖ ^ 2 else 0

open Classical in
/-- The weight of the marked sites. -/
def markSum (b : ℕ) (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (g : T2 L → ℂ) : ℝ :=
  ∑ x, if Marked b κ l v Y ω x then ‖g x‖ ^ 2 else 0

/-- A bond of `free*`: a free bond, or a bond at an isolated flipped site. -/
def StarB (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (a : Fin 2) (x : T2 L) : Prop :=
  freeBond l v ω a x ∨ (Flipped l v ω x ∧ Isolated b l v Y ω x) ∨ (Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a))

open Classical in
/-- The noise: the size of `N_D` at the walls of weak type, and its changes on the bonds. -/
def noiseSum (b : ℕ) (κ : ℝ) (l s₀ : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (N : T2 L → T2 L → ℂ) : ℝ :=
  1 / ((s₀ : ℝ) * l) * (∑ a, ∑ x, ∑ e : Bool, if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) then
      ‖N (wallCell l v a x e) x‖ ^ 2 else 0) +
    (∑ a, ∑ x, ∑ e : Bool, if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) ∧ StarB b l v Y ω a x then
      ‖N (wallCell l v a x e) (x + ee a) - N (wallCell l v a x e) x‖ ^ 2 else 0) +
    1 / (l : ℝ) * (∑ a, ∑ x, ∑ e : Bool, if WeakB κ l v Y ω a x then
      ‖N (cellIdx l v (if e then x + ee a else x)) (x + ee a) -
        bondPhase l v ω a x * N (cellIdx l v (if e then x + ee a else x)) x‖ ^ 2 else 0)

end SquareTJ.Large31
