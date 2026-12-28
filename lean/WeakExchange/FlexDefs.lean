-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted to translated rectangular partitions of variable side lengths.
module

public import WeakExchange.FlexCoord
import Mathlib

/-! # Bond and amplitude observables on variable cells -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open HubbardDoping.Spin HubbardDoping.Body HubbardTexture

variable [Mesh]

variable {d L : ℕ} [NeZero L]
/-- The bond `(x, x + e_a)` lies in a cell and none of its ends is flipped. -/
def freeBond (l : ℕ) (v : Tor d L) (ω : Tor d L → Label (Tor d L)) (a : Fin d) (x : Tor d L) : Prop :=
  cellIdx l v x = cellIdx l v (x + Pi.single a 1) ∧ x ∉ (ω (cellIdx l v x)).2 ∧
    x + Pi.single a 1 ∉ (ω (cellIdx l v x)).2

/-- A wall bond that is not given up. -/
def weakBond (l : ℕ) (v : Tor d L) (κ : ℝ) (ω : Tor d L → Label (Tor d L)) (Y : Finset (Tor d L)) (a : Fin d)
    (x : Tor d L) : Prop :=
  cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1) ∧ x ∉ (ω (cellIdx l v x)).2 ∧
    x + Pi.single a 1 ∉ (ω (cellIdx l v (x + Pi.single a 1))).2 ∧
    (∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v x ∧ cellIdx l v z ≠ cellIdx l v (x + Pi.single a 1)) ∧
    8 * (ω (cellIdx l v x)).2.card ≤ (fullCell l v (cellIdx l v x)).card ∧
    8 * (ω (cellIdx l v (x + Pi.single a 1))).2.card ≤ (fullCell l v (cellIdx l v (x + Pi.single a 1))).card ∧
    angle (dirVec (ω (cellIdx l v x)).1) (dirVec (ω (cellIdx l v (x + Pi.single a 1))).1) ≤ κ ^ 2

/-- All other bonds. -/
def droppedBond (l : ℕ) (v : Tor d L) (κ : ℝ) (ω : Tor d L → Label (Tor d L)) (Y : Finset (Tor d L)) (a : Fin d)
    (x : Tor d L) : Prop := ¬freeBond l v ω a x ∧ ¬weakBond l v κ ω Y a x

/-- The phase of a bond. It depends on the label only. -/
def bondPhase (l : ℕ) (v : Tor d L) (ω : Tor d L → Label (Tor d L)) (a : Fin d) (x : Tor d L) : ℂ :=
  if cellIdx l v x = cellIdx l v (x + Pi.single a 1) then 1 else
    wallPhase (dirVec (ω (cellIdx l v x)).1) (dirVec (ω (cellIdx l v (x + Pi.single a 1))).1)

/-- The amplitude for the label `ω`. -/
def amplAt (l : ℕ) (v : Tor d L) (Y : Finset (Tor d L)) (g : Tor d L → Cfg (Tor d L) → ℂ)
    (ω : Tor d L → Label (Tor d L)) (x : Tor d L) : ℂ := ampl (cellIdx l v) (insert x Y) ω (g x)

/-- The site `y` belongs to the set `B_D` of its cell. -/
def Flipped (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) (y : T3 L) : Prop := y ∈ (ω (cellIdx l v y)).2

/-- The label with the additional flipped site `y`. -/
def addFlip (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) (y : T3 L) : T3 L → Label (T3 L) :=
  Function.update ω (cellIdx l v y) ((ω (cellIdx l v y)).1, insert y (ω (cellIdx l v y)).2)

/-- `y` is isolated from the flipped sites: all sites within distance `2b` of `y` belong to the cell of `y`, carry no hole of
`Y`, and are not flipped, apart from `y` itself. -/
def Isolated (b l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (y : T3 L) : Prop :=
  ∀ z, Near (2 * b) y z → cellIdx l v z = cellIdx l v y ∧ z ∉ Y ∧ (z ≠ y → ¬Flipped l v ω z)

open Classical in
/-- The energy on the free bonds inside the cells. -/
def freeE (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) (β : T3 L → ℂ) : ℝ :=
  ∑ a, ∑ x, if freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0

open Classical in
/-- `∑_y ∑_a |β(y + e_a) - β(y - e_a)|²` over the isolated flipped sites. -/
def dipE (b l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (β : T3 L → ℂ) : ℝ :=
  ∑ y, if Flipped l v ω y ∧ Isolated b l v Y ω y then ∑ a, ‖β (y + ee a) - β (y - ee a)‖ ^ 2 else 0

/-- `m^a_B(y) = ½ (f_{B+y}(y + e_a) + f_{B+y}(y - e_a))` of equation (4.2). -/
def meanM (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ) (ω : T3 L → Label (T3 L)) (a : Fin 3)
    (y : T3 L) : ℂ :=
  (amplAt l v Y g (addFlip l v ω y) (y + ee a) + amplAt l v Y g (addFlip l v ω y) (y - ee a)) / 2

open Classical in
/-- The integrand of `G` in equation (4.3): `∑_{y,a} |m^a_B(y + e_a) - m^a_B(y)|²` over the `y` such that `y` and `y + e_a` do not
belong to `B` and are isolated from `B`. -/
def gradM (b l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ) (ω : T3 L → Label (T3 L)) : ℝ :=
  ∑ a, ∑ y, if ¬Flipped l v ω y ∧ ¬Flipped l v ω (y + ee a) ∧ Isolated b l v Y ω y ∧ Isolated b l v Y ω (y + ee a) then
    ‖meanM l v Y g ω a (y + ee a) - meanM l v Y g ω a y‖ ^ 2 else 0

/-- The wall between the neighbouring cells `I` and `I'` is of weak type. -/
def WeakWall (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (I I' : T3 L) : Prop :=
  (∀ z ∈ Y, cellIdx l v z ≠ I ∧ cellIdx l v z ≠ I') ∧ ((ω I).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 ∧
    ((ω I').2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 ∧ cellAngle ω I I' ≤ κ ^ 2

/-- A weak bond: a bond across a wall of weak type whose ends are not flipped. -/
def WeakB (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (a : Fin 3) (x : T3 L) : Prop :=
  cellIdx l v x ≠ cellIdx l v (x + ee a) ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω (x + ee a) ∧
    WeakWall κ l v Y ω (cellIdx l v x) (cellIdx l v (x + ee a))

/-- All other bonds are dropped. -/
def DropB (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (a : Fin 3) (x : T3 L) : Prop :=
  ¬freeBond l v ω a x ∧ ¬WeakB κ l v Y ω a x

/-- A marked site: it is not flipped, and it is an end of a dropped bond whose other end is not an isolated flipped site. -/
def Marked (b : ℕ) (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (x : T3 L) : Prop :=
  ¬Flipped l v ω x ∧ ∃ a,
    (DropB κ l v Y ω a x ∧ ¬(Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a))) ∨
    (DropB κ l v Y ω a (x - ee a) ∧ ¬(Flipped l v ω (x - ee a) ∧ Isolated b l v Y ω (x - ee a)))

open Classical in
/-- The potential of equation (A.5): `V^a(x) = t(χ_D, χ_{D'}) / ℓ²` for the wall of `x` in the direction `a`, if it is of weak
type, and `0` otherwise. -/
def potV (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (a : Fin 3) (x : T3 L) : ℝ :=
  if WeakWall κ l v Y ω (wallL l v a x) (nxtCell l (wallL l v a x) a) then
    cellAngle ω (wallL l v a x) (nxtCell l (wallL l v a x) a) / (gapLen l (wallL l v a x) a : ℝ) ^ 2 else 0

end WeakExchange.Flex
