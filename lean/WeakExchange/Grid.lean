-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Model
public import WeakExchange.Labels
public import WeakExchange.Price
public import WeakExchange.Bounds
import Mathlib

/-!
# Grids, leaf labels and the finite grand energy

In the unscaled forms we divide all energies by R². The constant in the
volume term is the actual undoped torus energy. Its difference from the
infinite-lattice expression, divided by the number of sites, tends to zero.
-/
@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface HubbardCoexistence.Phys

inductive Kind where
  | unread | full | low | high | occupied | void
  deriving DecidableEq, Repr

def Kind.rich (u : Kind) : Prop := u = .full ∨ u = .unread
def Kind.mixed (u : Kind) : Prop := u = .low ∨ u = .high
def Kind.sparse (u : Kind) : Prop := u = .occupied ∨ u = .void

instance (u : Kind) : Decidable u.rich := by unfold Kind.rich; infer_instance
instance (u : Kind) : Decidable u.mixed := by unfold Kind.mixed; infer_instance
instance (u : Kind) : Decidable u.sparse := by unfold Kind.sparse; infer_instance

abbrev Sites (d : Dim) (L : ℕ) := Site d.toNat L
abbrev Wave (d : Dim) (L : ℕ) := TJConf (Sites d L) → ℝ

/-- Index each cube by its corner in the torus. -/
def corners (d : Dim) (L q : ℕ) [NeZero L] : Finset (Sites d L) :=
  Finset.univ.filter fun z => ∀ i, q ∣ (z i).val

/-- Pairs of cube corners at distance at most r cube steps, including diagonal neighbors. -/
def near {d : Dim} {L : ℕ} [NeZero L] (q r : ℕ) (x y : Sites d L) : Prop :=
  torusMaxDist x y ≤ r * q

/-- A square partition of unity subordinate to the enlarged grid cubes. -/
structure Grid (d : Dim) (L q : ℕ) [NeZero L] where
  positive : 0 < q
  divides : q ∣ L
  χ : Sites d L → Sites d L → ℝ
  range : ∀ a ∈ corners d L q, ∀ x, χ a x ∈ Set.Icc (0:ℝ) 1
  partition : ∀ x, ∑ a ∈ corners d L q, χ a x ^ 2 = 1
  /-- Symmetry across cube faces preserves the mass of each complete cube. -/
  mass : ∀ a ∈ corners d L q, ∑ x, χ a x ^ 2 = (q : ℝ) ^ d.toNat
  onCube : ∀ a ∈ corners d L q, ∀ x ∈ cube q a, 1 / (2:ℝ) ^ d.toNat ≤ χ a x ^ 2
  support : ∀ a ∈ corners d L q, ∀ x, χ a x ≠ 0 →
    ∃ y ∈ cube q a, 4 * torusMaxDist x y ≤ q
  overlap : ∀ x, ((corners d L q).filter fun a => χ a x ≠ 0).card ≤ 2 ^ d.toNat
  regular : ∀ a ∈ corners d L q, ∀ x y, (torusGraph d.toNat L).Adj x y →
    |χ a x - χ a y| ≤ 8 / q

variable {d : Dim} {L q : ℕ} [NeZero L]

def width (d : Dim) (J : ℝ) (q : ℕ) : ℝ := q / polaronR d (4 / J)

namespace Grid
variable (D : Grid d L q)

/-- Smoothed occupancy fraction of a base cube, relative to the reference density. -/
def occ (J : ℝ) (a : Sites d L) (X : Finset (Sites d L)) : ℝ :=
  blockCount (D.χ a) X / (rhoStarConst d * width d J q ^ d.toNat)

/-- Consequences of the label in a configuration of positive weight.
Unvisited cubes have no individual occupancy constraint. -/
def fits (J b : ℝ) (u : Kind) (a : Sites d L) (X : Finset (Sites d L)) : Prop :=
  let n := blockCount (D.χ a) X
  let r := D.occ J a X
  match u with
  | .unread => True
  | .full => 1 - b ≤ r ∧ r ≤ 2 + b
  | .low => b / 8 ≤ r ∧ r ≤ 1 - 3 * b / 4
  | .high => 2 + 3 * b / 4 ≤ r
  | .occupied => r ≤ b / 4 ∧ 1 / 32 ≤ n
  | .void => r ≤ b / 4 ∧ n ≤ 1 / 16

def allowed (J b : ℝ) (M : ℕ) (u : Sites d L → Kind) (f : Wave d L) : Prop :=
  (∀ η, f η ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η)) ∧
  ∀ a ∈ corners d L q, ¬ (u a).rich →
    ∀ z ∈ corners d L q, near (d := d) q M a z → u z ≠ .unread

/-- A void cube contains no hole, including in dimension two. -/
lemma void_empty {J b : ℝ} {X : Finset (Sites d L)} {a : Sites d L}
    (ha : a ∈ corners d L q) (hv : D.fits J b .void a X) :
    Disjoint (cube q a) X := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  have hlo := D.onCube a ha x hx
  have hl : D.χ a x ^ 2 ≤ blockCount (D.χ a) X :=
    Finset.single_le_sum (f := fun y => D.χ a y ^ 2) (fun _ _ => sq_nonneg _) hx'
  have hi : blockCount (D.χ a) X ≤ 1 / 16 := hv.2
  have hdim : (1 : ℝ) / 16 < 1 / (2 : ℝ) ^ d.toNat := by cases d <;> norm_num [Dim.toNat]
  exact hdim.not_ge (hlo.trans (hl.trans hi))

/-- The non-full volume in lattice sites. -/
def nonfull (d : Dim) (L q : ℕ) [NeZero L] (u : Sites d L → Kind) : ℝ :=
  (q : ℝ) ^ d.toNat * ((corners d L q).filter fun a => ¬ (u a).rich).card

/-- The contour payment of equation (3.3) in one configuration. -/
def pay (J : ℝ) (u : Sites d L → Kind) (X : Finset (Sites d L)) : ℝ :=
  let Q := corners d L q
  (∑ a ∈ Q, if (u a).mixed then 1 + D.occ J a X else 0) +
  (∑ a ∈ Q, ∑ z ∈ Q, if (u a).rich ∧ (u z).sparse ∧ torusMaxDist a z ≤ q
    then (1:ℝ) else 0) +
  ((Q.filter fun a => u a = .occupied).card : ℝ) / width d J q ^ d.toNat

def payment (J : ℝ) (u : Sites d L → Kind) (f : Wave d L) : ℝ :=
  ∑ η, ‖f η‖ ^ 2 * D.pay J u (holes η)

lemma payment_nonneg {J : ℝ} (hJ : 0 < J) (u : Sites d L → Kind) (f : Wave d L) :
    0 ≤ D.payment J u f := by
  have hr := polaronR_pos d (show 0 < 4 / J by positivity)
  have hρ := Sec1.rhoStarConst_pos d
  have hocc (a : Sites d L) (X : Finset (Sites d L)) : 0 ≤ D.occ J a X := by
    have hn : 0 ≤ blockCount (D.χ a) X := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold occ width
    positivity
  refine Finset.sum_nonneg fun η _ => mul_nonneg (sq_nonneg _) ?_
  unfold pay
  refine add_nonneg (add_nonneg (Finset.sum_nonneg fun a _ => ?_)
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun z _ => ?_)) ?_
  · split <;> [exact add_nonneg zero_le_one (hocc _ _); exact le_rfl]
  · split <;> norm_num
  · unfold width; positivity

end Grid

/-- Grand energy in original energy units. The coefficient m is the
slope of the energy per site, so the scaled slope is R²m. -/
def torusGrand (d : Dim) (L : ℕ) [NeZero L] (J m : ℝ) (h : ℕ) (f : Wave d L) : ℝ :=
  grand (stdSign _) (torusGraph d.toNat L) 1 J
    (2 * d.toReal * h - torusF d L (4 / J) 0 - m * h) f

end WeakExchange
