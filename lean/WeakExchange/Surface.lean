-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.OneBody
public import WeakExchange.Local
import Mathlib

/-!
# Sets and prices at a random surface

Sites and integer displacements below are in lattice units. The widths
s and w, the volumes and the energies in the comparison are rescaled.
The grid of smaller cells is independent of the shift of the surface.
-/
@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardSurface

/-- Finite probability weights, with no order imposed on outcomes. -/
structure Law (ι : Type) [Fintype ι] where
  weight : ι → ℝ
  nonnegative : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

namespace Law
variable {ι : Type} [Fintype ι] (π : Law ι)

def mean (f : ι → ℝ) := ∑ i, π.weight i * f i

theorem mean_le {f g : ι → ℝ} (h : ∀ i, 0 < π.weight i → f i ≤ g i) :
    π.mean f ≤ π.mean g := by
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (π.nonnegative i).eq_or_lt with he|hp
  · rw [← he, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h i hp) hp.le

@[simp] lemma mean_const (c : ℝ) : π.mean (fun _ => c) = c := by
  rw [mean, ← Finset.sum_mul, π.total, one_mul]

lemma mean_add (f g : ι → ℝ) :
    π.mean (fun i => f i + g i) = π.mean f + π.mean g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

lemma mean_scale (a : ℝ) (f : ι → ℝ) :
    π.mean (fun i => a * f i) = a * π.mean f := by
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma mean_sum {κ : Type} (S : Finset κ) (f : κ → ι → ℝ) :
    π.mean (fun i => ∑ x ∈ S, f x i) = ∑ x ∈ S, π.mean (f x) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]

end Law

abbrev Region (d : Dim) (L : ℕ) := Finset (Sites d L)

variable {d : Dim} {L : ℕ} [NeZero L]

def vol (d : Dim) (R : ℝ) (Y : Region d L) := (Y.card:ℝ) / R ^ d.toNat

/-- Closed neighborhood. Empty sets give the empty neighborhood. -/
def thicken (d : Dim) (r : ℝ) (Y : Region d L) : Region d L :=
  Finset.univ.filter fun x => ∃ y ∈ Y, (torusMaxDist x y : ℝ) ≤ r

/-- Points at distance at least r, including every point for the empty set. -/
def away (d : Dim) (r : ℝ) (Y : Region d L) : Region d L :=
  Finset.univ.filter fun x => ∀ y ∈ Y, r ≤ (torusMaxDist x y : ℝ)

/-- Inner boundary consisting of the sites incident to an outgoing bond. -/
def rim (d : Dim) (Y : Region d L) : Region d L := (boundary d L Y).image Prod.fst

/-- The q-cube at a corner and its nearest neighbors in the fixed grid. -/
def enlarged (d : Dim) (L q : ℕ) [NeZero L] (z : Sites d L) : Region d L :=
  ((corners d L q).filter fun a => torusMaxDist a z ≤ q).biUnion (cube q)

def surfaceCubes (d : Dim) (q : ℕ) (O : Region d L) : Finset (Sites d L) :=
  (corners d L q).filter fun z =>
    ((cube q z) ∩ thicken d (2*q) (rim d O ∪ rim d Oᶜ)).Nonempty

/-- Small cells have side k in lattice units. The enlarged cell B has
side 40w around the geometric center of the k lattice sites. -/
structure Cells (d : Dim) (L : ℕ) (R w : ℝ) where
  k : ℕ
  pos : 0 < k
  divides : k ∣ L
  size : w * R / 8 ≤ k ∧ (k : ℝ) ≤ w * R / 4
  offset : Sites d L

namespace Cells
variable {R w : ℝ} (K : Cells d L R w)

def origins : Region d L := (corners d L K.k).image fun z => z + K.offset

def box (z : Sites d L) : Region d L := cube K.k z

def large (z : Sites d L) : Region d L :=
  open Classical in
  Finset.univ.filter fun x => ∀ j, ∃ m : ℤ,
    (m : ZMod L) = x j - z j ∧
    -(20*w*R) ≤ (m:ℝ) - (K.k - (1:ℝ))/2 ∧ (m:ℝ) - (K.k - (1:ℝ))/2 < 20*w*R

def inside (Y : Region d L) : Region d L := K.origins.filter fun a => K.box a ⊆ Y

open Classical in
def badCharge (η : ℝ) (p : Pair d L) (Y : Region d L) :=
  ∑ a ∈ K.inside Y, if p.bad R η (K.large a) then 1 + p.localTrace (K.large a) else 0

open Classical in
def emptyVolume (η : ℝ) (p : Pair d L) (Y : Region d L) :=
  ∑ a ∈ K.inside Y, if p.empty R η (K.large a) then vol d R (K.box a) else 0

def charge (W : Window) (η C₂ : ℝ) (q : ℕ) (p : Pair d L) (z : Sites d L) : ℝ :=
  let Y := enlarged d L q z
  K.badCharge η p Y + max 0 (p.q W R Y - C₂ * ((q:ℝ) / R) ^ d.toNat)

def price (W : Window) (η C₁ C₂ Cw : ℝ) (q : ℕ) (p : Pair d L) (z : Sites d L) : ℝ :=
  let s := (q:ℝ) / R
  C₁ / w * s ^ (d.toNat - 1) +
    C₁ / s * K.emptyVolume η p (enlarged d L q z) +
    Cw / s * min (K.charge W η C₂ q p z) (s ^ d.toNat)

end Cells

end WeakExchange
