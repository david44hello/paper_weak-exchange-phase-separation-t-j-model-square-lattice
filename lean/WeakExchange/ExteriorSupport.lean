-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExteriorShape
import Mathlib

/-! # Separate the costs of the geometric and kinetic cutoffs -/

@[expose] public section
noncomputable section
namespace WeakExchange.Exterior
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w A C₂ : ℝ}
  {u : Sites d L → Kind} {f : Wave d L}

lemma rim_corner (D : Grid d L q) (hw : 0 < w) (hR : 0 < R)
    {O I : Region d L} {π : Law (Region d L)} (hs : SurfaceLaw d R w A q O π)
    (hi : 0 < π.weight I) {x : Sites d L} (hx : x ∈ rim d I ∪ rim d Iᶜ) :
    Whitney.cornerOf q x ∈ surfaceCubes d q O := by
  refine (hs.1 I hi).2.2.2 _ (Whitney.cornerOf_mem_corners x) ⟨x,Finset.mem_inter.mpr
    ⟨Whitney.mem_cube_cornerOf D.positive _,?_⟩⟩
  exact Crude.self_subset_thicken (by positivity) _ hx

lemma profile_constant (D : Grid d L q) (hL : 2 ≤ L) (hw : 0 < w) (hR : 0 < R)
    {O : Region d L} {π : Law (Region d L)} (hs : SurfaceLaw d R w A q O π)
    {x y : Sites d L} (hx : x ∉ (collarBoundary d q O).biUnion (cube q))
    (hd : torusMaxDist x y ≤ q) : Outside.extProfile π y = Outside.extProfile π x := by
  have hsame (I) (hi : 0 < π.weight I) : y ∈ I ↔ x ∈ I := by
    have hnear (z) (hz : z ∈ rim d I ∪ rim d Iᶜ) (h : torusMaxDist x z ≤ q) : False := by
      have hc := rim_corner D hw hR hs hi hz
      apply hx
      refine Finset.mem_biUnion.mpr ⟨_,Finset.mem_biUnion.mpr ⟨_,hc,?_⟩,
        Whitney.mem_cube_cornerOf D.positive x⟩
      exact (mem_neighborhood_iff D.positive D.divides (Finset.mem_filter.mp hc).1
        (Whitney.cornerOf_mem_corners x)).mpr (corners_near D (by simpa using h))
    constructor
    · intro hy
      by_contra h
      obtain ⟨z,hz,hdz⟩ := exists_mem_rim_le_torusMaxDist hL (Finset.mem_compl.mpr h)
        (show y ∉ Iᶜ by simp [hy])
      exact hnear z (Finset.mem_union_right _ hz) (hdz.trans hd)
    · intro h
      by_contra hy
      obtain ⟨z,hz,hdz⟩ := exists_mem_rim_le_torusMaxDist hL h hy
      exact hnear z (Finset.mem_union_left _ hz) (hdz.trans hd)
  unfold Outside.extProfile Law.mean
  apply congrArg Real.sqrt
  refine Finset.sum_congr rfl fun I _ => ?_
  rcases (π.nonnegative I).eq_or_lt with h | h
  · rw [← h,zero_mul,zero_mul]
  · simp [hsame I h]

lemma off_hot_constant (D : Grid d L q) {x y : Sites d L}
    (hx : x ∉ (hotZone d L q M R C₂ u f r).biUnion (cube q))
    (hd : torusMaxDist x y ≤ q) :
    let U := hotCore d L q M R C₂ u f r
    psiHot q U y = 1 ∧ psiTildeHot q U y = 0 := by
  apply psiHot_eq_one_outside_three D.positive D.divides
  intro Q hQ hmem
  have hc : Q ∈ corners d L q := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
  have hcx := Whitney.cornerOf_mem_corners (q := q) x
  have hcy := Whitney.cornerOf_mem_corners (q := q) y
  have hyQ := (mem_neighborhood_iff D.positive D.divides hc hcy).mp hmem
  have hxy := corners_near D (x := x) (y := y) (k := 1) (by simpa using hd)
  have := Whitney.torusMaxDist_triangle (Whitney.cornerOf q x) (Whitney.cornerOf q y) Q
  exact hx (Finset.mem_biUnion.mpr ⟨_,Finset.mem_biUnion.mpr
    ⟨Q,hQ,(mem_neighborhood_iff D.positive D.divides hc hcx).mpr (by omega)⟩,
      Whitney.mem_cube_cornerOf D.positive x⟩)

lemma axis_dist (x : Sites d L) (a : Fin d.toNat) (t : ℕ) :
    torusMaxDist x (x + Pi.single a (t : ZMod L)) ≤ t ∧
      torusMaxDist x (x - Pi.single a (t : ZMod L)) ≤ t := by
  rw [Whitney.torusMaxDist_comm x (x + _)]
  constructor <;> rw [torusMaxDist_le_iff_coordDist] <;> intro i <;>
    unfold CellSurface.coordDist <;> refine (min_le_left _ _).trans ?_ <;>
    by_cases hi : i = a <;> simp [hi,Pi.single_eq_of_ne,ZMod.val_natCast,Nat.mod_le]

lemma hotZone_subset (D : Grid d L q) :
    hotZone d L q M R C₂ u f r ⊆ corners d L q := by
  intro x hx
  obtain ⟨Q,hQ,hxQ⟩ := Finset.mem_biUnion.mp hx
  exact neighborhood_subset_corners D.divides (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1 hxQ

lemma support_split (D : Grid d L q) (hL : 2 ≤ L) (hw : 0 < w) (hR : 0 < R)
    {O : Region d L} {π : Law (Region d L)} (hs : SurfaceLaw d R w A q O π)
    {W : Window} (hst : W.stop ≤ q) (M r : ℕ) (C₂ : ℝ) (u : Sites d L → Kind) (f : Wave d L) :
    let U := hotCore d L q M R C₂ u f r
    let S := collarBoundary d q O ∪ hotZone d L q M R C₂ u f r
    ∀ x, x ∉ S.biUnion (cube q) →
      (∀ y, (torusGraph d.toNat L).Adj x y →
        Outside.extProfile π y = Outside.extProfile π x ∧
        psiHot q U y = psiHot q U x ∧ psiTildeHot q U y = psiTildeHot q U x) ∧
      (∀ a : Fin d.toNat, ∀ t : ℕ, t < W.stop →
        Outside.extProfile π (x + Pi.single a (t : ZMod L)) = Outside.extProfile π x ∧
        Outside.extProfile π (x - Pi.single a (t : ZMod L)) = Outside.extProfile π x) := by
  intro U S x hx
  unfold S at hx
  rw [Finset.union_biUnion,Finset.mem_union,not_or] at hx
  have hc := fun {y} => profile_constant D hL hw hR hs (y := y) hx.1
  have hk := fun {y} => off_hot_constant D (y := y) hx.2
  constructor
  · intro y hxy
    have hd : torusMaxDist x y ≤ q := (Whitney.torusMaxDist_of_adj hxy).le.trans D.positive
    have h0 := hk (y := x) (by simp [Whitney.torusMaxDist_self])
    exact ⟨hc hd,(hk hd).1.trans h0.1.symm,(hk hd).2.trans h0.2.symm⟩
  · intro a t ht
    exact ⟨hc ((axis_dist x a t).1.trans (ht.le.trans hst)),
      hc ((axis_dist x a t).2.trans (ht.le.trans hst))⟩

end WeakExchange.Exterior
