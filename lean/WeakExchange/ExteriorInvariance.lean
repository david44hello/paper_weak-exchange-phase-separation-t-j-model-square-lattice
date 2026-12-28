-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExteriorSupport
public import WeakExchange.OneCollar
import Mathlib

/-! # The hot cutoff is one on every charged boundary box -/

@[expose] public section
noncomputable section
namespace WeakExchange.Exterior
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w A C₂ : ℝ}
  {u : Sites d L → Kind} {f : Wave d L}

/-- On the enlarged three-cube and the surrounding cell radius there is still a
gap of at least q/2 to the hot core. The five-cube alone would be too large. -/
lemma boundary_kept (D : Grid d L q) (hr : 10 ≤ r) (h42 : 42*w*R ≤ (q:ℝ))
    {a : Sites d L} (ha : a ∈ collarBoundary d q (outerRegion d L q u r))
    {x : Sites d L} (hx : x ∈ Outside.lossRegion d L q R w a) :
    psiHot q (hotCore d L q M R C₂ u f r) x = 1 := by
  let U := hotCore d L q M R C₂ u f r
  obtain ⟨_,y,hy,hxy⟩ := Finset.mem_filter.mp hx
  obtain ⟨c,hc,hyc⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨hcc,hca⟩ := Finset.mem_filter.mp hc
  have hfar : U = ∅ ∨ q ≤ 2 * Whitney.torusDist U x := by
    by_cases he : U = ∅
    · exact .inl he
    right
    by_contra! hlt
    obtain ⟨z,hz,hxz⟩ := Whitney.exists_mem_torusDist (Finset.nonempty_iff_ne_empty.mpr he) x
    have hyx : 2*torusMaxDist y x ≤ q := by
      rw [Whitney.torusMaxDist_comm]
      exact_mod_cast (by linarith : 2*(torusMaxDist x y:ℝ) ≤ q)
    have hzy : torusMaxDist z y ≤ 1*q := by
      rw [Whitney.torusMaxDist_comm]
      have := Whitney.torusMaxDist_triangle y x z
      omega
    obtain ⟨Q,hQ,hz5⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨b,hb,hzb⟩ := Finset.mem_biUnion.mp hz5
    have hQc : Q ∈ corners d L q := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
    have hbc := Absorb.neighborhood_subset_corners D.divides hQc hb
    have hbc' := torusMaxDist_corners_le_of_mem_cube D.positive D.divides hbc hcc hzb hyc hzy
    have hbQ := (Absorb.mem_neighborhood_iff D.positive D.divides hQc hbc).mp hb
    rw [Whitney.torusMaxDist_comm] at hbQ
    have h0 : withinDist d L q u (r - 8) Q := (Finset.mem_filter.mp hQ).2
    have h1 := withinDist_step (by simpa using hca : torusMaxDist c a ≤ 1*q)
      (withinDist_step hbc' (withinDist_step hbQ h0))
    exact (collarBoundary_outerRegion_dist D.positive D.divides u (by omega) ha).2
      (withinDist_mono (by omega : r-8+2+1+1 ≤ r-4) h1)
  exact (congrArg Real.cos (hotAngle_eq_zero_of_far D.positive hfar)).trans Real.cos_zero

def kept (q : ℕ) (U : Region d L) (p : Pair d L) :=
  scalePair p (psiHot q U) (psiHot_mem_Icc q U)

lemma boundary_invariant (D : Grid d L q) (hr : 10 ≤ r)
    (hR : 0 < R) (hw : 0 < w) (h42 : 42*w*R ≤ (q:ℝ))
    {a : Sites d L} (ha : a ∈ collarBoundary d q (outerRegion d L q u r))
    (K : Cells d L R w) (W : Window) (η : ℝ) (p : Pair d L) :
    let U := hotCore d L q M R C₂ u f r
    cubeOcc (kept q U p) D R a = cubeOcc p D R a ∧
      K.charge W η C₂ q (kept q U p) a = K.charge W η C₂ q p a := by
  classical
  intro U
  let B := Outside.lossRegion d L q R w a
  have he : enlarged d L q a ⊆ B := Crude.self_subset_thicken (by positivity) _
  have hc := collarBoundary_subset_corners D.divides _ ha
  have hψ (x) (hx : x ∈ B) : psiHot q U x = 1 := boundary_kept D hr h42 ha hx
  have hΓ (x) (hx : x ∈ B) (y) (hy : y ∈ B) (i j : Fin 2) :
      (kept q U p).Γ (x,i) (y,j) = p.Γ (x,i) (y,j) := by
    rw [kept,scalePair_Γ]
    simp [hψ x hx,hψ y hy]
  have hΩ (x) (_hx : x ∈ B) :
      (x ∈ (kept q U p).Ω ↔ x ∈ p.Ω) ∧ (kept q U p).χ x = p.χ x := ⟨Iff.rfl,rfl⟩
  generalize kept q U p = p' at hΓ hΩ ⊢
  obtain ⟨ht,hbad,hq⟩ := pair_eq_on_region_invariants hΩ hΓ
  constructor
  · unfold cubeOcc
    apply congrArg (· / _)
    refine ht fun x hn => he ?_
    obtain ⟨y,hy,hxy⟩ := D.support a hc x (fun h => hn (by simp [h]))
    have hx := Whitney.mem_cube_cornerOf D.positive x
    have hxc := Whitney.cornerOf_mem_corners (q := q) x
    have hd := torusMaxDist_corners_le_of_mem_cube D.positive D.divides
      (m := 1) hxc hc hx hy (by omega)
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_filter.mpr ⟨hxc,by simpa using hd⟩,hx⟩
  · unfold Cells.charge Cells.badCharge
    dsimp only
    refine congrArg₂ (· + ·) ?_ (congrArg (fun z => max 0 (z - C₂ * ((q:ℝ)/R)^d.toNat)) (hq he W R))
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨htr,hb⟩ := hbad (Outside.cells_large_subset_thicken hw hR K hz) R η
    by_cases h : p.bad R η (K.large z)
    · rw [ite_eq_left (hb.mpr h),ite_eq_left h,htr]
    · rw [ite_eq_right (mt hb.mp h),ite_eq_right h]

end WeakExchange.Exterior
