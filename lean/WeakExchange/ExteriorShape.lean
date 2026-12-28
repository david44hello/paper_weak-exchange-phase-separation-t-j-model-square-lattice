-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.QuarticProfile
public import WeakExchange.LabelLaw
import Mathlib

/-! # Localization of the measured exterior and of hot supports -/

@[expose] public section
noncomputable section
namespace WeakExchange.Exterior
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w A C₂ : ℝ}
  {u : Sites d L → Kind} {f : Wave d L}

def law (hq : 2 ≤ q) (m l : ℕ) (O : Region d L) :=
  section8Law m l (quarticShiftWeights_valid d.toNat hq) O

lemma shape (D : Grid d L q) (hp : CellParams L m l) (hlq : 8 * l ≤ q)
    (hc : 10 * w * R + 6 * (l : ℝ) ≤ (q : ℝ))
    (u : Sites d L → Kind) (r : ℕ) :
    let hq : 2 ≤ q := by have := hp.l_pos; omega
    let O := outerRegion d L q u r
    SurfaceLaw d R w 10 q O (law hq m l O) :=
  (cornerCubeUnion_quartic_surfaceLaw hp D.divides hlq hc
    (show outerCorners d L q u r ⊆ corners d L q from Finset.filter_subset _ _)).1

lemma snapped_loc (hp : CellParams L m l) (hlq : 8 * l ≤ q) (hqL : q ≤ L)
    {hq : 2 ≤ q} {O I : Region d L} (hi : 0 < (law hq m l O).weight I) :
    I ⊆ thicken d (2 * (q:ℝ)) O ∧ Iᶜ ⊆ thicken d (2 * (q:ℝ)) Oᶜ := by
  unfold law section8Law at hi
  obtain ⟨⟨t,ω⟩,_,rfl⟩ := (Law.weight_map_pos_iff _ _ I).mp hi
  have haux (B : Region d L) :
      snappedBoundary m l B (shiftSite t) ω ⊆ thicken d (2 * (q:ℝ)) B := by
    intro x hx
    obtain ⟨a,ha,hxa⟩ := snappedBoundary_approx_in hp hx
    have hd : torusMaxDist (a+shiftSite t) a ≤ q := by
      rw [torusMaxDist_le_iff_coordDist]
      intro j
      unfold CellSurface.coordDist
      rw [Pi.add_apply,add_sub_cancel_left]
      refine (min_le_left _ _).trans ?_
      simp only [shiftSite, ZMod.val_natCast_of_lt ((t j).isLt.trans_le hqL)]
      exact (t j).isLt.le
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,?_⟩
    have := Whitney.torusMaxDist_triangle x (a+shiftSite t) a
    exact_mod_cast (by omega : torusMaxDist x a ≤ 2*q)
  refine ⟨haux O,?_⟩
  dsimp only
  rw [compl_snappedBoundary hp (by omega)]
  exact haux Oᶜ

lemma corners_near (D : Grid d L q) {x y : Sites d L} {k : ℕ}
    (hxy : torusMaxDist x y ≤ k*q) :
    torusMaxDist (Whitney.cornerOf q x) (Whitney.cornerOf q y) ≤ k*q :=
  torusMaxDist_corners_le_of_mem_cube D.positive D.divides
    (Whitney.cornerOf_mem_corners _) (Whitney.cornerOf_mem_corners _)
    (Whitney.mem_cube_cornerOf D.positive _) (Whitney.mem_cube_cornerOf D.positive _) hxy

lemma ext_nonvoid (D : Grid d L q) {π : Law (Region d L)}
    (ho : ∀ I, 0 < π.weight I → Iᶜ ⊆ thicken d (2 * (q:ℝ)) (outerRegion d L q u r)ᶜ)
    (hrM : r + 3 ≤ M) :
    Outside.extNonVoidCubes d L q π u ⊆ active d L q M u := by
  intro a ha
  obtain ⟨han,I,hi,x,hx⟩ := Finset.mem_filter.mp ha
  obtain ⟨hac,hav⟩ := Finset.mem_filter.mp han
  obtain ⟨hxe,hxi⟩ := Finset.mem_inter.mp hx
  obtain ⟨_,y,hy,hxy⟩ := Finset.mem_filter.mp (ho I hi hxi)
  obtain ⟨b,hb,hxb⟩ := Finset.mem_biUnion.mp hxe
  obtain ⟨hbc,hba⟩ := Finset.mem_filter.mp hb
  have hy' : withinDist d L q u r (Whitney.cornerOf q y) :=
    not_not.mp (mt (mem_outerRegion_iff D.positive D.divides u r y).mpr (Finset.mem_compl.mp hy))
  have h := corners_near D (x := x) (y := y) (k := 2) (by exact_mod_cast hxy)
  rw [← Whitney.eq_cornerOf_of_mem_cube D.divides hbc hxb, Whitney.torusMaxDist_comm] at h
  exact mem_active_iff.mpr ⟨hac,hav,withinDist_mono (by omega : r+2+1 ≤ M)
    (withinDist_step (by simpa using hba : torusMaxDist b a ≤ 1*q) (withinDist_step h hy'))⟩

lemma profile_hot (D : Grid d L q) (hr : 8 ≤ r)
    {π : Law (Region d L)}
    (hi : ∀ I, 0 < π.weight I → I ⊆ thicken d (2 * (q:ℝ)) (outerRegion d L q u r))
    (x : Sites d L) (hx : psiTildeHot q (hotCore d L q M R C₂ u f r) x ≠ 0) :
    Outside.extProfile π x = 1 := by
  have hxc := Whitney.cornerOf_mem_corners (q := q) x
  have hd : withinDist d L q u (r-5) (Whitney.cornerOf q x) := by
    by_contra hn
    exact hx (psiHot_eq_one_of_not_withinDist D.positive D.divides hr hxc hn
      (Whitney.mem_cube_cornerOf D.positive x)).2
  have hn (I) (hI : 0 < π.weight I) : x ∉ I := by
    intro h
    obtain ⟨_,y,hy,hxy⟩ := Finset.mem_filter.mp (hi I hI h)
    exact (mem_outerRegion_iff D.positive D.divides u r y).mp hy
      (withinDist_mono (by omega : r-5+2 ≤ r) (withinDist_step
        (corners_near D (x := x) (y := y) (k := 2) (by exact_mod_cast hxy)) hd))
  have h1 : 1 ≤ Outside.extProfile π x ^ 2 := by
    rw [Outside.extProfile_sq]
    refine (π.mean_const 1).symm.le.trans (π.mean_le fun I hI => ?_)
    simp [hn I hI]
  nlinarith [Outside.extProfile_le_one π x, Outside.extProfile_nonneg π x]

end WeakExchange.Exterior
