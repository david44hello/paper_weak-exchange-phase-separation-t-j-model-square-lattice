-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CellSum
public import WeakExchange.AbsorbDist
import Mathlib

/-! # Geometry of the one-body collar in Section 15.1 -/

@[expose] public section
noncomputable section
namespace WeakExchange.ExceptionMap
open HubbardCoexistence HubbardFerro HubbardSurface HotCubes GluePrice TruncatedPair
open scoped BigOperators Classical

variable {d : Dim} {L q : ℕ} [NeZero L] {R w η : ℝ}
  {I O H N : Region d L} {p : Pair d L} {a b z t : Sites d L}

/-- The extra lattice step allows a bond with just its first endpoint in the box. -/
def Touches (K : Cells d L R w) (N : Region d L) (a : Sites d L) : Prop :=
  (K.box a ∩ thicken d (2*R+1) N).Nonempty

def Adjacent (K : Cells d L R w) (a b : Sites d L) : Prop :=
  ∃ x ∈ K.box a, ∃ y ∈ K.box b, (torusMaxDist x y : ℝ) ≤ 2*R+1

/-- The whole-pair non-full region used in the spatial price, including forced cells. -/
abbrev collarRegion (K : Cells d L R w) (η : ℝ) (q : ℕ) (I H : Region d L)
    (p : Pair d L) : Region d L :=
  hotNonFullRegion K q I (PatchSlow.fullNonfullRegion K η I p) H

/-- Surface localization as in the one-body cell estimate. -/
def Localized (R w : ℝ) (q : ℕ) (O I : Region d L) : Prop :=
  ∀ z ∈ corners d L q,
    (cube q z ∩ thicken d (10*w*R) (rim d I ∪ rim d Iᶜ)).Nonempty →
      z ∈ surfaceCubes d q O

omit [NeZero L] in
lemma radius_le_side (K : Cells d L R w) (hR : 1 ≤ R) (hw : 24 ≤ w) :
    2*R+1 ≤ (K.k : ℝ) := by
  nlinarith [K.size.1]

/-- The occupancy tests alone exclude a full/empty pair. Use the whole torus
as the thick region, so no thickness of either side of the surface is required. -/
theorem not_empty_of_adjacent_full (K : Cells d L R w)
    (hR : 1 ≤ R) (hw : 1 ≤ w) (hL : 40*w*R ≤ (L : ℝ)) (hη : 2*η < 1)
    (hf : p.full R η (K.large a)) (hab : Adjacent K a b) :
    ¬ p.empty R η (K.large b) := by
  intro he
  obtain ⟨x,hx,y,hy,hxy⟩ := hab
  have ht : ThickBoxes d L (Finset.univ : Region d L) := by
    intro u _
    exact ⟨u,L,by omega,le_rfl,by simp [cube,NeZero.pos L],Finset.subset_univ _⟩
  have hv := K.w_pow_le_vol_large_inter_large_of_thickBoxes hw hR hL ht
    (z₁ := a) (z₂ := b) ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_univ _⟩⟩
    ⟨x,hx,y,hy,by nlinarith⟩
  rw [Finset.inter_univ] at hv
  have hsub : K.large a ∩ K.large b ⊆ (K.large a \ p.Ω) ∪ (K.large b ∩ p.Ω) := by
    intro u hu
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hu
    by_cases hu' : u ∈ p.Ω
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hb,hu'⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,hu'⟩)
  have hcard : ((K.large a ∩ K.large b).card : ℝ) ≤
      ((K.large a \ p.Ω).card : ℝ) + ((K.large b ∩ p.Ω).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h := div_le_div_of_nonneg_right hcard (by positivity : 0 ≤ R ^ d.toNat)
  rw [add_div] at h
  unfold vol at hv
  linarith only [hv,h,hη,hf.1,he.1,one_le_pow₀ (n := d.toNat) hw]

/-- Even on a translated cell grid, at most three choices per coordinate
are possible for the origin of a neighbor. -/
theorem mem_neighborhood_of_adjacent (K : Cells d L R w)
    (hR : 1 ≤ R) (hw : 24 ≤ w) (ha : a ∈ K.origins) (hb : b ∈ K.origins)
    (hab : Adjacent K a b) : a ∈ neighborhood d K.k 1 b := by
  obtain ⟨x,hx,y,hy,hxy⟩ := hab
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
  have hshift (c s : Sites d L) (hs : s ∈ K.box (c + K.offset)) :
      s - K.offset ∈ cube K.k c := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j => ?_⟩
    have h := (Finset.mem_filter.mp hs).2 j
    simpa only [Pi.sub_apply,Pi.add_apply,sub_sub,add_comm (K.offset j)] using h
  have hdist : torusMaxDist (x - K.offset) (y - K.offset) ≤ 1 * K.k := by
    rw [Whitney.torusMaxDist_sub_right,one_mul]
    exact Nat.cast_le.mp (hxy.trans (radius_le_side K hR hw))
  have h := (Absorb.mem_neighborhood_iff K.pos K.divides hv hu).mpr
    (Absorb.torusMaxDist_corners_le_of_mem_cube K.pos K.divides hu hv
      (hshift _ _ hx) (hshift _ _ hy) hdist)
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
  refine Finset.mem_image.mpr ⟨k,hk,?_⟩
  funext j
  simp only [stepBy,Pi.add_apply]
  abel

/-- Every active cell has a charged surface cube. The cube is selected
by the active site, which need not be the point witnessing adjacency. -/
theorem exists_surface_cube (K : Cells d L R w)
    (hR : 0 < R) (hq : 0 < q) (hi : I.Nonempty)
    (hloc : Localized R w q O I) (ha : a ∈ activeCells K I) :
    ∃ z ∈ surfaceCubes d q O, a ∈ cubeActiveCells K q I z := by
  obtain ⟨ho,x,hx,hxi,hd⟩ := Finset.mem_filter.mp ha
  have hall : x ∈ (corners d L q).biUnion (cube q) := by
    rw [corners_biUnion_cube hq]
    exact Finset.mem_univ _
  obtain ⟨z,hz,hxz⟩ := Finset.mem_biUnion.mp hall
  refine ⟨z,hloc z hz ⟨x,Finset.mem_inter.mpr ⟨hxz,?_⟩⟩,
    Finset.mem_filter.mpr ⟨ho,x,Finset.mem_inter.mpr ⟨hx,hxz⟩,hxi,hd⟩⟩
  obtain ⟨u,hu,hxu⟩ := exists_mem_rim_eq_distSet hi hxi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,Finset.mem_union_left _ hu,?_⟩
  rw [hxu]
  have h : (distSet x I : ℝ) ≤ 5*w*R := (div_le_iff₀ hR).mp hd
  linarith [Nat.cast_nonneg (α := ℝ) (distSet x I)]

/-- Arbitrary sites of adjacent boxes are at most three cell sides apart. -/
theorem dist_le_of_adjacent (K : Cells d L R w) (hR : 1 ≤ R) (hw : 24 ≤ w)
    (hab : Adjacent K a b) {x y : Sites d L} (hx : x ∈ K.box a) (hy : y ∈ K.box b) :
    (torusMaxDist x y : ℝ) ≤ w*R := by
  obtain ⟨u,hu,v,hv,hd⟩ := hab
  have huv : torusMaxDist u v ≤ K.k := Nat.cast_le.mp (hd.trans (radius_le_side K hR hw))
  have h : torusMaxDist x y ≤ K.k + (K.k + K.k) :=
    (Whitney.torusMaxDist_triangle x u y).trans <|
      Nat.add_le_add (torusMaxDist_le_of_mem_cube hx hu)
        ((Whitney.torusMaxDist_triangle u v y).trans <|
          Nat.add_le_add huv (torusMaxDist_le_of_mem_cube hv hy))
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at h'
  linarith [K.size.2,Nat.cast_nonneg (α := ℝ) K.k]

/-- The bad cell can be in another cube, but only one grid step away.
This remains true even for unaligned cell and cube grids. -/
theorem cube_neighbor_of_adjacent (K : Cells d L R w)
    (hR : 1 ≤ R) (hw : 24 ≤ w) (hsize : w*R ≤ q) (hd : q ∣ L)
    (hz : z ∈ corners d L q) (ht : t ∈ corners d L q)
    (ha : a ∈ cubeActiveCells K q I z) (hb : b ∈ cubeActiveCells K q I t)
    (hab : Adjacent K a b) : t ∈ neighborhood d q 1 z := by
  obtain ⟨_,x,hx,_⟩ := Finset.mem_filter.mp ha
  obtain ⟨_,y,hy,_⟩ := Finset.mem_filter.mp hb
  obtain ⟨hxa,hxz⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyb,hyt⟩ := Finset.mem_inter.mp hy
  have hq := Nat.pos_of_dvd_of_pos hd (NeZero.pos L)
  apply (Absorb.mem_neighborhood_iff hq hd hz ht).mpr
  apply Absorb.torusMaxDist_corners_le_of_mem_cube hq hd ht hz hyt hxz
  rw [Whitney.torusMaxDist_comm,one_mul]
  exact Nat.cast_le.mp ((dist_le_of_adjacent K hR hw hab hxa hyb).trans hsize)

/-- In the aligned case the unique owning cube is determined by the origin. -/
theorem cubeActive_iff_corner (K : Cells d L R w) (hk : K.k ∣ q) (ho : K.offset = 0)
    (hd : q ∣ L) (hz : z ∈ corners d L q) :
    a ∈ cubeActiveCells K q I z ↔ a ∈ activeCells K I ∧ z = Whitney.cornerOf q a := by
  have hbox (ha : a ∈ K.origins) : K.box a ⊆ cube q (Whitney.cornerOf q a) := by
    apply Whitney.cube_sub_cube_cornerOf K.pos hk hd
    simpa [Cells.origins,ho] using ha
  constructor
  · intro ha
    refine ⟨cubeActiveCells_subset_activeCells K q I z ha,?_⟩
    obtain ⟨ha',x,hx,_⟩ := Finset.mem_filter.mp ha
    obtain ⟨hxa,hxz⟩ := Finset.mem_inter.mp hx
    exact (Whitney.eq_cornerOf_of_mem_cube hd hz hxz).trans
      (Whitney.eq_cornerOf_of_mem_cube hd (Whitney.cornerOf_mem_corners a) (hbox ha' hxa)).symm
  · rintro ⟨ha,rfl⟩
    obtain ⟨ha',x,hx,hxi,hu⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨ha',x,Finset.mem_inter.mpr ⟨hx,hbox ha' hx⟩,hxi,hu⟩

lemma forced_of_hot_cube (K : Cells d L R w) (hwR : 0 ≤ w*R)
    (hb : b ∈ cubeActiveCells K q I t) (ht : t ∈ H) :
    b ∈ hotForcedCells K q I H := by
  refine Finset.mem_filter.mpr ⟨cubeActiveCells_subset_activeCells K q I t hb,?_⟩
  obtain ⟨_,y,hy,_⟩ := Finset.mem_filter.mp hb
  obtain ⟨hyb,hyt⟩ := Finset.mem_inter.mp hy
  refine ⟨y,Finset.mem_inter.mpr ⟨hyb,Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,
    Finset.mem_biUnion.mpr ⟨t,ht,hyt⟩,?_⟩⟩⟩
  rw [torusMaxDist_self',Nat.cast_zero]
  linarith

theorem nearHot_of_adjacent_forced (K : Cells d L R w) (hR : 1 ≤ R) (hw : 24 ≤ w)
    (ha : a ∈ activeCells K I) (hb : b ∈ hotForcedCells K q I H)
    (hab : Adjacent K a b) : a ∈ nearHotCells K q I H := by
  obtain ⟨_,y,hy⟩ := Finset.mem_filter.mp hb
  obtain ⟨hyb,hyth⟩ := Finset.mem_inter.mp hy
  obtain ⟨v,hv,hyv⟩ := (Finset.mem_filter.mp hyth).2
  obtain ⟨x,hx,_⟩ := show ∃ x ∈ K.box a, ∃ y ∈ K.box b,
    (torusMaxDist x y : ℝ) ≤ 2*R+1 from hab
  refine Finset.mem_filter.mpr ⟨ha,x,Finset.mem_inter.mpr ⟨hx,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,v,hv,?_⟩⟩⟩
  have hxy := dist_le_of_adjacent K hR hw hab hx hyb
  have htri : (torusMaxDist x v : ℝ) ≤ (torusMaxDist x y : ℝ) + (torusMaxDist y v : ℝ) := by
    exact_mod_cast Whitney.torusMaxDist_triangle x y v
  linarith [Nat.cast_nonneg (α := ℝ) (torusMaxDist x y)]

/-- Off the exceptional set both non-full cutoffs on a bond are one. -/
theorem gWeight_pair_of_not_touches (K : Cells d L R w) (hR : 0 < R)
    (ha : ¬ Touches K N a) {x y : Sites d L} (hx : x ∈ K.box a)
    (hxy : torusMaxDist x y ≤ 1) : gWeight R N x = 1 ∧ gWeight R N y = 1 := by
  have h (u : Sites d L) (hu : u ∈ N) : 2*R+1 < (torusMaxDist x u : ℝ) :=
    lt_of_not_ge fun hle => ha ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,u,hu,hle⟩⟩⟩
  constructor
  · exact gWeight_eq_one_of_far hR fun u hu => by linarith [h u hu]
  · refine gWeight_eq_one_of_far hR fun u hu => ?_
    have htri : (torusMaxDist x u : ℝ) ≤ (torusMaxDist x y : ℝ) + (torusMaxDist y u : ℝ) := by
      exact_mod_cast Whitney.torusMaxDist_triangle x y u
    linarith [h u hu,Nat.cast_le_one (α := ℝ) |>.mpr hxy]

end WeakExchange.ExceptionMap
