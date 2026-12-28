-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageDraw
public import WeakExchange.GlueAverageTranslation
import Mathlib

/-! # Boundary and layer prices for the actual snapped-surface law -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open CellSurface WeakExchange.Geometry JointState GluePrice

variable {d : Dim} {L q p l T : ℕ} [NeZero L] {R w : ℝ}

/-- Rounded distance used for the second surface. -/
def gap (R w : ℝ) := ⌈10*w*R⌉₊

def area (q : ℕ) (R : ℝ) (O : Region d L) :=
  (surfaceCubes d q O).card * ((q:ℝ)/R)^(d.toNat-1)

lemma area_nonneg (q : ℕ) (hR : 0 < R) (O : Region d L) : 0 ≤ area q R O := by
  unfold area
  positivity

def shellCoeff (d : Dim) := 2 * (d.toNat:ℝ) * 3^d.toNat * 13

def bondCoeff (d : Dim) := 4 * (d.toNat:ℝ)^2 * 3^d.toNat * 24

lemma shellCoeff_pos (d : Dim) : 0 < shellCoeff d := by
  cases d <;> norm_num [shellCoeff,Dim.toNat]

lemma gap_bounds (hR : 1 ≤ R) (hw : 4 ≤ w) (hl : (l:ℝ) ≤ R)
    (hq : 1000*w ≤ (q:ℝ)/R) :
    2*l ≤ gap R w ∧ 16 * gap R w ≤ q ∧ (gap R w:ℝ) ≤ 11*w*R ∧
    8*w*R + 4*R + 4*l ≤ (gap R w:ℝ) + 3 ∧
    10*w*R + 3 * ((gap R w + 2*l : ℕ):ℝ) ≤ q := by
  have hr : 0 < R := by linarith
  have hwr : 4*R ≤ w*R := mul_le_mul_of_nonneg_right hw hr.le
  have hlow : 10*w*R ≤ (gap R w:ℝ) := Nat.le_ceil _
  have hhi : (gap R w:ℝ) < 10*w*R + 1 := Nat.ceil_lt_add_one (by nlinarith)
  have hh := (le_div_iff₀ hr).mp hq
  refine ⟨?_,?_,by linarith,by linarith,?_⟩
  · exact_mod_cast (show 2*(l:ℝ) ≤ (gap R w:ℝ) by linarith)
  · exact_mod_cast (show 16*(gap R w:ℝ) ≤ (q:ℝ) by linarith)
  · push_cast; linarith

/-- Each point of the deterministic outer layer lies in a surface cube
and in the exterior shell there. No nonemptiness of O is needed. -/
lemma layer_bound (hR : 1 ≤ R) (hw : 4 ≤ w) (hq : 1000*w ≤ (q:ℝ)/R)
    (hd : q ∣ L) (hL : 2*q < L) {S : Region d L} (hS : S ⊆ corners d L q) :
    let O := S.biUnion (cube q)
    vol d R (layer O (outerSet (gap R w) O)) ≤ shellCoeff d * w * area q R O := by
  intro O
  have hr : 0 < R := by linarith
  have hq' := pos_of_dvd_L hd
  have hL2 : 2 ≤ L := by omega
  obtain ⟨_,ht,ht',_,_⟩ := gap_bounds (l := 0) hR hw (by simpa using hr.le) hq
  have hsize := (le_div_iff₀ hr).mp hq
  have hwR : 11*w*R ≤ q := by nlinarith
  have hpl (z : Sites d L) (j) : ((planes d O (cube q z) j).card : ℝ) ≤ 1 := by
    exact_mod_cast card_planes_le_of_gridUnion (cornerTorusGrid_isTorusGrid d hd) hq'
      (by simp : q ≤ 1*q) (cornerTorusGrid_isGridUnion d hd hS) z j
  let B := fun z : Sites d L => (cube q z).filter fun x =>
    x ∉ O ∧ 0 ≤ rescaledDist R O x ∧ rescaledDist R O x ≤ 11*w
  have hcover : layer O (outerSet (gap R w) O) ⊆ (surfaceCubes d q O).biUnion B := by
    intro x hx
    obtain ⟨hxo,hxf⟩ := mem_layer.mp hx
    rw [outerSet_eq_compl_thickenedSet, Finset.mem_compl, not_not] at hxf
    obtain ⟨_,y,hy,hxy⟩ := Finset.mem_filter.mp hxf
    have hu : rescaledDist R O x ≤ 11*w :=
      (div_le_iff₀ hr).mpr ((Nat.cast_le.mpr ((distSet_le_of_mem x hy).trans hxy)).trans ht')
    obtain ⟨z,hz,hxz⟩ := Finset.mem_biUnion.mp
      (show x ∈ (corners d L q).biUnion (cube q) by rw [corners_biUnion_cube hq']; simp)
    obtain ⟨a,ha,hxa⟩ := exists_mem_rim_le_torusMaxDist hL2
      (Finset.mem_compl.mpr hxo) (show y ∉ Oᶜ by simp [hy])
    have hnear : (torusMaxDist x a:ℝ) ≤ 2*q := by exact_mod_cast
      (show torusMaxDist x a ≤ 2*q by omega)
    have hsurf : z ∈ surfaceCubes d q O :=
      Finset.mem_filter.mpr ⟨hz,x,Finset.mem_inter.mpr ⟨hxz,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,Finset.mem_union_right _ ha,hnear⟩⟩⟩
    exact Finset.mem_biUnion.mpr ⟨z,hsurf,
      Finset.mem_filter.mpr ⟨hxz,hxo,rescaledDist_nonneg hr O x,hu⟩⟩
  have hb (z : Sites d L) :
      vol d R (B z) ≤ shellCoeff d * w * ((q:ℝ)/R)^(d.toNat-1) := by
    refine (vol_rescaledShell_cube_le (by omega : q ≤ L) hL hq' le_rfl hr le_rfl
      (by linarith : 0 ≤ 11*w) hwR hpl z).trans ?_
    have h : 11*w - 0 + 2/R ≤ 13*w := by
      have h2 : 2/R ≤ 2 := (div_le_iff₀ hr).mpr (by linarith)
      linarith
    unfold shellCoeff
    rw [mul_one, mul_assoc _ (13:ℝ) w]
    gcongr
  calc
    _ ≤ ∑ z ∈ surfaceCubes d q O, vol d R (B z) := by
      unfold vol
      rw [← Finset.sum_div, ← Nat.cast_sum]
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr ((Finset.card_le_card hcover).trans Finset.card_biUnion_le))
        (by positivity)
    _ ≤ ∑ _z ∈ surfaceCubes d q O, shellCoeff d * w * ((q:ℝ)/R)^(d.toNat-1) :=
      Finset.sum_le_sum fun z _ => hb z
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,area]; ring

lemma boundary_bound (hq : 0 < q) (hqL : q ≤ L) (hL : 4 ≤ L)
    (hR : 0 < R) (hw : 0 < w) {O : Region d L} {π : Law (Region d L)}
    (hs : SurfaceLaw d R w 24 q O π) :
    π.mean (fun I => ((boundary d L I).card:ℝ) / R^d.toNat) ≤
      bondCoeff d / R * area q R O := by
  refine le_trans (π.mean_le (g := fun _ => bondCoeff d / R * area q R O) ?_)
    (π.mean_const _).le
  intro I hi
  obtain ⟨_,_,hp,hl⟩ := hs.1 I hi
  have hloc (z) (hz : z ∈ corners d L q) (hx : (cube q z ∩ rim d I).Nonempty) :
      z ∈ surfaceCubes d q O := by
    obtain ⟨x,hx⟩ := hx
    obtain ⟨hc,hr⟩ := Finset.mem_inter.mp hx
    exact hl z hz ⟨x, Finset.mem_inter.mpr ⟨hc, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, x, Finset.mem_union_left _ hr,
        by rw [Geometry.torusMaxDist_self]; push_cast; positivity⟩⟩⟩
  refine (div_le_div_of_nonneg_right (card_boundary_le_surfaceCubes hq hqL
    (by omega) hp hloc) (pow_nonneg hR.le d.toNat)).trans_eq ?_
  have he : R^d.toNat = R^(d.toNat-1) * R := by
    rw [← pow_succ, Nat.sub_add_cancel (by cases d <;> decide)]
  rw [he,area,div_pow,bondCoeff]
  ring

theorem mean_bounds (hq : 2 ≤ q) (hp : CellParams L p l) (hd : q ∣ L) (hL : 2*q < L)
    (hR : 1 ≤ R) (hw : 4 ≤ w) (hl : (l:ℝ) ≤ R) (hs : 1000*w ≤ (q:ℝ)/R)
    {S : Region d L} (hS : S ⊆ corners d L q) :
    let O := S.biUnion (cube q)
    let ρ := draws d L hq p l
    let T := gap R w
    ρ.mean (fun a => vol d R (layer (left O a) (right T O a))) ≤
        shellCoeff d * w * area q R O ∧
    ρ.mean (fun a => ((boundary d L (left O a)).card:ℝ) / R^d.toNat) ≤
        bondCoeff d / R * area q R O ∧
    ρ.mean (fun a => ((boundary d L (right T O a)).card:ℝ) / R^d.toNat) ≤
        bondCoeff d / R * area q R O := by
  intro O ρ T
  obtain ⟨ha,hb,_,_,hc⟩ := gap_bounds hR hw hl hs
  have hq0 : 0 < q := by omega
  have hqL : q ≤ L := by omega
  have hL4 : 4 ≤ L := by omega
  have hr : 0 < R := by linarith
  have hw' : 0 < w := by linarith
  have hdim : (d.toNat : ℝ) ≤ 3 := by cases d <;> norm_num [Dim.toNat]
  have hprim : 10*w*R + 6*(l:ℝ) ≤ q := by push_cast at hc; linarith [(Nat.cast_nonneg (α := ℝ) T)]
  have hgrid := cornerPlaneGrid_hasMinGap (d := d.toNat) hq0 hd
  have hO := cornerPlaneGrid_isBoxUnion d hq0 hd hS
  have hv := validCellParams_iff_cellParams.mpr hp
  have hshift := quarticIsBoundedShiftLaw d.toNat hq
  have h₁ := placement_surfaceLaw hv hq0 hqL hgrid (by omega) (by omega)
    hprim hO hshift (by linarith : 4*(d.toNat:ℝ) ≤ 24) (by norm_num)
  have h₂ := (secondPlacement_surfaceLaw hv hq0 hqL hgrid (by omega) (by omega) hb
    hc hO hshift (by linarith : 8*(d.toNat:ℝ) ≤ 24) (by norm_num)).1
  refine ⟨(mean_layer hq hp (by unfold T; omega) R O).trans_le
    (layer_bound hR hw hs hd hL hS),?_,?_⟩
  · rw [show ρ = draws d L hq p l from rfl, mean_left hq p l O
      (fun I => ((boundary d L I).card:ℝ)/R^d.toNat), ← placement_eq]
    exact boundary_bound hq0 hqL hL4 hr hw' h₁
  · rw [show ρ = draws d L hq p l from rfl, mean_right hq p l T O
      (fun I => ((boundary d L I).card:ℝ)/R^d.toNat)]
    exact boundary_bound hq0 hqL hL4 hr hw' h₂

end WeakExchange.GlueAverage
