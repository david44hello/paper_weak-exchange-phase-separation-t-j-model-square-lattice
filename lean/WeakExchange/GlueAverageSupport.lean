-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageScales
public import WeakExchange.HardCube
import Mathlib

/-! # Nondegenerate draws and the two constant regions -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open WeakExchange.Geometry CellSurface JointState GluePrice

variable {d : Dim} {L q p l T : ℕ} [NeZero L] {R w J m : ℝ}

lemma snap_nonempty (hp : CellParams L p l) (O : Region d L)
    (v : Sites d L) (a : PartSample d.toNat L p l) (x : Sites d L)
    (hx : ∀ y, torusMaxDist x y ≤ 2*l → y ∈ O) :
    (snappedSurface p l O v a).Nonempty := by
  refine ⟨x+v,?_⟩
  by_contra h
  obtain ⟨y,hy,hxy⟩ := exists_not_mem_shiftSet_lt_two_l_of_not_mem_snappedSurface
    (validCellParams_iff_cellParams.mpr hp) h
  exact hy (mem_shiftSet.mpr (hx (y-v) (by
    rw [← torusMaxDist_shift x (y-v) v, sub_add_cancel]
    exact hxy.le)))

lemma cube_ball (hqL : q ≤ L) {r : ℕ} (hr : 2*r < q) (z : Sites d L) :
    ∃ x : Sites d L, ∀ y, torusMaxDist x y ≤ r → y ∈ cube q z := by
  let x : Sites d L := fun i => z i + (r : ZMod L)
  have hx : x ∈ innerCube q r z :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by simp [x]; omega⟩
  exact ⟨x,fun y hy => innerCube_margin hqL hx (by rw [Geometry.torusMaxDist_comm]; exact hy)⟩

/-- A single grid cube contains the whole collar with room to snap.
The complement contains a grid cube whenever it is nonempty. -/
theorem both_nonempty (hp : CellParams L p l) (hd : q ∣ L)
    (ht : 2*l ≤ T) (hq : 16*T ≤ q)
    {S : Region d L} (hS : S ⊆ corners d L q)
    (h₁ : (S.biUnion (cube q)).Nonempty) (h₂ : ((S.biUnion (cube q))ᶜ).Nonempty)
    (z : Draw d L q p l) :
    let O := S.biUnion (cube q)
    (left O z).Nonempty ∧ (right T O z).Nonempty := by
  intro O
  have hq0 := pos_of_dvd_L hd
  have hqL := Nat.le_of_dvd (NeZero.pos L) hd
  obtain ⟨x,hx⟩ := h₁
  obtain ⟨a,ha,_⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨y,hy⟩ := h₂
  obtain ⟨b,hb,hyb⟩ := Finset.mem_biUnion.mp
    (show y ∈ (corners d L q).biUnion (cube q) by rw [corners_biUnion_cube hq0]; simp)
  have hn : b ∉ S := fun h => Finset.mem_compl.mp hy (Finset.mem_biUnion.mpr ⟨b,h,hyb⟩)
  have hout : Disjoint (cube q b) O := by
    rw [Finset.disjoint_left]
    intro u hu h
    obtain ⟨c,hc,huc⟩ := Finset.mem_biUnion.mp h
    exact Finset.disjoint_left.mp
      (corners_cube_pairwiseDisjoint hq0 hd hb (hS hc) (fun e => hn (e ▸ hc))) hu huc
  obtain ⟨a',ha'⟩ := cube_ball hqL (by omega : 2*(2*l) < q) a
  obtain ⟨b',hb'⟩ := cube_ball hqL (by omega : 2*(2*l+T) < q) b
  refine ⟨snap_nonempty hp O _ _ a' fun u hu =>
    Finset.mem_biUnion.mpr ⟨a,ha,ha' u hu⟩,
    snap_nonempty hp (outerSet T O) _ _ b' ?_⟩
  intro u hu
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
  by_contra! hm
  exact Finset.disjoint_left.mp hout (hb' v ((GluePrice.torusMaxDist_triangle b' u v).trans
    (Nat.add_le_add hu hm))) hv

lemma snap_empty (p l : ℕ) (v : Sites d L) (a : PartSample d.toNat L p l) :
    snappedSurface p l (∅ : Region d L) v a = ∅ := by
  simp [snappedSurface, snapCells]

lemma snap_univ (hp : CellParams L p l) (v : Sites d L) (a : PartSample d.toNat L p l) :
    snappedSurface p l (Finset.univ : Region d L) v a = Finset.univ := by
  apply compl_injective
  rw [compl_snappedSurface (validCellParams_iff_cellParams.mpr hp)]
  simp only [Finset.compl_univ, snap_empty]

lemma constant_glue (hq : 2 ≤ q) (hp : CellParams L p l)
    (hL : IsEvenTorusSize L) (hJ : 0 < J) (hr : R = polaronR d (4/J))
    {f : Wave d L} (hn : nsq f = 1) {ε : ℝ} (hε : 0 ≤ ε) (m w C₁ Cw : ℝ)
    (E γ : Sites d L → ℝ) {O : Region d L} (hO : O = ∅ ∨ O = Finset.univ) :
    GlueComparison q R w (R^2*m) (pL d J m L) ε C₁ Cw 0 0 O
      (Exterior.law hq p l O) f E γ := by
  have hR : 0 < R := hr.symm ▸ polaronR_pos d (by positivity)
  have hv := mul_nonneg hε (volume_pos d L hR).le
  have hc : surfaceCubes d q O = ∅ := by
    rcases hO with rfl|rfl <;> simp [surfaceCubes, thicken, rim, boundary]
  have he (z : Draw d L q p l) : left O z = O := by
    rcases hO with rfl|rfl
    · exact snap_empty _ _ _ _
    · exact snap_univ hp _ _
  unfold GlueComparison
  dsimp only
  rw [hc,Finset.sum_empty,sub_zero,← mean_left hq p l O (vol d R),
    ← mean_left hq p l O (fun I => surfaceEnergy d R (R^2*m) I f)]
  simp only [he,Law.mean_const]
  refine le_trans (sub_le_self _ hv) ?_
  rcases hO with rfl|rfl
  · simp [surfaceEnergy,vol,occupation,kinetic,singlets,bonds]
  · exact pressure_floor hL hJ hr m f hn

end WeakExchange.GlueAverage
