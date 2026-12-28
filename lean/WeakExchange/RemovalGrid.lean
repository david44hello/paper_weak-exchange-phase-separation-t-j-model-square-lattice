-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.EdgeRemovals
public import WeakExchange.SurfaceGeometryGrid
import Mathlib

/-! # Disjoint large boxes at the two snapped surfaces -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open WeakExchange.Geometry

variable {d : Dim} {L : ℕ} [NeZero L] {q q₀ h m l T : ℕ}
  {G : PlaneGrid d.toNat L} {O I : Region d L}


theorem grid_box_decomposition (hg : G.HasMinGap q₀) (hi : G.IsBoxUnion I) :
    Nonempty (BoxDecomposition d L q₀ I) := by
  obtain ⟨J,hJ,rfl⟩ := hi
  let B (z : Sites d L) : TorBox d.toNat L := ⟨z,(G.box z).side⟩
  have hle (z) (j) : (B z).side j ≤ L := planeGap_le_L (G.planes j) (G.nonempty j) (z j)
  have he (z) : (B z).sites = (G.box z).sites :=
    TorBox.sites_eq_filter_val_lt (B z) (hle z)
  have ha (z) (hz : z ∈ J) (j) : q₀ ≤ (B z).side j :=
    hg j (z j) (Fintype.mem_piFinset.mp (hJ hz) j)
  have hd : (J : Set (Sites d L)).PairwiseDisjoint (fun z => (B z).sites) := by
    intro a ha b hb hn
    change Disjoint (B a).sites (B b).sites
    rw [he,he]
    exact G.box_pairwiseDisjoint (hJ ha) (hJ hb) hn
  have hset : J.biUnion (fun z => (B z).sites) = J.biUnion (fun z => (G.box z).sites) :=
    Finset.biUnion_congr rfl fun z _ => he z
  rw [← hset]
  exact ⟨BoxDecomposition.ofIndexedBoxes d J id (fun z => (G.box z).side) ha (fun z _ => hle z) hd⟩

theorem snapped_box_decomposition (hp : ValidCellParams L m l)
    (hg : G.HasMinGap h) (hqh : q ≤ 2*h) (hlq : 8*l ≤ q) (hO : G.IsBoxUnion O)
    (v : Sites d L) (ω : PartSample d.toNat L m l) :
    Nonempty (BoxDecomposition d L (q/4) (snappedSurface m l O v ω)) := by
  have h2 : 2*l ≤ h := by omega
  have hi := snappedSurface_isBoxUnion hp ω (fun i p hx => h2.trans (hg i p hx)) hO v
  have he := PlaneGrid.snap_hasMinGap hp ω (G.shift_hasMinGap hg v) h2
  exact grid_box_decomposition (fun i p hx => (show q/4 ≤ h-(2*l-1) by omega).trans (he i p hx)) hi

theorem second_box_decomposition (hp : ValidCellParams L m l)
    (hg : G.HasMinGap h) (hlT : 2*l ≤ T) (hT : 4*T ≤ h) (hO : G.IsBoxUnion O)
    (v : Sites d L) (ω : PartSample d.toNat L m l) :
    Nonempty (BoxDecomposition d L T (secondSurface m l T O v ω)) := by
  have ht : 1 ≤ T := by have := hp.l_pos; omega
  have hi := secondSurface_isBoxUnion hp ω hg (by omega : l ≤ T) hT hO v
  have he := PlaneGrid.snap_hasMinGap hp ω
    (PlaneGrid.secondGrid_hasMinGap (G.shift_hasMinGap hg v) ht hT) (by omega)
  exact grid_box_decomposition (fun i p hx => (show T ≤ 2*T-(2*l-1) by omega).trans (he i p hx)) hi

end WeakExchange
