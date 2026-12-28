-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExteriorShape
public import WeakExchange.RemovalSnapped
public import WeakExchange.TruncatedRemoval
public import WeakExchange.HotCubesGeometry
import Mathlib

/-! # Disjoint boxes and interior prices on complementary snapped surfaces -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

variable {d : Dim} {L q l m : ℕ} [NeZero L] {R w A : ℝ} {O I : Region d L}

/-- Change from the coordinate description of Section 8 to the disjoint
rectangular boxes required for the one-body exclusion bound. -/
theorem grid_decomposition {G : TorusGrid d L} {h : ℕ}
    (hg : IsTorusGrid h G) (hi : IsGridUnion G I) :
    Nonempty (BoxDecomposition d L h I) := by
  obtain ⟨J,hJ,rfl⟩ := hi
  let B (z : Sites d L) : WeakExchange.TorBox d.toNat L :=
    ⟨z,(gridBox G z).side⟩
  have hl (z) (j) : (B z).side j ≤ L := planeStep_le_L _ _
  have heq (z) : (B z).sites = (gridBox G z).sites :=
    WeakExchange.TorBox.sites_eq_filter_val_lt (B z) (hl z)
  have ha (z) (hz : z ∈ J) (j) : h ≤ (B z).side j :=
    (hg j).le_planeStep (Fintype.mem_piFinset.mp (hJ hz) j)
  have hd : (J : Set (Sites d L)).PairwiseDisjoint (fun z => (B z).sites) := by
    intro a ha b hb hn
    change Disjoint (B a).sites (B b).sites
    rw [heq,heq]
    exact gridBox_pairwiseDisjoint G (hJ ha) (hJ hb) hn
  have he : J.biUnion (fun z => (B z).sites) = J.biUnion (fun z => (gridBox G z).sites) :=
    Finset.biUnion_congr rfl fun z _ => heq z
  rw [← he]
  exact ⟨BoxDecomposition.ofIndexedBoxes d J id (fun z => (gridBox G z).side) ha
    (fun z _ => hl z) hd⟩

/-- Every positive-weight draw on the complementary side has a disjoint
box decomposition. This uses the actual law, including its support. -/
theorem complementary_boxes (hq : 2 ≤ q) (hp : CellParams L m l) (hl : 8*l ≤ q)
    (hd : q ∣ L) (hO : IsGridUnion (cornerTorusGrid d L q) O)
    (hw : 0 < (Exterior.law hq m l O).complRegion.weight I) :
    Nonempty (BoxDecomposition d L (q/4) I) := by
  have hh : 0 < (Exterior.law hq m l O).weight Iᶜ := hw
  unfold Exterior.law section8Law at hh
  obtain ⟨⟨τ,ω⟩,_,he⟩ := (Law.weight_map_pos_iff _ _ Iᶜ).mp hh
  have hg := cornerTorusGrid_isTorusGrid d hd
  have hg' := snapGrid_isTorusGrid hp (by omega : 2*l ≤ q)
    (shiftGrid_isTorusGrid hg (shiftSite τ)) ω
  have hb := snappedBoundary_isGridUnion hp (by omega : 2*l ≤ q) ω hg hO (shiftSite τ)
  have hi := IsGridUnion.compl (fun j => (hg' j).nonempty) hb
  dsimp only at he
  rw [he,compl_compl] at hi
  exact grid_decomposition (fun j => (hg' j).mono (by omega : q/4 ≤ q-(2*l-1))) hi

end WeakExchange.TruncatedPair
