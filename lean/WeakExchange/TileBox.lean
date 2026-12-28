-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Adjust
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

/-! # Disjoint open cubes inside a larger torus -/

open Localize TorusBox

abbrev Tiles (d L M : ℕ) := Fin d → Fin (M / L)

def tileStart {d L M : ℕ} (i : Tiles d L M) : Site d M :=
  fun j => ((i j).val * L + 1 : ℕ)

def tile {d L M : ℕ} [NeZero M] (i : Tiles d L M) : Finset (Site d M) :=
  wideBox (L - 2) (tileStart (d := d) (L := L) (M := M) i)

variable {d L M : ℕ} [NeZero M]

lemma tile_index (hL : 2 ≤ L) {i : Tiles d L M} {x : Site d M}
    (hx : x ∈ tile (d := d) (L := L) (M := M) i) (j : Fin d) :
    (x j).val / L = (i j).val := by
  have hLp : 0 < L := by omega
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hx j)
  have hk' : k < L := by have := Finset.mem_range.mp hk; omega
  have hlim : ((i j).val + 1) * L ≤ M :=
    (Nat.le_div_iff_mul_le hLp).mp (i j).isLt
  have hlt : (i j).val * L + k < M := by rw [add_mul, one_mul] at hlim; omega
  have hval : x j = (((i j).val * L + k : ℕ) : ZMod M) := by
    rw [← he]
    unfold tileStart
    push_cast
    ring
  rw [hval, ZMod.val_cast_of_lt hlt, Nat.add_comm, Nat.add_mul_div_right _ _ hLp,
    Nat.div_eq_of_lt hk', zero_add]

lemma tiles_disjoint (d : ℕ) (hL : 2 ≤ L) :
    (Set.univ : Set (Tiles d L M)).PairwiseDisjoint (tile (d := d) (L := L) (M := M)) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro x hxi hxj
  apply hij
  exact funext fun a => Fin.ext ((tile_index hL hxi a).symm.trans (tile_index hL hxj a))

lemma tile_card (hL : 2 ≤ L) (hm : L + 2 ≤ M) (i : Tiles d L M) :
    (tile (d := d) (L := L) (M := M) i).card = L ^ d := by
  let q := tile (d := d) (L := L) (M := M) i
  let e := TorusBox.cubeEquiv hL hm (tileStart (d := d) (L := L) (M := M) i)
    (· ∈ q) (fun _ => Iff.rfl)
  have he := Fintype.card_congr e
  simpa [ExDensity.card_latBox, q] using he.symm

private lemma partF_predicate {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ) (S : Finset V) (n : ℕ)
    (p : V → Prop) [DecidablePred p] (hp : ∀ x, p x ↔ x ∈ S) :
    partF G J S n = eTJ (subGraph G p) J (S.card - n) := by
  let e : ↥S ≃ {x // p x} :=
    ⟨fun x => ⟨x.1, (hp x.1).mpr x.2⟩, fun x => ⟨x.1, (hp x.1).mp x.2⟩,
     fun _ => rfl, fun _ => rfl⟩
  exact TorusBox.eTJ_congr e _ _ (fun _ _ => Iff.rfl) _ _

lemma tile_energy (hL : 2 ≤ L) (hm : L + 2 ≤ M) (i : Tiles d L M)
    (J : ℝ) {h : ℕ} (hh : h ≤ L ^ d) :
    partF (torusGraph d M) J (tile (d := d) (L := L) (M := M) i) (L ^ d - h) =
      openCubeEnergy d L J h := by
  let z := tileStart (d := d) (L := L) (M := M) i
  let p := fun x => x ∈ wideBox (L - 2) z
  rw [partF_predicate _ _ (tile (L := L) (M := M) (d := d) i) _ p (fun _ => Iff.rfl),
    tile_card hL hm, Nat.sub_sub_self hh]
  exact TorusBox.eTJ_cube hL hm z p (fun _ => Iff.rfl) J h

def blockSurface (d L : ℕ) : ℝ :=
  latBoundary (latBox (0 : Fin d → ℤ) fun _ => L)

lemma blockSurface_bound (d L : ℕ) : L * blockSurface d L ≤ 2 * d * ((L:ℝ) ^ d) := by
  have ht := ExDensity.latBoundary_box_le (0 : Fin d → ℤ)
    (ℓ := fun _ => L) (l := L) (fun _ => le_rfl)
  simpa [blockSurface, ExDensity.card_latBox] using ht

/-- For arbitrary prescribed hole counts in the boxes, replace each
periodic box by an open one and correct the total electron count. -/
theorem place_tiles (d : ℕ) [NeZero L] (hL : 4 ≤ L) (hm : L + 2 ≤ M)
    {J : ℝ} (hj : 0 ≤ J) {m : ℕ} (hm' : m ≤ M ^ d)
    (h : Tiles d L M → ℕ) (hh : ∀ i, h i ≤ L ^ d) :
    eTJ (torusGraph d M) J m ≤
      (∑ i, (eTJ (torusGraph d L) J (h i) + (1 + J / 2) * blockSurface d L)) +
      (1 + J) * (2 * d : ℕ) *
        (|((M ^ d - m : ℕ) : ℝ) - ∑ i, ((L ^ d - h i : ℕ) : ℝ)| + 2 * (L ^ d : ℕ)) := by
  let n (i : Tiles d L M) := L ^ d - h i
  have h2 : 2 ≤ L := by omega
  have hG : DegLe (torusGraph d M) (2 * d) := fun x => (torus_degree d M (by omega) x).le
  let S := tile (d := d) (L := L) (M := M)
  have hcard (i : Tiles d L M) : n i ≤ (S i).card := by
    rw [show (S i).card = L ^ d from tile_card h2 hm i]
    exact Nat.sub_le _ _
  have hhd : ((Finset.univ : Finset (Tiles d L M)) : Set (Tiles d L M)).PairwiseDisjoint S := by
    rw [Finset.coe_univ]
    exact tiles_disjoint d h2
  have hp := pack_corrected hj hG S n Finset.univ hhd (fun i _ => hcard i)
    (L ^ d) (fun i _ => Nat.sub_le _ _) (m := M ^ d - m) (by rw [Phys.card_site]; omega)
  rw [Phys.card_site, Nat.sub_sub_self hm'] at hp
  refine hp.trans (add_le_add (Finset.sum_le_sum fun i _ => ?_) le_rfl)
  change partF _ J (tile (d := d) (L := L) (M := M) i) (L ^ d - h i) ≤ _
  rw [tile_energy h2 hm i J (hh i)]
  exact openCube_upper d L hj (hh i)

end WeakExchange
