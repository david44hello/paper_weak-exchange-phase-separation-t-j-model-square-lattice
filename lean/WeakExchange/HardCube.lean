-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PlanPay
public import WeakExchange.DyadicPathsCubes
public import WeakExchange.WhitneyGrid
public import WeakExchange.GridBuild
import Mathlib

/-! # Arbitrary translated test cubes

Test in cubes several levels larger than the last read. Interior blocks
of the last read see only holes of the hard cube. All its holes lie in
the cube of the grid containing its origin or one of its neighbors.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

variable {d : Dim} {L q k Q N : ℕ} [NeZero L]

lemma double_interval {a x z : ZMod L} (hx : (x-z).val < N) (hz : (z-a).val < N) :
    (x-a).val < 2*N := by
  rw [show x - a = x-z+(z-a) by abel, ZMod.val_add]
  exact (Nat.mod_le _ _).trans_lt (by omega)

lemma coarse_corner {x a c : ZMod L} (hd : N ∣ L) (hc : N ∣ (c-a).val)
    (hx : (x-a).val < 2*N) (hy : (x-c).val < N) : (c-a).val ≤ N := by
  have hL := ZMod.val_lt (c-a)
  have hN := Nat.le_of_dvd (show 0 < L - (c-a).val by omega) (Nat.dvd_sub hd hc)
  rw [show x-a = x-c+(c-a) by abel, ZMod.val_add, Nat.mod_eq_of_lt (by omega)] at hx
  by_contra! hgt
  have hlow := Nat.le_of_dvd (show 0 < (c-a).val - N by omega) (Nat.dvd_sub hc (dvd_refl N))
  omega

lemma corner_in_triple (hL : blockSide q k ∣ L)
    {p z x : Sites d L} (hp : p ∈ corners d L (blockSide q k))
    (hz : z ∈ cube (blockSide q k) p) (hx : x ∈ cube (blockSide q k) z) :
    cornerOf d L q x ∈ cubes3 d L q k p := by
  let N := blockSide q k
  let c := cornerOf d L N x
  rw [mem_cubes3_iff hL hp, cornerOf_idem (dvd_blockSide q k) hL]
  refine ⟨cornerOf_mem_corners _ _, Finset.mem_filter.mpr ⟨hp, ?_⟩⟩
  rw [torusMaxDist_comm]
  refine Finset.sup_le fun i _ => (min_le_left _ _).trans ?_
  have hc : c ∈ corners d L N := cornerOf_mem_corners _ x
  exact coarse_corner hL (divides_difference hL ((Finset.mem_filter.mp hc).2 i)
    ((Finset.mem_filter.mp hp).2 i))
    (double_interval ((Finset.mem_filter.mp hx).2 i) ((Finset.mem_filter.mp hz).2 i))
    ((Finset.mem_filter.mp (mem_cube_cornerOf hL x)).2 i)

/-- Remove a margin of m lattice steps on every face. -/
def innerCube (n m : ℕ) (z : Sites d L) :=
  cube (n - 2*m) (fun i => z i + (m : ZMod L))

lemma innerCube_margin {x y z : Sites d L} {m : ℕ} (hn : N ≤ L)
    (hx : x ∈ innerCube N m z) (hy : torusMaxDist y x ≤ m) : y ∈ cube N z := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => ?_⟩
  let u := x i - (z i + (m:ZMod L))
  let v := y i - x i
  have hu : u.val < N - 2*m := (Finset.mem_filter.mp hx).2 i
  have hv : min v.val (L-v.val) ≤ m :=
    (Finset.le_sup (f := fun j => min (y j - x j).val (L - (y j - x j).val))
      (Finset.mem_univ i)).trans hy
  rw [show y i - z i = u + (m:ZMod L) + v by unfold u v; abel]
  have he : (u + (m:ZMod L)).val = u.val + m := by
    rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [ZMod.val_add, he]
  by_cases h : v.val ≤ m
  · exact (Nat.mod_le _ _).trans_lt (by omega)
  have hvL := ZMod.val_lt v
  rw [Nat.mod_eq_sub_mod (show L ≤ u.val + m + v.val by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- Interior read blocks, including the whole transition region of each
base cutoff in the block. -/
def insideBlocks (d : Dim) (L Q N : ℕ) [NeZero L] (z : Sites d L) : Finset (Sites d L) :=
  (corners d L Q).filter fun a => (cube Q a ∩ innerCube N (2*Q) z).Nonempty

lemma insideBlocks_card (hL : Q ∣ L) (hn : N ≤ L) (z : Sites d L) :
    (N - 4*Q) ^ d.toNat ≤ (insideBlocks d L Q N z).card * Q ^ d.toNat := by
  let T := insideBlocks d L Q N z
  have hsub : innerCube N (2*Q) z ⊆ T.biUnion (cube Q) := by
    intro x hx
    have hmem := mem_cube_cornerOf hL x
    refine Finset.mem_biUnion.mpr ⟨_,Finset.mem_filter.mpr ⟨cornerOf_mem_corners Q x,
      x,Finset.mem_inter.mpr ⟨hmem,hx⟩⟩,hmem⟩
  have h := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  unfold innerCube at h
  rw [Whitney.cube_card (by omega), show 2*(2*Q) = 4*Q by omega] at h
  simpa only [Whitney.cube_card (Nat.le_of_dvd (NeZero.pos L) hL), Finset.sum_const,
    smul_eq_mul, T] using h

end WeakExchange
