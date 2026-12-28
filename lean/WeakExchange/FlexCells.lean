-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from HubbardDoping/Body/Cells.lean to count and separate walls of rectangular meshes.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexSize
import Mathlib

/-! # Walls of translated rectangular cells -/

@[expose] public section
noncomputable section

namespace WeakExchange.Flex

open HubbardDoping.Body

private lemma zmod_val_add_nat {L : ℕ} [NeZero L] (z : ZMod L) (n : ℕ) :
    (z + (n : ZMod L)).val = (z.val + n) % L := by
  have hz : z + (n : ZMod L) = ((z.val + n : ℕ) : ZMod L) := by simp
  simpa only [ZMod.val_natCast] using congrArg (fun w : ZMod L => w.val) hz

variable [Mesh] {d L : ℕ} [NeZero L]

/-- A wall starts at the last site of an interval, including the interval ending at `L`. -/
private lemma wall_endpoint (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v x : Tor d L) (a : Fin d)
    (h : cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1)) :
    ∃ k < num l L, (x a - v a).val + 1 = leftEnd l L a.val k + lenCell l L a.val k := by
  let b := (x a - v a).val
  let k := locate l L a.val b
  have hb : b < L := ZMod.val_lt _
  have hk : k < num l L := Mesh.idx_lt l L a.val b hl hL hb
  have hrange := (Mesh.idx_iff l L a.val k b hl hL hk hb).mp rfl
  refine ⟨k, hk, ?_⟩
  change b + 1 = leftEnd l L a.val k + lenCell l L a.val k
  by_contra hne
  have hstop := Mesh.end_le l L a.val k hk
  have hnext : b + 1 < L := by omega
  have hsame : locate l L a.val (b + 1) = k :=
    (Mesh.idx_iff l L a.val k (b + 1) hl hL hk hnext).mpr (by omega)
  apply h
  funext j
  by_cases hj : j = a
  · subst j
    have hs : (x + Pi.single a 1 : Tor d L) a - v a = (x a - v a) + 1 := by
      simp only [Pi.add_apply, Pi.single_eq_same]
      abel
    have hv : ((x a - v a) + (1 : ZMod L)).val = (b + 1) % L := by
      simpa only [Nat.cast_one] using zmod_val_add_nat (x a - v a) 1
    change (k : ZMod L) = (locate l L a.val ((x + Pi.single a 1 : Tor d L) a - v a).val : ZMod L)
    rw [hs, hv, Nat.mod_eq_of_lt hnext, hsame]
  · simp [cellIdx, hj]

private lemma wall_card_le (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L)
    (x : Tor d L) (a : Fin d) :
    (Finset.univ.filter fun v : Tor d L =>
      cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1)).card ≤
        num l L * L ^ (d - 1) := by
  -- Each endpoint determines a single possible translation along axis a.
  let w := (Finset.range (num l L)).image fun k =>
    x a - ((leftEnd l L a.val k + lenCell l L a.val k - 1 : ℕ) : ZMod L)
  let s (j : Fin d) := if j = a then w else Finset.univ
  have hsa : s a = w := by simp [s]
  have hw : w.card ≤ num l L := Finset.card_image_le.trans (Finset.card_range _).le
  have hsub :
      (Finset.univ.filter fun v : Tor d L =>
        cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1)) ⊆ Fintype.piFinset s := by
    intro v hv
    apply Fintype.mem_piFinset.mpr
    intro j
    by_cases hj : j = a
    · subst j
      rw [hsa]
      obtain ⟨k, hk, he⟩ := wall_endpoint l hl (by omega) v x a (Finset.mem_filter.mp hv).2
      refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, ?_⟩
      rw [← he, Nat.add_sub_cancel, ZMod.natCast_zmod_val, sub_sub_cancel]
    · simp [s, hj]
  have hrest :
      (∏ j ∈ (Finset.univ : Finset (Fin d)).erase a, (s j).card) = L ^ (d - 1) := by
    calc
      (∏ j ∈ (Finset.univ : Finset (Fin d)).erase a, (s j).card) =
          ∏ _j ∈ (Finset.univ : Finset (Fin d)).erase a, L := by
        apply Finset.prod_congr rfl
        intro j hj
        simp [s, (Finset.mem_erase.mp hj).1]
      _ = L ^ (d - 1) := by
        simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin]
  apply (Finset.card_le_card hsub).trans
  rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), hrest, hsa]
  exact Nat.mul_le_mul_right _ hw

/-- The fraction of translations making a given bond a wall bond is at most `1 / l`. -/
theorem wall_fraction (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (x : Tor d L) (a : Fin d) :
    ((Finset.univ.filter fun v : Tor d L => cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1)).card : ℝ) ≤
      (L : ℝ) ^ d / l := by
  have hc := wall_card_le l hl hL x a
  have hd : d - 1 + 1 = d := by
    have := a.isLt
    omega
  have hnat :
      (Finset.univ.filter fun v : Tor d L =>
        cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1)).card * l ≤ L ^ d := by
    calc
      _ ≤ (num l L * L ^ (d - 1)) * l := Nat.mul_le_mul_right l hc
      _ = num l L * l * L ^ (d - 1) := mul_right_comm _ _ _
      _ ≤ L * L ^ (d - 1) := Nat.mul_le_mul_right _ (Mesh.size l L)
      _ = L ^ d := by rw [← pow_succ', hd]
  apply (le_div_iff₀ (show (0 : ℝ) < (l : ℝ) by exact_mod_cast (show 0 < l from hl))).2
  exact_mod_cast hnat

private lemma nat_wall_separated (l n a b i k k' : ℕ) (hl : 1 ≤ l) (hn : 2 * l ≤ n)
    (hb : b < n) (hi : i < l) (hk : k < num l n) (hk' : k' < num l n)
    (he : b + 1 = leftEnd l n a k + lenCell l n a k)
    (he' : (b + i) % n + 1 = leftEnd l n a k' + lenCell l n a k') :
    i = 0 := by
  have hln : l ≤ n := by omega
  have hlen := (Mesh.bound l n a k hl hln).1
  have hlen' := (Mesh.bound l n a k' hl hln).1
  -- After wrapping, the second site would lie strictly before the first possible endpoint.
  have hnowrap : b + i < n := by
    by_contra! hwrap
    have hsmall : b + i - n < n := by omega
    rw [Nat.mod_eq_sub_mod hwrap, Nat.mod_eq_of_lt hsmall] at he'
    omega
  rw [Nat.mod_eq_of_lt hnowrap] at he'
  -- The second interval reaches back at least l sites, so both intervals contain b.
  have h₁ := (Mesh.idx_iff l n a k b hl hln hk hb).mpr (by omega)
  have h₂ := (Mesh.idx_iff l n a k' b hl hln hk' hb).mpr (by omega)
  have hkk' := h₁.symm.trans h₂
  rw [← hkk'] at he'
  omega

/-- On a line the left ends of different wall bonds have distance at least `l`. -/
theorem wall_separated (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v x : Tor d L) (a : Fin d) (i : ℕ) (hi : i < l)
    (h : cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1))
    (h' : cellIdx l v (x + (i : ZMod L) • Pi.single a 1) ≠
      cellIdx l v (x + (i : ZMod L) • Pi.single a 1 + Pi.single a 1)) :
    (i : ZMod L) • (Pi.single a 1 : Tor d L) = 0 := by
  have hln : l ≤ L := by omega
  obtain ⟨k, hk, he⟩ := wall_endpoint l hl hln v x a h
  obtain ⟨k', hk', he'⟩ := wall_endpoint l hl hln v (x + (i : ZMod L) • Pi.single a 1) a h'
  have hs : (x + (i : ZMod L) • Pi.single a 1 : Tor d L) a - v a =
      (x a - v a) + (i : ZMod L) := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    abel
  rw [hs, zmod_val_add_nat] at he'
  have hi₀ := nat_wall_separated l L a.val (x a - v a).val i k k'
    hl hL (ZMod.val_lt _) hi hk hk' he he'
  subst i
  simp

end WeakExchange.Flex
