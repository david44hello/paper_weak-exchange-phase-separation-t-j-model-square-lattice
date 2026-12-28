-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Grid
import Mathlib

/-! # Neighborhoods of cube corners on periodic grids -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardSurface

variable {L q r : ℕ} [NeZero L]

omit [NeZero L] in
private lemma divides_mod {x : ℕ} (hL : q ∣ L) (hx : q ∣ x) : q ∣ x % L := by
  rw [Nat.mod_eq_sub_mul_div]
  exact Nat.dvd_sub hx (hL.mul_right _)

lemma divides_difference {x y : ZMod L} (hL : q ∣ L) (hx : q ∣ x.val) (hy : q ∣ y.val) :
    q ∣ (x - y).val := by
  rw [sub_eq_add_neg, ZMod.val_add]
  apply divides_mod hL
  apply dvd_add hx
  by_cases h : y = 0
  · simp [h]
  let _ : NeZero y := ⟨h⟩
  rw [ZMod.val_neg_of_ne_zero]
  exact Nat.dvd_sub hL hy

private lemma small_offset (v : ZMod L) (hq : 0 < q) (hv : q ∣ v.val)
    (hs : v.val ≤ r * q) :
    ∃ k : ℕ, k ≤ r ∧ v = (q : ZMod L) * k := by
  obtain ⟨k, hk⟩ := hv
  refine ⟨k, Nat.le_of_mul_le_mul_left (by rw [← hk, mul_comm q r]; exact hs) hq, ?_⟩
  rw [← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]

lemma signed_offset (v : ZMod L) (hq : 0 < q) (hL : q ∣ L) (hv : q ∣ v.val)
    (hs : min v.val (L - v.val) ≤ r * q) :
    ∃ k : ℤ, -(r : ℤ) ≤ k ∧ k ≤ r ∧ v = (q : ZMod L) * k := by
  by_cases h : v.val ≤ r * q
  · obtain ⟨k, hk, he⟩ := small_offset v hq hv h
    exact ⟨k, by omega, by omega, by simpa using he⟩
  have hn : v ≠ 0 := fun e => h (by simp [e])
  let _ : NeZero v := ⟨hn⟩
  have hlo : L - v.val ≤ r * q := by omega
  rw [← ZMod.val_neg_of_ne_zero v] at hlo
  obtain ⟨k, hk, he⟩ := small_offset (-v) hq (by
    rw [ZMod.val_neg_of_ne_zero]; exact Nat.dvd_sub hL hv) hlo
  refine ⟨-(k:ℤ), by omega, by omega, ?_⟩
  rw [Int.cast_neg, Int.cast_natCast, mul_neg, ← he, neg_neg]

/-- Bounding integer coordinates controls the maximum periodic distance,
also when the grid wraps around the torus. -/
lemma distance_of_offset (k : ℤ) (hk : -(r:ℤ) ≤ k) (hk' : k ≤ r) :
    let z := (q : ZMod L) * (k : ZMod L)
    min z.val (L - z.val) ≤ r * q := by
  have aux (n : ℕ) (hn : n ≤ r) : ((q : ZMod L) * n).val ≤ r * q := by
    rw [← Nat.cast_mul, ZMod.val_natCast, mul_comm q n]
    exact (Nat.mod_le _ _).trans (Nat.mul_le_mul_right q hn)
  by_cases h : 0 ≤ k
  · have hc : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg h).symm
    rw [hc, Int.cast_natCast]
    exact (min_le_left _ _).trans (aux _ (by omega))
  · let n := (-k).toNat
    have hc : k = -(n : ℤ) := by unfold n; omega
    have hu := aux n (by unfold n; omega)
    rw [hc, Int.cast_neg, Int.cast_natCast, mul_neg]
    by_cases he : (q : ZMod L) * n = 0
    · simp [he]
    let _ : NeZero ((q : ZMod L) * n) := ⟨he⟩
    dsimp only
    rw [ZMod.val_neg_of_ne_zero]
    omega

variable {d : Dim}

/-- Shift an origin by signed numbers of whole cubes in the coordinate directions. -/
def stepBy (q : ℕ) (x : Sites d L) (k : Fin d.toNat → ℤ) : Sites d L :=
  fun i => x i + (q : ZMod L) * (k i : ZMod L)

lemma step_corner (hL : q ∣ L) {x : Sites d L} (hx : x ∈ corners d L q) (k : Fin d.toNat → ℤ) :
    stepBy q x k ∈ corners d L q := by
  rw [corners, Finset.mem_filter] at *
  refine ⟨Finset.mem_univ _, fun i => ?_⟩
  unfold stepBy
  rw [ZMod.val_add, ZMod.val_mul, ZMod.val_natCast]
  exact divides_mod hL (dvd_add (hx.2 i) (divides_mod hL ((divides_mod hL (dvd_refl q)).mul_right _)))

lemma step_distance (x : Sites d L) {k : Fin d.toNat → ℤ}
    (hk : ∀ i, -(r:ℤ) ≤ k i ∧ k i ≤ r) : near (d := d) q r (stepBy q x k) x := by
  unfold near torusMaxDist
  apply Finset.sup_le
  intro i _
  simp only [stepBy, add_sub_cancel_left]
  exact distance_of_offset (k i) (hk i).1 (hk i).2

lemma near_offset (hq : 0 < q) (hL : q ∣ L) {x y : Sites d L}
    (hx : x ∈ corners d L q) (hy : y ∈ corners d L q)
    (ha : near (d := d) q r x y) :
    ∃ k : Fin d.toNat → ℤ, (∀ i, -(r:ℤ) ≤ k i ∧ k i ≤ r) ∧ x = stepBy q y k := by
  have h (i : Fin d.toNat) := signed_offset (r := r) (x i - y i) hq hL
    (divides_difference hL ((Finset.mem_filter.mp hx).2 i) ((Finset.mem_filter.mp hy).2 i))
    ((Finset.le_sup (f := fun i => min (x i - y i).val (L - (x i - y i).val))
      (Finset.mem_univ i)).trans ha)
  choose k h₁ h₂ he using h
  refine ⟨k, fun i => ⟨h₁ i, h₂ i⟩, ?_⟩
  funext i
  unfold stepBy
  rw [← he i]; abel

def neighborhood (d : Dim) (q r : ℕ) (z : Sites d L) : Finset (Sites d L) :=
  (Fintype.piFinset fun _ : Fin d.toNat => Finset.Icc (-(r:ℤ)) (r:ℤ)).image (stepBy q z)

omit [NeZero L] in
lemma neighborhood_card (z : Sites d L) :
    (neighborhood d q r z).card ≤ (2 * r + 1) ^ d.toNat := by
  unfold neighborhood
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset_const, Int.card_Icc]
  have h : ((r:ℤ) + 1 - -(r:ℤ)).toNat = 2 * r + 1 := by omega
  rw [h]

end WeakExchange
