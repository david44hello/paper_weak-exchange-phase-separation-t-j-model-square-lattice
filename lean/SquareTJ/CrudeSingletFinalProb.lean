-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletDefs
import all WeakExchange.CellSurface
import Mathlib

/-!
# Two close sites lie in one cell with a positive probability (`SquareTJ.CrudeSingletFinalProb`)

For cells of side `l = 20 m`, all sites within `4 m` of `y` lie in the cell of `y` together,
with the probability at least `2 / 5` (`prob_box_same_ge`).
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators Classical

variable {L : ℕ} [NeZero L]

/-- No wall at the places `a + 1, …, a + n`. -/
def NoWall (n p l : ℕ) (a : ZMod L) (c : CoordDraw L p l) : Prop :=
  ∀ k : ℕ, k < n → a + ((k + 1 : ℕ) : ZMod L) ∉ endSet L p l c

/-- Without a wall the places `a, …, a + n` lie in the cell of `a`. -/
lemma mem_coordCell_of_noWall {n p l : ℕ} (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    {a : ZMod L} {c : CoordDraw L p l} (hn : NoWall n p l a c) {j : Fin p}
    (ha : a ∈ coordCell L p l c j) :
    ∀ k : ℕ, k ≤ n → a + (k : ZMod L) ∈ coordCell L p l c j := by
  intro k
  induction k with
  | zero => intro _; simpa using ha
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    by_contra hnot
    rw [← planeSeg_endSet_eq_coordCell hp h2l] at h1 hnot
    have hcast : a + ((k + 1 : ℕ) : ZMod L) = a + (k : ZMod L) + 1 := by push_cast; ring
    rw [hcast] at hnot
    have := add_one_mem_of_not_mem_planeSeg h1 hnot
    rw [← hcast] at this
    exact hn k (by omega) this

/-- A place at a distance of at most `n` from `t` is one of `t - n, …, t + n`. -/
lemma exists_offset {n : ℕ} {t s : ZMod L}
    (h : min (s - t).val (L - (s - t).val) ≤ n) :
    ∃ k : ℕ, k ≤ 2 * n ∧ s = t - (n : ZMod L) + (k : ZMod L) := by
  have hlt := ZMod.val_lt (s - t)
  have hst : s = t + (((s - t).val : ℕ) : ZMod L) := by rw [ZMod.natCast_zmod_val]; ring
  rcases le_total (s - t).val (L - (s - t).val) with h1 | h1
  · rw [min_eq_left h1] at h
    refine ⟨n + (s - t).val, by omega, ?_⟩
    conv_lhs => rw [hst]
    push_cast
    ring
  · rw [min_eq_right h1] at h
    refine ⟨n - (L - (s - t).val), by omega, ?_⟩
    have hc : ((n - (L - (s - t).val) : ℕ) : ZMod L) = (n : ZMod L) + (((s - t).val : ℕ) : ZMod L) := by
      rw [Nat.cast_sub h, Nat.cast_sub hlt.le, ZMod.natCast_self]
      ring
    conv_lhs => rw [hst]
    rw [hc]
    ring

/-- The event that no wall cuts the box of radius `n` around `y`. -/
def BoxFree (n p l : ℕ) (y : Sites .d2 L) (P : PartDraw .d2 L p l) : Prop :=
  ∀ i : Fin Dim.d2.toNat, NoWall (2 * n) p l (y i - (n : ZMod L)) (P i)

/-- On this event all sites within `n` of `y` lie in one cell. -/
lemma exists_cell_of_boxFree {n p l : ℕ} (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    {y : Sites .d2 L} {P : PartDraw .d2 L p l} (hP : BoxFree n p l y P) :
    ∃ J : CellIndex .d2 p, ∀ z : Sites .d2 L, torusMaxDist z y ≤ n → z ∈ partCell P J := by
  have hex : ∀ i : Fin Dim.d2.toNat, ∃ j : Fin p, y i - (n : ZMod L) ∈ coordCell L p l (P i) j := by
    intro i
    have hx : y i - (n : ZMod L) ∈ Finset.univ.biUnion (coordCell L p l (P i)) := by
      rw [biUnion_coordCell hp h2l]; exact Finset.mem_univ _
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    exact ⟨j, hj⟩
  choose J hJ using hex
  refine ⟨J, fun z hz => (mem_partCell_iff P J z).mpr fun i => ?_⟩
  have hi : min (z i - y i).val (L - (z i - y i).val) ≤ n :=
    (Finset.le_sup (f := fun j => min (z j - y j).val (L - (z j - y j).val))
      (Finset.mem_univ i)).trans hz
  obtain ⟨k, hk, hzk⟩ := exists_offset hi
  rw [hzk]
  exact mem_coordCell_of_noWall hp h2l (hP i) (hJ i) k hk

/-- The probability of a wall in one coordinate. -/
lemma coord_wall_le {n p l : ℕ} (hp : CellParams L p l) (a : ZMod L) :
    (∑ c : CoordDraw L p l, if NoWall n p l a c then (0 : ℝ) else 1) /
      (Fintype.card (CoordDraw L p l) : ℝ) ≤ n * (8 / (11 * (l : ℝ))) := by
  have hC : (0 : ℝ) < (Fintype.card (CoordDraw L p l) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ c : CoordDraw L p l, (if NoWall n p l a c then (0 : ℝ) else 1) ≤
      ∑ k ∈ Finset.range n,
        if a + ((k + 1 : ℕ) : ZMod L) ∈ endSet L p l c then (1 : ℝ) else 0 := by
    intro c
    have hnn : ∀ k ∈ Finset.range n,
        (0 : ℝ) ≤ if a + ((k + 1 : ℕ) : ZMod L) ∈ endSet L p l c then (1 : ℝ) else 0 :=
      fun k _ => by split_ifs <;> norm_num
    by_cases h : NoWall n p l a c
    · rw [ite_eq_left h]; exact Finset.sum_nonneg hnn
    · rw [ite_eq_right h]
      unfold NoWall at h
      push Not at h
      obtain ⟨k, hk, hmem⟩ := h
      have := Finset.single_le_sum hnn (Finset.mem_range.mpr hk)
      rwa [ite_eq_left hmem] at this
  calc _ ≤ (∑ c : CoordDraw L p l, ∑ k ∈ Finset.range n,
        if a + ((k + 1 : ℕ) : ZMod L) ∈ endSet L p l c then (1 : ℝ) else 0) /
        (Fintype.card (CoordDraw L p l) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => hpt c) hC.le
    _ = ∑ k ∈ Finset.range n,
        (((Finset.univ : Finset (CoordDraw L p l)).filter
          (fun c => a + ((k + 1 : ℕ) : ZMod L) ∈ endSet L p l c)).card : ℝ) /
          (Fintype.card (CoordDraw L p l) : ℝ) := by
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_boole]
    _ ≤ ∑ _k ∈ Finset.range n, 8 / (11 * (l : ℝ)) :=
        Finset.sum_le_sum fun k _ => prob_mem_endSet_le hp _
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The box of radius `4 m` around `y` is not cut, with the probability at least `2 / 5`. -/
theorem prob_box_same_ge {m p : ℕ} (hm : 1 ≤ m) (hp : CellParams L p (20 * m)) (y : Sites .d2 L) :
    (2 / 5 : ℝ) ≤ (uniformLaw (PartDraw .d2 L p (20 * m))).mean
      fun P => if BoxFree (4 * m) p (20 * m) y P then (1 : ℝ) else 0 := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let bad : Fin Dim.d2.toNat → CoordDraw L p (20 * m) → ℝ := fun i c =>
    if NoWall (2 * (4 * m)) p (20 * m) (y i - ((4 * m : ℕ) : ZMod L)) c then 0 else 1
  have hbad0 : ∀ i c, 0 ≤ bad i c := fun i c => by dsimp only [bad]; split_ifs <;> norm_num
  have hpt : ∀ P : PartDraw .d2 L p (20 * m), 0 < (uniformLaw _).weight P →
      1 - ∑ i : Fin Dim.d2.toNat, bad i (P i) ≤
      if BoxFree (4 * m) p (20 * m) y P then (1 : ℝ) else 0 := by
    intro P _
    split_ifs with h
    · linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hbad0 i (P i)]
    · unfold BoxFree at h
      push Not at h
      obtain ⟨i, hi⟩ := h
      have h1 : bad i (P i) = 1 := ite_eq_right hi
      have := Finset.single_le_sum (f := fun i => bad i (P i)) (fun i _ => hbad0 i (P i))
        (Finset.mem_univ i)
      linarith
  refine le_trans ?_ ((uniformLaw (PartDraw .d2 L p (20 * m))).mean_le hpt)
  have hcoord : ∀ i : Fin Dim.d2.toNat,
      (uniformLaw (PartDraw .d2 L p (20 * m))).mean (fun P => bad i (P i)) ≤ 16 / 55 := by
    intro i
    have h1 : (uniformLaw (PartDraw .d2 L p (20 * m))).mean (fun P => bad i (P i)) =
        (∑ c : CoordDraw L p (20 * m), bad i c) / (Fintype.card (CoordDraw L p (20 * m)) : ℝ) := by
      rw [← partDraw_expect_coord (d := .d2) i (bad i)]
      unfold Law.mean uniformLaw
      rw [← Finset.mul_sum]
      ring
    rw [h1]
    refine (coord_wall_le hp _).trans (le_of_eq ?_)
    push_cast
    field_simp
    norm_num
  have hsum : (uniformLaw (PartDraw .d2 L p (20 * m))).mean
      (fun P => 1 - ∑ i : Fin Dim.d2.toNat, bad i (P i)) =
      1 - ∑ i : Fin Dim.d2.toNat,
        (uniformLaw (PartDraw .d2 L p (20 * m))).mean (fun P => bad i (P i)) := by
    have h2 := (uniformLaw (PartDraw .d2 L p (20 * m))).mean_add (fun _ => 1)
      (fun P => (-1) * ∑ i : Fin Dim.d2.toNat, bad i (P i))
    rw [Law.mean_scale, Law.mean_const] at h2
    have h3 : (uniformLaw (PartDraw .d2 L p (20 * m))).mean
        (fun P => ∑ i : Fin Dim.d2.toNat, bad i (P i)) = ∑ i : Fin Dim.d2.toNat,
          (uniformLaw (PartDraw .d2 L p (20 * m))).mean (fun P => bad i (P i)) := by
      unfold Law.mean
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [h3] at h2
    calc _ = (uniformLaw (PartDraw .d2 L p (20 * m))).mean
          (fun P => 1 + (-1) * ∑ i : Fin Dim.d2.toNat, bad i (P i)) := by
          congr 1; funext P; ring
      _ = _ := by rw [h2]; ring
  rw [hsum]
  have hle : ∑ i : Fin Dim.d2.toNat,
      (uniformLaw (PartDraw .d2 L p (20 * m))).mean (fun P => bad i (P i)) ≤ 2 * (16 / 55) := by
    refine (Finset.sum_le_sum fun i _ => hcoord i).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ : Finset (Fin Dim.d2.toNat)).card = 2 := rfl
    rw [this]; norm_num
  linarith

end SquareTJ.CrudeSinglet
