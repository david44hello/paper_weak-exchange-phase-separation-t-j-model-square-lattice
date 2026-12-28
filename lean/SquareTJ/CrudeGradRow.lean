-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31LineTotal
import Mathlib

/-!
# Lemma 5.2 for one label: good and bad pairs at one distance (`CrudeGradRow`)

`long_row` is Steps 3 and 4 of the proof of Lemma 5.2 (`h:lem:long`) for the data `Dat` of one
label and one direction, on any rectangular mesh. There is one distance `s` and no mean over `s`,
and the estimate is local: only sites in a set `Z'` occur that contains the windows of the points
of `Z`. The two estimates for one point are those of the modules `Large31LineGood` and
`Large31LineBad`. With one distance the maximal function is not needed.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open HubbardDoping.Spin HubbardPlane HubbardPlane.Ln WeakExchange.Flex Finset
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open SquareTJ.Large31 SquareTJ.Large31.Ln SquareTJ.Large31.Ln.Dat

section Windows
variable {L : ℕ} [NeZero L]

open Classical in
/-- A function that is set to zero outside of a set. -/
def cutTo (Z : Finset (T2 L)) (f : T2 L → ℝ) (x : T2 L) : ℝ := if x ∈ Z then f x else 0

omit [NeZero L] in
lemma cutTo_eq {Z : Finset (T2 L)} {f : T2 L → ℝ} {x : T2 L} (hx : x ∈ Z) : cutTo Z f x = f x :=
  ite_eq_left hx

omit [NeZero L] in
lemma cutTo_zero {Z : Finset (T2 L)} {f : T2 L → ℝ} {x : T2 L} (hx : x ∉ Z) : cutTo Z f x = 0 :=
  ite_eq_right hx

lemma sum_cutTo (Z : Finset (T2 L)) (f : T2 L → ℝ) : ∑ x, cutTo Z f x = ∑ x ∈ Z, f x := by
  rw [← sum_subset (subset_univ Z) fun x _ hx => cutTo_zero hx]
  exact sum_congr rfl fun x hx => cutTo_eq hx

lemma sum_cutTo_sq (Z : Finset (T2 L)) (f : T2 L → ℝ) :
    ∑ x, cutTo Z f x ^ 2 = ∑ x ∈ Z, f x ^ 2 := by
  rw [← sum_subset (subset_univ Z) fun x _ hx => by rw [cutTo_zero hx]; norm_num]
  exact sum_congr rfl fun x hx => by rw [cutTo_eq hx]

/-- Windows of the points of `Z` that lie in `Z'`. -/
def Wins (a : Fin 2) (Z Z' : Finset (T2 L)) (r W : ℕ) : Prop :=
  ∀ x ∈ Z, ∀ i < W, stp a (bk a x r) i ∈ Z'

variable [Mesh]

lemma loc_window (a : Fin 2) {Z Z' : Finset (T2 L)} {r W : ℕ} (h : Wins a Z Z' r W)
    (f : T2 L → ℝ) :
    ∑ x ∈ Z, (∑ i ∈ range W, f (stp a (bk a x r) i)) ^ 2 ≤ (W : ℝ) ^ 2 * ∑ x ∈ Z', f x ^ 2 := by
  calc _ = ∑ x ∈ Z, (∑ i ∈ range W, cutTo Z' f (stp a (bk a x r) i)) ^ 2 := by
        refine sum_congr rfl fun x hx => ?_
        congr 1
        exact sum_congr rfl fun i hi => (cutTo_eq (h x hx i (mem_range.1 hi))).symm
    _ ≤ ∑ x, (∑ i ∈ range W, cutTo Z' f (stp a (bk a x r) i)) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ = ∑ x, (∑ i ∈ range W, cutTo Z' f (stp a x i)) ^ 2 :=
        sum_bk a (fun y => (∑ i ∈ range W, cutTo Z' f (stp a y i)) ^ 2) r
    _ ≤ _ := by rw [← sum_cutTo_sq Z' f]; exact window_sq a (cutTo Z' f) W

lemma loc_sum (a : Fin 2) {Z Z' : Finset (T2 L)} {r W : ℕ} (h : Wins a Z Z' r W)
    {f : T2 L → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ Z, ∑ i ∈ range W, f (stp a (bk a x r) i) ≤ (W : ℝ) * ∑ x ∈ Z', f x := by
  classical
  have h0 (x : T2 L) : 0 ≤ cutTo Z' f x := by
    unfold cutTo; split_ifs; exacts [hf x, le_rfl]
  calc _ = ∑ x ∈ Z, ∑ i ∈ range W, cutTo Z' f (stp a (bk a x r) i) :=
        sum_congr rfl fun x hx => sum_congr rfl fun i hi =>
          (cutTo_eq (h x hx i (mem_range.1 hi))).symm
    _ ≤ ∑ x, ∑ i ∈ range W, cutTo Z' f (stp a (bk a x r) i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sum_nonneg fun _ _ => h0 _
    _ = ∑ x, ∑ i ∈ range W, cutTo Z' f (stp a x i) :=
        sum_bk a (fun y => ∑ i ∈ range W, cutTo Z' f (stp a y i)) r
    _ = (W : ℝ) * ∑ x, cutTo Z' f x := sum_window a (cutTo Z' f) W
    _ = _ := by rw [sum_cutTo]

lemma loc_wall_window {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (a : Fin 2)
    {Z Z' : Finset (T2 L)} {r W : ℕ} (h : Wins a Z Z' r W) (hW : l ≤ W) (f : T2 L → ℝ)
    (hf : ∀ x, cellIdx l v x = cellIdx l v (x + ee a) → f x = 0) :
    ∑ x ∈ Z, (∑ i ∈ range W, f (stp a (bk a x r) i)) ^ 2 ≤
      3 * (W : ℝ) ^ 2 / l * ∑ x ∈ Z', f x ^ 2 := by
  have hf' : ∀ x, cellIdx l v x = cellIdx l v (x + ee a) → cutTo Z' f x = 0 := by
    intro x hx
    unfold cutTo
    split_ifs
    · exact hf x hx
    · rfl
  calc _ = ∑ x ∈ Z, (∑ i ∈ range W, cutTo Z' f (stp a (bk a x r) i)) ^ 2 := by
        refine sum_congr rfl fun x hx => ?_
        congr 1
        exact sum_congr rfl fun i hi => (cutTo_eq (h x hx i (mem_range.1 hi))).symm
    _ ≤ ∑ x, (∑ i ∈ range W, cutTo Z' f (stp a (bk a x r) i)) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ = ∑ x, (∑ i ∈ range W, cutTo Z' f (stp a x i)) ^ 2 :=
        sum_bk a (fun y => (∑ i ∈ range W, cutTo Z' f (stp a y i)) ^ 2) r
    _ ≤ _ := by rw [← sum_cutTo_sq Z' f]; exact wall_window_sq hl hL v a (cutTo Z' f) hf' W hW

end Windows

variable [Mesh] {L : ℕ} [NeZero L] {d : Dat L}

/-- The energies of one label on a set of sites. -/
def rowE1 (d : Dat L) (Z : Finset (T2 L)) : ℝ :=
  ∑ x ∈ Z, d.gS x ^ 2 + ∑ x ∈ Z, d.jW x ^ 2 + ∑ x ∈ Z, d.nS x ^ 2
def rowE2 (d : Dat L) (Z : Finset (T2 L)) : ℝ := ∑ x ∈ Z, d.gW x ^ 2 + ∑ x ∈ Z, d.nK x ^ 2
def rowEm (d : Dat L) (Z : Finset (T2 L)) : ℝ := ∑ x ∈ Z, d.mrk x
def rowEh (d : Dat L) (Z : Finset (T2 L)) : ℝ :=
  ∑ x ∈ Z, ((d.l : ℝ) ^ 2 * d.jW x ^ 2 + d.nW x ^ 2)

/-- The weight of the points with a bad window of the size `s`. -/
theorem bad_row (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (hb : 1 ≤ d.b) (hκ : 0 ≤ d.κ) (hκ1 : d.κ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hmark : ∀ x, d.Dr x → (d.g x = 0 ∨ Large31.Marked d.b d.κ d.l d.v d.Y d.ω x) ∧
      (d.g (x + ee d.a) = 0 ∨ Large31.Marked d.b d.κ d.l d.v d.Y d.ω (x + ee d.a)))
    {s : ℕ} (hs : d.l ≤ s) {Z Z' : Finset (T2 L)}
    (hZ : Wins d.a Z Z' (s + 4 * d.l) (2 * (s + 4 * d.l) + 1))
    (hbad : ∀ x ∈ Z, d.Bad δ x s) :
    δ ^ 2 * ∑ x ∈ Z, ‖d.g x‖ ^ 2 ≤ 1000000 * (s : ℝ) ^ 2 *
      (rowE1 d Z' + 1 / d.l * rowE2 d Z' + 1 / s * rowEm d Z' + 1 / (s * d.l) * rowEh d Z') := by
  have hl0 : (0 : ℝ) < d.l := by exact_mod_cast (by omega : 0 < d.l)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  set r := s + 4 * d.l with hr
  set W := 2 * r + 1 with hW
  have hWs : (W : ℝ) ≤ 11 * s := by exact_mod_cast (by omega : W ≤ 11 * s)
  have hW2 : (W : ℝ) ^ 2 ≤ 121 * (s : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg W) hWs 2
    linarith [mul_pow (11 : ℝ) s 2]
  have hsum := sum_le_sum fun x (hx : x ∈ Z) =>
    bad_point hl hL hb hκ hκ1 hδ hδ1 hmark x s (hbad x hx)
  rw [← mul_sum] at hsum
  refine hsum.trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  have t1 := loc_window d.a hZ d.uS
  have t2 := loc_wall_window (by omega : 1 ≤ d.l) hL d.v d.a hZ (by omega : d.l ≤ W) d.uK
    fun x hx => by unfold uK; rw [gW_wall x hx, nK_wall x hx, add_zero]
  have t3 := loc_sum d.a hZ (f := d.mrk) d.mrk_nonneg
  have t4 := loc_sum d.a hZ (f := d.hB) d.hB_nonneg
  have p1 : ∑ x ∈ Z', d.uS x ^ 2 ≤ 12 * rowE1 d Z' := by
    unfold rowE1
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun x _ => ?_
    unfold uS
    nlinarith [sq_nonneg (d.gS x - 2 * d.jW x), sq_nonneg (d.gS x - d.nS x),
      sq_nonneg (2 * d.jW x - d.nS x), sq_nonneg (d.gS x), sq_nonneg (d.nS x)]
  have p2 : ∑ x ∈ Z', d.uK x ^ 2 ≤ 2 * rowE2 d Z' := by
    unfold rowE2
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun x _ => ?_
    unfold uK
    nlinarith [sq_nonneg (d.gW x - d.nK x)]
  have p4 : ∑ x ∈ Z', d.hB x = rowEh d Z' := rfl
  have h1 : 0 ≤ rowE1 d Z' := by unfold rowE1; positivity
  have h2 : 0 ≤ rowE2 d Z' := by unfold rowE2; positivity
  have h3 : 0 ≤ rowEm d Z' := sum_nonneg fun _ _ => d.mrk_nonneg _
  have h4 : 0 ≤ rowEh d Z' := sum_nonneg fun x _ => by positivity
  have q1 : 400 * ∑ x ∈ Z, (∑ i ∈ range W, d.uS (stp d.a (bk d.a x r) i)) ^ 2 ≤
      1000000 * (s : ℝ) ^ 2 * rowE1 d Z' := by
    calc _ ≤ 400 * (121 * (s : ℝ) ^ 2 * (12 * rowE1 d Z')) := by
          refine mul_le_mul_of_nonneg_left (t1.trans ?_) (by norm_num)
          exact mul_le_mul hW2 p1 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (s : ℝ)) h1]
  have q2 : 400 * ∑ x ∈ Z, (∑ i ∈ range W, d.uK (stp d.a (bk d.a x r) i)) ^ 2 ≤
      1000000 * (s : ℝ) ^ 2 * (1 / d.l * rowE2 d Z') := by
    calc _ ≤ 400 * (3 * (121 * (s : ℝ) ^ 2) / d.l * (2 * rowE2 d Z')) := by
          refine mul_le_mul_of_nonneg_left (t2.trans ?_) (by norm_num)
          exact mul_le_mul (div_le_div_of_nonneg_right (by linarith) hl0.le) p2
            (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 290400 * ((s : ℝ) ^ 2 * (1 / d.l * rowE2 d Z')) := by ring
      _ ≤ _ := by
          have : 0 ≤ (s : ℝ) ^ 2 * (1 / d.l * rowE2 d Z') := by positivity
          linarith
  have q3 : 2 * ∑ x ∈ Z, ∑ i ∈ range W, d.mrk (stp d.a (bk d.a x r) i) ≤
      1000000 * (s : ℝ) ^ 2 * (1 / s * rowEm d Z') := by
    calc _ ≤ 2 * (11 * s * rowEm d Z') := by
          refine mul_le_mul_of_nonneg_left (t3.trans ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_right hWs h3
      _ = 22 * ((s : ℝ) ^ 2 * (1 / s * rowEm d Z')) := by field_simp; ring
      _ ≤ _ := by
          have : 0 ≤ (s : ℝ) ^ 2 * (1 / s * rowEm d Z') := by positivity
          linarith
  have q4 : 4000 / (d.l : ℝ) * ∑ x ∈ Z, ∑ i ∈ range W, d.hB (stp d.a (bk d.a x r) i) ≤
      1000000 * (s : ℝ) ^ 2 * (1 / (s * d.l) * rowEh d Z') := by
    calc _ ≤ 4000 / (d.l : ℝ) * (11 * s * rowEh d Z') := by
          refine mul_le_mul_of_nonneg_left (t4.trans ?_) (by positivity)
          rw [p4]
          exact mul_le_mul_of_nonneg_right hWs h4
      _ = 44000 * ((s : ℝ) ^ 2 * (1 / (s * d.l) * rowEh d Z')) := by field_simp; ring
      _ ≤ _ := by
          have : 0 ≤ (s : ℝ) ^ 2 * (1 / (s * d.l) * rowEh d Z') := by positivity
          linarith
  calc _ ≤ 1000000 * (s : ℝ) ^ 2 * rowE1 d Z' + 1000000 * (s : ℝ) ^ 2 * (1 / d.l * rowE2 d Z') +
        1000000 * (s : ℝ) ^ 2 * (1 / s * rowEm d Z') +
        1000000 * (s : ℝ) ^ 2 * (1 / (s * d.l) * rowEh d Z') :=
        add_le_add (add_le_add (add_le_add q1 q2) q3) q4
    _ = _ := by ring

end SquareTJ.CrudeGrad
