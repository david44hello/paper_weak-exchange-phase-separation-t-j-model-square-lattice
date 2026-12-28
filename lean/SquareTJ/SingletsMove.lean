-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.SingletsInside
import Mathlib

/-!
# Lemma 4.3 (`h:lem:move`): Moving a flipped spin inside a cell

Defines the cell-label graph with vertices `(z, B̃)` (`z ∈ D`, `B̃ ⊆ D`; the condition
`z ∉ B̃` is not part of the definition), whose edges are
nearest-neighbor hops of the hole `z` inside `D` transporting flipped spins via `Equiv.swap z z'`.
Proves **Lemma 4.3 (`h:lem:move`)** for rectangular cells with sides between `l` and `2 l`,
`l ≥ 3`, without further hypotheses: for any `B' ⊆ D` and distinct `x, s, s' ∈ D \ B'`, there is a
path from `(x, B' ∪ {s})` to `(x, B' ∪ {s'})` of length `≤ C l` staying within distance `C` of
`[x, s'] ∪ [s', s]`, keeping every site of `B'` within distance `C` of `B̃ ∪ {z}`, such that for
given `x, s, s'` any directed edge occurs in the paths of at most `C` sets `B'`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.SingletsMove

open SquareTJ.SingletsInside Classical
open scoped BigOperators

/-- A vertex of the cell-label graph of `[III, Section 8.1]`: hole position `z ∈ D` and set of
flipped spins `B̃ ⊆ D`. The condition `z ∉ B̃` is not part of the type. -/
abbrev LabelVertex (L₁ L₂ : ℕ) : Type := CellPt L₁ L₂ × Finset (CellPt L₁ L₂)

/-- Transport of a set of flipped sites when the hole hops from `z` to `z'`: the spin at `z'`
moves to `z`. -/
def hopFlipSet {L₁ L₂ : ℕ} (z z' : CellPt L₁ L₂) (B : Finset (CellPt L₁ L₂)) :
    Finset (CellPt L₁ L₂) :=
  B.map (Equiv.swap z z').toEmbedding

/-- A directed hop edge in the cell-label graph inside `D`. -/
def LabelEdge {L₁ L₂ : ℕ} (v w : LabelVertex L₁ L₂) : Prop :=
  CellAdj v.1 w.1 ∧ w.2 = hopFlipSet v.1 w.1 v.2

/-- A valid path of vertices in the cell-label graph starting at `v₀` and ending at `v_end`. -/
def IsLabelPath {L₁ L₂ : ℕ} :
    LabelVertex L₁ L₂ → LabelVertex L₁ L₂ → List (LabelVertex L₁ L₂) → Prop
  | v, w, [] => v = w
  | v, w, [u] => v = u ∧ u = w
  | v, w, u₁ :: u₂ :: rest => v = u₁ ∧ LabelEdge u₁ u₂ ∧ IsLabelPath u₂ w (u₂ :: rest)

/-- Directed edges traversed along a vertex path `v₀ :: v₁ :: ...`. -/
def pathEdges {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: pathEdges (b :: rest)

/-- `ℓ_∞` lattice distance on `CellPt L₁ L₂`. -/
def cellDist {L₁ L₂ : ℕ} (x y : CellPt L₁ L₂) : ℕ :=
  max (Int.natAbs ((x.1.val : ℤ) - (y.1.val : ℤ)))
      (Int.natAbs ((x.2.val : ℤ) - (y.2.val : ℤ)))

/-- Distance of a lattice point `z` to the continuous line segment `[a, b]` in `ℝ²`
(squared or `ℓ_∞`: `∃ t ∈ [0, 1], max |z₁ - ((1-t)a₁ + t b₁)| |z₂ - ((1-t)a₂ + t b₂)| ≤ r`). -/
def NearSeg {L₁ L₂ : ℕ} (r : ℝ) (a b z : CellPt L₁ L₂) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    |(z.1.val : ℝ) - ((1 - t) * (a.1.val : ℝ) + t * (b.1.val : ℝ))| ≤ r ∧
    |(z.2.val : ℝ) - ((1 - t) * (a.2.val : ℝ) + t * (b.2.val : ℝ))| ≤ r

/-! ### Basic geometry on `CellPt L₁ L₂` -/

private def l1Dist {L₁ L₂ : ℕ} (x y : CellPt L₁ L₂) : ℕ :=
  Int.natAbs ((x.1.val : ℤ) - (y.1.val : ℤ)) + Int.natAbs ((x.2.val : ℤ) - (y.2.val : ℤ))

private lemma cellAdj_symm {L₁ L₂ : ℕ} {x y : CellPt L₁ L₂} (h : CellAdj x y) : CellAdj y x := by
  unfold CellAdj at h ⊢
  rcases h with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨Or.inr h1, h2.symm⟩
  · exact Or.inl ⟨Or.inl h1, h2.symm⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

private lemma cellAdj_ne {L₁ L₂ : ℕ} {x y : CellPt L₁ L₂} (h : CellAdj x y) : x ≠ y := by
  intro heq
  subst heq
  unfold CellAdj at h
  omega

private lemma cellDist_self {L₁ L₂ : ℕ} (x : CellPt L₁ L₂) : cellDist x x = 0 := by
  unfold cellDist
  simp

private lemma cellDist_comm {L₁ L₂ : ℕ} (x y : CellPt L₁ L₂) : cellDist x y = cellDist y x := by
  unfold cellDist
  omega

private lemma cellDist_triangle {L₁ L₂ : ℕ} (x y z : CellPt L₁ L₂) :
    cellDist x z ≤ cellDist x y + cellDist y z := by
  unfold cellDist
  omega

private lemma cellDist_of_adj {L₁ L₂ : ℕ} {x y : CellPt L₁ L₂} (h : CellAdj x y) :
    cellDist x y = 1 := by
  unfold CellAdj at h
  unfold cellDist
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h2' : x.2.val = y.2.val := congrArg Fin.val h2
    omega
  · have h1' : x.1.val = y.1.val := congrArg Fin.val h1
    omega

private lemma cellDist_le_one_of_adj {L₁ L₂ : ℕ} {x y : CellPt L₁ L₂} (h : CellAdj x y) :
    cellDist x y ≤ 1 := by
  rw [cellDist_of_adj h]

private lemma l1Dist_of_adj {L₁ L₂ : ℕ} {x y : CellPt L₁ L₂} (h : CellAdj x y) :
    l1Dist x y = 1 := by
  unfold CellAdj at h
  unfold l1Dist
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h2' : x.2.val = y.2.val := congrArg Fin.val h2
    omega
  · have h1' : x.1.val = y.1.val := congrArg Fin.val h1
    omega

private lemma l1Dist_le_add_dims {L₁ L₂ : ℕ} (x y : CellPt L₁ L₂) :
    l1Dist x y ≤ L₁ + L₂ := by
  have hx1 := x.1.isLt
  have hy1 := y.1.isLt
  have hx2 := x.2.isLt
  have hy2 := y.2.isLt
  unfold l1Dist
  omega

private lemma abs_nat_sub_le {a b d : ℕ} (h : Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ d) :
    |(a : ℝ) - (b : ℝ)| ≤ (d : ℝ) := by
  have h1 : -(d : ℤ) ≤ (a : ℤ) - (b : ℤ) := by omega
  have h2 : (a : ℤ) - (b : ℤ) ≤ (d : ℤ) := by omega
  rw [abs_le]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma abs_fst_sub_le_cellDist {L₁ L₂ : ℕ} (u v : CellPt L₁ L₂) :
    |(u.1.val : ℝ) - (v.1.val : ℝ)| ≤ (cellDist u v : ℝ) :=
  abs_nat_sub_le (le_max_left _ _)

private lemma abs_snd_sub_le_cellDist {L₁ L₂ : ℕ} (u v : CellPt L₁ L₂) :
    |(u.2.val : ℝ) - (v.2.val : ℝ)| ≤ (cellDist u v : ℝ) :=
  abs_nat_sub_le (le_max_right _ _)

private lemma nearSeg_mono {L₁ L₂ : ℕ} {r₁ r₂ : ℝ} {a b z : CellPt L₁ L₂}
    (hr : r₁ ≤ r₂) (h : NearSeg r₁ a b z) : NearSeg r₂ a b z := by
  rcases h with ⟨t, ht0, ht1, h1, h2⟩
  exact ⟨t, ht0, ht1, h1.trans hr, h2.trans hr⟩

private lemma nearSeg_symm {L₁ L₂ : ℕ} {r : ℝ} {a b z : CellPt L₁ L₂}
    (h : NearSeg r a b z) : NearSeg r b a z := by
  rcases h with ⟨t, ht0, ht1, h1, h2⟩
  refine ⟨1 - t, by linarith, by linarith, ?_, ?_⟩
  · convert h1 using 2; ring
  · convert h2 using 2; ring

private lemma nearSeg_of_cellDist {L₁ L₂ : ℕ} {r : ℝ} {d : ℕ} {a b z w : CellPt L₁ L₂}
    (h : NearSeg r a b z) (hd : cellDist w z ≤ d) : NearSeg (r + (d : ℝ)) a b w := by
  rcases h with ⟨t, ht0, ht1, h1, h2⟩
  have hdR : (cellDist w z : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  refine ⟨t, ht0, ht1, ?_, ?_⟩
  · have hw1 := (abs_fst_sub_le_cellDist w z).trans hdR
    have heq : (w.1.val : ℝ) - ((1 - t) * (a.1.val : ℝ) + t * (b.1.val : ℝ)) =
        ((w.1.val : ℝ) - (z.1.val : ℝ)) +
        ((z.1.val : ℝ) - ((1 - t) * (a.1.val : ℝ) + t * (b.1.val : ℝ))) := by ring
    rw [heq]
    linarith [abs_add_le ((w.1.val : ℝ) - (z.1.val : ℝ))
      ((z.1.val : ℝ) - ((1 - t) * (a.1.val : ℝ) + t * (b.1.val : ℝ)))]
  · have hw2 := (abs_snd_sub_le_cellDist w z).trans hdR
    have heq : (w.2.val : ℝ) - ((1 - t) * (a.2.val : ℝ) + t * (b.2.val : ℝ)) =
        ((w.2.val : ℝ) - (z.2.val : ℝ)) +
        ((z.2.val : ℝ) - ((1 - t) * (a.2.val : ℝ) + t * (b.2.val : ℝ))) := by ring
    rw [heq]
    linarith [abs_add_le ((w.2.val : ℝ) - (z.2.val : ℝ))
      ((z.2.val : ℝ) - ((1 - t) * (a.2.val : ℝ) + t * (b.2.val : ℝ)))]

private lemma nearSeg_shift_ends {L₁ L₂ : ℕ} {r : ℝ} {d₁ d₂ : ℕ}
    {a a' b b' z : CellPt L₁ L₂}
    (h : NearSeg r a' b' z) (h1 : cellDist a' a ≤ d₁) (h2 : cellDist b' b ≤ d₂) :
    NearSeg (r + max (d₁ : ℝ) (d₂ : ℝ)) a b z := by
  rcases h with ⟨t, ht0, ht1, hz1, hz2⟩
  have ha1 : |(a'.1.val : ℝ) - (a.1.val : ℝ)| ≤ (d₁ : ℝ) :=
    (abs_fst_sub_le_cellDist a' a).trans (by exact_mod_cast h1)
  have hb1 : |(b'.1.val : ℝ) - (b.1.val : ℝ)| ≤ (d₂ : ℝ) :=
    (abs_fst_sub_le_cellDist b' b).trans (by exact_mod_cast h2)
  have ha2 : |(a'.2.val : ℝ) - (a.2.val : ℝ)| ≤ (d₁ : ℝ) :=
    (abs_snd_sub_le_cellDist a' a).trans (by exact_mod_cast h1)
  have hb2 : |(b'.2.val : ℝ) - (b.2.val : ℝ)| ≤ (d₂ : ℝ) :=
    (abs_snd_sub_le_cellDist b' b).trans (by exact_mod_cast h2)
  have h1mt : 0 ≤ 1 - t := by linarith
  refine ⟨t, ht0, ht1, ?_, ?_⟩
  · have heq : (z.1.val : ℝ) - ((1 - t) * (a.1.val : ℝ) + t * (b.1.val : ℝ)) =
        ((z.1.val : ℝ) - ((1 - t) * (a'.1.val : ℝ) + t * (b'.1.val : ℝ))) +
        ((1 - t) * ((a'.1.val : ℝ) - (a.1.val : ℝ)) +
         t * ((b'.1.val : ℝ) - (b.1.val : ℝ))) := by ring
    rw [heq]
    have htri1 := abs_add_le
      ((z.1.val : ℝ) - ((1 - t) * (a'.1.val : ℝ) + t * (b'.1.val : ℝ)))
      ((1 - t) * ((a'.1.val : ℝ) - (a.1.val : ℝ)) + t * ((b'.1.val : ℝ) - (b.1.val : ℝ)))
    have htri2 := abs_add_le
      ((1 - t) * ((a'.1.val : ℝ) - (a.1.val : ℝ)))
      (t * ((b'.1.val : ℝ) - (b.1.val : ℝ)))
    rw [abs_mul, abs_mul, abs_of_nonneg h1mt, abs_of_nonneg ht0] at htri2
    have hle1 : (1 - t) * |(a'.1.val : ℝ) - (a.1.val : ℝ)| ≤
        (1 - t) * max (d₁ : ℝ) (d₂ : ℝ) :=
      mul_le_mul_of_nonneg_left (ha1.trans (le_max_left _ _)) h1mt
    have hle2 : t * |(b'.1.val : ℝ) - (b.1.val : ℝ)| ≤ t * max (d₁ : ℝ) (d₂ : ℝ) :=
      mul_le_mul_of_nonneg_left (hb1.trans (le_max_right _ _)) ht0
    linarith
  · have heq : (z.2.val : ℝ) - ((1 - t) * (a.2.val : ℝ) + t * (b.2.val : ℝ)) =
        ((z.2.val : ℝ) - ((1 - t) * (a'.2.val : ℝ) + t * (b'.2.val : ℝ))) +
        ((1 - t) * ((a'.2.val : ℝ) - (a.2.val : ℝ)) +
         t * ((b'.2.val : ℝ) - (b.2.val : ℝ))) := by ring
    rw [heq]
    have htri1 := abs_add_le
      ((z.2.val : ℝ) - ((1 - t) * (a'.2.val : ℝ) + t * (b'.2.val : ℝ)))
      ((1 - t) * ((a'.2.val : ℝ) - (a.2.val : ℝ)) + t * ((b'.2.val : ℝ) - (b.2.val : ℝ)))
    have htri2 := abs_add_le
      ((1 - t) * ((a'.2.val : ℝ) - (a.2.val : ℝ)))
      (t * ((b'.2.val : ℝ) - (b.2.val : ℝ)))
    rw [abs_mul, abs_mul, abs_of_nonneg h1mt, abs_of_nonneg ht0] at htri2
    have hle1 : (1 - t) * |(a'.2.val : ℝ) - (a.2.val : ℝ)| ≤
        (1 - t) * max (d₁ : ℝ) (d₂ : ℝ) :=
      mul_le_mul_of_nonneg_left (ha2.trans (le_max_left _ _)) h1mt
    have hle2 : t * |(b'.2.val : ℝ) - (b.2.val : ℝ)| ≤ t * max (d₁ : ℝ) (d₂ : ℝ) :=
      mul_le_mul_of_nonneg_left (hb2.trans (le_max_right _ _)) ht0
    linarith

private lemma card_cellBall_le {L₁ L₂ : ℕ} (z : CellPt L₁ L₂) (R : ℕ) :
    ((Finset.univ : Finset (CellPt L₁ L₂)).filter (fun p => cellDist z p ≤ R)).card ≤
      (2 * R + 1) * (2 * R + 1) := by
  let S := (Finset.univ : Finset (CellPt L₁ L₂)).filter (fun p => cellDist z p ≤ R)
  let T : Finset (ℕ × ℕ) := Finset.range (2 * R + 1) ×ˢ Finset.range (2 * R + 1)
  have hcard : T.card = (2 * R + 1) * (2 * R + 1) := by
    simp [T, Finset.card_product, Finset.card_range]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn
    (fun p : CellPt L₁ L₂ => (p.1.val + R - z.1.val, p.2.val + R - z.2.val)) ?_ ?_
  · intro p hp
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [T, Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    unfold cellDist at hp
    omega
  · intro p hp q hq heq
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    simp only [Prod.mk.injEq] at heq
    unfold cellDist at hp hq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-! ### Hole walks, permutations, reversal, and label-path tracing -/

private def endOfWalk {α : Type*} : α → List α → α
  | x, [] => x
  | _, y :: l => endOfWalk y l

private def revWalk {α : Type*} : α → List α → List α
  | _, [] => []
  | x, y :: l => revWalk y l ++ [x]

private def IsCellWalk {L₁ L₂ : ℕ} : CellPt L₁ L₂ → List (CellPt L₁ L₂) → Prop
  | _, [] => True
  | x, y :: l => CellAdj x y ∧ IsCellWalk y l

private def permOfWalk {α : Type*} [DecidableEq α] : α → List α → Equiv.Perm α
  | _, [] => 1
  | x, y :: l => permOfWalk y l * Equiv.swap x y

private def traceWalk {L₁ L₂ : ℕ} :
    CellPt L₁ L₂ → Finset (CellPt L₁ L₂) → List (CellPt L₁ L₂) → List (LabelVertex L₁ L₂)
  | x, B, [] => [(x, B)]
  | x, B, y :: l => (x, B) :: traceWalk y (hopFlipSet x y B) l

private def visitCount {α : Type*} [DecidableEq α] (u : α) : List α → ℕ
  | [] => 0
  | a :: l => (if a = u then 1 else 0) + visitCount u l

private lemma visitCount_append {α : Type*} [DecidableEq α] (u : α) (l₁ l₂ : List α) :
    visitCount u (l₁ ++ l₂) = visitCount u l₁ + visitCount u l₂ := by
  induction l₁ with
  | nil => simp [visitCount]
  | cons a l₁ ih => simp [visitCount, ih, add_assoc]

private lemma visitCount_reverse {α : Type*} [DecidableEq α] (u : α) (l : List α) :
    visitCount u l.reverse = visitCount u l := by
  induction l with
  | nil => simp [visitCount]
  | cons a l ih =>
    simp [List.reverse_cons, visitCount_append, visitCount, ih, add_comm]

private lemma visitCount_le_length {α : Type*} [DecidableEq α] (u : α) (l : List α) :
    visitCount u l ≤ l.length := by
  induction l with
  | nil => simp [visitCount]
  | cons a l ih =>
    simp only [visitCount, List.length_cons]
    split_ifs <;> omega

private lemma visitCount_eq_zero_of_notMem {α : Type*} [DecidableEq α] {u : α} {l : List α}
    (h : u ∉ l) : visitCount u l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [visitCount, if_neg (Ne.symm h.1), zero_add]
    exact ih h.2

private lemma visitCount_le_one_of_nodup {α : Type*} [DecidableEq α] {u : α} {l : List α}
    (h : l.Nodup) : visitCount u l ≤ 1 := by
  induction l with
  | nil => simp [visitCount]
  | cons a l ih =>
    rw [List.nodup_cons] at h
    simp only [visitCount]
    by_cases ha : a = u
    · subst ha
      rw [if_pos rfl, visitCount_eq_zero_of_notMem h.1]
    · rw [if_neg ha, zero_add]
      exact ih h.2

private lemma endOfWalk_append {α : Type*} (x : α) (l₁ l₂ : List α) :
    endOfWalk x (l₁ ++ l₂) = endOfWalk (endOfWalk x l₁) l₂ := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons y l₁ ih => exact ih y

private lemma endOfWalk_revWalk {α : Type*} (x : α) (l : List α) :
    endOfWalk (endOfWalk x l) (revWalk x l) = x := by
  cases l with
  | nil => rfl
  | cons y l =>
    simp only [endOfWalk, revWalk, endOfWalk_append]

private lemma length_revWalk {α : Type*} (x : α) (l : List α) :
    (revWalk x l).length = l.length := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    simp [revWalk, ih]

private lemma endOfWalk_mem {α : Type*} (x : α) (l : List α) :
    endOfWalk x l ∈ x :: l := by
  induction l generalizing x with
  | nil => simp [endOfWalk]
  | cons y l ih => exact List.mem_cons_of_mem x (ih y)

private lemma cons_revWalk_eq_reverse {α : Type*} (x : α) (l : List α) :
    endOfWalk x l :: revWalk x l = (x :: l).reverse := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    simp only [endOfWalk, revWalk]
    rw [← List.cons_append, ih y]
    exact (List.reverse_cons).symm

private lemma mem_of_mem_revWalk {α : Type*} {x z : α} {l : List α}
    (h : z ∈ revWalk x l) : z ∈ x :: l := by
  have h1 : z ∈ endOfWalk x l :: revWalk x l := List.mem_cons_of_mem _ h
  rw [cons_revWalk_eq_reverse, List.mem_reverse] at h1
  exact h1

private lemma revWalk_append {α : Type*} (x : α) (l₁ l₂ : List α) :
    revWalk x (l₁ ++ l₂) = revWalk (endOfWalk x l₁) l₂ ++ revWalk x l₁ := by
  induction l₁ generalizing x with
  | nil => simp [revWalk, endOfWalk]
  | cons y l₁ ih =>
    simp only [List.cons_append, revWalk, endOfWalk, ih y, List.append_assoc]

private lemma isCellWalk_append {L₁ L₂ : ℕ} {x : CellPt L₁ L₂} {l₁ l₂ : List (CellPt L₁ L₂)} :
    IsCellWalk x (l₁ ++ l₂) ↔ IsCellWalk x l₁ ∧ IsCellWalk (endOfWalk x l₁) l₂ := by
  induction l₁ generalizing x with
  | nil => simp [IsCellWalk, endOfWalk]
  | cons y l₁ ih =>
    simp only [List.cons_append, IsCellWalk, endOfWalk, ih, and_assoc]

private lemma isCellWalk_revWalk {L₁ L₂ : ℕ} {x : CellPt L₁ L₂} {l : List (CellPt L₁ L₂)}
    (h : IsCellWalk x l) : IsCellWalk (endOfWalk x l) (revWalk x l) := by
  induction l generalizing x with
  | nil => trivial
  | cons y l ih =>
    simp only [endOfWalk, revWalk, isCellWalk_append]
    refine ⟨ih h.2, ?_⟩
    rw [endOfWalk_revWalk]
    exact ⟨cellAdj_symm h.1, trivial⟩

private lemma isCellWalk_take {L₁ L₂ : ℕ} {x : CellPt L₁ L₂} {l : List (CellPt L₁ L₂)}
    (h : IsCellWalk x l) (k : ℕ) : IsCellWalk x (l.take k) := by
  induction l generalizing x k with
  | nil => simp [IsCellWalk]
  | cons y l ih =>
    cases k with
    | zero => trivial
    | succ k => exact ⟨h.1, ih h.2 k⟩

private lemma perm_swap_inv {α : Type*} [DecidableEq α] (a b : α) :
    (Equiv.swap a b)⁻¹ = Equiv.swap a b := by
  apply inv_eq_of_mul_eq_one_right
  ext z
  simp [Equiv.Perm.mul_apply]

private lemma permOfWalk_append {α : Type*} [DecidableEq α] (x : α) (l₁ l₂ : List α) :
    permOfWalk x (l₁ ++ l₂) = permOfWalk (endOfWalk x l₁) l₂ * permOfWalk x l₁ := by
  induction l₁ generalizing x with
  | nil => simp [permOfWalk, endOfWalk]
  | cons y l₁ ih =>
    simp only [List.cons_append, permOfWalk, endOfWalk, ih y, mul_assoc]

private lemma permOfWalk_revWalk {α : Type*} [DecidableEq α] (x : α) (l : List α) :
    permOfWalk (endOfWalk x l) (revWalk x l) = (permOfWalk x l)⁻¹ := by
  induction l generalizing x with
  | nil => simp [permOfWalk, revWalk]
  | cons y l ih =>
    simp only [endOfWalk, revWalk, permOfWalk_append, permOfWalk, mul_inv_rev]
    rw [endOfWalk_revWalk, ih y]
    simp only [permOfWalk, one_mul, perm_swap_inv, Equiv.swap_comm]

private lemma permOfWalk_start {α : Type*} [DecidableEq α] (x : α) (l : List α) :
    permOfWalk x l x = endOfWalk x l := by
  induction l generalizing x with
  | nil => simp [permOfWalk, endOfWalk]
  | cons y l ih =>
    simp only [permOfWalk, Equiv.Perm.mul_apply, Equiv.swap_apply_left, endOfWalk]
    exact ih y

private lemma permOfWalk_apply_of_notMem {α : Type*} [DecidableEq α] {x z : α} {l : List α}
    (h : z ∉ x :: l) : permOfWalk x l z = z := by
  induction l generalizing x with
  | nil => simp [permOfWalk]
  | cons y l ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [permOfWalk, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne h.1 h.2.1]
    exact ih (by simp [h.2.1, h.2.2])

private lemma permOfWalk_mem {α : Type*} [DecidableEq α] {x z : α} {l : List α}
    (h : z ∈ x :: l) : permOfWalk x l z ∈ x :: l := by
  induction l generalizing x z with
  | nil => simpa [permOfWalk] using h
  | cons y l ih =>
    simp only [permOfWalk, Equiv.Perm.mul_apply]
    by_cases hzx : z = x
    · rw [hzx, Equiv.swap_apply_left]
      exact List.mem_cons_of_mem x (ih (List.mem_cons_self))
    · by_cases hzy : z = y
      · rw [hzy, Equiv.swap_apply_right]
        by_cases hx : x ∈ y :: l
        · exact List.mem_cons_of_mem x (ih hx)
        · rw [permOfWalk_apply_of_notMem hx]
          exact List.mem_cons_self
      · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
        have hz' : z ∈ y :: l := by
          rcases List.mem_cons.1 h with rfl | h'
          · exact absurd rfl hzx
          · exact h'
        exact List.mem_cons_of_mem x (ih hz')

private lemma permOfWalk_take_revWalk {α : Type*} [DecidableEq α] (x : α) (l : List α)
    {k : ℕ} (hk : k ≤ l.length) :
    permOfWalk (endOfWalk x l) ((revWalk x l).take k) =
      permOfWalk x (l.take (l.length - k)) * (permOfWalk x l)⁻¹ := by
  set r := l.length - k
  have hsplit : l.take r ++ l.drop r = l := List.take_append_drop r l
  have hlen : (l.drop r).length = k := by
    rw [List.length_drop]
    omega
  have hrev : (revWalk x l).take k = revWalk (endOfWalk x (l.take r)) (l.drop r) := by
    conv_lhs => rw [← hsplit]
    rw [revWalk_append, List.take_append, length_revWalk, hlen, Nat.sub_self, List.take_zero,
      List.append_nil, List.take_of_length_le (by rw [length_revWalk, hlen])]
  have hend : endOfWalk x l = endOfWalk (endOfWalk x (l.take r)) (l.drop r) := by
    conv_lhs => rw [← hsplit]
    exact endOfWalk_append x (l.take r) (l.drop r)
  rw [hrev, hend, permOfWalk_revWalk]
  have hperm : permOfWalk x l =
      permOfWalk (endOfWalk x (l.take r)) (l.drop r) * permOfWalk x (l.take r) := by
    conv_lhs => rw [← hsplit]
    exact permOfWalk_append x (l.take r) (l.drop r)
  rw [hperm, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

private lemma nodup_take {α : Type*} {l : List α} (h : l.Nodup) (k : ℕ) :
    (l.take k).Nodup := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.nodup_cons] at h
      rw [List.take_succ_cons, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_of_mem_take hm), ih h.2 k⟩

private lemma cellDist_permOfWalk_nodup {L₁ L₂ : ℕ} {x : CellPt L₁ L₂} {l : List (CellPt L₁ L₂)}
    (hw : IsCellWalk x l) (hnd : (x :: l).Nodup) {z : CellPt L₁ L₂} (hz : z ≠ x) :
    cellDist z (permOfWalk x l z) ≤ 1 := by
  induction l generalizing x with
  | nil => simp [permOfWalk, cellDist_self]
  | cons y rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [permOfWalk, Equiv.Perm.mul_apply]
    by_cases hzy : z = y
    · subst hzy
      rw [Equiv.swap_apply_right, permOfWalk_apply_of_notMem hnd.1]
      exact cellDist_le_one_of_adj (cellAdj_symm hw.1)
    · rw [Equiv.swap_apply_of_ne_of_ne hz hzy]
      exact ih hw.2 hnd.2 hzy

private lemma cellDist_permOfWalk_ball {L₁ L₂ : ℕ} {h c : CellPt L₁ L₂}
    {w : List (CellPt L₁ L₂)} {R : ℕ} (hball : ∀ u ∈ h :: w, cellDist u c ≤ R)
    (z : CellPt L₁ L₂) : cellDist z (permOfWalk h w z) ≤ 2 * R := by
  by_cases hz : z ∈ h :: w
  · have h1 := hball z hz
    have h2 := hball (permOfWalk h w z) (permOfWalk_mem hz)
    have htri := cellDist_triangle z c (permOfWalk h w z)
    rw [cellDist_comm c (permOfWalk h w z)] at htri
    omega
  · rw [permOfWalk_apply_of_notMem hz, cellDist_self]
    omega

/-! ### Finset transport and `traceWalk` -/

private lemma finset_map_perm_comp {α : Type*} [DecidableEq α]
    (B : Finset α) (σ τ : Equiv.Perm α) :
    (B.map τ.toEmbedding).map σ.toEmbedding = B.map (σ * τ).toEmbedding := by
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩; exact ⟨τ b, ⟨b, hb, rfl⟩, rfl⟩

private lemma finset_map_perm_one {α : Type*} (B : Finset α) :
    B.map (1 : Equiv.Perm α).toEmbedding = B := by
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.one_apply, exists_eq_right]

private lemma traceWalk_eq_cons {L₁ L₂ : ℕ} (x : CellPt L₁ L₂) (B : Finset (CellPt L₁ L₂))
    (l : List (CellPt L₁ L₂)) : ∃ tail, traceWalk x B l = (x, B) :: tail := by
  cases l with
  | nil => exact ⟨[], rfl⟩
  | cons y rest => exact ⟨traceWalk y (hopFlipSet x y B) rest, rfl⟩

private lemma isLabelPath_traceWalk {L₁ L₂ : ℕ} {x : CellPt L₁ L₂} {B : Finset (CellPt L₁ L₂)}
    {l : List (CellPt L₁ L₂)} (h : IsCellWalk x l) :
    IsLabelPath (x, B) (endOfWalk x l, B.map (permOfWalk x l).toEmbedding) (traceWalk x B l) := by
  induction l generalizing x B with
  | nil =>
    simp [traceWalk, IsLabelPath, endOfWalk, permOfWalk, finset_map_perm_one]
  | cons y rest ih =>
    obtain ⟨tail, htail⟩ := traceWalk_eq_cons y (hopFlipSet x y B) rest
    change IsLabelPath (x, B)
      (endOfWalk y rest, B.map (permOfWalk y rest * Equiv.swap x y).toEmbedding)
      ((x, B) :: traceWalk y (hopFlipSet x y B) rest)
    rw [htail]
    refine ⟨rfl, ⟨h.1, rfl⟩, ?_⟩
    rw [← htail]
    have hih := ih (x := y) (B := hopFlipSet x y B) h.2
    unfold hopFlipSet at hih
    rwa [finset_map_perm_comp] at hih

private lemma length_pathEdges_traceWalk {L₁ L₂ : ℕ} (x : CellPt L₁ L₂)
    (B : Finset (CellPt L₁ L₂)) (l : List (CellPt L₁ L₂)) :
    (pathEdges (traceWalk x B l)).length = l.length := by
  induction l generalizing x B with
  | nil => rfl
  | cons y rest ih =>
    obtain ⟨tail, htail⟩ := traceWalk_eq_cons y (hopFlipSet x y B) rest
    change (pathEdges ((x, B) :: traceWalk y (hopFlipSet x y B) rest)).length = rest.length + 1
    rw [htail]
    simp only [pathEdges, List.length_cons]
    rw [← htail, ih]

private lemma mem_traceWalk_iff {L₁ L₂ : ℕ} {x : CellPt L₁ L₂} {B : Finset (CellPt L₁ L₂)}
    {l : List (CellPt L₁ L₂)} {v : LabelVertex L₁ L₂} (hv : v ∈ traceWalk x B l) :
    ∃ k ≤ l.length,
      v.1 = endOfWalk x (l.take k) ∧
      v.2 = B.map (permOfWalk x (l.take k)).toEmbedding := by
  induction l generalizing x B with
  | nil =>
    simp only [traceWalk, List.mem_singleton] at hv
    refine ⟨0, le_rfl, ?_, ?_⟩
    · simp [hv, endOfWalk]
    · simp [hv, permOfWalk, finset_map_perm_one]
  | cons y rest ih =>
    simp only [traceWalk, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact ⟨0, Nat.zero_le _, rfl, by simp [permOfWalk, finset_map_perm_one]⟩
    · obtain ⟨k, hk, h1, h2⟩ := ih hv'
      refine ⟨k + 1, Nat.succ_le_succ hk, ?_, ?_⟩
      · simpa [List.take_succ_cons, endOfWalk] using h1
      · simp only [List.take_succ_cons, permOfWalk]
        rw [h2, hopFlipSet, finset_map_perm_comp]

private lemma mem_pathEdges_traceWalk {L₁ L₂ : ℕ} {x : CellPt L₁ L₂} {B : Finset (CellPt L₁ L₂)}
    {l : List (CellPt L₁ L₂)} {e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂}
    (he : e ∈ pathEdges (traceWalk x B l)) :
    ∃ k < l.length,
      e.1.1 = endOfWalk x (l.take k) ∧
      e.1.2 = B.map (permOfWalk x (l.take k)).toEmbedding := by
  induction l generalizing x B with
  | nil => simp [traceWalk, pathEdges] at he
  | cons y rest ih =>
    obtain ⟨tail, htail⟩ := traceWalk_eq_cons y (hopFlipSet x y B) rest
    change e ∈ pathEdges ((x, B) :: traceWalk y (hopFlipSet x y B) rest) at he
    rw [htail, pathEdges, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨0, Nat.zero_lt_succ _, rfl, by simp [permOfWalk, finset_map_perm_one]⟩
    · rw [← htail] at he'
      obtain ⟨k, hk, h1, h2⟩ := ih he'
      refine ⟨k + 1, Nat.succ_lt_succ hk, ?_, ?_⟩
      · simpa [List.take_succ_cons, endOfWalk] using h1
      · simp only [List.take_succ_cons, permOfWalk]
        rw [h2, hopFlipSet, finset_map_perm_comp]

private lemma card_filter_endOfWalk_take_le {α : Type*} [DecidableEq α] (x u : α) (l : List α) :
    ((Finset.univ : Finset (Fin l.length)).filter (fun k => endOfWalk x (l.take k.val) = u)).card ≤
      visitCount u (x :: l) := by
  induction l generalizing x with
  | nil => simp [visitCount]
  | cons y rest ih =>
    rw [Finset.card_filter]
    change (∑ k : Fin (rest.length + 1), if endOfWalk x ((y :: rest).take k.val) = u then 1 else 0) ≤
      visitCount u (x :: y :: rest)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.take_zero, endOfWalk, Fin.val_succ, List.take_succ_cons]
    have hih := ih y
    rw [Finset.card_filter] at hih
    change _ ≤ (if x = u then 1 else 0) + visitCount u (y :: rest)
    exact Nat.add_le_add_left hih _

private lemma card_filter_pathEdges_traceWalk_le {L₁ L₂ : ℕ}
    (x s : CellPt L₁ L₂) (W : List (CellPt L₁ L₂))
    (e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂) :
    ((Finset.univ : Finset (Finset (CellPt L₁ L₂))).filter fun B' =>
      s ∉ B' ∧ e ∈ pathEdges (traceWalk x (insert s B') W)).card ≤
      visitCount e.1.1 (x :: W) := by
  let S := (Finset.univ : Finset (Fin W.length)).filter
    (fun k => endOfWalk x (W.take k.val) = e.1.1)
  let g : Fin W.length → Finset (CellPt L₁ L₂) :=
    fun k => (e.1.2.map (permOfWalk x (W.take k.val))⁻¹.toEmbedding).erase s
  have hsub : ((Finset.univ : Finset (Finset (CellPt L₁ L₂))).filter fun B' =>
      s ∉ B' ∧ e ∈ pathEdges (traceWalk x (insert s B') W)) ⊆ S.image g := by
    intro B' hB'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB'
    obtain ⟨hsB', he⟩ := hB'
    obtain ⟨k, hk, h1, h2⟩ := mem_pathEdges_traceWalk he
    refine Finset.mem_image.2 ⟨⟨k, hk⟩, ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h1.symm
    · dsimp only [g]
      rw [h2, finset_map_perm_comp, inv_mul_cancel, finset_map_perm_one]
      exact Finset.erase_insert hsB'
  calc _ ≤ (S.image g).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ ≤ visitCount e.1.1 (x :: W) := card_filter_endOfWalk_take_le x e.1.1 W

/-! ### Bresenham / staircase segment walk -/

private def segPt {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) (i j : ℕ)
    (hi : i ≤ Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)))
    (hj : j ≤ Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ))) : CellPt L₁ L₂ :=
  (if _ : a.1.val ≤ b.1.val then
      ⟨a.1.val + i, by have := b.1.isLt; omega⟩
    else
      ⟨a.1.val - i, by have := a.1.isLt; omega⟩,
   if _ : a.2.val ≤ b.2.val then
      ⟨a.2.val + j, by have := b.2.isLt; omega⟩
    else
      ⟨a.2.val - j, by have := a.2.isLt; omega⟩)

private lemma segPt_zero {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) :
    segPt a b 0 0 (Nat.zero_le _) (Nat.zero_le _) = a := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp [segPt]

private lemma segPt_end {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) :
    segPt a b (Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)))
      (Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ))) le_rfl le_rfl = b := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> (simp only [segPt]; split_ifs <;> (dsimp only; omega))

private lemma segPt_l1Dist {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) (i j : ℕ)
    (hi : i ≤ Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)))
    (hj : j ≤ Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ))) :
    l1Dist a (segPt a b i j hi hj) = i + j := by
  unfold l1Dist segPt
  dsimp only
  split_ifs <;> (dsimp only; omega)

private lemma segPt_adj_fst {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) (i j : ℕ)
    (hi : i + 1 ≤ Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)))
    (hj : j ≤ Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ))) :
    CellAdj (segPt a b i j (by omega) hj) (segPt a b (i + 1) j hi hj) := by
  left
  refine ⟨?_, rfl⟩
  simp only [segPt]
  split_ifs <;> (dsimp only; omega)

private lemma segPt_adj_snd {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) (i j : ℕ)
    (hi : i ≤ Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)))
    (hj : j + 1 ≤ Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ))) :
    CellAdj (segPt a b i j hi (by omega)) (segPt a b i (j + 1) hi hj) := by
  right
  refine ⟨rfl, ?_⟩
  simp only [segPt]
  split_ifs <;> (dsimp only; omega)

private lemma nearSeg_segPt {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) (i j : ℕ)
    (hi : i ≤ Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)))
    (hj : j ≤ Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)))
    (hinv1 : -(Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) : ℤ) ≤
      (i : ℤ) * (Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)) : ℤ) -
      (j : ℤ) * (Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) : ℤ))
    (hinv2 : (i : ℤ) * (Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)) : ℤ) -
      (j : ℤ) * (Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) : ℤ) ≤
      (Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)) : ℤ)) :
    NearSeg 1 a b (segPt a b i j hi hj) := by
  set dx := Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ))
  set dy := Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ))
  have hfst : ∀ t : ℝ,
      |((segPt a b i j hi hj).1.val : ℝ) - ((1 - t) * (a.1.val : ℝ) + t * (b.1.val : ℝ))| =
      |(i : ℝ) - t * (dx : ℝ)| := by
    intro t
    simp only [segPt]
    split_ifs with h
    · have hdx : (dx : ℝ) = (b.1.val : ℝ) - (a.1.val : ℝ) := by
        have hdxN : dx = b.1.val - a.1.val := by omega
        rw [hdxN, Nat.cast_sub h]
      rw [Nat.cast_add, hdx]
      congr 1; ring
    · have hle : b.1.val ≤ a.1.val := by omega
      have hia : i ≤ a.1.val := by omega
      have hdx : (dx : ℝ) = (a.1.val : ℝ) - (b.1.val : ℝ) := by
        have hdxN : dx = a.1.val - b.1.val := by omega
        rw [hdxN, Nat.cast_sub hle]
      rw [Nat.cast_sub hia, hdx]
      rw [← abs_neg]
      congr 1; ring
  have hsnd : ∀ t : ℝ,
      |((segPt a b i j hi hj).2.val : ℝ) - ((1 - t) * (a.2.val : ℝ) + t * (b.2.val : ℝ))| =
      |(j : ℝ) - t * (dy : ℝ)| := by
    intro t
    simp only [segPt]
    split_ifs with h
    · have hdy : (dy : ℝ) = (b.2.val : ℝ) - (a.2.val : ℝ) := by
        have hdyN : dy = b.2.val - a.2.val := by omega
        rw [hdyN, Nat.cast_sub h]
      rw [Nat.cast_add, hdy]
      congr 1; ring
    · have hle : b.2.val ≤ a.2.val := by omega
      have hja : j ≤ a.2.val := by omega
      have hdy : (dy : ℝ) = (a.2.val : ℝ) - (b.2.val : ℝ) := by
        have hdyN : dy = a.2.val - b.2.val := by omega
        rw [hdyN, Nat.cast_sub hle]
      rw [Nat.cast_sub hja, hdy]
      rw [← abs_neg]
      congr 1; ring
  have h1R : -((dx : ℝ)) ≤ (i : ℝ) * (dy : ℝ) - (j : ℝ) * (dx : ℝ) := by exact_mod_cast hinv1
  have h2R : (i : ℝ) * (dy : ℝ) - (j : ℝ) * (dx : ℝ) ≤ (dy : ℝ) := by exact_mod_cast hinv2
  by_cases h0 : dx = 0 ∧ dy = 0
  · refine ⟨0, le_rfl, by norm_num, ?_, ?_⟩
    · rw [hfst]
      have hi0 : i = 0 := by omega
      simp [hi0]
    · rw [hsnd]
      have hj0 : j = 0 := by omega
      simp [hj0]
  · by_cases hcmp : dy ≤ dx
    · have hdx_posN : 0 < dx := by omega
      have hdx_pos : (0 : ℝ) < (dx : ℝ) := by exact_mod_cast hdx_posN
      have hdx_ne : (dx : ℝ) ≠ 0 := ne_of_gt hdx_pos
      have hdy_le_dx : (dy : ℝ) ≤ (dx : ℝ) := by exact_mod_cast hcmp
      refine ⟨(i : ℝ) / (dx : ℝ), by positivity,
        (div_le_one hdx_pos).2 (by exact_mod_cast hi), ?_, ?_⟩
      · rw [hfst, div_mul_cancel₀ _ hdx_ne, sub_self, abs_zero]
        norm_num
      · rw [hsnd]
        have heq : (j : ℝ) - (i : ℝ) / (dx : ℝ) * (dy : ℝ) =
            ((j : ℝ) * (dx : ℝ) - (i : ℝ) * (dy : ℝ)) / (dx : ℝ) := by
          field_simp
        rw [heq, abs_div, abs_of_pos hdx_pos, div_le_one hdx_pos, abs_le]
        constructor <;> linarith
    · have hdy_posN : 0 < dy := by omega
      have hdy_pos : (0 : ℝ) < (dy : ℝ) := by exact_mod_cast hdy_posN
      have hdy_ne : (dy : ℝ) ≠ 0 := ne_of_gt hdy_pos
      have hdx_le_dy : (dx : ℝ) ≤ (dy : ℝ) := by exact_mod_cast (show dx ≤ dy by omega)
      refine ⟨(j : ℝ) / (dy : ℝ), by positivity,
        (div_le_one hdy_pos).2 (by exact_mod_cast hj), ?_, ?_⟩
      · rw [hfst]
        have heq : (i : ℝ) - (j : ℝ) / (dy : ℝ) * (dx : ℝ) =
            ((i : ℝ) * (dy : ℝ) - (j : ℝ) * (dx : ℝ)) / (dy : ℝ) := by
          field_simp
        rw [heq, abs_div, abs_of_pos hdy_pos, div_le_one hdy_pos, abs_le]
        constructor <;> linarith
      · rw [hsnd, div_mul_cancel₀ _ hdy_ne, sub_self, abs_zero]
        norm_num

private def segWalkAux {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) :
    (n i j : ℕ) →
    (hi : i ≤ Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ))) →
    (hj : j ≤ Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ))) →
    (hn : i + j + n = Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) +
      Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ))) →
    List (CellPt L₁ L₂)
  | 0, _, _, _, _, _ => []
  | n + 1, i, j, hi, hj, hn =>
    let dx := Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ))
    let dy := Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ))
    if h : i * dy ≤ j * dx ∧ i < dx then
      segPt a b (i + 1) j (by omega) hj ::
        segWalkAux a b n (i + 1) j (by omega) hj (by omega)
    else
      have hj' : j + 1 ≤ dy := by
        by_contra hge
        have hjeq : j = dy := by omega
        have hilt : i < dx := by omega
        have hmul : i * dy ≤ j * dx := by
          rw [hjeq, mul_comm dy dx]
          exact Nat.mul_le_mul_right dy (by omega)
        exact h ⟨hmul, hilt⟩
      segPt a b i (j + 1) hi hj' ::
        segWalkAux a b n i (j + 1) hi hj' (by omega)

private def segWalk {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) : List (CellPt L₁ L₂) :=
  segWalkAux a b (l1Dist a b) 0 0 (Nat.zero_le _) (Nat.zero_le _) (by unfold l1Dist; omega)

private lemma segWalkAux_length {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) (n i j : ℕ)
    (hi : i ≤ Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)))
    (hj : j ≤ Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)))
    (hn : i + j + n = Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) +
      Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ))) :
    (segWalkAux a b n i j hi hj hn).length = n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    unfold segWalkAux
    dsimp only
    split_ifs <;> simp [ih]

private lemma segWalkAux_isCellWalk {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) (n i j : ℕ)
    (hi : i ≤ Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)))
    (hj : j ≤ Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)))
    (hn : i + j + n = Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) +
      Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ))) :
    IsCellWalk (segPt a b i j hi hj) (segWalkAux a b n i j hi hj hn) := by
  induction n generalizing i j with
  | zero => trivial
  | succ n ih =>
    unfold segWalkAux
    dsimp only
    split_ifs with h
    · exact ⟨segPt_adj_fst a b i j (by omega) hj, ih _ _ _ _ _⟩
    · exact ⟨segPt_adj_snd a b i j hi _, ih _ _ _ _ _⟩

private lemma segWalkAux_end {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) (n i j : ℕ)
    (hi : i ≤ Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)))
    (hj : j ≤ Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)))
    (hn : i + j + n = Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) +
      Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ))) :
    endOfWalk (segPt a b i j hi hj) (segWalkAux a b n i j hi hj hn) = b := by
  induction n generalizing i j with
  | zero =>
    have hi' : i = Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) := by omega
    have hj' : j = Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)) := by omega
    subst hi'; subst hj'
    exact segPt_end a b
  | succ n ih =>
    unfold segWalkAux
    dsimp only
    split_ifs <;> exact ih _ _ _ _ _

private lemma segWalkAux_l1Dist_gt {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) (n i j : ℕ)
    (hi : i ≤ Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)))
    (hj : j ≤ Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)))
    (hn : i + j + n = Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) +
      Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ))) :
    ∀ z ∈ segWalkAux a b n i j hi hj hn, i + j < l1Dist a z := by
  induction n generalizing i j with
  | zero => intro z hz; cases hz
  | succ n ih =>
    unfold segWalkAux
    dsimp only
    split_ifs with h
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz'
      · rw [segPt_l1Dist]; omega
      · have := ih (i + 1) j (by omega) hj (by omega) z hz'; omega
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz'
      · rw [segPt_l1Dist]; omega
      · have := ih i (j + 1) hi _ (by omega) z hz'; omega

private lemma segWalkAux_nodup {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) (n i j : ℕ)
    (hi : i ≤ Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)))
    (hj : j ≤ Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)))
    (hn : i + j + n = Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) +
      Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ))) :
    (segPt a b i j hi hj :: segWalkAux a b n i j hi hj hn).Nodup := by
  induction n generalizing i j with
  | zero => simp [segWalkAux]
  | succ n ih =>
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      have hgt := segWalkAux_l1Dist_gt a b (n + 1) i j hi hj hn _ hmem
      rw [segPt_l1Dist] at hgt
      omega
    · unfold segWalkAux
      dsimp only
      split_ifs <;> exact ih _ _ _ _ _

private lemma segWalkAux_nearSeg {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) (n i j : ℕ)
    (hi : i ≤ Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)))
    (hj : j ≤ Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)))
    (hn : i + j + n = Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) +
      Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)))
    (hinv1 : -(Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) : ℤ) ≤
      (i : ℤ) * (Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)) : ℤ) -
      (j : ℤ) * (Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) : ℤ))
    (hinv2 : (i : ℤ) * (Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)) : ℤ) -
      (j : ℤ) * (Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) : ℤ) ≤
      (Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)) : ℤ)) :
    ∀ z ∈ segPt a b i j hi hj :: segWalkAux a b n i j hi hj hn, NearSeg 1 a b z := by
  induction n generalizing i j with
  | zero =>
    intro z hz
    simp only [segWalkAux, List.mem_singleton] at hz
    subst hz
    exact nearSeg_segPt a b i j hi hj hinv1 hinv2
  | succ n ih =>
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz'
    · exact nearSeg_segPt a b i j hi hj hinv1 hinv2
    · unfold segWalkAux at hz'
      dsimp only at hz'
      split_ifs at hz' with h
      · have hleZ : (i : ℤ) * (Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)) : ℤ) ≤
            (j : ℤ) * (Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) : ℤ) := by
          exact_mod_cast h.1
        refine ih (i + 1) j (by omega) hj (by omega) ?_ ?_ z hz'
        · rw [Nat.cast_add, Nat.cast_one]
          have hnn : (0 : ℤ) ≤ (Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)) : ℤ) :=
            Nat.cast_nonneg _
          linarith
        · rw [Nat.cast_add, Nat.cast_one]; linarith
      · have hgeZ : 0 ≤ (i : ℤ) * (Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)) : ℤ) -
            (j : ℤ) * (Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) : ℤ) := by
          by_cases hilt : i < Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ))
          · have hltN : j * Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) <
                i * Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)) := by
              by_contra hge; exact h ⟨Nat.le_of_not_lt hge, hilt⟩
            have hltZ : (j : ℤ) * (Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) : ℤ) <
                (i : ℤ) * (Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)) : ℤ) := by
              exact_mod_cast hltN
            linarith
          · have hieq : i = Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) := by omega
            have hleN : j * Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) ≤
                i * Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)) := by
              rw [hieq, mul_comm j]
              exact Nat.mul_le_mul_left _ hj
            have hleZ : (j : ℤ) * (Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) : ℤ) ≤
                (i : ℤ) * (Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)) : ℤ) := by
              exact_mod_cast hleN
            linarith
        refine ih i (j + 1) hi _ (by omega) ?_ ?_ z hz'
        · rw [Nat.cast_add, Nat.cast_one]; linarith
        · rw [Nat.cast_add, Nat.cast_one]
          have hnn : (0 : ℤ) ≤ (Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) : ℤ) :=
            Nat.cast_nonneg _
          linarith

private lemma segWalk_length {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) :
    (segWalk a b).length = l1Dist a b :=
  segWalkAux_length a b (l1Dist a b) 0 0 _ _ _

private lemma segWalk_isCellWalk {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) :
    IsCellWalk a (segWalk a b) := by
  have h := segWalkAux_isCellWalk a b (l1Dist a b) 0 0 (Nat.zero_le _) (Nat.zero_le _)
    (by unfold l1Dist; omega)
  rwa [segPt_zero] at h

private lemma segWalk_end {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) :
    endOfWalk a (segWalk a b) = b := by
  have h := segWalkAux_end a b (l1Dist a b) 0 0 (Nat.zero_le _) (Nat.zero_le _)
    (by unfold l1Dist; omega)
  rwa [segPt_zero] at h

private lemma segWalk_nodup {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) :
    (a :: segWalk a b).Nodup := by
  have h := segWalkAux_nodup a b (l1Dist a b) 0 0 (Nat.zero_le _) (Nat.zero_le _)
    (by unfold l1Dist; omega)
  rwa [segPt_zero] at h

private lemma segWalk_nearSeg {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) :
    ∀ z ∈ a :: segWalk a b, NearSeg 1 a b z := by
  have h := segWalkAux_nearSeg a b (l1Dist a b) 0 0 (Nat.zero_le _) (Nat.zero_le _)
    (by unfold l1Dist; omega) (by simp) (by simp)
  rwa [segPt_zero] at h

private lemma segWalkAux_tail_l1Dist_gt_one {L₁ L₂ : ℕ} {a b r₀ : CellPt L₁ L₂}
    {rtail : List (CellPt L₁ L₂)} (n : ℕ)
    (hi : 0 ≤ Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)))
    (hj : 0 ≤ Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)))
    (hn : 0 + 0 + n = Int.natAbs ((b.1.val : ℤ) - (a.1.val : ℤ)) +
      Int.natAbs ((b.2.val : ℤ) - (a.2.val : ℤ)))
    (heq : segWalkAux a b n 0 0 hi hj hn = r₀ :: rtail) :
    ∀ z ∈ rtail, 1 < l1Dist a z := by
  cases n with
  | zero => simp [segWalkAux] at heq
  | succ m =>
    unfold segWalkAux at heq
    dsimp only at heq
    split_ifs at heq with h
    · injection heq with _ htail
      rw [← htail]
      intro z hz
      have := segWalkAux_l1Dist_gt a b m 1 0 _ hj _ z hz
      omega
    · injection heq with _ htail
      rw [← htail]
      intro z hz
      have := segWalkAux_l1Dist_gt a b m 0 1 hi _ _ z hz
      omega

private lemma segWalk_tail_l1Dist_gt_one {L₁ L₂ : ℕ} {a b r₀ : CellPt L₁ L₂}
    {rtail : List (CellPt L₁ L₂)} (heq : segWalk a b = r₀ :: rtail) :
    ∀ z ∈ rtail, 1 < l1Dist a z :=
  segWalkAux_tail_l1Dist_gt_one (l1Dist a b) (Nat.zero_le _) (Nat.zero_le _)
    (by unfold l1Dist; omega) heq

private lemma dropLast_walk_spec {L₁ L₂ : ℕ} {a : CellPt L₁ L₂} {Q : List (CellPt L₁ L₂)}
    (hne : Q ≠ []) (hw : IsCellWalk a Q) (hnd : (a :: Q).Nodup) :
    IsCellWalk a Q.dropLast ∧
    CellAdj (endOfWalk a Q.dropLast) (endOfWalk a Q) ∧
    endOfWalk a Q ∉ a :: Q.dropLast ∧
    (a :: Q.dropLast).Nodup ∧
    Q.dropLast.length < Q.length ∧
    (∀ z ∈ a :: Q.dropLast, z ∈ a :: Q) := by
  induction Q generalizing a with
  | nil => exact absurd rfl hne
  | cons q rest ih =>
    cases rest with
    | nil =>
      rw [List.nodup_cons] at hnd
      refine ⟨trivial, hw.1, ?_, by simp, by simp, ?_⟩
      · change q ∉ [a]
        simp only [List.mem_singleton]
        intro h
        exact hnd.1 (by simp [h])
      · intro z hz
        change z ∈ [a] at hz
        simp only [List.mem_singleton] at hz
        rw [hz]; exact List.mem_cons_self
    | cons q' rest' =>
      rw [List.nodup_cons] at hnd
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (a := q) (List.cons_ne_nil _ _) hw.2 hnd.2
      have hdl : (q :: q' :: rest').dropLast = q :: (q' :: rest').dropLast := rfl
      rw [hdl]
      refine ⟨⟨hw.1, h1⟩, h2, ?_, ?_, by simp [h5], ?_⟩
      · intro hmem
        rcases List.mem_cons.1 hmem with heq | hmem'
        · have hend : endOfWalk q (q' :: rest') ∈ q :: q' :: rest' := endOfWalk_mem q (q' :: rest')
          change endOfWalk q (q' :: rest') = a at heq
          rw [heq] at hend
          exact hnd.1 hend
        · exact h3 hmem'
      · rw [List.nodup_cons]
        exact ⟨fun hm => hnd.1 (h6 _ hm), h4⟩
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (h6 z hz')

/-! ### Local 3-cycles and 2-step drag gadget -/

private def cycle3 {α : Type*} [DecidableEq α] (a b c : α) : Equiv.Perm α :=
  Equiv.swap a c * Equiv.swap a b

private lemma swap_apply_perm {α : Type*} [DecidableEq α] (π : Equiv.Perm α) (a b z : α) :
    Equiv.swap (π a) (π b) (π z) = π (Equiv.swap a b z) := by
  simp only [Equiv.swap_apply_def, π.injective.eq_iff]
  split_ifs <;> rfl

private lemma perm_apply_inv_self {α : Type*} (π : Equiv.Perm α) (z : α) :
    π (π⁻¹ z) = z := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

private lemma perm_inv_apply_self {α : Type*} (π : Equiv.Perm α) (z : α) :
    π⁻¹ (π z) = z := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

private lemma conj_cycle3_left {α : Type*} [DecidableEq α] (π : Equiv.Perm α) (a b c : α) :
    π * cycle3 a b c * π⁻¹ = cycle3 (π a) (π b) (π c) := by
  ext z
  simp only [cycle3, Equiv.Perm.mul_apply]
  have h1 := swap_apply_perm π a b (π⁻¹ z)
  have h2 := swap_apply_perm π a c (Equiv.swap a b (π⁻¹ z))
  rw [perm_apply_inv_self] at h1
  rw [← h2, ← h1]

private lemma conj_cycle3_right {α : Type*} [DecidableEq α] (π : Equiv.Perm α) (a b c : α) :
    π⁻¹ * cycle3 (π a) (π b) (π c) * π = cycle3 a b c := by
  ext z
  simp only [cycle3, Equiv.Perm.mul_apply]
  rw [swap_apply_perm, swap_apply_perm, perm_inv_apply_self]

private lemma cycle3_inv {α : Type*} [DecidableEq α] (a b c : α) :
    (cycle3 a b c)⁻¹ = cycle3 a c b := by
  simp [cycle3, mul_inv_rev, perm_swap_inv]

private lemma cycle3_apply_fst {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) : cycle3 a b c a = b := by
  simp [cycle3, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hab.symm hbc]

private lemma cycle3_apply_snd {α : Type*} [DecidableEq α] (a b c : α) :
    cycle3 a b c b = c := by
  simp [cycle3, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]

private lemma cycle3_apply_thd {α : Type*} [DecidableEq α] {a b c : α}
    (hac : a ≠ c) (hbc : b ≠ c) : cycle3 a b c c = a := by
  simp [cycle3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
    Equiv.swap_apply_right]

private lemma cycle3_apply_other {α : Type*} [DecidableEq α] {a b c z : α}
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) : cycle3 a b c z = z := by
  simp [cycle3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hza hzb,
    Equiv.swap_apply_of_ne_of_ne hza hzc]

private lemma cycle3_shift {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cycle3 a b c = cycle3 b c a := by
  ext z
  by_cases h1 : z = a
  · rw [h1, cycle3_apply_fst hab hbc, cycle3_apply_thd hab.symm hac.symm]
  · by_cases h2 : z = b
    · rw [h2, cycle3_apply_snd, cycle3_apply_fst hbc hac.symm]
    · by_cases h3 : z = c
      · rw [h3, cycle3_apply_thd hac hbc, cycle3_apply_snd]
      · rw [cycle3_apply_other h1 h2 h3, cycle3_apply_other h2 h3 h1]

private def HasCycle3 {L₁ L₂ : ℕ} (h a b c : CellPt L₁ L₂) (R K : ℕ) : Prop :=
  ∃ w : List (CellPt L₁ L₂),
    IsCellWalk h w ∧ endOfWalk h w = h ∧ w.length ≤ K ∧
    (∀ u ∈ h :: w, cellDist u h ≤ R) ∧ permOfWalk h w = cycle3 a b c

private lemma HasCycle3.mono {L₁ L₂ : ℕ} {h a b c : CellPt L₁ L₂} {R₁ R₂ K₁ K₂ : ℕ}
    (hc : HasCycle3 h a b c R₁ K₁) (hR : R₁ ≤ R₂) (hK : K₁ ≤ K₂) :
    HasCycle3 h a b c R₂ K₂ := by
  rcases hc with ⟨w, hw, hend, hlen, hrad, hperm⟩
  exact ⟨w, hw, hend, hlen.trans hK, fun u hu => (hrad u hu).trans hR, hperm⟩

private lemma HasCycle3.inv {L₁ L₂ : ℕ} {h a b c : CellPt L₁ L₂} {R K : ℕ}
    (hc : HasCycle3 h a b c R K) : HasCycle3 h a c b R K := by
  rcases hc with ⟨w, hw, hend, hlen, hrad, hperm⟩
  refine ⟨revWalk h w, ?_, ?_, ?_, ?_, ?_⟩
  · have h' := isCellWalk_revWalk hw; rwa [hend] at h'
  · have h' := endOfWalk_revWalk h w; rwa [hend] at h'
  · rwa [length_revWalk]
  · intro u hu
    rcases List.mem_cons.1 hu with rfl | hu'
    · simp [cellDist_self]
    · exact hrad u (mem_of_mem_revWalk hu')
  · have h' := permOfWalk_revWalk h w
    rw [hend, hperm, cycle3_inv] at h'
    exact h'

private lemma HasCycle3.shift {L₁ L₂ : ℕ} {h a b c : CellPt L₁ L₂} {R K : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hc : HasCycle3 h a b c R K) :
    HasCycle3 h b c a R K := by
  rcases hc with ⟨w, hw, hend, hlen, hrad, hperm⟩
  exact ⟨w, hw, hend, hlen, hrad, hperm.trans (cycle3_shift hab hac hbc)⟩

private lemma HasCycle3.conj {L₁ L₂ : ℕ} {h u v w p q r : CellPt L₁ L₂} {R₁ K₁ R₂ K₂ : ℕ}
    (h1 : HasCycle3 h u v w R₁ K₁) (h2 : HasCycle3 h p q r R₂ K₂) :
    HasCycle3 h (cycle3 p q r u) (cycle3 p q r v) (cycle3 p q r w)
      (max R₁ R₂) (K₁ + 2 * K₂) := by
  rcases h1 with ⟨w₁, hw₁, he₁, hl₁, hr₁, hp₁⟩
  rcases h2 with ⟨w₂, hw₂, he₂, hl₂, hr₂, hp₂⟩
  have hw2r : IsCellWalk h (revWalk h w₂) := by
    have := isCellWalk_revWalk hw₂; rwa [he₂] at this
  have he2r : endOfWalk h (revWalk h w₂) = h := by
    have := endOfWalk_revWalk h w₂; rwa [he₂] at this
  have hp2r : permOfWalk h (revWalk h w₂) = (cycle3 p q r)⁻¹ := by
    have := permOfWalk_revWalk h w₂; rwa [he₂, hp₂] at this
  refine ⟨revWalk h w₂ ++ w₁ ++ w₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isCellWalk_append, isCellWalk_append, he2r, endOfWalk_append, he2r, he₁]
    exact ⟨⟨hw2r, hw₁⟩, hw₂⟩
  · rw [endOfWalk_append, endOfWalk_append, he2r, he₁, he₂]
  · simp only [List.length_append, length_revWalk]; omega
  · intro z hz
    rcases List.mem_cons.1 hz with rfl | hz'
    · simp [cellDist_self]
    · simp only [List.mem_append] at hz'
      rcases hz' with (hz1 | hz1) | hz2
      · exact (hr₂ z (mem_of_mem_revWalk hz1)).trans (le_max_right _ _)
      · exact (hr₁ z (List.mem_cons_of_mem _ hz1)).trans (le_max_left _ _)
      · exact (hr₂ z (List.mem_cons_of_mem _ hz2)).trans (le_max_right _ _)
  · rw [permOfWalk_append, endOfWalk_append, he2r, he₁, permOfWalk_append, he2r,
      hp₂, hp₁, hp2r, ← mul_assoc, conj_cycle3_left]

private lemma hasCycle3_of_share_one {L₁ L₂ : ℕ} {h x y z u v : CellPt L₁ L₂} {R₁ K₁ R₂ K₂ : ℕ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxu : x ≠ u) (hxv : x ≠ v)
    (hyz : y ≠ z) (hyu : y ≠ u) (hyv : y ≠ v)
    (hzu : z ≠ u) (hzv : z ≠ v) (huv : u ≠ v)
    (h1 : HasCycle3 h x y z R₁ K₁) (h2 : HasCycle3 h x u v R₂ K₂) :
    HasCycle3 h x u y (max R₁ R₂) (7 * K₁ + 8 * K₂) := by
  have hγ0 := h1.conj h2
  have hγ : HasCycle3 h u y z (max R₁ R₂) (K₁ + 2 * K₂) := by
    rw [cycle3_apply_fst hxu huv,
      cycle3_apply_other hxy.symm hyu hyv,
      cycle3_apply_other hxz.symm hzu hzv] at hγ0
    exact hγ0
  have hδ0 := h1.inv.conj hγ
  have hδ : HasCycle3 h x u z (max R₁ R₂) (3 * K₁ + 4 * K₂) := by
    rw [cycle3_apply_other hxu hxy hxz,
      cycle3_apply_thd hzu.symm hyz,
      cycle3_apply_snd] at hδ0
    exact hδ0.mono (by omega) (by omega)
  have hη0 := h1.conj hδ
  have hη : HasCycle3 h u y x (max R₁ R₂) (7 * K₁ + 8 * K₂) := by
    rw [cycle3_apply_fst hxu hzu.symm,
      cycle3_apply_other hxy.symm hyu hyz,
      cycle3_apply_thd hxz hzu.symm] at hη0
    exact hη0.mono (by omega) (by omega)
  exact hη.shift hyu.symm hxu.symm hxy.symm |>.shift hxy.symm hyu hxu

private lemma hasCycle3_combine_shared {L₁ L₂ : ℕ} {h b d a e r : CellPt L₁ L₂}
    {R₁ K₁ R₂ K₂ : ℕ}
    (hbd : b ≠ d) (hba : b ≠ a) (hda : d ≠ a)
    (hbe : b ≠ e) (hde : d ≠ e) (hbr : b ≠ r) (har : a ≠ r)
    (h1 : HasCycle3 h b d e R₁ K₁) (h2 : HasCycle3 h b a r R₂ K₂) :
    HasCycle3 h b a d (max R₁ R₂) (7 * K₁ + 8 * K₂) := by
  by_cases hea : e = a
  · subst hea
    exact h1.inv.mono (le_max_left _ _) (by omega)
  · by_cases hrd : r = d
    · subst hrd
      exact h2.mono (le_max_right _ _) (by omega)
    · by_cases her : e = r
      · subst her
        have h3 := h1.conj h2
        rw [cycle3_apply_fst hba har,
          cycle3_apply_other hbd.symm hda (Ne.symm hrd),
          cycle3_apply_thd hbe har] at h3
        have h4 := h3.shift hda.symm hba.symm hbd.symm |>.shift hbd.symm hda hba
        exact h4.mono le_rfl (by omega)
      · exact hasCycle3_of_share_one hbd hbe hba hbr hde hda (Ne.symm hrd)
          hea her har h1 h2

private lemma hasCycle3_of_square {L₁ L₂ : ℕ} {h a b c : CellPt L₁ L₂}
    (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (e1 : CellAdj h a) (e2 : CellAdj a b) (e3 : CellAdj b c) (e4 : CellAdj c h)
    (db : cellDist b h ≤ 1) :
    HasCycle3 h a b c 1 4 := by
  refine ⟨[c, b, a, h], ?_, rfl, le_rfl, ?_, ?_⟩
  · exact ⟨cellAdj_symm e4, cellAdj_symm e3, cellAdj_symm e2, cellAdj_symm e1, trivial⟩
  · intro u hu
    simp only [List.mem_cons] at hu
    rcases hu with hu_eq | hu_eq | hu_eq | hu_eq | hu_eq | h0
    · rw [hu_eq]; simp [cellDist_self]
    · rw [hu_eq]; exact cellDist_le_one_of_adj e4
    · rw [hu_eq]; exact db
    · rw [hu_eq]; exact cellDist_le_one_of_adj (cellAdj_symm e1)
    · rw [hu_eq]; simp [cellDist_self]
    · cases h0
  · apply Equiv.ext
    intro z
    simp only [permOfWalk, one_mul, cycle3, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    have hah := hha.symm; have hbh := hhb.symm; have hch := hhc.symm
    have hba := hab.symm; have hca := hac.symm; have hcb := hbc.symm
    by_cases hzh : z = h
    · rw [hzh]; simp [hha, hhb, hhc, hab, hac, hbc, hah, hbh, hch, hba, hca, hcb]
    · by_cases hza : z = a
      · rw [hza]; simp [hha, hhb, hhc, hab, hac, hbc, hah, hbh, hch, hba, hca, hcb]
      · by_cases hzb : z = b
        · rw [hzb]; simp [hha, hhb, hhc, hab, hac, hbc, hah, hbh, hch, hba, hca, hcb]
        · by_cases hzc : z = c
          · rw [hzc]; simp [hha, hhb, hhc, hab, hac, hbc, hah, hbh, hch, hba, hca, hcb]
          · simp [hzh, hza, hzb, hzc]

private lemma hasCycle3_of_adj_square {L₁ L₂ : ℕ} {h h' a b c : CellPt L₁ L₂}
    (eh : CellAdj h h')
    (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c)
    (h'a : h' ≠ a) (h'b : h' ≠ b) (h'c : h' ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (e1 : CellAdj h' a) (e2 : CellAdj a b) (e3 : CellAdj b c) (e4 : CellAdj c h')
    (db : cellDist b h' ≤ 1) :
    HasCycle3 h a b c 2 6 := by
  have hsq := hasCycle3_of_square h'a h'b h'c hab hac hbc e1 e2 e3 e4 db
  rcases hsq with ⟨w, hw, hend, hlen, hrad, hperm⟩
  have dhh' : cellDist h' h = 1 := cellDist_of_adj (cellAdj_symm eh)
  refine ⟨[h'] ++ w ++ [h], ?_, ?_, ?_, ?_, ?_⟩
  · rw [isCellWalk_append, isCellWalk_append]
    simp only [endOfWalk, endOfWalk_append, hend]
    exact ⟨⟨⟨eh, trivial⟩, hw⟩, ⟨cellAdj_symm eh, trivial⟩⟩
  · simp [endOfWalk_append, endOfWalk, hend]
  · simp only [List.length_append, List.length_singleton]; omega
  · intro u hu
    rcases List.mem_cons.1 hu with rfl | hu'
    · simp [cellDist_self]
    · simp only [List.mem_append, List.mem_singleton] at hu'
      rcases hu' with (rfl | huw) | rfl
      · omega
      · have := hrad u (List.mem_cons_of_mem _ huw)
        have htri := cellDist_triangle u h' h
        omega
      · simp [cellDist_self]
  · rw [permOfWalk_append, endOfWalk_append]
    simp only [endOfWalk, hend]
    rw [permOfWalk_append]
    simp only [endOfWalk, permOfWalk, one_mul, hperm, Equiv.swap_comm h' h]
    have hfix : ∀ t, t ≠ h → t ≠ h' → Equiv.swap h h' t = t :=
      fun t ht1 ht2 => Equiv.swap_apply_of_ne_of_ne ht1 ht2
    have h1 := conj_cycle3_left (Equiv.swap h h') a b c
    rw [perm_swap_inv, hfix a hha.symm h'a.symm, hfix b hhb.symm h'b.symm,
      hfix c hhc.symm h'c.symm] at h1
    rw [← mul_assoc]
    exact h1

private def shiftCoord {L : ℕ} (hL : 2 ≤ L) (i : Fin L) : Fin L :=
  if h : i.val + 1 < L then ⟨i.val + 1, h⟩ else ⟨i.val - 1, by omega⟩

private lemma shiftCoord_adj {L : ℕ} (hL : 2 ≤ L) (i : Fin L) :
    i.val + 1 = (shiftCoord hL i).val ∨ (shiftCoord hL i).val + 1 = i.val := by
  unfold shiftCoord
  split_ifs <;> (dsimp only; omega)

private lemma shiftCoord_ne {L : ℕ} (hL : 2 ≤ L) (i : Fin L) : shiftCoord hL i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  have := shiftCoord_adj hL i
  omega

private lemma two_adj_geom {L₁ L₂ : ℕ} (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {c b d : CellPt L₁ L₂} (hcb : CellAdj c b) (hcd : CellAdj c d) (hbd : b ≠ d) :
    (∃ r : CellPt L₁ L₂,
      c ≠ r ∧ b ≠ r ∧ d ≠ r ∧
      CellAdj b r ∧ CellAdj r d ∧ cellDist r c ≤ 1) ∨
    (∃ b' c' d' : CellPt L₁ L₂,
      c ≠ b' ∧ c ≠ c' ∧ c ≠ d' ∧
      b ≠ b' ∧ b ≠ c' ∧ b ≠ d' ∧
      d ≠ b' ∧ d ≠ c' ∧ d ≠ d' ∧
      b' ≠ c' ∧ b' ≠ d' ∧ c' ≠ d' ∧
      CellAdj b b' ∧ CellAdj b' c' ∧ CellAdj c' c ∧
      CellAdj c' d' ∧ CellAdj d' d ∧
      cellDist b' c ≤ 1 ∧ cellDist d' c ≤ 1) := by
  have hcb_ne : c ≠ b := cellAdj_ne hcb
  have hcd_ne : c ≠ d := cellAdj_ne hcd
  unfold CellAdj at hcb hcd
  rcases hcb with ⟨hcb1, hcb2⟩ | ⟨hcb1, hcb2⟩ <;> rcases hcd with ⟨hcd1, hcd2⟩ | ⟨hcd1, hcd2⟩
  · -- Both horizontal: build 2×3 rectangle vertically
    right
    let y' := shiftCoord hL₂ c.2
    have hy'_adj : c.2.val + 1 = y'.val ∨ y'.val + 1 = c.2.val := shiftCoord_adj hL₂ c.2
    have hy'_ne : y' ≠ c.2 := shiftCoord_ne hL₂ c.2
    have hb1_ne_c1 : b.1 ≠ c.1 := fun h => hcb_ne (Prod.ext h.symm hcb2)
    have hd1_ne_c1 : d.1 ≠ c.1 := fun h => hcd_ne (Prod.ext h.symm hcd2)
    have hb1_ne_d1 : b.1 ≠ d.1 := fun h => hbd (Prod.ext h (hcb2.symm.trans hcd2))
    refine ⟨(b.1, y'), (c.1, y'), (d.1, y'), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact hy'_ne (congrArg Prod.snd h).symm
    · intro h; exact hy'_ne (congrArg Prod.snd h).symm
    · intro h; exact hy'_ne (congrArg Prod.snd h).symm
    · intro h; exact hy'_ne ((congrArg Prod.snd h).symm.trans hcb2.symm)
    · intro h; exact hy'_ne ((congrArg Prod.snd h).symm.trans hcb2.symm)
    · intro h; exact hy'_ne ((congrArg Prod.snd h).symm.trans hcb2.symm)
    · intro h; exact hy'_ne ((congrArg Prod.snd h).symm.trans hcd2.symm)
    · intro h; exact hy'_ne ((congrArg Prod.snd h).symm.trans hcd2.symm)
    · intro h; exact hy'_ne ((congrArg Prod.snd h).symm.trans hcd2.symm)
    · intro h; injection h with h1 _; exact hb1_ne_c1 h1
    · intro h; injection h with h1 _; exact hb1_ne_d1 h1
    · intro h; injection h with h1 _; exact hd1_ne_c1 h1.symm
    · exact Or.inr ⟨rfl, by rw [← hcb2]; exact hy'_adj⟩
    · exact Or.inl ⟨Or.symm hcb1, rfl⟩
    · exact Or.inr ⟨rfl, Or.symm hy'_adj⟩
    · exact Or.inl ⟨hcd1, rfl⟩
    · exact Or.inr ⟨rfl, by rw [← hcd2]; exact Or.symm hy'_adj⟩
    · unfold cellDist; dsimp only; omega
    · unfold cellDist; dsimp only; omega
  · -- b horizontal, d vertical: 2×2 square with r = (b.1, d.2)
    left
    have hb1_ne_c1 : b.1 ≠ c.1 := fun h => hcb_ne (Prod.ext h.symm hcb2)
    have hd2_ne_c2 : d.2 ≠ c.2 := fun h => hcd_ne (Prod.ext hcd1 h.symm)
    refine ⟨(b.1, d.2), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact hb1_ne_c1 (congrArg Prod.fst h).symm
    · intro h; exact hd2_ne_c2 ((congrArg Prod.snd h).symm.trans hcb2.symm)
    · intro h; exact hb1_ne_c1 ((congrArg Prod.fst h).symm.trans hcd1.symm)
    · exact Or.inr ⟨rfl, by rw [← hcb2]; exact hcd2⟩
    · exact Or.inl ⟨by rw [← hcd1]; exact Or.symm hcb1, rfl⟩
    · unfold cellDist; dsimp only; omega
  · -- b vertical, d horizontal: 2×2 square with r = (d.1, b.2)
    left
    have hb2_ne_c2 : b.2 ≠ c.2 := fun h => hcb_ne (Prod.ext hcb1 h.symm)
    have hd1_ne_c1 : d.1 ≠ c.1 := fun h => hcd_ne (Prod.ext h.symm hcd2)
    refine ⟨(d.1, b.2), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact hd1_ne_c1 (congrArg Prod.fst h).symm
    · intro h; exact hd1_ne_c1 ((congrArg Prod.fst h).symm.trans hcb1.symm)
    · intro h; exact hb2_ne_c2 ((congrArg Prod.snd h).symm.trans hcd2.symm)
    · exact Or.inl ⟨by rw [← hcb1]; exact hcd1, rfl⟩
    · exact Or.inr ⟨rfl, by rw [← hcd2]; exact Or.symm hcb2⟩
    · unfold cellDist; dsimp only; omega
  · -- Both vertical: build 2×3 rectangle horizontally
    right
    let x' := shiftCoord hL₁ c.1
    have hx'_adj : c.1.val + 1 = x'.val ∨ x'.val + 1 = c.1.val := shiftCoord_adj hL₁ c.1
    have hx'_ne : x' ≠ c.1 := shiftCoord_ne hL₁ c.1
    have hb2_ne_c2 : b.2 ≠ c.2 := fun h => hcb_ne (Prod.ext hcb1 h.symm)
    have hd2_ne_c2 : d.2 ≠ c.2 := fun h => hcd_ne (Prod.ext hcd1 h.symm)
    have hb2_ne_d2 : b.2 ≠ d.2 := fun h => hbd (Prod.ext (hcb1.symm.trans hcd1) h)
    refine ⟨(x', b.2), (x', c.2), (x', d.2), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact hx'_ne (congrArg Prod.fst h).symm
    · intro h; exact hx'_ne (congrArg Prod.fst h).symm
    · intro h; exact hx'_ne (congrArg Prod.fst h).symm
    · intro h; exact hx'_ne ((congrArg Prod.fst h).symm.trans hcb1.symm)
    · intro h; exact hx'_ne ((congrArg Prod.fst h).symm.trans hcb1.symm)
    · intro h; exact hx'_ne ((congrArg Prod.fst h).symm.trans hcb1.symm)
    · intro h; exact hx'_ne ((congrArg Prod.fst h).symm.trans hcd1.symm)
    · intro h; exact hx'_ne ((congrArg Prod.fst h).symm.trans hcd1.symm)
    · intro h; exact hx'_ne ((congrArg Prod.fst h).symm.trans hcd1.symm)
    · intro h; injection h with _ h2; exact hb2_ne_c2 h2
    · intro h; injection h with _ h2; exact hb2_ne_d2 h2
    · intro h; injection h with _ h2; exact hd2_ne_c2 h2.symm
    · exact Or.inl ⟨by rw [← hcb1]; exact hx'_adj, rfl⟩
    · exact Or.inr ⟨rfl, Or.symm hcb2⟩
    · exact Or.inl ⟨Or.symm hx'_adj, rfl⟩
    · exact Or.inr ⟨rfl, hcd2⟩
    · exact Or.inl ⟨by rw [← hcd1]; exact Or.symm hx'_adj, rfl⟩
    · unfold cellDist; dsimp only; omega
    · unfold cellDist; dsimp only; omega

private lemma hasCycle3_of_adj_both {L₁ L₂ : ℕ} (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {c b d : CellPt L₁ L₂} (hcb : CellAdj c b) (hcd : CellAdj c d) (hbd : b ≠ d) :
    ∃ e : CellPt L₁ L₂, e ≠ c ∧ e ≠ b ∧ e ≠ d ∧ cellDist e c ≤ 1 ∧
      HasCycle3 c b d e 1 12 := by
  have hcb_ne : c ≠ b := cellAdj_ne hcb
  have hcd_ne : c ≠ d := cellAdj_ne hcd
  rcases two_adj_geom hL₁ hL₂ hcb hcd hbd with
    ⟨r, hcr, hbr, hdr, ebr, erd, drc⟩ |
    ⟨b', c', d', hcb', hcc', hcd', hbb', hbc', hbd', hdb', hdc', hdd',
      hb'c', hb'd', hc'd', ebb', eb'c', ec'c, ec'd', ed'd, db'c, dd'c⟩
  · refine ⟨r, hcr.symm, hbr.symm, hdr.symm, drc, ?_⟩
    have hsq := hasCycle3_of_square hcb_ne hcr hcd_ne hbr hbd hdr.symm hcb ebr erd (cellAdj_symm hcd) drc
    exact hsq.inv.mono le_rfl (by omega)
  · refine ⟨b', hcb'.symm, hbb'.symm, hdb'.symm, db'c, ?_⟩
    have hsq1 := hasCycle3_of_square hcb_ne hcb' hcc' hbb' hbc' hb'c' hcb ebb' eb'c' ec'c db'c
    have hsq2 := hasCycle3_of_square hcc' hcd' hcd_ne hc'd' hdc'.symm hdd'.symm
      (cellAdj_symm ec'c) ec'd' ed'd (cellAdj_symm hcd) dd'c
    have hconj := hsq1.conj hsq2.inv
    rw [cycle3_apply_other hbc' hbd hbd',
      cycle3_apply_other hb'c' hdb'.symm hb'd',
      cycle3_apply_fst hdc'.symm hdd'] at hconj
    exact hconj.inv.mono (by omega) (by omega)

private lemma cellAdj_val {L₁ L₂ : ℕ} {x y : CellPt L₁ L₂} (h : CellAdj x y) :
    ((x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val) ∧ x.2.val = y.2.val) ∨
    (x.1.val = y.1.val ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, congrArg Fin.val h2⟩
  · exact Or.inr ⟨congrArg Fin.val h1, h2⟩

private lemma cellDist_le_one_of_four_cycle {L₁ L₂ : ℕ} {p q r s : CellPt L₁ L₂}
    (hpr : p ≠ r) (hqs : q ≠ s)
    (e1 : CellAdj p q) (e2 : CellAdj q r) (e3 : CellAdj r s) (e4 : CellAdj s p) :
    cellDist p r ≤ 1 := by
  have h1 := cellAdj_val e1
  have h2 := cellAdj_val e2
  have h3 := cellAdj_val e3
  have h4 := cellAdj_val e4
  have hpr_val : p.1.val ≠ r.1.val ∨ p.2.val ≠ r.2.val := by
    by_contra h
    push_neg at h
    exact hpr (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  have hqs_val : q.1.val ≠ s.1.val ∨ q.2.val ≠ s.2.val := by
    by_contra h
    push_neg at h
    exact hqs (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  unfold cellDist
  rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
  · rcases h3 with ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩ <;> rcases h4 with ⟨h4a, h4b⟩ | ⟨h4a, h4b⟩ <;> omega
  · omega
  · omega
  · rcases h3 with ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩ <;> rcases h4 with ⟨h4a, h4b⟩ | ⟨h4a, h4b⟩ <;> omega

private lemma hasCycle3_of_chain2 {L₁ L₂ : ℕ} (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {c b a : CellPt L₁ L₂} (hcb : CellAdj c b) (hba : CellAdj b a) (hca : c ≠ a) :
    ∃ e : CellPt L₁ L₂, e ≠ c ∧ e ≠ b ∧ e ≠ a ∧ cellDist e c ≤ 1 ∧
      HasCycle3 c b a e 2 76 := by
  have hcb_ne : c ≠ b := cellAdj_ne hcb
  have hba_ne : b ≠ a := cellAdj_ne hba
  rcases two_adj_geom hL₁ hL₂ (cellAdj_symm hcb) hba hca with
    ⟨r, hbr, hcr, har, ecr, era, drb⟩ |
    ⟨c', b', a', hbc', hbb', hba', hcc', hcb', hca', hac', hab', haa',
      hc'b', hc'a', hb'a', ecc', ec'b', eb'b, eb'a', ea'a, dc'b, da'b⟩
  · refine ⟨r, hcr.symm, hbr.symm, har.symm, cellDist_le_one_of_adj (cellAdj_symm ecr), ?_⟩
    have dac : cellDist a c ≤ 1 :=
      cellDist_le_one_of_four_cycle hca.symm hbr (cellAdj_symm hba) (cellAdj_symm hcb) ecr era
    have hsq := hasCycle3_of_square hcb_ne hca hcr hba_ne hbr har hcb hba (cellAdj_symm era)
      (cellAdj_symm ecr) dac
    exact hsq.mono (by omega) (by omega)
  · have db'c : cellDist b' c ≤ 1 :=
      cellDist_le_one_of_four_cycle hcb'.symm hbc' eb'b (cellAdj_symm hcb) ecc' ec'b'
    refine ⟨b', hcb'.symm, hbb'.symm, hab'.symm, db'c, ?_⟩
    have hsq1 := hasCycle3_of_square hcb_ne hcb' hcc' hbb' hbc' hc'b'.symm
      hcb (cellAdj_symm eb'b) (cellAdj_symm ec'b') (cellAdj_symm ecc') db'c
    have hsq1' : HasCycle3 c b' b c' 1 4 :=
      (hsq1.shift hbb' hbc' hc'b'.symm).inv
    have hsq2 := hasCycle3_of_adj_square hcb hcb' hca' hca hbb' hba' hba_ne
      hb'a' hab'.symm haa'.symm (cellAdj_symm eb'b) eb'a' ea'a (cellAdj_symm hba) da'b
    have hsq2' : HasCycle3 c b' a a' 2 6 := hsq2.inv
    have hsh := hasCycle3_of_share_one hbb'.symm hc'b'.symm hab'.symm hb'a'
      hbc' hba_ne hba' hac'.symm hc'a' haa' hsq1' hsq2'
    have hres := hsh.inv.shift hbb'.symm hab'.symm hba_ne
    exact hres.mono (by omega) (by omega)

private structure Step4 {L₁ L₂ : ℕ} (a b c d : CellPt L₁ L₂) : Prop where
  hab : a ≠ b
  hac : a ≠ c
  had : a ≠ d
  hbc : b ≠ c
  hbd : b ≠ d
  hcd : c ≠ d
  adj1 : CellAdj a b
  adj2 : CellAdj b c
  adj3 : CellAdj c d

private lemma exists_step2Walk {L₁ L₂ : ℕ} (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {a b c d : CellPt L₁ L₂} (h4 : Step4 a b c d) :
    ∃ w : List (CellPt L₁ L₂),
      IsCellWalk a w ∧ endOfWalk a w = c ∧ w.length ≤ 700 ∧
      (∀ u ∈ a :: w, cellDist u c ≤ 2) ∧
      permOfWalk a w = Equiv.swap a c * Equiv.swap b d := by
  obtain ⟨e, hec, heb, hed, _, hA⟩ :=
    hasCycle3_of_adj_both hL₁ hL₂ (cellAdj_symm h4.adj2) h4.adj3 h4.hbd
  obtain ⟨r, hrc, hrb, hra, _, hB⟩ :=
    hasCycle3_of_chain2 hL₁ hL₂ (cellAdj_symm h4.adj2) (cellAdj_symm h4.adj1) h4.hac.symm
  have hC := hasCycle3_combine_shared h4.hbd h4.hab.symm h4.had.symm
    heb.symm hed.symm hrb.symm hra.symm hA hB
  -- hC : HasCycle3 c b a d 2 692, and cycle3 b a d = cycle3 a d b
  have hC' : HasCycle3 c a d b 2 692 :=
    (hC.shift h4.hab.symm h4.hbd h4.had).mono (by omega) (by omega)
  rcases hC' with ⟨w₂, hw₂, hend₂, hlen₂, hrad₂, hperm₂⟩
  refine ⟨[b, c] ++ w₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isCellWalk_append]
    exact ⟨⟨h4.adj1, h4.adj2, trivial⟩, hw₂⟩
  · rw [endOfWalk_append]; exact hend₂
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · intro u hu
    rcases List.mem_cons.1 hu with hu_eq | hu'
    · rw [hu_eq]
      have htri := cellDist_triangle a b c
      rw [cellDist_of_adj h4.adj1, cellDist_of_adj h4.adj2] at htri
      omega
    · simp only [List.mem_append, List.mem_cons] at hu'
      rcases hu' with (hu_eq | hu_eq | h0) | hu₂
      · rw [hu_eq, cellDist_of_adj h4.adj2]; omega
      · rw [hu_eq]; simp [cellDist_self]
      · cases h0
      · exact hrad₂ u (List.mem_cons_of_mem _ hu₂)
  · rw [permOfWalk_append]
    simp only [endOfWalk, hperm₂, permOfWalk, one_mul]
    apply Equiv.ext
    intro z
    simp only [cycle3, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    have hba := h4.hab.symm; have hca := h4.hac.symm; have hda := h4.had.symm
    have hcb := h4.hbc.symm; have hdb := h4.hbd.symm; have hdc := h4.hcd.symm
    by_cases hza : z = a
    · rw [hza]; simp [h4.hab, h4.hac, h4.had, h4.hbc, h4.hbd, h4.hcd, hba, hca, hda, hcb, hdb, hdc]
    · by_cases hzb : z = b
      · rw [hzb]; simp [h4.hab, h4.hac, h4.had, h4.hbc, h4.hbd, h4.hcd, hba, hca, hda, hcb, hdb, hdc]
      · by_cases hzc : z = c
        · rw [hzc]; simp [h4.hab, h4.hac, h4.had, h4.hbc, h4.hbd, h4.hcd, hba, hca, hda, hcb, hdb, hdc]
        · by_cases hzd : z = d
          · rw [hzd]; simp [h4.hab, h4.hac, h4.had, h4.hbc, h4.hbd, h4.hcd, hba, hca, hda, hcb, hdb, hdc]
          · simp [hza, hzb, hzc, hzd]

private def step2Walk {L₁ L₂ : ℕ} (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {a b c d : CellPt L₁ L₂} (h4 : Step4 a b c d) : List (CellPt L₁ L₂) :=
  Classical.choose (exists_step2Walk hL₁ hL₂ h4)

private lemma step2Walk_spec {L₁ L₂ : ℕ} (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {a b c d : CellPt L₁ L₂} (h4 : Step4 a b c d) :
    IsCellWalk a (step2Walk hL₁ hL₂ h4) ∧
    endOfWalk a (step2Walk hL₁ hL₂ h4) = c ∧
    (step2Walk hL₁ hL₂ h4).length ≤ 700 ∧
    (∀ u ∈ a :: step2Walk hL₁ hL₂ h4, cellDist u c ≤ 2) ∧
    permOfWalk a (step2Walk hL₁ hL₂ h4) = Equiv.swap a c * Equiv.swap b d :=
  Classical.choose_spec (exists_step2Walk hL₁ hL₂ h4)

/-! ### Iterated 2-step dragging along a simple path -/

private def nearCount {L₁ L₂ : ℕ} (R : ℕ) (z : CellPt L₁ L₂) : List (CellPt L₁ L₂) → ℕ
  | [] => 0
  | p :: l => (if cellDist z p ≤ R then 1 else 0) + nearCount R z l

private lemma nearCount_eq_card_toFinset {L₁ L₂ : ℕ} (R : ℕ) (z : CellPt L₁ L₂)
    {P : List (CellPt L₁ L₂)} (hnd : P.Nodup) :
    nearCount R z P = (P.toFinset.filter (fun p => cellDist z p ≤ R)).card := by
  induction P with
  | nil => simp [nearCount]
  | cons p l ih =>
    rw [List.nodup_cons] at hnd
    have hp : p ∉ l.toFinset := by simpa using hnd.1
    simp only [nearCount, List.toFinset_cons, Finset.filter_insert]
    rw [ih hnd.2]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp [hp]), add_comm]
    · simp

private lemma nearCount_le_ball {L₁ L₂ : ℕ} (R : ℕ) (z : CellPt L₁ L₂)
    {P : List (CellPt L₁ L₂)} (hnd : P.Nodup) :
    nearCount R z P ≤ (2 * R + 1) * (2 * R + 1) := by
  rw [nearCount_eq_card_toFinset R z hnd]
  calc (P.toFinset.filter (fun p => cellDist z p ≤ R)).card
      ≤ ((Finset.univ : Finset (CellPt L₁ L₂)).filter (fun p => cellDist z p ≤ R)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    _ ≤ (2 * R + 1) * (2 * R + 1) := card_cellBall_le z R

private def dragWalk {L₁ L₂ : ℕ} (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) :
    List (CellPt L₁ L₂) → List (CellPt L₁ L₂)
  | p₀ :: p₁ :: p₂ :: p₃ :: p₄ :: rest =>
      if h : Step4 p₀ p₁ p₂ p₃ then
        step2Walk hL₁ hL₂ h ++ dragWalk hL₁ hL₂ (p₂ :: p₃ :: p₄ :: rest)
      else []
  | [p₀, p₁, p₂, p₃] =>
      if h : Step4 p₀ p₁ p₂ p₃ then step2Walk hL₁ hL₂ h else []
  | _ => []
termination_by l => l.length

private lemma step4_of_nodup_walk {L₁ L₂ : ℕ} {p₀ p₁ p₂ p₃ : CellPt L₁ L₂}
    {rest : List (CellPt L₁ L₂)}
    (hnd : (p₀ :: p₁ :: p₂ :: p₃ :: rest).Nodup)
    (hw : IsCellWalk p₀ (p₁ :: p₂ :: p₃ :: rest)) :
    Step4 p₀ p₁ p₂ p₃ := by
  rw [List.nodup_cons] at hnd
  have hnd1 := hnd.2
  rw [List.nodup_cons] at hnd1
  have hnd2 := hnd1.2
  rw [List.nodup_cons] at hnd2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hw.1, hw.2.1, hw.2.2.1⟩
  · intro h; exact hnd.1 (by simp [h])
  · intro h; exact hnd.1 (by simp [h])
  · intro h; exact hnd.1 (by simp [h])
  · intro h; exact hnd1.1 (by simp [h])
  · intro h; exact hnd1.1 (by simp [h])
  · intro h; exact hnd2.1 (by simp [h])

private lemma dragWalk_spec {L₁ L₂ : ℕ} (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) :
    ∀ (n : ℕ) (p₀ p₁ : CellPt L₁ L₂) (rest : List (CellPt L₁ L₂)),
      (p₀ :: p₁ :: rest).length = n →
      rest ≠ [] →
      (p₀ :: p₁ :: rest).Nodup →
      IsCellWalk p₀ (p₁ :: rest) →
      let P := p₀ :: p₁ :: rest
      let w := dragWalk hL₁ hL₂ P
      let p_last := endOfWalk p₀ (p₁ :: rest)
      let h := endOfWalk p₀ w
      let π := permOfWalk p₀ w
      IsCellWalk p₀ w ∧
      w.length ≤ 700 * P.length ∧
      ((CellAdj h (π p₁) ∧ CellAdj (π p₁) (π p_last)) ∨
        (CellAdj h (π p₁) ∧ CellAdj h (π p_last))) ∧
      (∀ z, z ∉ P → π z = z) ∧
      (∀ z, z ≠ p₀ → z ≠ p₁ → cellDist z (π z) ≤ 2) ∧
      (∀ k ≤ w.length, ∀ z, z ∉ P → cellDist z (permOfWalk p₀ (w.take k) z) ≤ 4) ∧
      (∀ k ≤ w.length, ∀ z, z ≠ p₀ → z ≠ p₁ → cellDist z (permOfWalk p₀ (w.take k) z) ≤ 6) ∧
      (∀ u ∈ p₀ :: w, ∃ p ∈ P, cellDist u p ≤ 2) ∧
      (∀ z, visitCount z w ≤ 700 * nearCount 4 z P) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p₀ p₁ rest hlen hne hnd hw
    cases rest with
    | nil => exact absurd rfl hne
    | cons p₂ rest₁ =>
      cases rest₁ with
      | nil =>
        -- Base case P = [p₀, p₁, p₂], dragWalk = []
        dsimp only
        have hdw : dragWalk hL₁ hL₂ [p₀, p₁, p₂] = [] := by unfold dragWalk; rfl
        rw [hdw]
        refine ⟨trivial, by simp, Or.inl ⟨hw.1, hw.2.1⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro z _; simp [permOfWalk]
        · intro z _ _; simp [permOfWalk, cellDist_self]
        · intro k _ z _; simp [permOfWalk, cellDist_self]
        · intro k _ z _ _; simp [permOfWalk, cellDist_self]
        · intro u hu
          simp only [List.mem_singleton] at hu
          rw [hu]
          exact ⟨p₀, List.mem_cons_self, by simp [cellDist_self]⟩
        · intro z; simp [visitCount]
      | cons p₃ rest₂ =>
        cases rest₂ with
        | nil =>
          -- Base case P = [p₀, p₁, p₂, p₃], dragWalk = step2Walk
          dsimp only
          have h4 : Step4 p₀ p₁ p₂ p₃ := step4_of_nodup_walk hnd hw
          have hdw : dragWalk hL₁ hL₂ [p₀, p₁, p₂, p₃] = step2Walk hL₁ hL₂ h4 := by
            unfold dragWalk
            rw [dif_pos h4]
          rw [hdw]
          obtain ⟨hw0, hend0, hlen0, hball0, hperm0⟩ := step2Walk_spec hL₁ hL₂ h4
          have dp20 : cellDist p₂ p₀ ≤ 2 := by
            have htri := cellDist_triangle p₂ p₁ p₀
            rw [cellDist_of_adj (cellAdj_symm h4.adj2), cellDist_of_adj (cellAdj_symm h4.adj1)] at htri
            omega
          have dp31 : cellDist p₃ p₁ ≤ 2 := by
            have htri := cellDist_triangle p₃ p₂ p₁
            rw [cellDist_of_adj (cellAdj_symm h4.adj3), cellDist_of_adj (cellAdj_symm h4.adj2)] at htri
            omega
          refine ⟨hw0, by simp only [List.length_cons, List.length_nil]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · right
            rw [hend0, hperm0]
            simp only [endOfWalk, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
              Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h4.had.symm h4.hcd.symm,
              Equiv.swap_apply_of_ne_of_ne h4.hab.symm h4.hbc]
            exact ⟨h4.adj3, cellAdj_symm h4.adj2⟩
          · intro z hz
            simp only [List.mem_cons, not_or] at hz
            rw [hperm0, Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne hz.2.1 hz.2.2.2.1,
              Equiv.swap_apply_of_ne_of_ne hz.1 hz.2.2.1]
          · intro z hz0 hz1
            rw [hperm0, Equiv.Perm.mul_apply]
            by_cases hz3 : z = p₃
            · rw [hz3, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h4.hab.symm h4.hbc]
              exact dp31
            · rw [Equiv.swap_apply_of_ne_of_ne hz1 hz3]
              by_cases hz2 : z = p₂
              · rw [hz2, Equiv.swap_apply_right]
                exact dp20
              · rw [Equiv.swap_apply_of_ne_of_ne hz0 hz2, cellDist_self]
                omega
          · intro k _ z _
            refine cellDist_permOfWalk_ball (c := p₂) (R := 2) (fun u hu => ?_) z
            rcases List.mem_cons.1 hu with hu_eq | hu'
            · rw [hu_eq]; exact hball0 p₀ List.mem_cons_self
            · exact hball0 u (List.mem_cons_of_mem _ (List.mem_of_mem_take hu'))
          · intro k _ z _ _
            have h4le : cellDist z (permOfWalk p₀ ((step2Walk hL₁ hL₂ h4).take k) z) ≤ 4 := by
              refine cellDist_permOfWalk_ball (c := p₂) (R := 2) (fun u hu => ?_) z
              rcases List.mem_cons.1 hu with hu_eq | hu'
              · rw [hu_eq]; exact hball0 p₀ List.mem_cons_self
              · exact hball0 u (List.mem_cons_of_mem _ (List.mem_of_mem_take hu'))
            omega
          · intro u hu
            exact ⟨p₂, by simp, hball0 u hu⟩
          · intro z
            by_cases hzp : cellDist z p₀ ≤ 4
            · have hnc : 1 ≤ nearCount 4 z [p₀, p₁, p₂, p₃] := by
                change 1 ≤ (if cellDist z p₀ ≤ 4 then 1 else 0) + nearCount 4 z [p₁, p₂, p₃]
                rw [if_pos hzp]; omega
              have hv := visitCount_le_length z (step2Walk hL₁ hL₂ h4)
              have hmul : 700 * 1 ≤ 700 * nearCount 4 z [p₀, p₁, p₂, p₃] :=
                Nat.mul_le_mul_left 700 hnc
              omega
            · have hnot : z ∉ step2Walk hL₁ hL₂ h4 := by
                intro hzmem
                have d1 := hball0 z (List.mem_cons_of_mem _ hzmem)
                have htri := cellDist_triangle z p₂ p₀
                omega
              rw [visitCount_eq_zero_of_notMem hnot]
              exact Nat.zero_le _
        | cons p₄ rest₃ =>
          -- Inductive step P = p₀ :: p₁ :: p₂ :: p₃ :: p₄ :: rest₃
          dsimp only
          have h4 : Step4 p₀ p₁ p₂ p₃ := step4_of_nodup_walk hnd hw
          set P' := p₂ :: p₃ :: p₄ :: rest₃
          have hdw : dragWalk hL₁ hL₂ (p₀ :: p₁ :: P') =
              step2Walk hL₁ hL₂ h4 ++ dragWalk hL₁ hL₂ P' := by
            conv_lhs => dsimp only [P']; unfold dragWalk; dsimp only
            rw [dif_pos h4]
          rw [hdw]
          obtain ⟨hw0, hend0, hlen0, hball0, hperm0⟩ := step2Walk_spec hL₁ hL₂ h4
          have hnd0 := List.nodup_cons.1 hnd
          have hnd1 := List.nodup_cons.1 hnd0.2
          have hndP' : P'.Nodup := hnd1.2
          have hwP' : IsCellWalk p₂ (p₃ :: p₄ :: rest₃) := hw.2.2
          have hlenP' : P'.length < n := by
            simp only [P', List.length_cons] at hlen ⊢
            omega
          obtain ⟨hw', hlen', hadj', hfix', hdisp', hpre_out', hpre_in', hsupp', hvis'⟩ :=
            ih P'.length hlenP' p₂ p₃ (p₄ :: rest₃) rfl (List.cons_ne_nil _ _) hndP' hwP'
          have dp20 : cellDist p₂ p₀ ≤ 2 := by
            have htri := cellDist_triangle p₂ p₁ p₀
            rw [cellDist_of_adj (cellAdj_symm h4.adj2), cellDist_of_adj (cellAdj_symm h4.adj1)] at htri
            omega
          have dp31 : cellDist p₃ p₁ ≤ 2 := by
            have htri := cellDist_triangle p₃ p₂ p₁
            rw [cellDist_of_adj (cellAdj_symm h4.adj3), cellDist_of_adj (cellAdj_symm h4.adj2)] at htri
            omega
          have hp0_notP' : p₀ ∉ P' := fun hm => hnd0.1 (List.mem_cons_of_mem _ hm)
          have hp1_notP' : p₁ ∉ P' := hnd1.1
          set w₀ := step2Walk hL₁ hL₂ h4
          set w' := dragWalk hL₁ hL₂ P'
          have hend_eq : endOfWalk p₀ (w₀ ++ w') = endOfWalk p₂ w' := by
            rw [endOfWalk_append, hend0]
          have hperm_eq : permOfWalk p₀ (w₀ ++ w') =
              permOfWalk p₂ w' * (Equiv.swap p₀ p₂ * Equiv.swap p₁ p₃) := by
            rw [permOfWalk_append, hend0, hperm0]
          have hplast_eq : endOfWalk p₀ (p₁ :: P') = endOfWalk p₂ (p₃ :: p₄ :: rest₃) := rfl
          have hplast_mem4 : endOfWalk p₂ (p₃ :: p₄ :: rest₃) ∈ p₄ :: rest₃ :=
            endOfWalk_mem p₄ rest₃
          have hnd2 := List.nodup_cons.1 hndP'
          have hnd3 := List.nodup_cons.1 hnd2.2
          have hplast_ne_p0 : endOfWalk p₂ (p₃ :: p₄ :: rest₃) ≠ p₀ := fun h =>
            hp0_notP' (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hplast_mem4))
          have hplast_ne_p1 : endOfWalk p₂ (p₃ :: p₄ :: rest₃) ≠ p₁ := fun h =>
            hp1_notP' (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hplast_mem4))
          have hplast_ne_p2 : endOfWalk p₂ (p₃ :: p₄ :: rest₃) ≠ p₂ := fun h =>
            hnd2.1 (h ▸ List.mem_cons_of_mem _ hplast_mem4)
          have hplast_ne_p3 : endOfWalk p₂ (p₃ :: p₄ :: rest₃) ≠ p₃ := fun h =>
            hnd3.1 (h ▸ hplast_mem4)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [isCellWalk_append, hend0]
            exact ⟨hw0, hw'⟩
          · have hlen'w : w'.length ≤ 700 * P'.length := hlen'
            simp only [P', List.length_append, List.length_cons] at hlen'w ⊢
            omega
          · rw [hend_eq, hperm_eq, hplast_eq]
            have h1 : (permOfWalk p₂ w' * (Equiv.swap p₀ p₂ * Equiv.swap p₁ p₃)) p₁ =
                permOfWalk p₂ w' p₃ := by
              simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne h4.had.symm h4.hcd.symm]
            have h2 : (permOfWalk p₂ w' * (Equiv.swap p₀ p₂ * Equiv.swap p₁ p₃))
                (endOfWalk p₂ (p₃ :: p₄ :: rest₃)) =
                permOfWalk p₂ w' (endOfWalk p₂ (p₃ :: p₄ :: rest₃)) := by
              simp [Equiv.Perm.mul_apply,
                Equiv.swap_apply_of_ne_of_ne hplast_ne_p1 hplast_ne_p3,
                Equiv.swap_apply_of_ne_of_ne hplast_ne_p0 hplast_ne_p2]
            rw [h1, h2]
            exact hadj'
          · intro z hz
            have hz0 : z ≠ p₀ := fun h => hz (by simp [h])
            have hz1 : z ≠ p₁ := fun h => hz (by simp [h])
            have hzP' : z ∉ P' := fun hm => hz (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
            have hz2 : z ≠ p₂ := fun h => hzP' (by simp [P', h])
            have hz3 : z ≠ p₃ := fun h => hzP' (by simp [P', h])
            rw [hperm_eq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne hz1 hz3,
              Equiv.swap_apply_of_ne_of_ne hz0 hz2, hfix' z hzP']
          · intro z hz0 hz1
            rw [hperm_eq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
            by_cases hz3 : z = p₃
            · rw [hz3, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h4.hab.symm h4.hbc,
                hfix' p₁ hp1_notP']
              exact dp31
            · rw [Equiv.swap_apply_of_ne_of_ne hz1 hz3]
              by_cases hz2 : z = p₂
              · rw [hz2, Equiv.swap_apply_right, hfix' p₀ hp0_notP']
                exact dp20
              · rw [Equiv.swap_apply_of_ne_of_ne hz0 hz2]
                exact hdisp' z hz2 hz3
          · intro k hk z hz
            have hz0 : z ≠ p₀ := fun h => hz (by simp [h])
            have hz1 : z ≠ p₁ := fun h => hz (by simp [h])
            have hzP' : z ∉ P' := fun hm => hz (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
            have hz2 : z ≠ p₂ := fun h => hzP' (by simp [P', h])
            have hz3 : z ≠ p₃ := fun h => hzP' (by simp [P', h])
            by_cases hkl : k ≤ w₀.length
            · rw [List.take_append, show k - w₀.length = 0 by omega, List.take_zero, List.append_nil]
              refine cellDist_permOfWalk_ball (c := p₂) (R := 2) (fun u hu => ?_) z
              rcases List.mem_cons.1 hu with hu_eq | hu'
              · rw [hu_eq]; exact hball0 p₀ List.mem_cons_self
              · exact hball0 u (List.mem_cons_of_mem _ (List.mem_of_mem_take hu'))
            · have hkge : w₀.length ≤ k := by omega
              rw [List.take_append, List.take_of_length_le hkge, permOfWalk_append, hend0, hperm0,
                Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                Equiv.swap_apply_of_ne_of_ne hz1 hz3,
                Equiv.swap_apply_of_ne_of_ne hz0 hz2]
              exact hpre_out' (k - w₀.length) (by simp only [List.length_append] at hk; omega) z hzP'
          · intro k hk z hz0 hz1
            by_cases hkl : k ≤ w₀.length
            · rw [List.take_append, show k - w₀.length = 0 by omega, List.take_zero, List.append_nil]
              have h4le : cellDist z (permOfWalk p₀ (w₀.take k) z) ≤ 4 := by
                refine cellDist_permOfWalk_ball (c := p₂) (R := 2) (fun u hu => ?_) z
                rcases List.mem_cons.1 hu with hu_eq | hu'
                · rw [hu_eq]; exact hball0 p₀ List.mem_cons_self
                · exact hball0 u (List.mem_cons_of_mem _ (List.mem_of_mem_take hu'))
              omega
            · have hkge : w₀.length ≤ k := by omega
              have hk' : k - w₀.length ≤ w'.length := by simp only [List.length_append] at hk; omega
              rw [List.take_append, List.take_of_length_le hkge, permOfWalk_append, hend0, hperm0,
                Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
              by_cases hz3 : z = p₃
              · rw [hz3, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h4.hab.symm h4.hbc]
                have h4le := hpre_out' (k - w₀.length) hk' p₁ hp1_notP'
                have htri := cellDist_triangle p₃ p₁ (permOfWalk p₂ (w'.take (k - w₀.length)) p₁)
                omega
              · rw [Equiv.swap_apply_of_ne_of_ne hz1 hz3]
                by_cases hz2 : z = p₂
                · rw [hz2, Equiv.swap_apply_right]
                  have h4le := hpre_out' (k - w₀.length) hk' p₀ hp0_notP'
                  have htri := cellDist_triangle p₂ p₀ (permOfWalk p₂ (w'.take (k - w₀.length)) p₀)
                  omega
                · rw [Equiv.swap_apply_of_ne_of_ne hz0 hz2]
                  exact hpre_in' (k - w₀.length) hk' z hz2 hz3
          · intro u hu
            rcases List.mem_cons.1 hu with hu_eq | hu'
            · rw [hu_eq]; exact ⟨p₂, by simp [P'], hball0 p₀ List.mem_cons_self⟩
            · rcases List.mem_append.1 hu' with hu0 | hu1
              · exact ⟨p₂, by simp [P'], hball0 u (List.mem_cons_of_mem _ hu0)⟩
              · obtain ⟨p, hp, hd⟩ := hsupp' u (List.mem_cons_of_mem _ hu1)
                exact ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp), hd⟩
          · intro z
            rw [visitCount_append]
            have hvb : visitCount z w' ≤ 700 * nearCount 4 z P' := hvis' z
            by_cases hzp : cellDist z p₀ ≤ 4
            · have hnc : 1 + nearCount 4 z P' ≤ nearCount 4 z (p₀ :: p₁ :: P') := by
                change 1 + nearCount 4 z P' ≤
                  (if cellDist z p₀ ≤ 4 then 1 else 0) +
                    ((if cellDist z p₁ ≤ 4 then 1 else 0) + nearCount 4 z P')
                rw [if_pos hzp]
                split_ifs <;> omega
              have hv0 := visitCount_le_length z w₀
              have hmul := Nat.mul_le_mul_left 700 hnc
              omega
            · have hnot : z ∉ w₀ := by
                intro hzmem
                have d1 := hball0 z (List.mem_cons_of_mem _ hzmem)
                have htri := cellDist_triangle z p₂ p₀
                omega
              rw [visitCount_eq_zero_of_notMem hnot, zero_add]
              have hnc : nearCount 4 z P' ≤ nearCount 4 z (p₀ :: p₁ :: P') := by
                change nearCount 4 z P' ≤
                  (if cellDist z p₀ ≤ 4 then 1 else 0) +
                    ((if cellDist z p₁ ≤ 4 then 1 else 0) + nearCount 4 z P')
                split_ifs <;> omega
              have hmul := Nat.mul_le_mul_left 700 hnc
              omega

/-! ### Constructing the master 3-cycle walk `W⁺` -/

private lemma exists_approach_walk {l L₁ L₂ : ℕ} (hl : 3 ≤ l) (hL₁l : l ≤ L₁) (hL₁u : L₁ ≤ 2 * l)
    (hL₂l : l ≤ L₂) (hL₂u : L₂ ≤ 2 * l)
    (x s s' : CellPt L₁ L₂) (hxs : x ≠ s) (hxs' : x ≠ s') (hss' : s ≠ s') :
    ∃ L : List (CellPt L₁ L₂),
      IsCellWalk x L ∧
      L.length ≤ 2808 * l + 1401 ∧
      (∀ z ∈ x :: L, NearSeg 6 x s' z ∨ NearSeg 6 s' s z) ∧
      (∀ z, visitCount z (x :: L) ≤ 56703) ∧
      (∀ k ≤ L.length, ∀ z, z ≠ x → z ≠ s → cellDist z (permOfWalk x (L.take k) z) ≤ 8) ∧
      ((CellAdj (endOfWalk x L) (permOfWalk x L s) ∧
          CellAdj (permOfWalk x L s) (permOfWalk x L s')) ∨
        (CellAdj (endOfWalk x L) (permOfWalk x L s) ∧
          CellAdj (endOfWalk x L) (permOfWalk x L s'))) := by
  have hL₁ : 2 ≤ L₁ := by omega
  have hL₂ : 2 ≤ L₂ := by omega
  -- Stage 1a: x → s' along segWalk x s'
  let L1a := segWalk x s'
  have hL1a_w : IsCellWalk x L1a := segWalk_isCellWalk x s'
  have hL1a_end : endOfWalk x L1a = s' := segWalk_end x s'
  have hL1a_nd : (x :: L1a).Nodup := segWalk_nodup x s'
  have hL1a_len : L1a.length ≤ 4 * l := by
    have h1 : L1a.length = l1Dist x s' := segWalk_length x s'
    have h2 := l1Dist_le_add_dims x s'
    omega
  have hL1a_seg : ∀ z ∈ x :: L1a, NearSeg 1 x s' z := segWalk_nearSeg x s'
  let π1a := permOfWalk x L1a
  let s₁ := π1a s
  let s'₁ := π1a s'
  have hs₁_ne_s' : s₁ ≠ s' := by
    intro h
    have h0 : π1a x = s' := by rw [permOfWalk_start, hL1a_end]
    exact hxs (π1a.injective (h0.trans h.symm))
  have ds₁_s : cellDist s₁ s ≤ 1 := by
    rw [cellDist_comm]
    exact cellDist_permOfWalk_nodup hL1a_w hL1a_nd hxs.symm
  have ds'₁_s' : cellDist s'₁ s' ≤ 1 := by
    rw [cellDist_comm]
    exact cellDist_permOfWalk_nodup hL1a_w hL1a_nd hxs'.symm
  -- Stage 1b: s' → neighbor h₁ of s₁ along (segWalk s' s₁).dropLast
  let Q := segWalk s' s₁
  have hQ_w : IsCellWalk s' Q := segWalk_isCellWalk s' s₁
  have hQ_end : endOfWalk s' Q = s₁ := segWalk_end s' s₁
  have hQ_nd : (s' :: Q).Nodup := segWalk_nodup s' s₁
  have hQ_ne : Q ≠ [] := by
    intro h
    have : s' = s₁ := by rw [← hQ_end, h]; rfl
    exact hs₁_ne_s' this.symm
  have hQ_len : Q.length ≤ 4 * l := by
    have h1 : Q.length = l1Dist s' s₁ := segWalk_length s' s₁
    have h2 := l1Dist_le_add_dims s' s₁
    omega
  obtain ⟨hL1b_w, hL1b_adj, hs₁_notL1b, hL1b_nd, hL1b_len_lt, hL1b_sub⟩ :=
    dropLast_walk_spec hQ_ne hQ_w hQ_nd
  rw [hQ_end] at hL1b_adj hs₁_notL1b
  let L1b := Q.dropLast
  let h₁ := endOfWalk s' L1b
  have hL1b_seg : ∀ z ∈ s' :: L1b, NearSeg 2 s' s z := by
    intro z hz
    have hzQ : NearSeg 1 s' s₁ z := segWalk_nearSeg s' s₁ z (hL1b_sub z hz)
    have hsh := nearSeg_shift_ends hzQ (a := s') (b := s) (d₁ := 0) (d₂ := 1)
      (by simp [cellDist_self]) ds₁_s
    exact nearSeg_mono (by norm_num) hsh
  -- Combined Stage 1: W1 = L1a ++ L1b
  let W1 := L1a ++ L1b
  have hW1_w : IsCellWalk x W1 := by
    rw [isCellWalk_append, hL1a_end]; exact ⟨hL1a_w, hL1b_w⟩
  have hW1_end : endOfWalk x W1 = h₁ := by
    rw [endOfWalk_append, hL1a_end]
  have hW1_len : W1.length ≤ 8 * l := by
    simp only [W1, L1b, List.length_append]; omega
  let π₁ := permOfWalk x W1
  have hπ₁_eq : π₁ = permOfWalk s' L1b * π1a := by
    simp only [π₁, W1, permOfWalk_append, hL1a_end, π1a]
  have hπ₁_x : π₁ x = h₁ := by rw [permOfWalk_start, hW1_end]
  have hπ₁_s : π₁ s = s₁ := by
    rw [hπ₁_eq, Equiv.Perm.mul_apply]
    exact permOfWalk_apply_of_notMem hs₁_notL1b
  let s'₂ := π₁ s'
  have hW1_disp : ∀ k ≤ W1.length, ∀ z, z ≠ x → cellDist z (permOfWalk x (W1.take k) z) ≤ 2 := by
    intro k hk z hzx
    by_cases hkl : k ≤ L1a.length
    · dsimp only [W1]
      rw [List.take_append, show k - L1a.length = 0 by omega, List.take_zero, List.append_nil]
      have hnd_k : (x :: L1a.take k).Nodup := by
        simpa [List.take_succ_cons] using nodup_take hL1a_nd (k + 1)
      have h1 := cellDist_permOfWalk_nodup (isCellWalk_take hL1a_w k) hnd_k hzx
      omega
    · have hkge : L1a.length ≤ k := by omega
      dsimp only [W1]
      rw [List.take_append, List.take_of_length_le hkge, permOfWalk_append, hL1a_end,
        Equiv.Perm.mul_apply]
      have hd1 : cellDist z (π1a z) ≤ 1 := cellDist_permOfWalk_nodup hL1a_w hL1a_nd hzx
      have hne_s' : π1a z ≠ s' := by
        intro h
        have h0 : π1a x = s' := by rw [permOfWalk_start, hL1a_end]
        exact hzx (π1a.injective (h.trans h0.symm))
      have hnd_k : (s' :: L1b.take (k - L1a.length)).Nodup := by
        simpa [List.take_succ_cons] using nodup_take hL1b_nd (k - L1a.length + 1)
      have hd2 : cellDist (π1a z) (permOfWalk s' (L1b.take (k - L1a.length)) (π1a z)) ≤ 1 :=
        cellDist_permOfWalk_nodup (isCellWalk_take hL1b_w _) hnd_k hne_s'
      have htri := cellDist_triangle z (π1a z) (permOfWalk s' (L1b.take (k - L1a.length)) (π1a z))
      change cellDist z (permOfWalk s' (L1b.take (k - L1a.length)) (π1a z)) ≤ 2
      omega
  have ds'₂_s' : cellDist s'₂ s' ≤ 2 := by
    rw [cellDist_comm]
    have h := hW1_disp W1.length le_rfl s' hxs'.symm
    rwa [List.take_of_length_le le_rfl] at h
  have hh₁_ne_s₁ : h₁ ≠ s₁ := cellAdj_ne hL1b_adj
  have hh₁_ne_s'₂ : h₁ ≠ s'₂ := by
    intro h; exact hxs' (π₁.injective (hπ₁_x.trans h))
  have hs₁_ne_s'₂ : s₁ ≠ s'₂ := by
    intro h; exact hss' (π₁.injective (hπ₁_s.trans h))
  -- Stage 2: Build simple path R = segWalk s₁ s'₂ and align (hole, s) at its start
  let R := segWalk s₁ s'₂
  have hR_w : IsCellWalk s₁ R := segWalk_isCellWalk s₁ s'₂
  have hR_end : endOfWalk s₁ R = s'₂ := segWalk_end s₁ s'₂
  have hR_nd : (s₁ :: R).Nodup := segWalk_nodup s₁ s'₂
  have hR_len : R.length ≤ 4 * l := by
    have h1 : R.length = l1Dist s₁ s'₂ := segWalk_length s₁ s'₂
    have h2 := l1Dist_le_add_dims s₁ s'₂
    omega
  have hR_ne : R ≠ [] := by
    intro h
    have : s₁ = s'₂ := by rw [← hR_end, h]; rfl
    exact hs₁_ne_s'₂ this
  have hR_seg : ∀ z ∈ s₁ :: R, NearSeg 3 s' s z := by
    intro z hz
    have hzR : NearSeg 1 s₁ s'₂ z := segWalk_nearSeg s₁ s'₂ z hz
    have hsh := nearSeg_shift_ends hzR (a := s) (b := s') (d₁ := 1) (d₂ := 2) ds₁_s ds'₂_s'
    exact nearSeg_symm (nearSeg_mono (by norm_num) hsh)
  have hh₁_seg : NearSeg 4 s' s h₁ := by
    have h1 := hR_seg s₁ List.mem_cons_self
    have h2 := nearSeg_of_cellDist h1 (cellDist_le_one_of_adj hL1b_adj)
    exact nearSeg_mono (by norm_num) h2
  -- Extract L2a and aligned path P = p₀ :: p₁ :: rest
  have hex_align : ∃ (L2a : List (CellPt L₁ L₂)) (p₀ p₁ : CellPt L₁ L₂) (rest : List (CellPt L₁ L₂)),
      IsCellWalk h₁ L2a ∧
      L2a.length ≤ 1 ∧
      endOfWalk h₁ L2a = p₀ ∧
      permOfWalk h₁ L2a s₁ = p₁ ∧
      permOfWalk h₁ L2a s'₂ = endOfWalk p₀ (p₁ :: rest) ∧
      (∀ k ≤ L2a.length, ∀ z, z ≠ h₁ → z ≠ s₁ → permOfWalk h₁ (L2a.take k) z = z) ∧
      (∀ z ∈ h₁ :: L2a, NearSeg 4 s' s z) ∧
      rest ≠ [] ∧
      (p₀ :: p₁ :: rest).length ≤ 4 * l + 2 ∧
      (p₀ :: p₁ :: rest).Nodup ∧
      IsCellWalk p₀ (p₁ :: rest) ∧
      (∀ p ∈ p₀ :: p₁ :: rest, NearSeg 4 s' s p) := by
    cases hReq : R with
    | nil => exact absurd hReq hR_ne
    | cons r₀ rtail =>
      by_cases hhr : h₁ = r₀
      · -- L2a = [s₁], P = s₁ :: r₀ :: rtail
        have hrt_ne : rtail ≠ [] := by
          intro hnil
          have : r₀ = s'₂ := by rw [← hR_end, hReq, hnil]; rfl
          exact hh₁_ne_s'₂ (hhr.trans this)
        refine ⟨[s₁], s₁, r₀, rtail, ⟨hL1b_adj, trivial⟩, le_rfl, rfl, ?_, ?_, ?_, ?_,
          hrt_ne, ?_, ?_, ?_, ?_⟩
        · simp [permOfWalk, Equiv.swap_apply_right, hhr]
        · rw [show endOfWalk s₁ (r₀ :: rtail) = s'₂ by rw [← hReq, hR_end]]
          simp only [permOfWalk, one_mul]
          exact Equiv.swap_apply_of_ne_of_ne hh₁_ne_s'₂.symm hs₁_ne_s'₂.symm
        · intro k hk z hzh hzs
          cases k with
          | zero => simp [permOfWalk]
          | succ k =>
            simp [permOfWalk, Equiv.swap_apply_of_ne_of_ne hzh hzs]
        · intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with hz_eq | hz_eq | h0
          · rw [hz_eq]; exact hh₁_seg
          · rw [hz_eq]; exact nearSeg_mono (by norm_num) (hR_seg s₁ List.mem_cons_self)
          · cases h0
        · rw [hReq] at hR_len
          simp only [List.length_cons] at hR_len ⊢; omega
        · rw [← hReq]; exact hR_nd
        · rw [← hReq]; exact hR_w
        · intro p hp
          rw [← hReq] at hp
          exact nearSeg_mono (by norm_num) (hR_seg p hp)
      · -- L2a = [], P = h₁ :: s₁ :: r₀ :: rtail
        have hh₁_notR : h₁ ∉ s₁ :: R := by
          rw [hReq]
          intro hm
          simp only [List.mem_cons] at hm
          rcases hm with hm1 | hm2 | hm'
          · exact hh₁_ne_s₁ hm1
          · exact hhr hm2
          · have hgt := segWalk_tail_l1Dist_gt_one hReq h₁ hm'
            have h1 : l1Dist s₁ h₁ = 1 := l1Dist_of_adj (cellAdj_symm hL1b_adj)
            omega
        refine ⟨[], h₁, s₁, r₀ :: rtail, trivial, Nat.zero_le _, rfl, by simp [permOfWalk],
          ?_, ?_, ?_, List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩
        · simp only [permOfWalk, Equiv.Perm.one_apply]
          change s'₂ = endOfWalk s₁ (r₀ :: rtail)
          rw [← hReq, hR_end]
        · intro k _ z _ _; simp [permOfWalk]
        · intro z hz
          simp only [List.mem_singleton] at hz
          rw [hz]; exact hh₁_seg
        · rw [hReq] at hR_len
          simp only [List.length_cons] at hR_len ⊢; omega
        · rw [← hReq, List.nodup_cons]
          exact ⟨hh₁_notR, hR_nd⟩
        · rw [← hReq]
          exact ⟨hL1b_adj, hR_w⟩
        · intro p hp
          rcases List.mem_cons.1 hp with hp_eq | hp'
          · rw [hp_eq]; exact hh₁_seg
          · rw [← hReq] at hp'
            exact nearSeg_mono (by norm_num) (hR_seg p hp')
  obtain ⟨L2a, p₀, p₁, rest, hL2a_w, hL2a_len, hL2a_end, hL2a_s, hL2a_s', hL2a_fix,
    hL2a_seg, hrest_ne, hP_len, hP_nd, hP_w, hP_seg⟩ := hex_align
  -- Run dragWalk on P = p₀ :: p₁ :: rest
  let P := p₀ :: p₁ :: rest
  let L2b := dragWalk hL₁ hL₂ P
  obtain ⟨hL2b_w, hL2b_len, hL2b_adj, _, _, _, hL2b_pre, hL2b_supp, hL2b_vis⟩ :=
    dragWalk_spec hL₁ hL₂ P.length p₀ p₁ rest rfl hrest_ne hP_nd hP_w
  -- Combine L = W1 ++ L2a ++ L2b
  let L := W1 ++ L2a ++ L2b
  have hL12a_w : IsCellWalk x (W1 ++ L2a) := by
    rw [isCellWalk_append, hW1_end]; exact ⟨hW1_w, hL2a_w⟩
  have hL12a_end : endOfWalk x (W1 ++ L2a) = p₀ := by
    rw [endOfWalk_append, hW1_end, hL2a_end]
  have hL12a_perm_s : permOfWalk x (W1 ++ L2a) s = p₁ := by
    rw [permOfWalk_append, hW1_end, Equiv.Perm.mul_apply]
    change permOfWalk h₁ L2a (π₁ s) = p₁
    rw [hπ₁_s, hL2a_s]
  have hL12a_perm_s' : permOfWalk x (W1 ++ L2a) s' = endOfWalk p₀ (p₁ :: rest) := by
    rw [permOfWalk_append, hW1_end, Equiv.Perm.mul_apply]
    exact hL2a_s'
  refine ⟨L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [L]
    rw [isCellWalk_append, hL12a_end]
    exact ⟨hL12a_w, hL2b_w⟩
  · simp only [L, List.length_append]
    have : L2b.length ≤ 700 * (4 * l + 2) := hL2b_len.trans (Nat.mul_le_mul_left 700 hP_len)
    omega
  · intro z hz
    rcases List.mem_cons.1 hz with hz_eq | hz'
    · rw [hz_eq]; left; exact nearSeg_mono (by norm_num) (hL1a_seg x List.mem_cons_self)
    · simp only [L, W1, List.mem_append] at hz'
      rcases hz' with ((hz1a | hz1b) | hz2a) | hz2b
      · left; exact nearSeg_mono (by norm_num) (hL1a_seg z (List.mem_cons_of_mem _ hz1a))
      · right; exact nearSeg_mono (by norm_num) (hL1b_seg z (List.mem_cons_of_mem _ hz1b))
      · right; exact nearSeg_mono (by norm_num) (hL2a_seg z (List.mem_cons_of_mem _ hz2a))
      · right
        obtain ⟨p, hp, hd⟩ := hL2b_supp z (List.mem_cons_of_mem _ hz2b)
        exact nearSeg_mono (by norm_num) (nearSeg_of_cellDist (hP_seg p hp) hd)
  · intro z
    have hv1 : visitCount z (x :: W1) ≤ 2 := by
      change visitCount z ((x :: L1a) ++ L1b) ≤ 2
      rw [visitCount_append]
      have ha := visitCount_le_one_of_nodup (u := z) hL1a_nd
      have hb : visitCount z L1b ≤ 1 := by
        have h := visitCount_le_one_of_nodup (u := z) hL1b_nd
        simp only [visitCount] at h
        dsimp only [L1b]
        split_ifs at h <;> omega
      omega
    have hv2a : visitCount z L2a ≤ 1 := (visitCount_le_length z L2a).trans hL2a_len
    have hv2b : visitCount z L2b ≤ 56700 :=
      (hL2b_vis z).trans ((Nat.mul_le_mul_left 700 (nearCount_le_ball 4 z hP_nd)).trans (by norm_num))
    have heq : x :: L = (x :: W1) ++ L2a ++ L2b := by simp [L]
    rw [heq, visitCount_append, visitCount_append]
    omega
  · intro k hk z hzx hzs
    have h12a_disp : ∀ j ≤ (W1 ++ L2a).length,
        cellDist z (permOfWalk x ((W1 ++ L2a).take j) z) ≤ 2 := by
      intro j hj
      by_cases hjl : j ≤ W1.length
      · rw [List.take_append, show j - W1.length = 0 by omega, List.take_zero, List.append_nil]
        exact hW1_disp j hjl z hzx
      · have hjge : W1.length ≤ j := by omega
        rw [List.take_append, List.take_of_length_le hjge, permOfWalk_append, hW1_end,
          Equiv.Perm.mul_apply]
        have hne_h1 : π₁ z ≠ h₁ := fun h => hzx (π₁.injective (h.trans hπ₁_x.symm))
        have hne_s1 : π₁ z ≠ s₁ := fun h => hzs (π₁.injective (h.trans hπ₁_s.symm))
        have hfix_j := hL2a_fix (j - W1.length) (by simp only [List.length_append] at hj; omega)
          (π₁ z) hne_h1 hne_s1
        change cellDist z (permOfWalk h₁ (L2a.take (j - W1.length)) (π₁ z)) ≤ 2
        rw [hfix_j]
        have h := hW1_disp W1.length le_rfl z hzx
        rwa [List.take_of_length_le le_rfl] at h
    by_cases hkl : k ≤ (W1 ++ L2a).length
    · dsimp only [L]
      rw [List.take_append, show k - (W1 ++ L2a).length = 0 by omega,
        List.take_zero, List.append_nil]
      have := h12a_disp k hkl
      omega
    · have hkge : (W1 ++ L2a).length ≤ k := by omega
      dsimp only [L]
      rw [List.take_append, List.take_of_length_le hkge, permOfWalk_append, hL12a_end,
        Equiv.Perm.mul_apply]
      let w := permOfWalk x (W1 ++ L2a) z
      have hzw : cellDist z w ≤ 2 := by
        have h := h12a_disp (W1 ++ L2a).length le_rfl
        rwa [List.take_of_length_le le_rfl] at h
      have hw_ne0 : w ≠ p₀ := by
        intro h
        have h0 : permOfWalk x (W1 ++ L2a) x = p₀ := by rw [permOfWalk_start, hL12a_end]
        exact hzx ((permOfWalk x (W1 ++ L2a)).injective (h.trans h0.symm))
      have hw_ne1 : w ≠ p₁ := by
        intro h
        exact hzs ((permOfWalk x (W1 ++ L2a)).injective (h.trans hL12a_perm_s.symm))
      have hd6 : cellDist w (permOfWalk p₀ (L2b.take (k - (W1 ++ L2a).length)) w) ≤ 6 :=
        hL2b_pre (k - (W1 ++ L2a).length)
          (by change k - (W1 ++ L2a).length ≤ L2b.length
              simp only [L, List.length_append] at hk ⊢; omega) w hw_ne0 hw_ne1
      have htri := cellDist_triangle z w (permOfWalk p₀ (L2b.take (k - (W1 ++ L2a).length)) w)
      change cellDist z (permOfWalk p₀ (L2b.take (k - (W1 ++ L2a).length)) w) ≤ 8
      omega
  · have hL_end : endOfWalk x L = endOfWalk p₀ L2b := by
      dsimp only [L]
      rw [endOfWalk_append, hL12a_end]
    have hL_ps : permOfWalk x L s = permOfWalk p₀ L2b p₁ := by
      dsimp only [L]
      rw [permOfWalk_append, hL12a_end, Equiv.Perm.mul_apply, hL12a_perm_s]
    have hL_ps' : permOfWalk x L s' = permOfWalk p₀ L2b (endOfWalk p₀ (p₁ :: rest)) := by
      dsimp only [L]
      rw [permOfWalk_append, hL12a_end, Equiv.Perm.mul_apply, hL12a_perm_s']
    rw [hL_end, hL_ps, hL_ps']
    exact hL2b_adj

private lemma exists_master_walk {l L₁ L₂ : ℕ} (hl : 3 ≤ l) (hL₁l : l ≤ L₁) (hL₁u : L₁ ≤ 2 * l)
    (hL₂l : l ≤ L₂) (hL₂u : L₂ ≤ 2 * l)
    (x s s' : CellPt L₁ L₂) (hxs : x ≠ s) (hxs' : x ≠ s') (hss' : s ≠ s') :
    ∃ (u : CellPt L₁ L₂) (W : List (CellPt L₁ L₂)),
      u ≠ x ∧ u ≠ s ∧ u ≠ s' ∧
      cellDist u s' ≤ 19 ∧
      IsCellWalk x W ∧
      endOfWalk x W = x ∧
      permOfWalk x W = cycle3 s s' u ∧
      W.length ≤ 6616 * l ∧
      (∀ z ∈ x :: W, NearSeg 8 x s' z ∨ NearSeg 8 s' s z) ∧
      (∀ z, visitCount z (x :: W) ≤ 113482) ∧
      (∀ k ≤ W.length, ∀ z, z ≠ x → z ≠ s → z ≠ u →
        cellDist z (permOfWalk x (W.take k) z) ≤ 27) := by
  have hL₁ : 2 ≤ L₁ := by omega
  have hL₂ : 2 ≤ L₂ := by omega
  obtain ⟨L, hLw, hLlen, hLseg, hLvis, hLdisp, hLadj⟩ :=
    exists_approach_walk hl hL₁l hL₁u hL₂l hL₂u x s s' hxs hxs' hss'
  let π := permOfWalk x L
  let h := endOfWalk x L
  let a := π s
  let b := π s'
  have hπx : π x = h := permOfWalk_start x L
  have hha : h ≠ a := fun he => hxs (π.injective (hπx.trans he))
  have hhb : h ≠ b := fun he => hxs' (π.injective (hπx.trans he))
  have hab : a ≠ b := fun he => hss' (π.injective he)
  have hM_ex : ∃ c : CellPt L₁ L₂, c ≠ h ∧ c ≠ a ∧ c ≠ b ∧ cellDist c b ≤ 3 ∧
      HasCycle3 h a b c 2 76 := by
    change (CellAdj h a ∧ CellAdj a b) ∨ (CellAdj h a ∧ CellAdj h b) at hLadj
    rcases hLadj with ⟨eha, eab⟩ | ⟨eha, ehb⟩
    · obtain ⟨c, hch, hca, hcb, dch, hcyc⟩ := hasCycle3_of_chain2 hL₁ hL₂ eha eab hhb
      have dcb : cellDist c b ≤ 3 := by
        have h1 := cellDist_triangle c h b
        have h2 := cellDist_triangle h a b
        rw [cellDist_of_adj eha, cellDist_of_adj eab] at h2
        omega
      exact ⟨c, hch, hca, hcb, dcb, hcyc⟩
    · obtain ⟨c, hch, hca, hcb, dch, hcyc⟩ := hasCycle3_of_adj_both hL₁ hL₂ eha ehb hab
      have dcb : cellDist c b ≤ 3 := by
        have h1 := cellDist_triangle c h b
        rw [cellDist_of_adj ehb] at h1
        omega
      exact ⟨c, hch, hca, hcb, dcb, hcyc.mono (by omega) (by omega)⟩
  obtain ⟨c, hch, hca, hcb, dcb, M, hMw, hMend, hMlen, hMrad, hMperm⟩ := hM_ex
  dsimp only [h] at hMend hMperm
  let u := π⁻¹ c
  have hπu : π u = c := perm_apply_inv_self π c
  have hux : u ≠ x := fun he => hch (by rw [← hπu, he, hπx])
  have hus : u ≠ s := fun he => hca (by rw [← hπu, he])
  have hus' : u ≠ s' := fun he => hcb (by rw [← hπu, he])
  have hLdisp_end : ∀ z, z ≠ x → z ≠ s → cellDist z (π z) ≤ 8 := by
    intro z hzx hzs
    have := hLdisp L.length le_rfl z hzx hzs
    rwa [List.take_of_length_le le_rfl] at this
  have dus' : cellDist u s' ≤ 19 := by
    have du := hLdisp_end u hux hus
    have ds' : cellDist s' b ≤ 8 := hLdisp_end s' hxs'.symm hss'.symm
    rw [hπu] at du
    have h1 := cellDist_triangle u c s'
    have h2 := cellDist_triangle c b s'
    rw [cellDist_comm b s'] at h2
    omega
  let W := L ++ M ++ revWalk x L
  have hW_end : endOfWalk x W = x := by
    simp only [W, endOfWalk_append, hMend, endOfWalk_revWalk]
  have hW_perm : permOfWalk x W = cycle3 s s' u := by
    simp only [W, permOfWalk_append, endOfWalk_append, hMend, permOfWalk_revWalk, hMperm]
    rw [← mul_assoc]
    change π⁻¹ * cycle3 (π s) (π s') c * π = cycle3 s s' u
    rw [← hπu, conj_cycle3_right]
  refine ⟨u, W, hux, hus, hus', dus', ?_, hW_end, hW_perm, ?_, ?_, ?_, ?_⟩
  · dsimp only [W]
    rw [isCellWalk_append, isCellWalk_append, endOfWalk_append, hMend]
    exact ⟨⟨hLw, hMw⟩, isCellWalk_revWalk hLw⟩
  · simp only [W, List.length_append, length_revWalk]
    omega
  · intro z hz
    rcases List.mem_cons.1 hz with hz_eq | hz'
    · rw [hz_eq]
      rcases hLseg x List.mem_cons_self with h1 | h2
      · exact Or.inl (nearSeg_mono (by norm_num) h1)
      · exact Or.inr (nearSeg_mono (by norm_num) h2)
    · simp only [W, List.mem_append] at hz'
      rcases hz' with (hzL | hzM) | hzR
      · rcases hLseg z (List.mem_cons_of_mem _ hzL) with h1 | h2
        · exact Or.inl (nearSeg_mono (by norm_num) h1)
        · exact Or.inr (nearSeg_mono (by norm_num) h2)
      · have dzh := hMrad z (List.mem_cons_of_mem _ hzM)
        have hh_seg := hLseg h (endOfWalk_mem x L)
        rcases hh_seg with h1 | h2
        · exact Or.inl (nearSeg_mono (by norm_num) (nearSeg_of_cellDist h1 dzh))
        · exact Or.inr (nearSeg_mono (by norm_num) (nearSeg_of_cellDist h2 dzh))
      · rcases hLseg z (mem_of_mem_revWalk hzR) with h1 | h2
        · exact Or.inl (nearSeg_mono (by norm_num) h1)
        · exact Or.inr (nearSeg_mono (by norm_num) h2)
  · intro z
    have heq : x :: W = (x :: L) ++ M ++ revWalk x L := by simp [W]
    rw [heq, visitCount_append, visitCount_append]
    have hvL := hLvis z
    have hvM : visitCount z M ≤ 76 := (visitCount_le_length z M).trans hMlen
    have hvR : visitCount z (revWalk x L) ≤ 56703 := by
      have hrev : visitCount z (h :: revWalk x L) = visitCount z (x :: L) := by
        dsimp only [h]
        rw [cons_revWalk_eq_reverse, visitCount_reverse]
      have hle : visitCount z (revWalk x L) ≤ visitCount z (h :: revWalk x L) := by
        simp only [visitCount]; split_ifs <;> omega
      omega
    omega
  · intro k hk z hzx hzs hzu
    by_cases hk1 : k ≤ L.length
    · have htake : W.take k = L.take k := by
        dsimp only [W]
        rw [List.append_assoc, List.take_append, show k - L.length = 0 by omega,
          List.take_zero, List.append_nil]
      rw [htake]
      have := hLdisp k hk1 z hzx hzs
      omega
    · by_cases hk2 : k ≤ L.length + M.length
      · have hge1 : L.length ≤ k := by omega
        have htake : W.take k = L ++ M.take (k - L.length) := by
          simp only [W, List.take_append, List.length_append]
          rw [List.take_of_length_le hge1, show k - (L.length + M.length) = 0 by omega,
            List.take_zero, List.append_nil]
        rw [htake, permOfWalk_append, Equiv.Perm.mul_apply]
        have hd1 := hLdisp_end z hzx hzs
        have hd2 : cellDist (π z) (permOfWalk h (M.take (k - L.length)) (π z)) ≤ 4 := by
          refine cellDist_permOfWalk_ball (c := h) (R := 2) (fun v hv => ?_) (π z)
          rcases List.mem_cons.1 hv with hv_eq | hv'
          · rw [hv_eq]; simp [cellDist_self]
          · exact hMrad v (List.mem_cons_of_mem _ (List.mem_of_mem_take hv'))
        have htri := cellDist_triangle z (π z) (permOfWalk h (M.take (k - L.length)) (π z))
        change cellDist z (permOfWalk h (M.take (k - L.length)) (π z)) ≤ 27
        omega
      · have hge2 : L.length + M.length ≤ k := by omega
        set j := k - (L.length + M.length)
        have hj : j ≤ L.length := by
          simp only [W, List.length_append, length_revWalk] at hk; omega
        have htake : W.take k = (L ++ M) ++ (revWalk x L).take j := by
          change ((L ++ M) ++ revWalk x L).take k = (L ++ M) ++ (revWalk x L).take j
          rw [List.take_append, List.take_of_length_le (by rw [List.length_append]; exact hge2),
            List.length_append]
        rw [htake, permOfWalk_append, endOfWalk_append, hMend, permOfWalk_take_revWalk x L hj,
          permOfWalk_append]
        have hperm_eq :
            permOfWalk x (L.take (L.length - j)) * (permOfWalk x L)⁻¹ *
              (permOfWalk (endOfWalk x L) M * permOfWalk x L) =
            permOfWalk x (L.take (L.length - j)) * cycle3 s s' u := by
          rw [← hW_perm]
          simp only [W, permOfWalk_append, endOfWalk_append, hMend, permOfWalk_revWalk, mul_assoc]
        rw [hperm_eq, Equiv.Perm.mul_apply]
        by_cases hzs' : z = s'
        · rw [hzs', cycle3_apply_snd]
          have hd := hLdisp (L.length - j) (Nat.sub_le _ _) u hux hus
          have htri := cellDist_triangle s' u (permOfWalk x (L.take (L.length - j)) u)
          rw [cellDist_comm s' u] at htri
          omega
        · rw [cycle3_apply_other hzs hzs' hzu]
          have hd := hLdisp (L.length - j) (Nat.sub_le _ _) z hzx hzs
          omega

private lemma finset_map_cycle3_insert_notMem {α : Type*} [DecidableEq α]
    {s s' u : α} {B' : Finset α}
    (hss' : s ≠ s') (hsu : s ≠ u) (hs'u : s' ≠ u)
    (hsB : s ∉ B') (hs'B : s' ∉ B') (huB : u ∉ B') :
    (insert s B').map (cycle3 s s' u).toEmbedding = insert s' B' := by
  ext y
  simp only [Finset.mem_map, Finset.mem_insert, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨a, rfl | ha, rfl⟩
    · left; exact cycle3_apply_fst hss' hs'u
    · right
      have has : a ≠ s := fun h => hsB (h ▸ ha)
      have has' : a ≠ s' := fun h => hs'B (h ▸ ha)
      have hau : a ≠ u := fun h => huB (h ▸ ha)
      rwa [cycle3_apply_other has has' hau]
  · rintro (rfl | hy)
    · exact ⟨s, Or.inl rfl, cycle3_apply_fst hss' hs'u⟩
    · have hys : y ≠ s := fun h => hsB (h ▸ hy)
      have hys' : y ≠ s' := fun h => hs'B (h ▸ hy)
      have hyu : y ≠ u := fun h => huB (h ▸ hy)
      exact ⟨y, Or.inr hy, cycle3_apply_other hys hys' hyu⟩

private lemma finset_map_cycle3_inv_insert_mem {α : Type*} [DecidableEq α]
    {s s' u : α} {B' : Finset α}
    (hss' : s ≠ s') (hsu : s ≠ u) (hs'u : s' ≠ u)
    (hsB : s ∉ B') (hs'B : s' ∉ B') (huB : u ∈ B') :
    (insert s B').map (cycle3 s s' u)⁻¹.toEmbedding = insert s' B' := by
  rw [cycle3_inv]
  ext y
  simp only [Finset.mem_map, Finset.mem_insert, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨a, rfl | ha, rfl⟩
    · right; rwa [cycle3_apply_fst hsu hs'u.symm]
    · by_cases hau : a = u
      · rw [hau]; left; exact cycle3_apply_snd s u s'
      · right
        have has : a ≠ s := fun h => hsB (h ▸ ha)
        have has' : a ≠ s' := fun h => hs'B (h ▸ ha)
        rwa [cycle3_apply_other has hau has']
  · rintro (rfl | hy)
    · exact ⟨u, Or.inr huB, cycle3_apply_snd _ _ _⟩
    · by_cases hyu : y = u
      · rw [hyu]; exact ⟨s, Or.inl rfl, cycle3_apply_fst hsu hs'u.symm⟩
      · have hys : y ≠ s := fun h => hsB (h ▸ hy)
        have hys' : y ≠ s' := fun h => hs'B (h ▸ hy)
        exact ⟨y, Or.inr hy, cycle3_apply_other hys hyu hys'⟩

/-- **Lemma 4.3 (`h:lem:move`)**:
There is a universal constant `C : ℕ` (`1 ≤ C`) such that for every cell `[0, L₁) × [0, L₂)` with
`3 ≤ l ≤ L₁, L₂ ≤ 2 l`, and any distinct `x, s, s' ∈ D`, there is a family of label-graph paths
`P(B')` (for all `B' ⊆ D \ {x, s, s'}`) from `(x, insert s B')` to `(x, insert s' B')` satisfying:
1. Length: `(pathEdges (P B')).length ≤ C * l`,
2. Corridor: every vertex `(z, B̃) ∈ P B'` has `NearSeg C x s' z ∨ NearSeg C s' s z`,
3. Displacement: at every vertex `(z, B̃) ∈ P B'`, every `b ∈ B'` has `∃ w ∈ insert z B̃, cellDist b w ≤ C`,
4. Multiplicity: for every directed edge `e`, the number of `B' ⊆ D \ {x, s, s'}` with
   `e ∈ pathEdges (P B')` is at most `C`. -/
theorem lemma_4_3_move :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (l L₁ L₂ : ℕ), 3 ≤ l → l ≤ L₁ → L₁ ≤ 2 * l → l ≤ L₂ → L₂ ≤ 2 * l →
      ∀ (x s s' : CellPt L₁ L₂), x ≠ s → x ≠ s' → s ≠ s' →
      ∃ P : Finset (CellPt L₁ L₂) → List (LabelVertex L₁ L₂),
        (∀ B' : Finset (CellPt L₁ L₂), x ∉ B' → s ∉ B' → s' ∉ B' →
          IsLabelPath (x, insert s B') (x, insert s' B') (P B') ∧
          (pathEdges (P B')).length ≤ C * l ∧
          (∀ v ∈ P B', NearSeg (C : ℝ) x s' v.1 ∨ NearSeg (C : ℝ) s' s v.1) ∧
          (∀ v ∈ P B', ∀ b ∈ B', ∃ w ∈ insert v.1 v.2, cellDist b w ≤ C)) ∧
        (∀ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂,
          ((Finset.univ.filter fun B' : Finset (CellPt L₁ L₂) =>
            x ∉ B' ∧ s ∉ B' ∧ s' ∉ B' ∧ e ∈ pathEdges (P B')).card) ≤ C) := by
  refine ⟨300000, by omega, ?_⟩
  intro l L₁ L₂ hl hL₁l hL₁u hL₂l hL₂u x s s' hxs hxs' hss'
  obtain ⟨u, Wp, hux, hus, hus', dus', hWpw, hWpend, hWpperm, hWplen, hWpseg, hWpvis, hWpdisp⟩ :=
    exists_master_walk hl hL₁l hL₁u hL₂l hL₂u x s s' hxs hxs' hss'
  let Wm := revWalk x Wp
  have hWmw : IsCellWalk x Wm := by
    have := isCellWalk_revWalk hWpw; rwa [hWpend] at this
  have hWmend : endOfWalk x Wm = x := by
    have := endOfWalk_revWalk x Wp; rwa [hWpend] at this
  have hWmperm : permOfWalk x Wm = (cycle3 s s' u)⁻¹ := by
    have := permOfWalk_revWalk x Wp; rwa [hWpend, hWpperm] at this
  have hWmlen : Wm.length ≤ 6616 * l := by
    dsimp only [Wm]; rw [length_revWalk]; exact hWplen
  have hWmvis : ∀ z, visitCount z (x :: Wm) ≤ 113482 := by
    intro z
    have hrev : x :: Wm = (x :: Wp).reverse := by
      have := cons_revWalk_eq_reverse x Wp; rwa [hWpend] at this
    rw [hrev, visitCount_reverse]
    exact hWpvis z
  refine ⟨fun B' => traceWalk x (insert s B') (if u ∈ B' then Wm else Wp), ?_, ?_⟩
  · intro B' hxB hsB hs'B
    by_cases huB : u ∈ B'
    · simp only [if_pos huB]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hp := isLabelPath_traceWalk (B := insert s B') hWmw
        rw [hWmend, hWmperm,
          finset_map_cycle3_inv_insert_mem hss' hus.symm hus'.symm hsB hs'B huB] at hp
        exact hp
      · rw [length_pathEdges_traceWalk]; omega
      · intro v hv
        obtain ⟨k, _, h1, _⟩ := mem_traceWalk_iff hv
        have hmem : v.1 ∈ x :: Wm := by
          rw [h1]
          have hm := endOfWalk_mem x (Wm.take k)
          rcases List.mem_cons.1 hm with hm_eq | hm'
          · rw [hm_eq]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_of_mem_take hm')
        have hmemp : v.1 ∈ x :: Wp := by
          rcases List.mem_cons.1 hmem with hm_eq | hm'
          · rw [hm_eq]; exact List.mem_cons_self
          · exact mem_of_mem_revWalk hm'
        rcases hWpseg v.1 hmemp with hseg1 | hseg2
        · exact Or.inl (nearSeg_mono (by norm_num) hseg1)
        · exact Or.inr (nearSeg_mono (by norm_num) hseg2)
      · intro v hv b hb
        obtain ⟨k, hk, _, h2⟩ := mem_traceWalk_iff hv
        have hk' : k ≤ Wp.length := by dsimp only [Wm] at hk; rwa [length_revWalk] at hk
        refine ⟨permOfWalk x (Wm.take k) b, ?_, ?_⟩
        · apply Finset.mem_insert_of_mem
          rw [h2, Finset.mem_map]
          exact ⟨b, Finset.mem_insert_of_mem hb, rfl⟩
        · have hpt := permOfWalk_take_revWalk x Wp hk'
          rw [hWpend, hWpperm] at hpt
          change cellDist b (permOfWalk x ((revWalk x Wp).take k) b) ≤ 300000
          rw [hpt, Equiv.Perm.mul_apply, cycle3_inv]
          have hbx : b ≠ x := fun h => hxB (h ▸ hb)
          have hbs : b ≠ s := fun h => hsB (h ▸ hb)
          have hbs' : b ≠ s' := fun h => hs'B (h ▸ hb)
          by_cases hbu : b = u
          · rw [hbu, cycle3_apply_snd]
            have hd := hWpdisp (Wp.length - k) (Nat.sub_le _ _) s' hxs'.symm hss'.symm hus'.symm
            have htri := cellDist_triangle u s' (permOfWalk x (Wp.take (Wp.length - k)) s')
            omega
          · rw [cycle3_apply_other hbs hbu hbs']
            have hd := hWpdisp (Wp.length - k) (Nat.sub_le _ _) b hbx hbs hbu
            omega
    · simp only [if_neg huB]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hp := isLabelPath_traceWalk (B := insert s B') hWpw
        rw [hWpend, hWpperm,
          finset_map_cycle3_insert_notMem hss' hus.symm hus'.symm hsB hs'B huB] at hp
        exact hp
      · rw [length_pathEdges_traceWalk]; omega
      · intro v hv
        obtain ⟨k, _, h1, _⟩ := mem_traceWalk_iff hv
        have hmemp : v.1 ∈ x :: Wp := by
          rw [h1]
          have hm := endOfWalk_mem x (Wp.take k)
          rcases List.mem_cons.1 hm with hm_eq | hm'
          · rw [hm_eq]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_of_mem_take hm')
        rcases hWpseg v.1 hmemp with hseg1 | hseg2
        · exact Or.inl (nearSeg_mono (by norm_num) hseg1)
        · exact Or.inr (nearSeg_mono (by norm_num) hseg2)
      · intro v hv b hb
        obtain ⟨k, hk, _, h2⟩ := mem_traceWalk_iff hv
        refine ⟨permOfWalk x (Wp.take k) b, ?_, ?_⟩
        · apply Finset.mem_insert_of_mem
          rw [h2, Finset.mem_map]
          exact ⟨b, Finset.mem_insert_of_mem hb, rfl⟩
        · have hbx : b ≠ x := fun h => hxB (h ▸ hb)
          have hbs : b ≠ s := fun h => hsB (h ▸ hb)
          have hbu : b ≠ u := fun h => huB (h ▸ hb)
          have hd := hWpdisp k hk b hbx hbs hbu
          omega
  · intro e
    let Fp := (Finset.univ : Finset (Finset (CellPt L₁ L₂))).filter fun B' =>
      s ∉ B' ∧ e ∈ pathEdges (traceWalk x (insert s B') Wp)
    let Fm := (Finset.univ : Finset (Finset (CellPt L₁ L₂))).filter fun B' =>
      s ∉ B' ∧ e ∈ pathEdges (traceWalk x (insert s B') Wm)
    refine le_trans (Finset.card_le_card ?_) (le_trans (Finset.card_union_le Fp Fm) ?_)
    · intro B' hB'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB'
      rw [Finset.mem_union]
      by_cases huB : u ∈ B'
      · right
        simp only [if_pos huB] at hB'
        simp only [Fm, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hB'.2.1, hB'.2.2.2⟩
      · left
        simp only [if_neg huB] at hB'
        simp only [Fp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hB'.2.1, hB'.2.2.2⟩
    · have hc1 : Fp.card ≤ visitCount e.1.1 (x :: Wp) := card_filter_pathEdges_traceWalk_le x s Wp e
      have hc2 : Fm.card ≤ visitCount e.1.1 (x :: Wm) := card_filter_pathEdges_traceWalk_le x s Wm e
      have hv1 := hWpvis e.1.1
      have hv2 := hWmvis e.1.1
      omega

end SquareTJ.SingletsMove
