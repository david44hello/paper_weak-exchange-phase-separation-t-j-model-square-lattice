-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletDefs
import all SquareTJ.SingletsSmallSet
import Mathlib

/-!
# Sums of path costs in one cell (`SquareTJ.CrudeSinglet.path_sum_le`)

A family of label paths with weights: if every edge lies near a bounded weighted number of the paths,
the sum of the squared differences between the ends is bounded by the energy of the edges.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open SquareTJ.SingletsInside SquareTJ.SingletsMove SquareTJ.SingletsSmallSet
open scoped BigOperators Classical

variable {L₁ L₂ : ℕ}

theorem path_sum_le {ι : Type*} (I : Finset ι) (wt : ι → ℝ) (hwt : ∀ i ∈ I, 0 ≤ wt i)
    (R : ι → Finset (CellPt L₁ L₂) → Prop)
    (v w : ι → Finset (CellPt L₁ L₂) → LabelVertex L₁ L₂)
    (P : ι → Finset (CellPt L₁ L₂) → List (LabelVertex L₁ L₂)) (len : ι → ℝ)
    (hlen : ∀ i ∈ I, 0 ≤ len i) (near : ι → CellPt L₁ L₂ → Prop) (C : ℕ) (A : ℝ)
    (hp : ∀ i ∈ I, ∀ B, R i B → IsLabelPath (v i B) (w i B) (P i B) ∧
      ((pathEdges (P i B)).length : ℝ) ≤ len i ∧ ∀ u ∈ P i B, near i u.1)
    (hm : ∀ i ∈ I, ∀ e, (Finset.univ.filter fun B => R i B ∧ e ∈ pathEdges (P i B)).card ≤ C)
    (hA : ∀ z, ∑ i ∈ I, (if near i z then wt i * len i else 0) ≤ A)
    (g : LabelVertex L₁ L₂ → ℂ) :
    ∑ i ∈ I, wt i * ∑ B : Finset (CellPt L₁ L₂),
        (if R i B then ‖g (w i B) - g (v i B)‖ ^ 2 else 0) ≤ C * A * labelEdgeKin g := by
  let E : LabelVertex L₁ L₂ × LabelVertex L₁ L₂ → ℝ := fun e =>
    if LabelEdge e.1 e.2 then ‖g e.2 - g e.1‖ ^ 2 else 0
  have hE0 : ∀ e, 0 ≤ E e := fun e => by simp only [E]; split_ifs <;> positivity
  have hkin : labelEdgeKin g = ∑ e, E e := by
    unfold labelEdgeKin
    exact (Fintype.sum_prod_type (fun e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂ => E e)).symm
  have h1 : ∀ i ∈ I, ∀ B, (if R i B then ‖g (w i B) - g (v i B)‖ ^ 2 else 0) ≤
      len i * ∑ e, (if R i B ∧ e ∈ pathEdges (P i B) then E e else 0) := by
    intro i hi B
    by_cases hR : R i B
    · obtain ⟨hpath, hl, _⟩ := hp i hi B hR
      simp only [hR, ite_true, true_and]
      refine (norm_sub_sq_le_pathEdges_finset g hpath).trans ?_
      have hs : ∑ e ∈ (pathEdges (P i B)).toFinset, ‖g e.2 - g e.1‖ ^ 2 =
          ∑ e, (if e ∈ pathEdges (P i B) then E e else 0) := by
        have hf : (pathEdges (P i B)).toFinset =
            Finset.univ.filter fun e => e ∈ pathEdges (P i B) := by ext e; simp
        rw [hf, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : e ∈ pathEdges (P i B)
        · have := (path_edges_props _ _ _ hpath e he).1
          simp only [E, this, he, ite_true]
        · simp only [he, ite_false]
      rw [hs]
      exact mul_le_mul_of_nonneg_right hl (Finset.sum_nonneg fun e _ => by
        split_ifs; exacts [hE0 e, le_rfl])
    · simp [hR]
  have h2 : ∀ i ∈ I, ∑ B : Finset (CellPt L₁ L₂),
      (if R i B then ‖g (w i B) - g (v i B)‖ ^ 2 else 0) ≤
      ∑ e, E e * (if near i e.1.1 then C * len i else 0) := by
    intro i hi
    refine (Finset.sum_le_sum fun B _ => h1 i hi B).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have hcst : ∑ B, (if R i B ∧ e ∈ pathEdges (P i B) then E e else 0) =
        ((Finset.univ.filter fun B => R i B ∧ e ∈ pathEdges (P i B)).card : ℝ) * E e := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases hB : R i B ∧ e ∈ pathEdges (P i B)
      · simp only [hB, and_self, ite_true]
      · simp only [hB, ite_false]
    rw [hcst]
    by_cases hn : near i e.1.1
    · rw [ite_eq_left hn]
      have hc : (((Finset.univ.filter fun B => R i B ∧ e ∈ pathEdges (P i B)).card : ℕ) : ℝ) ≤ C := by
        exact_mod_cast hm i hi e
      have := mul_le_mul_of_nonneg_right hc (hE0 e)
      have h3 := mul_le_mul_of_nonneg_left this (hlen i hi)
      linarith
    · have h0 : (Finset.univ.filter fun B => R i B ∧ e ∈ pathEdges (P i B)) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun B _ hB => hn ?_
        obtain ⟨_, _, h⟩ := hp i hi B hB.1
        exact h e.1 (mem_left_of_mem_pathEdges hB.2)
      rw [h0]; simp [hn]
  calc _ ≤ ∑ i ∈ I, wt i * ∑ e, E e * (if near i e.1.1 then C * len i else 0) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h2 i hi) (hwt i hi)
    _ = ∑ e, E e * (C * ∑ i ∈ I, (if near i e.1.1 then wt i * len i else 0)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ e, E e * (C * A) := Finset.sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA _) (Nat.cast_nonneg _)) (hE0 e)
    _ = _ := by rw [← Finset.sum_mul, hkin]; ring

/-! ### Coordinates -/

/-- The length of the cell in the direction `a`. -/
def side (L₁ L₂ : ℕ) (a : Fin 2) : ℕ := if a = 0 then L₁ else L₂

/-- The coordinate of a site in the direction `a`. -/
def co (a : Fin 2) (y : CellPt L₁ L₂) : ℕ := if a = 0 then y.1.val else y.2.val

/-- The site with the coordinate `j` on the line through `y` in the direction `a`. -/
def onL (a : Fin 2) (y : CellPt L₁ L₂) (j : ℕ) : CellPt L₁ L₂ :=
  if a = 0 then (⟨min j (L₁ - 1), by have := y.1.isLt; omega⟩, y.2)
  else (y.1, ⟨min j (L₂ - 1), by have := y.2.isLt; omega⟩)

lemma co_lt (a : Fin 2) (y : CellPt L₁ L₂) : co a y < side L₁ L₂ a := by
  fin_cases a
  · exact y.1.isLt
  · exact y.2.isLt

lemma pt_ext {y z : CellPt L₁ L₂} (a : Fin 2) (h : co a y = co a z)
    (h' : co (1 - a) y = co (1 - a) z) : y = z := by
  fin_cases a
  · exact Prod.ext (Fin.ext h) (Fin.ext h')
  · exact Prod.ext (Fin.ext h') (Fin.ext h)

lemma co_onL (a : Fin 2) (y : CellPt L₁ L₂) {j : ℕ} (hj : j < side L₁ L₂ a) :
    co a (onL a y j) = j := by
  fin_cases a
  · change min j (L₁ - 1) = j; change j < L₁ at hj; omega
  · change min j (L₂ - 1) = j; change j < L₂ at hj; omega

lemma co_onL' (a : Fin 2) (y : CellPt L₁ L₂) (j : ℕ) : co (1 - a) (onL a y j) = co (1 - a) y := by
  fin_cases a <;> rfl

lemma co_up (a : Fin 2) (y : CellPt L₁ L₂) :
    co a (up a y) = min (co a y + 1) (side L₁ L₂ a - 1) := by
  fin_cases a <;> rfl

lemma co_up' (a : Fin 2) (y : CellPt L₁ L₂) : co (1 - a) (up a y) = co (1 - a) y := by
  fin_cases a <;> rfl

lemma co_dn (a : Fin 2) (y : CellPt L₁ L₂) : co a (dn a y) = co a y - 1 := by
  fin_cases a <;> rfl

lemma co_dn' (a : Fin 2) (y : CellPt L₁ L₂) : co (1 - a) (dn a y) = co (1 - a) y := by
  fin_cases a <;> rfl

lemma cellDist_co (a : Fin 2) (x y : CellPt L₁ L₂) :
    cellDist x y = max (Int.natAbs ((co a x : ℤ) - co a y))
      (Int.natAbs ((co (1 - a) x : ℤ) - co (1 - a) y)) := by
  fin_cases a
  · rfl
  · exact max_comm _ _

lemma iso_co {b : ℕ} {B' : Finset (CellPt L₁ L₂)} {y : CellPt L₁ L₂} (h : Iso b B' y) (a : Fin 2) :
    2 * b ≤ co a y ∧ co a y + 2 * b < side L₁ L₂ a := by
  fin_cases a
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨h.2.2.1, h.2.2.2.1⟩

lemma nearSeg_co {C : ℕ} {x x' z : CellPt L₁ L₂} (h : NearSeg (C : ℝ) x x' z) (a : Fin 2) :
    co a z ≤ max (co a x) (co a x') + C ∧ min (co a x) (co a x') ≤ co a z + C := by
  obtain ⟨t, h0, h1, h2, h3⟩ := h
  have key : ∀ p q r : ℕ, |(r : ℝ) - ((1 - t) * (p : ℝ) + t * (q : ℝ))| ≤ C →
      r ≤ max p q + C ∧ min p q ≤ r + C := by
    intro p q r hr
    obtain ⟨hr1, hr2⟩ := abs_le.mp hr
    have hp1 : (p : ℝ) ≤ ((max p q : ℕ) : ℝ) := by exact_mod_cast le_max_left p q
    have hq1 : (q : ℝ) ≤ ((max p q : ℕ) : ℝ) := by exact_mod_cast le_max_right p q
    have hp2 : ((min p q : ℕ) : ℝ) ≤ p := by exact_mod_cast min_le_left p q
    have hq2 : ((min p q : ℕ) : ℝ) ≤ q := by exact_mod_cast min_le_right p q
    constructor
    · have : (r : ℝ) ≤ ((max p q : ℕ) : ℝ) + C := by nlinarith
      exact_mod_cast this
    · have : ((min p q : ℕ) : ℝ) ≤ (r : ℝ) + C := by nlinarith
      exact_mod_cast this
  fin_cases a
  · exact key _ _ _ h2
  · exact key _ _ _ h3

end SquareTJ.CrudeSinglet
