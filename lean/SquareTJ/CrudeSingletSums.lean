-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletDefs
import all SquareTJ.SingletsSmallSet
import all SquareTJ.SingletsMove
import Mathlib

/-!
# Sums over families of label paths (`SquareTJ.CrudeSinglet`)

* `path_family_bound`: the sum of the squared differences over a family of paths, by the number of
  the members of the family that use a given edge.
* `card_near_pairs_le`: for a given site `z` there are at most `C r l² |A|^(1/2)` pairs `(a, b)` with
  `a ∈ A` and `z` near the segment `[a, b]`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open SquareTJ.SingletsInside SquareTJ.SingletsMove SquareTJ.SingletsSmallSet
open scoped BigOperators Classical

variable {L₁ L₂ : ℕ}

lemma labelEdgeKin_nonneg (g : LabelVertex L₁ L₂ → ℂ) : 0 ≤ labelEdgeKin g := by
  unfold labelEdgeKin
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  split_ifs <;> positivity

lemma labelEdgeKin_eq (g : LabelVertex L₁ L₂ → ℂ) :
    labelEdgeKin g = ∑ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂,
      if LabelEdge e.1 e.2 then ‖g e.2 - g e.1‖ ^ 2 else 0 := by
  exact (Fintype.sum_prod_type (fun e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂ =>
    if LabelEdge e.1 e.2 then ‖g e.2 - g e.1‖ ^ 2 else 0)).symm

/-- The sum of the squared differences between the ends of the paths of a family. -/
theorem path_family_bound {ι : Type*} (I : Finset ι) (g : LabelVertex L₁ L₂ → ℂ)
    (Q : ι → Finset (CellPt L₁ L₂) → Prop) [∀ i B, Decidable (Q i B)]
    (v w : ι → Finset (CellPt L₁ L₂) → LabelVertex L₁ L₂)
    (P : ι → Finset (CellPt L₁ L₂) → List (LabelVertex L₁ L₂))
    (Λ C N : ℝ) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C)
    (hpath : ∀ i ∈ I, ∀ B, Q i B → IsLabelPath (v i B) (w i B) (P i B))
    (hlen : ∀ i ∈ I, ∀ B, Q i B → ((pathEdges (P i B)).length : ℝ) ≤ Λ)
    (hmult : ∀ i ∈ I, ∀ e, ∃ S : Finset (Finset (CellPt L₁ L₂)),
      (∀ B, Q i B → e ∈ pathEdges (P i B) → B ∈ S) ∧ (S.card : ℝ) ≤ C)
    (hcount : ∀ e, ∃ S : Finset ι,
      (∀ i ∈ I, ∀ B, Q i B → e ∈ pathEdges (P i B) → i ∈ S) ∧ (S.card : ℝ) ≤ N) :
    ∑ i ∈ I, ∑ B, (if Q i B then ‖g (w i B) - g (v i B)‖ ^ 2 else 0) ≤
      Λ * (C * N) * labelEdgeKin g := by
  obtain ⟨R, hR⟩ : ∃ R : ι → LabelVertex L₁ L₂ × LabelVertex L₁ L₂ → Finset (CellPt L₁ L₂) → Prop,
      ∀ i e B, R i e B ↔ (Q i B ∧ e ∈ pathEdges (P i B)) := ⟨_, fun _ _ _ => Iff.rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : LabelVertex L₁ L₂ × LabelVertex L₁ L₂ → ℝ,
      ∀ e, X e = if LabelEdge e.1 e.2 then ‖g e.2 - g e.1‖ ^ 2 else 0 := ⟨_, fun _ => rfl⟩
  have hX0 : ∀ e, 0 ≤ X e := fun e => by rw [hX]; split_ifs <;> positivity
  have h1 : ∀ i ∈ I, ∀ B, (if Q i B then ‖g (w i B) - g (v i B)‖ ^ 2 else 0) ≤
      Λ * ∑ e, if R i e B then X e else 0 := by
    intro i hi B
    by_cases hQ : Q i B
    · rw [ite_eq_left hQ]
      refine (norm_sub_sq_le_pathEdges_finset g (hpath i hi B hQ)).trans ?_
      refine mul_le_mul (hlen i hi B hQ) (le_of_eq ?_)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) hΛ
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun e he => ?_
      · ext e; simp [hQ, hR]
      · have he' : e ∈ pathEdges (P i B) := ((hR i e B).mp (Finset.mem_filter.mp he).2).2
        rw [hX, ite_eq_left (path_edges_props _ _ _ (hpath i hi B hQ) e he').1]
    · rw [ite_eq_right hQ]
      refine mul_nonneg hΛ (Finset.sum_nonneg fun e _ => ?_)
      split_ifs
      · exact hX0 e
      · exact le_rfl
  have h2 : ∑ i ∈ I, ∑ B, (if Q i B then ‖g (w i B) - g (v i B)‖ ^ 2 else 0) ≤
      Λ * ∑ e, ∑ i ∈ I, ∑ B, if R i e B then X e else 0 := by
    refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun B _ => h1 i hi B).trans
      (le_of_eq ?_)
    rw [Finset.sum_comm (s := Finset.univ) (t := I), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
  refine h2.trans ?_
  rw [mul_assoc, labelEdgeKin_eq]
  refine mul_le_mul_of_nonneg_left ?_ hΛ
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← hX e]
  have h3 : ∀ i ∈ I, ∑ B, (if R i e B then X e else 0) ≤
      if ∃ B, R i e B then C * X e else 0 := by
    intro i hi
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases h : ∃ B, R i e B
    · rw [ite_eq_left h]
      obtain ⟨S, hS1, hS2⟩ := hmult i hi e
      refine mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.mpr (Finset.card_le_card
        fun B hB => ?_)) hS2) (hX0 e)
      have hB' := (hR i e B).mp (Finset.mem_filter.mp hB).2
      exact hS1 B hB'.1 hB'.2
    · rw [ite_eq_right h, Finset.filter_eq_empty_iff.mpr fun B _ hB => h ⟨B, hB⟩]
      simp
  refine (Finset.sum_le_sum h3).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h4 : ((I.filter fun i => ∃ B, R i e B).card : ℝ) ≤ N := by
    obtain ⟨S, hS1, hS2⟩ := hcount e
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_)) hS2
    obtain ⟨hi1, B, hB⟩ := Finset.mem_filter.mp hi
    have hB' := (hR i e B).mp hB
    exact hS1 i hi1 B hB'.1 hB'.2
  calc _ ≤ N * (C * X e) := mul_le_mul_of_nonneg_right h4 (mul_nonneg hC (hX0 e))
    _ = C * N * X e := by ring

lemma card_cellPt (L₁ L₂ : ℕ) : (Finset.univ : Finset (CellPt L₁ L₂)).card = L₁ * L₂ := by
  simp [Fintype.card_prod, Fintype.card_fin]

lemma CellSize.pos {l : ℕ} (h : CellSize l L₁ L₂) : (0 : ℝ) < l :=
  Nat.cast_pos.mpr (by have := h.three; omega)

lemma CellSize.area_lo {l : ℕ} (h : CellSize l L₁ L₂) :
    (l : ℝ) ^ 2 ≤ ((L₁ * L₂ : ℕ) : ℝ) := by
  have : l * l ≤ L₁ * L₂ := Nat.mul_le_mul h.lo₁ h.lo₂
  calc (l : ℝ) ^ 2 = ((l * l : ℕ) : ℝ) := by push_cast; ring
    _ ≤ _ := by exact_mod_cast this

lemma CellSize.area_hi {l : ℕ} (h : CellSize l L₁ L₂) :
    ((L₁ * L₂ : ℕ) : ℝ) ≤ 4 * (l : ℝ) ^ 2 := by
  have : L₁ * L₂ ≤ (2 * l) * (2 * l) := Nat.mul_le_mul h.hi₁ h.hi₂
  calc ((L₁ * L₂ : ℕ) : ℝ) ≤ (((2 * l) * (2 * l) : ℕ) : ℝ) := by exact_mod_cast this
    _ = _ := by push_cast; ring

lemma CellSize.dist_le {l : ℕ} (h : CellSize l L₁ L₂) (x y : CellPt L₁ L₂) :
    cellDist x y ≤ 2 * l := by
  have h1 := x.1.isLt; have h2 := y.1.isLt; have h3 := x.2.isLt; have h4 := y.2.isLt
  have h5 := h.hi₁; have h6 := h.hi₂
  unfold cellDist
  omega

/-- For given `z` the pairs `(a, b)` with `a ∈ A` and `z` near `[a, b]`. -/
theorem card_near_pairs_le {l : ℕ} (h : CellSize l L₁ L₂) {r : ℝ} (hr : 1 ≤ r)
    (A : Finset (CellPt L₁ L₂)) (z : CellPt L₁ L₂) :
    ∑ a ∈ A, ((Finset.univ.filter fun b : CellPt L₁ L₂ => NearSeg r a b z).card : ℝ) ≤
      1152 * r * (l : ℝ) ^ 2 * Real.sqrt (A.card : ℝ) := by
  have hM : ((max L₁ L₂ : ℕ) : ℝ) ^ 2 ≤ 4 * (l : ℝ) ^ 2 := by
    have h1 : ((max L₁ L₂ : ℕ) : ℝ) ≤ 2 * (l : ℝ) := by
      have : max L₁ L₂ ≤ 2 * l := max_le h.hi₁ h.hi₂
      exact_mod_cast this
    have h0 : (0 : ℝ) ≤ ((max L₁ L₂ : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  calc _ ≤ ∑ a ∈ A, 72 * r * (l : ℝ) ^ 2 * (1 / (1 + (cellDist z a : ℝ))) := by
        refine Finset.sum_le_sum fun a _ => (card_nearSeg_le hr a z).trans ?_
        rw [mul_one_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith
    _ = 72 * r * (l : ℝ) ^ 2 * ∑ a ∈ A, (1 : ℝ) / (1 + (cellDist z a : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 72 * r * (l : ℝ) ^ 2 * (16 * Real.sqrt (A.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_cellDist_le_sqrt_card z A) (by positivity)
    _ = _ := by ring

theorem card_near_pairs_univ_le {l : ℕ} (h : CellSize l L₁ L₂) {r : ℝ} (hr : 1 ≤ r)
    (z : CellPt L₁ L₂) :
    ∑ a : CellPt L₁ L₂, ((Finset.univ.filter fun b : CellPt L₁ L₂ => NearSeg r a b z).card : ℝ) ≤
      2304 * r * (l : ℝ) ^ 3 := by
  refine (card_near_pairs_le h hr Finset.univ z).trans ?_
  have hs : Real.sqrt ((Finset.univ : Finset (CellPt L₁ L₂)).card : ℝ) ≤ 2 * (l : ℝ) := by
    rw [card_cellPt]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, h.area_hi.trans (le_of_eq (by ring))⟩
  calc _ ≤ 1152 * r * (l : ℝ) ^ 2 * (2 * (l : ℝ)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

lemma adj_symm {x y : CellPt L₁ L₂} (h : CellAdj x y) : CellAdj y x := by
  unfold CellAdj at h ⊢
  rcases h with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨Or.inr h1, h2.symm⟩
  · exact Or.inl ⟨Or.inl h1, h2.symm⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

lemma adj_ne {x y : CellPt L₁ L₂} (h : CellAdj x y) : x ≠ y := by
  rintro rfl
  unfold CellAdj at h
  omega

lemma adj_dist {x y : CellPt L₁ L₂} (h : CellAdj x y) : cellDist x y ≤ 1 := by
  unfold CellAdj at h
  unfold cellDist
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h2' : x.2.val = y.2.val := congrArg Fin.val h2
    omega
  · have h1' : x.1.val = y.1.val := congrArg Fin.val h1
    omega

lemma card_ball_le (z : CellPt L₁ L₂) (R : ℕ) :
    (Finset.univ.filter fun w : CellPt L₁ L₂ => cellDist z w ≤ R).card ≤ (2 * R + 1) ^ 2 := by
  let f : CellPt L₁ L₂ → ℤ × ℤ := fun s =>
    ((s.1.val : ℤ) - (z.1.val : ℤ), (s.2.val : ℤ) - (z.2.val : ℤ))
  have hinj : Function.Injective f := by
    intro a b hab
    simp only [f, Prod.mk.injEq, sub_left_inj] at hab
    ext
    · exact Int.ofNat.inj hab.1
    · exact Int.ofNat.inj hab.2
  have hsub : (Finset.univ.filter fun w : CellPt L₁ L₂ => cellDist z w ≤ R).image f ⊆
      Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
    have hd := (Finset.mem_filter.mp hs).2
    unfold cellDist at hd
    simp only [f, Finset.mem_product, Finset.mem_Icc]
    omega
  rw [← Finset.card_image_of_injective _ hinj]
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  rw [Finset.card_product, Int.card_Icc]
  have : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [this]; ring

lemma card_adj_le (z : CellPt L₁ L₂) :
    ((Finset.univ.filter fun w : CellPt L₁ L₂ => CellAdj z w).card : ℝ) ≤ 9 := by
  have h1 : (Finset.univ.filter fun w : CellPt L₁ L₂ => CellAdj z w).card ≤ (2 * 1 + 1) ^ 2 := by
    refine (Finset.card_le_card fun w hw => ?_).trans (card_ball_le z 1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_dist (Finset.mem_filter.mp hw).2⟩
  exact_mod_cast h1

/-- A hop does not change the number of the flipped sites. -/
lemma edge_card {v w : LabelVertex L₁ L₂} (h : LabelEdge v w) : w.2.card = v.2.card := by
  rw [h.2, hopFlipSet, Finset.card_map]

lemma path_card : ∀ (p : List (LabelVertex L₁ L₂)) (v w : LabelVertex L₁ L₂),
    IsLabelPath v w p → ∀ u ∈ p, u.2.card = v.2.card
  | [], _, _, _, _, hu => by simp at hu
  | [u₀], v, w, h, u, hu => by
    rw [List.mem_singleton.mp hu, h.1]
  | u₁ :: u₂ :: rest, v, w, h, u, hu => by
    obtain ⟨h1, h2, h3⟩ := h
    rcases List.mem_cons.mp hu with rfl | hu'
    · rw [h1]
    · rw [path_card (u₂ :: rest) u₂ w h3 u hu', edge_card h2, h1]

/-- Jensen's inequality for the difference to a mean. -/
lemma norm_sub_mean_sq_le {α : Type*} (S : Finset α) (hS : S.Nonempty) (a : ℂ) (u : α → ℂ) :
    ‖a - (1 / (S.card : ℂ)) * ∑ s ∈ S, u s‖ ^ 2 ≤
      (1 / (S.card : ℝ)) * ∑ s ∈ S, ‖a - u s‖ ^ 2 := by
  have hc : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hcC : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have h1 : a - (1 / (S.card : ℂ)) * ∑ s ∈ S, u s = (1 / (S.card : ℂ)) * ∑ s ∈ S, (a - u s) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [h1, norm_mul, mul_pow, norm_div, norm_one, Complex.norm_natCast]
  have h2 := norm_sum_sq_le S fun s => a - u s
  calc (1 / (S.card : ℝ)) ^ 2 * ‖∑ s ∈ S, (a - u s)‖ ^ 2
      ≤ (1 / (S.card : ℝ)) ^ 2 * ((S.card : ℝ) * ∑ s ∈ S, ‖a - u s‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by field_simp

end SquareTJ.CrudeSinglet
