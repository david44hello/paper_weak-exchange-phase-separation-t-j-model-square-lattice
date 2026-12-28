-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletPathsMove
public import SquareTJ.CrudeSingletPathsLoop
import all SquareTJ.SingletsMove
import all SquareTJ.CrudeSingletPathsLoop
import Mathlib

/-!
# The hole moves and the flipped sites are the same at the end (`CrudeSinglet.HolePaths`)

[III, Lemma 8.1] for a rectangle. If the distance (number of steps) from `x` to `x'` is odd, the walk of
`exists_exactWalk` exchanges only the contents of `x` and `x'`, and both sites are not flipped. If it
is even, the hole first goes to a neighbor `w` of `x'` that is not flipped, and then to `x'`. If two
neighbors `w₁`, `w₂` of `x'` are flipped, the hole goes over `w₁`, and Lemma 4.3 brings the flipped spin
from `x` back to `w₁`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open SquareTJ.SingletsInside SquareTJ.SingletsMove
open scoped BigOperators Classical

/-! ### Joining two label paths -/

private def joinPath {α : Type*} : List α → List α → List α
  | [], Q => Q
  | a :: P, [] => a :: P
  | [_], b :: Q => b :: Q
  | a :: a' :: P, b :: Q => a :: joinPath (a' :: P) (b :: Q)

private lemma joinPath_nil {α : Type*} (P : List α) : joinPath P [] = P := by
  cases P <;> rfl

private lemma isLabelPath_head {L₁ L₂ : ℕ} {v w a : LabelVertex L₁ L₂}
    {P : List (LabelVertex L₁ L₂)} (h : IsLabelPath v w (a :: P)) : v = a := by
  cases P with
  | nil => exact h.1
  | cons b P => exact h.1

private lemma joinPath_head {α : Type*} (a b : α) (P Q : List α) (hab : P = [] → a = b) :
    ∃ R, joinPath (a :: P) (b :: Q) = a :: R := by
  cases P with
  | nil => exact ⟨Q, by rw [hab rfl]; rfl⟩
  | cons a' P => exact ⟨joinPath (a' :: P) (b :: Q), rfl⟩

private lemma isLabelPath_join {L₁ L₂ : ℕ} {v w u : LabelVertex L₁ L₂}
    {P Q : List (LabelVertex L₁ L₂)} (hP : IsLabelPath v w P) (hQ : IsLabelPath w u Q) :
    IsLabelPath v u (joinPath P Q) := by
  cases Q with
  | nil =>
    have hwu : w = u := hQ
    rw [joinPath_nil, ← hwu]; exact hP
  | cons b Q =>
    have hwb : w = b := isLabelPath_head hQ
    induction P generalizing v with
    | nil =>
      have hvw : v = w := hP
      rw [hvw]; exact hQ
    | cons a P ih =>
      cases P with
      | nil =>
        have h : v = a ∧ a = w := hP
        rw [h.1, h.2]; exact hQ
      | cons a' P =>
        obtain ⟨h1, h2, h3⟩ : v = a ∧ LabelEdge a a' ∧ IsLabelPath a' w (a' :: P) := hP
        have h4 := ih h3
        obtain ⟨R, hR⟩ := joinPath_head a' b P Q (fun hn => by
          subst hn
          exact (h3 : a' = a' ∧ a' = w).2.trans hwb)
        change IsLabelPath v u (a :: joinPath (a' :: P) (b :: Q))
        rw [hR] at h4 ⊢
        exact ⟨h1, h2, h4⟩

private lemma mem_joinPath {α : Type*} {P Q : List α} {z : α} (h : z ∈ joinPath P Q) :
    z ∈ P ∨ z ∈ Q := by
  induction P with
  | nil => exact Or.inr h
  | cons a P ih =>
    cases Q with
    | nil => exact Or.inl h
    | cons b Q =>
      cases P with
      | nil => exact Or.inr h
      | cons a' P =>
        rcases List.mem_cons.1 (h : z ∈ a :: joinPath (a' :: P) (b :: Q)) with h | h
        · exact Or.inl (by simp [h])
        · rcases ih h with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h

private lemma pathEdges_join {L₁ L₂ : ℕ} {v w u : LabelVertex L₁ L₂}
    {P Q : List (LabelVertex L₁ L₂)} (hP : IsLabelPath v w P) (hQ : IsLabelPath w u Q) :
    pathEdges (joinPath P Q) = pathEdges P ++ pathEdges Q := by
  cases Q with
  | nil => rw [joinPath_nil]; simp [pathEdges]
  | cons b Q =>
    have hwb : w = b := isLabelPath_head hQ
    induction P generalizing v with
    | nil => rfl
    | cons a P ih =>
      cases P with
      | nil => rfl
      | cons a' P =>
        obtain ⟨-, -, h3⟩ : v = a ∧ LabelEdge a a' ∧ IsLabelPath a' w (a' :: P) := hP
        have h4 := ih h3
        obtain ⟨R, hR⟩ := joinPath_head a' b P Q (fun hn => by
          subst hn
          exact (h3 : a' = a' ∧ a' = w).2.trans hwb)
        change pathEdges (a :: joinPath (a' :: P) (b :: Q)) = (a, a') :: pathEdges (a' :: P) ++ _
        rw [List.cons_append, ← h4, hR]
        rfl

/-! ### Label paths from one walk -/

private lemma card_filter_trace_le {L₁ L₂ : ℕ} (x : CellPt L₁ L₂) (W : List (CellPt L₁ L₂))
    (e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂) :
    ((Finset.univ : Finset (Finset (CellPt L₁ L₂))).filter fun B =>
      e ∈ pathEdges (traceWalk x B W)).card ≤ visitCount e.1.1 (x :: W) := by
  let S := (Finset.univ : Finset (Fin W.length)).filter
    (fun k => endOfWalk x (W.take k.val) = e.1.1)
  let g : Fin W.length → Finset (CellPt L₁ L₂) :=
    fun k => e.1.2.map (permOfWalk x (W.take k.val))⁻¹.toEmbedding
  have hsub : ((Finset.univ : Finset (Finset (CellPt L₁ L₂))).filter fun B =>
      e ∈ pathEdges (traceWalk x B W)) ⊆ S.image g := by
    intro B hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
    obtain ⟨k, hk, h1, h2⟩ := mem_pathEdges_traceWalk hB
    refine Finset.mem_image.2 ⟨⟨k, hk⟩, ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h1.symm
    · dsimp only [g]
      rw [h2, finset_map_perm_comp, inv_mul_cancel, finset_map_perm_one]
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (card_filter_endOfWalk_take_le x e.1.1 W))

private lemma trace_disp {L₁ L₂ : ℕ} {x b : CellPt L₁ L₂} {W : List (CellPt L₁ L₂)}
    {B : Finset (CellPt L₁ L₂)} {v : LabelVertex L₁ L₂} {c : ℕ} (hv : v ∈ traceWalk x B W)
    (hb : b ∈ B) (h : ∀ k ≤ W.length, cellDist b (permOfWalk x (W.take k) b) ≤ c) :
    ∃ w ∈ insert v.1 v.2, cellDist b w ≤ c := by
  obtain ⟨k, hk, -, h2⟩ := mem_traceWalk_iff hv
  refine ⟨permOfWalk x (W.take k) b, ?_, h k hk⟩
  apply Finset.mem_insert_of_mem
  rw [h2, Finset.mem_map]
  exact ⟨b, hb, rfl⟩

private lemma trace_mem_walk {L₁ L₂ : ℕ} {x : CellPt L₁ L₂} {W : List (CellPt L₁ L₂)}
    {B : Finset (CellPt L₁ L₂)} {v : LabelVertex L₁ L₂} (hv : v ∈ traceWalk x B W) :
    v.1 ∈ x :: W := by
  obtain ⟨k, _, h1, _⟩ := mem_traceWalk_iff hv
  rw [h1]
  rcases List.mem_cons.1 (endOfWalk_mem x (W.take k)) with h | h
  · rw [h]; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_of_mem_take h)

private lemma map_swap_of_notMem {α : Type*} [DecidableEq α] {a b : α} {B : Finset α}
    (ha : a ∉ B) (hb : b ∉ B) : B.map (Equiv.swap a b).toEmbedding = B := by
  ext z
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h1 : y ≠ a := by rintro rfl; exact ha hy
    have h2 : y ≠ b := by rintro rfl; exact hb hy
    rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · intro hz
    exact ⟨z, hz, Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hz)) (fun h => hb (h ▸ hz))⟩

private lemma map_swap_of_mem {α : Type*} [DecidableEq α] {a b : α} {B : Finset α}
    (ha : a ∉ B) (hb : b ∈ B) :
    B.map (Equiv.swap a b).toEmbedding = insert a (B.erase b) := by
  ext z
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨y, hy, rfl⟩
    by_cases hyb : y = b
    · left; rw [hyb, Equiv.swap_apply_right]
    · right
      have hya : y ≠ a := by rintro rfl; exact ha hy
      rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
      exact ⟨hyb, hy⟩
  · rintro (rfl | ⟨hzb, hz⟩)
    · exact ⟨b, hb, Equiv.swap_apply_right _ _⟩
    · exact ⟨z, hz, Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hz)) hzb⟩

/-! ### Neighbors and parity -/

private lemma exists_two_neighbors {L₁ L₂ : ℕ} (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (y : CellPt L₁ L₂) :
    ∃ w₁ w₂ : CellPt L₁ L₂, CellAdj w₁ y ∧ CellAdj w₂ y ∧ w₁ ≠ w₂ := by
  refine ⟨(shiftCoord hL₁ y.1, y.2), (y.1, shiftCoord hL₂ y.2), ?_, ?_, ?_⟩
  · exact Or.inl ⟨(shiftCoord_adj hL₁ y.1).symm, rfl⟩
  · exact Or.inr ⟨rfl, (shiftCoord_adj hL₂ y.2).symm⟩
  · intro h
    exact shiftCoord_ne hL₁ y.1 (congrArg Prod.fst h)

private lemma l1Dist_parity {L₁ L₂ : ℕ} {x w y : CellPt L₁ L₂} (h : CellAdj w y)
    (hev : l1Dist x y % 2 = 0) : l1Dist x w % 2 = 1 := by
  have hv := cellAdj_val h
  unfold l1Dist at hev ⊢
  omega

private lemma l1Dist_le_two_cellDist {L₁ L₂ : ℕ} (x y : CellPt L₁ L₂) :
    l1Dist x y ≤ 2 * cellDist x y := by
  unfold l1Dist cellDist
  omega

private lemma exactWalk_near {L₁ L₂ : ℕ} {x y : CellPt L₁ L₂} {W : List (CellPt L₁ L₂)}
    (hW : ExactWalk x y (segWalk x y) W) : ∀ u ∈ x :: W, NearSeg 3 x y u := by
  intro u hu
  obtain ⟨p, hp, hd⟩ := hW.near u hu
  have h := nearSeg_of_cellDist (segWalk_nearSeg x y p hp) hd
  exact nearSeg_mono (by norm_num) h

private lemma nearSeg_end {L₁ L₂ : ℕ} (x y : CellPt L₁ L₂) {r : ℝ} {z : CellPt L₁ L₂}
    (h : NearSeg r y y z) : NearSeg r x y z := by
  obtain ⟨t, -, -, h1, h2⟩ := h
  refine ⟨1, by norm_num, le_rfl, ?_, ?_⟩
  · convert h1 using 2; ring
  · convert h2 using 2; ring

private lemma exists_exact_seg {L₁ L₂ : ℕ} (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (x y : CellPt L₁ L₂)
    (hodd : l1Dist x y % 2 = 1) : ∃ W, ExactWalk x y (segWalk x y) W := by
  have h := exists_exactWalk hL₁ hL₂ x (segWalk x y) (segWalk_isCellWalk x y) (segWalk_nodup x y)
    (m := l1Dist x y / 2) (by rw [segWalk_length]; omega)
  rwa [segWalk_end] at h

/-- The walk to a neighbor `w` of `x'` and one more step. -/
private structure NextWalk {L₁ L₂ : ℕ} (x w x' : CellPt L₁ L₂) (V : List (CellPt L₁ L₂)) : Prop where
  walk : IsCellWalk x V
  fin : endOfWalk x V = x'
  perm : permOfWalk x V = Equiv.swap w x' * Equiv.swap x w
  len : V.length ≤ 10000 * (1 + cellDist x x')
  near : ∀ u ∈ x :: V, NearSeg 4 x x' u
  vis : ∀ z, visitCount z (x :: V) ≤ 60001
  disp : ∀ k ≤ V.length, ∀ z, z ≠ x → z ≠ w → z ≠ x' → cellDist z (permOfWalk x (V.take k) z) ≤ 7

private lemma exists_nextWalk {L₁ L₂ : ℕ} (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) {x w x' : CellPt L₁ L₂}
    (hadj : CellAdj w x') (hev : l1Dist x x' % 2 = 0) : ∃ V, NextWalk x w x' V := by
  obtain ⟨W, hW⟩ := exists_exact_seg hL₁ hL₂ x w (l1Dist_parity hadj hev)
  have hdw : cellDist w x' ≤ 1 := cellDist_le_one_of_adj hadj
  refine ⟨W ++ [x'], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isCellWalk_append, hW.fin]; exact ⟨hW.walk, hadj, trivial⟩
  · rw [endOfWalk_append]; rfl
  · rw [permOfWalk_append, hW.fin, hW.perm]
    change (1 * Equiv.swap w x') * _ = _
    rw [one_mul]
  · have h1 := hW.len
    rw [segWalk_length] at h1
    have h2 := l1Dist_le_two_cellDist x w
    have h3 := cellDist_triangle x x' w
    rw [cellDist_comm x' w] at h3
    rw [List.length_append, List.length_singleton]
    omega
  · intro u hu
    have hu' : u ∈ x :: W ∨ u = x' := by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hu ⊢
      tauto
    rcases hu' with hu | hu
    · have h := nearSeg_shift_ends (a := x) (b := x') (d₁ := 0) (d₂ := 1) (exactWalk_near hW u hu)
        (by rw [cellDist_self]) hdw
      exact nearSeg_mono (by norm_num) h
    · rw [hu]
      exact nearSeg_end x x' ⟨0, le_rfl, zero_le_one, by simp, by simp⟩
  · intro z
    have h1 := hW.vis z
    rw [← List.cons_append, visitCount_append]
    have h2 : visitCount z [x'] ≤ 1 := visitCount_le_length z [x']
    omega
  · intro k hk z hzx hzw hzx'
    by_cases hkW : k ≤ W.length
    · rw [List.take_append, Nat.sub_eq_zero_of_le hkW, List.take_zero, List.append_nil]
      exact hW.disp k hkW z hzx hzw
    · rw [List.length_append, List.length_singleton] at hk
      have hke : k = (W ++ [x']).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [hke, List.take_length, permOfWalk_append, hW.fin, hW.perm]
      change cellDist z (((1 * Equiv.swap w x') * Equiv.swap x w) z) ≤ 7
      rw [one_mul, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzw,
        Equiv.swap_apply_of_ne_of_ne hzw hzx', cellDist_self]
      omega

/-! ### The theorem -/

/-- **[III, Lemma 8.1]** on a rectangle, with the length bounded by the distance. -/
theorem holePaths : HolePaths := by
  obtain ⟨M, hM1, hmove⟩ := movePaths
  refine ⟨3 * M + 300000, by omega, ?_⟩
  intro l L₁ L₂ hsz x x'
  have hL₁ : 2 ≤ L₁ := by have := hsz.three; have := hsz.lo₁; omega
  have hL₂ : 2 ≤ L₂ := by have := hsz.three; have := hsz.lo₂; omega
  have hMR : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  by_cases hxx : x = x'
  · subst hxx
    refine ⟨fun B => [(x, B)], ?_, ?_⟩
    · intro B _ _
      refine ⟨⟨rfl, rfl⟩, by simp [pathEdges], ?_, ?_⟩
      · intro v hv
        rw [List.mem_singleton] at hv
        rw [hv]
        exact ⟨0, le_rfl, zero_le_one, by simp; positivity, by simp; positivity⟩
      · intro v hv b hb
        rw [List.mem_singleton] at hv
        exact ⟨b, Finset.mem_insert_of_mem (by rw [hv]; exact hb), by rw [cellDist_self]; omega⟩
    · intro e; simp [pathEdges]
  by_cases hodd : l1Dist x x' % 2 = 1
  · obtain ⟨W, hW⟩ := exists_exact_seg hL₁ hL₂ x x' hodd
    refine ⟨fun B => traceWalk x B W, ?_, ?_⟩
    · intro B hx hx'
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := isLabelPath_traceWalk (B := B) hW.walk
        rwa [hW.fin, hW.perm, map_swap_of_notMem hx hx'] at h
      · rw [length_pathEdges_traceWalk]
        have h1 := hW.len
        rw [segWalk_length] at h1
        have h2 := l1Dist_le_two_cellDist x x'
        nlinarith
      · intro v hv
        exact nearSeg_mono (by push_cast; linarith) (exactWalk_near hW _ (trace_mem_walk hv))
      · intro v hv b hb
        obtain ⟨w, hw, hd⟩ := trace_disp hv hb fun k hk =>
          hW.disp k hk b (fun h => hx (h ▸ hb)) (fun h => hx' (h ▸ hb))
        exact ⟨w, hw, hd.trans (by omega)⟩
    · intro e
      refine (Finset.card_le_card (t := Finset.univ.filter fun B =>
        e ∈ pathEdges (traceWalk x B W)) ?_).trans
          ((card_filter_trace_le x W e).trans ((hW.vis _).trans (by omega)))
      intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      exact hB.2.2
  have hev : l1Dist x x' % 2 = 0 := by omega
  obtain ⟨w₁, w₂, ha₁, ha₂, hw12⟩ := exists_two_neighbors hL₁ hL₂ x'
  have hxw : ∀ w, CellAdj w x' → x ≠ w := by
    rintro w hw rfl
    have h := l1Dist_parity (x := x) hw hev
    unfold l1Dist at h
    simp at h
  obtain ⟨V₁, hV₁⟩ := exists_nextWalk hL₁ hL₂ ha₁ hev
  obtain ⟨V₂, hV₂⟩ := exists_nextWalk hL₁ hL₂ ha₂ hev
  obtain ⟨P, hP, hPe⟩ := hmove l L₁ L₂ hsz x' x w₁ (Ne.symm hxx) (cellAdj_ne ha₁).symm (hxw w₁ ha₁)
  have d1 : cellDist w₁ x' ≤ 1 := cellDist_le_one_of_adj ha₁
  have d2 : cellDist w₂ x' ≤ 1 := cellDist_le_one_of_adj ha₂
  have d1' : cellDist x' w₁ ≤ 1 := by rw [cellDist_comm]; exact d1
  have d12 : cellDist w₁ w₂ ≤ 2 := by
    have h := cellDist_triangle w₁ x' w₂
    rw [cellDist_comm x' w₂] at h
    omega
  have dw1x : cellDist w₁ x ≤ 1 + cellDist x x' := by
    have h := cellDist_triangle w₁ x' x
    rw [cellDist_comm x' x] at h
    omega
  -- a path over a neighbor that is not flipped
  have hfree : ∀ (w : CellPt L₁ L₂) (V : List (CellPt L₁ L₂)), NextWalk x w x' V →
      ∀ B, x ∉ B → x' ∉ B → w ∉ B →
        IsLabelPath (x, B) (x', B) (traceWalk x B V) ∧
        (pathEdges (traceWalk x B V)).length ≤ (3 * M + 300000) * (1 + cellDist x x') ∧
        (∀ v ∈ traceWalk x B V, NearSeg ((3 * M + 300000 : ℕ) : ℝ) x x' v.1) ∧
        (∀ v ∈ traceWalk x B V, ∀ b ∈ B, ∃ w ∈ insert v.1 v.2,
          cellDist b w ≤ 3 * M + 300000) := by
    intro w V hV B hx hx' hw
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := isLabelPath_traceWalk (B := B) hV.walk
      rwa [hV.fin, hV.perm, ← finset_map_perm_comp, map_swap_of_notMem hx hw,
        map_swap_of_notMem hw hx'] at h
    · rw [length_pathEdges_traceWalk]
      exact hV.len.trans (Nat.mul_le_mul_right _ (by omega))
    · intro v hv
      exact nearSeg_mono (by push_cast; linarith) (hV.near _ (trace_mem_walk hv))
    · intro v hv b hb
      obtain ⟨u, hu, hd⟩ := trace_disp hv hb fun k hk =>
        hV.disp k hk b (fun h => hx (h ▸ hb)) (fun h => hw (h ▸ hb)) (fun h => hx' (h ▸ hb))
      exact ⟨u, hu, hd.trans (by omega)⟩
  refine ⟨fun B => if w₁ ∉ B then traceWalk x B V₁ else if w₂ ∉ B then traceWalk x B V₂
    else joinPath (traceWalk x B V₁) (P (B.erase w₁)), ?_, ?_⟩
  · intro B hx hx'
    by_cases h1 : w₁ ∉ B
    · simp only [ite_eq_left h1]
      exact hfree w₁ V₁ hV₁ B hx hx' h1
    · by_cases h2 : w₂ ∉ B
      · simp only [ite_eq_right h1, ite_eq_left h2]
        exact hfree w₂ V₂ hV₂ B hx hx' h2
      · simp only [ite_eq_right h1, ite_eq_right h2]
        rw [not_not] at h1 h2
        have hxE : x ∉ B.erase w₁ := fun h => hx (Finset.mem_of_mem_erase h)
        have hx'E : x' ∉ B.erase w₁ := fun h => hx' (Finset.mem_of_mem_erase h)
        obtain ⟨hp1, hp2, hp3, hp4⟩ := hP (B.erase w₁) hx'E hxE (Finset.notMem_erase _ _)
        rw [Finset.insert_erase h1] at hp1
        have ht : IsLabelPath (x, B) (x', insert x (B.erase w₁)) (traceWalk x B V₁) := by
          have h := isLabelPath_traceWalk (B := B) hV₁.walk
          rwa [hV₁.fin, hV₁.perm, ← finset_map_perm_comp, map_swap_of_mem hx h1,
            map_swap_of_notMem (a := w₁) (b := x')] at h
          · simp only [Finset.mem_insert, not_or]
            exact ⟨(hxw w₁ ha₁).symm, Finset.notMem_erase _ _⟩
          · simp only [Finset.mem_insert, not_or]
            exact ⟨Ne.symm hxx, hx'E⟩
        refine ⟨isLabelPath_join ht hp1, ?_, ?_, ?_⟩
        · rw [pathEdges_join ht hp1, List.length_append, length_pathEdges_traceWalk]
          have h3 := hV₁.len
          have h4 : M * (1 + cellDist x' w₁ + cellDist w₁ x) ≤ M * (3 * (1 + cellDist x x')) :=
            Nat.mul_le_mul_left _ (by omega)
          nlinarith
        · intro v hv
          rcases mem_joinPath hv with hv | hv
          · exact nearSeg_mono (by push_cast; linarith) (hV₁.near _ (trace_mem_walk hv))
          · rcases hp3 v hv with h | h
            · have h5 := nearSeg_shift_ends (a := x') (b := x') (d₁ := 0) (d₂ := 1) h
                (by rw [cellDist_self]) d1
              exact nearSeg_mono (by push_cast; norm_num; linarith) (nearSeg_end x x' h5)
            · have h5 := nearSeg_shift_ends (a := x) (b := x') (d₁ := 0) (d₂ := 1) (nearSeg_symm h)
                (by rw [cellDist_self]) d1
              exact nearSeg_mono (by push_cast; norm_num; linarith) h5
        · intro v hv b hb
          -- the site `w₁` is close to the flipped site `w₂`
          have hall : ∀ c : ℕ, (∀ b ∈ B.erase w₁, ∃ u ∈ insert v.1 v.2, cellDist b u ≤ c) →
              ∃ u ∈ insert v.1 v.2, cellDist b u ≤ c + 2 := by
            intro c hc
            by_cases hbw : b = w₁
            · obtain ⟨u, hu, hd⟩ := hc w₂ (Finset.mem_erase.2 ⟨hw12.symm, h2⟩)
              refine ⟨u, hu, ?_⟩
              have := cellDist_triangle w₁ w₂ u
              rw [hbw]; omega
            · obtain ⟨u, hu, hd⟩ := hc b (Finset.mem_erase.2 ⟨hbw, hb⟩)
              exact ⟨u, hu, by omega⟩
          rcases mem_joinPath hv with hv | hv
          · obtain ⟨u, hu, hd⟩ := hall 7 fun b hb => by
              have hbB := Finset.mem_of_mem_erase hb
              exact trace_disp hv hbB fun k hk => hV₁.disp k hk b (fun h => hx (h ▸ hbB))
                (Finset.ne_of_mem_erase hb) (fun h => hx' (h ▸ hbB))
            exact ⟨u, hu, by omega⟩
          · obtain ⟨u, hu, hd⟩ := hall M fun b hb => hp4 v hv b hb
            exact ⟨u, hu, by omega⟩
  · intro e
    let F₁ := Finset.univ.filter fun B : Finset (CellPt L₁ L₂) => e ∈ pathEdges (traceWalk x B V₁)
    let F₂ := Finset.univ.filter fun B : Finset (CellPt L₁ L₂) => e ∈ pathEdges (traceWalk x B V₂)
    let F₃ := (Finset.univ.filter fun B' : Finset (CellPt L₁ L₂) =>
      x' ∉ B' ∧ x ∉ B' ∧ w₁ ∉ B' ∧ e ∈ pathEdges (P B')).image fun B' => insert w₁ B'
    have hsub : (Finset.univ.filter fun B : Finset (CellPt L₁ L₂) => x ∉ B ∧ x' ∉ B ∧
        e ∈ pathEdges (if w₁ ∉ B then traceWalk x B V₁ else if w₂ ∉ B then traceWalk x B V₂
          else joinPath (traceWalk x B V₁) (P (B.erase w₁)))) ⊆ F₁ ∪ F₂ ∪ F₃ := by
      intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      obtain ⟨hx, hx', he⟩ := hB
      simp only [Finset.mem_union, F₁, F₂, F₃, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      by_cases h1 : w₁ ∉ B
      · rw [ite_eq_left h1] at he; exact Or.inl (Or.inl he)
      · by_cases h2 : w₂ ∉ B
        · rw [ite_eq_right h1, ite_eq_left h2] at he; exact Or.inl (Or.inr he)
        · rw [ite_eq_right h1, ite_eq_right h2] at he
          rw [not_not] at h1
          have hxE : x ∉ B.erase w₁ := fun h => hx (Finset.mem_of_mem_erase h)
          have hx'E : x' ∉ B.erase w₁ := fun h => hx' (Finset.mem_of_mem_erase h)
          obtain ⟨hp1, -⟩ := hP (B.erase w₁) hx'E hxE (Finset.notMem_erase _ _)
          have ht : IsLabelPath (x, B) (x', insert x (B.erase w₁)) (traceWalk x B V₁) := by
            have h := isLabelPath_traceWalk (B := B) hV₁.walk
            rwa [hV₁.fin, hV₁.perm, ← finset_map_perm_comp, map_swap_of_mem hx h1,
              map_swap_of_notMem (a := w₁) (b := x')] at h
            · simp only [Finset.mem_insert, not_or]
              exact ⟨(hxw w₁ ha₁).symm, Finset.notMem_erase _ _⟩
            · simp only [Finset.mem_insert, not_or]
              exact ⟨Ne.symm hxx, hx'E⟩
          rw [pathEdges_join ht hp1, List.mem_append] at he
          rcases he with he | he
          · exact Or.inl (Or.inl he)
          · exact Or.inr ⟨B.erase w₁, ⟨hx'E, hxE, Finset.notMem_erase _ _, he⟩,
              Finset.insert_erase h1⟩
    have c1 : F₁.card ≤ 60001 := (card_filter_trace_le x V₁ e).trans (hV₁.vis _)
    have c2 : F₂.card ≤ 60001 := (card_filter_trace_le x V₂ e).trans (hV₂.vis _)
    have c3 : F₃.card ≤ M := by
      refine Finset.card_image_le.trans (le_trans (le_of_eq ?_) (hPe e))
      congr
    refine (Finset.card_le_card (t := F₁ ∪ F₂ ∪ F₃) fun B hB => hsub ?_).trans
      ((Finset.card_union_le _ _).trans ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      exact hB
    have := Finset.card_union_le F₁ F₂
    omega

end SquareTJ.CrudeSinglet
