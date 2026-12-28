-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from HubbardTexture.Angle.Geometry to rectangular meshes with variable cell lengths.
module

public import SquareTJ.Large31JumpDefs

/-! # The lines through two neighbouring cells

`I` is a cell and `nxtCell l I a` the next one in the direction `a`. Every line in the direction `a` through the two cells begins at
a site of the cross-section `cross`. The site at the position `i` of the line is `sh a i c`. -/

@[expose] public section

noncomputable section

namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond

variable [Mesh] {L : ℕ} [NeZero L]

/-- The name `I` belongs to a cell. -/
def ValidCell (l : ℕ) (I : T2 L) : Prop := ∀ j, (I j).val < num l L

open Classical in
/-- The first sites of the lines in the direction `a` through the cell `I`. -/
def cross (l : ℕ) (v I : T2 L) (a : Fin 2) : Finset (T2 L) :=
  Finset.univ.filter fun x => cellIdx l v x = I ∧ cellPos l v a x = 0

/-- The length of the cell `I` in the direction `a`. -/
def lenA (l : ℕ) (I : T2 L) (a : Fin 2) : ℕ := lenCell l L a.val (I a).val

/-- The length of the next cell. -/
def lenB (l : ℕ) (I : T2 L) (a : Fin 2) : ℕ := lenCell l L a.val (nxtCell l I a a).val

/-- Each coordinate of a site belongs to the corresponding interval of its cell. -/
lemma ValidCell.cellIdx_eq_iff (l : ℕ) (hl : 1 ≤ l) (v x I : T2 L) (hI : ValidCell l I) :
    cellIdx l v x = I ↔
      ∀ j : Fin 2, leftEnd l L j.val (I j).val ≤ (x j - v j).val ∧
        (x j - v j).val < leftEnd l L j.val (I j).val + lenCell l L j.val (I j).val := by
  have hpos : 0 < num l L := (Nat.zero_le _).trans_lt (hI 0)
  have hL : l ≤ L := (Nat.le_mul_of_pos_left l hpos).trans (Mesh.size l L)
  constructor
  · intro h j
    apply (Mesh.idx_iff l L j.val (I j).val _ hl hL (hI j) (ZMod.val_lt _)).mp
    rw [← idx_val l hl hL v x j, h]
  · intro h
    funext j
    apply ZMod.val_injective L
    rw [idx_val l hl hL v x j]
    exact (Mesh.idx_iff l L j.val (I j).val _ hl hL (hI j) (ZMod.val_lt _)).mpr (h j)

omit [NeZero L] in
private lemma val_nxtCell_self (l : ℕ) (hl : 1 ≤ l) (I : T2 L) (a : Fin 2) :
    (nxtCell l I a a).val = if (I a).val + 1 < num l L then (I a).val + 1 else 0 := by
  have hNle : num l L ≤ L := num_le l L hl
  unfold nxtCell
  rw [Function.update_self]
  split_ifs with h
  · exact ZMod.val_natCast_of_lt (by omega)
  · simp

omit [NeZero L] in
private lemma val_prvCell_self (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (I : T2 L) (a : Fin 2) (hI : ValidCell l I) :
    (prvCell l I a a).val = if (I a).val = 0 then num l L - 1 else (I a).val - 1 := by
  have hN : 1 ≤ num l L := Mesh.pos l L hl hL
  have hNle : num l L ≤ L := num_le l L hl
  have hIa := hI a
  unfold prvCell
  rw [Function.update_self]
  split_ifs with h
  · exact ZMod.val_natCast_of_lt (by omega)
  · exact ZMod.val_natCast_of_lt (by omega)

theorem valid_prv (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (I : T2 L) (a : Fin 2) (hI : ValidCell l I) :
    ValidCell l (prvCell l I a) := by
  intro j
  by_cases hja : j = a
  · subst j
    exact (nxt_prv_val_lt l hl hL I a (hI a)).2
  · unfold prvCell
    rw [Function.update_of_ne hja]
    exact hI j

theorem valid_cellIdx (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v x : T2 L) : ValidCell l (cellIdx l v x) := by
  exact cellIdx_val_lt l hl hL v x

theorem valid_wallL (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v x : T2 L) (a : Fin 2) : ValidCell l (wallL l v a x) := by
  unfold wallL
  split_ifs
  · exact valid_cellIdx l hl hL v x
  · exact valid_prv l hl hL (cellIdx l v x) a (valid_cellIdx l hl hL v x)

theorem valid_nxt (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (I : T2 L) (a : Fin 2) (hI : ValidCell l I) :
    ValidCell l (nxtCell l I a) := by
  intro j
  by_cases hja : j = a
  · subst j
    exact (nxt_prv_val_lt l hl hL I a (hI a)).1
  · unfold nxtCell
    rw [Function.update_of_ne hja]
    exact hI j

theorem prv_nxt (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (I : T2 L) (a : Fin 2) (hI : ValidCell l I) :
    prvCell l (nxtCell l I a) a = I := by
  have hN : 1 ≤ num l L := Mesh.pos l L hl hL
  funext j
  by_cases hja : j = a
  · subst j
    apply ZMod.val_injective L
    rw [val_prvCell_self l hl hL (nxtCell l I a) a (valid_nxt l hl hL I a hI),
      val_nxtCell_self l hl I a]
    have hIa := hI a
    by_cases h : (I a).val + 1 < num l L
    · rw [ite_eq_left h, ite_eq_right (by omega)]
      omega
    · rw [ite_eq_right h, ite_eq_left rfl]
      omega
  · unfold prvCell nxtCell
    rw [Function.update_of_ne hja, Function.update_of_ne hja]

private lemma nxt_prv_valid (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (I : T2 L) (a : Fin 2) (hI : ValidCell l I) :
    nxtCell l (prvCell l I a) a = I := by
  have hN : 1 ≤ num l L := Mesh.pos l L hl hL
  funext j
  by_cases hja : j = a
  · subst j
    apply ZMod.val_injective L
    rw [val_nxtCell_self l hl (prvCell l I a) a,
      val_prvCell_self l hl hL I a hI]
    have hIa := hI a
    split_ifs <;> omega
  · unfold nxtCell prvCell
    rw [Function.update_of_ne hja, Function.update_of_ne hja]

theorem nxt_inj (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (I J : T2 L) (a : Fin 2) (hI : ValidCell l I) (hJ : ValidCell l J)
    (h : nxtCell l I a = nxtCell l J a) : I = J := by
  have h1 := congrArg (fun K => prvCell l K a) h
  rwa [prv_nxt l hl hL I a hI, prv_nxt l hl hL J a hJ] at h1

theorem nxt_ne (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (I : T2 L) (a : Fin 2) (hI : ValidCell l I) : nxtCell l I a ≠ I := by
  have h2 : 2 ≤ num l L := Mesh.two l L hl hL
  intro h
  have hval : (nxtCell l I a a).val = (I a).val := (ZMod.val_injective L).eq_iff.mpr (congrFun h a)
  rw [val_nxtCell_self l hl I a] at hval
  have hIa := hI a
  split_ifs at hval <;> omega

private lemma prv_ne (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (I : T2 L) (a : Fin 2) (hI : ValidCell l I) :
    prvCell l I a ≠ I := by
  intro h
  have h1 := congrArg (fun K => nxtCell l K a) h
  rw [nxt_prv_valid l hl (by omega) I a hI] at h1
  exact nxt_ne l hl hL I a hI h1.symm

omit [NeZero L] in
private lemma interval_bounds (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (I : T2 L) (a : Fin 2) (hI : ValidCell l I) :
    (l ≤ lenCell l L a.val (I a).val ∧ lenCell l L a.val (I a).val ≤ 2 * l) ∧
    leftEnd l L a.val (I a).val < L := by
  have hb := Mesh.bound l L a.val (I a).val hl hL
  have hend := Mesh.end_le l L a.val (I a).val (hI a)
  exact ⟨hb, by omega⟩

/-- All cells have lengths between `l` and `2 l`. -/
theorem len_bounds (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (I : T2 L) (a : Fin 2) (hI : ValidCell l I) :
    l ≤ lenA l I a ∧ lenA l I a ≤ 2 * l ∧ l ≤ lenB l I a ∧ lenB l I a ≤ 2 * l := by
  have hA := (interval_bounds l hl hL I a hI).1
  have hB := (interval_bounds l hl hL _ a (valid_nxt l hl hL I a hI)).1
  exact ⟨hA.1, hA.2, hB.1, hB.2⟩

omit [Mesh] [NeZero L] in
private lemma sh_apply_self (a : Fin 2) (k : ℕ) (x : T2 L) :
    sh a k x a = x a + (k : ZMod L) := by
  simp [sh]

omit [Mesh] [NeZero L] in
private lemma sh_apply_ne (a j : Fin 2) (k : ℕ) (x : T2 L) (h : j ≠ a) :
    sh a k x j = x j := by
  simp [sh, h]

private lemma mem_cross_iff (l : ℕ) (hl : 1 ≤ l) (v I : T2 L) (a : Fin 2) (hI : ValidCell l I) (c : T2 L) :
    c ∈ cross l v I a ↔ cellIdx l v c = I ∧ (c a - v a).val = leftEnd l L a.val (I a).val := by
  constructor
  · intro hc
    unfold cross at hc
    rcases (Finset.mem_filter.mp hc).2 with ⟨hidx, hpos⟩
    refine ⟨hidx, ?_⟩
    unfold cellPos at hpos
    rw [hidx] at hpos
    have hge := ((ValidCell.cellIdx_eq_iff l hl v c I hI).mp hidx a).1
    omega
  · rintro ⟨hidx, hval⟩
    unfold cross
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx, ?_⟩
    unfold cellPos
    rw [hidx, hval]
    omega

omit [NeZero L] in
/-- Along the coordinate circle the next left endpoint is the current right endpoint.
The last interval ends at the origin in the torus. -/
private lemma leftEnd_nxt (l : ℕ) (hl : 1 ≤ l) (I : T2 L) (a : Fin 2) (hI : ValidCell l I) :
    (leftEnd l L a.val (nxtCell l I a a).val : ZMod L) =
      (leftEnd l L a.val (I a).val : ZMod L) + (lenA l I a : ZMod L) := by
  unfold lenA
  rw [← Nat.cast_add, val_nxtCell_self l hl I a]
  split_ifs with h
  · rw [Mesh.step l L a.val _ h]
  · have hi := hI a
    rw [Mesh.last l L a.val (I a).val (by omega), Mesh.zero, Nat.cast_zero, ZMod.natCast_self]

private lemma cross_coords (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v I : T2 L) (a : Fin 2)
    (hI : ValidCell l I) (c : T2 L) :
    c ∈ cross l v I a ↔
      c a - v a = (leftEnd l L a.val (I a).val : ZMod L) ∧
      ∀ j, j ≠ a → leftEnd l L j.val (I j).val ≤ (c j - v j).val ∧
        (c j - v j).val < leftEnd l L j.val (I j).val + lenCell l L j.val (I j).val := by
  rw [mem_cross_iff l hl v I a hI c, ValidCell.cellIdx_eq_iff l hl v c I hI]
  constructor
  · rintro ⟨h, ha⟩
    exact ⟨by rw [← ha, ZMod.natCast_zmod_val], fun j _ => h j⟩
  · rintro ⟨ha, h⟩
    obtain ⟨⟨hlen, _⟩, hlt⟩ := interval_bounds l hl hL I a hI
    have hva : (c a - v a).val = leftEnd l L a.val (I a).val := by
      rw [ha, ZMod.val_natCast_of_lt hlt]
    refine ⟨fun j => ?_, hva⟩
    by_cases hj : j = a
    · subst j
      omega
    · exact h j hj

/-- Translating by the actual width of the first cell identifies the two cross-sections. -/
private lemma mem_cross_nxt_iff (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v I : T2 L) (a : Fin 2)
    (hI : ValidCell l I) (c : T2 L) :
    sh a (lenA l I a) c ∈ cross l v (nxtCell l I a) a ↔ c ∈ cross l v I a := by
  rw [cross_coords l hl hL v _ a (valid_nxt l hl hL I a hI), cross_coords l hl hL v I a hI,
    sh_apply_self, add_sub_right_comm, leftEnd_nxt l hl I a hI, add_left_inj]
  refine and_congr_right' (forall_congr' fun j => forall_congr' fun hj => ?_)
  rw [sh_apply_ne a j _ _ hj, nxtCell, Function.update_of_ne hj]

omit [Mesh] [NeZero L] in
private lemma sh_add (a : Fin 2) (m n : ℕ) (x : T2 L) : sh a (m + n) x = sh a n (sh a m x) := by
  funext j
  by_cases hj : j = a
  · subst j
    rw [sh_apply_self, sh_apply_self, sh_apply_self, Nat.cast_add, add_assoc]
  · rw [sh_apply_ne a j _ _ hj, sh_apply_ne a j _ _ hj, sh_apply_ne a j _ _ hj]

/-- The positions in the first cell. -/
theorem pos_first (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v I : T2 L) (a : Fin 2) (hI : ValidCell l I) (c : T2 L)
    (hc : c ∈ cross l v I a) (i : ℕ) (hi : i < lenA l I a) :
    cellIdx l v (sh a i c) = I ∧ cellPos l v a (sh a i c) = i := by
  obtain ⟨hva, hcoords⟩ := (cross_coords l hl (by omega) v I a hI c).mp hc
  have hsh_sub : sh a i c a - v a = (c a - v a) + (i : ZMod L) := by
    rw [sh_apply_self]
    abel
  have hlt : leftEnd l L a.val (I a).val + i < L := by
    have hend := Mesh.end_le l L a.val (I a).val (hI a)
    unfold lenA at hi
    omega
  have hval_a : (sh a i c a - v a).val = leftEnd l L a.val (I a).val + i := by
    rw [hsh_sub, hva, ← Nat.cast_add, ZMod.val_natCast_of_lt hlt]
  have hsh : cellIdx l v (sh a i c) = I := by
    rw [ValidCell.cellIdx_eq_iff l hl v (sh a i c) I hI]
    intro j
    by_cases hja : j = a
    · subst j
      rw [hval_a]
      unfold lenA at hi
      omega
    · rw [sh_apply_ne a j i c hja]
      exact hcoords j hja
  refine ⟨hsh, ?_⟩
  unfold cellPos
  rw [hsh, hval_a]
  omega

/-- The positions in the second cell. -/
theorem pos_second (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v I : T2 L) (a : Fin 2) (hI : ValidCell l I) (c : T2 L)
    (hc : c ∈ cross l v I a) (i : ℕ) (hi : i < lenB l I a) :
    cellIdx l v (sh a (lenA l I a + i) c) = nxtCell l I a ∧ cellPos l v a (sh a (lenA l I a + i) c) = i := by
  rw [sh_add]
  exact pos_first l hl hL v _ a (valid_nxt l hl (by omega) I a hI) _
    ((mem_cross_nxt_iff l hl (by omega) v I a hI c).mpr hc) i hi

private lemma sum_first_gen {M : Type*} [AddCommMonoid M] (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L)
    (v I : T2 L) (a : Fin 2) (hI : ValidCell l I) (F : T2 L → M) :
    ∑ x ∈ fullCell l v I, F x = ∑ c ∈ cross l v I a, ∑ i ∈ Finset.range (lenA l I a), F (sh a i c) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun x => (x - Pi.single a ((cellPos l v a x : ℕ) : ZMod L), cellPos l v a x))
    (fun p => sh a p.2 p.1)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hidx : cellIdx l v x = I := (Finset.mem_filter.mp hx).2
    have hcoords := (ValidCell.cellIdx_eq_iff l hl v x I hI).mp hidx
    have ha_bounds := hcoords a
    have hpos_lt : cellPos l v a x < lenA l I a := by
      unfold cellPos lenA
      rw [hidx]
      omega
    have hxa : (x a - v a).val = leftEnd l L a.val (I a).val + cellPos l v a x := by
      unfold cellPos
      rw [hidx]
      omega
    set c : T2 L := x - Pi.single a ((cellPos l v a x : ℕ) : ZMod L)
    have hca_eq : c a = x a - ((cellPos l v a x : ℕ) : ZMod L) := by simp [c]
    have hca : c a - v a = ((leftEnd l L a.val (I a).val : ℕ) : ZMod L) := by
      have h1 : c a - v a = (x a - v a) - ((cellPos l v a x : ℕ) : ZMod L) := by
        rw [hca_eq]
        abel
      rw [h1, ← ZMod.natCast_zmod_val (x a - v a), hxa, Nat.cast_add]
      abel
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr hpos_lt⟩
    refine (cross_coords l hl (by omega) v I a hI c).mpr ⟨hca, fun j hj => ?_⟩
    have hcj : c j = x j := by simp [c, hj]
    rw [hcj]
    exact hcoords j
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (pos_first l hl hL v I a hI p.1 hp1 p.2 (Finset.mem_range.mp hp2)).1⟩
  · intro x _
    dsimp only [sh]
    abel
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hpos := (pos_first l hl hL v I a hI p.1 hp1 p.2 (Finset.mem_range.mp hp2)).2
    rcases p with ⟨c, i⟩
    dsimp only at hpos ⊢
    rw [hpos]
    refine Prod.ext ?_ rfl
    dsimp only [sh]
    abel
  · intro x _
    congr 1
    dsimp only [sh]
    abel

private lemma sum_second_gen {M : Type*} [AddCommMonoid M] (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L)
    (v I : T2 L) (a : Fin 2) (hI : ValidCell l I) (F : T2 L → M) :
    ∑ x ∈ fullCell l v (nxtCell l I a), F x =
      ∑ c ∈ cross l v I a, ∑ i ∈ Finset.range (lenB l I a), F (sh a (lenA l I a + i) c) := by
  rw [sum_first_gen l hl hL v _ a (valid_nxt l hl (by omega) I a hI) F]
  symm
  refine Finset.sum_nbij' (sh a (lenA l I a)) (fun c => c - Pi.single a (lenA l I a : ZMod L))
    ?_ ?_ ?_ ?_ ?_
  · intro c hc
    exact (mem_cross_nxt_iff l hl (by omega) v I a hI c).mpr hc
  · intro c hc
    apply (mem_cross_nxt_iff l hl (by omega) v I a hI _).mp
    simpa only [sh, sub_add_cancel] using hc
  · intro c _
    exact add_sub_cancel_right _ _
  · intro c _
    exact sub_add_cancel _ _
  · intro c _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sh_add]

open Classical in
/-- A sum over the first cell is a sum over the lines. -/
theorem sum_first (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v I : T2 L) (a : Fin 2) (hI : ValidCell l I) (F : T2 L → ℝ) :
    ∑ x, (if cellIdx l v x = I then F x else 0) = ∑ c ∈ cross l v I a, ∑ i ∈ Finset.range (lenA l I a), F (sh a i c) := by
  have h : (∑ x, if cellIdx l v x = I then F x else 0) = ∑ x ∈ fullCell l v I, F x := by
    rw [fullCell, Finset.sum_filter]
  rw [h]
  exact sum_first_gen l hl hL v I a hI F

open Classical in
/-- A sum over the second cell is a sum over the same lines. -/
theorem sum_second (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v I : T2 L) (a : Fin 2) (hI : ValidCell l I) (F : T2 L → ℝ) :
    ∑ x, (if cellIdx l v x = nxtCell l I a then F x else 0) =
      ∑ c ∈ cross l v I a, ∑ i ∈ Finset.range (lenB l I a), F (sh a (lenA l I a + i) c) := by
  have h : (∑ x, if cellIdx l v x = nxtCell l I a then F x else 0) = ∑ x ∈ fullCell l v (nxtCell l I a), F x := by
    rw [fullCell, Finset.sum_filter]
  rw [h]
  exact sum_second_gen l hl hL v I a hI F

omit [Mesh] in
private lemma sum_range_gt (n k : ℕ) (hk : k < n) :
    (∑ i ∈ Finset.range n, if k < i then (1 : ℕ) else 0) = n - k - 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases hkm : k < m
    · rw [ih hkm, ite_eq_left hkm]
      omega
    · have hkeq : k = m := by omega
      subst hkeq
      have h0 : (∑ i ∈ Finset.range k, if k < i then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [Finset.mem_range] at hi
          rw [ite_eq_right (by omega)]
      rw [h0, ite_eq_right (by omega)]
      omega

omit [Mesh] in
private lemma sum_range_le (n k : ℕ) (hk : k < n) :
    (∑ i ∈ Finset.range n, if i ≤ k then (1 : ℕ) else 0) = k + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases hkm : k < m
    · rw [ih hkm, ite_eq_right (by omega)]
    · have hkeq : k = m := by omega
      subst hkeq
      have h1 : (∑ i ∈ Finset.range k, if i ≤ k then (1 : ℕ) else 0) = k := by
        calc (∑ i ∈ Finset.range k, if i ≤ k then (1 : ℕ) else 0)
            = ∑ _i ∈ Finset.range k, (1 : ℕ) :=
              Finset.sum_congr rfl fun i hi => by
                rw [Finset.mem_range] at hi
                rw [ite_eq_left (by omega)]
          _ = k := by simp
      rw [h1, ite_eq_left (le_refl k)]

open Classical in
/-- The number of sites between the planes in the middle of the two cells is `ℓ` on every line. -/
theorem card_wall (l : ℕ) (hl : 2 ≤ l) (hL : 2 * l ≤ L) (v I : T2 L) (a : Fin 2) (hI : ValidCell l I) :
    (∀ x, wallL l v a x = I → cellIdx l v x = I ∨ cellIdx l v x = nxtCell l I a) ∧
      (Finset.univ.filter fun x => wallL l v a x = I).card = gapLen l I a * (cross l v I a).card := by
  have hl1 : 1 ≤ l := by omega
  have hL1 : l ≤ L := by omega
  have hpart1 : ∀ x, wallL l v a x = I → cellIdx l v x = I ∨ cellIdx l v x = nxtCell l I a := by
    intro x hx
    unfold wallL at hx
    split_ifs at hx with hb
    · exact Or.inl hx
    · right
      have h1 := congrArg (fun K => nxtCell l K a) hx
      rw [nxt_prv_valid l hl1 hL1 (cellIdx l v x) a (valid_cellIdx l hl1 hL1 v x)] at h1
      exact h1
  refine ⟨hpart1, ?_⟩
  have hne : nxtCell l I a ≠ I := nxt_ne l hl1 hL I a hI
  have hprv_ne : prvCell l I a ≠ I := prv_ne l hl1 hL I a hI
  have hsplit : (Finset.univ.filter fun x => wallL l v a x = I).card =
      (∑ x ∈ fullCell l v I, if wallL l v a x = I then (1 : ℕ) else 0) +
      (∑ x ∈ fullCell l v (nxtCell l I a), if wallL l v a x = I then (1 : ℕ) else 0) := by
    rw [Finset.card_filter, fullCell, fullCell, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hw : wallL l v a x = I
    · rcases hpart1 x hw with h1 | h2
      · simp [hw, h1, hne.symm]
      · simp [hw, h2, hne]
    · simp [hw]
  rw [hsplit,
    sum_first_gen l hl1 hL v I a hI (fun x => if wallL l v a x = I then (1 : ℕ) else 0),
    sum_second_gen l hl1 hL v I a hI (fun x => if wallL l v a x = I then (1 : ℕ) else 0)]
  have hlenA_ge : 2 ≤ lenA l I a := by
    have := (len_bounds l hl1 hL1 I a hI).1
    omega
  have hlenB_ge : 2 ≤ lenB l I a := by
    have := (len_bounds l hl1 hL1 I a hI).2.2.1
    omega
  have hS1 : (∑ c ∈ cross l v I a, ∑ i ∈ Finset.range (lenA l I a),
      if wallL l v a (sh a i c) = I then (1 : ℕ) else 0) =
      (cross l v I a).card * (lenA l I a - lenA l I a / 2 - 1) := by
    calc (∑ c ∈ cross l v I a, ∑ i ∈ Finset.range (lenA l I a),
          if wallL l v a (sh a i c) = I then (1 : ℕ) else 0)
        = ∑ _c ∈ cross l v I a, (lenA l I a - lenA l I a / 2 - 1) := by
            refine Finset.sum_congr rfl fun c hc => ?_
            calc (∑ i ∈ Finset.range (lenA l I a), if wallL l v a (sh a i c) = I then (1 : ℕ) else 0)
                = ∑ i ∈ Finset.range (lenA l I a), if lenA l I a / 2 < i then (1 : ℕ) else 0 := by
                    refine Finset.sum_congr rfl fun i hi => ?_
                    have ⟨hidx, hpos⟩ := pos_first l hl1 hL v I a hI c hc i (Finset.mem_range.mp hi)
                    have hiff : wallL l v a (sh a i c) = I ↔ lenA l I a / 2 < i := by
                      unfold wallL Behind lenA
                      rw [hidx, hpos]
                      by_cases hb : lenCell l L a.val (I a).val / 2 < i
                      · simp [hb]
                      · simp [hb, hprv_ne]
                    by_cases h : lenA l I a / 2 < i
                    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
                    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
              _ = lenA l I a - lenA l I a / 2 - 1 :=
                    sum_range_gt (lenA l I a) (lenA l I a / 2) (by omega)
      _ = (cross l v I a).card * (lenA l I a - lenA l I a / 2 - 1) := by
            simp [Finset.sum_const]
  have hS2 : (∑ c ∈ cross l v I a, ∑ i ∈ Finset.range (lenB l I a),
      if wallL l v a (sh a (lenA l I a + i) c) = I then (1 : ℕ) else 0) =
      (cross l v I a).card * (lenB l I a / 2 + 1) := by
    calc (∑ c ∈ cross l v I a, ∑ i ∈ Finset.range (lenB l I a),
          if wallL l v a (sh a (lenA l I a + i) c) = I then (1 : ℕ) else 0)
        = ∑ _c ∈ cross l v I a, (lenB l I a / 2 + 1) := by
            refine Finset.sum_congr rfl fun c hc => ?_
            calc (∑ i ∈ Finset.range (lenB l I a), if wallL l v a (sh a (lenA l I a + i) c) = I then (1 : ℕ) else 0)
                = ∑ i ∈ Finset.range (lenB l I a), if i ≤ lenB l I a / 2 then (1 : ℕ) else 0 := by
                    refine Finset.sum_congr rfl fun i hi => ?_
                    have ⟨hidx, hpos⟩ := pos_second l hl1 hL v I a hI c hc i (Finset.mem_range.mp hi)
                    have hiff : wallL l v a (sh a (lenA l I a + i) c) = I ↔ i ≤ lenB l I a / 2 := by
                      unfold wallL Behind lenB
                      rw [hidx, hpos, prv_nxt l hl1 hL1 I a hI]
                      by_cases hb : lenCell l L a.val (nxtCell l I a a).val / 2 < i
                      · simp [hb, hne]
                      · simp [hb]
                        omega
                    by_cases h : i ≤ lenB l I a / 2
                    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
                    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
              _ = lenB l I a / 2 + 1 :=
                    sum_range_le (lenB l I a) (lenB l I a / 2) (by omega)
      _ = (cross l v I a).card * (lenB l I a / 2 + 1) := by
            simp [Finset.sum_const]
  rw [hS1, hS2, ← Nat.mul_add, Nat.mul_comm]
  congr 1
  unfold gapLen
  change (lenA l I a - lenA l I a / 2 - 1) + (lenB l I a / 2 + 1) =
    lenA l I a - lenA l I a / 2 + lenB l I a / 2
  omega

omit [Mesh] in
private lemma card_coord_interval (v₀ : ZMod L) (b len : ℕ) (hbl : b + len ≤ L) :
    (Finset.univ.filter fun t : ZMod L => b ≤ (t - v₀).val ∧ (t - v₀).val < b + len).card = len := by
  have heq : (Finset.univ.filter fun t : ZMod L => b ≤ (t - v₀).val ∧ (t - v₀).val < b + len) =
      (Finset.range len).image (fun k => v₀ + ((b + k : ℕ) : ZMod L)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(t - v₀).val - b, by omega, ?_⟩
      have hbk : b + ((t - v₀).val - b) = (t - v₀).val := by omega
      rw [hbk, ZMod.natCast_zmod_val]
      abel
    · rintro ⟨k, hk, rfl⟩
      have hsub : v₀ + ((b + k : ℕ) : ZMod L) - v₀ = ((b + k : ℕ) : ZMod L) := by abel
      rw [hsub, ZMod.val_natCast_of_lt (by omega)]
      omega
  rw [heq, Finset.card_image_of_injOn, Finset.card_range]
  intro k₁ hk₁ k₂ hk₂ h
  have hk₁' : k₁ < len := Finset.mem_range.mp (Finset.mem_coe.mp hk₁)
  have hk₂' : k₂ < len := Finset.mem_range.mp (Finset.mem_coe.mp hk₂)
  have h' : ((b + k₁ : ℕ) : ZMod L) = ((b + k₂ : ℕ) : ZMod L) := add_left_cancel h
  have hv := congrArg ZMod.val h'
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  omega

omit [Mesh] in
private lemma prod_two_bounds (a : Fin 2) (f : Fin 2 → ℕ) (l : ℕ)
    (ha : f a = 1) (hne : ∀ j, j ≠ a → l ≤ f j ∧ f j ≤ 2 * l) :
    l ≤ ∏ j : Fin 2, f j ∧ ∏ j : Fin 2, f j ≤ 2 * l := by
  rw [Fin.prod_univ_two]
  fin_cases a
  · have h0 : f 0 = 1 := ha
    rw [h0, one_mul]
    exact hne 1 (by decide)
  · have h1 : f 1 = 1 := ha
    rw [h1, mul_one]
    exact hne 0 (by decide)

/-- The number of lines. -/
theorem card_cross (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v I : T2 L) (a : Fin 2) (hI : ValidCell l I) :
    l ≤ (cross l v I a).card ∧ (cross l v I a).card ≤ 2 * l ∧
      (fullCell l v I).card = lenA l I a * (cross l v I a).card ∧
      (fullCell l v (nxtCell l I a)).card = lenB l I a * (cross l v I a).card := by
  have hL1 : l ≤ L := by omega
  have hfc1 : (fullCell l v I).card = lenA l I a * (cross l v I a).card := by
    have h := sum_first_gen l hl hL v I a hI (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range] at h
    rw [h, Nat.mul_comm]
  have hfc2 : (fullCell l v (nxtCell l I a)).card = lenB l I a * (cross l v I a).card := by
    have h := sum_second_gen l hl hL v I a hI (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range] at h
    rw [h, Nat.mul_comm]
  let S : Fin 2 → Finset (ZMod L) := fun j =>
    if j = a then {v a + ((leftEnd l L a.val (I a).val : ℕ) : ZMod L)}
    else Finset.univ.filter fun t : ZMod L =>
      leftEnd l L j.val (I j).val ≤ (t - v j).val ∧
        (t - v j).val < leftEnd l L j.val (I j).val + lenCell l L j.val (I j).val
  have hcross_eq : cross l v I a = Fintype.piFinset S := by
    ext x
    rw [cross_coords l hl hL1 v I a hI x, Fintype.mem_piFinset]
    constructor
    · rintro ⟨ha, hcoords⟩ j
      dsimp only [S]
      split_ifs with hja
      · subst j
        rw [Finset.mem_singleton, ← ha]
        abel
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcoords j hja⟩
    · intro hx
      refine ⟨?_, fun j hj => ?_⟩
      · have ha := hx a
        dsimp only [S] at ha
        rw [ite_eq_left rfl, Finset.mem_singleton] at ha
        rw [ha]
        abel
      · have hxj := hx j
        dsimp only [S] at hxj
        rw [ite_eq_right hj] at hxj
        exact (Finset.mem_filter.mp hxj).2
  have hS : ∀ j : Fin 2, (j = a → (S j).card = 1) ∧ (j ≠ a → l ≤ (S j).card ∧ (S j).card ≤ 2 * l) := by
    intro j
    constructor
    · intro hja
      dsimp only [S]
      rw [ite_eq_left hja, Finset.card_singleton]
    · intro hja
      dsimp only [S]
      rw [ite_eq_right hja, card_coord_interval (v j) (leftEnd l L j.val (I j).val) (lenCell l L j.val (I j).val)
        (Mesh.end_le l L j.val (I j).val (hI j))]
      exact lenCell_bounds l L j.val (I j).val hl hL1
  have hbounds : l ≤ (cross l v I a).card ∧ (cross l v I a).card ≤ 2 * l := by
    rw [hcross_eq, Fintype.card_piFinset]
    exact prod_two_bounds a (fun j => (S j).card) l ((hS a).1 rfl) (fun j hj => (hS j).2 hj)
  exact ⟨hbounds.1, hbounds.2, hfc1, hfc2⟩

end SquareTJ.Large31
