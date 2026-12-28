-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31WallDefs
public import SquareTJ.Large31FillRun
public import SquareTJ.Large31JumpErrors
import Mathlib

/-!
# Bad-line counting in regular wall-quiet cells (`SquareTJ.Large31EndLines`)

Proves Target 1 (`goodLines_card_ge`, `goodLines_nonempty`, `goodLines_card_lower`) and the
transverse-preserving bad-line bound `nonTrans_bad_card_le` used across weak walls in Step 3.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
  card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open scoped BigOperators Classical

/-- Explicit constant `C_line b` for the bad-line fraction in a `RegCell (8 * b + 4)` cell. -/
def C_line (b : ℕ) : ℝ := 54 * ((4 * (b : ℝ) + 1) ^ 2) + 8 * (b : ℝ) + 4

lemma C_line_pos (b : ℕ) : 0 < C_line b := by
  unfold C_line; positivity

lemma C_line_ge_two (b : ℕ) : 2 ≤ C_line b := by
  unfold C_line
  have : (0 : ℝ) ≤ 54 * ((4 * (b : ℝ) + 1) ^ 2) + 8 * (b : ℝ) := by positivity
  linarith

section Geometry

variable [Mesh] {L : ℕ} [NeZero L]

omit [NeZero L] in
private lemma leftEnd_mono {l : ℕ} (a : ℕ) : ∀ {i j : ℕ}, i ≤ j → j < num l L →
    leftEnd l L a i ≤ leftEnd l L a j := by
  intro i j hij hj
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have h1 := ih (by omega) (by omega)
      have h2 := Mesh.step l L a k hj
      omega

omit [NeZero L] in
/-- When `2 * l ≤ L`, every cell interval leaves at least `l` sites outside it. -/
lemma lenCell_add_l_le {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (a i : ℕ) (hi : i < num l L) :
    lenCell l L a i + l ≤ L := by
  have h2 : 2 ≤ num l L := Mesh.two l L hl hL
  have hL1 : l ≤ L := by omega
  by_cases hi0 : i = 0
  · subst hi0
    have hstep := Mesh.step l L a 0 (by omega)
    rw [Mesh.zero, zero_add] at hstep
    simp only [Nat.zero_add] at hstep
    have hb1 := (Mesh.bound l L a 1 hl hL1).1
    have he1 := Mesh.end_le l L a 1 (by omega)
    omega
  · have hstep0 := Mesh.step l L a 0 (by omega)
    rw [Mesh.zero, zero_add] at hstep0
    simp only [Nat.zero_add] at hstep0
    have hb0 := (Mesh.bound l L a 0 hl hL1).1
    have hm := leftEnd_mono (l := l) (L := L) a (show 1 ≤ i by omega) hi
    have hei := Mesh.end_le l L a i hi
    omega

/-- Inside one cell, `Near r` translates directly to coordinate-position distance `≤ r`
provided `r < l` and `2 * l ≤ L`. -/
lemma near_cellPos_diff_le {l r : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (hr : r < l)
    {v x y : T2 L} (hc : cellIdx l v y = cellIdx l v x) (hn : Near r y x) (j : Fin 2) :
    |(cellPos l v j x : ℤ) - (cellPos l v j y : ℤ)| ≤ (r : ℤ) := by
  have hL1 : l ≤ L := by omega
  obtain ⟨u, hu, hx⟩ := hn
  have hvalid : ValidCell l (cellIdx l v x) := valid_cellIdx l hl hL1 v x
  have hbx := (ValidCell.cellIdx_eq_iff l hl v x (cellIdx l v x) hvalid).mp rfl j
  have hby := (ValidCell.cellIdx_eq_iff l hl v y (cellIdx l v x) hvalid).mp hc j
  have hlen : lenCell l L j.val (cellIdx l v x j).val + l ≤ L :=
    lenCell_add_l_le hl hL j.val (cellIdx l v x j).val (hvalid j)
  have hpx : cellPos l v j x < lenCell l L j.val (cellIdx l v x j).val :=
    cellPos_lt l hl hL1 v x j
  have hpy : cellPos l v j y < lenCell l L j.val (cellIdx l v x j).val := by
    have := cellPos_lt l hl hL1 v y j
    rwa [hc] at this
  have hxv : (x j - v j).val = leftEnd l L j.val (cellIdx l v x j).val + cellPos l v j x := by
    unfold cellPos; omega
  have hyv : (y j - v j).val = leftEnd l L j.val (cellIdx l v x j).val + cellPos l v j y := by
    unfold cellPos; rw [hc]; omega
  have hcoord : x j - y j = (u j : ZMod L) := by
    have hxj : x j = y j + (u j : ZMod L) := congrFun hx j
    rw [hxj]; abel
  have hdiffZ : (((cellPos l v j x : ℤ) - (cellPos l v j y : ℤ) - u j : ℤ) : ZMod L) = 0 := by
    have h1 : ((cellPos l v j x : ℕ) : ZMod L) - ((cellPos l v j y : ℕ) : ZMod L) = x j - y j := by
      have hx' : (x j - v j) = ((leftEnd l L j.val (cellIdx l v x j).val : ℕ) : ZMod L) +
          ((cellPos l v j x : ℕ) : ZMod L) := by
        rw [← Nat.cast_add, ← hxv, ZMod.natCast_zmod_val]
      have hy' : (y j - v j) = ((leftEnd l L j.val (cellIdx l v x j).val : ℕ) : ZMod L) +
          ((cellPos l v j y : ℕ) : ZMod L) := by
        rw [← Nat.cast_add, ← hyv, ZMod.natCast_zmod_val]
      have hsub : (x j - v j) - (y j - v j) = x j - y j := by abel
      rw [← hsub, hx', hy']; abel
    push_cast
    rw [h1, hcoord, sub_self]
  have hdvd : (L : ℤ) ∣ ((cellPos l v j x : ℤ) - (cellPos l v j y : ℤ) - u j) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mp hdiffZ
  have habs : |(cellPos l v j x : ℤ) - (cellPos l v j y : ℤ) - u j| < (L : ℤ) := by
    have huj := hu j
    have h1 : |(cellPos l v j x : ℤ) - (cellPos l v j y : ℤ)| < (lenCell l L j.val (cellIdx l v x j).val : ℤ) := by
      rw [abs_lt]; omega
    calc |(cellPos l v j x : ℤ) - (cellPos l v j y : ℤ) - u j|
        ≤ |(cellPos l v j x : ℤ) - (cellPos l v j y : ℤ)| + |u j| := abs_sub _ _
      _ < (lenCell l L j.val (cellIdx l v x j).val : ℤ) + (r : ℤ) := by linarith
      _ < (L : ℤ) := by omega
  have hzero : (cellPos l v j x : ℤ) - (cellPos l v j y : ℤ) - u j = 0 := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk] at habs
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (L : ℤ))] at habs
      nlinarith
    rw [hk, hk0, mul_zero]
  have heq : (cellPos l v j x : ℤ) - (cellPos l v j y : ℤ) = u j := sub_eq_zero.mp hzero
  rw [heq]
  exact hu j

omit [Mesh] in
lemma one_sub_ne (a : Fin 2) : (1 - a : Fin 2) ≠ a := by
  fin_cases a <;> decide

omit [Mesh] in
lemma fin2_eq_or_one_sub (a j : Fin 2) : j = a ∨ j = 1 - a := by
  fin_cases a <;> fin_cases j <;> decide

/-- On `cross l v I a`, the transverse coordinate position `cellPos l v (1 - a)` is injective. -/
lemma cellPos_trans_injOn {l : ℕ} (hl : 1 ≤ l) (_hL : l ≤ L) (v I : T2 L) (a : Fin 2)
    (hI : ValidCell l I) :
    Set.InjOn (fun s => cellPos l v (1 - a) s) (cross l v I a : Set (T2 L)) := by
  intro s hs t ht hEq
  have hs' := (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
  have ht' := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
  funext j
  rcases fin2_eq_or_one_sub a j with hja | hja
  · rw [hja]
    have hs1 := (ValidCell.cellIdx_eq_iff l hl v s I hI).mp hs'.1 a
    have ht1 := (ValidCell.cellIdx_eq_iff l hl v t I hI).mp ht'.1 a
    have hps := hs'.2
    have hpt := ht'.2
    unfold cellPos at hps hpt
    rw [hs'.1] at hps
    rw [ht'.1] at hpt
    have hval : (s a - v a).val = (t a - v a).val := by omega
    exact sub_left_injective (ZMod.val_injective L hval)
  · rw [hja]
    have hs1 := (ValidCell.cellIdx_eq_iff l hl v s I hI).mp hs'.1 (1 - a)
    have ht1 := (ValidCell.cellIdx_eq_iff l hl v t I hI).mp ht'.1 (1 - a)
    dsimp only at hEq
    unfold cellPos at hEq
    rw [hs'.1, ht'.1] at hEq
    have hval : (s (1 - a) - v (1 - a)).val = (t (1 - a) - v (1 - a)).val := by omega
    exact sub_left_injective (ZMod.val_injective L hval)

/-- Shifting a line start across cell `I` into `nxtCell l I a` preserves `transGood`. -/
lemma transGood_sh_lenA {b l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v I : T2 L) (a : Fin 2)
    (hI : ValidCell l I) {s : T2 L} (hs : s ∈ cross l v I a) :
    transGood b l v a (sh a (lenA l I a) s) ↔ transGood b l v a s := by
  have hne : (1 - a : Fin 2) ≠ a := one_sub_ne a
  have hs_idx : cellIdx l v s = I := (Finset.mem_filter.mp hs).2.1
  have hsh_idx : cellIdx l v (sh a (lenA l I a) s) = nxtCell l I a := by
    have h0 := pos_second l hl hL v I a hI s hs 0 (by
      have := (len_bounds l hl (by omega) I a hI).2.2.1; omega)
    simpa only [add_zero] using h0.1
  have hcoord : sh a (lenA l I a) s (1 - a) = s (1 - a) := by
    simp [sh, hne]
  have hcell : cellIdx l v (sh a (lenA l I a) s) (1 - a) = cellIdx l v s (1 - a) := by
    rw [hsh_idx, hs_idx, nxtCell, Function.update_of_ne hne]
  have hpos : cellPos l v (1 - a) (sh a (lenA l I a) s) = cellPos l v (1 - a) s := by
    unfold cellPos; rw [hcoord, hcell]
  have hlen : lenS l v (1 - a) (sh a (lenA l I a) s) = lenS l v (1 - a) s := by
    unfold lenS; rw [hcell]
  unfold transGood
  rw [hpos, hlen]

end Geometry

section Counts

variable [Mesh] {L : ℕ} [NeZero L]

/-- At most `4 * b + 2` lines in `cross l v I a` fail `transGood b`. -/
lemma transGood_bad_card_le {b l : ℕ} (hl : 1 ≤ l) (hL : l ≤ L) (v I : T2 L) (a : Fin 2)
    (hI : ValidCell l I) :
    ((cross l v I a).filter fun s => ¬transGood b l v a s).card ≤ 4 * b + 2 := by
  set d' := lenCell l L (1 - a).val (I (1 - a)).val with hd'
  set B := Finset.range (2 * b + 1) ∪ Finset.Ico (d' - (2 * b + 1)) d' with hB
  have hBcard : B.card ≤ 4 * b + 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_range, Nat.card_Ico]
    omega
  refine (Finset.card_le_card_of_injOn (fun s => cellPos l v (1 - a) s) ?_ ?_).trans hBcard
  · intro s hs
    have hsf := Finset.mem_filter.mp (Finset.mem_coe.mp hs)
    have hidx : cellIdx l v s = I := (Finset.mem_filter.mp hsf.1).2.1
    have hlt : cellPos l v (1 - a) s < d' := by
      have := cellPos_lt l hl hL v s (1 - a)
      rwa [hidx] at this
    have hlen : lenS l v (1 - a) s = d' := by unfold lenS; rw [hidx]
    have hnt := hsf.2
    unfold transGood at hnt
    rw [hlen] at hnt
    simp only [Finset.mem_coe, hB, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  · intro s hs t ht hEq
    exact cellPos_trans_injOn hl hL v I a hI
      (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1) hEq

/-- Under `WallQuiet (8 * b + 4)`, at most `(4 * b + 1) * κ * l` lines in `cross l v I a` fail
`wallFree (6 * b + 4) b`. -/
lemma wallFree_bad_card_le {b l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (hbl : 2 * b < l)
    (v I : T2 L) (ω : T2 L → Label (T2 L)) (κ : ℝ) (a : Fin 2)
    (hI : ValidCell l I) (hwq : WallQuiet (8 * b + 4) l v ω κ I) :
    (((cross l v I a).filter fun s => ¬wallFree (6 * b + 4) b l v ω a s).card : ℝ) ≤
      (4 * (b : ℝ) + 1) * κ * (l : ℝ) := by
  have hL1 : l ≤ L := by omega
  set W := (ω I).2.filter fun y => nearWallSite (8 * b + 4) l v a y with hW
  let fiber (y : T2 L) : Finset (T2 L) :=
    (cross l v I a).filter fun s => |(cellPos l v (1 - a) s : ℤ) - (cellPos l v (1 - a) y : ℤ)| ≤ 2 * b
  have hsub : ((cross l v I a).filter fun s => ¬wallFree (6 * b + 4) b l v ω a s) ⊆
      W.biUnion fiber := by
    intro s hs
    obtain ⟨hscross, hnw⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsidx, hspos⟩ := (Finset.mem_filter.mp hscross).2
    unfold wallFree at hnw
    push Not at hnw
    obtain ⟨p, hplt, hwall, hbad⟩ := hnw
    set x := Ln.stp a s p with hx
    have hrun := cell_run hl hL v a s hspos p hplt
    have hxidx : cellIdx l v x = I := hrun.1.trans hsidx
    have hxpos : cellPos l v a x = p := hrun.2
    have hlenx : lenS l v a x = lenS l v a s := by unfold lenS; rw [hxidx, hsidx]
    have htransx : cellPos l v (1 - a) x = cellPos l v (1 - a) s := by
      have hne : (1 - a : Fin 2) ≠ a := one_sub_ne a
      have hxc : x (1 - a) = s (1 - a) := by simp [hx, Ln.stp, hne]
      unfold cellPos; rw [hxc, hxidx, hsidx]
    obtain ⟨y, hyidx, hyflip, hynear⟩ := hbad
    have hyI : cellIdx l v y = I := hyidx.trans hxidx
    have hyW : y ∈ W := by
      refine Finset.mem_filter.mpr ⟨by rwa [← hyI], ?_⟩
      have hda := near_cellPos_diff_le hl hL hbl hyidx hynear a
      have hleny : lenS l v a y = lenS l v a s := by unfold lenS; rw [hyI, hsidx]
      rw [hxpos] at hda
      unfold nearWallSite
      rw [hleny]
      rw [abs_le] at hda
      rcases hwall with h1 | h2
      · left; omega
      · right; omega
    refine Finset.mem_biUnion.mpr ⟨y, hyW, Finset.mem_filter.mpr ⟨hscross, ?_⟩⟩
    have hdt := near_cellPos_diff_le hl hL hbl hyidx hynear (1 - a)
    rwa [htransx] at hdt
  have hfib : ∀ y, (fiber y).card ≤ 4 * b + 1 := by
    intro y
    set J := Finset.Icc ((cellPos l v (1 - a) y : ℤ) - 2 * b) ((cellPos l v (1 - a) y : ℤ) + 2 * b)
    have hJ : J.card = 4 * b + 1 := by
      rw [Int.card_Icc]; omega
    rw [← hJ]
    refine Finset.card_le_card_of_injOn (fun s => (cellPos l v (1 - a) s : ℤ)) ?_ ?_
    · intro s hs
      have hsf := (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
      rw [abs_le] at hsf
      refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr ?_)
      dsimp only
      omega
    · intro s hs t ht hEq
      have hEq' : cellPos l v (1 - a) s = cellPos l v (1 - a) t := Int.ofNat.inj hEq
      exact cellPos_trans_injOn hl hL1 v I a hI
        (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).1)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1) hEq'
  have hnat : ((cross l v I a).filter fun s => ¬wallFree (6 * b + 4) b l v ω a s).card ≤
      W.card * (4 * b + 1) := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    calc ∑ y ∈ W, (fiber y).card ≤ ∑ _y ∈ W, (4 * b + 1) := Finset.sum_le_sum fun y _ => hfib y
      _ = W.card * (4 * b + 1) := by simp
  have hR : (((cross l v I a).filter fun s => ¬wallFree (6 * b + 4) b l v ω a s).card : ℝ) ≤
      (W.card : ℝ) * (4 * (b : ℝ) + 1) := by exact_mod_cast hnat
  have hWle : (W.card : ℝ) ≤ κ * (l : ℝ) := hwq a
  calc (((cross l v I a).filter fun s => ¬wallFree (6 * b + 4) b l v ω a s).card : ℝ)
      ≤ (W.card : ℝ) * (4 * (b : ℝ) + 1) := hR
    _ ≤ (κ * (l : ℝ)) * (4 * (b : ℝ) + 1) := mul_le_mul_of_nonneg_right hWle (by positivity)
    _ = (4 * (b : ℝ) + 1) * κ * (l : ℝ) := by ring

/-- Total bad-site count across all reflected lines of cell `I`. -/
lemma sum_lineBad_card_le {b l K : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (hK : 2 ^ K ≤ 16 * l)
    (v I : T2 L) (ω : T2 L → Label (T2 L)) (a : Fin 2) (hI : ValidCell l I) :
    ∑ s ∈ cross l v I a, (lineBad l v a K (badSite b l v ω) s).card ≤
      18 * (4 * b + 1) ^ 2 * (ω I).2.card := by
  have hL1 : l ≤ L := by omega
  have hlenA : l ≤ lenA l I a := (len_bounds l hl hL1 I a hI).1
  have hline : ∀ s ∈ cross l v I a,
      (lineBad l v a K (badSite b l v ω) s).card ≤
        18 * ∑ t ∈ Finset.range (lenA l I a), if badSite b l v ω (sh a t s) then 1 else 0 := by
    intro s hs
    have hsidx : cellIdx l v s = I := (Finset.mem_filter.mp hs).2.1
    have hlenS : lenS l v a s = lenA l I a := by unfold lenS lenA; rw [hsidx]
    have hd1 : 1 ≤ lenA l I a := hl.trans hlenA
    set S := lineBad l v a K (badSite b l v ω) s with hS
    have hmap : ∀ p ∈ S, fold (lenA l I a) p ∈ Finset.range (lenA l I a) := fun p _ =>
      Finset.mem_range.mpr (fold_lt hd1 p)
    have hcard : S.card = ∑ t ∈ Finset.range (lenA l I a), (S.filter fun p => fold (lenA l I a) p = t).card := by
      have h1 := Finset.sum_card_fiberwise_eq_card_filter S (Finset.range (lenA l I a)) (fold (lenA l I a))
      rw [Finset.filter_true_of_mem hmap] at h1
      exact h1.symm
    rw [hcard, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases hbt : badSite b l v ω (sh a t s)
    · rw [ite_eq_left hbt, mul_one]
      refine fold_fiber hd1 t S fun p hp => ?_
      have hpr := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      omega
    · rw [ite_eq_right hbt, mul_zero]
      have hemp : (S.filter fun p => fold (lenA l I a) p = t) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨hpS, hpt⟩ := Finset.mem_filter.mp hp
        have hpbad := (Finset.mem_filter.mp hpS).2
        unfold onLine Ln.stp at hpbad
        rw [hlenS, hpt] at hpbad
        exact hbt hpbad
      rw [hemp, Finset.card_empty]
  have hsum1 : ∑ s ∈ cross l v I a, (lineBad l v a K (badSite b l v ω) s).card ≤
      18 * ((fullCell l v I).filter fun x => badSite b l v ω x).card := by
    refine (Finset.sum_le_sum hline).trans ?_
    rw [← Finset.mul_sum]
    refine Nat.mul_le_mul_left 18 ?_
    have hreal : (∑ s ∈ cross l v I a, ∑ t ∈ Finset.range (lenA l I a),
        if badSite b l v ω (sh a t s) then (1 : ℝ) else 0) =
        ∑ x : T2 L, if cellIdx l v x = I then (if badSite b l v ω x then (1 : ℝ) else 0) else 0 :=
      (sum_first l hl hL v I a hI (fun x => if badSite b l v ω x then (1 : ℝ) else 0)).symm
    have hfc : (∑ x : T2 L, if cellIdx l v x = I then (if badSite b l v ω x then (1 : ℝ) else 0) else 0) =
        (((fullCell l v I).filter fun x => badSite b l v ω x).card : ℝ) := by
      rw [← Finset.sum_filter]
      change ∑ x ∈ fullCell l v I, (if badSite b l v ω x then (1 : ℝ) else 0) = _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hnat : ((∑ s ∈ cross l v I a, ∑ t ∈ Finset.range (lenA l I a),
        if badSite b l v ω (sh a t s) then (1 : ℕ) else 0 : ℕ) : ℝ) =
        (((fullCell l v I).filter fun x => badSite b l v ω x).card : ℝ) := by
      rw [← hfc, ← hreal]
      push_cast
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    exact_mod_cast hnat.le
  refine hsum1.trans ?_
  rw [mul_assoc]
  refine Nat.mul_le_mul_left 18 ?_
  have hbad_sub : ((fullCell l v I).filter fun x => badSite b l v ω x) ⊆
      (ω I).2.biUnion fun y => (offBox (2 * b)).image fun u => y + tor2 u := by
    intro x hx
    obtain ⟨hxfc, y, hyidx, hyflip, u, hu, hxu⟩ := Finset.mem_filter.mp hx
    have hxI : cellIdx l v x = I := (Finset.mem_filter.mp hxfc).2
    have hyI : cellIdx l v y = I := hyidx.trans hxI
    rw [hyI] at hyflip
    refine Finset.mem_biUnion.mpr ⟨y, hyflip, Finset.mem_image.mpr ⟨u, mem_offBox.mpr hu, hxu.symm⟩⟩
  refine (Finset.card_le_card hbad_sub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ y ∈ (ω I).2, ((offBox (2 * b)).image fun u => y + tor2 u).card
      ≤ ∑ _y ∈ (ω I).2, (offBox (2 * b)).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = (ω I).2.card * (offBox (2 * b)).card := by simp
    _ = (4 * b + 1) ^ 2 * (ω I).2.card := by
      rw [card_offBox, mul_comm]; ring_nf

/-- Bad lines among `transGood` lines (no `1 / l` term!). Used for both Target 1 and Step 3 weak walls. -/
lemma nonTrans_bad_card_le {b l K : ℕ} {ϑ₀ κ : ℝ} {v I : T2 L} {Y : Finset (T2 L)}
    {ω : T2 L → Label (T2 L)} (a : Fin 2)
    (hl : 5 ≤ l) (hL : 2 * l ≤ L) (hbl : 2 * b < l)
    (hK1 : 4 * l ≤ 2 ^ K) (hK2 : 2 ^ K ≤ 16 * l)
    (hκ : 0 < κ) (hϑ : 0 < ϑ₀)
    (hI : ValidCell l I) (hreg : RegCell (8 * b + 4) l v Y ω κ I) :
    (((cross l v I a).filter fun s => transGood b l v a s ∧ ¬GoodLine31 b l K ϑ₀ v ω a s).card : ℝ) ≤
      C_line b * (κ ^ 2 / ϑ₀ + κ) * ((cross l v I a).card : ℝ) := by
  have hl1 : 1 ≤ l := by omega
  have hcross_ge : (l : ℝ) ≤ ((cross l v I a).card : ℝ) := by
    exact_mod_cast (card_cross l hl1 hL v I a hI).1
  by_cases hκ1 : 1 ≤ κ
  · have h1 : (1 : ℝ) ≤ C_line b * (κ ^ 2 / ϑ₀ + κ) := by
      have hC := C_line_ge_two b
      have hpos : 0 ≤ κ ^ 2 / ϑ₀ := by positivity
      nlinarith
    have hsub : (((cross l v I a).filter fun s =>
        transGood b l v a s ∧ ¬GoodLine31 b l K ϑ₀ v ω a s).card : ℝ) ≤
        ((cross l v I a).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    exact hsub.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h1)
  push Not at hκ1
  set S1 := (cross l v I a).filter fun s => ¬wallFree (6 * b + 4) b l v ω a s
  set S2 := (cross l v I a).filter fun s => ϑ₀ * (l : ℝ) < ((lineBad l v a K (badSite b l v ω) s).card : ℝ)
  set S3 := (cross l v I a).filter fun s => 2 ^ (K - 1) < 4 * (lineBad l v a K (badSite b l v ω) s).card
  have hsub : ((cross l v I a).filter fun s => transGood b l v a s ∧ ¬GoodLine31 b l K ϑ₀ v ω a s) ⊆
      S1 ∪ S2 ∪ S3 := by
    intro s hs
    obtain ⟨hscross, htr, hng⟩ := Finset.mem_filter.mp hs
    unfold GoodLine31 at hng
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, hscross, true_and]
    by_contra h
    push Not at h
    exact hng ⟨htr, h.1.1, h.1.2, h.2⟩
  have hU : (((cross l v I a).filter fun s => transGood b l v a s ∧ ¬GoodLine31 b l K ϑ₀ v ω a s).card : ℝ) ≤
      (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by
    have hnat := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast hnat
  have hS1 : (S1.card : ℝ) ≤ (4 * (b : ℝ) + 1) * κ * (l : ℝ) :=
    wallFree_bad_card_le hl1 hL hbl v I ω κ a hI hreg.2.2
  have htot : ∑ s ∈ cross l v I a, ((lineBad l v a K (badSite b l v ω) s).card : ℝ) ≤
      18 * (4 * (b : ℝ) + 1) ^ 2 * (κ ^ 2 * (l : ℝ) ^ 2) := by
    have hnat := sum_lineBad_card_le (b := b) hl1 hL hK2 v I ω a hI
    have hR : ∑ s ∈ cross l v I a, ((lineBad l v a K (badSite b l v ω) s).card : ℝ) ≤
        18 * (4 * (b : ℝ) + 1) ^ 2 * ((ω I).2.card : ℝ) := by exact_mod_cast hnat
    exact hR.trans (mul_le_mul_of_nonneg_left hreg.2.1 (by positivity))
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hS2 : (S2.card : ℝ) ≤ 18 * (4 * (b : ℝ) + 1) ^ 2 * (κ ^ 2 / ϑ₀) * (l : ℝ) := by
    have hm : (S2.card : ℝ) * (ϑ₀ * (l : ℝ)) ≤
        ∑ s ∈ cross l v I a, ((lineBad l v a K (badSite b l v ω) s).card : ℝ) := by
      calc (S2.card : ℝ) * (ϑ₀ * (l : ℝ)) = ∑ _s ∈ S2, (ϑ₀ * (l : ℝ)) := by simp
        _ ≤ ∑ s ∈ S2, ((lineBad l v a K (badSite b l v ω) s).card : ℝ) :=
          Finset.sum_le_sum fun s hs => (Finset.mem_filter.mp hs).2.le
        _ ≤ ∑ s ∈ cross l v I a, ((lineBad l v a K (badSite b l v ω) s).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have hm2 := hm.trans htot
    rw [← le_div_iff₀ (by positivity)] at hm2
    exact hm2.trans_eq (by field_simp)
  have hS3 : (S3.card : ℝ) ≤ 36 * (4 * (b : ℝ) + 1) ^ 2 * κ * (l : ℝ) := by
    have hKpos : 1 ≤ K := by
      by_contra h; have : K = 0 := by omega
      rw [this] at hK1; omega
    have h2K : 2 * l ≤ 2 ^ (K - 1) := by
      have : 2 ^ K = 2 * 2 ^ (K - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hKpos]
      omega
    have hm : (S3.card : ℝ) * ((l : ℝ) / 2) ≤
        ∑ s ∈ cross l v I a, ((lineBad l v a K (badSite b l v ω) s).card : ℝ) := by
      calc (S3.card : ℝ) * ((l : ℝ) / 2) = ∑ _s ∈ S3, ((l : ℝ) / 2) := by simp
        _ ≤ ∑ s ∈ S3, ((lineBad l v a K (badSite b l v ω) s).card : ℝ) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hgt := (Finset.mem_filter.mp hs).2
          have hnat : 2 * l ≤ 4 * (lineBad l v a K (badSite b l v ω) s).card := by omega
          have hR : 2 * (l : ℝ) ≤ 4 * ((lineBad l v a K (badSite b l v ω) s).card : ℝ) := by exact_mod_cast hnat
          linarith
        _ ≤ ∑ s ∈ cross l v I a, ((lineBad l v a K (badSite b l v ω) s).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have hm2 := hm.trans htot
    have hκsq : κ ^ 2 ≤ κ := by nlinarith
    have hstep : (S3.card : ℝ) ≤ 36 * (4 * (b : ℝ) + 1) ^ 2 * κ ^ 2 * (l : ℝ) := by
      have : (S3.card : ℝ) * (l : ℝ) ≤ 36 * (4 * (b : ℝ) + 1) ^ 2 * κ ^ 2 * (l : ℝ) ^ 2 := by linarith
      nlinarith
    exact hstep.trans (by
      have : 0 ≤ 36 * (4 * (b : ℝ) + 1) ^ 2 * (l : ℝ) := by positivity
      nlinarith)
  have hsum_le : (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) ≤
      C_line b * (κ ^ 2 / ϑ₀ + κ) * (l : ℝ) := by
    have h1 : (4 * (b : ℝ) + 1) + 36 * (4 * (b : ℝ) + 1) ^ 2 ≤ C_line b := by
      unfold C_line
      nlinarith
    have h2 : 18 * (4 * (b : ℝ) + 1) ^ 2 ≤ C_line b := by
      unfold C_line
      have : (0 : ℝ) ≤ (4 * (b : ℝ) + 1) ^ 2 := sq_nonneg _
      nlinarith
    have hkl : 0 ≤ κ * (l : ℝ) := by positivity
    have hkv : 0 ≤ κ ^ 2 / ϑ₀ * (l : ℝ) := by positivity
    nlinarith
  have hCnn : 0 ≤ C_line b * (κ ^ 2 / ϑ₀ + κ) := by
    have := C_line_pos b; positivity
  exact (hU.trans hsum_le).trans (mul_le_mul_of_nonneg_left hcross_ge hCnn)

/-- **Target 1**: Deterministic bound on the fraction of bad lines in a `RegCell (8 * b + 4)` cell. -/
theorem goodLines_card_ge {b l K : ℕ} {ϑ₀ κ : ℝ} {v I : T2 L} {Y : Finset (T2 L)}
    {ω : T2 L → Label (T2 L)} (a : Fin 2)
    (hl : 5 ≤ l) (hL : 2 * l ≤ L) (hK1 : 4 * l ≤ 2 ^ K) (hK2 : 2 ^ K ≤ 16 * l)
    (hκ : 0 < κ) (hϑ : 0 < ϑ₀)
    (hI : ValidCell l I) (hreg : RegCell (8 * b + 4) l v Y ω κ I) :
    (((cross l v I a \ goodLines b l K ϑ₀ v ω a I).card : ℝ)) ≤
      C_line b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ)) * ((cross l v I a).card : ℝ) := by
  have hl1 : 1 ≤ l := by omega
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  by_cases hbl : 2 * b < l
  swap
  · have h1 : (1 : ℝ) ≤ C_line b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ)) := by
      have hlb : (l : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast (not_lt.mp hbl)
      have hC : 2 * (b : ℝ) ≤ C_line b := by
        unfold C_line
        have : (0 : ℝ) ≤ 54 * ((4 * (b : ℝ) + 1) ^ 2) := by positivity
        linarith
      have hinv : (1 : ℝ) ≤ C_line b * (1 / (l : ℝ)) := by
        rw [mul_one_div, one_le_div hlpos]
        exact hlb.trans hC
      have hpos : 0 ≤ C_line b * (κ ^ 2 / ϑ₀ + κ) := by
        have := C_line_pos b; positivity
      linarith
    have hsub : ((cross l v I a \ goodLines b l K ϑ₀ v ω a I).card : ℝ) ≤ ((cross l v I a).card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    exact hsub.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h1)
  have hsub : cross l v I a \ goodLines b l K ϑ₀ v ω a I ⊆
      ((cross l v I a).filter fun s => ¬transGood b l v a s) ∪
      ((cross l v I a).filter fun s => transGood b l v a s ∧ ¬GoodLine31 b l K ϑ₀ v ω a s) := by
    intro s hs
    obtain ⟨hscross, hng⟩ := Finset.mem_sdiff.mp hs
    have hng' : ¬GoodLine31 b l K ϑ₀ v ω a s := fun hg =>
      hng (Finset.mem_filter.mpr ⟨hscross, hg⟩)
    by_cases htr : transGood b l v a s
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hscross, htr, hng'⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hscross, htr⟩)
  have hU : ((cross l v I a \ goodLines b l K ϑ₀ v ω a I).card : ℝ) ≤
      (((cross l v I a).filter fun s => ¬transGood b l v a s).card : ℝ) +
      (((cross l v I a).filter fun s => transGood b l v a s ∧ ¬GoodLine31 b l K ϑ₀ v ω a s).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have htr : (((cross l v I a).filter fun s => ¬transGood b l v a s).card : ℝ) ≤
      C_line b * (1 / (l : ℝ)) * ((cross l v I a).card : ℝ) := by
    have hnat := transGood_bad_card_le (b := b) hl1 (by omega) v I a hI
    have hR : (((cross l v I a).filter fun s => ¬transGood b l v a s).card : ℝ) ≤ 4 * (b : ℝ) + 2 := by
      exact_mod_cast hnat
    have hC : 4 * (b : ℝ) + 2 ≤ C_line b := by
      unfold C_line
      have : (0 : ℝ) ≤ 54 * ((4 * (b : ℝ) + 1) ^ 2) := by positivity
      linarith
    have hcross_ge : (l : ℝ) ≤ ((cross l v I a).card : ℝ) := by
      exact_mod_cast (card_cross l hl1 hL v I a hI).1
    have h1 : (1 : ℝ) ≤ (1 / (l : ℝ)) * ((cross l v I a).card : ℝ) := by
      rw [one_div_mul_eq_div, one_le_div hlpos]; exact hcross_ge
    calc (((cross l v I a).filter fun s => ¬transGood b l v a s).card : ℝ)
        ≤ C_line b := hR.trans hC
      _ ≤ C_line b * ((1 / (l : ℝ)) * ((cross l v I a).card : ℝ)) :=
        le_mul_of_one_le_right (C_line_pos b).le h1
      _ = C_line b * (1 / (l : ℝ)) * ((cross l v I a).card : ℝ) := by ring
  have hnt := nonTrans_bad_card_le a hl hL hbl hK1 hK2 hκ hϑ hI hreg
  linarith

/-- Lower bound on the number of good lines in a `RegCell (8 * b + 4)` cell. -/
lemma goodLines_card_lower {b l K : ℕ} {ϑ₀ κ : ℝ} {v I : T2 L} {Y : Finset (T2 L)}
    {ω : T2 L → Label (T2 L)} (a : Fin 2)
    (hl : 5 ≤ l) (hL : 2 * l ≤ L) (hK1 : 4 * l ≤ 2 ^ K) (hK2 : 2 ^ K ≤ 16 * l)
    (hκ : 0 < κ) (hϑ : 0 < ϑ₀)
    (hI : ValidCell l I) (hreg : RegCell (8 * b + 4) l v Y ω κ I) :
    (1 - C_line b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ))) * ((cross l v I a).card : ℝ) ≤
      ((goodLines b l K ϑ₀ v ω a I).card : ℝ) := by
  have hsub : goodLines b l K ϑ₀ v ω a I ⊆ cross l v I a := Finset.filter_subset _ _
  have hadd : (cross l v I a \ goodLines b l K ϑ₀ v ω a I).card + (goodLines b l K ϑ₀ v ω a I).card =
      (cross l v I a).card := Finset.card_sdiff_add_card_eq_card hsub
  have haddR : ((cross l v I a \ goodLines b l K ϑ₀ v ω a I).card : ℝ) +
      ((goodLines b l K ϑ₀ v ω a I).card : ℝ) = ((cross l v I a).card : ℝ) := by
    exact_mod_cast hadd
  have hge := goodLines_card_ge a hl hL hK1 hK2 hκ hϑ hI hreg
  linarith

/-- Corollary of Target 1: when the bad-line fraction is at most `1 / 2`, `goodLines` is nonempty. -/
theorem goodLines_nonempty {b l K : ℕ} {ϑ₀ κ : ℝ} {v I : T2 L} {Y : Finset (T2 L)}
    {ω : T2 L → Label (T2 L)} (a : Fin 2)
    (hl : 5 ≤ l) (hL : 2 * l ≤ L) (hK1 : 4 * l ≤ 2 ^ K) (hK2 : 2 ^ K ≤ 16 * l)
    (hκ : 0 < κ) (hϑ : 0 < ϑ₀)
    (hsmall : C_line b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ)) ≤ 1 / 2)
    (hI : ValidCell l I) (hreg : RegCell (8 * b + 4) l v Y ω κ I) :
    (goodLines b l K ϑ₀ v ω a I).Nonempty := by
  have hlow := goodLines_card_lower a hl hL hK1 hK2 hκ hϑ hI hreg
  have hcross : (5 : ℝ) ≤ ((cross l v I a).card : ℝ) := by
    have := (card_cross l (by omega) hL v I a hI).1
    exact_mod_cast (hl.trans this)
  have hpos : (0 : ℝ) < ((goodLines b l K ϑ₀ v ω a I).card : ℝ) := by nlinarith
  exact Finset.card_pos.mp (by exact_mod_cast hpos)

omit [Mesh] in
/-- Helper: `C_line b * (κ² / ϑ₀ + κ + 1 / l) ≤ 1 / 4` implies `8 ≤ l` and `2 * b < l`. -/
lemma l_ge_of_small {b l : ℕ} {ϑ₀ κ : ℝ} (hl : 5 ≤ l) (hκ : 0 < κ) (hϑ : 0 < ϑ₀)
    (hsmall : C_line b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ)) ≤ 1 / 4) :
    8 ≤ l ∧ 2 * b < l := by
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have h1 : C_line b * (1 / (l : ℝ)) ≤ 1 / 4 := by
    have hpos : 0 ≤ C_line b * (κ ^ 2 / ϑ₀ + κ) := by
      have := C_line_pos b; positivity
    linarith
  have h2 : 4 * C_line b ≤ (l : ℝ) := by
    rw [mul_one_div, div_le_iff₀ hlpos] at h1
    linarith
  have hC : 8 * (b : ℝ) + 4 ≤ C_line b := by
    unfold C_line
    have : (0 : ℝ) ≤ 54 * ((4 * (b : ℝ) + 1) ^ 2) := by positivity
    linarith
  have h8 : (8 : ℝ) ≤ (l : ℝ) := by linarith
  have h2b : 2 * (b : ℝ) < (l : ℝ) := by linarith
  exact ⟨by exact_mod_cast h8, by exact_mod_cast h2b⟩

end Counts

end SquareTJ.Large31
