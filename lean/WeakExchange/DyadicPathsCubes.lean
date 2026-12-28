-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.DyadicPathsWalk
import Mathlib

/-!
# Explicit path counting and summed scalar estimates on torus cubes

This module proves:
1. Torus cube and torus ball geometry (`cube` cardinality, diameter, and boundary bond count
   between disjoint cubes; `torusBall` volume bound).
2. Wall-bond spacing (`HasWallSpacing`) along 1D coordinate geodesics, showing that any product
   of 1D cyclic interval partitions of minimum interval length `l` has at most
   `D * (1 + dist / l)` wall bonds along `torusPath z z'`.
3. Explicit combinatorial path-incidence bounds and summed scalar estimates over pairs
   `(z, z') ∈ cube q w ×ˢ cube q' w'`, together with the two-cube stopped-path mean-difference
   inequality for `cubeMean`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Paths

open HubbardCoexistence HubbardFerro HubbardSurface

/-! ## Torus cubes, balls, and inter-cube bond counts -/

section CubeGeometry

/-- Cyclic 1D interval `{a, a + 1, ..., a + (q - 1)}` in `ZMod L`. -/
def interval1D {L : ℕ} (q : ℕ) (a : ZMod L) : Finset (ZMod L) :=
  (Finset.range q).image fun t : ℕ => a + (t : ZMod L)

lemma card_interval1D_le {L : ℕ} (q : ℕ) (a : ZMod L) :
    (interval1D q a).card ≤ q :=
  Finset.card_image_le.trans (by simp)

lemma mem_interval1D_of_val_lt {L : ℕ} [NeZero L] {q : ℕ} {a y : ZMod L}
    (h : (y - a).val < q) : y ∈ interval1D q a := by
  refine Finset.mem_image.mpr ⟨(y - a).val, Finset.mem_range.mpr h, ?_⟩
  rw [ZMod.natCast_zmod_val, add_sub_cancel]

lemma mem_interval1D_iff {L : ℕ} [NeZero L] {q : ℕ} (hq : q ≤ L) {a y : ZMod L} :
    y ∈ interval1D q a ↔ (y - a).val < q := by
  refine ⟨fun hy => ?_, mem_interval1D_of_val_lt⟩
  rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
  have ht' : t < q := Finset.mem_range.mp ht
  rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (ht'.trans_le hq)]
  exact ht'

lemma card_interval1D_eq {L : ℕ} [NeZero L] {q : ℕ} (hq : q ≤ L) (a : ZMod L) :
    (interval1D q a).card = q := by
  unfold interval1D
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro t₁ ht₁ t₂ ht₂ heq
  have h1 : t₁ < L := (Finset.mem_range.mp ht₁).trans_le hq
  have h2 : t₂ < L := (Finset.mem_range.mp ht₂).trans_le hq
  have hc : (t₁ : ZMod L) = (t₂ : ZMod L) := add_left_cancel heq
  have hv := congrArg ZMod.val hc
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv

lemma mem_cube_self {D L : ℕ} [NeZero L] {q : ℕ} (hq : 1 ≤ q) (w : Site D L) :
    w ∈ cube q w := by
  rw [cube, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun j => ?_⟩
  simp only [sub_self, ZMod.val_zero]
  omega

lemma cube_nonempty {D L : ℕ} [NeZero L] {q : ℕ} (hq : 1 ≤ q) (w : Site D L) :
    (cube q w).Nonempty :=
  ⟨w, mem_cube_self hq w⟩

lemma cube_one {D L : ℕ} [NeZero L] (w : Site D L) :
    cube 1 w = {w} := by
  ext y
  simp only [cube, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Nat.lt_one_iff]
  refine ⟨fun h => funext fun j => sub_eq_zero.mp ((ZMod.val_eq_zero _).mp (h j)), ?_⟩
  rintro rfl j
  simp

lemma cube_eq_piFinset {D L : ℕ} [NeZero L] {q : ℕ} (hq : q ≤ L) (w : Site D L) :
    cube q w = Fintype.piFinset fun j : Fin D => interval1D q (w j) := by
  ext y
  simp [cube, Fintype.mem_piFinset, mem_interval1D_iff hq]

lemma card_cube_eq {D L : ℕ} [NeZero L] {q : ℕ} (hq : q ≤ L) (w : Site D L) :
    (cube q w).card = q ^ D := by
  rw [cube_eq_piFinset hq, Fintype.card_piFinset]
  simp [card_interval1D_eq hq]

lemma torusMaxDist_le_of_mem_cube {D L : ℕ} [NeZero L] {q : ℕ} (_hq : 1 ≤ q)
    {w x y : Site D L} (hx : x ∈ cube q w) (hy : y ∈ cube q w) :
    torusMaxDist x y ≤ q - 1 := by
  rw [cube, Finset.mem_filter] at hx hy
  rw [torusMaxDist_eq_sup]
  refine Finset.sup_le fun j _ => ?_
  have ha : (x j - w j).val < q := hx.2 j
  have hb : (y j - w j).val < q := hy.2 j
  have haL : (x j - w j).val < L := ZMod.val_lt _
  have hbL : (y j - w j).val < L := ZMod.val_lt _
  set a := (x j - w j).val
  set b := (y j - w j).val
  have hdiff : y j - x j = (y j - w j) - (x j - w j) := by ring
  unfold torusDist1D
  rw [hdiff]
  rcases le_total a b with hab | hba
  · have hcast : ((y j - w j) - (x j - w j) : ZMod L) = ((b - a : ℕ) : ZMod L) := by
      rw [Nat.cast_sub hab, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact (min_le_left _ _).trans (by omega)
  · by_cases heq : a = b
    · have h0 : (y j - w j) - (x j - w j) = 0 :=
        sub_eq_zero.mpr (ZMod.val_injective L heq.symm)
      rw [h0, ZMod.val_zero]
      exact (min_le_left _ _).trans (Nat.zero_le _)
    · have hcast : ((y j - w j) - (x j - w j) : ZMod L) = ((L - (a - b) : ℕ) : ZMod L) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_sub hba,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      exact (min_le_right _ _).trans (by omega)

/-- Closed `torusMaxDist`-ball of radius `R` around `v`. -/
def torusBall {D L : ℕ} [NeZero L] (v : Site D L) (R : ℕ) : Finset (Site D L) :=
  Finset.univ.filter fun y => torusMaxDist y v ≤ R

lemma mem_torusBall {D L : ℕ} [NeZero L] {v y : Site D L} {R : ℕ} :
    y ∈ torusBall v R ↔ torusMaxDist y v ≤ R := by
  simp [torusBall]

lemma card_torusBall_le {D L : ℕ} [NeZero L] (v : Site D L) (R : ℕ) :
    (torusBall v R).card ≤ (2 * R + 1) ^ D := by
  let box := Fintype.piFinset fun _ : Fin D => Finset.Icc (-(R : ℤ)) (R : ℤ)
  let shift (k : Fin D → ℤ) : Site D L := fun j => v j + (k j : ZMod L)
  have hsub : torusBall v R ⊆ box.image shift := by
    intro y hy
    rw [mem_torusBall, torusMaxDist_comm, torusMaxDist_eq_sup] at hy
    have hcoord : ∀ j : Fin D, ∃ kj : ℤ, -(R : ℤ) ≤ kj ∧ kj ≤ R ∧
        y j = v j + (kj : ZMod L) := by
      intro j
      have hj : torusDist1D (v j) (y j) ≤ R :=
        (Finset.le_sup (f := fun i => torusDist1D (v i) (y i)) (Finset.mem_univ j)).trans hy
      unfold torusDist1D at hj
      set u := (y j - v j).val
      have huL : u < L := ZMod.val_lt _
      by_cases hu : u ≤ R
      · refine ⟨(u : ℤ), by omega, by omega, ?_⟩
        rw [Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]
      · have hR' : L - u ≤ R := by omega
        refine ⟨-((L - u : ℕ) : ℤ), by omega, by omega, ?_⟩
        rw [Int.cast_neg, Int.cast_natCast, Nat.cast_sub huL.le, ZMod.natCast_self,
          zero_sub, neg_neg, ZMod.natCast_zmod_val, add_sub_cancel]
    choose k hk1 hk2 hkeq using hcoord
    refine Finset.mem_image.mpr ⟨k, Fintype.mem_piFinset.mpr fun j =>
      Finset.mem_Icc.mpr ⟨hk1 j, hk2 j⟩, funext fun j => (hkeq j).symm⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Fintype.card_piFinset_const, Int.card_Icc]
  have hlen : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [hlen]

/-- Number of sites in `cube q w` with prescribed `j`-th coordinate `c` is at most `q ^ (D - 1)`. -/
lemma card_cube_slice_le {D L : ℕ} [NeZero L] (q : ℕ) (w : Site D L)
    (j : Fin D) (c : ZMod L) :
    ((cube q w).filter fun x => x j = c).card ≤ q ^ (D - 1) := by
  let s : Fin D → Finset (ZMod L) := fun i => if i = j then {c} else interval1D q (w i)
  have hsub : ((cube q w).filter fun x => x j = c) ⊆ Fintype.piFinset s := by
    intro x hx
    obtain ⟨hxc, hxj⟩ := Finset.mem_filter.mp hx
    have hxw := (Finset.mem_filter.mp hxc).2
    refine Fintype.mem_piFinset.mpr fun i => ?_
    unfold s
    by_cases hij : i = j
    · subst hij; simp [hxj]
    · simp only [hij, ↓reduceIte]
      exact mem_interval1D_of_val_lt (hxw i)
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  calc
    ∏ i : Fin D, (s i).card ≤ ∏ i : Fin D, (if i = j then 1 else q) := by
      refine Finset.prod_le_prod fun i _ => ?_
      unfold s
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]; exact card_interval1D_le q (w i)
    _ = ∏ _i ∈ Finset.univ.erase j, q := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
      congr 1
      ext i
      simp
    _ = q ^ (D - 1) := by
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin]

/-- Two disjoint cubes `cube q w` and `cube q' w'` share at most `2 * D * q ^ (D - 1)`
oriented nearest-neighbor bonds. -/
lemma card_bonds_between_cubes_le {D L : ℕ} [NeZero L] {q q' : ℕ} (_hq : 1 ≤ q)
    (w w' : Site D L) (hdisj : Disjoint (cube q w) (cube q' w')) :
    (((cube q w) ×ˢ (cube q' w')).filter fun e => (torusGraph D L).Adj e.1 e.2).card ≤
      2 * D * q ^ (D - 1) := by
  let W := cube q w
  let W' := cube q' w'
  let facePlus (j : Fin D) : Finset (Site D L × Site D L) :=
    (W.filter fun x => x j = w j + ((q - 1 : ℕ) : ZMod L)).image
      fun x => (x, x + Pi.single j 1)
  let faceMinus (j : Fin D) : Finset (Site D L × Site D L) :=
    (W.filter fun x => x j = w j).image fun x => (x, x - Pi.single j 1)
  have hsub : ((W ×ˢ W').filter fun e => (torusGraph D L).Adj e.1 e.2) ⊆
      Finset.univ.biUnion fun j : Fin D => facePlus j ∪ faceMinus j := by
    rintro ⟨x, y⟩ he
    obtain ⟨hxyW, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨hxW, hyW'⟩ := Finset.mem_product.mp hxyW
    dsimp only at hxW hyW' hadj
    have hy_notW : y ∉ W := Finset.disjoint_right.mp hdisj hyW'
    have hqL : q < L := by
      by_contra hge
      have hall : y ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
        (ZMod.val_lt _).trans_le (not_lt.mp hge)⟩
      exact hy_notW hall
    have hxw := (Finset.mem_filter.mp hxW).2
    obtain ⟨_, j, hplus | hminus⟩ := hadj
    · refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_left _ ?_⟩
      refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxW, ?_⟩, Prod.ext rfl hplus.symm⟩
      have hval_lt : (x j - w j).val < q := hxw j
      have hval_eq : (x j - w j).val = q - 1 := by
        by_contra hne
        have hlt2 : (x j - w j).val + 1 < q := by omega
        have hy_in : y ∈ W := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
          by_cases hij : i = j
          · subst hij
            have h1 : y i - w i = ((x i - w i).val + 1 : ℕ) := by
              rw [hplus, Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one,
                ZMod.natCast_zmod_val]
              ring
            rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt2.trans hqL)]
            exact hlt2
          · rw [hplus, Pi.add_apply, Pi.single_eq_of_ne hij, add_zero]
            exact hxw i
        exact hy_notW hy_in
      rw [← hval_eq, ZMod.natCast_zmod_val, add_sub_cancel]
    · refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_right _ ?_⟩
      have hy_eq : y = x - Pi.single j 1 := by rw [hminus]; abel
      refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxW, ?_⟩, Prod.ext rfl hy_eq.symm⟩
      have hval_lt : (x j - w j).val < q := hxw j
      have hval_eq : (x j - w j).val = 0 := by
        by_contra hne
        have hpos : 1 ≤ (x j - w j).val := Nat.one_le_iff_ne_zero.mpr hne
        have hy_in : y ∈ W := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
          by_cases hij : i = j
          · subst hij
            have h1 : y i - w i = (((x i - w i).val - 1 : ℕ) : ZMod L) := by
              rw [hy_eq, Pi.sub_apply, Pi.single_eq_same, Nat.cast_sub hpos, Nat.cast_one,
                ZMod.natCast_zmod_val]
              ring
            rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
            omega
          · rw [hy_eq, Pi.sub_apply, Pi.single_eq_of_ne hij, sub_zero]
            exact hxw i
        exact hy_notW hy_in
      exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hval_eq)
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc
    ∑ j : Fin D, (facePlus j ∪ faceMinus j).card
      ≤ ∑ _j : Fin D, (q ^ (D - 1) + q ^ (D - 1)) := by
        refine Finset.sum_le_sum fun j _ => (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
        · exact Finset.card_image_le.trans (card_cube_slice_le q w j _)
        · exact Finset.card_image_le.trans (card_cube_slice_le q w j _)
    _ = 2 * D * q ^ (D - 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring

end CubeGeometry

/-! ## Wall-bond spacing and wall count on coordinate geodesics -/

section WallSpacing

/-- Minimum spacing `l` between distinct wall steps along any single coordinate segment
of `torusPath z z'`. -/
def HasWallSpacing {D L : ℕ} (l : ℕ) (wall : Site D L → Site D L → Prop) : Prop :=
  ∀ (z z' : Site D L) (j : Fin D) ⦃t₁ t₂ : ℕ⦄,
    t₁ < t₂ → t₂ < torusDist1D (z j) (z' j) →
    wall (torusSegPt z z' j t₁) (torusSegPt z z' j (t₁ + 1)) →
    wall (torusSegPt z z' j t₂) (torusSegPt z z' j (t₂ + 1)) →
    t₁ + l ≤ t₂

/-- A 1D cell map on `ZMod L` whose proper nonempty fibers are cyclic intervals of length
in `[l, L)`. -/
def IsCyclicIntervalPartition {L : ℕ} (l : ℕ) {α : Type*} (c : ZMod L → α) : Prop :=
  ∀ u v : ZMod L, c u ≠ c v →
    ∃ m : ℕ, ∃ a₀ : ZMod L, l ≤ m ∧ m < L ∧
      ∀ y : ZMod L, c y = c u ↔ y ∈ interval1D m a₀

/-- Any product of 1D cyclic interval partitions of minimum length `l` satisfies
`HasWallSpacing l` for its cell-boundary relation. -/
theorem product_interval_hasWallSpacing {D L l : ℕ} [NeZero L]
    {α : Fin D → Type*} [∀ j, DecidableEq (α j)] (c : ∀ j : Fin D, ZMod L → α j)
    (hc : ∀ j : Fin D, IsCyclicIntervalPartition l (c j)) :
    HasWallSpacing l (fun x y : Site D L => (fun j => c j (x j)) ≠ (fun j => c j (y j))) := by
  intro z z' j t₁ t₂ hlt _ht₂ hw₁ hw₂
  let s (t : ℕ) : ZMod L := step1D (z j) (z' j) t
  have hwall1D : ∀ t : ℕ,
      (fun i => c i (torusSegPt z z' j t i)) ≠ (fun i => c i (torusSegPt z z' j (t + 1) i)) →
      c j (s t) ≠ c j (s (t + 1)) := by
    intro t hne heq
    apply hne
    funext i
    by_cases hij : i = j
    · subst hij; simpa [torusSegPt, s] using heq
    · simp [torusSegPt, hij]
  let S := (Finset.Ioc t₁ t₂).filter fun t => c j (s t) ≠ c j (s (t + 1))
  have ht₂S : t₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩, hwall1D t₂ hw₂⟩
  let t' := S.min' ⟨t₂, ht₂S⟩
  have ht'S : t' ∈ S := Finset.min'_mem S ⟨t₂, ht₂S⟩
  obtain ⟨ht'_ioc, hw_t'⟩ := Finset.mem_filter.mp ht'S
  obtain ⟨ht₁_lt_t', ht'_le_t₂⟩ := Finset.mem_Ioc.mp ht'_ioc
  suffices hsp : t₁ + l ≤ t' from hsp.trans ht'_le_t₂
  have hconst_add : ∀ d : ℕ, t₁ + 1 + d ≤ t' → c j (s (t₁ + 1 + d)) = c j (s (t₁ + 1)) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hhi
      have hd_lt : t₁ + 1 + d < t' := by omega
      have hnotS : t₁ + 1 + d ∉ S := fun hmem =>
        not_le.mpr hd_lt (Finset.min'_le S _ hmem)
      have heq_step : c j (s (t₁ + 1 + d)) = c j (s (t₁ + 1 + d + 1)) := by
        by_contra hne
        exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hne⟩)
      rw [show t₁ + 1 + (d + 1) = t₁ + 1 + d + 1 by omega, ← heq_step]
      exact ih (by omega)
  have hc_t' : c j (s t') = c j (s (t₁ + 1)) := by
    have heq : t₁ + 1 + (t' - (t₁ + 1)) = t' := by omega
    simpa [heq] using hconst_add (t' - (t₁ + 1)) (by omega)
  have hw₁_1D : c j (s t₁) ≠ c j (s (t₁ + 1)) := hwall1D t₁ hw₁
  obtain ⟨m, a₀, hlm, hmL, hfib⟩ := hc j (s (t₁ + 1)) (s t₁) hw₁_1D.symm
  have hin₁ : s (t₁ + 1) ∈ interval1D m a₀ := (hfib _).mp rfl
  have hout₀ : s t₁ ∉ interval1D m a₀ := fun h => hw₁_1D ((hfib _).mpr h)
  have hout₂ : s (t' + 1) ∉ interval1D m a₀ := fun h =>
    hw_t' (hc_t'.trans ((hfib _).mpr h).symm)
  rw [mem_interval1D_iff hmL.le] at hin₁
  by_cases hg : goPlus1D (z j) (z' j) = true
  · have hs_eq : ∀ t, s t = z j + (t : ZMod L) := fun t => by simp [s, step1D, hg]
    have hu0 : (s (t₁ + 1) - a₀).val = 0 := by
      by_contra hne
      have hpos : 1 ≤ (s (t₁ + 1) - a₀).val := Nat.one_le_iff_ne_zero.mpr hne
      apply hout₀
      rw [mem_interval1D_iff hmL.le]
      have h1 : s t₁ - a₀ = (((s (t₁ + 1) - a₀).val - 1 : ℕ) : ZMod L) := by
        rw [Nat.cast_sub hpos, Nat.cast_one, ZMod.natCast_zmod_val, hs_eq, hs_eq]
        push_cast; ring
      rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
    have ha₀ : s (t₁ + 1) = a₀ := sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hu0)
    by_contra hlt_l
    let k := t' - t₁
    have hk : k < m := by omega
    have hstep_k : s (t' + 1) = a₀ + (k : ZMod L) := by
      have hk_eq : t' + 1 = (t₁ + 1) + k := by omega
      rw [← ha₀, hs_eq (t' + 1), hs_eq (t₁ + 1), hk_eq]
      push_cast; ring
    exact hout₂ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, hstep_k.symm⟩)
  · have hs_eq : ∀ t, s t = z j - (t : ZMod L) := fun t => by simp [s, step1D, hg]
    have hum : (s (t₁ + 1) - a₀).val = m - 1 := by
      by_contra hne
      have hlt_m : (s (t₁ + 1) - a₀).val + 1 < m := by omega
      apply hout₀
      rw [mem_interval1D_iff hmL.le]
      have h1 : s t₁ - a₀ = (((s (t₁ + 1) - a₀).val + 1 : ℕ) : ZMod L) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, hs_eq, hs_eq]
        push_cast; ring
      rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt_m.trans hmL)]
      exact hlt_m
    have ha₀ : s (t₁ + 1) = a₀ + ((m - 1 : ℕ) : ZMod L) := by
      rw [← hum, ZMod.natCast_zmod_val, add_sub_cancel]
    by_contra hlt_l
    let k := t' - t₁
    have hk_le : k ≤ m - 1 := by omega
    have hk_lt : m - 1 - k < m := by omega
    have hstep_k : s (t' + 1) = a₀ + ((m - 1 - k : ℕ) : ZMod L) := by
      have hk_eq : t' + 1 = (t₁ + 1) + k := by omega
      have hsub := congrArg (fun x : ZMod L => x - (k : ZMod L)) ha₀
      have hcast : a₀ + ((m - 1 : ℕ) : ZMod L) - (k : ZMod L) =
          a₀ + ((m - 1 - k : ℕ) : ZMod L) := by
        rw [Nat.cast_sub hk_le]; ring
      rw [hs_eq (t' + 1), hk_eq, Nat.cast_add, ← sub_sub, ← hs_eq (t₁ + 1), hsub, hcast]
    exact hout₂ (Finset.mem_image.mpr ⟨m - 1 - k, Finset.mem_range.mpr hk_lt, hstep_k.symm⟩)

private lemma card_spaced_nat_lt {l : ℕ} (_hl : 1 ≤ l) :
    ∀ (m N : ℕ) (S : Finset ℕ), S.card = m + 1 →
      (∀ t ∈ S, t < N) →
      (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ < t₂ → t₁ + l ≤ t₂) →
      m * l + 1 ≤ N := by
  intro m
  induction m with
  | zero =>
    intro N S hcard hN _
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have := hN x hx
    omega
  | succ k ih =>
    intro N S hcard hN hsp
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let b := S.max' hne
    have hbS : b ∈ S := Finset.max'_mem S hne
    have hbN : b < N := hN b hbS
    let S' := S.erase b
    have hcard' : S'.card = k + 1 := by
      rw [Finset.card_erase_of_mem hbS, hcard]; rfl
    have hne' : S'.Nonempty := Finset.card_pos.mp (by omega)
    let a := S'.max' hne'
    have haS' : a ∈ S' := Finset.max'_mem S' hne'
    have haS : a ∈ S := Finset.mem_of_mem_erase haS'
    have hab : a < b := lt_of_le_of_ne (Finset.le_max' S a haS) (Finset.ne_of_mem_erase haS')
    have habl : a + l ≤ b := hsp a haS b hbS hab
    have hS'_lt : ∀ t ∈ S', t < a + 1 := fun t ht =>
      Nat.lt_succ_of_le (Finset.le_max' S' t ht)
    have hS'_sp : ∀ t₁ ∈ S', ∀ t₂ ∈ S', t₁ < t₂ → t₁ + l ≤ t₂ :=
      fun t₁ h1 t₂ h2 hlt => hsp t₁ (Finset.mem_of_mem_erase h1) t₂
        (Finset.mem_of_mem_erase h2) hlt
    have hih := ih (a + 1) S' hcard' hS'_lt hS'_sp
    have hkla : k * l ≤ a := Nat.le_of_add_le_add_right hih
    calc (k + 1) * l + 1 = k * l + l + 1 := by rw [Nat.succ_mul]
      _ ≤ a + l + 1 := by omega
      _ ≤ b + 1 := by omega
      _ ≤ N := hbN

lemma card_spaced_finset_le {l N : ℕ} (hl : 1 ≤ l) (S : Finset ℕ)
    (hN : ∀ t ∈ S, t < N) (hsp : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ < t₂ → t₁ + l ≤ t₂) :
    (S.card : ℝ) ≤ 1 + (N : ℝ) / (l : ℝ) := by
  by_cases h0 : S.card = 0
  · rw [h0, Nat.cast_zero]; positivity
  · have h1 : 1 ≤ S.card := Nat.one_le_iff_ne_zero.mpr h0
    have hcard_eq : S.card = (S.card - 1) + 1 := (Nat.sub_add_cancel h1).symm
    have hnat : (S.card - 1) * l ≤ N :=
      (Nat.le_succ _).trans (card_spaced_nat_lt hl (S.card - 1) N S hcard_eq hN hsp)
    have hreal : ((S.card : ℝ) - 1) * (l : ℝ) ≤ (N : ℝ) := by
      have hc : (((S.card - 1) * l : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one] at hc
    have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
    have hdiv : (S.card : ℝ) - 1 ≤ (N : ℝ) / (l : ℝ) := (le_div_iff₀ hlpos).mpr hreal
    linarith

/-- Under `HasWallSpacing l wall` (`1 ≤ l`), `torusPath z z'` traverses at most
`D * (1 + torusMaxDist z z' / l)` wall bonds. -/
theorem card_wallBonds_torusPath_le {D L l : ℕ} [NeZero L] (hl : 1 ≤ l)
    (wall : Site D L → Site D L → Prop) [DecidableRel wall]
    (hsp : HasWallSpacing l wall) (z z' : Site D L) :
    ((((walkBonds (torusPath z z')).toFinset).filter fun e => wall e.1 e.2).card : ℝ) ≤
      (D : ℝ) * (1 + (torusMaxDist z z' : ℝ) / (l : ℝ)) := by
  let segWalls (j : Fin D) : Finset ℕ :=
    (Finset.range (torusDist1D (z j) (z' j))).filter fun t =>
      wall (torusSegPt z z' j t) (torusSegPt z z' j (t + 1))
  let stepPair (j : Fin D) (t : ℕ) : Site D L × Site D L :=
    (torusSegPt z z' j t, torusSegPt z z' j (t + 1))
  have hsub : (((walkBonds (torusPath z z')).toFinset).filter fun e => wall e.1 e.2) ⊆
      Finset.univ.biUnion fun j : Fin D => (segWalls j).image (stepPair j) := by
    intro e he
    obtain ⟨heB, hwe⟩ := Finset.mem_filter.mp he
    rcases (mem_walkBonds_torusPath z z').mp (List.mem_toFinset.mp heB) with ⟨j, t, ht, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨t, ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hwe⟩
  have hcard_nat :
      (((walkBonds (torusPath z z')).toFinset).filter fun e => wall e.1 e.2).card ≤
        ∑ j : Fin D, (segWalls j).card :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun j _ => Finset.card_image_le))
  calc
    ((((walkBonds (torusPath z z')).toFinset).filter fun e => wall e.1 e.2).card : ℝ)
      ≤ ∑ j : Fin D, ((segWalls j).card : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ ∑ _j : Fin D, (1 + (torusMaxDist z z' : ℝ) / (l : ℝ)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hseg := card_spaced_finset_le hl (segWalls j)
        (fun t ht => Finset.mem_range.mp (Finset.mem_filter.mp ht).1)
        (fun t₁ h1 t₂ h2 hlt =>
          hsp z z' j hlt (Finset.mem_range.mp (Finset.mem_filter.mp h2).1)
            (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
      have hd : (torusDist1D (z j) (z' j) : ℝ) ≤ (torusMaxDist z z' : ℝ) := by
        exact_mod_cast torusDist1D_le_torusMaxDist z z' j
      have hdiv : (torusDist1D (z j) (z' j) : ℝ) / (l : ℝ) ≤
          (torusMaxDist z z' : ℝ) / (l : ℝ) :=
        div_le_div_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) l)
      linarith
    _ = (D : ℝ) * (1 + (torusMaxDist z z' : ℝ) / (l : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end WallSpacing

/-! ## Explicit path-incidence counting and summed scalar estimates on two cubes -/

section TwoCubeCounting

private lemma card_cube_prefix_fixed_le {D L : ℕ} [NeZero L] (q : ℕ) (w x : Site D L)
    (j : Fin D) :
    ((cube q w).filter fun z' => ∀ i : Fin D, i.val < j.val → z' i = x i).card ≤
      q ^ (D - j.val) := by
  let s : Fin D → Finset (ZMod L) :=
    fun i => if i.val < j.val then {x i} else interval1D q (w i)
  have hsub : ((cube q w).filter fun z' => ∀ i : Fin D, i.val < j.val → z' i = x i) ⊆
      Fintype.piFinset s := by
    intro z' hz'
    obtain ⟨hzc, hfix⟩ := Finset.mem_filter.mp hz'
    have hzw := (Finset.mem_filter.mp hzc).2
    refine Fintype.mem_piFinset.mpr fun i => ?_
    unfold s
    by_cases hlt : i.val < j.val
    · simp [hlt, hfix i hlt]
    · simp only [hlt, ↓reduceIte]; exact mem_interval1D_of_val_lt (hzw i)
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  calc
    ∏ i : Fin D, (s i).card ≤ ∏ i : Fin D, (if i.val < j.val then 1 else q) := by
      refine Finset.prod_le_prod fun i _ => ?_
      unfold s
      by_cases hlt : i.val < j.val
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]; exact card_interval1D_le q (w i)
    _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin D => ¬ i.val < j.val), q := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
    _ = q ^ (D - j.val) := by
      rw [Finset.prod_const]
      congr 1
      have hbij : (Finset.univ.filter fun i : Fin D => ¬ i.val < j.val) =
          (Finset.Ico j.val D).attach.image
            (fun m => ⟨m.1, (Finset.mem_Ico.mp m.2).2⟩) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
        exact ⟨fun h => ⟨i.val, ⟨h, i.isLt⟩, rfl⟩, fun ⟨v, ⟨h, _⟩, heq⟩ => heq ▸ h⟩
      rw [hbij, Finset.card_image_of_injective, Finset.card_attach, Nat.card_Ico]
      intro a b heq
      exact Subtype.ext (congrArg Fin.val heq)

private lemma card_cube_suffix_fixed_le {D L : ℕ} [NeZero L] (q : ℕ) (w x : Site D L)
    (j : Fin D) :
    ((cube q w).filter fun z => ∀ i : Fin D, j.val < i.val → z i = x i).card ≤
      q ^ (j.val + 1) := by
  let s : Fin D → Finset (ZMod L) :=
    fun i => if j.val < i.val then {x i} else interval1D q (w i)
  have hsub : ((cube q w).filter fun z => ∀ i : Fin D, j.val < i.val → z i = x i) ⊆
      Fintype.piFinset s := by
    intro z hz
    obtain ⟨hzc, hfix⟩ := Finset.mem_filter.mp hz
    have hzw := (Finset.mem_filter.mp hzc).2
    refine Fintype.mem_piFinset.mpr fun i => ?_
    unfold s
    by_cases hlt : j.val < i.val
    · simp [hlt, hfix i hlt]
    · simp only [hlt, ↓reduceIte]; exact mem_interval1D_of_val_lt (hzw i)
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  calc
    ∏ i : Fin D, (s i).card ≤ ∏ i : Fin D, (if j.val < i.val then 1 else q) := by
      refine Finset.prod_le_prod fun i _ => ?_
      unfold s
      by_cases hlt : j.val < i.val
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]; exact card_interval1D_le q (w i)
    _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin D => ¬ j.val < i.val), q := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
    _ = q ^ (j.val + 1) := by
      rw [Finset.prod_const]
      congr 1
      have hbij : (Finset.univ.filter fun i : Fin D => ¬ j.val < i.val) =
          (Finset.range (j.val + 1)).attach.image
            (fun m => ⟨m.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp m.2) j.isLt⟩) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, Nat.lt_succ_iff]
        exact ⟨fun h => ⟨i.val, h, rfl⟩, fun ⟨v, h, heq⟩ => heq ▸ h⟩
      rw [hbij, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
      intro a b heq
      exact Subtype.ext (congrArg Fin.val heq)

/-- Explicit counting bound on endpoint pairs `(z, z') ∈ cube q w ×ˢ cube q' w'` whose
coordinate geodesic `torusPath z z'` visits a given site `x`. -/
theorem card_pairs_site_on_torusPath_le {D L : ℕ} [NeZero L] (hD : 1 ≤ D)
    (q q' : ℕ) (w w' x : Site D L) :
    (((cube q w ×ˢ cube q' w').filter fun p => x ∈ torusPath p.1 p.2).card) ≤
      D * (max q q') ^ (D + 1) := by
  let segPairs (j : Fin D) : Finset (Site D L × Site D L) :=
    ((cube q w).filter fun z => ∀ i : Fin D, j.val < i.val → z i = x i) ×ˢ
      ((cube q' w').filter fun z' => ∀ i : Fin D, i.val < j.val → z' i = x i)
  have hsub : ((cube q w ×ˢ cube q' w').filter fun p => x ∈ torusPath p.1 p.2) ⊆
      Finset.univ.biUnion segPairs := by
    rintro ⟨z, z'⟩ hp
    obtain ⟨hzz', hxmem⟩ := Finset.mem_filter.mp hp
    obtain ⟨hz, hz'⟩ := Finset.mem_product.mp hzz'
    rcases (mem_torusPath z z').mp hxmem with rfl | ⟨j, t, _, heq⟩
    · let jlast : Fin D := ⟨D - 1, by omega⟩
      refine Finset.mem_biUnion.mpr ⟨jlast, Finset.mem_univ jlast,
        Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · refine Finset.mem_filter.mpr ⟨hz, fun i hi => ?_⟩
        have := i.isLt
        dsimp [jlast] at hi
        omega
      · exact Finset.mem_filter.mpr ⟨hz', fun _ _ => rfl⟩
    · refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · refine Finset.mem_filter.mpr ⟨hz, fun i hi => ?_⟩
        have h1 := congrFun heq i
        have h2 : ¬ i.val < j.val := by omega
        have h3 : i ≠ j := fun h => by subst h; omega
        simpa [torusSegPt, h2, h3] using h1.symm
      · refine Finset.mem_filter.mpr ⟨hz', fun i hi => ?_⟩
        have h1 := congrFun heq i
        simpa [torusSegPt, hi] using h1.symm
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc
    ∑ j : Fin D, (segPairs j).card
      ≤ ∑ j : Fin D, q ^ (j.val + 1) * (q') ^ (D - j.val) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.card_product]
        exact Nat.mul_le_mul (card_cube_suffix_fixed_le q w x j)
          (card_cube_prefix_fixed_le q' w' x j)
    _ ≤ ∑ _j : Fin D, (max q q') ^ (D + 1) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hj_le : j.val ≤ D := j.isLt.le
      have hexp : (j.val + 1) + (D - j.val) = D + 1 := by omega
      calc q ^ (j.val + 1) * q' ^ (D - j.val)
        ≤ (max q q') ^ (j.val + 1) * (max q q') ^ (D - j.val) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left q q') _)
            (Nat.pow_le_pow_left (le_max_right q q') _)
        _ = (max q q') ^ (D + 1) := by rw [← pow_add, hexp]
    _ = D * (max q q') ^ (D + 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Explicit counting bound on endpoint pairs `(z, z') ∈ cube q w ×ˢ cube q' w'` whose
coordinate geodesic `torusPath z z'` traverses a given directed bond `e`. Because `e` fixes
the active coordinate direction uniquely, no factor of `D` appears. -/
theorem card_pairs_bond_on_torusPath_le {D L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (q q' : ℕ) (w w' : Site D L) (e : Site D L × Site D L) :
    (((cube q w ×ˢ cube q' w').filter fun p => e ∈ walkBonds (torusPath p.1 p.2)).card) ≤
      (max q q') ^ (D + 1) := by
  by_cases hex : ∃ j₀ : Fin D, e.1 j₀ ≠ e.2 j₀
  · obtain ⟨j₀, hj₀⟩ := hex
    let segPairs : Finset (Site D L × Site D L) :=
      ((cube q w).filter fun z => ∀ i : Fin D, j₀.val < i.val → z i = e.1 i) ×ˢ
        ((cube q' w').filter fun z' => ∀ i : Fin D, i.val < j₀.val → z' i = e.1 i)
    have hsub : ((cube q w ×ˢ cube q' w').filter fun p => e ∈ walkBonds (torusPath p.1 p.2)) ⊆
        segPairs := by
      rintro ⟨z, z'⟩ hp
      obtain ⟨hzz', hemem⟩ := Finset.mem_filter.mp hp
      obtain ⟨hz, hz'⟩ := Finset.mem_product.mp hzz'
      rcases (mem_walkBonds_torusPath z z').mp hemem with ⟨j, t, _, heq⟩
      have he1 : e.1 = torusSegPt z z' j t := congrArg Prod.fst heq
      have he2 : e.2 = torusSegPt z z' j (t + 1) := congrArg Prod.snd heq
      have hjeq : j = j₀ := by
        by_contra hne
        have hsame : e.1 j₀ = e.2 j₀ := by
          rw [he1, he2]
          simp [torusSegPt, Ne.symm hne]
        exact hj₀ hsame
      subst hjeq
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hz, fun i hi => ?_⟩,
        Finset.mem_filter.mpr ⟨hz', fun i hi => ?_⟩⟩
      · have h1 := congrFun he1 i
        have h2 : ¬ i.val < j.val := by omega
        have h3 : i ≠ j := fun h => by subst h; omega
        simpa [torusSegPt, h2, h3] using h1.symm
      · have h1 := congrFun he1 i
        simpa [torusSegPt, hi] using h1.symm
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product]
    have hj_le : j₀.val ≤ D := j₀.isLt.le
    have hexp : (j₀.val + 1) + (D - j₀.val) = D + 1 := by omega
    calc
      ((cube q w).filter fun z => ∀ i : Fin D, j₀.val < i.val → z i = e.1 i).card *
          ((cube q' w').filter fun z' => ∀ i : Fin D, i.val < j₀.val → z' i = e.1 i).card
        ≤ q ^ (j₀.val + 1) * (q') ^ (D - j₀.val) :=
          Nat.mul_le_mul (card_cube_suffix_fixed_le q w e.1 j₀)
            (card_cube_prefix_fixed_le q' w' e.1 j₀)
      _ ≤ (max q q') ^ (j₀.val + 1) * (max q q') ^ (D - j₀.val) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left q q') _)
            (Nat.pow_le_pow_left (le_max_right q q') _)
      _ = (max q q') ^ (D + 1) := by rw [← pow_add, hexp]
  · have heq_end : e.1 = e.2 := funext fun j => by
      by_contra hne
      exact hex ⟨j, hne⟩
    have hempty : ((cube q w ×ˢ cube q' w').filter fun p =>
        e ∈ walkBonds (torusPath p.1 p.2)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro ⟨z, z'⟩ _ hemem
      have hadj := torusPath_adj hL z z' e hemem
      exact hadj.1 heq_end
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- Summed scalar site estimate over all coordinate geodesics connecting `cube q w`
and `cube q' w'`. -/
theorem sum_cube_pairs_torusPath_sites_le {D L : ℕ} [NeZero L] (hD : 1 ≤ D)
    (q q' : ℕ) (w w' : Site D L) (Y : Finset (Site D L))
    (hY : ∀ z ∈ cube q w, ∀ z' ∈ cube q' w', ∀ v ∈ torusPath z z', v ∈ Y)
    (φ : Site D L → ℝ) (hφ : ∀ v ∈ Y, 0 ≤ φ v) :
    ∑ z ∈ cube q w, ∑ z' ∈ cube q' w', ∑ v ∈ (torusPath z z').toFinset, φ v ≤
      ((D * (max q q') ^ (D + 1) : ℕ) : ℝ) * ∑ v ∈ Y, φ v := by
  rw [← Finset.sum_product']
  calc
    ∑ p ∈ cube q w ×ˢ cube q' w', ∑ v ∈ (torusPath p.1 p.2).toFinset, φ v
      = ∑ p ∈ cube q w ×ˢ cube q' w',
          ∑ v ∈ Y, if v ∈ torusPath p.1 p.2 then φ v else 0 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨hz, hz'⟩ := Finset.mem_product.mp hp
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v
        simp only [List.mem_toFinset, Finset.mem_filter]
        exact ⟨fun h => ⟨hY p.1 hz p.2 hz' v h, h⟩, fun h => h.2⟩
    _ = ∑ v ∈ Y, ∑ p ∈ cube q w ×ˢ cube q' w',
          if v ∈ torusPath p.1 p.2 then φ v else 0 := Finset.sum_comm
    _ = ∑ v ∈ Y, (((cube q w ×ˢ cube q' w').filter fun p => v ∈ torusPath p.1 p.2).card : ℝ) *
          φ v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ Y, ((D * (max q q') ^ (D + 1) : ℕ) : ℝ) * φ v := by
        refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_right ?_ (hφ v hv)
        exact_mod_cast card_pairs_site_on_torusPath_le hD q q' w w' v
    _ = ((D * (max q q') ^ (D + 1) : ℕ) : ℝ) * ∑ v ∈ Y, φ v := (Finset.mul_sum _ _ _).symm

/-- Summed scalar bond estimate over all coordinate geodesics connecting `cube q w`
and `cube q' w'`. -/
theorem sum_cube_pairs_torusPath_bonds_le {D L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (q q' : ℕ) (w w' : Site D L) (B_Y : Finset (Site D L × Site D L))
    (hBY : ∀ z ∈ cube q w, ∀ z' ∈ cube q' w', ∀ e ∈ walkBonds (torusPath z z'), e ∈ B_Y)
    (P : Site D L × Site D L → Prop) [DecidablePred P]
    (ψ : Site D L × Site D L → ℝ) (hψ : ∀ e ∈ B_Y, P e → 0 ≤ ψ e) :
    ∑ z ∈ cube q w, ∑ z' ∈ cube q' w',
      ∑ e ∈ ((walkBonds (torusPath z z')).toFinset).filter P, ψ e ≤
      (((max q q') ^ (D + 1) : ℕ) : ℝ) * ∑ e ∈ B_Y.filter P, ψ e := by
  rw [← Finset.sum_product']
  calc
    ∑ p ∈ cube q w ×ˢ cube q' w',
        ∑ e ∈ ((walkBonds (torusPath p.1 p.2)).toFinset).filter P, ψ e
      = ∑ p ∈ cube q w ×ˢ cube q' w',
          ∑ e ∈ B_Y.filter P,
            if e ∈ walkBonds (torusPath p.1 p.2) then ψ e else 0 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨hz, hz'⟩ := Finset.mem_product.mp hp
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext e
        simp only [Finset.mem_filter, List.mem_toFinset]
        exact ⟨fun ⟨he, hpe⟩ => ⟨⟨hBY p.1 hz p.2 hz' e he, hpe⟩, he⟩,
          fun ⟨⟨_, hpe⟩, he⟩ => ⟨he, hpe⟩⟩
    _ = ∑ e ∈ B_Y.filter P, ∑ p ∈ cube q w ×ˢ cube q' w',
          if e ∈ walkBonds (torusPath p.1 p.2) then ψ e else 0 := Finset.sum_comm
    _ = ∑ e ∈ B_Y.filter P,
          (((cube q w ×ˢ cube q' w').filter fun p =>
            e ∈ walkBonds (torusPath p.1 p.2)).card : ℝ) * ψ e := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ B_Y.filter P, (((max q q') ^ (D + 1) : ℕ) : ℝ) * ψ e := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨heB, hpe⟩ := Finset.mem_filter.mp he
        refine mul_le_mul_of_nonneg_right ?_ (hψ e heB hpe)
        exact_mod_cast card_pairs_bond_on_torusPath_le hL q q' w w' e
    _ = (((max q q') ^ (D + 1) : ℕ) : ℝ) * ∑ e ∈ B_Y.filter P, ψ e :=
        (Finset.mul_sum _ _ _).symm

end TwoCubeCounting

/-! ## Cube means and two-cube stopped-path mean difference -/

section CubeMean

/-- Average of a vector-valued function `F` over a finite set `W`. -/
def cubeMean {V H : Type*} [AddCommMonoid H] [Module ℝ H] (W : Finset V) (F : V → H) : H :=
  (W.card : ℝ)⁻¹ • ∑ z ∈ W, F z

/-- Cauchy-Schwarz bound for the squared norm difference of two set averages `cubeMean W F`
and `cubeMean W' F`. -/
lemma norm_cubeMean_sub_sq_le {V H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {W W' : Finset V} (hW : W.Nonempty) (hW' : W'.Nonempty) (F : V → H) :
    ‖cubeMean W F - cubeMean W' F‖ ^ 2 ≤
      ((W.card : ℝ) * (W'.card : ℝ))⁻¹ * ∑ z ∈ W, ∑ z' ∈ W', ‖F z - F z'‖ ^ 2 := by
  have hWc : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast hW.card_pos
  have hW'c : (0 : ℝ) < (W'.card : ℝ) := by exact_mod_cast hW'.card_pos
  have hprod_pos : (0 : ℝ) < (W.card : ℝ) * (W'.card : ℝ) := mul_pos hWc hW'c
  have hident : cubeMean W F - cubeMean W' F =
      ((W.card : ℝ) * (W'.card : ℝ))⁻¹ • ∑ z ∈ W, ∑ z' ∈ W', (F z - F z') := by
    have hsum : ∑ z ∈ W, ∑ z' ∈ W', (F z - F z') =
        (W'.card : ℝ) • (∑ z ∈ W, F z) - (W.card : ℝ) • (∑ z' ∈ W', F z') := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const]
      rw [← Finset.smul_sum, Nat.cast_smul_eq_nsmul ℝ W'.card, Nat.cast_smul_eq_nsmul ℝ W.card]
    rw [hsum, smul_sub, smul_smul, smul_smul]
    have h1 : ((W.card : ℝ) * (W'.card : ℝ))⁻¹ * (W'.card : ℝ) = (W.card : ℝ)⁻¹ := by
      field_simp [hWc.ne', hW'c.ne']
    have h2 : ((W.card : ℝ) * (W'.card : ℝ))⁻¹ * (W.card : ℝ) = (W'.card : ℝ)⁻¹ := by
      field_simp [hWc.ne', hW'c.ne']
    rw [h1, h2]
    rfl
  have hnorm : ‖cubeMean W F - cubeMean W' F‖ ≤
      ((W.card : ℝ) * (W'.card : ℝ))⁻¹ * ∑ p ∈ W ×ˢ W', ‖F p.1 - F p.2‖ := by
    rw [hident, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hprod_pos.le),
      ← Finset.sum_product']
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hprod_pos.le)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow] at hsq
  have hcs : (∑ p ∈ W ×ˢ W', ‖F p.1 - F p.2‖) ^ 2 ≤
      ((W ×ˢ W').card : ℝ) * ∑ p ∈ W ×ˢ W', ‖F p.1 - F p.2‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [Finset.card_product, Nat.cast_mul] at hcs
  rw [← Finset.sum_product']
  refine hsq.trans ?_
  calc
    (((W.card : ℝ) * (W'.card : ℝ))⁻¹) ^ 2 * (∑ p ∈ W ×ˢ W', ‖F p.1 - F p.2‖) ^ 2
      ≤ (((W.card : ℝ) * (W'.card : ℝ))⁻¹) ^ 2 *
          (((W.card : ℝ) * (W'.card : ℝ)) * ∑ p ∈ W ×ˢ W', ‖F p.1 - F p.2‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = ((W.card : ℝ) * (W'.card : ℝ))⁻¹ * ∑ p ∈ W ×ˢ W', ‖F p.1 - F p.2‖ ^ 2 := by
        field_simp [hprod_pos.ne']

/-- Combined stopped-path double-sum estimate over `(z, z') ∈ cube q w ×ˢ cube q' w'`,
assuming all connecting geodesics have pairwise `torusMaxDist ≤ B` and remain inside `Y ⊆ E`. -/
theorem sum_cube_pairs_stopped_diff_sq_le {D L l : ℕ} [NeZero L]
    {H : Type*} [NormedAddCommGroup H]
    (hD : 1 ≤ D) (hL : 2 ≤ L) (hl : 1 ≤ l)
    (E Y : Finset (Site D L)) (hYE : Y ⊆ E)
    (stop : Site D L → Prop) [DecidablePred stop]
    (wall : Site D L → Site D L → Prop) [DecidableRel wall]
    (hsp : HasWallSpacing l wall)
    (F : Site D L → H) (hzero : ∀ x ∈ E, stop x → F x = 0)
    (q q' B : ℕ) (w w' : Site D L)
    (hdist : ∀ z ∈ cube q w, ∀ z' ∈ cube q' w', torusMaxDist z z' ≤ B)
    (hpathY : ∀ z ∈ cube q w, ∀ z' ∈ cube q' w', ∀ v ∈ torusPath z z', v ∈ Y) :
    let B_Y := (Y ×ˢ Y).filter fun e => (torusGraph D L).Adj e.1 e.2
    let qmax := (max q q' : ℝ)
    ∑ z ∈ cube q w, ∑ z' ∈ cube q' w', ‖F z - F z'‖ ^ 2 ≤
      3 * (D : ℝ) * (B : ℝ) * qmax ^ (D + 1) *
        (∑ e ∈ B_Y.filter (IsFreeBond (torusGraph D L) E stop wall), ‖F e.1 - F e.2‖ ^ 2) +
      3 * (D : ℝ) * (1 + (B : ℝ) / (l : ℝ)) * qmax ^ (D + 1) *
        (∑ e ∈ B_Y.filter (IsWallBond (torusGraph D L) E stop wall), ‖F e.1 - F e.2‖ ^ 2) +
      12 * (D : ℝ) * qmax ^ (D + 1) *
        (∑ x ∈ markedSites (torusGraph D L) E Y stop F, ‖F x‖ ^ 2) := by
  intro B_Y qmax
  let P_free := IsFreeBond (torusGraph D L) E stop wall
  let P_wall := IsWallBond (torusGraph D L) E stop wall
  let decMark : DecidablePred (IsMarkedSite (torusGraph D L) E stop F) := Classical.decPred _
  let φ_mark : Site D L → ℝ := fun x =>
    @ite ℝ (IsMarkedSite (torusGraph D L) E stop F x) (decMark x) (‖F x‖ ^ 2) 0
  have hpointwise : ∀ z ∈ cube q w, ∀ z' ∈ cube q' w',
      ‖F z - F z'‖ ^ 2 ≤
        3 * (D : ℝ) * (B : ℝ) *
          (∑ e ∈ ((walkBonds (torusPath z z')).toFinset).filter P_free, ‖F e.1 - F e.2‖ ^ 2) +
        3 * (D : ℝ) * (1 + (B : ℝ) / (l : ℝ)) *
          (∑ e ∈ ((walkBonds (torusPath z z')).toFinset).filter P_wall, ‖F e.1 - F e.2‖ ^ 2) +
        12 * (∑ v ∈ (torusPath z z').toFinset, φ_mark v) := by
    intro z hz z' hz'
    have hpathE : ∀ v ∈ torusPath z z', v ∈ E := fun v hv => hYE (hpathY z hz z' hz' v hv)
    have hstop := norm_sub_sq_le_stopped_walk (torusGraph D L) E stop wall F hzero
      (torusPath_ne_nil z z') (torusPath_nodup hL z z') hpathE (torusPath_adj hL z z')
    dsimp only at hstop
    rw [torusPath_head, torusPath_getLast] at hstop
    have hfree_card : ((((walkBonds (torusPath z z')).toFinset).filter P_free).card : ℝ) ≤
        (D : ℝ) * (B : ℝ) := by
      have h1 : (((walkBonds (torusPath z z')).toFinset).filter P_free).card ≤
          (walkBonds (torusPath z z')).length :=
        (Finset.card_filter_le _ _).trans (List.toFinset_card_le _)
      have h2 := (walkBonds_torusPath_length z z').trans
        (Nat.mul_le_mul_left D (hdist z hz z' hz'))
      exact_mod_cast h1.trans h2
    have hwall_card : ((((walkBonds (torusPath z z')).toFinset).filter P_wall).card : ℝ) ≤
        (D : ℝ) * (1 + (B : ℝ) / (l : ℝ)) := by
      have hsub_w : (((walkBonds (torusPath z z')).toFinset).filter P_wall) ⊆
          ((walkBonds (torusPath z z')).toFinset).filter fun e => wall e.1 e.2 := by
        intro e he
        obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨he1, he2.2⟩
      have h1 : ((((walkBonds (torusPath z z')).toFinset).filter P_wall).card : ℝ) ≤
          ((((walkBonds (torusPath z z')).toFinset).filter fun e => wall e.1 e.2).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_w
      refine h1.trans ((card_wallBonds_torusPath_le hl wall hsp z z').trans ?_)
      have hd : (torusMaxDist z z' : ℝ) ≤ (B : ℝ) := by exact_mod_cast hdist z hz z' hz'
      have hdiv : (torusMaxDist z z' : ℝ) / (l : ℝ) ≤ (B : ℝ) / (l : ℝ) :=
        div_le_div_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) l)
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg (α := ℝ) D)
    have hmark_eq : ∑ x ∈ markedSites (torusGraph D L) E (torusPath z z').toFinset stop F,
        ‖F x‖ ^ 2 = ∑ v ∈ (torusPath z z').toFinset, φ_mark v := by
      let _ : DecidablePred (IsMarkedSite (torusGraph D L) E stop F) := decMark
      unfold markedSites φ_mark
      exact Finset.sum_filter (s := (torusPath z z').toFinset)
        (p := IsMarkedSite (torusGraph D L) E stop F) (f := fun x => ‖F x‖ ^ 2)
    rw [hmark_eq] at hstop
    have hnn_f : 0 ≤ ∑ e ∈ ((walkBonds (torusPath z z')).toFinset).filter P_free,
        ‖F e.1 - F e.2‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn_w : 0 ≤ ∑ e ∈ ((walkBonds (torusPath z z')).toFinset).filter P_wall,
        ‖F e.1 - F e.2‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hf_le : 3 * ((((walkBonds (torusPath z z')).toFinset).filter P_free).card : ℝ) *
        (∑ e ∈ ((walkBonds (torusPath z z')).toFinset).filter P_free, ‖F e.1 - F e.2‖ ^ 2) ≤
        3 * ((D : ℝ) * (B : ℝ)) *
          (∑ e ∈ ((walkBonds (torusPath z z')).toFinset).filter P_free, ‖F e.1 - F e.2‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfree_card (by norm_num)) hnn_f
    have hw_le : 3 * ((((walkBonds (torusPath z z')).toFinset).filter P_wall).card : ℝ) *
        (∑ e ∈ ((walkBonds (torusPath z z')).toFinset).filter P_wall, ‖F e.1 - F e.2‖ ^ 2) ≤
        3 * ((D : ℝ) * (1 + (B : ℝ) / (l : ℝ))) *
          (∑ e ∈ ((walkBonds (torusPath z z')).toFinset).filter P_wall, ‖F e.1 - F e.2‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwall_card (by norm_num)) hnn_w
    change ‖F z - F z'‖ ^ 2 ≤
        3 * ((((walkBonds (torusPath z z')).toFinset).filter P_free).card : ℝ) *
          (∑ e ∈ ((walkBonds (torusPath z z')).toFinset).filter P_free, ‖F e.1 - F e.2‖ ^ 2) +
        3 * ((((walkBonds (torusPath z z')).toFinset).filter P_wall).card : ℝ) *
          (∑ e ∈ ((walkBonds (torusPath z z')).toFinset).filter P_wall, ‖F e.1 - F e.2‖ ^ 2) +
        12 * ∑ v ∈ (torusPath z z').toFinset, φ_mark v at hstop
    linarith
  have hBY_mem : ∀ z ∈ cube q w, ∀ z' ∈ cube q' w',
      ∀ e ∈ walkBonds (torusPath z z'), e ∈ B_Y := by
    intro z hz z' hz' e he
    obtain ⟨he1, he2⟩ := walkBonds_mem_endpoints he
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hpathY z hz z' hz' e.1 he1, hpathY z hz z' hz' e.2 he2⟩,
        torusPath_adj hL z z' e he⟩
  have hsum_free := sum_cube_pairs_torusPath_bonds_le hL q q' w w' B_Y hBY_mem P_free
    (fun e => ‖F e.1 - F e.2‖ ^ 2) (fun _ _ _ => sq_nonneg _)
  have hsum_wall := sum_cube_pairs_torusPath_bonds_le hL q q' w w' B_Y hBY_mem P_wall
    (fun e => ‖F e.1 - F e.2‖ ^ 2) (fun _ _ _ => sq_nonneg _)
  have hsum_mark := sum_cube_pairs_torusPath_sites_le hD q q' w w' Y hpathY φ_mark
    (fun v _ => by unfold φ_mark; split <;> positivity)
  have hmark_Y : ∑ v ∈ Y, φ_mark v =
      ∑ x ∈ markedSites (torusGraph D L) E Y stop F, ‖F x‖ ^ 2 := by
    let _ : DecidablePred (IsMarkedSite (torusGraph D L) E stop F) := decMark
    unfold markedSites φ_mark
    exact (Finset.sum_filter (s := Y)
      (p := IsMarkedSite (torusGraph D L) E stop F) (f := fun x => ‖F x‖ ^ 2)).symm
  rw [hmark_Y] at hsum_mark
  have hstep1 : ∑ z ∈ cube q w, ∑ z' ∈ cube q' w', ‖F z - F z'‖ ^ 2 ≤
      3 * (D : ℝ) * (B : ℝ) *
        (∑ z ∈ cube q w, ∑ z' ∈ cube q' w',
          ∑ e ∈ ((walkBonds (torusPath z z')).toFinset).filter P_free, ‖F e.1 - F e.2‖ ^ 2) +
      3 * (D : ℝ) * (1 + (B : ℝ) / (l : ℝ)) *
        (∑ z ∈ cube q w, ∑ z' ∈ cube q' w',
          ∑ e ∈ ((walkBonds (torusPath z z')).toFinset).filter P_wall, ‖F e.1 - F e.2‖ ^ 2) +
      12 * (∑ z ∈ cube q w, ∑ z' ∈ cube q' w', ∑ v ∈ (torusPath z z').toFinset, φ_mark v) := by
    calc
      ∑ z ∈ cube q w, ∑ z' ∈ cube q' w', ‖F z - F z'‖ ^ 2
        ≤ ∑ z ∈ cube q w, ∑ z' ∈ cube q' w',
            (3 * (D : ℝ) * (B : ℝ) *
              (∑ e ∈ ((walkBonds (torusPath z z')).toFinset).filter P_free, ‖F e.1 - F e.2‖ ^ 2) +
            3 * (D : ℝ) * (1 + (B : ℝ) / (l : ℝ)) *
              (∑ e ∈ ((walkBonds (torusPath z z')).toFinset).filter P_wall, ‖F e.1 - F e.2‖ ^ 2) +
            12 * (∑ v ∈ (torusPath z z').toFinset, φ_mark v)) :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun z' hz' => hpointwise z hz z' hz'
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcf_nn : 0 ≤ 3 * (D : ℝ) * (B : ℝ) := by positivity
  have hcw_nn : 0 ≤ 3 * (D : ℝ) * (1 + (B : ℝ) / (l : ℝ)) := by positivity
  have hqmax_eq : (((max q q') ^ (D + 1) : ℕ) : ℝ) = qmax ^ (D + 1) := by
    unfold qmax; push_cast; rfl
  have hqmax_D_eq : ((D * (max q q') ^ (D + 1) : ℕ) : ℝ) = (D : ℝ) * qmax ^ (D + 1) := by
    unfold qmax; push_cast; rfl
  rw [hqmax_eq] at hsum_free hsum_wall
  rw [hqmax_D_eq] at hsum_mark
  have hbf := mul_le_mul_of_nonneg_left hsum_free hcf_nn
  have hbw := mul_le_mul_of_nonneg_left hsum_wall hcw_nn
  have hbm := mul_le_mul_of_nonneg_left hsum_mark (by norm_num : (0 : ℝ) ≤ 12)
  linarith

end CubeMean

end WeakExchange.Paths
