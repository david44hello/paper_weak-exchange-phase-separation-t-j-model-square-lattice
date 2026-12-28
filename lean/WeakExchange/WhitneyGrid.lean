-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Local
public import WeakExchange.Neighbors
import Mathlib

/-!
# Shifted dyadic grids and periodic maximum-norm geometry on the torus

This module develops the periodic maximum-norm metric `torusMaxDist`, distances
to sets of sites, and `u`-shifted dyadic cube hierarchies on `Sites d L` under
aligned divisibility `2 ^ kc ∣ L`, including laminar nesting and the exact count
of separating shifts across axis displacements and nearest-neighbor bonds.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Whitney

open HubbardCoexistence HubbardFerro HubbardSurface

lemma dim_toNat_pos (d : Dim) : 0 < d.toNat := by
  cases d <;> decide

instance fin_dim_nonempty (d : Dim) : Nonempty (Fin d.toNat) :=
  Fin.pos_iff_nonempty.mp (dim_toNat_pos d)

section Metric
variable {d : Dim} {L : ℕ} [NeZero L]

/-- One-dimensional periodic distance on `ZMod L`. -/
def coordDist (a b : ZMod L) : ℕ :=
  min (a - b).val (L - (a - b).val)

omit [NeZero L] in
lemma torusMaxDist_eq_sup_coordDist (x y : Sites d L) :
    torusMaxDist x y = Finset.univ.sup fun j : Fin d.toNat => coordDist (x j) (y j) :=
  rfl

omit [NeZero L] in
lemma coordDist_le_torusMaxDist (x y : Sites d L) (j : Fin d.toNat) :
    coordDist (x j) (y j) ≤ torusMaxDist x y :=
  Finset.le_sup (f := fun i : Fin d.toNat => coordDist (x i) (y i)) (Finset.mem_univ j)

omit [NeZero L] in
lemma coordDist_self (a : ZMod L) : coordDist a a = 0 := by
  simp [coordDist]

lemma coordDist_eq_zero {a b : ZMod L} : coordDist a b = 0 ↔ a = b := by
  unfold coordDist
  have hlt := ZMod.val_lt (a - b)
  constructor
  · intro h
    have hv : (a - b).val = 0 := by omega
    exact sub_eq_zero.mp ((ZMod.val_eq_zero (a - b)).mp hv)
  · rintro rfl
    simp

private lemma min_val_neg (v : ZMod L) :
    min (-v).val (L - (-v).val) = min v.val (L - v.val) := by
  by_cases hv : v = 0
  · simp [hv]
  · let _ : NeZero v := ⟨hv⟩
    rw [ZMod.val_neg_of_ne_zero]
    have hlt := ZMod.val_lt v
    omega

lemma coordDist_comm (a b : ZMod L) : coordDist a b = coordDist b a := by
  unfold coordDist
  rw [show b - a = -(a - b) by ring]
  exact (min_val_neg (a - b)).symm

private lemma min_val_add_le (u v : ZMod L) :
    min (u + v).val (L - (u + v).val) ≤ u.val + v.val := by
  rw [ZMod.val_add]
  exact (min_le_left _ _).trans (Nat.mod_le _ _)

private lemma min_val_sub_le (u w : ZMod L) :
    min (u - w).val (L - (u - w).val) ≤ u.val + w.val := by
  rcases le_total w.val u.val with hwu | huw
  · have hcast : ((u.val - w.val : ℕ) : ZMod L) = u - w := by
      rw [Nat.cast_sub hwu, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hlt : u.val - w.val < L := by
      have := ZMod.val_lt u; omega
    have hval : (u - w).val = u.val - w.val := by
      rw [← hcast, ZMod.val_natCast_of_lt hlt]
    exact (min_le_left _ _).trans (by omega)
  · rw [show u - w = -(w - u) by ring, min_val_neg]
    have hcast : ((w.val - u.val : ℕ) : ZMod L) = w - u := by
      rw [Nat.cast_sub huw, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hlt : w.val - u.val < L := by
      have := ZMod.val_lt w; omega
    have hval : (w - u).val = w.val - u.val := by
      rw [← hcast, ZMod.val_natCast_of_lt hlt]
    exact (min_le_left _ _).trans (by omega)

lemma coordDist_triangle (a b c : ZMod L) :
    coordDist a c ≤ coordDist a b + coordDist b c := by
  unfold coordDist
  set u := a - b
  set v := b - c
  have hsum : a - c = u + v := by unfold u v; ring
  rw [hsum]
  by_cases hu : u.val ≤ L - u.val
  · rw [Nat.min_eq_left hu]
    by_cases hv : v.val ≤ L - v.val
    · rw [Nat.min_eq_left hv]
      exact min_val_add_le u v
    · rw [Nat.min_eq_right (le_of_not_ge hv)]
      have hv0 : v ≠ 0 := by intro h; simp [h] at hv
      let _ : NeZero v := ⟨hv0⟩
      rw [← ZMod.val_neg_of_ne_zero v, show u + v = u - (-v) by ring]
      exact min_val_sub_le u (-v)
  · rw [Nat.min_eq_right (le_of_not_ge hu)]
    have hu0 : u ≠ 0 := by intro h; simp [h] at hu
    let _ : NeZero u := ⟨hu0⟩
    by_cases hv : v.val ≤ L - v.val
    · rw [Nat.min_eq_left hv, ← ZMod.val_neg_of_ne_zero u,
        show u + v = v - (-u) by ring, add_comm]
      exact min_val_sub_le v (-u)
    · rw [Nat.min_eq_right (le_of_not_ge hv)]
      have hv0 : v ≠ 0 := by intro h; simp [h] at hv
      let _ : NeZero v := ⟨hv0⟩
      rw [← ZMod.val_neg_of_ne_zero u, ← ZMod.val_neg_of_ne_zero v,
        show u + v = -((-u) + (-v)) by ring, min_val_neg]
      exact min_val_add_le (-u) (-v)

omit [NeZero L] in
lemma torusMaxDist_self (x : Sites d L) : torusMaxDist x x = 0 := by
  simp [torusMaxDist_eq_sup_coordDist, coordDist_self]

lemma torusMaxDist_eq_zero {x y : Sites d L} : torusMaxDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    funext j
    exact coordDist_eq_zero.mp
      (Nat.eq_zero_of_le_zero ((coordDist_le_torusMaxDist x y j).trans h.le))
  · rintro rfl
    exact torusMaxDist_self x

lemma torusMaxDist_pos_of_ne {x y : Sites d L} (h : x ≠ y) : 0 < torusMaxDist x y :=
  Nat.pos_of_ne_zero fun hz => h (torusMaxDist_eq_zero.mp hz)

lemma torusMaxDist_comm (x y : Sites d L) : torusMaxDist x y = torusMaxDist y x := by
  simp only [torusMaxDist_eq_sup_coordDist, coordDist_comm]

lemma torusMaxDist_triangle (x y z : Sites d L) :
    torusMaxDist x z ≤ torusMaxDist x y + torusMaxDist y z := by
  rw [torusMaxDist_eq_sup_coordDist]
  refine Finset.sup_le fun j _ => (coordDist_triangle (x j) (y j) (z j)).trans ?_
  exact Nat.add_le_add (coordDist_le_torusMaxDist x y j) (coordDist_le_torusMaxDist y z j)

omit [NeZero L] in
lemma torusMaxDist_add_right (x y s : Sites d L) :
    torusMaxDist (x + s) (y + s) = torusMaxDist x y := by
  simp only [torusMaxDist, Pi.add_apply, add_sub_add_right_eq_sub]

omit [NeZero L] in
lemma torusMaxDist_sub_right (x y s : Sites d L) :
    torusMaxDist (x - s) (y - s) = torusMaxDist x y := by
  simp only [torusMaxDist, Pi.sub_apply, sub_sub_sub_cancel_right]

lemma torusMaxDist_of_adj {x y : Sites d L} (h : (torusGraph d.toNat L).Adj x y) :
    torusMaxDist x y = 1 := by
  rcases h with ⟨hne, j, hstep | hstep⟩
  · have hL2 : 2 ≤ L := by
      by_contra hlt
      have hL1 : L = 1 := by have := NeZero.pos L; omega
      subst hL1
      exact hne (Subsingleton.elim x y)
    have hcj : coordDist (x j) (y j) = 1 := by
      rw [coordDist_comm]
      unfold coordDist
      rw [hstep, Pi.add_apply, Pi.single_eq_same, add_sub_cancel_left]
      have h1 : (1 : ZMod L).val = 1 := ZMod.val_one_eq_one_mod L ▸ Nat.mod_eq_of_lt hL2
      rw [h1]
      omega
    apply le_antisymm
    · rw [torusMaxDist_eq_sup_coordDist]
      refine Finset.sup_le fun i _ => ?_
      by_cases hij : i = j
      · subst hij; exact hcj.le
      · rw [hstep, Pi.add_apply, Pi.single_eq_of_ne hij, add_zero, coordDist_self]
        exact Nat.zero_le 1
    · rw [← hcj]
      exact coordDist_le_torusMaxDist x y j
  · have hL2 : 2 ≤ L := by
      by_contra hlt
      have hL1 : L = 1 := by have := NeZero.pos L; omega
      subst hL1
      exact hne (Subsingleton.elim x y)
    have hcj : coordDist (x j) (y j) = 1 := by
      unfold coordDist
      rw [hstep, Pi.add_apply, Pi.single_eq_same, add_sub_cancel_left]
      have h1 : (1 : ZMod L).val = 1 := ZMod.val_one_eq_one_mod L ▸ Nat.mod_eq_of_lt hL2
      rw [h1]
      omega
    apply le_antisymm
    · rw [torusMaxDist_eq_sup_coordDist]
      refine Finset.sup_le fun i _ => ?_
      by_cases hij : i = j
      · subst hij; exact hcj.le
      · rw [hstep, Pi.add_apply, Pi.single_eq_of_ne hij, add_zero, coordDist_self]
        exact Nat.zero_le 1
    · rw [← hcj]
      exact coordDist_le_torusMaxDist x y j

/-! ### Distances to sets of sites -/

/-- Periodic maximum-norm distance `r(x) = dist(x, I)` from a site `x` to `I`
(zero when `I` is empty). -/
def torusDist (I : Finset (Sites d L)) (x : Sites d L) : ℕ :=
  if h : I.Nonempty then I.inf' h (torusMaxDist x) else 0

omit [NeZero L] in
lemma torusDist_eq_inf' {I : Finset (Sites d L)} (hI : I.Nonempty) (x : Sites d L) :
    torusDist I x = I.inf' hI (torusMaxDist x) := by
  simp [torusDist, hI]

omit [NeZero L] in
lemma torusDist_le_of_mem {I : Finset (Sites d L)} {x z : Sites d L} (hz : z ∈ I) :
    torusDist I x ≤ torusMaxDist x z := by
  have hI : I.Nonempty := ⟨z, hz⟩
  rw [torusDist_eq_inf' hI]
  exact Finset.inf'_le _ hz

omit [NeZero L] in
lemma exists_mem_torusDist {I : Finset (Sites d L)} (hI : I.Nonempty) (x : Sites d L) :
    ∃ z ∈ I, torusDist I x = torusMaxDist x z := by
  rw [torusDist_eq_inf' hI]
  obtain ⟨z, hz, heq⟩ := Finset.exists_mem_eq_inf' hI (torusMaxDist x)
  exact ⟨z, hz, heq⟩

omit [NeZero L] in
lemma le_torusDist_iff {I : Finset (Sites d L)} (hI : I.Nonempty) {x : Sites d L} {m : ℕ} :
    m ≤ torusDist I x ↔ ∀ z ∈ I, m ≤ torusMaxDist x z := by
  rw [torusDist_eq_inf' hI, Finset.le_inf'_iff]

omit [NeZero L] in
lemma torusDist_eq_zero_of_mem {I : Finset (Sites d L)} {x : Sites d L} (hx : x ∈ I) :
    torusDist I x = 0 :=
  Nat.eq_zero_of_le_zero ((torusDist_le_of_mem hx).trans (torusMaxDist_self x).le)

lemma torusDist_pos_of_notMem {I : Finset (Sites d L)} (hI : I.Nonempty)
    {x : Sites d L} (hx : x ∉ I) :
    1 ≤ torusDist I x := by
  rw [le_torusDist_iff hI]
  intro z hz
  exact torusMaxDist_pos_of_ne fun hxz => hx (hxz ▸ hz)

lemma torusDist_le_add_torusMaxDist (I : Finset (Sites d L)) (x y : Sites d L) :
    torusDist I x ≤ torusDist I y + torusMaxDist x y := by
  by_cases hI : I.Nonempty
  · obtain ⟨z, hz, hyz⟩ := exists_mem_torusDist hI y
    calc
      torusDist I x ≤ torusMaxDist x z := torusDist_le_of_mem hz
      _ ≤ torusMaxDist x y + torusMaxDist y z := torusMaxDist_triangle x y z
      _ = torusDist I y + torusMaxDist x y := by rw [← hyz, add_comm]
  · simp [torusDist, hI]

lemma abs_torusDist_sub_le (I : Finset (Sites d L)) (x y : Sites d L) :
    |(torusDist I x : ℝ) - (torusDist I y : ℝ)| ≤ (torusMaxDist x y : ℝ) := by
  have h₁ : (torusDist I x : ℝ) ≤ (torusDist I y : ℝ) + (torusMaxDist x y : ℝ) := by
    exact_mod_cast torusDist_le_add_torusMaxDist I x y
  have h₂ : (torusDist I y : ℝ) ≤ (torusDist I x : ℝ) + (torusMaxDist x y : ℝ) := by
    rw [torusMaxDist_comm]
    exact_mod_cast torusDist_le_add_torusMaxDist I y x
  rw [abs_le]
  constructor <;> linarith

/-- Periodic maximum-norm distance `dist(W, I)` between two finite sets of sites. -/
def setDist (W I : Finset (Sites d L)) : ℕ :=
  if h : W.Nonempty then W.inf' h (torusDist I) else 0

omit [NeZero L] in
lemma setDist_eq_inf' {W : Finset (Sites d L)} (hW : W.Nonempty) (I : Finset (Sites d L)) :
    setDist W I = W.inf' hW (torusDist I) := by
  simp [setDist, hW]

omit [NeZero L] in
lemma setDist_le_torusDist {W I : Finset (Sites d L)} {x : Sites d L} (hx : x ∈ W) :
    setDist W I ≤ torusDist I x := by
  have hW : W.Nonempty := ⟨x, hx⟩
  rw [setDist_eq_inf' hW]
  exact Finset.inf'_le _ hx

omit [NeZero L] in
lemma setDist_le_of_mem {W I : Finset (Sites d L)} {w z : Sites d L}
    (hw : w ∈ W) (hz : z ∈ I) :
    setDist W I ≤ torusMaxDist w z :=
  (setDist_le_torusDist hw).trans (torusDist_le_of_mem hz)

omit [NeZero L] in
lemma le_setDist_iff {W I : Finset (Sites d L)} (hW : W.Nonempty) (hI : I.Nonempty) {m : ℕ} :
    m ≤ setDist W I ↔ ∀ w ∈ W, ∀ z ∈ I, m ≤ torusMaxDist w z := by
  rw [setDist_eq_inf' hW, Finset.le_inf'_iff]
  refine ⟨fun h w hw z hz => (h w hw).trans (torusDist_le_of_mem hz),
    fun h w hw => (le_torusDist_iff hI).mpr (h w hw)⟩

end Metric

/-! ### Lattice cubes, corners and aligned subdivisions -/

section Cubes
variable {d : Dim} {L q : ℕ} [NeZero L]

lemma self_mem_cube (hq : 0 < q) (z : Sites d L) : z ∈ cube q z := by
  simp [cube, hq]

lemma cube_nonempty (hq : 0 < q) (z : Sites d L) : (cube q z).Nonempty :=
  ⟨z, self_mem_cube hq z⟩

lemma cube_one (z : Sites d L) : cube 1 z = {z} := by
  ext y
  simp only [cube, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Nat.lt_one_iff, ZMod.val_eq_zero, sub_eq_zero]
  exact ⟨fun h => funext h, fun h j => by rw [h]⟩

lemma corners_one (d : Dim) (L : ℕ) [NeZero L] : corners d L 1 = Finset.univ := by
  ext z
  simp [corners]

lemma mem_cube_add_iff {y a s : Sites d L} :
    y ∈ cube q (a + s) ↔ y - s ∈ cube q a := by
  simp only [cube, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.sub_apply,
    sub_add_eq_sub_sub, sub_right_comm]

lemma cube_card (hq : q ≤ L) (z : Sites d L) :
    (cube q z).card = q ^ d.toNat := by
  have htarget : (Finset.univ : Finset (Fin d.toNat → Fin q)).card = q ^ d.toNat := by
    simp
  rw [← htarget]
  refine Finset.card_bij (fun (y : Sites d L) hy => fun j => (⟨(y j - z j).val,
      (Finset.mem_filter.mp hy).2 j⟩ : Fin q))
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro y₁ hy₁ y₂ hy₂ heq
    funext j
    have hj : (y₁ j - z j).val = (y₂ j - z j).val := congrArg Fin.val (congrFun heq j)
    exact sub_left_injective (ZMod.val_injective L hj)
  · intro f _
    refine ⟨fun j => z j + ((f j).1 : ZMod L), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      simp only [add_sub_cancel_left]
      rw [ZMod.val_natCast_of_lt ((f j).2.trans_le hq)]
      exact (f j).2
    · funext j
      apply Fin.ext
      simp only [add_sub_cancel_left]
      exact ZMod.val_natCast_of_lt ((f j).2.trans_le hq)

lemma torusMaxDist_lt_of_mem_cube (hq : 0 < q) (hqL : q ≤ L) {z x y : Sites d L}
    (hx : x ∈ cube q z) (hy : y ∈ cube q z) :
    torusMaxDist x y < q := by
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  have hle : torusMaxDist x y ≤ q - 1 := by
    rw [torusMaxDist_eq_sup_coordDist]
    refine Finset.sup_le fun j _ => ?_
    set a := (x j - z j).val
    set b := (y j - z j).val
    have ha : a < q := hx' j
    have hb : b < q := hy' j
    rcases le_total b a with hba | hab
    · have hsub : x j - y j = ((a - b : ℕ) : ZMod L) := by
        have : x j - y j = (x j - z j) - (y j - z j) := by ring
        rw [this, Nat.cast_sub hba, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hval : (x j - y j).val = a - b := by
        rw [hsub, ZMod.val_natCast_of_lt (by omega)]
      unfold coordDist
      rw [hval]
      exact (min_le_left _ _).trans (by omega)
    · rw [coordDist_comm]
      have hsub : y j - x j = ((b - a : ℕ) : ZMod L) := by
        have : y j - x j = (y j - z j) - (x j - z j) := by ring
        rw [this, Nat.cast_sub hab, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hval : (y j - x j).val = b - a := by
        rw [hsub, ZMod.val_natCast_of_lt (by omega)]
      unfold coordDist
      rw [hval]
      exact (min_le_left _ _).trans (by omega)
  omega

/-- Unique unshifted corner in `corners d L q` of the `q`-cube containing `y`. -/
def cornerOf (q : ℕ) (y : Sites d L) : Sites d L :=
  fun j => ((((y j).val / q) * q : ℕ) : ZMod L)

lemma cornerOf_val (q : ℕ) (y : Sites d L) (j : Fin d.toNat) :
    (cornerOf q y j).val = ((y j).val / q) * q := by
  unfold cornerOf
  exact ZMod.val_natCast_of_lt ((Nat.div_mul_le_self (y j).val q).trans_lt (ZMod.val_lt (y j)))

lemma cornerOf_mem_corners (y : Sites d L) : cornerOf q y ∈ corners d L q := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
  rw [cornerOf_val]
  exact dvd_mul_left q _

lemma mem_cube_cornerOf (hq : 0 < q) (y : Sites d L) : y ∈ cube q (cornerOf q y) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
  have hle : ((y j).val / q) * q ≤ (y j).val := Nat.div_mul_le_self _ _
  have hsub : y j - cornerOf q y j = (((y j).val - ((y j).val / q) * q : ℕ) : ZMod L) := by
    rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ← cornerOf_val q y j, ZMod.natCast_zmod_val]
  have hrem : (y j).val - ((y j).val / q) * q = (y j).val % q := by
    have hdiv := Nat.div_add_mod (y j).val q
    rw [mul_comm] at hdiv
    omega
  rw [hsub, hrem, ZMod.val_natCast]
  exact (Nat.mod_le _ _).trans_lt (Nat.mod_lt _ hq)

lemma val_eq_add_of_mem_cube (hL : q ∣ L) {a y : Sites d L}
    (ha : a ∈ corners d L q) (hy : y ∈ cube q a) (j : Fin d.toNat) :
    (y j).val = (a j).val + (y j - a j).val := by
  obtain ⟨m, hm⟩ := (Finset.mem_filter.mp ha).2 j
  obtain ⟨N, hN⟩ := hL
  have hlt_a : q * m < q * N := by rw [← hm, ← hN]; exact ZMod.val_lt (a j)
  have hmN : m + 1 ≤ N := Nat.lt_of_mul_lt_mul_left hlt_a
  have hr : (y j - a j).val < q := (Finset.mem_filter.mp hy).2 j
  have hsum_lt : (a j).val + (y j - a j).val < L := by
    calc
      (a j).val + (y j - a j).val < q * m + q := by rw [hm]; omega
      _ = q * (m + 1) := by ring
      _ ≤ q * N := Nat.mul_le_mul_left q hmN
      _ = L := hN.symm
  have hcast : (((a j).val + (y j - a j).val : ℕ) : ZMod L) = y j := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_sub_cancel]
  conv_lhs => rw [← hcast]
  exact ZMod.val_natCast_of_lt hsum_lt

lemma eq_cornerOf_of_mem_cube (hL : q ∣ L) {a y : Sites d L}
    (ha : a ∈ corners d L q) (hy : y ∈ cube q a) :
    a = cornerOf q y := by
  funext j
  apply ZMod.val_injective L
  rw [cornerOf_val, val_eq_add_of_mem_cube hL ha hy j]
  obtain ⟨m, hm⟩ := (Finset.mem_filter.mp ha).2 j
  have hr : (y j - a j).val < q := (Finset.mem_filter.mp hy).2 j
  have hq : 0 < q := by omega
  rw [hm, Nat.mul_add_div hq, Nat.div_eq_zero_iff.mpr (Or.inr hr), add_zero, mul_comm]

lemma disjoint_cube_of_ne_corners (hL : q ∣ L) {a₁ a₂ : Sites d L}
    (ha₁ : a₁ ∈ corners d L q) (ha₂ : a₂ ∈ corners d L q) (hne : a₁ ≠ a₂) :
    Disjoint (cube q a₁) (cube q a₂) := by
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  exact hne ((eq_cornerOf_of_mem_cube hL ha₁ hy₁).trans (eq_cornerOf_of_mem_cube hL ha₂ hy₂).symm)

lemma cube_sub_cube_cornerOf {q₁ q₂ : ℕ} (_hq₁ : 0 < q₁) (hdvd : q₁ ∣ q₂) (hL : q₂ ∣ L)
    {a₁ : Sites d L} (ha₁ : a₁ ∈ corners d L q₁) :
    cube q₁ a₁ ⊆ cube q₂ (cornerOf q₂ a₁) := by
  have hq₂ : 0 < q₂ := Nat.pos_of_dvd_of_pos hL (NeZero.pos L)
  have hL₁ : q₁ ∣ L := hdvd.trans hL
  set a₂ := cornerOf q₂ a₁
  have ha₂ : a₂ ∈ corners d L q₂ := cornerOf_mem_corners a₁
  have ha₁_mem : a₁ ∈ cube q₂ a₂ := mem_cube_cornerOf hq₂ a₁
  intro y hy
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
  have hv₁ := val_eq_add_of_mem_cube hL₁ ha₁ hy j
  have hv₂ := val_eq_add_of_mem_cube hL ha₂ ha₁_mem j
  set r := (a₁ j - a₂ j).val
  set t := (y j - a₁ j).val
  have hr_lt : r < q₂ := (Finset.mem_filter.mp ha₁_mem).2 j
  have ht_lt : t < q₁ := (Finset.mem_filter.mp hy).2 j
  have hr_dvd : q₁ ∣ r := by
    have h₁ : q₁ ∣ (a₁ j).val := (Finset.mem_filter.mp ha₁).2 j
    have h₂ : q₁ ∣ (a₂ j).val := hdvd.trans ((Finset.mem_filter.mp ha₂).2 j)
    have hsub : r = (a₁ j).val - (a₂ j).val := by omega
    rw [hsub]
    exact Nat.dvd_sub h₁ h₂
  obtain ⟨m₁, hm₁⟩ := hr_dvd
  obtain ⟨m₂, hm₂⟩ := hdvd
  have hm_lt : m₁ < m₂ := by
    apply Nat.lt_of_mul_lt_mul_left (a := q₁)
    linarith
  have hrt_lt : r + t < q₂ := by
    calc
      r + t < q₁ * m₁ + q₁ := by rw [hm₁]; omega
      _ = q₁ * (m₁ + 1) := by ring
      _ ≤ q₁ * m₂ := Nat.mul_le_mul_left q₁ hm_lt
      _ = q₂ := hm₂.symm
  have hq₂L : q₂ ≤ L := Nat.le_of_dvd (NeZero.pos L) hL
  have hy_sub : y j - a₂ j = ((r + t : ℕ) : ZMod L) := by
    have hsum : (y j).val = (a₂ j).val + (r + t) := by omega
    have hcast := congrArg (Nat.cast : ℕ → ZMod L) hsum
    rw [ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val] at hcast
    linear_combination hcast
  rw [hy_sub, ZMod.val_natCast_of_lt (hrt_lt.trans_le hq₂L)]
  exact hrt_lt

end Cubes

/-! ### Shifted dyadic grids and axis-displacement separation count -/

section Dyadic
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Cast an integer shift vector in `ℤ^d` to a site translation on `Sites d L`. -/
def shiftSite (u : Fin d.toNat → ℤ) : Sites d L :=
  fun i => (u i : ZMod L)

omit [NeZero L] in
lemma shiftSite_zero : shiftSite (0 : Fin d.toNat → ℤ) = (0 : Sites d L) := by
  funext i; simp [shiftSite]

omit [NeZero L] in
lemma shiftSite_add (u v : Fin d.toNat → ℤ) :
    shiftSite (L := L) (u + v) = shiftSite u + shiftSite v := by
  funext i; simp [shiftSite]

omit [NeZero L] in
lemma shiftSite_neg (u : Fin d.toNat → ℤ) :
    shiftSite (L := L) (-u) = -shiftSite u := by
  funext i; simp [shiftSite]

omit [NeZero L] in
lemma shiftSite_sub (u v : Fin d.toNat → ℤ) :
    shiftSite (L := L) (u - v) = shiftSite u - shiftSite v := by
  funext i; simp [shiftSite]

/-- Integer shifts `[0, 2^kc)^d ∩ ℤ^d` indexing a full period of dyadic grids up to `2^kc`. -/
def dyadicShifts (d : Dim) (kc : ℕ) : Finset (Fin d.toNat → ℤ) :=
  Fintype.piFinset fun _ : Fin d.toNat => Finset.Ico (0 : ℤ) ((2 ^ kc : ℕ) : ℤ)

lemma dyadicShifts_card (d : Dim) (kc : ℕ) :
    (dyadicShifts d kc).card = (2 ^ kc) ^ d.toNat := by
  unfold dyadicShifts
  rw [Fintype.card_piFinset_const, Int.card_Ico, sub_zero, Int.toNat_natCast]

lemma dyadicShifts_nonempty (d : Dim) (kc : ℕ) : (dyadicShifts d kc).Nonempty := by
  refine ⟨0, Fintype.mem_piFinset.mpr fun _ => Finset.mem_Ico.mpr ⟨le_rfl, ?_⟩⟩
  positivity

lemma dyadicShifts_card_pos (d : Dim) (kc : ℕ) : 0 < (dyadicShifts d kc).card :=
  (dyadicShifts_nonempty d kc).card_pos

/-- The `u`-shifted dyadic grid of cubes of side `2^k` on `Sites d L`. -/
def dyadicGrid (d : Dim) (L : ℕ) [NeZero L] (k : ℕ) (u : Fin d.toNat → ℤ) :
    Finset (Finset (Sites d L)) :=
  (corners d L (2 ^ k)).image fun a => cube (2 ^ k) (a + shiftSite u)

/-- The unique `u`-shifted dyadic cube of side `2^k` containing `x`. -/
def gridCubeOf (d : Dim) (L : ℕ) [NeZero L] (k : ℕ) (u : Fin d.toNat → ℤ)
    (x : Sites d L) : Finset (Sites d L) :=
  cube (2 ^ k) (cornerOf (2 ^ k) (x - shiftSite u) + shiftSite u)

lemma gridCubeOf_mem_dyadicGrid (k : ℕ) (u : Fin d.toNat → ℤ) (x : Sites d L) :
    gridCubeOf d L k u x ∈ dyadicGrid d L k u :=
  Finset.mem_image.mpr ⟨cornerOf (2 ^ k) (x - shiftSite u), cornerOf_mem_corners _, rfl⟩

lemma self_mem_gridCubeOf (k : ℕ) (u : Fin d.toNat → ℤ) (x : Sites d L) :
    x ∈ gridCubeOf d L k u x := by
  unfold gridCubeOf
  rw [mem_cube_add_iff]
  exact mem_cube_cornerOf (by positivity) (x - shiftSite u)

lemma gridCubeOf_zero (u : Fin d.toNat → ℤ) (x : Sites d L) :
    gridCubeOf d L 0 u x = {x} := by
  have hc : cornerOf 1 (x - shiftSite (L := L) u) = x - shiftSite (L := L) u := by
    funext j
    simp [cornerOf]
  unfold gridCubeOf
  simp only [pow_zero, hc, sub_add_cancel, cube_one]

lemma dyadicCube_nonempty {k : ℕ} {u : Fin d.toNat → ℤ} {W : Finset (Sites d L)}
    (hW : W ∈ dyadicGrid d L k u) : W.Nonempty := by
  rcases Finset.mem_image.mp hW with ⟨a, _, rfl⟩
  exact cube_nonempty (by positivity) _

lemma dyadicCube_card {k : ℕ} (hL : 2 ^ k ∣ L) {u : Fin d.toNat → ℤ}
    {W : Finset (Sites d L)} (hW : W ∈ dyadicGrid d L k u) :
    W.card = (2 ^ k) ^ d.toNat := by
  rcases Finset.mem_image.mp hW with ⟨a, _, rfl⟩
  exact cube_card (Nat.le_of_dvd (NeZero.pos L) hL) _

lemma level_eq_of_dyadicGrid {k₁ k₂ : ℕ} (hL₁ : 2 ^ k₁ ∣ L) (hL₂ : 2 ^ k₂ ∣ L)
    {u : Fin d.toNat → ℤ} {W : Finset (Sites d L)}
    (h₁ : W ∈ dyadicGrid d L k₁ u) (h₂ : W ∈ dyadicGrid d L k₂ u) :
    k₁ = k₂ := by
  have hc : (2 ^ k₁) ^ d.toNat = (2 ^ k₂) ^ d.toNat :=
    (dyadicCube_card hL₁ h₁).symm.trans (dyadicCube_card hL₂ h₂)
  rw [← pow_mul, ← pow_mul] at hc
  have hmul : k₁ * d.toNat = k₂ * d.toNat := Nat.pow_right_injective (by norm_num) hc
  exact Nat.eq_of_mul_eq_mul_right (dim_toNat_pos d) hmul

lemma eq_gridCubeOf_of_mem {k : ℕ} (hL : 2 ^ k ∣ L) {u : Fin d.toNat → ℤ}
    {W : Finset (Sites d L)} (hW : W ∈ dyadicGrid d L k u) {x : Sites d L} (hx : x ∈ W) :
    W = gridCubeOf d L k u x := by
  rcases Finset.mem_image.mp hW with ⟨a, ha, rfl⟩
  rw [mem_cube_add_iff] at hx
  rw [gridCubeOf, eq_cornerOf_of_mem_cube hL ha hx]

lemma gridCubeOf_subset_of_le {j k : ℕ} (hjk : j ≤ k) (hL : 2 ^ k ∣ L)
    (u : Fin d.toNat → ℤ) (x : Sites d L) :
    gridCubeOf d L j u x ⊆ gridCubeOf d L k u x := by
  have hdvd : 2 ^ j ∣ 2 ^ k := Nat.pow_dvd_pow 2 hjk
  have hsub := cube_sub_cube_cornerOf (q₁ := 2 ^ j) (q₂ := 2 ^ k) (by positivity) hdvd hL
    (cornerOf_mem_corners (x - shiftSite u))
  have hmem : x - shiftSite u ∈ cube (2 ^ k) (cornerOf (2 ^ k) (cornerOf (2 ^ j) (x - shiftSite u))) :=
    hsub (mem_cube_cornerOf (by positivity) (x - shiftSite u))
  have hcorner : cornerOf (2 ^ k) (cornerOf (2 ^ j) (x - shiftSite u)) =
      cornerOf (2 ^ k) (x - shiftSite u) :=
    eq_cornerOf_of_mem_cube hL (cornerOf_mem_corners _) hmem
  rw [hcorner] at hsub
  intro y hy
  unfold gridCubeOf at hy ⊢
  rw [mem_cube_add_iff] at hy ⊢
  exact hsub hy

lemma dyadicGrid_subset_or_disjoint {j k : ℕ} (hjk : j ≤ k) (hL : 2 ^ k ∣ L)
    {u : Fin d.toNat → ℤ} {W₁ W₂ : Finset (Sites d L)}
    (h₁ : W₁ ∈ dyadicGrid d L j u) (h₂ : W₂ ∈ dyadicGrid d L k u) :
    W₁ ⊆ W₂ ∨ Disjoint W₁ W₂ := by
  by_cases hdisj : Disjoint W₁ W₂
  · exact Or.inr hdisj
  · rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨x, hx₁, hx₂⟩
    rw [eq_gridCubeOf_of_mem ((Nat.pow_dvd_pow 2 hjk).trans hL) h₁ hx₁,
      eq_gridCubeOf_of_mem hL h₂ hx₂]
    exact Or.inl (gridCubeOf_subset_of_le hjk hL u x)

lemma dyadicGrid_laminar {j k : ℕ} (hLj : 2 ^ j ∣ L) (hLk : 2 ^ k ∣ L)
    {u : Fin d.toNat → ℤ} {W₁ W₂ : Finset (Sites d L)}
    (h₁ : W₁ ∈ dyadicGrid d L j u) (h₂ : W₂ ∈ dyadicGrid d L k u)
    (hnd : ¬ Disjoint W₁ W₂) :
    W₁ ⊆ W₂ ∨ W₂ ⊆ W₁ := by
  rcases le_total j k with hjk | hkj
  · exact Or.inl ((dyadicGrid_subset_or_disjoint hjk hLk h₁ h₂).resolve_right hnd)
  · exact Or.inr ((dyadicGrid_subset_or_disjoint hkj hLj h₂ h₁).resolve_right
      (fun hd => hnd hd.symm))

lemma dyadicGrid_periodic {k : ℕ} (hL : 2 ^ k ∣ L) {u v : Fin d.toNat → ℤ}
    (huv : ∀ i, ((2 ^ k : ℕ) : ℤ) ∣ (u i - v i)) :
    dyadicGrid d L k u = dyadicGrid d L k v := by
  choose m hm using huv
  have hstep : shiftSite (L := L) u =
      shiftSite v + fun i => ((2 ^ k : ℕ) : ZMod L) * (m i : ZMod L) := by
    funext i
    have hi : u i = v i + ((2 ^ k : ℕ) : ℤ) * m i := by linarith [hm i]
    simp only [shiftSite, Pi.add_apply, hi, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  ext W
  simp only [dyadicGrid, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨stepBy (2 ^ k) a m, step_corner hL ha m, ?_⟩
    congr 1
    funext i
    simp only [stepBy, hstep, Pi.add_apply]
    abel
  · rintro ⟨a, ha, rfl⟩
    refine ⟨stepBy (2 ^ k) a (-m), step_corner hL ha (-m), ?_⟩
    congr 1
    funext i
    simp only [stepBy, hstep, Pi.add_apply, Pi.neg_apply, Int.cast_neg, mul_neg]
    abel

/-! ### Counting separating shifts at scale `k` along a coordinate axis -/

private lemma zmod_val_mod_eq_of_dvd {q : ℕ} (hL : q ∣ L) (z : ZMod L) (t : ℤ) :
    ((z - (t : ZMod L)).val : ℤ) ≡ (z.val : ℤ) - t [ZMOD (q : ℤ)] := by
  have h1 : (((z - (t : ZMod L)).val : ℤ) : ZMod L) = z - (t : ZMod L) := by
    simp
  have h2 : (((z.val : ℤ) - t : ℤ) : ZMod L) = z - (t : ZMod L) := by
    simp
  have heq : (((z - (t : ZMod L)).val : ℤ) : ZMod L) = (((z.val : ℤ) - t : ℤ) : ZMod L) :=
    h1.trans h2.symm
  rw [ZMod.intCast_eq_intCast_iff] at heq
  exact heq.of_dvd (Int.natCast_dvd_natCast.mpr hL)

private lemma card_bad_1d {k kc s : ℕ} (hk : k ≤ kc) (hL : 2 ^ k ∣ L) (hs : s < 2 ^ k)
    (z : ZMod L) :
    ((Finset.Ico (0 : ℤ) ((2 ^ kc : ℕ) : ℤ)).filter fun (t : ℤ) =>
      2 ^ k - s ≤ (z - (t : ZMod L)).val % 2 ^ k).card ≤ s * 2 ^ (kc - k) := by
  set q : ℕ := 2 ^ k
  set M : ℕ := 2 ^ (kc - k)
  have hq : 0 < q := by positivity
  have hq_int : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hqM : (q : ℤ) * (M : ℤ) = ((2 ^ kc : ℕ) : ℤ) := by
    exact_mod_cast (show q * M = 2 ^ kc by unfold q M; rw [← pow_add, Nat.add_sub_of_le hk])
  have htarget : (Finset.range M ×ˢ Finset.range s).card = s * M := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range, mul_comm]
  rw [← htarget]
  refine Finset.card_le_card_of_injOn
    (fun t => ((t / (q : ℤ)).toNat, (z - (t : ZMod L)).val % q - (q - s)))
    (fun t ht => ?_) (fun t₁ ht₁ t₂ ht₂ heq => ?_)
  · rcases Finset.mem_filter.mp ht with ⟨htI, hmod⟩
    rcases Finset.mem_Ico.mp htI with ⟨ht0, hthi⟩
    rw [← hqM, mul_comm (q : ℤ) (M : ℤ)] at hthi
    have hdiv0 : 0 ≤ t / (q : ℤ) := Int.ediv_nonneg ht0 hq_int.le
    have hdivM : t / (q : ℤ) < (M : ℤ) := Int.ediv_lt_of_lt_mul hq_int hthi
    have hdiv_nat : (t / (q : ℤ)).toNat < M :=
      (Int.toNat_lt hdiv0).mpr hdivM
    have hrem_lt : (z - (t : ZMod L)).val % q < q := Nat.mod_lt _ hq
    have hrem_sub : (z - (t : ZMod L)).val % q - (q - s) < s := by omega
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hdiv_nat, Finset.mem_range.mpr hrem_sub⟩
  · rcases Finset.mem_filter.mp ht₁ with ⟨ht₁I, hmod₁⟩
    rcases Finset.mem_filter.mp ht₂ with ⟨ht₂I, hmod₂⟩
    have ht₁0 : 0 ≤ t₁ := (Finset.mem_Ico.mp ht₁I).1
    have ht₂0 : 0 ≤ t₂ := (Finset.mem_Ico.mp ht₂I).1
    have hdiv₁ : 0 ≤ t₁ / (q : ℤ) := Int.ediv_nonneg ht₁0 hq_int.le
    have hdiv₂ : 0 ≤ t₂ / (q : ℤ) := Int.ediv_nonneg ht₂0 hq_int.le
    have hfst : (t₁ / (q : ℤ)).toNat = (t₂ / (q : ℤ)).toNat := congrArg Prod.fst heq
    have hdiv_eq : t₁ / (q : ℤ) = t₂ / (q : ℤ) := by omega
    have hsnd : (z - (t₁ : ZMod L)).val % q - (q - s) =
        (z - (t₂ : ZMod L)).val % q - (q - s) := congrArg Prod.snd heq
    have hrem_val : (z - (t₁ : ZMod L)).val % q = (z - (t₂ : ZMod L)).val % q := by omega
    have hc₁ := zmod_val_mod_eq_of_dvd hL z t₁
    have hc₂ := zmod_val_mod_eq_of_dvd hL z t₂
    have hm_eq : Int.ModEq (q : ℤ) ((z - (t₁ : ZMod L)).val : ℤ)
        ((z - (t₂ : ZMod L)).val : ℤ) := by
      change (((z - (t₁ : ZMod L)).val : ℤ) % (q : ℤ)) =
        (((z - (t₂ : ZMod L)).val : ℤ) % (q : ℤ))
      exact_mod_cast hrem_val
    have hcong : (z.val : ℤ) - t₁ ≡ (z.val : ℤ) - t₂ [ZMOD (q : ℤ)] :=
      hc₁.symm.trans (hm_eq.trans hc₂)
    have ht_cong : t₁ ≡ t₂ [ZMOD (q : ℤ)] := by
      have hadd := hcong.neg.add_left (z.val : ℤ)
      have hlhs : (z.val : ℤ) + -((z.val : ℤ) - t₁) = t₁ := by ring
      have hrhs : (z.val : ℤ) + -((z.val : ℤ) - t₂) = t₂ := by ring
      rwa [hlhs, hrhs] at hadd
    have hmod_eq : t₁ % (q : ℤ) = t₂ % (q : ℤ) := ht_cong
    exact Int.ext_ediv_emod hdiv_eq hmod_eq

lemma card_sep_axis_mul_le {k kc : ℕ} (hk : k ≤ kc) (hL : 2 ^ kc ∣ L)
    (a : Fin d.toNat) (s : ℕ) (x : Sites d L) :
    ((dyadicShifts d kc).filter fun u =>
      x + Pi.single a (s : ZMod L) ∉ gridCubeOf d L k u x).card * 2 ^ k ≤
      s * (dyadicShifts d kc).card := by
  by_cases hs : 2 ^ k ≤ s
  · calc
      ((dyadicShifts d kc).filter _).card * 2 ^ k
        ≤ (dyadicShifts d kc).card * 2 ^ k :=
          Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ ≤ (dyadicShifts d kc).card * s := Nat.mul_le_mul_left _ hs
      _ = s * (dyadicShifts d kc).card := mul_comm _ _
  · have hs : s < 2 ^ k := Nat.lt_of_not_ge hs
    have hLk : 2 ^ k ∣ L := (Nat.pow_dvd_pow 2 hk).trans hL
    let I0 : Finset ℤ := Finset.Ico (0 : ℤ) ((2 ^ kc : ℕ) : ℤ)
    let bad1 : Finset ℤ := I0.filter fun (t : ℤ) => 2 ^ k - s ≤ (x a - (t : ZMod L)).val % 2 ^ k
    have hsub : ((dyadicShifts d kc).filter fun u =>
        x + Pi.single a (s : ZMod L) ∉ gridCubeOf d L k u x) ⊆
        Fintype.piFinset fun i : Fin d.toNat => if i = a then bad1 else I0 := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huS, hnot⟩
      refine Fintype.mem_piFinset.mpr fun i => ?_
      have hui : u i ∈ I0 := Fintype.mem_piFinset.mp huS i
      by_cases hia : i = a
      · subst hia
        simp only [↓reduceIte]
        refine Finset.mem_filter.mpr ⟨hui, ?_⟩
        by_contra hlt
        have hlt' : (x i - (u i : ZMod L)).val % 2 ^ k < 2 ^ k - s := Nat.lt_of_not_ge hlt
        apply hnot
        let y : Sites d L := x + Pi.single i (s : ZMod L)
        change y ∈ gridCubeOf d L k u x
        unfold gridCubeOf
        rw [mem_cube_add_iff]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
        by_cases hja : j = i
        · subst hja
          set z : ZMod L := x j - (u j : ZMod L)
          have hzx : (x - shiftSite (L := L) u) j = z := rfl
          have hzy : (y - shiftSite (L := L) u) j = z + (s : ZMod L) := by
            dsimp [y, shiftSite, z]
            simp only [Pi.single_eq_same]
            abel
          rw [hzy, cornerOf, hzx]
          set m := z.val / 2 ^ k
          set r := z.val % 2 ^ k
          have hzr : z.val = m * 2 ^ k + r := by
            have := Nat.div_add_mod z.val (2 ^ k)
            unfold m r; linarith
          have hrs : r + s < 2 ^ k := by unfold r; omega
          have hqL : 2 ^ k ≤ L := Nat.le_of_dvd (NeZero.pos L) hLk
          have hdiff : z + (s : ZMod L) - ((m * 2 ^ k : ℕ) : ZMod L) = ((r + s : ℕ) : ZMod L) := by
            have hzcast : (z.val : ZMod L) = z := ZMod.natCast_zmod_val z
            rw [← hzcast, hzr, Nat.cast_add, Nat.cast_add]
            ring
          rw [hdiff, ZMod.val_natCast_of_lt (hrs.trans_le hqL)]
          exact hrs
        · have hyx : (y - shiftSite (L := L) u) j = (x - shiftSite (L := L) u) j := by
            dsimp [y]
            rw [Pi.single_eq_of_ne hja, add_zero]
          rw [hyx]
          exact (Finset.mem_filter.mp (mem_cube_cornerOf (by positivity)
            (x - shiftSite (L := L) u))).2 j
      · simp [hia, hui]
    have hcard_le : ((dyadicShifts d kc).filter fun u =>
        x + Pi.single a (s : ZMod L) ∉ gridCubeOf d L k u x).card ≤
        bad1.card * (2 ^ kc) ^ (d.toNat - 1) := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [Fintype.card_piFinset]
      have hI0 : I0.card = 2 ^ kc := by
        unfold I0; rw [Int.card_Ico, sub_zero, Int.toNat_natCast]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      simp only [↓reduceIte]
      have herase : ∏ x_1 ∈ Finset.univ.erase a,
          (if x_1 = a then bad1 else I0).card = (2 ^ kc) ^ (d.toNat - 1) := by
        have hcongr : ∏ x_1 ∈ Finset.univ.erase a, (if x_1 = a then bad1 else I0).card =
            ∏ _x_1 ∈ Finset.univ.erase a, (2 ^ kc) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ a := Finset.ne_of_mem_erase hi
          simp [hne, hI0]
        rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin]
      rw [herase]
    have h1d : bad1.card ≤ s * 2 ^ (kc - k) := card_bad_1d hk hLk hs (x a)
    have hdpos : 1 ≤ d.toNat := dim_toNat_pos d
    calc
      ((dyadicShifts d kc).filter _).card * 2 ^ k
        ≤ (bad1.card * (2 ^ kc) ^ (d.toNat - 1)) * 2 ^ k := Nat.mul_le_mul_right _ hcard_le
      _ = (bad1.card * 2 ^ k) * (2 ^ kc) ^ (d.toNat - 1) := by ring
      _ ≤ ((s * 2 ^ (kc - k)) * 2 ^ k) * (2 ^ kc) ^ (d.toNat - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1d)
      _ = s * (2 ^ (kc - k) * 2 ^ k * (2 ^ kc) ^ (d.toNat - 1)) := by ring
      _ = s * ((2 ^ kc) ^ d.toNat) := by
          rw [← pow_add, Nat.sub_add_cancel hk, ← pow_succ', Nat.sub_add_cancel hdpos]
      _ = s * (dyadicShifts d kc).card := by rw [dyadicShifts_card]

lemma card_sep_adj_mul_le {k kc : ℕ} (hk : k ≤ kc) (hL : 2 ^ kc ∣ L)
    {x y : Sites d L} (hadj : (torusGraph d.toNat L).Adj x y) :
    ((dyadicShifts d kc).filter fun u => y ∉ gridCubeOf d L k u x).card * 2 ^ k ≤
      (dyadicShifts d kc).card := by
  have hLk : 2 ^ k ∣ L := (Nat.pow_dvd_pow 2 hk).trans hL
  rcases hadj with ⟨_, a, hxy | hyx⟩
  · subst hxy
    simpa using card_sep_axis_mul_le hk hL a 1 x
  · have hiff : ∀ u, y ∉ gridCubeOf d L k u x ↔ x ∉ gridCubeOf d L k u y := by
      intro u
      constructor <;> intro h hmem
      · have heq := eq_gridCubeOf_of_mem hLk (gridCubeOf_mem_dyadicGrid k u y) hmem
        exact h (heq ▸ self_mem_gridCubeOf k u y)
      · have heq := eq_gridCubeOf_of_mem hLk (gridCubeOf_mem_dyadicGrid k u x) hmem
        exact h (heq ▸ self_mem_gridCubeOf k u x)
    simp_rw [hiff, hyx]
    simpa using card_sep_axis_mul_le hk hL a 1 y

end Dyadic
end WeakExchange.Whitney
