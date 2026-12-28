-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31LinesBound
public import SquareTJ.Large31NoiseBond
import Mathlib

/-!
# Means over the cross-section of a cell (`SquareTJ.Large31Cross`)

This replaces Lemma 3.2 (c) and Lemma 3.3 for cells with sides up to `R^{2/3 - c}`. In a cell with at most `κ² l` flipped
sites almost all lines in the direction `a` are good: every flipped site on them is isolated. On a cell the mean of `β` over the
good lines depends only on the coordinate in the direction `a`, and it has no flipped sites any more. By Jensen its energy on the
bonds and the energy of its jumps are at most those of `β`, up to the factor `Θ`, the number of all lines divided by the number of
good lines. The bound for the lines (`Ln.line_dir`) is applied to these means, with labels without flipped sites.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open Finset
open scoped BigOperators ComplexConjugate

variable [Mesh] {L : ℕ} [NeZero L]

omit [Mesh] [NeZero L] in
lemma add_ee_ne {a j : Fin 2} (z : T2 L) (hj : j ≠ a) : (z + ee a : T2 L) j = z j := by
  have h : (ee a : T2 L) j = 0 := Pi.single_eq_of_ne hj _
  rw [Pi.add_apply, h, add_zero]

/-- `y` lies in the cell of `x` and has the same coordinate in the direction `a`. -/
def Lev (l : ℕ) (v : T2 L) (a : Fin 2) (x y : T2 L) : Prop := y a = x a ∧ cellIdx l v y = cellIdx l v x

/-- The line through `y` in the direction `a` is good in the cell of `y`: all flipped sites on it are isolated. -/
def GoodL (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (a : Fin 2) (y : T2 L) : Prop :=
  ∀ z : T2 L, (∀ j, j ≠ a → z j = y j) → cellIdx l v z = cellIdx l v y → Flipped l v ω z → Isolated b l v Y ω z

open Classical in
/-- The sites of the cross-section of `x` that lie on good lines. -/
def crossS (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (a : Fin 2) (x : T2 L) : Finset (T2 L) :=
  univ.filter fun y => Lev l v a x y ∧ GoodL b l v Y ω a y

/-- The mean over the good lines. -/
def cav (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (a : Fin 2) (F : T2 L → ℂ) (x : T2 L) : ℂ :=
  ((crossS b l v Y ω a x).card : ℂ)⁻¹ * ∑ y ∈ crossS b l v Y ω a x, F y

/-- The cell `I` has no hole of `Y` and at most `κ² l` flipped sites. -/
def Calm1 (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (I : T2 L) : Prop :=
  (∀ z ∈ Y, cellIdx l v z ≠ I) ∧ ((ω I).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ)

open Classical in
/-- The mean of `β` in the calm cells, and zero in the others. -/
def gbar (b : ℕ) (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (a : Fin 2) (β : T2 L → ℂ) (x : T2 L) : ℂ :=
  if Calm1 κ l v Y ω (cellIdx l v x) then cav b l v Y ω a β x else 0

/-- The label without its flipped sites. -/
def noFlip (ω : T2 L → Label (T2 L)) : T2 L → Label (T2 L) := fun I => ((ω I).1, ∅)

open Classical in
/-- All sites of the cells that are not calm. -/
def wild (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) : Finset (T2 L) :=
  univ.filter fun z => ¬Calm1 κ l v Y ω (cellIdx l v z)

/-- The data for the line bound: the means, for the label without flipped sites. -/
def crossD (b : ℕ) (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (a : Fin 2) (β : T2 L → ℂ)
    (N : T2 L → T2 L → ℂ) : Ln.Dat L :=
  ⟨l, b, κ, v, wild κ l v Y ω, noFlip ω, a, gbar b κ l v Y ω a β, fun I => cav b l v Y ω a (N I)⟩

variable {b l : ℕ} {κ : ℝ} {v : T2 L} {Y : Finset (T2 L)} {ω : T2 L → Label (T2 L)} {a : Fin 2}

omit [NeZero L] in
lemma Lev.symm {x y : T2 L} (h : Lev l v a x y) : Lev l v a y x := ⟨h.1.symm, h.2.symm⟩

omit [NeZero L] in
lemma Lev.trans {x y z : T2 L} (h : Lev l v a x y) (h' : Lev l v a y z) : Lev l v a x z := ⟨h'.1.trans h.1, h'.2.trans h.2⟩

lemma crossS_congr {x y : T2 L} (h : Lev l v a x y) : crossS b l v Y ω a y = crossS b l v Y ω a x := by
  classical
  unfold crossS
  refine filter_congr fun z _ => ?_
  exact and_congr_left fun _ => ⟨fun h' => h.trans h', fun h' => h.symm.trans h'⟩

lemma mem_crossS {x y : T2 L} : y ∈ crossS b l v Y ω a x ↔ Lev l v a x y ∧ GoodL b l v Y ω a y := by
  classical
  unfold crossS
  simp

/-- Jensen for one mean. -/
lemma cav_sq_le (F : T2 L → ℂ) (x : T2 L) :
    ‖cav b l v Y ω a F x‖ ^ 2 ≤ ((crossS b l v Y ω a x).card : ℝ)⁻¹ * ∑ y ∈ crossS b l v Y ω a x, ‖F y‖ ^ 2 := by
  set S := crossS b l v Y ω a x with hS
  unfold cav
  rw [← hS, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  by_cases h0 : S.card = 0
  · simp [h0]
  have hc : (0 : ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero h0
  have h1 : ‖∑ y ∈ S, F y‖ ^ 2 ≤ S.card * ∑ y ∈ S, ‖F y‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
  calc _ ≤ ((S.card : ℝ)⁻¹) ^ 2 * (S.card * ∑ y ∈ S, ‖F y‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by field_simp

open Classical in
/-- **Jensen for the means**, summed over all sites. `Θ` bounds the number of all lines divided by the number of good lines. -/
theorem cav_sum_le {Θ : ℝ} (hΘ : 0 ≤ Θ) (hgood : ∀ y, GoodL b l v Y ω a y →
      ((univ.filter fun x => Lev l v a y x).card : ℝ) ≤ Θ * (crossS b l v Y ω a y).card) (F : T2 L → ℂ) :
    ∑ x, ‖cav b l v Y ω a F x‖ ^ 2 ≤ Θ * ∑ y, ‖F y‖ ^ 2 := by
  have h1 : ∀ x, ‖cav b l v Y ω a F x‖ ^ 2 ≤
      ∑ y, if Lev l v a x y ∧ GoodL b l v Y ω a y then ((crossS b l v Y ω a y).card : ℝ)⁻¹ * ‖F y‖ ^ 2 else 0 := by
    intro x
    refine (cav_sq_le F x).trans (le_of_eq ?_)
    rw [mul_sum, ← sum_filter]
    have e : crossS b l v Y ω a x = univ.filter fun y => Lev l v a x y ∧ GoodL b l v Y ω a y := by
      ext y; rw [mem_crossS]; simp
    conv_lhs => rw [e]
    refine sum_congr rfl fun y hy => ?_
    have hy' := (mem_filter.1 hy).2
    rw [crossS_congr hy'.1, e]
  refine (sum_le_sum fun x _ => h1 x).trans ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : GoodL b l v Y ω a y
  · have e : ∑ x, (if Lev l v a x y ∧ GoodL b l v Y ω a y then ((crossS b l v Y ω a y).card : ℝ)⁻¹ * ‖F y‖ ^ 2 else 0) =
        ((univ.filter fun x => Lev l v a y x).card : ℝ) * (((crossS b l v Y ω a y).card : ℝ)⁻¹ * ‖F y‖ ^ 2) := by
      rw [← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : Lev l v a y x
      · rw [ite_eq_left ⟨h.symm, hy⟩, ite_eq_left h]
      · rw [ite_eq_right fun h' => h h'.1.symm, ite_eq_right h]
    have hc : (0 : ℝ) < (crossS b l v Y ω a y).card := by
      exact_mod_cast card_pos.2 ⟨y, mem_crossS.2 ⟨⟨rfl, rfl⟩, hy⟩⟩
    rw [e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← div_eq_mul_inv, div_le_iff₀ hc]
    exact hgood y hy
  · rw [sum_eq_zero fun x _ => ite_eq_right fun h => hy h.2]
    positivity

lemma cav_sub (F G : T2 L → ℂ) (x : T2 L) :
    cav b l v Y ω a (fun y => F y - G y) x = cav b l v Y ω a F x - cav b l v Y ω a G x := by
  unfold cav; rw [sum_sub_distrib, mul_sub]

lemma cav_congr {F G : T2 L → ℂ} {x : T2 L} (h : ∀ y ∈ crossS b l v Y ω a x, F y = G y) :
    cav b l v Y ω a F x = cav b l v Y ω a G x := by
  unfold cav; rw [sum_congr rfl h]

omit [NeZero L] in
/-- One coordinate of the cell of a site depends only on this coordinate. -/
lemma cell_coord_congr {x y : T2 L} (j : Fin 2) (h : y j = x j) : cellIdx l v y j = cellIdx l v x j := by
  unfold cellIdx; rw [h]

omit [NeZero L] in
/-- The step along the lines: the cross-section moves with it. -/
lemma lev_step {x y : T2 L} (h : Lev l v a x y) : Lev l v a (x + ee a) (y + ee a) := by
  refine ⟨by rw [Pi.add_apply, Pi.add_apply, h.1], funext fun j => ?_⟩
  by_cases hj : j = a
  · subst hj
    exact cell_coord_congr j (by rw [Pi.add_apply, Pi.add_apply, h.1])
  · rw [cell_coord_congr j (add_ee_ne y hj), cell_coord_congr j (add_ee_ne x hj), h.2]

omit [NeZero L] in
lemma same_cell_step {x y : T2 L} (h : Lev l v a x y) (hx : cellIdx l v x = cellIdx l v (x + ee a)) :
    cellIdx l v y = cellIdx l v (y + ee a) := by
  rw [h.2, hx, (lev_step h).2]

omit [NeZero L] in
lemma good_step {y : T2 L} (hy : cellIdx l v y = cellIdx l v (y + ee a)) :
    GoodL b l v Y ω a (y + ee a) ↔ GoodL b l v Y ω a y := by
  have e : ∀ j, j ≠ a → (y + ee a : T2 L) j = y j := fun j hj => add_ee_ne y hj
  unfold GoodL
  rw [← hy]
  constructor
  · intro h z hz; exact h z fun j hj => (hz j hj).trans (e j hj).symm
  · intro h z hz; exact h z fun j hj => (hz j hj).trans (e j hj)

/-- The mean at the next site is the mean of the shifted function. -/
lemma cav_step (F : T2 L → ℂ) {x : T2 L} (hx : cellIdx l v x = cellIdx l v (x + ee a)) :
    cav b l v Y ω a F (x + ee a) = cav b l v Y ω a (fun y => F (y + ee a)) x := by
  classical
  have e : crossS b l v Y ω a (x + ee a) = (crossS b l v Y ω a x).map (Equiv.addRight (ee a)).toEmbedding := by
    ext z
    rw [mem_map_equiv, mem_crossS, mem_crossS]
    have hz : (Equiv.addRight (ee a : T2 L)).symm z + ee a = z := by simp
    set y := (Equiv.addRight (ee a : T2 L)).symm z with hy
    rw [← hz]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : Lev l v a x y := by
        refine ⟨?_, funext fun j => ?_⟩
        · have := h1.1; simp only [Pi.add_apply] at this; exact add_right_cancel this
        · by_cases hj : j = a
          · subst hj
            refine cell_coord_congr j ?_
            have := h1.1; simp only [Pi.add_apply] at this; exact add_right_cancel this
          · rw [← cell_coord_congr (x := y) (y := y + ee a) j (add_ee_ne y hj), h1.2, ← hx]
      exact ⟨h3, (good_step (same_cell_step h3 hx)).1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨lev_step h1, (good_step (same_cell_step h1 hx)).2 h2⟩
  unfold cav
  rw [e, card_map, sum_map]
  rfl

/-- On a good line every bond in a cell is a bond of `free*`. -/
lemma star_of_good {y : T2 L} (hy : GoodL b l v Y ω a y) (hc : cellIdx l v y = cellIdx l v (y + ee a)) : StarB b l v Y ω a y := by
  classical
  unfold StarB
  by_cases h1 : Flipped l v ω y
  · exact Or.inr (Or.inl ⟨h1, hy y (fun _ _ => rfl) rfl h1⟩)
  by_cases h2 : Flipped l v ω (y + ee a)
  · exact Or.inr (Or.inr ⟨h2, hy (y + ee a) (fun j hj => add_ee_ne y hj) hc.symm h2⟩)
  · refine Or.inl ⟨hc, h1, ?_⟩
    unfold Flipped at h2
    rw [← hc] at h2
    exact h2

open Classical in
/-- **The energy of the means on the bonds** is at most the energy of `β` on the bonds of `free*`, with the factor `Θ`. This is
Lemma 3.2 (c) with the constant one. -/
theorem crossD_EgS {Θ : ℝ} (hΘ : 0 ≤ Θ) (hgood : ∀ y, GoodL b l v Y ω a y →
      ((univ.filter fun x => Lev l v a y x).card : ℝ) ≤ Θ * (crossS b l v Y ω a y).card) (hb : 1 ≤ b) (β : T2 L → ℂ)
    (N : T2 L → T2 L → ℂ) :
    (crossD b κ l v Y ω a β N).EgS ≤ Θ * ∑ x, if StarB b l v Y ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0 := by
  set F : T2 L → ℂ := fun y => if StarB b l v Y ω a y then β (y + ee a) - β y else 0 with hF
  have hFs : ∑ y, ‖F y‖ ^ 2 = ∑ x, if StarB b l v Y ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0 := by
    refine sum_congr rfl fun y _ => ?_
    simp only [hF]
    split_ifs <;> simp
  rw [← hFs]
  refine le_trans (sum_le_sum fun x _ => ?_) (cav_sum_le hΘ hgood F)
  by_cases hs : (crossD b κ l v Y ω a β N).St x
  · have hc : cellIdx l v x = cellIdx l v (x + ee a) := Ln.Dat.St_cell (d := crossD b κ l v Y ω a β N) hb hs
    have hbp : (crossD b κ l v Y ω a β N).bp x = 1 := by
      unfold Ln.Dat.bp bondPhase; exact ite_eq_left hc
    unfold Ln.Dat.gS Ln.Dat.dg
    rw [ite_eq_left hs, hbp, one_mul]
    change ‖gbar b κ l v Y ω a β (x + ee a) - gbar b κ l v Y ω a β x‖ ^ 2 ≤ _
    unfold gbar
    rw [← hc]
    by_cases hq : Calm1 κ l v Y ω (cellIdx l v x)
    · rw [ite_eq_left hq, ite_eq_left hq, cav_step β hc, ← cav_sub]
      refine le_of_eq (congrArg (fun z : ℂ => ‖z‖ ^ 2) (cav_congr fun y hy => ?_))
      obtain ⟨h1, h2⟩ := mem_crossS.1 hy
      simp only [hF]
      rw [ite_eq_left (star_of_good h2 (same_cell_step h1 hc))]
    · rw [ite_eq_right hq, ite_eq_right hq]
      simp
  · unfold Ln.Dat.gS
    rw [ite_eq_right hs]
    simp

end SquareTJ.Large31
