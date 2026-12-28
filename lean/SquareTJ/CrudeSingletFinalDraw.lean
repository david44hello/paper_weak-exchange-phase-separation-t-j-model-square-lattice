-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletFinalProb
public import SquareTJ.NoReadLaw2D
public import WeakExchange.AngleMeanSmallScale
import all WeakExchange.OutsideCells
import Mathlib

/-!
# The singlets next to a hole for one draw of the partition (`SquareTJ.CrudeSingletFinalDraw`)

`draw_le`: the singlets whose three sites lie in one cell are at most `1600 aloneSing + 729 crowdedWt`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators Classical

variable {L : ℕ} [NeZero L]

/-- Neighbors have the distance at most one. -/
lemma dist_adj_le_one {x y : Sites .d2 L} (h : (torusGraph 2 L).Adj x y) : torusMaxDist x y ≤ 1 :=
  Outside.torusMaxDist_adj_le_one (d := .d2) h

/-- A cell has at most `4 l²` sites. -/
lemma partCell_card_le {p l : ℕ} (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) :
    (partCell P J).card ≤ (2 * l) ^ 2 := by
  rw [SquareTJ.NoReadLaw2D.partCell_eq_piFinset, Fintype.card_piFinset]
  have hcoord : ∀ i : Fin Dim.d2.toNat, (coordCell L p l (P i) (J i)).card ≤ 2 * l := by
    intro i
    have hb := cellLen_bounds hp (P i).1 (J i)
    unfold coordCell
    rw [card_torIco _ (hb.2.trans h2l)]
    exact hb.2
  change ∏ i : Fin 2, (coordCell L p l (P i) (J i)).card ≤ (2 * l) ^ 2
  rw [Fin.prod_univ_two, sq]
  exact Nat.mul_le_mul (hcoord ⟨0, by decide⟩) (hcoord ⟨1, by decide⟩)

/-- The box of radius `4 m` has at most `81 m²` sites. -/
lemma card_window_le {m : ℕ} (hm : 1 ≤ m) (y : Sites .d2 L) :
    ((thicken .d2 (4 * (m : ℝ)) {y}).card : ℝ) ≤ 81 * (m : ℝ) ^ 2 := by
  have hsub : thicken .d2 (4 * (m : ℝ)) {y} ⊆
      (Finset.univ : Region .d2 L).filter fun z => torusMaxDist y z ≤ 4 * m := by
    intro z hz
    obtain ⟨_, w, hw, hd⟩ := Finset.mem_filter.mp hz
    rw [Finset.mem_singleton.mp hw, torusMaxDist_comm] at hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact_mod_cast hd⟩
  have hc := (Finset.card_le_card hsub).trans
    (WeakExchange.AngleMean.card_ball_le_intCube (d := .d2) Finset.univ y (4 * m))
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  calc ((thicken .d2 (4 * (m : ℝ)) {y}).card : ℝ)
      ≤ (((2 * (4 * m) + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hc
    _ = (8 * (m : ℝ) + 1) ^ 2 := by push_cast; ring
    _ ≤ (9 * (m : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = 81 * (m : ℝ) ^ 2 := by ring

/-- A sum over bonds of a function of the first site. -/
lemma sum_bonds_fst_le (D : Region .d2 L) (φ : Sites .d2 L → ℝ) (hφ : ∀ x, 0 ≤ φ x) :
    ∑ e ∈ bonds .d2 L D, φ e.1 ≤ 9 * ∑ x ∈ D, φ x := by
  unfold bonds
  rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hφ x)
  have hsub : (D.filter fun y => (torusGraph Dim.d2.toNat L).Adj x y) ⊆
      D.filter fun y => torusMaxDist x y ≤ 1 := by
    intro y hy
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨h1, dist_adj_le_one h2⟩
  have hc := (Finset.card_le_card hsub).trans
    (WeakExchange.AngleMean.card_ball_le_intCube (d := .d2) D x 1)
  have : ((D.filter fun y => (torusGraph Dim.d2.toNat L).Adj x y).card : ℝ) ≤
      (((2 * 1 + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hc
  norm_num at this
  exact_mod_cast this

section SingletFacts

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The event is split into two events. -/
lemma singletIn_le_add (i j : V) (Q Q₁ Q₂ : TJConf V → Prop) [DecidablePred Q] [DecidablePred Q₁]
    [DecidablePred Q₂] (h : ∀ η, Q η → Q₁ η ∨ Q₂ η) (f : TJConf V → ℝ) :
    singletIn i j Q f ≤ singletIn i j Q₁ f + singletIn i j Q₂ f := by
  unfold singletIn
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun η _ => ?_
  have hnn : 0 ≤ ‖f (swapAt i j η) - f η‖ ^ 2 / 4 := by positivity
  by_cases hQ : Q η ∧ η i ≠ none ∧ η j ≠ none
  · rw [ite_eq_left hQ]
    rcases h η hQ.1 with h1 | h1
    · rw [ite_eq_left (c := Q₁ η ∧ _) ⟨h1, hQ.2⟩]
      have : 0 ≤ if Q₂ η ∧ η i ≠ none ∧ η j ≠ none then
        ‖f (swapAt i j η) - f η‖ ^ 2 / 4 else 0 := by split_ifs <;> positivity
      linarith
    · rw [ite_eq_left (c := Q₂ η ∧ _) ⟨h1, hQ.2⟩]
      have : 0 ≤ if Q₁ η ∧ η i ≠ none ∧ η j ≠ none then
        ‖f (swapAt i j η) - f η‖ ^ 2 / 4 else 0 := by split_ifs <;> positivity
      linarith
  · rw [ite_eq_right hQ]
    refine add_nonneg ?_ ?_ <;> split_ifs <;> positivity

/-- A singlet has at most the weight of its event, if the event depends on the holes only. -/
lemma singletIn_le_wt (i j : V) (Q : TJConf V → Prop) [DecidablePred Q]
    (hQ : ∀ η : TJConf V, η i ≠ none → η j ≠ none → (Q (swapAt i j η) ↔ Q η)) (f : TJConf V → ℝ) :
    singletIn i j Q f ≤ ∑ η, if Q η then ‖f η‖ ^ 2 else 0 := by
  let F : TJConf V → ℝ := fun η => if Q η ∧ η i ≠ none ∧ η j ≠ none then ‖f η‖ ^ 2 else 0
  have hswap : ∀ η : TJConf V, swapAt i j η i = η j ∧ swapAt i j η j = η i := fun η => by
    simp [swapAt]
  have h1 : singletIn i j Q f ≤ ∑ η, (F (swapAt i j η) + F η) / 2 := by
    unfold singletIn
    refine Finset.sum_le_sum fun η _ => ?_
    by_cases h : Q η ∧ η i ≠ none ∧ η j ≠ none
    · have h' : Q (swapAt i j η) ∧ swapAt i j η i ≠ none ∧ swapAt i j η j ≠ none := by
        rw [(hswap η).1, (hswap η).2]
        exact ⟨(hQ η h.2.1 h.2.2).mpr h.1, h.2.2, h.2.1⟩
      have e1 : F η = ‖f η‖ ^ 2 := ite_eq_left h
      have e2 : F (swapAt i j η) = ‖f (swapAt i j η)‖ ^ 2 := ite_eq_left h'
      rw [ite_eq_left h, e1, e2]
      have := norm_sub_le (f (swapAt i j η)) (f η)
      have h3 := pow_le_pow_left₀ (norm_nonneg _) this 2
      nlinarith [sq_nonneg (‖f (swapAt i j η)‖ - ‖f η‖)]
    · rw [ite_eq_right h]
      have hF : ∀ ξ, 0 ≤ F ξ := fun ξ => by dsimp only [F]; split_ifs <;> positivity
      linarith [hF η, hF (swapAt i j η)]
  have h2 : ∑ η, (F (swapAt i j η) + F η) / 2 = ∑ η, F η := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, Plaquette.sum_swapAt i j F]
    ring
  rw [h2] at h1
  refine h1.trans (Finset.sum_le_sum fun η _ => ?_)
  dsimp only [F]
  by_cases h : Q η
  · rw [ite_eq_left (c := Q η) h]
    split_ifs
    · exact le_rfl
    · positivity
  · rw [ite_eq_right (c := Q η) h, ite_eq_right fun h' => h h'.1]

end SingletFacts

/-- The weight of a hole at `x` with a second hole in `D`. -/
def twoWt (D : Region .d2 L) (f : Wave .d2 L) (x : Sites .d2 L) : ℝ :=
  ∑ η, if η x = none ∧ 2 ≤ (holes η ∩ D).card then ‖f η‖ ^ 2 else 0

lemma twoWt_nonneg (D : Region .d2 L) (f : Wave .d2 L) (x : Sites .d2 L) : 0 ≤ twoWt D f x :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- The singlet of `y` and `z` with the hole at `x ∈ D`: alone in `D`, or with a second hole. -/
lemma singlet_split {D : Region .d2 L} {x y : Sites .d2 L} (hx : x ∈ D)
    (z : Sites .d2 L) (f : Wave .d2 L) :
    singletIn y z (fun η => η x = none) f ≤
      singletIn y z (fun η => η x = none ∧ (holes η ∩ D).card = 1) f + twoWt D f x := by
  have h1 := singletIn_le_add y z (fun η => η x = none)
    (fun η => η x = none ∧ (holes η ∩ D).card = 1) (fun η => η x = none ∧ 2 ≤ (holes η ∩ D).card)
    (fun η hη => by
      have hpos : 0 < (holes η ∩ D).card := Finset.card_pos.mpr
        ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hη⟩, hx⟩⟩
      rcases (by omega : (holes η ∩ D).card = 1 ∨ 2 ≤ (holes η ∩ D).card) with h | h
      · exact Or.inl ⟨hη, h⟩
      · exact Or.inr ⟨hη, h⟩) f
  have h2 := singletIn_le_wt y z (fun η => η x = none ∧ 2 ≤ (holes η ∩ D).card)
    (fun η hy hz => by
      have hh : holes (swapAt y z η) = holes η := Crossover.holes_swapAt hy hz
      have hmem : ∀ ξ : TJConf (Sites .d2 L), ξ x = none ↔ x ∈ holes ξ := fun ξ => by
        simp [holes]
      rw [hmem, hmem, hh]) f
  exact h1.trans (add_le_add le_rfl h2)

/-- **One draw of the partition.** The singlets of the pairs `(e.2, z)` with the hole at `e.1`, if
the box around `e.2` is not cut. -/
theorem draw_le {m p : ℕ} (hm : 1 ≤ m) (hp : CellParams L p (20 * m)) (h2l : 2 * (20 * m) ≤ L)
    (P : PartDraw .d2 L p (20 * m)) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) :
    ∑ e ∈ bonds .d2 L Finset.univ, χ e.1 ^ 2 * Crude55.windowSinglet m e.1 e.2 f *
        (if BoxFree (4 * m) p (20 * m) e.2 P then (1 : ℝ) else 0) ≤
      1600 * aloneSing P χ f + 729 * crowdedWt P χ f := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let S : Region .d2 L → Sites .d2 L × Sites .d2 L → ℝ := fun D e =>
    ∑ z ∈ D, singletIn e.2 z (fun η => η e.1 = none ∧ (holes η ∩ D).card = 1) f
  have hS : ∀ D e, 0 ≤ S D e := fun D e => Finset.sum_nonneg fun _ _ => Crude.singletIn_nonneg _ _ _ f
  let T : Region .d2 L → Sites .d2 L × Sites .d2 L → ℝ := fun D e =>
    χ e.1 ^ 2 * (1 / (m : ℝ) ^ 2 * S D e + 81 * twoWt D f e.1)
  have hT : ∀ D e, 0 ≤ T D e := fun D e => by
    have := hS D e; have := twoWt_nonneg D f e.1; dsimp only [T]; positivity
  -- one bond
  have hbond : ∀ e ∈ bonds .d2 L Finset.univ, χ e.1 ^ 2 * Crude55.windowSinglet m e.1 e.2 f *
      (if BoxFree (4 * m) p (20 * m) e.2 P then (1 : ℝ) else 0) ≤
      ∑ J : CellIndex .d2 p, if e ∈ bonds .d2 L (partCell P J) then T (partCell P J) e else 0 := by
    intro e he
    have hnn : ∀ J ∈ (Finset.univ : Finset (CellIndex .d2 p)),
        0 ≤ if e ∈ bonds .d2 L (partCell P J) then T (partCell P J) e else 0 := fun J _ => by
      split_ifs
      · exact hT _ _
      · exact le_rfl
    split_ifs with hB
    · obtain ⟨J, hJ⟩ := exists_cell_of_boxFree hp h2l hB
      have hadj : (torusGraph Dim.d2.toNat L).Adj e.1 e.2 := (Finset.mem_filter.mp he).2
      have hself : torusMaxDist e.2 e.2 ≤ 4 * m := by simp [torusMaxDist]
      have h2 : e.2 ∈ partCell P J := hJ _ hself
      have h1 : e.1 ∈ partCell P J := hJ _ ((dist_adj_le_one hadj).trans (by omega))
      have heJ : e ∈ bonds .d2 L (partCell P J) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hadj⟩
      refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_univ J))
      rw [ite_eq_left heJ, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      unfold Crude55.windowSinglet
      have hsub : thicken .d2 (4 * (m : ℝ)) {e.2} ⊆ partCell P J := by
        intro z hz
        obtain ⟨_, w, hw, hd⟩ := Finset.mem_filter.mp hz
        rw [Finset.mem_singleton.mp hw] at hd
        exact hJ z (by exact_mod_cast hd)
      have hsum : ∑ z ∈ thicken .d2 (4 * (m : ℝ)) {e.2},
          singletIn e.2 z (fun η => η e.1 = none) f ≤
          S (partCell P J) e + 81 * (m : ℝ) ^ 2 * twoWt (partCell P J) f e.1 := by
        refine (Finset.sum_le_sum fun z _ => singlet_split h1 z f).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right (card_window_le hm _) (twoWt_nonneg _ _ _))
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Crude.singletIn_nonneg _ _ _ f
      refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_)
      field_simp
    · rw [mul_zero]; exact Finset.sum_nonneg hnn
  refine (Finset.sum_le_sum hbond).trans ?_
  rw [Finset.sum_comm]
  unfold aloneSing crowdedWt
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun J _ => ?_
  -- one cell
  have hfilt : ∑ e ∈ bonds .d2 L Finset.univ,
      (if e ∈ bonds .d2 L (partCell P J) then T (partCell P J) e else 0) =
      ∑ e ∈ bonds .d2 L (partCell P J), T (partCell P J) e := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    tauto
  rw [hfilt]
  have hsplit : ∑ e ∈ bonds .d2 L (partCell P J), T (partCell P J) e =
      ∑ e ∈ bonds .d2 L (partCell P J), χ e.1 ^ 2 * (1 / (m : ℝ) ^ 2 * S (partCell P J) e) +
      ∑ e ∈ bonds .d2 L (partCell P J), 81 * (χ e.1 ^ 2 * twoWt (partCell P J) f e.1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by dsimp only [T]; ring
  rw [hsplit]
  refine add_le_add ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have he1 : e.1 ∈ partCell P J := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    have hc0 : (0 : ℝ) < ((partCell P J).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, he1⟩)
    have hc : ((partCell P J).card : ℝ) ≤ 1600 * (m : ℝ) ^ 2 := by
      have h : ((partCell P J).card : ℝ) ≤ (((2 * (20 * m)) ^ 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (partCell_card_le hp h2l P J)
      push_cast at h
      linarith [show (2 * (20 * (m : ℝ))) ^ 2 = 1600 * (m : ℝ) ^ 2 by ring]
    have hinv : 1 / (m : ℝ) ^ 2 ≤ 1600 * (1 / ((partCell P J).card : ℝ)) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hc0]
      linarith
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv (hS (partCell P J) e))
      (sq_nonneg (χ e.1))
    refine hmul.trans (le_of_eq ?_)
    dsimp only [S]
    ring
  · rw [← Finset.mul_sum]
    have h := sum_bonds_fst_le (partCell P J) (fun x => χ x ^ 2 * twoWt (partCell P J) f x)
      fun x => mul_nonneg (sq_nonneg _) (twoWt_nonneg _ _ _)
    have h' := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 81)
    refine h'.trans (le_of_eq ?_)
    unfold twoWt
    ring

end SquareTJ.CrudeSinglet
