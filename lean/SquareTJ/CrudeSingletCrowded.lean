-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletDefs
public import WeakExchange.EdgeRemovals
public import WeakExchange.EdgeRemovalsState
import Mathlib

/-!
# Crowded cells, equation (3.2), part 1 (`SquareTJ.CrudeSinglet`)

* `sum_crowded_le_kinetic`: a cell with at least two holes costs kinetic energy inside of the cell
  ([G, Lemma 2.1], for one cell of the partition).
* `ordCost_crowdedWave_le`: the cost of one bond without weight is bounded by the cost with the
  weight `χ`, if `χ ≥ M / 2` at the two sites.
* `sum_bonds_snd_le`: every site has at most four neighbours.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators Classical

variable {L : ℕ} [NeZero L]

/-- The part of the state with at least two holes in `D`. -/
def crowdedWave (D : Region .d2 L) (f : Wave .d2 L) : Wave .d2 L :=
  fun η => if 2 ≤ (holes η ∩ D).card then f η else 0

/-- A swap of two sites of `D` keeps the number of holes in `D`. -/
lemma card_holes_swapAt_inter (D : Region .d2 L) {x y : Sites .d2 L} (hx : x ∈ D) (hy : y ∈ D)
    (η : TJConf (Sites .d2 L)) :
    (holes (swapAt x y η) ∩ D).card = (holes η ∩ D).card := by
  have hD : ∀ z, Equiv.swap x y z ∈ D ↔ z ∈ D := by
    intro z
    by_cases h1 : z = x
    · subst h1; simp [hx, hy]
    · by_cases h2 : z = y
      · subst h2; simp [hx, hy]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine Finset.card_bij (fun z _ => Equiv.swap x y z) ?_ ?_ ?_
  · intro z hz
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
    refine Finset.mem_inter.mpr ⟨?_, (hD z).mpr h2⟩
    have h3 := Exclusion.mem_holes.mp h1
    exact Exclusion.mem_holes.mpr h3
  · intro z₁ _ z₂ _ h
    exact (Equiv.swap x y).injective h
  · intro z hz
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
    refine ⟨Equiv.swap x y z, Finset.mem_inter.mpr ⟨?_, (hD z).mpr h2⟩, Equiv.swap_apply_self x y z⟩
    refine Exclusion.mem_holes.mpr ?_
    change η (Equiv.swap x y (Equiv.swap x y z)) = none
    rw [Equiv.swap_apply_self]
    exact Exclusion.mem_holes.mp h1

section Gap

variable {p l : ℕ}

/-- The cell as a box of `WeakExchange.TorBox`. -/
def cellBox (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) :
    WeakExchange.TorBox Dim.d2.toNat L where
  corner := partCorner P J
  side := fun i => cellLen L p l (P i).1 (J i)

lemma cellBox_sites (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l)
    (J : CellIndex .d2 p) : (cellBox P J).sites = partCell P J := by
  rw [WeakExchange.TorBox.sites_eq_filter_val_lt (cellBox P J)
    (fun j => (cellLen_bounds hp (P j).1 (J j)).2.trans h2l)]
  ext x
  rw [mem_partCell_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, coordCell, mem_torIco]
  rfl

lemma partCell_card_pos (hl : 1 ≤ l) (hp : CellParams L p l)
    (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) : 0 < (partCell P J).card := by
  refine Finset.card_pos.mpr ⟨partCorner P J, (mem_partCell_iff P J _).mpr fun i => ?_⟩
  exact self_mem_torIco _ (hl.trans (cellLen_bounds hp (P i).1 (J i)).1)

/-- **[G, Lemma 2.1]** for one cell and the bonds inside of the cell. -/
theorem sum_crowded_le_kinetic (hl : 1 ≤ l) (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) (g : Wave .d2 L) :
    ∑ η, (if 2 ≤ (holes η ∩ partCell P J).card then
        ((holes η ∩ partCell P J).card : ℝ) else 0) * ‖g η‖ ^ 2 ≤
      32 * Exclusion.walkConst 2 2 * (l : ℝ) ^ 2 * kinetic .d2 (partCell P J) g := by
  have hb := fun j => cellLen_bounds hp (P j).1 (J j)
  have hBL : ∀ j, (cellBox P J).side j ≤ L := fun j => (hb j).2.trans h2l
  have hexcl := Exclusion.box_exclusion_const (d := Dim.d2.toNat) (κ := 2) (by decide)
    (stdSign (Sites .d2 L)) (cellBox P J).corner (cellBox P J).side (2 * l) g
    (fun j => ⟨hl.trans (hb j).1, hBL j, (hb j).2⟩)
    (fun i j => (hb i).2.trans (Nat.mul_le_mul_left 2 (hb j).1))
  have hkin := kinBox_le_two_dim_mul_kinetic .d2 (cellBox P J) hBL g
  have hW : 0 < Exclusion.walkConst Dim.d2.toNat 2 := Exclusion.walkConst_pos _ _
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hbox : ∀ η, boxHoles (cellBox P J).corner (cellBox P J).side η =
      (holes η ∩ partCell P J).card := by
    intro η
    rw [Exclusion.boxHoles_eq _ hBL η, ← cellBox_sites hp h2l P J]
    unfold WeakExchange.TorBox.sites
    congr!
  rw [cellBox_sites hp h2l P J] at hkin
  simp only [hbox] at hexcl
  have hd : ((Dim.d2.toNat : ℕ) : ℝ) = 2 := by norm_num [Dim.toNat]
  rw [hd] at hkin
  have h1 := hexcl.trans hkin
  have hpos : (0 : ℝ) < 2 * Exclusion.walkConst Dim.d2.toNat 2 * ((2 * l : ℕ) : ℝ) ^ 2 := by
    push_cast; positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
  have h3 : 2 * Exclusion.walkConst Dim.d2.toNat 2 * ((2 * l : ℕ) : ℝ) ^ 2 *
      ((2 * Exclusion.walkConst Dim.d2.toNat 2)⁻¹ / ((2 * l : ℕ) : ℝ) ^ 2) = 1 := by
    push_cast
    field_simp
  rw [← mul_assoc, h3, one_mul] at h2
  refine h2.trans (le_of_eq ?_)
  push_cast
  change _ = 32 * Exclusion.walkConst Dim.d2.toNat 2 * (l : ℝ) ^ 2 * _
  ring

end Gap

/-- One summand of `partCrowdedKinetic`. -/
def crowdedBond (D : Region .d2 L) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (x y : Sites .d2 L) : ℝ :=
  ∑ η : TJConf (Sites .d2 L),
    if 2 ≤ (holes η ∩ D).card ∧ η x = none then
      (if η y = none then χ x ^ 2 * ‖f η‖ ^ 2
       else (1 / 2 : ℝ) *
         ‖χ y • f (swapAt x y η) - (χ x * holeSign (stdSign (Sites .d2 L)) x y η) • f η‖ ^ 2)
    else 0

lemma crowdedBond_nonneg (D : Region .d2 L) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (x y : Sites .d2 L) : 0 ≤ crowdedBond D χ f x y := by
  unfold crowdedBond
  refine Finset.sum_nonneg fun η _ => ?_
  split_ifs <;> positivity

lemma partCrowdedKinetic_eq {p l : ℕ} (P : PartDraw .d2 L p l) (χ : Sites .d2 L → ℝ)
    (f : Wave .d2 L) :
    partCrowdedKinetic p l P χ f = ∑ J : CellIndex .d2 p, ∑ e ∈ bonds .d2 L (partCell P J),
      crowdedBond (partCell P J) χ f e.1 e.2 := by
  unfold partCrowdedKinetic crowdedBond
  congr!

/-- The inequality for one configuration. -/
lemma weight_compare (M K a b u v : ℝ) (hM : 0 ≤ M) (ha : M / 2 ≤ a) (hab : |a - b| ≤ K) :
    M ^ 2 * (u - v) ^ 2 ≤ 8 * (b * u - a * v) ^ 2 + 8 * K ^ 2 * u ^ 2 := by
  have h1 : M ^ 2 ≤ 4 * a ^ 2 := by nlinarith
  have h2 : (a - b) ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs (a - b)]
    exact pow_le_pow_left₀ (abs_nonneg _) hab 2
  have h3 : a ^ 2 * (u - v) ^ 2 ≤ 2 * (b * u - a * v) ^ 2 + 2 * ((a - b) ^ 2 * u ^ 2) := by
    nlinarith [sq_nonneg ((b * u - a * v) - (a - b) * u)]
  have h4 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (u - v))
  have h5 := mul_le_mul_of_nonneg_right h2 (sq_nonneg u)
  nlinarith

/-- One bond of a cell on which `χ ≥ M / 2`. -/
theorem ordCost_crowdedWave_le (D : Region .d2 L) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    {x y : Sites .d2 L} (hx : x ∈ D) (hy : y ∈ D) {M K : ℝ} (hM : 0 ≤ M) (hMx : M / 2 ≤ χ x)
    (hK : |χ x - χ y| ≤ K) :
    M ^ 2 * ordCost (stdSign (Sites .d2 L)) x y (crowdedWave D f) ≤
      8 * crowdedBond D χ f x y + 4 * K ^ 2 * Exclusion.siteWt f y := by
  have hswap : Exclusion.siteWt f y =
      ∑ η : TJConf (Sites .d2 L), if η x = none then ‖f (swapAt x y η)‖ ^ 2 else 0 := by
    unfold Exclusion.siteWt
    rw [← (Exclusion.swapEquiv x y).sum_comp]
    refine Finset.sum_congr rfl fun η _ => ?_
    have h1 : (Exclusion.swapEquiv x y η) y = η x := by
      change η (Equiv.swap x y y) = η x
      rw [Equiv.swap_apply_right]
    rw [h1]
    rfl
  rw [hswap]
  unfold ordCost crowdedBond
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun η _ => ?_
  by_cases h1 : η x = none
  · have hc := card_holes_swapAt_inter D hx hy η
    by_cases h2 : 2 ≤ (holes η ∩ D).card
    · have h2' : 2 ≤ (holes (swapAt x y η) ∩ D).card := hc ▸ h2
      by_cases h3 : η y = none
      · simp only [h1, h2, h3, crowdedWave, and_self, ite_true]
        have h4 : M ^ 2 ≤ 4 * χ x ^ 2 := by nlinarith
        have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖f η‖)
        have h6 : 0 ≤ χ x ^ 2 * ‖f η‖ ^ 2 := by positivity
        have h7 : 0 ≤ 4 * K ^ 2 * ‖f (swapAt x y η)‖ ^ 2 := by positivity
        nlinarith
      · simp only [h1, h2, h2', h3, crowdedWave, and_self, ite_true, ite_false]
        have h4 := weight_compare M K (χ x) (χ y) (f (swapAt x y η))
          (holeSign (stdSign (Sites .d2 L)) x y η * f η) hM hMx hK
        simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
        have h5 : χ x * holeSign (stdSign (Sites .d2 L)) x y η * f η =
            χ x * (holeSign (stdSign (Sites .d2 L)) x y η * f η) := by ring
        rw [h5]
        linarith
    · have h2' : ¬ 2 ≤ (holes (swapAt x y η) ∩ D).card := hc ▸ h2
      simp only [h1, h2, h2', crowdedWave, false_and, ite_true, ite_false]
      have h7 : 0 ≤ 4 * K ^ 2 * ‖f (swapAt x y η)‖ ^ 2 := by positivity
      simpa using h7
  · simp [h1]

/-- At most four neighbours. -/
lemma sum_bonds_snd_le (D : Region .d2 L) (w : Sites .d2 L → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ e ∈ bonds .d2 L D, w e.2 ≤ 4 * ∑ y ∈ D, w y := by
  have hdeg : ∀ y : Sites .d2 L,
      (Finset.univ.filter fun x : Sites .d2 L => (torusGraph Dim.d2.toNat L).Adj x y).card ≤ 4 := by
    intro y
    let nbr : Fin Dim.d2.toNat × Bool → Sites .d2 L := fun q =>
      if q.2 then y + Pi.single q.1 1 else y - Pi.single q.1 1
    have hsub : (Finset.univ.filter fun x : Sites .d2 L => (torusGraph Dim.d2.toNat L).Adj x y) ⊆
        (Finset.univ : Finset (Fin Dim.d2.toNat × Bool)).image nbr := by
      intro x hx
      obtain ⟨_, _, j, h | h⟩ := Finset.mem_filter.mp hx
      · refine Finset.mem_image.mpr ⟨(j, false), Finset.mem_univ _, ?_⟩
        simp only [nbr, Bool.false_eq_true, ite_false]
        rw [h, add_sub_cancel_right]
      · refine Finset.mem_image.mpr ⟨(j, true), Finset.mem_univ _, ?_⟩
        simp only [nbr, ite_true]
        exact h.symm
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    exact le_of_eq rfl
  unfold bonds
  rw [Finset.sum_filter, Finset.sum_product_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hw y)
  have h1 : (D.filter fun x => (torusGraph Dim.d2.toNat L).Adj x y).card ≤ 4 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ D))).trans (hdeg y)
  exact_mod_cast h1

end SquareTJ.CrudeSinglet
