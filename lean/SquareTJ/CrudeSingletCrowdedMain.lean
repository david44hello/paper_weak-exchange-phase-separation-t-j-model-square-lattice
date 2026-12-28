-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletCrowded
import Mathlib

/-!
# Crowded cells, equation (3.2), part 2 (`SquareTJ.CrudeSinglet.crowded`)

* `lipschitz_cell`: the oscillation of `χ` on a cell is at most `8 l K`.
* `crowded_cell`: equation (3.2) for one cell.
* `crowded`: the statement `Crowded`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators Classical

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
lemma lipschitz_step {χ : Sites .d2 L → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ K) (i : Fin Dim.d2.toNat)
    (x : Sites .d2 L) (n : ℕ) :
    |χ (x + Pi.single i (n : ZMod L)) - χ x| ≤ n * K := by
  induction n with
  | zero => simp
  | succ n ih =>
    set z : Sites .d2 L := x + Pi.single i (n : ZMod L) with hz
    have h1 : x + Pi.single i ((n + 1 : ℕ) : ZMod L) = z + Pi.single i 1 := by
      rw [hz, add_assoc, ← Pi.single_add]
      push_cast
      rfl
    have h2 : |χ (z + Pi.single i 1) - χ z| ≤ K := by
      by_cases h : z = z + Pi.single i 1
      · rw [← h]; simpa using hK
      · rw [abs_sub_comm]
        exact hlip z (z + Pi.single i 1) ⟨h, i, Or.inl rfl⟩
    rw [h1]
    have h3 := abs_sub_le (χ (z + Pi.single i 1)) (χ z) (χ x)
    push_cast
    linarith

/-- The oscillation of `χ` on a cell. -/
theorem lipschitz_cell {p l : ℕ} (hp : CellParams L p l) {χ : Sites .d2 L → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hlip : ∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ K)
    (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) {x y : Sites .d2 L}
    (hx : x ∈ partCell P J) (hy : y ∈ partCell P J) : |χ x - χ y| ≤ 8 * l * K := by
  have key : ∀ z ∈ partCell P J, |χ z - χ (partCorner P J)| ≤ 4 * l * K := by
    intro z hz
    have hz' := (mem_partCell_iff P J z).mp hz
    set c := partCorner P J with hc
    let i0 : Fin Dim.d2.toNat := ⟨0, by decide⟩
    let i1 : Fin Dim.d2.toNat := ⟨1, by decide⟩
    have hne : i1 ≠ i0 := by decide
    have hval : ∀ i, (z i - c i).val ≤ 2 * l := fun i =>
      (mem_torIco.mp (hz' i)).le.trans (cellLen_bounds hp (P i).1 (J i)).2
    have hzc : z = (c + Pi.single i0 (((z i0 - c i0).val : ℕ) : ZMod L)) +
        Pi.single i1 (((z i1 - c i1).val : ℕ) : ZMod L) := by
      funext i
      have hi : i = i0 ∨ i = i1 := by
        have : ∀ i : Fin Dim.d2.toNat, i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := by decide
        exact this i
      rcases hi with rfl | rfl
      · simp [Pi.single_eq_of_ne hne.symm]
      · simp [Pi.single_eq_of_ne hne]
    have h1 := lipschitz_step hK hlip i0 c (z i0 - c i0).val
    have h2 := lipschitz_step hK hlip i1 (c + Pi.single i0 (((z i0 - c i0).val : ℕ) : ZMod L))
      (z i1 - c i1).val
    rw [← hzc] at h2
    have h3 := abs_sub_le (χ z) (χ (c + Pi.single i0 (((z i0 - c i0).val : ℕ) : ZMod L))) (χ c)
    have h4 : (((z i0 - c i0).val : ℕ) : ℝ) * K ≤ (2 * l) * K :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hval i0) hK
    have h5 : (((z i1 - c i1).val : ℕ) : ℝ) * K ≤ (2 * l) * K :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hval i1) hK
    linarith
  have h1 := key x hx
  have h2 := key y hy
  rw [abs_sub_comm] at h2
  have h3 := abs_sub_le (χ x) (χ (partCorner P J)) (χ y)
  linarith

/-- The distance of two sites of a cell. -/
lemma torusMaxDist_cell {p l : ℕ} (hp : CellParams L p l) (P : PartDraw .d2 L p l)
    (J : CellIndex .d2 p) {x y : Sites .d2 L}
    (hx : x ∈ partCell P J) (hy : y ∈ partCell P J) : torusMaxDist x y ≤ 2 * l := by
  have hx' := (mem_partCell_iff P J x).mp hx
  have hy' := (mem_partCell_iff P J y).mp hy
  unfold torusMaxDist
  refine Finset.sup_le fun i _ => ?_
  set a := endPt L p l (P i) (J i) with ha
  have h1 : (x i - a).val < 2 * l :=
    (mem_torIco.mp (hx' i)).trans_le (cellLen_bounds hp (P i).1 (J i)).2
  have h2 : (y i - a).val < 2 * l :=
    (mem_torIco.mp (hy' i)).trans_le (cellLen_bounds hp (P i).1 (J i)).2
  have h3 := ZMod.val_lt (x i - a)
  have h4 := ZMod.val_lt (y i - a)
  have h5 : x i - y i = ((x i - a).val : ZMod L) - ((y i - a).val : ZMod L) := by
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  by_cases h : (y i - a).val ≤ (x i - a).val
  · rw [h5, ← Nat.cast_sub h, ZMod.val_natCast_of_lt (by omega)]
    exact (min_le_left _ _).trans (by omega)
  · have h6 : x i - y i = ((L - ((y i - a).val - (x i - a).val) : ℕ) : ZMod L) := by
      rw [h5, Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self]
      ring
    rw [h6, ZMod.val_natCast_of_lt (by omega)]
    exact (min_le_right _ _).trans (by omega)

/-- The weight of the crowded configurations of one cell. -/
def crowdedCellWt (D : Region .d2 L) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) : ℝ :=
  ∑ x ∈ D, χ x ^ 2 * ∑ η, if η x = none ∧ 2 ≤ (holes η ∩ D).card then ‖f η‖ ^ 2 else 0

lemma sum_crowded_sites (D : Region .d2 L) (f : Wave .d2 L) :
    ∑ x ∈ D, ∑ η, (if η x = none ∧ 2 ≤ (holes η ∩ D).card then ‖f η‖ ^ 2 else 0) =
      ∑ η, (if 2 ≤ (holes η ∩ D).card then ((holes η ∩ D).card : ℝ) else 0) *
        ‖crowdedWave D f η‖ ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases h : 2 ≤ (holes η ∩ D).card
  · simp only [h, and_true, crowdedWave, ite_true]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    congr 1
    ext x
    simp [holes, and_comm]
  · simp [h, crowdedWave]

/-- **Equation (3.2)** for one cell. -/
theorem crowded_cell {p l : ℕ} (hl : 1 ≤ l) (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    {χ : Sites .d2 L → ℝ} (hχ : ∀ x, 0 ≤ χ x) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ K) (f : Wave .d2 L)
    (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) :
    crowdedCellWt (partCell P J) χ f ≤
      (512 * Exclusion.walkConst 2 2 + 256) * (l : ℝ) ^ 2 *
        ((∑ e ∈ bonds .d2 L (partCell P J), crowdedBond (partCell P J) χ f e.1 e.2) +
          K ^ 2 * ∑ x ∈ partCell P J, Exclusion.siteWt f x) := by
  set D := partCell P J with hD
  have hW : 0 < Exclusion.walkConst 2 2 := Exclusion.walkConst_pos _ _
  have hB0 : 0 ≤ ∑ e ∈ bonds .d2 L D, crowdedBond D χ f e.1 e.2 :=
    Finset.sum_nonneg fun e _ => crowdedBond_nonneg D χ f e.1 e.2
  have hS0 : 0 ≤ ∑ x ∈ D, Exclusion.siteWt f x := Finset.sum_nonneg fun x _ => siteWt_nonneg f x
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hDne : D.Nonempty := by
    rw [← Finset.card_pos]
    have h1 := partCell_card_pos hl hp P J
    exact h1
  obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image D χ hDne
  set M := χ x₀ with hM
  have hM0 : 0 ≤ M := hχ x₀
  have hin : ∀ x, 0 ≤ ∑ η, (if η x = none ∧ 2 ≤ (holes η ∩ D).card then ‖f η‖ ^ 2 else 0) :=
    fun x => Finset.sum_nonneg fun η _ => by split_ifs <;> positivity
  have hstart : crowdedCellWt D χ f ≤ M ^ 2 *
      ∑ x ∈ D, ∑ η, (if η x = none ∧ 2 ≤ (holes η ∩ D).card then ‖f η‖ ^ 2 else 0) := by
    unfold crowdedCellWt
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hχ x) (hmax x hx) 2) (hin x)
  by_cases hcase : 16 * l * K ≤ M
  · have hhalf : ∀ x ∈ D, M / 2 ≤ χ x := by
      intro x hx
      have h1 := (abs_le.mp (lipschitz_cell hp hK hlip P J hx₀ hx)).2
      linarith
    have hgap := sum_crowded_le_kinetic hl hp h2l P J (crowdedWave D f)
    rw [← hD, ← sum_crowded_sites] at hgap
    have hkin : M ^ 2 * kinetic .d2 D (crowdedWave D f) ≤
        8 * (∑ e ∈ bonds .d2 L D, crowdedBond D χ f e.1 e.2) +
          16 * K ^ 2 * ∑ x ∈ D, Exclusion.siteWt f x := by
      have h1 : M ^ 2 * kinetic .d2 D (crowdedWave D f) ≤ ∑ e ∈ bonds .d2 L D,
          (8 * crowdedBond D χ f e.1 e.2 + 4 * K ^ 2 * Exclusion.siteWt f e.2) := by
        unfold kinetic
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
        obtain ⟨h3, h4⟩ := Finset.mem_product.mp h1
        exact ordCost_crowdedWave_le D χ f h3 h4 hM0 (hhalf _ h3) (hlip _ _ h2)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
      have h2 := mul_le_mul_of_nonneg_left
        (sum_bonds_snd_le D (fun x => Exclusion.siteWt f x) fun x => siteWt_nonneg f x)
        (by positivity : (0 : ℝ) ≤ 4 * K ^ 2)
      linarith
    have h1 := mul_le_mul_of_nonneg_left hgap (sq_nonneg M)
    have h2 := mul_le_mul_of_nonneg_left hkin
      (by positivity : (0 : ℝ) ≤ 32 * Exclusion.walkConst 2 2 * (l : ℝ) ^ 2)
    refine hstart.trans (h1.trans ?_)
    have h3 : 0 ≤ (l : ℝ) ^ 2 * ∑ e ∈ bonds .d2 L D, crowdedBond D χ f e.1 e.2 := by positivity
    have h4 : 0 ≤ (l : ℝ) ^ 2 * (K ^ 2 * ∑ x ∈ D, Exclusion.siteWt f x) := by positivity
    have h5 : 0 ≤ Exclusion.walkConst 2 2 *
        ((l : ℝ) ^ 2 * ∑ e ∈ bonds .d2 L D, crowdedBond D χ f e.1 e.2) := by positivity
    calc M ^ 2 * (32 * Exclusion.walkConst 2 2 * (l : ℝ) ^ 2 * kinetic .d2 D (crowdedWave D f))
        = 32 * Exclusion.walkConst 2 2 * (l : ℝ) ^ 2 *
            (M ^ 2 * kinetic .d2 D (crowdedWave D f)) := by ring
      _ ≤ _ := h2
      _ ≤ _ := by nlinarith
  · have hML : M ^ 2 ≤ 256 * (l : ℝ) ^ 2 * K ^ 2 := by
      have := pow_le_pow_left₀ hM0 (not_le.mp hcase).le 2
      nlinarith
    have hocc : ∑ x ∈ D, ∑ η, (if η x = none ∧ 2 ≤ (holes η ∩ D).card then ‖f η‖ ^ 2 else 0) ≤
        ∑ x ∈ D, Exclusion.siteWt f x := by
      refine Finset.sum_le_sum fun x _ => ?_
      unfold Exclusion.siteWt
      refine Finset.sum_le_sum fun η _ => ?_
      by_cases h1 : η x = none
      · by_cases h2 : 2 ≤ (holes η ∩ D).card
        · simp [h1, h2]
        · simp only [h1, h2, and_false, ite_false, ite_true]
          positivity
      · simp [h1]
    have h1 := mul_le_mul hML hocc (Finset.sum_nonneg fun x _ => hin x) (by positivity)
    refine hstart.trans (h1.trans ?_)
    have h3 : 0 ≤ (l : ℝ) ^ 2 * ∑ e ∈ bonds .d2 L D, crowdedBond D χ f e.1 e.2 := by positivity
    have h4 : 0 ≤ (l : ℝ) ^ 2 * (K ^ 2 * ∑ x ∈ D, Exclusion.siteWt f x) := by positivity
    have h5 := mul_nonneg hW.le h3
    have h6 := mul_nonneg hW.le h4
    nlinarith

/-- **Equation (3.2)** (`h:eq:crowded`) for one draw of the partition. -/
theorem crowded : Crowded := by
  have hW : 0 < Exclusion.walkConst 2 2 := Exclusion.walkConst_pos _ _
  refine ⟨512 * Exclusion.walkConst 2 2 + 256, by positivity, ?_⟩
  intro p l L _ _ hl hp hL χ hχ K hK hlip f P
  have hl1 : 1 ≤ l := by omega
  have h2l : 2 * l ≤ L := by omega
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  set T : Region .d2 L := thicken .d2 (5 * (l : ℝ)) (Finset.univ.filter fun x => χ x ≠ 0) with hT
  let w : Sites .d2 L → ℝ := fun x => if x ∈ T then Exclusion.siteWt f x else 0
  have hw : ∀ x, 0 ≤ w x := fun x => by
    dsimp only [w]; split_ifs <;> [exact siteWt_nonneg f x; exact le_rfl]
  have hcell : ∀ J : CellIndex .d2 p, crowdedCellWt (partCell P J) χ f ≤
      (512 * Exclusion.walkConst 2 2 + 256) * (l : ℝ) ^ 2 *
        ((∑ e ∈ bonds .d2 L (partCell P J), crowdedBond (partCell P J) χ f e.1 e.2) +
          K ^ 2 * ∑ x ∈ partCell P J, w x) := by
    intro J
    by_cases h0 : ∀ x ∈ partCell P J, χ x = 0
    · have h1 : crowdedCellWt (partCell P J) χ f = 0 :=
        Finset.sum_eq_zero fun x hx => by rw [h0 x hx]; ring
      rw [h1]
      have h2 : 0 ≤ ∑ e ∈ bonds .d2 L (partCell P J), crowdedBond (partCell P J) χ f e.1 e.2 :=
        Finset.sum_nonneg fun e _ => crowdedBond_nonneg _ χ f e.1 e.2
      have h3 : 0 ≤ ∑ x ∈ partCell P J, w x := Finset.sum_nonneg fun x _ => hw x
      positivity
    · push Not at h0
      obtain ⟨y, hy, hχy⟩ := h0
      have h1 : ∑ x ∈ partCell P J, w x = ∑ x ∈ partCell P J, Exclusion.siteWt f x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have h2 : x ∈ T := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, y,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχy⟩, ?_⟩
          have h3 : ((torusMaxDist x y : ℕ) : ℝ) ≤ ((2 * l : ℕ) : ℝ) :=
            Nat.cast_le.mpr (torusMaxDist_cell hp P J hx hy)
          push_cast at h3
          linarith
        simp only [w, h2, ite_true]
      rw [h1]
      exact crowded_cell hl1 hp h2l (fun x => (hχ x).1) hK hlip f P J
  have hsum : ∑ J : CellIndex .d2 p, ∑ x ∈ partCell P J, w x ≤ occupation .d2 T f := by
    rw [← Finset.sum_biUnion (partCell_pairwiseDisjoint hp h2l P), occupation_eq_sum_siteWt]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun x _ _ => hw x).trans (le_of_eq ?_)
    simp only [w]
    rw [← Finset.sum_filter]
    congr 1
    ext x; simp
  have h1 : crowdedWt P χ f = ∑ J : CellIndex .d2 p, crowdedCellWt (partCell P J) χ f := rfl
  rw [h1, partCrowdedKinetic_eq]
  refine (Finset.sum_le_sum fun J _ => hcell J).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hsum (sq_nonneg K)
  linarith

end SquareTJ.CrudeSinglet
