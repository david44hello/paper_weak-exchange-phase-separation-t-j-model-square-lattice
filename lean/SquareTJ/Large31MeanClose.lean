-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31MeanSum
public import SquareTJ.CrudeSingletCrowdedMain
public import SquareTJ.CrudeSingletFinalProb
import Mathlib

/-!
# Close holes with a cut-off, and the bad places (`SquareTJ.Large31MeanClose`)

`closeBound` proves `CloseBound`. A random partition into cells of side `40 l` leaves the box of radius `8 l` around the
hole uncut with a probability of at least `2 / 5`. Then the other hole is in the same cell, and `(3.2)` for these cells
(`CrudeSinglet.crowded`) gives the claim. `badWallBound` is the part of `(3.3)` that holds for every partition. The
condition on the flipped sites near a wall is missing, see `Large31MeanDefs`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31.Mean

open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.CrudeSinglet
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

variable {L : ℕ} [NeZero L]

/-- The energy of the crowded cells is a part of the kinetic energy. -/
lemma partCrowdedKinetic_le {p l : ℕ} [NeZero p] (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l)
    (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) : partCrowdedKinetic p l P χ f ≤ kinWt χ f := by
  classical
  rw [partCrowdedKinetic_eq]
  have h1 : ∀ J : CellIndex .d2 p, ∀ e ∈ bonds .d2 L (partCell P J),
      crowdedBond (partCell P J) χ f e.1 e.2 ≤ Absorb.weightedOrdCost (stdSign _) χ e.1 e.2 f := by
    intro J e _
    unfold crowdedBond Absorb.weightedOrdCost
    refine Finset.sum_le_sum fun η _ => ?_
    by_cases h : η e.1 = none
    · by_cases h2 : 2 ≤ (holes η ∩ partCell P J).card
      · simp only [h, h2, and_self, ite_true, le_refl]
      · simp only [h, h2, false_and, ite_false, ite_true]
        split_ifs <;> positivity
    · simp [h]
  refine (Finset.sum_le_sum fun J _ => Finset.sum_le_sum (h1 J)).trans ?_
  unfold kinWt
  rw [← Finset.sum_biUnion]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (fun e he => by
      obtain ⟨J, _, hJ⟩ := Finset.mem_biUnion.mp he
      obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hJ
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h3⟩)
      fun e _ _ => Absorb.weightedOrdCost_nonneg _ _ _ _ _
  · intro J _ J' _ hne
    refine Finset.disjoint_left.mpr fun e he he' => hne ?_
    have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    have h3 := (Finset.mem_product.mp (Finset.mem_filter.mp he').1).1
    rw [(partCellOf_eq_iff hp h2l P _ J).mpr h2 |>.symm, (partCellOf_eq_iff hp h2l P _ J').mpr h3 |>.symm]

open Classical in
/-- On the event that the box around `x` is not cut, a close hole makes the cell of `x` crowded. -/
lemma close_le_crowded {p m b : ℕ} [NeZero p] (hb : b ≤ 4 * m) (hp : CellParams L p (20 * m)) (h2l : 2 * (20 * m) ≤ L)
    (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (P : PartDraw .d2 L p (20 * m)) :
    ∑ x, χ x ^ 2 * ((if BoxFree (4 * m) p (20 * m) x P then (1 : ℝ) else 0) * Crude.closeHoleWt .d2 b x f) ≤
      crowdedWt P χ f := by
  classical
  unfold crowdedWt
  have hun : ∀ x : Sites .d2 L, x ∈ partCell P (partCellOf P x) := fun x => mem_partCell_partCellOf hp h2l P x
  have h1 : ∀ x : Sites .d2 L,
      χ x ^ 2 * ((if BoxFree (4 * m) p (20 * m) x P then (1 : ℝ) else 0) * Crude.closeHoleWt .d2 b x f) ≤
      χ x ^ 2 * ∑ η, if η x = none ∧ 2 ≤ (holes η ∩ partCell P (partCellOf P x)).card then ‖f η‖ ^ 2 else 0 := by
    intro x
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    split_ifs with hfree
    · rw [one_mul]
      obtain ⟨J, hJ⟩ := exists_cell_of_boxFree hp h2l hfree
      have hx : partCellOf P x = J := (partCellOf_eq_iff hp h2l P x J).mpr
        (hJ x (by rw [torusMaxDist_self]; omega))
      unfold Crude.closeHoleWt
      refine Finset.sum_le_sum fun η _ => ?_
      split_ifs with h2 h3 h3
      · exact le_rfl
      · obtain ⟨h4, z, hz, hzx, hd⟩ := h2
        refine absurd ⟨h4, ?_⟩ h3
        have hz' : z ∈ partCell P J := hJ z (by rw [torusMaxDist_comm_cell]; exact hd.trans hb)
        have hxm : x ∈ holes η := Exclusion.mem_holes.mpr h4
        rw [hx]
        have hsub : ({x, z} : Finset (Sites .d2 L)) ⊆ holes η ∩ partCell P J := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact Finset.mem_inter.mpr ⟨hxm, hJ u (by rw [torusMaxDist_self]; omega)⟩
          · rw [Finset.mem_singleton.mp hu]; exact Finset.mem_inter.mpr ⟨hz, hz'⟩
        exact (Finset.card_pair hzx.symm).symm.le.trans (Finset.card_le_card hsub)
      · positivity
      · exact le_rfl
    · rw [zero_mul]
      exact Finset.sum_nonneg fun η _ => by split_ifs <;> positivity
  refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := partCellOf P)
    fun x _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hfib : (Finset.univ.filter fun x : Sites .d2 L => partCellOf P x = J) = partCell P J := by
    ext x
    rw [Finset.mem_filter]
    exact ⟨fun h => (partCellOf_eq_iff hp h2l P x J).mp h.2,
      fun h => ⟨Finset.mem_univ _, (partCellOf_eq_iff hp h2l P x J).mpr h⟩⟩
  rw [hfib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [(partCellOf_eq_iff hp h2l P x J).mpr hx]

/-- **Two close holes with a Lipschitz cut-off.** -/
theorem closeBound : CloseBound := by
  classical
  obtain ⟨C, hC, hcr⟩ := crowded
  refine ⟨4000 * C, by positivity, ?_⟩
  intro l L _ hl hL χ hχ K hK hlip f
  obtain ⟨p, hp⟩ := exists_cellParams (L := L) (l := 20 * (2 * l)) (by omega) (by omega)
  have : NeZero p := ⟨by have := hp.m_pos; omega⟩
  have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  set M := uniformLaw (PartDraw .d2 L p (20 * (2 * l))) with hM
  have hw : ∀ x, 0 ≤ χ x ^ 2 * Crude.closeHoleWt .d2 (5 * l) x f := fun x =>
    mul_nonneg (sq_nonneg _) (Crude.closeHoleWt_nonneg _ _ _)
  have h1 : 2 / 5 * closeWt (5 * l) χ f ≤ M.mean fun P => crowdedWt P χ f := by
    have h2 : M.mean (fun P => ∑ x, χ x ^ 2 * ((if BoxFree (4 * (2 * l)) p (20 * (2 * l)) x P then (1 : ℝ) else 0) *
        Crude.closeHoleWt .d2 (5 * l) x f)) ≤ M.mean fun P => crowdedWt P χ f :=
      M.mean_le fun P _ => close_le_crowded (m := 2 * l) (b := 5 * l) (by omega) hp (by omega) χ f P
    refine le_trans ?_ h2
    unfold closeWt Law.mean
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    have h3 := prob_box_same_ge (L := L) (m := 2 * l) (by omega) hp x
    have h4 := mul_le_mul_of_nonneg_right h3 (hw x)
    refine h4.trans (le_of_eq ?_)
    unfold Law.mean
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun P _ => by ring
  set Occ := occupation .d2 (thicken .d2 (200 * (l : ℝ)) (Finset.univ.filter fun x => χ x ≠ 0)) f with hOcc
  have hB : ∀ P : PartDraw .d2 L p (20 * (2 * l)), crowdedWt P χ f ≤ C * ((20 * (2 * l) : ℕ) : ℝ) ^ 2 * (kinWt χ f + K ^ 2 * Occ) := by
    intro P
    refine (hcr p (20 * (2 * l)) L (by omega) hp (by omega) χ hχ K hK hlip f P).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add (partCrowdedKinetic_le hp (by omega) P χ f) ?_) (by positivity)
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (sq_nonneg K)
    rw [hOcc]
    congr 2
    push_cast; ring
  have h5 : (M.mean fun P => crowdedWt P χ f) ≤ C * ((20 * (2 * l) : ℕ) : ℝ) ^ 2 * (kinWt χ f + K ^ 2 * Occ) :=
    (M.mean_le fun P _ => hB P).trans (le_of_eq (M.mean_const _))
  have h6 := h1.trans h5
  push_cast at h6
  have h7 : C * (20 * (2 * (l : ℝ))) ^ 2 * (kinWt χ f + K ^ 2 * Occ) =
      1600 * (C * (l : ℝ) ^ 2 * (kinWt χ f + K ^ 2 * Occ)) := by ring
  rw [h7] at h6
  linarith

/-- The part of `(3.3)` that holds for every partition. See `Large31MeanDefs` for the differences to the print. -/
theorem badWallBound : BadWallBound := by
  obtain ⟨C₁, hC₁, h₁⟩ := badWallCore
  obtain ⟨C₂, hC₂, h₂⟩ := closeBound
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro l L _ hl hL ι _ _ cell hc t κ ht hκ hκ1 χ hχ K hK hlip f
  have h3 := h₁ l L hl hL ι cell hc t κ ht hκ hκ1 χ hχ f
  have h4 := h₂ l L (by omega) hL χ hχ K hK hlip f
  set Occ := occupation .d2 (thicken .d2 (200 * (l : ℝ)) (Finset.univ.filter fun x => χ x ≠ 0)) f with hOcc
  have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hk := kinWt_nonneg χ f
  have hocc : 0 ≤ occWt χ f := Finset.sum_nonneg fun x _ =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have hOcc0 : 0 ≤ Occ := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have h5 : (l : ℝ) ^ 2 * kinWt χ f ≤ (l : ℝ) ^ 2 / κ ^ 4 * kinWt χ f := by
    refine mul_le_mul_of_nonneg_right ?_ hk
    rw [le_div_iff₀ (by positivity)]
    have : κ ^ 4 ≤ 1 := pow_le_one₀ hκ.le hκ1
    nlinarith [sq_nonneg (l : ℝ)]
  set a := (l : ℝ) ^ 4 / t * kinWt χ f with ha
  set b := (l : ℝ) ^ 2 / κ ^ 4 * kinWt χ f with hb
  set u := occWt χ f / (κ ^ 4 * (l : ℝ) ^ 4) with hu
  set v := K ^ 2 * (l : ℝ) ^ 2 * Occ with hv
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  have h6 : closeWt (5 * l) χ f ≤ C₂ * (b + v) := by
    refine h4.trans ?_
    have h7 : C₂ * (l : ℝ) ^ 2 * (kinWt χ f + K ^ 2 * Occ) = C₂ * ((l : ℝ) ^ 2 * kinWt χ f + v) := by rw [hv]; ring
    rw [h7]
    exact mul_le_mul_of_nonneg_left (by linarith) hC₂.le
  have h8 : ((l : ℝ) ^ 4 / t + (l : ℝ) ^ 2 / κ ^ 4) * kinWt χ f = a + b := by rw [ha, hb]; ring
  rw [h8] at h3 ⊢
  have h9 : 0 ≤ C₁ * v := by positivity
  have h10 : 0 ≤ C₂ * a := by positivity
  have h11 : 0 ≤ C₂ * u := by positivity
  nlinarith

end SquareTJ.Large31.Mean
