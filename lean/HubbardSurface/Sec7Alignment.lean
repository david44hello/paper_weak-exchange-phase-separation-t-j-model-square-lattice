-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Sec7SpinTransfer

/-!
# Alignment of the cells on a good window

Project the vector sum onto the direction at the plateau center. For a
site outside the retained region the magnetic field is zero, so its
squared difference from the reference direction is one.
-/

@[expose] public section
noncomputable section

namespace HubbardSurface.Sec7

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface.Sec1
open HubbardTexture (TorMom)
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ComplexConjugate ENNReal


private lemma unit_dot_bounds (v w : Fin 3 → ℝ) (hv : ∑ j, v j ^ 2 = 1)
    (hw : ∑ j, w j ^ 2 = 1) :
    let t := ∑ j, v j * w j
    (-1 : ℝ) ≤ t ∧ t ≤ 1 ∧ ∑ j, (v j - w j) ^ 2 = 2 * (1 - t) := by
  intro t
  have he : ∑ j, (v j - w j) ^ 2 = 2 * (1 - t) := by
    simp only [t, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum, hv, hw]
    ring
  have ha : 0 ≤ ∑ j, (v j + w j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hv, hw] at ha
  have h0 : 0 ≤ ∑ j, (v j - w j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨?_, by linarith, he⟩
  unfold t
  linarith only [ha]

private lemma tangent_spin (v n : Fin 3 → ℝ) (hn : ∑ j, n j ^ 2 = 1) (m : ℝ) :
    m * (∑ j, v j * n j) - (m / 2) ^ 2 ≤ ∑ j, v j ^ 2 := by
  have hs : 0 ≤ ∑ j, (v j - m / 2 * n j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he (j) : (v j - m / 2 * n j) ^ 2 =
      v j ^ 2 - m * (v j * n j) + (m / 2) ^ 2 * n j ^ 2 := by ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hn] at hs
  linarith

namespace Retained

variable {d : Dim} {L : ℕ} [NeZero L] {R : ℝ} {h : ℕ} (A : Retained d L R h)


def direction (a : A.Label) (x : Site d.toNat L) := A.cellDir a.1 a.2 (A.cellOf a.1 x)

def deviation (k : A.BoxIndex) (x y : Site d.toNat L) :=
  let z := centered (A.center k.1.1 k.2)
  let M := magField (A.Ω k.1.1 k.2) (A.χ k.1 k.2)
  ∑ j, (M (z y) j - M (z x) j) ^ 2

lemma direction_unit (a : A.Label) (x : Site d.toNat L) :
    ∑ j, A.direction a x j ^ 2 = 1 :=
  (A.cell_properties a.1).1 a.2 _

lemma field_at (k : A.BoxIndex) {y : Site d.toNat L} (hy : y ∈ A.Q k.1.1 k.2) :
    magField (A.Ω k.1.1 k.2) (A.χ k.1 k.2) (centered (A.center k.1.1 k.2) y) =
      if y ∈ A.Ωs k.1.1 then A.direction k.1 y else 0 := by
  let c := A.center k.1.1 k.2
  have he : centered c y ∈ A.Ω k.1.1 k.2 ↔ y ∈ A.Ωs k.1.1 := by
    change centered c y ∈ (A.Ωs k.1.1 ∩ A.Q k.1.1 k.2).image (centered c) ↔ _
    simp only [Finset.mem_image, (centered_injective c).eq_iff, exists_eq_right,
      Finset.mem_inter, hy, and_true]
  have hχ : A.χ k.1 k.2 (centered c y) = A.χ_tor k.1.1 k.1.2 y := by
    have ht : (fun j => c j + (centered c y j : ZMod L)) = y := by
      funext j; simp only [centered, torusCoord_coe_zmod, add_sub_cancel]
    exact congrArg (A.χ_tor k.1.1 k.1.2) ht
  have hdir : A.direction k.1 y = blochVec (A.χ_tor k.1.1 k.1.2 y) :=
    (A.cell_properties _).2.1 _ _
  funext j
  by_cases h : y ∈ A.Ωs k.1.1
  · rw [ite_eq_left h, magField, ite_eq_left (he.mpr h), hχ, hdir]
  · rw [ite_eq_right h, magField, ite_eq_right (mt he.mp h)]; rfl

def overlap (a : A.Label) (x : Site d.toNat L) (c : Fin (A.nCell a.1)) :=
  ∑ j, A.cellDir a.1 a.2 c j * A.direction a x j

lemma site_alignment (k : A.BoxIndex) {x y : Site d.toNat L}
    (hx : x ∈ A.plateau k.1.1 k.2) (hy : y ∈ A.Q k.1.1 k.2)
    {c : Fin (A.nCell k.1.1)} (hc : y ∈ A.cell k.1.1 c) :
    (if y ∈ A.B_flip k.1.1 k.1.2 then (1 : ℝ) else 0) +
        3 / 2 * (1 - A.overlap k.1 x c) ≤
      (if y ∈ A.flips k.1 then (1 : ℝ) else 0) + 4 * A.deviation k x y := by
  have hv := (A.cell_properties k.1.1).1 k.1.2 c
  obtain ⟨hl, hu, hsq⟩ := unit_dot_bounds _ _ hv (A.direction_unit k.1 x)
  have hdir : A.direction k.1 y = A.cellDir k.1.1 k.1.2 c := by
    unfold direction
    rw [A.cell_of_mem hc]
  obtain ⟨hxΩ, hxQ, _⟩ := A.plateau_mem hx
  unfold deviation overlap flips
  dsimp only
  simp only [A.field_at k hy, A.field_at k hxQ, hxΩ, ite_true, Finset.mem_inter]
  by_cases h : y ∈ A.Ωs k.1.1
  · simp only [h, ite_true, and_true, hdir]
    linarith only [hsq, hu]
  · simp only [h, ite_false, and_false, Pi.zero_apply, zero_sub, neg_sq, A.direction_unit]
    split_ifs <;> linarith only [hl]

lemma cell_alignment (k : A.BoxIndex) {x : Site d.toNat L}
    (hx : x ∈ A.plateau k.1.1 k.2) (X : Finset (Site d.toNat L))
    (c : Fin (A.nCell k.1.1)) (hne : (A.cell k.1.1 c).Nonempty)
    (hQ : A.cell k.1.1 c ⊆ A.Q k.1.1 k.2) :
    ((A.cell k.1.1 c).card : ℝ) / 2 -
      (∑ y ∈ A.cell k.1.1 c,
        ((if y ∈ X then (1 : ℝ) else 0) + (if y ∈ A.flips k.1 then 1 else 0) +
          4 * A.deviation k x y)) ≤ A.cellSpin k.1 X c * A.overlap k.1 x c := by
  let D := A.cell k.1.1 c
  have hN : 1 ≤ (D.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr hne)
  have hsum := Finset.sum_le_sum (s := D) (fun y hy => A.site_alignment k hx (hQ hy) hy)
  have hB : (∑ y ∈ D, if y ∈ A.B_flip k.1.1 k.1.2 then (1 : ℝ) else 0) =
      ((D ∩ A.B_flip k.1.1 k.1.2).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.sum_add_distrib, hB, Finset.sum_const, nsmul_eq_mul] at hsum
  have he : ((D \ X).card : ℝ) + (∑ y ∈ D, if y ∈ X then (1 : ℝ) else 0) = D.card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_sdiff_add_card_inter D X
  have hup : A.cellSpin k.1 X c ≤ 3 / 2 * (D.card : ℝ) := by
    change ((D \ X).card : ℝ) / 2 - ((D ∩ A.B_flip k.1.1 k.1.2).card : ℝ) + 1 ≤ _
    have hle : ((D \ X).card : ℝ) ≤ D.card := Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
    linarith [Nat.cast_nonneg (α := ℝ) (D ∩ A.B_flip k.1.1 k.1.2).card]
  have ht : A.overlap k.1 x c ≤ 1 :=
    (unit_dot_bounds _ _ ((A.cell_properties k.1.1).1 k.1.2 c) (A.direction_unit k.1 x)).2.1
  have hm := mul_le_mul_of_nonneg_right hup (sub_nonneg.mpr ht)
  have hX : 0 ≤ ∑ y ∈ D, if y ∈ X then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => by split <;> norm_num
  have hj : A.cellSpin k.1 X c =
      ((D \ X).card : ℝ) / 2 - ((D ∩ A.B_flip k.1.1 k.1.2).card : ℝ) + 1 := rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_add_distrib] at hsum
  unfold D at *
  linarith only [hm, hsum, he, hX, hj]

lemma score_linear_lower (k : A.BoxIndex) {x : Site d.toNat L}
    (hx : x ∈ A.plateau k.1.1 k.2) (X W : Finset (Site d.toNat L))
    (hW : W ⊆ A.Q k.1.1 k.2) :
    let D := A.innerSites k.1.1 W
    let loss := ((D ∩ X).card : ℝ) + ((D ∩ A.flips k.1).card : ℝ) +
      4 * ∑ y ∈ D, A.deviation k x y
    W.card * ((D.card : ℝ) / 2 - loss) - ((W.card : ℝ) / 2) ^ 2 ≤ A.score k.1 X W := by
  intro D loss
  let g (y) := (if y ∈ X then (1 : ℝ) else 0) + (if y ∈ A.flips k.1 then 1 else 0) +
    4 * A.deviation k x y
  let I := A.inside k.1.1 W
  let v (j : Fin 3) := ∑ c ∈ I, A.cellSpin k.1 X c * A.cellDir k.1.1 k.1.2 c j
  have ht := tangent_spin v (A.direction k.1 x) (A.direction_unit _ _) W.card
  have hsum : (D.card : ℝ) / 2 - loss ≤ ∑ j, v j * A.direction k.1 x j := by
    have he : loss = ∑ y ∈ D, g y := by
      unfold g loss
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, Finset.mul_sum]
    rw [he]
    unfold D
    rw [← A.inside_size, Finset.sum_div, innerSites, Finset.sum_biUnion (A.disjoint_cells _ _),
      ← Finset.sum_sub_distrib]
    unfold v
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
    refine Finset.sum_le_sum fun c hc => ?_
    rw [← Finset.mul_sum]
    obtain ⟨hne, hsub⟩ := (Finset.mem_filter.mp hc).2
    exact A.cell_alignment k hx X c hne (hsub.trans hW)
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg W.card)) _).trans ht

/-- A fixed bound on the local hole count, together with small local magnetic
and flip errors, forces the normalized vector score close to one. -/
lemma spinRatio_lower (k : A.BoxIndex) {x y : Site d.toNat L}
    (hx : x ∈ A.plateau k.1.1 k.2) (hy : y ∈ typicalWindowBox d L R 1 x)
    {ℓ β K : ℝ} (hℓ : 0 < ℓ) (hβ : 0 < β) (hw : 4 * (ℓ + 3) ≤ A.t)
    (ht : ThinCells A ℓ β K)
    (hm : A.magCost k x ≤ β * (ℓ ^ d.toNat / 2))
    (hf : A.localFlips (ℓ + 2) k x ≤ β * (ℓ ^ d.toNat / 2))
    (X : Finset (Site d.toNat L))
    (hX : ((X ∩ typicalWindowBox d L R ℓ y).card : ℝ) ≤ K) :
    1 - 28 * β ≤ A.spinRatio k.1 X (typicalWindowBox d L R ℓ y) := by
  let W := typicalWindowBox d L R ℓ y
  let D := A.innerSites k.1.1 W
  let m : ℝ := W.card
  have hR := A.Rpos
  have hpos : 0 < m := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨y, window_self d L hR hℓ y⟩)
  have hL : (ℓ + 2) * R < (L : ℝ) / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hR.le) A.hL
  have hsub : W ⊆ typicalWindowBox d L R (ℓ + 2) x :=
    fun z hz => ((typicalWindowBox_shift_iff d L hR hℓ hL hy z).mp hz).1
  have hsub' := hsub.trans (A.small_in_large hℓ hw x)
  have hD : D ⊆ W := A.inner_subset _ _
  have hm0 : m = ((typicalWindowBox d L R ℓ 0).card : ℝ) :=
    congrArg Nat.cast (typicalWindowBox_card_eq_zero d L R ℓ y)
  have hδ : β * (ℓ ^ d.toNat / 2) ≤ (R ^ d.toNat)⁻¹ * (β * m) := by
    rw [hm0, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ht.volume hβ.le
  have hmag : ∑ z ∈ D, A.deviation k x z ≤ β * m := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (hD.trans hsub')
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) ?_
    exact le_of_mul_le_mul_left (hm.trans hδ) (by positivity : 0 < (R ^ d.toNat)⁻¹)
  have hflip : ((D ∩ A.flips k.1).card : ℝ) ≤ β * m := by
    rw [Finset.inter_comm]
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.inter_subset_inter (Finset.Subset.refl _) (hD.trans hsub)))) ?_
    exact le_of_mul_le_mul_left (hf.trans hδ) (by positivity : 0 < (R ^ d.toNat)⁻¹)
  have hh : ((D ∩ X).card : ℝ) ≤ β * m := by
    rw [Finset.inter_comm, hm0]
    exact (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.inter_subset_inter (Finset.Subset.refl _) hD))).trans (hX.trans ht.large)
  have hinner : m - (D.card : ℝ) ≤ β * m := by
    have hbd : ((W \ D).card : ℝ) ≤ β * m := ht.shell k.1.1 y
    rw [Finset.card_sdiff_of_subset hD, Nat.cast_sub (Finset.card_le_card hD)] at hbd
    exact hbd
  have hlo : m / 2 - 7 * β * m ≤ (D.card : ℝ) / 2 -
      (((D ∩ X).card : ℝ) + ((D ∩ A.flips k.1).card : ℝ) + 4 * ∑ z ∈ D, A.deviation k x z) := by
    linarith only [hinner, hh, hflip, hmag, mul_pos hβ hpos]
  change 1 - 28 * β ≤ A.score k.1 X W / (1 / 2 * m) ^ 2
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (A.score_linear_lower k hx X W (hsub'.trans (A.window_in_Q k hx)))
  exact le_trans (le_of_eq (by ring)) (sub_le_sub_right (mul_le_mul_of_nonneg_left hlo hpos.le) _)

end Retained
end HubbardSurface.Sec7
