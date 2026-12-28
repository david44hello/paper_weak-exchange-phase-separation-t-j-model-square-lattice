-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55Defs
public import SquareTJ.WideStripMeasure2D
import Mathlib

/-!
# The cut-off `χ̂_Q` in Proposition 5.5 (`SquareTJ.Crude55Cut`)

The weighted kinetic energy and the weighted number of holes for `χ̂_Q f` are bounded by those of
`f` on `5Q`. The surface of every draw is adapted to the cells and has a thick exterior.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Crude55

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

variable {L : ℕ} [NeZero L]

section Geometry
variable {d : Dim}

lemma mem_thicken_iff {r : ℝ} {Y : Region d L} {x : Sites d L} :
    x ∈ thicken d r Y ↔ ∃ y ∈ Y, (torusMaxDist x y : ℝ) ≤ r := by
  unfold WeakExchange.thicken
  simp

lemma torusMaxDist_self_eq (x : Sites d L) : torusMaxDist x x = 0 := by
  obtain ⟨z, hz, hd⟩ := Whitney.exists_mem_torusDist (I := ({x} : Region d L))
    (Finset.singleton_nonempty x) x
  rw [Finset.mem_singleton.mp hz, Whitney.torusDist_eq_zero_of_mem
    (Finset.mem_singleton_self x)] at hd
  exact hd.symm

lemma thicken_enlarged_subset {q : ℕ} (hq : 0 < q) (hqL : q ∣ L) {Q : Sites d L}
    (hQ : Q ∈ corners d L q) {r : ℝ} (hr : r ≤ (q : ℝ)) :
    thicken d r (enlarged d L q Q) ⊆ Absorb.fiveCube d L q Q := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_thicken_iff.mp hx
  obtain ⟨z, hz, hyz⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨hc, hza⟩ := Finset.mem_filter.mp hz
  have hb := Outside.siteCorner_mem_corners hq x
  have hxb := Outside.mem_cube_siteCorner hq x
  have hbz := Absorb.torusMaxDist_corners_le_of_mem_cube (m := 1)
    hq hqL hb hc hxb hyz (by rw [one_mul]; exact_mod_cast hxy.trans hr)
  refine Finset.mem_biUnion.mpr
    ⟨_, (Absorb.mem_neighborhood_iff hq hqL hQ hb).mpr ?_, hxb⟩
  have := Whitney.torusMaxDist_triangle (Outside.siteCorner q x) z Q
  omega

lemma enlarged_nonempty {q : ℕ} (hq : 0 < q) {Q : Sites d L} (hQ : Q ∈ corners d L q) :
    (enlarged d L q Q).Nonempty := by
  refine ⟨Q, Finset.mem_biUnion.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQ, ?_⟩, ?_⟩⟩
  · rw [torusMaxDist_self_eq]
    exact Nat.zero_le _
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by simpa using hq⟩

/-- If `ψ` vanishes at a distance of at least `3 q / 4` from the enlarged cube, a neighborhood of
its support lies in `5Q`. -/
lemma thicken_supp_general {q : ℕ} (hq : 0 < q) (hqL : q ∣ L) {Q : Sites d L}
    (hQ : Q ∈ corners d L q) {r : ℝ} (hr : 4 * r ≤ (q : ℝ)) {Y : Region d L}
    (hY : ∀ y ∈ Y, (Whitney.torusDist (enlarged d L q Q) y : ℝ) < 3 * (q : ℝ) / 4) :
    thicken d r Y ⊆ Absorb.fiveCube d L q Q := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_thicken_iff.mp hx
  have hfar := hY y hy
  obtain ⟨z, hz, hd⟩ := Whitney.exists_mem_torusDist (enlarged_nonempty hq hQ) y
  refine thicken_enlarged_subset hq hqL hQ le_rfl (mem_thicken_iff.mpr ⟨z, hz, ?_⟩)
  have ht : (torusMaxDist x z : ℝ) ≤ torusMaxDist x y + torusMaxDist y z := by
    exact_mod_cast Whitney.torusMaxDist_triangle x y z
  rw [hd] at hfar
  linarith

/-- A sum over all bonds of terms that vanish unless one end lies in `Y` is a sum over the bonds
of any set which contains `Y` and its neighbors. -/
lemma sum_bonds_supp {Y Z : Region d L} (hYZ : thicken d 1 Y ⊆ Z)
    (g : Sites d L → Sites d L → ℝ) (hg : ∀ x y, x ∉ Y → y ∉ Y → g x y = 0) :
    ∑ e ∈ bonds d L Finset.univ, g e.1 e.2 = ∑ e ∈ bonds d L Z, g e.1 e.2 := by
  refine (Finset.sum_subset (Crude.bonds_mono (Finset.subset_univ Z)) fun e he hne => ?_).symm
  have hadj := (Finset.mem_filter.mp he).2
  have h11 : (torusMaxDist e.1 e.1 : ℝ) ≤ 1 := by rw [torusMaxDist_self_eq]; norm_num
  have h22 : (torusMaxDist e.2 e.2 : ℝ) ≤ 1 := by rw [torusMaxDist_self_eq]; norm_num
  have h12 : (torusMaxDist e.1 e.2 : ℝ) ≤ 1 := by
    rw [Whitney.torusMaxDist_of_adj hadj, Nat.cast_one]
  have h21 : (torusMaxDist e.2 e.1 : ℝ) ≤ 1 := by
    rw [Whitney.torusMaxDist_of_adj hadj.symm, Nat.cast_one]
  refine hg _ _ (fun h => hne ?_) (fun h => hne ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hYZ (mem_thicken_iff.mpr ⟨_, h, h11⟩), hYZ (mem_thicken_iff.mpr ⟨_, h, h21⟩)⟩, hadj⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hYZ (mem_thicken_iff.mpr ⟨_, h, h12⟩), hYZ (mem_thicken_iff.mpr ⟨_, h, h22⟩)⟩, hadj⟩

end Geometry

lemma supp_near {q : ℕ} (hq : 0 < q) (Q : Sites .d2 L) :
    ∀ y ∈ (Finset.univ.filter fun x => chiHatQ q Q x ≠ 0),
      (Whitney.torusDist (enlarged .d2 L q Q) y : ℝ) < 3 * (q : ℝ) / 4 := by
  intro y hy
  have hy0 := (Finset.mem_filter.mp hy).2
  by_contra hcon
  exact hy0 (chiHatQ_eq_zero_of_far hq (not_lt.mp hcon))

/-- A neighborhood of the support of `χ̂_Q` lies in `5Q`. -/
lemma thicken_supp_subset {q : ℕ} (hq : 0 < q) (hqL : q ∣ L) {Q : Sites .d2 L}
    (hQ : Q ∈ corners .d2 L q) {r : ℝ} (hr : 4 * r ≤ (q : ℝ)) :
    thicken .d2 r (Finset.univ.filter fun x => chiHatQ q Q x ≠ 0) ⊆
      Absorb.fiveCube .d2 L q Q :=
  thicken_supp_general (d := .d2) hq hqL hQ hr (supp_near hq Q)

/-- The weighted cost of one bond. -/
lemma weightedOrdCost_le {χ : Sites .d2 L → ℝ} (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) {K : ℝ}
    {x y : Sites .d2 L} (hK : |χ x - χ y| ≤ K) (f : Wave .d2 L) :
    Absorb.weightedOrdCost (stdSign _) χ x y f ≤
      2 * ordCost (stdSign _) x y f + K ^ 2 * Exclusion.siteWt f x := by
  unfold Absorb.weightedOrdCost ordCost Exclusion.siteWt
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun η _ => ?_
  have hx1 : χ x ^ 2 ≤ 1 := pow_le_one₀ (hχ x).1 (hχ x).2
  have hy1 : χ y ^ 2 ≤ 1 := pow_le_one₀ (hχ y).1 (hχ y).2
  by_cases h1 : η x = none
  · simp only [ite_eq_left h1]
    by_cases h2 : η y = none
    · simp only [ite_eq_left h2]
      nlinarith [sq_nonneg ‖f η‖, sq_nonneg K, mul_nonneg (sq_nonneg K) (sq_nonneg ‖f η‖)]
    · simp only [ite_eq_right h2]
      set a : ℝ := f (swapAt x y η)
      set s : ℝ := holeSign (stdSign (Sites .d2 L)) x y η
      have hs : s ^ 2 = 1 := by
        rw [sq]
        exact Exclusion.holeSign_mul_self _ _ _ _
      simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
      have hK2 : (χ y - χ x) ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs, abs_sub_comm]
        exact pow_le_pow_left₀ (abs_nonneg _) hK 2
      have he : χ y * a - χ x * s * f η = χ y * (a - s * f η) + (χ y - χ x) * (s * f η) := by
        ring
      have hsf : (s * f η) ^ 2 = f η ^ 2 := by rw [mul_pow, hs, one_mul]
      have h3 : (χ y * (a - s * f η) + (χ y - χ x) * (s * f η)) ^ 2 ≤
          2 * (χ y ^ 2 * (a - s * f η) ^ 2) + 2 * ((χ y - χ x) ^ 2 * (s * f η) ^ 2) := by
        nlinarith [sq_nonneg (χ y * (a - s * f η) - (χ y - χ x) * (s * f η))]
      rw [he]
      have h4 := mul_le_mul_of_nonneg_right hy1 (sq_nonneg (a - s * f η))
      have h5 := mul_le_mul_of_nonneg_right hK2 (sq_nonneg (s * f η))
      rw [hsf] at h5 h3
      linarith
  · simp only [ite_eq_right h1]
    norm_num

lemma weightedOrdCost_eq_zero {χ : Sites .d2 L → ℝ} {x y : Sites .d2 L} (hx : χ x = 0)
    (hy : χ y = 0) (f : Wave .d2 L) : Absorb.weightedOrdCost (stdSign _) χ x y f = 0 := by
  unfold Absorb.weightedOrdCost
  refine Finset.sum_eq_zero fun η _ => ?_
  simp [hx, hy]

/-- The kinetic energy of `χ̂_Q f` in lattice units. -/
lemma weighted_kinetic_le {q : ℕ} (hq : 4 ≤ q) (hqL : q ∣ L) {Q : Sites .d2 L}
    (hQ : Q ∈ corners .d2 L q) (f : Wave .d2 L) :
    ∑ e ∈ bonds .d2 L Finset.univ, Absorb.weightedOrdCost (stdSign _) (chiHatQ q Q) e.1 e.2 f ≤
      2 * kinetic .d2 (Absorb.fiveCube .d2 L q Q) f +
        16 / (q : ℝ) ^ 2 * occupation .d2 (Absorb.fiveCube .d2 L q Q) f := by
  have hq0 : 0 < q := by omega
  have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsupp := thicken_supp_subset hq0 hqL hQ (r := 1) (by linarith)
  rw [sum_bonds_supp (d := .d2) hsupp
    (fun x y => Absorb.weightedOrdCost (stdSign _) (chiHatQ q Q) x y f)
    (fun x y hx hy => weightedOrdCost_eq_zero (by simpa using hx) (by simpa using hy) f)]
  generalize Absorb.fiveCube .d2 L q Q = Z
  have hstep : ∀ e ∈ bonds .d2 L Z,
      Absorb.weightedOrdCost (stdSign _) (chiHatQ q Q) e.1 e.2 f ≤
        2 * ordCost (stdSign _) e.1 e.2 f + (2 / (q : ℝ)) ^ 2 * Exclusion.siteWt f e.1 :=
    fun e he => weightedOrdCost_le (chiHatQ_mem_Icc q Q)
      (chiHatQ_lipschitz hq0 Q (Finset.mem_filter.mp he).2) f
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h := Crude.sum_bonds_fst_le Z (g := fun x => Exclusion.siteWt f x)
    fun x _ => Crude.siteWt_nonneg f x
  rw [← Crude.occupation_eq_sum_siteWt] at h
  have h22 : (2 * ((Dim.d2.toNat : ℕ) : ℝ)) = 4 := by norm_num [Dim.toNat]
  rw [h22] at h
  have h2 := mul_le_mul_of_nonneg_left h (sq_nonneg (2 / (q : ℝ)))
  have h3 : (2 / (q : ℝ)) ^ 2 * (4 * occupation .d2 Z f) =
      16 / (q : ℝ) ^ 2 * occupation .d2 Z f := by ring
  rw [h3] at h2
  exact add_le_add le_rfl h2

lemma weighted_occupation_le {q : ℕ} (hq : 0 < q) (hqL : q ∣ L) {Q : Sites .d2 L}
    (hQ : Q ∈ corners .d2 L q) (f : Wave .d2 L) :
    Absorb.weightedOccupation (chiHatQ q Q) f ≤
      occupation .d2 (Absorb.fiveCube .d2 L q Q) f := by
  unfold Absorb.weightedOccupation
  have hsupp := thicken_supp_subset hq hqL hQ (r := 0) (by simp)
  revert hsupp
  generalize Absorb.fiveCube .d2 L q Q = Z
  intro hsupp
  rw [Crude.occupation_eq_sum_siteWt, ← Finset.sum_subset (Finset.subset_univ Z)]
  · refine Finset.sum_le_sum fun x _ => ?_
    have h := chiHatQ_mem_Icc q Q x
    exact mul_le_of_le_one_left (Absorb.siteOccupation_nonneg x f) (pow_le_one₀ h.1 h.2)
  · intro x _ hx
    have h0 : chiHatQ q Q x = 0 := by
      by_contra h
      exact hx (hsupp (Crude.self_subset_thicken le_rfl _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
    rw [h0]
    norm_num

/-- The surface of a draw is adapted to the cells. -/
lemma surf_adapted {p l : ℕ} (hp : CellParams L p l) (h2l : 2 * l ≤ L) (O : Region .d2 L)
    (v : Sites .d2 L) (P : PartDraw .d2 L p l) :
    CellAdapted P (snappedBoundary p l O v P) :=
  fun J => WideStrip2D.snappedBoundary_cells hp h2l O v P J

/-- The exterior of a draw is a union of boxes with sides of at least `q / 4`. -/
lemma surf_thick {p l q : ℕ} (hp : CellParams L p l) (hqL : q ∣ L) (hlq : 8 * l ≤ q)
    {S_O : Finset (Sites .d2 L)} (hS : S_O ⊆ corners .d2 L q) (v : Sites .d2 L)
    (P : PartDraw .d2 L p l) :
    ThickBoxes .d2 q (snappedBoundary p l (S_O.biUnion (cube q)) v P)ᶜ :=
  (snappedBoundary_thickBoxes hp (Nat.le_of_dvd (NeZero.pos L) hqL) (by omega) hlq
    (cornerTorusGrid_isTorusGrid .d2 hqL) (cornerTorusGrid_isGridUnion .d2 hqL hS) v P).2

end SquareTJ.Crude55
