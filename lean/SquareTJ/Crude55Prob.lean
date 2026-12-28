-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55Defs
public import WeakExchange.NearSurfaceProb
import Mathlib

/-!
# Probabilities near the surface for the law of Proposition 5.5 (`SquareTJ.Crude55Prob`)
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

/-- One draw: a shift of the surface and a partition. -/
abbrev Draw (L q p l : ℕ) := ShiftDraw .d2 q × PartDraw .d2 L p l

/-- The surface of one draw. -/
abbrev surf {q : ℕ} (p l : ℕ) (O : Region .d2 L) (s : Draw L q p l) :
    Region .d2 L := snappedBoundary p l O (shiftSite s.1) s.2

lemma joint_eq_section8 {q : ℕ} (hq : 2 ≤ q) (p l : ℕ) (O : Region .d2 L)
    (g : Region .d2 L → ℝ) :
    (section8JointLaw2D hq p l).mean (fun s => g (surf p l O s)) =
      (section8Law (d := .d2) p l (quarticShiftWeights_valid 2 hq) O).mean g :=
  (Law.mean_map _ _ g).symm

lemma joint_surfaceLaw {q p l : ℕ} (hq : 2 ≤ q) (hp : CellParams L p l) (hqL : q ∣ L)
    (hlq : 8 * l ≤ q) {S_O : Finset (Sites .d2 L)} (hS : S_O ⊆ corners .d2 L q) :
    SurfaceLaw .d2 0 0 10 q (S_O.biUnion (cube q))
      (section8Law (d := .d2) p l (quarticShiftWeights_valid 2 hq) (S_O.biUnion (cube q))) := by
  have hc : 10 * (0 : ℝ) * 0 + 6 * (l : ℝ) ≤ (q : ℝ) := by
    have h : ((8 * l : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hlq
    push_cast at h
    have h0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    linarith
  exact (cornerCubeUnion_quartic_surfaceLaw (d := .d2) (R := 0) (w := 0) hp hqL hlq hc hS).1

/-- `ℙ(r(x) = r) ≤ 500 / q` for every site and every distance `1 ≤ r ≤ q / 4`. -/
lemma dist_prob {q p l : ℕ} (hq : 2 ≤ q) (hp : CellParams L p l) (hqL : q ∣ L)
    (hlq : 8 * l ≤ q) {S_O : Finset (Sites .d2 L)} (hS : S_O ⊆ corners .d2 L q)
    (x : Sites .d2 L) {r : ℕ} (hr : 1 ≤ r) (hrq : 4 * r ≤ q) :
    (section8JointLaw2D hq p l).mean (fun s =>
      if Whitney.torusDist (surf p l (S_O.biUnion (cube q)) s) x = r then (1 : ℝ) else 0) ≤
      500 / (q : ℝ) := by
  rw [joint_eq_section8 hq p l _ (fun I => if Whitney.torusDist I x = r then (1 : ℝ) else 0)]
  refine (NearSurface.prob_torusDist_eq_le (joint_surfaceLaw hq hp hqL hlq hS) hr hrq x).trans (le_of_eq ?_)
  have h : NearSurface.distProbConst .d2 = 50 := by
    unfold NearSurface.distProbConst
    norm_num [Dim.toNat]
  rw [h]
  norm_num

/-- `ℙ(1 ≤ r(x) ≤ m) ≤ 500 m / q` for `m ≤ q / 4`. -/
lemma layer_prob {q p l : ℕ} (hq : 2 ≤ q) (hp : CellParams L p l) (hqL : q ∣ L)
    (hlq : 8 * l ≤ q) {S_O : Finset (Sites .d2 L)} (hS : S_O ⊆ corners .d2 L q)
    (Y : Region .d2 L) (x : Sites .d2 L) {m : ℝ} (hm : 0 ≤ m) (hmq : 4 * m ≤ (q : ℝ)) :
    (section8JointLaw2D hq p l).mean (fun s =>
      if x ∈ Crude.crudeLayer .d2 (surf p l (S_O.biUnion (cube q)) s) Y m
        then (1 : ℝ) else 0) ≤ 500 * m / (q : ℝ) := by
  set π := section8JointLaw2D (L := L) hq p l
  have hpt : ∀ s : Draw L q p l, 0 < π.weight s →
      (if x ∈ Crude.crudeLayer .d2 (surf p l (S_O.biUnion (cube q)) s) Y m
        then (1 : ℝ) else 0) ≤
        ∑ r ∈ Finset.Icc 1 ⌊m⌋₊,
          if Whitney.torusDist (surf p l (S_O.biUnion (cube q)) s) x = r
            then (1 : ℝ) else 0 := by
    intro s _
    by_cases hx : x ∈ Crude.crudeLayer .d2 (surf p l (S_O.biUnion (cube q)) s) Y m
    · rw [ite_eq_left hx]
      have hmem := ((Crude.mem_crudeLayer_iff_mem_Icc hm).mp hx).2
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun r => if Whitney.torusDist (surf p l (S_O.biUnion (cube q)) s) x = r
          then (1 : ℝ) else 0)
        (fun r _ => by split_ifs <;> norm_num) hmem)
      simp
    · rw [ite_eq_right hx]
      exact Finset.sum_nonneg fun r _ => by split_ifs <;> norm_num
  refine (π.mean_le hpt).trans ?_
  rw [π.mean_sum]
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hfl : (⌊m⌋₊ : ℝ) ≤ m := Nat.floor_le hm
  calc
    _ ≤ ∑ _r ∈ Finset.Icc 1 ⌊m⌋₊, 500 / (q : ℝ) := by
        refine Finset.sum_le_sum fun r hr => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
        refine dist_prob hq hp hqL hlq hS x h1 ?_
        have h2' : (r : ℝ) ≤ m := (Nat.cast_le.mpr h2).trans hfl
        have : ((4 * r : ℕ) : ℝ) ≤ (q : ℝ) := by push_cast; linarith
        exact_mod_cast this
    _ = (⌊m⌋₊ : ℝ) * (500 / (q : ℝ)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ m * (500 / (q : ℝ)) := mul_le_mul_of_nonneg_right hfl (by positivity)
    _ = 500 * m / (q : ℝ) := by ring

/-- `ℙ(x ∈ I, y ∉ I) ≤ 500 / q` for neighbors `x`, `y`. -/
lemma cross_prob {q p l : ℕ} (hq : 2 ≤ q) (hp : CellParams L p l) (hqL : q ∣ L)
    (hlq : 8 * l ≤ q) {S_O : Finset (Sites .d2 L)} (hS : S_O ⊆ corners .d2 L q)
    {x y : Sites .d2 L} (hadj : (torusGraph 2 L).Adj x y) :
    (section8JointLaw2D hq p l).mean (fun s =>
      if x ∈ surf p l (S_O.biUnion (cube q)) s ∧ y ∈ (surf p l (S_O.biUnion (cube q)) s)ᶜ
        then (1 : ℝ) else 0) ≤ 500 / (q : ℝ) :=
  Crude.edge_prob_of_layer_prob (d := .d2) _ _ hadj
    (dist_prob hq hp hqL hlq hS y le_rfl (by have := hp.l_pos; omega))

/-- Term (iii) of Proposition 5.5 in the mean. -/
theorem term_iii_mean_le {q p l : ℕ} (hq : 2 ≤ q) (hp : CellParams L p l) (hqL : q ∣ L)
    (hlq : 8 * l ≤ q) {S_O : Finset (Sites .d2 L)} (hS : S_O ⊆ corners .d2 L q)
    (Y : Region .d2 L) (f : Wave .d2 L) {ζ R : ℝ} (hζ : 0 ≤ ζ) (hR : 0 < R)
    (hq20 : 20 * (ζ * R) ≤ (q : ℝ)) :
    (section8JointLaw2D hq p l).mean (fun s =>
      crudeQ2D_iii ζ R (surf p l (S_O.biUnion (cube q)) s) Y f) ≤
      2500 * (ζ * R) / (q : ℝ) * (occupation .d2 Y f / R ^ 2) := by
  set π := section8JointLaw2D (L := L) hq p l
  have hpt : ∀ s : Draw L q p l, crudeQ2D_iii ζ R (surf p l (S_O.biUnion (cube q)) s) Y f =
      ∑ x ∈ Y, (Exclusion.siteWt f x / R ^ 2) *
        (if x ∈ Crude.crudeLayer .d2 (surf p l (S_O.biUnion (cube q)) s) Y (5 * ζ * R)
          then (1 : ℝ) else 0) := by
    intro s
    unfold crudeQ2D_iii
    rw [Crude.occupation_eq_sum_siteWt, Finset.sum_div,
      ← Finset.sum_subset (Crude.crudeLayer_subset_right _ Y (5 * ζ * R))]
    · exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx, mul_one]
    · intro x _ hx
      rw [ite_eq_right hx, mul_zero]
  rw [show (fun s : Draw L q p l => crudeQ2D_iii ζ R (surf p l (S_O.biUnion (cube q)) s) Y f) = _ from
    funext hpt, π.mean_sum, Crude.occupation_eq_sum_siteWt, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [π.mean_scale]
  have h := layer_prob hq hp hqL hlq hS Y x (m := 5 * ζ * R) (by positivity)
    (by linarith)
  have h0 : 0 ≤ Exclusion.siteWt f x / R ^ 2 :=
    div_nonneg (Crude.siteWt_nonneg f x) (by positivity)
  calc _ ≤ Exclusion.siteWt f x / R ^ 2 * (500 * (5 * ζ * R) / (q : ℝ)) :=
        mul_le_mul_of_nonneg_left h h0
    _ = _ := by ring

/-- The mean of a sum over the surface bonds that end in `Y`, for prices which do not depend on
the draw. -/
theorem boundary_mean_le {q p l : ℕ} (hq : 2 ≤ q) (hp : CellParams L p l) (hqL : q ∣ L)
    (hlq : 8 * l ≤ q) {S_O : Finset (Sites .d2 L)} (hS : S_O ⊆ corners .d2 L q)
    (Y : Region .d2 L) (g : Sites .d2 L → Sites .d2 L → ℝ) (hg : ∀ x y, 0 ≤ g x y) :
    (section8JointLaw2D hq p l).mean (fun s =>
      ∑ e ∈ Crude.boundaryBondsIn .d2 L (surf p l (S_O.biUnion (cube q)) s) Y, g e.1 e.2) ≤
      500 / (q : ℝ) *
        ∑ e ∈ (bonds .d2 L Finset.univ).filter (fun e => e.2 ∈ Y), g e.1 e.2 := by
  set π := section8JointLaw2D (L := L) hq p l
  have hpt : ∀ s : Draw L q p l, ∑ e ∈ Crude.boundaryBondsIn .d2 L (surf p l (S_O.biUnion (cube q)) s) Y,
      g e.1 e.2 = ∑ e ∈ (bonds .d2 L Finset.univ).filter (fun e => e.2 ∈ Y), g e.1 e.2 *
        (if e.1 ∈ surf p l (S_O.biUnion (cube q)) s ∧
          e.2 ∈ (surf p l (S_O.biUnion (cube q)) s)ᶜ then (1 : ℝ) else 0) := by
    intro s
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [Crude.boundaryBondsIn, WeakExchange.boundary, bonds, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, true_and]
    tauto
  rw [show (fun s : Draw L q p l => ∑ e ∈ Crude.boundaryBondsIn .d2 L (surf p l (S_O.biUnion (cube q)) s) Y,
    g e.1 e.2) = _ from funext hpt, π.mean_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have hadj : (torusGraph 2 L).Adj e.1 e.2 :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  rw [π.mean_scale, mul_comm]
  exact mul_le_mul_of_nonneg_right (cross_prob hq hp hqL hlq hS hadj) (hg _ _)

end SquareTJ.Crude55
