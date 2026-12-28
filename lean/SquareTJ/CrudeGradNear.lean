-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradPaths
public import SquareTJ.CrudeGradMean
import Mathlib

/-!
# Lemma 5.3 next to the surface (`CrudeGradNear`)

The part `r(x) ≤ C₄ l` of Lemma 5.3, in the mean over the surface and the partition. The factor of
the kinetic energy is `l² log R / q`, and the factor of the number of holes is `log R / (q l³)`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

variable {L : ℕ} [NeZero L] {p l : ℕ} [NeZero p]

lemma ordPair_nonneg (x y : Sites .d2 L) (f : Wave .d2 L) :
    0 ≤ ordCost (stdSign _) x y f + ordCost (stdSign _) y x f :=
  add_nonneg (Plaquette.ordCost_nonneg ..) (Plaquette.ordCost_nonneg ..)

lemma wallPrice_nonneg (l : ℕ) (x y : Sites .d2 L) (f : Wave .d2 L) : 0 ≤ wallPrice l x y f := by
  have h1 := ordPair_nonneg x y f
  have h2 : 0 ≤ Crude.sigmaAt .d2 l x f := Crude.sigmaAt_nonneg ..
  have h3 : 0 ≤ Crude.sigmaAt .d2 l y f := Crude.sigmaAt_nonneg ..
  have h4 := Crude.siteWt_nonneg f x
  unfold wallPrice
  positivity

/-- The radius, in units of `l`, of the sites on the paths. -/
def pathRadius (C₄ : ℝ) : ℝ := C₄ + 2 + CrudeApply.pathConst .d2 * (C₄ + 2)

lemma le_pathRadius {C₄ : ℝ} (h : 0 ≤ C₄) : C₄ + 2 ≤ pathRadius C₄ := by
  have h3 : (3 : ℝ) ≤ CrudeApply.pathConst .d2 := CrudeApply.three_le_pathConst _
  unfold pathRadius
  nlinarith

/-- All sites on the paths are close to the surface and close to `Y`. -/
lemma near_mem {ς C₄ : ℝ} {kc : ℕ} (hς : 0 < ς) (hς1 : ς ≤ 1) (hC₄ : 0 ≤ C₄) (hl : 1 ≤ l)
    {I Y : Region .d2 L} (hI : I.Nonempty) {x : Sites .d2 L} (hx : x ∈ Iᶜ)
    (h : Crude.withinWhitney .d2 ς kc I (CrudeApply.pathConst .d2)
      (Crude.crudeLayer .d2 I (thicken .d2 1 Y) (C₄ * l + 1)) x) :
    1 ≤ Whitney.torusDist I x ∧ (Whitney.torusDist I x : ℝ) ≤ pathRadius C₄ * l ∧
      ∃ y ∈ Y, (torusMaxDist x y : ℝ) + 1 ≤ pathRadius C₄ * l := by
  have h3 : (3 : ℝ) ≤ CrudeApply.pathConst .d2 := CrudeApply.three_le_pathConst _
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨u, hu, hxu⟩ := h
  obtain ⟨huY, hu1, hu2⟩ := Crude.mem_crudeLayer_iff.mp hu
  obtain ⟨-, y, hy, huy⟩ := Finset.mem_filter.mp huY
  set Cp := CrudeApply.pathConst .d2 with hCp
  have hb : Whitney.whitneyScale ς kc I u ≤ (C₄ + 2) * l := by
    have hr0 : (0 : ℝ) ≤ Whitney.torusDist I u := Nat.cast_nonneg _
    have h1 : ς * (Whitney.torusDist I u : ℝ) ≤ 1 * (Whitney.torusDist I u : ℝ) :=
      mul_le_mul_of_nonneg_right hς1 hr0
    have hC : 0 ≤ C₄ * l := by positivity
    refine max_le (by nlinarith) ((min_le_left _ _).trans ?_)
    nlinarith
  have hd : (torusMaxDist x u : ℝ) ≤ Cp * (C₄ + 2) * l := by
    refine hxu.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (by linarith)
  have hpr : pathRadius C₄ * l = C₄ * l + 2 * l + Cp * (C₄ + 2) * l := by
    unfold pathRadius; ring
  have hC : 0 ≤ C₄ * l := by positivity
  refine ⟨Whitney.torusDist_pos_of_notMem hI (Finset.mem_compl.mp hx), ?_, y, hy, ?_⟩
  · have ht : (Whitney.torusDist I x : ℝ) ≤ Whitney.torusDist I u + torusMaxDist x u := by
      exact_mod_cast Whitney.torusDist_le_add_torusMaxDist I x u
    rw [hpr]; linarith
  · have ht : (torusMaxDist x y : ℝ) ≤ torusMaxDist x u + torusMaxDist u y := by
      exact_mod_cast torusMaxDist_triangle' x u y
    rw [hpr]; linarith

/-- The path estimate of one draw as a sum with random weights over fixed sets. -/
theorem near_point : ∃ K : ℝ, 1 ≤ K ∧ ∀ {L : ℕ} [NeZero L] {p l : ℕ} [NeZero p]
    (P : PartDraw .d2 L p l) (I : Region .d2 L) {ς C₄ : ℝ} {kc : ℕ},
    CellParams L p l → 5 ≤ l → 2 * l < L → CellAdapted P I → 2 ^ kc ∣ L →
    0 < ς → ς ≤ 1 / 6 → 0 ≤ C₄ → ∀ (Y : Region .d2 L) (f : Wave .d2 L),
    let m := pathRadius C₄ * l
    let Z := thicken .d2 m Y
    ∑ e ∈ Crude.nearSurfaceBonds .d2 L I Y (C₄ * l), gradAt P I ς kc f e.1 e.2 ≤
      K * ((∑ e ∈ bonds .d2 L Z, (if e.1 ∈ Crude.crudeLayer .d2 I Z m then (1 : ℝ) else 0) *
            (ordCost (stdSign _) e.1 e.2 f + ordCost (stdSign _) e.2 e.1 f)) +
          (∑ x ∈ Z, (if x ∈ Crude.crudeLayer .d2 I Z m then 1 / Whitney.whitneyScale ς kc I x
            else 0) * Crude.sigmaAt .d2 l x f) +
          ∑ e ∈ bonds .d2 L Z, (if e.1 ∈ Crude.crudeLayer .d2 I Z m ∧ e.2 ∈ Iᶜ ∧
              CrudeApply.cross (partCellOf P) e.1 e.2
            then 1 / Whitney.whitneyScale ς kc I e.1 + 1 / (l : ℝ) else 0) *
              wallPrice l e.1 e.2 f) := by
  obtain ⟨K, hK, hpaths⟩ := paths_le
  refine ⟨K, hK, ?_⟩
  intro L _ p l _ P I ς C₄ kc hp hl h2l hI hkc hς hς6 hC₄ Y f m Z
  have hb (x : Sites .d2 L) : 0 ≤ 1 / Whitney.whitneyScale ς kc I x :=
    div_nonneg zero_le_one (Whitney.whitneyScale_pos ς kc I x).le
  have hl0 : (0 : ℝ) ≤ 1 / (l : ℝ) := by positivity
  have hsig (x : Sites .d2 L) : 0 ≤ Crude.sigmaAt .d2 l x f := Crude.sigmaAt_nonneg ..
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · have h0 : Crude.nearSurfaceBonds .d2 L (∅ : Region .d2 L) Y (C₄ * l) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun e he => ?_
      have h1 := (Crude.mem_crudeLayer_iff.mp (Finset.mem_filter.mp he).2).2.1
      simp [Whitney.torusDist] at h1
    rw [h0, Finset.sum_empty]
    refine mul_nonneg (by linarith) (add_nonneg (add_nonneg ?_ ?_) ?_)
    · exact Finset.sum_nonneg fun e _ => mul_nonneg (by split_ifs <;> norm_num)
        (ordPair_nonneg _ _ f)
    · refine Finset.sum_nonneg fun x _ => mul_nonneg ?_ (hsig x)
      split_ifs
      · exact hb x
      · exact le_rfl
    · refine Finset.sum_nonneg fun e _ => mul_nonneg ?_ (wallPrice_nonneg l _ _ f)
      split_ifs
      · exact add_nonneg (hb _) hl0
      · exact le_rfl
  let U := Crude.crudeLayer .d2 I (thicken .d2 1 Y) (C₄ * l + 1)
  have hU : U ⊆ Iᶜ := Crude.crudeLayer_subset_compl _ _ _
  have hmem {x : Sites .d2 L} (hx : x ∈ Iᶜ)
      (h : Crude.withinWhitney .d2 ς kc I (CrudeApply.pathConst .d2) U x) :
      x ∈ Crude.crudeLayer .d2 I Z m ∧ ∀ z, torusMaxDist z x ≤ 1 → z ∈ Z := by
    obtain ⟨h1, h2, y, hy, h3⟩ := near_mem hς (by linarith) hC₄ (by omega) hIne hx h
    have hz (z : Sites .d2 L) (hzx : torusMaxDist z x ≤ 1) : z ∈ Z := by
      refine mem_thicken_iff.mpr ⟨y, hy, ?_⟩
      have ht : (torusMaxDist z y : ℝ) ≤ torusMaxDist z x + torusMaxDist x y := by
        exact_mod_cast torusMaxDist_triangle' z x y
      have h1' : (torusMaxDist z x : ℝ) ≤ 1 := by exact_mod_cast hzx
      change _ ≤ pathRadius C₄ * l
      linarith
    exact ⟨Crude.mem_crudeLayer_iff.mpr ⟨hz x (by simp [torusMaxDist_self_eq]), h1, h2⟩, hz⟩
  have hbond {e : Sites .d2 L × Sites .d2 L} (he : e ∈ bonds .d2 L Iᶜ)
      (h : Crude.withinWhitney .d2 ς kc I (CrudeApply.pathConst .d2) U e.1) :
      e ∈ bonds .d2 L Z ∧ e.1 ∈ Crude.crudeLayer .d2 I Z m ∧ e.2 ∈ Iᶜ := by
    obtain ⟨hxy, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨h1, h2⟩ := hmem hx h
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Crude.mem_crudeLayer_iff.mp h1).1, h2 _ ?_⟩, hadj⟩, h1, hy⟩
    exact torusMaxDist_le_one_of_adj hadj.symm
  have h := hpaths P I hp hl h2l hI hIne hkc hς hς6 hU f
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (Crude.nearSurfaceBonds_subset_bonds_crudeLayer I Y (C₄ * l))
    fun e _ _ => gradAt_nonneg P I ς kc f _ _).trans (h.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine (sum_le_ind (B := bonds .d2 L Z) (q := fun e => e.1 ∈ Crude.crudeLayer .d2 I Z m)
      (fun e he => ?_) fun e _ _ => ordPair_nonneg _ _ f).trans (le_of_eq ?_)
    · obtain ⟨he1, h1, -⟩ := Finset.mem_filter.mp he
      exact ⟨(hbond he1 h1).1, (hbond he1 h1).2.1⟩
    · exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  · refine (sum_le_ind (B := Z) (q := fun x => x ∈ Crude.crudeLayer .d2 I Z m)
      (fun x hx => ?_) fun x _ _ => mul_nonneg (hb x) (hsig x)).trans (le_of_eq ?_)
    · obtain ⟨hx1, h1⟩ := Finset.mem_filter.mp hx
      exact ⟨(Crude.mem_crudeLayer_iff.mp (hmem hx1 h1).1).1, (hmem hx1 h1).1⟩
    · exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  · refine (sum_le_ind (B := bonds .d2 L Z) (q := fun e => e.1 ∈ Crude.crudeLayer .d2 I Z m ∧
      e.2 ∈ Iᶜ ∧ CrudeApply.cross (partCellOf P) e.1 e.2)
      (fun e he => ?_) fun e _ _ => mul_nonneg (add_nonneg (hb _) hl0)
        (wallPrice_nonneg l _ _ f)).trans (le_of_eq ?_)
    · obtain ⟨he1, hw, h1⟩ := Finset.mem_filter.mp he
      obtain ⟨g1, g2, g3⟩ := hbond he1 h1
      exact ⟨g1, g2, g3, hw⟩
    · exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp

end SquareTJ.CrudeGrad
