-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55Defs
import Mathlib

/-!
# Means of sums over random sets of sites and bonds (`CrudeGradMean`)

The mean of a sum with a random weight is at most the largest mean weight times the full sum.
The weights are the indicator of a layer next to the surface and the indicator of a wall bond.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open WeakExchange CellSurface
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

lemma sum_le_ind {α : Type*} {A B : Finset α} {q : α → Prop} [DecidablePred q]
    (hAB : ∀ a ∈ A, a ∈ B ∧ q a) {g : α → ℝ} (hg : ∀ a ∈ B, q a → 0 ≤ g a) :
    ∑ a ∈ A, g a ≤ ∑ a ∈ B, if q a then g a else 0 := by
  have h1 : ∑ a ∈ A, g a = ∑ a ∈ A, if q a then g a else 0 :=
    Finset.sum_congr rfl fun a ha => (ite_eq_left (hAB a ha).2).symm
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => (hAB a ha).1) fun a ha _ => ?_
  split_ifs with h
  · exact hg a ha h
  · exact le_rfl

lemma mean_sum_le {Ω : Type} [Fintype Ω] (π : Law Ω) {α : Type} (B : Finset α)
    (W : Ω → α → ℝ) (h : α → ℝ) (hh : ∀ a ∈ B, 0 ≤ h a) {c : ℝ}
    (hc : ∀ a ∈ B, π.mean (fun s => W s a) ≤ c) :
    π.mean (fun s => ∑ a ∈ B, W s a * h a) ≤ c * ∑ a ∈ B, h a := by
  rw [π.mean_sum B fun a s => W s a * h a, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  have he : (fun s => W s a * h a) = fun s => h a * W s a := funext fun s => mul_comm _ _
  rw [he, π.mean_scale, mul_comm]
  exact mul_le_mul_of_nonneg_right (hc a ha) (hh a ha)

variable {L : ℕ} [NeZero L] {Ω : Type} [Fintype Ω] {π : Law Ω} {I : Ω → Region .d2 L}
  {wall : Ω → Sites .d2 L → Sites .d2 L → Prop} [∀ ω, DecidableRel (wall ω)]
  {Cg s₁ R : ℝ} {l : ℕ}

/-- The probability of a wall bond in a layer next to the surface. -/
lemma wall_layer_prob (hgeo : Crude.SurfaceCellLaw .d2 π I wall Cg s₁ R l) (hs₁ : 0 < s₁)
    (hR : 0 < R) (Y : Region .d2 L) {m : ℝ} (hm : 0 ≤ m) {x y : Sites .d2 L}
    (hadj : (torusGraph 2 L).Adj x y) :
    π.mean (fun ω => if x ∈ Crude.crudeLayer .d2 (I ω) Y m ∧ y ∈ (I ω)ᶜ ∧ wall ω x y
      then (1 : ℝ) else 0) ≤ Cg * m / (s₁ * R * (l : ℝ)) := by
  have hpt (ω : Ω) : (if x ∈ Crude.crudeLayer .d2 (I ω) Y m ∧ y ∈ (I ω)ᶜ ∧ wall ω x y
      then (1 : ℝ) else 0) ≤ ∑ r ∈ Finset.Icc 1 ⌊m⌋₊,
        if x ∈ (I ω)ᶜ ∧ y ∈ (I ω)ᶜ ∧ Whitney.torusDist (I ω) x = r ∧ wall ω x y
          then (1 : ℝ) else 0 := by
    have hnn : ∀ r ∈ Finset.Icc 1 ⌊m⌋₊, (0 : ℝ) ≤
        if x ∈ (I ω)ᶜ ∧ y ∈ (I ω)ᶜ ∧ Whitney.torusDist (I ω) x = r ∧ wall ω x y
          then (1 : ℝ) else 0 := fun r _ => by split_ifs <;> norm_num
    split_ifs with h
    · obtain ⟨hx, hy, hw⟩ := h
      obtain ⟨-, h1, h2⟩ := Crude.mem_crudeLayer_iff.mp hx
      have hxI : x ∈ (I ω)ᶜ := by
        refine Finset.mem_compl.mpr fun hxI => ?_
        rw [Whitney.torusDist_eq_zero_of_mem hxI] at h1
        omega
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn
        (Finset.mem_Icc.mpr ⟨h1, Nat.le_floor h2⟩))
      rw [ite_eq_left ⟨hxI, hy, rfl, hw⟩]
    · exact Finset.sum_nonneg hnn
  have hl0 : 0 ≤ Cg / (s₁ * R * (l : ℝ)) :=
    div_nonneg hgeo.C_geo_nonneg (by positivity)
  refine (π.mean_le fun ω _ => hpt ω).trans ?_
  rw [π.mean_sum (Finset.Icc 1 ⌊m⌋₊) fun r ω =>
    if x ∈ (I ω)ᶜ ∧ y ∈ (I ω)ᶜ ∧ Whitney.torusDist (I ω) x = r ∧ wall ω x y then (1 : ℝ) else 0]
  calc _ ≤ ∑ _r ∈ Finset.Icc 1 ⌊m⌋₊, Cg / (s₁ * R * (l : ℝ)) :=
        Finset.sum_le_sum fun r hr => hgeo.wall_prob x y hadj r (Finset.mem_Icc.mp hr).1
    _ = (⌊m⌋₊ : ℝ) * (Cg / (s₁ * R * (l : ℝ))) := by simp
    _ ≤ m * (Cg / (s₁ * R * (l : ℝ))) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hm) hl0
    _ = _ := by ring

/-- The mean of a sum over the sites of a layer. -/
lemma layer_sum_mean (hgeo : Crude.SurfaceCellLaw .d2 π I wall Cg s₁ R l) (hs₁ : 0 < s₁)
    (hR : 0 < R) (Z Y : Region .d2 L) {m : ℝ} (hm : 0 ≤ m) (h : Sites .d2 L → ℝ)
    (hh : ∀ x, 0 ≤ h x) :
    π.mean (fun ω => ∑ x ∈ Z, (if x ∈ Crude.crudeLayer .d2 (I ω) Y m then (1 : ℝ) else 0) * h x) ≤
      Cg * m / (s₁ * R) * ∑ x ∈ Z, h x :=
  mean_sum_le π Z _ h (fun x _ => hh x) fun x _ =>
    Crude.mean_mem_crudeLayer_le π I Y hgeo.C_geo_nonneg hs₁ hR hm (hgeo.layer_prob x)

/-- The mean of a sum over the bonds with the first site in a layer. -/
lemma layer_bond_mean (hgeo : Crude.SurfaceCellLaw .d2 π I wall Cg s₁ R l) (hs₁ : 0 < s₁)
    (hR : 0 < R) (Z Y : Region .d2 L) {m : ℝ} (hm : 0 ≤ m) (h : Sites .d2 L × Sites .d2 L → ℝ)
    (hh : ∀ e, 0 ≤ h e) :
    π.mean (fun ω => ∑ e ∈ bonds .d2 L Z,
      (if e.1 ∈ Crude.crudeLayer .d2 (I ω) Y m then (1 : ℝ) else 0) * h e) ≤
      Cg * m / (s₁ * R) * ∑ e ∈ bonds .d2 L Z, h e :=
  mean_sum_le π _ _ h (fun e _ => hh e) fun e _ =>
    Crude.mean_mem_crudeLayer_le π I Y hgeo.C_geo_nonneg hs₁ hR hm (hgeo.layer_prob e.1)

/-- The mean of a sum over the wall bonds in a layer. -/
lemma wall_bond_mean (hgeo : Crude.SurfaceCellLaw .d2 π I wall Cg s₁ R l) (hs₁ : 0 < s₁)
    (hR : 0 < R) (Z Y : Region .d2 L) {m : ℝ} (hm : 0 ≤ m) (h : Sites .d2 L × Sites .d2 L → ℝ)
    (hh : ∀ e, 0 ≤ h e) :
    π.mean (fun ω => ∑ e ∈ bonds .d2 L Z,
      (if e.1 ∈ Crude.crudeLayer .d2 (I ω) Y m ∧ e.2 ∈ (I ω)ᶜ ∧ wall ω e.1 e.2
        then (1 : ℝ) else 0) * h e) ≤
      Cg * m / (s₁ * R * (l : ℝ)) * ∑ e ∈ bonds .d2 L Z, h e :=
  mean_sum_le π _ _ h (fun e _ => hh e) fun e he =>
    wall_layer_prob hgeo hs₁ hR Y hm (Finset.mem_filter.mp he).2

end SquareTJ.CrudeGrad
