-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55Prob
public import WeakExchange.AngleMeanSmallScale
import Mathlib

/-!
# Sums of the prices of the surface bonds (`SquareTJ.Crude55Sums`)

The sum of `hopPrice` over the bonds that end in a cube `Q`, except for the window singlets, is
at most `C l² k + (l⁻⁴ + ϱ⁻²) n` on a neighborhood of `Q`.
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

lemma pairCloseWt_nonneg (b : ℕ) (x z : Sites .d2 L) (f : Wave .d2 L) :
    0 ≤ pairCloseWt b x z f :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma windowSinglet_nonneg (m : ℕ) (x y : Sites .d2 L) (f : Wave .d2 L) :
    0 ≤ windowSinglet m x y f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Crude.singletIn_nonneg _ _ _ f)

lemma hopPrice_nonneg (l ϱ : ℕ) (x y : Sites .d2 L) (f : Wave .d2 L) :
    0 ≤ hopPrice l ϱ x y f := by
  unfold hopPrice
  have h1 := Plaquette.ordCost_nonneg (stdSign (Sites .d2 L)) x y f
  have h2 := Plaquette.ordCost_nonneg (stdSign (Sites .d2 L)) y x f
  have h3 := Crude.siteWt_nonneg f x
  have h4 := Crude.sigmaAt_nonneg (d := .d2) l x f
  have h5 := windowSinglet_nonneg ϱ x y f
  have h6 : 0 ≤ ∑ z ∈ thicken .d2 (4 * (ϱ : ℝ)) {x}, pairCloseWt (4 * l) x z f :=
    Finset.sum_nonneg fun z _ => pairCloseWt_nonneg _ x z f
  positivity

lemma pairCloseWt_le (b : ℕ) (x z : Sites .d2 L) (f : Wave .d2 L) :
    pairCloseWt b x z f ≤ Crude.closeHoleWt .d2 b z f := by
  unfold pairCloseWt Crude.closeHoleWt
  refine Finset.sum_le_sum fun η _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 ⟨h1.2.1, h1.2.2⟩).elim
  · positivity
  · exact le_rfl

lemma closeHoleWt_le_sigmaAt (l : ℕ) (z : Sites .d2 L) (f : Wave .d2 L) :
    Crude.closeHoleWt .d2 (4 * l) z f ≤ Crude.sigmaAt .d2 l z f := by
  unfold Crude.sigmaAt
  have h1 : 0 ≤ (1 / (l : ℝ) ^ Dim.d2.toNat) *
      (∑ y' ∈ thicken .d2 1 {z}, ∑ p ∈ thicken .d2 (4 * (l : ℝ)) {z},
        singletIn y' p (fun η => η z = none) f) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Crude.singletIn_nonneg _ _ _ f)
  have h2 : 0 ≤ (1 / (l : ℝ) ^ (2 * Dim.d2.toNat)) *
      (∑ p ∈ thicken .d2 (4 * (l : ℝ)) {z}, ∑ p' ∈ thicken .d2 (4 * (l : ℝ)) {z},
        singletIn p p' (fun η => η z = none) f) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Crude.singletIn_nonneg _ _ _ f)
  linarith

/-- A box of radius `4 m` has at most `81 m²` sites. -/
lemma card_box_le {m : ℕ} (hm : 1 ≤ m) (S : Region .d2 L) (z : Sites .d2 L) :
    ((S.filter fun x => z ∈ thicken .d2 (4 * (m : ℝ)) {x}).card : ℝ) ≤ 81 * (m : ℝ) ^ 2 := by
  have hsub : (S.filter fun x => z ∈ thicken .d2 (4 * (m : ℝ)) {x}) ⊆
      S.filter fun x => torusMaxDist z x ≤ 4 * m := by
    intro x hx
    obtain ⟨hxS, hz⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, y, hy, hd⟩ := Finset.mem_filter.mp hz
    rw [Finset.mem_singleton.mp hy] at hd
    exact Finset.mem_filter.mpr ⟨hxS, by exact_mod_cast hd⟩
  have hc := (Finset.card_le_card hsub).trans (WeakExchange.AngleMean.card_ball_le_intCube (d := .d2) S z (4 * m))
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  calc ((S.filter fun x => z ∈ thicken .d2 (4 * (m : ℝ)) {x}).card : ℝ)
      ≤ (((2 * (4 * m) + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hc
    _ = (8 * (m : ℝ) + 1) ^ 2 := by push_cast; ring
    _ ≤ (9 * (m : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = 81 * (m : ℝ) ^ 2 := by ring

/-- The pairs of holes in the last term of `hopPrice`, summed over the position of the first. -/
lemma sum_pairClose_le {m : ℕ} (hm : 1 ≤ m) (l : ℕ) (S : Region .d2 L) (f : Wave .d2 L) :
    ∑ x ∈ S, 1 / (m : ℝ) ^ 2 * ∑ z ∈ thicken .d2 (4 * (m : ℝ)) {x}, pairCloseWt (4 * l) x z f ≤
      81 * ∑ z ∈ thicken .d2 (4 * (m : ℝ)) S, Crude.sigmaAt .d2 l z f := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hinner : ∀ x ∈ S, ∑ z ∈ thicken .d2 (4 * (m : ℝ)) {x}, pairCloseWt (4 * l) x z f ≤
      ∑ z ∈ thicken .d2 (4 * (m : ℝ)) S,
        if z ∈ thicken .d2 (4 * (m : ℝ)) {x} then Crude.sigmaAt .d2 l z f else 0 := by
    intro x hx
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum fun z _ => (pairCloseWt_le (4 * l) x z f).trans
      (closeHoleWt_le_sigmaAt l z f)).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => Crude.sigmaAt_nonneg l z f
    intro z hz
    refine Finset.mem_filter.mpr ⟨?_, hz⟩
    obtain ⟨_, y, hy, hd⟩ := Finset.mem_filter.mp hz
    rw [Finset.mem_singleton.mp hy] at hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hd⟩
  calc _ ≤ ∑ x ∈ S, 1 / (m : ℝ) ^ 2 * ∑ z ∈ thicken .d2 (4 * (m : ℝ)) S,
        (if z ∈ thicken .d2 (4 * (m : ℝ)) {x} then Crude.sigmaAt .d2 l z f else 0) :=
        Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hinner x hx) (by positivity)
    _ = 1 / (m : ℝ) ^ 2 * ∑ z ∈ thicken .d2 (4 * (m : ℝ)) S,
        ((S.filter fun x => z ∈ thicken .d2 (4 * (m : ℝ)) {x}).card : ℝ) *
          Crude.sigmaAt .d2 l z f := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 / (m : ℝ) ^ 2 * ∑ z ∈ thicken .d2 (4 * (m : ℝ)) S,
        81 * (m : ℝ) ^ 2 * Crude.sigmaAt .d2 l z f :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_right (card_box_le hm S z) (Crude.sigmaAt_nonneg l z f))
          (by positivity)
    _ = _ := by
        rw [← Finset.mul_sum]
        field_simp

/-- The bonds that end in `Y` lie in a neighborhood of `Y`. -/
lemma bonds_into_subset (Y : Region .d2 L) :
    (bonds .d2 L Finset.univ).filter (fun e => e.2 ∈ Y) ⊆ bonds .d2 L (thicken .d2 1 Y) := by
  intro e he
  obtain ⟨he, hy⟩ := Finset.mem_filter.mp he
  have hadj := (Finset.mem_filter.mp he).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hadj⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2, hy, ?_⟩
    rw [Whitney.torusMaxDist_of_adj hadj, Nat.cast_one]
  · exact Crude.self_subset_thicken zero_le_one Y hy

/-- The sum of all terms of `hopPrice` except for the window singlets. -/
theorem sum_hopPrice_le {l ϱ : ℕ} (hl : 1 ≤ l) (hϱ : 1 ≤ ϱ)
    (hL : 96 * (2 * l) + 8 * l + 6 < L) (Y : Region .d2 L) (f : Wave .d2 L)
    {r : ℝ} (hr : Crude.sigmaRadius .d2 * (l : ℝ) + 4 * (ϱ : ℝ) + 1 ≤ r) :
    ∑ e ∈ (bonds .d2 L Finset.univ).filter (fun e => e.2 ∈ Y), hopPrice l ϱ e.1 e.2 f ≤
      (2 + 328 * Crude.sigmaConst .d2) * (l : ℝ) ^ 2 * kinetic .d2 (thicken .d2 r Y) f +
        4 * (1 / (l : ℝ) ^ 4 + 1 / (ϱ : ℝ) ^ 2) * occupation .d2 (thicken .d2 r Y) f +
        ∑ e ∈ (bonds .d2 L Finset.univ).filter (fun e => e.2 ∈ Y),
          windowSinglet ϱ e.1 e.2 f := by
  set B := (bonds .d2 L Finset.univ).filter (fun e => e.2 ∈ Y)
  set Z := thicken .d2 1 Y
  set K := kinetic .d2 (thicken .d2 r Y) f
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hϱ1 : (1 : ℝ) ≤ (ϱ : ℝ) := by exact_mod_cast hϱ
  have hσr := Crude.sigmaRadius_pos .d2
  have hσc := Crude.sigmaConst_pos .d2
  have hσl : 0 ≤ Crude.sigmaRadius .d2 * (l : ℝ) := by positivity
  have hBZ : B ⊆ bonds .d2 L Z := bonds_into_subset Y
  have hK0 : 0 ≤ K := Crude.kinetic_nonneg .d2 _ f
  have hZr : Z ⊆ thicken .d2 r Y := Crude.thicken_mono (by linarith) (Finset.Subset.refl Y)
  have hsig0 : ∀ x : Sites .d2 L, 0 ≤ Crude.sigmaAt .d2 l x f := fun x =>
    Crude.sigmaAt_nonneg l x f
  have h1 : ∑ e ∈ B, (ordCost (stdSign _) e.1 e.2 f + ordCost (stdSign _) e.2 e.1 f) ≤
      2 * K := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hBZ fun e _ _ => add_nonneg
      (Plaquette.ordCost_nonneg _ _ _ f) (Plaquette.ordCost_nonneg _ _ _ f)).trans ?_
    rw [Crude.sum_bonds_ordCost_symm]
    exact mul_le_mul_of_nonneg_left (Crude.kinetic_mono hZr f) (by norm_num)
  have h2 : ∑ e ∈ B, Exclusion.siteWt f e.1 ≤ 4 * occupation .d2 (thicken .d2 r Y) f := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hBZ fun e _ _ =>
      Crude.siteWt_nonneg f e.1).trans ?_
    refine (Crude.sum_bonds_fst_le Z (g := fun x => Exclusion.siteWt f x)
      fun x _ => Crude.siteWt_nonneg f x).trans ?_
    rw [← Crude.occupation_eq_sum_siteWt]
    have h := Crude.occupation_mono hZr f
    have h22 : (2 * ((Dim.d2.toNat : ℕ) : ℝ)) = 4 := by norm_num [Dim.toNat]
    rw [h22]
    linarith
  have hsum : ∀ S : Region .d2 L, S ⊆ thicken .d2 (4 * (ϱ : ℝ)) Z →
      ∑ x ∈ S, Crude.sigmaAt .d2 l x f ≤ Crude.sigmaConst .d2 * (l : ℝ) ^ 2 * K := by
    intro S hS
    refine (Crude.sum_sigmaAt_le hl hL S f).trans ?_
    refine mul_le_mul_of_nonneg_left (Crude.kinetic_mono ?_ f) (by positivity)
    refine (Crude.thicken_mono le_rfl hS).trans ?_
    refine (Crude.thicken_thicken_subset _).trans ?_
    refine (Crude.thicken_thicken_subset _).trans ?_
    exact Crude.thicken_mono (by linarith) (Finset.Subset.refl Y)
  have h3 : ∑ e ∈ B, Crude.sigmaAt .d2 l e.1 f ≤
      4 * (Crude.sigmaConst .d2 * (l : ℝ) ^ 2 * K) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hBZ fun e _ _ => hsig0 e.1).trans ?_
    refine (Crude.sum_bonds_fst_le Z (g := fun x => Crude.sigmaAt .d2 l x f)
      fun x _ => hsig0 x).trans ?_
    have h22 : (2 * ((Dim.d2.toNat : ℕ) : ℝ)) = 4 := by norm_num [Dim.toNat]
    rw [h22]
    exact mul_le_mul_of_nonneg_left
      (hsum Z (Crude.self_subset_thicken (by positivity) Z)) (by norm_num)
  have h4 : ∑ e ∈ B, 1 / (ϱ : ℝ) ^ 2 *
      ∑ z ∈ thicken .d2 (4 * (ϱ : ℝ)) {e.1}, pairCloseWt (4 * l) e.1 z f ≤
      4 * (81 * (Crude.sigmaConst .d2 * (l : ℝ) ^ 2 * K)) := by
    have hg : ∀ x : Sites .d2 L, 0 ≤ 1 / (ϱ : ℝ) ^ 2 *
        ∑ z ∈ thicken .d2 (4 * (ϱ : ℝ)) {x}, pairCloseWt (4 * l) x z f := fun x =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => pairCloseWt_nonneg _ x z f)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hBZ fun e _ _ => hg e.1).trans ?_
    refine (Crude.sum_bonds_fst_le Z (g := fun x => 1 / (ϱ : ℝ) ^ 2 *
      ∑ z ∈ thicken .d2 (4 * (ϱ : ℝ)) {x}, pairCloseWt (4 * l) x z f) fun x _ => hg x).trans ?_
    have h22 : (2 * ((Dim.d2.toNat : ℕ) : ℝ)) = 4 := by norm_num [Dim.toNat]
    rw [h22]
    refine mul_le_mul_of_nonneg_left ((sum_pairClose_le hϱ l Z f).trans ?_) (by norm_num)
    exact mul_le_mul_of_nonneg_left (hsum _ (Finset.Subset.refl _)) (by norm_num)
  have hsplit : ∑ e ∈ B, hopPrice l ϱ e.1 e.2 f =
      ∑ e ∈ B, (ordCost (stdSign _) e.1 e.2 f + ordCost (stdSign _) e.2 e.1 f) +
        (1 / (l : ℝ) ^ 4 + 1 / (ϱ : ℝ) ^ 2) * ∑ e ∈ B, Exclusion.siteWt f e.1 +
        ∑ e ∈ B, Crude.sigmaAt .d2 l e.1 f + ∑ e ∈ B, windowSinglet ϱ e.1 e.2 f +
        ∑ e ∈ B, 1 / (ϱ : ℝ) ^ 2 *
          ∑ z ∈ thicken .d2 (4 * (ϱ : ℝ)) {e.1}, pairCloseWt (4 * l) e.1 z f := by
    unfold hopPrice
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsplit]
  have hl2 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have h1' : 2 * K ≤ 2 * (l : ℝ) ^ 2 * K := by nlinarith
  have h2' := mul_le_mul_of_nonneg_left h2
    (show 0 ≤ 1 / (l : ℝ) ^ 4 + 1 / (ϱ : ℝ) ^ 2 by positivity)
  linarith

end SquareTJ.Crude55
