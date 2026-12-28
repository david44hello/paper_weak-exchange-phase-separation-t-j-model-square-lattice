-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CappedCost
import Mathlib

/-! # Empty volume estimates for both collar prices -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardFerro HubbardSurface

namespace Cells
variable {d : Dim} {L : ℕ} [NeZero L] {R w : ℝ} {ι : Type} [Fintype ι]
    (K : Cells d L R w)

/-- The charge γ of the physical state, with K₅Q (or any larger
kinetic price) supplied in rescaled units. -/
def physicalCharge (π : Law ι) (p : ι → Pair d L) (Ω : ι → Region d L)
    (η C₂ : ℝ) (q : ℕ) (kin : Sites d L → ℝ) (x : Sites d L) :=
  π.mean (fun i => K.rawBadCharge η (p i) (Ω i) (enlarged d L q x)) +
    max 0 (kin x - C₂ * ((q:ℝ) / R)^d.toNat)

lemma physical_nonneg (π : Law ι) (p : ι → Pair d L) (Ω : ι → Region d L)
    (η C₂ : ℝ) (q : ℕ) (kin : Sites d L → ℝ) (x : Sites d L) :
    0 ≤ K.physicalCharge π p Ω η C₂ q kin x :=
  add_nonneg (π.mean_nonneg (fun _ => K.rawBad_nonneg _ _ _ _)) (le_max_left _ _)

/-- Price g after compressing the one-body operator. In the second
term the cap is taken before averaging over the spin labels. -/
def pairedCharge (W : Window) (π : Law ι) (p : ι → Pair d L) (η C₂ : ℝ)
    (q : ℕ) (γ : Sites d L → ℝ) (x : Sites d L) :=
  min (γ x) (((q:ℝ)/R)^d.toNat) +
    π.mean (fun i => min (K.charge W η C₂ q (p i) x) (((q:ℝ)/R)^d.toNat))

lemma paired_bounds (hR : 0 < R) (W : Window) (π : Law ι) (p : ι → Pair d L) (η C₂ : ℝ)
    (q : ℕ) (γ : Sites d L → ℝ) (x : Sites d L) (hg : 0 ≤ γ x) :
    K.pairedCharge W π p η C₂ q γ x ∈ Set.Icc (0:ℝ) (2*((q:ℝ)/R)^d.toNat) := by
  constructor
  · exact add_nonneg (le_min hg (by positivity))
      (π.mean_nonneg (fun _ => le_min (K.charge_nonneg _ _ _ _ _ _) (by positivity)))
  · rw [two_mul]
    exact add_le_add (min_le_right _ _) (π.mean_const_le fun _ _ => min_le_right _ _)

end Cells

/-- The empty-cell term in the many-body collar can be charged to
the truncated physical prices of neighboring cubes. -/
theorem empty_price_physical (d : Dim) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
      ∀ {ι : Type} [Fintype ι] (π : Law ι) {L q : ℕ} [NeZero L] (D : Grid d L q)
      {R w : ℝ} (K : Cells d L R w) (p : ι → Pair d L) (Ω : ι → Region d L)
      (b η C₂ : ℝ) (kin : Sites d L → ℝ) (a : Sites d L),
      (∀ i, 0 < π.weight i → Ω i ⊆ (p i).Ω) → 0 < R → 1 ≤ w → w ≤ 3 * ((q:ℝ)/R) →
      0 ≤ b → 0 ≤ η → η ≤ b → a ∈ corners d L q →
      (∀ i, 0 < π.weight i → ∀ x ∈ neighborhood d q 1 a, 1-b ≤ (p i).cubeOcc D R x) →
      let H := ((q:ℝ)/R)^d.toNat
      let γ := K.physicalCharge π p Ω η C₂ q kin
      π.mean (fun i => K.rawEmptyVolume η (p i) (Ω i) (enlarged d L q a)) ≤
        B * b * H + C * ∑ x ∈ neighborhood d q 1 a, min (γ x) H := by
  obtain ⟨B,C,hB,hC,hh⟩ := raw_empty_mean d
  refine ⟨B,max C (3^d.toNat),hB,hC.trans_le (le_max_left _ _),?_⟩
  intro ι _ π L q _ D R w K p Ω b η C₂ kin a hΩ hR hw hw' hb hη hη' ha ho H γ
  have hv := hh π D K p Ω b η a hΩ hR hw hw' hb hη hη' ha ho
  refine clip_price (by unfold H; positivity) (by unfold H; positivity) hC.le
    (π.mean_const_le fun i _ => K.rawEmpty_three hR D η (p i) (Ω i) ha)
    (fun _ _ => K.physical_nonneg _ _ _ _ _ _ _ _) (hv.trans ?_)
  exact add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    fun _ _ => le_add_of_nonneg_right (le_max_left _ _)) hC.le) _

/-- First cap the one-body term separately for each label. A loss t in
occupation is allowed on each neighbor. -/
theorem empty_price_label (d : Dim) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
      ∀ {L q : ℕ} [NeZero L] (D : Grid d L q) {R w : ℝ} (K : Cells d L R w)
      (W : Window) (p : Pair d L) (b η C₂ : ℝ) (t : Sites d L → ℝ) (a : Sites d L),
      0 < R → 1 ≤ w → w ≤ 3 * ((q:ℝ)/R) → 0 ≤ b → 0 ≤ η → η ≤ b →
      a ∈ corners d L q → (∀ x ∈ neighborhood d q 1 a, 0 ≤ t x ∧ 1-b-t x ≤ p.cubeOcc D R x) →
      let H := ((q:ℝ)/R)^d.toNat
      K.emptyVolume η p (enlarged d L q a) ≤
        B * (b + ∑ x ∈ neighborhood d q 1 a, t x) * H +
          C * ∑ x ∈ neighborhood d q 1 a, min (K.charge W η C₂ q p x) H := by
  obtain ⟨B,C,hB,hC,hh⟩ := lemma_4_5_cells_emptyVolume d
  refine ⟨B,max C (3^d.toNat),hB,hC.trans_le (le_max_left _ _),?_⟩
  intro L q _ D R w K W p b η C₂ t a hR hw hw' hb hη hη' ha ho H
  let T := neighborhood d q 1 a
  have ht : 0 ≤ ∑ x ∈ T, t x := Finset.sum_nonneg fun x hx => (ho x hx).1
  have hv := hh D K p (b + ∑ x ∈ T, t x) η a hR hw hw' (add_nonneg hb ht)
    hη (hη'.trans (le_add_of_nonneg_right ht)) ha (fun x hx => by
      have h1 := Finset.single_le_sum (s := T) (f := t) (fun z hz => (ho z hz).1) hx
      linarith only [(ho x hx).2,h1])
  have hH : 0 ≤ H := by unfold H; positivity
  refine clip_price hH (mul_nonneg (mul_nonneg hB.le (add_nonneg hb ht)) hH) hC.le
    (K.rawEmpty_three hR D η p p.Ω ha) (fun _ _ => K.charge_nonneg _ _ _ _ _ _) (hv.trans ?_)
  exact add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    fun _ _ => le_add_of_nonneg_right (le_max_left _ _)) hC.le) _

end WeakExchange
