-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.QuarticScale
public import WeakExchange.QuarticLaw
public import WeakExchange.OutsideSurface
import Mathlib

/-! # Exterior estimates on the same jittered surfaces used for the collar -/

@[expose] public section
noncomputable section
namespace WeakExchange.Quartic
open CellSurface HubbardCoexistence HubbardSurface HubbardFerro
open scoped BigOperators

variable {q : ℕ}

open Outside

/-- Equation (4.8), the Lipschitz bound, the axis second differences and the
discrete Laplacian for the Section 8 law with independent endpoint perturbations.
The constant is uniform over the shape, number of cells, and all length scales. -/
theorem section8_profile {d : Dim} {L : ℕ} [NeZero L] (hL : 3 ≤ L) (hq : 2 ≤ q)
    (m l : ℕ) (O : Region d L) :
    let π := section8Law m l (quarticShiftWeights_valid d.toNat hq) O
    let φ := extProfile π
    (∀ x y : Sites d L, (torusGraph d.toNat L).Adj x y →
      |φ y ^ 2 - φ x ^ 2| ≤ 728 / (q : ℝ) * (φ x ^ (4 / 3 : ℝ) + 1 / (q : ℝ) ^ 2)) ∧
    (∀ x y : Sites d L, (torusGraph d.toNat L).Adj x y →
      |φ y - φ x| ≤ 1460 / (q : ℝ)) ∧
    (∀ z : Sites d L, ∀ a : Fin d.toNat,
      |φ (z + (Pi.single a 1 : Sites d L)) ^ 2 + φ (z - (Pi.single a 1 : Sites d L)) ^ 2 -
        2 * φ z ^ 2| ≤ 600 / (q : ℝ) ^ 2) ∧
    (∀ x : Sites d L,
      |∑ y ∈ Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y),
        (φ y ^ 2 - φ x ^ 2)| ≤ ((d.toNat : ℝ) * 600) / (q : ℝ) ^ 2) := by
  intro π φ
  have h47 (x y : Sites d L) (h : (torusGraph d.toNat L).Adj x y) :
      |φ y ^ 2 - φ x ^ 2| ≤ 728 / (q : ℝ) * (φ x ^ (4 / 3 : ℝ) + 1 / (q : ℝ) ^ 2) := by
    obtain ⟨_,a,hs⟩ := h
    obtain ⟨g,hg,h0,h1,h2⟩ := profile_line hq m l O x a
    rcases hs with hp | hm
    · rw [hp]
      exact normalized_first hq hg (.inl rfl) (extProfile_nonneg π x) h1 h0
    · rw [show y = x - Pi.single a 1 by rw [hm]; abel]
      exact normalized_first hq hg (.inr rfl) (extProfile_nonneg π x) h1 h2
  have hd (x : Sites d L) (a : Fin d.toNat) :
      |φ (x + (Pi.single a 1 : Sites d L)) ^ 2 + φ (x - (Pi.single a 1 : Sites d L)) ^ 2 -
        2 * φ x ^ 2| ≤ 600 / (q : ℝ) ^ 2 := by
    obtain ⟨g,hg,h0,h1,h2⟩ := profile_line hq m l O x a
    exact normalized_second hq hg h0 h1 h2
  obtain ⟨hl,hlap⟩ := profile_regular_of_sq hL (by omega : 1 ≤ q) π (by norm_num : (0:ℝ) ≤ 728)
    h47 hd
  rw [show (2:ℝ)*728+4 = 1460 by norm_num] at hl
  exact ⟨h47,hl,hd,hlap⟩

end WeakExchange.Quartic
