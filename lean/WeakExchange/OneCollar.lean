-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CollarSum
import Mathlib

/-! # From individual replacements to the one-body collar of Section 5 -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardFerro HubbardSurface

/-- Finite form of Proposition 5.2. The inputs are the individual
replacements of Proposition 15.1 and the occupation loss at surface
neighbors. I is the side to retain, hence E in Section 5. The surface
sampling law is the same for every spin label. The constant B is
independent of the scale and of every small parameter. -/
theorem one_collar (d : Dim) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
      ∀ {ι : Type} [Fintype ι] (π : Law ι) {L q : ℕ} [NeZero L] (D : Grid d L q)
      {R w : ℝ} (K : Cells d L R w) (W : Window) (p : ι → Pair d L)
      (b μ η C₁ C₂ Cw ε ξ : ℝ) (γ : Sites d L → ℝ) (t : ι → Sites d L → ℝ)
      (O : Region d L) (ρ : Law (Region d L)),
      0 < R → 1 ≤ w → w ≤ 3 * ((q:ℝ)/R) → 0 ≤ b → 0 ≤ η → η ≤ b →
      0 ≤ C₁ → 0 ≤ Cw → 0 ≤ ε → (∀ z, 0 ≤ γ z) →
      (∀ i, Pair.Replacement W K μ η C₁ C₂ Cw ε ξ q O ρ (p i)) →
      let S := neighborCover d q (surfaceCubes d q O)
      let s := (q:ℝ)/R
      let g := K.pairedCharge W π p η C₂ q γ
      (∀ i, 0 < π.weight i → ∀ x ∈ S, 0 ≤ t i x ∧ 1-b-t i x ≤ (p i).cubeOcc D R x) →
      (∀ x ∈ S, γ x < s^d.toNat → π.mean (fun i => t i x) ≤ b) →
      ∃ r : ι → Region d L → Pair d L,
        (∀ i I, 0 < ρ.weight I → Pair.preserves R (p i) (r i I) I ∧
          Pair.joinsSea W R μ w (r i I) I) ∧
        (∀ z, g z ∈ Set.Icc (0:ℝ) (2*s^d.toNat)) ∧
        π.mean (fun i => ρ.mean fun I => (r i I).excess W R μ Finset.univ) ≤
          π.mean (fun i => ρ.mean fun I => (p i).excess W R μ I + ε * (p i).q W R I) +
          ξ * vol d R (Finset.univ : Region d L) +
          collarPayment d s w b (C₁ * (1+B)) (C₁*C*3^d.toNat + Cw) S g := by
  obtain ⟨B,C,hB,hC,hcost⟩ := empty_price_mean d
  refine ⟨B,C,hB,hC,?_⟩
  intro ι _ π L q _ D R w K W p b μ η C₁ C₂ Cw ε ξ γ t O ρ
    hR hw hw' hb hη hη' h₁ hwc he hγ hr S s g ht hl
  obtain ⟨r,hpr,hh⟩ := average_replacement K W π p ρ O he hr
  have hg (z) : g z ∈ Set.Icc (0:ℝ) (2*s^d.toNat) :=
    K.paired_bounds hR W π p η C₂ q γ z (hγ z)
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr D.positive) hR
  refine ⟨r,hpr,hg,hh.trans (add_le_add_right ?_ _)⟩
  apply sum_surface_price _ g (fun z => (hg z).1) hs (zero_lt_one.trans_le hw)
    h₁ hwc hb hB.le hC.le
  intro z hz
  have hsub : neighborhood d q 1 z ⊆ S :=
    Finset.subset_biUnion_of_mem (neighborhood d q 1) hz
  have hempty := hcost π D K W p b η C₂ γ t z hR hw hw' hb hη hη'
    (Finset.mem_filter.mp hz).1 (fun i hi x hx => ht i hi x (hsub hx))
      (fun x hx => ⟨hγ x,hl x (hsub hx)⟩)
  rw [K.mean_price]
  refine add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hempty
    (div_nonneg h₁ hs.le)) _) ?_
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (le_min (hγ z) (pow_pos hs d.toNat).le)) (div_nonneg hwc hs.le)

end WeakExchange
