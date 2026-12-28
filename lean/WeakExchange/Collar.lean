-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Surface
public import WeakExchange.Torus
public import WeakExchange.LeafLaw
import Mathlib

/-!
# One-body collar at a random surface, Section 15

Surface placements are indexed by their resulting sets, with their joint
law. The geometric version here uses the conditions listed immediately
after Proposition 15.1. The input density is fixed before the surface is
drawn, while the new density may depend on that draw.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Planes perpendicular to j along which the indicator changes
inside a test cube, indexed by their outgoing coordinate. -/
def planes (d : Dim) (I B : Region d L) (j : Fin d.toNat) : Finset (ZMod L) :=
  (B.filter fun x => ¬ (x ∈ I ↔ x + Pi.single j 1 ∈ I)).image fun x => x j

/-- A union of boxes whose sides are all at least q/4. Every site can
equivalently be covered by a subcube of at least that side. -/
def ThickBoxes (d : Dim) (q : ℕ) (I : Region d L) : Prop :=
  ∀ x ∈ I, ∃ (a : Sites d L) (b : ℕ), q ≤ 4*b ∧ b ≤ L ∧ x ∈ cube b a ∧ cube b a ⊆ I

/-- A law of surfaces localized to a fixed set of boundary cubes.
The constant A bounds the number of planes and the chance of hitting
one given bond. The localization includes the whole collar of width 10w. -/
def SurfaceLaw (d : Dim) {L : ℕ} [NeZero L] (R w A : ℝ) (q : ℕ) (O : Region d L)
    (π : Law (Region d L)) : Prop :=
  (∀ I, 0 < π.weight I → ThickBoxes d q I ∧ ThickBoxes d q Iᶜ ∧
    (∀ z : Sites d L, ∀ j, ((planes d I (cube q z) j).card : ℝ) ≤ A) ∧
    (∀ z ∈ corners d L q, ((cube q z) ∩ thicken d (10*w*R) (rim d I ∪ rim d Iᶜ)).Nonempty →
      z ∈ surfaceCubes d q O)) ∧
  ∀ x : Sites d L, ∀ j : Fin d.toNat,
    π.mean (fun I => if x ∈ I ↔ x + Pi.single j 1 ∈ I then 0 else 1) ≤ A / q

namespace Pair

/-- Inside I keep both the occupied set and the spinors, even off Ω.
The density differs only by a multiplier which equals one at depth at
least 4. This formulation fixes the irrelevant phase on the retained side. -/
def preserves (R : ℝ) (p r : Pair d L) (I : Region d L) : Prop :=
  (∀ x ∈ I, (x ∈ r.Ω ↔ x ∈ p.Ω) ∧ r.χ x = p.χ x) ∧
  ∃ u : Sites d L → ℝ, (∀ x, u x ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ x ∈ I, x ∈ away d (4*R) Iᶜ → u x = 1) ∧
    ∀ x ∈ I, ∀ y ∈ I, ∀ i j,
      r.Γ (x,i) (y,j) = (u x : ℂ) * p.Γ (x,i) (y,j) * (u y : ℂ)

lemma preserves.siteP_eq {p r : Pair d L} {R : ℝ} {I : Region d L} (hr : preserves R p r I)
    {x : Sites d L} (hx : x ∈ I) : r.siteP x = p.siteP x := by
  simp only [siteP, (hr.1 x hx).1, (hr.1 x hx).2]

lemma preserves.line_eq {p r : Pair d L} {R : ℝ} {I : Region d L} (hr : preserves R p r I)
    {x : Sites d L} (hx : x ∈ I) : r.line x = p.line x := by
  rw [line, line, hr.siteP_eq hx, (hr.1 x hx).2]

/-- On the exterior beyond the collar, both the supporting line and the
compressed density equal the periodic Fermi sea in a single direction. -/
def joinsSea (W : Window) (R μ w : ℝ) (r : Pair d L) (I : Region d L) : Prop :=
  ∃ χ : Spinor, (∑ i, ‖χ i‖ ^ 2) = 1 ∧
    (∀ x ∈ away d (5*w*R) I, r.siteP x = rankOneProj χ) ∧
    ∀ x ∈ away d (5*w*R) I, ∀ y ∈ away d (5*w*R) I, ∀ i j,
      r.Γ (x,i) (y,j) = periodicSea d L W μ χ (x,i) (y,j)

/-- The common compression is exactly preserved beyond the inner collar,
including off-diagonal matrix elements. -/
theorem interior_eq {p r : Pair d L} {R : ℝ} {I : Region d L} (hr : preserves R p r I)
    {x y : Sites d L} (hx : x ∈ I ∩ away d (4*R) Iᶜ) (hy : y ∈ I ∩ away d (4*R) Iᶜ)
    (i j : Fin 2) : r.Γ (x,i) (y,j) = p.Γ (x,i) (y,j) := by
  obtain ⟨_, u, _, hu, he⟩ := hr
  obtain ⟨hxi, hxa⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyi, hya⟩ := Finset.mem_inter.mp hy
  rw [he x hxi y hyi, hu x hxi hxa, hu y hyi hya]
  simp

/-- I₅ in the rescaled coordinates. -/
def innerStrip (d : Dim) (R : ℝ) (I : Region d L) : Region d L :=
  I ∩ thicken d (5 * R) Iᶜ

/-- The three conclusions required of a one-body replacement. ε is
the coefficient tending to zero with R and ξ bounds the error per
rescaled volume at fixed R as the period increases. -/
def Replacement (W : Window) {R w : ℝ} (K : Cells d L R w)
    (μ η C₁ C₂ Cw ε ξ : ℝ) (q : ℕ) (O : Region d L)
    (π : Law (Region d L)) (p : Pair d L) : Prop :=
  ∃ r : Region d L → Pair d L,
    (∀ I, 0 < π.weight I → preserves R p (r I) I ∧ joinsSea W R μ w (r I) I) ∧
    π.mean (fun I => (r I).excess W R μ Finset.univ) ≤
      π.mean (fun I => p.excess W R μ I + ε * p.q W R (innerStrip d R I)) +
      ξ * vol d R (Finset.univ : Region d L) +
      ∑ z ∈ surfaceCubes d q O, K.price W η C₁ C₂ Cw q p z

end Pair

/-- Proposition 15.1, for surfaces satisfying the stated geometric conditions.
The block count enters the admissibility thresholds only through W.stop / R.
On bounded ranges of s₁ the threshold in R can be chosen uniformly.
The surface constant A, α, the planar threshold δ and the energy
threshold constant C₂ are fixed before the remaining constants. -/
def OneBodyLaw (d : Dim) (α δ A C₂ : ℝ) : Prop :=
  ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ w : ℝ, C₁ ≤ w → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧
  ∃ η₀ : ℝ, 0 < η₀ ∧
  ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ Cw : ℝ, 1000*w ≤ Cw ∧
  ∀ S : ℝ, Cw ≤ S → ∀ ε : ℝ, 0 < ε →
  ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
  ∀ q : ℕ, CorrectPeriod R ρ q → (q:ℝ) / R ∈ Set.Icc Cw S →
  ∀ W : Window, W.α = α → W.δ = δ → R₀ ≤ W.s → (W.stop:ℝ) / R ≤ 1 / R₀ →
  ∀ μ : ℝ, 0 < μ → balanced d R μ W.n W.s →
  ∀ ξ : ℝ, 0 < ξ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
  ∀ K : Cells d L R w, ∀ O : Region d L, ∀ π : Law (Region d L),
    SurfaceLaw d R w A q O π → ∀ p : Pair d L, Pair.Replacement W K μ η C₁ C₂ Cw ε ξ q O π p

end WeakExchange
