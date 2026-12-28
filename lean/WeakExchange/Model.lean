-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardSurface.Model
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The projected model at fixed exchange

The hopping amplitude is one. On a torus the electron number is the number
of sites minus the number of holes. Sending the parameter 4/J to the
projected Hamiltonian gives precisely the exchange J. The two dimensions
in the common definitions allow the contour argument to be used separately
from the dimension-specific estimate for an individual leaf.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open Filter Topology HubbardCoexistence HubbardFerro

/-- Energy per site after subtracting the undoped energy and adding the band-edge shift.
Only L ≥ 4 even and h ≤ L^d enter the limit. -/
def finiteEnergy (d : Dim) (J : ℝ) (L h : ℕ) : ℝ :=
  if _ : L = 0 then 0 else
    haveI : NeZero L := ⟨by assumption⟩
    torusY d L (4 / J) h / (torusSites d L : ℝ)

/-- Canonical sequence of even sides. -/
def side (n : ℕ) : ℕ := 2 * n + 4

/-- A representative limit with rounded hole numbers. The assertion
`HasEnergyLimit` requires convergence along every sequence, including this one. -/
def energy (d : Dim) (J δ : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ =>
    finiteEnergy d J (side n) ⌊δ * (torusSites d (side n) : ℝ)⌋₊)

/-- The thermodynamic limit in Section 1, independent of rounding and of the
sequence of even tori, including the density endpoints. -/
def HasEnergyLimit (d : Dim) (J : ℝ) : Prop :=
  ∀ δ ∈ Set.Icc (0 : ℝ) 1, ∀ L h : ℕ → ℕ,
    (∀ n, IsEvenTorusSize (L n) ∧ h n ≤ torusSites d (L n)) →
    Tendsto L atTop atTop →
    Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 δ) →
    Tendsto (fun n => finiteEnergy d J (L n) (h n)) atTop (𝓝 (energy d J δ))

/-- Chemical potential at the undoped endpoint, as a right derivative. -/
def chemical (d : Dim) (J : ℝ) : ℝ :=
  derivWithin (energy d J) (Set.Ici 0) 0

/-- Candidate endpoints of intervals of linearity through zero. -/
def linearEnds (d : Dim) (J : ℝ) : Set ℝ :=
  {r | r ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ x ∈ Set.Icc (0 : ℝ) r, energy d J x = chemical d J * x}

/-- The supremum in [0,1]. Attainment is a separate assertion in the corollary. -/
def endpoint (d : Dim) (J : ℝ) : ℝ := sSup (linearEnds d J)

/-- The density in Theorem 1.1 at exchange J and relative deficit ν. -/
def cutoff (d : Dim) (J ν : ℝ) : ℝ :=
  (1 - ν) * rhoStarConst d * J ^ (d.toReal / (d.toReal + 2))

/-- Both the derivative and its linear interval are asserted at this J. -/
def AffineAt (d : Dim) (J ν : ℝ) : Prop :=
  HasDerivWithinAt (energy d J) (chemical d J) (Set.Ici 0) 0 ∧
    cutoff d J ν ∈ linearEnds d J

/-- Theorem 1.1 in dimension three. -/
def AffineLaw (d : Dim) : Prop :=
  ∀ ν : ℝ, 0 < ν → ν < 1 → ∃ Jν : ℝ, 0 < Jν ∧
    ∀ J : ℝ, 0 < J → J ≤ Jν → AffineAt d J ν

/-- Corollary 1.2 in dimension three. The largest endpoint really belongs
to the set for all sufficiently small positive exchanges. -/
def LimitingLaw (d : Dim) : Prop :=
  (∀ᶠ J : ℝ in 𝓝[>] 0, IsGreatest (linearEnds d J) (endpoint d J)) ∧
  Tendsto (fun J : ℝ => chemical d J * J ^ (-(2 : ℝ) / (d.toReal + 2)))
    (𝓝[>] 0) (𝓝 (kappaConst d)) ∧
  Tendsto (fun J : ℝ => endpoint d J * J ^ (-d.toReal / (d.toReal + 2)))
    (𝓝[>] 0) (𝓝 (rhoStarConst d))

abbrev State (d : Dim) (L : ℕ) [NeZero L] :=
  Module.End ℂ (Fock (Site d.toNat L × Fin 2))

/-- The q-by-...-by-q half-open lattice cube based at z, with periodic wrap. -/
def cube {D L : ℕ} [NeZero L] (q : ℕ) (z : Site D L) : Finset (Site D L) :=
  Finset.univ.filter fun y => ∀ j, (y j - z j).val < q

/-- Expected fraction of cubes with intermediate hole count. Both endpoints count.
O lists the origins and z translates the entire family at once. -/
def middleFraction (d : Dim) {L : ℕ} [NeZero L] (ρ : State d L) (ν ε ℓ : ℝ)
    (q : ℕ) (O : Finset (Site d.toNat L)) (z : Site d.toNat L) : ℝ :=
  let scale := rhoStarConst d * ℓ ^ d.toNat
  (∑ a ∈ O, ∑ X : Finset (Site d.toNat L), holeSetProb ρ X *
    (if ε * scale ≤ ((X ∩ cube q (a + z)).card : ℝ) ∧
        ((X ∩ cube q (a + z)).card : ℝ) ≤ (1 - ν) * scale then 1 else 0)) / O.card

/-- Theorem 1.3 at fixed positive J. We allow any nonempty family of equal
cubes, in particular every division with the stated bound on the remainder.
The integer side q equals ℓR exactly. The translation may depend on the state. -/
def SpatialAt (d : Dim) (J ν : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (ℓ : ℝ) (q L₀ : ℕ),
    0 < ℓ ∧ 0 < q ∧ ℓ * polaronR d (4 / J) = q ∧ q ≤ L₀ ∧
    ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → L₀ ≤ L →
    ∀ h : ℕ, h ≤ torusSites d L →
      (h : ℝ) ≤ cutoff d J ν * (torusSites d L : ℝ) →
    ∀ ρ : State d L, IsTJGround d L (4 / J) h ρ →
    ∀ O : Finset (Site d.toNat L), O.Nonempty →
      ∃ z : Site d.toNat L, middleFraction d ρ ν ε ℓ q O z ≤ ε

/-- The same threshold controls Theorems 1.1 and 1.3. -/
def JointLaw (d : Dim) : Prop :=
  ∀ ν : ℝ, 0 < ν → ν < 1 → ∃ Jν : ℝ, 0 < Jν ∧
    ∀ J : ℝ, 0 < J → J ≤ Jν → HasEnergyLimit d J ∧ AffineAt d J ν ∧ SpatialAt d J ν

end WeakExchange
