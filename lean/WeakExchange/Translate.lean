-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Model
import Mathlib

/-!
# Translation averaging for Theorem 1.3

A single estimate for a uniformly based cube implies existence of
a common translation for every prescribed nonempty family of cubes.
The translation is chosen for the state, before any occupation is sampled.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardFerro

section Average
variable {V : Type*} [AddGroup V] [Fintype V]

theorem common_translation (O : Finset V) (hO : O.Nonempty) (f : V → ℝ) {ε : ℝ}
    (h : ∑ z, f z ≤ ε * Fintype.card V) :
    ∃ z : V, (∑ a ∈ O, f (a + z)) / O.card ≤ ε := by
  have hp : 0 < (O.card : ℝ) := by exact_mod_cast hO.card_pos
  have havg : ∑ z : V, ∑ a ∈ O, f (a + z) = O.card * ∑ z, f z := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ _a ∈ O, ∑ z, f z := Finset.sum_congr rfl fun a _ => Equiv.sum_comp (Equiv.addLeft a) f
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  by_contra! hbad
  have hstrict : ∑ _z : V, ε * O.card < ∑ z : V, ∑ a ∈ O, f (a + z) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z _ => (lt_div_iff₀ hp).mp (hbad z)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, havg] at hstrict
  linarith only [hstrict, mul_le_mul_of_nonneg_left h hp.le]

/-- The same averaging principle for any boundary layer B, counted
against a fixed expected site occupation r. -/
theorem boundary_translation (B : Finset V) (r : V → ℝ) :
    ∃ z : V, (∑ b ∈ B, r (b + z)) * Fintype.card V ≤ (B.card : ℝ) * ∑ x, r x := by
  by_contra! hbad
  have hstrict := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
    (fun z _ => hbad z)
  have havg : ∑ z : V, ∑ b ∈ B, r (b + z) = B.card * ∑ x, r x := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ _b ∈ B, ∑ x, r x := Finset.sum_congr rfl fun b _ => Equiv.sum_comp (Equiv.addLeft b) r
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, havg] at hstrict
  linarith

end Average

/-- Probability of an intermediate occupation in a single specified cube. -/
def middleProb (d : Dim) {L : ℕ} [NeZero L] (ρ : State d L) (ν ε ℓ : ℝ)
    (q : ℕ) (a : Site d.toNat L) : ℝ :=
  let scale := rhoStarConst d * ℓ ^ d.toNat
  ∑ X : Finset (Site d.toNat L), holeSetProb ρ X *
    (if ε * scale ≤ ((X ∩ cube q a).card : ℝ) ∧
        ((X ∩ cube q a).card : ℝ) ≤ (1 - ν) * scale then 1 else 0)

/-- Translation mean of the single-cube probabilities in the actual state. -/
def meanMiddle (d : Dim) {L : ℕ} [NeZero L] (ρ : State d L) (ν ε ℓ : ℝ)
    (q : ℕ) : ℝ :=
  (∑ a, middleProb d ρ ν ε ℓ q a) / (torusSites d L : ℝ)

theorem translate_of_mean (d : Dim) {L : ℕ} [NeZero L] (ρ : State d L)
    (ν ε ℓ : ℝ) (q : ℕ) (O : Finset (Site d.toNat L)) (hO : O.Nonempty)
    (h : meanMiddle d ρ ν ε ℓ q ≤ ε) :
    ∃ z : Site d.toNat L, middleFraction d ρ ν ε ℓ q O z ≤ ε := by
  have hn : Fintype.card (Site d.toNat L) = torusSites d L := by
    simp [Site, torusSites, ZMod.card]
  have hpos : 0 < (torusSites d L : ℝ) := by rw [← hn]; positivity
  apply common_translation O hO (middleProb d ρ ν ε ℓ q)
  rw [hn]
  exact (div_le_iff₀ hpos).mp h

end WeakExchange
