-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyLaw
public import WeakExchange.AbsorbHot
import Mathlib

/-! # From real two-hole estimates to Euclidean-valued waves on enlarged cubes -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney
open scoped ComplexConjugate

variable {d : Dim} {L kc l : ℕ} [NeZero L] {ς : ℝ} {I : Region d L}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]


section RealCoordinates

variable {H β : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype β]
    (J : H →ₗᵢ[ℝ] EuclideanSpace ℝ β) (ψ : TJConf (Sites d L) → H)

def coord (i : β) (η : TJConf (Sites d L)) := J (ψ η) i

omit [NeZero L] in
lemma sum_coord_norm (η : TJConf (Sites d L)) :
    ∑ i, ‖coord J ψ i η‖ ^ 2 = ‖ψ η‖ ^ 2 := by
  unfold coord
  rw [← EuclideanSpace.norm_sq_eq,J.norm_map]

lemma sum_coord_kinetic (U : Region d L) :
    ∑ i, kinetic d U (coord J ψ i) = kinetic d U ψ := by
  unfold kinetic
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨x,y⟩ := e
  dsimp only
  unfold ordCost
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hx : η x = none
  · by_cases hy : η y = none
    · simp only [hx,hy,↓reduceIte,sum_coord_norm]
    · simp only [hx,hy,↓reduceIte,← Finset.mul_sum,coord]
      rw [← J.norm_map (ψ (swapAt x y η) - holeSign (stdSign _) x y η • ψ η),
        EuclideanSpace.norm_sq_eq]
      simp [map_sub,map_smul]
  · simp [hx]

lemma sum_coord_mass (U : Region d L) :
    ∑ i, occupation d U (coord J ψ i) = occupation d U ψ := by
  unfold occupation
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,sum_coord_norm]

lemma sum_coord_nsq : ∑ i, nsq (coord J ψ i) = nsq ψ := by
  unfold nsq
  rw [Finset.sum_comm]
  simp only [sum_coord_norm]

end RealCoordinates

def occC (d : Dim) : ℝ := (Absorb.occupation_cube_eps d zero_lt_one).choose
def occR (d : Dim) : ℝ := (Absorb.occupation_cube_eps d zero_lt_one).choose_spec.choose

lemma occC_pos (d : Dim) : 0 < occC d :=
  (Absorb.occupation_cube_eps d zero_lt_one).choose_spec.choose_spec.1

lemma occR_ge (d : Dim) : 1 ≤ occR d :=
  (Absorb.occupation_cube_eps d zero_lt_one).choose_spec.choose_spec.2.1

variable {R : ℝ} {q : ℕ} {z : Sites d L}

theorem occupation_cube {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (hL : 3 ≤ L) (hqL : q ≤ L) (hR : occR d ≤ R)
    (hs : 1 ≤ (q:ℝ)/R) (z : Sites d L) (ψ : TJConf (Sites d L) → H) :
    occupation d (cube q z) ψ ≤ R^2 * kinetic d (cube q z) ψ +
      occC d * ((q:ℝ)/R)^d.toNat * nsq ψ := by
  let J := (stdOrthonormalBasis ℝ H).repr.toLinearIsometry
  have hb := (Absorb.occupation_cube_eps d zero_lt_one).choose_spec.choose_spec.2.2
    hL hqL hR hs z
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hb (coord J ψ i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_coord_kinetic, sum_coord_mass,
    sum_coord_nsq] at hh
  rw [one_mul] at hh
  exact hh

/-- This uses the kinetic energy on exactly `enlarged`. -/
theorem occupation_enlarged {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (hL : 3 ≤ L) (hq : 0 < q) (hqL : q ∣ L)
    (hz : z ∈ corners d L q) (hR : occR d ≤ R) (hs : 1 ≤ (q:ℝ)/R)
    (ψ : TJConf (Sites d L) → H) :
    occupation d (enlarged d L q z) ψ ≤ (3:ℝ)^d.toNat *
      (R^2 * kinetic d (enlarged d L q z) ψ + occC d * ((q:ℝ)/R)^d.toNat * nsq ψ) := by
  rw [Absorb.enlarged_eq_nearCube_one hq hqL hz]
  let S := neighborhood d q 1 z
  let U := Absorb.nearCube d L q 1 z
  let D := R^2 * kinetic d U ψ + occC d * ((q:ℝ)/R)^d.toNat * nsq ψ
  have hD : 0 ≤ D := add_nonneg (mul_nonneg (sq_nonneg _) (kinetic_nonneg ..))
    (mul_nonneg (mul_nonneg (occC_pos d).le (pow_nonneg (by linarith) _)) (nsq_nonneg _))
  have dis : (S : Set (Sites d L)).PairwiseDisjoint (cube q) := by
    intro x hx y hy hne
    exact disjoint_cube_of_ne_corners hqL (Absorb.neighborhood_subset_corners hqL hz hx)
      (Absorb.neighborhood_subset_corners hqL hz hy) hne
  calc
    _ = ∑ a ∈ S, occupation d (cube q a) ψ := by
      simp only [occupation_eq_sum_siteWt, Absorb.nearCube]
      exact Finset.sum_biUnion dis
    _ ≤ ∑ _a ∈ S, D := by
      refine Finset.sum_le_sum fun a ha => ?_
      have h := occupation_cube hL (Nat.le_of_dvd (NeZero.pos L) hqL) hR hs a ψ
      exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (kinetic_mono
        (Finset.subset_biUnion_of_mem (cube q) ha) ψ) (sq_nonneg _)) le_rfl)
    _ ≤ (3:ℝ)^d.toNat * D := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast
        (neighborhood_card (d := d) (L := L) (q := q) (r := 1) z)) hD

end WeakExchange.CrudeApply
