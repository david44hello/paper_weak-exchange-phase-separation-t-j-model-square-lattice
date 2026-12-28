-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Ellipticity
import Mathlib

/-! # Cutting off the rows of a one-body density -/
@[expose] public section
noncomputable section
namespace WeakExchange.Pair
open HubbardCoexistence HubbardFerro
open scoped Matrix ComplexOrder ComplexConjugate

variable {d : Dim} {L : ℕ} [NeZero L] (p : Pair d L)

lemma proj_positive : (spinProjection (d := d) p.Ω p.χ).PosSemidef := by
  have h := p.cap.add p.positive
  unfold Γ at h
  rwa [sub_add_cancel] at h

/-- Each site carries at most one unit of one-body mass. -/
lemma row_mass (x : Sites d L) : ∑ i, (p.Γ (x,i) (x,i)).re ≤ 1 := by
  rw [← p.unit x]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := (Complex.nonneg_iff.mp (p.cap.diag_nonneg (i := (x,i)))).1
  rw [Matrix.sub_apply, Complex.sub_re] at h
  refine (sub_nonneg.mp h).trans ?_
  by_cases hx : x ∈ p.Ω
  · simp [spinProjection, hx, rankOneProj, Complex.sq_norm, Complex.normSq_apply]
  · simp [spinProjection, hx]

lemma row_identity (x : Sites d L) :
    (∑ k : Orb d L, HubbardTexture.sq2 (fun i => p.F (x,i) k)) =
      ∑ i, (p.Γ (x,i) (x,i)).re := by
  unfold HubbardTexture.sq2 Γ
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.mul_apply, Complex.re_sum, Complex.sq_norm, Complex.normSq_apply]

def multiplier (d : Dim) (L : ℕ) (u : Sites d L → ℝ) : Kernel d L :=
  Matrix.diagonal fun i => (u i.1 : ℂ)

lemma multiplier_entry (u : Sites d L → ℝ) (A : Kernel d L) (i j : Orb d L) :
    (multiplier d L u * A * (multiplier d L u)ᴴ) i j =
      (u i.1 : ℂ) * A i j * (u j.1 : ℂ) := by
  simp [multiplier, Matrix.diagonal_mul, Matrix.mul_diagonal]

def remCut (u : Sites d L → ℝ) (x : Sites d L) : ℝ :=
  if u x = 0 then 0 else Real.sqrt (1 - u x ^ 2)

lemma cut_identity (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1) :
    let D := multiplier d L u
    let E := multiplier d L (remCut (d := d) u)
    let P := spinProjection (d := d) p.Ω p.χ
    spinProjection (d := d) (p.Ω.filter fun x => u x ≠ 0) p.χ =
      D * P * Dᴴ + E * P * Eᴴ := by
  dsimp only
  ext i j
  rw [Matrix.add_apply, multiplier_entry, multiplier_entry]
  rcases i with ⟨x,i⟩
  rcases j with ⟨y,j⟩
  by_cases hxy : x = y
  · subst y
    by_cases hz : u x = 0
    · simp [spinProjection, remCut, hz]
    have hsq : (u x : ℂ)^2 + (remCut (d := d) u x : ℂ)^2 = 1 := by
      norm_cast
      rw [remCut, ite_eq_right hz, Real.sq_sqrt (by nlinarith [(hu x).1, (hu x).2])]
      ring
    by_cases hx : x ∈ p.Ω
    · simp only [spinProjection, Finset.mem_filter, hx, ne_eq, hz, not_false_eq_true,
        and_self, Matrix.of_apply, ite_true]
      linear_combination -(rankOneProj (p.χ x) i j) * hsq
    · simp [spinProjection, hx]
  · simp [spinProjection, hxy]

/-- Multiplication by a scalar cutoff preserves the order interval
0 ≤ Γ ≤ P, with the support of P reduced to the nonzero set. -/
def truncate (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1) : Pair d L where
  Ω := p.Ω.filter fun x => u x ≠ 0
  χ := p.χ
  unit := p.unit
  F := multiplier d L u * p.F
  cap := by
    rw [p.cut_identity u hu]
    let D := multiplier d L u
    let E := multiplier d L (remCut (d := d) u)
    have h := (p.cap.mul_mul_conjTranspose_same D).add (p.proj_positive.mul_mul_conjTranspose_same E)
    rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_eq_add_sub] at h
    rw [Matrix.conjTranspose_mul]
    simpa only [D, E, Matrix.mul_assoc] using h

lemma truncate_kernel (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1)
    (i j : Orb d L) :
    (p.truncate u hu).Γ i j = (u i.1 : ℂ) * p.Γ i j * (u j.1 : ℂ) := by
  rw [← multiplier_entry (d := d) u p.Γ i j]
  simp only [Γ, truncate, Matrix.conjTranspose_mul, Matrix.mul_assoc]

end WeakExchange.Pair
