-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradDefs
public import WeakExchange.NearSurface
import Mathlib

/-!
# Four long steps between two near points (`CrudeGradSteps`)

A difference between two points at a distance of at most `2ρ` is a sum of four differences along
the axes, each over a distance between `ρ` and `5ρ`: too far and then back, in each direction.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open WeakExchange CellSurface
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

variable {L : ℕ} [NeZero L]

/-- A difference of two small numbers on the circle, shifted by `3ρ`, is a number between `ρ` and
`5ρ`. -/
lemma shift_coord {ρ : ℕ} {s t : ZMod L} (hs : CellSurface.coordDist 0 s ≤ ρ)
    (ht : CellSurface.coordDist 0 t ≤ ρ) :
    ∃ n : ℕ, ρ ≤ n ∧ n ≤ 5 * ρ ∧ (n : ZMod L) = t - s + ((3 * ρ : ℕ) : ZMod L) := by
  have hsmall {u : ZMod L} (hu : CellSurface.coordDist 0 u ≤ ρ) :
      ∃ k : ℕ, k ≤ ρ ∧ (u = (k : ZMod L) ∨ u = -(k : ZMod L)) := by
    unfold CellSurface.coordDist at hu
    rw [zero_sub] at hu
    rcases min_le_iff.mp hu with h | h
    · refine ⟨(-u).val, h, .inr ?_⟩
      rw [ZMod.natCast_zmod_val, neg_neg]
    · refine ⟨L - (-u).val, h, .inl ?_⟩
      rw [Nat.cast_sub (ZMod.val_lt (-u)).le, ZMod.natCast_self, ZMod.natCast_zmod_val]
      ring
  obtain ⟨j, hj, hj'⟩ := hsmall hs
  obtain ⟨k, hk, hk'⟩ := hsmall ht
  rcases hj' with rfl | rfl <;> rcases hk' with rfl | rfl
  · refine ⟨3 * ρ + k - j, by omega, by omega, ?_⟩
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  · refine ⟨3 * ρ - k - j, by omega, by omega, ?_⟩
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  · refine ⟨3 * ρ + k + j, by omega, by omega, ?_⟩
    push_cast; ring
  · refine ⟨3 * ρ + j - k, by omega, by omega, ?_⟩
    rw [Nat.cast_sub (by omega)]; push_cast; ring

omit [NeZero L] in
lemma coord_le {ρ : ℕ} {v : Sites .d2 L} (h : torusMaxDist 0 v ≤ ρ) (j : Fin Dim.d2.toNat) :
    CellSurface.coordDist 0 (v j) ≤ ρ :=
  (CellSurface.coordDist_le_torusMaxDist (0 : Sites .d2 L) v j).trans h

/-- The sum over `X` of a difference between two near points, by four differences along the axes. -/
lemma four_steps {D : Sites .d2 L → Sites .d2 L → ℝ} (X : Region .d2 L) {ρ : ℕ}
    (hD : ∀ z₀ z₁ z₂ z₃ z₄, D z₀ z₄ ≤ 4 * (D z₀ z₁ + D z₁ z₂ + D z₂ z₃ + D z₃ z₄))
    (hsymm : ∀ x y, D x y = D y x) {G : ℝ}
    (hG : ∀ n : ℕ, ρ ≤ n → n ≤ 5 * ρ → ∀ (a : Fin Dim.d2.toNat) (v : Sites .d2 L),
      torusMaxDist 0 v ≤ ρ → ∑ x ∈ X, D (x + v + axis a n) (x + v) ≤ G)
    {v w : Sites .d2 L} (hv : torusMaxDist 0 v ≤ ρ) (hw : torusMaxDist 0 w ≤ ρ) :
    ∑ x ∈ X, D (x + v) (x + w) ≤ 16 * G := by
  let i0 : Fin Dim.d2.toNat := (0 : Fin 2)
  let i1 : Fin Dim.d2.toNat := (1 : Fin 2)
  have hcases (j : Fin Dim.d2.toNat) : j = i0 ∨ j = i1 := by
    change Fin 2 at j
    fin_cases j
    · exact .inl rfl
    · exact .inr rfl
  have h01 : i0 ≠ i1 := (by decide : (0 : Fin 2) ≠ 1)
  obtain ⟨n₀, a1, a2, a3⟩ := shift_coord (coord_le hv i0) (coord_le hw i0)
  obtain ⟨n₁, b1, b2, b3⟩ := shift_coord (coord_le hv i1) (coord_le hw i1)
  -- the corner between `v` and `w`
  let u : Sites .d2 L := fun j => if j = i0 then w j else v j
  have hu : torusMaxDist 0 u ≤ ρ := by
    refine (CellSurface.torusMaxDist_le_iff_coordDist _ _ _).mpr fun j => ?_
    simp only [u]
    split_ifs
    · exact coord_le hw j
    · exact coord_le hv j
  have e1 : v + axis i0 n₀ = u + axis i0 (3 * ρ) := by
    funext j
    rcases hcases j with rfl | rfl
    · simp only [u, axis, Pi.add_apply, Pi.single_eq_same, ite_true, a3]; ring
    · simp only [u, axis, Pi.add_apply, Pi.single_eq_of_ne h01.symm, ite_eq_right h01.symm]
  have e2 : u + axis i1 n₁ = w + axis i1 (3 * ρ) := by
    funext j
    rcases hcases j with rfl | rfl
    · simp only [u, axis, Pi.add_apply, Pi.single_eq_of_ne h01, ite_true]
    · simp only [u, axis, Pi.add_apply, Pi.single_eq_same, ite_eq_right h01.symm, b3]; ring
  have hpt (x : Sites .d2 L) : D (x + v) (x + w) ≤
      4 * (D (x + v + axis i0 n₀) (x + v) + D (x + u + axis i0 (3 * ρ)) (x + u) +
        D (x + u + axis i1 n₁) (x + u) + D (x + w + axis i1 (3 * ρ)) (x + w)) := by
    have h := hD (x + v) (x + v + axis i0 n₀) (x + u) (x + u + axis i1 n₁) (x + w)
    rw [hsymm (x + v) (x + v + axis i0 n₀), hsymm (x + u) (x + u + axis i1 n₁)] at h
    have g1 : x + v + axis i0 n₀ = x + u + axis i0 (3 * ρ) := by rw [add_assoc, e1, ← add_assoc]
    have g2 : x + u + axis i1 n₁ = x + w + axis i1 (3 * ρ) := by rw [add_assoc, e2, ← add_assoc]
    rw [← g1, ← g2]
    exact h
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib]
  have h1 := hG n₀ a1 a2 i0 v hv
  have h2 := hG (3 * ρ) (by omega) (by omega) i0 u hu
  have h3 := hG n₁ b1 b2 i1 u hu
  have h4 := hG (3 * ρ) (by omega) (by omega) i1 w hw
  linarith

/-- The double sum over a box around each point of `X`. -/
lemma box_sum {D : Sites .d2 L → Sites .d2 L → ℝ} (X : Region .d2 L) {ρ : ℕ} (hρ : 1 ≤ ρ)
    (hD : ∀ z₀ z₁ z₂ z₃ z₄, D z₀ z₄ ≤ 4 * (D z₀ z₁ + D z₁ z₂ + D z₂ z₃ + D z₃ z₄))
    (hsymm : ∀ x y, D x y = D y x) {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ n : ℕ, ρ ≤ n → n ≤ 5 * ρ → ∀ (a : Fin Dim.d2.toNat) (v : Sites .d2 L),
      torusMaxDist 0 v ≤ ρ → ∑ x ∈ X, D (x + v + axis a n) (x + v) ≤ G) :
    ∑ x ∈ X, ∑ z ∈ Finset.univ.filter (fun z : Sites .d2 L => (torusMaxDist x z : ℝ) < ρ),
      ∑ z' ∈ Finset.univ.filter (fun z : Sites .d2 L => (torusMaxDist x z : ℝ) < ρ), D z z' ≤
      1296 * (ρ : ℝ) ^ 4 * G := by
  have hρ' : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  let B := NearSurface.torusBall .d2 L (ρ : ℝ)
  have hB : (B.card : ℝ) ≤ 9 * (ρ : ℝ) ^ 2 := by
    have h := NearSurface.torusBall_card_le (d := .d2) (L := L) hρ'
    have h2 : ((3 : ℝ) ^ (Dim.d2).toNat) * (ρ : ℝ) ^ (Dim.d2).toNat = 9 * (ρ : ℝ) ^ 2 := by
      norm_num [Dim.toNat]
    exact h.trans h2.le
  have hmem {v : Sites .d2 L} (hv : v ∈ B) : torusMaxDist 0 v ≤ ρ := by
    have h := (Finset.mem_filter.mp hv).2
    have h' : torusMaxDist (0 : Sites .d2 L) v < ρ := by exact_mod_cast h
    exact h'.le
  calc _ = ∑ x ∈ X, ∑ v ∈ B, ∑ w ∈ B, D (x + v) (x + w) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [NearSurface.sum_filter_torusMaxDist_lt_eq x (ρ : ℝ) fun z => ∑ z' ∈ Finset.univ.filter
          (fun z : Sites .d2 L => (torusMaxDist x z : ℝ) < ρ), D z z']
        refine Finset.sum_congr rfl fun v _ => ?_
        exact NearSurface.sum_filter_torusMaxDist_lt_eq x (ρ : ℝ) fun z' => D (x + v) z'
    _ = ∑ v ∈ B, ∑ w ∈ B, ∑ x ∈ X, D (x + v) (x + w) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_comm
    _ ≤ ∑ _v ∈ B, ∑ _w ∈ B, 16 * G := Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw =>
        four_steps X hD hsymm hG (hmem hv) (hmem hw)
    _ = (B.card : ℝ) * (B.card : ℝ) * (16 * G) := by simp; ring
    _ ≤ (9 * (ρ : ℝ) ^ 2) * (9 * (ρ : ℝ) ^ 2) * (16 * G) := by gcongr
    _ = _ := by ring

end SquareTJ.CrudeGrad
