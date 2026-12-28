-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.KernelTails
public import WeakExchange.CellBudgetDefect
import Mathlib

/-! # Unit distance layers for the localized spectral estimates -/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails
open HubbardCoexistence HubbardFerro

variable {d : Dim} {R : ℝ} {A : Finset (Lattice d)}

def layer (R : ℝ) (A : Finset (Lattice d)) (x : Lattice d) : ℕ :=
  ⌊(latSetDist x A : ℝ) / R⌋₊

lemma layer_le (hR : 0 < R) (x : Lattice d) {y : Lattice d} (hy : y ∈ A) :
    (layer R A x:ℝ) ≤ rescaledDist R y x := by
  refine (Nat.floor_le (by positivity : 0 ≤ (latSetDist x A:ℝ)/R)).trans ?_
  rw [rescaledDist_symm]
  apply div_le_div_of_nonneg_right _ hR.le
  have hA : A.Nonempty := ⟨y,hy⟩
  unfold latSetDist
  rw [dite_eq_left hA]
  refine (Nat.cast_le.mpr (Finset.inf'_le _ hy)).trans ?_
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup Finset.univ (fin_d_nonempty d)
    (fun i => (x i - y i).natAbs)
  rw [he, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => ((x i - y i:ℤ):ℝ)^2)
    (fun _ _ => sq_nonneg _) hj)

lemma layer_distance (hR : 0 < R) (hA : A.Nonempty) {S : Finset (Lattice d)}
    (hS : S.Nonempty) {j : ℕ} (hj : ∀ x ∈ S, layer R A x = j) :
    (j:ℝ) ≤ rescaledSetDist (d := d) R (A : Set (Lattice d)) (S : Set (Lattice d)) := by
  obtain ⟨a,ha⟩ := hA
  obtain ⟨z,hz⟩ := hS
  refine le_csInf ⟨_,(a,z),⟨ha,hz⟩,rfl⟩ ?_
  rintro _ ⟨⟨y,x⟩,⟨hy,hx⟩,rfl⟩
  rw [← hj x hx]
  exact layer_le hR x hy

lemma layer_weight (hR : 0 < R) {j : ℕ} {x : Lattice d} (hj : layer R A x = j) :
    1 ≤ (2*(1+(j:ℝ))) ^ (4*d.toNat) * latWeight R A x := by
  have h : 1 + (latSetDist x A:ℝ) / R ≤ 2*(1+(j:ℝ)) := by
    have hlt := Nat.lt_floor_add_one ((latSetDist x A:ℝ)/R)
    rw [← hj]
    unfold layer
    linarith [Nat.cast_nonneg (α := ℝ) ⌊(latSetDist x A:ℝ)/R⌋₊]
  have hp : 0 < 1 + (latSetDist x A:ℝ)/R := by positivity
  unfold latWeight
  rw [Real.rpow_neg hp.le, ← Nat.cast_ofNat (R := ℝ) (n := 4),
    ← Nat.cast_mul, Real.rpow_natCast, ← div_eq_mul_inv,one_le_div (by positivity)]
  exact pow_le_pow_left₀ hp.le h _

/-- The remainder after paying for the volume weight is square summable,
with a finite bound independent of the set and the mesh. -/
lemma layer_sum_le (S : Finset ℕ) :
    ∑ j ∈ S, (1 + (j:ℝ))⁻¹ ^ 2 ≤ 2 := by
  have hstep (j : ℕ) : (1 + (j:ℝ))⁻¹ ^ 2 ≤
      2 * ((1 + (j:ℝ))⁻¹ - (1 + ((j+1:ℕ):ℝ))⁻¹) := by
    push_cast
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hsub : S ⊆ Finset.range (S.sup id + 1) :=
    fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans ?_
  refine (Finset.sum_le_sum (fun j _ => hstep j)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_range_sub' (fun j => (1+(j:ℝ))⁻¹)]
  simp
  linarith [show 0 ≤ (1 + ((S.sup id + 1:ℕ):ℝ))⁻¹ by positivity]

end WeakExchange.Tails
