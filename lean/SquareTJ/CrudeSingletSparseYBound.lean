-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletSparseMean
import Mathlib

/-!
# The bound of `Y_D` for one cell with explicit errors (`SquareTJ.CrudeSinglet.meanY_le`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open SquareTJ.SingletsInside SquareTJ.SingletsMove SquareTJ.SingletsSmallSet
open SquareTJ.Singlets SquareTJ.SingletsGood
open scoped BigOperators Classical

/-- **Section 4.4 for one cell.** `τ` bounds the density of the flipped sites, `ϑ₁` the density of
the bad set `N₀`. -/
theorem meanY_le (hH : HolePaths) (hM : MovePaths) (hCD : CellDense) (hCV : CellVar) :
    ∃ Cm : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (l L₁ L₂ : ℕ), CellSize l L₁ L₂ →
    ∀ (b ν Q : ℕ) (K : Fin 2 → ℕ), 1 ≤ b →
    (∀ a, side L₁ L₂ a ≤ 2 ^ K a) → (∀ a, 2 ^ K a ≤ 2 * side L₁ L₂ a) →
    (∀ a, 4 * ν ≤ 2 ^ K a) → (∀ a, K a + 1 ≤ Q) →
    ∀ (τ ϑ₁ : ℝ), 1 / (l : ℝ) ^ 2 ≤ τ → τ ≤ 1 / 8 → 0 < ϑ₁ → Real.sqrt ϑ₁ ≤ 1 / 42 →
    1 / (l : ℝ) ^ 2 ≤ 17 * Real.sqrt ϑ₁ →
    (∀ v : LabelVertex L₁ L₂, (v.2.card : ℝ) ≤ τ * ((L₁ * L₂ : ℕ) : ℝ) →
      ((badM K ν (starM b Cm v)).card : ℝ) ≤ ϑ₁ * ((L₁ * L₂ : ℕ) : ℝ)) →
    ∀ g : LabelVertex L₁ L₂ → ℂ, CellAmp g →
    (∀ x B, τ * ((L₁ * L₂ : ℕ) : ℝ) < (B.card : ℝ) → g (x, B) = 0) →
    meanY g ≤ C * (l : ℝ) ^ 2 * cellG b τ g +
      C * ((Real.sqrt (17 * Real.sqrt ϑ₁) + Real.sqrt τ) * (l : ℝ) ^ 2 + 1 +
        (l : ℝ) * ν * (Q : ℝ) ^ 3) * labelEdgeKin g := by
  obtain ⟨Cm, C₀, _, hC₀, hcore⟩ := cellY_core
  obtain ⟨C₁, hC₁, hdir⟩ := direct_total_le hH hM
  obtain ⟨Cd, hCd, hdense⟩ := hCD
  obtain ⟨Cv, hCv, hvar⟩ := hCV
  refine ⟨Cm, C₀ + 4 * C₀ * Cd + (80 / 3) * (2 * Cv + 32 + C₁), by positivity, ?_⟩
  intro l L₁ L₂ hs b ν Q K hb hK1 hK2 hν hQ τ ϑ₁ hτl hτ hϑ0 hϑs hϑl hcard g hg hsupp
  have hl3 := hs.three
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
  have hl0 : (0 : ℝ) < l := by linarith
  have hDn : l * l ≤ L₁ * L₂ := Nat.mul_le_mul hs.lo₁ hs.lo₂
  have hDu : L₁ * L₂ ≤ 2 * l * (2 * l) := Nat.mul_le_mul hs.hi₁ hs.hi₂
  have hD0 : 0 < L₁ * L₂ := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hDn
  have hDr : (0 : ℝ) < ((L₁ * L₂ : ℕ) : ℝ) := by exact_mod_cast hD0
  have hDur : ((L₁ * L₂ : ℕ) : ℝ) ≤ 4 * (l : ℝ) ^ 2 := by
    have : ((L₁ * L₂ : ℕ) : ℝ) ≤ ((2 * l * (2 * l) : ℕ) : ℝ) := by exact_mod_cast hDu
    push_cast at this ⊢; linarith
  have hE := edgeKin_nonneg g
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτl
  have hs1 : 0 ≤ Real.sqrt ϑ₁ := Real.sqrt_nonneg _
  have hϑ1 : ϑ₁ ≤ 1 := by
    have := Real.sq_sqrt hϑ0.le
    nlinarith
  set ℬ := Finset.univ.filter (fun B' : Finset (CellPt L₁ L₂) =>
        (B'.card : ℝ) + 1 ≤ τ * ((L₁ * L₂ : ℕ) : ℝ)) with hℬ
  let N₀ : Finset (CellPt L₁ L₂) → Finset (CellPt L₁ L₂) := fun B' => badM K ν (isoBad b B')
  let Ns : LabelVertex L₁ L₂ → Finset (CellPt L₁ L₂) := fun v =>
    if (v.2.card : ℝ) ≤ τ * ((L₁ * L₂ : ℕ) : ℝ) then
      badSetN (badM K ν (starM b Cm v)) (Real.sqrt ϑ₁ * (l : ℝ)) else ∅
  have hsubN : ∀ B', N₀ B' ∪ B' = N₀ B' := by
    intro B'
    refine Finset.union_eq_left.mpr fun y hy => ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hy⟩)⟩
  have hmem : ∀ B' ∈ ℬ, (B'.card : ℝ) + 1 ≤ τ * ((L₁ * L₂ : ℕ) : ℝ) := fun B' h =>
    (Finset.mem_filter.mp h).2
  let x₀ : CellPt L₁ L₂ := (⟨0, by have := hs.lo₁; omega⟩, ⟨0, by have := hs.lo₂; omega⟩)
  have k1 : ∀ B' ∈ ℬ, 4 * (B'.card + 1) ≤ L₁ * L₂ := by
    intro B' h
    have h1 := hmem B' h
    have h2 : (4 : ℝ) * (B'.card + 1) ≤ ((L₁ * L₂ : ℕ) : ℝ) := by nlinarith
    exact_mod_cast h2
  have k2 : ∀ B' ∈ ℬ, ((N₀ B' ∪ B').card : ℝ) ≤ ϑ₁ * ((L₁ * L₂ : ℕ) : ℝ) := by
    intro B' h
    rw [hsubN]
    refine le_trans ?_ (hcard (x₀, B') (by have := hmem B' h; linarith))
    refine Nat.cast_le.mpr (Finset.card_le_card (badM_mono K ν (isoBad_subset_starM fun z hz =>
      ⟨z, Finset.mem_insert_of_mem hz, ?_⟩)))
    simp [cellDist]
  have k3 : ∀ B' ∈ ℬ, ∑ s ∈ Finset.univ \ B', cellMean g B' s = 0 := fun B' _ =>
    sum_cellMean_zero hg B'
  have k4 : ∀ v : LabelVertex L₁ L₂, ((Ns v).card : ℝ) ≤
      17 * Real.sqrt ϑ₁ * ((L₁ * L₂ : ℕ) : ℝ) := by
    intro v
    by_cases h : (v.2.card : ℝ) ≤ τ * ((L₁ * L₂ : ℕ) : ℝ)
    · simp only [Ns, ite_eq_left h]
      exact card_badSetN_le (by omega) hs.lo₁ hs.hi₁ hs.lo₂ hs.hi₂ _ hϑ0 hϑ1 (hcard v h)
    · simp only [Ns, ite_eq_right h, Finset.card_empty, Nat.cast_zero]
      positivity
  have k5 : ∀ B' ∈ ℬ, ∀ v : LabelVertex L₁ L₂, v.2.card = B'.card + 1 →
      (∀ z ∈ B', ∃ w ∈ insert v.1 v.2, cellDist z w ≤ Cm) →
      badSetN (N₀ B' ∪ B') (Real.sqrt ϑ₁ * (l : ℝ)) ⊆ Ns v := by
    intro B' h v hv hz
    have h1 : (v.2.card : ℝ) ≤ τ * ((L₁ * L₂ : ℕ) : ℝ) := by
      rw [hv, Nat.cast_add, Nat.cast_one]; exact hmem B' h
    simp only [Ns, ite_eq_left h1]
    rw [hsubN]
    exact badSetN_mono (badM_mono K ν (isoBad_subset_starM hz)) _
  have hmain := hcore l L₁ L₂ hl3 hs.lo₁ hs.hi₁ hs.lo₂ hs.hi₂ ϑ₁ (17 * Real.sqrt ϑ₁) hϑ0 hϑs hϑl
    (by linarith) ℬ k1 g N₀ Ns (fun B' => cellM g B' 1) (fun B' => cellM g B' 0) k2 k3 k4 k5
  have hY : meanY g = ∑ B' ∈ ℬ, ∑ s ∈ Finset.univ \ B', ‖cellMean g B' s‖ ^ 2 := by
    rw [mean_sum_eq]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun B' _ hB' => ?_
    refine Finset.sum_eq_zero fun s hs' => ?_
    have h1 : τ * ((L₁ * L₂ : ℕ) : ℝ) < (B'.card : ℝ) + 1 := by
      by_contra hc
      exact hB' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hc⟩)
    have h2 : τ * ((L₁ * L₂ : ℕ) : ℝ) < ((insert s B').card : ℝ) := by
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hs').2, Nat.cast_add, Nat.cast_one]
      exact h1
    have h3 : cellMean g B' s = 0 := by
      unfold cellMean
      simp only [hsupp _ _ h2, Finset.sum_const_zero, mul_zero]
    rw [h3]; simp
  have hdirB := hdir l L₁ L₂ hs b ν Q K hb hK1 hK2 hν hQ τ (Real.sqrt ϑ₁ * (l : ℝ)) g
  have hextra : ∑ B : Finset (CellPt L₁ L₂), (B.card : ℝ) *
      ∑ x ∈ Finset.univ \ B, ‖g (x, B)‖ ^ 2 ≤ 4 * (l : ℝ) ^ 2 * (Cd * (l : ℝ) ^ 2 * labelEdgeKin g) :=
    (card_weight_le hD0).trans (mul_le_mul hDur (hdense l L₁ L₂ hs g hg) (by
      unfold cellSing
      exact Finset.sum_nonneg fun B _ => add_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity)) (by positivity))
  have hV := (hvar l L₁ L₂ hs τ hτl (by linarith) g (fun x B h => hg.off x B (Or.inl h)) hsupp).2
  have hV' : varB g ≤ Cv * Real.sqrt τ * (l : ℝ) ^ 2 * labelEdgeKin g := hV
  rw [hY]
  refine hmain.trans ?_
  have t1 : C₀ / (l : ℝ) ^ 6 * ∑ B : Finset (CellPt L₁ L₂), (B.card : ℝ) *
      ∑ x ∈ Finset.univ \ B, ‖g (x, B)‖ ^ 2 ≤ 4 * C₀ * Cd * labelEdgeKin g := by
    calc _ ≤ C₀ / (l : ℝ) ^ 6 * (4 * (l : ℝ) ^ 2 * (Cd * (l : ℝ) ^ 2 * labelEdgeKin g)) :=
          mul_le_mul_of_nonneg_left hextra (by positivity)
      _ = (4 * C₀ * Cd * labelEdgeKin g) / (l : ℝ) ^ 2 := by field_simp
      _ ≤ 4 * C₀ * Cd * labelEdgeKin g :=
          div_le_self (by positivity) (one_le_pow₀ hl1)
  have t2 : (80 / 3 : ℝ) * ∑ B' ∈ ℬ, (1 / ((L₁ * L₂ : ℕ) : ℝ)) *
        ∑ s ∈ Finset.univ \ badSetN (N₀ B' ∪ B') (Real.sqrt ϑ₁ * (l : ℝ)),
          ∑ s' ∈ Finset.univ \ badSetN (N₀ B' ∪ B') (Real.sqrt ϑ₁ * (l : ℝ)),
            (if DirectPair (Finset.univ \ (N₀ B' ∪ B')) s s' then
              let s'' : CellPt L₁ L₂ := (s.1, s'.2)
              ‖cellMean g B' s - cellM g B' 1 s‖ ^ 2 + ‖cellM g B' 1 s - cellM g B' 1 s''‖ ^ 2 +
                ‖cellM g B' 1 s'' - cellM g B' 0 s''‖ ^ 2 +
                ‖cellM g B' 0 s'' - cellM g B' 0 s'‖ ^ 2 +
                ‖cellM g B' 0 s' - cellMean g B' s'‖ ^ 2 else 0) ≤
      (80 / 3) * (2 * (Cv * Real.sqrt τ * (l : ℝ) ^ 2 * labelEdgeKin g) +
        32 * (l : ℝ) ^ 2 * cellG b τ g +
        C₁ * (1 + (l : ℝ) * ν * (Q : ℝ) ^ 3) * labelEdgeKin g) :=
    mul_le_mul_of_nonneg_left (hdirB.trans (by linarith)) (by norm_num)
  refine (add_le_add (add_le_add le_rfl t1) t2).trans ?_
  have hG0 : 0 ≤ cellG b τ g := by
    unfold cellG
    refine Finset.sum_nonneg fun _ _ => ?_
    split_ifs
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    · exact le_rfl
  set A := Real.sqrt (17 * Real.sqrt ϑ₁)
  set T := Real.sqrt τ
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  set E := labelEdgeKin g
  set G := cellG b τ g
  set W := (l : ℝ) * ν * (Q : ℝ) ^ 3
  have hW : 0 ≤ W := by positivity
  set z := (l : ℝ) ^ 2
  have hz : 0 < z := by positivity
  have p1 : 0 ≤ z * G := by positivity
  have p2 : 0 ≤ A * z * E := by positivity
  have p3 : 0 ≤ T * z * E := by positivity
  have p4 : 0 ≤ W * E := by positivity
  have e : (C₀ + 4 * C₀ * Cd + (80 / 3) * (2 * Cv + 32 + C₁)) * z * G +
      (C₀ + 4 * C₀ * Cd + (80 / 3) * (2 * Cv + 32 + C₁)) * ((A + T) * z + 1 + W) * E -
      (C₀ * A * z * E + 4 * C₀ * Cd * E +
        (80 / 3) * (2 * (Cv * T * z * E) + 32 * z * G + C₁ * (1 + W) * E)) =
      (C₀ + 4 * C₀ * Cd + (80 / 3) * (2 * Cv + C₁)) * (z * G) +
      (4 * C₀ * Cd + (80 / 3) * (2 * Cv + 32 + C₁)) * (A * z * E) +
      (C₀ + 4 * C₀ * Cd + (80 / 3) * (32 + C₁)) * (T * z * E) +
      (C₀ + (80 / 3) * (2 * Cv + 32)) * E +
      (C₀ + 4 * C₀ * Cd + (80 / 3) * (2 * Cv + 32)) * (W * E) := by ring
  have : 0 ≤ (C₀ + 4 * C₀ * Cd + (80 / 3) * (2 * Cv + C₁)) * (z * G) +
      (4 * C₀ * Cd + (80 / 3) * (2 * Cv + 32 + C₁)) * (A * z * E) +
      (C₀ + 4 * C₀ * Cd + (80 / 3) * (32 + C₁)) * (T * z * E) +
      (C₀ + (80 / 3) * (2 * Cv + 32)) * E +
      (C₀ + 4 * C₀ * Cd + (80 / 3) * (2 * Cv + 32)) * (W * E) := by positivity
  linarith

end SquareTJ.CrudeSinglet
