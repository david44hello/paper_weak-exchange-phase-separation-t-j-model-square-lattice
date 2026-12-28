-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Singlets
import Mathlib

/-!
# Proposition 4.1 (`h:prop:singlets`): the good places of Section 4.4 in one cell

Everything here concerns one rectangular cell `D = [0, L₁) × [0, L₂)` with `3 ≤ l ≤ L₁, L₂ ≤ 2 l`
(or `1 ≤ l`), and arbitrary complex numbers on it. No state occurs.

Proved here:
1. `badSetN` (definition): `N(B')` is `M = N₀(B') ∪ B'` together with every row and column that
   contains more than `√ϑ₁ · l` sites of `M`.
2. `card_badSetN_le`: `|N(B')| ≤ 17 √ϑ₁ · |D|`.
3. `direct_pair_density_ge_half`: for `T₀ = D \ M`, `T = D \ N(B')`, and
   `Direct s s' ↔ (s.1, s'.2) ∈ T₀`, if `√ϑ₁ ≤ 1 / 42`, then every pair `s, s' ∈ T` has at least
   `|T| / 2` points `s° ∈ T` with `Direct s s° ∧ Direct s° s'`.
4. `cell_Y_decomp_direct`: for one `B'`, the sum of `‖a s‖²` is at most a sum over the pairs
   with a point in `N(B')` plus a sum over the direct pairs.
5. `prop_4_1_singlets_cell_Y`: 1 to 4 together with Lemmas 4.3 and 4.4, summed over `B'`.

Hypotheses of 5: `|N₀(B') ∪ B'| ≤ ϑ₁ |D|`, small sets `N*` as in Lemma 4.4, `4 (|B'| + 1) ≤ |D|`,
and that the means `a_{B'}` have the sum zero.

Missing from Proposition 4.1: the bound `Y_D ≤ C l² (G_D + δ k_D)`. The sum over the direct pairs
is not estimated, the functions `m1`, `m2` in it are arbitrary, and `G_D` does not occur. The edge
energy of `g` is not compared with `k_D`. The sum over cells and holes, the cut-off `χ` and the
remainder `𝒳` do not occur either.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.SingletsGood

open SquareTJ.SingletsInside SquareTJ.SingletsMove SquareTJ.SingletsSmallSet SquareTJ.Singlets
open scoped BigOperators Classical

section GoodPlaces

variable {L₁ L₂ : ℕ}

/-- A column `c : Fin L₁` is bad for `M ⊆ D` at threshold `τ` if strictly more than `τ` sites of
`M` lie in column `c`. -/
def isBadCol (M : Finset (CellPt L₁ L₂)) (τ : ℝ) (c : Fin L₁) : Prop :=
  τ < ((M.filter fun p => p.1 = c).card : ℝ)

/-- A row `r : Fin L₂` is bad for `M ⊆ D` at threshold `τ` if strictly more than `τ` sites of
`M` lie in row `r`. -/
def isBadRow (M : Finset (CellPt L₁ L₂)) (τ : ℝ) (r : Fin L₂) : Prop :=
  τ < ((M.filter fun p => p.2 = r).card : ℝ)

/-- Markov bound on the number of bad columns: `|{c | |M ∩ col_c| > τ}| * τ ≤ |M|`. -/
lemma card_badCols_mul_le (M : Finset (CellPt L₁ L₂)) {τ : ℝ} (_hτ : 0 < τ) :
    ((Finset.univ.filter fun c : Fin L₁ => isBadCol M τ c).card : ℝ) * τ ≤ (M.card : ℝ) := by
  classical
  let B := Finset.univ.filter fun c : Fin L₁ => isBadCol M τ c
  have h1 : (B.card : ℝ) * τ ≤ ∑ c ∈ B, ((M.filter fun p => p.1 = c).card : ℝ) := by
    calc (B.card : ℝ) * τ = ∑ _c ∈ B, τ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ B, ((M.filter fun p => p.1 = c).card : ℝ) := by
          refine Finset.sum_le_sum fun c hc => le_of_lt (Finset.mem_filter.mp hc).2
  have h2 : ∑ c ∈ B, ((M.filter fun p => p.1 = c).card : ℝ) ≤
      ∑ c : Fin L₁, ((M.filter fun p => p.1 = c).card : ℝ) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
  have h3 : ∑ c : Fin L₁, (M.filter fun p => p.1 = c).card = M.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp
    · intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
      rw [← (Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]
  have h3r : ∑ c : Fin L₁, ((M.filter fun p => p.1 = c).card : ℝ) = (M.card : ℝ) := by
    exact_mod_cast h3
  linarith

/-- Markov bound on the number of bad rows: `|{r | |M ∩ row_r| > τ}| * τ ≤ |M|`. -/
lemma card_badRows_mul_le (M : Finset (CellPt L₁ L₂)) {τ : ℝ} (_hτ : 0 < τ) :
    ((Finset.univ.filter fun r : Fin L₂ => isBadRow M τ r).card : ℝ) * τ ≤ (M.card : ℝ) := by
  classical
  let B := Finset.univ.filter fun r : Fin L₂ => isBadRow M τ r
  have h1 : (B.card : ℝ) * τ ≤ ∑ r ∈ B, ((M.filter fun p => p.2 = r).card : ℝ) := by
    calc (B.card : ℝ) * τ = ∑ _r ∈ B, τ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ B, ((M.filter fun p => p.2 = r).card : ℝ) := by
          refine Finset.sum_le_sum fun r hr => le_of_lt (Finset.mem_filter.mp hr).2
  have h2 : ∑ r ∈ B, ((M.filter fun p => p.2 = r).card : ℝ) ≤
      ∑ r : Fin L₂, ((M.filter fun p => p.2 = r).card : ℝ) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
  have h3 : ∑ r : Fin L₂, (M.filter fun p => p.2 = r).card = M.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp
    · intro r₁ _ r₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
      rw [← (Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]
  have h3r : ∑ r : Fin L₂, ((M.filter fun p => p.2 = r).card : ℝ) = (M.card : ℝ) := by
    exact_mod_cast h3
  linarith

/-- Enlarged bad set `N(B')`: union of `M = N₀(B') ∪ B'` with all bad columns and bad rows
at threshold `τ = √ϑ₁ · l`. -/
noncomputable def badSetN (M : Finset (CellPt L₁ L₂)) (τ : ℝ) : Finset (CellPt L₁ L₂) := by
  classical
  exact Finset.univ.filter fun p => p ∈ M ∨ isBadCol M τ p.1 ∨ isBadRow M τ p.2

/-- **Cardinality bound for `N(B')` (Section 4.4)**:
if `l ≤ L₁, L₂ ≤ 2 l` (`l ≥ 1`), `0 < ϑ₁ ≤ 1`, and `|M| ≤ ϑ₁ * |D|`, then
`|badSetN M (√ϑ₁ * l)| ≤ 17 * √ϑ₁ * |D|`. -/
theorem card_badSetN_le {l : ℕ} (hl : 1 ≤ l)
    (hL₁lo : l ≤ L₁) (hL₁hi : L₁ ≤ 2 * l) (hL₂lo : l ≤ L₂) (hL₂hi : L₂ ≤ 2 * l)
    (M : Finset (CellPt L₁ L₂)) {ϑ₁ : ℝ} (hϑ0 : 0 < ϑ₁) (hϑ1 : ϑ₁ ≤ 1)
    (hM : (M.card : ℝ) ≤ ϑ₁ * ((L₁ * L₂ : ℕ) : ℝ)) :
    ((badSetN M (Real.sqrt ϑ₁ * (l : ℝ))).card : ℝ) ≤
      17 * Real.sqrt ϑ₁ * ((L₁ * L₂ : ℕ) : ℝ) := by
  classical
  let s := Real.sqrt ϑ₁
  let τ := s * (l : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hϑ0
  have hs_le1 : s ≤ 1 := by
    have : Real.sqrt ϑ₁ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hϑ1
    simpa [s] using this
  have hs_sq : s ^ 2 = ϑ₁ := Real.sq_sqrt hϑ0.le
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hτ_pos : 0 < τ := mul_pos hs_pos hl_pos
  have hD_eq : ((L₁ * L₂ : ℕ) : ℝ) = (L₁ : ℝ) * (L₂ : ℝ) := by push_cast; rfl
  have hL₁_hi : (L₁ : ℝ) ≤ 2 * (l : ℝ) := by exact_mod_cast hL₁hi
  have hL₂_hi : (L₂ : ℝ) ≤ 2 * (l : ℝ) := by exact_mod_cast hL₂hi
  have hL₁_lo : (l : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hL₁lo
  have hL₂_lo : (l : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast hL₂lo
  let BC := Finset.univ.filter fun c : Fin L₁ => isBadCol M τ c
  let BR := Finset.univ.filter fun r : Fin L₂ => isBadRow M τ r
  have hsub : badSetN M τ ⊆ M ∪ (BC ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ BR) := by
    intro p hp
    unfold badSetN at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_univ, true_and, and_true,
      BC, BR, Finset.mem_filter]
    rcases hp with h | h | h
    · left; left; exact h
    · left; right; exact h
    · right; exact h
  have hcard_nat : (badSetN M τ).card ≤
      M.card + BC.card * L₂ + L₁ * BR.card := by
    calc (badSetN M τ).card
        ≤ (M ∪ (BC ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ BR)).card := Finset.card_le_card hsub
      _ ≤ (M ∪ (BC ×ˢ Finset.univ)).card + (Finset.univ ×ˢ BR).card := Finset.card_union_le _ _
      _ ≤ M.card + (BC ×ˢ Finset.univ).card + (Finset.univ ×ˢ BR).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = M.card + BC.card * L₂ + L₁ * BR.card := by
          simp [Finset.card_product, Fintype.card_fin]
  have hcard : ((badSetN M τ).card : ℝ) ≤
      (M.card : ℝ) + (BC.card : ℝ) * (L₂ : ℝ) + (L₁ : ℝ) * (BR.card : ℝ) := by
    exact_mod_cast hcard_nat
  have hBC : (BC.card : ℝ) * τ ≤ ϑ₁ * ((L₁ : ℝ) * (L₂ : ℝ)) := by
    calc (BC.card : ℝ) * τ ≤ (M.card : ℝ) := card_badCols_mul_le M hτ_pos
      _ ≤ ϑ₁ * ((L₁ * L₂ : ℕ) : ℝ) := hM
      _ = ϑ₁ * ((L₁ : ℝ) * (L₂ : ℝ)) := by rw [hD_eq]
  have hBR : (BR.card : ℝ) * τ ≤ ϑ₁ * ((L₁ : ℝ) * (L₂ : ℝ)) := by
    calc (BR.card : ℝ) * τ ≤ (M.card : ℝ) := card_badRows_mul_le M hτ_pos
      _ ≤ ϑ₁ * ((L₁ * L₂ : ℕ) : ℝ) := hM
      _ = ϑ₁ * ((L₁ : ℝ) * (L₂ : ℝ)) := by rw [hD_eq]
  have hBC_le : (BC.card : ℝ) * (L₂ : ℝ) ≤ 8 * s * ((L₁ : ℝ) * (L₂ : ℝ)) := by
    have h1 : (BC.card : ℝ) ≤ ϑ₁ * ((L₁ : ℝ) * (L₂ : ℝ)) / τ := (le_div_iff₀ hτ_pos).mpr hBC
    have h2 : ϑ₁ * ((L₁ : ℝ) * (L₂ : ℝ)) / τ = s * ((L₁ : ℝ) * (L₂ : ℝ)) / (l : ℝ) := by
      dsimp only [τ]; rw [← hs_sq]; field_simp [hs_pos.ne', hl_pos.ne']
    have h3 : (BC.card : ℝ) * (L₂ : ℝ) ≤ (s * ((L₁ : ℝ) * (L₂ : ℝ)) / (l : ℝ)) * (L₂ : ℝ) :=
      mul_le_mul_of_nonneg_right (h1.trans_eq h2) (Nat.cast_nonneg _)
    have h4 : (s * ((L₁ : ℝ) * (L₂ : ℝ)) / (l : ℝ)) * (L₂ : ℝ) ≤
        2 * s * ((L₁ : ℝ) * (L₂ : ℝ)) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hl_pos]
      have hnn : 0 ≤ s * ((L₁ : ℝ) * (L₂ : ℝ)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hL₂_hi hnn]
    linarith [h3, h4, show 0 ≤ s * ((L₁ : ℝ) * (L₂ : ℝ)) by positivity]
  have hBR_le : (L₁ : ℝ) * (BR.card : ℝ) ≤ 8 * s * ((L₁ : ℝ) * (L₂ : ℝ)) := by
    have h1 : (BR.card : ℝ) ≤ ϑ₁ * ((L₁ : ℝ) * (L₂ : ℝ)) / τ := (le_div_iff₀ hτ_pos).mpr hBR
    have h2 : ϑ₁ * ((L₁ : ℝ) * (L₂ : ℝ)) / τ = s * ((L₁ : ℝ) * (L₂ : ℝ)) / (l : ℝ) := by
      dsimp only [τ]; rw [← hs_sq]; field_simp [hs_pos.ne', hl_pos.ne']
    have h3 : (L₁ : ℝ) * (BR.card : ℝ) ≤ (L₁ : ℝ) * (s * ((L₁ : ℝ) * (L₂ : ℝ)) / (l : ℝ)) :=
      mul_le_mul_of_nonneg_left (h1.trans_eq h2) (Nat.cast_nonneg _)
    have h4 : (L₁ : ℝ) * (s * ((L₁ : ℝ) * (L₂ : ℝ)) / (l : ℝ)) ≤
        2 * s * ((L₁ : ℝ) * (L₂ : ℝ)) := by
      rw [mul_div_assoc', div_le_iff₀ hl_pos]
      have hnn : 0 ≤ s * ((L₁ : ℝ) * (L₂ : ℝ)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hL₁_hi hnn]
    linarith [h3, h4, show 0 ≤ s * ((L₁ : ℝ) * (L₂ : ℝ)) by positivity]
  have hM_le : (M.card : ℝ) ≤ s * ((L₁ : ℝ) * (L₂ : ℝ)) := by
    have hϑs : ϑ₁ ≤ s := by nlinarith [hs_sq, hs_le1, hs_pos]
    calc (M.card : ℝ) ≤ ϑ₁ * ((L₁ * L₂ : ℕ) : ℝ) := hM
      _ = ϑ₁ * ((L₁ : ℝ) * (L₂ : ℝ)) := by rw [hD_eq]
      _ ≤ s * ((L₁ : ℝ) * (L₂ : ℝ)) := mul_le_mul_of_nonneg_right hϑs (by positivity)
  rw [hD_eq]
  linarith

/-- Direct-pair relation of Section 4.4: `(s, s')` is direct for `T₀` iff the corner `(s.1, s'.2)`
lies in `T₀` (i.e. on the column of `s` and row of `s'`). -/
def DirectPair (T₀ : Finset (CellPt L₁ L₂)) (s s' : CellPt L₁ L₂) : Prop :=
  (s.1, s'.2) ∈ T₀

instance (T₀ : Finset (CellPt L₁ L₂)) : DecidableRel (DirectPair T₀) := fun s s' => by
  unfold DirectPair; infer_instance

/-- **Direct-pair density lemma (Section 4.4)**:
for `M = N₀(B') ∪ B'` with `|M| ≤ ϑ₁ |D|`, `T₀ = D \ M`, and `T = D \ badSetN M (√ϑ₁ · l)`,
whenever `√ϑ₁ ≤ 1 / 42` (`0 < ϑ₁`), every pair `s, s' ∈ T` admits at least `|T| / 2`
intermediate sites `s° ∈ T` such that `DirectPair T₀ s s° ∧ DirectPair T₀ s° s'`. -/
theorem direct_pair_density_ge_half {l : ℕ} (hl : 1 ≤ l)
    (hL₁lo : l ≤ L₁) (hL₁hi : L₁ ≤ 2 * l) (hL₂lo : l ≤ L₂) (hL₂hi : L₂ ≤ 2 * l)
    (M : Finset (CellPt L₁ L₂)) {ϑ₁ : ℝ} (hϑ0 : 0 < ϑ₁) (hϑ_small : Real.sqrt ϑ₁ ≤ 1 / 42)
    (hM : (M.card : ℝ) ≤ ϑ₁ * ((L₁ * L₂ : ℕ) : ℝ)) :
    let T₀ := Finset.univ \ M
    let T := Finset.univ \ badSetN M (Real.sqrt ϑ₁ * (l : ℝ))
    ∀ s ∈ T, ∀ s' ∈ T,
      (T.card : ℝ) / 2 ≤
        ((T.filter fun s0 => DirectPair T₀ s s0 ∧ DirectPair T₀ s0 s').card : ℝ) := by
  classical
  intro T₀ T s hs s' hs'
  let s_rt := Real.sqrt ϑ₁
  let τ := s_rt * (l : ℝ)
  have hϑ1 : ϑ₁ ≤ 1 := by
    have h1 : s_rt ≤ 1 := hϑ_small.trans (by norm_num)
    have hsq := Real.sq_sqrt hϑ0.le
    nlinarith [Real.sqrt_nonneg ϑ₁]
  have hN_le := card_badSetN_le hl hL₁lo hL₁hi hL₂lo hL₂hi M hϑ0 hϑ1 hM
  have hs_notN : s ∉ badSetN M τ := (Finset.mem_sdiff.mp hs).2
  have hs'_notN : s' ∉ badSetN M τ := (Finset.mem_sdiff.mp hs').2
  have hcol_s : ((M.filter fun p => p.1 = s.1).card : ℝ) ≤ τ := by
    by_contra hgt
    push Not at hgt
    apply hs_notN
    unfold badSetN
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr (Or.inl hgt)
  have hrow_s' : ((M.filter fun p => p.2 = s'.2).card : ℝ) ≤ τ := by
    by_contra hgt
    push Not at hgt
    apply hs'_notN
    unfold badSetN
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr hgt)
  -- Count sites `s0 ∈ T` that fail `DirectPair T₀ s s0` or `DirectPair T₀ s0 s'`
  let Bad1 := T.filter fun s0 => ¬ DirectPair T₀ s s0
  let Bad2 := T.filter fun s0 => ¬ DirectPair T₀ s0 s'
  let Good := T.filter fun s0 => DirectPair T₀ s s0 ∧ DirectPair T₀ s0 s'
  have hT_split : T.card ≤ Good.card + Bad1.card + Bad2.card := by
    have hsub : T ⊆ Good ∪ Bad1 ∪ Bad2 := by
      intro x hx
      simp only [Finset.mem_union, Good, Bad1, Bad2, Finset.mem_filter]
      by_cases h1 : DirectPair T₀ s x
      · by_cases h2 : DirectPair T₀ x s'
        · left; left; exact ⟨hx, h1, h2⟩
        · right; exact ⟨hx, h2⟩
      · left; right; exact ⟨hx, h1⟩
    calc T.card ≤ (Good ∪ Bad1 ∪ Bad2).card := Finset.card_le_card hsub
      _ ≤ (Good ∪ Bad1).card + Bad2.card := Finset.card_union_le _ _
      _ ≤ Good.card + Bad1.card + Bad2.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  -- `Bad1 ⊆ univ ×ˢ {r | (s.1, r) ∈ M}` has cardinality `≤ L₁ * |M ∩ col(s.1)|`
  have hBad1 : (Bad1.card : ℝ) ≤ (L₁ : ℝ) * τ := by
    let Rbad := Finset.univ.filter fun r : Fin L₂ => (s.1, r) ∈ M
    have hsub : Bad1 ⊆ Finset.univ ×ˢ Rbad := by
      intro x hx
      simp only [Bad1, Finset.mem_filter, DirectPair, T₀, Finset.mem_sdiff, Finset.mem_univ,
        true_and, not_not] at hx
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Rbad, Finset.mem_filter]
      exact hx.2
    have hRcard : Rbad.card ≤ (M.filter fun p => p.1 = s.1).card := by
      refine Finset.card_le_card_of_injOn (fun r => (s.1, r)) ?_ ?_
      · intro r hr
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2, rfl⟩
      · intro r₁ _ r₂ _ h
        exact Prod.mk.inj h |>.2
    have hnat : Bad1.card ≤ L₁ * (M.filter fun p => p.1 = s.1).card := by
      calc Bad1.card ≤ (Finset.univ ×ˢ Rbad).card := Finset.card_le_card hsub
        _ = L₁ * Rbad.card := by simp [Finset.card_product, Fintype.card_fin]
        _ ≤ L₁ * (M.filter fun p => p.1 = s.1).card := Nat.mul_le_mul_left _ hRcard
    have hr : (Bad1.card : ℝ) ≤ (L₁ : ℝ) * ((M.filter fun p => p.1 = s.1).card : ℝ) := by
      exact_mod_cast hnat
    exact hr.trans (mul_le_mul_of_nonneg_left hcol_s (Nat.cast_nonneg _))
  -- `Bad2 ⊆ {c | (c, s'.2) ∈ M} ×ˢ univ` has cardinality `≤ |M ∩ row(s'.2)| * L₂`
  have hBad2 : (Bad2.card : ℝ) ≤ τ * (L₂ : ℝ) := by
    let Cbad := Finset.univ.filter fun c : Fin L₁ => (c, s'.2) ∈ M
    have hsub : Bad2 ⊆ Cbad ×ˢ Finset.univ := by
      intro x hx
      simp only [Bad2, Finset.mem_filter, DirectPair, T₀, Finset.mem_sdiff, Finset.mem_univ,
        true_and, not_not] at hx
      simp only [Finset.mem_product, Finset.mem_univ, and_true, Cbad, Finset.mem_filter]
      exact ⟨trivial, hx.2⟩
    have hCcard : Cbad.card ≤ (M.filter fun p => p.2 = s'.2).card := by
      refine Finset.card_le_card_of_injOn (fun c => (c, s'.2)) ?_ ?_
      · intro c hc
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2, rfl⟩
      · intro c₁ _ c₂ _ h
        exact Prod.mk.inj h |>.1
    have hnat : Bad2.card ≤ (M.filter fun p => p.2 = s'.2).card * L₂ := by
      calc Bad2.card ≤ (Cbad ×ˢ Finset.univ).card := Finset.card_le_card hsub
        _ = Cbad.card * L₂ := by simp [Finset.card_product, Fintype.card_fin]
        _ ≤ (M.filter fun p => p.2 = s'.2).card * L₂ := Nat.mul_le_mul_right _ hCcard
    have hr : (Bad2.card : ℝ) ≤ ((M.filter fun p => p.2 = s'.2).card : ℝ) * (L₂ : ℝ) := by
      exact_mod_cast hnat
    exact hr.trans (mul_le_mul_of_nonneg_right hrow_s' (Nat.cast_nonneg _))
  have hL₁_lo : (l : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hL₁lo
  have hL₂_lo : (l : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast hL₂lo
  have hD_eq : ((L₁ * L₂ : ℕ) : ℝ) = (L₁ : ℝ) * (L₂ : ℝ) := by push_cast; rfl
  have hB12 : (Bad1.card : ℝ) + (Bad2.card : ℝ) ≤ 2 * s_rt * ((L₁ * L₂ : ℕ) : ℝ) := by
    have h1 : (L₁ : ℝ) * τ ≤ s_rt * ((L₁ : ℝ) * (L₂ : ℝ)) := by
      dsimp only [τ]
      have hnn : 0 ≤ s_rt * (L₁ : ℝ) := mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left hL₂_lo hnn]
    have h2 : τ * (L₂ : ℝ) ≤ s_rt * ((L₁ : ℝ) * (L₂ : ℝ)) := by
      dsimp only [τ]
      have hnn : 0 ≤ s_rt * (L₂ : ℝ) := mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left hL₁_lo hnn]
    rw [hD_eq]; linarith
  have hT_card_eq : (T.card : ℝ) + ((badSetN M τ).card : ℝ) = ((L₁ * L₂ : ℕ) : ℝ) := by
    have hdisj : Disjoint T (badSetN M τ) :=
      Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2
    have hunion : T ∪ badSetN M τ = Finset.univ := by
      ext x; simp only [T, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    have hnat : T.card + (badSetN M τ).card = L₁ * L₂ := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast hnat
  have hT_lower : (1 - 17 * s_rt) * ((L₁ * L₂ : ℕ) : ℝ) ≤ (T.card : ℝ) := by linarith
  have hD_nn : (0 : ℝ) ≤ ((L₁ * L₂ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hbad_le_halfT : (Bad1.card : ℝ) + (Bad2.card : ℝ) ≤ (T.card : ℝ) / 2 := by
    have hcoef : 2 * s_rt ≤ (1 - 17 * s_rt) / 2 := by linarith [hϑ_small]
    have hstep := mul_le_mul_of_nonneg_right hcoef hD_nn
    linarith [hB12, hT_lower, hstep]
  have hT_split_r : (T.card : ℝ) ≤ (Good.card : ℝ) + (Bad1.card : ℝ) + (Bad2.card : ℝ) := by
    exact_mod_cast hT_split
  linarith

/-- **The decomposition of Section 4.4 for one set `B'`**:
for a single `B'` with `a_{B'}` zero-mean on `D \ B'`, combining:
* `sum_sq_eq_half_sum_diff_sq` (Equation `(4.4)`),
* `direct_pair_density_ge_half` + `direct_pair_sum_le` (direct-pair reduction on `T`),
* `norm_five_term_sq_le` (the 5-term decomposition through `m^1(s), m^1(s''), m^2(s''), m^2(s')`),
splits `∑_{s ∈ D \ B'} ‖a s‖²` cleanly into the bad-pair sum plus
`20 / |D \ B'|` times the sum of the five direct-pair terms. The functions `m1`, `m2` are
arbitrary, and neither of the two sums is estimated here. -/
theorem cell_Y_decomp_direct {l : ℕ} (hl : 1 ≤ l)
    (hL₁lo : l ≤ L₁) (hL₁hi : L₁ ≤ 2 * l) (hL₂lo : l ≤ L₂) (hL₂hi : L₂ ≤ 2 * l)
    (B' N₀ : Finset (CellPt L₁ L₂)) {ϑ₁ : ℝ} (hϑ0 : 0 < ϑ₁) (hϑ_small : Real.sqrt ϑ₁ ≤ 1 / 42)
    (hM : ((N₀ ∪ B').card : ℝ) ≤ ϑ₁ * ((L₁ * L₂ : ℕ) : ℝ))
    (a m1 m2 : CellPt L₁ L₂ → ℂ)
    (hzero : ∑ s ∈ (Finset.univ \ B'), a s = 0) :
    let S := Finset.univ \ B'
    let M := N₀ ∪ B'
    let T₀ := Finset.univ \ M
    let N := badSetN M (Real.sqrt ϑ₁ * (l : ℝ))
    let T := Finset.univ \ N
    ∑ s ∈ S, ‖a s‖ ^ 2 ≤
      (1 / (S.card : ℝ)) * (∑ s ∈ S ∩ N, ∑ s' ∈ S, ‖a s - a s'‖ ^ 2) +
      (20 / (S.card : ℝ)) *
        (∑ s ∈ T, ∑ s' ∈ T, if DirectPair T₀ s s' then
          let s'' : CellPt L₁ L₂ := (s.1, s'.2)
          ‖a s - m1 s‖ ^ 2 + ‖m1 s - m1 s''‖ ^ 2 + ‖m1 s'' - m2 s''‖ ^ 2 +
            ‖m2 s'' - m2 s'‖ ^ 2 + ‖m2 s' - a s'‖ ^ 2
        else 0) := by
  classical
  intro S M T₀ N T
  have hϑ1 : ϑ₁ ≤ 1 := by
    have h1 : Real.sqrt ϑ₁ ≤ 1 := hϑ_small.trans (by norm_num)
    have hsq := Real.sq_sqrt hϑ0.le
    nlinarith [Real.sqrt_nonneg ϑ₁]
  have hB'_sub_M : B' ⊆ M := Finset.subset_union_right
  have hM_sub_N : M ⊆ N := by
    intro p hp; unfold N badSetN; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hp⟩
  have hT_sub_S : T ⊆ S := by
    intro p hp
    simp only [T, S, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp ⊢
    exact fun hB => hp (hM_sub_N (hB'_sub_M hB))
  have hD_pos : (0 : ℝ) < ((L₁ * L₂ : ℕ) : ℝ) := by
    have : 0 < L₁ * L₂ := Nat.mul_pos (by omega) (by omega)
    exact Nat.cast_pos.mpr this
  have hN_le := card_badSetN_le hl hL₁lo hL₁hi hL₂lo hL₂hi M hϑ0 hϑ1 hM
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hB_univ : B' = Finset.univ := by
      ext p; simp only [Finset.mem_univ, iff_true]
      by_contra hnot
      have : p ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    have hM_card : ((L₁ * L₂ : ℕ) : ℝ) ≤ (M.card : ℝ) := by
      have h1 : (Finset.univ : Finset (CellPt L₁ L₂)).card ≤ M.card := by
        rw [← hB_univ]; exact Finset.card_le_card hB'_sub_M
      have h2 : (Finset.univ : Finset (CellPt L₁ L₂)).card = L₁ * L₂ := by
        simp [Fintype.card_prod, Fintype.card_fin]
      rw [h2] at h1; exact_mod_cast h1
    have hϑ_lt1 : ϑ₁ < 1 := by
      have hsq := Real.sq_sqrt hϑ0.le
      nlinarith [hϑ_small, Real.sqrt_nonneg ϑ₁]
    nlinarith
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  rw [sum_sq_eq_half_sum_diff_sq S hS_ne a hzero]
  -- Split `S × S` into `(S ∩ N) × S`, `S × (S ∩ N)`, and `T × T`
  have hsplit_SS : ∑ s ∈ S, ∑ s' ∈ S, ‖a s - a s'‖ ^ 2 ≤
      2 * (∑ s ∈ S ∩ N, ∑ s' ∈ S, ‖a s - a s'‖ ^ 2) +
      ∑ s ∈ T, ∑ s' ∈ T, ‖a s - a s'‖ ^ 2 := by
    have hS_eq : S = (S ∩ N) ∪ T := by
      ext p
      simp only [S, T, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      constructor
      · intro hnotB
        by_cases hN : p ∈ N
        · exact Or.inl ⟨hnotB, hN⟩
        · exact Or.inr hN
      · rintro (⟨hnotB, _⟩ | hnotN)
        · exact hnotB
        · exact fun hB => hnotN (hM_sub_N (hB'_sub_M hB))
    have hdisj : Disjoint (S ∩ N) T := Finset.disjoint_left.mpr fun p hp₁ hp₂ =>
      (Finset.mem_sdiff.mp hp₂).2 (Finset.mem_inter.mp hp₁).2
    have hstep1 : ∑ s ∈ S, ∑ s' ∈ S, ‖a s - a s'‖ ^ 2 =
        (∑ s ∈ S ∩ N, ∑ s' ∈ S, ‖a s - a s'‖ ^ 2) +
        (∑ s ∈ T, ∑ s' ∈ S, ‖a s - a s'‖ ^ 2) := by
      have h := Finset.sum_union hdisj (f := fun s => ∑ s' ∈ S, ‖a s - a s'‖ ^ 2)
      rwa [← hS_eq] at h
    have hstep2 : ∑ s ∈ T, ∑ s' ∈ S, ‖a s - a s'‖ ^ 2 =
        (∑ s ∈ T, ∑ s' ∈ S ∩ N, ‖a s - a s'‖ ^ 2) +
        (∑ s ∈ T, ∑ s' ∈ T, ‖a s - a s'‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h := Finset.sum_union hdisj (f := fun s' => ‖a s - a s'‖ ^ 2)
      rwa [← hS_eq] at h
    have hsym : ∑ s ∈ T, ∑ s' ∈ S ∩ N, ‖a s - a s'‖ ^ 2 ≤
        ∑ s' ∈ S ∩ N, ∑ s ∈ S, ‖a s' - a s‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun s' _ => ?_
      have heq : ∑ s ∈ T, ‖a s - a s'‖ ^ 2 = ∑ s ∈ T, ‖a s' - a s‖ ^ 2 :=
        Finset.sum_congr rfl fun s _ => by rw [norm_sub_rev]
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hT_sub_S fun _ _ _ => sq_nonneg _
    linarith
  have hmid := direct_pair_density_ge_half hl hL₁lo hL₁hi hL₂lo hL₂hi M hϑ0 hϑ_small hM
  have hdir := direct_pair_sum_le T (DirectPair T₀) hmid a
  have hfive : ∑ s ∈ T, ∑ s' ∈ T, (if DirectPair T₀ s s' then ‖a s - a s'‖ ^ 2 else 0) ≤
      5 * ∑ s ∈ T, ∑ s' ∈ T, if DirectPair T₀ s s' then
        let s'' : CellPt L₁ L₂ := (s.1, s'.2)
        ‖a s - m1 s‖ ^ 2 + ‖m1 s - m1 s''‖ ^ 2 + ‖m1 s'' - m2 s''‖ ^ 2 +
          ‖m2 s'' - m2 s'‖ ^ 2 + ‖m2 s' - a s'‖ ^ 2
      else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s' _ => ?_
    split_ifs
    · dsimp only
      have hdecomp : a s - a s' = (a s - m1 s) + (m1 s - m1 (s.1, s'.2)) +
          (m1 (s.1, s'.2) - m2 (s.1, s'.2)) + (m2 (s.1, s'.2) - m2 s') + (m2 s' - a s') := by ring
      rw [hdecomp]
      exact norm_five_term_sq_le _ _ _ _ _
    · simp
  have hcomb : ∑ s ∈ S, ∑ s' ∈ S, ‖a s - a s'‖ ^ 2 ≤
      2 * (∑ s ∈ S ∩ N, ∑ s' ∈ S, ‖a s - a s'‖ ^ 2) +
      40 * (∑ s ∈ T, ∑ s' ∈ T, if DirectPair T₀ s s' then
        let s'' : CellPt L₁ L₂ := (s.1, s'.2)
        ‖a s - m1 s‖ ^ 2 + ‖m1 s - m1 s''‖ ^ 2 + ‖m1 s'' - m2 s''‖ ^ 2 +
          ‖m2 s'' - m2 s'‖ ^ 2 + ‖m2 s' - a s'‖ ^ 2
      else 0) := by linarith [hsplit_SS, hdir, hfive]
  have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 1 / (2 * (S.card : ℝ)) by positivity)
  refine hmul.trans (le_of_eq ?_)
  field_simp [hS_pos.ne']
  ring

/-- **A step of Proposition 4.1 (`h:prop:singlets`), for one cell and an arbitrary function `g`**:
combines Lemma 4.3 (`lemma_4_3_move`), Lemma 4.4 (`lemma_4_4_smallset`) and the decomposition
`cell_Y_decomp_direct` on a rectangular cell `D = [0, L₁) × [0, L₂)` (`3 ≤ l ≤ L₁, L₂ ≤ 2 l`), for
`g : LabelVertex L₁ L₂ → ℂ` and a family `ℬ` of sets with `4 * (|B'| + 1) ≤ |D|`.

Conclusion: `Y_D = ∑_{B' ∈ ℬ} ∑_{s ∈ D \ B'} ‖cellMean g B' s‖²` is at most
`C * √ϑ_star * l² * labelEdgeKin g + C * l⁻⁶ * ∑_B |B| ∑_{x ∉ B} ‖g(x,B)‖² + (80/3) * S`,
where `S` is the sum over the direct pairs, with two arbitrary functions `m1`, `m2`.
That the means `cellMean g B'` have the sum zero is a hypothesis. `S` is not estimated, so this
is not Proposition 4.1. -/
theorem prop_4_1_singlets_cell_Y :
    ∃ C_move : ℕ, ∃ C : ℝ, 1 ≤ C_move ∧ 0 < C ∧
      ∀ (l L₁ L₂ : ℕ), 3 ≤ l → l ≤ L₁ → L₁ ≤ 2 * l → l ≤ L₂ → L₂ ≤ 2 * l →
      ∀ (ϑ₁ ϑ_star : ℝ), 0 < ϑ₁ → Real.sqrt ϑ₁ ≤ 1 / 42 →
        (1 : ℝ) / (l : ℝ) ^ 2 ≤ ϑ_star → ϑ_star ≤ 1 →
      ∀ (ℬ : Finset (Finset (CellPt L₁ L₂))),
        (∀ B' ∈ ℬ, 4 * (B'.card + 1) ≤ L₁ * L₂) →
      ∀ (g : LabelVertex L₁ L₂ → ℂ)
        (N₀ : Finset (CellPt L₁ L₂) → Finset (CellPt L₁ L₂))
        (Nstar : LabelVertex L₁ L₂ → Finset (CellPt L₁ L₂))
        (m1 m2 : Finset (CellPt L₁ L₂) → CellPt L₁ L₂ → ℂ),
        (∀ B' ∈ ℬ, ((N₀ B' ∪ B').card : ℝ) ≤ ϑ₁ * ((L₁ * L₂ : ℕ) : ℝ)) →
        (∀ B' ∈ ℬ, ∑ s ∈ Finset.univ \ B', cellMean g B' s = 0) →
        (∀ v : LabelVertex L₁ L₂, ((Nstar v).card : ℝ) ≤ ϑ_star * ((L₁ * L₂ : ℕ) : ℝ)) →
        (∀ B' ∈ ℬ, ∀ v : LabelVertex L₁ L₂,
          (∀ b ∈ B', ∃ w ∈ insert v.1 v.2, cellDist b w ≤ C_move) →
          badSetN (N₀ B' ∪ B') (Real.sqrt ϑ₁ * (l : ℝ)) ⊆ Nstar v) →
        ∑ B' ∈ ℬ, ∑ s ∈ Finset.univ \ B', ‖cellMean g B' s‖ ^ 2 ≤
          C * Real.sqrt ϑ_star * (l : ℝ) ^ 2 * labelEdgeKin g +
          C / (l : ℝ) ^ 6 *
            ∑ B : Finset (CellPt L₁ L₂), (B.card : ℝ) *
              ∑ x ∈ Finset.univ \ B, ‖g (x, B)‖ ^ 2 +
          (80 / 3 : ℝ) * ∑ B' ∈ ℬ,
            let M := N₀ B' ∪ B'
            let T₀ := Finset.univ \ M
            let T := Finset.univ \ badSetN M (Real.sqrt ϑ₁ * (l : ℝ))
            (1 / ((L₁ * L₂ : ℕ) : ℝ)) *
              ∑ s ∈ T, ∑ s' ∈ T, if DirectPair T₀ s s' then
                let s'' : CellPt L₁ L₂ := (s.1, s'.2)
                ‖cellMean g B' s - m1 B' s‖ ^ 2 +
                  ‖m1 B' s - m1 B' s''‖ ^ 2 +
                  ‖m1 B' s'' - m2 B' s''‖ ^ 2 +
                  ‖m2 B' s'' - m2 B' s'‖ ^ 2 +
                  ‖m2 B' s' - cellMean g B' s'‖ ^ 2
              else 0 := by
  classical
  obtain ⟨C_move, hCm, hmove⟩ := lemma_4_3_move
  obtain ⟨C₄, hC₄, hsmall⟩ := lemma_4_4_smallset C_move hCm
  refine ⟨C_move, (4 / 3 : ℝ) * C₄, hCm, by positivity, ?_⟩
  intro l L₁ L₂ hl hL₁lo hL₁hi hL₂lo hL₂hi ϑ₁ ϑ_star hϑ0 hϑ_sm hϑs_lo hϑs_hi
    ℬ hℬ g N₀ Nstar m1 m2 hM hzero hNstar hNcov
  have hD_pos : (0 : ℝ) < ((L₁ * L₂ : ℕ) : ℝ) := by
    have : 0 < L₁ * L₂ := Nat.mul_pos (by omega) (by omega)
    exact Nat.cast_pos.mpr this
  -- Extract the moving-spin path family `P x s s' B'` from Lemma 4.3 (`lemma_4_3_move`)
  have hP_exists : ∀ (x s s' : CellPt L₁ L₂),
      ∃ P : Finset (CellPt L₁ L₂) → List (LabelVertex L₁ L₂),
        x ≠ s → x ≠ s' → s ≠ s' →
        (∀ B' : Finset (CellPt L₁ L₂), x ∉ B' → s ∉ B' → s' ∉ B' →
          IsLabelPath (x, insert s B') (x, insert s' B') (P B') ∧
          (pathEdges (P B')).length ≤ C_move * l ∧
          (∀ v ∈ P B', NearSeg (C_move : ℝ) x s' v.1 ∨ NearSeg (C_move : ℝ) s' s v.1) ∧
          (∀ v ∈ P B', ∀ b ∈ B', ∃ w ∈ insert v.1 v.2, cellDist b w ≤ C_move)) ∧
        (∀ e : LabelVertex L₁ L₂ × LabelVertex L₁ L₂,
          ((Finset.univ.filter fun B' : Finset (CellPt L₁ L₂) =>
            x ∉ B' ∧ s ∉ B' ∧ s' ∉ B' ∧ e ∈ pathEdges (P B')).card) ≤ C_move) := by
    intro x s s'
    by_cases h : x ≠ s ∧ x ≠ s' ∧ s ≠ s'
    · obtain ⟨P, hP1, hP2⟩ := hmove l L₁ L₂ hl hL₁lo hL₁hi hL₂lo hL₂hi x s s' h.1 h.2.1 h.2.2
      exact ⟨P, fun _ _ _ => ⟨hP1, hP2⟩⟩
    · refine ⟨fun _ => [], fun h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim⟩
  choose P hP using hP_exists
  let N : Finset (CellPt L₁ L₂) → Finset (CellPt L₁ L₂) :=
    fun B' => (Finset.univ \ B') ∩ badSetN (N₀ B' ∪ B') (Real.sqrt ϑ₁ * (l : ℝ))
  -- Apply Lemma 4.4 (`lemma_4_4_smallset`) to `N` and `Nstar`
  have hbad_sum :
      ∑ B' ∈ ℬ, (1 / ((L₁ * L₂ : ℕ) : ℝ)) *
        ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
          ‖cellMean g B' s - cellMean g B' s'‖ ^ 2 ≤
        C₄ * Real.sqrt ϑ_star * (l : ℝ) ^ 2 * labelEdgeKin g +
        C₄ / (l : ℝ) ^ 6 *
          ∑ B : Finset (CellPt L₁ L₂), (B.card : ℝ) *
            ∑ x ∈ Finset.univ \ B, ‖g (x, B)‖ ^ 2 := by
    refine hsmall l L₁ L₂ hl hL₁lo hL₁hi hL₂lo hL₂hi ϑ_star hϑs_lo hϑs_hi ℬ hℬ g P N Nstar
      (fun B' _ => Finset.inter_subset_left) hNstar ?_
    intro x s s' hxs hxs' hss'
    obtain ⟨hP1, hP2⟩ := hP x s s' hxs hxs' hss'
    refine ⟨?_, ?_⟩
    · intro B' hB' hx hs hs'
      obtain ⟨hp1, hp2, hp3, hp4⟩ := hP1 B' hx hs hs'
      refine ⟨hp1, hp2, hp3, fun v hv => ?_⟩
      exact Finset.inter_subset_right.trans (hNcov B' hB' v (hp4 v hv))
    · intro e
      have hle : ((ℬ.filter fun B' =>
            x ∉ B' ∧ s ∉ B' ∧ s' ∉ B' ∧ e ∈ pathEdges (P x s s' B')).card) ≤
          ((Finset.univ.filter fun B' : Finset (CellPt L₁ L₂) =>
            x ∉ B' ∧ s ∉ B' ∧ s' ∉ B' ∧ e ∈ pathEdges (P x s s' B')).card) := by
        refine Finset.card_le_card fun B' hB' => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB' ⊢
        exact hB'.2
      have hP2e := hP2 e
      convert hle.trans hP2e using 2
  -- Pointwise cell decomposition for each `B' ∈ ℬ` using `cell_Y_decomp_direct`
  have hper_B : ∀ B' ∈ ℬ,
      ∑ s ∈ Finset.univ \ B', ‖cellMean g B' s‖ ^ 2 ≤
        (4 / 3 : ℝ) * ((1 / ((L₁ * L₂ : ℕ) : ℝ)) *
          ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
            ‖cellMean g B' s - cellMean g B' s'‖ ^ 2) +
        (80 / 3 : ℝ) *
          (let M := N₀ B' ∪ B'
           let T₀ := Finset.univ \ M
           let T := Finset.univ \ badSetN M (Real.sqrt ϑ₁ * (l : ℝ))
           (1 / ((L₁ * L₂ : ℕ) : ℝ)) *
             ∑ s ∈ T, ∑ s' ∈ T, if DirectPair T₀ s s' then
               let s'' : CellPt L₁ L₂ := (s.1, s'.2)
               ‖cellMean g B' s - m1 B' s‖ ^ 2 +
                 ‖m1 B' s - m1 B' s''‖ ^ 2 +
                 ‖m1 B' s'' - m2 B' s''‖ ^ 2 +
                 ‖m2 B' s'' - m2 B' s'‖ ^ 2 +
                 ‖m2 B' s' - cellMean g B' s'‖ ^ 2
             else 0) := by
    intro B' hB'
    have hcell := cell_Y_decomp_direct (by omega : 1 ≤ l) hL₁lo hL₁hi hL₂lo hL₂hi B' (N₀ B')
      hϑ0 hϑ_sm (hM B' hB') (cellMean g B') (m1 B') (m2 B') (hzero B' hB')
    -- Compare `1 / |D \ B'| ≤ (4 / 3) * (1 / |D|)` using `4 * (|B'| + 1) ≤ |D|`
    have hcard_S : 3 * (L₁ * L₂) ≤ 4 * (Finset.univ \ B').card := by
      have hcard_diff : (Finset.univ \ B').card + B'.card = L₁ * L₂ := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B')
        simpa [Fintype.card_prod, Fintype.card_fin] using h1
      have h4 := hℬ B' hB'
      omega
    have hS_pos : (0 : ℝ) < ((Finset.univ \ B').card : ℝ) := by
      have : 0 < (Finset.univ \ B').card := by
        have : 0 < L₁ * L₂ := Nat.mul_pos (by omega) (by omega)
        omega
      exact Nat.cast_pos.mpr this
    have hinv_le : 1 / ((Finset.univ \ B').card : ℝ) ≤ (4 / 3 : ℝ) * (1 / ((L₁ * L₂ : ℕ) : ℝ)) := by
      have hcr : (3 : ℝ) * ((L₁ * L₂ : ℕ) : ℝ) ≤ 4 * ((Finset.univ \ B').card : ℝ) := by
        exact_mod_cast hcard_S
      rw [div_le_iff₀ hS_pos]
      have hstep : 1 * (3 * ((L₁ * L₂ : ℕ) : ℝ)) ≤ 4 * ((Finset.univ \ B').card : ℝ) := by linarith
      have hdiv := (le_div_iff₀ (show (0 : ℝ) < 3 * ((L₁ * L₂ : ℕ) : ℝ) by positivity)).mpr hstep
      refine hdiv.trans_eq ?_
      field_simp [hD_pos.ne']
    have hinv20_le : 20 / ((Finset.univ \ B').card : ℝ) ≤
        (80 / 3 : ℝ) * (1 / ((L₁ * L₂ : ℕ) : ℝ)) := by
      have : 20 / ((Finset.univ \ B').card : ℝ) = 20 * (1 / ((Finset.univ \ B').card : ℝ)) := by ring
      rw [this]
      linarith [mul_le_mul_of_nonneg_left hinv_le (by norm_num : (0 : ℝ) ≤ 20)]
    have hnn1 : 0 ≤ ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
        ‖cellMean g B' s - cellMean g B' s'‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∑ s ∈ Finset.univ \ badSetN (N₀ B' ∪ B') (Real.sqrt ϑ₁ * (l : ℝ)),
        ∑ s' ∈ Finset.univ \ badSetN (N₀ B' ∪ B') (Real.sqrt ϑ₁ * (l : ℝ)),
          if DirectPair (Finset.univ \ (N₀ B' ∪ B')) s s' then
            let s'' : CellPt L₁ L₂ := (s.1, s'.2)
            ‖cellMean g B' s - m1 B' s‖ ^ 2 + ‖m1 B' s - m1 B' s''‖ ^ 2 +
              ‖m1 B' s'' - m2 B' s''‖ ^ 2 + ‖m2 B' s'' - m2 B' s'‖ ^ 2 +
              ‖m2 B' s' - cellMean g B' s'‖ ^ 2
          else 0 := by
      refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
      split_ifs <;> positivity
    have h1 := mul_le_mul_of_nonneg_right hinv_le hnn1
    have h2 := mul_le_mul_of_nonneg_right hinv20_le hnn2
    dsimp only [N] at h1 ⊢
    linarith [hcell, h1, h2]
  have hsum_B := Finset.sum_le_sum hper_B
  rw [Finset.sum_add_distrib] at hsum_B
  have hpull1 : ∑ B' ∈ ℬ, (4 / 3 : ℝ) * ((1 / ((L₁ * L₂ : ℕ) : ℝ)) *
        ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
          ‖cellMean g B' s - cellMean g B' s'‖ ^ 2) =
      (4 / 3 : ℝ) * ∑ B' ∈ ℬ, (1 / ((L₁ * L₂ : ℕ) : ℝ)) *
        ∑ s ∈ N B', ∑ s' ∈ Finset.univ \ B',
          ‖cellMean g B' s - cellMean g B' s'‖ ^ 2 := by rw [← Finset.mul_sum]
  have hpull2 : ∑ B' ∈ ℬ, (80 / 3 : ℝ) *
        (let M := N₀ B' ∪ B'
         let T₀ := Finset.univ \ M
         let T := Finset.univ \ badSetN M (Real.sqrt ϑ₁ * (l : ℝ))
         (1 / ((L₁ * L₂ : ℕ) : ℝ)) *
           ∑ s ∈ T, ∑ s' ∈ T, if DirectPair T₀ s s' then
             let s'' : CellPt L₁ L₂ := (s.1, s'.2)
             ‖cellMean g B' s - m1 B' s‖ ^ 2 +
               ‖m1 B' s - m1 B' s''‖ ^ 2 +
               ‖m1 B' s'' - m2 B' s''‖ ^ 2 +
               ‖m2 B' s'' - m2 B' s'‖ ^ 2 +
               ‖m2 B' s' - cellMean g B' s'‖ ^ 2
           else 0) =
      (80 / 3 : ℝ) * ∑ B' ∈ ℬ,
        (let M := N₀ B' ∪ B'
         let T₀ := Finset.univ \ M
         let T := Finset.univ \ badSetN M (Real.sqrt ϑ₁ * (l : ℝ))
         (1 / ((L₁ * L₂ : ℕ) : ℝ)) *
           ∑ s ∈ T, ∑ s' ∈ T, if DirectPair T₀ s s' then
             let s'' : CellPt L₁ L₂ := (s.1, s'.2)
             ‖cellMean g B' s - m1 B' s‖ ^ 2 +
               ‖m1 B' s - m1 B' s''‖ ^ 2 +
               ‖m1 B' s'' - m2 B' s''‖ ^ 2 +
               ‖m2 B' s'' - m2 B' s'‖ ^ 2 +
               ‖m2 B' s' - cellMean g B' s'‖ ^ 2
           else 0) := by rw [← Finset.mul_sum]
  rw [hpull1, hpull2] at hsum_B
  have hbad_mul := mul_le_mul_of_nonneg_left hbad_sum (by norm_num : (0 : ℝ) ≤ 4 / 3)
  have hcomb := hsum_B.trans (add_le_add hbad_mul le_rfl)
  refine hcomb.trans_eq ?_
  congr 1
  ring

end GoodPlaces

end SquareTJ.SingletsGood
