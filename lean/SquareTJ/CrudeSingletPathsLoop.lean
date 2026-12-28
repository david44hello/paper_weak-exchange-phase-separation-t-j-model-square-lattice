-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletDefs
public import SquareTJ.SingletsMove
import all SquareTJ.SingletsMove
import Mathlib

/-!
# The hole goes along a path of odd length and all other spins return (`SquareTJ.CrudeSinglet`)

For a self-avoiding path `x = q₀, …, q_n = y` with `n` odd there is a walk of the hole from `x` to `y`
after which the spin from `y` is at `x` and all other spins are at their old places. First the hole goes
along the path. Then the spin from `y` is dragged back to `x`, two steps at a time, and the hole returns.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

set_option linter.unusedSimpArgs false

open SquareTJ.SingletsInside SquareTJ.SingletsMove
open scoped BigOperators Classical

/-- A walk of the hole from `x` to `y` that exchanges the contents of `x` and `y`, near the path `L`. -/
private structure ExactWalk {L₁ L₂ : ℕ} (x y : CellPt L₁ L₂) (L W : List (CellPt L₁ L₂)) : Prop where
  walk : IsCellWalk x W
  fin : endOfWalk x W = y
  perm : permOfWalk x W = Equiv.swap x y
  len : W.length ≤ 1404 * (L.length + 1)
  near : ∀ u ∈ x :: W, ∃ p ∈ x :: L, cellDist u p ≤ 2
  vis : ∀ z, visitCount z (x :: W) ≤ 60000
  disp : ∀ k ≤ W.length, ∀ z, z ≠ x → z ≠ y → cellDist z (permOfWalk x (W.take k) z) ≤ 7

private lemma take_append_cases {α : Type*} (A B : List α) {k : ℕ} (hk : k ≤ (A ++ B).length) :
    (k ≤ A.length ∧ (A ++ B).take k = A.take k) ∨
      ∃ k' ≤ B.length, (A ++ B).take k = A ++ B.take k' := by
  by_cases h : k ≤ A.length
  · left
    refine ⟨h, ?_⟩
    rw [List.take_append, Nat.sub_eq_zero_of_le h, List.take_zero, List.append_nil]
  · right
    rw [List.length_append] at hk
    refine ⟨k - A.length, by omega, ?_⟩
    rw [List.take_append, List.take_of_length_le (by omega : A.length ≤ k)]

private lemma swap_mul_of_fix {α : Type*} [DecidableEq α] (π : Equiv.Perm α) {a b : α}
    (ha : π a = a) (hb : π b = b) : Equiv.swap a b * π = π * Equiv.swap a b := by
  apply Equiv.ext
  intro z
  have h := swap_apply_perm π a b z
  rw [ha, hb] at h
  exact h

private lemma exists_loop {L₁ L₂ : ℕ} (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) :
    ∀ (m : ℕ) (p₀ p₁ : CellPt L₁ L₂) (rest : List (CellPt L₁ L₂)), rest.length = 2 * m →
      (p₀ :: p₁ :: rest).Nodup → IsCellWalk p₀ (p₁ :: rest) →
      ∃ w : List (CellPt L₁ L₂), IsCellWalk p₀ w ∧ endOfWalk p₀ w = p₀ ∧
        permOfWalk p₀ w = permOfWalk p₁ rest ∧
        w.length ≤ 702 * (rest.length + 2) ∧
        (∀ u ∈ p₀ :: w, ∃ p ∈ p₀ :: p₁ :: rest, cellDist u p ≤ 2) ∧
        (∀ z, visitCount z w ≤ 702 * nearCount 4 z (p₀ :: p₁ :: rest)) ∧
        (∀ k ≤ w.length, ∀ z, z ∉ p₀ :: p₁ :: rest →
          cellDist z (permOfWalk p₀ (w.take k) z) ≤ 4) ∧
        (∀ k ≤ w.length, ∀ z, z ≠ p₀ → z ≠ p₁ →
          cellDist z (permOfWalk p₀ (w.take k) z) ≤ 6) := by
  intro m
  induction m with
  | zero =>
    intro p₀ p₁ rest hlen _ _
    have hr : rest = [] := List.length_eq_zero_iff.mp (by omega)
    subst hr
    refine ⟨[], trivial, rfl, rfl, by simp, ?_, ?_, ?_, ?_⟩
    · intro u hu
      rw [List.mem_singleton] at hu
      exact ⟨p₀, List.mem_cons_self, by rw [hu, cellDist_self]; omega⟩
    · intro z; simp [visitCount]
    · intro k _ z _; simp [permOfWalk, cellDist_self]
    · intro k _ z _ _; simp [permOfWalk, cellDist_self]
  | succ m ih =>
    intro p₀ p₁ rest hlen hnd hw
    obtain ⟨p₂, p₃, r, rfl⟩ : ∃ p₂ p₃ r, rest = p₂ :: p₃ :: r := by
      match rest, hlen with
      | p₂ :: p₃ :: r, _ => exact ⟨p₂, p₃, r, rfl⟩
      | [p₂], h => simp at h; omega
      | [], h => simp at h
    have h4 : Step4 p₀ p₁ p₂ p₃ := step4_of_nodup_walk hnd hw
    obtain ⟨hsw, hse, hsl, hsr, hsp⟩ := step2Walk_spec hL₁ hL₂ h4
    set st := step2Walk hL₁ hL₂ h4
    have hnd1 := (List.nodup_cons.1 hnd)
    have hnd2 := (List.nodup_cons.1 hnd1.2)
    have hnd3 := (List.nodup_cons.1 hnd2.2)
    obtain ⟨w', hw'w, hw'e, hw'p, hw'l, hw'n, hw'v, hw'off, hw'on⟩ :=
      ih p₂ p₃ r (by simp at hlen; omega) hnd2.2 hw.2.2
    have h0P : p₀ ∉ p₂ :: p₃ :: r := fun h => hnd1.1 (List.mem_cons_of_mem _ h)
    have h1P : p₁ ∉ p₂ :: p₃ :: r := hnd2.1
    have h2P : p₂ ∉ p₃ :: r := hnd3.1
    set κ := permOfWalk p₃ r
    have hκ0 : κ p₀ = p₀ := permOfWalk_apply_of_notMem fun h => h0P (List.mem_cons_of_mem _ h)
    have hκ1 : κ p₁ = p₁ := permOfWalk_apply_of_notMem fun h => h1P (List.mem_cons_of_mem _ h)
    have hκ2 : κ p₂ = p₂ := permOfWalk_apply_of_notMem h2P
    have h10 : CellAdj p₁ p₀ := cellAdj_symm h4.adj1
    have h21 : CellAdj p₂ p₁ := cellAdj_symm h4.adj2
    have d20 : cellDist p₂ p₀ ≤ 2 := by
      have := cellDist_triangle p₂ p₁ p₀
      rw [cellDist_of_adj h21, cellDist_of_adj h10] at this
      exact this
    have d31 : cellDist p₃ p₁ ≤ 2 := by
      have := cellDist_triangle p₃ p₂ p₁
      rw [cellDist_of_adj (cellAdj_symm h4.adj3), cellDist_of_adj h21] at this
      exact this
    have hσ : ∀ z, z ≠ p₀ → z ≠ p₁ → cellDist z ((Equiv.swap p₀ p₂ * Equiv.swap p₁ p₃) z) ≤ 2 ∧
        (Equiv.swap p₀ p₂ * Equiv.swap p₁ p₃) z ≠ p₃ := by
      intro z hz0 hz1
      by_cases hz2 : z = p₂
      · rw [hz2, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h4.hbc.symm h4.hcd,
          Equiv.swap_apply_right]
        exact ⟨d20, h4.had⟩
      · by_cases hz3 : z = p₃
        · rw [hz3, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne h4.hab.symm h4.hbc]
          exact ⟨d31, h4.hbd⟩
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hz1 hz3,
            Equiv.swap_apply_of_ne_of_ne hz0 hz2, cellDist_self]
          exact ⟨by omega, hz3⟩
    refine ⟨st ++ (w' ++ [p₁, p₀]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [isCellWalk_append, hse, isCellWalk_append, hw'e]
      exact ⟨hsw, hw'w, h21, h10, trivial⟩
    · rw [endOfWalk_append, hse, endOfWalk_append, hw'e]; rfl
    · rw [permOfWalk_append, hse, permOfWalk_append, hw'e, hw'p, hsp]
      change (1 * Equiv.swap p₁ p₀ * Equiv.swap p₂ p₁) * κ * (Equiv.swap p₀ p₂ * Equiv.swap p₁ p₃) =
        κ * Equiv.swap p₂ p₃ * Equiv.swap p₁ p₂
      rw [one_mul, mul_assoc (Equiv.swap p₁ p₀), swap_mul_of_fix κ hκ2 hκ1,
        ← mul_assoc (Equiv.swap p₁ p₀) κ, swap_mul_of_fix κ hκ1 hκ0]
      simp only [mul_assoc]
      congr 1
      apply Equiv.ext
      intro z
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      have hba := h4.hab.symm; have hca := h4.hac.symm; have hda := h4.had.symm
      have hcb := h4.hbc.symm; have hdb := h4.hbd.symm; have hdc := h4.hcd.symm
      by_cases hza : z = p₀
      · rw [hza]
        simp [h4.hab, h4.hac, h4.had, h4.hbc, h4.hbd, h4.hcd, hba, hca, hda, hcb, hdb, hdc]
      · by_cases hzb : z = p₁
        · rw [hzb]
          simp [h4.hab, h4.hac, h4.had, h4.hbc, h4.hbd, h4.hcd, hba, hca, hda, hcb, hdb, hdc]
        · by_cases hzc : z = p₂
          · rw [hzc]
            simp [h4.hab, h4.hac, h4.had, h4.hbc, h4.hbd, h4.hcd, hba, hca, hda, hcb, hdb, hdc]
          · by_cases hzd : z = p₃
            · rw [hzd]
              simp [h4.hab, h4.hac, h4.had, h4.hbc, h4.hbd, h4.hcd, hba, hca, hda, hcb, hdb, hdc]
            · simp [hza, hzb, hzc, hzd]
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · intro u hu
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hu
      rcases hu with hu | hu | hu | hu | hu
      · exact ⟨p₀, by simp, by rw [hu, cellDist_self]; omega⟩
      · exact ⟨p₂, by simp, hsr u (List.mem_cons_of_mem _ hu)⟩
      · obtain ⟨p, hp, hd⟩ := hw'n u (List.mem_cons_of_mem _ hu)
        exact ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp), hd⟩
      · exact ⟨p₁, by simp, by rw [hu, cellDist_self]; omega⟩
      · exact ⟨p₀, by simp, by rw [hu, cellDist_self]; omega⟩
    · intro z
      have hst : visitCount z st ≤ 700 * (if cellDist z p₀ ≤ 4 then 1 else 0) := by
        by_cases hz : z ∈ st
        · have h1 := hsr z (List.mem_cons_of_mem _ hz)
          have h2 := cellDist_triangle z p₂ p₀
          rw [ite_eq_left (by omega : cellDist z p₀ ≤ 4)]
          exact (visitCount_le_length z st).trans (by omega)
        · rw [visitCount_eq_zero_of_notMem hz]; omega
      have hhop : visitCount z [p₁, p₀] ≤
          (if cellDist z p₁ ≤ 4 then 1 else 0) + (if cellDist z p₀ ≤ 4 then 1 else 0) := by
        simp only [visitCount, add_zero]
        refine Nat.add_le_add ?_ ?_
        · by_cases h : p₁ = z
          · rw [h, cellDist_self]; simp
          · rw [ite_eq_right h]; omega
        · by_cases h : p₀ = z
          · rw [h, cellDist_self]; simp
          · rw [ite_eq_right h]; omega
      have hv := hw'v z
      rw [visitCount_append, visitCount_append]
      simp only [nearCount] at hv ⊢
      omega
    · intro k hk z hz
      have hz0 : z ≠ p₀ := fun h => hz (by simp [h])
      have hz1 : z ≠ p₁ := fun h => hz (by simp [h])
      have hz2 : z ≠ p₂ := fun h => hz (by simp [h])
      have hz3 : z ≠ p₃ := fun h => hz (by simp [h])
      have hzP : z ∉ p₂ :: p₃ :: r := fun h =>
        hz (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
      have hσz : (Equiv.swap p₀ p₂ * Equiv.swap p₁ p₃) z = z := by
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hz1 hz3,
          Equiv.swap_apply_of_ne_of_ne hz0 hz2]
      rcases take_append_cases st (w' ++ [p₁, p₀]) hk with ⟨_, ht⟩ | ⟨k', hk', ht⟩
      · rw [ht]
        refine cellDist_permOfWalk_ball (c := p₂) (R := 2) ?_ z
        intro u hu
        rcases List.mem_cons.1 hu with hu | hu
        · exact hsr u (by rw [hu]; exact List.mem_cons_self)
        · exact hsr u (List.mem_cons_of_mem _ (List.mem_of_mem_take hu))
      · rw [ht, permOfWalk_append, hse, hsp, Equiv.Perm.mul_apply, hσz]
        rcases take_append_cases w' [p₁, p₀] hk' with ⟨hk2, ht2⟩ | ⟨k2, _, ht2⟩
        · rw [ht2]; exact hw'off k' hk2 z hzP
        · rw [ht2, permOfWalk_append, hw'e, hw'p, Equiv.Perm.mul_apply,
            permOfWalk_apply_of_notMem (fun h => hzP (List.mem_cons_of_mem _ h) : z ∉ p₃ :: r),
            permOfWalk_apply_of_notMem, cellDist_self]
          · omega
          · intro h
            rcases List.mem_cons.1 h with h | h
            · exact hz2 h
            · have := List.mem_of_mem_take h
              simp only [List.mem_cons, List.not_mem_nil, or_false] at this
              rcases this with h | h
              · exact hz1 h
              · exact hz0 h
    · intro k hk z hz0 hz1
      rcases take_append_cases st (w' ++ [p₁, p₀]) hk with ⟨_, ht⟩ | ⟨k', hk', ht⟩
      · rw [ht]
        refine (cellDist_permOfWalk_ball (c := p₂) (R := 2) ?_ z).trans (by omega)
        intro u hu
        rcases List.mem_cons.1 hu with hu | hu
        · exact hsr u (by rw [hu]; exact List.mem_cons_self)
        · exact hsr u (List.mem_cons_of_mem _ (List.mem_of_mem_take hu))
      · obtain ⟨hσd, hσ3⟩ := hσ z hz0 hz1
        rw [ht, permOfWalk_append, hse, hsp, Equiv.Perm.mul_apply]
        rcases take_append_cases w' [p₁, p₀] hk' with ⟨hk2, ht2⟩ | ⟨k2, _, ht2⟩
        · rw [ht2]
          by_cases hz2 : z = p₂
          · have h := hw'off k' hk2 p₀ h0P
            have hv : (Equiv.swap p₀ p₂ * Equiv.swap p₁ p₃) z = p₀ := by
              rw [hz2, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h4.hbc.symm h4.hcd,
                Equiv.swap_apply_right]
            rw [hv] at hσd ⊢
            exact (cellDist_triangle _ p₀ _).trans (by omega)
          · by_cases hz3 : z = p₃
            · have h := hw'off k' hk2 p₁ h1P
              have hv : (Equiv.swap p₀ p₂ * Equiv.swap p₁ p₃) z = p₁ := by
                rw [hz3, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne h4.hab.symm h4.hbc]
              rw [hv] at hσd ⊢
              exact (cellDist_triangle _ p₁ _).trans (by omega)
            · have hv : (Equiv.swap p₀ p₂ * Equiv.swap p₁ p₃) z = z := by
                rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hz1 hz3,
                  Equiv.swap_apply_of_ne_of_ne hz0 hz2]
              rw [hv]
              exact hw'on k' hk2 z hz2 hz3
        · rw [ht2, permOfWalk_append, hw'e, hw'p, Equiv.Perm.mul_apply]
          set y := (Equiv.swap p₀ p₂ * Equiv.swap p₁ p₃) z
          have hκy : cellDist y (κ y) ≤ 1 := cellDist_permOfWalk_nodup hw.2.2.2 hnd3.2 hσ3
          have hC : cellDist (κ y) (permOfWalk p₂ (List.take k2 [p₁, p₀]) (κ y)) ≤ 2 := by
            refine cellDist_permOfWalk_ball (c := p₁) (R := 1) ?_ (κ y)
            intro u hu
            rcases List.mem_cons.1 hu with hu | hu
            · rw [hu]; exact cellDist_le_one_of_adj h21
            · have := List.mem_of_mem_take hu
              simp only [List.mem_cons, List.not_mem_nil, or_false] at this
              rcases this with h | h
              · rw [h, cellDist_self]; omega
              · rw [h]; exact cellDist_le_one_of_adj h4.adj1
          have t1 := cellDist_triangle z y (κ y)
          have t2 := cellDist_triangle z (κ y) (permOfWalk p₂ (List.take k2 [p₁, p₀]) (κ y))
          omega

/-- The hole goes along a self-avoiding path of odd length, and all other spins return. -/
private theorem exists_exactWalk {L₁ L₂ : ℕ} (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (x : CellPt L₁ L₂)
    (L : List (CellPt L₁ L₂)) (hw : IsCellWalk x L) (hnd : (x :: L).Nodup) {m : ℕ}
    (hlen : L.length = 2 * m + 1) : ∃ W, ExactWalk x (endOfWalk x L) L W := by
  have hne : L ≠ [] := by rintro rfl; simp at hlen
  obtain ⟨Q, y, rfl⟩ : ∃ Q y, L = Q ++ [y] :=
    ⟨L.dropLast, L.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hend : endOfWalk x (Q ++ [y]) = y := by rw [endOfWalk_append]; rfl
  rw [hend]
  set w := endOfWalk x Q
  have hrev : revWalk x (Q ++ [y]) = w :: revWalk x Q := by rw [revWalk_append]; rfl
  have hPeq : y :: w :: revWalk x Q = (x :: (Q ++ [y])).reverse := by
    have h := cons_revWalk_eq_reverse x (Q ++ [y])
    rwa [hend, hrev] at h
  have hPnd : (y :: w :: revWalk x Q).Nodup := by rw [hPeq]; exact List.nodup_reverse.2 hnd
  have hPw : IsCellWalk y (w :: revWalk x Q) := by
    have h := isCellWalk_revWalk hw
    rwa [hend, hrev] at h
  have hQlen : (revWalk x Q).length = 2 * m := by
    rw [length_revWalk]
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  obtain ⟨K, hKw, hKe, hKp, hKl, hKn, hKv, -, hKd⟩ := exists_loop hL₁ hL₂ m y w _ hQlen hPnd hPw
  have hQnd : (x :: Q).Nodup := by
    have h : ((x :: Q) ++ [y]).Nodup := hnd
    exact (List.nodup_append.1 h).1
  have hyQ : y ∉ x :: Q := by
    have h : ((x :: Q) ++ [y]).Nodup := hnd
    intro hy
    exact (List.nodup_append.1 h).2.2 y hy y (by simp) rfl
  set ρ := permOfWalk x Q
  have hρx : ρ x = w := permOfWalk_start x Q
  have hρy : ρ y = y := permOfWalk_apply_of_notMem hyQ
  have hpL : permOfWalk x (Q ++ [y]) = Equiv.swap w y * ρ := by
    rw [permOfWalk_append]
    change (1 * Equiv.swap w y) * ρ = _
    rw [one_mul]
  have hpK : permOfWalk y K = ρ⁻¹ := by rw [hKp]; exact permOfWalk_revWalk x Q
  refine ⟨(Q ++ [y]) ++ K, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isCellWalk_append, hend]; exact ⟨hw, hKw⟩
  · rw [endOfWalk_append, hend, hKe]
  · rw [permOfWalk_append, hend, hpK, hpL]
    apply Equiv.ext
    intro z
    have h := swap_apply_perm ρ x y z
    rw [hρx, hρy] at h
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h, perm_inv_apply_self]
  · rw [hQlen] at hKl
    rw [List.length_append, hlen]
    omega
  · intro u hu
    have hmem : ∀ p, p ∈ y :: w :: revWalk x Q → p ∈ x :: (Q ++ [y]) := by
      intro p hp
      rw [hPeq] at hp
      exact List.mem_reverse.1 hp
    rcases List.mem_cons.1 hu with hu | hu
    · exact ⟨x, List.mem_cons_self, by rw [hu, cellDist_self]; omega⟩
    · rcases List.mem_append.1 hu with hu | hu
      · exact ⟨u, List.mem_cons_of_mem _ hu, by rw [cellDist_self]; omega⟩
      · obtain ⟨p, hp, hd⟩ := hKn u (List.mem_cons_of_mem _ hu)
        exact ⟨p, hmem p hp, hd⟩
  · intro z
    have h1 : visitCount z (x :: (Q ++ [y])) ≤ 1 := visitCount_le_one_of_nodup hnd
    have h2 := hKv z
    have h3 := nearCount_le_ball 4 z hPnd
    have h4 : visitCount z (x :: ((Q ++ [y]) ++ K)) =
        visitCount z (x :: (Q ++ [y])) + visitCount z K := by
      rw [← List.cons_append, visitCount_append]
    rw [h4]
    omega
  · intro k hk z hzx hzy
    rcases take_append_cases (Q ++ [y]) K hk with ⟨_, ht⟩ | ⟨k', hk', ht⟩
    · rw [ht]
      refine (cellDist_permOfWalk_nodup (isCellWalk_take hw k) ?_ hzx).trans (by omega)
      have := nodup_take hnd (k + 1)
      rwa [List.take_succ_cons] at this
    · rw [ht, permOfWalk_append, hend, Equiv.Perm.mul_apply]
      set v := permOfWalk x (Q ++ [y]) z
      have hv1 : cellDist z v ≤ 1 := cellDist_permOfWalk_nodup hw hnd hzx
      have hvy : v ≠ y := by
        intro h
        refine hzx ((permOfWalk x (Q ++ [y])).injective ?_)
        rw [permOfWalk_start, hend]; exact h
      have hvw : v ≠ w := by
        intro h
        refine hzy ((permOfWalk x (Q ++ [y])).injective ?_)
        change v = _
        rw [h, hpL, Equiv.Perm.mul_apply, hρy, Equiv.swap_apply_right]
      have h2 := hKd k' hk' v hvy hvw
      have := cellDist_triangle z v (permOfWalk y (K.take k') v)
      omega

end SquareTJ.CrudeSinglet
