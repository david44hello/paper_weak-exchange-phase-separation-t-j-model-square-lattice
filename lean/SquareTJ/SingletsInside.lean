-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardDoping.Spin.Algebra
public import HubbardDoping.Main.Loops
public import HubbardCoexistence.Phys.Plaquette
import Mathlib

/-!
# Lemma 4.2 (`h:lem:inside`): Loops inside of a cell

On a two-dimensional rectangular cell `D = [0, L₁) × [0, L₂)` with `3 ≤ l ≤ L₁, L₂ ≤ 2 l`,
for any single-hole spin state `u : CellPt L₁ L₂ → Cfg (CellPt L₁ L₂) → ℂ` with cell kinetic energy
`cellKin u = ∑_{⟨x,y⟩ ⊂ D} sqn (u y - U_{yx} u x)`:
1. `(1 / |D|) ∑_{x, x + e ∈ D} ∑_{p ∈ D, p ≠ x, p ≠ x + e} pairE (x + e) p (u x) ≤ C * l² * cellKin u`,
2. `(1 / |D|²) ∑_{x ∈ D} ∑_{p ∈ D, p ≠ x} ∑_{q ∈ D, q ≠ x, q ≠ p} pairE p q (u x) ≤ C * l² * cellKin u`.

Proved here: both inequalities, without further hypotheses. The printed lemma has an extra
tensor factor `ℛ` in the values of `u`. Only the case `ℛ = ℂ` is stated here. The general case
would follow by summing over a basis of `ℛ`; that step is missing.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.SingletsInside

open HubbardDoping.Spin HubbardDoping.Loops HubbardCoexistence.Phys.Plaquette
open scoped BigOperators

/-- Sites of a rectangular 2D cell `[0, L₁) × [0, L₂)`. -/
abbrev CellPt (L₁ L₂ : ℕ) : Type := Fin L₁ × Fin L₂

/-- Nearest-neighbor adjacency inside the cell `D = [0, L₁) × [0, L₂)`. -/
def CellAdj {L₁ L₂ : ℕ} (x y : CellPt L₁ L₂) : Prop :=
  ((x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val) ∧ x.2 = y.2) ∨
  (x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val))

instance {L₁ L₂ : ℕ} : DecidableRel (@CellAdj L₁ L₂) := fun x y => by
  unfold CellAdj; infer_instance

/-- Directed bonds `(x, y)` inside `D` with `x` preceding `y` in one coordinate direction. -/
def cellBonds (L₁ L₂ : ℕ) : Finset (CellPt L₁ L₂ × CellPt L₁ L₂) :=
  Finset.univ.filter fun e =>
    (e.1.1.val + 1 = e.2.1.val ∧ e.1.2 = e.2.2) ∨
    (e.1.1 = e.2.1 ∧ e.1.2.val + 1 = e.2.2.val)

/-- Kinetic energy `k_D(u)` of a single-hole spin family `u` inside the cell `D`:
sum over undirected bonds `⟨x, y⟩ ⊂ D` of `‖u(y) - U_{yx} u(x)‖²`. -/
def cellKin {L₁ L₂ : ℕ} (u : CellPt L₁ L₂ → Cfg (CellPt L₁ L₂) → ℂ) : ℝ :=
  ∑ e ∈ cellBonds L₁ L₂, sqn fun σ => u e.2 σ - u e.1 (swapCfg e.1 e.2 σ)

/-- The four unit lattice directions `±e₁, ±e₂` inside `D` as a partial step. -/
def cellStep {L₁ L₂ : ℕ} (dir : Fin 4) (x : CellPt L₁ L₂) : Option (CellPt L₁ L₂) :=
  match dir with
  | ⟨0, _⟩ => if h : x.1.val + 1 < L₁ then some (⟨x.1.val + 1, h⟩, x.2) else none
  | ⟨1, _⟩ => if h : 0 < x.1.val then some (⟨x.1.val - 1, by omega⟩, x.2) else none
  | ⟨2, _⟩ => if h : x.2.val + 1 < L₂ then some (x.1, ⟨x.2.val + 1, h⟩) else none
  | ⟨3, _⟩ => if h : 0 < x.2.val then some (x.1, ⟨x.2.val - 1, by omega⟩) else none

/-- Dummy-spin condition at the hole site `x`: `u x σ = 0` whenever `σ x ≠ 0`. -/
def CellHoleState {L₁ L₂ : ℕ} (u : CellPt L₁ L₂ → Cfg (CellPt L₁ L₂) → ℂ) : Prop :=
  ∀ x σ, σ x ≠ 0 → u x σ = 0

/-! ### Part 1: Basic adjacency, bond costs, and walk transport -/

private lemma cellAdj_symm {L₁ L₂ : ℕ} {x y : CellPt L₁ L₂} (h : CellAdj x y) : CellAdj y x := by
  unfold CellAdj at h ⊢
  rcases h with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨Or.inr h1, h2.symm⟩
  · exact Or.inl ⟨Or.inl h1, h2.symm⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

private lemma cellAdj_ne {L₁ L₂ : ℕ} {x y : CellPt L₁ L₂} (h : CellAdj x y) : x ≠ y := by
  intro heq
  subst heq
  unfold CellAdj at h
  rcases h with ⟨h1 | h1, _⟩ | ⟨_, h2 | h2⟩ <;> omega

private lemma swapCfg_invol {V : Type*} [DecidableEq V] (p q : V) (σ : Cfg V) :
    swapCfg p q (swapCfg p q σ) = σ := by
  funext z
  simp [swapCfg]

private lemma swapCfg_comm' {V : Type*} [DecidableEq V] (p q : V) (σ : Cfg V) :
    swapCfg p q σ = swapCfg q p σ := by
  funext z
  simp [swapCfg, Equiv.swap_comm]

private lemma sum_swapCfg' {V : Type*} [Fintype V] [DecidableEq V] {M : Type*} [AddCommMonoid M]
    (p q : V) (f : Cfg V → M) : ∑ σ, f (swapCfg p q σ) = ∑ σ, f σ := by
  let e : Cfg V ≃ Cfg V :=
    ⟨swapCfg p q, swapCfg p q, swapCfg_invol p q, swapCfg_invol p q⟩
  exact Equiv.sum_comp e f

private def edgeCost {L₁ L₂ : ℕ} (u : CellPt L₁ L₂ → Cfg (CellPt L₁ L₂) → ℂ)
    (a b : CellPt L₁ L₂) : ℝ :=
  sqn fun σ => u b σ - u a (swapCfg a b σ)

private lemma edgeCost_nonneg {L₁ L₂ : ℕ} (u : CellPt L₁ L₂ → Cfg (CellPt L₁ L₂) → ℂ)
    (a b : CellPt L₁ L₂) : 0 ≤ edgeCost u a b := by
  unfold edgeCost sqn
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma edgeCost_comm {L₁ L₂ : ℕ} (u : CellPt L₁ L₂ → Cfg (CellPt L₁ L₂) → ℂ)
    (a b : CellPt L₁ L₂) : edgeCost u b a = edgeCost u a b := by
  unfold edgeCost sqn
  rw [← sum_swapCfg' a b]
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only
  rw [swapCfg_comm' b a, swapCfg_invol, norm_sub_rev]

private lemma cellKin_eq_sum_edgeCost {L₁ L₂ : ℕ}
    (u : CellPt L₁ L₂ → Cfg (CellPt L₁ L₂) → ℂ) :
    cellKin u = ∑ e ∈ cellBonds L₁ L₂, edgeCost u e.1 e.2 := rfl

private lemma cellKin_nonneg {L₁ L₂ : ℕ}
    (u : CellPt L₁ L₂ → Cfg (CellPt L₁ L₂) → ℂ) : 0 ≤ cellKin u :=
  Finset.sum_nonneg fun _ _ => edgeCost_nonneg u _ _

private def canonBond {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) : CellPt L₁ L₂ × CellPt L₁ L₂ :=
  if (a, b) ∈ cellBonds L₁ L₂ then (a, b) else (b, a)

private lemma canonBond_mem_cellBonds {L₁ L₂ : ℕ} {a b : CellPt L₁ L₂} (h : CellAdj a b) :
    canonBond a b ∈ cellBonds L₁ L₂ := by
  unfold canonBond
  split_ifs with hab
  · exact hab
  · simp only [cellBonds, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    unfold CellAdj at h
    rcases h with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩
    · exact absurd (Or.inl ⟨h1, h2⟩) hab
    · exact Or.inl ⟨h1, h2.symm⟩
    · exact absurd (Or.inr ⟨h1, h2⟩) hab
    · exact Or.inr ⟨h1.symm, h2⟩

private lemma edgeCost_canonBond {L₁ L₂ : ℕ} (u : CellPt L₁ L₂ → Cfg (CellPt L₁ L₂) → ℂ)
    (a b : CellPt L₁ L₂) :
    edgeCost u (canonBond a b).1 (canonBond a b).2 = edgeCost u a b := by
  unfold canonBond
  split_ifs
  · rfl
  · exact edgeCost_comm u a b

private lemma canonBond_fst_mem {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) :
    (canonBond a b).1 = a ∨ (canonBond a b).1 = b := by
  unfold canonBond
  split_ifs <;> simp

private lemma canonBond_eq_imp_mem {L₁ L₂ : ℕ} {a b : CellPt L₁ L₂}
    {e : CellPt L₁ L₂ × CellPt L₁ L₂} (h : canonBond a b = e) :
    (e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a) := by
  unfold canonBond at h
  split_ifs at h
  · left; exact Prod.mk.inj h.symm
  · right; exact Prod.mk.inj h.symm

private def walkEdgeSum {L₁ L₂ : ℕ} (u : CellPt L₁ L₂ → Cfg (CellPt L₁ L₂) → ℂ) :
    CellPt L₁ L₂ → List (CellPt L₁ L₂) → ℝ
  | _, [] => 0
  | x, y :: l => edgeCost u x y + walkEdgeSum u y l

private lemma walkEdgeSum_append {L₁ L₂ : ℕ} (u : CellPt L₁ L₂ → Cfg (CellPt L₁ L₂) → ℂ)
    (x : CellPt L₁ L₂) (l₁ l₂ : List (CellPt L₁ L₂)) :
    walkEdgeSum u x (l₁ ++ l₂) = walkEdgeSum u x l₁ + walkEdgeSum u (walkLast x l₁) l₂ := by
  induction l₁ generalizing x with
  | nil => simp [walkEdgeSum, walkLast]
  | cons y l ih => simp [walkEdgeSum, walkLast, ih y, add_assoc]

private lemma walkEdgeSum_walkBack {L₁ L₂ : ℕ} (u : CellPt L₁ L₂ → Cfg (CellPt L₁ L₂) → ℂ)
    (x : CellPt L₁ L₂) (l : List (CellPt L₁ L₂)) :
    walkEdgeSum u (walkLast x l) (walkBack x l) = walkEdgeSum u x l := by
  induction l generalizing x with
  | nil => simp [walkEdgeSum, walkBack]
  | cons y l ih =>
    simp only [walkLast, walkBack, walkEdgeSum_append, walkLast_walkBack, ih y]
    simp only [walkEdgeSum, add_zero]
    rw [edgeCost_comm, add_comm]

private lemma walkEdgeSum_loop {L₁ L₂ : ℕ} (u : CellPt L₁ L₂ → Cfg (CellPt L₁ L₂) → ℂ)
    (x : CellPt L₁ L₂) (l : List (CellPt L₁ L₂)) (p q r : CellPt L₁ L₂) :
    walkEdgeSum u x (loop x l p q r) =
      2 * walkEdgeSum u x l + walkEdgeSum u (walkLast x l) [p, q, r, walkLast x l] := by
  unfold loop
  rw [walkEdgeSum_append, walkEdgeSum_append]
  have hlast : walkLast (walkLast x l) [p, q, r, walkLast x l] = walkLast x l := rfl
  rw [hlast, walkEdgeSum_walkBack]
  ring

private lemma walkEdgeSum_square_rev {L₁ L₂ : ℕ} (u : CellPt L₁ L₂ → Cfg (CellPt L₁ L₂) → ℂ)
    (a p q r : CellPt L₁ L₂) :
    walkEdgeSum u a [r, q, p, a] = walkEdgeSum u a [p, q, r, a] := by
  simp only [walkEdgeSum, add_zero]
  rw [edgeCost_comm u a r, edgeCost_comm u r q, edgeCost_comm u q p, edgeCost_comm u p a]
  ring

private def bondCount {L₁ L₂ : ℕ} (e : CellPt L₁ L₂ × CellPt L₁ L₂) :
    CellPt L₁ L₂ → List (CellPt L₁ L₂) → ℕ
  | _, [] => 0
  | x, y :: l => (if canonBond x y = e then 1 else 0) + bondCount e y l

private lemma bondCount_append {L₁ L₂ : ℕ} (e : CellPt L₁ L₂ × CellPt L₁ L₂)
    (x : CellPt L₁ L₂) (l₁ l₂ : List (CellPt L₁ L₂)) :
    bondCount e x (l₁ ++ l₂) = bondCount e x l₁ + bondCount e (walkLast x l₁) l₂ := by
  induction l₁ generalizing x with
  | nil => simp [bondCount, walkLast]
  | cons y l ih => simp [bondCount, walkLast, ih y, Nat.add_assoc]

private lemma bondCount_le_length {L₁ L₂ : ℕ} (e : CellPt L₁ L₂ × CellPt L₁ L₂)
    (x : CellPt L₁ L₂) (l : List (CellPt L₁ L₂)) :
    bondCount e x l ≤ l.length := by
  induction l generalizing x with
  | nil => simp [bondCount]
  | cons y l ih =>
    simp only [bondCount, List.length_cons]
    have := ih y
    split_ifs <;> omega

private lemma bondCount_eq_zero_of_notMem {L₁ L₂ : ℕ} (e : CellPt L₁ L₂ × CellPt L₁ L₂)
    (x : CellPt L₁ L₂) (l : List (CellPt L₁ L₂)) (h : e.1 ∉ x :: l) :
    bondCount e x l = 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    simp only [bondCount]
    have hxy : canonBond x y ≠ e := by
      intro heq
      rcases canonBond_eq_imp_mem heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h (h1 ▸ List.mem_cons_self)
      · exact h (h1 ▸ List.mem_cons_of_mem x List.mem_cons_self)
    have htail : e.1 ∉ y :: l := fun hm => h (List.mem_cons_of_mem x hm)
    simp [hxy, ih y htail]

private lemma bondCount_eq_zero_of_end_notMem {L₁ L₂ : ℕ} (e : CellPt L₁ L₂ × CellPt L₁ L₂)
    (x : CellPt L₁ L₂) (l : List (CellPt L₁ L₂)) (h : e.1 ∉ x :: l ∨ e.2 ∉ x :: l) :
    bondCount e x l = 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    simp only [bondCount]
    have hxy : canonBond x y ≠ e := by
      intro heq
      rcases canonBond_eq_imp_mem heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases h with h | h
        · exact h (h1 ▸ List.mem_cons_self)
        · exact h (h2 ▸ List.mem_cons_of_mem x List.mem_cons_self)
      · rcases h with h | h
        · exact h (h1 ▸ List.mem_cons_of_mem x List.mem_cons_self)
        · exact h (h2 ▸ List.mem_cons_self)
    have htail : e.1 ∉ y :: l ∨ e.2 ∉ y :: l := by
      rcases h with h | h
      · left; exact fun hm => h (List.mem_cons_of_mem x hm)
      · right; exact fun hm => h (List.mem_cons_of_mem x hm)
    simp [hxy, ih y htail]

private lemma bondCount_le_one_of_nodup {L₁ L₂ : ℕ} (e : CellPt L₁ L₂ × CellPt L₁ L₂)
    (x : CellPt L₁ L₂) (l : List (CellPt L₁ L₂)) (hnd : (x :: l).Nodup) :
    bondCount e x l ≤ 1 := by
  induction l generalizing x with
  | nil => simp [bondCount]
  | cons y l ih =>
    rw [List.nodup_cons] at hnd
    simp only [bondCount]
    split_ifs with heq
    · have hzero : bondCount e y l = 0 := by
        apply bondCount_eq_zero_of_end_notMem
        rcases canonBond_eq_imp_mem heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · left; exact h1 ▸ hnd.1
        · right; exact h2 ▸ hnd.1
      omega
    · simpa using ih y hnd.2

private lemma walkEdgeSum_eq_sum_bondCount {L₁ L₂ : ℕ}
    (u : CellPt L₁ L₂ → Cfg (CellPt L₁ L₂) → ℂ)
    (x : CellPt L₁ L₂) (l : List (CellPt L₁ L₂)) (hw : IsWalk CellAdj x l) :
    walkEdgeSum u x l =
      ∑ e ∈ cellBonds L₁ L₂, (bondCount e x l : ℝ) * edgeCost u e.1 e.2 := by
  induction l generalizing x with
  | nil => simp [walkEdgeSum, bondCount]
  | cons y l ih =>
    rcases hw with ⟨hxy, hwl⟩
    simp only [walkEdgeSum, bondCount]
    rw [ih y hwl]
    have hmem : canonBond x y ∈ cellBonds L₁ L₂ := canonBond_mem_cellBonds hxy
    have hstep : edgeCost u x y =
        ∑ e ∈ cellBonds L₁ L₂,
          ((if canonBond x y = e then (1 : ℕ) else 0 : ℕ) : ℝ) * edgeCost u e.1 e.2 := by
      have h1 : ∀ e ∈ cellBonds L₁ L₂,
          ((if canonBond x y = e then (1 : ℕ) else 0 : ℕ) : ℝ) * edgeCost u e.1 e.2 =
            if canonBond x y = e then edgeCost u e.1 e.2 else 0 := by
        intro e _; split_ifs <;> simp
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq, if_pos hmem, edgeCost_canonBond]
    rw [hstep, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    push_cast
    ring

private lemma walkEdgeSum_le_of_bondCount {L₁ L₂ : ℕ}
    (u : CellPt L₁ L₂ → Cfg (CellPt L₁ L₂) → ℂ)
    {x : CellPt L₁ L₂} {l : List (CellPt L₁ L₂)} (hw : IsWalk CellAdj x l)
    {P : CellPt L₁ L₂ → Prop} [DecidablePred P] {M : ℕ}
    (hP : ∀ z ∈ x :: l, P z) (hB : ∀ e ∈ cellBonds L₁ L₂, bondCount e x l ≤ M) :
    walkEdgeSum u x l ≤
      (M : ℝ) * ∑ e ∈ cellBonds L₁ L₂, if P e.1 then edgeCost u e.1 e.2 else 0 := by
  rw [walkEdgeSum_eq_sum_bondCount u x l hw, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  by_cases hPe : P e.1
  · simp only [hPe, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB e he) (edgeCost_nonneg u e.1 e.2)
  · simp only [hPe, ↓reduceIte, mul_zero]
    have hnot : e.1 ∉ x :: l := fun hm => hPe (hP e.1 hm)
    rw [bondCount_eq_zero_of_notMem e x l hnot]
    simp

private lemma walk_transport_sqn {L₁ L₂ : ℕ}
    (u : CellPt L₁ L₂ → Cfg (CellPt L₁ L₂) → ℂ)
    (x : CellPt L₁ L₂) (l : List (CellPt L₁ L₂)) :
    sqn (fun σ => u (walkLast x l) (σ ∘ walkPerm x l) - u x σ) ≤
      (l.length : ℝ) * walkEdgeSum u x l := by
  induction l generalizing x with
  | nil =>
    simp [sqn, walkLast, walkPerm, walkEdgeSum]
  | cons y l ih =>
    let a : Cfg (CellPt L₁ L₂) → ℂ := fun σ => u y (swapCfg x y σ) - u x σ
    let b : Cfg (CellPt L₁ L₂) → ℂ :=
      fun σ => u (walkLast y l) ((swapCfg x y σ) ∘ walkPerm y l) - u y (swapCfg x y σ)
    have hsplit : ∀ σ, u (walkLast x (y :: l)) (σ ∘ walkPerm x (y :: l)) - u x σ = a σ + b σ := by
      intro σ
      have hcomp : σ ∘ walkPerm x (y :: l) = (swapCfg x y σ) ∘ walkPerm y l := by
        funext t; rfl
      simp only [a, b, walkLast, hcomp]
      ring
    have hsqa : sqn a = edgeCost u x y := by
      unfold sqn edgeCost
      rw [← sum_swapCfg' x y]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [a, swapCfg_invol]
    have hsqb : sqn b = sqn (fun σ => u (walkLast y l) (σ ∘ walkPerm y l) - u y σ) := by
      unfold sqn
      rw [← sum_swapCfg' x y]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [b, swapCfg_invol]
    by_cases hl : l.length = 0
    · have hnil : l = [] := List.eq_nil_of_length_eq_zero hl
      subst hnil
      have hb0 : ∀ σ, b σ = 0 := fun σ => by simp [b, walkLast, walkPerm]
      have hlhs : sqn (fun σ => u (walkLast x [y]) (σ ∘ walkPerm x [y]) - u x σ) = sqn a := by
        unfold sqn
        refine Finset.sum_congr rfl fun σ _ => ?_
        dsimp only
        rw [hsplit σ, hb0 σ, add_zero]
      rw [hlhs, hsqa]
      simp [walkEdgeSum]
    · have hn_pos : (0 : ℝ) < (l.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl)
      have hih := ih y
      rw [← hsqb] at hih
      have hpt : ∀ σ, (l.length : ℝ) * ‖a σ + b σ‖ ^ 2 ≤
          ((l.length : ℝ) + 1) * ((l.length : ℝ) * ‖a σ‖ ^ 2 + ‖b σ‖ ^ 2) := by
        intro σ
        have htri : ‖a σ + b σ‖ ≤ ‖a σ‖ + ‖b σ‖ := norm_add_le _ _
        have hsq : ‖a σ + b σ‖ ^ 2 ≤ (‖a σ‖ + ‖b σ‖) ^ 2 := by
          nlinarith [norm_nonneg (a σ + b σ), norm_nonneg (a σ), norm_nonneg (b σ)]
        nlinarith [sq_nonneg ((l.length : ℝ) * ‖a σ‖ - ‖b σ‖)]
      have hsum : (l.length : ℝ) *
          sqn (fun σ => u (walkLast x (y :: l)) (σ ∘ walkPerm x (y :: l)) - u x σ) ≤
          ((l.length : ℝ) + 1) * ((l.length : ℝ) * sqn a + sqn b) := by
        unfold sqn
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun σ _ => ?_
        dsimp only
        rw [hsplit σ]
        exact hpt σ
      have hlen : ((y :: l).length : ℝ) = (l.length : ℝ) + 1 := by simp
      rw [hlen, walkEdgeSum]
      have h1 : (l.length : ℝ) *
          sqn (fun σ => u (walkLast x (y :: l)) (σ ∘ walkPerm x (y :: l)) - u x σ) ≤
          (l.length : ℝ) * (((l.length : ℝ) + 1) * (edgeCost u x y + walkEdgeSum u y l)) := by
        rw [hsqa] at hsum
        nlinarith
      nlinarith

private lemma pairE_le_of_three_cycles {L₁ L₂ : ℕ}
    (u : CellPt L₁ L₂ → Cfg (CellPt L₁ L₂) → ℂ)
    {x p q r : CellPt L₁ L₂} {π₁ π₂ : Equiv.Perm (CellPt L₁ L₂)}
    (h1 : π₁ p = q ∧ π₁ q = r ∧ π₁ r = p ∧ ∀ z, z ≠ p → z ≠ q → z ≠ r → π₁ z = z)
    (h2 : π₂ r = q ∧ π₂ q = p ∧ π₂ p = r ∧ ∀ z, z ≠ r → z ≠ q → z ≠ p → π₂ z = z) :
    pairE p q (u x) ≤
      (1 / 4 : ℝ) * (sqn (fun σ => u x (σ ∘ π₁) - u x σ) +
                     sqn (fun σ => u x (σ ∘ π₂) - u x σ)) := by
  unfold pairE sqn
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  have h23 : σ p = σ q ∨ σ r = σ p ∨ σ r = σ q := by
    rcases σ p with ⟨ap, hap⟩
    rcases σ q with ⟨aq, haq⟩
    rcases σ r with ⟨ar, har⟩
    simp only [Fin.mk.injEq]
    omega
  rcases h23 with hpq | hrp | hrq
  · have hsw : swapCfg p q σ = σ := by
      funext z
      unfold swapCfg
      by_cases hzp : z = p
      · subst hzp; simp [hpq]
      · by_cases hzq : z = q
        · subst hzq; simp [hpq]
        · simp [Equiv.swap_apply_of_ne_of_ne hzp hzq]
    rw [hsw, sub_self, norm_zero]
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div]
    positivity
  · have hsw : swapCfg p q σ = σ ∘ π₁ := by
      funext z
      simp only [swapCfg, Function.comp_apply]
      by_cases hzp : z = p
      · subst hzp; simp [h1.1]
      · by_cases hzq : z = q
        · subst hzq; simp [h1.2.1, hrp]
        · by_cases hzr : z = r
          · subst hzr; rw [Equiv.swap_apply_of_ne_of_ne hzp hzq, h1.2.2.1, hrp]
          · rw [Equiv.swap_apply_of_ne_of_ne hzp hzq, h1.2.2.2 z hzp hzq hzr]
    rw [hsw, norm_sub_rev]
    nlinarith [sq_nonneg ‖u x (σ ∘ π₂) - u x σ‖]
  · have hsw : swapCfg p q σ = σ ∘ π₂ := by
      funext z
      simp only [swapCfg, Function.comp_apply]
      by_cases hzp : z = p
      · subst hzp; simp [h2.2.2.1, hrq]
      · by_cases hzq : z = q
        · subst hzq; simp [h2.2.1]
        · by_cases hzr : z = r
          · subst hzr; rw [Equiv.swap_apply_of_ne_of_ne hzp hzq, h2.1, hrq]
          · rw [Equiv.swap_apply_of_ne_of_ne hzp hzq, h2.2.2.2 z hzr hzq hzp]
    rw [hsw, norm_sub_rev]
    nlinarith [sq_nonneg ‖u x (σ ∘ π₁) - u x σ‖]

/-! ### Part 2: Geometry, squares, staircases, and corridors -/

private def Adj1 {n : ℕ} (a b : Fin n) : Prop :=
  a.val + 1 = b.val ∨ b.val + 1 = a.val

private lemma adj1_symm {n : ℕ} {a b : Fin n} (h : Adj1 a b) : Adj1 b a :=
  h.symm

private lemma adj1_ne {n : ℕ} {a b : Fin n} (h : Adj1 a b) : a ≠ b := by
  intro heq; subst heq; unfold Adj1 at h; omega

private def shiftFin {n : ℕ} (hn : 2 ≤ n) (a : Fin n) : Fin n :=
  if h : a.val + 1 < n then ⟨a.val + 1, h⟩ else ⟨a.val - 1, by omega⟩

private lemma adj1_shiftFin {n : ℕ} (hn : 2 ≤ n) (a : Fin n) : Adj1 a (shiftFin hn a) := by
  unfold Adj1 shiftFin
  have ha := a.isLt
  split_ifs <;> simp <;> omega

private def IsSquare {L₁ L₂ : ℕ} (a u v r : CellPt L₁ L₂) : Prop :=
  CellAdj a u ∧ CellAdj u v ∧ CellAdj v r ∧ CellAdj r a ∧
  a ≠ u ∧ a ≠ v ∧ a ≠ r ∧ u ≠ v ∧ u ≠ r ∧ v ≠ r

private lemma isSquare_horiz {L₁ L₂ : ℕ} {x₁ x₂ : Fin L₁} {y₁ y₂ : Fin L₂}
    (hx : Adj1 x₁ x₂) (hy : Adj1 y₁ y₂) :
    IsSquare (x₁, y₁) (x₂, y₁) (x₂, y₂) (x₁, y₂) := by
  have hxne := adj1_ne hx
  have hyne := adj1_ne hy
  refine ⟨Or.inl ⟨hx, rfl⟩, Or.inr ⟨rfl, hy⟩, Or.inl ⟨adj1_symm hx, rfl⟩,
    Or.inr ⟨rfl, adj1_symm hy⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Prod.mk.injEq, hxne, hyne, Ne.symm hxne, Ne.symm hyne]

private lemma isSquare_vert {L₁ L₂ : ℕ} {x₁ x₂ : Fin L₁} {y₁ y₂ : Fin L₂}
    (hx : Adj1 x₁ x₂) (hy : Adj1 y₁ y₂) :
    IsSquare (x₁, y₁) (x₁, y₂) (x₂, y₂) (x₂, y₁) := by
  have hxne := adj1_ne hx
  have hyne := adj1_ne hy
  refine ⟨Or.inr ⟨rfl, hy⟩, Or.inl ⟨hx, rfl⟩, Or.inr ⟨rfl, adj1_symm hy⟩,
    Or.inl ⟨adj1_symm hx, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Prod.mk.injEq, hxne, hyne, Ne.symm hxne, Ne.symm hyne]

private lemma pairE_le_of_square_walk {L₁ L₂ : ℕ}
    (u : CellPt L₁ L₂ → Cfg (CellPt L₁ L₂) → ℂ)
    {x p q : CellPt L₁ L₂} {w : List (CellPt L₁ L₂)} {u₀ v₀ r₀ : CellPt L₁ L₂}
    {P : CellPt L₁ L₂ → Prop} [DecidablePred P] {Mlen Mbond : ℕ}
    (hpq : p ≠ q)
    (hw : IsWalk CellAdj x w)
    (hsq : IsSquare (walkLast x w) u₀ v₀ r₀)
    (hp : (walkPerm x w)⁻¹ p = u₀ ∨ (walkPerm x w)⁻¹ p = v₀ ∨ (walkPerm x w)⁻¹ p = r₀)
    (hq : (walkPerm x w)⁻¹ q = u₀ ∨ (walkPerm x w)⁻¹ q = v₀ ∨ (walkPerm x w)⁻¹ q = r₀)
    (hlen : w.length ≤ Mlen)
    (hB : ∀ e ∈ cellBonds L₁ L₂, bondCount e x w ≤ Mbond)
    (hPw : ∀ z ∈ x :: w, P z)
    (hPu : P u₀) (hPv : P v₀) (hPr : P r₀) :
    pairE p q (u x) ≤
      (1 / 2 : ℝ) * (2 * (Mlen : ℝ) + 4) * (2 * (Mbond : ℝ) + 4) *
        ∑ e ∈ cellBonds L₁ L₂, if P e.1 then edgeCost u e.1 e.2 else 0 := by
  rcases hsq with ⟨ha1, ha2, ha3, ha4, hne_au, hne_av, hne_ar, hne_uv, hne_ur, hne_vr⟩
  set l₁ := loop x w u₀ v₀ r₀
  set l₂ := loop x w r₀ v₀ u₀
  set U := walkPerm x w u₀
  set V := walkPerm x w v₀
  set R := walkPerm x w r₀
  have hc1 := walkPerm_loop_conj hne_au hne_av hne_ar hne_uv hne_ur hne_vr
  have hc2 := walkPerm_loop_conj hne_ar hne_av hne_au hne_vr.symm hne_ur.symm hne_uv.symm
  have hp' : p = U ∨ p = V ∨ p = R := by
    rcases hp with h | h | h
    · left; dsimp only [U]; rw [← h, perm_apply_inv]
    · right; left; dsimp only [V]; rw [← h, perm_apply_inv]
    · right; right; dsimp only [R]; rw [← h, perm_apply_inv]
  have hq' : q = U ∨ q = V ∨ q = R := by
    rcases hq with h | h | h
    · left; dsimp only [U]; rw [← h, perm_apply_inv]
    · right; left; dsimp only [V]; rw [← h, perm_apply_inv]
    · right; right; dsimp only [R]; rw [← h, perm_apply_inv]
  have hpair : pairE p q (u x) ≤
      (1 / 4 : ℝ) * (sqn (fun σ => u x (σ ∘ walkPerm x l₁) - u x σ) +
                     sqn (fun σ => u x (σ ∘ walkPerm x l₂) - u x σ)) := by
    rcases hp' with rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl
    · exact absurd rfl hpq
    · exact pairE_le_of_three_cycles u hc1 hc2
    · rw [add_comm]
      exact pairE_le_of_three_cycles u
        ⟨hc2.2.2.1, hc2.1, hc2.2.1, fun z h1 h2 h3 => hc2.2.2.2 z h2 h3 h1⟩
        ⟨hc1.2.1, hc1.2.2.1, hc1.1, fun z h1 h2 h3 => hc1.2.2.2 z h3 h1 h2⟩
    · rw [add_comm]
      exact pairE_le_of_three_cycles u
        ⟨hc2.2.1, hc2.2.2.1, hc2.1, fun z h1 h2 h3 => hc2.2.2.2 z h3 h1 h2⟩
        ⟨hc1.2.2.1, hc1.1, hc1.2.1, fun z h1 h2 h3 => hc1.2.2.2 z h2 h3 h1⟩
    · exact absurd rfl hpq
    · exact pairE_le_of_three_cycles u
        ⟨hc1.2.1, hc1.2.2.1, hc1.1, fun z h1 h2 h3 => hc1.2.2.2 z h3 h1 h2⟩
        ⟨hc2.2.2.1, hc2.1, hc2.2.1, fun z h1 h2 h3 => hc2.2.2.2 z h2 h3 h1⟩
    · exact pairE_le_of_three_cycles u
        ⟨hc1.2.2.1, hc1.1, hc1.2.1, fun z h1 h2 h3 => hc1.2.2.2 z h2 h3 h1⟩
        ⟨hc2.2.1, hc2.2.2.1, hc2.1, fun z h1 h2 h3 => hc2.2.2.2 z h3 h1 h2⟩
    · rw [add_comm]
      exact pairE_le_of_three_cycles u hc2 hc1
    · exact absurd rfl hpq
  have ht1 : sqn (fun σ => u x (σ ∘ walkPerm x l₁) - u x σ) ≤
      (l₁.length : ℝ) * walkEdgeSum u x l₁ := by
    have h := walk_transport_sqn u x l₁
    rwa [walkLast_loop] at h
  have ht2 : sqn (fun σ => u x (σ ∘ walkPerm x l₂) - u x σ) ≤
      (l₂.length : ℝ) * walkEdgeSum u x l₂ := by
    have h := walk_transport_sqn u x l₂
    rwa [walkLast_loop] at h
  have hlen1 : (l₁.length : ℝ) ≤ 2 * (Mlen : ℝ) + 4 := by
    simp only [l₁, length_loop]
    have : (w.length : ℝ) ≤ (Mlen : ℝ) := by exact_mod_cast hlen
    push_cast; linarith
  have hlen2 : (l₂.length : ℝ) ≤ 2 * (Mlen : ℝ) + 4 := by
    simp only [l₂, length_loop]
    have : (w.length : ℝ) ≤ (Mlen : ℝ) := by exact_mod_cast hlen
    push_cast; linarith
  have hsum_eq : walkEdgeSum u x l₂ = walkEdgeSum u x l₁ := by
    simp only [l₁, l₂, walkEdgeSum_loop, walkEdgeSum_square_rev]
  have hw_sq : IsWalk CellAdj (walkLast x w) [u₀, v₀, r₀, walkLast x w] :=
    ⟨ha1, ha2, ha3, ha4, trivial⟩
  have hP_sq : ∀ z ∈ walkLast x w :: [u₀, v₀, r₀, walkLast x w], P z := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact hPw _ (walkLast_mem x w)
    · exact hPu
    · exact hPv
    · exact hPr
    · exact hPw _ (walkLast_mem x w)
  have hB_sq : ∀ e ∈ cellBonds L₁ L₂, bondCount e (walkLast x w) [u₀, v₀, r₀, walkLast x w] ≤ 4 := by
    intro e _
    exact bondCount_le_length e _ _
  have hE1 : walkEdgeSum u x w ≤
      (Mbond : ℝ) * ∑ e ∈ cellBonds L₁ L₂, if P e.1 then edgeCost u e.1 e.2 else 0 :=
    walkEdgeSum_le_of_bondCount u hw hPw hB
  have hE2 : walkEdgeSum u (walkLast x w) [u₀, v₀, r₀, walkLast x w] ≤
      (4 : ℝ) * ∑ e ∈ cellBonds L₁ L₂, if P e.1 then edgeCost u e.1 e.2 else 0 := by
    simpa using walkEdgeSum_le_of_bondCount u hw_sq hP_sq hB_sq
  have hEl1 : walkEdgeSum u x l₁ ≤
      (2 * (Mbond : ℝ) + 4) * ∑ e ∈ cellBonds L₁ L₂, if P e.1 then edgeCost u e.1 e.2 else 0 := by
    simp only [l₁, walkEdgeSum_loop]
    linarith
  have hEl1_nn : 0 ≤ walkEdgeSum u x l₁ := by
    rw [walkEdgeSum_eq_sum_bondCount u x l₁ (isWalk_loop (fun _ _ => cellAdj_symm) hw ha1 ha2 ha3 ha4)]
    exact Finset.sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (edgeCost_nonneg u e.1 e.2)
  have hS_nn : 0 ≤ ∑ e ∈ cellBonds L₁ L₂, if P e.1 then edgeCost u e.1 e.2 else 0 :=
    Finset.sum_nonneg fun e _ => by split_ifs <;> [exact edgeCost_nonneg u e.1 e.2; exact le_rfl]
  have hmul1 : (l₁.length : ℝ) * walkEdgeSum u x l₁ ≤
      (2 * (Mlen : ℝ) + 4) * walkEdgeSum u x l₁ :=
    mul_le_mul_of_nonneg_right hlen1 hEl1_nn
  have hmul2 : (l₂.length : ℝ) * walkEdgeSum u x l₂ ≤
      (2 * (Mlen : ℝ) + 4) * walkEdgeSum u x l₁ := by
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_right hlen2 hEl1_nn
  have hmul3 : (2 * (Mlen : ℝ) + 4) * walkEdgeSum u x l₁ ≤
      (2 * (Mlen : ℝ) + 4) * ((2 * (Mbond : ℝ) + 4) *
        ∑ e ∈ cellBonds L₁ L₂, if P e.1 then edgeCost u e.1 e.2 else 0) :=
    mul_le_mul_of_nonneg_left hEl1 (by positivity)
  linarith

/-! ### Distances, corridors, and discrete staircases -/

private def dist1 {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) : ℕ :=
  ((b.1.val : ℤ) - (a.1.val : ℤ)).natAbs + ((b.2.val : ℤ) - (a.2.val : ℤ)).natAbs

private def distInf {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) : ℕ :=
  max ((a.1.val : ℤ) - (b.1.val : ℤ)).natAbs ((a.2.val : ℤ) - (b.2.val : ℤ)).natAbs

private lemma dist1_eq_zero_iff {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) :
    dist1 a b = 0 ↔ a = b := by
  unfold dist1
  constructor
  · intro h
    apply Prod.ext <;> apply Fin.ext <;> omega
  · rintro rfl; simp

private lemma distInf_eq_zero_iff {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) :
    distInf a b = 0 ↔ a = b := by
  unfold distInf
  constructor
  · intro h
    apply Prod.ext <;> apply Fin.ext <;> omega
  · rintro rfl; simp

private lemma distInf_symm {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) : distInf a b = distInf b a := by
  unfold distInf; omega

private lemma distInf_le_one_of_cellAdj {L₁ L₂ : ℕ} {a b : CellPt L₁ L₂} (h : CellAdj a b) :
    distInf a b ≤ 1 := by
  unfold CellAdj at h
  unfold distInf
  rcases h with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩
  · rw [h2]; omega
  · rw [h2]; omega
  · rw [h1]; omega
  · rw [h1]; omega

private def NearSeg {L₁ L₂ : ℕ} (R : ℕ) (a b z : CellPt L₁ L₂) : Prop :=
  (((z.1.val : ℤ) - (a.1.val : ℤ)) * ((b.2.val : ℤ) - (a.2.val : ℤ)) -
   ((z.2.val : ℤ) - (a.2.val : ℤ)) * ((b.1.val : ℤ) - (a.1.val : ℤ))).natAbs ≤
    R * (((b.1.val : ℤ) - (a.1.val : ℤ)).natAbs +
         ((b.2.val : ℤ) - (a.2.val : ℤ)).natAbs + 1)

private instance {L₁ L₂ : ℕ} (R : ℕ) (a b : CellPt L₁ L₂) :
    DecidablePred (NearSeg R a b) := fun z => by
  unfold NearSeg; infer_instance

private def InBBox {L₁ L₂ : ℕ} (R : ℕ) (a b z : CellPt L₁ L₂) : Prop :=
  min (a.1.val : ℤ) (b.1.val : ℤ) - (R : ℤ) ≤ (z.1.val : ℤ) ∧
  (z.1.val : ℤ) ≤ max (a.1.val : ℤ) (b.1.val : ℤ) + (R : ℤ) ∧
  min (a.2.val : ℤ) (b.2.val : ℤ) - (R : ℤ) ≤ (z.2.val : ℤ) ∧
  (z.2.val : ℤ) ≤ max (a.2.val : ℤ) (b.2.val : ℤ) + (R : ℤ)

private instance {L₁ L₂ : ℕ} (R : ℕ) (a b : CellPt L₁ L₂) :
    DecidablePred (InBBox R a b) := fun z => by
  unfold InBBox; infer_instance

private def SegCorridor {L₁ L₂ : ℕ} (R : ℕ) (a b z : CellPt L₁ L₂) : Prop :=
  NearSeg R a b z ∧ InBBox R a b z

private instance {L₁ L₂ : ℕ} (R : ℕ) (a b : CellPt L₁ L₂) :
    DecidablePred (SegCorridor R a b) := fun z => by
  unfold SegCorridor; infer_instance

private lemma nearSeg_mono {L₁ L₂ : ℕ} {R R' : ℕ} {a b z : CellPt L₁ L₂}
    (hR : R ≤ R') (h : NearSeg R a b z) : NearSeg R' a b z :=
  le_trans h (Nat.mul_le_mul_right _ hR)

private lemma segCorridor_mono {L₁ L₂ : ℕ} {R R' : ℕ} {a b z : CellPt L₁ L₂}
    (hR : R ≤ R') (h : SegCorridor R a b z) : SegCorridor R' a b z := by
  refine ⟨nearSeg_mono hR h.1, ?_⟩
  have h2 := h.2
  unfold InBBox at h2 ⊢
  omega

private lemma segCorridor_of_distInf {L₁ L₂ : ℕ} {R d : ℕ} {a b w z : CellPt L₁ L₂}
    (hw : SegCorridor R a b w) (hd : distInf z w ≤ d) :
    SegCorridor (R + d) a b z := by
  unfold distInf at hd
  have hd1 : ((z.1.val : ℤ) - (w.1.val : ℤ)).natAbs ≤ d := le_trans (le_max_left _ _) hd
  have hd2 : ((z.2.val : ℤ) - (w.2.val : ℤ)).natAbs ≤ d := le_trans (le_max_right _ _) hd
  constructor
  · have hw1 := hw.1
    unfold NearSeg at hw1 ⊢
    set bx : ℤ := (b.1.val : ℤ) - (a.1.val : ℤ)
    set by_ : ℤ := (b.2.val : ℤ) - (a.2.val : ℤ)
    have hEq :
        ((z.1.val : ℤ) - (a.1.val : ℤ)) * by_ - ((z.2.val : ℤ) - (a.2.val : ℤ)) * bx =
        (((w.1.val : ℤ) - (a.1.val : ℤ)) * by_ - ((w.2.val : ℤ) - (a.2.val : ℤ)) * bx) +
        (((z.1.val : ℤ) - (w.1.val : ℤ)) * by_ + (-(((z.2.val : ℤ) - (w.2.val : ℤ)) * bx))) := by
      ring
    rw [hEq]
    calc
      ((((w.1.val : ℤ) - (a.1.val : ℤ)) * by_ - ((w.2.val : ℤ) - (a.2.val : ℤ)) * bx) +
        (((z.1.val : ℤ) - (w.1.val : ℤ)) * by_ +
          (-(((z.2.val : ℤ) - (w.2.val : ℤ)) * bx)))).natAbs
          ≤ (((w.1.val : ℤ) - (a.1.val : ℤ)) * by_ - ((w.2.val : ℤ) - (a.2.val : ℤ)) * bx).natAbs +
            ((((z.1.val : ℤ) - (w.1.val : ℤ)) * by_).natAbs +
              (((z.2.val : ℤ) - (w.2.val : ℤ)) * bx).natAbs) := by
            have h1 := Int.natAbs_add_le
              (((w.1.val : ℤ) - (a.1.val : ℤ)) * by_ - ((w.2.val : ℤ) - (a.2.val : ℤ)) * bx)
              (((z.1.val : ℤ) - (w.1.val : ℤ)) * by_ + (-(((z.2.val : ℤ) - (w.2.val : ℤ)) * bx)))
            have h2 := Int.natAbs_add_le
              (((z.1.val : ℤ) - (w.1.val : ℤ)) * by_)
              (-(((z.2.val : ℤ) - (w.2.val : ℤ)) * bx))
            rw [Int.natAbs_neg] at h2
            omega
      _ = (((w.1.val : ℤ) - (a.1.val : ℤ)) * by_ - ((w.2.val : ℤ) - (a.2.val : ℤ)) * bx).natAbs +
            (((z.1.val : ℤ) - (w.1.val : ℤ)).natAbs * by_.natAbs +
              ((z.2.val : ℤ) - (w.2.val : ℤ)).natAbs * bx.natAbs) := by
            rw [Int.natAbs_mul, Int.natAbs_mul]
      _ ≤ R * (bx.natAbs + by_.natAbs + 1) + (d * by_.natAbs + d * bx.natAbs) := by
            have hmul1 := Nat.mul_le_mul_right by_.natAbs hd1
            have hmul2 := Nat.mul_le_mul_right bx.natAbs hd2
            omega
      _ ≤ (R + d) * (bx.natAbs + by_.natAbs + 1) := by
            have hmul : (R + d) * (bx.natAbs + by_.natAbs + 1) =
                R * (bx.natAbs + by_.natAbs + 1) + d * bx.natAbs + d * by_.natAbs + d := by ring
            omega
  · have hw2 := hw.2
    unfold InBBox at hw2 ⊢
    omega

private lemma segCorridor_shift_snd {L₁ L₂ : ℕ} {R : ℕ} {a b b' z : CellPt L₁ L₂}
    (hb : b' = b ∨ CellAdj b' b) (hz : SegCorridor R a b' z) :
    SegCorridor (4 * R + 2) a b z := by
  rcases hb with rfl | hadj
  · exact segCorridor_mono (by omega) hz
  · have hstep : ((b.1.val : ℤ) - (b'.1.val : ℤ)).natAbs ≤ 1 ∧
        ((b.2.val : ℤ) - (b'.2.val : ℤ)).natAbs ≤ 1 := by
      have h := distInf_le_one_of_cellAdj (cellAdj_symm hadj)
      unfold distInf at h
      exact ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h⟩
    have hstep_sum : ((b.1.val : ℤ) - (b'.1.val : ℤ)).natAbs +
        ((b.2.val : ℤ) - (b'.2.val : ℤ)).natAbs = 1 := by
      unfold CellAdj at hadj
      rcases hadj with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩
      · rw [h2]; omega
      · rw [h2]; omega
      · rw [h1]; omega
      · rw [h1]; omega
    constructor
    · have hz1 := hz.1
      unfold NearSeg at hz1 ⊢
      set bx : ℤ := (b.1.val : ℤ) - (a.1.val : ℤ)
      set by_ : ℤ := (b.2.val : ℤ) - (a.2.val : ℤ)
      set bx' : ℤ := (b'.1.val : ℤ) - (a.1.val : ℤ)
      set by' : ℤ := (b'.2.val : ℤ) - (a.2.val : ℤ)
      set ex : ℤ := (b.1.val : ℤ) - (b'.1.val : ℤ)
      set ey : ℤ := (b.2.val : ℤ) - (b'.2.val : ℤ)
      have hbb : bx'.natAbs + by'.natAbs ≤ bx.natAbs + by_.natAbs + 1 := by omega
      have hzx : ((z.1.val : ℤ) - (a.1.val : ℤ)).natAbs ≤ bx'.natAbs + R := by
        have hb := hz.2; unfold InBBox at hb; omega
      have hzy : ((z.2.val : ℤ) - (a.2.val : ℤ)).natAbs ≤ by'.natAbs + R := by
        have hb := hz.2; unfold InBBox at hb; omega
      have hEq :
          ((z.1.val : ℤ) - (a.1.val : ℤ)) * by_ - ((z.2.val : ℤ) - (a.2.val : ℤ)) * bx =
          (((z.1.val : ℤ) - (a.1.val : ℤ)) * by' - ((z.2.val : ℤ) - (a.2.val : ℤ)) * bx') +
          (((z.1.val : ℤ) - (a.1.val : ℤ)) * ey + (-(((z.2.val : ℤ) - (a.2.val : ℤ)) * ex))) := by
        simp only [bx, by_, bx', by', ex, ey]; ring
      rw [hEq]
      have htri :
          ((((z.1.val : ℤ) - (a.1.val : ℤ)) * by' - ((z.2.val : ℤ) - (a.2.val : ℤ)) * bx') +
            (((z.1.val : ℤ) - (a.1.val : ℤ)) * ey +
              (-(((z.2.val : ℤ) - (a.2.val : ℤ)) * ex)))).natAbs ≤
          (((z.1.val : ℤ) - (a.1.val : ℤ)) * by' - ((z.2.val : ℤ) - (a.2.val : ℤ)) * bx').natAbs +
            (((z.1.val : ℤ) - (a.1.val : ℤ)).natAbs * ey.natAbs +
              ((z.2.val : ℤ) - (a.2.val : ℤ)).natAbs * ex.natAbs) := by
        have h1 := Int.natAbs_add_le
          (((z.1.val : ℤ) - (a.1.val : ℤ)) * by' - ((z.2.val : ℤ) - (a.2.val : ℤ)) * bx')
          (((z.1.val : ℤ) - (a.1.val : ℤ)) * ey + (-(((z.2.val : ℤ) - (a.2.val : ℤ)) * ex)))
        have h2 := Int.natAbs_add_le
          (((z.1.val : ℤ) - (a.1.val : ℤ)) * ey)
          (-(((z.2.val : ℤ) - (a.2.val : ℤ)) * ex))
        rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul] at h2
        omega
      have he1 : ((z.1.val : ℤ) - (a.1.val : ℤ)).natAbs * ey.natAbs ≤ bx'.natAbs + R := by
        calc ((z.1.val : ℤ) - (a.1.val : ℤ)).natAbs * ey.natAbs
            ≤ (bx'.natAbs + R) * 1 := Nat.mul_le_mul hzx hstep.2
          _ = bx'.natAbs + R := Nat.mul_one _
      have he2 : ((z.2.val : ℤ) - (a.2.val : ℤ)).natAbs * ex.natAbs ≤ by'.natAbs + R := by
        calc ((z.2.val : ℤ) - (a.2.val : ℤ)).natAbs * ex.natAbs
            ≤ (by'.natAbs + R) * 1 := Nat.mul_le_mul hzy hstep.1
          _ = by'.natAbs + R := Nat.mul_one _
      have hRmul : R * (bx'.natAbs + by'.natAbs + 1) ≤ R * (bx.natAbs + by_.natAbs + 2) :=
        Nat.mul_le_mul_left R (by omega)
      have hR1 : R * (bx.natAbs + by_.natAbs + 2) =
          R * (bx.natAbs + by_.natAbs) + 2 * R := by ring
      have hR2 : (4 * R + 2) * (bx.natAbs + by_.natAbs + 1) =
          4 * (R * (bx.natAbs + by_.natAbs)) + 4 * R + 2 * (bx.natAbs + by_.natAbs) + 2 := by
        ring
      omega
    · have hb := hz.2
      unfold InBBox at hb ⊢
      omega

private lemma nearSeg_of_cellAdj_corridor {L₁ L₂ : ℕ} {R : ℕ} {x y p z : CellPt L₁ L₂}
    (hxy : CellAdj x y) (h : SegCorridor R x y z ∨ SegCorridor R y p z) :
    NearSeg (R + 1) y p z := by
  rcases h with h1 | h2
  · have hdy : ((z.1.val : ℤ) - (y.1.val : ℤ)).natAbs ≤ R + 1 ∧
        ((z.2.val : ℤ) - (y.2.val : ℤ)).natAbs ≤ R + 1 := by
      have hbox := h1.2
      unfold InBBox at hbox
      have hadj := distInf_le_one_of_cellAdj hxy
      unfold distInf at hadj
      omega
    unfold NearSeg
    set px : ℤ := (p.1.val : ℤ) - (y.1.val : ℤ)
    set py : ℤ := (p.2.val : ℤ) - (y.2.val : ℤ)
    have htri :
        (((z.1.val : ℤ) - (y.1.val : ℤ)) * py - ((z.2.val : ℤ) - (y.2.val : ℤ)) * px).natAbs ≤
        ((z.1.val : ℤ) - (y.1.val : ℤ)).natAbs * py.natAbs +
          ((z.2.val : ℤ) - (y.2.val : ℤ)).natAbs * px.natAbs := by
      rw [sub_eq_add_neg]
      have h1 := Int.natAbs_add_le (((z.1.val : ℤ) - (y.1.val : ℤ)) * py)
        (-(((z.2.val : ℤ) - (y.2.val : ℤ)) * px))
      rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul] at h1
      exact h1
    have hm1 := Nat.mul_le_mul_right py.natAbs hdy.1
    have hm2 := Nat.mul_le_mul_right px.natAbs hdy.2
    have hmul : (R + 1) * (px.natAbs + py.natAbs + 1) =
        (R + 1) * px.natAbs + (R + 1) * py.natAbs + (R + 1) := by ring
    omega
  · exact nearSeg_mono (Nat.le_succ R) h2.1

/-! ### Discrete rational-rounding staircase path -/

private def stairX {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) (k : ℕ) : ℕ :=
  if dist1 a b = 0 then 0
  else (min k (dist1 a b) * ((b.1.val : ℤ) - (a.1.val : ℤ)).natAbs) / dist1 a b

private def stairY {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) (k : ℕ) : ℕ :=
  min k (dist1 a b) - stairX a b k

private lemma stairX_le_dx {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) (k : ℕ) :
    stairX a b k ≤ ((b.1.val : ℤ) - (a.1.val : ℤ)).natAbs := by
  unfold stairX
  split_ifs with hN
  · exact Nat.zero_le _
  · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (Nat.min_le_right _ _))

private lemma stairX_le_min {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) (k : ℕ) :
    stairX a b k ≤ min k (dist1 a b) := by
  unfold stairX
  split_ifs with hN
  · exact Nat.zero_le _
  · apply Nat.div_le_of_le_mul
    have hdx : ((b.1.val : ℤ) - (a.1.val : ℤ)).natAbs ≤ dist1 a b := by unfold dist1; omega
    calc min k (dist1 a b) * ((b.1.val : ℤ) - (a.1.val : ℤ)).natAbs
        ≤ min k (dist1 a b) * dist1 a b := Nat.mul_le_mul_left _ hdx
      _ = dist1 a b * min k (dist1 a b) := Nat.mul_comm _ _

private lemma stairY_le_dy {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) (k : ℕ) :
    stairY a b k ≤ ((b.2.val : ℤ) - (a.2.val : ℤ)).natAbs := by
  unfold stairY stairX
  set dx := ((b.1.val : ℤ) - (a.1.val : ℤ)).natAbs
  set dy := ((b.2.val : ℤ) - (a.2.val : ℤ)).natAbs
  set N := dist1 a b
  set m := min k N
  have hNdef : N = dx + dy := rfl
  split_ifs with hN
  · simp [m, hN]
  · have hpos : 0 < N := Nat.pos_of_ne_zero hN
    by_cases hmd : m ≤ dy
    · exact le_trans (Nat.sub_le _ _) hmd
    · have hsub : m - dy ≤ (m * dx) / N := by
        rw [Nat.le_div_iff_mul_le hpos]
        have hmN : m ≤ N := Nat.min_le_right _ _
        have h1 : (m - dy) * N + dy * N = m * N := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have h2 : m * N = m * dx + m * dy := by rw [hNdef, Nat.mul_add]
        have h3 : m * dy ≤ dy * N := by rw [Nat.mul_comm dy N]; exact Nat.mul_le_mul_right dy hmN
        omega
      exact Nat.sub_le_iff_le_add.mpr (by
        have h1 : m - dy + dy = m := Nat.sub_add_cancel (by omega)
        rw [Nat.add_comm]
        calc m = m - dy + dy := h1.symm
          _ ≤ (m * dx) / N + dy := Nat.add_le_add_right hsub dy)

private lemma stairX_add_stairY {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) (k : ℕ) :
    stairX a b k + stairY a b k = min k (dist1 a b) := by
  unfold stairY
  have := stairX_le_min a b k
  omega

private def stairPt {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) (k : ℕ) : CellPt L₁ L₂ :=
  (⟨if a.1.val ≤ b.1.val then a.1.val + stairX a b k else a.1.val - stairX a b k, by
      have hx := stairX_le_dx a b k
      have ha1 := a.1.isLt
      have hb1 := b.1.isLt
      split_ifs <;> omega⟩,
   ⟨if a.2.val ≤ b.2.val then a.2.val + stairY a b k else a.2.val - stairY a b k, by
      have hy := stairY_le_dy a b k
      have ha2 := a.2.isLt
      have hb2 := b.2.isLt
      split_ifs <;> omega⟩)

private lemma stairPt_zero {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) : stairPt a b 0 = a := by
  have hx : stairX a b 0 = 0 := by unfold stairX; split_ifs <;> simp
  have hy : stairY a b 0 = 0 := by unfold stairY; simp [hx]
  apply Prod.ext <;> apply Fin.ext <;> simp [stairPt, hx, hy]

private lemma stairPt_end {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) : stairPt a b (dist1 a b) = b := by
  set dx := ((b.1.val : ℤ) - (a.1.val : ℤ)).natAbs
  set dy := ((b.2.val : ℤ) - (a.2.val : ℤ)).natAbs
  have hN : dist1 a b = dx + dy := rfl
  by_cases h0 : dist1 a b = 0
  · have hab : a = b := (dist1_eq_zero_iff a b).mp h0
    subst hab
    rw [h0, stairPt_zero]
  · have hpos : 0 < dist1 a b := Nat.pos_of_ne_zero h0
    have hx : stairX a b (dist1 a b) = dx := by
      unfold stairX
      simp only [h0, ↓reduceIte, min_self]
      exact Nat.mul_div_cancel_left dx hpos
    have hy : stairY a b (dist1 a b) = dy := by
      unfold stairY
      simp only [min_self, hx]
      omega
    apply Prod.ext <;> apply Fin.ext <;> simp only [stairPt, hx, hy] <;> split_ifs <;> omega

private lemma stairX_step {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) {k : ℕ} (hk : k < dist1 a b) :
    stairX a b k ≤ stairX a b (k + 1) ∧ stairX a b (k + 1) ≤ stairX a b k + 1 := by
  unfold stairX
  set dx := ((b.1.val : ℤ) - (a.1.val : ℤ)).natAbs
  set N := dist1 a b
  have hpos : 0 < N := by omega
  have hne : N ≠ 0 := Nat.ne_of_gt hpos
  simp only [hne, ↓reduceIte, show min k N = k by omega, show min (k + 1) N = k + 1 by omega]
  constructor
  · exact Nat.div_le_div_right (Nat.mul_le_mul_right dx (Nat.le_succ k))
  · have hdx : dx ≤ N := by dsimp only [N, dx, dist1]; omega
    calc ((k + 1) * dx) / N
        = (k * dx + dx) / N := by rw [Nat.succ_mul]
      _ ≤ (k * dx + N) / N := Nat.div_le_div_right (Nat.add_le_add_left hdx _)
      _ = (k * dx) / N + 1 := Nat.add_div_right _ hpos

private lemma stairY_step {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) {k : ℕ} (hk : k < dist1 a b) :
    stairY a b k ≤ stairY a b (k + 1) ∧ stairY a b (k + 1) ≤ stairY a b k + 1 := by
  have hx := stairX_step a b hk
  have h1 := stairX_add_stairY a b k
  have h2 := stairX_add_stairY a b (k + 1)
  omega

private lemma stairPt_adj {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) {k : ℕ} (hk : k < dist1 a b) :
    CellAdj (stairPt a b k) (stairPt a b (k + 1)) := by
  have hx := stairX_step a b hk
  have h1 := stairX_add_stairY a b k
  have h2 := stairX_add_stairY a b (k + 1)
  have hxd := stairX_le_dx a b (k + 1)
  have hyd := stairY_le_dy a b (k + 1)
  have hsum : stairX a b (k + 1) + stairY a b (k + 1) = stairX a b k + stairY a b k + 1 := by omega
  by_cases hxeq : stairX a b (k + 1) = stairX a b k
  · right
    have hyeq : stairY a b (k + 1) = stairY a b k + 1 := by omega
    refine ⟨Fin.ext (by simp [stairPt, hxeq]), ?_⟩
    simp only [stairPt, hyeq]
    split_ifs <;> omega
  · left
    have hxinc : stairX a b (k + 1) = stairX a b k + 1 := by omega
    have hyeq : stairY a b (k + 1) = stairY a b k := by omega
    refine ⟨?_, Fin.ext (by simp [stairPt, hyeq])⟩
    simp only [stairPt, hxinc]
    split_ifs <;> omega

private lemma stairX_mono {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) {k₁ k₂ : ℕ}
    (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ dist1 a b) : stairX a b k₁ ≤ stairX a b k₂ := by
  induction h12 with
  | refl => exact le_rfl
  | @step m hm ih =>
    exact le_trans (ih (Nat.le_of_succ_le hk₂)) (stairX_step a b (Nat.lt_of_succ_le hk₂)).1

private lemma stairY_mono {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) {k₁ k₂ : ℕ}
    (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ dist1 a b) : stairY a b k₁ ≤ stairY a b k₂ := by
  induction h12 with
  | refl => exact le_rfl
  | @step m hm ih =>
    exact le_trans (ih (Nat.le_of_succ_le hk₂)) (stairY_step a b (Nat.lt_of_succ_le hk₂)).1

private lemma stairPt_dist_eq {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) {k₁ k₂ : ℕ}
    (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ dist1 a b) :
    (((stairPt a b k₂).1.val : ℤ) - ((stairPt a b k₁).1.val : ℤ)).natAbs +
    (((stairPt a b k₂).2.val : ℤ) - ((stairPt a b k₁).2.val : ℤ)).natAbs = k₂ - k₁ := by
  have hx := stairX_mono a b h12 hk₂
  have hy := stairY_mono a b h12 hk₂
  have h1 := stairX_add_stairY a b k₁
  have h2 := stairX_add_stairY a b k₂
  have hxd1 := stairX_le_dx a b k₁
  have hxd2 := stairX_le_dx a b k₂
  have hyd1 := stairY_le_dy a b k₁
  have hyd2 := stairY_le_dy a b k₂
  simp only [stairPt]
  split_ifs <;> omega

private lemma stairPt_injOn {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≤ dist1 a b) (hk₂ : k₂ ≤ dist1 a b)
    (heq : stairPt a b k₁ = stairPt a b k₂) : k₁ = k₂ := by
  rcases le_total k₁ k₂ with h | h
  · have hd := stairPt_dist_eq a b h hk₂
    rw [heq] at hd
    simp only [sub_self, Int.natAbs_zero, add_zero] at hd
    omega
  · have hd := stairPt_dist_eq a b h hk₁
    rw [heq] at hd
    simp only [sub_self, Int.natAbs_zero, add_zero] at hd
    omega

private lemma stairPt_segCorridor {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) (k : ℕ) :
    SegCorridor 1 a b (stairPt a b k) := by
  have hxd := stairX_le_dx a b k
  have hyd := stairY_le_dy a b k
  constructor
  · unfold NearSeg
    set X := stairX a b k with hX_eq
    set Y := stairY a b k with hY_eq
    set dx := ((b.1.val : ℤ) - (a.1.val : ℤ)).natAbs
    set dy := ((b.2.val : ℤ) - (a.2.val : ℤ)).natAbs
    set N := dist1 a b
    set m := min k N
    have hN : N = dx + dy := rfl
    have hXY : X + Y = m := stairX_add_stairY a b k
    have hcross :
        ((((stairPt a b k).1.val : ℤ) - (a.1.val : ℤ)) * ((b.2.val : ℤ) - (a.2.val : ℤ)) -
         (((stairPt a b k).2.val : ℤ) - (a.2.val : ℤ)) * ((b.1.val : ℤ) - (a.1.val : ℤ))).natAbs =
        ((X : ℤ) * (dy : ℤ) - (Y : ℤ) * (dx : ℤ)).natAbs := by
      simp only [stairPt, ← hX_eq, ← hY_eq]
      by_cases h1 : a.1.val ≤ b.1.val <;> by_cases h2 : a.2.val ≤ b.2.val
      · simp only [h1, h2, ↓reduceIte]
        have he1 : ((a.1.val + X : ℕ) : ℤ) - (a.1.val : ℤ) = (X : ℤ) := by omega
        have he2 : ((a.2.val + Y : ℕ) : ℤ) - (a.2.val : ℤ) = (Y : ℤ) := by omega
        have hb1 : (b.1.val : ℤ) - (a.1.val : ℤ) = (dx : ℤ) := by omega
        have hb2 : (b.2.val : ℤ) - (a.2.val : ℤ) = (dy : ℤ) := by omega
        rw [he1, he2, hb1, hb2]
      · simp only [h1, h2, ↓reduceIte]
        have he1 : ((a.1.val + X : ℕ) : ℤ) - (a.1.val : ℤ) = (X : ℤ) := by omega
        have he2 : ((a.2.val - Y : ℕ) : ℤ) - (a.2.val : ℤ) = -(Y : ℤ) := by omega
        have hb1 : (b.1.val : ℤ) - (a.1.val : ℤ) = (dx : ℤ) := by omega
        have hb2 : (b.2.val : ℤ) - (a.2.val : ℤ) = -(dy : ℤ) := by omega
        rw [he1, he2, hb1, hb2]
        have : (X : ℤ) * -(dy : ℤ) - -(Y : ℤ) * (dx : ℤ) =
            -((X : ℤ) * (dy : ℤ) - (Y : ℤ) * (dx : ℤ)) := by ring
        rw [this, Int.natAbs_neg]
      · simp only [h1, h2, ↓reduceIte]
        have he1 : ((a.1.val - X : ℕ) : ℤ) - (a.1.val : ℤ) = -(X : ℤ) := by omega
        have he2 : ((a.2.val + Y : ℕ) : ℤ) - (a.2.val : ℤ) = (Y : ℤ) := by omega
        have hb1 : (b.1.val : ℤ) - (a.1.val : ℤ) = -(dx : ℤ) := by omega
        have hb2 : (b.2.val : ℤ) - (a.2.val : ℤ) = (dy : ℤ) := by omega
        rw [he1, he2, hb1, hb2]
        have : -(X : ℤ) * (dy : ℤ) - (Y : ℤ) * -(dx : ℤ) =
            -((X : ℤ) * (dy : ℤ) - (Y : ℤ) * (dx : ℤ)) := by ring
        rw [this, Int.natAbs_neg]
      · simp only [h1, h2, ↓reduceIte]
        have he1 : ((a.1.val - X : ℕ) : ℤ) - (a.1.val : ℤ) = -(X : ℤ) := by omega
        have he2 : ((a.2.val - Y : ℕ) : ℤ) - (a.2.val : ℤ) = -(Y : ℤ) := by omega
        have hb1 : (b.1.val : ℤ) - (a.1.val : ℤ) = -(dx : ℤ) := by omega
        have hb2 : (b.2.val : ℤ) - (a.2.val : ℤ) = -(dy : ℤ) := by omega
        rw [he1, he2, hb1, hb2]
        have : -(X : ℤ) * -(dy : ℤ) - -(Y : ℤ) * -(dx : ℤ) =
            (X : ℤ) * (dy : ℤ) - (Y : ℤ) * (dx : ℤ) := by ring
        rw [this]
    rw [hcross]
    by_cases h0 : N = 0
    · have hdx0 : dx = 0 := by omega
      have hdy0 : dy = 0 := by omega
      simp [hdx0, hdy0]
    · have hpos : 0 < N := Nat.pos_of_ne_zero h0
      have hXdef : X = (m * dx) / N := by
        rw [hX_eq]; unfold stairX; simp only [show dist1 a b ≠ 0 from h0, ↓reduceIte]; rfl
      have hdivmod : N * X + (m * dx) % N = m * dx := by
        rw [hXdef]; exact Nat.div_add_mod (m * dx) N
      have hdiff : (X : ℤ) * (dy : ℤ) - (Y : ℤ) * (dx : ℤ) = -(((m * dx) % N : ℕ) : ℤ) := by
        have hY : (Y : ℤ) = (m : ℤ) - (X : ℤ) := by omega
        have hN' : (N : ℤ) = (dx : ℤ) + (dy : ℤ) := by omega
        have hdm' : (N : ℤ) * (X : ℤ) + (((m * dx) % N : ℕ) : ℤ) = (m : ℤ) * (dx : ℤ) := by
          exact_mod_cast hdivmod
        rw [hY]
        linear_combination hdm' - (X : ℤ) * hN'
      rw [hdiff, Int.natAbs_neg, Int.natAbs_natCast]
      have hlt : (m * dx) % N < N := Nat.mod_lt _ hpos
      omega
  · unfold InBBox
    simp only [stairPt]
    split_ifs <;> omega

private lemma stair_near_card_le {L₁ L₂ : ℕ} (a b z : CellPt L₁ L₂) :
    ((Finset.Ico 0 (dist1 a b)).filter fun j => distInf z (stairPt a b j) ≤ 1).card ≤ 5 := by
  set S := (Finset.Ico 0 (dist1 a b)).filter fun j => distInf z (stairPt a b j) ≤ 1
  by_cases hS : S.Nonempty
  · set m := S.min' hS
    have hm_mem : m ∈ S := Finset.min'_mem S hS
    have hm_lt : m < dist1 a b := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm_mem).1).2
    have hm_dist : distInf z (stairPt a b m) ≤ 1 := (Finset.mem_filter.mp hm_mem).2
    have hsub : S ⊆ (Finset.range 5).image (m + ·) := by
      intro j hj
      have hmj : m ≤ j := Finset.min'_le S j hj
      have hj_lt : j < dist1 a b := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
      have hj_dist : distInf z (stairPt a b j) ≤ 1 := (Finset.mem_filter.mp hj).2
      have hd := stairPt_dist_eq a b hmj (Nat.le_of_lt hj_lt)
      unfold distInf at hm_dist hj_dist
      have hdiff : j - m ≤ 4 := by omega
      exact Finset.mem_image.mpr ⟨j - m, Finset.mem_range.mpr (by omega), by omega⟩
    calc S.card
        ≤ ((Finset.range 5).image (m + ·)).card := Finset.card_le_card hsub
      _ ≤ (Finset.range 5).card := Finset.card_image_le
      _ = 5 := Finset.card_range 5
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

/-! ### Part 3: Routing `(x, p, q)` to a `2 × 2` square inside `D` -/

private lemma nodup_map_of_injOn {α β : Type*} {f : α → β} {l : List α}
    (hl : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2 fun a ha b hb h =>
      hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) h⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hfy⟩
    have hxy := hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self hfy
    exact hl.1 (hxy ▸ hy)

private lemma walkPerm_inv_nodup_adj_or_eq {L₁ L₂ : ℕ}
    {x q : CellPt L₁ L₂} {w : List (CellPt L₁ L₂)}
    (hw : IsWalk CellAdj x w) (hnd : (x :: w).Nodup) (hqx : q ≠ x) :
    (walkPerm x w)⁻¹ q = q ∨ CellAdj ((walkPerm x w)⁻¹ q) q := by
  induction w generalizing x with
  | nil => left; simp [walkPerm]
  | cons y l ih =>
    rcases hw with ⟨hxy, hwl⟩
    rw [List.nodup_cons] at hnd
    rw [walkPerm_cons_inv_apply]
    by_cases hqy : q = y
    · subst hqy
      rw [Equiv.swap_apply_right, walkPerm_symm_apply_of_notMem hnd.1]
      exact Or.inr hxy
    · rw [Equiv.swap_apply_of_ne_of_ne hqx hqy]
      exact ih hwl hnd.2 hqy

private lemma walkPerm_inv_prefix_push {L₁ L₂ : ℕ}
    {h s s' t : CellPt L₁ L₂} {l : List (CellPt L₁ L₂)}
    (hlast : walkLast h l = s') (hs : s ∉ h :: l) (ht : t ∉ h :: (l ++ [s])) :
    walkLast h (l ++ [s]) = s ∧
    (walkPerm h (l ++ [s]))⁻¹ s = s' ∧
    (walkPerm h (l ++ [s]))⁻¹ t = t := by
  refine ⟨?_, ?_, ?_⟩
  · rw [walkLast_append, hlast]; rfl
  · rw [walkPerm_append, hlast]
    have h1 : walkPerm s' [s] = Equiv.swap s' s := by simp [walkPerm]
    rw [h1, mul_inv_rev, Equiv.Perm.mul_apply, walkPerm_symm_apply_of_notMem hs]
    simp
  · exact walkPerm_symm_apply_of_notMem ht

private lemma drag_base {L₁ L₂ : ℕ} (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {h s t : CellPt L₁ L₂}
    (hhs : CellAdj h s) (hst : CellAdj s t) (hht : h ≠ t) :
    ∃ (w : List (CellPt L₁ L₂)) (u v r : CellPt L₁ L₂),
      IsWalk CellAdj h w ∧
      IsSquare (walkLast h w) u v r ∧
      ((walkPerm h w)⁻¹ s = u ∨ (walkPerm h w)⁻¹ s = v ∨ (walkPerm h w)⁻¹ s = r) ∧
      ((walkPerm h w)⁻¹ t = u ∨ (walkPerm h w)⁻¹ t = v ∨ (walkPerm h w)⁻¹ t = r) ∧
      w.length ≤ 2 ∧
      (h :: w).Nodup ∧
      (∀ z ∈ h :: w, distInf z s ≤ 1) ∧
      distInf u s ≤ 1 ∧ distInf v s ≤ 1 ∧ distInf r s ≤ 1 := by
  rcases hhs with ⟨hh1, hh2⟩ | ⟨hh1, hh2⟩ <;> rcases hst with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
  · -- Both horizontal: h = (h.1, s.2), s = (s.1, s.2), t = (t.1, s.2)
    set y' := shiftFin hL₂ s.2
    have hy : Adj1 s.2 y' := adj1_shiftFin hL₂ s.2
    have hyne : s.2 ≠ y' := adj1_ne hy
    have hh1_ne : h.1 ≠ s.1 := adj1_ne hh1
    have ht1_ne : s.1 ≠ t.1 := adj1_ne ht1
    have hht1 : h.1 ≠ t.1 := fun heq => hht (Prod.ext heq (hh2.trans ht2))
    set h_sh : CellPt L₁ L₂ := (h.1, y')
    set s_sh : CellPt L₁ L₂ := (s.1, y')
    set t_sh : CellPt L₁ L₂ := (t.1, y')
    have hs_eq : s = (s.1, s.2) := rfl
    have hh_eq : h = (h.1, s.2) := Prod.ext rfl hh2
    have ht_eq : t = (t.1, s.2) := Prod.ext rfl ht2.symm
    have hwalk : IsWalk CellAdj h [h_sh, s_sh] :=
      ⟨Or.inr ⟨rfl, by rw [hh2]; exact hy⟩, Or.inl ⟨hh1, rfl⟩, trivial⟩
    have hsq : IsSquare s_sh s t t_sh := by
      rw [hs_eq, ht_eq]
      exact isSquare_vert ht1 (adj1_symm hy)
    have hs_not : s ∉ h :: [h_sh, s_sh] := by
      rw [hh_eq]
      simp [h_sh, s_sh, Prod.ext_iff, hh1_ne.symm, hyne]
    have ht_not : t ∉ h :: [h_sh, s_sh] := by
      rw [hh_eq, ht_eq]
      simp [h_sh, s_sh, Prod.mk.injEq, hht1.symm, hyne]
    have hnd : (h :: [h_sh, s_sh]).Nodup := by
      rw [hh_eq]
      simp [h_sh, s_sh, Prod.mk.injEq, hh1_ne, hyne, hyne.symm]
    have hdist_hy : ((y'.val : ℤ) - (s.2.val : ℤ)).natAbs ≤ 1 := by unfold Adj1 at hy; omega
    have hdist_h1 : ((h.1.val : ℤ) - (s.1.val : ℤ)).natAbs ≤ 1 := by omega
    have hdist_t1 : ((t.1.val : ℤ) - (s.1.val : ℤ)).natAbs ≤ 1 := by omega
    refine ⟨[h_sh, s_sh], s, t, t_sh, hwalk, hsq,
      Or.inl (walkPerm_symm_apply_of_notMem hs_not),
      Or.inr (Or.inl (walkPerm_symm_apply_of_notMem ht_not)),
      by simp, hnd, ?_, ?_, ?_, ?_⟩
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact distInf_le_one_of_cellAdj (Or.inl ⟨hh1, hh2⟩)
      · dsimp only [distInf, h_sh]; omega
      · dsimp only [distInf, s_sh]; omega
    · simp [distInf]
    · exact distInf_le_one_of_cellAdj (cellAdj_symm (Or.inl ⟨ht1, ht2⟩))
    · dsimp only [distInf, t_sh]; omega
  · -- Horizontal + vertical: perpendicular
    set c : CellPt L₁ L₂ := (h.1, t.2)
    have hh_eq : h = (h.1, s.2) := Prod.ext rfl hh2
    have hs_eq : s = (s.1, s.2) := rfl
    have ht_eq : t = (s.1, t.2) := Prod.ext ht1.symm rfl
    have hsq : IsSquare h s t c := by
      rw [hh_eq, hs_eq, ht_eq]
      exact isSquare_horiz hh1 ht2
    have hdist_h1 : ((h.1.val : ℤ) - (s.1.val : ℤ)).natAbs ≤ 1 := by omega
    have hdist_t2 : ((t.2.val : ℤ) - (s.2.val : ℤ)).natAbs ≤ 1 := by omega
    refine ⟨[], s, t, c, trivial, hsq, Or.inl (by simp [walkPerm]),
      Or.inr (Or.inl (by simp [walkPerm])), by simp, by simp, ?_, ?_, ?_, ?_⟩
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      subst hz
      exact distInf_le_one_of_cellAdj (Or.inl ⟨hh1, hh2⟩)
    · simp [distInf]
    · exact distInf_le_one_of_cellAdj (cellAdj_symm (Or.inr ⟨ht1, ht2⟩))
    · dsimp only [distInf, c]; omega
  · -- Vertical + horizontal: perpendicular
    set c : CellPt L₁ L₂ := (t.1, h.2)
    have hh_eq : h = (s.1, h.2) := Prod.ext hh1 rfl
    have hs_eq : s = (s.1, s.2) := rfl
    have ht_eq : t = (t.1, s.2) := Prod.ext rfl ht2.symm
    have hsq : IsSquare h s t c := by
      rw [hh_eq, hs_eq, ht_eq]
      exact isSquare_vert ht1 hh2
    have hdist_h2 : ((h.2.val : ℤ) - (s.2.val : ℤ)).natAbs ≤ 1 := by omega
    have hdist_t1 : ((t.1.val : ℤ) - (s.1.val : ℤ)).natAbs ≤ 1 := by omega
    refine ⟨[], s, t, c, trivial, hsq, Or.inl (by simp [walkPerm]),
      Or.inr (Or.inl (by simp [walkPerm])), by simp, by simp, ?_, ?_, ?_, ?_⟩
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      subst hz
      exact distInf_le_one_of_cellAdj (Or.inr ⟨hh1, hh2⟩)
    · simp [distInf]
    · exact distInf_le_one_of_cellAdj (cellAdj_symm (Or.inl ⟨ht1, ht2⟩))
    · dsimp only [distInf, c]; omega
  · -- Both vertical
    set x' := shiftFin hL₁ s.1
    have hx : Adj1 s.1 x' := adj1_shiftFin hL₁ s.1
    have hxne : s.1 ≠ x' := adj1_ne hx
    have hh2_ne : h.2 ≠ s.2 := adj1_ne hh2
    have ht2_ne : s.2 ≠ t.2 := adj1_ne ht2
    have hht2 : h.2 ≠ t.2 := fun heq => hht (Prod.ext (hh1.trans ht1) heq)
    set h_sh : CellPt L₁ L₂ := (x', h.2)
    set s_sh : CellPt L₁ L₂ := (x', s.2)
    set t_sh : CellPt L₁ L₂ := (x', t.2)
    have hs_eq : s = (s.1, s.2) := rfl
    have hh_eq : h = (s.1, h.2) := Prod.ext hh1 rfl
    have ht_eq : t = (s.1, t.2) := Prod.ext ht1.symm rfl
    have hwalk : IsWalk CellAdj h [h_sh, s_sh] :=
      ⟨Or.inl ⟨by rw [hh1]; exact hx, rfl⟩, Or.inr ⟨rfl, hh2⟩, trivial⟩
    have hsq : IsSquare s_sh s t t_sh := by
      rw [hs_eq, ht_eq]
      exact isSquare_horiz (adj1_symm hx) ht2
    have hs_not : s ∉ h :: [h_sh, s_sh] := by
      rw [hh_eq]
      simp [h_sh, s_sh, Prod.ext_iff, hh2_ne.symm, hxne]
    have ht_not : t ∉ h :: [h_sh, s_sh] := by
      rw [hh_eq, ht_eq]
      simp [h_sh, s_sh, Prod.mk.injEq, hht2.symm, hxne]
    have hnd : (h :: [h_sh, s_sh]).Nodup := by
      rw [hh_eq]
      simp [h_sh, s_sh, Prod.mk.injEq, hh2_ne, hxne, hxne.symm]
    have hdist_hx : ((x'.val : ℤ) - (s.1.val : ℤ)).natAbs ≤ 1 := by unfold Adj1 at hx; omega
    have hdist_h2 : ((h.2.val : ℤ) - (s.2.val : ℤ)).natAbs ≤ 1 := by omega
    have hdist_t2 : ((t.2.val : ℤ) - (s.2.val : ℤ)).natAbs ≤ 1 := by omega
    refine ⟨[h_sh, s_sh], s, t, t_sh, hwalk, hsq,
      Or.inl (walkPerm_symm_apply_of_notMem hs_not),
      Or.inr (Or.inl (walkPerm_symm_apply_of_notMem ht_not)),
      by simp, hnd, ?_, ?_, ?_, ?_⟩
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact distInf_le_one_of_cellAdj (Or.inr ⟨hh1, hh2⟩)
      · dsimp only [distInf, h_sh]; omega
      · dsimp only [distInf, s_sh]; omega
    · simp [distInf]
    · exact distInf_le_one_of_cellAdj (cellAdj_symm (Or.inr ⟨ht1, ht2⟩))
    · dsimp only [distInf, t_sh]; omega

private lemma drag_step {L₁ L₂ : ℕ} (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {h s s' t : CellPt L₁ L₂}
    (hhs : CellAdj h s) (hss' : CellAdj s s')
    (hht : h ≠ t) (hst : s ≠ t) (hs't : s' ≠ t) :
    (∃ w : List (CellPt L₁ L₂),
      IsWalk CellAdj h w ∧
      walkLast h w = s ∧
      (walkPerm h w)⁻¹ s = s' ∧
      (walkPerm h w)⁻¹ t = t ∧
      w.length ≤ 5 ∧
      (h :: w).Nodup ∧
      ∀ z ∈ h :: w, distInf z s ≤ 1) ∨
    (∃ (w : List (CellPt L₁ L₂)) (u v r : CellPt L₁ L₂),
      IsWalk CellAdj h w ∧
      IsSquare (walkLast h w) u v r ∧
      ((walkPerm h w)⁻¹ s = u ∨ (walkPerm h w)⁻¹ s = v ∨ (walkPerm h w)⁻¹ s = r) ∧
      ((walkPerm h w)⁻¹ t = u ∨ (walkPerm h w)⁻¹ t = v ∨ (walkPerm h w)⁻¹ t = r) ∧
      w.length ≤ 2 ∧
      (h :: w).Nodup ∧
      (∀ z ∈ h :: w, distInf z s ≤ 1) ∧
      distInf u s ≤ 1 ∧ distInf v s ≤ 1 ∧ distInf r s ≤ 1) := by
  by_cases hhs' : h = s'
  · left
    subst hhs'
    refine ⟨[s], ⟨hhs, trivial⟩, rfl, ?_, ?_, by simp, ?_, ?_⟩
    · simp [walkPerm]
    · exact walkPerm_symm_apply_of_notMem (by simp [hht.symm, hst.symm])
    · simp [cellAdj_ne hhs]
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact distInf_le_one_of_cellAdj hhs
      · simp [distInf]
  · rcases hhs with ⟨hh1, hh2⟩ | ⟨hh1, hh2⟩ <;> rcases hss' with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
    · -- Both horizontal and h ≠ s'
      set y' := shiftFin hL₂ s.2
      have hy : Adj1 s.2 y' := adj1_shiftFin hL₂ s.2
      have hyne : s.2 ≠ y' := adj1_ne hy
      have hh1_ne : h.1 ≠ s.1 := adj1_ne hh1
      have hs1_ne : s.1 ≠ s'.1 := adj1_ne hs1
      have hhs1 : h.1 ≠ s'.1 := fun heq => hhs' (Prod.ext heq (hh2.trans hs2))
      set h_sh : CellPt L₁ L₂ := (h.1, y')
      set s_sh : CellPt L₁ L₂ := (s.1, y')
      set s'_sh : CellPt L₁ L₂ := (s'.1, y')
      have hs_eq : s = (s.1, s.2) := rfl
      have hh_eq : h = (h.1, s.2) := Prod.ext rfl hh2
      have hs'_eq : s' = (s'.1, s.2) := Prod.ext rfl hs2.symm
      have hdist_hy : ((y'.val : ℤ) - (s.2.val : ℤ)).natAbs ≤ 1 := by unfold Adj1 at hy; omega
      have hdist_h1 : ((h.1.val : ℤ) - (s.1.val : ℤ)).natAbs ≤ 1 := by omega
      have hdist_s1 : ((s'.1.val : ℤ) - (s.1.val : ℤ)).natAbs ≤ 1 := by omega
      by_cases ht1 : t = h_sh
      · right
        have hsq : IsSquare h s s_sh h_sh := by
          rw [hh_eq, hs_eq]; exact isSquare_horiz hh1 hy
        refine ⟨[], s, s_sh, h_sh, trivial, hsq, Or.inl (by simp [walkPerm]),
          Or.inr (Or.inr (by simp [walkPerm, ht1])), by simp, by simp, ?_, ?_, ?_, ?_⟩
        · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; subst hz
          exact distInf_le_one_of_cellAdj (Or.inl ⟨hh1, hh2⟩)
        · simp [distInf]
        · dsimp only [distInf, s_sh]; omega
        · dsimp only [distInf, h_sh]; omega
      · by_cases ht2 : t = s_sh
        · right
          have hsq : IsSquare h s s_sh h_sh := by
            rw [hh_eq, hs_eq]; exact isSquare_horiz hh1 hy
          refine ⟨[], s, s_sh, h_sh, trivial, hsq, Or.inl (by simp [walkPerm]),
            Or.inr (Or.inl (by simp [walkPerm, ht2])), by simp, by simp, ?_, ?_, ?_, ?_⟩
          · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; subst hz
            exact distInf_le_one_of_cellAdj (Or.inl ⟨hh1, hh2⟩)
          · simp [distInf]
          · dsimp only [distInf, s_sh]; omega
          · dsimp only [distInf, h_sh]; omega
        · by_cases ht3 : t = s'_sh
          · right
            have hwalk : IsWalk CellAdj h [h_sh, s_sh] :=
              ⟨Or.inr ⟨rfl, by rw [hh2]; exact hy⟩, Or.inl ⟨hh1, rfl⟩, trivial⟩
            have hsq : IsSquare s_sh s s' s'_sh := by
              rw [hs_eq, hs'_eq]; exact isSquare_vert hs1 (adj1_symm hy)
            have hs_not : s ∉ h :: [h_sh, s_sh] := by
              rw [hh_eq]; simp [h_sh, s_sh, Prod.ext_iff, hh1_ne.symm, hyne]
            have ht_not : t ∉ h :: [h_sh, s_sh] := by
              rw [ht3, hh_eq]; simp [h_sh, s_sh, s'_sh, Prod.mk.injEq, hhs1.symm, hs1_ne.symm, hyne.symm]
            have hnd : (h :: [h_sh, s_sh]).Nodup := by
              rw [hh_eq]; simp [h_sh, s_sh, Prod.mk.injEq, hh1_ne, hyne, hyne.symm]
            refine ⟨[h_sh, s_sh], s, s', s'_sh, hwalk, hsq,
              Or.inl (walkPerm_symm_apply_of_notMem hs_not),
              Or.inr (Or.inr (by rw [walkPerm_symm_apply_of_notMem ht_not, ht3])),
              by simp, hnd, ?_, ?_, ?_, ?_⟩
            · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl | rfl
              · exact distInf_le_one_of_cellAdj (Or.inl ⟨hh1, hh2⟩)
              · dsimp only [distInf, h_sh]; omega
              · dsimp only [distInf, s_sh]; omega
            · simp [distInf]
            · exact distInf_le_one_of_cellAdj (cellAdj_symm (Or.inl ⟨hs1, hs2⟩))
            · dsimp only [distInf, s'_sh]; omega
          · left
            have hwalk : IsWalk CellAdj h ([h_sh, s_sh, s'_sh, s'] ++ [s]) := by
              exact ⟨Or.inr ⟨rfl, by rw [hh2]; exact hy⟩, Or.inl ⟨hh1, rfl⟩, Or.inl ⟨hs1, rfl⟩,
                Or.inr ⟨rfl, by rw [← hs2]; exact adj1_symm hy⟩, cellAdj_symm (Or.inl ⟨hs1, hs2⟩), trivial⟩
            have hs_not : s ∉ h :: [h_sh, s_sh, s'_sh, s'] := by
              rw [hh_eq, hs'_eq]
              simp [h_sh, s_sh, s'_sh, Prod.ext_iff, hh1_ne.symm, hs1_ne, hyne]
            have ht_not : t ∉ h :: ([h_sh, s_sh, s'_sh, s'] ++ [s]) := by
              simp [hht.symm, ht1, ht2, ht3, hs't.symm, hst.symm]
            have hpush := walkPerm_inv_prefix_push (h := h) (s := s) (s' := s') (t := t)
              (l := [h_sh, s_sh, s'_sh, s']) rfl hs_not ht_not
            have hnd : (h :: ([h_sh, s_sh, s'_sh, s'] ++ [s])).Nodup := by
              rw [hh_eq, hs'_eq]
              simp [h_sh, s_sh, s'_sh, Prod.ext_iff, hh1_ne, hh1_ne.symm, hs1_ne, hs1_ne.symm,
                hhs1, hhs1.symm, hyne, hyne.symm]
            refine ⟨[h_sh, s_sh, s'_sh, s'] ++ [s], hwalk, hpush.1, hpush.2.1, hpush.2.2,
              by simp, hnd, ?_⟩
            intro z hz
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
            · exact distInf_le_one_of_cellAdj (Or.inl ⟨hh1, hh2⟩)
            · dsimp only [distInf, h_sh]; omega
            · dsimp only [distInf, s_sh]; omega
            · dsimp only [distInf, s'_sh]; omega
            · exact distInf_le_one_of_cellAdj (cellAdj_symm (Or.inl ⟨hs1, hs2⟩))
            · simp [distInf]
    · -- Horizontal + vertical: perpendicular
      set c : CellPt L₁ L₂ := (h.1, s'.2)
      have hh_eq : h = (h.1, s.2) := Prod.ext rfl hh2
      have hs_eq : s = (s.1, s.2) := rfl
      have hs'_eq : s' = (s.1, s'.2) := Prod.ext hs1.symm rfl
      have hh1_ne : h.1 ≠ s.1 := adj1_ne hh1
      have hs2_ne : s.2 ≠ s'.2 := adj1_ne hs2
      have hdist_h1 : ((h.1.val : ℤ) - (s.1.val : ℤ)).natAbs ≤ 1 := by omega
      have hdist_s2 : ((s'.2.val : ℤ) - (s.2.val : ℤ)).natAbs ≤ 1 := by omega
      by_cases htc : t = c
      · right
        have hsq : IsSquare h s s' c := by
          rw [hh_eq, hs_eq, hs'_eq]; exact isSquare_horiz hh1 hs2
        refine ⟨[], s, s', c, trivial, hsq, Or.inl (by simp [walkPerm]),
          Or.inr (Or.inr (by simp [walkPerm, htc])), by simp, by simp, ?_, ?_, ?_, ?_⟩
        · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; subst hz
          exact distInf_le_one_of_cellAdj (Or.inl ⟨hh1, hh2⟩)
        · simp [distInf]
        · exact distInf_le_one_of_cellAdj (cellAdj_symm (Or.inr ⟨hs1, hs2⟩))
        · dsimp only [distInf, c]; omega
      · left
        have hwalk : IsWalk CellAdj h ([c, s'] ++ [s]) :=
          ⟨Or.inr ⟨rfl, by rw [hh2]; exact hs2⟩, Or.inl ⟨by rw [← hs1]; exact hh1, rfl⟩,
            cellAdj_symm (Or.inr ⟨hs1, hs2⟩), trivial⟩
        have hs_not : s ∉ h :: [c, s'] := by
          rw [hh_eq, hs'_eq]; simp [c, Prod.ext_iff, hh1_ne.symm, hs2_ne]
        have ht_not : t ∉ h :: ([c, s'] ++ [s]) := by
          simp [hht.symm, htc, hs't.symm, hst.symm]
        have hpush := walkPerm_inv_prefix_push (h := h) (s := s) (s' := s') (t := t)
          (l := [c, s']) rfl hs_not ht_not
        have hnd : (h :: ([c, s'] ++ [s])).Nodup := by
          rw [hh_eq, hs'_eq]
          simp [c, Prod.ext_iff, hh1_ne, hh1_ne.symm, hs2_ne, hs2_ne.symm]
        refine ⟨[c, s'] ++ [s], hwalk, hpush.1, hpush.2.1, hpush.2.2, by simp, hnd, ?_⟩
        intro z hz
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact distInf_le_one_of_cellAdj (Or.inl ⟨hh1, hh2⟩)
        · dsimp only [distInf, c]; omega
        · exact distInf_le_one_of_cellAdj (cellAdj_symm (Or.inr ⟨hs1, hs2⟩))
        · simp [distInf]
    · -- Vertical + horizontal: perpendicular
      set c : CellPt L₁ L₂ := (s'.1, h.2)
      have hh_eq : h = (s.1, h.2) := Prod.ext hh1 rfl
      have hs_eq : s = (s.1, s.2) := rfl
      have hs'_eq : s' = (s'.1, s.2) := Prod.ext rfl hs2.symm
      have hh2_ne : h.2 ≠ s.2 := adj1_ne hh2
      have hs1_ne : s.1 ≠ s'.1 := adj1_ne hs1
      have hdist_h2 : ((h.2.val : ℤ) - (s.2.val : ℤ)).natAbs ≤ 1 := by omega
      have hdist_s1 : ((s'.1.val : ℤ) - (s.1.val : ℤ)).natAbs ≤ 1 := by omega
      by_cases htc : t = c
      · right
        have hsq : IsSquare h s s' c := by
          rw [hh_eq, hs_eq, hs'_eq]; exact isSquare_vert hs1 hh2
        refine ⟨[], s, s', c, trivial, hsq, Or.inl (by simp [walkPerm]),
          Or.inr (Or.inr (by simp [walkPerm, htc])), by simp, by simp, ?_, ?_, ?_, ?_⟩
        · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; subst hz
          exact distInf_le_one_of_cellAdj (Or.inr ⟨hh1, hh2⟩)
        · simp [distInf]
        · exact distInf_le_one_of_cellAdj (cellAdj_symm (Or.inl ⟨hs1, hs2⟩))
        · dsimp only [distInf, c]; omega
      · left
        have hwalk : IsWalk CellAdj h ([c, s'] ++ [s]) :=
          ⟨Or.inl ⟨by rw [hh1]; exact hs1, rfl⟩, Or.inr ⟨rfl, by rw [← hs2]; exact hh2⟩,
            cellAdj_symm (Or.inl ⟨hs1, hs2⟩), trivial⟩
        have hs_not : s ∉ h :: [c, s'] := by
          rw [hh_eq, hs'_eq]; simp [c, Prod.ext_iff, hh2_ne.symm, hs1_ne]
        have ht_not : t ∉ h :: ([c, s'] ++ [s]) := by
          simp [hht.symm, htc, hs't.symm, hst.symm]
        have hpush := walkPerm_inv_prefix_push (h := h) (s := s) (s' := s') (t := t)
          (l := [c, s']) rfl hs_not ht_not
        have hnd : (h :: ([c, s'] ++ [s])).Nodup := by
          rw [hh_eq, hs'_eq]
          simp [c, Prod.ext_iff, hh2_ne, hh2_ne.symm, hs1_ne, hs1_ne.symm]
        refine ⟨[c, s'] ++ [s], hwalk, hpush.1, hpush.2.1, hpush.2.2, by simp, hnd, ?_⟩
        intro z hz
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact distInf_le_one_of_cellAdj (Or.inr ⟨hh1, hh2⟩)
        · dsimp only [distInf, c]; omega
        · exact distInf_le_one_of_cellAdj (cellAdj_symm (Or.inl ⟨hs1, hs2⟩))
        · simp [distInf]
    · -- Both vertical and h ≠ s'
      set x' := shiftFin hL₁ s.1
      have hx : Adj1 s.1 x' := adj1_shiftFin hL₁ s.1
      have hxne : s.1 ≠ x' := adj1_ne hx
      have hh2_ne : h.2 ≠ s.2 := adj1_ne hh2
      have hs2_ne : s.2 ≠ s'.2 := adj1_ne hs2
      have hhs2 : h.2 ≠ s'.2 := fun heq => hhs' (Prod.ext (hh1.trans hs1) heq)
      set h_sh : CellPt L₁ L₂ := (x', h.2)
      set s_sh : CellPt L₁ L₂ := (x', s.2)
      set s'_sh : CellPt L₁ L₂ := (x', s'.2)
      have hs_eq : s = (s.1, s.2) := rfl
      have hh_eq : h = (s.1, h.2) := Prod.ext hh1 rfl
      have hs'_eq : s' = (s.1, s'.2) := Prod.ext hs1.symm rfl
      have hdist_hx : ((x'.val : ℤ) - (s.1.val : ℤ)).natAbs ≤ 1 := by unfold Adj1 at hx; omega
      have hdist_h2 : ((h.2.val : ℤ) - (s.2.val : ℤ)).natAbs ≤ 1 := by omega
      have hdist_s2 : ((s'.2.val : ℤ) - (s.2.val : ℤ)).natAbs ≤ 1 := by omega
      by_cases ht1 : t = h_sh
      · right
        have hsq : IsSquare h s s_sh h_sh := by
          rw [hh_eq, hs_eq]; exact isSquare_vert hx hh2
        refine ⟨[], s, s_sh, h_sh, trivial, hsq, Or.inl (by simp [walkPerm]),
          Or.inr (Or.inr (by simp [walkPerm, ht1])), by simp, by simp, ?_, ?_, ?_, ?_⟩
        · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; subst hz
          exact distInf_le_one_of_cellAdj (Or.inr ⟨hh1, hh2⟩)
        · simp [distInf]
        · dsimp only [distInf, s_sh]; omega
        · dsimp only [distInf, h_sh]; omega
      · by_cases ht2 : t = s_sh
        · right
          have hsq : IsSquare h s s_sh h_sh := by
            rw [hh_eq, hs_eq]; exact isSquare_vert hx hh2
          refine ⟨[], s, s_sh, h_sh, trivial, hsq, Or.inl (by simp [walkPerm]),
            Or.inr (Or.inl (by simp [walkPerm, ht2])), by simp, by simp, ?_, ?_, ?_, ?_⟩
          · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; subst hz
            exact distInf_le_one_of_cellAdj (Or.inr ⟨hh1, hh2⟩)
          · simp [distInf]
          · dsimp only [distInf, s_sh]; omega
          · dsimp only [distInf, h_sh]; omega
        · by_cases ht3 : t = s'_sh
          · right
            have hwalk : IsWalk CellAdj h [h_sh, s_sh] :=
              ⟨Or.inl ⟨by rw [hh1]; exact hx, rfl⟩, Or.inr ⟨rfl, hh2⟩, trivial⟩
            have hsq : IsSquare s_sh s s' s'_sh := by
              rw [hs_eq, hs'_eq]; exact isSquare_horiz (adj1_symm hx) hs2
            have hs_not : s ∉ h :: [h_sh, s_sh] := by
              rw [hh_eq]; simp [h_sh, s_sh, Prod.ext_iff, hh2_ne.symm, hxne]
            have ht_not : t ∉ h :: [h_sh, s_sh] := by
              rw [ht3, hh_eq]; simp [h_sh, s_sh, s'_sh, Prod.mk.injEq, hhs2.symm, hs2_ne.symm, hxne.symm]
            have hnd : (h :: [h_sh, s_sh]).Nodup := by
              rw [hh_eq]; simp [h_sh, s_sh, Prod.mk.injEq, hh2_ne, hxne, hxne.symm]
            refine ⟨[h_sh, s_sh], s, s', s'_sh, hwalk, hsq,
              Or.inl (walkPerm_symm_apply_of_notMem hs_not),
              Or.inr (Or.inr (by rw [walkPerm_symm_apply_of_notMem ht_not, ht3])),
              by simp, hnd, ?_, ?_, ?_, ?_⟩
            · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl | rfl
              · exact distInf_le_one_of_cellAdj (Or.inr ⟨hh1, hh2⟩)
              · dsimp only [distInf, h_sh]; omega
              · dsimp only [distInf, s_sh]; omega
            · simp [distInf]
            · exact distInf_le_one_of_cellAdj (cellAdj_symm (Or.inr ⟨hs1, hs2⟩))
            · dsimp only [distInf, s'_sh]; omega
          · left
            have hwalk : IsWalk CellAdj h ([h_sh, s_sh, s'_sh, s'] ++ [s]) := by
              exact ⟨Or.inl ⟨by rw [hh1]; exact hx, rfl⟩, Or.inr ⟨rfl, hh2⟩, Or.inr ⟨rfl, hs2⟩,
                Or.inl ⟨by rw [← hs1]; exact adj1_symm hx, rfl⟩, cellAdj_symm (Or.inr ⟨hs1, hs2⟩), trivial⟩
            have hs_not : s ∉ h :: [h_sh, s_sh, s'_sh, s'] := by
              rw [hh_eq, hs'_eq]
              simp [h_sh, s_sh, s'_sh, Prod.ext_iff, hh2_ne.symm, hs2_ne, hxne]
            have ht_not : t ∉ h :: ([h_sh, s_sh, s'_sh, s'] ++ [s]) := by
              simp [hht.symm, ht1, ht2, ht3, hs't.symm, hst.symm]
            have hpush := walkPerm_inv_prefix_push (h := h) (s := s) (s' := s') (t := t)
              (l := [h_sh, s_sh, s'_sh, s']) rfl hs_not ht_not
            have hnd : (h :: ([h_sh, s_sh, s'_sh, s'] ++ [s])).Nodup := by
              rw [hh_eq, hs'_eq]
              simp [h_sh, s_sh, s'_sh, Prod.ext_iff, hh2_ne, hh2_ne.symm, hs2_ne, hs2_ne.symm,
                hhs2, hhs2.symm, hxne, hxne.symm]
            refine ⟨[h_sh, s_sh, s'_sh, s'] ++ [s], hwalk, hpush.1, hpush.2.1, hpush.2.2,
              by simp, hnd, ?_⟩
            intro z hz
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
            · exact distInf_le_one_of_cellAdj (Or.inr ⟨hh1, hh2⟩)
            · dsimp only [distInf, h_sh]; omega
            · dsimp only [distInf, s_sh]; omega
            · dsimp only [distInf, s'_sh]; omega
            · exact distInf_le_one_of_cellAdj (cellAdj_symm (Or.inr ⟨hs1, hs2⟩))
            · simp [distInf]

private lemma drag_to_square {L₁ L₂ : ℕ} (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    (a b : CellPt L₁ L₂) :
    ∀ (rem k : ℕ) (h : CellPt L₁ L₂),
      k + 1 + rem = dist1 a b →
      CellAdj h (stairPt a b k) → h ≠ b →
      ∃ (w : List (CellPt L₁ L₂)) (u v r : CellPt L₁ L₂),
        IsWalk CellAdj h w ∧
        IsSquare (walkLast h w) u v r ∧
        ((walkPerm h w)⁻¹ (stairPt a b k) = u ∨
         (walkPerm h w)⁻¹ (stairPt a b k) = v ∨
         (walkPerm h w)⁻¹ (stairPt a b k) = r) ∧
        ((walkPerm h w)⁻¹ b = u ∨
         (walkPerm h w)⁻¹ b = v ∨
         (walkPerm h w)⁻¹ b = r) ∧
        w.length ≤ 5 * rem + 2 ∧
        (∀ z ∈ h :: w, SegCorridor 2 a b z) ∧
        SegCorridor 2 a b u ∧ SegCorridor 2 a b v ∧ SegCorridor 2 a b r ∧
        (∀ e : CellPt L₁ L₂ × CellPt L₁ L₂,
          bondCount e h w ≤
            ((Finset.Ico k (dist1 a b)).filter fun j => distInf e.1 (stairPt a b j) ≤ 1).card) := by
  intro rem
  induction rem with
  | zero =>
    intro k h hrem hadj hhb
    have hsb : CellAdj (stairPt a b k) b := by
      have := stairPt_adj a b (show k < dist1 a b by omega)
      rwa [show k + 1 = dist1 a b by omega, stairPt_end] at this
    rcases drag_base hL₁ hL₂ hadj hsb hhb with
      ⟨w, u, v, r, hw, hsq, hs, ht, hlen, hnd, hzw, hu, hv, hr⟩
    refine ⟨w, u, v, r, hw, hsq, hs, ht, by omega,
      fun z hz => segCorridor_of_distInf (stairPt_segCorridor a b k) (hzw z hz),
      segCorridor_of_distInf (stairPt_segCorridor a b k) hu,
      segCorridor_of_distInf (stairPt_segCorridor a b k) hv,
      segCorridor_of_distInf (stairPt_segCorridor a b k) hr, ?_⟩
    intro e
    by_cases he : distInf e.1 (stairPt a b k) ≤ 1
    · have hkmem : k ∈ (Finset.Ico k (dist1 a b)).filter fun j => distInf e.1 (stairPt a b j) ≤ 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, he⟩
      exact le_trans (bondCount_le_one_of_nodup e h w hnd) (Finset.card_pos.mpr ⟨k, hkmem⟩)
    · have hnot : e.1 ∉ h :: w := fun hm => he (hzw e.1 hm)
      rw [bondCount_eq_zero_of_notMem e h w hnot]
      exact Nat.zero_le _
  | succ rem ih =>
    intro k h hrem hadj hhb
    have hk_lt : k < dist1 a b := by omega
    have hk1_lt : k + 1 < dist1 a b := by omega
    have hss' : CellAdj (stairPt a b k) (stairPt a b (k + 1)) := stairPt_adj a b hk_lt
    have hsb : stairPt a b k ≠ b := by
      intro heq
      have := stairPt_injOn a b (Nat.le_of_lt hk_lt) le_rfl (heq.trans (stairPt_end a b).symm)
      omega
    have hs'b : stairPt a b (k + 1) ≠ b := by
      intro heq
      have := stairPt_injOn a b (Nat.le_of_lt hk1_lt) le_rfl (heq.trans (stairPt_end a b).symm)
      omega
    rcases drag_step hL₁ hL₂ hadj hss' hhb hsb hs'b with
      ⟨w₁, hw₁, hlast₁, hperm_s, hperm_b, hlen₁, hnd₁, hzw₁⟩ |
      ⟨w, u, v, r, hw, hsq, hs, ht, hlen, hnd, hzw, hu, hv, hr⟩
    · rcases ih (k + 1) (stairPt a b k) (by omega) hss' hsb with
        ⟨w₂, u, v, r, hw₂, hsq, hs₂, ht₂, hlen₂, hzw₂, hu, hv, hr, hB₂⟩
      refine ⟨w₁ ++ w₂, u, v, r,
        isWalk_append.mpr ⟨hw₁, by rw [hlast₁]; exact hw₂⟩,
        by rwa [walkLast_append, hlast₁], ?_, ?_, ?_, ?_, hu, hv, hr, ?_⟩
      · rw [walkPerm_append, hlast₁, mul_inv_rev, Equiv.Perm.mul_apply, hperm_s]
        exact hs₂
      · rw [walkPerm_append, hlast₁, mul_inv_rev, Equiv.Perm.mul_apply, hperm_b]
        exact ht₂
      · simp only [List.length_append]; omega
      · intro z hz
        rw [← List.cons_append, List.mem_append] at hz
        rcases hz with hz₁ | hz₂
        · exact segCorridor_of_distInf (stairPt_segCorridor a b k) (hzw₁ z hz₁)
        · exact hzw₂ z (List.mem_cons_of_mem _ hz₂)
      · intro e
        rw [bondCount_append, hlast₁]
        have hIco : Finset.Ico k (dist1 a b) = insert k (Finset.Ico (k + 1) (dist1 a b)) := by
          ext j; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
        have hk_not : k ∉ Finset.Ico (k + 1) (dist1 a b) := by simp only [Finset.mem_Ico]; omega
        by_cases he : distInf e.1 (stairPt a b k) ≤ 1
        · have hcard : ((Finset.Ico k (dist1 a b)).filter fun j => distInf e.1 (stairPt a b j) ≤ 1).card =
              1 + ((Finset.Ico (k + 1) (dist1 a b)).filter fun j => distInf e.1 (stairPt a b j) ≤ 1).card := by
            rw [hIco, Finset.filter_insert, if_pos he]
            have hk_not' : k ∉ (Finset.Ico (k + 1) (dist1 a b)).filter fun j =>
                distInf e.1 (stairPt a b j) ≤ 1 := by
              intro hm; exact hk_not (Finset.mem_filter.mp hm).1
            have h1 : (insert k ((Finset.Ico (k + 1) (dist1 a b)).filter fun j =>
                distInf e.1 (stairPt a b j) ≤ 1)).card =
                ((Finset.Ico (k + 1) (dist1 a b)).filter fun j =>
                  distInf e.1 (stairPt a b j) ≤ 1).card + 1 := by simp [hk_not']
            omega
          rw [hcard]
          exact Nat.add_le_add (bondCount_le_one_of_nodup e h w₁ hnd₁) (hB₂ e)
        · have hnot : e.1 ∉ h :: w₁ := fun hm => he (hzw₁ e.1 hm)
          rw [bondCount_eq_zero_of_notMem e h w₁ hnot, Nat.zero_add]
          have hsub : (Finset.Ico (k + 1) (dist1 a b)).filter (fun j => distInf e.1 (stairPt a b j) ≤ 1) ⊆
              (Finset.Ico k (dist1 a b)).filter (fun j => distInf e.1 (stairPt a b j) ≤ 1) := by
            intro j hj
            rw [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
            exact ⟨⟨by omega, hj.1.2⟩, hj.2⟩
          exact le_trans (hB₂ e) (Finset.card_le_card hsub)
    · refine ⟨w, u, v, r, hw, hsq, hs, ht, by omega,
        fun z hz => segCorridor_of_distInf (stairPt_segCorridor a b k) (hzw z hz),
        segCorridor_of_distInf (stairPt_segCorridor a b k) hu,
        segCorridor_of_distInf (stairPt_segCorridor a b k) hv,
        segCorridor_of_distInf (stairPt_segCorridor a b k) hr, ?_⟩
      intro e
      by_cases he : distInf e.1 (stairPt a b k) ≤ 1
      · have hkmem : k ∈ (Finset.Ico k (dist1 a b)).filter fun j => distInf e.1 (stairPt a b j) ≤ 1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hk_lt⟩, he⟩
        exact le_trans (bondCount_le_one_of_nodup e h w hnd) (Finset.card_pos.mpr ⟨k, hkmem⟩)
      · have hnot : e.1 ∉ h :: w := fun hm => he (hzw e.1 hm)
        rw [bondCount_eq_zero_of_notMem e h w hnot]
        exact Nat.zero_le _

private lemma isWalk_stairRange {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) :
    ∀ k ≤ dist1 a b,
      IsWalk CellAdj a ((List.range k).map fun i => stairPt a b (i + 1)) ∧
      walkLast a ((List.range k).map fun i => stairPt a b (i + 1)) = stairPt a b k := by
  intro k
  induction k with
  | zero => intro _; exact ⟨trivial, (stairPt_zero a b).symm⟩
  | succ k ih =>
    intro hk
    rcases ih (Nat.le_of_succ_le hk) with ⟨hw, hlast⟩
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine ⟨isWalk_append.mpr ⟨hw, ?_⟩, ?_⟩
    · rw [hlast]; exact ⟨stairPt_adj a b (Nat.lt_of_succ_le hk), trivial⟩
    · rw [walkLast_append, hlast]; rfl

private lemma exists_square_route {l L₁ L₂ : ℕ}
    (hl : 3 ≤ l) (hL₁ : l ≤ L₁) (hL₁' : L₁ ≤ 2 * l) (hL₂ : l ≤ L₂) (hL₂' : L₂ ≤ 2 * l)
    {x p q : CellPt L₁ L₂} (hpx : p ≠ x) (hqx : q ≠ x) (hpq : p ≠ q) :
    ∃ (w : List (CellPt L₁ L₂)) (u v r : CellPt L₁ L₂),
      IsWalk CellAdj x w ∧
      IsSquare (walkLast x w) u v r ∧
      ((walkPerm x w)⁻¹ p = u ∨ (walkPerm x w)⁻¹ p = v ∨ (walkPerm x w)⁻¹ p = r) ∧
      ((walkPerm x w)⁻¹ q = u ∨ (walkPerm x w)⁻¹ q = v ∨ (walkPerm x w)⁻¹ q = r) ∧
      w.length ≤ 25 * l ∧
      (∀ e ∈ cellBonds L₁ L₂, bondCount e x w ≤ 6) ∧
      (∀ z ∈ x :: w, SegCorridor 10 x p z ∨ SegCorridor 10 p q z) ∧
      (SegCorridor 10 x p u ∨ SegCorridor 10 p q u) ∧
      (SegCorridor 10 x p v ∨ SegCorridor 10 p q v) ∧
      (SegCorridor 10 x p r ∨ SegCorridor 10 p q r) := by
  have hN1_pos : 1 ≤ dist1 x p := by
    have h0 : dist1 x p ≠ 0 := fun h => hpx ((dist1_eq_zero_iff x p).mp h).symm
    omega
  set N := dist1 x p
  set w₁ : List (CellPt L₁ L₂) := (List.range (N - 1)).map fun i => stairPt x p (i + 1)
  have h1 := isWalk_stairRange x p (N - 1) (by omega)
  have hw₁ : IsWalk CellAdj x w₁ := h1.1
  have hlast₁ : walkLast x w₁ = stairPt x p (N - 1) := h1.2
  have hcons₁ : x :: w₁ = (List.range N).map (stairPt x p) := by
    have hN : N = (N - 1) + 1 := by omega
    conv_rhs => rw [hN, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [w₁, stairPt_zero, Function.comp_def, Nat.succ_eq_add_one]
  have hnd₁ : (x :: w₁).Nodup := by
    rw [hcons₁]
    refine nodup_map_of_injOn (List.nodup_range) fun i hi j hj heq => ?_
    rw [List.mem_range] at hi hj
    exact stairPt_injOn x p (Nat.le_of_lt hi) (Nat.le_of_lt hj) heq
  have hp_not₁ : p ∉ x :: w₁ := by
    rw [hcons₁, List.mem_map]
    rintro ⟨i, hi, heq⟩
    rw [List.mem_range] at hi
    have := stairPt_injOn x p (Nat.le_of_lt hi) le_rfl (heq.trans (stairPt_end x p).symm)
    omega
  have hperm_p₁ : (walkPerm x w₁)⁻¹ p = p := walkPerm_symm_apply_of_notMem hp_not₁
  set h₁ := walkLast x w₁
  set q₁ := (walkPerm x w₁)⁻¹ q
  have hperm_x₁ : (walkPerm x w₁)⁻¹ x = h₁ := by
    have h : walkPerm x w₁ h₁ = x := walkPerm_walkLast x w₁
    calc (walkPerm x w₁)⁻¹ x = (walkPerm x w₁)⁻¹ (walkPerm x w₁ h₁) := by rw [h]
      _ = h₁ := perm_inv_apply _ _
  have hpq₁ : p ≠ q₁ := by
    intro heq
    apply hpq
    apply (walkPerm x w₁)⁻¹.injective
    rw [hperm_p₁, heq]
  have hh₁q₁ : h₁ ≠ q₁ := by
    intro heq
    apply hqx.symm
    apply (walkPerm x w₁)⁻¹.injective
    rw [hperm_x₁, heq]
  have hh₁p : CellAdj h₁ p := by
    rw [hlast₁]
    have h := stairPt_adj x p (show N - 1 < dist1 x p by omega)
    rwa [show N - 1 + 1 = dist1 x p by omega, stairPt_end] at h
  have hq₁_adj : q₁ = q ∨ CellAdj q₁ q := walkPerm_inv_nodup_adj_or_eq hw₁ hnd₁ hqx
  have hN2_pos : 1 ≤ dist1 p q₁ := by
    have h0 : dist1 p q₁ ≠ 0 := fun h => hpq₁ ((dist1_eq_zero_iff p q₁).mp h)
    omega
  have hrem2 : 0 + 1 + (dist1 p q₁ - 1) = dist1 p q₁ := by omega
  rcases drag_to_square (by omega) (by omega) p q₁ (dist1 p q₁ - 1) 0 h₁ hrem2
      (by rwa [stairPt_zero]) hh₁q₁ with
    ⟨w₂, u, v, r, hw₂, hsq, hp₂, hq₂, hlen₂, hzw₂, hu₂, hv₂, hr₂, hB₂⟩
  rw [stairPt_zero] at hp₂
  have hdist_le : ∀ a b : CellPt L₁ L₂, dist1 a b ≤ 4 * l := by
    intro a b
    unfold dist1
    have := a.1.isLt; have := b.1.isLt; have := a.2.isLt; have := b.2.isLt
    omega
  refine ⟨w₁ ++ w₂, u, v, r,
    isWalk_append.mpr ⟨hw₁, hw₂⟩,
    by rwa [walkLast_append],
    ?_, ?_, ?_, ?_, ?_,
    Or.inr (segCorridor_shift_snd hq₁_adj hu₂),
    Or.inr (segCorridor_shift_snd hq₁_adj hv₂),
    Or.inr (segCorridor_shift_snd hq₁_adj hr₂)⟩
  · rw [walkPerm_append, mul_inv_rev, Equiv.Perm.mul_apply, hperm_p₁]
    exact hp₂
  · rw [walkPerm_append, mul_inv_rev, Equiv.Perm.mul_apply]
    exact hq₂
  · simp only [List.length_append, w₁, List.length_map, List.length_range]
    dsimp only [N]
    have hd1 := hdist_le x p
    have hd2 := hdist_le p q₁
    omega
  · intro e _
    rw [bondCount_append]
    have hb1 : bondCount e x w₁ ≤ 1 := bondCount_le_one_of_nodup e x w₁ hnd₁
    have hb2 : bondCount e (walkLast x w₁) w₂ ≤ 5 := le_trans (hB₂ e) (stair_near_card_le p q₁ e.1)
    omega
  · intro z hz
    rw [← List.cons_append, List.mem_append] at hz
    rcases hz with hz₁ | hz₂
    · rw [hcons₁, List.mem_map] at hz₁
      rcases hz₁ with ⟨i, _, rfl⟩
      exact Or.inl (segCorridor_mono (by omega) (stairPt_segCorridor x p i))
    · exact Or.inr (segCorridor_shift_snd hq₁_adj (hzw₂ z (List.mem_cons_of_mem _ hz₂)))

/-! ### Part 4: Segment-corridor counting -/

private lemma card_fin_linear_bound (n : ℕ) (u c : ℤ) (K : ℕ) (hu : u ≠ 0) :
    ((Finset.univ : Finset (Fin n)).filter
      fun t => (u * (t.val : ℤ) - c).natAbs ≤ K).card ≤ 2 * K / u.natAbs + 1 := by
  set S := (Finset.univ : Finset (Fin n)).filter fun t => (u * (t.val : ℤ) - c).natAbs ≤ K
  by_cases hS : S.Nonempty
  · set T := S.image (fun t : Fin n => t.val)
    have hT : T.Nonempty := hS.image _
    have hcard : S.card = T.card := Finset.card_image_of_injective S Fin.val_injective |>.symm
    set m := T.min' hT
    set M := T.max' hT
    have hm_mem : m ∈ T := Finset.min'_mem T hT
    have hM_mem : M ∈ T := Finset.max'_mem T hT
    rcases Finset.mem_image.mp hm_mem with ⟨t₁, ht₁, hm_eq⟩
    rcases Finset.mem_image.mp hM_mem with ⟨t₂, ht₂, hM_eq⟩
    have hmM : m ≤ M := Finset.min'_le T M hM_mem
    have h1 : (u * (m : ℤ) - c).natAbs ≤ K := hm_eq ▸ (Finset.mem_filter.mp ht₁).2
    have h2 : (u * (M : ℤ) - c).natAbs ≤ K := hM_eq ▸ (Finset.mem_filter.mp ht₂).2
    have hmul : u.natAbs * (M - m) ≤ 2 * K := by
      have hcast : ((M - m : ℕ) : ℤ) = (M : ℤ) - (m : ℤ) := by omega
      calc u.natAbs * (M - m)
          = (u * ((M - m : ℕ) : ℤ)).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
        _ = ((u * (M : ℤ) - c) + (-(u * (m : ℤ) - c))).natAbs := by congr 1; rw [hcast]; ring
        _ ≤ (u * (M : ℤ) - c).natAbs + (u * (m : ℤ) - c).natAbs := by
              have h := Int.natAbs_add_le (u * (M : ℤ) - c) (-(u * (m : ℤ) - c))
              rwa [Int.natAbs_neg] at h
        _ ≤ 2 * K := by omega
    have hu_pos : 0 < u.natAbs := Int.natAbs_pos.mpr hu
    have hdiff : M - m ≤ 2 * K / u.natAbs := by
      rw [Nat.le_div_iff_mul_le hu_pos, Nat.mul_comm]
      exact hmul
    have hsub : T ⊆ (Finset.range (M - m + 1)).image (m + ·) := by
      intro x hx
      have hmx : m ≤ x := Finset.min'_le T x hx
      have hxM : x ≤ M := Finset.le_max' T x hx
      exact Finset.mem_image.mpr ⟨x - m, Finset.mem_range.mpr (by omega), by omega⟩
    rw [hcard]
    calc T.card
        ≤ ((Finset.range (M - m + 1)).image (m + ·)).card := Finset.card_le_card hsub
      _ ≤ (Finset.range (M - m + 1)).card := Finset.card_image_le
      _ = M - m + 1 := Finset.card_range _
      _ ≤ 2 * K / u.natAbs + 1 := Nat.add_le_add_right hdiff 1
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

private lemma card_b_nearSeg_le {l L₁ L₂ : ℕ} (R : ℕ) (hl : 3 ≤ l)
    (hL₁ : L₁ ≤ 2 * l) (hL₂ : L₂ ≤ 2 * l) (z a : CellPt L₁ L₂)
    (hm : 1 ≤ distInf z a) :
    ((Finset.univ : Finset (CellPt L₁ L₂)).filter fun b => NearSeg R a b z).card ≤
      2 * l * (2 * (5 * R * l) / distInf z a + 1) := by
  set u₁ : ℤ := (z.1.val : ℤ) - (a.1.val : ℤ)
  set u₂ : ℤ := (z.2.val : ℤ) - (a.2.val : ℤ)
  have hK : ∀ b : CellPt L₁ L₂, NearSeg R a b z →
      (u₁ * ((b.2.val : ℤ) - (a.2.val : ℤ)) -
       u₂ * ((b.1.val : ℤ) - (a.1.val : ℤ))).natAbs ≤ 5 * R * l := by
    intro b hb
    unfold NearSeg at hb
    have h1 := a.1.isLt; have h2 := b.1.isLt; have h3 := a.2.isLt; have h4 := b.2.isLt
    have hsum : ((b.1.val : ℤ) - (a.1.val : ℤ)).natAbs +
        ((b.2.val : ℤ) - (a.2.val : ℤ)).natAbs + 1 ≤ 5 * l := by omega
    calc (u₁ * ((b.2.val : ℤ) - (a.2.val : ℤ)) -
            u₂ * ((b.1.val : ℤ) - (a.1.val : ℤ))).natAbs
        ≤ R * (((b.1.val : ℤ) - (a.1.val : ℤ)).natAbs +
               ((b.2.val : ℤ) - (a.2.val : ℤ)).natAbs + 1) := hb
      _ ≤ R * (5 * l) := Nat.mul_le_mul_left R hsum
      _ = 5 * R * l := by ring
  have hmax : distInf z a = u₁.natAbs ∨ distInf z a = u₂.natAbs := by
    unfold distInf; exact max_choice u₁.natAbs u₂.natAbs
  rcases hmax with hu1 | hu2
  · have hu1_ne : u₁ ≠ 0 := Int.natAbs_pos.mp (by omega)
    rw [Finset.card_filter, Fintype.sum_prod_type]
    calc ∑ b₁ : Fin L₁, ∑ b₂ : Fin L₂, (if NearSeg R a (b₁, b₂) z then 1 else 0)
        ≤ ∑ _b₁ : Fin L₁, (2 * (5 * R * l) / distInf z a + 1) := by
          refine Finset.sum_le_sum fun b₁ _ => ?_
          rw [← Finset.card_filter]
          set c : ℤ := u₁ * (a.2.val : ℤ) + u₂ * ((b₁.val : ℤ) - (a.1.val : ℤ))
          have hsub : (Finset.univ : Finset (Fin L₂)).filter (fun b₂ => NearSeg R a (b₁, b₂) z) ⊆
              (Finset.univ : Finset (Fin L₂)).filter
                (fun b₂ => (u₁ * (b₂.val : ℤ) - c).natAbs ≤ 5 * R * l) := by
            intro b₂ hb₂
            rw [Finset.mem_filter] at hb₂ ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            have h := hK (b₁, b₂) hb₂.2
            have heq : u₁ * (b₂.val : ℤ) - c =
                u₁ * ((b₂.val : ℤ) - (a.2.val : ℤ)) - u₂ * ((b₁.val : ℤ) - (a.1.val : ℤ)) := by
              dsimp only [c]; ring
            rwa [heq]
          rw [hu1]
          exact le_trans (Finset.card_le_card hsub) (card_fin_linear_bound L₂ u₁ c (5 * R * l) hu1_ne)
      _ = L₁ * (2 * (5 * R * l) / distInf z a + 1) := by simp
      _ ≤ 2 * l * (2 * (5 * R * l) / distInf z a + 1) := Nat.mul_le_mul_right _ hL₁
  · have hu2_ne : u₂ ≠ 0 := Int.natAbs_pos.mp (by omega)
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    calc ∑ b₂ : Fin L₂, ∑ b₁ : Fin L₁, (if NearSeg R a (b₁, b₂) z then 1 else 0)
        ≤ ∑ _b₂ : Fin L₂, (2 * (5 * R * l) / distInf z a + 1) := by
          refine Finset.sum_le_sum fun b₂ _ => ?_
          rw [← Finset.card_filter]
          set c : ℤ := u₂ * (a.1.val : ℤ) + u₁ * ((b₂.val : ℤ) - (a.2.val : ℤ))
          have hsub : (Finset.univ : Finset (Fin L₁)).filter (fun b₁ => NearSeg R a (b₁, b₂) z) ⊆
              (Finset.univ : Finset (Fin L₁)).filter
                (fun b₁ => (u₂ * (b₁.val : ℤ) - c).natAbs ≤ 5 * R * l) := by
            intro b₁ hb₁
            rw [Finset.mem_filter] at hb₁ ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            have h := hK (b₁, b₂) hb₁.2
            have heq : u₂ * (b₁.val : ℤ) - c =
                -(u₁ * ((b₂.val : ℤ) - (a.2.val : ℤ)) - u₂ * ((b₁.val : ℤ) - (a.1.val : ℤ))) := by
              dsimp only [c]; ring
            rwa [heq, Int.natAbs_neg]
          rw [hu2]
          exact le_trans (Finset.card_le_card hsub) (card_fin_linear_bound L₁ u₂ c (5 * R * l) hu2_ne)
      _ = L₂ * (2 * (5 * R * l) / distInf z a + 1) := by simp
      _ ≤ 2 * l * (2 * (5 * R * l) / distInf z a + 1) := Nat.mul_le_mul_right _ hL₂

private lemma card_distInf_eq_le {L₁ L₂ : ℕ} (z : CellPt L₁ L₂) (m : ℕ) (hm : 1 ≤ m) :
    ((Finset.univ : Finset (CellPt L₁ L₂)).filter fun a => distInf z a = m).card ≤ 12 * m := by
  let S1 := ((Finset.univ : Finset (Fin L₁)).filter fun x => ((x.val : ℤ) - ((z.1.val : ℤ) + m)).natAbs ≤ 0) ×ˢ
    ((Finset.univ : Finset (Fin L₂)).filter fun y => ((y.val : ℤ) - (z.2.val : ℤ)).natAbs ≤ m)
  let S2 := ((Finset.univ : Finset (Fin L₁)).filter fun x => ((x.val : ℤ) - ((z.1.val : ℤ) - m)).natAbs ≤ 0) ×ˢ
    ((Finset.univ : Finset (Fin L₂)).filter fun y => ((y.val : ℤ) - (z.2.val : ℤ)).natAbs ≤ m)
  let S3 := ((Finset.univ : Finset (Fin L₁)).filter fun x => ((x.val : ℤ) - (z.1.val : ℤ)).natAbs ≤ m) ×ˢ
    ((Finset.univ : Finset (Fin L₂)).filter fun y => ((y.val : ℤ) - ((z.2.val : ℤ) + m)).natAbs ≤ 0)
  let S4 := ((Finset.univ : Finset (Fin L₁)).filter fun x => ((x.val : ℤ) - (z.1.val : ℤ)).natAbs ≤ m) ×ˢ
    ((Finset.univ : Finset (Fin L₂)).filter fun y => ((y.val : ℤ) - ((z.2.val : ℤ) - m)).natAbs ≤ 0)
  have hsub : (Finset.univ.filter fun a : CellPt L₁ L₂ => distInf z a = m) ⊆
      (S1 ∪ S2) ∪ (S3 ∪ S4) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have hdm := ha.2
    unfold distInf at hdm
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      S1, S2, S3, S4]
    rcases max_choice ((z.1.val : ℤ) - (a.1.val : ℤ)).natAbs
        ((z.2.val : ℤ) - (a.2.val : ℤ)).natAbs with h1 | h2
    · left
      have h1' : ((z.1.val : ℤ) - (a.1.val : ℤ)).natAbs = m := by omega
      have h2' : ((a.2.val : ℤ) - (z.2.val : ℤ)).natAbs ≤ m := by omega
      by_cases hge : (z.1.val : ℤ) ≤ (a.1.val : ℤ)
      · left; exact ⟨by omega, h2'⟩
      · right; exact ⟨by omega, h2'⟩
    · right
      have h2' : ((z.2.val : ℤ) - (a.2.val : ℤ)).natAbs = m := by omega
      have h1' : ((a.1.val : ℤ) - (z.1.val : ℤ)).natAbs ≤ m := by omega
      by_cases hge : (z.2.val : ℤ) ≤ (a.2.val : ℤ)
      · left; exact ⟨h1', by omega⟩
      · right; exact ⟨h1', by omega⟩
  have hlin : ∀ (n : ℕ) (c : ℤ) (K : ℕ),
      ((Finset.univ : Finset (Fin n)).filter fun t => ((t.val : ℤ) - c).natAbs ≤ K).card ≤
        2 * K + 1 := by
    intro n c K
    simpa using card_fin_linear_bound n 1 c K one_ne_zero
  have hS1 : S1.card ≤ 2 * m + 1 := by
    rw [Finset.card_product]
    calc _ ≤ (2 * 0 + 1) * (2 * m + 1) := Nat.mul_le_mul (hlin L₁ _ 0) (hlin L₂ _ m)
      _ = 2 * m + 1 := by omega
  have hS2 : S2.card ≤ 2 * m + 1 := by
    rw [Finset.card_product]
    calc _ ≤ (2 * 0 + 1) * (2 * m + 1) := Nat.mul_le_mul (hlin L₁ _ 0) (hlin L₂ _ m)
      _ = 2 * m + 1 := by omega
  have hS3 : S3.card ≤ 2 * m + 1 := by
    rw [Finset.card_product]
    calc _ ≤ (2 * m + 1) * (2 * 0 + 1) := Nat.mul_le_mul (hlin L₁ _ m) (hlin L₂ _ 0)
      _ = 2 * m + 1 := by omega
  have hS4 : S4.card ≤ 2 * m + 1 := by
    rw [Finset.card_product]
    calc _ ≤ (2 * m + 1) * (2 * 0 + 1) := Nat.mul_le_mul (hlin L₁ _ m) (hlin L₂ _ 0)
      _ = 2 * m + 1 := by omega
  calc ((Finset.univ : Finset (CellPt L₁ L₂)).filter fun a => distInf z a = m).card
      ≤ ((S1 ∪ S2) ∪ (S3 ∪ S4)).card := Finset.card_le_card hsub
    _ ≤ (S1 ∪ S2).card + (S3 ∪ S4).card := Finset.card_union_le _ _
    _ ≤ (S1.card + S2.card) + (S3.card + S4.card) :=
          Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
    _ ≤ 12 * m := by omega

private lemma card_nearSeg_le {l L₁ L₂ : ℕ} (R : ℕ) (hl : 3 ≤ l)
    (hL₁ : L₁ ≤ 2 * l) (hL₂ : L₂ ≤ 2 * l) (z : CellPt L₁ L₂) :
    (∑ a : CellPt L₁ L₂, ∑ b : CellPt L₁ L₂, if NearSeg R a b z then (1 : ℕ) else 0) ≤
      (480 * R + 100) * l ^ 3 := by
  let f : CellPt L₁ L₂ → ℕ :=
    fun a => ((Finset.univ : Finset (CellPt L₁ L₂)).filter fun b => NearSeg R a b z).card
  have hfeq : (∑ a : CellPt L₁ L₂, ∑ b : CellPt L₁ L₂, if NearSeg R a b z then (1 : ℕ) else 0) =
      ∑ a : CellPt L₁ L₂, f a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [f]
    rw [Finset.card_filter]
  rw [hfeq]
  have hlt : ∀ a : CellPt L₁ L₂, distInf z a < 2 * l := by
    intro a
    unfold distInf
    have := z.1.isLt; have := a.1.isLt; have := z.2.isLt; have := a.2.isLt
    omega
  have hfib : ∑ a : CellPt L₁ L₂, f a =
      ∑ m ∈ Finset.range (2 * l),
        ∑ a ∈ Finset.univ.filter (fun a : CellPt L₁ L₂ => distInf z a = m), f a := by
    calc ∑ a : CellPt L₁ L₂, f a
        = ∑ a : CellPt L₁ L₂, ∑ m ∈ Finset.range (2 * l), if distInf z a = m then f a else 0 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (hlt a))]
      _ = ∑ m ∈ Finset.range (2 * l), ∑ a : CellPt L₁ L₂, if distInf z a = m then f a else 0 :=
            Finset.sum_comm
      _ = ∑ m ∈ Finset.range (2 * l),
            ∑ a ∈ Finset.univ.filter (fun a : CellPt L₁ L₂ => distInf z a = m), f a := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_filter]
  rw [hfib]
  have h2l : 2 * l = (2 * l - 1) + 1 := by omega
  rw [h2l, Finset.sum_range_succ']
  have h0 : ∑ a ∈ Finset.univ.filter (fun a : CellPt L₁ L₂ => distInf z a = 0), f a ≤
      4 * l ^ 3 := by
    have hfilt : (Finset.univ.filter fun a : CellPt L₁ L₂ => distInf z a = 0) = {z} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        distInf_eq_zero_iff]
      exact eq_comm
    rw [hfilt, Finset.sum_singleton]
    have hf : f z ≤ Fintype.card (CellPt L₁ L₂) := Finset.card_le_card (Finset.filter_subset _ _)
    have hcard : Fintype.card (CellPt L₁ L₂) = L₁ * L₂ := by
      simp [CellPt, Fintype.card_prod, Fintype.card_fin]
    have hmul : L₁ * L₂ ≤ 4 * l ^ 2 := by
      calc L₁ * L₂ ≤ (2 * l) * (2 * l) := Nat.mul_le_mul hL₁ hL₂
        _ = 4 * l ^ 2 := by ring
    have hpow : 4 * l ^ 2 ≤ 4 * l ^ 3 := by
      calc 4 * l ^ 2 = 4 * l ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ 4 * l ^ 2 * l := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * l ^ 3 := by ring
    exact le_trans hf (hcard ▸ le_trans hmul hpow)
  have hpos_sum : ∑ i ∈ Finset.range (2 * l - 1),
      ∑ a ∈ Finset.univ.filter (fun a : CellPt L₁ L₂ => distInf z a = i + 1), f a ≤
      (480 * R + 96) * l ^ 3 := by
    calc ∑ i ∈ Finset.range (2 * l - 1),
          ∑ a ∈ Finset.univ.filter (fun a : CellPt L₁ L₂ => distInf z a = i + 1), f a
        ≤ ∑ _i ∈ Finset.range (2 * l - 1), ((240 * R + 48) * l ^ 2) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_range] at hi
          calc ∑ a ∈ Finset.univ.filter (fun a : CellPt L₁ L₂ => distInf z a = i + 1), f a
              ≤ ∑ _a ∈ Finset.univ.filter (fun a : CellPt L₁ L₂ => distInf z a = i + 1),
                  (2 * l * (2 * (5 * R * l) / (i + 1) + 1)) := by
                refine Finset.sum_le_sum fun a ha => ?_
                have hda : distInf z a = i + 1 := (Finset.mem_filter.mp ha).2
                have hb := card_b_nearSeg_le R hl hL₁ hL₂ z a (by omega)
                rwa [hda] at hb
            _ = (Finset.univ.filter (fun a : CellPt L₁ L₂ => distInf z a = i + 1)).card *
                  (2 * l * (2 * (5 * R * l) / (i + 1) + 1)) := by simp
            _ ≤ (12 * (i + 1)) * (2 * l * (2 * (5 * R * l) / (i + 1) + 1)) :=
                  Nat.mul_le_mul_right _ (card_distInf_eq_le z (i + 1) (by omega))
            _ = 24 * l * ((i + 1) * (10 * R * l / (i + 1)) + (i + 1)) := by
                  rw [show 2 * (5 * R * l) = 10 * R * l by ring]; ring
            _ ≤ 24 * l * (10 * R * l + 2 * l) := by
                  apply Nat.mul_le_mul_left
                  have hdiv : (i + 1) * (10 * R * l / (i + 1)) ≤ 10 * R * l :=
                    Nat.mul_div_le (10 * R * l) (i + 1)
                  exact Nat.add_le_add hdiv (by omega)
            _ = (240 * R + 48) * l ^ 2 := by ring
      _ = (2 * l - 1) * ((240 * R + 48) * l ^ 2) := by simp
      _ ≤ (2 * l) * ((240 * R + 48) * l ^ 2) := Nat.mul_le_mul_right _ (by omega)
      _ = (480 * R + 96) * l ^ 3 := by ring
  calc (∑ i ∈ Finset.range (2 * l - 1),
          ∑ a ∈ Finset.univ.filter (fun a : CellPt L₁ L₂ => distInf z a = i + 1), f a) +
        ∑ a ∈ Finset.univ.filter (fun a : CellPt L₁ L₂ => distInf z a = 0), f a
      ≤ (480 * R + 96) * l ^ 3 + 4 * l ^ 3 := Nat.add_le_add hpos_sum h0
    _ = (480 * R + 100) * l ^ 3 := by ring

/-! ### Part 5: `cellStep` helpers and final assembly -/

private lemma cellStep_adj {L₁ L₂ : ℕ} {dir : Fin 4} {x y : CellPt L₁ L₂}
    (h : cellStep dir x = some y) : CellAdj x y := by
  rcases dir with ⟨d, hd⟩
  interval_cases d <;> dsimp only [cellStep] at h <;> split_ifs at h with hc
  · cases h; exact Or.inl ⟨Or.inl rfl, rfl⟩
  · cases h; exact Or.inl ⟨Or.inr (Nat.sub_add_cancel hc), rfl⟩
  · cases h; exact Or.inr ⟨rfl, Or.inl rfl⟩
  · cases h; exact Or.inr ⟨rfl, Or.inr (Nat.sub_add_cancel hc)⟩

private lemma cellStep_injective {L₁ L₂ : ℕ} {dir : Fin 4} {x₁ x₂ y : CellPt L₁ L₂}
    (h1 : cellStep dir x₁ = some y) (h2 : cellStep dir x₂ = some y) : x₁ = x₂ := by
  rcases y with ⟨y₁, y₂⟩
  rcases dir with ⟨d, hd⟩
  interval_cases d <;> dsimp only [cellStep] at h1 h2 <;>
    split_ifs at h1 with hc1 <;> split_ifs at h2 with hc2
  all_goals try (exfalso; exact Option.noConfusion h1)
  all_goals try (exfalso; exact Option.noConfusion h2)
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private lemma sum_cellStep_le {L₁ L₂ : ℕ} (dir : Fin 4) (f : CellPt L₁ L₂ → ℝ)
    (hf : ∀ y, 0 ≤ f y) :
    ∑ x : CellPt L₁ L₂, (match cellStep dir x with | some y => f y | none => 0) ≤
      ∑ y : CellPt L₁ L₂, f y := by
  have h1 : ∀ x : CellPt L₁ L₂,
      (match cellStep dir x with | some y => f y | none => 0) =
      ∑ y : CellPt L₁ L₂, if cellStep dir x = some y then f y else 0 := by
    intro x
    cases hx : cellStep dir x with
    | none => simp
    | some y₀ => simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun x : CellPt L₁ L₂ => cellStep dir x = some y).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x₁ hx₁ x₂ hx₂
    exact cellStep_injective (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
  have hcard' : ((Finset.univ.filter fun x : CellPt L₁ L₂ => cellStep dir x = some y).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  nlinarith [hf y]

private lemma pairE_pointwise_corridor {l L₁ L₂ : ℕ}
    (hl : 3 ≤ l) (hL₁ : l ≤ L₁) (hL₁' : L₁ ≤ 2 * l) (hL₂ : l ≤ L₂) (hL₂' : L₂ ≤ 2 * l)
    (u : CellPt L₁ L₂ → Cfg (CellPt L₁ L₂) → ℂ)
    {x p q : CellPt L₁ L₂} (hpx : p ≠ x) (hqx : q ≠ x) (hpq : p ≠ q) :
    pairE p q (u x) ≤
      412 * (l : ℝ) *
        ∑ e ∈ cellBonds L₁ L₂,
          if SegCorridor 10 x p e.1 ∨ SegCorridor 10 p q e.1 then edgeCost u e.1 e.2 else 0 := by
  rcases exists_square_route hl hL₁ hL₁' hL₂ hL₂' hpx hqx hpq with
    ⟨w, u₀, v₀, r₀, hw, hsq, hp, hq, hlen, hB, hPw, hPu, hPv, hPr⟩
  have hbound := pairE_le_of_square_walk u hpq hw hsq hp hq hlen hB hPw hPu hPv hPr
  have hcoeff : (1 / 2 : ℝ) * (2 * ((25 * l : ℕ) : ℝ) + 4) * (2 * ((6 : ℕ) : ℝ) + 4) ≤
      412 * (l : ℝ) := by
    have hl' : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    push_cast
    linarith
  have hS_nn : 0 ≤ ∑ e ∈ cellBonds L₁ L₂,
      if SegCorridor 10 x p e.1 ∨ SegCorridor 10 p q e.1 then edgeCost u e.1 e.2 else 0 :=
    Finset.sum_nonneg fun e _ => by split_ifs <;> [exact edgeCost_nonneg u e.1 e.2; exact le_rfl]
  exact le_trans hbound (mul_le_mul_of_nonneg_right hcoeff hS_nn)

/-- **Lemma 4.2 (`h:lem:inside`)**:
There is a universal constant `C > 0` such that for every cell `[0, L₁) × [0, L₂)` with
`3 ≤ l ≤ L₁, L₂ ≤ 2 l`, every direction `dir : Fin 4`, and every single-hole spin state `u` on `D`:
1. `(1 / |D|) ∑_{x, x+e ∈ D} ∑_{p ∈ D, p ≠ x, p ≠ x+e} pairE (x+e) p (u x) ≤ C l² k_D(u)`,
2. `(1 / |D|²) ∑_{x ∈ D} ∑_{p ∈ D, p ≠ x} ∑_{q ∈ D, q ≠ x, q ≠ p} pairE p q (u x) ≤ C l² k_D(u)`.
This is the case `ℛ = ℂ` of the printed lemma. -/
theorem lemma_4_2_inside :
    ∃ C : ℝ, 0 < C ∧
      ∀ (l L₁ L₂ : ℕ), 3 ≤ l → l ≤ L₁ → L₁ ≤ 2 * l → l ≤ L₂ → L₂ ≤ 2 * l →
      ∀ (u : CellPt L₁ L₂ → Cfg (CellPt L₁ L₂) → ℂ), CellHoleState u →
        (∀ dir : Fin 4,
          (1 / ((L₁ * L₂ : ℕ) : ℝ)) *
            ∑ x : CellPt L₁ L₂,
              (match cellStep dir x with
              | some y => ∑ p : CellPt L₁ L₂, if p ≠ x ∧ p ≠ y then pairE y p (u x) else 0
              | none => 0) ≤
            C * (l : ℝ) ^ 2 * cellKin u) ∧
        ((1 / ((L₁ * L₂ : ℕ) : ℝ) ^ 2) *
          ∑ x : CellPt L₁ L₂, ∑ p : CellPt L₁ L₂, ∑ q : CellPt L₁ L₂,
            (if p ≠ x ∧ q ≠ x ∧ p ≠ q then pairE p q (u x) else 0) ≤
          C * (l : ℝ) ^ 2 * cellKin u) := by
  refine ⟨17732480, by norm_num, ?_⟩
  intro l L₁ L₂ hl hL₁ hL₁' hL₂ hL₂' u _hu
  have hD_pos : (0 : ℝ) < ((L₁ * L₂ : ℕ) : ℝ) := by
    have : 0 < L₁ * L₂ := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hD_ge : (l : ℝ) ^ 2 ≤ ((L₁ * L₂ : ℕ) : ℝ) := by
    have : l * l ≤ L₁ * L₂ := Nat.mul_le_mul hL₁ hL₂
    have : (l : ℝ) * (l : ℝ) ≤ ((L₁ * L₂ : ℕ) : ℝ) := by exact_mod_cast this
    linarith [show (l : ℝ) ^ 2 = (l : ℝ) * (l : ℝ) by ring]
  have hD_le : ((L₁ * L₂ : ℕ) : ℝ) ≤ 4 * (l : ℝ) ^ 2 := by
    have hmul : L₁ * L₂ ≤ (2 * l) * (2 * l) := Nat.mul_le_mul hL₁' hL₂'
    have hcast : ((L₁ * L₂ : ℕ) : ℝ) ≤ ((2 * l * (2 * l) : ℕ) : ℝ) := by exact_mod_cast hmul
    calc ((L₁ * L₂ : ℕ) : ℝ) ≤ ((2 * l * (2 * l) : ℕ) : ℝ) := hcast
      _ = 4 * (l : ℝ) ^ 2 := by push_cast; ring
  have hcnt11 : ∀ z : CellPt L₁ L₂,
      (∑ a : CellPt L₁ L₂, ∑ b : CellPt L₁ L₂, if NearSeg 11 a b z then (1 : ℝ) else 0) ≤
        5380 * (l : ℝ) ^ 3 := by
    intro z
    have hnat := card_nearSeg_le 11 hl hL₁' hL₂' z
    have hcast : (∑ a : CellPt L₁ L₂, ∑ b : CellPt L₁ L₂, if NearSeg 11 a b z then (1 : ℝ) else 0) =
        ((∑ a : CellPt L₁ L₂, ∑ b : CellPt L₁ L₂, if NearSeg 11 a b z then (1 : ℕ) else 0 : ℕ) : ℝ) := by
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hcast]
    have : ((∑ a : CellPt L₁ L₂, ∑ b : CellPt L₁ L₂, if NearSeg 11 a b z then (1 : ℕ) else 0 : ℕ) : ℝ) ≤
        (((480 * 11 + 100) * l ^ 3 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at this
    linarith
  have hkin_nn : 0 ≤ cellKin u := cellKin_nonneg u
  constructor
  · -- Part 1
    intro dir
    have hsum1 :
        ∑ x : CellPt L₁ L₂,
          (match cellStep dir x with
          | some y => ∑ p : CellPt L₁ L₂, if p ≠ x ∧ p ≠ y then pairE y p (u x) else 0
          | none => 0) ≤
        412 * (l : ℝ) * (5380 * (l : ℝ) ^ 3) * cellKin u := by
      calc ∑ x : CellPt L₁ L₂,
            (match cellStep dir x with
            | some y => ∑ p : CellPt L₁ L₂, if p ≠ x ∧ p ≠ y then pairE y p (u x) else 0
            | none => 0)
          ≤ ∑ x : CellPt L₁ L₂,
              (match cellStep dir x with
              | some y =>
                412 * (l : ℝ) * ∑ e ∈ cellBonds L₁ L₂,
                  (∑ p : CellPt L₁ L₂, if NearSeg 11 y p e.1 then (1 : ℝ) else 0) *
                    edgeCost u e.1 e.2
              | none => 0) := by
            refine Finset.sum_le_sum fun x _ => ?_
            cases hx : cellStep dir x with
            | none => exact le_rfl
            | some y =>
              have hxy : CellAdj x y := cellStep_adj hx
              have hyx : y ≠ x := (cellAdj_ne hxy).symm
              calc ∑ p : CellPt L₁ L₂, (if p ≠ x ∧ p ≠ y then pairE y p (u x) else 0)
                  ≤ ∑ p : CellPt L₁ L₂,
                      412 * (l : ℝ) * ∑ e ∈ cellBonds L₁ L₂,
                        if NearSeg 11 y p e.1 then edgeCost u e.1 e.2 else 0 := by
                    refine Finset.sum_le_sum fun p _ => ?_
                    split_ifs with hcond
                    · have hpt := pairE_pointwise_corridor hl hL₁ hL₁' hL₂ hL₂' u hyx hcond.1 hcond.2.symm
                      refine le_trans hpt (mul_le_mul_of_nonneg_left ?_ (by positivity))
                      refine Finset.sum_le_sum fun e _ => ?_
                      split_ifs with hc1 hc2
                      · exact le_rfl
                      · exact absurd (nearSeg_of_cellAdj_corridor hxy hc1) hc2
                      · exact edgeCost_nonneg u e.1 e.2
                      · exact le_rfl
                    · exact mul_nonneg (by positivity)
                        (Finset.sum_nonneg fun e _ => by
                          split_ifs <;> [exact edgeCost_nonneg u e.1 e.2; exact le_rfl])
                _ = 412 * (l : ℝ) * ∑ e ∈ cellBonds L₁ L₂,
                      (∑ p : CellPt L₁ L₂, if NearSeg 11 y p e.1 then (1 : ℝ) else 0) *
                        edgeCost u e.1 e.2 := by
                    rw [← Finset.mul_sum, Finset.sum_comm]
                    congr 1
                    refine Finset.sum_congr rfl fun e _ => ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun p _ => ?_
                    split_ifs <;> simp
        _ ≤ ∑ y : CellPt L₁ L₂,
              412 * (l : ℝ) * ∑ e ∈ cellBonds L₁ L₂,
                (∑ p : CellPt L₁ L₂, if NearSeg 11 y p e.1 then (1 : ℝ) else 0) *
                  edgeCost u e.1 e.2 := by
            refine sum_cellStep_le dir _ fun y => ?_
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ =>
              mul_nonneg (Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num)
                (edgeCost_nonneg u e.1 e.2))
        _ = 412 * (l : ℝ) * ∑ e ∈ cellBonds L₁ L₂,
              (∑ y : CellPt L₁ L₂, ∑ p : CellPt L₁ L₂,
                if NearSeg 11 y p e.1 then (1 : ℝ) else 0) * edgeCost u e.1 e.2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_mul]
        _ ≤ 412 * (l : ℝ) * ∑ e ∈ cellBonds L₁ L₂,
              (5380 * (l : ℝ) ^ 3) * edgeCost u e.1 e.2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (by positivity)
            exact mul_le_mul_of_nonneg_right (hcnt11 e.1) (edgeCost_nonneg u e.1 e.2)
        _ = 412 * (l : ℝ) * (5380 * (l : ℝ) ^ 3) * cellKin u := by
            rw [← Finset.mul_sum, ← cellKin_eq_sum_edgeCost]
            ring
    calc (1 / ((L₁ * L₂ : ℕ) : ℝ)) *
          ∑ x : CellPt L₁ L₂,
            (match cellStep dir x with
            | some y => ∑ p : CellPt L₁ L₂, if p ≠ x ∧ p ≠ y then pairE y p (u x) else 0
            | none => 0)
        ≤ (1 / ((L₁ * L₂ : ℕ) : ℝ)) *
            (17732480 * (l : ℝ) ^ 2 * ((L₁ * L₂ : ℕ) : ℝ) * cellKin u) := by
          refine mul_le_mul_of_nonneg_left (le_trans hsum1 ?_) (by positivity)
          have h1 : 412 * (l : ℝ) * (5380 * (l : ℝ) ^ 3) ≤
              17732480 * (l : ℝ) ^ 2 * ((L₁ * L₂ : ℕ) : ℝ) := by
            calc 412 * (l : ℝ) * (5380 * (l : ℝ) ^ 3)
                = 2216560 * (l : ℝ) ^ 2 * (l : ℝ) ^ 2 := by ring
              _ ≤ 17732480 * (l : ℝ) ^ 2 * (l : ℝ) ^ 2 := by
                    have : (0 : ℝ) ≤ (l : ℝ) ^ 2 * (l : ℝ) ^ 2 := by positivity
                    linarith
              _ ≤ 17732480 * (l : ℝ) ^ 2 * ((L₁ * L₂ : ℕ) : ℝ) :=
                    mul_le_mul_of_nonneg_left hD_ge (by positivity)
          exact mul_le_mul_of_nonneg_right h1 hkin_nn
      _ = 17732480 * (l : ℝ) ^ 2 * cellKin u := by
          have hne : ((L₁ * L₂ : ℕ) : ℝ) ≠ 0 := hD_pos.ne'
          calc (1 / ((L₁ * L₂ : ℕ) : ℝ)) *
                (17732480 * (l : ℝ) ^ 2 * ((L₁ * L₂ : ℕ) : ℝ) * cellKin u)
              = (((L₁ * L₂ : ℕ) : ℝ) / ((L₁ * L₂ : ℕ) : ℝ)) *
                  (17732480 * (l : ℝ) ^ 2 * cellKin u) := by ring
            _ = 17732480 * (l : ℝ) ^ 2 * cellKin u := by rw [div_self hne, one_mul]
  · -- Part 2
    have hsum2 :
        ∑ x : CellPt L₁ L₂, ∑ p : CellPt L₁ L₂, ∑ q : CellPt L₁ L₂,
          (if p ≠ x ∧ q ≠ x ∧ p ≠ q then pairE p q (u x) else 0) ≤
        412 * (l : ℝ) * (2 * (4 * (l : ℝ) ^ 2) * (5380 * (l : ℝ) ^ 3)) * cellKin u := by
      calc ∑ x : CellPt L₁ L₂, ∑ p : CellPt L₁ L₂, ∑ q : CellPt L₁ L₂,
            (if p ≠ x ∧ q ≠ x ∧ p ≠ q then pairE p q (u x) else 0)
          ≤ ∑ x : CellPt L₁ L₂, ∑ p : CellPt L₁ L₂, ∑ q : CellPt L₁ L₂,
              412 * (l : ℝ) * ∑ e ∈ cellBonds L₁ L₂,
                ((if NearSeg 11 x p e.1 then (1 : ℝ) else 0) +
                 (if NearSeg 11 p q e.1 then (1 : ℝ) else 0)) * edgeCost u e.1 e.2 := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun p _ =>
              Finset.sum_le_sum fun q _ => ?_
            by_cases hcond : p ≠ x ∧ q ≠ x ∧ p ≠ q
            · rw [if_pos hcond]
              have hpt := pairE_pointwise_corridor hl hL₁ hL₁' hL₂ hL₂' u
                hcond.1 hcond.2.1 hcond.2.2
              refine le_trans hpt (mul_le_mul_of_nonneg_left ?_ (by positivity))
              refine Finset.sum_le_sum fun e _ => ?_
              by_cases hc : SegCorridor 10 x p e.1 ∨ SegCorridor 10 p q e.1
              · rw [if_pos hc]
                have hc' : NearSeg 11 x p e.1 ∨ NearSeg 11 p q e.1 := by
                  rcases hc with h1 | h2
                  · exact Or.inl (nearSeg_mono (by omega) h1.1)
                  · exact Or.inr (nearSeg_mono (by omega) h2.1)
                have hone : (1 : ℝ) ≤ (if NearSeg 11 x p e.1 then (1 : ℝ) else 0) +
                    (if NearSeg 11 p q e.1 then (1 : ℝ) else 0) := by
                  rcases hc' with h1 | h2
                  · rw [if_pos h1]; split_ifs <;> norm_num
                  · rw [if_pos h2]; split_ifs <;> norm_num
                calc edgeCost u e.1 e.2
                    = 1 * edgeCost u e.1 e.2 := (one_mul _).symm
                  _ ≤ _ := mul_le_mul_of_nonneg_right hone (edgeCost_nonneg u e.1 e.2)
              · rw [if_neg hc]
                exact mul_nonneg (by split_ifs <;> norm_num) (edgeCost_nonneg u e.1 e.2)
            · rw [if_neg hcond]
              exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ =>
                mul_nonneg (by split_ifs <;> norm_num) (edgeCost_nonneg u e.1 e.2))
        _ = 412 * (l : ℝ) * ∑ e ∈ cellBonds L₁ L₂,
              ((∑ x : CellPt L₁ L₂, ∑ p : CellPt L₁ L₂, ∑ _q : CellPt L₁ L₂,
                  if NearSeg 11 x p e.1 then (1 : ℝ) else 0) +
               (∑ _x : CellPt L₁ L₂, ∑ p : CellPt L₁ L₂, ∑ q : CellPt L₁ L₂,
                  if NearSeg 11 p q e.1 then (1 : ℝ) else 0)) * edgeCost u e.1 e.2 := by
            simp_rw [← Finset.mul_sum]
            congr 1
            calc ∑ x : CellPt L₁ L₂, ∑ p : CellPt L₁ L₂, ∑ q : CellPt L₁ L₂,
                  ∑ e ∈ cellBonds L₁ L₂,
                    ((if NearSeg 11 x p e.1 then (1 : ℝ) else 0) +
                     (if NearSeg 11 p q e.1 then (1 : ℝ) else 0)) * edgeCost u e.1 e.2
                = ∑ x : CellPt L₁ L₂, ∑ p : CellPt L₁ L₂, ∑ e ∈ cellBonds L₁ L₂, ∑ q : CellPt L₁ L₂,
                    ((if NearSeg 11 x p e.1 then (1 : ℝ) else 0) +
                     (if NearSeg 11 p q e.1 then (1 : ℝ) else 0)) * edgeCost u e.1 e.2 := by
                  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
              _ = ∑ x : CellPt L₁ L₂, ∑ e ∈ cellBonds L₁ L₂, ∑ p : CellPt L₁ L₂, ∑ q : CellPt L₁ L₂,
                    ((if NearSeg 11 x p e.1 then (1 : ℝ) else 0) +
                     (if NearSeg 11 p q e.1 then (1 : ℝ) else 0)) * edgeCost u e.1 e.2 := by
                  refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
              _ = ∑ e ∈ cellBonds L₁ L₂, ∑ x : CellPt L₁ L₂, ∑ p : CellPt L₁ L₂, ∑ q : CellPt L₁ L₂,
                    ((if NearSeg 11 x p e.1 then (1 : ℝ) else 0) +
                     (if NearSeg 11 p q e.1 then (1 : ℝ) else 0)) * edgeCost u e.1 e.2 :=
                  Finset.sum_comm
              _ = ∑ e ∈ cellBonds L₁ L₂,
                    ((∑ x : CellPt L₁ L₂, ∑ p : CellPt L₁ L₂, ∑ _q : CellPt L₁ L₂,
                        if NearSeg 11 x p e.1 then (1 : ℝ) else 0) +
                     (∑ _x : CellPt L₁ L₂, ∑ p : CellPt L₁ L₂, ∑ q : CellPt L₁ L₂,
                        if NearSeg 11 p q e.1 then (1 : ℝ) else 0)) * edgeCost u e.1 e.2 := by
                  refine Finset.sum_congr rfl fun e _ => ?_
                  simp_rw [← Finset.sum_mul, Finset.sum_add_distrib]
        _ ≤ 412 * (l : ℝ) * ∑ e ∈ cellBonds L₁ L₂,
              (2 * (4 * (l : ℝ) ^ 2) * (5380 * (l : ℝ) ^ 3)) * edgeCost u e.1 e.2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (edgeCost_nonneg u e.1 e.2)
            have hcard_D : (Fintype.card (CellPt L₁ L₂) : ℝ) = ((L₁ * L₂ : ℕ) : ℝ) := by
              simp [CellPt, Fintype.card_prod, Fintype.card_fin]
            have hA : (∑ x : CellPt L₁ L₂, ∑ p : CellPt L₁ L₂, ∑ _q : CellPt L₁ L₂,
                if NearSeg 11 x p e.1 then (1 : ℝ) else 0) ≤
                (4 * (l : ℝ) ^ 2) * (5380 * (l : ℝ) ^ 3) := by
              have heq : (∑ x : CellPt L₁ L₂, ∑ p : CellPt L₁ L₂, ∑ _q : CellPt L₁ L₂,
                  if NearSeg 11 x p e.1 then (1 : ℝ) else 0) =
                  ((L₁ * L₂ : ℕ) : ℝ) *
                    ∑ x : CellPt L₁ L₂, ∑ p : CellPt L₁ L₂,
                      if NearSeg 11 x p e.1 then (1 : ℝ) else 0 := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_D,
                  ← Finset.mul_sum]
              rw [heq]
              exact mul_le_mul hD_le (hcnt11 e.1)
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
                (by positivity)
            have hB : (∑ _x : CellPt L₁ L₂, ∑ p : CellPt L₁ L₂, ∑ q : CellPt L₁ L₂,
                if NearSeg 11 p q e.1 then (1 : ℝ) else 0) ≤
                (4 * (l : ℝ) ^ 2) * (5380 * (l : ℝ) ^ 3) := by
              have heq : (∑ _x : CellPt L₁ L₂, ∑ p : CellPt L₁ L₂, ∑ q : CellPt L₁ L₂,
                  if NearSeg 11 p q e.1 then (1 : ℝ) else 0) =
                  ((L₁ * L₂ : ℕ) : ℝ) *
                    ∑ p : CellPt L₁ L₂, ∑ q : CellPt L₁ L₂,
                      if NearSeg 11 p q e.1 then (1 : ℝ) else 0 := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_D]
              rw [heq]
              exact mul_le_mul hD_le (hcnt11 e.1)
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
                (by positivity)
            linarith
        _ = 412 * (l : ℝ) * (2 * (4 * (l : ℝ) ^ 2) * (5380 * (l : ℝ) ^ 3)) * cellKin u := by
            rw [← Finset.mul_sum, ← cellKin_eq_sum_edgeCost]
            ring
    calc (1 / ((L₁ * L₂ : ℕ) : ℝ) ^ 2) *
          ∑ x : CellPt L₁ L₂, ∑ p : CellPt L₁ L₂, ∑ q : CellPt L₁ L₂,
            (if p ≠ x ∧ q ≠ x ∧ p ≠ q then pairE p q (u x) else 0)
        ≤ (1 / ((L₁ * L₂ : ℕ) : ℝ) ^ 2) *
            (17732480 * (l : ℝ) ^ 2 * ((L₁ * L₂ : ℕ) : ℝ) ^ 2 * cellKin u) := by
          refine mul_le_mul_of_nonneg_left (le_trans hsum2 ?_) (by positivity)
          have hD2 : (l : ℝ) ^ 4 ≤ ((L₁ * L₂ : ℕ) : ℝ) ^ 2 := by
            calc (l : ℝ) ^ 4 = (l : ℝ) ^ 2 * (l : ℝ) ^ 2 := by ring
              _ ≤ ((L₁ * L₂ : ℕ) : ℝ) * ((L₁ * L₂ : ℕ) : ℝ) :=
                    mul_le_mul hD_ge hD_ge (sq_nonneg _) hD_pos.le
              _ = ((L₁ * L₂ : ℕ) : ℝ) ^ 2 := by ring
          have h1 : 412 * (l : ℝ) * (2 * (4 * (l : ℝ) ^ 2) * (5380 * (l : ℝ) ^ 3)) ≤
              17732480 * (l : ℝ) ^ 2 * ((L₁ * L₂ : ℕ) : ℝ) ^ 2 := by
            calc 412 * (l : ℝ) * (2 * (4 * (l : ℝ) ^ 2) * (5380 * (l : ℝ) ^ 3))
                = 17732480 * (l : ℝ) ^ 2 * (l : ℝ) ^ 4 := by ring
              _ ≤ 17732480 * (l : ℝ) ^ 2 * ((L₁ * L₂ : ℕ) : ℝ) ^ 2 :=
                    mul_le_mul_of_nonneg_left hD2 (by positivity)
          exact mul_le_mul_of_nonneg_right h1 hkin_nn
      _ = 17732480 * (l : ℝ) ^ 2 * cellKin u := by
          have hne : ((L₁ * L₂ : ℕ) : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hD_pos.ne'
          calc (1 / ((L₁ * L₂ : ℕ) : ℝ) ^ 2) *
                (17732480 * (l : ℝ) ^ 2 * ((L₁ * L₂ : ℕ) : ℝ) ^ 2 * cellKin u)
              = (((L₁ * L₂ : ℕ) : ℝ) ^ 2 / ((L₁ * L₂ : ℕ) : ℝ) ^ 2) *
                  (17732480 * (l : ℝ) ^ 2 * cellKin u) := by ring
            _ = 17732480 * (l : ℝ) ^ 2 * cellKin u := by rw [div_self hne, one_mul]

end SquareTJ.SingletsInside
