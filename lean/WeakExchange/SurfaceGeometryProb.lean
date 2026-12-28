-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Neighbors
import Mathlib

/-!
# Finite uniform probability spaces and periodic intervals on `ZMod L`

This module sets up explicit finite uniform probability spaces, coordinate
independence for product spaces and bounded-density lattice shifts, and
cyclic half-open intervals and plane partitions on `ZMod L`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Geometry

/-! ## Finite uniform probability and product independence -/

/-- Uniform probability of a decidable event on a finite sample space. -/
def uniformProb (Ω : Type*) [Fintype Ω] (P : Ω → Prop) [DecidablePred P] : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Uniform expectation of a real random variable on a finite sample space. -/
def uniformExpect (Ω : Type*) [Fintype Ω] (X : Ω → ℝ) : ℝ :=
  (∑ ω : Ω, X ω) / (Fintype.card Ω : ℝ)

lemma uniformProb_nonneg (Ω : Type*) [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    0 ≤ uniformProb Ω P := by
  unfold uniformProb
  positivity

lemma uniformProb_le_one (Ω : Type*) [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    uniformProb Ω P ≤ 1 := by
  unfold uniformProb
  by_cases h0 : Fintype.card Ω = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le Finset.univ P

lemma uniformProb_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ ω, P ω → Q ω) :
    uniformProb Ω P ≤ uniformProb Ω Q := by
  unfold uniformProb
  gcongr
  exact h _

lemma uniformProb_or_le {Ω : Type*} [Fintype Ω] (P Q : Ω → Prop)
    [DecidablePred P] [DecidablePred Q] :
    uniformProb Ω (fun ω => P ω ∨ Q ω) ≤ uniformProb Ω P + uniformProb Ω Q := by
  classical
  unfold uniformProb
  rw [← add_div]
  gcongr
  have heq : Finset.univ.filter (fun ω => P ω ∨ Q ω) =
      Finset.univ.filter P ∪ Finset.univ.filter Q := Finset.filter_or _ _ _
  rw [heq]
  exact_mod_cast Finset.card_union_le _ _

lemma uniformProb_exists_finset_le {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (s : Finset ι) (P : ι → Ω → Prop) [∀ a, DecidablePred (P a)] :
    uniformProb Ω (fun ω => ∃ a ∈ s, P a ω) ≤ ∑ a ∈ s, uniformProb Ω (P a) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [uniformProb]
  | @insert b s hbs ih =>
    rw [Finset.sum_insert hbs]
    have hsub : uniformProb Ω (fun ω => ∃ a ∈ insert b s, P a ω) ≤
        uniformProb Ω (fun ω => P b ω ∨ ∃ a ∈ s, P a ω) := by
      refine uniformProb_mono fun ω ⟨a, ha, hP⟩ => ?_
      rcases Finset.mem_insert.mp ha with rfl | has
      · exact Or.inl hP
      · exact Or.inr ⟨a, has, hP⟩
    exact hsub.trans ((uniformProb_or_le _ _).trans (add_le_add le_rfl ih))

lemma uniformProb_eq_expect_ite (Ω : Type*) [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    uniformProb Ω P = uniformExpect Ω (fun ω => if P ω then (1 : ℝ) else 0) := by
  unfold uniformProb uniformExpect
  congr 1
  simp [Finset.sum_boole]

lemma uniformProb_prod {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (P₁ : Ω₁ → Prop) (P₂ : Ω₂ → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    uniformProb (Ω₁ × Ω₂) (fun ω => P₁ ω.1 ∧ P₂ ω.2) =
      uniformProb Ω₁ P₁ * uniformProb Ω₂ P₂ := by
  unfold uniformProb
  rw [Fintype.card_prod, Nat.cast_mul, div_mul_div_comm]
  congr 1
  have heq : (Finset.univ : Finset (Ω₁ × Ω₂)).filter (fun ω => P₁ ω.1 ∧ P₂ ω.2) =
      (Finset.univ.filter P₁) ×ˢ (Finset.univ.filter P₂) := by
    ext ⟨a, b⟩
    simp
  rw [heq, Finset.card_product, Nat.cast_mul]

lemma uniformProb_fst {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
    (P₁ : Ω₁ → Prop) [DecidablePred P₁] :
    uniformProb (Ω₁ × Ω₂) (fun ω => P₁ ω.1) = uniformProb Ω₁ P₁ := by
  have h := uniformProb_prod (Ω₂ := Ω₂) P₁ (fun _ => True)
  have h2 : uniformProb Ω₂ (fun _ => True) = 1 := by
    unfold uniformProb
    have hpos : (Fintype.card Ω₂ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hpos]
  simpa [h2] using h

lemma uniformProb_snd {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁]
    (P₂ : Ω₂ → Prop) [DecidablePred P₂] :
    uniformProb (Ω₁ × Ω₂) (fun ω => P₂ ω.2) = uniformProb Ω₂ P₂ := by
  have h := uniformProb_prod (Ω₁ := Ω₁) (fun _ => True) P₂
  have h1 : uniformProb Ω₁ (fun _ => True) = 1 := by
    unfold uniformProb
    have hpos : (Fintype.card Ω₁ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hpos]
  simpa [h1] using h

/-- Marginal sum of a product weight along a single coordinate. -/
lemma sum_prod_coord {d : ℕ} {α : Type*} [Fintype α]
    (w : Fin d → α → ℝ) (hsum : ∀ i, ∑ a : α, w i a = 1)
    (i₀ : Fin d) (f : α → ℝ) :
    ∑ x : Fin d → α, (∏ i : Fin d, w i (x i)) * f (x i₀) = ∑ a : α, w i₀ a * f a := by
  let g : Fin d → α → ℝ := fun i a => if i = i₀ then w i a * f a else w i a
  have hterm : ∀ x : Fin d → α, (∏ i : Fin d, w i (x i)) * f (x i₀) = ∏ i : Fin d, g i (x i) := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ (fun i => w i (x i)) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ (fun i => g i (x i)) (Finset.mem_univ i₀)]
    have her : ∏ i ∈ Finset.univ.erase i₀, g i (x i) =
        ∏ i ∈ Finset.univ.erase i₀, w i (x i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [g, hne]
    simp only [g, ↓reduceIte, her]
    ring
  simp_rw [hterm, ← Fintype.prod_sum]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ∑ a : α, g i a) (Finset.mem_univ i₀)]
  have her : ∏ i ∈ Finset.univ.erase i₀, (∑ a : α, g i a) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    simpa [g, hne] using hsum i
  rw [her, mul_one]
  simp [g]

/-- Marginal sum of a product weight along two distinct coordinates. -/
lemma sum_prod_pair {d : ℕ} {α : Type*} [Fintype α]
    (w : Fin d → α → ℝ) (hsum : ∀ i, ∑ a : α, w i a = 1)
    {i₁ i₂ : Fin d} (hne : i₁ ≠ i₂) (f₁ f₂ : α → ℝ) :
    ∑ x : Fin d → α, (∏ i : Fin d, w i (x i)) * (f₁ (x i₁) * f₂ (x i₂)) =
      (∑ a : α, w i₁ a * f₁ a) * (∑ a : α, w i₂ a * f₂ a) := by
  let g : Fin d → α → ℝ := fun i a =>
    if i = i₁ then w i a * f₁ a else if i = i₂ then w i a * f₂ a else w i a
  have hi₂ : i₂ ∈ Finset.univ.erase i₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
  have hterm : ∀ x : Fin d → α,
      (∏ i : Fin d, w i (x i)) * (f₁ (x i₁) * f₂ (x i₂)) = ∏ i : Fin d, g i (x i) := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ (fun i => w i (x i)) (Finset.mem_univ i₁),
        ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i => w i (x i)) hi₂,
        ← Finset.mul_prod_erase Finset.univ (fun i => g i (x i)) (Finset.mem_univ i₁),
        ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i => g i (x i)) hi₂]
    have her : ∏ i ∈ (Finset.univ.erase i₁).erase i₂, g i (x i) =
        ∏ i ∈ (Finset.univ.erase i₁).erase i₂, w i (x i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have h2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
      have h1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [g, h1, h2]
    simp only [g, ↓reduceIte, hne.symm, her]
    ring
  simp_rw [hterm, ← Fintype.prod_sum]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ∑ a : α, g i a) (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i => ∑ a : α, g i a) hi₂]
  have her : ∏ i ∈ (Finset.univ.erase i₁).erase i₂, (∑ a : α, g i a) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have h2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
    have h1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simpa [g, h1, h2] using hsum i
  rw [her, mul_one]
  simp [g, hne.symm]

lemma uniformProb_pi_coord {d : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (i₀ : Fin d) (P : Ω → Prop) [DecidablePred P] :
    uniformProb (Fin d → Ω) (fun ω => P (ω i₀)) = uniformProb Ω P := by
  have hne : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let w : Fin d → Ω → ℝ := fun _ _ => 1 / (Fintype.card Ω : ℝ)
  have hsum : ∀ i, ∑ a : Ω, w i a = 1 := fun _ => by simp [w, hne]
  have hprod : ∀ x : Fin d → Ω, ∏ i : Fin d, w i (x i) = 1 / (Fintype.card (Fin d → Ω) : ℝ) := by
    intro _
    simp [w, one_div]
  let f : Ω → ℝ := fun a => if P a then 1 else 0
  have h := sum_prod_coord w hsum i₀ f
  simp_rw [hprod] at h
  have hrhs : ∑ a : Ω, w i₀ a * f a = uniformProb Ω P := by
    dsimp [w, f]
    rw [← Finset.mul_sum]
    simp [uniformProb, Finset.sum_boole, div_eq_inv_mul]
  have hlhs : ∑ x : Fin d → Ω, 1 / (Fintype.card (Fin d → Ω) : ℝ) * f (x i₀) =
      uniformProb (Fin d → Ω) (fun ω => P (ω i₀)) := by
    dsimp [f]
    rw [← Finset.mul_sum]
    simp [uniformProb, Finset.sum_boole, div_eq_inv_mul]
  exact hlhs.symm.trans (h.trans hrhs)

lemma uniformProb_pi_pair {d : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {i₁ i₂ : Fin d} (hne : i₁ ≠ i₂) (P₁ P₂ : Ω → Prop)
    [DecidablePred P₁] [DecidablePred P₂] :
    uniformProb (Fin d → Ω) (fun ω => P₁ (ω i₁) ∧ P₂ (ω i₂)) =
      uniformProb Ω P₁ * uniformProb Ω P₂ := by
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let w : Fin d → Ω → ℝ := fun _ _ => 1 / (Fintype.card Ω : ℝ)
  have hsum : ∀ i, ∑ a : Ω, w i a = 1 := fun _ => by simp [w, hcard]
  have hprod : ∀ x : Fin d → Ω, ∏ i : Fin d, w i (x i) = 1 / (Fintype.card (Fin d → Ω) : ℝ) := by
    intro _
    simp [w, one_div]
  let f₁ : Ω → ℝ := fun a => if P₁ a then 1 else 0
  let f₂ : Ω → ℝ := fun a => if P₂ a then 1 else 0
  have h := sum_prod_pair w hsum hne f₁ f₂
  simp_rw [hprod] at h
  have hite : ∀ ω : Fin d → Ω,
      f₁ (ω i₁) * f₂ (ω i₂) = if P₁ (ω i₁) ∧ P₂ (ω i₂) then (1 : ℝ) else 0 := by
    intro ω
    dsimp [f₁, f₂]
    split_ifs <;> simp_all
  simp_rw [hite] at h
  have hlhs : ∑ x : Fin d → Ω,
      1 / (Fintype.card (Fin d → Ω) : ℝ) * (if P₁ (x i₁) ∧ P₂ (x i₂) then (1 : ℝ) else 0) =
      uniformProb (Fin d → Ω) (fun ω => P₁ (ω i₁) ∧ P₂ (ω i₂)) := by
    rw [← Finset.mul_sum]
    simp [uniformProb, Finset.sum_boole, div_eq_inv_mul]
  have hrhs1 : ∑ a : Ω, w i₁ a * f₁ a = uniformProb Ω P₁ := by
    dsimp [w, f₁]
    rw [← Finset.mul_sum]
    simp [uniformProb, Finset.sum_boole, div_eq_inv_mul]
  have hrhs2 : ∑ a : Ω, w i₂ a * f₂ a = uniformProb Ω P₂ := by
    dsimp [w, f₂]
    rw [← Finset.mul_sum]
    simp [uniformProb, Finset.sum_boole, div_eq_inv_mul]
  rw [hrhs1, hrhs2] at h
  exact hlhs.symm.trans h

/-! ## Joint law of bounded-density lattice shifts and a uniform finite sample space -/

/-- Independent coordinate shift weights on `Fin d → Fin q` bounded by `M / q`. -/
structure IsBoundedShiftLaw (d q : ℕ) (M : ℝ) (w : Fin d → Fin q → ℝ) : Prop where
  nonneg : ∀ i k, 0 ≤ w i k
  sum_one : ∀ i, ∑ k : Fin q, w i k = 1
  le_bound : ∀ i k, w i k ≤ M / (q : ℝ)

/-- Product weight on `Fin d → Fin q`. -/
def shiftWeight {d q : ℕ} (w : Fin d → Fin q → ℝ) (τ : Fin d → Fin q) : ℝ :=
  ∏ i : Fin d, w i (τ i)

/-- Joint probability of an event under shift law `w` and independent uniform `ω : Ω`. -/
def surfaceProb {d q : ℕ} {Ω : Type*} [Fintype Ω]
    (w : Fin d → Fin q → ℝ) (P : (Fin d → Fin q) × Ω → Prop) [DecidablePred P] : ℝ :=
  ∑ τ : Fin d → Fin q, shiftWeight w τ * uniformProb Ω (fun ω => P (τ, ω))

/-- The uniform shift law on `Fin d → Fin q`. -/
def uniformShiftLaw (d q : ℕ) : Fin d → Fin q → ℝ :=
  fun _ _ => 1 / (q : ℝ)

lemma uniformShiftLaw_isBounded (d : ℕ) {q : ℕ} (hq : 0 < q) :
    IsBoundedShiftLaw d q 1 (uniformShiftLaw d q) where
  nonneg _ _ := by unfold uniformShiftLaw; positivity
  sum_one _ := by
    unfold uniformShiftLaw
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr hq.ne')]
  le_bound _ _ := by unfold uniformShiftLaw; exact le_rfl

lemma surfaceProb_uniform_eq {d : ℕ} (q : ℕ) {Ω : Type*} [Fintype Ω]
    (P : (Fin d → Fin q) × Ω → Prop) [DecidablePred P] :
    surfaceProb (uniformShiftLaw d q) P = uniformProb ((Fin d → Fin q) × Ω) P := by
  unfold surfaceProb shiftWeight uniformShiftLaw uniformProb
  have hprod : (∏ _i : Fin d, (1 / (q : ℝ))) = 1 / ((q : ℝ) ^ d) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow]
  simp_rw [hprod]
  rw [← Finset.mul_sum, ← Finset.sum_div]
  have hcard : (Fintype.card ((Fin d → Fin q) × Ω) : ℝ) = (q : ℝ) ^ d * (Fintype.card Ω : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rfl
  rw [hcard, one_div_mul_eq_div, div_div, mul_comm (Fintype.card Ω : ℝ)]
  congr 1
  have hcount : ((Finset.univ : Finset ((Fin d → Fin q) × Ω)).filter P).card =
      ∑ τ : Fin d → Fin q, ((Finset.univ : Finset Ω).filter (fun ω => P (τ, ω))).card := by
    rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.card_filter]
  exact_mod_cast hcount.symm

lemma shiftWeight_nonneg {d q : ℕ} {M : ℝ} {w : Fin d → Fin q → ℝ}
    (hw : IsBoundedShiftLaw d q M w) (τ : Fin d → Fin q) :
    0 ≤ shiftWeight w τ :=
  Finset.prod_nonneg fun i _ => hw.nonneg i (τ i)

lemma surfaceProb_mono {d q : ℕ} {Ω : Type*} [Fintype Ω] {M : ℝ} {w : Fin d → Fin q → ℝ}
    (hw : IsBoundedShiftLaw d q M w) {P Q : (Fin d → Fin q) × Ω → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ s, P s → Q s) :
    surfaceProb w P ≤ surfaceProb w Q := by
  refine Finset.sum_le_sum fun τ _ => ?_
  exact mul_le_mul_of_nonneg_left (uniformProb_mono fun ω hP => h (τ, ω) hP)
    (shiftWeight_nonneg hw τ)

lemma surfaceProb_or_le {d q : ℕ} {Ω : Type*} [Fintype Ω] {M : ℝ} {w : Fin d → Fin q → ℝ}
    (hw : IsBoundedShiftLaw d q M w) (P Q : (Fin d → Fin q) × Ω → Prop)
    [DecidablePred P] [DecidablePred Q] :
    surfaceProb w (fun s => P s ∨ Q s) ≤ surfaceProb w P + surfaceProb w Q := by
  unfold surfaceProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (uniformProb_or_le _ _) (shiftWeight_nonneg hw τ)

lemma surfaceProb_exists_finset_le {d q : ℕ} {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    {M : ℝ} {w : Fin d → Fin q → ℝ} (hw : IsBoundedShiftLaw d q M w)
    (s : Finset ι) (P : ι → (Fin d → Fin q) × Ω → Prop) [∀ a, DecidablePred (P a)] :
    surfaceProb w (fun x => ∃ a ∈ s, P a x) ≤ ∑ a ∈ s, surfaceProb w (P a) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [surfaceProb, uniformProb]
  | @insert b s hbs ih =>
    rw [Finset.sum_insert hbs]
    have hsub : surfaceProb w (fun x => ∃ a ∈ insert b s, P a x) ≤
        surfaceProb w (fun x => P b x ∨ ∃ a ∈ s, P a x) := by
      refine surfaceProb_mono hw fun x ⟨a, ha, hP⟩ => ?_
      rcases Finset.mem_insert.mp ha with rfl | has
      · exact Or.inl hP
      · exact Or.inr ⟨a, has, hP⟩
    exact hsub.trans ((surfaceProb_or_le hw _ _).trans (add_le_add le_rfl ih))

lemma surfaceProb_coord {d q : ℕ} {Ω₁ : Type*} [Fintype Ω₁] [Nonempty Ω₁]
    {M : ℝ} {w : Fin d → Fin q → ℝ} (hw : IsBoundedShiftLaw d q M w)
    (i₀ : Fin d) (P : Fin q → Ω₁ → Prop) [∀ k, DecidablePred (P k)] :
    surfaceProb (Ω := Fin d → Ω₁) w (fun s => P (s.1 i₀) (s.2 i₀)) =
      ∑ k : Fin q, w i₀ k * uniformProb Ω₁ (P k) := by
  unfold surfaceProb shiftWeight
  have hm : ∀ τ : Fin d → Fin q,
      uniformProb (Fin d → Ω₁) (fun ω => P (τ i₀) (ω i₀)) = uniformProb Ω₁ (P (τ i₀)) :=
    fun τ => uniformProb_pi_coord i₀ (P (τ i₀))
  simp_rw [hm]
  exact sum_prod_coord w hw.sum_one i₀ (fun k => uniformProb Ω₁ (P k))

lemma surfaceProb_diff_coord {d q : ℕ} {Ω₁ : Type*} [Fintype Ω₁] [Nonempty Ω₁]
    {M : ℝ} {w : Fin d → Fin q → ℝ} (hw : IsBoundedShiftLaw d q M w)
    {i₁ i₂ : Fin d} (hne : i₁ ≠ i₂)
    (P₁ : Fin q → Ω₁ → Prop) (P₂ : Ω₁ → Prop)
    [∀ k, DecidablePred (P₁ k)] [DecidablePred P₂] :
    surfaceProb (Ω := Fin d → Ω₁) w (fun s => P₁ (s.1 i₁) (s.2 i₁) ∧ P₂ (s.2 i₂)) =
      (∑ k : Fin q, w i₁ k * uniformProb Ω₁ (P₁ k)) * uniformProb Ω₁ P₂ := by
  unfold surfaceProb shiftWeight
  have hm : ∀ τ : Fin d → Fin q,
      uniformProb (Fin d → Ω₁) (fun ω => P₁ (τ i₁) (ω i₁) ∧ P₂ (ω i₂)) =
        uniformProb Ω₁ (P₁ (τ i₁)) * uniformProb Ω₁ P₂ :=
    fun τ => uniformProb_pi_pair hne (P₁ (τ i₁)) P₂
  simp_rw [hm, ← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  exact sum_prod_coord w hw.sum_one i₁ (fun k => uniformProb Ω₁ (P₁ k))

/-! ## Cyclic half-open intervals and plane partitions on `ZMod L` -/

lemma zmod_val_sub_rel {L : ℕ} [NeZero L] {a b c : ZMod L}
    (h : (b - a).val ≤ (c - a).val) :
    (c - b).val = (c - a).val - (b - a).val := by
  have heq : c - b = (c - a) - (b - a) := by abel
  rw [heq, ZMod.val_sub h]

lemma zmod_val_sub_rel_gt {L : ℕ} [NeZero L] {a b c : ZMod L}
    (h : (c - a).val < (b - a).val) :
    (c - b).val = L + (c - a).val - (b - a).val := by
  have hbc : b - c ≠ 0 := by
    intro heq
    have : b = c := sub_eq_zero.mp heq
    subst this
    omega
  let _ : NeZero (b - c) := ⟨hbc⟩
  have h1 : c - b = -(b - c) := by abel
  have h2 : (b - c).val = (b - a).val - (c - a).val := zmod_val_sub_rel h.le
  have hlt : (b - a).val < L := ZMod.val_lt _
  rw [h1, ZMod.val_neg_of_ne_zero, h2]
  omega

/-- The cyclic half-open interval `[a, a + len)` on `ZMod L`. -/
def torusIco {L : ℕ} [NeZero L] (a : ZMod L) (len : ℕ) : Finset (ZMod L) :=
  Finset.univ.filter fun x => (x - a).val < len

@[simp]
lemma mem_torusIco {L : ℕ} [NeZero L] {a x : ZMod L} {len : ℕ} :
    x ∈ torusIco a len ↔ (x - a).val < len := by
  simp [torusIco]

lemma self_mem_torusIco {L : ℕ} [NeZero L] (a : ZMod L) {len : ℕ} (hlen : 0 < len) :
    a ∈ torusIco a len := by
  simp [hlen]

lemma torusIco_univ {L : ℕ} [NeZero L] (a : ZMod L) {len : ℕ} (hlen : L ≤ len) :
    torusIco a len = Finset.univ := by
  ext x
  simp [(ZMod.val_lt (x - a)).trans_le hlen]

lemma card_torusIco {L : ℕ} [NeZero L] (a : ZMod L) {len : ℕ} (hlen : len ≤ L) :
    (torusIco a len).card = len := by
  have heq : torusIco a len = (Finset.range len).image (fun k : ℕ => a + (k : ZMod L)) := by
    ext x
    simp only [mem_torusIco, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      refine ⟨(x - a).val, hx, ?_⟩
      simp
    · rintro ⟨k, hk, rfl⟩
      rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (hk.trans_le hlen)]
      exact hk
  rw [heq, Finset.card_image_of_injOn]
  · exact Finset.card_range len
  · intro k₁ hk₁ k₂ hk₂ h
    have h' : ((k₁ : ℕ) : ZMod L) = ((k₂ : ℕ) : ZMod L) := add_left_cancel h
    have hk₁' : k₁ < L := (Finset.mem_range.mp hk₁).trans_le hlen
    have hk₂' : k₂ < L := (Finset.mem_range.mp hk₂).trans_le hlen
    simpa [ZMod.val_natCast_of_lt hk₁', ZMod.val_natCast_of_lt hk₂'] using
      congrArg ZMod.val h'

lemma torusIco_shift {L : ℕ} [NeZero L] (a t : ZMod L) (len : ℕ) :
    (torusIco a len).image (· + t) = torusIco (a + t) len := by
  ext x
  simp only [Finset.mem_image, mem_torusIco]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : y + t - (a + t) = y - a := by abel
    simpa [this] using hy
  · intro hx
    refine ⟨x - t, ?_, by abel⟩
    have : x - t - a = x - (a + t) := by abel
    simpa [this] using hx

/-- Cyclic gap from `p` to the strictly next element of a nonempty `S : Finset (ZMod L)`,
taking value `L` when `S = {p}`. -/
def planeGap {L : ℕ} [NeZero L] (S : Finset (ZMod L)) (hS : S.Nonempty) (p : ZMod L) : ℕ :=
  (S.image fun q => if q = p then L else (q - p).val).min' (hS.image _)

/-- The cyclic interval `[p, next(p))` determined by `p ∈ S`. -/
def planeInterval {L : ℕ} [NeZero L] (S : Finset (ZMod L)) (hS : S.Nonempty) (p : ZMod L) :
    Finset (ZMod L) :=
  torusIco p (planeGap S hS p)

lemma planeGap_le_L {L : ℕ} [NeZero L] (S : Finset (ZMod L)) (hS : S.Nonempty) (p : ZMod L) :
    planeGap S hS p ≤ L := by
  let img := S.image fun q => if q = p then L else (q - p).val
  obtain ⟨q, _, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem img (hS.image _))
  change (if q = p then L else (q - p).val) = planeGap S hS p at hmin
  rw [← hmin]
  split_ifs
  · exact le_rfl
  · exact (ZMod.val_lt _).le

lemma planeGap_pos {L : ℕ} [NeZero L] (S : Finset (ZMod L)) (hS : S.Nonempty) (p : ZMod L) :
    0 < planeGap S hS p := by
  let img := S.image fun q => if q = p then L else (q - p).val
  obtain ⟨q, _, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem img (hS.image _))
  change (if q = p then L else (q - p).val) = planeGap S hS p at hmin
  rw [← hmin]
  split_ifs with hqp
  · exact NeZero.pos L
  · exact ZMod.val_pos.mpr (sub_ne_zero.mpr hqp)

lemma planeGap_le_sub {L : ℕ} [NeZero L] {S : Finset (ZMod L)} (hS : S.Nonempty)
    {p q : ZMod L} (hq : q ∈ S) (hne : q ≠ p) :
    planeGap S hS p ≤ (q - p).val := by
  let img := S.image fun r => if r = p then L else (r - p).val
  have hmem : (q - p).val ∈ img :=
    Finset.mem_image.mpr ⟨q, hq, by simp [hne]⟩
  exact Finset.min'_le img ((q - p).val) hmem

lemma add_planeGap_mem {L : ℕ} [NeZero L] {S : Finset (ZMod L)} (hS : S.Nonempty)
    {p : ZMod L} (hp : p ∈ S) :
    p + (planeGap S hS p : ZMod L) ∈ S := by
  let img := S.image fun q => if q = p then L else (q - p).val
  obtain ⟨q, hq, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem img (hS.image _))
  change (if q = p then L else (q - p).val) = planeGap S hS p at hmin
  rw [← hmin]
  split_ifs with hqp
  · simpa [CharP.cast_eq_zero] using hp
  · simpa using hq

lemma planeInterval_pairwiseDisjoint {L : ℕ} [NeZero L] (S : Finset (ZMod L)) (hS : S.Nonempty) :
    Set.PairwiseDisjoint (S : Set (ZMod L)) (planeInterval S hS) := by
  intro p₁ hp₁ p₂ hp₂ hne
  change Disjoint (planeInterval S hS p₁) (planeInterval S hS p₂)
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [planeInterval, mem_torusIco] at hx₁ hx₂
  by_cases hle : (x - p₂).val ≤ (x - p₁).val
  · have hsub : (p₂ - p₁).val = (x - p₁).val - (x - p₂).val := by
      have heq : p₂ - p₁ = (x - p₁) - (x - p₂) := by abel
      rw [heq, ZMod.val_sub hle]
    have hgap := planeGap_le_sub hS hp₂ hne.symm
    omega
  · have hlt : (x - p₁).val < (x - p₂).val := Nat.lt_of_not_le hle
    have hsub : (p₁ - p₂).val = (x - p₂).val - (x - p₁).val := by
      have heq : p₁ - p₂ = (x - p₂) - (x - p₁) := by abel
      rw [heq, ZMod.val_sub hlt.le]
    have hgap := planeGap_le_sub hS hp₁ hne
    omega

lemma biUnion_planeInterval {L : ℕ} [NeZero L] (S : Finset (ZMod L)) (hS : S.Nonempty) :
    S.biUnion (planeInterval S hS) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  let B := S.image fun p => (x - p).val
  have hB : B.Nonempty := hS.image _
  obtain ⟨p, hp, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem B hB)
  refine ⟨p, hp, ?_⟩
  rw [planeInterval, mem_torusIco, hmin]
  by_contra! hge
  have hltL : B.min' hB < L := by rw [← hmin]; exact ZMod.val_lt _
  let img := S.image fun q => if q = p then L else (q - p).val
  obtain ⟨q, hq, hgap⟩ := Finset.mem_image.mp (Finset.min'_mem img (hS.image _))
  change (if q = p then L else (q - p).val) = planeGap S hS p at hgap
  by_cases hqp : q = p
  · simp [hqp] at hgap
    omega
  · simp [hqp] at hgap
    have hqp_le : (q - p).val ≤ (x - p).val := by omega
    have hxq : (x - q).val = (x - p).val - (q - p).val := zmod_val_sub_rel hqp_le
    have hpos : 0 < (q - p).val := ZMod.val_pos.mpr (sub_ne_zero.mpr hqp)
    have hq_mem : (x - q).val ∈ B := Finset.mem_image_of_mem _ hq
    have hmin_le : B.min' hB ≤ (x - q).val := Finset.min'_le B ((x - q).val) hq_mem
    omega

lemma sum_planeGap {L : ℕ} [NeZero L] (S : Finset (ZMod L)) (hS : S.Nonempty) :
    ∑ p ∈ S, planeGap S hS p = L := by
  have hcard : (S.biUnion (planeInterval S hS)).card = Fintype.card (ZMod L) := by
    rw [biUnion_planeInterval S hS, Finset.card_univ]
  rw [Finset.card_biUnion (planeInterval_pairwiseDisjoint S hS), ZMod.card] at hcard
  have hterm : ∑ p ∈ S, planeGap S hS p = ∑ p ∈ S, (planeInterval S hS p).card :=
    Finset.sum_congr rfl fun p _ => (card_torusIco p (planeGap_le_L S hS p)).symm
  exact hterm.trans hcard

lemma planeGap_shift {L : ℕ} [NeZero L] (S : Finset (ZMod L)) (hS : S.Nonempty)
    (t p : ZMod L) :
    planeGap (S.image (· + t)) (hS.image _) (p + t) = planeGap S hS p := by
  unfold planeGap
  congr 1
  ext n
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨q', ⟨q, hq, rfl⟩, rfl⟩
    refine ⟨q, hq, ?_⟩
    have heq : (q + t = p + t) ↔ (q = p) := add_left_inj t
    have hsub : q + t - (p + t) = q - p := by abel
    simp [heq, hsub]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q + t, ⟨q, hq, rfl⟩, ?_⟩
    have heq : (q + t = p + t) ↔ (q = p) := add_left_inj t
    have hsub : q + t - (p + t) = q - p := by abel
    simp [heq, hsub]

/-- If `x` and `x + 1` lie in different intervals of `S`, then `x + 1 ∈ S`. -/
lemma mem_planes_of_step {L : ℕ} [NeZero L] {S : Finset (ZMod L)} (hS : S.Nonempty)
    {p₁ p₂ x : ZMod L} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hne : p₁ ≠ p₂)
    (hx₁ : x ∈ planeInterval S hS p₁) (hx₂ : x + 1 ∈ planeInterval S hS p₂) :
    x + 1 ∈ S := by
  have hdisj : Disjoint (planeInterval S hS p₁) (planeInterval S hS p₂) :=
    planeInterval_pairwiseDisjoint S hS hp₁ hp₂ hne
  rw [planeInterval, mem_torusIco] at hx₁
  have hltL : planeGap S hS p₁ < L := by
    by_contra! hge
    exact Finset.disjoint_left.mp hdisj
      (by rw [planeInterval, torusIco_univ p₁ hge]; exact Finset.mem_univ _) hx₂
  by_cases hlast : (x - p₁).val + 1 = planeGap S hS p₁
  · have hval : ((planeGap S hS p₁ : ℕ) : ZMod L) = (x - p₁) + 1 := by
      rw [← hlast, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    have hx1 : x + 1 = p₁ + (planeGap S hS p₁ : ZMod L) := by
      rw [hval]; abel
    rw [hx1]
    exact add_planeGap_mem hS hp₁
  · have hlt : (x - p₁).val + 1 < planeGap S hS p₁ := by omega
    have h1lt : 1 < L := by omega
    have _ : Fact (1 < L) := ⟨h1lt⟩
    have hadd : (x + 1 - p₁).val = (x - p₁).val + 1 := by
      have : x + 1 - p₁ = (x - p₁) + 1 := by abel
      rw [this, ZMod.val_add_of_lt]
      · simp [ZMod.val_one]
      · rw [ZMod.val_one]; omega
    have hin : x + 1 ∈ planeInterval S hS p₁ := by
      rw [planeInterval, mem_torusIco, hadd]
      exact hlt
    exact (Finset.disjoint_left.mp hdisj hin hx₂).elim

/-- Any cyclic arc of length `W ≤ 4 * h` contains at most `4` elements of a plane set
whose cyclic gaps are all at least `h > 0`. -/
lemma card_inter_torusIco_le_four {L : ℕ} [NeZero L] {S : Finset (ZMod L)} (hS : S.Nonempty)
    {h W : ℕ} (hh : 0 < h) (hgap : ∀ p ∈ S, h ≤ planeGap S hS p) (hW : W ≤ 4 * h)
    (a : ZMod L) :
    (S ∩ torusIco a W).card ≤ 4 := by
  by_cases hL : 4 * h ≤ L
  · let A := S ∩ torusIco a W
    let f : ZMod L → ℕ := fun p => (p - a).val
    have hinj : Set.InjOn f (A : Set (ZMod L)) := by
      intro p₁ _ p₂ _ heq
      exact sub_left_injective (ZMod.val_injective L heq)
    have hstep : ∀ p₁ ∈ A, ∀ p₂ ∈ A, f p₁ < f p₂ → f p₁ + h ≤ f p₂ := by
      intro p₁ hp₁ p₂ hp₂ hlt
      have hne : p₂ ≠ p₁ := fun he => by subst he; exact hlt.false
      have hsub : (p₂ - p₁).val = f p₂ - f p₁ := zmod_val_sub_rel hlt.le
      have hg : h ≤ (p₂ - p₁).val :=
        (hgap p₁ (Finset.mem_inter.mp hp₁).1).trans
          (planeGap_le_sub hS (Finset.mem_inter.mp hp₂).1 hne)
      omega
    have hub : ∀ p ∈ A, f p < 4 * h := fun p hp =>
      (mem_torusIco.mp (Finset.mem_inter.mp hp).2).trans_le hW
    have hbucket : Set.InjOn (fun p => f p / h) (A : Set (ZMod L)) := by
      intro p₁ hp₁ p₂ hp₂ hdiv
      dsimp only at hdiv
      rcases lt_trichotomy (f p₁) (f p₂) with hlt | heq | hgt
      · have hs := hstep p₁ hp₁ p₂ hp₂ hlt
        have hlt_div : f p₁ / h < f p₂ / h := by
          calc
            f p₁ / h < (f p₁ + h) / h := by rw [Nat.add_div_right _ hh]; omega
            _ ≤ f p₂ / h := Nat.div_le_div_right hs
        omega
      · exact hinj hp₁ hp₂ heq
      · have hs := hstep p₂ hp₂ p₁ hp₁ hgt
        have hlt_div : f p₂ / h < f p₁ / h := by
          calc
            f p₂ / h < (f p₂ + h) / h := by rw [Nat.add_div_right _ hh]; omega
            _ ≤ f p₁ / h := Nat.div_le_div_right hs
        omega
    have himg : A.image (fun p => f p / h) ⊆ Finset.range 4 := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_range]
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hub p hp)
    calc
      A.card = (A.image (fun p => f p / h)).card := (Finset.card_image_of_injOn hbucket).symm
      _ ≤ (Finset.range 4).card := Finset.card_le_card himg
      _ = 4 := Finset.card_range 4
  · have htot : S.card * h ≤ L := by
      calc
        S.card * h = ∑ _p ∈ S, h := by simp
        _ ≤ ∑ p ∈ S, planeGap S hS p := Finset.sum_le_sum fun p hp => hgap p hp
        _ = L := sum_planeGap S hS
    have hcard : S.card ≤ 3 := by nlinarith
    exact (Finset.card_le_card Finset.inter_subset_left).trans (hcard.trans (by omega))

end WeakExchange.Geometry
