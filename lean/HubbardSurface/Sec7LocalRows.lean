-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Sec7Plateau

/-!
# Counting the local row errors

Each row appears once for each offset in the window. The missing trace
is counted only at plateau centers, which are disjoint between boxes.
-/

@[expose] public section
noncomputable section

namespace HubbardSurface.Sec7

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface.Sec1
open HubbardTexture (TorMom)
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ComplexConjugate ENNReal


lemma sum_window_rows {J : Type*} [Fintype J] (d : Dim) (L : ℕ) [NeZero L]
    (R B : ℝ) (p : J → Site d.toNat L) (g : J → ℝ) :
    (∑ x : Site d.toNat L, ∑ z : J, if p z ∈ typicalWindowBox d L R B x then g z else 0) =
      ((typicalWindowBox d L R B 0).card : ℝ) * ∑ z, g z := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have he := typicalWindowBox_mass_transport d L R B {p z} (fun _ => g z)
  have hpt (x) : (∑ _y ∈ ({p z} : Finset _) ∩ typicalWindowBox d L R B x, g z) =
      if p z ∈ typicalWindowBox d L R B x then g z else 0 := by
    by_cases h : p z ∈ typicalWindowBox d L R B x
    · simp [h]
    · simp [h]
  simpa only [hpt, Finset.sum_singleton] using he

lemma impurity_diagonal {n : ℕ} {Ω : Finset (Fin n → ℤ)}
    {χ : (Fin n → ℤ) → Fin 2 → ℂ} {Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ}
    (hχ : ∀ x ∈ Ω, ∑ a, ‖χ x a‖ ^ 2 = 1) (hΓ : IsAdmissibleGamma Ω χ Γ)
    (p : ↥Ω × Fin 2) : 0 ≤ ((Γ - Γ * Γ) p p).re := by
  obtain ⟨_, _, h1⟩ := projMat_herm_and_idem Ω χ hχ
  have hΓ1 : (1 - Γ).PosSemidef := by
    rw [show 1 - Γ = (1 - projMat Ω χ) + (projMat Ω χ - Γ) by abel]
    exact h1.add hΓ.2
  have hid : Γ - Γ * Γ = Γᴴ * (1 - Γ) * Γ + (1 - Γ)ᴴ * Γ * (1 - Γ) := by
    rw [hΓ.1.isHermitian.eq, hΓ1.isHermitian.eq]
    simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.mul_assoc]
    abel
  have hp : (Γ - Γ * Γ).PosSemidef := by
    rw [hid]
    exact (hΓ1.conjTranspose_mul_mul_same Γ).add (hΓ.1.conjTranspose_mul_mul_same (1 - Γ))
  exact (Complex.nonneg_iff.mp (hp.diag_nonneg (i := p))).1

namespace Retained

variable {d : Dim} {L : ℕ} [NeZero L] {R : ℝ} {h : ℕ} (A : Retained d L R h)


def rowImp (k : A.BoxIndex) (z : ↥(A.Ω k.1.1 k.2)) :=
  let Γ : Matrix (↥(A.Ω k.1.1 k.2) × Fin 2) (↥(A.Ω k.1.1 k.2) × Fin 2) ℂ :=
    A.Γ k.1.1 k.1.2 k.2
  ∑ a : Fin 2, ((Γ - Γ * Γ) (z, a) (z, a)).re

def rowHS (k : A.BoxIndex) (z : ↥(A.Ω k.1.1 k.2)) :=
  let Ω := A.Ω k.1.1 k.2
  let Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ := A.Γ k.1.1 k.1.2 k.2
  let F := fermiMat d A.n₀ A.s₀ (kappaConst d * R ^ (-2 : ℤ)) Ω
  ∑ a : Fin 2, ∑ q : ↥Ω × Fin 2, ‖(Γ - F * projMat Ω (A.χ k.1 k.2)) (z, a) q‖ ^ 2

def localRows (B : ℝ) (g : ∀ k : A.BoxIndex, ↥(A.Ω k.1.1 k.2) → ℝ)
    (k : A.BoxIndex) (x : Site d.toNat L) :=
  ∑ z : ↥(A.Ω k.1.1 k.2),
    if (fun j => A.center k.1.1 k.2 j + (z.1 j : ZMod L)) ∈ typicalWindowBox d L R B x
    then g k z else 0

def outTrace (B : ℝ) (k : A.BoxIndex) (x : Site d.toNat L) :=
  ∑ y ∈ typicalWindowBox d L R B x \ A.Ωs k.1.1, A.occ k.1 y

lemma rowImp_nonneg (k : A.BoxIndex) (z : ↥(A.Ω k.1.1 k.2)) : 0 ≤ A.rowImp k z :=
  Finset.sum_nonneg fun a _ =>
    impurity_diagonal (A.unit k.1 k.2) (A.admissible k.1 k.2) (z, a)

lemma rowHS_nonneg (k : A.BoxIndex) (z : ↥(A.Ω k.1.1 k.2)) : 0 ≤ A.rowHS k z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma rowImp_sum (k : A.BoxIndex) : ∑ z, A.rowImp k z ≤ 3 * A.error k := by
  have he : ∑ z, A.rowImp k z = impurityTrace (A.Γ k.1.1 k.1.2 k.2) := by
    rw [impurityTrace, Matrix.trace, Fintype.sum_prod_type, Complex.re_sum]
    simp only [Complex.re_sum]
    rfl
  rw [he]
  exact (A.control _ _ _ (A.unit k.1 k.2) (A.admissible k.1 k.2)).2.2.2.2.2.1

lemma rowHS_sum (k : A.BoxIndex) : ∑ z, A.rowHS k z ≤ A.error k := by
  have h := matHSSq_gamma_sub_fermiMat_le_hsDistSq d A.n₀ A.s₀ (kappaConst d * R ^ (-2 : ℤ))
    _ _ (A.unit k.1 k.2) _ (A.admissible k.1 k.2)
  rw [HubbardFerro.Holes.matHSSq, Fintype.sum_prod_type] at h
  exact h.trans (A.control _ _ _ (A.unit k.1 k.2) (A.admissible k.1 k.2)).2.1

lemma localRows_nonneg (B : ℝ) {g : ∀ k : A.BoxIndex, ↥(A.Ω k.1.1 k.2) → ℝ}
    (hg : ∀ k z, 0 ≤ g k z) (k : A.BoxIndex) (x : Site d.toNat L) : 0 ≤ A.localRows B g k x :=
  Finset.sum_nonneg fun z _ => ite_nonneg (hg k z) le_rfl

lemma outTrace_nonneg (B : ℝ) (k : A.BoxIndex) (x : Site d.toNat L) : 0 ≤ A.outTrace B k x :=
  Finset.sum_nonneg fun _ _ => A.occ_nonneg _ _

lemma localRows_bound (B : ℝ) {g : ∀ k : A.BoxIndex, ↥(A.Ω k.1.1 k.2) → ℝ}
    (hg : ∀ k z, 0 ≤ g k z) {C : ℝ} (hs : ∀ k, ∑ z, g k z ≤ C * A.error k) :
    A.centerAvg (A.localRows B g) ≤ (R ^ d.toNat)⁻¹ * ((typicalWindowBox d L R B 0).card : ℝ) *
        (C * A.avg A.error) := by
  rw [mul_assoc, centerAvg]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg A.Rpos.le _))
  unfold avg
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_left_comm C, mul_left_comm _ (A.wBox k)]
  refine mul_le_mul_of_nonneg_left ?_ (A.wBox_nonneg k)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun x _ _ => A.localRows_nonneg B hg k x)).trans ?_
  unfold localRows
  rw [sum_window_rows d L R B (fun z : ↥(A.Ω k.1.1 k.2) =>
    fun j => A.center k.1.1 k.2 j + (z.1 j : ZMod L)) (g k)]
  exact mul_le_mul_of_nonneg_left (hs k) (Nat.cast_nonneg _)

lemma outTrace_bound (B : ℝ) :
    A.centerAvg (A.outTrace B) ≤
      (R ^ d.toNat)⁻¹ * ((typicalWindowBox d L R B 0).card : ℝ) * A.ε := by
  let b : ℝ := (typicalWindowBox d L R B 0).card
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hlocal (a : A.Label) :
      ∑ i, ∑ x ∈ A.plateau a.1 i, A.outTrace B ⟨a, i⟩ x ≤ b * A.lost a := by
    let g (x : Site d.toNat L) := ∑ y ∈ (A.Ωs a.1)ᶜ ∩ typicalWindowBox d L R B x, A.occ a y
    have hg (i : Fin (A.nW a.1)) (x : Site d.toNat L) : A.outTrace B ⟨a, i⟩ x = g x := by
      unfold outTrace g
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl, and_comm]
    simp_rw [hg]
    rw [← Finset.sum_biUnion (A.plateau_unique a.1)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => Finset.sum_nonneg fun y _ => A.occ_nonneg a y)).trans
        (le_of_eq (typicalWindowBox_mass_transport d L R B (A.Ωs a.1)ᶜ (A.occ a)))
  rw [centerAvg, A.avg_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg A.Rpos.le _))
  rw [div_le_iff₀ A.hpos]
  calc
    _ ≤ ∑ a, A.weight a * (b * A.lost a) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hlocal a) (A.weight_nonneg a)
    _ = b * ∑ a, A.weight a * A.lost a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left A.lost_le hb

def localDefect (B : ℝ) (k : A.BoxIndex) (x : Site d.toNat L) :=
  A.outTrace B k x + A.localRows B A.rowImp k x + A.localRows B A.rowHS k x

lemma defect_nonneg (B : ℝ) (k : A.BoxIndex) (x : Site d.toNat L) :
    0 ≤ A.localDefect B k x :=
  add_nonneg (add_nonneg (A.outTrace_nonneg B k x)
    (A.localRows_nonneg B A.rowImp_nonneg k x)) (A.localRows_nonneg B A.rowHS_nonneg k x)

lemma defect_bound (B : ℝ) :
    A.centerAvg (A.localDefect B) ≤
      (R ^ d.toNat)⁻¹ * ((typicalWindowBox d L R B 0).card : ℝ) * (A.ε + 4 * A.avg A.error) := by
  unfold localDefect
  rw [A.centerAvg_add, A.centerAvg_add]
  have himp := A.localRows_bound B A.rowImp_nonneg A.rowImp_sum
  have hhs := A.localRows_bound B A.rowHS_nonneg (C := 1) (fun k => by
    rw [one_mul]; exact A.rowHS_sum k)
  linarith only [himp, hhs, A.outTrace_bound B]

end Retained
namespace RegularSequence
variable {d : Dim} {L : ℕ → ℕ} [∀ n, NeZero (L n)] {R : ℕ → ℝ} {h : ℕ → ℕ}
  {A : ∀ n, Retained d (L n) (R n) (h n)}

variable {ℓ : ℝ} (H : RegularSequence d ℓ A)

include H in
lemma defect (hℓ : 0 < ℓ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n) atTop atTop) :
    Tendsto (fun n => (A n).centerAvg ((A n).localDefect (ℓ + 2))) atTop (𝓝 0) := by
  have hc := typicalWindow_scaled_card_tendsto d (show 0 < ℓ + 2 by positivity)
    L R (fun n => (A n).Rpos) hR hLR
  have he := hc.mul (H.small.add (H.errors.const_mul 4))
  rw [mul_zero, add_zero, mul_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun n => (A n).centerAvg_nonneg fun k x _ => (A n).defect_nonneg _ k x)
    fun n => (A n).defect_bound _

end RegularSequence

end HubbardSurface.Sec7
