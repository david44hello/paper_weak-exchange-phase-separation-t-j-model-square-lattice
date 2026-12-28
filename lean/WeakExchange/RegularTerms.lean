-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FarStrip
import Mathlib

/-! # Bulk cancellation with an explicitly charged missing strip -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState
open HubbardTexture (sq2)
open scoped BigOperators

variable {L q : ℕ} [NeZero L] {R w ζ : ℝ} {I N : Region .d3 L}

open scoped Classical

omit [NeZero L] in
lemma partition_volume {Y Z U : Region .d3 L} {φ ψ : Sites .d3 L → ℝ}
    (hs : Y ⊆ Z) (hr : ∀ x, ψ x ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ x ∈ Y, φ x ^ 2 + ψ x ^ 2 = 1) :
    (∑ x ∈ Z ∩ U, (1-ψ x^2)) ≤ (∑ x ∈ Y, φ x^2) + ((Z \ Y).card:ℝ) := by
  have hn (x) : 0 ≤ 1-ψ x^2 :=
    sub_nonneg.mpr (pow_le_one₀ (hr x).1 (hr x).2)
  calc
    _ ≤ ∑ x ∈ Z, (1-ψ x^2) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun x _ _ => hn x)
    _ = (∑ x ∈ Y, (1-ψ x^2)) + ∑ x ∈ Z \ Y, (1-ψ x^2) := by
      rw [add_comm,Finset.sum_sdiff hs]
    _ ≤ _ := by
      refine add_le_add (Finset.sum_le_sum fun x hx => by linarith only [he x hx]) ?_
      simpa using (Finset.sum_le_sum (s := Z \ Y) (fun x _ =>
        sub_le_self (1:ℝ) (sq_nonneg (ψ x))))

lemma gradient_cap {Y : Region .d3 L} (φ : Sites .d3 L → ℝ) {D : ℝ} (hR : 0 < R)
    (h : ∀ x ∈ Y, ∀ a : Fin Dim.d3.toNat, |R*(φ (x + Pi.single a 1) - φ x)| ≤ D) :
    targetBulkEnergy .d3 R φ Y ≤
      (-exchangeDensity 3 * (∑ x ∈ Y, φ x^2) +
        rhoStarConst .d3 * (Y.card:ℝ) * (3*D^2)) / R^3 := by
  have hr := Sec1.rhoStarConst_pos .d3
  unfold targetBulkEnergy
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hR.le 3)
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ _ ∈ Y, rhoStarConst .d3 * (3*D^2) := by
      refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ hr.le
      have hi (a : Fin Dim.d3.toNat) (_ : a ∈ Finset.univ) :
          (R*(φ (x + Pi.single a 1) - φ x))^2 ≤ D^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h x hx a) 2
      have ht := Finset.sum_le_sum hi
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at ht
      rw [show (Dim.d3.toNat : ℝ) = 3 by norm_num [Dim.toNat]] at ht
      exact ht
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

omit [NeZero L] in
lemma all_edges_cap (u : Spinor) (n : Sites .d3 L → Fin 3 → ℝ) (Y : Region .d3 L)
    {C : ℝ} (h : ∀ x ∈ Y, ∀ a : Fin Dim.d3.toNat,
      sideBond R w u I N n x (x + Pi.single a 1) ≤ C) :
    edgeSum R w I N u n Y ≤ 3*(Y.card:ℝ)*C := by
  unfold edgeSum
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ ∈ Y, 3*C := by
      refine Finset.sum_le_sum fun x hx => ?_
      have ht := Finset.sum_le_sum (s := Finset.univ) (fun a _ => h x hx a)
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at ht
      rw [show (Dim.d3.toNat : ℝ) = 3 by norm_num [Dim.toNat]] at ht
      exact ht
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

lemma box_mass (K : Cells .d3 L R w) {Y : Region .d3 L} {z : Sites .d3 L}
    (hr : 0 < R) (hy : Y ⊆ K.box z) : (Y.card:ℝ) / R^3 ≤ w^3 := by
  have h := K.vol_box_le hr z
  have hw : 0 ≤ w := by
    have ht := (Nat.cast_nonneg (α := ℝ) K.k).trans K.size.2
    exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ w*R) hr
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hy))
    (by positivity)) ?_
  exact h.trans (pow_le_pow_left₀ (by positivity) (by linarith : w/4 ≤ w) 3)

end WeakExchange.TruncatedPair
