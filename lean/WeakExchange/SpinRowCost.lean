-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PolarizedRows
import Mathlib

/-! # Uniform outside loss in the constant-spin comparison -/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails
open HubbardCoexistence HubbardFerro HubbardFerro.Holes MeasureTheory Filter
open scoped Matrix Topology

variable {d : Dim} {R C : ℝ} {N : ℕ} {T : LatticeL2 d →L[ℂ] LatticeL2 d}
  {A B W : Finset (Lattice d)} {x : Lattice d}

lemma far_layer_sum (J : Finset ℕ) (h : ∀ i ∈ J, N ≤ i) :
    ∑ j ∈ J, (1 + (j:ℝ))⁻¹ ^ 2 ≤ 2 * (1 + (N:ℝ))⁻¹ := by
  let m := N + J.sup id + 1
  have hnm : N ≤ m := by unfold m; omega
  let f := fun i : ℕ => -(1 + (i:ℝ))⁻¹
  have hstep (j : ℕ) : (1 + (j:ℝ))⁻¹ ^ 2 ≤ 2 * (f (j+1) - f j) := by
    unfold f
    push_cast
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hsub : J ⊆ Finset.Ico N m := by
    intro i hi
    have hs : i ≤ J.sup id := Finset.le_sup (f := id) hi
    exact Finset.mem_Ico.mpr ⟨h _ hi,by unfold m; omega⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans ?_
  refine (Finset.sum_le_sum (fun j _ => hstep j)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_Ico_sub f hnm]
  unfold f
  linarith [show 0 ≤ (1 + (m:ℝ))⁻¹ by positivity]

lemma KernelDecay.far (ht : KernelDecay R C T) (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hw : ∀ y ∈ W, N ≤ layer R {x} y) :
    ∑ y ∈ W, ‖operatorKernel T x y‖ ^ 2 ≤
      3 ^ d.toNat * C ^ 2 / R ^ d.toNat * (2 * (1 + (N:ℝ))⁻¹) := by
  have hr : 0 < R := by linarith
  let J := W.image (layer R {x})
  have hj : ∀ y ∈ W, layer R {x} y ∈ J := fun y hy => Finset.mem_image_of_mem _ hy
  have hn : ∀ i ∈ J, N ≤ i := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
    exact hw _ hy
  rw [← Finset.sum_fiberwise_of_maps_to hj]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (far_layer_sum J hn) (by positivity))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ =>
    ht.layer_sum hR hC (fun _ hy => (Finset.mem_filter.mp hy).2)

lemma KernelDecay.near (ht : KernelDecay R C T) (hR : 0 < R) (hC : 0 ≤ C)
    (x y : Lattice d) :
    ‖operatorKernel T x y‖ ^ 2 ≤ (C / R ^ d.toNat)^2 := by
  refine (ht.layer_point hR hC (x := x) (y := y) rfl).trans ?_
  exact div_le_self (sq_nonneg _) (one_le_pow₀ (by simp))

/-- The collar is measured in rescaled units, uniformly for the whole row set. -/
def hasCollar (R : ℝ) (N : ℕ) (A B : Finset (Lattice d)) : Prop :=
  ∀ x ∈ A, ∀ y ∉ B, N ≤ layer R {x} y

def fieldLoss (d : Dim) (C V : ℝ) (N : ℕ) (E : ℝ) : ℝ :=
  V * C^2 * (E + 4 * 3 ^ d.toNat * (1 + (N:ℝ))⁻¹)

lemma seaFactor_bound (ht : KernelDecay R C T) (hR : 1 ≤ R) (hC : 0 ≤ C)
    (A W : Finset (Lattice d)) (f : Lattice d → Fin 2 → ℂ) (hf : ∀ y, ∑ a, ‖f y a‖^2 ≤ 1) :
    matHS (seaFactor A W T f) ≤
      Real.sqrt ((A.card:ℝ) / R^d.toNat * (2 * 3 ^ d.toNat * C^2)) := by
  rw [matHS,seaFactor_sq]
  apply Real.sqrt_le_sqrt
  have hs (x : Lattice d) : ∑ y ∈ W, ‖operatorKernel T x y‖^2 * (∑ a, ‖f y a‖^2) ≤
      2 * 3 ^ d.toNat * C^2 / R^d.toNat := by
    have he := ht.row hR hC x W
    rw [Finset.sum_coe_sort W (fun y => ‖operatorKernel T x y‖^2)] at he
    exact le_trans (Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (sq_nonneg _) (hf y)) he
  refine (Finset.sum_le_sum (fun x _ => hs x)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

lemma seaFactor_error (ht : KernelDecay R C T) (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hc : hasCollar R N A B) (W : Finset (Lattice d)) (f : Lattice d → Fin 2 → ℂ)
    (hf : ∀ y, ∑ a, ‖f y a‖^2 ≤ 2) :
    matHS (seaFactor A W T f) ≤ Real.sqrt (fieldLoss d C ((A.card:ℝ) / R^d.toNat) N
      ((∑ y ∈ B, ∑ a, ‖f y a‖^2) / R^d.toNat)) := by
  have hr : 0 < R := by linarith
  let H := (C / R^d.toNat)^2 * ∑ y ∈ B, ∑ a, ‖f y a‖^2
  let G := 3 ^ d.toNat * C^2 / R^d.toNat * (2 * (1+(N:ℝ))⁻¹)
  have hs (x : Lattice d) (hx : x ∈ A) :
      ∑ y ∈ W, ‖operatorKernel T x y‖^2 * (∑ a, ‖f y a‖^2) ≤ H + G*2 := by
    rw [← Finset.sum_inter_add_sum_sdiff W B]
    apply add_le_add
    · unfold H
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
        (ht.near hr hC x y) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun _ _ _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · have hfar : (∑ y ∈ W \ B, ‖operatorKernel T x y‖^2) ≤ G :=
        ht.far hR hC (fun y hy => hc _ hx _ (Finset.mem_sdiff.mp hy).2)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hfar (by norm_num : (0:ℝ) ≤ 2))
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hf y) (sq_nonneg _)
  rw [matHS,seaFactor_sq]
  apply Real.sqrt_le_sqrt
  refine (Finset.sum_le_sum hs).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  unfold H G fieldLoss
  ring

end WeakExchange.Tails
