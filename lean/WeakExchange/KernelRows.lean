-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.WeightedTail
import Mathlib

/-! # Discrete row bounds for the rescaled low-energy kernels -/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails
open HubbardCoexistence HubbardFerro

variable {d : Dim} {R C : ℝ} {x : Lattice d}
  {S : Finset (Lattice d)} {j : ℕ}

lemma layer_card (hR : 1 ≤ R) (hj : ∀ y ∈ S, layer R {x} y = j) :
    (S.card : ℝ) ≤ (3 * R * (1 + (j:ℝ))) ^ d.toNat := by
  let m := ⌊R * (1 + (j:ℝ))⌋₊
  let B := Fintype.piFinset fun _ : Fin d.toNat => Finset.Icc (-(m : ℤ)) (m : ℤ)
  have hB : B.card = (2 * m + 1) ^ d.toNat := by
    unfold B
    rw [Fintype.card_piFinset_const, Int.card_Icc]
    have : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
    rw [this]
  have hmem : ∀ y ∈ S, y - x ∈ B := by
    intro y hy
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc, Pi.sub_apply]
    have hR0 : 0 < R := by linarith
    have ht := Nat.lt_floor_add_one ((latSetDist y {x} : ℝ) / R)
    change _ < (layer R {x} y : ℝ) + 1 at ht
    rw [hj _ hy, div_lt_iff₀ hR0] at ht
    have hb : latSetDist y {x} ≤ m :=
      Nat.le_floor (by linarith)
    have hle : (y i - x i).natAbs ≤ m := by
      simp only [latSetDist, Finset.singleton_nonempty, ↓reduceDIte, Finset.inf'_singleton] at hb
      exact (Finset.le_sup (f := fun k => (y k - x k).natAbs) (Finset.mem_univ i)).trans hb
    omega
  have hcard : S.card ≤ B.card :=
    Finset.card_le_card_of_injOn (fun y => y-x) hmem
      (fun _ _ _ _ he => sub_left_inj.mp he)
  rw [hB] at hcard
  have h := Nat.cast_le (α := ℝ) |>.mpr hcard
  push_cast at h
  refine h.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  have hm : (m:ℝ) ≤ R * (1 + (j:ℝ)) := Nat.floor_le (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {T : LatticeL2 d →L[ℂ] VectorLatticeL2 d E}

def KernelDecay (R C : ℝ) (T : LatticeL2 d →L[ℂ] VectorLatticeL2 d E) : Prop :=
  ∀ x y : Lattice d, ‖rescaledKernel R T x y‖ ≤
    C * (1 + rescaledDist R x y) ^ (-((2*d.toNat+2 : ℕ) : ℝ))

lemma KernelDecay.layer_point (ht : KernelDecay R C T) (hR : 0 < R) (_hC : 0 ≤ C)
    {y : Lattice d} (hy : layer R {x} y = j) :
    ‖operatorKernel T x y‖ ^ 2 ≤
      (C / R ^ d.toNat) ^ 2 / (1+(j:ℝ)) ^ (d.toNat+2) := by
  have hdist := layer_le hR y (Finset.mem_singleton_self x)
  rw [hy] at hdist
  have hd : 0 ≤ rescaledDist R x y := (Nat.cast_nonneg _).trans hdist
  have ht' := ht x y
  rw [norm_rescaledKernel hR.le, Real.rpow_neg (by positivity), Real.rpow_natCast,
    ← div_eq_mul_inv, mul_comm, ← le_div_iff₀ (by positivity)] at ht'
  refine (pow_le_pow_left₀ (norm_nonneg _) ht' 2).trans ?_
  rw [div_right_comm, div_pow, ← pow_mul]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    ((pow_le_pow_left₀ (by positivity) (add_le_add_right hdist 1) _).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + rescaledDist R x y) (by omega)))

lemma KernelDecay.layer_sum (ht : KernelDecay R C T) (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hj : ∀ y ∈ S, layer R {x} y = j) :
    ∑ y ∈ S, ‖operatorKernel T x y‖ ^ 2 ≤
      (3 ^ d.toNat * C ^ 2 / R ^ d.toNat) * (1+(j:ℝ))⁻¹ ^ 2 := by
  have hR0 : 0 < R := by linarith
  refine (Finset.sum_le_sum fun y hy => ht.layer_point hR0 hC (hj y hy)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (layer_card hR hj) (by positivity)).trans_eq ?_
  rw [mul_pow, mul_pow, pow_add]
  field_simp

theorem KernelDecay.row (ht : KernelDecay R C T) (hR : 1 ≤ R) (hC : 0 ≤ C)
    (x : Lattice d) (Ω : Finset (Lattice d)) :
    ∑ y : ↥Ω, ‖operatorKernel T x y.val‖ ^ 2 ≤
      2 * 3 ^ d.toNat * C ^ 2 / R ^ d.toNat := by
  have hR0 : 0 < R := by linarith
  let J := Ω.image (layer R {x})
  have hj : ∀ y ∈ Ω, layer R {x} y ∈ J := fun y hy => Finset.mem_image_of_mem _ hy
  rw [Finset.sum_coe_sort Ω (fun y => ‖operatorKernel T x y‖ ^ 2)]
  rw [← Finset.sum_fiberwise_of_maps_to hj]
  have h := mul_le_mul_of_nonneg_left (layer_sum_le J)
    (show 0 ≤ 3 ^ d.toNat * C ^ 2 / R ^ d.toNat by positivity)
  refine le_trans ?_ (h.trans_eq (by ring))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ =>
    ht.layer_sum hR hC (fun _ hy => (Finset.mem_filter.mp hy).2)

end WeakExchange.Tails
