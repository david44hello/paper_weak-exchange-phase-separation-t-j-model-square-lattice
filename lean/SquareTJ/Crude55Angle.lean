-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TextureSpin
public import SquareTJ.SurfaceHop
import all WeakExchange.TextureSpin
import Mathlib

/-!
# The mean angle of two cells from below (`SquareTJ.Crude55Angle`)

The angle between the directions of two disjoint cells has in the mean over the labels at least the
size which is given by the uncertainty of the two directions. In the proof of Lemma 5.4 this cancels
the uncertainty of the direction of one cell.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Crude55

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory WeakExchange
open scoped BigOperators Matrix ComplexConjugate

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `1 / (j + 1)` for the total spin `j` of a cell with `ν` flipped sites. -/
def eOf (A : Finset V) (ν : ℕ) : ℝ := 1 / (((A.card - 2 * ν : ℕ) : ℝ) / 2 + 1)

omit [Fintype V] [DecidableEq V] in
lemma eOf_pos (A : Finset V) (ν : ℕ) : 0 < eOf A ν := by unfold eOf; positivity

omit [Fintype V] [DecidableEq V] in
lemma eOf_le_one (A : Finset V) (ν : ℕ) : eOf A ν ≤ 1 := by
  unfold eOf
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg (A.card - 2 * ν) : (0 : ℝ) ≤ _)]

omit [Fintype V] [DecidableEq V] in
lemma eOf_mul (A : Finset V) (ν : ℕ) :
    eOf A ν * (((A.card - 2 * ν : ℕ) : ℝ) / 2) = 1 - eOf A ν := by
  unfold eOf
  field_simp
  ring

/-- The part of a vector in one sector of the total spin of `A`. -/
def secPart (A : Finset V) (ν : ℕ) (Ψ : Cfg V → ℂ) : Cfg V → ℂ :=
  spinProj A (A.card - 2 * ν) *ᵥ Ψ

/-- The mean uncertainty `∑ 1 / (j + 1)` of the direction of one cell. -/
def firstW (A : Finset V) (Ψ : Cfg V → ℂ) : ℝ :=
  ∑ ν ∈ Finset.range (A.card / 2 + 1), eOf A ν * sqn (secPart A ν Ψ)

/-- The mean product of the uncertainties of two cells. -/
def secondW (A A' : Finset V) (Ψ : Cfg V → ℂ) : ℝ :=
  ∑ ν ∈ Finset.range (A.card / 2 + 1), ∑ ν' ∈ Finset.range (A'.card / 2 + 1),
    eOf A ν * eOf A' ν' * sqn (secPart A ν (secPart A' ν' Ψ))

lemma sqn_secPart (A : Finset V) (ν : ℕ) (Ψ : Cfg V → ℂ) :
    sqn (secPart A ν Ψ) = quad (spinProj A (A.card - 2 * ν)) Ψ := by
  have h := (spinProj_facts A).1 (A.card - 2 * ν)
  unfold secPart
  rw [← quad_one_eq_sqn, ← quad_conj_selfAdjoint _ 1 h.1, mul_one, h.2.1]

/-- The sectors of the total spin resolve the identity. -/
lemma sum_sqn_secPart (A : Finset V) (Ψ : Cfg V → ℂ) :
    ∑ ν ∈ Finset.range (A.card / 2 + 1), sqn (secPart A ν Ψ) = sqn Ψ := by
  simp_rw [sqn_secPart]
  rw [← quad_finset_sum_op, (spinProj_facts A).2.2.2, quad_one_eq_sqn]

lemma secPart_comm {A A' : Finset V} (hd : Disjoint A A') (ν ν' : ℕ) (Ψ : Cfg V → ℂ) :
    secPart A ν (secPart A' ν' Ψ) = secPart A' ν' (secPart A ν Ψ) := by
  unfold secPart
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    (spinProj_commute_spinProj_of_disjoint hd _ _).eq]

lemma secPart_idem (A : Finset V) (ν : ℕ) (Ψ : Cfg V → ℂ) :
    secPart A ν (secPart A ν Ψ) = secPart A ν Ψ := by
  unfold secPart
  rw [Matrix.mulVec_mulVec, ((spinProj_facts A).1 _).2.1]

lemma sum_first_left {A A' : Finset V} (Ψ : Cfg V → ℂ) (hd : Disjoint A A') :
    ∑ ν ∈ Finset.range (A.card / 2 + 1), ∑ ν' ∈ Finset.range (A'.card / 2 + 1),
      eOf A ν * sqn (secPart A ν (secPart A' ν' Ψ)) = firstW A Ψ := by
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← Finset.mul_sum]
  simp_rw [secPart_comm hd]
  rw [sum_sqn_secPart]

lemma sum_first_right {A A' : Finset V} (Ψ : Cfg V → ℂ) :
    ∑ ν ∈ Finset.range (A.card / 2 + 1), ∑ ν' ∈ Finset.range (A'.card / 2 + 1),
      eOf A' ν' * sqn (secPart A ν (secPart A' ν' Ψ)) = firstW A' Ψ := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν' _ => ?_
  rw [← Finset.mul_sum, sum_sqn_secPart]

lemma spinA_commute_spinProj (A : Finset V) (k : ℕ) (a : Fin 3) :
    Commute (spinProj A k) (spinA A a) :=
  spinProj_commute A k (spinA A a) (totSq_commute A a)

/-- The average over the directions in one pair of sectors. -/
lemma sector_angle_ge {A A' : Finset V} (hd : Disjoint A A') {ν ν' : ℕ}
    (hν : 2 * ν ≤ A.card) (hν' : 2 * ν' ≤ A'.card) (Ψ : Cfg V → ℂ) :
    1 / 2 * (eOf A ν + eOf A' ν' - eOf A ν * eOf A' ν') *
        sqn (secPart A ν (secPart A' ν' Ψ)) ≤
      ∫ w : Dir × Dir,
        ((((A.card - 2 * ν : ℕ) : ℝ) + 1) * (((A'.card - 2 * ν' : ℕ) : ℝ) + 1)) *
          angle (dirVec w.1) (dirVec w.2) *
          quad (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') Ψ
        ∂(dirMeasure.prod dirMeasure) := by
  set k := A.card - 2 * ν with hk
  set k' := A'.card - 2 * ν' with hk'
  set Q : Op V := spinProj A k * spinProj A' k'
  set Φ : Cfg V → ℂ := secPart A ν (secPart A' ν' Ψ)
  set D : Op V := ∑ a : Fin 3, spinA A a * spinA A' a
  have hproj := sector_joint_proj hd k k'
  have hΦ : Q *ᵥ Ψ = Φ := by
    change (spinProj A k * spinProj A' k') *ᵥ Ψ = _
    rw [← Matrix.mulVec_mulVec]
    rfl
  have hint_eq : ∫ w : Dir × Dir,
      (((k : ℝ) + 1) * ((k' : ℝ) + 1)) * angle (dirVec w.1) (dirVec w.2) *
        quad (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') Ψ
      ∂(dirMeasure.prod dirMeasure) =
      quad (((((k : ℝ) + 1) * ((k' : ℝ) + 1) : ℝ) : ℂ) •
        avTwoDir A A' ν ν' (fun p => (angle p.1 p.2 : ℂ))) Ψ := by
    have hassoc : (fun w : Dir × Dir =>
        (((k : ℝ) + 1) * ((k' : ℝ) + 1)) * angle (dirVec w.1) (dirVec w.2) *
          quad (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') Ψ) =
        fun w => (((k : ℝ) + 1) * ((k' : ℝ) + 1)) *
          (angle (dirVec w.1) (dirVec w.2) *
            quad (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') Ψ) :=
      funext fun _ => mul_assoc _ _ _
    rw [hassoc, integral_const_mul, integral_quad_twoDirVec A A' ν ν' _ continuous_angle_pair Ψ,
      quad_real_smul_op]
  have hDQ : quad (D * Q) Ψ = quad D Φ := by
    have hc : Commute Q D := by
      refine Commute.sum_right _ _ _ fun a _ => ?_
      refine Commute.mul_right ?_ ?_
      · exact (spinA_commute_spinProj A k a).mul_left
          (spinProj_commute_spinA_of_disjoint hd.symm k' a)
      · exact (spinProj_commute_spinA_of_disjoint hd k a).mul_left
          (spinA_commute_spinProj A' k' a)
    have h1 : D * Q = Q * D * Q := by
      rw [hc.eq, mul_assoc, hproj.2]
    rw [h1, quad_conj_selfAdjoint Q D hproj.1, hΦ]
  have hQ : quad Q Ψ = sqn Φ := by
    have h1 : Q = Q * 1 * Q := by rw [mul_one, hproj.2]
    rw [h1, quad_conj_selfAdjoint Q 1 hproj.1, hΦ, quad_one_eq_sqn]
  have hfix1 : spinProj A k *ᵥ Φ = Φ := secPart_idem A ν _
  have hfix2 : spinProj A' k' *ᵥ Φ = Φ := by
    change secPart A' ν' (secPart A ν (secPart A' ν' Ψ)) = _
    rw [← secPart_comm hd, secPart_idem]
  have hdot := SurfaceHop.spinA_dot_spinA_le hd k k' Φ hfix1 hfix2
  rw [hint_eq, avTwoDir_angle hd hν hν', quad_sub_op, quad_real_smul_op, quad_real_smul_op]
  change _ ≤ 1 / 2 * quad Q Ψ -
    1 / (2 * ((k : ℝ) / 2 + 1) * ((k' : ℝ) / 2 + 1)) * quad (D * Q) Ψ
  rw [hDQ, hQ]
  have hc : 1 / (2 * ((k : ℝ) / 2 + 1) * ((k' : ℝ) / 2 + 1)) = 1 / 2 * (eOf A ν * eOf A' ν') := by
    unfold eOf
    rw [← hk, ← hk']
    field_simp
  rw [hc]
  have he := eOf_pos A ν
  have he' := eOf_pos A' ν'
  have h2 := mul_le_mul_of_nonneg_left hdot
    (show 0 ≤ 1 / 2 * (eOf A ν * eOf A' ν') by positivity)
  have h3 : 1 / 2 * (eOf A ν * eOf A' ν') * ((k : ℝ) / 2 * ((k' : ℝ) / 2) * sqn Φ) =
      1 / 2 * ((1 - eOf A ν) * (1 - eOf A' ν')) * sqn Φ := by
    rw [← eOf_mul A ν, ← eOf_mul A' ν']
    ring
  rw [h3] at h2
  linarith

/-- The mean of the angle between two disjoint cells is at least one half of the sum of their
uncertainties, up to the product. -/
theorem angle_lower {A A' : Finset V} (hd : Disjoint A A') (Ψ : Cfg V → ℂ) :
    1 / 2 * (firstW A Ψ + firstW A' Ψ - secondW A A' Ψ) ≤
      ∫ p : Label V × Label V, angle (dirVec p.1.1) (dirVec p.2.1) *
        partNorm (A ∪ A') (fun σ => cellVec A p.1 σ * cellVec A' p.2 σ) Ψ
        ∂((labelMeasure V).prod (labelMeasure V)) := by
  rw [integral_angle_partNorm_eq_sectors hd Ψ, ← sum_first_left Ψ hd,
    ← sum_first_right (A := A) (A' := A') Ψ]
  unfold secondW
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun ν hν => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun ν' hν' => ?_
  have h1 : 2 * ν ≤ A.card := by have := Finset.mem_range.mp hν; omega
  have h2 : 2 * ν' ≤ A'.card := by have := Finset.mem_range.mp hν'; omega
  refine le_trans (le_of_eq ?_) (sector_angle_ge hd h1 h2 Ψ)
  ring

end SquareTJ.Crude55
