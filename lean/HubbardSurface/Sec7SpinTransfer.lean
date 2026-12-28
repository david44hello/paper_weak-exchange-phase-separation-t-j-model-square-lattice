-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Sec7SpinCells
public import HubbardFerro.Spins.Section43

/-!
# Conditional spin estimates after the cell measurement

Control the expectation at each fixed set of holes. Normalization by the
conditional probability is used only on events of positive probability.
-/

@[expose] public section
noncomputable section

namespace HubbardSurface.Sec7

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface.Sec1
open HubbardTexture (TorMom)
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ComplexConjugate ENNReal


section Spin
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma conditional_subwindow (σ : Module.End ℂ (Fock (V × Fin 2))) (hσ : σ.IsPositive)
    (X W D : Finset V) (hD : D ⊆ W) :
    condBoxSpinSq σ X D - condBoxSpinSq σ X W ≤ 2 * (W.card : ℝ) * ((W \ D).card : ℝ) := by
  by_cases h : holeSetProb σ X = 0
  · simp only [condBoxSpinSq, h, ↓reduceIte, sub_zero]
    positivity
  have hP := lt_of_le_of_ne (holeSetProb_nonneg_of_pos hσ X) (Ne.symm h)
  let P := holeSetProj X
  let c : ℂ := ((holeSetProb σ X)⁻¹ : ℝ)
  let τ := c • (P * σ * P)
  have hp : τ.IsPositive := by
    have hadj : LinearMap.adjoint P = P := by
      ext1 ψ
      apply ext_inner_left ℂ
      intro φ
      rw [LinearMap.adjoint_inner_right]
      exact holeSetProj_isSymmetric X φ ψ
    have hpos := hσ.conj_adjoint P
    rw [hadj] at hpos
    exact hpos.smul_of_nonneg (Complex.nonneg_iff.mpr
      ⟨by simpa [c] using inv_nonneg.mpr hP.le, by simp [c]⟩)
  have ht : LinearMap.trace ℂ _ τ = 1 := by
    unfold τ P c
    rw [map_smul, trace_holeSetProj_mul hσ X, smul_eq_mul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ h, Complex.ofReal_one]
  have he (Y : Finset V) : stateExpect (boxSpinSq Y) τ = condBoxSpinSq σ X Y := by
    unfold condBoxSpinSq
    rw [ite_eq_right h]
    unfold stateExpect τ
    rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul]
    have heq : boxSpinSq Y * (P * σ * P) = (boxSpinSq Y * P * σ) * P := by
      simp only [mul_assoc]
    rw [heq, LinearMap.trace_mul_comm ℂ _ P]
    unfold P c
    simp only [Complex.re_ofReal_mul, mul_assoc]
    ring
  rw [← he, ← he]
  linarith only [(abs_le.mp (HubbardFerro.Spins.boxSpinSq_sub_subset_le W D hD τ hp ht)).1]

private lemma spin_expand (σ : Module.End ℂ (Fock (V × Fin 2))) (X W : Finset V) :
    stateExpect (holeSetProj X * boxSpinSq W * holeSetProj X) σ =
      ∑ x ∈ W, ∑ y ∈ W, stateExpect (holeSetProj X * spinDotOp x y * holeSetProj X) σ := by
  have hW : boxSpinSq W = ∑ x ∈ W, ∑ y ∈ W, spinDotOp x y := by
    simp only [boxSpinSq, boxSpinComp, spinDotOp, Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hW]
  simp only [stateExpect, Finset.mul_sum, Finset.sum_mul, map_sum, Complex.re_sum]

end Spin

namespace Retained

variable {d : Dim} {L : ℕ} [NeZero L] {R : ℝ} {h : ℕ} (A : Retained d L R h)


def cellSpin (a : A.Label) (X : Finset (Site d.toNat L)) (c : Fin (A.nCell a.1)) :=
  ((A.cell a.1 c \ X).card : ℝ) / 2 - ((A.cell a.1 c ∩ A.B_flip a.1 a.2).card : ℝ) + 1

def score (a : A.Label) (X W : Finset (Site d.toNat L)) :=
  ∑ j : Fin 3, (∑ c ∈ A.inside a.1 W, A.cellSpin a X c * A.cellDir a.1 a.2 c j) ^ 2

lemma score_nonneg (a : A.Label) (X W : Finset (Site d.toNat L)) : 0 ≤ A.score a X W :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma after_measurement (X W : Finset (Site d.toNat L)) :
    (∑ s, A.w s * stateExpect (holeSetProj X * boxSpinSq W * holeSetProj X) (A.ρs s)) ≤
      stateExpect (holeSetProj X * boxSpinSq W * holeSetProj X) A.ρ +
        ((W.card : ℝ) * W.card) * (A.ξ * holeSetProb A.ρ X) := by
  simp_rw [spin_expand, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin A.M)))]
  have he : ((W.card : ℝ) * W.card) * (A.ξ * holeSetProb A.ρ X) =
      ∑ _x ∈ W, ∑ _y ∈ W, A.ξ * holeSetProb A.ρ X := by
    simp [mul_assoc]
  rw [he, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun y _ => by linarith only [(abs_le.mp (A.spin X x y)).1]

lemma score_bound (s : Fin A.M) (X W : Finset (Site d.toNat L)) {β : ℝ}
    (hcell : (2 * A.ξ * R + 1) ^ d.toNat ≤ β * W.card)
    (hshell : ((W \ A.innerSites s W).card : ℝ) ≤ β * W.card) :
    (∑ ω, A.pw s ω * (basisProb (A.ρ_hole s ω) X * A.score ⟨s, ω⟩ X W)) ≤
      stateExpect (holeSetProj X * boxSpinSq W * holeSetProj X) (A.ρs s) +
        5 * β * (W.card : ℝ) ^ 2 * holeSetProb (A.ρs s) X := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hspin⟩ := A.cells s
  let D := A.innerSites s W
  let B := (∑ c ∈ A.inside s W, (((A.cell s c \ X).card : ℝ) / 2 + 1) ^ 2)
  have he : (∑ ω, A.pw s ω * basisProb (A.ρ_hole s ω) X * A.score ⟨s, ω⟩ X W) -
      B * holeSetProb (A.ρs s) X ≤ stateExpect (holeSetProj X * boxSpinSq D * holeSetProj X)
        (A.ρs s) := hspin X (A.inside s W)
  have hs := (A.state s).1
  have hP := holeSetProb_nonneg_of_pos hs X
  have h1 : B ≤ 3 * β * (W.card : ℝ) ^ 2 := by
    refine (A.cell_penalty_le s W X).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hcell (Nat.cast_nonneg W.card)]
  have h2 : condBoxSpinSq (A.ρs s) X D - condBoxSpinSq (A.ρs s) X W ≤
      2 * β * (W.card : ℝ) ^ 2 := by
    refine (conditional_subwindow _ hs X W D (A.inner_subset s W)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hshell (Nat.cast_nonneg W.card)]
  rw [← Sec5.holeSetProb_mul_condBoxSpinSq_eq _ hs X D] at he
  rw [← Sec5.holeSetProb_mul_condBoxSpinSq_eq _ hs]
  simp_rw [← mul_assoc (A.pw s _)]
  linarith only [he, mul_le_mul_of_nonneg_right h1 hP, mul_le_mul_of_nonneg_right h2 hP]

def spinRatio (a : A.Label) (X W : Finset (Site d.toNat L)) :=
  A.score a X W / ((1 / 2 : ℝ) * W.card) ^ 2

lemma per_mark_transfer (hp : A.ρ.IsPositive) {ℓ β K : ℝ} (ht : ThinCells A ℓ β K)
    (hℓ : 0 < ℓ) (X : Finset (Site d.toNat L)) (x : Site d.toNat L) :
    let W := typicalWindowBox d L R ℓ x
    (∑ a, A.weight a * (basisProb (A.hole a) X * A.spinRatio a X W)) ≤
      holeSetProb A.ρ X * (condBoxSpinSq A.ρ X W / ((1 / 2 : ℝ) * W.card) ^ 2 + 24 * β) := by
  intro W
  have hW : 0 < (W.card : ℝ) := Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨x, window_self d L A.Rpos hℓ x⟩)
  have hcell : (2 * A.ξ * R + 1) ^ d.toNat ≤ β * W.card := by
    unfold W
    rw [typicalWindowBox_card_eq_zero]
    exact ht.cell
  have hP := holeSetProb_nonneg_of_pos hp X
  have h1 : (∑ a, A.weight a * (basisProb (A.hole a) X * A.score a X W)) ≤
      (∑ s, A.w s * stateExpect (holeSetProj X * boxSpinSq W * holeSetProj X) (A.ρs s)) +
        5 * β * (W.card : ℝ) ^ 2 * holeSetProb A.ρ X := by
    rw [A.sum_labels, A.mixture, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [mul_left_comm (5 * β * _), ← mul_add]
    exact mul_le_mul_of_nonneg_left (A.score_bound s X W hcell (ht.shell s x)) (A.hw s)
  have h2 := A.after_measurement X W
  rw [← Sec5.holeSetProb_mul_condBoxSpinSq_eq _ hp] at h2
  have h3 := mul_le_mul_of_nonneg_right ht.small (mul_nonneg (sq_nonneg (W.card : ℝ)) hP)
  unfold spinRatio
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  rw [mul_add (holeSetProb _ _), ← mul_div_assoc, div_le_iff₀ (by positivity)]
  rw [add_mul, div_mul_cancel₀ _ (by positivity)]
  linarith only [h1, h2, h3]

lemma total_holes : ∑ X, holeSetProb A.ρ X * (X.card : ℝ) = (h : ℝ) := by
  have hnum (a : A.Label) : ∑ X, basisProb (A.hole a) X * (X.card : ℝ) = (h : ℝ) := by
    obtain ⟨hp, ht, hs⟩ := A.hole_state a
    have he : ∑ x, A.occ a x = (h : ℝ) := sum_trace_numOp_eq_sector hp ht hs
    simp_rw [A.occ_eq] at he
    rw [Finset.sum_comm] at he
    refine Eq.trans (Finset.sum_congr rfl fun X _ => ?_) he
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [A.hole_mixture, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, hnum, ← Finset.sum_mul, A.sum_weight, one_mul]

def averagedSpin (ℓ : ℝ) :=
  ∑ a, A.weight a * ∑ X, basisProb (A.hole a) X *
    ∑ x ∈ X, A.spinRatio a X (typicalWindowBox d L R ℓ x)

lemma aggregated_transfer (hp : A.ρ.IsPositive) {ℓ β K : ℝ} (ht : ThinCells A ℓ β K)
    (hℓ : 0 < ℓ) :
    A.averagedSpin ℓ ≤ (h : ℝ) * (typicalHoleSpinNorm d L R ℓ h A.ρ + 24 * β) := by
  let Y (X : Finset (Site d.toNat L)) (x : Site d.toNat L) :=
    let W := typicalWindowBox d L R ℓ x
    condBoxSpinSq A.ρ X W / ((1 / 2 : ℝ) * W.card) ^ 2
  have hf : A.averagedSpin ℓ ≤
      ∑ X, ∑ x ∈ X, holeSetProb A.ρ X * (Y X x + 24 * β) := by
    unfold averagedSpin
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun X _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun x _ => A.per_mark_transfer hp ht hℓ X x
  refine hf.trans (le_of_eq ?_)
  have he : (h : ℝ) * typicalHoleSpinNorm d L R ℓ h A.ρ =
      ∑ X, holeSetProb A.ρ X * ∑ x ∈ X, Y X x := by
    unfold typicalHoleSpinNorm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [mul_left_comm (h : ℝ), ← mul_assoc (h : ℝ), mul_inv_cancel₀ A.hpos.ne', one_mul]
  rw [mul_add (h : ℝ), he, ← A.total_holes, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

end Retained
end HubbardSurface.Sec7
