-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SeaSteps
public import WeakExchange.JointEdgeCap
import Mathlib

/-! # Unit bond bound for the actual overlapping sea patches -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState
open HubbardTexture (sq2)
open scoped BigOperators

variable {d : Dim} {L : ℕ} [NeZero L] {R w : ℝ} {I N : Region d L}
  {S : Sites d L → Sites d L → ℝ} {p : Pair d L} {u : Spinor}

variable (hR : 0 < R) (hw : 24 ≤ w) (hwR : 64 ≤ w*R)
  {S_hot : Region d L} (hot : S_hot ⊆ Iᶜ) (ϑ : ℝ → ℝ)
  (hu : sq2 u = 1) (hs : SlowOn R w I N (collarTexDir I S p u))

theorem patch_norm (x : Sites d L) :
    let C := patchCollar hR hw hwR I N hot ϑ S p hu hs
    ∑ k ∈ C.K_patch, (C.θ k x)^2 = 1 := by
  exact sum_seaCombinedTheta_sq R w I Finset.univ (baseTheta ⌊w*R/32⌋₊)
    (fun _ => sum_baseTheta_sq _ x)

theorem patch_step (hi : I.Nonempty) (hwL : w*R ≤ 32*L)
    {x y : Sites d L} (hxy : torusMaxDist x y ≤ 1) :
    let C := patchCollar hR hw hwR I N hot ϑ S p hu hs
    R^2 * seaStep C.K_patch C.ψ C.ξ_E C.θ x y ≤
      sideBond R w u I N (collarTexDir I S p u) x y := by
  intro C
  have hwp : 0 < w := by linarith
  let n := collarTexDir I S p u
  let ψ := seaWeightOne R w (blochVec u) I N n
  let m := turnedDirOne R w u I n
  have eψ (z) : C.ψ z = ψ z := psi_eq hi hwp p S u N R z
  have eξ (z) : blochVec (C.ξ_E z) = m z :=
    (collarSpinorE_blochVec R w I S p hu z).trans (arc_eq hi hwp hu p S R z)
  have hpart : R^2 * (∑ k ∈ C.K_patch, (C.θ k y - C.θ k x)^2) ≤
      if 4*w ≤ rescaledDist R I x ∧ 4*w ≤ rescaledDist R I y then 0
      else seaPartGradConst d / w^2 := by
    split
    · next h =>
      have he : (∑ k ∈ C.K_patch, (C.θ k y - C.θ k x)^2) ≤
          ∑ k : Option (Sites d L), (C.θ k y - C.θ k x)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => sq_nonneg _)
      have hθ : C.θ = seaTheta ⌊w*R/32⌋₊ R w I I := patch_eq hi _ _ _
      rw [hθ,sum_seaTheta_diff_sq_zero_of_deep _ hwp h.1 h.1 h.2 h.2,← hθ] at he
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) he
    · exact patchCollar_grad hR hw hwR hu hs hot ϑ hwL hxy
  have ht := mul_le_mul_of_nonneg_left hpart
    (show (0:ℝ) ≤ 1/2*(ψ x^2+ψ y^2) by positivity)
  unfold seaStep
  simp only [eψ,eξ]
  change _ ≤ seaBondTerm d R w (ψ x) (ψ y) (m x) (m y)
    (4*w ≤ rescaledDist R I x ∧ 4*w ≤ rescaledDist R I y)
  simp only [seaBondTerm,vecNormSq,Pi.sub_apply]
  linarith only [ht]

theorem patch_unit_sum (hi : I.Nonempty) (hwL : w*R ≤ 32*L) (W : Window) :
    let C := patchCollar hR hw hwR I N hot ϑ S p hu hs
    seaMultiscaleGrad W R C.K_patch C.ψ C.ξ_E C.θ ≤
      9 * ∑ a : Fin d.toNat, ∑ x : Sites d L,
        sideBond R w u I N (collarTexDir I S p u) x (x + Pi.single a 1) := by
  intro C
  refine (sea_le_unit W R _ _ _ _ C.hξ_E_unit (patch_norm hR hw hwR hot ϑ hu hs)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simp only [unitSum,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ => ?_
  exact patch_step hR hw hwR hot ϑ hu hs hi hwL (torusMaxDist_add_single_le_one x a)

end WeakExchange.TruncatedPair
