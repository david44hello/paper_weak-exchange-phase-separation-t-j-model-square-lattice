-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Electrons
public import HubbardCoexistence.Phys.TorusBox
public import HubbardCoexistence.Phys.ExchangeDensity
import Mathlib

/-! # Removing the periodic bonds of a finite torus -/
@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence HubbardCoexistence.Phys Exclusion ExDensity
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V]

lemma edgeHop_le (s : SignRule V) (ψ : TJConf V → ℝ) (x y : V) :
    edgeHop s ψ x y ≤ nsq ψ := by
  have he : ∑ η, ‖ψ (swapAt x y η)‖ ^ 2 = nsq ψ :=
    (Exclusion.swapEquiv x y).sum_comp (fun η => ‖ψ η‖ ^ 2)
  calc
    _ ≤ ∑ η, (‖ψ (swapAt x y η)‖ ^ 2 + ‖ψ η‖ ^ 2) / 2 := by
      refine Finset.sum_le_sum fun η _ => ?_
      split
      · refine (le_abs_self _).trans ?_
        rw [abs_mul, Localize.abs_holeSign, one_mul]
        exact (abs_real_inner_le_norm _ _).trans
          (by nlinarith [sq_nonneg (‖ψ (swapAt x y η)‖ - ‖ψ η‖)])
      · positivity
    _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, he]; unfold nsq; ring

/-- Cost of erasing a set of directed edges, with no change in hole number. -/
lemma delete_bonds (G K : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel K.Adj]
    (hsub : ∀ x y, G.Adj x y → K.Adj x y) {J : ℝ} (hj : 0 ≤ J)
    {h : ℕ} (hh : h ≤ Fintype.card V) :
    eTJ G J h ≤ eTJ K J h + (1 + J / 2) *
      (∑ x : V, ∑ y : V, if K.Adj x y ∧ ¬G.Adj x y then (1 : ℝ) else 0) := by
  obtain ⟨ψ, hs, h1, he⟩ := exists_minimizer (tjMat (stdSign V) K J) (Compare.exists_holes hh)
  refine bot_le_of_trial hs (by rw [h1]; norm_num) ?_
  rw [h1, mul_one, eTJ, ← he, Compare.qf_tjMat, Compare.qf_tjMat,
    Exclusion.qf_tjHopMat, Exclusion.qf_tjHopMat, Compare.qf_exchangeMat, Compare.qf_exchangeMat]
  simp only [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have hhop := edgeHop_le (stdSign V) ψ x y
  have hsng := CubeTrial.qf_singletMat_le x y ψ
  rw [h1] at hhop hsng
  by_cases hG : G.Adj x y
  · simp [hG, hsub x y hG]
  by_cases hK : K.Adj x y
  · simp only [hG, hK, ite_false, ite_true, not_false_eq_true, and_self]
    linarith only [hhop, mul_le_mul_of_nonneg_left hsng hj]
  · simp [hG, hK]

/-- Projected energy on the open cube, with no constant shift. -/
def openCubeEnergy (d L : ℕ) (J : ℝ) (h : ℕ) :=
  eTJ (regionGraph (latBox (0 : Fin d → ℤ) fun _ => L)) J h

/-- Comparison at identical particle counts. The error is a surface term. -/
theorem openCube_upper (d L : ℕ) [NeZero L] {J : ℝ} (hj : 0 ≤ J)
    {h : ℕ} (hh : h ≤ L ^ d) :
    openCubeEnergy d L J h ≤ eTJ (torusGraph d L) J h +
      (1 + J / 2) * latBoundary (latBox (0 : Fin d → ℤ) fun _ => L) := by
  classical
  set Q := latBox (0 : Fin d → ℤ) fun _ => L with hQ
  let e := ExDensity.cubeEquiv d L
  let K : SimpleGraph {x // x ∈ Q} := (torusGraph d L).comap e
  have hK : ∀ x y, K.Adj x y ↔ (torusGraph d L).Adj (e x) (e y) := fun x y => Iff.rfl
  let _ : DecidableRel K.Adj := fun x y => decidable_of_iff _ (hK x y).symm
  have hval := TorusBox.eTJ_congr e K (torusGraph d L) hK J h
  have hsub : ∀ x y, (regionGraph Q).Adj x y → K.Adj x y := by
    rintro x y hxy
    refine ⟨fun h => (regionGraph Q).ne_of_adj hxy (e.injective h), ?_⟩
    obtain ⟨j, hj | hj⟩ := hxy
    · exact ⟨j, Or.inl (cubeEquiv_add d L x y j hj)⟩
    · exact ⟨j, Or.inr (cubeEquiv_add d L y x j hj)⟩
  have hh' : h ≤ Fintype.card ↥Q := by
    rw [Fintype.card_congr e, card_site]; exact hh
  rw [← hval]
  refine (delete_bonds (regionGraph Q) K hsub hj hh').trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [latBoundary_eq, ← Finset.sum_coe_sort Q]
  refine Finset.sum_le_sum fun x _ => ?_
  refine sum_dir_le e e.injective _ (fun j => e x + Pi.single j 1) (fun j => e x - Pi.single j 1)
    (fun j => x.1 + Pi.single j 1 ∉ Q) (fun j => x.1 - Pi.single j 1 ∉ Q) ?_
  rintro y ⟨⟨-, j, hstep | hstep⟩, hno⟩
  · refine ⟨j, Or.inl ⟨hstep, fun hmem => hno ?_⟩⟩
    have h1 : e ⟨_, hmem⟩ = e y := (cubeEquiv_add d L x ⟨_, hmem⟩ j rfl).trans hstep.symm
    exact ⟨j, Or.inl (congrArg Subtype.val (e.injective h1)).symm⟩
  · refine ⟨j, Or.inr ⟨by rw [hstep, add_sub_cancel_right], fun hmem => hno ?_⟩⟩
    have h1 : e x = e ⟨_, hmem⟩ + Pi.single j 1 :=
      cubeEquiv_add d L ⟨_, hmem⟩ x j (by simp)
    have h2 := congrArg Subtype.val (e.injective (add_right_cancel (hstep.symm.trans h1)))
    exact ⟨j, Or.inr (by rw [h2, sub_add_cancel])⟩

end WeakExchange
