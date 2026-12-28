-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SeaDifferences
import Mathlib

/-! # Localizing the multiscale sea energy to unit bonds -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface
open scoped BigOperators

variable {ι : Type*} {d : Dim} {L : ℕ} [NeZero L]

abbrev EdgeValues (d : Dim) (L : ℕ) := Sites d L → Sites d L → ℝ

def windowSum (d : Dim) (L : ℕ) [NeZero L] (W : Window) (R : ℝ) :
    EdgeValues d L →ₗ[ℝ] ℝ where
  toFun f := ∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
    (R / (t:ℝ))^2 * ∑ x : Sites d L, f x (x + Pi.single a (t : ZMod L))
  map_add' f g := by
    simp only [Pi.add_apply,Finset.sum_add_distrib,mul_add,scaleAvg_add]
  map_smul' c f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← scaleAvg_const_mul]
    exact congrArg (scaleAvg W.n W.s) (funext fun t => by rw [← Finset.mul_sum,mul_left_comm])

def unitSum (d : Dim) (L : ℕ) [NeZero L] (R : ℝ) :
    EdgeValues d L →ₗ[ℝ] ℝ where
  toFun f := R^2 * ∑ a : Fin d.toNat, ∑ x : Sites d L, f x (x + Pi.single a (1:ZMod L))
  map_add' f g := by simp only [Pi.add_apply,Finset.sum_add_distrib,mul_add]
  map_smul' c f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← Finset.mul_sum]
    rw [mul_left_comm]

theorem windowSum_mono (W : Window) (R : ℝ) : Monotone (windowSum d L W R) := by
  intro f g h
  simp only [windowSum,LinearMap.coe_mk,AddHom.coe_mk]
  refine Finset.sum_le_sum fun a _ => ?_
  apply scaleAvg_mono_all
  intro t
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x _) (sq_nonneg _)

theorem unitSum_mono (R : ℝ) : Monotone (unitSum d L R) := by
  intro f g h
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum fun x _ => h x _) (sq_nonneg _)

theorem component_steps (W : Window) (R : ℝ)
    (K : Finset ι) (ψ : Sites d L → ℝ) (ξ : Sites d L → Spinor) (θ : ι → Sites d L → ℝ) :
    windowSum d L W R (seaComponents K ψ ξ θ) ≤ unitSum d L R (seaComponents K ψ ξ θ) := by
  have he : seaComponents K ψ ξ θ = stepSquare ψ +
      (∑ b : Fin 3, stepSquare (fun z => ψ z * blochVec (ξ z) b)) +
      ∑ k ∈ K, stepSquare (fun z => ψ z * θ k z) := by
    funext x y
    simp only [seaComponents,Pi.add_apply,Finset.sum_apply]
  have hs (f : Sites d L → ℝ) :
      windowSum d L W R (stepSquare f) ≤ unitSum d L R (stepSquare f) :=
    multiscale_scalar_le_nn W R f
  rw [he]
  simp only [map_add,map_sum]
  exact add_le_add (add_le_add (hs _) (Finset.sum_le_sum fun _ _ => hs _))
    (Finset.sum_le_sum fun _ _ => hs _)

/-- The unit-vector fields and partition functions need not be smooth.
The normalization of the partition is used also at zero sea weight. -/
theorem sea_le_unit (W : Window) (R : ℝ)
    (K : Finset ι) (ψ : Sites d L → ℝ) (ξ : Sites d L → Spinor)
    (θ : ι → Sites d L → ℝ) (hξ : ∀ z, ∑ i, ‖ξ z i‖^2 = 1)
    (hθ : ∀ z, ∑ k ∈ K, (θ k z)^2 = 1) :
    seaMultiscaleGrad W R K ψ ξ θ ≤ 9 * unitSum d L R (seaStep K ψ ξ θ) := by
  have h := compare_sea K ψ ξ θ hξ hθ
  have h₁ : seaStep K ψ ξ θ ≤ (3:ℝ) • seaComponents K ψ ξ θ :=
    fun x y => (h x y).1
  have h₂ : seaComponents K ψ ξ θ ≤ (3:ℝ) • seaStep K ψ ξ θ :=
    fun x y => (h x y).2
  have ha := windowSum_mono W R h₁
  have hb := unitSum_mono R h₂
  rw [map_smul,smul_eq_mul] at ha hb
  change windowSum d L W R (seaStep K ψ ξ θ) ≤ _
  linarith only [ha,hb,component_steps W R K ψ ξ θ]

end WeakExchange.TruncatedPair
