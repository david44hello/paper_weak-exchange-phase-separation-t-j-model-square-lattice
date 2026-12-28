-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FarLocal
public import WeakExchange.HotNearQ
import Mathlib

/-! # A one-body price supported only on the active cells -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState
open HubbardTexture (sq2)
open scoped BigOperators

open HotCubes HotNearQ
open scoped Classical

variable {ζ ς η μ : ℝ} {q kc : ℕ}
variable {d : Dim} {L : ℕ} [NeZero L] {R w : ℝ} {I N : Region d L}
  {S : Sites d L → Sites d L → ℝ} {p : Pair d L} {u : Spinor}

def retained (R w ς : ℝ) (kc : ℕ) (I N S₀ : Region d L) (p : Pair d L) :=
  retainedFactor WeakExchange.textureCutoff I (kernel ς kc I)
    (interiorCutoff R S₀) (collarPhi R w I N) p

def cellPrice (K : Cells d L R w) (μ ς ζ : ℝ) (kc : ℕ) (I N S₀ : Region d L)
    (p : Pair d L) (u : Spinor) (z : Sites d L) :=
  farPrice R μ (retained R w ς kc I N S₀ p) (K.box z ∩ farSites R w ζ I) +
    localSea K I N u (collarTexDir I (kernel ς kc I) p u) z

/-- The near-surface strip is already paid on cold cubes. This budget
includes just the area at hot cubes and the remaining spatial costs. -/
def cellBudget (R w : ℝ) (q : ℕ) (O H : Region d L) (B V Z : Sites d L → ℝ)
    (c b : ℝ) :=
  let area := ((q:ℝ)/R)^(d.toNat-1)
  ∑ z ∈ surfaceCubes d q O,
    ((if z ∈ H then c * area else b * B z + c/w * area) + c * V z + c * Z z)

theorem add_near_price (R w : ℝ) (q : ℕ) (O : Region d L) (Q B V Z : Sites d L → ℝ)
    {c b : ℝ} (hQ : ∀ z, 0 ≤ Q z) (hc : hotNearFactorConst d ≤ c) :
    let H := hotSet q R O Q B
    (∑ z ∈ surfaceCubes d q O, if z ∈ H then 0 else hotNearFactorConst d * Q z) +
      cellBudget R w q O H B V Z c b ≤ drawPrice q R w O Q B V Z c c b := by
  intro H
  unfold cellBudget drawPrice
  dsimp only
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z hz => ?_
  have hh : z ∈ H ↔ ((q:ℝ)/R)^(d.toNat-1) < Q z + B z := by
    simp only [H,hotSet,Finset.mem_filter,hz,true_and]
  by_cases h : z ∈ H
  · simp only [ite_eq_left h,ite_eq_left (hh.mp h),zero_add,le_refl]
  · simp only [ite_eq_right h,ite_eq_right (mt hh.mpr h)]
    linarith only [mul_le_mul_of_nonneg_right hc (hQ z)]

theorem retained_price (W : Window) (K : Cells d L R w) (p : Pair d L)
    (hi : I.Nonempty) (hR : 1 ≤ R) (hw : 1 ≤ w) (hμ : 0 ≤ μ)
    (hζ : 0 < ζ) (hς : 0 < ς) (hs : ς ≤ 1)
    (hL : 2^kc ∣ L) (hkc : ((2^kc:ℕ):ℝ) ≤ ς*ζ*R)
    (hstop : (W.stop:ℝ) ≤ ζ*R/2) (hζW : 4*ζ*R + (W.stop:ℝ) ≤ R)
    (hq : 0 < q) {O : Region d L}
    (hloc : ∀ z ∈ corners d L q,
      ((cube q z) ∩ thicken d (10*w*R) (rim d I ∪ rim d Iᶜ)).Nonempty →
        z ∈ surfaceCubes d q O) (N H : Region d L) :
    let Q := NearSurface.cubeCost W ς kc ζ R q p I
    let F := retained R w ς kc I N (hotBoundary d R q Iᶜ H) p
    exteriorTouchQ W R F Iᶜ - R^2*μ*factorTrace F Iᶜ ≤
      (∑ z ∈ surfaceCubes d q O, if z ∈ H then 0 else hotNearFactorConst d * Q z) +
      ∑ z ∈ activeBoxes K I, farPrice R μ F (K.box z ∩ farSites R w ζ I) := by
  intro Q F
  have h₁ := exteriorTouchQ_compl_le_nearPairQ_add_far_nn F W hstop I
  have hfar : smoothedGradEnergy d R (Iᶜ \ thicken d ((7/2)*ζ*R) I) F =
      smoothedGradEnergy d R (farSites R w ζ I) F :=
    far_gradient hi hR hw (kernel ς kc I) (interiorCutoff R (hotBoundary d R q Iᶜ H))
      WeakExchange.textureCutoff p N ζ
  rw [nearPairQ_eq,gradient_eq,hfar] at h₁
  have h₂ := exteriorTouchQ_nearExt_univ_le_hot_cold_tildeQGen
    isRadialCutoff_smooth hq hR hw hζ hς hs hL hkc W hζW N H hloc p
  have h₃ := far_local hμ F K I ζ
  rw [sub_le_iff_le_add]
  refine h₁.trans ?_
  rw [add_assoc]
  exact add_le_add h₂ (sub_le_iff_le_add.mp h₃)

end WeakExchange.TruncatedPair
