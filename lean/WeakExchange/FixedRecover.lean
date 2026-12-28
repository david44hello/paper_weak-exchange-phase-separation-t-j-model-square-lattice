-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FixedRemainder
public import WeakExchange.ExteriorInputs
import Mathlib

/-! # Sufficient residual bounds for the pre-reading estimate at coefficient 0.653 -/

@[expose] public section
noncomputable section
namespace WeakExchange.FixedShift
open Outside TruncatedPair HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open HubbardTexture (sq2 formA T3 torQ torQbar cbar Flipped bracket)
open scoped Matrix ComplexOrder BigOperators ComplexConjugate

variable {L l : ℕ} [NeZero L]

private lemma charge_arithmetic {K O P W A B C δ t : ℝ}
    (hK : 0 ≤ K) (hW : 0 ≤ W) (hP : 0 ≤ P) (hPO : P ≤ O)
    (hc : 1 ≤ C) (hd : 0 < δ) (hcd : C*δ ≤ 1) (ht : t^2 ≤ 1)
    (h : A ≤ (1+C*δ)*B + C*δ*t^2*P)
    (hb : B ≤ K + δ * (K + W + O)) :
    A ≤ (1+4*C*δ)*K + 4*C*δ*W + 4*C*δ*O := by
  have h0 : 0 ≤ O := hP.trans hPO
  have hc0 : 0 < C := by linarith
  have h1 : C*δ*t^2*P ≤ C*δ*O :=
    mul_le_mul ((mul_le_of_le_one_right (by positivity) ht)) hPO hP (by positivity)
  have h2 : (1+C*δ) * δ ≤ 2*C*δ :=
    mul_le_mul_of_nonneg_right (by linarith) hd.le
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ K+W+O by positivity)
  have h4 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1+C*δ)
  linarith only [h,h1,h3,h4,show 0 ≤ C*δ*K by positivity,
    show 0 ≤ C*δ*W by positivity, show 0 ≤ C*δ*O by positivity]

/-- The error terms that remain after using the exact hopping identity and
subtracting the in-cell gradient. The wall energy has its own coefficient l.
The right side is homogeneous even at zero mass. -/
def ResidualTest (L l b : ℕ) [NeZero L] (R κ δ w β₁ r lip : ℝ) :=
  ∀ (v : Sites .d3 L) (ϕ : Sites .d3 L → ℝ), (∀ x, ϕ x ∈ Set.Icc (0:ℝ) 1) →
    ∀ (A : Region .d3 L), (∀ x, ϕ x ≠ 0 → x ∈ A) →
      (∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip) →
    ∀ (g : TJConf (Sites .d3 L) → ℂ),
    R^2 * residual b l κ δ w β₁ v (family g ϕ) ≤
      δ * (weightedKinetic .d3 R ϕ g + (l:ℝ) * weightedWallKinetic .d3 l v R ϕ g +
        occupation .d3 (thicken .d3 r A) g)

theorem fixed_of_residual {W : Window} (hα : W.α = HubbardTexture.alpha0)
    {b : ℕ} {κ δ w β₁ R C ε r lip : ℝ}
    (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8*b+4 ≤ L) (hr : 0 ≤ r)
    (hc : 1 ≤ C) (hδ : 0 < δ) (hcd : C*δ ≤ 1) (he : (R*ε)^2 ≤ 1)
    (hbody : Bound C δ κ w β₁ ε b l L W)
    (hres : ResidualTest L l b R κ δ w β₁ r lip) :
    SpinLabelOneBodyFixedShift L l W R δ (4*C) r lip := by
  intro v ϕ hϕ A hs hlip g
  have h1 := averaged_bound v g ϕ hϕ hα R hb hl hL hbody
  have hδ1 : δ ≤ 1 := by nlinarith
  have h2 := charge_le hb hl hL κ δ w β₁ R hδ.le hδ1 v g ϕ
  have h3 := hres v ϕ hϕ A hs hlip g
  have hφ (x) : |ϕ x| ≤ 1 := by rw [abs_of_nonneg (hϕ x).1]; exact (hϕ x).2
  have ho := weightedOccupation_le_occupation_of_supp ϕ hφ (thicken .d3 r A)
    (fun x hx => Crude.self_subset_thicken hr A (hs x hx)) g
  have hw := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (weightedWallKinetic_nonneg (d := .d3) l v R ϕ g)
  have hh := charge_arithmetic (weightedKinetic_nonneg R ϕ g) hw
    (weightedOccupation_nonneg ϕ g) ho hc hδ hcd he h1
    (h2.trans (add_le_add le_rfl h3))
  rw [mul_assoc (4*C*δ) (l:ℝ)]
  exact hh

end WeakExchange.FixedShift
