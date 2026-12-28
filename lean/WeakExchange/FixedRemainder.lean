-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FixedAverage
public import WeakExchange.FixedKinetic
import all HubbardTexture.Body.Window
import all HubbardTexture.Body.Bracket
import Mathlib

/-! # Subtract the controlled in-cell energy before estimating the other terms -/

@[expose] public section
noncomputable section
namespace WeakExchange.FixedShift
open Outside TruncatedPair HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open HubbardTexture (sq2 formA T3 torQ torQbar cbar Flipped bracket)
open scoped Matrix ComplexOrder BigOperators ComplexConjugate

variable {L l : ℕ} [NeZero L]

open HubbardTexture

/-! The separate terms of HubbardTexture.Body.Bracket for the spatially
weighted family. All integrals are over the joint spin measurement. -/

def sumF (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∫ ω, freeE l v ω (amplAt l v Y (g Y) ω) ∂allMeasure (T3 L) (T3 L)

def sumD (b l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∫ ω, dipE b l v Y ω (amplAt l v Y (g Y) ω) ∂allMeasure (T3 L) (T3 L)

def sumG (b l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∫ ω, gradM b l v Y (g Y) ω ∂allMeasure (T3 L) (T3 L)

open Classical in
def sumW (κ : ℝ) (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∑ a, ∑ x, ∫ ω, (if WeakB κ l v Y ω a x then
    ‖amplAt l v Y (g Y) ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y (g Y) ω x‖ ^ 2 else 0)
    ∂allMeasure (T3 L) (T3 L)

open Classical in
def sumM (b : ℕ) (κ : ℝ) (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∑ x, ∫ ω, (if Marked b κ l v Y ω x then ‖amplAt l v Y (g Y) ω x‖ ^ 2 else 0)
    ∂allMeasure (T3 L) (T3 L)

def sumV (κ : ℝ) (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∑ a, ∑ x, ∫ ω, potV κ l v Y ω a x * ‖amplAt l v Y (g Y) ω x‖ ^ 2
    ∂allMeasure (T3 L) (T3 L)

open Classical in
def sumKi (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec (g Y) a x) else 0


def residual (b l : ℕ) (κ δ w β₁ : ℝ) (v : T3 L) (G : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) :=
  w * sumW κ l v G + β₁ * sumM b κ l v G +
    alpha3 * (sumV κ l v G - (1-δ)*sumG b l v G)

theorem split {b : ℕ} (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8*b+4 ≤ L)
    (κ δ w β₁ : ℝ) (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ) :
    let G := family g ϕ
    ∫ ω, charge b l κ δ w β₁ v g ϕ ω ∂allMeasure (Sites .d3 L) (Sites .d3 L) =
      sumF l v G - (1-δ)*kap0*sumD b l v G + w*sumW κ l v G +
      β₁ * sumM b κ l v G + alpha3 * sumV κ l v G := by
  intro G
  have h := fun Y : Region .d3 L =>
    HubbardTexture.br_one b l hb hl hL v δ κ w β₁ Y (G Y) (family_valid g ϕ Y)
  unfold charge
  refine (integral_finsetSum Finset.univ fun Y _ => (h Y).1).trans ?_
  rw [Finset.sum_congr rfl fun Y _ => (h Y).2, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  rfl

lemma inner_le (l : ℕ) (v : T3 L) (G : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) :
    sumKi l v G ≤ ∑ Y, ∑ a, ∑ x, sqn (hopVec (G Y) a x) := by
  unfold sumKi
  refine Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun a _ =>
    Finset.sum_le_sum fun x _ => ?_
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma absorb_grad {F D G W M V I a b c d e : ℝ}
    (h : F-a*b*D+a*c*G ≤ I) :
    F-a*b*D+d*W+e*M+c*V ≤ I + (d*W + e*M + c*(V-a*G)) := by
  linarith

set_option maxHeartbeats 500000 in
theorem charge_le {b : ℕ} (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8*b+4 ≤ L)
    (κ δ w β₁ R : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ) :
    R^2 * (∫ ω, charge b l κ δ w β₁ v g ϕ ω ∂allMeasure (Sites .d3 L) (Sites .d3 L)) ≤
      weightedKinetic .d3 R ϕ g + R^2 * residual b l κ δ w β₁ v (family g ϕ) := by
  let G := family g ϕ
  have hi : sumF l v G - (1-δ)*kap0*sumD b l v G + (1-δ)*alpha3*sumG b l v G ≤ sumKi l v G :=
    HubbardTexture.br_hops b l hb hl hL v G (family_valid g ϕ) δ hδ hδ1
  have he := hi.trans (inner_le l v G)
  rw [kinetic_sum (by omega),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
  have hs := split hb hl hL κ δ w β₁ v g ϕ
  dsimp only at hs
  rw [hs]
  unfold residual
  unfold G at he
  exact absorb_grad he

end WeakExchange.FixedShift
