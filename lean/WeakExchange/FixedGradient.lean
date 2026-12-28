-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FixedRecover
import all HubbardTexture.Body.Window
import all HubbardTexture.Body.Bracket
import Mathlib

/-! # A uniform gradient estimate for the weighted hole family -/

@[expose] public section
noncomputable section
namespace WeakExchange.FixedShift
open Outside TruncatedPair HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open HubbardTexture (sq2 formA T3 torQ torQbar cbar Flipped bracket)
open scoped Matrix ComplexOrder BigOperators ComplexConjugate

variable {L l : ℕ} [NeZero L]

open HubbardTexture

/-- The dipole subtraction controls the angular gradient for a cutoff-weighted
one-hole family as well. It needs neither a special translation nor any
symmetry in the positions of the other holes. -/
lemma gradient {b : ℕ} (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8*b+4 ≤ L)
    (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ) (R : ℝ) :
    R^2 * (alpha3 * sumG b l v (family g ϕ)) ≤ 92 * weightedKinetic .d3 R ϕ g := by
  let G := family g ϕ
  let K := ∑ Y : Finset (T3 L), ∑ a, ∑ x, sqn (hopVec (G Y) a x)
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hki : sumKi l v G ≤ K := inner_le l v G
  have hF : 0 ≤ sumF l v G := HubbardTexture.br_free_nonneg l v G
  have hD : sumD b l v G ≤ 48*sumF l v G :=
    HubbardTexture.br_dip b l hb hl hL v G (family_valid g ϕ)
  have hh (δ : ℝ) (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
      sumF l v G - (1-δ)*kap0*sumD b l v G + (1-δ)*alpha3*sumG b l v G ≤ sumKi l v G :=
    HubbardTexture.br_hops b l hb hl hL v G (family_valid g ϕ) δ hd hd'
  have h0 := hh 0 le_rfl zero_le_one
  have h1 := hh 1 zero_le_one le_rfl
  simp only [sub_zero,one_mul] at h0
  simp only [sub_self,zero_mul,sub_zero,add_zero] at h1
  have he := HubbardTexture.br_grad_arith (by norm_num [kap0] : 0 ≤ kap0)
    (by norm_num [kap0]) hF hK hki h1 hD h0
  rw [kinetic_sum (by omega),mul_left_comm (92:ℝ)]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

lemma three_terms {b : ℕ} (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8*b+4 ≤ L)
    {κ δ w β₁ R B : ℝ} (hd : 0 ≤ δ)
    (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ)
    (hK : weightedKinetic .d3 R ϕ g ≤ B)
    (hW : R^2*w*sumW κ l v (family g ϕ) ≤ δ*B)
    (hM : R^2*β₁*sumM b κ l v (family g ϕ) ≤ δ*B)
    (hV : R^2*alpha3*(sumV κ l v (family g ϕ) -
      (1+δ)*sumG b l v (family g ϕ)) ≤ δ*B) :
    R^2*residual b l κ δ w β₁ v (family g ϕ) ≤ 187*δ*B := by
  have hg := mul_le_mul_of_nonneg_left ((gradient hb hl hL v g ϕ R).trans
    (mul_le_mul_of_nonneg_left hK (by norm_num : (0:ℝ) ≤ 92))) hd
  unfold residual
  linarith only [hg,hW,hM,hV]

end WeakExchange.FixedShift
