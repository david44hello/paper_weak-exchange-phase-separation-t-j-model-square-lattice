-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointProduct
import Mathlib

/-! # Spin-weighted hopping forms for the three channels -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface MeasureTheory
open HubbardDoping.Spin (ip)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}

lemma Resolves.kinetic_split {Ω : Type*} [MeasurableSpace Ω] {κ κ' : Type}
    [Fintype κ] [Fintype κ'] {μ : Measure Ω}
    {F : Ω → TJConf (Sites d L) → EuclideanSpace ℂ κ}
    {Ξ : TJConf (Sites d L) → EuclideanSpace ℂ κ'}
    (h : Resolves μ F Ξ) (hd : Disjoint I J)
    (hs : ∀ x ∈ I, ∀ y ∈ J, ¬(torusGraph d.toNat L).Adj x y) :
    kinetic d Finset.univ Ξ - kinetic d I Ξ - kinetic d J Ξ =
      (∫ ω, kinetic d (layer I J) (F ω) ∂μ) +
      (∑ e ∈ boundary d L I, ((∫ ω, ordCost (stdSign _) e.1 e.2 (F ω) ∂μ) +
        (∫ ω, ordCost (stdSign _) e.2 e.1 (F ω) ∂μ))) +
      (∑ e ∈ boundary d L J, ((∫ ω, ordCost (stdSign _) e.1 e.2 (F ω) ∂μ) +
        (∫ ω, ordCost (stdSign _) e.2 e.1 (F ω) ∂μ))) := by
  rw [kinetic_compl_eq_layer_add_boundaries hd hs,h.1]
  simp_rw [h.2.2.2.1]

/-- Scalar one-particle matrix entry with the annihilation index first
in the kernel. The two endpoint spinors enter with opposite phases. -/
def hopForm {X : Type*} (ξ : X → Spinor) (x y : X) (G : X → X → ℂ) : ℝ :=
  (G y y + G x x - ip (ξ y) (ξ x) * G y x - ip (ξ x) (ξ y) * G x y).re

lemma hopForm_rank_one {X : Type*} (ξ : X → Spinor) (x y : X)
    (hx : sq2 (ξ x) = 1) (hy : sq2 (ξ y) = 1) (v : X → ℂ) :
    hopForm ξ x y (fun z w => v z * conj (v w)) =
      sq2 (v y • star (ξ y) - v x • star (ξ x)) := by
  have he (z : X) (hz : sq2 (ξ z) = 1) : ip (ξ z) (ξ z) = 1 := by
    unfold ip dotProduct
    simp only [Pi.star_apply,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,
      ← Complex.ofReal_sum]
    rw [show ∑ i, ‖ξ z i‖^2 = 1 from hz,Complex.ofReal_one]
  dsimp only [hopForm]
  conv_lhs =>
    arg 1
    rw [← one_mul (v y * conj (v y)),← he y hy,
      ← one_mul (v x * conj (v x)),← he x hx]
  simp only [ip,dotProduct,Finset.sum_mul,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib,Complex.re_sum,sq2]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,Complex.star_def,
    Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.add_re,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,Complex.sub_im,Complex.mul_im]
  ring

lemma hopForm_sum {X ι : Type*} (ξ : X → Spinor) (x y : X)
    (S : Finset ι) (G : ι → X → X → ℂ) :
    hopForm ξ x y (fun z w => ∑ i ∈ S, G i z w) = ∑ i ∈ S, hopForm ξ x y (G i) := by
  simp only [hopForm,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,
    Complex.re_sum]

lemma hopForm_three {X : Type*} (ξ : X → Spinor) (x y : X)
    (a b c : ℝ) (U V W : X → X → ℂ) :
    hopForm ξ x y (fun z w => (a:ℂ)*U z w + (b:ℂ)*V z w + (c:ℂ)*W z w) =
      a * hopForm ξ x y U + b * hopForm ξ x y V + c * hopForm ξ x y W := by
  unfold hopForm
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,
    Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

def channelDensity {E : Region d L} {κ : Type} [Fintype κ]
    (φ : Sites d L → ℝ) (T : Matrix ↥(layer I J) ↥E ℂ) (F : κ → Fock ↥E)
    (u w : ↥(layer I J)) : ℂ :=
  ∑ i : κ, ∑ y₁ : ↥E, ∑ y₂ : ↥E,
    ((φ u.1 : ℂ) * T u y₁) *
      ⟪annihilate y₂ (F i), annihilate y₁ (F i)⟫_ℂ *
      conj ((φ w.1 : ℂ) * T w y₂)

lemma hop_channel {E : Region d L} {κ : Type} [Fintype κ]
    (φ : Sites d L → ℝ) (T : Matrix ↥(layer I J) ↥E ℂ) (F : κ → Fock ↥E)
    (ξ : Sites d L → Spinor) (x y : ↥(layer I J))
    (hx : sq2 (ξ x.val) = 1) (hy : sq2 (ξ y.val) = 1) :
    hopForm (fun z => ξ z.val) x y (channelDensity φ T F) =
      ∑ i, ∑ Y, sq2 (modTexVec φ T ξ (F i) Y y - modTexVec φ T ξ (F i) Y x) := by
  let v := fun (i : κ) (Y : Finset ↥E) (u : ↥(layer I J)) =>
    (φ u.val:ℂ) * ∑ a : ↥E, T u a * (annihilate a (F i)) Y
  have he : channelDensity φ T F =
      fun u w => ∑ i, ∑ Y, v i Y u * conj (v i Y w) := by
    funext u w
    exact Finset.sum_congr rfl fun i _ => (modTexVec_ip_sum_eq φ T ξ (F i) u w).symm
  rw [he,hopForm_sum _ _ _ _ (fun i u w => ∑ Y, v i Y u * conj (v i Y w))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hopForm_sum _ _ _ _ (fun Y u w => v i Y u * conj (v i Y w))]
  exact Finset.sum_congr rfl fun Y _ =>
    hopForm_rank_one (fun z : ↥(layer I J) => ξ z.val) x y hx hy (v i Y)

theorem hop_three_channels {κ κ' : Type} [Fintype κ] [Fintype κ']
    (φ φ' ψ : Sites d L → ℝ)
    (T : Matrix ↥(layer I J) ↥Iᶜ ℂ) (T' : Matrix ↥(layer I J) ↥Jᶜ ℂ)
    (F : κ → Fock ↥Iᶜ) (G : κ' → Fock ↥Jᶜ)
    (γ₀ : Matrix ↥(layer I J) ↥(layer I J) ℂ)
    (ξ : Sites d L → Spinor) (x y : ↥(layer I J))
    (hx : sq2 (ξ x.val) = 1) (hy : sq2 (ξ y.val) = 1)
    (a b : ℝ) :
    let U := channelDensity φ T F
    let V := channelDensity φ' T' G
    let Z := fun u w : ↥(layer I J) => (ψ u.1:ℂ) * γ₀ u w * (ψ w.1:ℂ)
    hopForm (fun z => ξ z.val) x y
      (fun u w => (b:ℂ) * U u w + (a:ℂ) * V u w + (a:ℂ) * (b:ℂ) * Z u w) =
      b * (∑ i, ∑ Y, sq2 (modTexVec φ T ξ (F i) Y y - modTexVec φ T ξ (F i) Y x)) +
      a * (∑ i, ∑ Y, sq2 (modTexVec φ' T' ξ (G i) Y y - modTexVec φ' T' ξ (G i) Y x)) +
      a*b * seaPairForm ψ γ₀ ξ x y := by
  intro U V Z
  have h := hopForm_three (fun z : ↥(layer I J) => ξ z.val) x y b a (a*b) U V Z
  rw [Complex.ofReal_mul] at h
  exact h.trans (by rw [show hopForm (fun z => ξ z.val) x y U = _ from
    hop_channel φ T F ξ x y hx hy,show hopForm (fun z => ξ z.val) x y V = _ from
    hop_channel φ' T' G ξ x y hx hy]; rfl)

end WeakExchange.JointState
