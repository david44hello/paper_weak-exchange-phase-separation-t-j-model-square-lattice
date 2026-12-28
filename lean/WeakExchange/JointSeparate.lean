-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointKinResolved
import Mathlib

/-! # Separating the two label integrals and the sea by positivity -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory

lemma three_integrals {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {m a : X → ℝ} {n b : Y → ℝ} {s : X × Y → ℝ}
    (hm : Integrable m μ) (hn : Integrable n ν)
    (h₁ : ∫ x, m x ∂μ = 1) (h₂ : ∫ y, n y ∂ν = 1)
    (hm0 : ∀ x, 0 ≤ m x) (hn0 : ∀ y, 0 ≤ n y)
    (ha : Measurable a) (hb : Measurable b)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ y, 0 ≤ b y) (hs0 : ∀ z, 0 ≤ s z)
    (h : Integrable (fun z : X × Y => n z.2 * a z.1 + m z.1 * b z.2 + s z) (μ.prod ν)) :
    Integrable a μ ∧ Integrable b ν ∧ Integrable s (μ.prod ν) ∧
    (∫ z : X × Y, n z.2 * a z.1 + m z.1 * b z.2 + s z ∂μ.prod ν) =
      (∫ x, a x ∂μ) + (∫ y, b y ∂ν) + ∫ z, s z ∂μ.prod ν := by
  have hleft : Integrable (fun z : X × Y => n z.2 * a z.1) (μ.prod ν) := by
    refine h.mono' ((hn.aestronglyMeasurable.comp_snd).mul
      (ha.comp measurable_fst).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hn0 _) (ha0 _))]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (hm0 _) (hb0 _)))
      (le_add_of_nonneg_right (hs0 z))
  have hright : Integrable (fun z : X × Y => m z.1 * b z.2) (μ.prod ν) := by
    refine h.mono' ((hm.aestronglyMeasurable.comp_fst).mul
      (hb.comp measurable_snd).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hm0 _) (hb0 _))]
    exact le_trans (le_add_of_nonneg_left (mul_nonneg (hn0 _) (ha0 _)))
      (le_add_of_nonneg_right (hs0 z))
  have hs : Integrable s (μ.prod ν) := by
    refine (h.sub (hleft.add hright)).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply,Pi.add_apply]
    ring
  have hi : Integrable a μ := by
    simpa only [integral_mul_const,h₂,one_mul] using hleft.integral_prod_left
  have hj : Integrable b ν := by
    simpa only [integral_mul_const,h₁,one_mul] using hright.integral_prod_right
  have hlr : Integrable (fun z : X × Y => n z.2 * a z.1 + m z.1 * b z.2)
      (μ.prod ν) := hleft.add hright
  refine ⟨hi,hj,hs,?_⟩
  rw [integral_add hlr hs,integral_add hleft hright,
    (independent_marginals hm hn h₁ h₂ hi hj).2.2.1,
    (independent_marginals hm hn h₁ h₂ hi hj).2.2.2]

local instance instDecidableEqSitesSeparate {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {I J W : Region d L} {κ : Type} [Fintype κ]

lemma nsqSide_nonneg (F : κ → TJConf ↥W → Fock ↥Wᶜ) :
    0 ≤ nsqSide F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma boundarySum_nonneg (F : κ → TJConf ↥W → Fock ↥Wᶜ) (ξ : Sites d L → Spinor) :
    0 ≤ boundarySum F ξ := by
  refine Finset.sum_nonneg fun e _ => ?_
  split
  · unfold boundaryEdgeCost
    refine Finset.sum_nonneg fun a _ => ?_
    split
    · refine add_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun Y _ => ?_)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      split
      · exact sq_nonneg _
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl
  · exact le_rfl

lemma layerPairs_nonneg {p : ↥(layer I J) → ↥(layer I J) → ℝ} (h : ∀ x y, 0 ≤ p x y) :
    0 ≤ layerPairs p := by
  refine div_nonneg (Finset.sum_nonneg fun e _ => ?_) (by norm_num)
  split
  · exact h _ _
  · exact le_rfl

lemma channel_nonneg (φ : Sites d L → ℝ) (T : Matrix ↥(layer I J) ↥Wᶜ ℂ)
    (ξ : Sites d L → Spinor) (F : κ → TJConf ↥W → Fock ↥Wᶜ) :
    0 ≤ layerPairs (channelPair φ T ξ F) + boundarySum F ξ := by
  refine add_nonneg (layerPairs_nonneg fun x y => ?_) (boundarySum_nonneg F ξ)
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end WeakExchange.JointState
