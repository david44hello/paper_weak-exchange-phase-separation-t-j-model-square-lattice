-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyFields
import Mathlib

/-! # Integrability and Lemma 10.1 for the exterior coherent resolution -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney
open scoped ComplexConjugate

variable {d : Dim} {L kc l : ℕ} [NeZero L] {ς : ℝ} {I : Region d L}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]


variable (c : Sites d L → ι) (A : Finset ι) (Y : Region d L) (g : Sector d L)

omit [Fintype ι] [NeZero L] in
lemma meas_chi (x : Sites d L) : Measurable fun ω => chi c A ω x := by
  by_cases hx : c x ∈ A
  · simp only [chi, dite_eq_left hx]
    exact measurable_dirVec.comp (measurable_fst.comp (measurable_pi_apply _))
  · simp only [chi, dite_eq_right hx]
    exact measurable_const

lemma meas_field (x : Sites d L) : Measurable fun ω => field c A Y g ω x := by
  unfold field
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j => ?_)
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun σ => ?_)
  by_cases hx : c x ∈ A
  · simp only [extSpinorVec, dite_eq_left hx]
    exact (Complex.continuous_conj.measurable.comp ((measurable_pi_apply j).comp
      (measurable_dirVec.comp (measurable_fst.comp (measurable_pi_apply _))))).mul
      (measurable_partAmpl_apply ..)
  · simp only [extSpinorVec, dite_eq_right hx]
    exact measurable_const

lemma meas_avg (I : Region d L) (ς : ℝ) (kc : ℕ) (x : Sites d L) :
    Measurable fun ω => avgOp Iᶜ (kernel I ς kc) (field c A Y g ω) x :=
  Finset.measurable_sum _ fun z _ => (meas_field c A Y g z).const_smul (kernel I ς kc x z)

lemma int_mass (hE : ∀ x, x ∈ Iᶜ ↔ c x ∈ A) (ς : ℝ) (kc : ℕ) (x : Sites d L) :
    Integrable (fun ω => avgOp Iᶜ (kernel I ς kc) (fun z => ‖field c A Y g ω z‖ ^ 2) x)
      (μ d L A) := by
  unfold avgOp
  refine integrable_finsetSum _ fun z hz => ?_
  simp only [field_sq c A Y g _ z ((hE z).mp hz), smul_eq_mul]
  exact (integral_sqn_partAmpl c A (insert z Y) (g z)).1.const_mul _

private lemma int_diff_sq {α V : Type} [MeasurableSpace α] [NormedAddCommGroup V]
    {ν : Measure α} {u v : α → V} {a b : α → ℝ}
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (hu : Measurable u) (hv : Measurable v)
    (ha : Integrable a ν) (hb : Integrable b ν)
    (hu' : ∀ ω, ‖u ω‖ ^ 2 ≤ a ω) (hv' : ∀ ω, ‖v ω‖ ^ 2 ≤ b ω) :
    Integrable (fun ω => ‖u ω - v ω‖ ^ 2) ν := by
  refine ((ha.add hb).const_mul 2).mono' (((hu.sub hv).norm.pow_const 2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change _ ≤ 2 * (a ω + b ω)
  have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u ω) (v ω)) 2
  nlinarith only [ht, hu' ω, hv' ω, sq_nonneg (‖u ω‖ - ‖v ω‖)]

lemma int_whit (hE : ∀ x, x ∈ Iᶜ ↔ c x ∈ A) (hL : 2^kc ∣ L) (ς : ℝ) (x y : Sites d L) :
    Integrable (fun ω => whit c A I ς kc Y g ω x y) (μ d L A) := by
  have h := (whitney_markov hL ς Iᶜ).toIsAveragingKernel
  exact int_diff_sq (meas_avg c A Y g I ς kc x) (meas_avg c A Y g I ς kc y)
    (int_mass c A Y g hE ς kc x) (int_mass c A Y g hE ς kc y)
    (fun ω => norm_avgOp_sq_le h (field c A Y g ω) x)
    (fun ω => norm_avgOp_sq_le h (field c A Y g ω) y)

lemma int_angle (hE : ∀ x, x ∈ Iᶜ ↔ c x ∈ A) (hL : 2^kc ∣ L) (ς : ℝ) (x y : Sites d L) :
    Integrable (fun ω => angle c A I ς kc Y g ω x y) (μ d L A) := by
  have h := (whitney_markov hL ς Iᶜ).toIsAveragingKernel
  have hn := JointState.measurable_textureN Iᶜ (kernel I ς kc) (meas_chi c A)
  have hi := int_mass c A Y g hE ς kc x
  refine (hi.const_mul 4).mono'
    ((((hn x).sub (hn y)).norm.pow_const 2).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (angle_nn ..)]
  have hu (z) (hz : z ∈ Iᶜ) : ∑ i, ‖chi c A ω z i‖ ^ 2 = 1 := by
    simp only [chi, dite_eq_left ((hE z).mp hz)]
    exact dirVec_norm_sq_sum _
  let N := textureN Iᶜ (kernel I ς kc) (chi c A ω)
  have hn' : ‖N x - N y‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    exact (add_le_add (norm_textureN_le_one h hu x)
      (norm_textureN_le_one h hu y)).trans (by norm_num)
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (norm_nonneg _) hn' 2).trans (by norm_num : (2:ℝ)^2 ≤ 4))
    (Finset.sum_nonneg fun _ _ => smul_nonneg (whitneyKernel_nonneg ..) (sq_nonneg _))

omit [Fintype ι] in
lemma tex_point (hL : 2^kc ∣ L) (I : Region d L) (ς : ℝ) (ω : Labels d L A)
    (x y : Sites d L) :
    tex c A I ς kc Y g ω x y ≤
      2 * whit c A I ς kc Y g ω x y + 648 * angle c A I ς kc Y g ω x y := by
  simpa only [tex, textureGM, whit, angle, show 2 * ((16:ℝ)+2)^2 = 648 by norm_num] using
    lemma_10_1_pointwise isTextureCutoff_textureCutoff
      (whitney_markov hL ς Iᶜ).toIsAveragingKernel (chi c A ω) (field c A Y g ω) x y

private lemma meas_mat (i j : Fin 2) : Measurable fun N => textureMat textureCutoff N i j := by
  have hc : Continuous textureCutoff := (textureCutoff_contDiff (n := 1)).continuous
  have ht := hc.measurable.comp (measurable_id (α := BlochDir)).norm
  simp only [textureMat_eq_conjPauli_sum, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul]
  refine Measurable.add ((Complex.continuous_ofReal.measurable.comp
    (ht.div_const 2)).mul measurable_const) ?_
  refine Finset.measurable_sum _ fun a _ => ?_
  exact (Complex.continuous_ofReal.measurable.comp (ht.mul
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) a).measurable.div
    ((measurable_id (α := BlochDir)).norm.const_mul 2)))).mul measurable_const

lemma meas_G (I : Region d L) (ς : ℝ) (kc : ℕ) (x : Sites d L) :
    Measurable fun ω => textureGM Iᶜ (kernel I ς kc) (chi c A ω) (field c A Y g ω) x := by
  have hn := JointState.measurable_textureN Iᶜ (kernel I ς kc) (meas_chi c A) x
  unfold textureGM textureG matActSpinor
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((meas_mat i j).comp hn).smul
    ((PiLp.continuous_apply 2 _ j).measurable.comp (meas_avg c A Y g I ς kc x))

theorem int_tex (hE : ∀ x, x ∈ Iᶜ ↔ c x ∈ A) (hL : 2^kc ∣ L) (ς : ℝ) (x y : Sites d L) :
    Integrable (fun ω => tex c A I ς kc Y g ω x y) (μ d L A) := by
  have hi := ((int_whit c A Y g hE hL ς x y).const_mul 2).add
    ((int_angle c A Y g hE hL ς x y).const_mul 648)
  refine hi.mono' ((((meas_G c A Y g I ς kc x).sub
    (meas_G c A Y g I ς kc y)).norm.pow_const 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ tex c A I ς kc Y g ω x y from sq_nonneg _)]
  exact tex_point c A Y g hL I ς ω x y

lemma int_allowed (hg : IsHoleFamily Y g) (hl : 5 ≤ l) (hp : IsCellPartition d l c A)
    (x y : Sites d L) (ha : (torusGraph d.toNat L).Adj x y) :
    Integrable (fun ω => allowed c A Y g ω x y) (μ d L A) := by
  by_cases hx : c x ∈ A
  case neg => simp [allowed,hx]
  by_cases hy : c y ∈ A
  case neg => simp [allowed,hy]
  simp only [allowed, dite_eq_left hx, dite_eq_left hy]
  by_cases hc : c x = c y
  · by_cases hxY : x ∈ Y
    case pos => simp [hxY]
    by_cases hyY : y ∈ Y
    case pos => simp [hyY]
    have he : (⟨c y,hy⟩ : ↥A) = ⟨c x,hx⟩ := Subtype.ext hc.symm
    simpa only [hxY,hyY,not_false_eq_true,true_and,he] using
      (free_bond_ext_bound c A Y hx hc hxY hyY (g x) (g y) (hg.2 x)).1
  · obtain ⟨_,_,h⟩ := lemma_8_4_walls_holeFamily d
    exact (h l c A Y g x y hx hy hl hp hc ha hg).1

lemma int_free (hg : IsHoleFamily Y g) (hl : 5 ≤ l) (hp : IsCellPartition d l c A)
    (x y : Sites d L) (ha : (torusGraph d.toNat L).Adj x y) :
    Integrable (fun ω => free c A Y g ω x y) (μ d L A) := by
  by_cases hc : c x = c y
  · simpa only [free,hc,ite_true] using int_allowed c A Y g hg hl hp x y ha
  · simp [free,hc]

lemma int_marked (hl : 5 ≤ l) (hp : IsCellPartition d l c A) (x : Sites d L) :
    Integrable (fun ω => marked c A Y g ω x) (μ d L A) := by
  obtain ⟨_,_,h⟩ := lemma_8_3_marks d
  exact (h l c A Y (g x) x hl hp).1

end WeakExchange.CrudeApply
