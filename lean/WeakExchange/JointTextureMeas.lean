-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointTextureRows
public import WeakExchange.Types
import Mathlib

/-! # Measurable spinor phases, averaging and the scalar transfer rows -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open HubbardDoping.Spin (Label dirVec dirVec_unit measurable_dirVec)
open Whitney

lemma measurable_spinorOfDir (j : Fin 2) :
    Measurable (fun u : Fin 3 → ℝ => spinorOfDir u j) := by
  have hs : MeasurableSet {u : Fin 3 → ℝ | ∑ a, (u a)^2 = 1} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have ht : MeasurableSet {u : Fin 3 → ℝ | 0 ≤ u 2} :=
    (isClosed_le continuous_const (continuous_apply _)).measurableSet
  unfold spinorOfDir
  simp only [ite_apply]
  refine Measurable.ite hs (Measurable.ite ht ?_ ?_) measurable_const
  all_goals fin_cases j <;> simp <;> fun_prop

lemma measurable_canonicalDirSpinor (j : Fin 2) :
    Measurable fun N : BlochDir => canonicalDirSpinor N j := by
  unfold canonicalDirSpinor
  simp only [ite_apply]
  refine Measurable.ite (measurableSet_singleton 0) measurable_const
    ((measurable_spinorOfDir j).comp ?_)
  refine measurable_pi_iff.mpr fun k => ?_
  simp only [PiLp.smul_apply,smul_eq_mul]
  exact measurable_id.norm.inv.mul (PiLp.continuous_apply 2 _ k).measurable

local instance instDecidableEqSitesTexMeas {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]

section Meas
variable {Ω : Type*} [MeasurableSpace Ω]
    {χ ξ : Ω → Sites d L → Spinor} (E : Region d L)
    (S : Sites d L → Sites d L → ℝ) (hχ : ∀ x, Measurable (fun ω => χ ω x))

omit [NeZero L] in
include hχ in
lemma measurable_textureN (x : Sites d L) : Measurable fun ω => textureN E S (χ ω) x := by
  have hb : Continuous (fun u : Spinor => blochDir u) := by
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun i => continuous_blochVec_apply i)
  unfold textureN avgOp
  refine Finset.measurable_sum _ fun y _ => ?_
  exact (hb.measurable.comp (hχ y)).const_smul (S x y)

omit [NeZero L] in
include hχ in
lemma measurable_mkTextureSpinor (B : Region d L) (x : Sites d L) :
    Measurable fun ω => mkTextureSpinor E S (χ ω) B x := by
  by_cases hx : x ∈ B
  · simp only [mkTextureSpinor,ite_eq_left hx]
    exact hχ x
  · simp only [mkTextureSpinor,ite_eq_right hx]
    exact measurable_pi_iff.mpr fun j =>
      (measurable_canonicalDirSpinor j).comp (measurable_textureN E S hχ x)

omit [NeZero L] in
include hχ in
lemma measurable_textureRows {X : Region d L} (hξ : ∀ x, Measurable (fun ω => ξ ω x))
    (x : ↥X) (y : ↥E) :
    Measurable fun ω => textureRows X E S (χ ω) (ξ ω) x y := by
  have hc : Continuous textureCutoff := (textureCutoff_contDiff (n := 1)).continuous
  have ht := hc.measurable.comp (measurable_textureN E S hχ x.val).norm
  refine ((Complex.continuous_ofReal.measurable.comp ht).mul measurable_const).mul ?_
  unfold ip dotProduct
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (Complex.continuous_conj.measurable.comp ((measurable_pi_apply i).comp
    (hχ y.val))).mul ((measurable_pi_apply i).comp (hξ x.val))

end Meas

def labelSpinor {ι : Type} (E : Region d L) (c : ↥E → ι) (ω : ι → Label ↥E)
    (x : Sites d L) : Spinor :=
  if hx : x ∈ E then dirVec (ω (c ⟨x,hx⟩)).1 else ![1,0]

omit [NeZero L] in
lemma labelSpinor_unit {ι : Type} (E : Region d L) (c : ↥E → ι) (ω : ι → Label ↥E)
    (x : Sites d L) : sq2 (labelSpinor E c ω x) = 1 := by
  unfold labelSpinor
  split
  · exact (sq2_eq_one_iff_ip _).mpr (dirVec_unit _)
  · simp [sq2,Fin.sum_univ_two]

omit [NeZero L] in
lemma measurable_labelSpinor {ι : Type} (E : Region d L) (c : ↥E → ι) (x : Sites d L) :
    Measurable fun ω => labelSpinor E c ω x := by
  by_cases hx : x ∈ E
  · simp only [labelSpinor,dite_eq_left hx]
    exact measurable_dirVec.comp (measurable_fst.comp (measurable_pi_apply _))
  · simp only [labelSpinor,dite_eq_right hx]
    exact measurable_const

end WeakExchange.JointState
