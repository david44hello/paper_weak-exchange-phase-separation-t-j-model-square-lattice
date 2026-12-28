-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointFullBands
public import WeakExchange.JointVariation
import Mathlib

/-! # Interior spin estimates for all active Whitney patches -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory Whitney Reading
local instance instDecidableEqSitesJSlow {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

open GluePrice

/-- Explicit scale tests for using the mean-spin estimate on both sides. -/
structure SpinScales (d : Dim) (L : ℕ) (R w ς ζ η : ℝ) (kc : ℕ) : Prop where
  hR : 1 ≤ R
  hw : 24 ≤ w
  hς : 0 < ς
  small : ς < 1
  hζ : 0 < ζ
  narrow : 3*ζ ≤ w
  thick : 1 ≤ ζ*R
  divides : 2^kc ∣ L
  lower : ς*ζ*R/2 ≤ ((2^kc:ℕ):ℝ)
  upper : ((2^kc:ℕ):ℝ) ≤ ς*ζ*R
  reach : ((2^kc:ℕ):ℝ)+1 ≤ R
  osc : spinOscFactor d ς ζ * Real.sqrt (max 0 η) ≤ (w^3)⁻¹

variable {η ζ : ℝ}

lemma near_box {K : Cells d L R w} {x y z : Sites d L} (hR : 0 < R) (hw : 1 ≤ w)
    (hx : x ∈ K.box z) (hxy : (torusMaxDist x y : ℝ)/R ≤ w/16) :
    y ∈ away d R (K.large z)ᶜ := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun u hu => ?_⟩
  have hx₀ := K.box_subset_away_large_compl z hx
  have h₁ : 19*w*R ≤ (torusMaxDist x u:ℝ) := (Finset.mem_filter.mp hx₀).2 u hu
  have h₂ : (torusMaxDist x u:ℝ) ≤ (torusMaxDist x y:ℝ) + (torusMaxDist y u:ℝ) := by
    exact_mod_cast GluePrice.torusMaxDist_triangle x y u
  linarith [le_mul_of_one_le_left hR.le hw,(div_le_iff₀ hR).mp hxy]

lemma away_of_depth {x : Sites d L} (hR : 0 < R) (hc : ζ ≤ rescaledDist R W x) :
    x ∈ away d (ζ*R) (Wᶜ)ᶜ := by
  rw [compl_compl]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun y hy => ?_⟩
  have h : ζ*R ≤ (distSet x W:ℝ) := (le_div_iff₀ hR).mp hc
  exact h.trans (Nat.cast_le.mpr (distSet_le_of_mem x hy))

namespace Side
variable (s : Side W τ P ι κ)

variable (H : SpinScales d L R w ς ζ η kc)

include H in
omit [Fintype ι] [DecidableEq ι] in
lemma near_mean {ω : ReadSpace W τ P ι} {B : Region d L} {p : Fin 3 → ℝ}
    (hp : euclidNorm3 p = 1)
    (h : (∑ z ∈ B ∩ Wᶜ, ∑ j, (s.original ω z j - p j)^2) / R^d.toNat ≤ η)
    {x : Sites d L} (hx : x ∈ away d R Bᶜ) (hd : 3*ζ ≤ rescaledDist R W x) :
    euclidNorm3 (s.mean ς kc ω x - p) +
      ∑ a, euclidNorm3 (scaledGrad a R (s.mean ς kc ω) x) ≤ (w^3)⁻¹ ∧
    3/4 ≤ euclidNorm3 (s.mean ς kc ω x) := by
  have hR : 0 < R := by linarith [H.hR]
  have ht := (mean_spin_and_grad_le_uniform H.hς H.small.le H.hζ hR H.thick H.divides
    H.lower H.upper H.reach h hx (away_of_depth hR hd)).trans H.osc
  refine ⟨ht,euclidNorm3_ge_three_quarters_of_sub_le hp ?_⟩
  have hw3 : (24:ℝ)^3 ≤ w^3 := pow_le_pow_left₀ (by norm_num) H.hw _
  exact le_trans ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    euclidNorm3_nonneg _)).trans ht) (by
      rw [inv_eq_one_div,div_le_div_iff₀ (by linarith : 0 < w^3) (by norm_num : (0:ℝ) < 4)]
      linarith)

include H in
omit [Fintype ι] [DecidableEq ι] in
lemma near_direction {ω : ReadSpace W τ P ι} {B : Region d L} {p : Fin 3 → ℝ}
    (hp : euclidNorm3 p = 1)
    (h : (∑ z ∈ B ∩ Wᶜ, ∑ j, (s.original ω z j - p j)^2) / R^d.toNat ≤ η)
    {x : Sites d L} (hx : x ∈ away d R Bᶜ) (hd : 3*ζ ≤ rescaledDist R W x) :
    euclidNorm3 (s.dir ς kc ω x - p) ≤ 3 / w^3 := by
  have hxW : x ∈ Wᶜ := Finset.mem_compl.mpr fun ha => by
    rw [rescaledDist_eq_zero_of_mem R ha] at hd
    linarith [H.hζ]
  obtain ⟨ht,h₁⟩ := s.near_mean H hp h hx hd
  have hv : 0 < euclidNorm3 (s.mean ς kc ω x) := by linarith
  rw [s.dir_normalized H.hς hxW h₁]
  have hw : 0 < w := by linarith [H.hw]
  refine (euclidNorm3_unitVec3_sub_unit_le hv hp).trans ?_
  rw [div_eq_mul_one_div (3:ℝ),one_div]
  exact mul_le_mul ((div_le_iff₀ hv).mpr (by linarith))
    ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => euclidNorm3_nonneg _)).trans ht)
    (euclidNorm3_nonneg _) (by norm_num)

include H in
theorem slow (K : Cells d L R w) (ω : ReadSpace W τ P ι) :
    SlowOn R w W (s.nonfull K η ω) (s.dir ς kc ω) := by
  intro x y hx hx₁ hx₂ hy₁ _ hxy
  have hw : 1 ≤ w := by linarith [H.hw]
  have hR : 0 < R := by linarith [H.hR]
  have hxW : x ∉ W := fun ha => by rw [rescaledDist_eq_zero_of_mem R ha] at hx₁; linarith
  obtain ⟨z,_,hxz,hfull⟩ := s.full_at hx hxW (by linarith)
  obtain ⟨p,hp,h⟩ := s.full_spin hfull
  have hxx : (torusMaxDist x x:ℝ)/R ≤ w/16 := by
    rw [torusMaxDist_self',Nat.cast_zero,zero_div]
    linarith
  have hi := s.near_direction H hp h (near_box hR hw hxz hxx) (H.narrow.trans hx₁.le)
  have hj := s.near_direction H hp h (near_box hR hw hxz hxy) (H.narrow.trans hy₁.le)
  have he : s.dir ς kc ω x - s.dir ς kc ω y =
      (s.dir ς kc ω x - p) + -(s.dir ς kc ω y - p) := by abel
  rw [he]
  refine (euclidNorm3_add_le _ _).trans ?_
  rw [euclidNorm3_neg]
  exact (add_le_add hi hj).trans_eq (by ring)

end Side
end WeakExchange.JointState
