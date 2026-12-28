-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FieldControl
import Mathlib

/-! # Weight derivatives on typical and exceptional bonds -/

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
local instance instDecidableEqSitesJWt {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

namespace Side
variable (s : Side W τ P ι κ)

open GluePrice
variable {ζ η : ℝ} (H : SpinScales d L R w ς ζ η kc)
  (K : Cells d L R w) (ω : ReadSpace W τ P ι) {x : Sites d L} {u : Spinor}

def regularBond (R w : ℝ) (N : Region d L) (p : Fin 3 → ℝ)
    (n : Sites d L → Fin 3 → ℝ) (x y : Sites d L) : Prop :=
  gWeight R N x = 1 ∧ gWeight R N y = 1 ∧ gpWeight w p n x = 1

theorem weight_step_field {N : Region d L} {n : Sites d L → Fin 3 → ℝ}
    (hR : 1 ≤ R) (hW : 24 ≤ w) {a : Fin d.toNat}
    (hfield : FieldControl R w W N n x a) (p : Fin 3 → ℝ) :
    let ψ := seaWeightOne R w p W N n
    let y := x + Pi.single a 1
    R * |ψ x - ψ y| ≤ 4 ∧ (regularBond R w N p n x y → R * |ψ x - ψ y| ≤ 4/w) := by
  intro ψ y
  have hr : 0 < R := by linarith [hR]
  have hw : 0 < w := by linarith [hW]
  have hw₂ : 2 ≤ w := by linarith [hW]
  have ha : torusMaxDist x y ≤ 1 := torusMaxDist_add_single_le_one x a
  by_cases h : w < rescaledDist R W x ∨ w < rescaledDist R W y
  swap
  · push Not at h
    have hx₀ : ψ x = 0 := seaWeightOne_of_le_w hw p N n h.1
    have hy₀ : ψ y = 0 := seaWeightOne_of_le_w hw p N n h.2
    rw [hx₀,hy₀,sub_zero,abs_zero,mul_zero]
    exact ⟨by norm_num,fun _ => by positivity⟩
  by_cases hg : gWeight R N x ≠ 0 ∨ gWeight R N y ≠ 0
  swap
  · push Not at hg
    have he (z : Sites d L) (hz : gWeight R N z = 0) :
        ψ z = ramp01 (rescaledDist R W z - 4*w) := by
      unfold ψ
      rw [seaWeightOne_eq_max hw,hz,mul_zero,zero_mul,max_eq_right (ramp01_mem_Icc _).1]
    constructor
    · rw [he x hg.1,he y hg.2]
      have hb := abs_ramp01_sub_le (rescaledDist R W x - 4*w) (rescaledDist R W y - 4*w)
      rw [sub_sub_sub_cancel_right] at hb
      have h₁ := hb.trans (abs_rescaledDist_sub_le hr W x y)
      have h₂ := mul_le_mul_of_nonneg_left h₁ hr.le
      rw [mul_div_cancel₀ _ hr.ne'] at h₂
      exact h₂.trans (le_trans (by exact_mod_cast ha) (by norm_num : (1:ℝ) ≤ 4))
    · intro hb
      exact (zero_ne_one (hg.1.symm.trans hb.1)).elim
  have hs : R * vecNorm (n x - n y) ≤ 3/w^3 := hfield h hg
  have he : R*w*vecNorm (n x - n y) ≤ 1/w := by
    rw [mul_comm R,mul_assoc]
    refine (mul_le_mul_of_nonneg_left hs hw.le).trans ?_
    field_simp
    linarith [hW]
  constructor
  · refine (seaWeightOne_lipschitz_global hr hw₂ p W N n ha).trans ?_
    linarith [(div_le_one hw).mpr (by linarith : 1 ≤ w)]
  · intro hb
    refine (seaWeightOne_lipschitz_good hr hw p W N n ha hb.1 hb.2.1 hb.2.2).trans ?_
    refine (add_le_add le_rfl he).trans ?_
    field_simp
    linarith [Real.pi_lt_four]

include H in
theorem weight_step (hζ : 3*ζ+1/R ≤ w) (hx : x ∈ outerBand R w W)
    (a : Fin d.toNat) (p : Fin 3 → ℝ) :
    let N := s.nonfull K η ω
    let n := s.dir ς kc ω
    let ψ := seaWeightOne R w p W N n
    let y := x + Pi.single a 1
    R * |ψ x - ψ y| ≤ 4 ∧ (regularBond R w N p n x y → R * |ψ x - ψ y| ≤ 4/w) :=
  weight_step_field H.hR H.hw (N := s.nonfull K η ω) (n := s.dir ς kc ω) (W := W) (x := x) (a := a)
    (s.dir_step H K ω hζ hx a) p

end Side
end WeakExchange.JointState
