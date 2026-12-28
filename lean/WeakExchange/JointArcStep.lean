-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FieldControl
import Mathlib

/-! # The scaled gradient of the turned direction on an active sea bond -/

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
local instance instDecidableEqSitesJArc {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

open GluePrice
variable {x y : Sites d L} {u : Spinor} {n : Sites d L → Fin 3 → ℝ}

omit [NeZero L] in
lemma step_pi (hr : 0 < R) (hw : 0 < w) (ha : torusMaxDist x y ≤ 1) :
    R * (Real.pi/w * ((torusMaxDist x y:ℝ)/R)) ≤ 4/w := by
  have he : (torusMaxDist x y:ℝ) ≤ 1 := by exact_mod_cast ha
  calc
    _ = Real.pi/w * (torusMaxDist x y:ℝ) := by field_simp
    _ ≤ Real.pi/w := mul_le_of_le_one_right (by positivity) he
    _ ≤ _ := div_le_div_of_nonneg_right Real.pi_lt_four.le hw.le

lemma step_arc_far (hR : 1 ≤ R) (hw : 24 ≤ w)
    (hu : sq2 u = 1) (hn : ∀ z, vecNormSq (n z) = 1) (hy : 3*w ≤ rescaledDist R W y)
    (ha : torusMaxDist x y ≤ 1) :
    R * vecNorm (turnedDirOne R w u W n x - turnedDirOne R w u W n y) ≤ 24/w := by
  have hr : 0 < R := by linarith
  have hw' : 0 < w := by linarith
  have hd : (torusMaxDist x y:ℝ)/R ≤ 1 := (div_le_one hr).mpr (le_trans (by exact_mod_cast ha) hR)
  exact (mul_le_mul_of_nonneg_left (turnedDirOne_diff_le_of_three_w hr hw' hu W hn hy
    (hd.trans_lt (by linarith))) hr.le).trans ((step_pi hr hw' ha).trans
      (div_le_div_of_nonneg_right (by norm_num) hw'.le))

lemma step_arc_gap (hR : 1 ≤ R) (hw : 24 ≤ w) (hu : sq2 u = 1) (hn : ∀ z, vecNormSq (n z) = 1)
    (ha : torusMaxDist x y ≤ 1) (W : Region d L)
    (hgap : 1/w < vecNorm (n x + blochVec u) ∨ 1/w < vecNorm (n y + blochVec u))
    (hd : R * vecNorm (n x - n y) ≤ 3/w^3) :
    R * vecNorm (turnedDirOne R w u W n x - turnedDirOne R w u W n y) ≤ 24/w := by
  have hr : 0 < R := by linarith
  have hw' : 0 < w := by linarith
  have he : vecNorm (n x - n y) ≤ 1/(2*w) := by
    refine (le_mul_of_one_le_left (vecNorm_nonneg _) hR).trans (hd.trans ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 24) hw 2) hw'.le]
  have hh := abs_vecNorm_sub_le (n x + blochVec u) (n y + blochVec u)
  rw [add_sub_add_right_eq_sub] at hh
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hh.trans he)
  have idiv : 1/w = 2*(1/(2*w)) := by field_simp
  have hx : 1/(2*w) ≤ vecNorm (n x + blochVec u) := by rcases hgap with h|h <;> linarith
  have hy : 1/(2*w) ≤ vecNorm (n y + blochVec u) := by rcases hgap with h|h <;> linarith
  have ht := turnedDirOne_diff_le_of_antipodal_gap hr hw' hu W hn (by positivity) hx hy
  refine (mul_le_mul_of_nonneg_left ht hr.le).trans ?_
  rw [mul_add,mul_left_comm R (68 / _)]
  have hfac : 68/(1/(2*w)) * (3/w^3) ≤ 20/w := by
    field_simp
    linarith
  exact (add_le_add (step_pi hr hw' ha) ((mul_le_mul_of_nonneg_left hd
    (by positivity : (0:ℝ) ≤ 68/(1/(2*w)))).trans hfac)).trans_eq (by ring)

namespace Side
variable (s : Side W τ P ι κ) {ζ η : ℝ} (H : SpinScales d L R w ς ζ η kc)
    (K : Cells d L R w) (ω : ReadSpace W τ P ι)

theorem arc_step_field {N : Region d L} {n : Sites d L → Fin 3 → ℝ}
    (hR : 1 ≤ R) (hW : 24 ≤ w) {a : Fin d.toNat}
    (hfield : FieldControl R w W N n x a) (hu : sq2 u = 1) (hn : ∀ z, vecNormSq (n z) = 1)
    (hpos : seaWeightOne R w (blochVec u) W N n x ≠ 0 ∨
      seaWeightOne R w (blochVec u) W N n (x + Pi.single a 1) ≠ 0) :
    let t := turnedDirOne R w u W n
    R * vecNorm (t (x + Pi.single a 1) - t x) ≤ 24/w := by
  intro t
  let y := x + Pi.single a 1
  have hw : 0 < w := by linarith [hW]
  have hr : 0 < R := by linarith [hR]
  have ha : torusMaxDist x y ≤ 1 := torusMaxDist_add_single_le_one x a
  by_cases hx₁ : 3*w ≤ rescaledDist R W x
  · exact step_arc_far hR hW hu hn hx₁ (by rwa [torusMaxDist_comm'])
  rw [vecNorm_sub_comm]
  by_cases hy₁ : 3*w ≤ rescaledDist R W y
  · exact step_arc_far hR hW hu hn hy₁ ha
  have he (z) (hz : rescaledDist R W z < 3*w)
      (hp : seaWeightOne R w (blochVec u) W N n z ≠ 0) :
      w < rescaledDist R W z ∧ gWeight R N z ≠ 0 ∧
      1/w < vecNorm (n z + blochVec u) := by
    have ht := active_near hr hw hp hz
    rw [seaWeightOne,ite_eq_left (by linarith)] at hp
    exact ⟨ht.2.1, right_ne_zero_of_mul (left_ne_zero_of_mul hp),ht.2.2⟩
  rcases hpos with h|h
  · obtain ⟨hu₁,hg,hv⟩ := he x (lt_of_not_ge hx₁) h
    exact step_arc_gap hR hW hu hn ha W (.inl hv) (hfield (.inl hu₁) (.inl hg))
  · obtain ⟨hu₁,hg,hv⟩ := he y (lt_of_not_ge hy₁) h
    exact step_arc_gap hR hW hu hn ha W (.inr hv) (hfield (.inr hu₁) (.inr hg))

include H in
theorem arc_step (hu : sq2 u = 1) (hζ : 3*ζ+1/R ≤ w) (hx : x ∈ outerBand R w W)
    (a : Fin d.toNat)
    (hpos : seaWeightOne R w (blochVec u) W (s.nonfull K η ω) (s.dir ς kc ω) x ≠ 0 ∨
      seaWeightOne R w (blochVec u) W (s.nonfull K η ω) (s.dir ς kc ω) (x + Pi.single a 1) ≠ 0) :
    let t := turnedDirOne R w u W (s.dir ς kc ω)
    R * vecNorm (t (x + Pi.single a 1) - t x) ≤ 24/w :=
  arc_step_field H.hR H.hw (N := s.nonfull K η ω) (n := s.dir ς kc ω) (W := W) (x := x) (a := a)
    (s.dir_step H K ω hζ hx a) hu (s.dir_unit H.hς kc ω) hpos

end Side
end WeakExchange.JointState
