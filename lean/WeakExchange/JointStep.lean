-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointCharges
import Mathlib

/-! # Control of one-step spin changes at the actual sea boundary -/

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
local instance instDecidableEqSitesJStep {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

namespace Side
variable (s : Side W τ P ι κ)


open GluePrice

variable {ζ η : ℝ} (H : SpinScales d L R w ς ζ η kc)
  (K : Cells d L R w) (ω : ReadSpace W τ P ι) {x : Sites d L}

include H in
theorem dir_step (hζ : 3*ζ+1/R ≤ w) (hx : x ∈ outerBand R w W)
    (a : Fin d.toNat)
    (hu : w < rescaledDist R W x ∨ w < rescaledDist R W (x + Pi.single a 1))
    (hg : gWeight R (s.nonfull K η ω) x ≠ 0 ∨
      gWeight R (s.nonfull K η ω) (x + Pi.single a 1) ≠ 0) :
    R * vecNorm (s.dir ς kc ω x - s.dir ς kc ω (x + Pi.single a 1)) ≤ 3 / w^3 := by
  let y := x + Pi.single a 1
  have hw : 24 ≤ w := H.hw
  have hp : 0 < w := by linarith
  have hr : 0 < R := by linarith [H.hR]
  have ha : torusMaxDist x y ≤ 1 := torusMaxDist_add_single_le_one x a
  have hd : (torusMaxDist x y:ℝ)/R ≤ 1/R :=
    div_le_div_of_nonneg_right (by exact_mod_cast ha) hr.le
  have hxN : x ∉ s.nonfull K η ω := by
    intro hb
    rcases hg with hxg|hyg
    · exact hxg (gWeight_eq_zero_of_mem hr hb)
    · refine hyg (gWeight_eq_zero_of_near hr hb ?_)
      rw [torusMaxDist_comm']
      exact le_trans (by exact_mod_cast ha) H.hR
  obtain ⟨hxW,hx5⟩ := Finset.mem_filter.mp hx
  obtain ⟨z,_,hxz,hf⟩ := s.full_at hxN (Finset.mem_compl.mp hxW) hx5
  obtain ⟨p,hp₀,hs⟩ := s.full_spin hf
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((abs_rescaledDist_sub_le hr W x y).trans hd)
  change w < rescaledDist R W x ∨ w < rescaledDist R W y at hu
  have ht : 3*ζ ≤ rescaledDist R W x ∧ 3*ζ ≤ rescaledDist R W y := by
    rcases hu with h|h <;> constructor <;> linarith
  have hyW : y ∈ Wᶜ := Finset.mem_compl.mpr fun h => by
    have he := rescaledDist_eq_zero_of_mem R h
    linarith [ht.2,H.hζ]
  have hxx : (torusMaxDist x x:ℝ)/R ≤ w/16 := by
    rw [torusMaxDist_self',Nat.cast_zero,zero_div]
    linarith
  have hxy : (torusMaxDist x y:ℝ)/R ≤ w/16 := by linarith [(div_le_one hr).mpr H.hR]
  obtain ⟨hm,hx₀⟩ := s.near_mean H hp₀ hs (near_box hr (by linarith) hxz hxx) ht.1
  have hy₀ := (s.near_mean H hp₀ hs (near_box hr (by linarith) hxz hxy) ht.2).2
  let M := s.mean ς kc ω
  have hd₀ : euclidNorm3 (scaledGrad a R M x) ≤ (w^3)⁻¹ :=
    (Finset.single_le_sum (f := fun i => euclidNorm3 (scaledGrad i R M x))
      (fun _ _ => euclidNorm3_nonneg _) (Finset.mem_univ a)).trans
      ((le_add_of_nonneg_left (euclidNorm3_nonneg _)).trans hm)
  have hd₁ : R * euclidNorm3 (M y - M x) ≤ (w^3)⁻¹ := by
    rw [← abs_of_pos hr,← euclidNorm3_smul]
    exact hd₀
  change R * euclidNorm3 (s.dir ς kc ω x - s.dir ς kc ω y) ≤ _
  rw [s.dir_normalized H.hς hxW hx₀,s.dir_normalized H.hς hyW hy₀,
    show unitVec3 (M x) - unitVec3 (M y) = -(unitVec3 (M y) - unitVec3 (M x)) by abel,
    euclidNorm3_neg]
  have hv : 0 < euclidNorm3 (M y) := by change 3/4 ≤ euclidNorm3 (M y) at hy₀; linarith
  refine le_trans (mul_le_mul_of_nonneg_left
    (euclidNorm3_unitVec3_sub_le hv (show 0 < euclidNorm3 (M x) by dsimp [M]; linarith)) hr.le) ?_
  rw [mul_left_comm,div_eq_mul_one_div (3:ℝ),one_div]
  exact mul_le_mul ((div_le_iff₀ hv).mpr (by change 3/4 ≤ euclidNorm3 (M y) at hy₀; linarith))
    hd₁ (mul_nonneg hr.le (euclidNorm3_nonneg _)) (by norm_num)

end Side
end WeakExchange.JointState
