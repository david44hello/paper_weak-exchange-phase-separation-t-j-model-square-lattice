-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointArcStep
public import WeakExchange.JointWeightStep
import Mathlib

/-! # Uniform sea-bond bounds with the improved regular-cell rate -/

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
local instance instDecidableEqSitesJCap {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

open GluePrice

def edgeCap (d : Dim) : ℝ := 208 + seaPartGradConst d

lemma edgeCap_pos (d : Dim) : 0 < edgeCap d := by
  unfold edgeCap
  have := seaPartGradConst_pos d
  positivity

lemma edge_bound {v w R c : ℝ} {m n : Fin 3 → ℝ} {t : ℝ}
    (d : Dim) (deep : Prop) [Decidable deep]
    (hr : 0 < R) (hw : 0 < w) (hv : v ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hl : R*|v-t| ≤ c) (hn : v ≠ 0 ∨ t ≠ 0 → R * vecNorm (n-m) ≤ 24/w) :
    seaBondTerm d R w v t m n deep ≤ c^2 + (192 + seaPartGradConst d) / w^2 := by
  have hC := seaPartGradConst_pos d
  by_cases he : v ≠ 0 ∨ t ≠ 0
  swap
  · push Not at he
    simp [seaBondTerm,he.1,he.2]
    positivity
  have h₁ := pow_le_pow_left₀ (mul_nonneg hr.le (abs_nonneg _)) hl 2
  rw [abs_sub_comm,mul_pow,sq_abs] at h₁
  have h₂ := pow_le_pow_left₀ (mul_nonneg hr.le (vecNorm_nonneg _)) (hn he) 2
  rw [mul_pow,sq_vecNorm,div_pow] at h₂
  have h₃ : v^2 + t^2 ≤ 2 := by
    linarith [pow_le_one₀ hv.1 hv.2 (n := 2),pow_le_one₀ ht.1 ht.2 (n := 2)]
  have ha := mul_le_mul h₃ h₂ (mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _)) (by norm_num)
  have hb : (if deep then 0 else seaPartGradConst d / w^2) ≤ seaPartGradConst d / w^2 :=
    by split <;> first | exact le_rfl | positivity
  have hc := mul_le_mul h₃ hb (by split <;> positivity) (by norm_num)
  unfold seaBondTerm
  rw [add_div (192:ℝ)]
  linear_combination h₁ + ha / 6 + hc / 2

namespace Side
variable (s : Side W τ P ι κ)

variable {ζ η : ℝ} (H : SpinScales d L R w ς ζ η kc)
  (K : Cells d L R w) (ω : ReadSpace W τ P ι) {x : Sites d L} {u : Spinor}


theorem bond_cap_field {N : Region d L} {n : Sites d L → Fin 3 → ℝ}
    (hR : 1 ≤ R) (hW : 24 ≤ w) {a : Fin d.toNat}
    (hfield : FieldControl R w W N n x a) (hu : sq2 u = 1) (hn : ∀ z, vecNormSq (n z) = 1) :
    let y := x + Pi.single a 1
    sideBond R w u W N n x y ≤ edgeCap d ∧
      (regularBond R w N (blochVec u) n x y → sideBond R w u W N n x y ≤ edgeCap d/w^2) := by
  intro y
  have hw : 0 < w := by linarith [hW]
  have hr : 0 < R := by linarith [hR]
  have hxy := weight_step_field hR hW hfield (blochVec u)
  have hbound (c : ℝ) (hc : R * |seaWeightOne R w (blochVec u) W N n x -
      seaWeightOne R w (blochVec u) W N n y| ≤ c) :
      sideBond R w u W N n x y ≤ c^2 + (192 + seaPartGradConst d)/w^2 :=
    edge_bound d _ hr hw (seaWeightOne_mem_Icc ..) (seaWeightOne_mem_Icc ..) hc
      (arc_step_field hR hW hfield hu hn)
  constructor
  · refine (hbound 4 hxy.1).trans ?_
    have he : (192 + seaPartGradConst d)/w^2 ≤ 192 + seaPartGradConst d :=
      div_le_self (by linarith [seaPartGradConst_pos d]) (one_le_pow₀ (by linarith [hW]))
    unfold edgeCap
    linarith
  · intro hg
    refine (hbound (4/w) (hxy.2 hg)).trans_eq ?_
    unfold edgeCap
    ring

include H in
theorem bond_cap (hζ : 3*ζ+1/R ≤ w) (hu : sq2 u = 1) (hx : x ∈ outerBand R w W)
    (a : Fin d.toNat) :
    let N := s.nonfull K η ω
    let n := s.dir ς kc ω
    let y := x + Pi.single a 1
    sideBond R w u W N n x y ≤ edgeCap d ∧
      (regularBond R w N (blochVec u) n x y → sideBond R w u W N n x y ≤ edgeCap d/w^2) :=
  bond_cap_field H.hR H.hw (N := s.nonfull K η ω) (n := s.dir ς kc ω) (W := W) (x := x) (a := a)
    (s.dir_step H K ω hζ hx a) hu (s.dir_unit H.hς kc ω)

end Side
end WeakExchange.JointState
