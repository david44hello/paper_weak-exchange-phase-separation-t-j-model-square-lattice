-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointDeep
import Mathlib

/-! # Exact separation of the two one-sided sea bond costs -/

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
local instance instDecidableEqSitesJSep {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

open GluePrice

def Separated (R w : ℝ) (I J : Region d L) : Prop :=
  ∀ z, 8*w+4 ≤ rescaledDist R I z + rescaledDist R J z

def Far (R w : ℝ) (I : Region d L) (x : Sites d L) :=
  4*w+1 ≤ rescaledDist R I x

omit [NeZero L] in
lemma Separated.symm (h : Separated R w I J) : Separated R w J I :=
  fun z => by linarith [h z]

lemma Separated.edge (h : Separated R w I J) (hR : 1 ≤ R) {x y : Sites d L}
    (he : torusMaxDist x y ≤ 1) :
    (Far R w I x ∧ Far R w I y) ∨ (Far R w J x ∧ Far R w J y) := by
  have hr : 0 < R := by linarith
  have hc : (torusMaxDist x y:ℝ)/R ≤ 1 :=
    (div_le_one hr).mpr (le_trans (by exact_mod_cast he) hR)
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((abs_rescaledDist_sub_le hr I x y).trans hc)
  unfold Far
  by_cases hx : 4*w+1 ≤ rescaledDist R I x ∧ 4*w+1 ≤ rescaledDist R I y
  · exact .inl hx
  right
  rcases not_and_or.mp hx with hx|hy <;> constructor <;> linarith [h x,h y]

def seaBondTerm (d : Dim) (R w : ℝ) (u v : ℝ) (m n : Fin 3 → ℝ) (deep : Prop)
    [Decidable deep] : ℝ :=
  R^2 * (v-u)^2 + (1/6:ℝ) * (u^2+v^2) * (R^2 * vecNormSq (n-m)) +
    (1/2:ℝ) * (u^2+v^2) * (if deep then 0 else seaPartGradConst d / w^2)

def sideBond (R w : ℝ) (u : Spinor) (I N : Region d L)
    (n : Sites d L → Fin 3 → ℝ) (x y : Sites d L) : ℝ :=
  let ψ := seaWeightOne R w (blochVec u) I N n
  let t := turnedDirOne R w u I n
  seaBondTerm d R w (ψ x) (ψ y) (t x) (t y)
    (4*w ≤ rescaledDist R I x ∧ 4*w ≤ rescaledDist R I y)

def jointBond (R w : ℝ) (I J : Region d L) (ψ : Sites d L → ℝ)
    (n : Sites d L → Fin 3 → ℝ) (x y : Sites d L) : ℝ :=
  seaBondTerm d R w (ψ x) (ψ y) (n x) (n y)
    (4*w ≤ rescaledDist R I x ∧ 4*w ≤ rescaledDist R J x ∧
      4*w ≤ rescaledDist R I y ∧ 4*w ≤ rescaledDist R J y)

variable {u : Spinor} {x y : Sites d L} {n n' : Sites d L → Fin 3 → ℝ}
    {N N' : Region d L}

omit [NeZero L] in
lemma Far.constant (hx : Far R w I x) (hw : 0 < w) (hu : sq2 u = 1)
    (hn : ∀ z, vecNormSq (n z) = 1) :
    turnedDirOne R w u I n x = blochVec u :=
  turnedDirOne_of_three_w_le hw hu hn (by unfold Far at hx; linarith)

omit [NeZero L] in
lemma Far.side_zero (hx : Far R w I x) (hy : Far R w I y) (hw : 0 < w) (hu : sq2 u = 1)
    (hn : ∀ z, vecNormSq (n z) = 1) (N : Region d L) : sideBond R w u I N n x y = 0 := by
  have hx' : 4*w ≤ rescaledDist R I x := by unfold Far at hx; linarith
  have hy' : 4*w ≤ rescaledDist R I y := by unfold Far at hy; linarith
  simp [sideBond,seaBondTerm,hx.constant hw hu hn,hy.constant hw hu hn,
    seaWeightOne_of_four_w_add_one_le (blochVec u) N n hx,
    seaWeightOne_of_four_w_add_one_le (blochVec u) N n hy,hx',hy',vecNormSq]

omit [NeZero L] in
lemma right_turn (h : Separated R w I J) (hx : Far R w I x)
    (hw : 0 < w) (hu : sq2 u = 1) (hn : ∀ z, vecNormSq (n z) = 1)
    (hn' : ∀ z, vecNormSq (n' z) = 1) :
    turnedDirTwo R w u I n J n' x = turnedDirOne R w u J n' x := by
  unfold turnedDirTwo
  split
  · exact (hx.constant hw hu hn).trans ((show Far R w J x by unfold Far; linarith [h x]).constant
      hw hu hn').symm
  · rfl

omit [NeZero L] in
lemma left_turn (hx : Far R w J x)
    (hw : 0 < w) (hu : sq2 u = 1) (hn : ∀ z, vecNormSq (n z) = 1)
    (hn' : ∀ z, vecNormSq (n' z) = 1) :
    turnedDirTwo R w u I n J n' x = turnedDirOne R w u I n x := by
  unfold turnedDirTwo
  split
  · rfl
  · exact (hx.constant hw hu hn').trans ((show Far R w I x by unfold Far; linarith).constant
      hw hu hn).symm

theorem split_sea_bond (h : Separated R w I J) (hR : 1 ≤ R) (hw : 0 < w)
    (hu : sq2 u = 1) (hn : ∀ z, vecNormSq (n z) = 1) (hn' : ∀ z, vecNormSq (n' z) = 1)
    (N N' : Region d L) (he : torusMaxDist x y ≤ 1) :
    jointBond R w I J (seaWeightTwo R w (blochVec u) I N n J N' n')
      (turnedDirTwo R w u I n J n') x y =
      sideBond R w u I N n x y + sideBond R w u J N' n' x y := by
  rcases h.edge hR he with ⟨hx,hy⟩|⟨hx,hy⟩
  · rw [hx.side_zero hy hw hu hn N,zero_add]
    have hx' : 4*w ≤ rescaledDist R I x := by unfold Far at hx; linarith
    have hy' : 4*w ≤ rescaledDist R I y := by unfold Far at hy; linarith
    simp only [jointBond,sideBond,seaWeightTwo,seaBondTerm,
      seaWeightOne_of_four_w_add_one_le (blochVec u) N n hx,
      seaWeightOne_of_four_w_add_one_le (blochVec u) N n hy, one_mul,
      right_turn h hx hw hu hn hn',right_turn h hy hw hu hn hn',hx',hy',true_and]
  · rw [hx.side_zero hy hw hu hn' N',add_zero]
    have hx' : 4*w ≤ rescaledDist R J x := by unfold Far at hx; linarith
    have hy' : 4*w ≤ rescaledDist R J y := by unfold Far at hy; linarith
    simp only [jointBond,sideBond,seaWeightTwo,seaBondTerm,
      seaWeightOne_of_four_w_add_one_le (blochVec u) N' n' hx,
      seaWeightOne_of_four_w_add_one_le (blochVec u) N' n' hy, mul_one,
      left_turn hx hw hu hn hn',left_turn hy hw hu hn hn',hx',hy',true_and,and_true]

end WeakExchange.JointState
