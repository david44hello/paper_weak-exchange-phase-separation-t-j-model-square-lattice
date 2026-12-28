-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.MeshWalls
public import SquareTJ.MeshFamilies
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open MeasureTheory WeakExchange CellSurface
open SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Spin WeakExchange.Flex
open HubbardPlane (T2 ee)
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open SquareTJ.Large31
open Classical
open scoped BigOperators
variable {L : ℕ} [NeZero L]
variable [Mesh] {l : ℕ} {κ : ℝ} (F : Fam L) (a : Fin 2)

omit [Mesh] in
private lemma sq_cases (P : Prop) [Decidable P] (u : ℝ) :
    (if P then u else 0) ^ 2 = if P then u ^ 2 else 0 := by split_ifs <;> simp

omit [Mesh] in
private lemma two_sq (u v : ℝ) : (u + v)^2 ≤ 2 * (v^2 + u^2) := by
  nlinarith [sq_nonneg (u-v)]

lemma wall_calm (hl : 8 ≤ l) (hk : 0 < κ) (hk1 : κ ≤ 1) {v : T2 L} {Y : Finset (T2 L)}
    {ω : Labels L} {I J : T2 L} (h : Large31.WeakWall κ l v Y ω I J) :
    Calm l v Y ω I ∧ Calm l v Y ω J := by
  have hsmall (u : Finset (T2 L)) (hu : (u.card : ℝ) ≤ κ ^ 2 * l) : 8 * u.card ≤ l ^ 2 := by
    have hl' : (0 : ℝ) ≤ l := by positivity
    have h1 : (u.card : ℝ) ≤ l := hu.trans (mul_le_of_le_one_left hl' (pow_le_one₀ hk.le hk1))
    have h2 : u.card ≤ l := by exact_mod_cast h1
    exact (Nat.mul_le_mul hl h2).trans_eq (sq l).symm
  exact ⟨⟨fun z hz => (h.1 z hz).1, hsmall _ h.2.1⟩,
    ⟨fun z hz => (h.1 z hz).2, hsmall _ h.2.2.1⟩⟩

variable (v : T2 L) (Y : Finset (T2 L)) (ω : Labels L)

lemma free_exact (hl : 1 ≤ l) (hL : 2*l < L) (κ : ℝ) :
    (∑ x, (dat F a l κ v Y ω).gS x ^ 2) = freeCost F a l v Y ω := by
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold Ln.Dat.gS
  rw [sq_cases]
  exact if_congr (starB_iff hl hL v Y ω a x) rfl rfl

lemma jump_exact (l : ℕ) (κ : ℝ) :
    (∑ x, (dat F a l κ v Y ω).jW x ^ 2) = jumpCost F a l κ v Y ω := by
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold Ln.Dat.jW
  rw [sq_cases, div_pow]
  rfl

lemma weak_exact (l : ℕ) (κ : ℝ) :
    (∑ x, (dat F a l κ v Y ω).gW x ^ 2) = weakCost F a l κ v Y ω := by
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold Ln.Dat.gW
  rw [sq_cases]
  rfl

lemma wall_size_le (hl : 8 ≤ l) (hk : 0 < κ) (hk1 : κ ≤ 1) :
    (∑ x, (dat F a l κ v Y ω).nW x ^ 2) ≤ 2 * wallSizeCost F a l v Y ω := by
  unfold wallSizeCost
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  unfold Ln.Dat.nW
  rw [sq_cases, Fintype.sum_bool]
  let I := wallCell l v a x false
  let J := wallCell l v a x true
  let N := nAmp l v Y (F Y) ω
  change (if Large31.WeakWall κ l v Y ω I J then (‖N I x‖ + ‖N J x‖)^2 else 0) ≤ _
  unfold wallSize
  by_cases h : Large31.WeakWall κ l v Y ω I J
  · have hb := wall_calm hl hk hk1 h
    rw [ite_eq_left h, ite_eq_left hb.2, ite_eq_left hb.1]
    exact two_sq _ _
  · rw [ite_eq_right h]
    split_ifs <;> positivity

lemma wall_step_le (hl : 8 ≤ l) (hL : 2*l < L) (hk : 0 < κ) (hk1 : κ ≤ 1) :
    (∑ x, (dat F a l κ v Y ω).nS x ^ 2) ≤ 2 * wallStepCost F a l v Y ω := by
  unfold wallStepCost
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  unfold Ln.Dat.nS
  rw [sq_cases, Fintype.sum_bool]
  let I := wallCell l v a x false
  let J := wallCell l v a x true
  let N := nAmp l v Y (F Y) ω
  change (if Large31.WeakWall κ l v Y ω I J ∧ Large31.StarB L l v Y ω a x then
    (‖N I (x + ee a) - bondPhase l v ω a x * N I x‖ +
      ‖N J (x + ee a) - bondPhase l v ω a x * N J x‖)^2 else 0) ≤ _
  unfold wallStep
  by_cases h : Large31.WeakWall κ l v Y ω I J ∧ Large31.StarB L l v Y ω a x
  · have hf := (starB_iff (by omega) hL v Y ω a x).mp h.2
    have hb := wall_calm hl hk hk1 h.1
    have hp : bondPhase l v ω a x = 1 := by unfold bondPhase; exact ite_eq_left hf.1
    rw [ite_eq_left h, hp, one_mul, one_mul,
      ite_eq_left (And.intro hb.2 hf), ite_eq_left (And.intro hb.1 hf)]
    exact two_sq _ _
  · rw [ite_eq_right h]
    split_ifs <;> positivity

lemma edge_step_le (hl : 5 ≤ l) (hL : 2*l ≤ L) (κ : ℝ) :
    (∑ x, (dat F a l κ v Y ω).nK x ^ 2) ≤ 2 * edgeCost F a l κ v Y ω := by
  unfold edgeCost
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  unfold Ln.Dat.nK edgeStep
  rw [sq_cases, Fintype.sum_bool]
  let N := nAmp l v Y (F Y) ω
  change (if Large31.WeakB κ l v Y ω a x then
    (‖N (wallCell l v a x false) (x + ee a) - bondPhase l v ω a x * N (wallCell l v a x false) x‖ +
      ‖N (wallCell l v a x true) (x + ee a) - bondPhase l v ω a x * N (wallCell l v a x true) x‖)^2 else 0) ≤ _
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with h
  · obtain ⟨h1,h2⟩ := Ln.wall_cells hl hL v a x h.1
    rw [h1,h2]
    exact two_sq _ _
  · simp

end SquareTJ.CrudeGrad
