-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Tree
import Mathlib

/-! # The tree estimate for the projected Hamiltonian -/
@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence.Phys
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Squared changes summed over one legal hop of a single hole.
The destination has to be occupied before the move. -/
def hopPrice (G : SimpleGraph V) [DecidableRel G.Adj] (β : Finset V → ℝ) (X : Finset V) : ℝ :=
  ∑ x : V, ∑ y : V, if G.Adj x y ∧ x ∈ X ∧ y ∉ X then
    (β (insert y (X.erase x)) - β X) ^ 2 else 0

lemma hopPrice_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : Finset V → ℝ) (X : Finset V) : 0 ≤ hopPrice G β X := by
  unfold hopPrice
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by split <;> positivity

/-- Exchange preserves hole locations. Each hopping entry has amplitude
of absolute value one, before the sum over possible moves. -/
theorem column_price (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : ℝ) (β : Finset V → ℝ) (η : TJConf V) :
    ∑ ξ : TJConf V, |tjMat s G J ξ η| * (β (holes ξ) - β (holes η)) ^ 2 ≤
      hopPrice G β (holes η) := by
  classical
  let D := fun ξ : TJConf V => (β (holes ξ) - β (holes η)) ^ 2
  let P := fun (ξ : TJConf V) x y =>
    if G.Adj x y ∧ η x = none ∧ η y ≠ none ∧ ξ = swapAt x y η then D ξ else 0
  calc
    _ ≤ ∑ ξ : TJConf V, ∑ x, ∑ y, P ξ x y := by
      refine Finset.sum_le_sum fun ξ _ => ?_
      by_cases hs : holes ξ = holes η
      · simp [D, P, hs]
      rw [tjMat, Localize.exchangeMat_eq_zero G hs, mul_zero, sub_zero, tjHopMat, abs_neg]
      refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun y _ => ?_
      unfold P D
      split <;> simp [Localize.abs_holeSign]
    _ = hopPrice G β (holes η) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hp : G.Adj x y ∧ η x = none ∧ η y ≠ none
      · simp [P, hp.1, hp.2.1, hp.2.2, Localize.mem_holes, D,
          Localize.holes_swapAt_move hp.2.1 hp.2.2]
      · rw [ite_eq_right (by simpa only [Localize.mem_holes] using hp)]
        refine Finset.sum_eq_zero fun ξ _ => ?_
        exact ite_eq_right fun h => hp ⟨h.1, h.2.1, h.2.2.1⟩

/-- Multiplication by a function of the vacancy positions alone. -/
def labelState (f : TJConf V → H) (θ : Finset V → ℝ) : TJConf V → H :=
  weigh (θ ∘ holes) f

/-- The grand energy at fixed hole count. Put J = R^(-(d+2)) and
c = 2dhR² + aV - mh on the regular torus. -/
def grand (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] (R J c : ℝ)
    (f : TJConf V → H) : ℝ := R ^ 2 * qf (tjMat s G J) f + c * nsq f

/-- The price charged at a node with incoming vector f. -/
def readCost (G : SimpleGraph V) [DecidableRel G.Adj] (R : ℝ) (β : Finset V → ℝ)
    (f : TJConf V → H) : ℝ :=
  R ^ 2 / 2 * ∑ η, ‖f η‖ ^ 2 * hopPrice G β (holes η)

lemma single_read (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (R J c : ℝ) (f : TJConf V → H) (β : Finset V → ℝ) :
    grand s G R J c (labelState f (Real.cos ∘ β)) +
      grand s G R J c (labelState f (Real.sin ∘ β)) ≤
      grand s G R J c f + readCost G R β f := by
  have hq := form_split (tjMat s G J) (tjMat_symm s G J) (β ∘ holes) f
  have hp : (∑ η, ‖f η‖ ^ 2 * (∑ ξ, |tjMat s G J ξ η| *
      ((β ∘ holes) ξ - (β ∘ holes) η) ^ 2)) ≤
      ∑ η, ‖f η‖ ^ 2 * hopPrice G β (holes η) :=
    Finset.sum_le_sum fun η _ =>
      mul_le_mul_of_nonneg_left (column_price s G J β η) (sq_nonneg _)
  have hn := norm_split (β ∘ holes) f
  have hq' := hq.trans (add_le_add_right (div_le_div_of_nonneg_right hp (by norm_num : (0:ℝ) ≤ 2)) _)
  unfold grand readCost labelState
  simp only [Function.comp_assoc]
  linarith only [mul_le_mul_of_nonneg_left hq' (sq_nonneg R), congrArg (c * ·) hn]

/-- Lemma 3.1 for an arbitrary finite graph, sign convention and real Hilbert
space of amplitudes. The norm term can include every fixed-sector shift.
The statement also covers a non-normalized vector. -/
theorem lemma_3_1 (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (R J c : ℝ) (f : TJConf V → H) (T : LabelTree (Finset V)) :
    LabelTree.leaves (fun θ => grand s G R J c (labelState f θ)) T (fun _ => 1) -
      LabelTree.nodes (fun β θ => readCost G R β (labelState f θ)) T (fun _ => 1) ≤
      grand s G R J c f := by
  have split : ∀ β θ : Finset V → ℝ,
      grand s G R J c (labelState f (fun X => Real.cos (β X) * θ X)) +
      grand s G R J c (labelState f (fun X => Real.sin (β X) * θ X)) ≤
      grand s G R J c (labelState f θ) + readCost G R β (labelState f θ) := by
    intro β θ
    have hmul (γ : Finset V → ℝ) : labelState (labelState f θ) γ =
        labelState f (fun X => γ X * θ X) := by
      funext η
      simp only [labelState, weigh, Function.comp_apply, mul_smul]
    have hstep := single_read s G R J c (labelState f θ) β
    rw [hmul, hmul] at hstep
    exact hstep
  have hi := T.iterate (fun θ => grand s G R J c (labelState f θ))
    (fun β θ => readCost G R β (labelState f θ)) split (fun _ => 1)
  have hone : labelState f (fun _ => 1) = f := by
    funext η; simp [labelState, weigh]
  rw [hone] at hi
  exact sub_le_iff_le_add.mpr hi

end WeakExchange
