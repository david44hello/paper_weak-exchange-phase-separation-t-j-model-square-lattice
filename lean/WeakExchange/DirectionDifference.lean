-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SeparateDirection
import Mathlib

/-! # Direction differences for non-symmetric local averaging

Polarization after cancellation of the constant field gives a signed pair sum.
This also supplies integrability by the two-label moment estimates. -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardFerro HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory
open scoped RealInnerProductSpace

variable {d : Dim} {L : ℕ} {E : Finset (Sites d L)}
  {Q : Sites d L → Sites d L → ℝ} {x y : Sites d L}

theorem cancel_pair_sum {V : Type*} (A : Finset V) (a : V → ℝ) (ha : ∑ i ∈ A, a i = 0)
    (v : V → BlochDir) :
    ‖∑ i ∈ A, a i • v i‖ ^ 2 =
      ∑ i ∈ A, ∑ j ∈ A, (-(a i * a j) / 2) * ‖v i - v j‖ ^ 2 := by
  have hh : ∑ i ∈ A, ∑ j ∈ A, (a i * a j) * ⟪v i, v j⟫ = ‖∑ i ∈ A, a i • v i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  have hz : ∑ i ∈ A, ∑ j ∈ A, (a i * ‖v i‖ ^ 2 / 2) * a j = 0 := by
    simp_rw [← Finset.mul_sum, ha, mul_zero, Finset.sum_const_zero]
  have hz' : ∑ i ∈ A, ∑ j ∈ A, (a j * ‖v j‖ ^ 2 / 2) * a i = 0 := by
    rw [Finset.sum_comm]
    exact hz
  conv_lhs => rw [← hh, ← sub_zero (∑ i ∈ A, ∑ j ∈ A, (a i * a j) * ⟪v i, v j⟫),
    ← hz, ← sub_zero (_ - _), ← hz']
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [norm_sub_sq_real]
  ring

theorem direction_pair_sum (hQ : ∑ z ∈ E, Q x z = ∑ z ∈ E, Q y z) (v : Sites d L → BlochDir) :
    ‖avgOp E Q v x - avgOp E Q v y‖ ^ 2 =
      ∑ z ∈ E, ∑ w ∈ E, (-((Q x z - Q y z) * (Q x w - Q y w)) / 2) * ‖v z - v w‖ ^ 2 := by
  have h : ∑ z ∈ E, (Q x z - Q y z) = 0 := by rw [Finset.sum_sub_distrib,hQ,sub_self]
  simpa only [avgOp, sub_smul, Finset.sum_sub_distrib] using
    cancel_pair_sum E (fun z => Q x z - Q y z) h v

/-- If consecutive rows differ by at most δ on their joint support Z,
the direction cost is at most δ²/2 times the unnormalized pair oscillation. -/
theorem direction_window_le (hQ : ∑ z ∈ E, Q x z = ∑ z ∈ E, Q y z)
    {Z : Finset (Sites d L)} (hZ : Z ⊆ E) (hs : ∀ z ∈ E, z ∉ Z → Q x z = Q y z)
    {δ : ℝ} (hδ : ∀ z ∈ Z, |Q x z - Q y z| ≤ δ) (v : Sites d L → BlochDir) :
    ‖avgOp E Q v x - avgOp E Q v y‖ ^ 2 ≤
      δ ^ 2 / 2 * ∑ z ∈ Z, ∑ w ∈ Z, ‖v z - v w‖ ^ 2 := by
  rw [direction_pair_sum hQ, ← Finset.sum_subset hZ (fun z hz h => by simp [hs z hz h]),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [← Finset.sum_subset hZ (fun w hw h => by simp [hs w hw h]), Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right ?_ (by norm_num)) (sq_nonneg _)
  refine (neg_le_abs _).trans ?_
  rw [abs_mul, sq]
  exact mul_le_mul (hδ z hz) (hδ w hw) (abs_nonneg _) ((abs_nonneg _).trans (hδ z hz))

variable [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]

def labelField (cell : Sites d L → ι) (ω : ι → Label (Sites d L)) (z : Sites d L) :
    BlochDir := blochDir (dirVec (ω (cell z)).1)

def anglePrice (m : ℕ) (cell : Sites d L → ι) (X : Finset (Sites d L))
    (Ψ : Cfg (Sites d L) → ℂ) (z w : Sites d L) : ℝ :=
  let A := cellSites cell X (cell z)
  let B := cellSites cell X (cell w)
  if cell z = cell w then 0 else
    16 / (m:ℝ) * sqn Ψ + 80 / (m:ℝ)^2 * pairSum (A ∪ B) Ψ +
      if A.card < m ∨ B.card < m then 4 * sqn Ψ else 0

/-- Integrated direction cost at one source and one bond. The two sets
Z and W can be different and need not contain every site of the cells. -/
theorem direction_cost (hQ : ∑ z ∈ E, Q x z = ∑ z ∈ E, Q y z)
    {Z W : Finset (Sites d L)} {C : ℝ} (hC : 0 ≤ C)
    (hgrad : ∀ v : Sites d L → BlochDir, ‖avgOp E Q v x - avgOp E Q v y‖ ^ 2 ≤
      C * ∑ z ∈ Z, ∑ w ∈ W, ‖v z - v w‖ ^ 2)
    (cell : Sites d L → ι) (X : Finset (Sites d L)) (Ψ : Cfg (Sites d L) → ℂ)
    (hΨ : Dummy X Ψ) {m : ℕ} (hm : 1 ≤ m) :
    let f := fun ω : ι → Label (Sites d L) =>
      ‖avgOp E Q (labelField cell ω) x - avgOp E Q (labelField cell ω) y‖ ^ 2 *
        ‖ampl cell X ω Ψ‖ ^ 2
    Integrable f (allMeasure (Sites d L) ι) ∧
    (∫ ω, f ω ∂allMeasure (Sites d L) ι) ≤
      C * ∑ z ∈ Z, ∑ w ∈ W, anglePrice m cell X Ψ z w := by
  intro f
  let g := fun (z w : Sites d L) (ω : ι → Label (Sites d L)) =>
    ‖labelField cell ω z - labelField cell ω w‖ ^ 2 * ‖ampl cell X ω Ψ‖ ^ 2
  have hg (z w : Sites d L) : Integrable (g z w) (allMeasure (Sites d L) ι) :=
    (ampl_blochDir_sub_sq_integral_le cell X Ψ hΨ (cell z) (cell w) hm).1
  have hi : Integrable f (allMeasure (Sites d L) ι) := by
    let a (z w : Sites d L) := -((Q x z - Q y z) * (Q x w - Q y w)) / 2
    have he : f = fun ω => ∑ z ∈ E, ∑ w ∈ E, a z w * g z w ω := by
      funext ω
      dsimp only [f]
      rw [direction_pair_sum hQ]
      simp only [Finset.sum_mul, mul_assoc, a, g]
    rw [he]
    exact integrable_finsetSum E fun z _ => integrable_finsetSum E fun w _ =>
      (hg z w).const_mul _
  refine ⟨hi, ?_⟩
  have hint (z : Sites d L) : Integrable (fun ω => ∑ w ∈ W, g z w ω)
      (allMeasure (Sites d L) ι) := integrable_finsetSum W fun w _ => hg z w
  have hbound (ω : ι → Label (Sites d L)) :
      f ω ≤ C * ∑ z ∈ Z, ∑ w ∈ W, g z w ω := by
    have h := mul_le_mul_of_nonneg_right (hgrad (labelField cell ω))
      (sq_nonneg ‖ampl cell X ω Ψ‖)
    simpa only [f,g,mul_assoc,Finset.sum_mul] using h
  refine (integral_mono hi ((integrable_finsetSum Z fun z _ => hint z).const_mul C) hbound).trans ?_
  rw [integral_const_mul, integral_finsetSum Z (fun z _ => hint z)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) hC
  rw [integral_finsetSum W (fun w _ => hg z w)]
  exact Finset.sum_le_sum fun w _ =>
    (ampl_blochDir_sub_sq_integral_le cell X Ψ hΨ (cell z) (cell w) hm).2

end WeakExchange
