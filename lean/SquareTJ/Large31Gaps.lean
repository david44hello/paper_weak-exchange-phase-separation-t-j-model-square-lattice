-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31JumpErrors
import Mathlib

/-!
# Jumps over gaps on a line, in the mean over the translations (`SquareTJ.Large31Gaps`)

In the paper the jumps over filled gaps are estimated by counting the paths in the graph of the labels (equation (3.8), with
[III], Lemmas 8.1 and 8.2). This is not needed. For two sites `x` and `x + r e_a` of one cell that are not flipped, the integral over the
labels of the squared difference is at most the cost of a hop from `x` to `x + r e_a`, and this cost is
summed over all `x`. If `x` runs only over a set of ends `E v` that depends on the translation `v` of the cells, and every site is an end for
at most the fraction `θ` of the translations, the sum is smaller by the factor `θ`.

Application: `E v` are the ends of the dyadic intervals of length `2^k` in the cells of the translation `v`, so `θ = 2^{1-k}`, and
`ρ = 2^{k+2}`. The mean over the sites `x + r e_a` of an interval has the weight `2^{-2k}` relative to the bound for one jump
divided by `2^k`. So all jumps of the scale `k` together cost at most `C k_D`, for every `k`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open MeasureTheory

section Line
variable [Mesh] {L : ℕ} [NeZero L]

open Classical in
/-- The squared difference of the amplitudes at `x` and at `x + r e_a`, if both sites lie in one cell and are not flipped. -/
def lineT (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (r : ℤ) (x : T2 L)
    (ω : T2 L → Label (T2 L)) : ℝ :=
  if cellIdx l v x = cellIdx l v (x + Pi.single a (r : ZMod L)) then
    (if ¬Flipped l v ω x ∧ ¬Flipped l v ω (x + Pi.single a (r : ZMod L)) then
      ‖amplAt l v Y g ω (x + Pi.single a (r : ZMod L)) - amplAt l v Y g ω x‖ ^ 2 else 0) else 0

/-- For every translation the integral over the labels is at most the cost of the long hop. -/
lemma integral_lineT (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (hg : IsHoleFamily Y g)
    (a : Fin 2) (r : ℤ) (x : T2 L) :
    Integrable (lineT l v Y g a r x) (allMeasure _ _) ∧
    ∫ ω, lineT l v Y g a r x ω ∂allMeasure _ _ ≤ sqn (HubbardPlane.longHop g x (x + Pi.single a (r : ZMod L))) := by
  classical
  by_cases hc : cellIdx l v x = cellIdx l v (x + Pi.single a (r : ZMod L))
  · have e : lineT l v Y g a r x = fun ω => if ¬Flipped l v ω x ∧ ¬Flipped l v ω (x + Pi.single a (r : ZMod L)) then
        ‖amplAt l v Y g ω (x + Pi.single a (r : ZMod L)) - amplAt l v Y g ω x‖ ^ 2 else 0 := by
      funext ω; unfold lineT; rw [ite_eq_left hc]
    rw [e]
    exact label_long_hop l v Y g hg x _ hc
  · have e : lineT l v Y g a r x = fun _ => 0 := by funext ω; unfold lineT; rw [ite_eq_right hc]
    rw [e, integral_zero]
    exact ⟨integrable_zero _ _ _, sqnG_nonneg _⟩

end Line

open Classical in
/-- **Jumps over gaps, in the mean over the translations.** -/
theorem gap_mean : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l ρ : ℕ) (a : Fin 2) (f : Fam L)
    (E : T2 L → T2 L → Prop) (θ : ℝ), 1 ≤ ρ → C * ρ ≤ L → (∀ Y, IsHoleFamily Y (f Y)) → 0 ≤ θ →
    (∀ x, ((Finset.univ.filter fun v => E v x).card : ℝ) ≤ θ * (L : ℝ) ^ 2) →
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ x : T2 L, (if E v x then
      ∑ r ∈ Finset.Icc (-(ρ : ℤ)) ρ, ∫ ω, lineT l v Y (f Y) a r x ω ∂allMeasure _ _ else 0) ≤
      (L : ℝ) ^ 2 * (C * θ * (ρ : ℝ) ^ 3 * kinG f) := by
  obtain ⟨C, hC, H⟩ := long_hopG loopG
  refine ⟨3 * C, by positivity, ?_⟩
  intro _ L _ l ρ a f E θ hρ hL hf hθ hE
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hK := kinG_nonneg f
  set hop : Finset (T2 L) → ℤ → T2 L → ℝ := fun Y r x => sqn (HubbardPlane.longHop (f Y) x (x + Pi.single a (r : ZMod L)))
    with hhop
  have h0 : ∀ Y r x, 0 ≤ hop Y r x := fun Y r x => sqnG_nonneg _
  -- the sum over all sites
  have h1 : ∀ r ∈ Finset.Icc (-(ρ : ℤ)) ρ, ∑ Y : Finset (T2 L), ∑ x, hop Y r x ≤ C * (ρ : ℝ) ^ 2 * kinG f := by
    intro r hr
    have hr' := Finset.mem_Icc.1 hr
    have h := H L ρ (sg0 L) f (Pi.single a r) hρ (by nlinarith) hf (fun j => by
      by_cases hj : j = a
      · subst hj; rw [Pi.single_eq_same, abs_le]; exact hr'
      · rw [Pi.single_eq_of_ne hj, abs_zero]; positivity)
    have e : (fun j => (((Pi.single a r : Fin 2 → ℤ) j : ℤ) : ZMod L)) = (Pi.single a (r : ZMod L) : T2 L) := by
      funext j
      by_cases hj : j = a
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    rw [e] at h
    exact h
  calc _ ≤ ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ x : T2 L, (if E v x then ∑ r ∈ Finset.Icc (-(ρ : ℤ)) ρ, hop Y r x else 0) := by
        refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun x _ => ?_
        split_ifs
        · exact Finset.sum_le_sum fun r _ => (integral_lineT l v Y (f Y) (hf Y) a r x).2
        · exact le_rfl
    _ = ∑ Y : Finset (T2 L), ∑ x : T2 L, ∑ v : T2 L, (if E v x then ∑ r ∈ Finset.Icc (-(ρ : ℤ)) ρ, hop Y r x else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun Y _ => Finset.sum_comm
    _ ≤ ∑ Y : Finset (T2 L), ∑ x : T2 L, θ * (L : ℝ) ^ 2 * ∑ r ∈ Finset.Icc (-(ρ : ℤ)) ρ, hop Y r x := by
        refine Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun x _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hE x) (Finset.sum_nonneg fun r _ => h0 Y r x)
    _ = θ * (L : ℝ) ^ 2 * ∑ r ∈ Finset.Icc (-(ρ : ℤ)) ρ, ∑ Y : Finset (T2 L), ∑ x : T2 L, hop Y r x := by
        simp only [← Finset.mul_sum]
        refine congrArg _ ?_
        rw [Finset.sum_comm (s := Finset.Icc (-(ρ : ℤ)) ρ)]
        exact Finset.sum_congr rfl fun Y _ => Finset.sum_comm
    _ ≤ θ * (L : ℝ) ^ 2 * ∑ r ∈ Finset.Icc (-(ρ : ℤ)) ρ, C * (ρ : ℝ) ^ 2 * kinG f :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) (by positivity)
    _ = θ * (L : ℝ) ^ 2 * ((2 * ρ + 1) * (C * (ρ : ℝ) ^ 2 * kinG f)) := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
        have e : (((ρ : ℤ) + 1 - -(ρ : ℤ)).toNat : ℝ) = 2 * ρ + 1 := by
          have : ((ρ : ℤ) + 1 - -(ρ : ℤ)).toNat = 2 * ρ + 1 := by omega
          rw [this]; push_cast; ring
        rw [e]
    _ ≤ θ * (L : ℝ) ^ 2 * (3 * ρ * (C * (ρ : ℝ) ^ 2 * kinG f)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
    _ = _ := by ring

end SquareTJ.Large31
