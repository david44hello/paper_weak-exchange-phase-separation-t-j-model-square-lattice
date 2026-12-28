-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55Sums
public import WeakExchange.AngleMeanShells
import Mathlib

/-!
# Close holes with a cut-off (`CrudeGradLongCellClose`)

With `χ` in front of one hole the amplitudes are not those of a state, so the exclusion bound does
not apply. It is used in boxes of the side `b` for the state without `χ`. In a box `χ` changes by
at most `K b`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open WeakExchange CellSurface AngleMean
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

variable {L : ℕ} [NeZero L]

/-- **Close holes with a cut-off.** -/
theorem close_cut {b : ℕ} (hb : 1 ≤ b) (hL : 2 * b + 1 ≤ L) {χ : Sites .d2 L → ℝ}
    {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |χ x - χ y| ≤ K * (torusMaxDist x y : ℝ))
    {A : Region .d2 L} (hA : ∀ x, χ x ≠ 0 → x ∈ A) (f : Wave .d2 L) :
    ∑ x, χ x ^ 2 * Crude.closeHoleWt .d2 b x f ≤
      5346 * Crude.twoHoleLocalConst .d2 * (b : ℝ) ^ 2 *
        ∑ e ∈ bonds .d2 L (thicken .d2 (5 * (b : ℝ)) A),
          (χ e.1 ^ 2 + (b * K) ^ 2) * ordCost (stdSign _) e.1 e.2 f := by
  classical
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  set T := Crude.twoHoleLocalConst .d2 with hTdef
  have hT : 0 < T := Crude.twoHoleLocalConst_pos .d2
  set H : Sites .d2 L → ℝ := fun x => Crude.closeHoleWt .d2 b x f
  have hH : ∀ x, 0 ≤ H x := fun x => Crude.closeHoleWt_nonneg b x f
  set A' := thicken .d2 (5 * (b : ℝ)) A
  have hO : ∀ e : Sites .d2 L × Sites .d2 L, 0 ≤ ordCost (stdSign _) e.1 e.2 f :=
    fun e => Plaquette.ordCost_nonneg _ e.1 e.2 f
  have hsq : ∀ (x y : Sites .d2 L) (r : ℝ), (torusMaxDist x y : ℝ) ≤ r →
      χ x ^ 2 ≤ 2 * χ y ^ 2 + 2 * (r * K) ^ 2 := by
    intro x y r hr
    have h1 : |χ x - χ y| ≤ r * K := (hlip x y).trans (by nlinarith)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    nlinarith [sq_nonneg (χ x - 2 * χ y)]
  let co : Sites .d2 L → ℝ := fun c => 2 * χ c ^ 2 + 2 * (b * K) ^ 2
  have hco : ∀ c, 0 ≤ co c := fun c => by dsimp only [co]; positivity
  -- one box
  have hbox : ∀ c : Sites .d2 L, ∑ x ∈ cube b c, χ x ^ 2 * H x ≤
      co c * (T * (b : ℝ) ^ 2 * ∑ e ∈ bonds .d2 L A',
        (if e.1 ∈ thicken .d2 (4 * (b : ℝ)) {c} then ordCost (stdSign _) e.1 e.2 f else 0)) := by
    intro c
    have hR : 0 ≤ ∑ e ∈ bonds .d2 L A',
        (if e.1 ∈ thicken .d2 (4 * (b : ℝ)) {c} then ordCost (stdSign _) e.1 e.2 f else 0) :=
      Finset.sum_nonneg fun e _ => by split_ifs <;> first | exact hO e | exact le_rfl
    by_cases hne : (cube b c ∩ A).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      obtain ⟨hx₀c, hx₀A⟩ := Finset.mem_inter.mp hx₀
      have hd : ∀ x ∈ cube b c, (torusMaxDist x c : ℝ) ≤ b := fun x hx => by
        have h := torusMaxDist_le_of_mem_cube (d := .d2) hx
        exact_mod_cast h
      have h1 : ∑ x ∈ cube b c, χ x ^ 2 * H x ≤ co c * ∑ x ∈ cube b c, H x := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hsq x c b (hd x hx)) (hH x)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (hco c))
      refine (Crude.sum_closeHoleWt_le hb hL (cube b c) f).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      unfold kinetic
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => hO e
      have hnear : ∀ y ∈ thicken .d2 ((2 * b + 1 : ℕ) : ℝ) (cube b c),
          (torusMaxDist y c : ℝ) ≤ 4 * b ∧ y ∈ A' := by
        intro y hy
        obtain ⟨z, hz, hyz⟩ := (Finset.mem_filter.mp hy).2
        push_cast at hyz
        have t1 : (torusMaxDist y c : ℝ) ≤ (torusMaxDist y z : ℝ) + (torusMaxDist z c : ℝ) := by
          exact_mod_cast Wall.torusMaxDist_triangle y z c
        have t2 : (torusMaxDist y x₀ : ℝ) ≤ (torusMaxDist y c : ℝ) + (torusMaxDist c x₀ : ℝ) := by
          exact_mod_cast Wall.torusMaxDist_triangle y c x₀
        rw [Wall.torusMaxDist_comm c x₀] at t2
        have t3 := hd z hz
        have t4 := hd x₀ hx₀c
        exact ⟨by linarith, Finset.mem_filter.mpr ⟨Finset.mem_univ y, x₀, hx₀A, by linarith⟩⟩
      intro e he
      obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
      obtain ⟨he3, he4⟩ := Finset.mem_product.mp he1
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(hnear _ he3).2, (hnear _ he4).2⟩, he2⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, Finset.mem_singleton_self c, (hnear _ he3).1⟩
    · have h0 : ∑ x ∈ cube b c, χ x ^ 2 * H x = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have : χ x = 0 := by
          by_contra hx0
          exact hne ⟨x, Finset.mem_inter.mpr ⟨hx, hA x hx0⟩⟩
        rw [this]
        ring
      rw [h0]
      exact mul_nonneg (hco c) (mul_nonneg (by positivity) hR)
  -- every site lies in `b²` boxes
  have hcount : (b : ℝ) ^ 2 * ∑ x, χ x ^ 2 * H x ≤ ∑ c, ∑ x ∈ cube b c, χ x ^ 2 * H x := by
    have h1 : ∑ c : Sites .d2 L, ∑ x ∈ cube b c, χ x ^ 2 * H x =
        ∑ x, ((Finset.univ.filter fun c : Sites .d2 L => x ∈ cube b c).card : ℝ) *
          (χ x ^ 2 * H x) := by
      have h2 : ∀ c : Sites .d2 L, ∑ x ∈ cube b c, χ x ^ 2 * H x =
          ∑ x, if x ∈ cube b c then χ x ^ 2 * H x else 0 := fun c => by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (sq_nonneg _) (hH x))
    have h3 := card_cubes_containing_ge (d := .d2) hb (by omega : b ≤ L) x
    exact h3
  -- the sum over the boxes
  have hsum : ∑ c, ∑ x ∈ cube b c, χ x ^ 2 * H x ≤ T * (b : ℝ) ^ 2 * ∑ e ∈ bonds .d2 L A',
      (81 * (b : ℝ) ^ 2 * (66 * (χ e.1 ^ 2 + (b * K) ^ 2))) * ordCost (stdSign _) e.1 e.2 f := by
    refine (Finset.sum_le_sum fun c _ => hbox c).trans ?_
    have h1 : ∑ c, co c * (T * (b : ℝ) ^ 2 * ∑ e ∈ bonds .d2 L A',
        (if e.1 ∈ thicken .d2 (4 * (b : ℝ)) {c} then ordCost (stdSign _) e.1 e.2 f else 0)) =
        T * (b : ℝ) ^ 2 * ∑ e ∈ bonds .d2 L A',
          (∑ c, if e.1 ∈ thicken .d2 (4 * (b : ℝ)) {c} then co c else 0) *
            ordCost (stdSign _) e.1 e.2 f := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_right ?_ (hO e)) (by positivity)
    rw [← Finset.sum_filter]
    have hB : 0 ≤ 66 * (χ e.1 ^ 2 + (b * K) ^ 2) := by positivity
    have h2 : ∀ c ∈ Finset.univ.filter (fun c : Sites .d2 L => e.1 ∈ thicken .d2 (4 * (b : ℝ)) {c}),
        co c ≤ 66 * (χ e.1 ^ 2 + (b * K) ^ 2) := by
      intro c hc
      obtain ⟨z, hz, hd⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).2).2
      rw [Finset.mem_singleton.mp hz, Wall.torusMaxDist_comm] at hd
      have h3 := hsq c e.1 _ hd
      dsimp only [co]
      nlinarith [sq_nonneg (χ e.1), sq_nonneg ((b : ℝ) * K)]
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_box_le hb Finset.univ e.1) hB
  have hfin := hcount.trans hsum
  have hb2 : (0 : ℝ) < (b : ℝ) ^ 2 := by positivity
  refine le_of_mul_le_mul_left (hfin.trans (le_of_eq ?_)) hb2
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

end SquareTJ.CrudeGrad
