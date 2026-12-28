-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradLongCellMarks
import all HubbardDoping.Body.Bonds
import all HubbardDoping.Body.Reduce
import Mathlib

/-!
# The marked sites, summed (`CrudeGradLongCellMarksMean`)

In the sum over the translations the weight of the marked sites is at most
`L² C κ⁻⁴ (l² k + l⁻⁴ n)`. This is the line of `W` in (h:eq:before) after the mean.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond marked_site

open MeasureTheory

/-- The weight of a hole with another hole at a distance of at most `4 l`. -/
def nearHole {L : ℕ} [NeZero L] (l : ℕ) (f : Fam L) : ℝ :=
  ∑ Y : Finset (T2 L), ∑ x,
    (@ite ℝ (∃ z ∈ Y, Near (4 * l) x z) (Classical.propDecidable _) (sqn (f Y x)) 0)

/-- **The marked sites in the mean**, for any family of amplitudes, with the weight of the holes
that have another hole nearby. -/
theorem marks_fam : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l b : ℕ) (κ : ℝ) (f : Fam L),
    5 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 → (∀ Y, IsHoleFamily Y (f Y)) →
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ x,
      ∫ ω, (@ite ℝ (Marked b κ l v Y ω x) (Classical.propDecidable _)
        (‖amplAt l v Y (f Y) ω x‖ ^ 2) 0) ∂allMeasure _ _ ≤
      (L : ℝ) ^ 2 * (nearHole l f + C / κ ^ 4 * ((l : ℝ) ^ 2 * kinG f + holeG f / (l : ℝ) ^ 4)) := by
  classical
  obtain ⟨Cm, hCm, hone⟩ := marked_weak
  obtain ⟨D, hD, hred⟩ := loop_pair_sumsG loopG
  refine ⟨3 * (Cm * D) + Cm + 320 * D + 16, by positivity, ?_⟩
  intro _ L _ l b κ f hl hLl hκ hκ1 hfam
  have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hCD : 0 < Cm * D := mul_pos hCm hD
  have hL16 : 16 * l ≤ L := by
    have : (16 : ℝ) * l ≤ L := by nlinarith
    exact_mod_cast this
  have hLD : D * l ≤ L := by nlinarith
  have hk := kinG_nonneg f
  have hh := holeG_nonneg f
  obtain ⟨h1, h2, h3⟩ := hred L l (fun _ _ => 1) f hl hLD hfam
  have hκ4 : 0 < κ ^ 4 := by positivity
  -- another hole nearby
  have s1 : ∑ Y : Finset (T2 L), ∑ x, (if ∃ z ∈ Y, Near (4 * l) x z then sqn (f Y x) else 0) ≤
      nearHole l f := by
    refine le_of_eq (Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun x _ => ?_)
    congr!
  -- dropped bonds
  let Q : Finset (T2 L) → T2 L → ℝ := fun Y x => Cm / κ ^ 4 *
    ((∑ a, (sitePairs l Y x (x + ee a) (f Y x) + sitePairs l Y x (x - ee a) (f Y x))) / (l : ℝ) ^ 2 +
      nearPairs l Y x (f Y x) / (l : ℝ) ^ 4 + sqn (f Y x) / (l : ℝ) ^ 4)
  have s2 : ∑ Y : Finset (T2 L), ∑ x, Q Y x ≤
      Cm / κ ^ 4 * (3 * D * ((l : ℝ) ^ 2 * kinG f) + holeG f / (l : ℝ) ^ 4) := by
    have e : ∑ Y : Finset (T2 L), ∑ x, Q Y x = Cm / κ ^ 4 *
        (((∑ Y : Finset (T2 L), ∑ a, ∑ x, sitePairs l Y x (x + ee a) (f Y x)) +
          (∑ Y : Finset (T2 L), ∑ a, ∑ x, sitePairs l Y x (x - ee a) (f Y x))) / (l : ℝ) ^ 2 +
          (∑ Y : Finset (T2 L), ∑ x, nearPairs l Y x (f Y x)) / (l : ℝ) ^ 4 +
          holeG f / (l : ℝ) ^ 4) := by
      simp only [Q, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, holeG]
      congr 5
      · exact Finset.sum_congr rfl fun Y _ => Finset.sum_comm
      · exact Finset.sum_congr rfl fun Y _ => Finset.sum_comm
    rw [e]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
    have b1 : ((∑ Y : Finset (T2 L), ∑ a, ∑ x, sitePairs l Y x (x + ee a) (f Y x)) +
          (∑ Y : Finset (T2 L), ∑ a, ∑ x, sitePairs l Y x (x - ee a) (f Y x))) / (l : ℝ) ^ 2 ≤
        2 * D * ((l : ℝ) ^ 2 * kinG f) := by
      rw [div_le_iff₀ (by positivity)]
      exact (add_le_add h1 h2).trans (le_of_eq (by ring))
    have b2 : (∑ Y : Finset (T2 L), ∑ x, nearPairs l Y x (f Y x)) / (l : ℝ) ^ 4 ≤
        D * ((l : ℝ) ^ 2 * kinG f) := by
      rw [div_le_iff₀ (by positivity)]
      exact h3.trans (le_of_eq (by ring))
    linarith
  -- walls next to a cell with many flipped spins
  let W : Finset (T2 L) → T2 L → ℝ := fun Y x => wallPrice κ l Y (f Y) x
  have hW0 : ∀ Y x, 0 ≤ W Y x := fun Y x => wallPrice_nonneg κ l Y (f Y) x
  have hWs : ∑ Y : Finset (T2 L), ∑ x, W Y x ≤ 80 * D * ((l : ℝ) ^ 3 * kinG f) / κ ^ 2 := by
    simp only [W, wallPrice, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have w1 := wall_mean (L := L) (l := l) (by omega) (by omega) (fun Y _ x => W Y x) fun Y _ x => hW0 Y x
  have w2 := wall_mean (L := L) (l := l) (by omega) (by omega) (fun Y a x => W Y (x + ee a))
    fun Y a x => hW0 Y _
  have e1 : ∑ Y : Finset (T2 L), ∑ _a : Fin 2, ∑ x, W Y x = 2 * ∑ Y : Finset (T2 L), ∑ x, W Y x := by
    simp [Finset.mul_sum]
  have e2 : ∑ Y : Finset (T2 L), ∑ a : Fin 2, ∑ x, W Y (x + ee a) =
      2 * ∑ Y : Finset (T2 L), ∑ x, W Y x := by
    rw [← e1]
    exact Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun a _ =>
      Equiv.sum_comp (Equiv.addRight (ee a : T2 L)) fun x => W Y x
  rw [e1] at w1
  rw [e2] at w2
  have hback : ∀ (v : T2 L) Y a, ∑ x, (if cellIdx l v (x - ee a) = cellIdx l v (x - ee a + ee a) then 0
      else W Y x) = ∑ x, (if cellIdx l v x = cellIdx l v (x + ee a) then 0 else W Y (x + ee a)) := by
    intro v Y a
    rw [← Equiv.sum_comp (Equiv.addRight (ee a : T2 L))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have s3 : ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ x, ∑ a : Fin 2,
      ((if cellIdx l v x = cellIdx l v (x + ee a) then 0 else W Y x) +
        (if cellIdx l v (x - ee a) = cellIdx l v (x - ee a + ee a) then 0 else W Y x)) ≤
      (L : ℝ) ^ 2 * (320 * D * ((l : ℝ) ^ 2 * kinG f) / κ ^ 2) := by
    have e3 : ∀ (v : T2 L) (Y : Finset (T2 L)), ∑ x, ∑ a : Fin 2,
        ((if cellIdx l v x = cellIdx l v (x + ee a) then 0 else W Y x) +
          (if cellIdx l v (x - ee a) = cellIdx l v (x - ee a + ee a) then 0 else W Y x)) =
        ∑ a : Fin 2, ∑ x, (if cellIdx l v x = cellIdx l v (x + ee a) then 0 else W Y x) +
          ∑ a : Fin 2, ∑ x, (if cellIdx l v x = cellIdx l v (x + ee a) then 0 else W Y (x + ee a)) := by
      intro v Y
      rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib, hback]
    rw [Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun Y _ => e3 v Y]
    simp only [Finset.sum_add_distrib]
    refine (add_le_add w1 w2).trans ?_
    have h4 := mul_le_mul_of_nonneg_left hWs (show 0 ≤ 4 * ((L : ℝ) ^ 2 / l) by positivity)
    calc _ = 4 * ((L : ℝ) ^ 2 / l) * ∑ Y : Finset (T2 L), ∑ x, W Y x := by ring
      _ ≤ _ := h4
      _ = _ := by field_simp; ring
  -- the sum
  have hpt : ∀ (v : T2 L) (Y : Finset (T2 L)) (x : T2 L),
      ∫ ω, (@ite ℝ (Marked b κ l v Y ω x) (Classical.propDecidable _)
        (‖amplAt l v Y (f Y) ω x‖ ^ 2) 0) ∂allMeasure _ _ ≤
      (if ∃ z ∈ Y, Near (4 * l) x z then sqn (f Y x) else 0) + Q Y x + ∑ a : Fin 2,
        ((if cellIdx l v x = cellIdx l v (x + ee a) then 0 else W Y x) +
          (if cellIdx l v (x - ee a) = cellIdx l v (x - ee a + ee a) then 0 else W Y x)) := by
    intro v Y x
    have h := hone L l b v κ Y (f Y) x hl hL16 hκ hκ1 (hfam Y)
    convert h
  refine (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun x _ =>
    hpt v Y x).trans ?_
  simp only [Finset.sum_add_distrib] at s3 ⊢
  have hcard : ((Finset.univ : Finset (T2 L)).card : ℝ) = (L : ℝ) ^ 2 := by
    rw [Finset.card_univ]
    simp [ZMod.card]
  have hL0 : 0 ≤ (L : ℝ) ^ 2 := by positivity
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left s1 hL0)
    (mul_le_mul_of_nonneg_left s2 hL0)) s3).trans ?_
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hL0
  have hκ41 : κ ^ 4 ≤ 1 := pow_le_one₀ hκ.le hκ1
  have hκ2 : 1 / κ ^ 2 ≤ 1 / κ ^ 4 :=
    one_div_le_one_div_of_le hκ4 (pow_le_pow_of_le_one hκ.le hκ1 (by norm_num))
  set k2 := (l : ℝ) ^ 2 * kinG f
  set n4 := holeG f / (l : ℝ) ^ 4
  have hk2 : 0 ≤ k2 := by positivity
  have hn4 : 0 ≤ n4 := by positivity
  set q := 1 / κ ^ 4 with hq
  have t2 : Cm / κ ^ 4 * (3 * D * k2 + n4) = 3 * (Cm * D) * (q * k2) + Cm * (q * n4) := by
    rw [hq]; ring
  have t3 : 320 * D * k2 / κ ^ 2 ≤ 320 * D * (q * k2) := by
    have : 320 * D * k2 / κ ^ 2 = 320 * D * (1 / κ ^ 2 * k2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ2 hk2) (by positivity)
  have hqk : 0 ≤ q * k2 := by positivity
  have hqn : 0 ≤ q * n4 := by positivity
  have t4 : (3 * (Cm * D) + Cm + 320 * D + 16) / κ ^ 4 * (k2 + n4) =
      (3 * (Cm * D) + Cm + 320 * D + 16) * (q * k2 + q * n4) := by
    rw [hq]; ring
  rw [t2, t4]
  nlinarith [mul_nonneg hCD.le hqn, mul_nonneg hCm.le hqk, mul_nonneg hD.le hqn]

/-- **The marked sites in the mean**, for the amplitudes of a state. The holes repel each other. -/
theorem marks_mean : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l b : ℕ) (κ : ℝ)
    (sg : T2 L → T2 L → ℝ) (F : Finset (T2 L) → Cfg (T2 L) → ℂ),
    5 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 → IsSignRule sg → (∀ X, Dummy X (F X)) →
    (∀ Y, IsHoleFamily Y (amp sg F Y)) →
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ x,
      ∫ ω, (@ite ℝ (Marked b κ l v Y ω x) (Classical.propDecidable _)
        (‖amplAt l v Y (amp sg F Y) ω x‖ ^ 2) 0) ∂allMeasure _ _ ≤
      (L : ℝ) ^ 2 * (C / κ ^ 4 * ((l : ℝ) ^ 2 * kinG (amp sg F) + holeG (amp sg F) / (l : ℝ) ^ 4)) := by
  obtain ⟨Cm, hCm, hmain⟩ := marks_fam
  obtain ⟨Ct, hCt, htwo⟩ := HubbardDoping.twoHoleBound 2 (by norm_num)
  refine ⟨Cm + 16 * Ct, by positivity, ?_⟩
  intro _ L _ l b κ sg F hl hLl hκ hκ1 hsg hF hfam
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hLm : Cm * l ≤ L := by nlinarith
  have hLt : Ct * ((4 * l : ℕ) : ℝ) ≤ L := by push_cast; nlinarith
  have hk := kinG_nonneg (amp sg F)
  have hh := holeG_nonneg (amp sg F)
  have s1 : nearHole l (amp sg F) ≤ 16 * Ct * ((l : ℝ) ^ 2 * kinG (amp sg F)) := by
    have h := htwo L (4 * l) sg F (by omega) hLt hsg hF
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun x _ => ?_
      congr!
    · have hkin : kinSum sg F = kinG (amp sg F) := rfl
      rw [hkin]
      push_cast
      ring
  refine (hmain L l b κ (amp sg F) hl hLm hκ hκ1 hfam).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hκ4 : 0 < κ ^ 4 := by positivity
  have hκi : 1 ≤ 1 / κ ^ 4 := (one_le_div hκ4).mpr (pow_le_one₀ hκ.le hκ1)
  set k2 := (l : ℝ) ^ 2 * kinG (amp sg F)
  set n4 := holeG (amp sg F) / (l : ℝ) ^ 4
  have hk2 : 0 ≤ k2 := by positivity
  have hn4 : 0 ≤ n4 := by positivity
  have t1 : 16 * Ct * k2 ≤ 16 * Ct * (1 / κ ^ 4 * k2) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hk2 hκi) (by positivity)
  have t2 : (Cm + 16 * Ct) / κ ^ 4 * (k2 + n4) =
      Cm / κ ^ 4 * (k2 + n4) + 16 * Ct * (1 / κ ^ 4 * k2) + 16 * Ct * (1 / κ ^ 4 * n4) := by ring
  have t3 : 0 ≤ 16 * Ct * (1 / κ ^ 4 * n4) := by positivity
  rw [t2]
  linarith

end SquareTJ.Large31
