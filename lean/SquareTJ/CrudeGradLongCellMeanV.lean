-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradLongCellJump
public import WeakExchange.FlexBonds
import all HubbardDoping.Body.Bonds
import all HubbardDoping.Body.Reduce
import Mathlib

/-!
# Weak bonds and jumps in the mean over the translations (`CrudeGradLongCellMeanV`)

A bond is a wall bond for a part `1 / l` of the translations of a mesh. So the energy on the weak
bonds is in the mean at most `C (l k + l⁻⁵ n)`, and the energy of the jumps at most
`C (k + l⁻⁵ n)`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond

open MeasureTheory

/-- A price that is paid on wall bonds only, in the sum over the translations. -/
lemma wall_mean [Mesh] {L : ℕ} [NeZero L] {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L)
    (T : Finset (T2 L) → Fin 2 → T2 L → ℝ) (hT0 : ∀ Y a x, 0 ≤ T Y a x) :
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a, ∑ x,
      (if cellIdx l v x = cellIdx l v (x + ee a) then 0 else T Y a x) ≤
      (L : ℝ) ^ 2 / l * ∑ Y : Finset (T2 L), ∑ a, ∑ x, T Y a x := by
  have hv : ∀ Y a x, ∑ v : T2 L, (if cellIdx l v x = cellIdx l v (x + ee a) then 0 else T Y a x) ≤
      (L : ℝ) ^ 2 / l * T Y a x := by
    intro Y a x
    have e : ∑ v : T2 L, (if cellIdx l v x = cellIdx l v (x + ee a) then 0 else T Y a x) =
        ((Finset.univ.filter fun v : T2 L => cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1)).card : ℝ) *
          T Y a x := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : cellIdx l v x = cellIdx l v (x + ee a)
      · rw [ite_eq_left h, ite_eq_right (not_not.2 h)]
      · rw [ite_eq_right h, ite_eq_left h]
    rw [e]
    exact mul_le_mul_of_nonneg_right (wall_fraction l hl hL x a) (hT0 Y a x)
  calc _ = ∑ Y : Finset (T2 L), ∑ a, ∑ x,
        ∑ v : T2 L, (if cellIdx l v x = cellIdx l v (x + ee a) then 0 else T Y a x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ Y : Finset (T2 L), ∑ a, ∑ x, (L : ℝ) ^ 2 / l * T Y a x :=
        Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ => hv Y a x
    _ = _ := by simp only [Finset.mul_sum]

/-- **The weak bonds in the mean** (the line of `w` in (h:eq:before), after the mean). -/
theorem weak_mean : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (κ : ℝ) (f : Fam L),
    8 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 → (∀ Y, IsHoleFamily Y (f Y)) →
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a, ∑ x, ∫ ω, weakE κ l v Y (f Y) ω a x ∂allMeasure _ _ ≤
      (L : ℝ) ^ 2 * (C * (l * kinG f + holeG f / (l : ℝ) ^ 5)) := by
  obtain ⟨Cw, hCw, hweak⟩ := WeakExchange.Flex.weak_bond 2 (by norm_num)
  obtain ⟨D, hD, hred⟩ := loop_pair_sumsG loopG
  refine ⟨2 + 6 * Cw * D + 2 * Cw + D + 16, by positivity, ?_⟩
  intro _ L _ l κ f hl hLl hκ hκ1 hf
  have hlr : (8 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hCD : 0 < Cw * D := mul_pos hCw hD
  have hL16 : 16 * l ≤ L := by
    have : (16 : ℝ) * l ≤ L := by nlinarith
    exact_mod_cast this
  have hLD : D * l ≤ L := by nlinarith
  have hk := kinG_nonneg f
  have hh := holeG_nonneg f
  let T : Finset (T2 L) → Fin 2 → T2 L → ℝ := fun Y a x =>
    2 * sqn (hopVec (f Y) a x) + Cw * (2 * (sitePairs l Y x (x + ee a) (f Y x) / (l : ℝ) ^ 2 +
      nearPairs l Y x (f Y x) / (l : ℝ) ^ 4) + sqn (f Y x) / (l : ℝ) ^ 4)
  have hT0 : ∀ Y a x, 0 ≤ T Y a x := fun Y a x => by
    have a1 := sitePairs_nonneg_aux l Y x (x + ee a) (f Y x)
    have a2 := nearPairs_nonneg_aux l Y x (f Y x)
    have a3 := HubbardDoping.Body.sqn_nonneg_aux (f Y x)
    have a4 := HubbardDoping.Body.sqn_nonneg_aux (hopVec (f Y) a x)
    positivity
  obtain ⟨h1, -, h3⟩ := hred L l (fun _ _ => 1) f (by omega) hLD hf
  have hTs : ∑ Y : Finset (T2 L), ∑ a, ∑ x, T Y a x ≤
      (2 + 6 * Cw * D) * ((l : ℝ) ^ 2 * kinG f) + 2 * Cw * (holeG f / (l : ℝ) ^ 4) := by
    have e : ∑ Y : Finset (T2 L), ∑ a, ∑ x, T Y a x = 2 * kinG f + Cw * (2 *
        ((∑ Y : Finset (T2 L), ∑ a, ∑ x, sitePairs l Y x (x + ee a) (f Y x)) / (l : ℝ) ^ 2 +
          2 * (∑ Y : Finset (T2 L), ∑ x, nearPairs l Y x (f Y x)) / (l : ℝ) ^ 4) +
        2 * holeG f / (l : ℝ) ^ 4) := by
      simp only [T, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, kinG, holeG]
      push_cast
      ring
    rw [e]
    have b1 : (∑ Y : Finset (T2 L), ∑ a, ∑ x, sitePairs l Y x (x + ee a) (f Y x)) / (l : ℝ) ^ 2 ≤
        D * ((l : ℝ) ^ 2 * kinG f) := by
      rw [div_le_iff₀ (by positivity)]
      exact h1.trans (le_of_eq (by ring))
    have b2 : 2 * (∑ Y : Finset (T2 L), ∑ x, nearPairs l Y x (f Y x)) / (l : ℝ) ^ 4 ≤
        2 * D * ((l : ℝ) ^ 2 * kinG f) := by
      rw [div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left h3 (by norm_num)).trans (le_of_eq (by ring))
    have b3 : kinG f ≤ (l : ℝ) ^ 2 * kinG f := le_mul_of_one_le_left hk (by nlinarith)
    have b4 := mul_le_mul_of_nonneg_left (add_le_add b1 b2) (show 0 ≤ 2 * Cw by positivity)
    have b5 : Cw * (2 * holeG f / (l : ℝ) ^ 4) = 2 * Cw * (holeG f / (l : ℝ) ^ 4) := by ring
    linarith
  have hone : ∀ (v : T2 L) Y a x, ∫ ω, weakE κ l v Y (f Y) ω a x ∂allMeasure _ _ ≤
      if cellIdx l v x = cellIdx l v (x + ee a) then 0 else T Y a x := by
    intro v Y a x
    obtain ⟨hi, hb⟩ := hweak L l v κ Y (f Y) a x (by omega) hL16 hκ hκ1 (hf Y)
    have hle : ∫ ω, weakE κ l v Y (f Y) ω a x ∂allMeasure _ _ ≤ _ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by
        unfold weakE
        simp only [Pi.zero_apply]
        split_ifs
        · positivity
        · exact le_rfl) hi (Filter.Eventually.of_forall fun ω => by
        dsimp only
        unfold weakE
        by_cases hw : WeakB κ l v Y ω a x
        · have hw' : weakBond l v κ ω Y a x := by
            obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hw
            have hcard : ∀ z : T2 L, ((ω (cellIdx l v z)).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) →
                8 * (ω (cellIdx l v z)).2.card ≤ (fullCell l v (cellIdx l v z)).card := by
              intro z hz
              have d1 := (WeakExchange.Flex.card_fullCell l (by omega) (by omega) v z).1
              have d2 : ((ω (cellIdx l v z)).2.card : ℝ) ≤ l := by
                refine hz.trans (mul_le_of_le_one_left hl0.le (pow_le_one₀ hκ.le hκ1))
              have d3 : (ω (cellIdx l v z)).2.card ≤ l := by exact_mod_cast d2
              calc 8 * (ω (cellIdx l v z)).2.card ≤ l * l := Nat.mul_le_mul hl d3
                _ = l ^ 2 := by ring
                _ ≤ _ := d1
            exact ⟨c1, c2, c3, c4, hcard _ c5, hcard _ c6, c7⟩
          rw [ite_eq_left hw, ite_eq_left hw']
        · rw [ite_eq_right hw]
          split_ifs
          · positivity
          · exact le_rfl)
    refine hle.trans (hb.trans ?_)
    change (if cellIdx l v x = cellIdx l v (x + ee a) then (0 : ℝ) else _) ≤ _
    split_ifs
    · exact le_rfl
    · have a1 := sitePairs_nonneg_aux l Y x (x + ee a) (f Y x)
      have a2 := nearPairs_nonneg_aux l Y x (f Y x)
      dsimp only [T]
      have hc : κ ^ 2 + 1 / (l : ℝ) ^ 2 ≤ 2 := by
        have e1 : κ ^ 2 ≤ 1 := pow_le_one₀ hκ.le hκ1
        have e2 : 1 / (l : ℝ) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith
        linarith
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hCw.le)
      exact mul_le_mul_of_nonneg_right hc (by positivity)
  refine (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun a _ =>
    Finset.sum_le_sum fun x _ => hone v Y a x).trans ?_
  refine (wall_mean (by omega) (by omega) T hT0).trans ?_
  refine (mul_le_mul_of_nonneg_left hTs (by positivity)).trans ?_
  have hfin : (L : ℝ) ^ 2 / l * ((2 + 6 * Cw * D) * ((l : ℝ) ^ 2 * kinG f) +
      2 * Cw * (holeG f / (l : ℝ) ^ 4)) =
      (L : ℝ) ^ 2 * ((2 + 6 * Cw * D) * (l * kinG f) + 2 * Cw * (holeG f / (l : ℝ) ^ 5)) := by
    field_simp
  rw [hfin]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have c1 : 0 ≤ (l : ℝ) * kinG f := by positivity
  have c2 : 0 ≤ holeG f / (l : ℝ) ^ 5 := by positivity
  nlinarith [mul_nonneg hCD.le c1, mul_nonneg hCD.le c2, mul_nonneg hCw.le c1, mul_nonneg hD.le c1,
    mul_nonneg hD.le c2]

/-- **The jumps in the mean** (the line of `T` in (h:eq:before), after the mean). -/
theorem jump_mean : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ (l₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (f : Fam L),
      l₀ ≤ l → C * l ≤ L → (∀ Y, IsHoleFamily Y (f Y)) →
      ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a, ∑ x, ∫ ω, jumpE κ l v Y (f Y) ω a x ∂allMeasure _ _ ≤
        (L : ℝ) ^ 2 * (C * (kinG f + holeG f / (l : ℝ) ^ 5)) := by
  obtain ⟨κ₀, hκ₀, hj⟩ := jump_le
  obtain ⟨Cw, hCw, hw⟩ := weak_mean
  refine ⟨min κ₀ (1 / 2), lt_min hκ₀ (by norm_num), fun κ hκ hκ1 => ?_⟩
  obtain ⟨l₀, C, hC, hjump⟩ := hj κ hκ (hκ1.trans (min_le_left _ _))
  refine ⟨max l₀ 8, C * (1 + Cw) + C + Cw, by positivity, ?_⟩
  intro _ L _ l f hl hL hf
  have hl8 : 8 ≤ l := (le_max_right _ _).trans hl
  have hlr : (8 : ℝ) ≤ l := by exact_mod_cast hl8
  have hl0 : (0 : ℝ) < l := by linarith
  have hCC : 0 < C * Cw := mul_pos hC hCw
  have hk := kinG_nonneg f
  have hh := holeG_nonneg f
  have hκ2 : 2 * κ ≤ 1 := by linarith [hκ1.trans (min_le_right _ _)]
  have h1 := hw L l (2 * κ) f hl8 (by nlinarith) (by linarith) hκ2 hf
  have h2 := fun v : T2 L => (hjump L l v f ((le_max_left _ _).trans hl) (by nlinarith) hf).2
  refine (Finset.sum_le_sum fun v _ => h2 v).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hcard : ((Finset.univ : Finset (T2 L)).card : ℝ) = (L : ℝ) ^ 2 := by
    rw [Finset.card_univ]
    simp [ZMod.card]
  rw [hcard]
  set wk := ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a, ∑ x,
    ∫ ω, weakE (2 * κ) l v Y (f Y) ω a x ∂allMeasure _ _
  have h3 : wk / l ≤ (L : ℝ) ^ 2 * (Cw * (kinG f + holeG f / (l : ℝ) ^ 5)) := by
    rw [div_le_iff₀ hl0]
    refine h1.trans ?_
    have h4 : 0 ≤ holeG f / (l : ℝ) ^ 5 := by positivity
    have h5 : holeG f / (l : ℝ) ^ 5 ≤ l * (holeG f / (l : ℝ) ^ 5) :=
      le_mul_of_one_le_left h4 (by linarith)
    calc (L : ℝ) ^ 2 * (Cw * (l * kinG f + holeG f / (l : ℝ) ^ 5))
        ≤ (L : ℝ) ^ 2 * (Cw * (l * kinG f + l * (holeG f / (l : ℝ) ^ 5))) := by gcongr
      _ = _ := by ring
  have hS : 0 ≤ kinG f + holeG f / (l : ℝ) ^ 5 := by positivity
  calc C * ((L : ℝ) ^ 2 * kinG f + wk / l + (L : ℝ) ^ 2 * (holeG f / (l : ℝ) ^ 5))
      ≤ C * ((L : ℝ) ^ 2 * kinG f + (L : ℝ) ^ 2 * (Cw * (kinG f + holeG f / (l : ℝ) ^ 5)) +
          (L : ℝ) ^ 2 * (holeG f / (l : ℝ) ^ 5)) := by gcongr
    _ = (L : ℝ) ^ 2 * (C * (1 + Cw) * (kinG f + holeG f / (l : ℝ) ^ 5)) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hS) (by positivity)
        linarith

end SquareTJ.Large31
