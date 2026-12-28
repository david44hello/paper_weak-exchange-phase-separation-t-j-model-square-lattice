-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradLongCellMeanV
import Mathlib

/-!
# The size of the uncertainty at the walls, summed (`CrudeGradLongCellNoise`)

The sum over the sites of `‖N_D(x)‖²` for the two cells at the wall that is nearest to `x` is at
most `C l⁻² n`. This gives the term `n / (s l³)` of Lemma 5.2.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond

open MeasureTheory

/-- The cells at a wall are cells. -/
lemma valid_wallCell [Mesh] {L : ℕ} [NeZero L] {l : ℕ} (hl : 1 ≤ l) (hL : l ≤ L) (v : T2 L)
    (a : Fin 2) (x : T2 L) (e : Bool) : ValidIdx l (wallCell l v a x e) := by
  have hn : 1 ≤ num l L := Mesh.pos l L hl hL
  have hnL : num l L ≤ L := num_le l L hl
  have hc : ∀ (k : ℕ), k < num l L → ((k : ZMod L)).val < num l L := fun k hk => by
    rw [ZMod.val_natCast_of_lt (hk.trans_le hnL)]
    exact hk
  have hcell : ∀ j, (cellIdx l v x j).val < num l L := fun j => cellIdx_val_lt l hl hL v x j
  have hwall : ∀ j, (wallL l v a x j).val < num l L := by
    intro j
    unfold wallL
    split_ifs
    · exact hcell j
    · unfold prvCell
      by_cases hj : j = a
      · subst hj
        rw [Function.update_self]
        split_ifs
        · exact hc _ (by omega)
        · exact hc _ (by have := hcell j; omega)
      · rw [Function.update_of_ne hj]
        exact hcell j
  intro j
  unfold wallCell
  cases e
  · exact hwall j
  · simp only [ite_true]
    unfold nxtCell
    by_cases hj : j = a
    · subst hj
      rw [Function.update_self]
      split_ifs with h
      · exact hc _ h
      · have := hc 0 (by omega)
        simpa using this
    · rw [Function.update_of_ne hj]
      exact hwall j

/-- **The uncertainty at the walls**, for every translation. -/
theorem noise_wall : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (κ : ℝ) (v : T2 L)
    (f : Fam L), 8 ≤ l → 4 * l ≤ L → 0 < κ → κ ≤ 1 → (∀ Y, IsHoleFamily Y (f Y)) →
    ∑ Y : Finset (T2 L), ∑ a, ∑ x, ∑ e : Bool,
      ∫ ω, (@ite ℝ (WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true))
        (Classical.propDecidable _) (‖nAmp l v Y (f Y) ω (wallCell l v a x e) x‖ ^ 2) 0)
        ∂allMeasure _ _ ≤ C / (l : ℝ) ^ 2 * holeG f := by
  classical
  obtain ⟨C, hC, hsize⟩ := noise_size
  refine ⟨4 * C, by positivity, ?_⟩
  intro _ L _ l κ v f hl hL hκ hκ1 hf
  have hlr : (8 : ℝ) ≤ l := by exact_mod_cast hl
  have hone : ∀ Y a x (e : Bool),
      ∫ ω, (if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) then
        ‖nAmp l v Y (f Y) ω (wallCell l v a x e) x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
      C / (l : ℝ) ^ 2 * sqn (f Y x) := by
    intro Y a x e
    obtain ⟨hi, hb⟩ := hsize L l v Y (f Y) (wallCell l v a x e) x (by omega) hL
      (valid_wallCell (by omega) (by omega) v a x e) (hf Y)
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_) hi
      (Filter.Eventually.of_forall fun ω => ?_)).trans hb
    · simp only [Pi.zero_apply]
      split_ifs <;> positivity
    · dsimp only
      by_cases hw : WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true)
      · have hsmall : ∀ B : Finset (T2 L), (B.card : ℝ) ≤ κ ^ 2 * l → 8 * B.card ≤ l ^ 2 := by
          intro B hB
          have h1 : (B.card : ℝ) ≤ l :=
            hB.trans (mul_le_of_le_one_left (by linarith) (pow_le_one₀ hκ.le hκ1))
          have h2 : B.card ≤ l := by exact_mod_cast h1
          calc 8 * B.card ≤ l * l := Nat.mul_le_mul hl h2
            _ = l ^ 2 := by ring
        have hcalm : Calm l v Y ω (wallCell l v a x e) := by
          cases e
          · exact ⟨fun z hz => (hw.1 z hz).1, hsmall _ hw.2.1⟩
          · exact ⟨fun z hz => (hw.1 z hz).2, hsmall _ hw.2.2.1⟩
        rw [ite_eq_left hw, ite_eq_left hcalm]
      · rw [ite_eq_right hw]
        split_ifs <;> positivity
  refine (Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun e _ => hone Y a x e).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, holeG]
  push_cast
  ring

end SquareTJ.Large31
