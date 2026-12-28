-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradLongCellMeanV
public import WeakExchange.FlexFree
import Mathlib

/-!
# The free bonds (`CrudeGradLongCellFree`)

With the isolation radius `b = L` no flipped site is isolated. So `StarB` are the free bonds, and
their energy is at most the kinetic energy.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond

open MeasureTheory

/-- No site is isolated for the radius `L`. -/
lemma not_isolated [Mesh] {L : ℕ} [NeZero L] {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l < L) (v : T2 L)
    (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (y : T2 L) : ¬Isolated L l v Y ω y := by
  intro h
  have hall : ∀ z, cellIdx l v z = cellIdx l v y := by
    intro z
    refine (h z ⟨fun j => ((z j - y j).val : ℤ), fun j => ?_, ?_⟩).1
    · have h1 := ZMod.val_lt (z j - y j)
      rw [abs_of_nonneg (by positivity)]
      push_cast
      omega
    · funext j
      simp
  have hcard := (WeakExchange.Flex.card_fullCell l hl (by omega) v y).2
  have huniv : fullCell l v (cellIdx l v y) = Finset.univ :=
    Finset.filter_true_of_mem fun z _ => hall z
  rw [huniv, Finset.card_univ] at hcard
  have hc : Fintype.card (T2 L) = L ^ 2 := by simp [ZMod.card]
  have h2 : L ^ 2 ≤ (2 * l) ^ 2 := by rw [← hc]; exact hcard
  exact absurd h2 (not_le.mpr (Nat.pow_lt_pow_left hL (by norm_num)))

lemma starB_iff [Mesh] {L : ℕ} [NeZero L] {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l < L) (v : T2 L)
    (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (a : Fin 2) (x : T2 L) :
    StarB L l v Y ω a x ↔ freeBond l v ω a x :=
  ⟨fun h => h.elim id fun h' => h'.elim (fun q => absurd q.2 (not_isolated hl hL v Y ω _))
    fun q => absurd q.2 (not_isolated hl hL v Y ω _), Or.inl⟩

/-- **The free bonds**, for every translation. -/
theorem free_sum [Mesh] {L : ℕ} [NeZero L] {l : ℕ} (hl : 1 ≤ l) (hL : 4 * l ≤ L) (v : T2 L)
    (f : Fam L) (hf : ∀ Y, IsHoleFamily Y (f Y)) :
    ∑ Y : Finset (T2 L), ∑ a, ∑ x, ∫ ω, (@ite ℝ (StarB L l v Y ω a x) (Classical.propDecidable _)
      (‖amplAt l v Y (f Y) ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y (f Y) ω x‖ ^ 2) 0)
      ∂allMeasure _ _ ≤ kinG f := by
  classical
  unfold kinG
  refine Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ => ?_
  obtain ⟨-, h⟩ := WeakExchange.Flex.free_bond l hl (by omega) v Y (f Y) (hf Y) a x
  have h1 : ∫ ω, (if StarB L l v Y ω a x then
      ‖amplAt l v Y (f Y) ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y (f Y) ω x‖ ^ 2 else 0)
      ∂allMeasure _ _ ≤ if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec (f Y) a x) else 0 := by
    refine le_trans (le_of_eq ?_) h
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    by_cases hs : StarB L l v Y ω a x
    · rw [ite_eq_left hs, ite_eq_left ((starB_iff hl (by omega) v Y ω a x).mp hs)]
    · rw [ite_eq_right hs, ite_eq_right fun hc => hs ((starB_iff hl (by omega) v Y ω a x).mpr hc)]
  refine h1.trans ?_
  split_ifs
  · exact le_rfl
  · exact sqnG_nonneg _

end SquareTJ.Large31
