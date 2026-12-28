-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Statements2D
public import SquareTJ.Large31Defs
public import WeakExchange.FlexJitter
import Mathlib

/-!
# The random partitions of Theorem 3.1 are rectangular meshes (`SquareTJ.Large31Bridge`)

`Theorem_3_1_Physical` uses the cells `partCell P J` of a random draw `P : PartDraw .d2 L p l`. For every `P` there is a mesh and
a translation with the same cells (`draw_cellIdx`). A bound for the sum over all translations that holds for every mesh gives the
same bound for the mean over the draws (`draw_mean_le`), because the draws contain a uniform translation.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardPlane WeakExchange WeakExchange.CellSurface WeakExchange.Flex
open HubbardCoexistence HubbardSurface
open SquareTJ.Statements2D
open scoped BigOperators

variable {L p l : ℕ} [NeZero L] [NeZero p]

lemma valid_of (hp : CellParams L p l) : WeakExchange.Geometry.ValidCellParams L p l :=
  ⟨hp.l_pos, hp.m_pos, hp.lower, hp.upper⟩

omit [NeZero p] in
lemma mem_cell_iff_partCell (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) (x : Sites .d2 L) :
    x ∈ WeakExchange.Geometry.cell L p l P J ↔ x ∈ partCell P J := by
  rw [WeakExchange.Geometry.mem_cell_iff, mem_partCell_iff]
  exact Iff.rfl

/-- The mesh of a draw. -/
@[instance_reducible] def drawMesh (hp : CellParams L p l) (P : PartDraw .d2 L p l) : Mesh :=
  jitterMesh (d := 2) (valid_of hp) P

/-- The translation of a draw. -/
def drawV (hp : CellParams L p l) (P : PartDraw .d2 L p l) : T2 L := jitterV (d := 2) (valid_of hp) P

/-- The name of the cell of `x` in the mesh is the index of the cell of `x` in the draw. -/
theorem draw_cellIdx (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l) (x : T2 L) :
    @cellIdx (drawMesh hp P) 2 L l (drawV hp P) x = padCellIdx L (partCellOf P x) :=
  (jitter_cellIdx_eq_iff (d := 2) (valid_of hp) P (partCellOf P x) x).2
    ((mem_cell_iff_partCell P (partCellOf P x) x).2 (mem_partCell_partCellOf hp h2l P x))

theorem draw_same_cell (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l) (x y : T2 L) :
    @cellIdx (drawMesh hp P) 2 L l (drawV hp P) x = @cellIdx (drawMesh hp P) 2 L l (drawV hp P) y ↔
      partCellOf P x = partCellOf P y := by
  rw [draw_cellIdx hp h2l, draw_cellIdx hp h2l]
  exact (padCellIdx_injective (d := 2) (valid_of hp)).eq_iff

/-- A bound for the sum over the translations of every mesh is a bound for the mean over the draws. -/
theorem draw_mean_le (hp : CellParams L p l) (Φ : Mesh → T2 L → ℝ) (B : ℝ)
    (h : ∀ M : Mesh, ∑ v : T2 L, Φ M v ≤ (L : ℝ) ^ 2 * B) :
    (uniformLaw (PartDraw .d2 L p l)).mean (fun P => Φ (drawMesh hp P) (drawV hp P)) ≤ B := by
  classical
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  set N : ℝ := (Fintype.card (PartDraw .d2 L p l) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set F : PartDraw .d2 L p l → ℝ := fun P => Φ (drawMesh hp P) (drawV hp P) with hF
  -- a translation of the draw changes only the translation of the mesh
  have hshift : ∀ (w : T2 L) (P : PartDraw .d2 L p l), F (shiftPartDraw (d := .d2) w P) = Φ (drawMesh hp P) (drawV hp P + w) := by
    intro w P
    have e1 : drawMesh hp (shiftPartDraw (d := .d2) w P) = drawMesh hp P := jitterMesh_shift (d := 2) (valid_of hp) P w
    have e2 : drawV hp (shiftPartDraw (d := .d2) w P) = drawV hp P + w := jitterV_shift (d := 2) (valid_of hp) P w
    simp only [hF]
    rw [e1, e2]
  have h1 : ∀ w : T2 L, ∑ P, F P = ∑ P, Φ (drawMesh hp P) (drawV hp P + w) := by
    intro w
    rw [← Equiv.sum_comp (shiftPartDraw (d := .d2) w) F]
    exact Finset.sum_congr rfl fun P _ => hshift w P
  have hcard : ((Finset.univ : Finset (T2 L)).card : ℝ) = (L : ℝ) ^ 2 := by
    rw [Finset.card_univ]
    have : Fintype.card (T2 L) = L ^ 2 := by simp [T2, ZMod.card]
    rw [this]; push_cast; ring
  have h2 : (L : ℝ) ^ 2 * ∑ P, F P ≤ N * ((L : ℝ) ^ 2 * B) := by
    have e : (L : ℝ) ^ 2 * ∑ P, F P = ∑ w : T2 L, ∑ P, Φ (drawMesh hp P) (drawV hp P + w) := by
      rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun w _ => h1 w
    rw [e, Finset.sum_comm, hN, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun P _ => ?_
    refine le_trans (le_of_eq ?_) (h (drawMesh hp P))
    exact Equiv.sum_comp (Equiv.addLeft (drawV hp P)) fun w => Φ (drawMesh hp P) w
  have h3 : (uniformLaw (PartDraw .d2 L p l)).mean F = 1 / N * ∑ P, F P := by
    unfold Law.mean uniformLaw
    rw [Finset.mul_sum]
  change (uniformLaw (PartDraw .d2 L p l)).mean F ≤ B
  rw [h3, one_div, inv_mul_le_iff₀ hN0]
  have h4 : (L : ℝ) ^ 2 * ∑ P, F P ≤ (L : ℝ) ^ 2 * (N * B) := h2.trans (le_of_eq (by ring))
  exact le_of_mul_le_mul_left h4 hL0

end SquareTJ.Large31
