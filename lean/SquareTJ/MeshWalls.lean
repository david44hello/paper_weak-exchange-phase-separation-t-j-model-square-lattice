-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.MeshCosts
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open MeasureTheory WeakExchange CellSurface
open SquareTJ.Statements2D HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Spin WeakExchange.Flex
open HubbardPlane (T2 ee)
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open SquareTJ.Large31
open Classical

variable {L : ℕ} [NeZero L]

lemma sides_cover (Z : Bool → T2 L → RowFn L) (r : ℝ) (T : Finset (T2 L) → T2 L → ℝ)
    (hp : ∀ v Y x e, Integrable (Z e x v Y) (allMeasure (T2 L) (T2 L)) ∧
        ∫ ω, Z e x v Y ω ∂allMeasure (T2 L) (T2 L) ≤ r * T Y x) :
    Covers (fun v Y ω => ∑ x, ∑ e : Bool, Z e x v Y ω) ((2*r) * (∑ Y, ∑ x, T Y x)) := by
  let H : T2 L → RowFn L := fun x v Y ω => ∑ e : Bool, Z e x v Y ω
  refine Covers.sum H (fun x v Y => integrable_finsetSum _ fun e _ => (hp v Y x e).1)
    (translations _ fun v => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  unfold H
  rw [integral_finsetSum _ fun e _ => (hp v Y x e).1, Fintype.sum_bool]
  exact (add_le_add (hp v Y x true).2 (hp v Y x false).2).trans_eq (by ring)

lemma size_cost : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ)
    (F : Fam L) (a : Fin 2), 5 ≤ l → 4*l ≤ L → (∀ Y, IsHoleFamily Y (F Y)) →
    Covers (wallSizeCost F a l) (C / (l : ℝ)^2 * holeG F) := by
  obtain ⟨C,hC,hw⟩ := noise_size
  refine ⟨2*C,by positivity,?_⟩
  intro _ L _ l F a hl hL hf
  rw [mul_div_assoc]
  exact sides_cover (wallSize F a l) (C / (l : ℝ)^2) (fun Y x => sqn (F Y x))
    (fun v Y x e => hw L l v Y (F Y) (wallCell l v a x e) x hl hL
      (valid_wallCell (by omega) (by omega) v a x e) (hf Y))

lemma step_cost : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ)
    (F : Fam L) (a : Fin 2), 5 ≤ l → 4*l ≤ L → (∀ Y, IsHoleFamily Y (F Y)) →
    Covers (wallStepCost F a l) (C / (l : ℝ)^2 * kinG F) := by
  obtain ⟨C,hC,hw⟩ := noise_free
  refine ⟨2*C,by positivity,?_⟩
  intro _ L _ l F a hl hL hf
  rw [mul_div_assoc]
  have h := sides_cover (wallStep F a l) (C / (l : ℝ)^2) (fun Y x => sqn (hopVec (F Y) a x))
    (fun v Y x e => hw L l v Y (F Y) (wallCell l v a x e) x a hl hL
      (valid_wallCell (by omega) (by omega) v a x e) (hf Y))
  exact h.weaken (fun _ _ _ => le_rfl) (mul_le_mul_of_nonneg_left (kinetic_dir F a) (by positivity))

/-- Only the uncut state needs the two-hole exclusion estimate. -/
lemma cut_near {l : ℕ} {D : ℝ} (hl : 1 ≤ l) (hL : 8 * l + 1 ≤ L) (hD : 9 ≤ D)
    (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (f : Wave .d2 L) :
    nearHole l (fun Y => cutSector χ f Y) ≤
      (16 * Crude.twoHoleLocalConst .d2) * (l : ℝ)^2 *
        kinetic .d2 (thicken .d2 (D * l) (Finset.univ.filter fun x => χ x ≠ 0)) f := by
  rw [nearHole_cut]
  let S := Finset.univ.filter fun x => χ x ≠ 0
  have hu : ∑ x, χ x ^ 2 * Crude.closeHoleWt .d2 (4*l) x f ≤
      ∑ x ∈ S, Crude.closeHoleWt .d2 (4*l) x f := by
    unfold S
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : χ x = 0
    · simp [hx]
    · rw [ite_eq_left hx]
      exact mul_le_of_le_one_left (Crude.closeHoleWt_nonneg ..)
        (pow_le_one₀ (hχ x).1 (hχ x).2)
  refine (hu.trans (Crude.sum_closeHoleWt_le (b := 4*l) (by omega) (by omega) S f)).trans ?_
  have he : Crude.twoHoleLocalConst .d2 * ((4*l : ℕ) : ℝ)^2 =
      (16 * Crude.twoHoleLocalConst .d2) * (l : ℝ)^2 := by push_cast; ring
  rw [he]
  have ht := Crude.twoHoleLocalConst_pos .d2
  refine mul_le_mul_of_nonneg_left (Crude.kinetic_mono
    (Crude.thicken_mono ?_ (Finset.Subset.refl S)) f) (by positivity)
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  push_cast
  nlinarith

end SquareTJ.CrudeGrad
