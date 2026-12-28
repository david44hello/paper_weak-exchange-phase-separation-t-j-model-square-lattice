-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.MeshCosts
import all SquareTJ.Large31JumpMain
import all SquareTJ.Large31JumpCross
import all HubbardDoping.Body.Bonds
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open MeasureTheory WeakExchange CellSurface
open HubbardDoping.Spin WeakExchange.Flex
open HubbardPlane (T2 ee)
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open SquareTJ.Large31
open Classical

lemma jump_cost : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ (l₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (F : Fam L) (a : Fin 2),
      l₀ ≤ l → C * l ≤ L → (∀ Y, IsHoleFamily Y (F Y)) →
      Covers (jumpCost F a l κ) (C * (kinG F + holeG F / (l : ℝ)^5)) := by
  obtain ⟨κ₀,hκ₀,h⟩ := jump_mean
  refine ⟨κ₀,hκ₀,fun κ hk hk' => ?_⟩
  obtain ⟨l₀,C,hC,hj⟩ := h κ hk hk'
  refine ⟨l₀,C,hC,?_⟩
  intro _ L _ l F a hl hL hf
  exact Covers.direction (fun j (x : T2 L) v Y ω => jumpE κ l v Y (F Y) ω j x)
    (fun j x v Y => Large31.integrable_jumpE κ l v Y (F Y) j x)
    (fun _ _ _ _ _ => by unfold jumpE; split_ifs <;> positivity)
    (hj L l F hl hL hf) a

lemma weak_cost : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (κ : ℝ)
    (F : Fam L) (a : Fin 2), 8 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 →
    (∀ Y, IsHoleFamily Y (F Y)) →
    Covers (weakCost F a l κ) (C * (l * kinG F + holeG F / (l : ℝ)^5)) := by
  obtain ⟨C,hC,hw⟩ := weak_mean
  refine ⟨C,hC,?_⟩
  intro _ L _ l κ F a hl hL hk hk' hf
  have hi (j : Fin 2) (x v : T2 L) (Y : Finset (T2 L)) :
      Integrable (fun ω => weakE κ l v Y (F Y) ω j x) (allMeasure _ _) := by
    have hh := Large31.crossW_integrable (κ/2) l v Y (F Y) (hf Y) j x
    unfold Large31.crossW at hh
    rw [show 2 * (κ / 2) = κ by ring] at hh
    exact hh
  exact Covers.direction (fun j (x : T2 L) v Y ω => weakE κ l v Y (F Y) ω j x) hi
    (fun _ _ _ _ _ => by unfold weakE; split_ifs <;> positivity)
    (hw L l κ F hl hL hk hk' hf) a

lemma mark_cost : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (κ : ℝ)
    (F : Fam L), 5 ≤ l → 4*l ≤ L → C * l ≤ L → 0 < κ → κ ≤ 1 →
    (∀ Y, IsHoleFamily Y (F Y)) →
    Covers (markCost F l κ)
      (nearHole l F + C / κ^4 * ((l : ℝ)^2 * kinG F + holeG F / (l : ℝ)^4)) := by
  obtain ⟨C,hC,hm⟩ := marks_fam
  refine ⟨C,hC,?_⟩
  intro _ L _ l κ F hl hL hL' hk hk' hf
  exact Covers.sum (fun (x : T2 L) v Y ω => if Marked L κ l v Y ω x then
      ‖amplAt l v Y (F Y) ω x‖ ^ 2 else 0)
    (fun x v Y => (restricted_ampl_integral (cellIdx l v) (insert x Y) (F Y x) ((hf Y).2 x)
      (fun ω => Marked L κ l v Y ω x) (mark_event (by omega) (by omega) v Y x)).1)
    (hm L l L κ F hl hL' hk hk' hf)

lemma edge_cost : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (κ : ℝ)
    (F : Fam L) (a : Fin 2), 5 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1/8 →
    (∀ Y, IsHoleFamily Y (F Y)) →
    Covers (edgeCost F a l κ) (C * (kinG F / l + holeG F / (l : ℝ)^5)) := by
  obtain ⟨C,hC,hn⟩ := noise_weak loopG
  refine ⟨C,hC,?_⟩
  intro _ L _ l κ F a hl hL hk hk' hf
  obtain ⟨hi,he⟩ := hn L l κ (fun _ _ => 1) F hl hL hk hk' hf
  let E : Fin 2 → T2 L → RowFn L := fun j x v Y ω => ∑ e, edgeStep F j l κ x e v Y ω
  have hit (j : Fin 2) (x v : T2 L) (Y : Finset (T2 L)) (e : Bool) :
      Integrable (edgeStep F j l κ x e v Y) (allMeasure _ _) := hi v Y j x e
  refine Covers.direction E
    (fun j x v Y => integrable_finsetSum _ fun e _ => hit j x v Y e)
    (fun j x v Y ω => Finset.sum_nonneg fun e _ => by unfold edgeStep; split_ifs <;> positivity) ?_ a
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun Y _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ =>
      integral_finsetSum _ fun e _ => hit j x v Y e)) he

end SquareTJ.CrudeGrad
