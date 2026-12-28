-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletTransferCell
import Mathlib

/-!
# Transfer, part 4: one cell and one set of other holes (`SquareTJ.CrudeSinglet`)

`integral_cell_le` integrates `CellIneq` over the labels of all cells, for one cell `J` and one set
`Y` of holes outside of this cell.
-/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace SquareTJ.CrudeSinglet

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D
open SquareTJ.SingletsInside SquareTJ.SingletsMove SquareTJ.SingletsSmallSet
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (holeVec)
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

/-! ### Bounded measurable real functions -/

/-- Bounded and measurable, real valued. -/
def BdR {Ω : Type} [MeasurableSpace Ω] (F : Ω → ℝ) : Prop := Measurable F ∧ ∃ M : ℝ, ∀ ω, |F ω| ≤ M

section BoundedReal
variable {Ω : Type} [MeasurableSpace Ω] {F G : Ω → ℝ}

lemma BdR.add (hF : BdR F) (hG : BdR G) : BdR fun ω => F ω + G ω := by
  obtain ⟨hF, M, hM⟩ := hF
  obtain ⟨hG, N, hN⟩ := hG
  exact ⟨hF.add hG, M + N, fun ω => (abs_add_le _ _).trans (add_le_add (hM ω) (hN ω))⟩

lemma BdR.mul (hF : BdR F) (hG : BdR G) : BdR fun ω => F ω * G ω := by
  obtain ⟨hF, M, hM⟩ := hF
  obtain ⟨hG, N, hN⟩ := hG
  refine ⟨hF.mul hG, M * N, fun ω => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hM ω) (hN ω) (abs_nonneg _) ((abs_nonneg _).trans (hM ω))

lemma BdR.const (c : ℝ) : BdR fun _ : Ω => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

lemma BdR.sum {α : Type} (s : Finset α) {H : α → Ω → ℝ} (hH : ∀ i ∈ s, BdR (H i)) :
    BdR fun ω => ∑ i ∈ s, H i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BdR.const (Ω := Ω) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hH a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hH i (Finset.mem_insert_of_mem hi))

lemma BdR.ite {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω}) (hF : BdR F)
    (hG : BdR G) : BdR fun ω => if p ω then F ω else G ω := by
  obtain ⟨hF, M, hM⟩ := hF
  obtain ⟨hG, N, hN⟩ := hG
  refine ⟨Measurable.ite hp hF hG, max M N, fun ω => ?_⟩
  dsimp only
  split_ifs
  · exact (hM ω).trans (le_max_left _ _)
  · exact (hN ω).trans (le_max_right _ _)

lemma Bd.sq {F : Ω → ℂ} (hF : Bd F) : BdR fun ω => ‖F ω‖ ^ 2 := by
  obtain ⟨hF, M, hM⟩ := hF
  refine ⟨hF.norm.pow_const 2, M ^ 2, fun ω => ?_⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hM ω) 2

lemma BdR.integrable (hF : BdR F) {μ : Measure Ω} [IsFiniteMeasure μ] : Integrable F μ := by
  obtain ⟨hF, M, hM⟩ := hF
  exact Integrable.of_bound (C := M) hF.aestronglyMeasurable (Filter.Eventually.of_forall hM)

end BoundedReal

lemma BdR_flips {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] (J : ι)
    (φ : Finset V → ℝ) : BdR fun ω : ι → Label V => φ (ω J).2 := by
  have hφ : Measurable φ := measurable_from_top
  refine ⟨hφ.comp (measurable_snd.comp (measurable_pi_apply J)), ∑ B, |φ B|, fun ω => ?_⟩
  exact Finset.single_le_sum (f := fun B => |φ B|) (fun B _ => abs_nonneg _) (Finset.mem_univ _)

section Cell

variable {L p l : ℕ} [NeZero L] [NeZero p]

/-- The unit vector in the direction `a`. -/
abbrev uvec (a : Fin 2) : Sites .d2 L := Pi.single a 1

open Classical in
/-- The term of `partRegularFlipG` for one cell and one set of holes. -/
def regT (b : ℕ) (P : PartDraw .d2 L p l) (κ : ℝ) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (J : CellIndex .d2 p) (Y : Finset (Sites .d2 L))
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) : ℝ :=
  if (ω J).2 ⊆ partCell P J ∧ ((ω J).2.card : ℝ) + 1 ≤ 4 * κ ^ 2 * ((partCell P J).card : ℝ) then
    ∑ a : Fin 2, ∑ y ∈ partCell P J,
      let ea : Sites .d2 L := Pi.single a 1
      if y ∉ (ω J).2 ∧ (y + ea) ∉ (ω J).2 ∧
          partIsolated b P J Y ω y ∧ partIsolated b P J Y ω (y + ea) then
        ‖partMeanM P χ f J Y ω a (y + ea) - partMeanM P χ f J Y ω a y‖ ^ 2
      else 0
  else 0

/-- The term of `partDenseKinetic` for one cell and one set of holes. -/
def denT (P : PartDraw .d2 L p l) (κ : ℝ) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (J : CellIndex .d2 p) (Y : Finset (Sites .d2 L))
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) : ℝ :=
  if (ω J).2 ⊆ partCell P J ∧ 4 * κ ^ 2 * ((partCell P J).card : ℝ) < ((ω J).2.card : ℝ) then
    ∑ e ∈ bonds .d2 L (partCell P J), (1 / 2 : ℝ) *
      ‖(χ e.2 : ℂ) * amp (stdSign (Sites .d2 L)).sgn
          (partLabelAmp P (waveToComplex f) (swapLabelFlip J e.1 e.2 ω)) Y e.2 -
        (χ e.1 : ℂ) * amp (stdSign (Sites .d2 L)).sgn
          (partLabelAmp P (waveToComplex f) ω) Y e.1‖ ^ 2
  else 0

lemma regT_nonneg (b : ℕ) (P : PartDraw .d2 L p l) (κ : ℝ) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (J : CellIndex .d2 p) (Y : Finset (Sites .d2 L))
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) : 0 ≤ regT b P κ χ f J Y ω := by
  unfold regT
  split_ifs
  · refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    dsimp only
    split_ifs <;> positivity
  · exact le_rfl

lemma denT_nonneg (P : PartDraw .d2 L p l) (κ : ℝ) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (J : CellIndex .d2 p) (Y : Finset (Sites .d2 L))
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) : 0 ≤ denT P κ χ f J Y ω := by
  unfold denT
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => by positivity
  · exact le_rfl

theorem regular_eq (b : ℕ) (P : PartDraw .d2 L p l) (κ : ℝ) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    partRegularFlipG p l b P κ χ f ω =
      ∑ J, ∑ Y, if (Y ∩ partCell P J).card = 0 then regT b P κ χ f J Y ω else 0 := by
  unfold partRegularFlipG regT
  refine Finset.sum_congr rfl fun J _ => ?_
  dsimp only
  split_ifs with h
  · exact Finset.sum_congr rfl fun Y _ => rfl
  · simp

theorem dense_eq (P : PartDraw .d2 L p l) (κ : ℝ) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    partDenseKinetic p l P κ χ f ω =
      ∑ J, ∑ Y, if (Y ∩ partCell P J).card = 0 then denT P κ χ f J Y ω else 0 := by
  unfold partDenseKinetic denT
  refine Finset.sum_congr rfl fun J _ => ?_
  dsimp only
  split_ifs with h
  · exact Finset.sum_congr rfl fun Y _ => rfl
  · simp

lemma denT_eq (P : PartDraw .d2 L p l) (κ : ℝ) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (J : CellIndex .d2 p) (Y : Finset (Sites .d2 L))
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    denT P κ χ f J Y ω =
      ∑ e ∈ bonds .d2 L (partCell P J),
        if 4 * κ ^ 2 * ((partCell P J).card : ℝ) < ((ω J).2.card : ℝ) then
          (if (ω J).2 ⊆ partCell P J then
            (1 / 2 : ℝ) * hopT P J Y (hv χ f Y) ω e.1 e.2 else 0) else 0 := by
  unfold denT
  by_cases h1 : (ω J).2 ⊆ partCell P J <;>
    by_cases h2 : 4 * κ ^ 2 * ((partCell P J).card : ℝ) < ((ω J).2.card : ℝ)
  · simp only [h1, h2, and_self, ite_true]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [amp_part, amp_part]
    rfl
  all_goals simp [h1, h2]

lemma partMeanM_eq (P : PartDraw .d2 L p l) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (J : CellIndex .d2 p) (Y : Finset (Sites .d2 L))
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) (a : Fin 2) (y : Sites .d2 L) :
    partMeanM P χ f J Y ω a y =
      (amplH (partCellOf P) Y (hv χ f Y) (setL J ω (insert y (ω J).2)) (y + uvec a) +
        amplH (partCellOf P) Y (hv χ f Y) (setL J ω (insert y (ω J).2)) (y - uvec a)) / 2 := by
  have a1 := amp_part P χ f Y (setL J ω (insert y (ω J).2)) (y + uvec a)
  have a2 := amp_part P χ f Y (setL J ω (insert y (ω J).2)) (y - uvec a)
  exact congrArg₂ (fun u v : ℂ => (u + v) / 2) a1 a2

/-- `G_D` in the cell is at most the sum in Statements2D. -/
theorem cellG_le (hp : CellParams L p l) (h100 : 100 * l ≤ L) (P : PartDraw .d2 L p l) {b : ℕ}
    (hb : 1 ≤ b) (κ : ℝ) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (J : CellIndex .d2 p) (Y : Finset (Sites .d2 L)) (hY : (Y ∩ partCell P J).card = 0)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    cellG b (4 * κ ^ 2) (gCell hp h100 P J Y (hv χ f Y) ω) ≤
      ∑ B, regT b P κ χ f J Y (setL J ω B) := by
  classical
  refine le_trans ?_ (sum_sets_map_le (pemb hp h100 P J) (fun B => regT b P κ χ f J Y (setL J ω B))
    fun B => regT_nonneg b P κ χ f J Y _)
  unfold cellG
  refine Finset.sum_le_sum fun B _ => ?_
  have hsub : B.map (pemb hp h100 P J) ⊆ partCell P J := by
    rw [← map_pemb hp h100 P J]
    exact Finset.map_subset_map.2 (Finset.subset_univ B)
  by_cases hB : (B.card : ℝ) + 1 ≤ 4 * κ ^ 2 * ((cL P J 0 * cL P J 1 : ℕ) : ℝ)
  swap
  · rw [ite_eq_right hB]; exact regT_nonneg b P κ χ f J Y _
  rw [ite_eq_left hB]
  unfold regT
  rw [ite_eq_left (by
    rw [setL_self]
    simp only [Finset.card_map, card_cell hp h100 P J]
    exact ⟨hsub, hB⟩)]
  refine Finset.sum_le_sum fun a _ => ?_
  have hmean : ∀ y : CellPt (cL P J 0) (cL P J 1), Iso b B y →
      partMeanM P χ f J Y (setL J ω (B.map (pemb hp h100 P J))) a (pemb hp h100 P J y) =
        cellM (gCell hp h100 P J Y (hv χ f Y) ω) B a y := by
    intro y hy
    obtain ⟨h1, h2⟩ := Iso_crd hy a
    rw [partMeanM_eq]
    unfold cellM gCell
    rw [setL_self, setL_setL]
    simp only [Finset.map_insert]
    have hu : pemb hp h100 P J (up a y) = pemb hp h100 P J y + uvec a :=
      cfun_up _ a y (by omega)
    have hd : pemb hp h100 P J (dn a y) = pemb hp h100 P J y - uvec a :=
      cfun_dn _ a y (by omega)
    rw [hu, hd]
  rw [← map_pemb hp h100 P J, Finset.sum_map]
  refine Finset.sum_le_sum fun y _ => ?_
  dsimp only
  by_cases hc : y ∉ B ∧ up a y ∉ B ∧ Iso b B y ∧ Iso b B (up a y)
  swap
  · rw [ite_eq_right hc]; split_ifs <;> positivity
  rw [ite_eq_left hc]
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have hu : pemb hp h100 P J (up a y) = pemb hp h100 P J y + uvec a :=
    cfun_up _ a y (by have := Iso_crd h3 a; omega)
  have hS : (setL J ω (B.map (pemb hp h100 P J)) J).2 = B.map (pemb hp h100 P J) := by
    rw [setL_self]
  rw [← hu, ite_eq_left, hmean y h3, hmean (up a y) h4]
  refine ⟨?_, ?_, partIsolated_of_iso hp h100 P J Y hY _ B hS y h3,
    partIsolated_of_iso hp h100 P J Y hY _ B hS (up a y) h4⟩
  · rw [hS, Finset.mem_map']; exact h1
  · rw [hS, Finset.mem_map']; exact h2

/-! ### Integrability -/

lemma BdR_singT (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) (Y : Finset (Sites .d2 L))
    (h : Sites .d2 L → Cfg (Sites .d2 L) → ℂ) : BdR (singT P J Y h) := by
  unfold singT
  refine BdR.sum _ fun e _ => ?_
  have h1 := (Bd_ampl (ι := CellIndex .d2 p) (partCellOf P) (insert e.1 Y) (h e.1)).sq
  exact (BdR.ite (measurableSet_flips fun b => e.2 ∈ b J) h1 (BdR.const 0)).add
    ((BdR_flips J fun B => (B.card : ℝ) / ((partCell P J).card : ℝ)).mul h1)

lemma BdR_hopT (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) (Y : Finset (Sites .d2 L))
    (h : Sites .d2 L → Cfg (Sites .d2 L) → ℂ) (x y : Sites .d2 L) :
    BdR fun ω => hopT P J Y h ω x y :=
  (Bd_hop (partCellOf P) Y h J x y).sq

lemma BdR_denT (P : PartDraw .d2 L p l) (κ : ℝ) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (J : CellIndex .d2 p) (Y : Finset (Sites .d2 L)) : BdR (denT P κ χ f J Y) := by
  have h : denT P κ χ f J Y = fun ω => ∑ e ∈ bonds .d2 L (partCell P J),
        if 4 * κ ^ 2 * ((partCell P J).card : ℝ) < ((ω J).2.card : ℝ) then
          (if (ω J).2 ⊆ partCell P J then
            (1 / 2 : ℝ) * hopT P J Y (hv χ f Y) ω e.1 e.2 else 0) else 0 :=
    funext fun ω => denT_eq P κ χ f J Y ω
  rw [h]
  refine BdR.sum _ fun e _ => ?_
  exact BdR.ite (measurableSet_flips fun b => 4 * κ ^ 2 * ((partCell P J).card : ℝ) <
      ((b J).card : ℝ))
    (BdR.ite (measurableSet_flips fun b => b J ⊆ partCell P J)
      ((BdR.const (1 / 2)).mul (BdR_hopT P J Y (hv χ f Y) e.1 e.2)) (BdR.const 0)) (BdR.const 0)

lemma Bd_partMeanM (P : PartDraw .d2 L p l) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (J : CellIndex .d2 p) (Y : Finset (Sites .d2 L)) (a : Fin 2) (y : Sites .d2 L) :
    Bd fun ω => partMeanM P χ f J Y ω a y := by
  have h : (fun ω => partMeanM P χ f J Y ω a y) = fun ω =>
      (amplH (partCellOf P) Y (hv χ f Y) (setL J ω (insert y (ω J).2)) (y + uvec a) +
        amplH (partCellOf P) Y (hv χ f Y) (setL J ω (insert y (ω J).2)) (y - uvec a)) *
          (1 / 2) := by
    funext ω
    rw [partMeanM_eq]
    ring
  rw [h]
  exact ((Bd_ampl_setL (partCellOf P) _ _ J fun B => insert y B).add
    (Bd_ampl_setL (partCellOf P) _ _ J fun B => insert y B)).mul_const (1 / 2)

open Classical in
lemma BdR_regT (b : ℕ) (P : PartDraw .d2 L p l) (κ : ℝ) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (J : CellIndex .d2 p) (Y : Finset (Sites .d2 L)) : BdR (regT b P κ χ f J Y) := by
  unfold regT
  refine BdR.ite (measurableSet_flips fun b => b J ⊆ partCell P J ∧
    ((b J).card : ℝ) + 1 ≤ 4 * κ ^ 2 * ((partCell P J).card : ℝ)) ?_ (BdR.const 0)
  refine BdR.sum _ fun a _ => BdR.sum _ fun y _ => ?_
  dsimp only
  refine BdR.ite (measurableSet_flips fun B => y ∉ B J ∧ (y + uvec a) ∉ B J ∧
    (∀ z : Sites .d2 L, torusMaxDist y z ≤ 2 * b →
      z ∈ partCell P J ∧ z ∉ Y ∧ (z ≠ y → z ∉ B J)) ∧
    (∀ z : Sites .d2 L, torusMaxDist (y + uvec a) z ≤ 2 * b →
      z ∈ partCell P J ∧ z ∉ Y ∧ (z ≠ y + uvec a → z ∉ B J))) ?_ (BdR.const 0)
  exact ((Bd_partMeanM P χ f J Y a _).sub (Bd_partMeanM P χ f J Y a y)).sq

/-! ### The inequality for one cell, integrated -/

lemma tau_eq (l : ℕ) : tau l = 4 * ((Real.log (l : ℝ))⁻¹ ^ 3) ^ 2 := rfl

/-- `CellIneq` for one label. -/
theorem singT_sum_le {C δ : ℝ} {b : ℕ} (hC : 0 < C) (hδ : 0 ≤ δ) (hb : 1 ≤ b) (h3 : 3 ≤ l)
    (hcell : CellIneq C δ b l) (hp : CellParams L p l) (h100 : 100 * l ≤ L)
    (P : PartDraw .d2 L p l) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (J : CellIndex .d2 p) (Y : Finset (Sites .d2 L)) (hY : (Y ∩ partCell P J).card = 0)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    ∑ B, singT P J Y (hv χ f Y) (setL J ω B) ≤
      ∑ B, 4 * C * (l : ℝ) ^ 2 * (regT b P ((Real.log (l : ℝ))⁻¹ ^ 3) χ f J Y (setL J ω B) +
        2 * denT P ((Real.log (l : ℝ))⁻¹ ^ 3) χ f J Y (setL J ω B) +
        δ * ∑ e ∈ bonds .d2 L (partCell P J), hopT P J Y (hv χ f Y) (setL J ω B) e.1 e.2) := by
  classical
  have h1 := singT_le hp h100 P J Y (hv χ f Y) hY ω
  have h2 := hcell _ _ (cL_size hp h3 P J) _ (cellAmp_gCell hp h100 P J Y (hv χ f Y) hY ω)
  have h4 := cellG_le hp h100 P hb ((Real.log (l : ℝ))⁻¹ ^ 3) χ f J Y hY ω
  rw [← tau_eq] at h4
  have h5 := labelEdgeKin_le hp h100 P J Y (hv χ f Y)
    (fun n => tau l * ((cL P J 0 * cL P J 1 : ℕ) : ℝ) < (n : ℝ)) ω
  have h6 := labelEdgeKin_le hp h100 P J Y (hv χ f Y) (fun _ => True) ω
  have h7 : cardCut (fun _ => True) (gCell hp h100 P J Y (hv χ f Y) ω) =
      gCell hp h100 P J Y (hv χ f Y) ω := by
    funext v; simp [cardCut]
  rw [h7] at h6
  have h5' : ∑ B, ∑ e ∈ bonds .d2 L (partCell P J),
      (if tau l * ((cL P J 0 * cL P J 1 : ℕ) : ℝ) < ((setL J ω B J).2.card : ℝ) then
        (if (setL J ω B J).2 ⊆ partCell P J then hopT P J Y (hv χ f Y) (setL J ω B) e.1 e.2 else 0)
        else 0) = ∑ B, 2 * denT P ((Real.log (l : ℝ))⁻¹ ^ 3) χ f J Y (setL J ω B) := by
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [denT_eq, Finset.mul_sum, card_cell hp h100 P J, ← tau_eq]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  have h6' : ∑ B, ∑ e ∈ bonds .d2 L (partCell P J),
      (if True then
        (if (setL J ω B J).2 ⊆ partCell P J then hopT P J Y (hv χ f Y) (setL J ω B) e.1 e.2 else 0)
        else 0) ≤ ∑ B, ∑ e ∈ bonds .d2 L (partCell P J),
          hopT P J Y (hv χ f Y) (setL J ω B) e.1 e.2 := by
    refine Finset.sum_le_sum fun B _ => Finset.sum_le_sum fun e _ => ?_
    rw [ite_eq_left trivial]
    split_ifs
    · exact le_rfl
    · unfold hopT; positivity
  rw [h5'] at h5
  have h8 := h6.trans h6'
  have h11 : ∑ B, 4 * C * (l : ℝ) ^ 2 *
      (regT b P ((Real.log (l : ℝ))⁻¹ ^ 3) χ f J Y (setL J ω B) +
        2 * denT P ((Real.log (l : ℝ))⁻¹ ^ 3) χ f J Y (setL J ω B) +
        δ * ∑ e ∈ bonds .d2 L (partCell P J), hopT P J Y (hv χ f Y) (setL J ω B) e.1 e.2) =
      4 * (C * (l : ℝ) ^ 2 * ((∑ B, regT b P ((Real.log (l : ℝ))⁻¹ ^ 3) χ f J Y (setL J ω B)) +
        (∑ B, 2 * denT P ((Real.log (l : ℝ))⁻¹ ^ 3) χ f J Y (setL J ω B)) +
        δ * ∑ B, ∑ e ∈ bonds .d2 L (partCell P J),
          hopT P J Y (hv χ f Y) (setL J ω B) e.1 e.2)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.mul_sum (f := fun B => ∑ e ∈ bonds .d2 L (partCell P J),
        hopT P J Y (hv χ f Y) (setL J ω B) e.1 e.2)]
    ring
  rw [h11]
  have hl : 0 ≤ C * (l : ℝ) ^ 2 := by positivity
  have h9 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h4 h5)
    (mul_le_mul_of_nonneg_left h8 hδ)) hl
  exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h9) (by norm_num))

/-- **One cell and one set of other holes**, integrated over all labels. -/
theorem integral_cell_le {C δ : ℝ} {b : ℕ} (hC : 0 < C) (hδ : 0 ≤ δ) (hb : 1 ≤ b) (h3 : 3 ≤ l)
    (hcell : CellIneq C δ b l) (hp : CellParams L p l) (h100 : 100 * l ≤ L)
    (P : PartDraw .d2 L p l) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (J : CellIndex .d2 p) (Y : Finset (Sites .d2 L)) (hY : (Y ∩ partCell P J).card = 0) :
    ∫ ω, singT P J Y (hv χ f Y) ω ∂allMeasure (Sites .d2 L) (CellIndex .d2 p) ≤
      4 * C * (l : ℝ) ^ 2 *
        (∫ ω, regT b P ((Real.log (l : ℝ))⁻¹ ^ 3) χ f J Y ω
            ∂allMeasure (Sites .d2 L) (CellIndex .d2 p) +
          2 * ∫ ω, denT P ((Real.log (l : ℝ))⁻¹ ^ 3) χ f J Y ω
            ∂allMeasure (Sites .d2 L) (CellIndex .d2 p) +
          δ * ∑ e ∈ bonds .d2 L (partCell P J),
            sqn fun σ => hv χ f Y e.1 σ - hv χ f Y e.2 (swapCfg e.1 e.2 σ)) := by
  have h2l : 2 * l ≤ L := by omega
  have iS := (BdR_singT P J Y (hv χ f Y)).integrable
    (μ := allMeasure (Sites .d2 L) (CellIndex .d2 p))
  have iG := (BdR_regT b P ((Real.log (l : ℝ))⁻¹ ^ 3) χ f J Y).integrable
    (μ := allMeasure (Sites .d2 L) (CellIndex .d2 p))
  have iD := (BdR_denT P ((Real.log (l : ℝ))⁻¹ ^ 3) χ f J Y).integrable
    (μ := allMeasure (Sites .d2 L) (CellIndex .d2 p))
  have iH := fun x y : Sites .d2 L => (BdR_hopT P J Y (hv χ f Y) x y).integrable
    (μ := allMeasure (Sites .d2 L) (CellIndex .d2 p))
  have iK : Integrable (fun ω => ∑ e ∈ bonds .d2 L (partCell P J),
      hopT P J Y (hv χ f Y) ω e.1 e.2) (allMeasure (Sites .d2 L) (CellIndex .d2 p)) :=
    integrable_finsetSum _ fun e _ => iH e.1 e.2
  have iR : Integrable (fun ω => 4 * C * (l : ℝ) ^ 2 *
      (regT b P ((Real.log (l : ℝ))⁻¹ ^ 3) χ f J Y ω +
        2 * denT P ((Real.log (l : ℝ))⁻¹ ^ 3) χ f J Y ω +
        δ * ∑ e ∈ bonds .d2 L (partCell P J), hopT P J Y (hv χ f Y) ω e.1 e.2))
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) :=
    ((iG.add (iD.const_mul 2)).add (iK.const_mul δ)).const_mul (4 * C * (l : ℝ) ^ 2)
  have hval : ∫ ω, 4 * C * (l : ℝ) ^ 2 * (regT b P ((Real.log (l : ℝ))⁻¹ ^ 3) χ f J Y ω +
        2 * denT P ((Real.log (l : ℝ))⁻¹ ^ 3) χ f J Y ω +
        δ * ∑ e ∈ bonds .d2 L (partCell P J), hopT P J Y (hv χ f Y) ω e.1 e.2)
        ∂allMeasure (Sites .d2 L) (CellIndex .d2 p) =
      4 * C * (l : ℝ) ^ 2 *
        (∫ ω, regT b P ((Real.log (l : ℝ))⁻¹ ^ 3) χ f J Y ω
            ∂allMeasure (Sites .d2 L) (CellIndex .d2 p) +
          2 * ∫ ω, denT P ((Real.log (l : ℝ))⁻¹ ^ 3) χ f J Y ω
            ∂allMeasure (Sites .d2 L) (CellIndex .d2 p) +
          δ * ∑ e ∈ bonds .d2 L (partCell P J),
            sqn fun σ => hv χ f Y e.1 σ - hv χ f Y e.2 (swapCfg e.1 e.2 σ)) := by
    have a1 := integral_add (iG.add (iD.const_mul 2)) (iK.const_mul δ)
    have a2 := integral_add iG (iD.const_mul 2)
    simp only [Pi.add_apply] at a1 a2
    rw [integral_const_mul, a1, a2, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun e _ => iH e.1 e.2]
    congr 3
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨he1, -⟩ := Finset.mem_filter.1 he
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 he1
    have hcx := (partCellOf_eq_iff hp h2l P e.1 J).2 hx
    have hcy := (partCellOf_eq_iff hp h2l P e.2 J).2 hy
    have hn : ∀ z ∈ partCell P J, z ∉ Y := fun z hz hzY =>
      Finset.notMem_empty _ (Finset.card_eq_zero.1 hY ▸ Finset.mem_inter.2 ⟨hzY, hz⟩)
    have h := integral_hop (partCellOf P) Y (hv χ f Y) (hcx.trans hcy.symm) (hn _ hx) (hn _ hy)
      (hv_dummy χ f Y)
    rw [hcx] at h
    exact h
  rw [← hval, ← (split_integral J _ iS).2, ← (split_integral J _ iR).2]
  refine integral_mono (split_integral J _ iS).1 (split_integral J _ iR).1 fun ω => ?_
  dsimp only
  split_ifs
  · exact singT_sum_le hC hδ hb h3 hcell hp h100 P χ f J Y hY ω
  · exact le_rfl

end Cell

end SquareTJ.CrudeSinglet
