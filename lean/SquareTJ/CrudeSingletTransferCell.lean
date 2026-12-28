-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletTransferLabels
public import SquareTJ.CrudeSingletTransferGeo
import Mathlib

/-!
# Transfer, part 3: the amplitudes in one cell (`SquareTJ.CrudeSinglet`)

For one cell `J` without a site of `Y`, and one label `ω`, the function `gCell` on the labels of the
cell is a `CellAmp`. Its sums are compared with sums over sets of sites of the torus.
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

/-! ### Sums over sets -/

lemma sum_sets_map {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ↪ β) (F : Finset β → ℝ) (h0 : ∀ B, ¬ B ⊆ Finset.univ.map e → F B = 0) :
    ∑ B, F B = ∑ B : Finset α, F (B.map e) := by
  have h1 : ∑ B : Finset α, F (B.map e) =
      ∑ B ∈ Finset.univ.map (Finset.mapEmbedding e).toEmbedding, F B := by
    rw [Finset.sum_map]; rfl
  rw [h1]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun B _ hB => h0 B fun hs => hB ?_
  obtain ⟨B', -, rfl⟩ := Finset.subset_map_iff.1 hs
  exact Finset.mem_map.2 ⟨B', Finset.mem_univ _, rfl⟩

lemma sum_sets_map_le {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ↪ β) (F : Finset β → ℝ) (h0 : ∀ B, 0 ≤ F B) :
    ∑ B : Finset α, F (B.map e) ≤ ∑ B, F B := by
  have h1 : ∑ B : Finset α, F (B.map e) =
      ∑ B ∈ Finset.univ.map (Finset.mapEmbedding e).toEmbedding, F B := by
    rw [Finset.sum_map]; rfl
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun B _ _ => h0 B

/-- A site has at most four neighbors in the cell. -/
lemma card_adj_transfer {L₁ L₂ : ℕ} (x : CellPt L₁ L₂) :
    (Finset.univ.filter fun y => CellAdj x y).card ≤ 4 := by
  have hsub : (Finset.univ.filter fun y : CellPt L₁ L₂ => CellAdj x y) ⊆
      Finset.univ.biUnion fun d : Fin 4 => (cellStep d x).toFinset := by
    intro y hy
    have hy := (Finset.mem_filter.1 hy).2
    have hx1 := x.1.isLt
    have hx2 := x.2.isLt
    have hy1 := y.1.isLt
    have hy2 := y.2.isLt
    refine Finset.mem_biUnion.2 ?_
    rcases hy with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩
    · refine ⟨0, Finset.mem_univ _, Option.mem_toFinset.2 ?_⟩
      show (if h : x.1.val + 1 < L₁ then some (⟨x.1.val + 1, h⟩, x.2) else none) = some y
      rw [dite_eq_left (by omega)]
      exact congrArg some (Prod.ext (Fin.ext h1) h2)
    · refine ⟨1, Finset.mem_univ _, Option.mem_toFinset.2 ?_⟩
      show (if h : 0 < x.1.val then some (⟨x.1.val - 1, by omega⟩, x.2) else none) = some y
      rw [dite_eq_left (by omega)]
      exact congrArg some (Prod.ext (Fin.ext (by show x.1.val - 1 = y.1.val; omega)) h2)
    · refine ⟨2, Finset.mem_univ _, Option.mem_toFinset.2 ?_⟩
      show (if h : x.2.val + 1 < L₂ then some (x.1, ⟨x.2.val + 1, h⟩) else none) = some y
      rw [dite_eq_left (by omega)]
      exact congrArg some (Prod.ext h1 (Fin.ext h2))
    · refine ⟨3, Finset.mem_univ _, Option.mem_toFinset.2 ?_⟩
      show (if h : 0 < x.2.val then some (x.1, ⟨x.2.val - 1, by omega⟩) else none) = some y
      rw [dite_eq_left (by omega)]
      exact congrArg some (Prod.ext h1 (Fin.ext (by show x.2.val - 1 = y.2.val; omega)))
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ 1 fun d _ => ?_).trans (by simp)
  cases cellStep d x <;> simp

/-! ### The amplitudes -/

section Cell

variable {L p l : ℕ} [NeZero L] [NeZero p]

/-- The spin vector of the hole at `x`, with the other holes at `Y` and the weight `χ`. -/
def hv (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (Y : Finset (Sites .d2 L)) (x : Sites .d2 L) :
    Cfg (Sites .d2 L) → ℂ :=
  fun σ => (χ x : ℂ) * amp (stdSign (Sites .d2 L)).sgn (holeVec (waveToComplex f)) Y x σ

lemma hv_dummy (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (Y : Finset (Sites .d2 L)) (x : Sites .d2 L) :
    Dummy (insert x Y) (hv χ f Y x) := by
  intro σ hσ
  unfold hv
  by_cases hx : x ∈ Y
  · rw [HubbardDoping.amp_mem _ _ hx]; simp
  · rw [HubbardDoping.amp_apply _ _ hx, HubbardDoping.holeVec_dummy _ _ σ hσ]; simp

/-- The amplitude in the definitions of Statements2D. -/
lemma amp_part (P : PartDraw .d2 L p l) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (Y : Finset (Sites .d2 L)) (ω : CellIndex .d2 p → Label (Sites .d2 L)) (x : Sites .d2 L) :
    (χ x : ℂ) * amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P (waveToComplex f) ω) Y x =
      amplH (partCellOf P) Y (hv χ f Y) ω x := by
  unfold amplH ampl hv
  by_cases hx : x ∈ Y
  · rw [HubbardDoping.amp_mem _ _ hx]
    unfold amp
    simp [hx]
  · unfold amp
    rw [ite_eq_right hx, ite_eq_right hx]
    unfold partLabelAmp ampl
    rw [smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring_nf
    congr!

variable (hp : CellParams L p l) (h100 : 100 * l ≤ L) (P : PartDraw .d2 L p l)
  (J : CellIndex .d2 p) (Y : Finset (Sites .d2 L)) (h : Sites .d2 L → Cfg (Sites .d2 L) → ℂ)

/-- The function on the labels of the cell. -/
def gCell (ω : CellIndex .d2 p → Label (Sites .d2 L)) : LabelVertex (cL P J 0) (cL P J 1) → ℂ :=
  fun v => amplH (partCellOf P) Y h (setL J ω (v.2.map (pemb hp h100 P J))) (pemb hp h100 P J v.1)

include hp h100 in
lemma cellSites_alone (hY : (Y ∩ partCell P J).card = 0) (x : Sites .d2 L) :
    HubbardDoping.Body.cellSites (partCellOf P) (insert x Y) J = (partCell P J).erase x := by
  have h2l : 2 * l ≤ L := by omega
  ext z
  unfold HubbardDoping.Body.cellSites
  rw [Finset.mem_filter, Finset.mem_erase, partCellOf_eq_iff hp h2l, Finset.mem_insert]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨fun h => h2 (Or.inl h), h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨Finset.mem_univ _, h2, ?_⟩
    rintro (h3 | h3)
    · exact h1 h3
    · exact Finset.notMem_empty _ (Finset.card_eq_zero.1 hY ▸ Finset.mem_inter.2 ⟨h3, h2⟩)

include hp h100 in
lemma amplH_zero (hY : (Y ∩ partCell P J).card = 0)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) (x : Sites .d2 L)
    (hB : ¬((ω J).2 ⊆ (partCell P J).erase x ∧
      2 * (ω J).2.card ≤ ((partCell P J).erase x).card)) :
    amplH (partCellOf P) Y h ω x = 0 := by
  unfold amplH
  refine ampl_eq_zero_of_cellVec _ _ ω _ J ?_
  rw [cellSites_alone hp h100 P J Y hY x]
  exact hB

/-- The function `gCell` has the two properties of `CellAmp`. -/
theorem cellAmp_gCell (hY : (Y ∩ partCell P J).card = 0)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) : CellAmp (gCell hp h100 P J Y h ω) := by
  constructor
  · intro x B hB
    refine amplH_zero hp h100 P J Y h hY _ _ ?_
    rw [setL_self]
    rintro ⟨h1, h2⟩
    rcases hB with hB | hB
    · exact Finset.notMem_erase _ _ (h1 (Finset.mem_map_of_mem _ hB))
    · rw [Finset.card_erase_of_mem (pemb_mem hp h100 P J x), card_cell hp h100 P J] at h2
      simp only [Finset.card_map] at h2
      have : 0 < cL P J 0 * cL P J 1 := by
        have h3 := (partCell P J).card_pos.2 ⟨_, pemb_mem hp h100 P J x⟩
        rwa [card_cell hp h100 P J] at h3
      omega
  · intro x B' hx
    have h1 := ampl_zero_sum (partCellOf P) (insert (pemb hp h100 P J x) Y) ω
      (h (pemb hp h100 P J x)) J (B'.map (pemb hp h100 P J))
    have h2 : HubbardDoping.Body.cellSites (partCellOf P) (insert (pemb hp h100 P J x) Y) J \
        B'.map (pemb hp h100 P J) = (Finset.univ \ insert x B').map (pemb hp h100 P J) := by
      rw [cellSites_alone hp h100 P J Y hY]
      ext z
      rw [Finset.mem_sdiff, Finset.mem_erase, ← map_pemb hp h100 P J, Finset.mem_map]
      constructor
      · rintro ⟨⟨h3, z', -, rfl⟩, h4⟩
        refine Finset.mem_map_of_mem _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h5 => ?_⟩)
        rcases Finset.mem_insert.1 h5 with h5 | h5
        · exact h3 (by rw [h5])
        · exact h4 (Finset.mem_map_of_mem _ h5)
      · intro h3
        obtain ⟨z', h4, rfl⟩ := Finset.mem_map.1 h3
        have h5 := (Finset.mem_sdiff.1 h4).2
        refine ⟨⟨fun h6 => h5 ?_, z', Finset.mem_univ _, rfl⟩, fun h6 => h5 ?_⟩
        · rw [(pemb hp h100 P J).injective h6]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem ((Finset.mem_map' _).1 h6)
    rw [h2, Finset.sum_map] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold gCell amplH
    rw [Finset.map_insert]

/-! ### Comparison for one label -/

/-- The left side for one label. -/
def singT (ω : CellIndex .d2 p → Label (Sites .d2 L)) : ℝ :=
  ∑ e ∈ bonds .d2 L (partCell P J),
    ((if e.2 ∈ (ω J).2 then ‖amplH (partCellOf P) Y h ω e.1‖ ^ 2 else 0) +
      ((ω J).2.card : ℝ) / ((partCell P J).card : ℝ) * ‖amplH (partCellOf P) Y h ω e.1‖ ^ 2)

theorem singT_le (hY : (Y ∩ partCell P J).card = 0)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    ∑ B, singT P J Y h (setL J ω B) ≤ 4 * cellSing (gCell hp h100 P J Y h ω) := by
  classical
  rw [sum_sets_map (pemb hp h100 P J) (fun B => singT P J Y h (setL J ω B))]
  · unfold cellSing
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun B _ => ?_
    unfold singT
    rw [sum_bonds_cell hp h100 P J (fun x y =>
      (if y ∈ (setL J ω (B.map (pemb hp h100 P J)) J).2 then
        ‖amplH (partCellOf P) Y h (setL J ω (B.map (pemb hp h100 P J))) x‖ ^ 2 else 0) +
      ((setL J ω (B.map (pemb hp h100 P J)) J).2.card : ℝ) / ((partCell P J).card : ℝ) *
        ‖amplH (partCellOf P) Y h (setL J ω (B.map (pemb hp h100 P J))) x‖ ^ 2)]
    have hterm : ∀ x y : CellPt (cL P J 0) (cL P J 1),
        (if CellAdj x y then
          (if pemb hp h100 P J y ∈ (setL J ω (B.map (pemb hp h100 P J)) J).2 then
            ‖amplH (partCellOf P) Y h (setL J ω (B.map (pemb hp h100 P J)))
              (pemb hp h100 P J x)‖ ^ 2 else 0) +
          ((setL J ω (B.map (pemb hp h100 P J)) J).2.card : ℝ) / ((partCell P J).card : ℝ) *
            ‖amplH (partCellOf P) Y h (setL J ω (B.map (pemb hp h100 P J)))
              (pemb hp h100 P J x)‖ ^ 2 else 0) =
        (if y ∈ B then (if CellAdj x y then ‖gCell hp h100 P J Y h ω (x, B)‖ ^ 2 else 0) else 0) +
          (if CellAdj x y then (B.card : ℝ) / ((cL P J 0 * cL P J 1 : ℕ) : ℝ) *
            ‖gCell hp h100 P J Y h ω (x, B)‖ ^ 2 else 0) := by
      intro x y
      rw [setL_self]
      simp only [Finset.mem_map', Finset.card_map, card_cell hp h100 P J]
      by_cases h1 : CellAdj x y <;> by_cases h2 : y ∈ B <;> simp [h1, h2, gCell]
    simp only [hterm, Finset.sum_add_distrib]
    have hA : ∑ x, ∑ y, (if y ∈ B then
        (if CellAdj x y then ‖gCell hp h100 P J Y h ω (x, B)‖ ^ 2 else 0) else 0) =
        ∑ s ∈ B, ∑ x, if CellAdj x s then ‖gCell hp h100 P J Y h ω (x, B)‖ ^ 2 else 0 := by
      rw [Finset.sum_comm]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => y ∈ B)]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter fun y => ¬ y ∈ B), add_zero]
      · refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun x _ => ?_
        rw [ite_eq_left hs]
      · intro y hy
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [ite_eq_right (Finset.mem_filter.1 hy).2]
    have hB : ∑ x, ∑ y, (if CellAdj x y then (B.card : ℝ) / ((cL P J 0 * cL P J 1 : ℕ) : ℝ) *
        ‖gCell hp h100 P J Y h ω (x, B)‖ ^ 2 else 0) ≤
        4 * ((B.card : ℝ) / ((cL P J 0 * cL P J 1 : ℕ) : ℝ) *
          ∑ x, ‖gCell hp h100 P J Y h ω (x, B)‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast card_adj_transfer x
    rw [hA, mul_add]
    refine add_le_add ?_ hB
    have h0 : 0 ≤ ∑ s ∈ B, ∑ x, if CellAdj x s then ‖gCell hp h100 P J Y h ω (x, B)‖ ^ 2 else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    linarith
  · intro B hB
    unfold singT
    refine Finset.sum_eq_zero fun e _ => ?_
    have h1 : amplH (partCellOf P) Y h (setL J ω B) e.1 = 0 := by
      refine amplH_zero hp h100 P J Y h hY _ _ fun h2 => hB ?_
      rw [setL_self] at h2
      rw [map_pemb]
      exact h2.1.trans (Finset.erase_subset _ _)
    rw [h1]; simp

/-- One hop, for one label. -/
def hopT (ω : CellIndex .d2 p → Label (Sites .d2 L)) (x y : Sites .d2 L) : ℝ :=
  ‖amplH (partCellOf P) Y h (setL J ω ((ω J).2.map (Equiv.swap x y).toEmbedding)) y -
    amplH (partCellOf P) Y h ω x‖ ^ 2

/-- The energy of the labels with `q |B|`. -/
theorem labelEdgeKin_le (q : ℕ → Prop) [DecidablePred q]
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    labelEdgeKin (cardCut q (gCell hp h100 P J Y h ω)) ≤
      ∑ B, ∑ e ∈ bonds .d2 L (partCell P J),
        if q (setL J ω B J).2.card then
          (if (setL J ω B J).2 ⊆ partCell P J then hopT P J Y h (setL J ω B) e.1 e.2 else 0)
        else 0 := by
  classical
  refine le_trans (le_of_eq ?_) (sum_sets_map_le (pemb hp h100 P J)
    (fun B => ∑ e ∈ bonds .d2 L (partCell P J),
        if q (setL J ω B J).2.card then
          (if (setL J ω B J).2 ⊆ partCell P J then hopT P J Y h (setL J ω B) e.1 e.2 else 0)
        else 0) fun B => Finset.sum_nonneg fun e _ => by unfold hopT; split_ifs <;> positivity)
  have h1 : labelEdgeKin (cardCut q (gCell hp h100 P J Y h ω)) =
      ∑ B, ∑ x, ∑ y, if CellAdj x y then ‖cardCut q (gCell hp h100 P J Y h ω) (y, hopFlipSet x y B) -
        cardCut q (gCell hp h100 P J Y h ω) (x, B)‖ ^ 2 else 0 := by
    unfold labelEdgeKin
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold LabelEdge
    by_cases hxy : CellAdj x y
    · simp only [hxy, true_and, ite_true]
      rw [Finset.sum_ite_eq']
      simp
    · simp [hxy]
  rw [h1]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [sum_bonds_cell hp h100 P J (fun x y =>
    if q (setL J ω (B.map (pemb hp h100 P J)) J).2.card then
      (if (setL J ω (B.map (pemb hp h100 P J)) J).2 ⊆ partCell P J then
        hopT P J Y h (setL J ω (B.map (pemb hp h100 P J))) x y else 0) else 0)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  refine if_congr Iff.rfl ?_ rfl
  have hsub : B.map (pemb hp h100 P J) ⊆ partCell P J := by
    rw [← map_pemb hp h100 P J]
    exact Finset.map_subset_map.2 (Finset.subset_univ B)
  rw [setL_self]
  simp only [Finset.card_map, hsub, ite_true]
  unfold cardCut hopFlipSet
  simp only [Finset.card_map]
  by_cases hq : q B.card
  · simp only [hq, ite_true]
    unfold hopT gCell
    rw [setL_self, setL_setL]
    have hmap : (B.map (Equiv.swap x y).toEmbedding).map (pemb hp h100 P J) =
        (B.map (pemb hp h100 P J)).map
          (Equiv.swap (pemb hp h100 P J x) (pemb hp h100 P J y)).toEmbedding := by
      rw [Finset.map_map, Finset.map_map]
      congr 1
      ext z : 1
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
      exact ((pemb hp h100 P J).injective.map_swap x y z)
    simp only [hmap]
  · simp [hq]

end Cell

end SquareTJ.CrudeSinglet
