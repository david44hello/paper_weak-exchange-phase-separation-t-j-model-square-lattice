-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideCells2D
public import WeakExchange.SpinWallsSurface
public import WeakExchange.GluePriceExchange
public import WeakExchange.CellSurface
import Mathlib

/-!
# Exterior boxes and label measures of the 2D wide-window strip (`SquareTJ.WideStripMeasure2D`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.WideStrip2D

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.Whitney WeakExchange.Reading
open WeakExchange.CellSurface WeakExchange.Wall WeakExchange.Crude
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.WideJoin2D SquareTJ.WideCells2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (holeVec mkConf holes_mkConf holeVec_eq holeVec_dummy)
open HubbardDoping.Body (allMeasure ampl cellSites)
open HubbardDoping.Spin (Cfg Label dirMeasure labelMeasure cellVec prodVec flipVec
  spinProj totSq spinA siteOp spinProj_facts dirVec dirVec_unit measurable_dirVec sqn ip)
open HubbardTexture (sq2)
open scoped BigOperators Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesWideStripMeasure2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L]

/-! ### Part 1: `ExteriorBoxes` from `CellSurface.PartDraw` -/

section ExteriorBoxesPartDraw

lemma partCorner_mem_partCell {p l : ℕ} (hp : CellParams L p l)
    (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) :
    partCorner P J ∈ partCell P J := by
  rw [mem_partCell_iff]
  intro i
  rw [coordCell, mem_torIco, partCorner, sub_self, ZMod.val_zero]
  have hlen := (cellLen_bounds hp (P i).1 (J i)).1
  have hl := hp.l_pos
  omega

lemma partCell_nonempty {p l : ℕ} (hp : CellParams L p l)
    (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) :
    (partCell P J).Nonempty :=
  ⟨partCorner P J, partCorner_mem_partCell hp P J⟩

lemma partCell_injective {p l : ℕ} (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    (P : PartDraw .d2 L p l) : Function.Injective (partCell P) := by
  intro J₁ J₂ heq
  by_contra hne
  have hdis := partCell_pairwiseDisjoint hp h2l P (Finset.mem_univ J₁) (Finset.mem_univ J₂) hne
  obtain ⟨x, hx⟩ := partCell_nonempty hp P J₁
  exact Finset.disjoint_left.mp hdis hx (heq ▸ hx)

lemma partCell_eq_torusBox_sites {p l : ℕ} (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) :
    partCell P J =
      (Geometry.TorusBox.mk (partCorner P J) (fun i => cellLen L p l (P i).1 (J i))).sites := by
  ext x
  rw [mem_partCell_iff, Geometry.TorusBox.mem_sites_iff]
  refine forall_congr' fun i => ?_
  rw [coordCell, mem_torIco, Geometry.mem_torusIco]; rfl

lemma snappedBoundary_cells {p l : ℕ} (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    (O : Region .d2 L) (v : Sites .d2 L) (P : PartDraw .d2 L p l)
    (J : CellIndex .d2 p) :
    partCell P J ⊆ snappedBoundary p l O v P ∨
    partCell P J ⊆ (snappedBoundary p l O v P)ᶜ := by
  by_cases h : partCorner P J ∈ shiftRegion O v
  · left
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ J, h⟩, hx⟩
  · right
    rw [compl_snappedBoundary hp h2l]
    intro x hx
    refine Finset.mem_biUnion.mpr ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ J, ?_⟩, hx⟩
    rw [shiftRegion_compl, Finset.mem_compl]
    exact h

/-- Build `ExteriorBoxes l I` from a `[J] §8.1` partition `P : PartDraw .d2 L p l` and any
nonempty region `I` aligned with the cells of `P`. -/
def exteriorBoxesOfPartDraw {p l : ℕ} (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    (P : PartDraw .d2 L p l) {I : Region .d2 L} (hI_ne : I.Nonempty)
    (hI_cells : ∀ J : CellIndex .d2 p, partCell P J ⊆ I ∨ partCell P J ⊆ Iᶜ) :
    ExteriorBoxes l I where
  nonempty := hI_ne
  family := (partExtCells P I).image (partCell P)
  cover := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, partExtCells, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨J, hJ, rfl⟩, hxJ⟩
      exact hJ hxJ
    · intro hxI
      have hcov : x ∈ (Finset.univ : Finset (CellIndex .d2 p)).biUnion (partCell P) := by
        rw [biUnion_partCell hp h2l]; exact Finset.mem_univ x
      obtain ⟨J, _, hxJ⟩ := Finset.mem_biUnion.mp hcov
      rcases hI_cells J with hsub | hsub
      · exact absurd (hsub hxJ) (Finset.mem_compl.mp hxI)
      · exact ⟨partCell P J, ⟨J, hsub, rfl⟩, hxJ⟩
  disjoint := by
    intro D hD F hF hne
    obtain ⟨J₁, _, rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨J₂, _, rfl⟩ := Finset.mem_image.mp hF
    exact partCell_pairwiseDisjoint hp h2l P (Finset.mem_univ J₁) (Finset.mem_univ J₂)
      (fun he => hne (by rw [he]))
  boxes := by
    intro D hD
    obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hD
    exact ⟨⟨partCorner P J, fun i => cellLen L p l (P i).1 (J i)⟩,
      partCell_eq_torusBox_sites P J, fun i => cellLen_bounds hp (P i).1 (J i)⟩

/-- Canonical bijection `↥(partExtCells P I) ≃ ↥(exteriorBoxesOfPartDraw ...).family`. -/
def extCellEquiv {p l : ℕ} (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    (P : PartDraw .d2 L p l) {I : Region .d2 L} (hI_ne : I.Nonempty)
    (hI_cells : ∀ J : CellIndex .d2 p, partCell P J ⊆ I ∨ partCell P J ⊆ Iᶜ) :
    ↥(partExtCells P I) ≃ ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family :=
  Equiv.ofBijective
    (fun J => ⟨partCell P J.1, Finset.mem_image_of_mem _ J.2⟩)
    ⟨fun J₁ J₂ h => Subtype.ext (partCell_injective hp h2l P (congrArg Subtype.val h)),
     fun D => by
       obtain ⟨J, hJ, hDJ⟩ := Finset.mem_image.mp D.2
       exact ⟨⟨J, hJ⟩, Subtype.ext hDJ⟩⟩

lemma mem_partExtCells_iff_mem_compl {p l : ℕ} [NeZero p] (hp : CellParams L p l)
    (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l) {I : Region .d2 L}
    (hI_cells : ∀ J : CellIndex .d2 p, partCell P J ⊆ I ∨ partCell P J ⊆ Iᶜ)
    (x : Sites .d2 L) :
    partCellOf P x ∈ partExtCells P I ↔ x ∈ Iᶜ := by
  have hx := mem_partCell_partCellOf hp h2l P x
  simp only [partExtCells, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hsub; exact hsub hx
  · intro hxI
    rcases hI_cells (partCellOf P x) with hsub | hsub
    · exact absurd (hsub hx) (Finset.mem_compl.mp hxI)
    · exact hsub

lemma exteriorBoxesOfPartDraw_index {p l : ℕ} [NeZero p] (hp : CellParams L p l)
    (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l) {I : Region .d2 L} (hI_ne : I.Nonempty)
    (hI_cells : ∀ J : CellIndex .d2 p, partCell P J ⊆ I ∨ partCell P J ⊆ Iᶜ)
    (y : ↥Iᶜ) :
    (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index y =
      extCellEquiv hp h2l P hI_ne hI_cells
        ⟨partCellOf P y.1, (mem_partExtCells_iff_mem_compl hp h2l P hI_cells y.1).mpr y.2⟩ := by
  rw [ExteriorBoxes.index_eq]
  exact mem_partCell_partCellOf hp h2l P y.1

end ExteriorBoxesPartDraw

/-! ### Part 2: Embedding `cellVec` from `↥Iᶜ` to `Sites .d2 L` and matching measures -/

section MeasureAndCellVec

/-- Lifting a partial exterior label from `↥B.family → Label ↥Iᶜ` to
`Wall.ExtLabel (Sites .d2 L) (partExtCells P I)`. -/
def liftExtLabel {p l : ℕ} (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    (P : PartDraw .d2 L p l) {I : Region .d2 L} (hI_ne : I.Nonempty)
    (hI_cells : ∀ J : CellIndex .d2 p, partCell P J ⊆ I ∨ partCell P J ⊆ Iᶜ)
    (ω : ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family → Label ↥Iᶜ) :
    Wall.ExtLabel (Sites .d2 L) (partExtCells P I) :=
  fun J =>
    let p_lab := ω (extCellEquiv hp h2l P hI_ne hI_cells J)
    (p_lab.1, p_lab.2.map ⟨Subtype.val, Subtype.val_injective⟩)

lemma labelSpinor_eq_extCellSpinor {p l : ℕ} [NeZero p] (hp : CellParams L p l)
    (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l) {I : Region .d2 L} (hI_ne : I.Nonempty)
    (hI_cells : ∀ J : CellIndex .d2 p, partCell P J ⊆ I ∨ partCell P J ⊆ Iᶜ)
    (ω : ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family → Label ↥Iᶜ) :
    labelSpinor Iᶜ (exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).index ω =
      extCellSpinor P I (liftExtLabel hp h2l P hI_ne hI_cells ω) := by
  funext x
  unfold labelSpinor extCellSpinor
  by_cases hx : x ∈ Iᶜ
  · have hx' : partCellOf P x ∈ partExtCells P I :=
      (mem_partExtCells_iff_mem_compl hp h2l P hI_cells x).mpr hx
    simp only [dite_eq_left hx, dite_eq_left hx', exteriorBoxesOfPartDraw_index, liftExtLabel]
  · have hx' : partCellOf P x ∉ partExtCells P I :=
      fun h => hx ((mem_partExtCells_iff_mem_compl hp h2l P hI_cells x).mp h)
    simp only [dite_eq_right hx, dite_eq_right hx']

/-- Pulling back a spin configuration along `Subtype.val : ↥E → V`. -/
def liftCfg {V : Type*} {E : Finset V} (φ : Cfg ↥E → ℂ) : Cfg V → ℂ :=
  fun σ => φ (fun y => σ y.1)

private lemma siteOp_mulVec_apply {U : Type*} [Fintype U] [DecidableEq U]
    (a : U) (m : Matrix (Fin 2) (Fin 2) ℂ) (g : Cfg U → ℂ) (τ₀ : Cfg U) :
    (siteOp a m *ᵥ g) τ₀ = ∑ b : Fin 2, m (τ₀ a) b * g (Function.update τ₀ a b) := by
  simp only [Matrix.mulVec, dotProduct, siteOp, Matrix.of_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun τ => τ a) (fun b => Function.update τ₀ a b)
    (fun _ _ => Finset.mem_univ _)
    (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy => by simp [hy]⟩)
    (fun τ hτ => by
      funext y
      by_cases hy : y = a
      · subst hy; simp
      · simp [hy, (Finset.mem_filter.mp hτ).2 y hy])
    (fun b _ => by simp)
    (fun τ hτ => by
      have hagree := (Finset.mem_filter.mp hτ).2
      have hupd : Function.update τ₀ a (τ a) = τ := by
        funext y
        by_cases hy : y = a
        · subst hy; simp
        · simp [hy, hagree y hy]
      rw [hupd])

lemma siteOp_mulVec_liftCfg {V : Type*} [Fintype V] [DecidableEq V] {E : Finset V}
    (x : ↥E) (m : Matrix (Fin 2) (Fin 2) ℂ) (φ : Cfg ↥E → ℂ) (σ : Cfg V) :
    (siteOp x.1 m *ᵥ liftCfg (E := E) φ) σ =
      (siteOp x m *ᵥ φ) (fun y => σ y.1) := by
  rw [siteOp_mulVec_apply, siteOp_mulVec_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  simp only [liftCfg]
  congr 1
  funext y
  by_cases hy : y = x
  · subst hy; simp
  · have hy' : y.1 ≠ x.1 := fun h => hy (Subtype.ext h)
    simp [hy, hy']

lemma spinA_mulVec_liftCfg {V : Type*} [Fintype V] [DecidableEq V] {E : Finset V}
    (A : Finset ↥E) (a : Fin 3) (φ : Cfg ↥E → ℂ) :
    spinA (A.map ⟨Subtype.val, Subtype.val_injective⟩) a *ᵥ liftCfg (E := E) φ =
      liftCfg (E := E) (spinA A a *ᵥ φ) := by
  funext σ
  unfold spinA
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec]
  simp only [liftCfg, Finset.sum_apply, Finset.sum_map, Function.Embedding.coeFn_mk]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact siteOp_mulVec_liftCfg x ((1 / 2 : ℂ) • HubbardDoping.Spin.sigma a) φ σ

lemma totSq_mulVec_liftCfg {V : Type*} [Fintype V] [DecidableEq V] {E : Finset V}
    (A : Finset ↥E) (φ : Cfg ↥E → ℂ) :
    totSq (A.map ⟨Subtype.val, Subtype.val_injective⟩) *ᵥ liftCfg (E := E) φ =
      liftCfg (E := E) (totSq A *ᵥ φ) := by
  funext σ
  unfold totSq
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec]
  simp only [liftCfg, Finset.sum_apply, ← Matrix.mulVec_mulVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [spinA_mulVec_liftCfg, spinA_mulVec_liftCfg]; rfl

lemma spinProj_mulVec_liftCfg {V : Type*} [Fintype V] [DecidableEq V] {E : Finset V}
    (A : Finset ↥E) (k : ℕ) (φ : Cfg ↥E → ℂ) :
    spinProj (A.map ⟨Subtype.val, Subtype.val_injective⟩) k *ᵥ liftCfg (E := E) φ =
      liftCfg (E := E) (spinProj A k *ᵥ φ) := by
  let e : ↥E ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let A' := A.map e
  have hcard : A'.card = A.card := Finset.card_map e
  obtain ⟨hf1, _, _, hfsum⟩ := spinProj_facts A
  obtain ⟨hf1', _, _, hfsum'⟩ := spinProj_facts A'
  have hlam_inj : ∀ a b : ℕ, ((a : ℝ) / 2 * ((a : ℝ) / 2 + 1) : ℝ) =
      ((b : ℝ) / 2 * ((b : ℝ) / 2 + 1) : ℝ) → a = b := by
    intro a b h
    have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    have hdiff : ((a : ℝ) - (b : ℝ)) * ((a : ℝ) + (b : ℝ) + 2) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h0 | h0
    · exact_mod_cast sub_eq_zero.mp h0
    · linarith
  have heig : ∀ j : ℕ, ∀ ψ : Cfg ↥E → ℂ,
      totSq A *ᵥ ψ = ((((j : ℝ) / 2 * ((j : ℝ) / 2 + 1) : ℝ)) : ℂ) • ψ →
      spinProj A' k *ᵥ liftCfg (E := E) ψ = if j = k then liftCfg (E := E) ψ else 0 := by
    intro j ψ hψ
    have hψ' : totSq A' *ᵥ liftCfg (E := E) ψ =
        ((((j : ℝ) / 2 * ((j : ℝ) / 2 + 1) : ℝ)) : ℂ) • liftCfg (E := E) ψ := by
      rw [totSq_mulVec_liftCfg, hψ]; rfl
    have hkill : ∀ k' : ℕ, j ≠ k' → spinProj A' k' *ᵥ liftCfg (E := E) ψ = 0 := by
      intro k' hne
      have hcomm := HubbardDoping.Spin.spinProj_commute A' k' (totSq A') (Commute.refl _)
      have h1 : totSq A' *ᵥ (spinProj A' k' *ᵥ liftCfg (E := E) ψ) =
          ((((k' : ℝ) / 2 * ((k' : ℝ) / 2 + 1) : ℝ)) : ℂ) • (spinProj A' k' *ᵥ liftCfg (E := E) ψ) := by
        rw [Matrix.mulVec_mulVec, (hf1' k').2.2, Matrix.smul_mulVec]
      have h2 : totSq A' *ᵥ (spinProj A' k' *ᵥ liftCfg (E := E) ψ) =
          ((((j : ℝ) / 2 * ((j : ℝ) / 2 + 1) : ℝ)) : ℂ) • (spinProj A' k' *ᵥ liftCfg (E := E) ψ) := by
        rw [Matrix.mulVec_mulVec, ← hcomm.eq, ← Matrix.mulVec_mulVec, hψ', Matrix.mulVec_smul]
      have hsub : (((((k' : ℝ) / 2 * ((k' : ℝ) / 2 + 1) - (j : ℝ) / 2 * ((j : ℝ) / 2 + 1) : ℝ)) : ℂ)) •
          (spinProj A' k' *ᵥ liftCfg (E := E) ψ) = 0 := by
        rw [Complex.ofReal_sub, sub_smul, ← h1, ← h2, sub_self]
      have hne_c : ((((k' : ℝ) / 2 * ((k' : ℝ) / 2 + 1) - (j : ℝ) / 2 * ((j : ℝ) / 2 + 1) : ℝ)) : ℂ) ≠ 0 := by
        intro hc
        have hr : (k' : ℝ) / 2 * ((k' : ℝ) / 2 + 1) - (j : ℝ) / 2 * ((j : ℝ) / 2 + 1) = 0 := by
          exact_mod_cast hc
        exact hne (hlam_inj j k' (sub_eq_zero.mp hr).symm)
      exact (smul_eq_zero.mp hsub).resolve_left hne_c
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl]
      have hsum_act := congrArg (fun M => M *ᵥ liftCfg (E := E) ψ) hfsum'
      rw [Matrix.one_mulVec, Matrix.sum_mulVec] at hsum_act
      by_cases hmem : ∃ ν ∈ Finset.range (A'.card / 2 + 1), A'.card - 2 * ν = j
      · obtain ⟨ν₀, hν₀, hν₀_eq⟩ := hmem
        have hsum_eq : (∑ ν ∈ Finset.range (A'.card / 2 + 1),
            spinProj A' (A'.card - 2 * ν) *ᵥ liftCfg (E := E) ψ) =
            spinProj A' (A'.card - 2 * ν₀) *ᵥ liftCfg (E := E) ψ := by
          refine Finset.sum_eq_single ν₀ (fun ν hν hne => ?_) (fun hnot => (hnot hν₀).elim)
          refine hkill (A'.card - 2 * ν) (fun heq => hne ?_)
          have h1 : A'.card - 2 * ν = A'.card - 2 * ν₀ := by rw [← heq, hν₀_eq]
          have h2 : ν₀ < A'.card / 2 + 1 := Finset.mem_range.mp hν₀
          have h3 : ν < A'.card / 2 + 1 := Finset.mem_range.mp hν
          omega
        rw [hν₀_eq] at hsum_eq
        exact hsum_eq.symm.trans hsum_act
      · push Not at hmem
        have hzero : liftCfg (E := E) ψ = 0 := by
          rw [← hsum_act]
          exact Finset.sum_eq_zero fun ν hν => hkill _ (Ne.symm (hmem ν hν))
        rw [hzero, Matrix.mulVec_zero]
    · rw [ite_eq_right hjk]
      exact hkill k hjk
  -- Decompose `φ = ∑ ν, spinProj A (A.card - 2 * ν) *ᵥ φ` and apply `heig`:
  have hφ_eq : φ = ∑ ν ∈ Finset.range (A.card / 2 + 1), spinProj A (A.card - 2 * ν) *ᵥ φ := by
    have := congrArg (fun M => M *ᵥ φ) hfsum
    simpa [Matrix.sum_mulVec] using this.symm
  have hlift_sum : ∀ (S : Finset ℕ) (g : ℕ → Cfg ↥E → ℂ),
      liftCfg (E := E) (∑ ν ∈ S, g ν) = ∑ ν ∈ S, liftCfg (E := E) (g ν) := fun S g => by
    funext σ; simp [liftCfg]
  conv_lhs => rw [hφ_eq, hlift_sum, Matrix.mulVec_sum]
  have hterm : ∀ ν ∈ Finset.range (A.card / 2 + 1),
      spinProj A' k *ᵥ liftCfg (E := E) (spinProj A (A.card - 2 * ν) *ᵥ φ) =
      if A.card - 2 * ν = k then liftCfg (E := E) (spinProj A (A.card - 2 * ν) *ᵥ φ) else 0 :=
    fun ν _ => heig (A.card - 2 * ν) (spinProj A (A.card - 2 * ν) *ᵥ φ) (by
      rw [Matrix.mulVec_mulVec, (hf1 _).2.2, Matrix.smul_mulVec])
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : ∃ ν ∈ Finset.range (A.card / 2 + 1), A.card - 2 * ν = k
  · obtain ⟨ν₀, hν₀, hν₀_eq⟩ := hmem
    rw [Finset.sum_eq_single ν₀]
    · rw [ite_eq_left hν₀_eq, hν₀_eq]
    · intro ν hν hne
      have hne_k : A.card - 2 * ν ≠ k := by
        have h2 : ν₀ < A.card / 2 + 1 := Finset.mem_range.mp hν₀
        have h3 : ν < A.card / 2 + 1 := Finset.mem_range.mp hν
        omega
      rw [ite_eq_right hne_k]
    · intro hnot; exact (hnot hν₀).elim
  · push Not at hmem
    rw [Finset.sum_eq_zero fun ν hν => ite_eq_right (hmem ν hν)]
    have hsp0 : spinProj A k = 0 := by
      by_contra hne
      obtain ⟨hkle, hpar⟩ := (spinProj_facts A).2.2.1 k hne
      let ν₀ := (A.card - k) / 2
      have hν₀ : ν₀ ∈ Finset.range (A.card / 2 + 1) := Finset.mem_range.mpr (by omega)
      exact hmem ν₀ hν₀ (by omega)
    rw [hsp0, Matrix.zero_mulVec]
    rfl

lemma cellVec_map_subtype {V : Type*} [Fintype V] [DecidableEq V] {E : Finset V}
    (A : Finset ↥E) (p : Label ↥E) (σ : Cfg V) :
    cellVec (A.map ⟨Subtype.val, Subtype.val_injective⟩)
      (p.1, p.2.map ⟨Subtype.val, Subtype.val_injective⟩) σ =
      cellVec A p (fun y => σ y.1) := by
  let e : ↥E ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : p.2.map e ⊆ A.map e ↔ p.2 ⊆ A := by
    constructor
    · intro h y hy
      have := h (Finset.mem_map_of_mem e hy)
      rwa [Finset.mem_map'] at this
    · exact Finset.map_subset_map.mpr
  have hprod : prodVec (A.map e) (dirVec p.1) (p.2.map e) =
      liftCfg (E := E) (prodVec A (dirVec p.1) p.2) := by
    funext τ
    simp only [prodVec, Finset.prod_map, liftCfg, flipVec]
    refine Finset.prod_congr rfl fun y _ => ?_
    have hm : e y ∈ p.2.map e ↔ y ∈ p.2 := Finset.mem_map' e
    simp only [hm]; rfl
  change cellVec (A.map e) (p.1, p.2.map e) σ = cellVec A p (fun y => σ y.1)
  unfold cellVec
  simp only [Finset.card_map, hsub]
  split_ifs with h
  · simp only [Pi.smul_apply, hprod]
    dsimp only [e]
    rw [spinProj_mulVec_liftCfg]; rfl
  · rfl

lemma isFiniteMeasure_count_of_fintype (α : Type*) [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] : IsFiniteMeasure (Measure.count : Measure α) := by
  constructor
  rw [Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.natCast_lt_top _

lemma isProbabilityMeasure_dirMeasure : IsProbabilityMeasure dirMeasure := by
  unfold dirMeasure
  constructor
  have hne : volume (Metric.ball (0 : HubbardDoping.Spin.Dir) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
  have hlt : volume (Metric.ball (0 : HubbardDoping.Spin.Dir) 1) ≠ ⊤ :=
    ((ProperSpace.isCompact_closedBall (0 : HubbardDoping.Spin.Dir) 1).measure_lt_top.trans_le'
      (measure_mono Metric.ball_subset_closedBall)).ne
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel hne hlt]

/-- Exact decomposition of `allMeasure V ι` as `Measure.pi dirMeasure` times counting measure
on `ι → Finset V`, turning integrals over `allMeasure V ι` into finite sums of `dirMeasure`
integrals. -/
lemma allMeasure_eq_map_prod (V ι : Type) [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] :
    allMeasure V ι =
      ((Measure.pi fun _ : ι => dirMeasure).prod
        (Measure.count : Measure (ι → Finset V))).map (fun p i => (p.1 i, p.2 i)) := by
  have : IsProbabilityMeasure dirMeasure := isProbabilityMeasure_dirMeasure
  have : IsFiniteMeasure (Measure.count : Measure (Finset V)) :=
    isFiniteMeasure_count_of_fintype (Finset V)
  have : IsFiniteMeasure (Measure.count : Measure (ι → Finset V)) :=
    isFiniteMeasure_count_of_fintype (ι → Finset V)
  have : IsFiniteMeasure (labelMeasure V) := by unfold labelMeasure; infer_instance
  let e : (ι → HubbardDoping.Spin.Dir) × (ι → Finset V) ≃ᵐ (ι → Label V) :=
    (MeasurableEquiv.arrowProdEquivProdArrow HubbardDoping.Spin.Dir (Finset V) ι).symm
  change Measure.pi (fun _ : ι => labelMeasure V) =
    ((Measure.pi fun _ : ι => dirMeasure).prod (Measure.count : Measure (ι → Finset V))).map e
  refine (Measure.pi_eq (μ := fun _ : ι => labelMeasure V) fun s hs => ?_).symm.symm
  rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
  -- Decompose `e ⁻¹' Set.univ.pi s` by fiber over `B : ι → Finset V`:
  have hpre : e ⁻¹' Set.univ.pi s =
      ⋃ B : ι → Finset V, (Set.univ.pi fun i => {d | (d, B i) ∈ s i}) ×ˢ {B} := by
    ext ⟨d, B⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_iUnion, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, e]
    constructor
    · intro h
      exact ⟨B, fun i => h i, rfl⟩
    · rintro ⟨B', h, rfl⟩ i
      exact h i
  rw [hpre, measure_iUnion]
  · simp_rw [Measure.prod_prod, Measure.pi_pi, Measure.count_singleton, mul_one]
    rw [tsum_fintype, ← Fintype.prod_sum (fun i b => dirMeasure {d | (d, b) ∈ s i})]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hsi : s i = ⋃ b : Finset V, {d | (d, b) ∈ s i} ×ˢ {b} := by
      ext ⟨d, b⟩; simp
    conv_rhs => rw [labelMeasure, hsi]
    rw [measure_iUnion]
    · simp_rw [Measure.prod_prod, Measure.count_singleton, mul_one, tsum_fintype]
    · intro b₁ b₂ hne
      exact Set.disjoint_left.mpr fun ⟨_, b⟩ h1 h2 =>
        hne ((Set.mem_singleton_iff.mp h1.2).symm.trans (Set.mem_singleton_iff.mp h2.2))
    · intro b
      exact ((hs i).preimage (measurable_id.prodMk measurable_const)).prod (measurableSet_singleton b)
  · intro B₁ B₂ hne
    exact Set.disjoint_left.mpr fun ⟨_, B⟩ h1 h2 =>
      hne ((Set.mem_singleton_iff.mp h1.2).symm.trans (Set.mem_singleton_iff.mp h2.2))
  · intro B
    exact (MeasurableSet.univ_pi fun i =>
      (hs i).preimage (measurable_id.prodMk measurable_const)).prod (measurableSet_singleton B)

lemma integral_allMeasure_eq_sum {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {F : (ι → Label V) → ℝ} (hF : Integrable F (allMeasure V ι)) :
    ∫ ω, F ω ∂allMeasure V ι =
      ∑ B : ι → Finset V,
        ∫ d, F (fun i => (d i, B i)) ∂(Measure.pi fun _ : ι => dirMeasure) := by
  have : IsFiniteMeasure (Measure.count : Measure (ι → Finset V)) :=
    isFiniteMeasure_count_of_fintype (ι → Finset V)
  have : IsProbabilityMeasure dirMeasure := isProbabilityMeasure_dirMeasure
  let e : (ι → HubbardDoping.Spin.Dir) × (ι → Finset V) ≃ᵐ (ι → Label V) :=
    (MeasurableEquiv.arrowProdEquivProdArrow HubbardDoping.Spin.Dir (Finset V) ι).symm
  have hmeas : allMeasure V ι =
      ((Measure.pi fun _ : ι => dirMeasure).prod (Measure.count : Measure (ι → Finset V))).map e :=
    allMeasure_eq_map_prod V ι
  have hF_e : Integrable (fun p => F (e p))
      ((Measure.pi fun _ : ι => dirMeasure).prod (Measure.count : Measure (ι → Finset V))) := by
    rw [hmeas] at hF
    exact hF.comp_measurable e.measurable
  rw [hmeas, integral_map e.measurable.aemeasurable (by rw [← hmeas]; exact hF.aestronglyMeasurable),
    integral_prod_symm _ hF_e, integral_count]
  rfl

lemma integrable_allMeasure_of_slices {V ι : Type} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {F : (ι → Label V) → ℝ}
    (hslice : ∀ S : ι → Finset V,
      Integrable (fun d => F (fun i => (d i, S i))) (Measure.pi fun _ : ι => dirMeasure)) :
    Integrable F (allMeasure V ι) := by
  have : IsFiniteMeasure (Measure.count : Measure (ι → Finset V)) :=
    isFiniteMeasure_count_of_fintype (ι → Finset V)
  have : IsProbabilityMeasure dirMeasure := isProbabilityMeasure_dirMeasure
  let e : (ι → HubbardDoping.Spin.Dir) × (ι → Finset V) ≃ᵐ (ι → Label V) :=
    (MeasurableEquiv.arrowProdEquivProdArrow HubbardDoping.Spin.Dir (Finset V) ι).symm
  have hmeas : allMeasure V ι =
      ((Measure.pi fun _ : ι => dirMeasure).prod (Measure.count : Measure (ι → Finset V))).map e :=
    allMeasure_eq_map_prod V ι
  have hswap_int : Integrable (fun p : (ι → Finset V) × (ι → HubbardDoping.Spin.Dir) =>
      F (fun i => (p.2 i, p.1 i)))
      ((Measure.count : Measure (ι → Finset V)).prod (Measure.pi fun _ : ι => dirMeasure)) :=
    integrable_read_prod hslice
  have hprod_int : Integrable (fun p => F (e p))
      ((Measure.pi fun _ : ι => dirMeasure).prod (Measure.count : Measure (ι → Finset V))) := by
    have hsw : MeasurePreserving Prod.swap
        ((Measure.pi fun _ : ι => dirMeasure).prod (Measure.count : Measure (ι → Finset V)))
        ((Measure.count : Measure (ι → Finset V)).prod (Measure.pi fun _ : ι => dirMeasure)) :=
      Measure.measurePreserving_swap
    exact (hsw.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hswap_int
  rw [hmeas]
  exact (e.measurableEmbedding.integrable_map_iff).mpr hprod_int

/-- Exact transfer of integrals between `JointState.partialLabelMeasure I ↥B.family` and
`Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)` for any integrable integrand
vanishing when a flipped set leaves `Iᶜ`. -/
theorem integral_partialLabelMeasure_eq_extLabelMeasure {p l : ℕ}
    (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l)
    {I : Region .d2 L} (hI_ne : I.Nonempty)
    (hI_cells : ∀ J : CellIndex .d2 p, partCell P J ⊆ I ∨ partCell P J ⊆ Iᶜ)
    {G : Wall.ExtLabel (Sites .d2 L) (partExtCells P I) → ℝ}
    (hG_int : Integrable G (Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I)))
    (hG_zero : ∀ ω, (∃ j : ↥(partExtCells P I), ¬ (ω j).2 ⊆ Iᶜ) → G ω = 0) :
    Integrable (fun ω => G (liftExtLabel hp h2l P hI_ne hI_cells ω))
      (JointState.partialLabelMeasure I ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family) ∧
    (∫ ω, G (liftExtLabel hp h2l P hI_ne hI_cells ω)
        ∂JointState.partialLabelMeasure I ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family) =
      ∫ ω', G ω' ∂Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I) := by
  let B := exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells
  let e := extCellEquiv hp h2l P hI_ne hI_cells
  let emb : ↥Iᶜ ↪ Sites .d2 L := ⟨Subtype.val, Subtype.val_injective⟩
  have : IsProbabilityMeasure dirMeasure := isProbabilityMeasure_dirMeasure
  have : IsFiniteMeasure (Measure.count : Measure (↥B.family → Finset ↥Iᶜ)) :=
    isFiniteMeasure_count_of_fintype _
  have : IsFiniteMeasure (Measure.count : Measure (↥(partExtCells P I) → Finset (Sites .d2 L))) :=
    isFiniteMeasure_count_of_fintype _
  -- Extract per-`S` integrability from `hG_int`:
  let eExt : (↥(partExtCells P I) → HubbardDoping.Spin.Dir) ×
      (↥(partExtCells P I) → Finset (Sites .d2 L)) ≃ᵐ
      Wall.ExtLabel (Sites .d2 L) (partExtCells P I) :=
    (MeasurableEquiv.arrowProdEquivProdArrow _ _ _).symm
  have hG_prod : Integrable (fun p => G (eExt p))
      ((Measure.pi fun _ : ↥(partExtCells P I) => dirMeasure).prod Measure.count) := by
    have hmeq : Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I) =
        ((Measure.pi fun _ : ↥(partExtCells P I) => dirMeasure).prod Measure.count).map eExt :=
      allMeasure_eq_map_prod _ _
    rw [hmeq] at hG_int
    exact hG_int.comp_measurable eExt.measurable
  have hG_slice : ∀ S : ↥(partExtCells P I) → Finset (Sites .d2 L),
      Integrable (fun d => G (fun j => (d j, S j)))
        (Measure.pi fun _ : ↥(partExtCells P I) => dirMeasure) := by
    intro S
    have hS : ∀ᵐ S' ∂(Measure.count : Measure (↥(partExtCells P I) → Finset (Sites .d2 L))),
        Integrable (fun d => G (fun j => (d j, S' j)))
          (Measure.pi fun _ : ↥(partExtCells P I) => dirMeasure) :=
      hG_prod.swap.prod_right_ae
    by_contra hnot
    have h0 : (Measure.count : Measure (↥(partExtCells P I) → Finset (Sites .d2 L)))
        {S' | ¬ Integrable (fun d => G (fun j => (d j, S' j)))
          (Measure.pi fun _ : ↥(partExtCells P I) => dirMeasure)} = 0 := ae_iff.mp hS
    have h1 : (1 : ENNReal) ≤ Measure.count
        {S' : ↥(partExtCells P I) → Finset (Sites .d2 L) |
          ¬ Integrable (fun d => G (fun j => (d j, S' j)))
            (Measure.pi fun _ : ↥(partExtCells P I) => dirMeasure)} := by
      rw [← Measure.count_singleton S]
      exact measure_mono (Set.singleton_subset_iff.mpr hnot)
    rw [h0] at h1
    exact not_lt_of_ge h1 zero_lt_one
  -- Measure-preserving reindexing `d ↦ d ∘ e`:
  let piE : (↥B.family → HubbardDoping.Spin.Dir) ≃ᵐ
      (↥(partExtCells P I) → HubbardDoping.Spin.Dir) :=
    MeasurableEquiv.piCongrLeft (fun _ : ↥(partExtCells P I) => HubbardDoping.Spin.Dir) e.symm
  have mp : MeasurePreserving piE
      (Measure.pi fun _ : ↥B.family => dirMeasure)
      (Measure.pi fun _ : ↥(partExtCells P I) => dirMeasure) :=
    measurePreserving_piCongrLeft (fun _ : ↥(partExtCells P I) => dirMeasure) e.symm
  have hmp_apply : ∀ (d : ↥B.family → HubbardDoping.Spin.Dir) (j : ↥(partExtCells P I)),
      piE d j = d (e j) := by
    intro d j
    simp [piE, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  -- Integrability of `G ∘ liftExtLabel` under `JointState.partialLabelMeasure I ↥B.family`:
  have hInt_lift : Integrable (fun ω => G (liftExtLabel hp h2l P hI_ne hI_cells ω))
      (JointState.partialLabelMeasure I ↥B.family) := by
    refine integrable_allMeasure_of_slices fun S => ?_
    let S' : ↥(partExtCells P I) → Finset (Sites .d2 L) := fun j => (S (e j)).map emb
    have hc : Integrable (fun d : ↥B.family → HubbardDoping.Spin.Dir =>
        G (fun j => (piE d j, S' j))) (Measure.pi fun _ : ↥B.family => dirMeasure) :=
      (mp.integrable_comp_emb piE.measurableEmbedding).mpr (hG_slice S')
    refine hc.congr (ae_of_all _ fun (d : ↥B.family → HubbardDoping.Spin.Dir) => ?_)
    dsimp only
    congr 1; funext j; simp [liftExtLabel, hmp_apply, S', e, emb]
  refine ⟨hInt_lift, ?_⟩
  rw [JointState.partialLabelMeasure, integral_allMeasure_eq_sum hInt_lift,
    Wall.extLabelMeasure, integral_allMeasure_eq_sum hG_int]
  -- Match the finite sums by dropping `S'` with `∃ j, ¬ S' j ⊆ Iᶜ`:
  let Good : Finset (↥(partExtCells P I) → Finset (Sites .d2 L)) :=
    Finset.univ.filter fun S' => ∀ j, S' j ⊆ Iᶜ
  have hdrop : (∑ S' : ↥(partExtCells P I) → Finset (Sites .d2 L),
        ∫ d, G (fun j => (d j, S' j)) ∂(Measure.pi fun _ : ↥(partExtCells P I) => dirMeasure)) =
      ∑ S' ∈ Good,
        ∫ d, G (fun j => (d j, S' j)) ∂(Measure.pi fun _ : ↥(partExtCells P I) => dirMeasure) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun S' _ hnot => ?_
    have hex : ∃ j, ¬ S' j ⊆ Iᶜ := by
      simpa [Good] using hnot
    have h0 : (fun d : ↥(partExtCells P I) → HubbardDoping.Spin.Dir => G (fun j => (d j, S' j))) = 0 := by
      funext d; exact hG_zero _ hex
    rw [h0]
    exact integral_zero _ _
  rw [hdrop]
  refine Finset.sum_nbij'
    (fun S j => (S (e j)).map emb)
    (fun S' b => (S' (e.symm b)).subtype (· ∈ Iᶜ))
    (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j x hx => by
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact y.2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun S _ => by
      funext b
      ext y
      simp [emb, e])
    (fun S' hS' => by
      have hsub := (Finset.mem_filter.mp hS').2
      funext j
      ext x
      simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk,
        Subtype.exists, e.symm_apply_apply, emb]
      exact ⟨fun ⟨a, ha, hmem, hax⟩ => hax ▸ hmem, fun hx => ⟨x, hsub j hx, hx, rfl⟩⟩)
    (fun S _ => ?_)
  -- Reindex the `dirMeasure` product integral along `mp`:
  have hrew : (fun d : ↥B.family → HubbardDoping.Spin.Dir =>
        G (liftExtLabel hp h2l P hI_ne hI_cells (fun b => (d b, S b)))) =
      fun d => (fun d' => G (fun j => (d' j, (S (e j)).map emb))) (piE d) := by
    funext d
    congr 1; funext j
    simp [liftExtLabel, hmp_apply, e, emb]
  rw [hrew]
  exact mp.integral_comp piE.measurableEmbedding (fun d' => G (fun j => (d' j, (S (e j)).map emb)))

end MeasureAndCellVec

end SquareTJ.WideStrip2D
