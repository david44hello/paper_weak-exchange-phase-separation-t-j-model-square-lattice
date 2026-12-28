-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideStripLift2D
import Mathlib

/-!
# Exterior Fock amplitudes as one-hole amplitudes (`SquareTJ.WideStripAmp2D`)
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

local instance instDecidableEqSitesWideStripAmp2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L]

/-! ### Part 4: Exact identification of `partialLabelFock` / `annihilate` with `partExtHoleAmp` -/

section AmplitudeIdentification

/-- Full torus hole set obtained from interior configuration `ζ : TJConf ↥I` and exterior
hole set `Y : Finset ↥Iᶜ`. -/
def joinHoles (I : Region .d2 L) (ζ : TJConf ↥I) (Y : Finset ↥Iᶜ) : Finset (Sites .d2 L) :=
  Tensor.joinS (regionEquiv I) (holes ζ) Y

/-- Full torus spin configuration equal to `(ζ x).getD 0` on `I` and dummy `0` on `Iᶜ`. -/
def intCfg (I : Region .d2 L) (ζ : TJConf ↥I) : Cfg (Sites .d2 L) :=
  fun x => if hx : x ∈ I then (ζ ⟨x, hx⟩).getD 0 else 0

lemma joinHoles_eq_holes_joinT (I : Region .d2 L) (ζ : TJConf ↥I)
    (Y : Finset ↥Iᶜ) (σ₂ : Cfg ↥Iᶜ) :
    holes (Tensor.joinT (regionEquiv I) ζ (mkConf Y σ₂)) = joinHoles I ζ Y := by
  rw [joinHoles, Tensor.holes_joinT, holes_mkConf]

lemma mem_joinS_regionEquiv (I : Region .d2 L) (S : Finset ↥I) (T : Finset ↥Iᶜ)
    (x : Sites .d2 L) :
    x ∈ Tensor.joinS (regionEquiv I) S T ↔ (∃ a ∈ S, a.1 = x) ∨ (∃ b ∈ T, b.1 = x) := by
  simp only [Tensor.joinS, Finset.mem_map, Finset.mem_disjSum, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨s, (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩), rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨b, hb, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact ⟨Sum.inl a, Or.inl ⟨a, ha, rfl⟩, rfl⟩
    · exact ⟨Sum.inr b, Or.inr ⟨b, hb, rfl⟩, rfl⟩

lemma joinHoles_insert_right (I : Region .d2 L) (ζ : TJConf ↥I)
    (y : ↥Iᶜ) (Y : Finset ↥Iᶜ) :
    joinHoles I ζ (insert y Y) = insert y.1 (joinHoles I ζ Y) := by
  ext x
  simp only [joinHoles, mem_joinS_regionEquiv, Finset.mem_insert]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨b, rfl | hb, rfl⟩)
    · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨b, hb, rfl⟩)
  · rintro (rfl | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Or.inr ⟨y, Or.inl rfl, rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨b, Or.inr hb, rfl⟩

lemma mem_joinHoles_right_iff (I : Region .d2 L) (ζ : TJConf ↥I)
    (y : ↥Iᶜ) (Y : Finset ↥Iᶜ) :
    y.1 ∈ joinHoles I ζ Y ↔ y ∈ Y := by
  simp only [joinHoles, mem_joinS_regionEquiv]
  constructor
  · rintro (⟨a, _, ha⟩ | ⟨b, hb, hb'⟩)
    · exact absurd (ha ▸ a.2) (Finset.mem_compl.mp y.2)
    · exact (Subtype.ext hb') ▸ hb
  · intro hy; exact Or.inr ⟨y, hy, rfl⟩

lemma mem_joinHoles_left_iff (I : Region .d2 L) (ζ : TJConf ↥I)
    (x : ↥I) (Y : Finset ↥Iᶜ) :
    x.1 ∈ joinHoles I ζ Y ↔ x ∈ holes ζ := by
  simp only [joinHoles, mem_joinS_regionEquiv]
  constructor
  · rintro (⟨a, ha, ha'⟩ | ⟨b, _, hb⟩)
    · exact (Subtype.ext ha') ▸ ha
    · exact absurd (hb ▸ x.2) (Finset.mem_compl.mp b.2)
  · intro hx; exact Or.inl ⟨x, hx, rfl⟩

/-- Exact gauge-covariant identity between `partialLabelFock` on `realWaveLift f` and
`Wall.partAmpl` on `holeVec (waveToComplex f)`. -/
theorem partialLabelFock_eq_partAmpl {p l : ℕ} [NeZero p]
    (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l)
    {I : Region .d2 L} (hI_ne : I.Nonempty)
    (hI_cells : ∀ J : CellIndex .d2 p, partCell P J ⊆ I ∨ partCell P J ⊆ Iᶜ)
    (ω : ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family → Label ↥Iᶜ)
    (f : Wave .d2 L) (ζ : TJConf ↥I) (Y : Finset ↥Iᶜ) :
    let B := exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells
    let X := joinHoles I ζ Y
    partialLabelFock I B.index ω (realWaveLift f) () ζ Y =
      (pairGauge (stdSign (Sites .d2 L)) (regionGlueSign I) X : ℂ) *
        Wall.partAmpl (partCellOf P) (partExtCells P I) X
          (liftExtLabel hp h2l P hI_ne hI_cells ω)
          (holeVec (waveToComplex f) X) (intCfg I ζ) := by
  intro B X
  let e := extCellEquiv hp h2l P hI_ne hI_cells
  let emb : ↥Iᶜ ↪ Sites .d2 L := ⟨Subtype.val, Subtype.val_injective⟩
  let ω' := liftExtLabel hp h2l P hI_ne hI_cells ω
  have hextReg : Wall.extRegion (partCellOf P) (partExtCells P I) = Iᶜ := by
    ext x; simp [Wall.extRegion, mem_partExtCells_iff_mem_compl hp h2l P hI_cells]
  have hcellSites : ∀ j : ↥(partExtCells P I),
      HubbardDoping.Body.cellSites (partCellOf P) X j.1 =
        (HubbardDoping.Body.cellSites B.index Y (e j)).map emb := by
    intro j
    ext x
    simp only [HubbardDoping.Body.cellSites, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, emb]
    constructor
    · rintro ⟨hcell, hxX⟩
      have hxI : x ∈ Iᶜ := by
        rw [← mem_partExtCells_iff_mem_compl hp h2l P hI_cells, hcell]; exact j.2
      refine ⟨x, hxI, ⟨?_, ?_⟩, rfl⟩
      · rw [exteriorBoxesOfPartDraw_index]
        congr 1; exact Subtype.ext hcell
      · exact fun h => hxX ((mem_joinHoles_right_iff I ζ ⟨x, hxI⟩ Y).mpr h)
    · rintro ⟨y, hyI, ⟨hidx, hyY⟩, rfl⟩
      rw [exteriorBoxesOfPartDraw_index] at hidx
      have hj : partCellOf P y = j.1 := congrArg Subtype.val (e.injective hidx)
      exact ⟨hj, fun h => hyY ((mem_joinHoles_right_iff I ζ ⟨y, hyI⟩ Y).mp h)⟩
  -- Unfold both sides and match sums over `σ₂ : Cfg ↥Iᶜ` and `σ : Cfg (Sites .d2 L)`:
  change ampl B.index Y ω (holeVec (partialSliceWave I (realWaveLift f) () ζ) Y) =
    (pairGauge (stdSign (Sites .d2 L)) (regionGlueSign I) X : ℂ) *
      Wall.partialInner (Wall.extSpinSites (partCellOf P) (partExtCells P I) X)
        (Wall.extProdVec (partCellOf P) (partExtCells P I) X ω')
        (holeVec (waveToComplex f) X) (intCfg I ζ)
  have hτ0 : ∀ y ∈ Wall.extSpinSites (partCellOf P) (partExtCells P I) X, intCfg I ζ y = 0 := by
    intro y hy
    have hyc : y ∈ Iᶜ := by rw [← hextReg]; exact (Finset.mem_sdiff.mp hy).1
    simp [intCfg, Finset.mem_compl.mp hyc]
  rw [Wall.partialInner, ite_eq_left hτ0, ampl, Finset.mul_sum]
  -- Drop `σ₂` with `∃ y ∈ Y, σ₂ y ≠ 0` on LHS, and `σ` not matching on `extSpinSitesᶜ` on RHS:
  let S₂ : Finset (Cfg ↥Iᶜ) := Finset.univ.filter fun σ₂ => ∀ y ∈ Y, σ₂ y = 0
  let S : Finset (Cfg (Sites .d2 L)) := Finset.univ.filter fun σ =>
    (∀ y, y ∉ Wall.extSpinSites (partCellOf P) (partExtCells P I) X → σ y = intCfg I ζ y) ∧
    (∀ y ∈ X, σ y = 0)
  have hlhs : (∑ σ₂ : Cfg ↥Iᶜ, conj (∏ j, cellVec (HubbardDoping.Body.cellSites B.index Y j) (ω j) σ₂) *
      holeVec (partialSliceWave I (realWaveLift f) () ζ) Y σ₂) =
      ∑ σ₂ ∈ S₂, conj (∏ j, cellVec (HubbardDoping.Body.cellSites B.index Y j) (ω j) σ₂) *
        ((pairGauge (stdSign (Sites .d2 L)) (regionGlueSign I) X : ℂ) *
          (f (Tensor.joinT (regionEquiv I) ζ (mkConf Y σ₂)) : ℂ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ₂ _ => ?_
    by_cases hd : ∀ y ∈ Y, σ₂ y = 0
    · rw [ite_eq_left hd, holeVec_eq, ite_eq_left hd, partialSliceWave, realWaveLift]
      congr 1
      change (regionGauge I (Tensor.joinT (regionEquiv I) ζ (mkConf Y σ₂)) : ℂ) * _ = _
      rw [regionGauge, joinHoles_eq_holes_joinT]
    · rw [ite_eq_right hd, holeVec_eq, ite_eq_right hd, mul_zero]
  have hrhs : (∑ σ : Cfg (Sites .d2 L), (pairGauge (stdSign (Sites .d2 L)) (regionGlueSign I) X : ℂ) *
      (if ∀ y, y ∉ Wall.extSpinSites (partCellOf P) (partExtCells P I) X → σ y = intCfg I ζ y then
        conj (Wall.extProdVec (partCellOf P) (partExtCells P I) X ω' σ) *
          holeVec (waveToComplex f) X σ
      else 0)) =
      ∑ σ ∈ S, (pairGauge (stdSign (Sites .d2 L)) (regionGlueSign I) X : ℂ) *
        (conj (Wall.extProdVec (partCellOf P) (partExtCells P I) X ω' σ) *
          (f (mkConf X σ) : ℂ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h1 : ∀ y, y ∉ Wall.extSpinSites (partCellOf P) (partExtCells P I) X → σ y = intCfg I ζ y
    · by_cases h2 : ∀ y ∈ X, σ y = 0
      · simp only [ite_eq_left h1, ite_eq_left (And.intro h1 h2), holeVec_eq, ite_eq_left h2, waveToComplex]
      · have hnot : ¬ ((∀ y, y ∉ Wall.extSpinSites (partCellOf P) (partExtCells P I) X → σ y = intCfg I ζ y) ∧
            ∀ y ∈ X, σ y = 0) := fun h => h2 h.2
        simp only [ite_eq_left h1, ite_eq_right hnot, holeVec_eq, ite_eq_right h2, mul_zero]
    · have hnot : ¬ ((∀ y, y ∉ Wall.extSpinSites (partCellOf P) (partExtCells P I) X → σ y = intCfg I ζ y) ∧
          ∀ y ∈ X, σ y = 0) := fun h => h1 h.1
      simp only [ite_eq_right h1, ite_eq_right hnot, mul_zero]
  rw [hlhs, hrhs]
  refine Finset.sum_nbij'
    (fun σ₂ x => if hx : x ∈ I then (ζ ⟨x, hx⟩).getD 0 else σ₂ ⟨x, Finset.mem_compl.mpr hx⟩)
    (fun σ y => σ y.1)
    (fun σ₂ hσ₂ => by
      have hd := (Finset.mem_filter.mp hσ₂).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy => ?_, fun y hy => ?_⟩
      · by_cases hyI : y ∈ I
        · simp [intCfg, hyI]
        · have hyX : y ∈ X := by
            by_contra hnot
            exact hy (Finset.mem_sdiff.mpr ⟨by rw [hextReg]; exact Finset.mem_compl.mpr hyI, hnot⟩)
          have hyY : ⟨y, Finset.mem_compl.mpr hyI⟩ ∈ Y := (mem_joinHoles_right_iff I ζ _ Y).mp hyX
          simp [intCfg, hyI, hd _ hyY]
      · by_cases hyI : y ∈ I
        · have hyh : ⟨y, hyI⟩ ∈ holes ζ := (mem_joinHoles_left_iff I ζ ⟨y, hyI⟩ Y).mp hy
          have hnone : ζ ⟨y, hyI⟩ = none := (Finset.mem_filter.mp hyh).2
          simp [hyI, hnone]
        · have hyY : ⟨y, Finset.mem_compl.mpr hyI⟩ ∈ Y := (mem_joinHoles_right_iff I ζ _ Y).mp hy
          simp [hyI, hd _ hyY])
    (fun σ hσ => by
      have h2 := (Finset.mem_filter.mp hσ).2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy =>
        h2 y.1 ((mem_joinHoles_right_iff I ζ y Y).mpr hy)⟩)
    (fun σ₂ _ => by
      funext y
      simp [Finset.mem_compl.mp y.2])
    (fun σ hσ => by
      have h1 := (Finset.mem_filter.mp hσ).2.1
      funext x
      by_cases hx : x ∈ I
      · have hnot : x ∉ Wall.extSpinSites (partCellOf P) (partExtCells P I) X := fun hm =>
          Finset.mem_compl.mp (hextReg ▸ (Finset.mem_sdiff.mp hm).1) hx
        simpa [hx, intCfg] using (h1 x hnot).symm
      · simp [hx])
    (fun σ₂ _ => ?_)
  -- Match the summand!
  let σ : Cfg (Sites .d2 L) :=
    fun x => if hx : x ∈ I then (ζ ⟨x, hx⟩).getD 0 else σ₂ ⟨x, Finset.mem_compl.mpr hx⟩
  have hmk : mkConf X σ = Tensor.joinT (regionEquiv I) ζ (mkConf Y σ₂) := by
    funext x
    by_cases hx : x ∈ I
    · rw [joinT_regionEquiv_of_mem I ζ _ hx, mkConf]
      by_cases hnone : ζ ⟨x, hx⟩ = none
      · have hxX : x ∈ X := (mem_joinHoles_left_iff I ζ ⟨x, hx⟩ Y).mpr (by simp [holes, hnone])
        simp [hxX, hnone]
      · have hxX : x ∉ X := fun h => hnone (Finset.mem_filter.mp ((mem_joinHoles_left_iff I ζ ⟨x, hx⟩ Y).mp h)).2
        obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hnone
        simp [hxX, σ, hx, ht]
    · have hxc : x ∈ Iᶜ := Finset.mem_compl.mpr hx
      have heq := Tensor.joinT_inr (regionEquiv I) ζ (mkConf Y σ₂) ⟨x, hxc⟩
      simp only [regionEquiv_inr] at heq
      rw [heq, mkConf, mkConf]
      have hm : x ∈ X ↔ ⟨x, hxc⟩ ∈ Y := mem_joinHoles_right_iff I ζ ⟨x, hxc⟩ Y
      by_cases hy : ⟨x, hxc⟩ ∈ Y
      · simp [hm.mpr hy, hy]
      · simp [mt hm.mp hy, hy, σ, hx]
  have hprod : (∏ j : ↥B.family, cellVec (cellSites B.index Y j) (ω j) σ₂) =
      Wall.extProdVec (partCellOf P) (partExtCells P I) X ω' σ := by
    unfold Wall.extProdVec
    rw [← Equiv.prod_comp e (fun j => cellVec (cellSites B.index Y j) (ω j) σ₂)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hcellSites j]
    have hσ_sub : (fun y : ↥Iᶜ => σ y.1) = σ₂ := funext fun y => by
      simp [σ, Finset.mem_compl.mp y.2]
    exact (by simpa [ω', liftExtLabel, hσ_sub, e, emb] using
      (cellVec_map_subtype (E := Iᶜ) (cellSites B.index Y (e j)) (ω (e j)) σ).symm)
  rw [hmk, hprod]; ring

/-- Exact gauge-covariant identity for `annihilate y (partialLabelFock ...)` vs `partExtHoleAmp`
for every exterior site `y : ↥Iᶜ`! -/
theorem annihilate_partialLabelFock_eq_partExtHoleAmp {p l : ℕ} [NeZero p]
    (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l)
    {I : Region .d2 L} (hI_ne : I.Nonempty)
    (hI_cells : ∀ J : CellIndex .d2 p, partCell P J ⊆ I ∨ partCell P J ⊆ Iᶜ)
    (ω : ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family → Label ↥Iᶜ)
    (f : Wave .d2 L) (ζ : TJConf ↥I) (y : ↥Iᶜ) (Y : Finset ↥Iᶜ) :
    let B := exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells
    let X := joinHoles I ζ Y
    annihilate y (partialLabelFock I B.index ω (realWaveLift f) () ζ) Y =
      ((-1 : ℂ) ^ (holes ζ).card) *
        (pairGauge (stdSign (Sites .d2 L)) (regionGlueSign I) X : ℂ) *
        partExtHoleAmp P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) X y.1 (intCfg I ζ) := by
  intro B X
  rw [annihilate_apply]
  by_cases hy : y ∈ Y
  · have hyX : y.1 ∈ X := (mem_joinHoles_right_iff I ζ y Y).mpr hy
    simp [hy, partExtHoleAmp, hyX]
  · have hyX : y.1 ∉ X := fun h => hy ((mem_joinHoles_right_iff I ζ y Y).mp h)
    simp only [ite_eq_right hy, partExtHoleAmp, ite_eq_right hyX, Pi.smul_apply, smul_eq_mul]
    rw [partialLabelFock_eq_partAmpl hp h2l P hI_ne hI_cells ω f ζ (insert y Y),
      joinHoles_insert_right, pairGauge_insert (stdSign (Sites .d2 L)) (regionGlueSign I) hyX]
    -- Compute `∏ k ∈ X, (stdSign V).sgn k y.1 * (regionGlueSign I).sgn k y.1`:
    have hprod_glue : (∏ k ∈ X, (regionGlueSign I).sgn k y.1) =
        (-1 : ℝ) ^ (holes ζ).card * jwSign y Y := by
      rw [show X = Tensor.joinS (regionEquiv I) (holes ζ) Y from rfl,
        Tensor.prod_joinS (regionEquiv I) (holes ζ) Y (fun k => (regionGlueSign I).sgn k y.1)]
      have h1 : ∀ a : ↥I, (regionGlueSign I).sgn (regionEquiv I (Sum.inl a)) y.1 = -1 := fun a => by
        change (Tensor.glue (regionEquiv I) (stdSign ↥I) (stdSign ↥Iᶜ)).sgn
          (regionEquiv I (Sum.inl a)) (regionEquiv I (Sum.inr y)) = -1
        exact Tensor.glue_lr _ _ _ a y
      have h2 : ∀ b : ↥Iᶜ, (regionGlueSign I).sgn (regionEquiv I (Sum.inr b)) y.1 =
          (stdSign ↥Iᶜ).sgn b y := fun b => by
        change (Tensor.glue (regionEquiv I) (stdSign ↥I) (stdSign ↥Iᶜ)).sgn
          (regionEquiv I (Sum.inr b)) (regionEquiv I (Sum.inr y)) = (stdSign ↥Iᶜ).sgn b y
        exact Tensor.glue_rr _ _ _ b y
      simp_rw [h1, h2, Finset.prod_const, jwSign_eq_prod_stdSign]
    have hsign_real : jwSign y Y *
        (∏ k ∈ X, (stdSign (Sites .d2 L)).sgn k y.1 * (regionGlueSign I).sgn k y.1) =
        (-1 : ℝ) ^ (holes ζ).card * (∏ k ∈ X, (stdSign (Sites .d2 L)).sgn k y.1) := by
      rw [Finset.prod_mul_distrib, hprod_glue]
      have hjw := jwSign_mul_self y Y
      linear_combination ((-1 : ℝ) ^ (holes ζ).card * ∏ k ∈ X, (stdSign (Sites .d2 L)).sgn k y.1) * hjw
    have hsign_c : (jwSign y Y : ℂ) *
        ((∏ k ∈ X, (stdSign (Sites .d2 L)).sgn k y.1 * (regionGlueSign I).sgn k y.1 : ℝ) : ℂ) =
        ((-1 : ℂ) ^ (holes ζ).card) * ((∏ k ∈ X, (stdSign (Sites .d2 L)).sgn k y.1 : ℝ) : ℂ) := by
      have hcast := congrArg (Complex.ofReal) hsign_real
      simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one] using hcast
    rw [Complex.ofReal_mul]
    set gX : ℂ := (pairGauge (stdSign (Sites .d2 L)) (regionGlueSign I) X : ℂ)
    set wA : ℂ := Wall.partAmpl (partCellOf P) (partExtCells P I) (insert y.1 X)
      (liftExtLabel hp h2l P hI_ne hI_cells ω) (holeVec (waveToComplex f) (insert y.1 X)) (intCfg I ζ)
    calc (jwSign y Y : ℂ) * (gX * ((∏ k ∈ X, (stdSign (Sites .d2 L)).sgn k y.1 * (regionGlueSign I).sgn k y.1 : ℝ) : ℂ) * wA)
        = ((jwSign y Y : ℂ) * ((∏ k ∈ X, (stdSign (Sites .d2 L)).sgn k y.1 * (regionGlueSign I).sgn k y.1 : ℝ) : ℂ)) * (gX * wA) := by ring
      _ = ((-1 : ℂ) ^ (holes ζ).card * ((∏ k ∈ X, (stdSign (Sites .d2 L)).sgn k y.1 : ℝ) : ℂ)) * (gX * wA) := by rw [hsign_c]
      _ = (-1 : ℂ) ^ (holes ζ).card * gX * (((∏ k ∈ X, (stdSign (Sites .d2 L)).sgn k y.1 : ℝ) : ℂ) * wA) := by ring

/-- Exact gauge-covariant identity for interior hole evaluation (`a x = none`) vs `partExtHoleAmp`
at the boundary site `x : ↥I`! -/
theorem interior_partialLabelFock_eq_partExtHoleAmp {p l : ℕ} [NeZero p]
    (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l)
    {I : Region .d2 L} (hI_ne : I.Nonempty)
    (hI_cells : ∀ J : CellIndex .d2 p, partCell P J ⊆ I ∨ partCell P J ⊆ Iᶜ)
    (ω : ↥(exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells).family → Label ↥Iᶜ)
    (f : Wave .d2 L) (a : TJConf ↥I) (x : ↥I) (ha : a x = none) (Y : Finset ↥Iᶜ) :
    let B := exteriorBoxesOfPartDraw hp h2l P hI_ne hI_cells
    let Yhat := Tensor.joinS (regionEquiv I) ((holes a).erase x) Y
    (jwSign x ((holes a).erase x) : ℂ) *
        partialLabelFock I B.index ω (realWaveLift f) () a Y =
      (pairGauge (stdSign (Sites .d2 L)) (regionGlueSign I) Yhat : ℂ) *
        partExtHoleAmp P I f (liftExtLabel hp h2l P hI_ne hI_cells ω) Yhat x.1 (intCfg I a) := by
  intro B Yhat
  have hx_mem : x ∈ holes a := by simp [holes, ha]
  have hxYhat : x.1 ∉ Yhat := by
    simp only [Yhat, mem_joinS_regionEquiv, Finset.mem_erase]
    rintro (⟨b, ⟨hbx, _⟩, hbx'⟩ | ⟨b, _, hbx'⟩)
    · exact hbx (Subtype.ext hbx')
    · exact Finset.mem_compl.mp b.2 (hbx' ▸ x.2)
  have hjoin_eq : joinHoles I a Y = insert x.1 Yhat := by
    ext z
    simp only [joinHoles, Yhat, mem_joinS_regionEquiv, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
      · by_cases hbx : b = x
        · subst hbx; exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨b, ⟨hbx, hb⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨b, hb, rfl⟩)
    · rintro (rfl | ⟨b, ⟨_, hb⟩, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact Or.inl ⟨x, hx_mem, rfl⟩
      · exact Or.inl ⟨b, hb, rfl⟩
      · exact Or.inr ⟨b, hb, rfl⟩
  rw [partialLabelFock_eq_partAmpl hp h2l P hI_ne hI_cells ω f a Y, hjoin_eq,
    pairGauge_insert (stdSign (Sites .d2 L)) (regionGlueSign I) hxYhat,
    partExtHoleAmp, ite_eq_right hxYhat, Pi.smul_apply, smul_eq_mul]
  have hprod_glue : (∏ k ∈ Yhat, (regionGlueSign I).sgn k x.1) = jwSign x ((holes a).erase x) := by
    rw [show Yhat = Tensor.joinS (regionEquiv I) ((holes a).erase x) Y from rfl,
      Tensor.prod_joinS (regionEquiv I) ((holes a).erase x) Y (fun k => (regionGlueSign I).sgn k x.1)]
    have h1 : ∀ b : ↥I, (regionGlueSign I).sgn (regionEquiv I (Sum.inl b)) x.1 =
        (stdSign ↥I).sgn b x := fun b => by
      change (Tensor.glue (regionEquiv I) (stdSign ↥I) (stdSign ↥Iᶜ)).sgn
        (regionEquiv I (Sum.inl b)) (regionEquiv I (Sum.inl x)) = (stdSign ↥I).sgn b x
      exact Tensor.glue_ll _ _ _ b x
    have h2 : ∀ b : ↥Iᶜ, (regionGlueSign I).sgn (regionEquiv I (Sum.inr b)) x.1 = 1 := fun b => by
      change (Tensor.glue (regionEquiv I) (stdSign ↥I) (stdSign ↥Iᶜ)).sgn
        (regionEquiv I (Sum.inr b)) (regionEquiv I (Sum.inl x)) = 1
      exact Tensor.glue_rl _ _ _ b x
    simp_rw [h1, h2, Finset.prod_const_one, mul_one, jwSign_eq_prod_stdSign]
  have hsign_real : jwSign x ((holes a).erase x) *
      (∏ k ∈ Yhat, (stdSign (Sites .d2 L)).sgn k x.1 * (regionGlueSign I).sgn k x.1) =
      ∏ k ∈ Yhat, (stdSign (Sites .d2 L)).sgn k x.1 := by
    rw [Finset.prod_mul_distrib, hprod_glue]
    have hjw := jwSign_mul_self x ((holes a).erase x)
    linear_combination (∏ k ∈ Yhat, (stdSign (Sites .d2 L)).sgn k x.1) * hjw
  have hsign_c : (jwSign x ((holes a).erase x) : ℂ) *
      ((∏ k ∈ Yhat, (stdSign (Sites .d2 L)).sgn k x.1 * (regionGlueSign I).sgn k x.1 : ℝ) : ℂ) =
      ((∏ k ∈ Yhat, (stdSign (Sites .d2 L)).sgn k x.1 : ℝ) : ℂ) := by
    exact_mod_cast hsign_real
  rw [Complex.ofReal_mul]
  set gY : ℂ := (pairGauge (stdSign (Sites .d2 L)) (regionGlueSign I) Yhat : ℂ)
  set wA : ℂ := Wall.partAmpl (partCellOf P) (partExtCells P I) (insert x.1 Yhat)
    (liftExtLabel hp h2l P hI_ne hI_cells ω) (holeVec (waveToComplex f) (insert x.1 Yhat)) (intCfg I a)
  calc (jwSign x ((holes a).erase x) : ℂ) *
        (gY * ((∏ k ∈ Yhat, (stdSign (Sites .d2 L)).sgn k x.1 * (regionGlueSign I).sgn k x.1 : ℝ) : ℂ) * wA)
      = ((jwSign x ((holes a).erase x) : ℂ) *
          ((∏ k ∈ Yhat, (stdSign (Sites .d2 L)).sgn k x.1 * (regionGlueSign I).sgn k x.1 : ℝ) : ℂ)) * (gY * wA) := by ring
    _ = ((∏ k ∈ Yhat, (stdSign (Sites .d2 L)).sgn k x.1 : ℝ) : ℂ) * (gY * wA) := by rw [hsign_c]
    _ = gY * (((∏ k ∈ Yhat, (stdSign (Sites .d2 L)).sgn k x.1 : ℝ) : ℂ) * wA) := by ring

end AmplitudeIdentification

end SquareTJ.WideStrip2D
