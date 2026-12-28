-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ReadingMatchCommute
public import WeakExchange.JointSnapped
public import WeakExchange.JointReadFactor
public import WeakExchange.HotCubesGeometry
public import WeakExchange.CellSurfacePlacement
import Mathlib

/-!
# Bridge from `JointState.Side` and `JointSnapped` to `SpinMeasurementSetup` and Lemma 12.1

Connects the smooth-reading exterior measurement of `JointMeasured` / `JointSnapped` and the
per-draw collar observables `HotCubes.cubeB` and `HotCubes.cubeV` to `SpinMeasurementSetup.ReadCells`
and `Types.lemma_12_1_spin_measurement_cells`, proving:
* exact `ReadCells` realizations for both the complete jittered partition (`partReadCells`) and the
  snapped surface exterior (`snappedReadCells`), with exact surface-shift independence of the
  complete-partition measurement (`snappedReadCells_full_eq_partReadCells`,
  `snappedReadCells_full_integral_eq`);
* strict partition-count and cell-family disjointness (`partSample_cells_ne_regular_cells`) between
  every draw of the jittered partition `Geometry.PartSample` (`m^d` cells, `m < L / l`) and every
  draw of the translated regular partition `fullCell l v` (`(L / l)^d` cells);
* algebraic lifting of `Spin.cellVec` from `↥E` to `Sites d L` (`cellVec_embed`), identifying
  `s_side.mass` and `s_side.pair` of `JointState.Side` (`ExteriorBoxes.side`) with `M.locWeight`
  and `M.locPair` on `M.LocLabel` and proving exact equality of `HotCubes.cubeB`,
  `HotCubes.cubeV`, and all label expectations (`integral_side_eq_locMeasure`,
  `snapped_cubeB_cubeV_eq_loc`);
* per-draw Section 12.2 bounds on `HotCubes.cubeB` and `HotCubes.cubeV` for `ExteriorBoxes.snapped`
  in terms of the surface-independent complete-partition smooth bad-charge and empty-volume
  observables on `Geometry.PartSample` (`snapped_cubeB_cubeV_le_partReadCells`).
-/

@[expose] public section
noncomputable section
namespace WeakExchange.ReadingMatch

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

local instance instDecidableEqSitesBridge {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

/-! ## Section 1: Jittered `ReadCells`, surface independence, and partition disjointness -/

section JitteredReadCells

variable {d : Dim} {L m l : ℕ} [NeZero L]

/-- Different cell indices in `Geometry.PartSample` define distinct nonempty cells. -/
lemma partCell_injective (hp : Geometry.ValidCellParams L m l)
    (ϖ : Geometry.PartSample d.toNat L m l) :
    Function.Injective (Geometry.cell L m l ϖ) := by
  intro J₁ J₂ heq
  by_contra hne
  have hmem₁ : Geometry.cellCorner L m l ϖ J₁ ∈ Geometry.cell L m l ϖ J₁ :=
    Geometry.cellCorner_mem_cell hp ϖ J₁
  have hmem₂ : Geometry.cellCorner L m l ϖ J₁ ∈ Geometry.cell L m l ϖ J₂ := heq ▸ hmem₁
  exact Finset.disjoint_left.mp
    (Geometry.cell_pairwiseDisjoint hp ϖ (Finset.mem_univ J₁) (Finset.mem_univ J₂) hne)
    hmem₁ hmem₂

lemma exists_partCell (hp : Geometry.ValidCellParams L m l)
    (ϖ : Geometry.PartSample d.toNat L m l) (x : Sites d L) :
    ∃ J : Geometry.CellIdx d.toNat m, x ∈ Geometry.cell L m l ϖ J := by
  have hx : x ∈ (Finset.univ : Finset (Geometry.CellIdx d.toNat m)).biUnion
      (Geometry.cell L m l ϖ) := by
    rw [Geometry.biUnion_cell hp ϖ]; exact Finset.mem_univ x
  obtain ⟨J, _, hJ⟩ := Finset.mem_biUnion.mp hx
  exact ⟨J, hJ⟩

/-- Unique cell index `J : CellIdx d.toNat m` containing site `x` in jittered partition `ϖ`. -/
def partCellIdx (hp : Geometry.ValidCellParams L m l)
    (ϖ : Geometry.PartSample d.toNat L m l) (x : Sites d L) :
    Geometry.CellIdx d.toNat m :=
  (exists_partCell hp ϖ x).choose

lemma mem_cell_iff_partCellIdx (hp : Geometry.ValidCellParams L m l)
    (ϖ : Geometry.PartSample d.toNat L m l) (J : Geometry.CellIdx d.toNat m) (x : Sites d L) :
    x ∈ Geometry.cell L m l ϖ J ↔ partCellIdx hp ϖ x = J := by
  have hx0 : x ∈ Geometry.cell L m l ϖ (partCellIdx hp ϖ x) :=
    (exists_partCell hp ϖ x).choose_spec
  refine ⟨fun hx => ?_, fun heq => heq ▸ hx0⟩
  by_contra hne
  exact Finset.disjoint_left.mp
    (Geometry.cell_pairwiseDisjoint hp ϖ (Finset.mem_univ _) (Finset.mem_univ _) hne)
    hx0 hx

/-- Tag recovering `J` from `Geometry.cell L m l ϖ J`. -/
def partCellTag (hp : Geometry.ValidCellParams L m l)
    (ϖ : Geometry.PartSample d.toNat L m l) (D : Region d L) :
    Geometry.CellIdx d.toNat m :=
  if h : ∃ J : Geometry.CellIdx d.toNat m, Geometry.cell L m l ϖ J = D then
    h.choose
  else
    fun _ => ⟨0, hp.m_pos⟩

lemma partCellTag_cell (hp : Geometry.ValidCellParams L m l)
    (ϖ : Geometry.PartSample d.toNat L m l) (J : Geometry.CellIdx d.toNat m) :
    partCellTag hp ϖ (Geometry.cell L m l ϖ J) = J := by
  have hex : ∃ J' : Geometry.CellIdx d.toNat m,
      Geometry.cell L m l ϖ J' = Geometry.cell L m l ϖ J := ⟨J, rfl⟩
  unfold partCellTag
  rw [dite_eq_left hex]
  exact partCell_injective hp ϖ hex.choose_spec

/-- Complete-partition `ReadCells` for a jittered partition draw `ϖ : PartSample`, independent
of any surface `O` or shift `v`. -/
def partReadCells (hp : Geometry.ValidCellParams L m l)
    (ϖ : Geometry.PartSample d.toNat L m l) :
    SpinMeasurementSetup.ReadCells d L (Geometry.CellIdx d.toNat m) where
  cell := partCellIdx hp ϖ
  extCells := Finset.univ
  P := Finset.univ.image (Geometry.cell L m l ϖ)
  tag := partCellTag hp ϖ
  fiber D hD x := by
    obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hD
    rw [partCellTag_cell hp ϖ J, mem_cell_iff_partCellIdx hp ϖ J x, eq_comm]

/-- Exterior cell indices of `I = snappedSurface m l O v ϖ`. -/
def snappedExtCells (O : Region d L) (v : Sites d L)
    (ϖ : Geometry.PartSample d.toNat L m l) :
    Finset (Geometry.CellIdx d.toNat m) :=
  Finset.univ.filter fun J => Geometry.cellCorner L m l ϖ J ∈ Geometry.shiftSet Oᶜ v

/-- Snapped-surface `ReadCells` splitting `(partReadCells hp ϖ).P` into exterior cells (`⊆ Iᶜ`)
and interior cells (`⊆ I`). -/
def snappedReadCells (hp : Geometry.ValidCellParams L m l)
    (O : Region d L) (v : Sites d L) (ϖ : Geometry.PartSample d.toNat L m l) :
    SpinMeasurementSetup.ReadCells d L (Geometry.CellIdx d.toNat m) where
  cell := partCellIdx hp ϖ
  extCells := snappedExtCells O v ϖ
  P := (partReadCells hp ϖ).P
  tag := partCellTag hp ϖ
  fiber := (partReadCells hp ϖ).fiber

lemma snappedReadCells_tag_bijective (hp : Geometry.ValidCellParams L m l)
    (O : Region d L) (v : Sites d L) (ϖ : Geometry.PartSample d.toNat L m l) :
    Function.Bijective
      (fun D : ↥(snappedReadCells hp O v ϖ).P => (snappedReadCells hp O v ϖ).tag D.1) := by
  refine ⟨fun D₁ D₂ heq => ?_, fun J => ?_⟩
  · obtain ⟨J₁, _, hJ₁⟩ := Finset.mem_image.mp D₁.2
    obtain ⟨J₂, _, hJ₂⟩ := Finset.mem_image.mp D₂.2
    apply Subtype.ext
    rw [← hJ₁, ← hJ₂]
    change partCellTag hp ϖ D₁.1 = partCellTag hp ϖ D₂.1 at heq
    rw [← hJ₁, ← hJ₂, partCellTag_cell hp ϖ J₁, partCellTag_cell hp ϖ J₂] at heq
    rw [heq]
  · refine ⟨⟨Geometry.cell L m l ϖ J, Finset.mem_image_of_mem _ (Finset.mem_univ J)⟩, ?_⟩
    exact partCellTag_cell hp ϖ J

/-- The exterior region of `snappedReadCells hp O v ϖ` is `(snappedSurface m l O v ϖ)ᶜ`. -/
theorem snappedReadCells_extRegion_eq (hp : Geometry.ValidCellParams L m l)
    (O : Region d L) (v : Sites d L) (ϖ : Geometry.PartSample d.toNat L m l) :
    (snappedReadCells hp O v ϖ).extRegion = (Geometry.snappedSurface m l O v ϖ)ᶜ := by
  rw [Geometry.compl_snappedSurface hp O v ϖ]
  ext x
  simp only [SpinMeasurementSetup.ReadCells.extRegion, snappedReadCells, snappedExtCells,
    Geometry.snappedSurface, Geometry.snapCells, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_biUnion]
  constructor
  · intro hx
    exact ⟨partCellIdx hp ϖ x, hx, (mem_cell_iff_partCellIdx hp ϖ _ x).mpr rfl⟩
  · rintro ⟨J, hJ, hxJ⟩
    rw [(mem_cell_iff_partCellIdx hp ϖ J x).mp hxJ]
    exact hJ

/-- Filtering `(snappedReadCells hp O v ϖ).P` to `extCells` recovers `(ExteriorBoxes.snapped ...).family`. -/
theorem snappedReadCells_filter_eq_snapped_family (hp : Geometry.ValidCellParams L m l)
    (O : Region d L) (v : Sites d L) (ϖ : Geometry.PartSample d.toNat L m l)
    (hi : (Geometry.snappedSurface m l O v ϖ).Nonempty) :
    (JointState.ExteriorBoxes.snapped hp O v ϖ hi).family =
      (snappedReadCells hp O v ϖ).P.filter
        (fun D => (snappedReadCells hp O v ϖ).tag D ∈ (snappedReadCells hp O v ϖ).extCells) := by
  ext D
  simp only [JointState.ExteriorBoxes.snapped, snappedReadCells, partReadCells, snappedExtCells,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨⟨J, rfl⟩, by rwa [partCellTag_cell hp ϖ J]⟩
  · rintro ⟨⟨J, rfl⟩, hJ⟩
    rw [partCellTag_cell hp ϖ J] at hJ
    exact ⟨J, hJ, rfl⟩

/-- **Surface-shift independence of the complete smooth+jittered measurement**:
the complete-label law `(fullMeasure, fullWeight, fullPair, fullOmega)` of
`(snappedReadCells hp O v ϖ).setup hτ ψ` is identical to that of `(partReadCells hp ϖ).setup hτ ψ`
and does not depend on `O` or `v`. -/
theorem snappedReadCells_full_eq_partReadCells {τ : ℝ} (hτ : 0 < τ)
    {κ : Type} [Fintype κ] (ψ : κ → Amp (Sites d L))
    (hp : Geometry.ValidCellParams L m l)
    (O : Region d L) (v : Sites d L) (ϖ : Geometry.PartSample d.toNat L m l) :
    let M_snap := (snappedReadCells hp O v ϖ).setup hτ ψ
    let M_part := (partReadCells hp ϖ).setup hτ ψ
    M_snap.fullMeasure = M_part.fullMeasure ∧
    M_snap.fullOmega = M_part.fullOmega ∧
    M_snap.postRead = M_part.postRead ∧
    M_snap.fullAmp = M_part.fullAmp ∧
    M_snap.fullWeight = M_part.fullWeight ∧
    M_snap.fullPair = M_part.fullPair := by
  dsimp only
  let M_snap := (snappedReadCells hp O v ϖ).setup hτ ψ
  let M_part := (partReadCells hp ϖ).setup hτ ψ
  have hpost : M_snap.postRead = M_part.postRead := by
    funext s r
    apply WithLp.ofLp_injective
    have h1 := (snappedReadCells hp O v ϖ).postRead_eq hτ ψ s r
    have h2 := (partReadCells hp ϖ).postRead_eq hτ ψ s r
    exact h1.trans h2.symm
  have hamp : M_snap.fullAmp = M_part.fullAmp := by
    funext σ r X
    change fullHoleAmp (partCellIdx hp ϖ) σ.2 (M_snap.postRead σ.1 r) X =
      fullHoleAmp (partCellIdx hp ϖ) σ.2 (M_part.postRead σ.1 r) X
    rw [hpost]
  have hwt : M_snap.fullWeight = M_part.fullWeight :=
    funext fun σ => congrArg holeWeight (congrFun hamp σ)
  have hpair : M_snap.fullPair = M_part.fullPair :=
    funext fun σ =>
      congrArg (pauliPair (stdSign (Sites d L)) Finset.univ
        (M_part.fullSpinor σ.2) (M_part.fullSpinor_unit σ.2)) (congrFun hamp σ)
  exact ⟨rfl, rfl, hpost, hamp, hwt, hpair⟩

/-- Integral transfer of any complete-label observable `(Pair, Ω) ↦ ℝ` from
`(snappedReadCells hp O v ϖ).setup hτ ψ` to the surface-independent
`(partReadCells hp ϖ).setup hτ ψ`. -/
theorem snappedReadCells_full_integral_eq {τ : ℝ} (hτ : 0 < τ)
    {κ : Type} [Fintype κ] (ψ : κ → Amp (Sites d L))
    (hp : Geometry.ValidCellParams L m l)
    (O : Region d L) (v : Sites d L) (ϖ : Geometry.PartSample d.toNat L m l)
    (F : Pair d L → Region d L → ℝ) :
    let M_snap := (snappedReadCells hp O v ϖ).setup hτ ψ
    let M_part := (partReadCells hp ϖ).setup hτ ψ
    (∫ σ : M_snap.FullLabel, M_snap.fullWeight σ *
        F (M_snap.fullPair σ) (M_snap.fullOmega σ.1) ∂M_snap.fullMeasure) =
      ∫ σ : M_part.FullLabel, M_part.fullWeight σ *
        F (M_part.fullPair σ) (M_part.fullOmega σ.1) ∂M_part.fullMeasure := by
  dsimp only
  obtain ⟨hmeas, hom, _, _, hwt, hpair⟩ :=
    snappedReadCells_full_eq_partReadCells hτ ψ hp O v ϖ
  exact congrArg₂ (fun (μ : Measure ((partReadCells hp ϖ).setup hτ ψ).FullLabel)
      (g : ((partReadCells hp ϖ).setup hτ ψ).FullLabel → ℝ) => ∫ σ, g σ ∂μ)
    hmeas (funext fun σ => by rw [hwt, hpair, hom])

omit [NeZero L] in
/-- Under `ValidCellParams L m l` (`11 * m * l ≤ 8 * L`) and `3 * l ≤ L`, the coordinate cell
count `m` of the jittered partition is strictly less than `L / l`, and `m^d < (L / l)^d`. -/
theorem validCellParams_lt_div (d : Dim) (hp : Geometry.ValidCellParams L m l) (hL : 3 * l ≤ L) :
    m < L / l ∧ m ^ d.toNat < (L / l) ^ d.toNat := by
  have hl : 0 < l := hp.l_pos
  have hdiv3 : 3 ≤ L / l := (Nat.le_div_iff_mul_le hl).mpr hL
  have hmod : L % l < l := Nat.mod_lt L hl
  have hdiv_mod : l * (L / l) + L % l = L := Nat.div_add_mod L l
  have hL_lt : L < (L / l + 1) * l := by nlinarith
  have h11 : 11 * m * l < 8 * (L / l + 1) * l :=
    lt_of_le_of_lt hp.lower (by nlinarith)
  have h11m : 11 * m < 8 * (L / l) + 8 := by nlinarith
  have hm_lt : m < L / l := by omega
  have hd_pos : 0 < d.toNat := by cases d <;> decide
  exact ⟨hm_lt, Nat.pow_lt_pow_left hm_lt hd_pos.ne'⟩

/-- The family of nonempty regular partition cells `{fullCell l v i}` of `Outside` at shift `v`. -/
def regularCells (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L) : Finset (Region d L) :=
  ((Finset.univ : Finset (Sites d L)).image (cellIdx l v)).image (fullCell l v)

theorem card_partReadCells_P (hp : Geometry.ValidCellParams L m l)
    (ϖ : Geometry.PartSample d.toNat L m l) :
    (partReadCells hp ϖ).P.card = m ^ d.toNat := by
  change ((Finset.univ : Finset (Geometry.CellIdx d.toNat m)).image
    (Geometry.cell L m l ϖ)).card = m ^ d.toNat
  rw [Finset.card_image_of_injective _ (partCell_injective hp ϖ),
    Finset.card_univ, Fintype.card_pi]
  simp

theorem card_regularCells (hl : 1 ≤ l) (hL : l ≤ L) (v : Sites d L) :
    (regularCells d L l v).card = (L / l) ^ d.toNat := by
  have hl_pos : 0 < l := hl
  have hq_pos : 1 ≤ L / l := (Nat.le_div_iff_mul_le hl_pos).mpr (by simpa using hL)
  have hinj_full : Set.InjOn (fullCell l v)
      ((Finset.univ : Finset (Sites d L)).image (cellIdx l v) : Set (Sites d L)) := by
    intro i₁ hi₁ i₂ hi₂ heq
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hi₁
    have hx₁ : x₁ ∈ fullCell l v (cellIdx l v x₁) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x₁, rfl⟩
    rw [heq] at hx₁
    exact (Finset.mem_filter.mp hx₁).2
  unfold regularCells
  rw [Finset.card_image_of_injOn hinj_full]
  let S : Finset (ZMod L) := (Finset.range (L / l)).image (fun k : ℕ => (k : ZMod L))
  have himg_eq : (Finset.univ : Finset (Sites d L)).image (cellIdx l v) =
      Fintype.piFinset (fun _ : Fin d.toNat => S) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fintype.mem_piFinset, S]
    constructor
    · rintro ⟨x, rfl⟩ j
      refine ⟨min ((x j - v j).val / l) (L / l - 1), ?_, rfl⟩
      rw [Finset.mem_range]
      have := min_le_right ((x j - v j).val / l) (L / l - 1)
      omega
    · intro hi
      choose k hk_lt hk_eq using hi
      refine ⟨fun j => v j + ((k j * l : ℕ) : ZMod L), ?_⟩
      funext j
      change ((min (((v j + ((k j * l : ℕ) : ZMod L)) - v j).val / l) (L / l - 1) : ℕ) : ZMod L) =
        i j
      have hkl_lt : k j * l < L := by
        have h1 : (k j + 1) * l ≤ (L / l) * l :=
          Nat.mul_le_mul_right l (Finset.mem_range.mp (hk_lt j))
        have h2 : (L / l) * l ≤ L := Nat.div_mul_le_self L l
        nlinarith
      have hsub : (v j + ((k j * l : ℕ) : ZMod L)) - v j = ((k j * l : ℕ) : ZMod L) := by abel
      rw [hsub, ZMod.val_natCast_of_lt hkl_lt, Nat.mul_div_cancel _ hl_pos,
        min_eq_left (by have := Finset.mem_range.mp (hk_lt j); omega), hk_eq j]
  rw [himg_eq, Fintype.card_piFinset]
  have hS_card : S.card = L / l := by
    dsimp [S]
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range (L / l)
    · intro a ha b hb hab
      have haL : a < L := lt_of_lt_of_le (Finset.mem_range.mp ha) (Nat.div_le_self L l)
      have hbL : b < L := lt_of_lt_of_le (Finset.mem_range.mp hb) (Nat.div_le_self L l)
      have hval := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt haL, ZMod.val_natCast_of_lt hbL] at hval
  simp [hS_card]

/-- **Complete disjointness of partition ensembles**: for `ValidCellParams L m l` and `3 * l ≤ L`,
no draw `ϖ` of the jittered partition `PartSample` has the same cell family as any translated
regular partition `regularCells d L l v`. -/
theorem partSample_cells_ne_regular_cells (hp : Geometry.ValidCellParams L m l) (hL : 3 * l ≤ L)
    (ϖ : Geometry.PartSample d.toNat L m l) (v : Sites d L) :
    (partReadCells hp ϖ).P ≠ regularCells d L l v := by
  intro heq
  have hc := congrArg Finset.card heq
  rw [card_partReadCells_P hp ϖ, card_regularCells hp.l_pos (by omega) v] at hc
  exact (validCellParams_lt_div d hp hL).2.ne hc

end JitteredReadCells

/-! ## Section 2: Algebraic lifting of `Spin.cellVec` from `↥E` to `Sites d L` -/

section LiftCellVec

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Tensor extension of a spin operator `P : Spin.Op ↥E` by the identity on `Eᶜ`. -/
def liftOp (E : Finset V) (P : Spin.Op ↥E) : Spin.Op V :=
  Matrix.of fun σ τ =>
    if ∀ z, z ∉ E → σ z = τ z then
      P (fun y : ↥E => σ y.1) (fun y : ↥E => τ y.1)
    else 0

private def spliceCfg (E : Finset V) (σ : Spin.Cfg V) (ρ : Spin.Cfg ↥E) : Spin.Cfg V :=
  fun z => if hz : z ∈ E then ρ ⟨z, hz⟩ else σ z

omit [Fintype V] in
private lemma spliceCfg_restrict (E : Finset V) (σ : Spin.Cfg V) (ρ : Spin.Cfg ↥E) :
    (fun y : ↥E => spliceCfg E σ ρ y.1) = ρ := by
  funext y; simp [spliceCfg, y.2]

omit [Fintype V] in
private lemma spliceCfg_outside (E : Finset V) (σ : Spin.Cfg V) (ρ : Spin.Cfg ↥E)
    {z : V} (hz : z ∉ E) :
    spliceCfg E σ ρ z = σ z := by
  simp [spliceCfg, hz]

private lemma liftOp_one (E : Finset V) : liftOp E 1 = 1 := by
  ext σ τ
  simp only [liftOp, Matrix.of_apply, Matrix.one_apply]
  by_cases hout : ∀ z, z ∉ E → σ z = τ z
  · rw [ite_eq_left hout]
    have hiff : ((fun y : ↥E => σ y.1) = (fun y : ↥E => τ y.1)) ↔ σ = τ := by
      constructor
      · intro hin
        funext z
        by_cases hz : z ∈ E
        · exact congrFun hin ⟨z, hz⟩
        · exact hout z hz
      · rintro rfl; rfl
    simp [hiff]
  · rw [ite_eq_right hout]
    have hne : σ ≠ τ := fun h => hout fun z _ => by rw [h]
    simp [hne]

private lemma liftOp_smul (E : Finset V) (c : ℂ) (P : Spin.Op ↥E) :
    liftOp E (c • P) = c • liftOp E P := by
  ext σ τ
  simp only [liftOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma liftOp_sum {α : Type*} (E : Finset V) (S : Finset α) (F : α → Spin.Op ↥E) :
    liftOp E (∑ a ∈ S, F a) = ∑ a ∈ S, liftOp E (F a) := by
  ext σ τ
  simp only [liftOp, Matrix.of_apply, Matrix.sum_apply]
  split_ifs
  · rfl
  · simp

private lemma liftOp_mul (E : Finset V) (P Q : Spin.Op ↥E) :
    liftOp E (P * Q) = liftOp E P * liftOp E Q := by
  ext σ τ
  simp only [liftOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hout : ∀ z, z ∉ E → σ z = τ z
  · rw [ite_eq_left hout]
    have hrw : (∑ ρ : Spin.Cfg V,
        (if ∀ z, z ∉ E → σ z = ρ z then P (fun y => σ y.1) (fun y => ρ y.1) else 0) *
        (if ∀ z, z ∉ E → ρ z = τ z then Q (fun y => ρ y.1) (fun y => τ y.1) else 0)) =
      ∑ ρ ∈ Finset.univ.filter (fun ρ : Spin.Cfg V => ∀ z, z ∉ E → σ z = ρ z),
        P (fun y => σ y.1) (fun y => ρ y.1) * Q (fun y => ρ y.1) (fun y => τ y.1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      by_cases h1 : ∀ z, z ∉ E → σ z = ρ z
      · have h2 : ∀ z, z ∉ E → ρ z = τ z := fun z hz => (h1 z hz).symm.trans (hout z hz)
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1]
      · rw [ite_eq_right h1, zero_mul, ite_eq_right h1]
    rw [hrw]
    refine Finset.sum_nbij' (spliceCfg E σ) (fun ρ y => ρ y.1) ?_ ?_ ?_ ?_ ?_
    · intro ρ_E _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun z hz => (spliceCfg_outside E σ ρ_E hz).symm⟩
    · intro ρ _; exact Finset.mem_univ _
    · intro ρ_E _; exact spliceCfg_restrict E σ ρ_E
    · intro ρ hρ
      funext z
      by_cases hz : z ∈ E
      · simp [spliceCfg, hz]
      · simp [spliceCfg, hz, (Finset.mem_filter.mp hρ).2 z hz]
    · intro ρ_E _
      rw [spliceCfg_restrict E σ ρ_E]
  · rw [ite_eq_right hout]
    symm
    refine Finset.sum_eq_zero fun ρ _ => ?_
    by_cases h1 : ∀ z, z ∉ E → σ z = ρ z
    · have h2 : ¬(∀ z, z ∉ E → ρ z = τ z) :=
        fun h2 => hout fun z hz => (h1 z hz).trans (h2 z hz)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private lemma liftOp_siteOp (E : Finset V) (y : ↥E) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    liftOp E (Spin.siteOp y m) = Spin.siteOp y.1 m := by
  ext σ τ
  simp only [liftOp, Spin.siteOp, Matrix.of_apply]
  have hiff : ((∀ z, z ∉ E → σ z = τ z) ∧ (∀ u : ↥E, u ≠ y → σ u.1 = τ u.1)) ↔
      (∀ z : V, z ≠ y.1 → σ z = τ z) := by
    constructor
    · rintro ⟨h1, h2⟩ z hzy
      by_cases hz : z ∈ E
      · exact h2 ⟨z, hz⟩ fun he => hzy (congrArg Subtype.val he)
      · exact h1 z hz
    · intro h
      refine ⟨fun z hz => h z fun he => hz (he ▸ y.2),
        fun u hu => h u.1 fun he => hu (Subtype.ext he)⟩
  by_cases h : ∀ z : V, z ≠ y.1 → σ z = τ z
  · have h' := hiff.mpr h
    rw [ite_eq_left h'.1, ite_eq_left h'.2, ite_eq_left h]
  · rw [ite_eq_right h]
    by_cases h1 : ∀ z, z ∉ E → σ z = τ z
    · have h2 : ¬(∀ u : ↥E, u ≠ y → σ u.1 = τ u.1) := fun h2 => h (hiff.mp ⟨h1, h2⟩)
      rw [ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right h1]

private lemma liftOp_spinA (E : Finset V) (A : Finset ↥E) (a : Fin 3) :
    liftOp E (Spin.spinA A a) = Spin.spinA (A.map ⟨Subtype.val, Subtype.val_injective⟩) a := by
  unfold Spin.spinA
  rw [Finset.sum_map, liftOp_sum]
  exact Finset.sum_congr rfl fun y _ => liftOp_siteOp E y _

private lemma liftOp_totSq (E : Finset V) (A : Finset ↥E) :
    liftOp E (Spin.totSq A) = Spin.totSq (A.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  unfold Spin.totSq
  rw [liftOp_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [liftOp_mul, liftOp_spinA]

private lemma spinEigen_ne {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    ((((k₁ : ℝ) / 2 * ((k₁ : ℝ) / 2 + 1) : ℝ)) : ℂ) ≠
      ((((k₂ : ℝ) / 2 * ((k₂ : ℝ) / 2 + 1) : ℝ)) : ℂ) := by
  intro heq
  have hr : (k₁ : ℝ) / 2 * ((k₁ : ℝ) / 2 + 1) = (k₂ : ℝ) / 2 * ((k₂ : ℝ) / 2 + 1) :=
    Complex.ofReal_injective heq
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hlt' : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hlt
    have hnn : (0 : ℝ) ≤ (k₁ : ℝ) := Nat.cast_nonneg k₁
    nlinarith
  · exact hne rfl
  · have hgt' : (k₂ : ℝ) < (k₁ : ℝ) := Nat.cast_lt.mpr hgt
    have hnn : (0 : ℝ) ≤ (k₂ : ℝ) := Nat.cast_nonneg k₂
    nlinarith

private lemma liftOp_spinProj (E : Finset V) (A : Finset ↥E) (k : ℕ) :
    liftOp E (Spin.spinProj A k) =
      Spin.spinProj (A.map ⟨Subtype.val, Subtype.val_injective⟩) k := by
  let A' : Finset V := A.map ⟨Subtype.val, Subtype.val_injective⟩
  have hcard : A'.card = A.card := Finset.card_map _
  have horth : ∀ {k₁ k₂ : ℕ}, k₁ ≠ k₂ →
      Spin.spinProj A' k₁ * liftOp E (Spin.spinProj A k₂) = 0 := by
    intro k₁ k₂ hne
    let P := liftOp E (Spin.spinProj A k₂)
    let Q := Spin.spinProj A' k₁
    let l₁ : ℂ := ((((k₁ : ℝ) / 2 * ((k₁ : ℝ) / 2 + 1) : ℝ)) : ℂ)
    let l₂ : ℂ := ((((k₂ : ℝ) / 2 * ((k₂ : ℝ) / 2 + 1) : ℝ)) : ℂ)
    have hTP : Spin.totSq A' * P = l₂ • P := by
      dsimp only [P, A']
      rw [← liftOp_totSq E A, ← liftOp_mul, ((Spin.spinProj_facts A).1 k₂).2.2, liftOp_smul]
    have hQT : Q * Spin.totSq A' = l₁ • Q := by
      dsimp only [Q]
      rw [(Spin.spinProj_commute A' k₁ (Spin.totSq A') (Commute.refl _)).eq]
      exact ((Spin.spinProj_facts A').1 k₁).2.2
    have heig : l₁ • (Q * P) = l₂ • (Q * P) := by
      calc l₁ • (Q * P) = (l₁ • Q) * P := (Matrix.smul_mul l₁ Q P).symm
        _ = (Q * Spin.totSq A') * P := by rw [hQT]
        _ = Q * (Spin.totSq A' * P) := Matrix.mul_assoc Q _ P
        _ = Q * (l₂ • P) := by rw [hTP]
        _ = l₂ • (Q * P) := Matrix.mul_smul Q l₂ P
    have hsub : (l₁ - l₂) • (Q * P) = 0 := by
      rw [sub_smul, heig, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (spinEigen_ne hne))
  have hsumA' : ∑ μ ∈ Finset.range (A.card / 2 + 1), Spin.spinProj A' (A.card - 2 * μ) = 1 := by
    simpa only [hcard] using (Spin.spinProj_facts A').2.2.2
  have hsumA : ∑ ν ∈ Finset.range (A.card / 2 + 1),
      liftOp E (Spin.spinProj A (A.card - 2 * ν)) = 1 := by
    rw [← liftOp_sum, (Spin.spinProj_facts A).2.2.2, liftOp_one]
  have hP_exp : liftOp E (Spin.spinProj A k) =
      ∑ μ ∈ Finset.range (A.card / 2 + 1),
        Spin.spinProj A' (A.card - 2 * μ) * liftOp E (Spin.spinProj A k) := by
    rw [← Finset.sum_mul, hsumA', Matrix.one_mul]
  have hQ_exp : Spin.spinProj A' k =
      ∑ ν ∈ Finset.range (A.card / 2 + 1),
        Spin.spinProj A' k * liftOp E (Spin.spinProj A (A.card - 2 * ν)) := by
    rw [← Finset.mul_sum, hsumA, Matrix.mul_one]
  by_cases hex : ∃ ν ∈ Finset.range (A.card / 2 + 1), k = A.card - 2 * ν
  · obtain ⟨ν₀, hν₀, hk⟩ := hex
    have hν₀_le : 2 * ν₀ ≤ A.card := by
      have := Finset.mem_range.mp hν₀; omega
    have hP_eq : liftOp E (Spin.spinProj A k) =
        Spin.spinProj A' k * liftOp E (Spin.spinProj A k) := by
      conv_lhs => rw [hP_exp]
      rw [Finset.sum_eq_single ν₀]
      · rw [← hk]
      · intro μ hμ hne
        have hμ_le : 2 * μ ≤ A.card := by have := Finset.mem_range.mp hμ; omega
        exact horth (by omega)
      · intro hnot; exact (hnot hν₀).elim
    have hQ_eq : Spin.spinProj A' k =
        Spin.spinProj A' k * liftOp E (Spin.spinProj A k) := by
      conv_lhs => rw [hQ_exp]
      rw [Finset.sum_eq_single ν₀]
      · rw [← hk]
      · intro ν hν hne
        have hν_le : 2 * ν ≤ A.card := by have := Finset.mem_range.mp hν; omega
        exact horth (by omega)
      · intro hnot; exact (hnot hν₀).elim
    exact hP_eq.trans hQ_eq.symm
  · push Not at hex
    have hP0 : liftOp E (Spin.spinProj A k) = 0 := by
      rw [hP_exp]
      exact Finset.sum_eq_zero fun μ hμ => horth (Ne.symm (hex μ hμ))
    have hQ0 : Spin.spinProj A' k = 0 := by
      rw [hQ_exp]
      exact Finset.sum_eq_zero fun ν hν => horth (hex ν hν)
    exact hP0.trans hQ0.symm

private lemma liftOp_mulVec (E : Finset V) (P : Spin.Op ↥E) (v : Spin.Cfg ↥E → ℂ)
    (σ : Spin.Cfg V) :
    (liftOp E P *ᵥ (fun τ : Spin.Cfg V => v (fun y : ↥E => τ y.1))) σ =
      (P *ᵥ v) (fun y : ↥E => σ y.1) := by
  change (∑ τ : Spin.Cfg V, liftOp E P σ τ * v (fun y => τ y.1)) =
    ∑ τ_E : Spin.Cfg ↥E, P (fun y => σ y.1) τ_E * v τ_E
  have hrw : (∑ τ : Spin.Cfg V, liftOp E P σ τ * v (fun y => τ y.1)) =
      ∑ τ ∈ Finset.univ.filter (fun τ : Spin.Cfg V => ∀ z, z ∉ E → σ z = τ z),
        P (fun y => σ y.1) (fun y => τ y.1) * v (fun y => τ y.1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [liftOp, Matrix.of_apply]
    by_cases h : ∀ z, z ∉ E → σ z = τ z
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, zero_mul, ite_eq_right h]
  rw [hrw]
  refine Finset.sum_nbij' (fun τ : Spin.Cfg V => fun y : ↥E => τ y.1) (spliceCfg E σ)
    ?_ ?_ ?_ ?_ ?_
  · intro τ _; exact Finset.mem_univ _
  · intro τ_E _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun z hz => (spliceCfg_outside E σ τ_E hz).symm⟩
  · intro τ hτ
    funext z
    by_cases hz : z ∈ E
    · simp [spliceCfg, hz]
    · simp [spliceCfg, hz, ((Finset.mem_filter.mp hτ).2 z hz).symm]
  · intro τ_E _; exact spliceCfg_restrict E σ τ_E
  · intro τ _; rfl

/-- Exact intertwining of `Spin.cellVec` under the subtype inclusion `↥E ↪ V`. -/
theorem cellVec_embed (E : Finset V) (A : Finset ↥E) (p : Spin.Label ↥E) (σ : Spin.Cfg V) :
    Spin.cellVec (A.map ⟨Subtype.val, Subtype.val_injective⟩)
        (p.1, p.2.map ⟨Subtype.val, Subtype.val_injective⟩) σ =
      Spin.cellVec A p (fun y : ↥E => σ y.1) := by
  have hp_iff :
      (p.2.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
          A.map ⟨Subtype.val, Subtype.val_injective⟩ ∧
        2 * (p.2.map ⟨Subtype.val, Subtype.val_injective⟩).card ≤
          (A.map ⟨Subtype.val, Subtype.val_injective⟩).card) ↔
      (p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card) := by
    simp
  have hprod : (fun τ : Spin.Cfg V =>
        Spin.prodVec (A.map ⟨Subtype.val, Subtype.val_injective⟩) (Spin.dirVec p.1)
          (p.2.map ⟨Subtype.val, Subtype.val_injective⟩) τ) =
      fun τ : Spin.Cfg V =>
        Spin.prodVec A (Spin.dirVec p.1) p.2 (fun y : ↥E => τ y.1) := by
    funext τ
    unfold Spin.prodVec Spin.flipVec
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun y _ => ?_
    dsimp only [Function.Embedding.coeFn_mk]
    have hmem : (y.1 ∈ p.2.map ⟨Subtype.val, Subtype.val_injective⟩) ↔ y ∈ p.2 :=
      Finset.mem_map' ⟨Subtype.val, Subtype.val_injective⟩
    by_cases hy : y ∈ p.2
    · rw [ite_eq_left (hmem.mpr hy), ite_eq_left hy]
    · rw [ite_eq_right (mt hmem.mp hy), ite_eq_right hy]
  unfold Spin.cellVec
  by_cases hp : p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card
  · rw [ite_eq_left (hp_iff.mpr hp), ite_eq_left hp]
    simp only [Finset.card_map, Pi.smul_apply, smul_eq_mul]
    congr 1
    change (Spin.spinProj (A.map ⟨Subtype.val, Subtype.val_injective⟩)
          (A.card - 2 * p.2.card) *ᵥ
        (fun τ => Spin.prodVec (A.map ⟨Subtype.val, Subtype.val_injective⟩)
          (Spin.dirVec p.1) (p.2.map ⟨Subtype.val, Subtype.val_injective⟩) τ)) σ = _
    rw [← liftOp_spinProj E A (A.card - 2 * p.2.card), hprod]
    exact liftOp_mulVec E _ _ σ
  · rw [ite_eq_right (mt hp_iff.mp hp), ite_eq_right hp]; rfl

end LiftCellVec

/-! ## Section 3: Exact measure and observable bridge from `JointState.Side` to `ReadCells.setup` -/

section SideToSetupBridge

private lemma pauliPair_eq_of_unnorm_eq {d : Dim} {L : ℕ} [NeZero L]
    (s : SignRule (Sites d L)) {E₁ E₂ : Region d L} (hE : E₁ = E₂)
    {χ₁ χ₂ : Sites d L → Spinor} (hχ : χ₁ = χ₂)
    (hχ₁ : ∀ x, ∑ i, ‖χ₁ x i‖ ^ 2 = 1) (hχ₂ : ∀ x, ∑ i, ‖χ₂ x i‖ ^ 2 = 1)
    {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂]
    {F₁ : α₁ → Finset (Sites d L) → ℂ} {F₂ : α₂ → Finset (Sites d L) → ℂ}
    (hw : holeWeight F₁ = holeWeight F₂)
    (hΓ : unnormHoleGamma s E₁ χ₁ F₁ = unnormHoleGamma s E₂ χ₂ F₂) :
    pauliPair s E₁ χ₁ hχ₁ F₁ = pauliPair s E₂ χ₂ hχ₂ F₂ := by
  subst hE; subst hχ
  have hnorm : normHoleGamma s E₁ χ₁ F₁ = normHoleGamma s E₁ χ₁ F₂ := by
    unfold normHoleGamma; rw [hw, hΓ]
  have hsub : (⟨normHoleGamma s E₁ χ₁ F₁, normHoleGamma_posSemidef s E₁ χ₁ F₁⟩ :
      {M : Kernel d L // M.PosSemidef}) =
    ⟨normHoleGamma s E₁ χ₁ F₂, normHoleGamma_posSemidef s E₁ χ₁ F₂⟩ := Subtype.ext hnorm
  have hF : Classical.choose (posSemidef_exists_herm_sqrt' (normHoleGamma_posSemidef s E₁ χ₁ F₁)) =
      Classical.choose (posSemidef_exists_herm_sqrt' (normHoleGamma_posSemidef s E₁ χ₁ F₂)) :=
    congrArg (fun M : {M : Kernel d L // M.PosSemidef} =>
      Classical.choose (posSemidef_exists_herm_sqrt' M.2)) hsub
  unfold pauliPair
  congr 1

def castReadOutcome {d : Dim} {L : ℕ} {τ : ℝ}
    {P₁ P₂ : Finset (Region d L)} (h : P₁ = P₂) :
    Reading.ReadOutcome d L τ P₁ ≃ Reading.ReadOutcome d L τ P₂ :=
  Equiv.arrowCongr (Equiv.subtypeEquivRight fun D => by rw [h]) (Equiv.refl _)

private lemma readWave_castReadOutcome {d : Dim} {L : ℕ} [NeZero L] {τ : ℝ}
    {P₁ P₂ : Finset (Region d L)} (h : P₁ = P₂)
    (s : Reading.ReadOutcome d L τ P₁) {H : Type} [NormedAddCommGroup H] [Module ℝ H]
    (f : TJConf (Sites d L) → H) :
    Reading.readWave d τ P₂ (castReadOutcome h s) f = Reading.readWave d τ P₁ s f := by
  subst h; rfl

private lemma measurableEmbedding_of_leftInverse {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {g : β → α}
    (hf : Measurable f) (hg : Measurable g)
    (hinv : Function.LeftInverse g f) (hrange : MeasurableSet (Set.range f)) :
    MeasurableEmbedding f where
  injective := hinv.injective
  measurable := hf
  measurableSet_image' s hs := by
    have heq : f '' s = Set.range f ∩ g ⁻¹' s := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, rfl⟩, by simpa only [Set.mem_preimage, hinv x] using hx⟩
      · rintro ⟨⟨x, rfl⟩, hy⟩
        exact ⟨x, by simpa only [Set.mem_preimage, hinv x] using hy, rfl⟩
    rw [heq]
    exact hrange.inter (hg hs)

variable {d : Dim} {L l : ℕ} [NeZero L]

/-- Embed a single cell spin label from `↥E` into `Sites d L`. -/
def embedCellLabel (E : Region d L) (p : Spin.Label ↥E) : Spin.Label (Sites d L) :=
  (p.1, p.2.map ⟨Subtype.val, Subtype.val_injective⟩)

private def retractCellLabel (E : Region d L) (p : Spin.Label (Sites d L)) : Spin.Label ↥E :=
  (p.1, Finset.univ.filter fun y : ↥E => y.1 ∈ p.2)

omit [NeZero L] in
private lemma retractCellLabel_embedCellLabel (E : Region d L) (p : Spin.Label ↥E) :
    retractCellLabel E (embedCellLabel E p) = p := by
  rcases p with ⟨z, B⟩
  refine Prod.ext rfl ?_
  ext y
  simp [retractCellLabel, embedCellLabel]

omit [NeZero L] in
private lemma range_embedCellLabel (E : Region d L) :
    Set.range (embedCellLabel E) = Set.univ ×ˢ {B : Finset (Sites d L) | B ⊆ E} := by
  ext ⟨z, B⟩
  simp only [Set.mem_range, embedCellLabel, Prod.mk.injEq, Set.mem_prod, Set.mem_univ,
    true_and, Set.mem_ofPred]
  constructor
  · rintro ⟨⟨z₀, B₀⟩, rfl, rfl⟩
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact y.2
  · intro hBE
    refine ⟨(z, Finset.univ.filter fun y : ↥E => y.1 ∈ B), rfl, ?_⟩
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨y, hyB, hyx⟩ => hyx ▸ hyB, fun hxB => ⟨⟨x, hBE hxB⟩, hxB, rfl⟩⟩

private lemma map_embedCellLabel_labelMeasure (E : Region d L) :
    (Spin.labelMeasure ↥E).map (embedCellLabel E) =
      (Spin.labelMeasure (Sites d L)).restrict (Set.range (embedCellLabel E)) := by
  let embF : Finset ↥E → Finset (Sites d L) := Finset.map ⟨Subtype.val, Subtype.val_injective⟩
  have hemb_inj : Function.Injective embF :=
    Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩
  have hm_embF : Measurable embF := measurable_of_countable _
  have hfin_map : IsFiniteMeasure ((Measure.count : Measure (Finset ↥E)).map embF) :=
    Measure.isFiniteMeasure_map Measure.count embF
  have hcnt_map : (Measure.count : Measure (Finset ↥E)).map embF =
      (Measure.count : Measure (Finset (Sites d L))).restrict (Set.range embF) := by
    ext s hs
    rw [Measure.map_apply hm_embF hs,
      Measure.restrict_apply hs,
      Measure.count_apply (hm_embF hs),
      Measure.count_apply (hs.inter (Set.Countable.measurableSet (Set.to_countable _))),
      ← hemb_inj.encard_image (embF ⁻¹' s), Set.image_preimage_eq_inter_range]
  have hrange_prod : Set.range (embedCellLabel E) = Set.univ ×ˢ Set.range embF := by
    ext ⟨z, B⟩
    simp only [Set.mem_range, embedCellLabel, Prod.mk.injEq, Set.mem_prod, Set.mem_univ, true_and]
    constructor
    · rintro ⟨⟨z₀, B₀⟩, rfl, rfl⟩; exact ⟨B₀, rfl⟩
    · rintro ⟨B₀, rfl⟩; exact ⟨(z, B₀), rfl, rfl⟩
  have heq_map : embedCellLabel E = Prod.map id embF := by
    funext ⟨z, B⟩; rfl
  unfold Spin.labelMeasure
  rw [hrange_prod, heq_map, ← Measure.map_prod_map Spin.dirMeasure Measure.count measurable_id hm_embF,
    Measure.map_id, hcnt_map, ← Measure.prod_restrict, Measure.restrict_univ]

section FixedExterior

variable {W : Region d L} {τ : ℝ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

lemma extFamily_mem (A : SpinMeasurementSetup.ReadCells d L ι)
    (B_ext : JointState.ExteriorBoxes l W)
    (hfam : B_ext.family = A.P.filter fun D => A.tag D ∈ A.extCells)
    (D : ↥B_ext.family) :
    D.1 ∈ A.P ∧ A.tag D.1 ∈ A.extCells := by
  have h : D.1 ∈ A.P.filter fun D => A.tag D ∈ A.extCells := by
    rw [← hfam]; exact D.2
  exact Finset.mem_filter.mp h

/-- Cell-index equivalence `↥B_ext.family ≃ {c : ι // c ∈ A.extCells}` when `A.tag` is bijective
on `↥A.P` and `B_ext.family` is the `extCells` filter of `A.P`. -/
def extFamilyEquiv (A : SpinMeasurementSetup.ReadCells d L ι)
    (htag : Function.Bijective (fun D : ↥A.P => A.tag D.1))
    (B_ext : JointState.ExteriorBoxes l W)
    (hfam : B_ext.family = A.P.filter fun D => A.tag D ∈ A.extCells) :
    ↥B_ext.family ≃ {c : ι // c ∈ A.extCells} where
  toFun D := ⟨A.tag D.1, (extFamily_mem A B_ext hfam D).2⟩
  invFun c :=
    ⟨((Equiv.ofBijective (fun D : ↥A.P => A.tag D.1) htag).symm c.1).1, by
      rw [hfam]
      refine Finset.mem_filter.mpr
        ⟨((Equiv.ofBijective (fun D : ↥A.P => A.tag D.1) htag).symm c.1).2, ?_⟩
      have h1 : A.tag ((Equiv.ofBijective (fun D : ↥A.P => A.tag D.1) htag).symm c.1).1 = c.1 :=
        (Equiv.ofBijective (fun D : ↥A.P => A.tag D.1) htag).apply_symm_apply c.1
      rw [h1]; exact c.2⟩
  left_inv D := by
    apply Subtype.ext
    exact congrArg (Subtype.val : ↥A.P → Region d L)
      ((Equiv.ofBijective (fun D : ↥A.P => A.tag D.1) htag).symm_apply_apply
        ⟨D.1, (extFamily_mem A B_ext hfam D).1⟩)
  right_inv c :=
    Subtype.ext ((Equiv.ofBijective (fun D : ↥A.P => A.tag D.1) htag).apply_symm_apply c.1)

lemma extFamilyEquiv_index_val (A : SpinMeasurementSetup.ReadCells d L ι)
    (htag : Function.Bijective (fun D : ↥A.P => A.tag D.1))
    (B_ext : JointState.ExteriorBoxes l W)
    (hfam : B_ext.family = A.P.filter fun D => A.tag D ∈ A.extCells)
    (x : ↥Wᶜ) :
    (extFamilyEquiv A htag B_ext hfam (B_ext.index x)).1 = A.cell x.1 := by
  have hxD : x.1 ∈ (B_ext.index x).1 := (B_ext.index_eq x (B_ext.index x)).mp rfl
  have hDP : (B_ext.index x).1 ∈ A.P :=
    (Finset.mem_filter.mp (by rw [← hfam]; exact (B_ext.index x).2)).1
  exact (A.fiber _ hDP x.1).mp hxD

/-- Embedding of `JointState.ReadSpace W τ B_ext.family ↥B_ext.family` into
`(A.setup hτ ψ).LocLabel`. -/
def embedLocLabel (A : SpinMeasurementSetup.ReadCells d L ι)
    (htag : Function.Bijective (fun D : ↥A.P => A.tag D.1))
    (B_ext : JointState.ExteriorBoxes l W)
    (hfam : B_ext.family = A.P.filter fun D => A.tag D ∈ A.extCells)
    (hτ : 0 < τ) (ψ : κ → Amp (Sites d L))
    (ω : JointState.ReadSpace W τ B_ext.family ↥B_ext.family) :
    (A.setup hτ ψ).LocLabel :=
  ((Reading.readSideEquiv τ A.P (fun D => A.tag D ∈ A.extCells)).symm
      (castReadOutcome hfam ω.1),
   fun c => embedCellLabel Wᶜ (ω.2 ((extFamilyEquiv A htag B_ext hfam).symm c)))

private lemma measurableEmbedding_and_map_embedLocLabel
    (A : SpinMeasurementSetup.ReadCells d L ι)
    (htag : Function.Bijective (fun D : ↥A.P => A.tag D.1))
    (B_ext : JointState.ExteriorBoxes l W)
    (hfam : B_ext.family = A.P.filter fun D => A.tag D ∈ A.extCells)
    (hτ : 0 < τ) (ψ : κ → Amp (Sites d L)) :
    let M := A.setup hτ ψ
    let Φ := embedLocLabel A htag B_ext hfam hτ ψ
    MeasurableEmbedding Φ ∧
      Set.range Φ = {σ' : M.LocLabel | ∀ c : M.CellsE, (σ'.2 c).2 ⊆ Wᶜ} ∧
      (JointState.readMeasure W τ B_ext.family ↥B_ext.family).map Φ =
        M.locMeasure.restrict (Set.range Φ) := by
  dsimp only
  let M := A.setup hτ ψ
  let Φ := embedLocLabel A htag B_ext hfam hτ ψ
  let eR : Reading.ReadOutcome d L τ B_ext.family ≃ (M.ReadE → ZMod M.N) :=
    (castReadOutcome hfam).trans
      (Reading.readSideEquiv τ A.P (fun D => A.tag D ∈ A.extCells)).symm
  let eC : ↥B_ext.family ≃ M.CellsE := extFamilyEquiv A htag B_ext hfam
  let Ψ : M.LocLabel → JointState.ReadSpace W τ B_ext.family ↥B_ext.family :=
    fun σ' => (eR.symm σ'.1, fun D => retractCellLabel Wᶜ (σ'.2 (eC D)))
  have hm_map_sub :
      Measurable (Finset.map ⟨Subtype.val, Subtype.val_injective⟩ :
        Finset ↥Wᶜ → Finset (Sites d L)) :=
    measurable_of_countable _
  have hm_filt_sub :
      Measurable (fun B : Finset (Sites d L) => Finset.univ.filter fun y : ↥Wᶜ => y.1 ∈ B) :=
    measurable_of_countable _
  have hm_emb : Measurable (embedCellLabel Wᶜ) :=
    measurable_fst.prodMk (hm_map_sub.comp measurable_snd)
  have hm_ret : Measurable (retractCellLabel Wᶜ) :=
    measurable_fst.prodMk (hm_filt_sub.comp measurable_snd)
  have hm_eR : Measurable eR := measurable_of_countable _
  have hm_eR_symm : Measurable eR.symm := measurable_of_countable _
  let Φ₂ : (↥B_ext.family → Spin.Label ↥Wᶜ) → (M.CellsE → Spin.Label (Sites d L)) :=
    fun ω₂ c => embedCellLabel Wᶜ (ω₂ (eC.symm c))
  let Ψ₂ : (M.CellsE → Spin.Label (Sites d L)) → (↥B_ext.family → Spin.Label ↥Wᶜ) :=
    fun ω' D => retractCellLabel Wᶜ (ω' (eC D))
  have hm_Φ₂ : Measurable Φ₂ :=
    Measurable.of_eval fun c => hm_emb.comp (measurable_pi_apply (eC.symm c))
  have hm_Ψ₂ : Measurable Ψ₂ :=
    Measurable.of_eval fun D => hm_ret.comp (measurable_pi_apply (eC D))
  have hΦ_prod : Φ = Prod.map eR Φ₂ := by
    funext ⟨s, ω₂⟩
    rfl
  have hm_Φ : Measurable Φ := by
    rw [hΦ_prod]
    exact (hm_eR.comp measurable_fst).prodMk (hm_Φ₂.comp measurable_snd)
  have hm_Ψ : Measurable Ψ := (hm_eR_symm.comp measurable_fst).prodMk (hm_Ψ₂.comp measurable_snd)
  have hleft : Function.LeftInverse Ψ Φ := by
    rintro ⟨s, ω₂⟩
    refine Prod.ext (eR.symm_apply_apply s) (funext fun D => ?_)
    exact (congrArg (fun x => retractCellLabel Wᶜ (embedCellLabel Wᶜ (ω₂ x)))
      ((extFamilyEquiv A htag B_ext hfam).symm_apply_apply D)).trans
      (retractCellLabel_embedCellLabel Wᶜ (ω₂ D))
  have hrange_Φ₂ : Set.range Φ₂ =
      Set.univ.pi (fun _ : M.CellsE => Set.range (embedCellLabel Wᶜ)) := by
    ext ω'
    simp only [Set.mem_range, Φ₂, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨ω₂, rfl⟩ c
      exact ⟨ω₂ (eC.symm c), rfl⟩
    · intro hc
      choose p hp using hc
      refine ⟨fun D => p (eC D), funext fun c => ?_⟩
      simpa only [eC.apply_symm_apply] using hp c
  have hrange_eq : Set.range Φ = {σ' : M.LocLabel | ∀ c : M.CellsE, (σ'.2 c).2 ⊆ Wᶜ} := by
    ext ⟨s', ω'⟩
    change (∃ ω : JointState.ReadSpace W τ B_ext.family ↥B_ext.family,
        (eR ω.1, Φ₂ ω.2) = (s', ω')) ↔ ∀ c : M.CellsE, (ω' c).2 ⊆ Wᶜ
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨⟨s, ω₂⟩, _, rfl⟩ c
      have hmem : embedCellLabel Wᶜ (ω₂ (eC.symm c)) ∈ Set.range (embedCellLabel Wᶜ) :=
        ⟨_, rfl⟩
      rw [range_embedCellLabel Wᶜ] at hmem
      exact hmem.2
    · intro hc
      have hω' : ω' ∈ Set.range Φ₂ := by
        rw [hrange_Φ₂]
        intro c _
        rw [range_embedCellLabel Wᶜ]
        exact ⟨trivial, hc c⟩
      obtain ⟨ω₂, rfl⟩ := hω'
      exact ⟨(eR.symm s', ω₂), eR.apply_symm_apply s', rfl⟩
  have hrange_prod : Set.range Φ = Set.univ ×ˢ Set.range Φ₂ := by
    rw [hrange_eq, hrange_Φ₂]
    ext ⟨s', ω'⟩
    simp [range_embedCellLabel Wᶜ]
  have hm_range_cell : MeasurableSet (Set.range (embedCellLabel Wᶜ)) := by
    rw [range_embedCellLabel Wᶜ]
    exact MeasurableSet.univ.prod (Set.Countable.measurableSet (Set.to_countable _))
  have hm_range_Φ₂ : MeasurableSet (Set.range Φ₂) := by
    rw [hrange_Φ₂]
    exact MeasurableSet.univ_pi fun _ => hm_range_cell
  have hm_range_Φ : MeasurableSet (Set.range Φ) := by
    rw [hrange_prod]
    exact MeasurableSet.univ.prod hm_range_Φ₂
  have hME : MeasurableEmbedding Φ :=
    measurableEmbedding_of_leftInverse hm_Φ hm_Ψ hleft hm_range_Φ
  -- Compute `(readMeasure ...).map Φ`.
  have hcnt_eR : (Measure.count : Measure (Reading.ReadOutcome d L τ B_ext.family)).map eR =
      (Measure.count : Measure (M.ReadE → ZMod M.N)) := by
    ext s hs
    rw [Measure.map_apply hm_eR hs, Measure.count_apply (hm_eR hs),
      Measure.count_apply hs, ← eR.injective.encard_image (eR ⁻¹' s),
      Set.image_preimage_eq s eR.surjective]
  have hfin_cell : SigmaFinite ((Spin.labelMeasure ↥Wᶜ).map (embedCellLabel Wᶜ)) := by
    rw [map_embedCellLabel_labelMeasure Wᶜ]
    infer_instance
  have hfin_part : IsFiniteMeasure (JointState.partialLabelMeasure W ↥B_ext.family) := by
    unfold JointState.partialLabelMeasure
    infer_instance
  let mapPiEmb : (M.CellsE → Spin.Label ↥Wᶜ) → (M.CellsE → Spin.Label (Sites d L)) :=
    fun x c => embedCellLabel Wᶜ (x c)
  have hm_mapPiEmb : Measurable mapPiEmb :=
    Measurable.of_eval fun c => hm_emb.comp (measurable_pi_apply c)
  have hΦ₂_comp : Φ₂ =
      mapPiEmb ∘ MeasurableEquiv.piCongrLeft (fun _ : M.CellsE => Spin.Label ↥Wᶜ) eC := by
    funext ω₂ c
    simp [Φ₂, mapPiEmb, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hmap_Φ₂ : (JointState.partialLabelMeasure W ↥B_ext.family).map Φ₂ =
      (Body.allMeasure (Sites d L) M.CellsE).restrict (Set.range Φ₂) := by
    change (Measure.pi (fun _ : ↥B_ext.family => Spin.labelMeasure ↥Wᶜ)).map Φ₂ =
      (Measure.pi (fun _ : M.CellsE => Spin.labelMeasure (Sites d L))).restrict (Set.range Φ₂)
    conv_lhs => rw [hΦ₂_comp]
    rw [← Measure.map_map hm_mapPiEmb (MeasurableEquiv.piCongrLeft _ eC).measurable,
      Measure.pi_map_piCongrLeft eC (μ := fun _ : M.CellsE => Spin.labelMeasure ↥Wᶜ)]
    dsimp only [mapPiEmb]
    rw [Measure.pi_map_pi (fun _ => hm_emb.aemeasurable)]
    simp_rw [map_embedCellLabel_labelMeasure Wᶜ]
    rw [hrange_Φ₂, Measure.restrict_pi_pi]
  have hmap_Φ : (JointState.readMeasure W τ B_ext.family ↥B_ext.family).map Φ =
      M.locMeasure.restrict (Set.range Φ) := by
    unfold JointState.readMeasure SpinMeasurementSetup.locMeasure
    rw [hrange_prod, hΦ_prod, ← Measure.map_prod_map Measure.count _ hm_eR hm_Φ₂,
      hcnt_eR, hmap_Φ₂, ← Measure.prod_restrict, Measure.restrict_univ]
  exact ⟨hME, hrange_eq, hmap_Φ⟩

private lemma locWeight_eq_zero_outside_range
    (A : SpinMeasurementSetup.ReadCells d L ι)
    (htag : Function.Bijective (fun D : ↥A.P => A.tag D.1))
    (B_ext : JointState.ExteriorBoxes l W)
    (hE : A.extRegion = Wᶜ)
    (hfam : B_ext.family = A.P.filter fun D => A.tag D ∈ A.extCells)
    (hτ : 0 < τ) (ψ : κ → Amp (Sites d L))
    {σ' : (A.setup hτ ψ).LocLabel}
    (hnot : σ' ∉ Set.range (embedLocLabel A htag B_ext hfam hτ ψ)) :
    (A.setup hτ ψ).locWeight σ' = 0 := by
  let M := A.setup hτ ψ
  have hrange := (measurableEmbedding_and_map_embedLocLabel A htag B_ext hfam hτ ψ).2.1
  rw [hrange, Set.mem_ofPred] at hnot
  push Not at hnot
  obtain ⟨c₀, hc₀⟩ := hnot
  unfold SpinMeasurementSetup.locWeight holeWeight SpinMeasurementSetup.locAmp
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun X _ => ?_
  suffices h0 : locHoleAmp M.cell M.E M.cellsE σ'.2 (M.postReadE σ'.1 p.1) p.2 X = 0 by
    rw [h0]; simp
  unfold locHoleAmp
  split_ifs with hE0
  · refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hσ
    · have hv0 : vecE M.cell M.cellsE X σ'.2 σ = 0 := by
        unfold vecE
        refine Finset.prod_eq_zero (Finset.mem_univ c₀) ?_
        have hnsub : ¬((σ'.2 c₀).2 ⊆ Body.cellSites M.cell X c₀.1) := by
          intro hsub
          apply hc₀
          intro z hz
          have hz_cell : A.cell z = c₀.1 := (Finset.mem_filter.mp (hsub hz)).2.1
          have hzE : z ∈ A.extRegion :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_cell ▸ c₀.2⟩
          rwa [hE] at hzE
        unfold Spin.cellVec
        rw [ite_eq_right (fun h => hnsub h.1)]
        rfl
      rw [hv0, map_zero, zero_mul]
    · rfl
  · rfl

private def cfgInOf (W : Region d L) (ζ : TJConf ↥W) : Spin.Cfg (Sites d L) :=
  fun z => if hz : z ∈ W then (ζ ⟨z, hz⟩).getD 0 else 0

private def joinHoleSet (W : Region d L) (ζ : TJConf ↥W) (Y : Finset ↥Wᶜ) :
    Finset (Sites d L) :=
  Tensor.joinS (JointState.regionEquiv W) (holes ζ) Y

private lemma cfgInOf_dummy (W : Region d L) (ζ : TJConf ↥W) (Y : Finset ↥Wᶜ) :
    ∀ z ∈ Wᶜ ∪ joinHoleSet W ζ Y, cfgInOf W ζ z = 0 := by
  intro z hz
  rcases Finset.mem_union.mp hz with hzWc | hzX
  · have hnotW : z ∉ W := Finset.mem_compl.mp hzWc
    simp [cfgInOf, hnotW]
  · by_cases hzW : z ∈ W
    · have hu_eq : JointState.regionEquiv W (Sum.inl ⟨z, hzW⟩) = z := rfl
      rw [← hu_eq] at hzX
      have hu_holes : (⟨z, hzW⟩ : ↥W) ∈ holes ζ :=
        (Tensor.inl_mem_joinS (JointState.regionEquiv W)).mp hzX
      have hnone : ζ ⟨z, hzW⟩ = none := (Finset.mem_filter.mp hu_holes).2
      simp [cfgInOf, hzW, hnone]
    · simp [cfgInOf, hzW]

private def mkInTJ (W : Region d L) (τ_I : Spin.Cfg (Sites d L)) (X : Finset (Sites d L)) :
    TJConf ↥W :=
  fun u => if u.1 ∈ X then none else some (τ_I u.1)

private def projOut (W : Region d L) (X : Finset (Sites d L)) : Finset ↥Wᶜ :=
  Finset.univ.filter fun y : ↥Wᶜ => y.1 ∈ X

private lemma mkInTJ_cfgInOf (W : Region d L) (ζ : TJConf ↥W) (Y : Finset ↥Wᶜ) :
    mkInTJ W (cfgInOf W ζ) (joinHoleSet W ζ Y) = ζ := by
  funext u
  have hu_eq : JointState.regionEquiv W (Sum.inl u) = u.1 := rfl
  have hmem : u.1 ∈ joinHoleSet W ζ Y ↔ u ∈ holes ζ := by
    conv_lhs => rw [← hu_eq]
    exact Tensor.inl_mem_joinS (JointState.regionEquiv W)
  unfold mkInTJ
  by_cases hu : u ∈ holes ζ
  · rw [ite_eq_left (hmem.mpr hu)]
    exact ((Finset.mem_filter.mp hu).2).symm
  · rw [ite_eq_right (mt hmem.mp hu)]
    have hne : ζ u ≠ none := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
    simp [cfgInOf, u.2, hb]

private lemma projOut_joinHoleSet (W : Region d L) (ζ : TJConf ↥W) (Y : Finset ↥Wᶜ) :
    projOut W (joinHoleSet W ζ Y) = Y := by
  ext y
  have hy_eq : JointState.regionEquiv W (Sum.inr y) = y.1 := rfl
  unfold projOut
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  conv_lhs => rw [← hy_eq]
  exact Tensor.inr_mem_joinS (JointState.regionEquiv W)

private lemma cfgInOf_mkInTJ (W : Region d L) {τ_I : Spin.Cfg (Sites d L)}
    {X : Finset (Sites d L)} (h0 : ∀ z ∈ Wᶜ ∪ X, τ_I z = 0) :
    cfgInOf W (mkInTJ W τ_I X) = τ_I := by
  funext z
  unfold cfgInOf mkInTJ
  by_cases hzW : z ∈ W
  · rw [dite_eq_left hzW]
    by_cases hzX : z ∈ X
    · simp [hzX, h0 z (Finset.mem_union_right _ hzX)]
    · simp [hzX]
  · rw [dite_eq_right hzW]
    exact (h0 z (Finset.mem_union_left _ (Finset.mem_compl.mpr hzW))).symm

private lemma joinHoleSet_mkInTJ (W : Region d L) (τ_I : Spin.Cfg (Sites d L))
    (X : Finset (Sites d L)) :
    joinHoleSet W (mkInTJ W τ_I X) (projOut W X) = X := by
  unfold joinHoleSet
  refine Tensor.ext_split (JointState.regionEquiv W) (fun u => ?_) (fun y => ?_)
  · rw [Tensor.inl_mem_joinS]
    simp [holes, mkInTJ, JointState.regionEquiv]
  · rw [Tensor.inr_mem_joinS]
    simp [projOut, JointState.regionEquiv]

private lemma locHoleAmp_eq_gauge_mul_side_f
    (A : SpinMeasurementSetup.ReadCells d L ι)
    (htag : Function.Bijective (fun D : ↥A.P => A.tag D.1))
    (B_ext : JointState.ExteriorBoxes l W)
    (hE : A.extRegion = Wᶜ)
    (hfam : B_ext.family = A.P.filter fun D => A.tag D ∈ A.extCells)
    (hτ : 0 < τ)
    {f : TJConf (Sites d L) → EuclideanSpace ℂ κ} (hf : nsq f = 1)
    (ω : JointState.ReadSpace W τ B_ext.family ↥B_ext.family)
    (k : κ) (ζ : TJConf ↥W) (Y : Finset ↥Wᶜ) :
    let M := A.setup hτ (JointState.coordAmp f)
    let σ' := embedLocLabel A htag B_ext hfam hτ (JointState.coordAmp f) ω
    let s_side := B_ext.side τ hf
    let X := joinHoleSet W ζ Y
    locHoleAmp M.cell M.E M.cellsE σ'.2 (M.postReadE σ'.1 k) (cfgInOf W ζ) X =
      (JointState.pairGauge (stdSign (Sites d L)) (JointState.regionGlueSign W) X : ℂ) *
        s_side.f ω k ζ Y := by
  dsimp only
  let M := A.setup hτ (JointState.coordAmp f)
  let σ' := embedLocLabel A htag B_ext hfam hτ (JointState.coordAmp f) ω
  let s_side := B_ext.side τ hf
  let X := joinHoleSet W ζ Y
  have hME : M.E = Wᶜ := hE
  have hpost : ∀ η : TJConf (Sites d L),
      M.postReadE σ'.1 k η = Reading.readWave d τ B_ext.family ω.1 f η k := by
    intro η
    have hp := A.postReadE_eq hτ (JointState.coordAmp f) σ'.1 k
    have h1 := congrFun hp η
    dsimp only [σ', embedLocLabel] at h1
    rw [Equiv.apply_symm_apply] at h1
    have h2 : Reading.readWave d τ (A.P.filter fun D => A.tag D ∈ A.extCells)
          (castReadOutcome hfam ω.1) (JointState.coordAmp f k).ofLp η =
        Reading.readWave d τ B_ext.family ω.1 (JointState.coordAmp f k).ofLp η :=
      congrFun (readWave_castReadOutcome hfam ω.1 (JointState.coordAmp f k).ofLp) η
    have h3 : (LocalReading.smoothOp τ B_ext.family ω.1 (JointState.coordAmp f k)).ofLp η =
        Reading.readWave d τ B_ext.family ω.1 (JointState.coordAmp f k).ofLp η :=
      congrFun (LocalReading.smoothOp_apply τ B_ext.family ω.1 (JointState.coordAmp f k)) η
    have h4 : (JointState.coordAmp (Reading.readWave d τ B_ext.family ω.1 f) k).ofLp η =
        (LocalReading.smoothOp τ B_ext.family ω.1 (JointState.coordAmp f k)).ofLp η :=
      congrFun (congrArg WithLp.ofLp (JointState.coordAmp_readWave f ω.1 k)) η
    exact (h1.trans h2).trans (h3.symm.trans h4.symm)
  have hE0 : ∀ z ∈ M.E, cfgInOf W ζ z = 0 := fun z hz =>
    cfgInOf_dummy W ζ Y z (Finset.mem_union_left _ (hME ▸ hz))
  unfold locHoleAmp
  rw [ite_eq_left hE0]
  have hrw : (∑ σ : Spin.Cfg (Sites d L),
      if ∀ z, z ∉ M.E → σ z = cfgInOf W ζ z then
        conj (vecE M.cell M.cellsE X σ'.2 σ) * toHoleCfg X (M.postReadE σ'.1 k) σ
      else 0) =
    ∑ σ ∈ Finset.univ.filter (fun σ : Spin.Cfg (Sites d L) =>
        ∀ z, z ∉ Wᶜ → σ z = cfgInOf W ζ z),
      conj (vecE M.cell M.cellsE X σ'.2 σ) * toHoleCfg X (M.postReadE σ'.1 k) σ := by
    rw [hME, Finset.sum_filter]
  rw [hrw]
  change _ = (JointState.pairGauge (stdSign (Sites d L)) (JointState.regionGlueSign W) X : ℂ) *
    Body.ampl B_ext.index Y ω.2
      (holeVec (JointState.partialSliceWave W (Reading.readWave d τ B_ext.family ω.1 f) k ζ) Y)
  unfold Body.ampl
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun σ : Spin.Cfg (Sites d L) => fun y : ↥Wᶜ => σ y.1)
    (spliceCfg Wᶜ (cfgInOf W ζ)) ?_ ?_ ?_ ?_ ?_
  · intro σ _; exact Finset.mem_univ _
  · intro σ_E _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun z hz => spliceCfg_outside Wᶜ (cfgInOf W ζ) σ_E hz⟩
  · intro σ hσ
    funext z
    by_cases hz : z ∈ Wᶜ
    · simp [spliceCfg, hz]
    · simp [spliceCfg, hz, ((Finset.mem_filter.mp hσ).2 z hz).symm]
  · intro σ_E _; exact spliceCfg_restrict Wᶜ (cfgInOf W ζ) σ_E
  · intro σ hσ
    let σ_E : Spin.Cfg ↥Wᶜ := fun y => σ y.1
    have hσ_out : ∀ z, z ∉ Wᶜ → σ z = cfgInOf W ζ z := (Finset.mem_filter.mp hσ).2
    let eC : ↥B_ext.family ≃ {c : ι // c ∈ A.extCells} := extFamilyEquiv A htag B_ext hfam
    have hvec : vecE M.cell M.cellsE X σ'.2 σ =
        ∏ D : ↥B_ext.family, Spin.cellVec (Body.cellSites B_ext.index Y D) (ω.2 D) σ_E := by
      unfold vecE
      change (∏ c : {c : ι // c ∈ A.extCells},
          Spin.cellVec (Body.cellSites A.cell X c.1) (σ'.2 c) σ) = _
      rw [← eC.prod_comp]
      refine Finset.prod_congr rfl fun D _ => ?_
      have hs_eq : (Body.cellSites B_ext.index Y D).map ⟨Subtype.val, Subtype.val_injective⟩ =
          Body.cellSites A.cell X (eC D).1 := by
        ext z
        simp only [Finset.mem_map, Body.cellSites, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨y, ⟨hyD, hyY⟩, rfl⟩
          refine ⟨?_, ?_⟩
          · rw [← extFamilyEquiv_index_val A htag B_ext hfam y, hyD]
          · intro hyX
            have h1 : JointState.regionEquiv W (Sum.inr y) ∈ X := hyX
            exact hyY ((Tensor.inr_mem_joinS (JointState.regionEquiv W)).mp h1)
        · rintro ⟨hzc, hzX⟩
          have hzE : z ∈ A.extRegion :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzc ▸ (eC D).2⟩
          have hzWc : z ∈ Wᶜ := hE ▸ hzE
          let y : ↥Wᶜ := ⟨z, hzWc⟩
          refine ⟨y, ⟨?_, ?_⟩, rfl⟩
          · apply eC.injective
            apply Subtype.ext
            exact (extFamilyEquiv_index_val A htag B_ext hfam y).trans hzc
          · intro hyY
            exact hzX ((Tensor.inr_mem_joinS (JointState.regionEquiv W)).mpr hyY)
      dsimp only [σ', embedLocLabel, embedCellLabel]
      change Spin.cellVec (Body.cellSites A.cell X (eC D).1)
          ((ω.2 (eC.symm (eC D))).1,
            ((ω.2 (eC.symm (eC D))).2).map ⟨Subtype.val, Subtype.val_injective⟩) σ = _
      rw [eC.symm_apply_apply D, ← hs_eq]
      exact cellVec_embed Wᶜ (Body.cellSites B_ext.index Y D) (ω.2 D) σ
    rw [hvec]
    have hdum_iff : (∀ z ∈ X, σ z = 0) ↔ (∀ y ∈ Y, σ_E y = 0) := by
      constructor
      · intro h y hy
        exact h y.1 ((Tensor.inr_mem_joinS (JointState.regionEquiv W)).mpr hy)
      · intro h z hzX
        by_cases hzWc : z ∈ Wᶜ
        · have hyY : (⟨z, hzWc⟩ : ↥Wᶜ) ∈ Y :=
            (Tensor.inr_mem_joinS (JointState.regionEquiv W)).mp hzX
          exact h ⟨z, hzWc⟩ hyY
        · rw [hσ_out z hzWc]
          exact cfgInOf_dummy W ζ Y z (Finset.mem_union_right _ hzX)
    unfold toHoleCfg
    rw [HubbardDoping.holeVec_eq]
    by_cases hy0 : ∀ y ∈ Y, σ_E y = 0
    · rw [ite_eq_left (hdum_iff.mpr hy0), ite_eq_left hy0, hpost (mkTJ X σ)]
      unfold JointState.partialSliceWave
      have hconf : mkTJ X σ = Tensor.joinT (JointState.regionEquiv W) ζ (mkConf Y σ_E) := by
        funext z
        by_cases hzW : z ∈ W
        · rw [JointState.joinT_regionEquiv_of_mem W ζ (mkConf Y σ_E) hzW]
          let u : ↥W := ⟨z, hzW⟩
          have huX : z ∈ X ↔ u ∈ holes ζ :=
            Tensor.inl_mem_joinS (JointState.regionEquiv W) (a := u)
          unfold mkTJ
          by_cases hu : u ∈ holes ζ
          · rw [ite_eq_left (huX.mpr hu)]
            exact ((Finset.mem_filter.mp hu).2).symm
          · rw [ite_eq_right (mt huX.mp hu)]
            have hnotWc : z ∉ Wᶜ := fun h => (Finset.mem_compl.mp h) hzW
            rw [hσ_out z hnotWc]
            have hne : ζ u ≠ none := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
            obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
            simp only [cfgInOf, dite_eq_left hzW]
            change some ((ζ u).getD 0) = ζ u
            rw [hb]; rfl
        · have hzWc : z ∈ Wᶜ := Finset.mem_compl.mpr hzW
          let y : ↥Wᶜ := ⟨z, hzWc⟩
          have hzr : Tensor.joinT (JointState.regionEquiv W) ζ (mkConf Y σ_E) z =
              mkConf Y σ_E y :=
            Tensor.joinT_inr (JointState.regionEquiv W) ζ (mkConf Y σ_E) y
          rw [hzr]
          have hyX : z ∈ X ↔ y ∈ Y :=
            Tensor.inr_mem_joinS (JointState.regionEquiv W) (b := y)
          unfold mkTJ mkConf
          by_cases hy : y ∈ Y
          · rw [ite_eq_left (hyX.mpr hy), ite_eq_left hy]
          · rw [ite_eq_right (mt hyX.mp hy), ite_eq_right hy]
      rw [hconf]
      have hholes : holes (Tensor.joinT (JointState.regionEquiv W) ζ (mkConf Y σ_E)) = X := by
        rw [Tensor.holes_joinT, holes_mkConf]; rfl
      unfold JointState.regionGauge
      rw [hholes]
      have hg_sq : (JointState.pairGauge (stdSign (Sites d L))
            (JointState.regionGlueSign W) X : ℂ) *
          (JointState.pairGauge (stdSign (Sites d L))
            (JointState.regionGlueSign W) X : ℂ) = 1 := by
        exact_mod_cast JointState.pairGauge_sq (stdSign (Sites d L))
          (JointState.regionGlueSign W) X
      set gX : ℂ := (JointState.pairGauge (stdSign (Sites d L))
        (JointState.regionGlueSign W) X : ℂ)
      linear_combination -(conj (∏ D : ↥B_ext.family,
        Spin.cellVec (Body.cellSites B_ext.index Y D) (ω.2 D) σ_E) *
        Reading.readWave d τ B_ext.family ω.1 f
          (Tensor.joinT (JointState.regionEquiv W) ζ (mkConf Y σ_E)) k) * hg_sq
    · rw [ite_eq_right (mt hdum_iff.mp hy0), ite_eq_right hy0, mul_zero, mul_zero]

/-- Pointwise agreement of weights and normalized one-body `Pair`s between `JointState.Side`
(`B_ext.side τ hf`) and `(A.setup hτ (JointState.coordAmp f))` on `embedLocLabel`. -/
theorem side_mass_and_pair_eq_embedLocLabel
    (A : SpinMeasurementSetup.ReadCells d L ι)
    (htag : Function.Bijective (fun D : ↥A.P => A.tag D.1))
    (B_ext : JointState.ExteriorBoxes l W)
    (hE : A.extRegion = Wᶜ)
    (hfam : B_ext.family = A.P.filter fun D => A.tag D ∈ A.extCells)
    (hτ : 0 < τ)
    {f : TJConf (Sites d L) → EuclideanSpace ℂ κ} (hf : nsq f = 1)
    (ω : JointState.ReadSpace W τ B_ext.family ↥B_ext.family) :
    let M := A.setup hτ (JointState.coordAmp f)
    let σ' := embedLocLabel A htag B_ext hfam hτ (JointState.coordAmp f) ω
    let s_side := B_ext.side τ hf
    s_side.mass ω = M.locWeight σ' ∧ s_side.pair ω = M.locPair σ' := by
  dsimp only
  let M := A.setup hτ (JointState.coordAmp f)
  let σ' := embedLocLabel A htag B_ext hfam hτ (JointState.coordAmp f) ω
  let s_side := B_ext.side τ hf
  let eC : ↥B_ext.family ≃ {c : ι // c ∈ A.extCells} := extFamilyEquiv A htag B_ext hfam
  -- 1. Spinor agreement on all sites `x : Sites d L`.
  have hχ : s_side.χ ω = M.locSpinor σ'.2 := by
    funext x
    unfold JointState.Side.χ JointState.labelSpinor SpinMeasurementSetup.locSpinor conjDirVec
    by_cases hx : x ∈ Wᶜ
    · have hxc : A.cell x ∈ A.extCells := by
        have hxE : x ∈ A.extRegion := hE.symm ▸ hx
        exact (Finset.mem_filter.mp hxE).2
      change star (if hx' : x ∈ Wᶜ then Spin.dirVec (ω.2 (B_ext.index ⟨x, hx'⟩)).1 else ![1, 0]) =
        if hxc' : A.cell x ∈ A.extCells then star (Spin.dirVec (σ'.2 ⟨A.cell x, hxc'⟩).1)
        else ![1, 0]
      rw [dite_eq_left hx, dite_eq_left hxc]
      have hid : eC.symm ⟨A.cell x, hxc⟩ = B_ext.index ⟨x, hx⟩ := by
        apply eC.injective
        rw [eC.apply_symm_apply]
        apply Subtype.ext
        exact (extFamilyEquiv_index_val A htag B_ext hfam ⟨x, hx⟩).symm
      dsimp only [σ', embedLocLabel, embedCellLabel]
      change star (Spin.dirVec (ω.2 (B_ext.index ⟨x, hx⟩)).1) =
        star (Spin.dirVec (ω.2 (eC.symm ⟨A.cell x, hxc⟩)).1)
      rw [hid]
    · have hxc : A.cell x ∉ A.extCells := by
        intro hc
        have hxE : x ∈ A.extRegion := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hc⟩
        exact hx (hE ▸ hxE)
      change star (if hx' : x ∈ Wᶜ then Spin.dirVec (ω.2 (B_ext.index ⟨x, hx'⟩)).1 else ![1, 0]) =
        if hxc' : A.cell x ∈ A.extCells then star (Spin.dirVec (σ'.2 ⟨A.cell x, hxc'⟩).1)
        else ![1, 0]
      rw [dite_eq_right hx, dite_eq_right hxc]
      funext i
      fin_cases i <;> simp
  -- 2. Weight agreement `s_side.mass ω = M.locWeight σ'`.
  let postE : κ → Amp (Sites d L) := M.postReadE σ'.1
  let lAmp : κ × Spin.Cfg (Sites d L) → Finset (Sites d L) → ℂ := M.locAmp σ'
  have hmass_k : ∀ k : κ,
      (∑ ζ : TJConf ↥W, ∑ Y : Finset ↥Wᶜ, ‖s_side.f ω k ζ Y‖ ^ 2) =
      ∑ τ_I : Spin.Cfg (Sites d L), ∑ X : Finset (Sites d L),
        ‖locHoleAmp M.cell M.E M.cellsE σ'.2 (postE k) τ_I X‖ ^ 2 := by
    intro k
    have hlhs_prod : (∑ ζ : TJConf ↥W, ∑ Y : Finset ↥Wᶜ, ‖s_side.f ω k ζ Y‖ ^ 2) =
        ∑ p : TJConf ↥W × Finset ↥Wᶜ, ‖s_side.f ω k p.1 p.2‖ ^ 2 :=
      (Fintype.sum_prod_type fun p : TJConf ↥W × Finset ↥Wᶜ => ‖s_side.f ω k p.1 p.2‖ ^ 2).symm
    have hrhs_prod : (∑ τ_I : Spin.Cfg (Sites d L), ∑ X : Finset (Sites d L),
          ‖locHoleAmp M.cell M.E M.cellsE σ'.2 (postE k) τ_I X‖ ^ 2) =
        ∑ q : Spin.Cfg (Sites d L) × Finset (Sites d L),
          ‖locHoleAmp M.cell M.E M.cellsE σ'.2 (postE k) q.1 q.2‖ ^ 2 :=
      (Fintype.sum_prod_type fun q : Spin.Cfg (Sites d L) × Finset (Sites d L) =>
        ‖locHoleAmp M.cell M.E M.cellsE σ'.2 (postE k) q.1 q.2‖ ^ 2).symm
    rw [hlhs_prod, hrhs_prod]
    have hrhs_filt :
        (∑ q : Spin.Cfg (Sites d L) × Finset (Sites d L),
          ‖locHoleAmp M.cell M.E M.cellsE σ'.2 (postE k) q.1 q.2‖ ^ 2) =
        ∑ q ∈ Finset.univ.filter (fun q : Spin.Cfg (Sites d L) × Finset (Sites d L) =>
            ∀ z ∈ Wᶜ ∪ q.2, q.1 z = 0),
          ‖locHoleAmp M.cell M.E M.cellsE σ'.2 (postE k) q.1 q.2‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h0 : ∀ z ∈ Wᶜ ∪ q.2, q.1 z = 0
      · rw [ite_eq_left h0]
      · rw [ite_eq_right h0]
        push Not at h0
        have hd := dummy_locHoleAmp M.cell M.E M.cellsE σ'.2 (postE k) q.2 q.1
          (by simpa only [show M.E = Wᶜ from hE] using h0)
        dsimp only at hd
        change ‖locHoleAmp M.cell M.E M.cellsE σ'.2 (postE k) q.1 q.2‖ ^ 2 = 0
        rw [hd]; simp
    rw [hrhs_filt]
    refine Finset.sum_nbij' (fun p : TJConf ↥W × Finset ↥Wᶜ => (cfgInOf W p.1, joinHoleSet W p.1 p.2))
      (fun q : Spin.Cfg (Sites d L) × Finset (Sites d L) => (mkInTJ W q.1 q.2, projOut W q.2))
      ?_ ?_ ?_ ?_ ?_
    · intro p _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cfgInOf_dummy W p.1 p.2⟩
    · intro q _; exact Finset.mem_univ _
    · rintro ⟨ζ, Y⟩ _
      exact Prod.ext (mkInTJ_cfgInOf W ζ Y) (projOut_joinHoleSet W ζ Y)
    · rintro ⟨τ_I, X⟩ hq
      exact Prod.ext (cfgInOf_mkInTJ W (Finset.mem_filter.mp hq).2)
        (joinHoleSet_mkInTJ W τ_I X)
    · rintro ⟨ζ, Y⟩ _
      dsimp only
      have hloc := locHoleAmp_eq_gauge_mul_side_f A htag B_ext hE hfam hτ hf ω k ζ Y
      change _ = ‖locHoleAmp M.cell M.E M.cellsE σ'.2 (M.postReadE σ'.1 k)
        (cfgInOf W ζ) (joinHoleSet W ζ Y)‖ ^ 2
      rw [hloc, HubbardDoping.norm_sign_mul (JointState.pairGauge_sq _ _ _)]
  have hmass : s_side.mass ω = M.locWeight σ' := by
    have hrhs_wt : M.locWeight σ' =
        ∑ p : κ × Spin.Cfg (Sites d L), ∑ X : Finset (Sites d L),
          ‖locHoleAmp M.cell M.E M.cellsE σ'.2 (postE p.1) p.2 X‖ ^ 2 := rfl
    rw [hrhs_wt]
    unfold JointState.Side.mass JointState.nsqSide
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hmass_k k]
    exact Finset.sum_congr rfl fun ζ _ => PiLp.norm_sq_eq_of_L2 _ _
  -- 3. Off-diagonal unnormalized density matrix agreement.
  have hunnorm : unnormHoleGamma (stdSign (Sites d L)) Wᶜ (s_side.χ ω) (s_side.embedded ω) =
      unnormHoleGamma (stdSign (Sites d L)) M.E (M.locSpinor σ'.2) (M.locAmp σ') := by
    ext ⟨x, a⟩ ⟨y, b⟩
    have hlhs_entry :
        unnormHoleGamma (stdSign (Sites d L)) Wᶜ (s_side.χ ω) (s_side.embedded ω) (x, a) (y, b) =
          (s_side.mass ω : ℂ) * (s_side.pair ω).Γ (x, a) (y, b) := by
      have h := congrFun (congrFun (holeWeight_smul_pauliPair_Γ (stdSign (Sites d L)) Wᶜ
        (s_side.χ ω) (s_side.χ_unit ω) (s_side.embedded ω)) (x, a)) (y, b)
      rw [JointState.Side.weight_embedded] at h
      exact h.symm
    rw [hlhs_entry]
    by_cases hxy : x ∈ Wᶜ ∧ y ∈ Wᶜ
    · let ix : ↥Wᶜ := ⟨x, hxy.1⟩
      let jy : ↥Wᶜ := ⟨y, hxy.2⟩
      rw [s_side.mass_pair ω ix jy a b]
      have hxyE : x ∈ M.E ∧ y ∈ M.E := by simpa only [show M.E = Wᶜ from hE] using hxy
      simp only [unnormHoleGamma, Matrix.of_apply, ite_eq_left hxyE]
      rw [← hχ]
      congr 1
      have hrhs_amp :
          (∑ p : M.κ × Spin.Cfg (Sites d L), ∑ Xhat : Finset (Sites d L),
            Body.amp (stdSign (Sites d L)).sgn (M.locAmp σ' p) Xhat x *
              conj (Body.amp (stdSign (Sites d L)).sgn (M.locAmp σ' p) Xhat y)) =
          ∑ p : κ × Spin.Cfg (Sites d L), ∑ Xhat : Finset (Sites d L),
            Body.amp (stdSign (Sites d L)).sgn (lAmp p) Xhat x *
              conj (Body.amp (stdSign (Sites d L)).sgn (lAmp p) Xhat y) := rfl
      rw [hrhs_amp, Fintype.sum_prod_type]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hinner_rw : ∀ ζ : TJConf ↥W,
          ⟪annihilate jy (s_side.f ω k ζ),
            annihilate ix (s_side.f ω k ζ)⟫_ℂ =
          ∑ Yhat : Finset ↥Wᶜ,
            Body.amp (stdSign ↥Wᶜ).sgn (s_side.f ω k ζ) Yhat ix *
              conj (Body.amp (stdSign ↥Wᶜ).sgn (s_side.f ω k ζ) Yhat jy) := by
        intro ζ
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun Yhat _ => ?_
        simp only [RCLike.inner_apply, JointState.annihilate_apply_eq_amp]
      simp_rw [hinner_rw]
      have hlhs_prod2 :
          (∑ ζ : TJConf ↥W, ∑ Yhat : Finset ↥Wᶜ,
            Body.amp (stdSign ↥Wᶜ).sgn (s_side.f ω k ζ) Yhat ix *
              conj (Body.amp (stdSign ↥Wᶜ).sgn (s_side.f ω k ζ) Yhat jy)) =
          ∑ p : TJConf ↥W × Finset ↥Wᶜ,
            Body.amp (stdSign ↥Wᶜ).sgn (s_side.f ω k p.1) p.2 ix *
              conj (Body.amp (stdSign ↥Wᶜ).sgn (s_side.f ω k p.1) p.2 jy) :=
        (Fintype.sum_prod_type fun p : TJConf ↥W × Finset ↥Wᶜ =>
          Body.amp (stdSign ↥Wᶜ).sgn (s_side.f ω k p.1) p.2 ix *
            conj (Body.amp (stdSign ↥Wᶜ).sgn (s_side.f ω k p.1) p.2 jy)).symm
      have hrhs_prod2 :
          (∑ τ_I : Spin.Cfg (Sites d L), ∑ Xhat : Finset (Sites d L),
            Body.amp (stdSign (Sites d L)).sgn (lAmp (k, τ_I)) Xhat x *
              conj (Body.amp (stdSign (Sites d L)).sgn (lAmp (k, τ_I)) Xhat y)) =
          ∑ q : Spin.Cfg (Sites d L) × Finset (Sites d L),
            Body.amp (stdSign (Sites d L)).sgn (lAmp (k, q.1)) q.2 x *
              conj (Body.amp (stdSign (Sites d L)).sgn (lAmp (k, q.1)) q.2 y) :=
        (Fintype.sum_prod_type fun q : Spin.Cfg (Sites d L) × Finset (Sites d L) =>
          Body.amp (stdSign (Sites d L)).sgn (lAmp (k, q.1)) q.2 x *
            conj (Body.amp (stdSign (Sites d L)).sgn (lAmp (k, q.1)) q.2 y)).symm
      rw [hlhs_prod2, hrhs_prod2]
      have hrhs_filt :
          (∑ q : Spin.Cfg (Sites d L) × Finset (Sites d L),
            Body.amp (stdSign (Sites d L)).sgn (lAmp (k, q.1)) q.2 x *
              conj (Body.amp (stdSign (Sites d L)).sgn (lAmp (k, q.1)) q.2 y)) =
          ∑ q ∈ Finset.univ.filter (fun q : Spin.Cfg (Sites d L) × Finset (Sites d L) =>
              ∀ z ∈ Wᶜ ∪ q.2, q.1 z = 0),
            Body.amp (stdSign (Sites d L)).sgn (lAmp (k, q.1)) q.2 x *
              conj (Body.amp (stdSign (Sites d L)).sgn (lAmp (k, q.1)) q.2 y) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h0 : ∀ z ∈ Wᶜ ∪ q.2, q.1 z = 0
        · rw [ite_eq_left h0]
        · rw [ite_eq_right h0]
          push Not at h0
          obtain ⟨z, hz, hzne⟩ := h0
          unfold Body.amp
          by_cases hx_mem : x ∈ q.2
          · simp [hx_mem]
          · rw [ite_eq_right hx_mem]
            have hz_ins : z ∈ M.E ∪ insert x q.2 := by
              rw [show M.E = Wᶜ from hE]
              rcases Finset.mem_union.mp hz with h1 | h2
              · exact Finset.mem_union_left _ h1
              · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h2)
            have hd := dummy_locHoleAmp M.cell M.E M.cellsE σ'.2
              (postE k) (insert x q.2) q.1 ⟨z, hz_ins, hzne⟩
            dsimp only at hd
            change (((∏ w ∈ q.2, (stdSign (Sites d L)).sgn w x) •
              locHoleAmp M.cell M.E M.cellsE σ'.2 (postE k) q.1 (insert x q.2)) * _) = 0
            rw [hd, smul_zero, zero_mul]
      rw [hrhs_filt]
      refine Finset.sum_nbij'
        (fun p : TJConf ↥W × Finset ↥Wᶜ => (cfgInOf W p.1, joinHoleSet W p.1 p.2))
        (fun q : Spin.Cfg (Sites d L) × Finset (Sites d L) => (mkInTJ W q.1 q.2, projOut W q.2))
        ?_ ?_ ?_ ?_ ?_
      · intro p _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cfgInOf_dummy W p.1 p.2⟩
      · intro q _; exact Finset.mem_univ _
      · rintro ⟨ζ, Yhat⟩ _
        exact Prod.ext (mkInTJ_cfgInOf W ζ Yhat) (projOut_joinHoleSet W ζ Yhat)
      · rintro ⟨τ_I, Xhat⟩ hq
        exact Prod.ext (cfgInOf_mkInTJ W (Finset.mem_filter.mp hq).2)
          (joinHoleSet_mkInTJ W τ_I Xhat)
      · rintro ⟨ζ, Yhat⟩ _
        dsimp only
        let Xhat := joinHoleSet W ζ Yhat
        let c_Xhat : ℝ :=
          JointState.pairGauge (stdSign (Sites d L)) (JointState.regionGlueSign W) Xhat *
            ∏ u ∈ holes ζ, (-1 : ℝ)
        have hc_sq : c_Xhat * c_Xhat = 1 := by
          dsimp [c_Xhat]
          have hp1 := JointState.pairGauge_sq (stdSign (Sites d L))
            (JointState.regionGlueSign W) Xhat
          have hp2 : (∏ u ∈ holes ζ, (-1 : ℝ)) * (∏ u ∈ holes ζ, (-1 : ℝ)) = 1 := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_eq_one fun _ _ => by ring
          linear_combination ((∏ u ∈ holes ζ, (-1 : ℝ)) * (∏ u ∈ holes ζ, (-1 : ℝ))) * hp1 + hp2
        have hamp_pt : ∀ p : ↥Wᶜ,
            Body.amp (stdSign (Sites d L)).sgn (lAmp (k, cfgInOf W ζ)) Xhat p.1 =
              (c_Xhat : ℂ) * Body.amp (stdSign ↥Wᶜ).sgn (s_side.f ω k ζ) Yhat p := by
          intro p
          have hp_mem : p.1 ∈ Xhat ↔ p ∈ Yhat :=
            Tensor.inr_mem_joinS (JointState.regionEquiv W) (b := p)
          unfold Body.amp
          by_cases hpY : p ∈ Yhat
          · rw [ite_eq_left (hp_mem.mpr hpY), ite_eq_left hpY, mul_zero]
          · have hpX : p.1 ∉ Xhat := mt hp_mem.mp hpY
            rw [ite_eq_right hpX, ite_eq_right hpY]
            have hins : insert p.1 Xhat = joinHoleSet W ζ (insert p Yhat) :=
              Tensor.insert_right (JointState.regionEquiv W) (holes ζ) Yhat p
            change ((∏ z ∈ Xhat, (stdSign (Sites d L)).sgn z p.1 : ℝ) : ℂ) *
                locHoleAmp M.cell M.E M.cellsE σ'.2 (M.postReadE σ'.1 k)
                  (cfgInOf W ζ) (insert p.1 Xhat) =
              (c_Xhat : ℂ) *
                (((∏ w ∈ Yhat, (stdSign ↥Wᶜ).sgn w p : ℝ) : ℂ) *
                  s_side.f ω k ζ (insert p Yhat))
            rw [hins, locHoleAmp_eq_gauge_mul_side_f A htag B_ext hE hfam hτ hf ω k ζ (insert p Yhat),
              ← hins, JointState.pairGauge_insert _ _ hpX]
            have hsign_cancel :
                (∏ z ∈ Xhat, (stdSign (Sites d L)).sgn z p.1) *
                  (JointState.pairGauge (stdSign (Sites d L))
                    (JointState.regionGlueSign W) Xhat *
                    ∏ z ∈ Xhat, (stdSign (Sites d L)).sgn z p.1 *
                      (JointState.regionGlueSign W).sgn z p.1) =
                c_Xhat * ∏ w ∈ Yhat, (stdSign ↥Wᶜ).sgn w p := by
              have hprod1 : (∏ z ∈ Xhat, (stdSign (Sites d L)).sgn z p.1) *
                  (∏ z ∈ Xhat, (stdSign (Sites d L)).sgn z p.1 *
                    (JointState.regionGlueSign W).sgn z p.1) =
                  ∏ z ∈ Xhat, (JointState.regionGlueSign W).sgn z p.1 := by
                rw [← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun z _ => ?_
                linear_combination ((JointState.regionGlueSign W).sgn z p.1) *
                  (stdSign (Sites d L)).sq_one z p.1
              have hprod2 : (∏ z ∈ Xhat, (JointState.regionGlueSign W).sgn z p.1) =
                  (∏ u ∈ holes ζ, (-1 : ℝ)) * ∏ w ∈ Yhat, (stdSign ↥Wᶜ).sgn w p := by
                dsimp [Xhat, joinHoleSet, JointState.regionGlueSign]
                have hp_eq : p.1 = JointState.regionEquiv W (Sum.inr p) := rfl
                conv_lhs => enter [2, z]; rw [hp_eq]
                rw [Tensor.prod_joinS (JointState.regionEquiv W) (holes ζ) Yhat]
                exact congrArg₂ (· * ·)
                  (Finset.prod_congr rfl fun a _ =>
                    Tensor.glue_lr (JointState.regionEquiv W) (stdSign ↥W) (stdSign ↥Wᶜ) a p)
                  (Finset.prod_congr rfl fun b _ =>
                    Tensor.glue_rr (JointState.regionEquiv W) (stdSign ↥W) (stdSign ↥Wᶜ) b p)
              dsimp [c_Xhat]
              calc (∏ z ∈ Xhat, (stdSign (Sites d L)).sgn z p.1) *
                    (JointState.pairGauge (stdSign (Sites d L))
                      (JointState.regionGlueSign W) Xhat *
                      ∏ z ∈ Xhat, (stdSign (Sites d L)).sgn z p.1 *
                        (JointState.regionGlueSign W).sgn z p.1)
                  = JointState.pairGauge (stdSign (Sites d L))
                      (JointState.regionGlueSign W) Xhat *
                    ((∏ z ∈ Xhat, (stdSign (Sites d L)).sgn z p.1) *
                      (∏ z ∈ Xhat, (stdSign (Sites d L)).sgn z p.1 *
                        (JointState.regionGlueSign W).sgn z p.1)) := by ring
                _ = JointState.pairGauge (stdSign (Sites d L))
                      (JointState.regionGlueSign W) Xhat *
                    (∏ z ∈ Xhat, (JointState.regionGlueSign W).sgn z p.1) := by rw [hprod1]
                _ = (JointState.pairGauge (stdSign (Sites d L))
                      (JointState.regionGlueSign W) Xhat * ∏ u ∈ holes ζ, (-1 : ℝ)) *
                    ∏ w ∈ Yhat, (stdSign ↥Wᶜ).sgn w p := by rw [hprod2]; ring
            have hsignC :
                ((∏ z ∈ Xhat, (stdSign (Sites d L)).sgn z p.1 : ℝ) : ℂ) *
                  ((JointState.pairGauge (stdSign (Sites d L))
                    (JointState.regionGlueSign W) Xhat *
                    ∏ z ∈ Xhat, (stdSign (Sites d L)).sgn z p.1 *
                      (JointState.regionGlueSign W).sgn z p.1 : ℝ) : ℂ) =
                (c_Xhat : ℂ) * ((∏ w ∈ Yhat, (stdSign ↥Wᶜ).sgn w p : ℝ) : ℂ) := by
              exact_mod_cast hsign_cancel
            rw [← mul_assoc, hsignC, mul_assoc]
        rw [hamp_pt ix, hamp_pt jy, map_mul, Complex.conj_ofReal]
        have hc_sqC : (c_Xhat : ℂ) * (c_Xhat : ℂ) = 1 := by exact_mod_cast hc_sq
        linear_combination (Body.amp (stdSign ↥Wᶜ).sgn (s_side.f ω k ζ) Yhat ix *
          conj (Body.amp (stdSign ↥Wᶜ).sgn (s_side.f ω k ζ) Yhat jy)) * (-hc_sqC)
    · rw [JointState.Side.mass_off s_side ω (x, a) (y, b) hxy]
      have hxyE : ¬(x ∈ M.E ∧ y ∈ M.E) := by simpa only [show M.E = Wᶜ from hE] using hxy
      simp only [unnormHoleGamma, Matrix.of_apply, ite_eq_right hxyE]
  have hpair : s_side.pair ω = M.locPair σ' := by
    unfold JointState.Side.pair SpinMeasurementSetup.locPair
    exact pauliPair_eq_of_unnorm_eq (stdSign (Sites d L)) hE.symm hχ
      (s_side.χ_unit ω) (M.locSpinor_unit σ'.2)
      ((s_side.weight_embedded ω).trans hmass) hunnorm
  exact ⟨hmass, hpair⟩

/-- **Exact expectation equivalence between `JointState.Side` and `ReadCells.setup`**:
for every observable `G : Pair d L → ℝ`, the weighted expectation of `G (s_side.pair ω)` over
`JointState.readMeasure` equals the weighted expectation of `G (M.locPair σ')` over `M.locMeasure`. -/
theorem integral_side_eq_locMeasure
    (A : SpinMeasurementSetup.ReadCells d L ι)
    (htag : Function.Bijective (fun D : ↥A.P => A.tag D.1))
    (B_ext : JointState.ExteriorBoxes l W)
    (hE : A.extRegion = Wᶜ)
    (hfam : B_ext.family = A.P.filter fun D => A.tag D ∈ A.extCells)
    (hτ : 0 < τ)
    {f : TJConf (Sites d L) → EuclideanSpace ℂ κ} (hf : nsq f = 1)
    (G : Pair d L → ℝ) :
    let M := A.setup hτ (JointState.coordAmp f)
    let s_side := B_ext.side τ hf
    let ν := JointState.readMeasure W τ B_ext.family ↥B_ext.family
    (∫ ω, s_side.mass ω * G (s_side.pair ω) ∂ν) =
      ∫ σ', M.locWeight σ' * G (M.locPair σ') ∂M.locMeasure := by
  dsimp only
  let M := A.setup hτ (JointState.coordAmp f)
  let Φ := embedLocLabel A htag B_ext hfam hτ (JointState.coordAmp f)
  obtain ⟨hME, _, hmap⟩ :=
    measurableEmbedding_and_map_embedLocLabel A htag B_ext hfam hτ (JointState.coordAmp f)
  have hpt : (fun ω => (B_ext.side τ hf).mass ω * G ((B_ext.side τ hf).pair ω)) =
      (fun ω => M.locWeight (Φ ω) * G (M.locPair (Φ ω))) := by
    funext ω
    obtain ⟨hm, hp⟩ := side_mass_and_pair_eq_embedLocLabel A htag B_ext hE hfam hτ hf ω
    exact congrArg₂ (· * ·) hm (congrArg G hp)
  rw [hpt, ← hME.integral_map (fun σ' => M.locWeight σ' * G (M.locPair σ')), hmap]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun σ' hnot => by
    rw [locWeight_eq_zero_outside_range A htag B_ext hE hfam hτ (JointState.coordAmp f) hnot,
      zero_mul]

end FixedExterior

section SnappedCollarBounds

variable {d : Dim} {L m l : ℕ} [NeZero L]

/-- Exact identification of `HotCubes.cubeB` and `HotCubes.cubeV` for the `JointSnapped` exterior
side `(ExteriorBoxes.snapped hp O v ϖ hi).side τ hf` with those of
`((snappedReadCells hp O v ϖ).setup hτ (JointState.coordAmp f))`. -/
theorem snapped_cubeB_cubeV_eq_loc
    {R w τ η' : ℝ} (hτ : 0 < τ) (K : Cells d L R w) (q : ℕ)
    (hp : Geometry.ValidCellParams L m l)
    (O : Region d L) (v : Sites d L) (ϖ : Geometry.PartSample d.toNat L m l)
    (hi : (Geometry.snappedSurface m l O v ϖ).Nonempty)
    {κ : Type} [Fintype κ] {f : TJConf (Sites d L) → EuclideanSpace ℂ κ} (hf : nsq f = 1)
    (z_Q : Sites d L) :
    let I := Geometry.snappedSurface m l O v ϖ
    let B_ext := JointState.ExteriorBoxes.snapped hp O v ϖ hi
    let s_side := B_ext.side τ hf
    let ν := JointState.readMeasure I τ B_ext.family ↥B_ext.family
    let M := (snappedReadCells hp O v ϖ).setup hτ (JointState.coordAmp f)
    HotCubes.cubeB ν s_side.mass K η' q I s_side.pair z_Q =
      HotCubes.cubeB M.locMeasure M.locWeight K η' q I M.locPair z_Q ∧
    HotCubes.cubeV ν s_side.mass K η' q I s_side.pair z_Q =
      HotCubes.cubeV M.locMeasure M.locWeight K η' q I M.locPair z_Q := by
  dsimp only
  refine ⟨?_, ?_⟩
  · exact integral_side_eq_locMeasure (snappedReadCells hp O v ϖ)
      (snappedReadCells_tag_bijective hp O v ϖ)
      (JointState.ExteriorBoxes.snapped hp O v ϖ hi)
      (snappedReadCells_extRegion_eq hp O v ϖ)
      (snappedReadCells_filter_eq_snapped_family hp O v ϖ hi)
      hτ hf (fun p => HotCubes.badSample K η' q (Geometry.snappedSurface m l O v ϖ) p z_Q)
  · exact integral_side_eq_locMeasure (snappedReadCells hp O v ϖ)
      (snappedReadCells_tag_bijective hp O v ϖ)
      (JointState.ExteriorBoxes.snapped hp O v ϖ hi)
      (snappedReadCells_extRegion_eq hp O v ϖ)
      (snappedReadCells_filter_eq_snapped_family hp O v ϖ hi)
      hτ hf (fun p => HotCubes.emptySample K η' q (Geometry.snappedSurface m l O v ϖ) p z_Q)

/-- **Per-draw Lemma 12.1 comparison for `JointSnapped` collar observables `cubeB` and `cubeV`**:
bounds `HotCubes.cubeB` and `HotCubes.cubeV` of the `JointSnapped` exterior measurement on
`I = snappedSurface m l O v ϖ` directly in terms of the surface-independent complete-partition
smooth observables of `M_part = (partReadCells hp ϖ).setup hτ (JointState.coordAmp f)` summed
over `HotCubes.cubeActiveCells K q I z_Q` and `HotCubes.cubeEmptyShellCells K q I z_Q`. -/
theorem snapped_cubeB_cubeV_le_partReadCells
    {R w τ η η' : ℝ} (K : Cells d L R w) {q : ℕ}
    (hw : 1 ≤ w) (hR : 1 ≤ R) (hL : 80 * w * R ≤ (L : ℝ)) (hq : 40 * w * R ≤ (q : ℝ))
    (hp : Geometry.ValidCellParams L m l)
    (O : Region d L) (v : Sites d L) (ϖ : Geometry.PartSample d.toNat L m l)
    (hi : (Geometry.snappedSurface m l O v ϖ).Nonempty)
    (hEc : ThickBoxes d q (Geometry.snappedSurface m l O v ϖ)ᶜ)
    (hτ : 0 < τ)
    (hη'0 : 0 < η') (hη'1 : 2 * η' < rhoStarConst d)
    (hη0 : 0 < η) (hη_le : η ≤ cellsEta0 d w η')
    {κ : Type} [Fintype κ] {f : TJConf (Sites d L) → EuclideanSpace ℂ κ} (hf : nsq f = 1)
    (z_Q : Sites d L) :
    open Classical in
    let I := Geometry.snappedSurface m l O v ϖ
    let B_ext := JointState.ExteriorBoxes.snapped hp O v ϖ hi
    let s_side := B_ext.side τ hf
    let ν := JointState.readMeasure I τ B_ext.family ↥B_ext.family
    let M_part := (partReadCells hp ϖ).setup hτ (JointState.coordAmp f)
    HotCubes.cubeB ν s_side.mass K η' q I s_side.pair z_Q ≤
      cellsTypesConst d w η *
        ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q,
          (∫ σ : M_part.FullLabel, M_part.fullWeight σ *
            (if (M_part.fullPair σ).badAt (M_part.fullOmega σ.1) R η (K.large z_K) then
              1 + (M_part.fullPair σ).localTrace (K.large z_K) else 0)
            ∂M_part.fullMeasure) ∧
    HotCubes.cubeV ν s_side.mass K η' q I s_side.pair z_Q ≤
      w ^ (d.toNat - 1) *
        ∑ z_K ∈ HotCubes.cubeEmptyShellCells K q I z_Q,
          (2 * (∫ σ : M_part.FullLabel, M_part.fullWeight σ *
              (if (M_part.fullPair σ).emptyAt (M_part.fullOmega σ.1) R η (K.large z_K) then
                1 else 0) ∂M_part.fullMeasure) +
            cellsTypesConst d w η *
              (∫ σ : M_part.FullLabel, M_part.fullWeight σ *
                (if (M_part.fullPair σ).badAt (M_part.fullOmega σ.1) R η (K.large z_K) then
                  1 + (M_part.fullPair σ).localTrace (K.large z_K) else 0)
                ∂M_part.fullMeasure)) := by
  classical
  dsimp only
  let I := Geometry.snappedSurface m l O v ϖ
  let M_part := (partReadCells hp ϖ).setup hτ (JointState.coordAmp f)
  let M_snap := (snappedReadCells hp O v ϖ).setup hτ (JointState.coordAmp f)
  have hE_eq : M_snap.E = Iᶜ := snappedReadCells_extRegion_eq hp O v ϖ
  have hThick : ThickBoxes d q M_snap.E := hE_eq ▸ hEc
  obtain ⟨hB_eq, hV_eq⟩ := snapped_cubeB_cubeV_eq_loc hτ K q hp O v ϖ hi hf z_Q
  have hint_loc_bad : ∀ z_K : Sites d L,
      Integrable (fun σ' : M_snap.LocLabel =>
        M_snap.locWeight σ' *
          (if (M_snap.locPair σ').eBad R η' Iᶜ (K.large z_K) then
            1 + (M_snap.locPair σ').localTrace (K.large z_K ∩ Iᶜ) else 0)) M_snap.locMeasure := by
    intro z_K
    have hm : Measurable (fun σ' : M_snap.LocLabel =>
        M_snap.locWeight σ' *
          (if (M_snap.locPair σ').eBad R η' Iᶜ (K.large z_K) then
            1 + (M_snap.locPair σ').localTrace (K.large z_K ∩ Iᶜ) else 0)) :=
      M_snap.measurable_locWeight.mul
        (Measurable.ite (M_snap.measurablePairFamily_loc.measurableSet_eBad R η' Iᶜ (K.large z_K))
          (measurable_const.add
            (M_snap.measurablePairFamily_loc.measurable_localTrace (K.large z_K ∩ Iᶜ)))
          measurable_const)
    refine (M_snap.integral_locWeight.1.const_mul (1 + ((K.large z_K ∩ Iᶜ).card : ℝ))).mono'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun σ' => ?_)
    rw [norm_mul, Real.norm_of_nonneg (M_snap.locWeight_nonneg σ'), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (M_snap.locWeight_nonneg σ')
    split_ifs
    · rw [Real.norm_of_nonneg (add_nonneg zero_le_one ((M_snap.locPair σ').localTrace_nonneg _))]
      linarith [(M_snap.locPair σ').localTrace_le_card (K.large z_K ∩ Iᶜ)]
    · rw [norm_zero]
      exact add_nonneg zero_le_one (Nat.cast_nonneg _)
  have hint_loc_emp : ∀ z_K : Sites d L,
      Integrable (fun σ' : M_snap.LocLabel =>
        M_snap.locWeight σ' *
          (if (M_snap.locPair σ').eEmpty η' Iᶜ (K.large z_K) then (1 : ℝ) else 0))
        M_snap.locMeasure := by
    intro z_K
    have hm : Measurable (fun σ' : M_snap.LocLabel =>
        M_snap.locWeight σ' *
          (if (M_snap.locPair σ').eEmpty η' Iᶜ (K.large z_K) then (1 : ℝ) else 0)) :=
      M_snap.measurable_locWeight.mul
        (Measurable.ite (M_snap.measurablePairFamily_loc.measurableSet_eEmpty η' Iᶜ (K.large z_K))
          measurable_const measurable_const)
    refine M_snap.integral_locWeight.1.mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun σ' => ?_)
    rw [norm_mul, Real.norm_of_nonneg (M_snap.locWeight_nonneg σ')]
    split_ifs
    · rw [norm_one, mul_one]
    · rw [norm_zero, mul_zero]; exact M_snap.locWeight_nonneg σ'
  refine ⟨?_, ?_⟩
  · rw [hB_eq]
    change (∫ σ', M_snap.locWeight σ' *
        (∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q,
          if (M_snap.locPair σ').eBad R η' Iᶜ (K.large z_K) then
            1 + (M_snap.locPair σ').localTrace (K.large z_K ∩ Iᶜ) else 0)
        ∂M_snap.locMeasure) ≤ _
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun z_K _ => hint_loc_bad z_K]
    refine Finset.sum_le_sum fun z_K hz_K => ?_
    obtain ⟨_, x, hxinter, hxI, _⟩ := Finset.mem_filter.mp hz_K
    have hmeet : (K.box z_K ∩ M_snap.E).Nonempty :=
      ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxinter).1,
        hE_eq.symm ▸ Finset.mem_compl.mpr hxI⟩⟩
    have h12 := (lemma_12_1_spin_measurement_cells M_snap K hw hR hL hq hThick hmeet
      hη'0 hη'1 hη0 hη_le).1
    rw [hE_eq] at h12
    have htr := snappedReadCells_full_integral_eq hτ (JointState.coordAmp f) hp O v ϖ
      (fun p Ω => if p.badAt Ω R η (K.large z_K) then 1 + p.localTrace (K.large z_K) else 0)
    exact h12.trans_eq (congrArg (cellsTypesConst d w η * ·) htr)
  · rw [hV_eq]
    change (∫ σ', M_snap.locWeight σ' *
        (w ^ (d.toNat - 1) *
          (((HotCubes.cubeEmptyShellCells K q I z_Q).filter fun z_K =>
            (M_snap.locPair σ').eEmpty η' Iᶜ (K.large z_K)).card : ℝ))
        ∂M_snap.locMeasure) ≤ _
    have hcard_rw : ∀ p : Pair d L,
        w ^ (d.toNat - 1) *
          (((HotCubes.cubeEmptyShellCells K q I z_Q).filter fun z_K =>
            p.eEmpty η' Iᶜ (K.large z_K)).card : ℝ) =
        w ^ (d.toNat - 1) *
          ∑ z_K ∈ HotCubes.cubeEmptyShellCells K q I z_Q,
            if p.eEmpty η' Iᶜ (K.large z_K) then (1 : ℝ) else 0 := fun p => by
      congr 1
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun z_K _ => by
        split_ifs
        · exact Nat.cast_one
        · exact Nat.cast_zero
    have hlhs_rw :
        (∫ σ', M_snap.locWeight σ' *
          (w ^ (d.toNat - 1) *
            (((HotCubes.cubeEmptyShellCells K q I z_Q).filter fun z_K =>
              (M_snap.locPair σ').eEmpty η' Iᶜ (K.large z_K)).card : ℝ)) ∂M_snap.locMeasure) =
        w ^ (d.toNat - 1) *
          ∑ z_K ∈ HotCubes.cubeEmptyShellCells K q I z_Q,
            ∫ σ', M_snap.locWeight σ' *
              (if (M_snap.locPair σ').eEmpty η' Iᶜ (K.large z_K) then (1 : ℝ) else 0)
              ∂M_snap.locMeasure := by
      simp_rw [hcard_rw, ← mul_assoc, mul_comm (M_snap.locWeight _) (w ^ (d.toNat - 1)), mul_assoc]
      rw [integral_const_mul]
      congr 1
      simp_rw [Finset.mul_sum]
      exact integral_finsetSum _ fun z_K _ => hint_loc_emp z_K
    rw [hlhs_rw]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z_K hz_K => ?_)
      (pow_nonneg (by linarith) _)
    obtain ⟨_, x, hxinter, hxI, _⟩ := Finset.mem_filter.mp hz_K
    have hmeet : (K.box z_K ∩ M_snap.E).Nonempty :=
      ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxinter).1,
        hE_eq.symm ▸ Finset.mem_compl.mpr hxI⟩⟩
    have h12 := (lemma_12_1_spin_measurement_cells M_snap K hw hR hL hq hThick hmeet
      hη'0 hη'1 hη0 hη_le).2
    rw [hE_eq] at h12
    have htr_emp := snappedReadCells_full_integral_eq hτ (JointState.coordAmp f) hp O v ϖ
      (fun p Ω => if p.emptyAt Ω R η (K.large z_K) then 1 else 0)
    have htr_bad := snappedReadCells_full_integral_eq hτ (JointState.coordAmp f) hp O v ϖ
      (fun p Ω => if p.badAt Ω R η (K.large z_K) then 1 + p.localTrace (K.large z_K) else 0)
    refine h12.trans_eq ?_
    rw [htr_emp, htr_bad]

end SnappedCollarBounds

end SideToSetupBridge

end WeakExchange.ReadingMatch
