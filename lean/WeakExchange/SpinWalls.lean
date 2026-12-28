-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SpinWallsBase
public import WeakExchange.SpinWallsSurface
import Mathlib

/-!
# Spin-wall estimates on marked sites, wall bonds, and surface bonds (Lemmas 8.3--8.5)

Main deliverable module for Section 8.3--8.4 spin-label transformations under partial exterior
resolutions `f_ω(X)` (`partAmpl`) and spinor amplitudes `F_ω(X̂; x) = χ̄_D ⊗ f_ω(X̂; x)`
(`extSpinorVec`), valid in both two and three dimensions (`d : Dim`):

* **Marked exterior sites (Lemma 8.3, `g:lem:marks`)**:
  `HasMarkedNeighbor`, `ExtMarked`, `lemma_8_3_marks_graph`, `lemma_8_3_marks`, and
  `lemma_8_3_marks_holeFamily`.
* **Exterior free bonds**:
  `partAmpl_swap_same_cell` and `free_bond_ext_bound` (sharp constant `1` on
  `‖f(X̂; y) - U_{yx} f(X̂; x)‖²` inside a single exterior cell `D ⊆ E`).
* **Exterior wall bonds (Lemma 8.4, `g:lem:walls`)**:
  `partAmpl_wall_hop_error` (exact two-cell `wallVec` representation for `partAmpl`),
  `lemma_8_4_walls_graph`, `lemma_8_4_walls`, and `lemma_8_4_walls_holeFamily`.
* **Surface bonds (Lemma 8.5, `g:lem:edge`)**:
  re-exported from `WeakExchange.SpinWallsSurface` (`surface_hop_pythagorean`,
  `surface_bond_abstract`, `lemma_8_5_surface_graph`, `lemma_8_5_surface`,
  `lemma_8_5_surface_holeFamily`).
* **Projected `t-J` wave bridges**:
  `isHoleFamily_amp_holeVec` and `sum_sqn_hopFromTo_eq_ordCost`, connecting the hole-sector
  amplitudes `amp (stdSign _).sgn (holeVec ψ) Y` directly to `ordCost` and `WeakExchange.kinetic`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Wall

open Filter Topology MeasureTheory Classical
open HubbardCoexistence HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open scoped BigOperators ComplexConjugate Matrix

private lemma integrable_add_pt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω => f ω + g ω) μ :=
  hf.add hg

private lemma integral_add_pt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ ω, (f ω + g ω) ∂μ) = (∫ ω, f ω ∂μ) + (∫ ω, g ω ∂μ) :=
  integral_add hf hg

/-! ## Lemma 8.3: Marked sites in the exterior region `E` -/

section MarkedSites

/-- An exterior site `x ∈ E` has a marked neighbor if some lattice neighbor `y ∈ E` of `x`
belongs either to the other holes `Y = X̂` or to the flipped set `B_{D(y)}` of its cell. -/
def HasMarkedNeighbor (d : Dim) {L : ℕ} [NeZero L] {ι : Type}
    (cell : Sites d L → ι) (extCells : Finset ι) (Y : Finset (Sites d L))
    (ω : ExtLabel (Sites d L) extCells) (x : Sites d L) : Prop :=
  cell x ∈ extCells ∧
    ∃ y : Sites d L, (torusGraph d.toNat L).Adj x y ∧
      ∃ hy : cell y ∈ extCells, y ∈ Y ∨ y ∈ (ω ⟨cell y, hy⟩).2

/-- Section 8.4 definition of a marked site `x ∈ E`: `f_ω(X̂; x) ≠ 0` and a neighbor `y ∈ E`
of `x` belongs to `X̂` (`Y`) or to `B_{D(y)}`. -/
def ExtMarked (d : Dim) {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]
    (cell : Sites d L → ι) (extCells : Finset ι) (Y : Finset (Sites d L))
    (ω : ExtLabel (Sites d L) extCells) (Ψ : Cfg (Sites d L) → ℂ) (x : Sites d L) : Prop :=
  partAmpl cell extCells (insert x Y) ω Ψ ≠ 0 ∧
    HasMarkedNeighbor d cell extCells Y ω x

lemma ite_extMarked_eq_ite_hasMarkedNeighbor (d : Dim) {L : ℕ} [NeZero L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (cell : Sites d L → ι) (extCells : Finset ι) (Y : Finset (Sites d L))
    (ω : ExtLabel (Sites d L) extCells) (Ψ : Cfg (Sites d L) → ℂ) (x : Sites d L) :
    (if ExtMarked d cell extCells Y ω Ψ x then
      sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0) =
    (if HasMarkedNeighbor d cell extCells Y ω x then
      sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0) := by
  by_cases hm : HasMarkedNeighbor d cell extCells Y ω x
  · by_cases hp : partAmpl cell extCells (insert x Y) ω Ψ = 0
    · have hex : ¬ ExtMarked d cell extCells Y ω Ψ x := fun h => h.1 hp
      rw [if_neg hex, if_pos hm, hp]
      simp [sqn]
    · have hex : ExtMarked d cell extCells Y ω Ψ x := ⟨hp, hm⟩
      rw [if_pos hex, if_pos hm]
  · have hex : ¬ ExtMarked d cell extCells Y ω Ψ x := fun h => hm h.2
    rw [if_neg hex, if_neg hm]

lemma measurableSet_hasMarkedNeighbor (d : Dim) {L : ℕ} [NeZero L]
    {ι : Type} [DecidableEq ι]
    (cell : Sites d L → ι) (extCells : Finset ι) (Y : Finset (Sites d L))
    (x : Sites d L) :
    MeasurableSet {ω : ExtLabel (Sites d L) extCells |
      HasMarkedNeighbor d cell extCells Y ω x} := by
  have hconst : ∀ P : Prop, MeasurableSet {ω : ExtLabel (Sites d L) extCells | P} := by
    intro P; by_cases hP : P <;> simp [hP]
  have heq : {ω : ExtLabel (Sites d L) extCells |
      HasMarkedNeighbor d cell extCells Y ω x} =
    {ω | cell x ∈ extCells} ∩
      ⋃ y : Sites d L,
        ({ω | (torusGraph d.toNat L).Adj x y} ∩
          if hy : cell y ∈ extCells then
            {ω | y ∈ Y} ∪ {ω | y ∈ (ω ⟨cell y, hy⟩).2}
          else ∅) := by
    ext ω
    simp only [HasMarkedNeighbor, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion]
    refine and_congr_right fun _ => exists_congr fun y => and_congr_right fun _ => ?_
    by_cases hy : cell y ∈ extCells
    · simp [hy]
    · simp [hy]
  rw [heq]
  refine (hconst _).inter (MeasurableSet.iUnion fun y => (hconst _).inter ?_)
  by_cases hy : cell y ∈ extCells
  · rw [dif_pos hy]
    exact (hconst _).union
      ((measurable_flips_label fun B : Finset (Sites d L) => y ∈ B).preimage
        (measurable_pi_apply (⟨cell y, hy⟩ : ↥extCells)))
  · rw [dif_neg hy]
    exact MeasurableSet.empty

private lemma card_torusGraph_neighbors_le (d : Dim) {L : ℕ} [NeZero L] (x : Sites d L) :
    (Finset.univ.filter fun y : Sites d L => (torusGraph d.toNat L).Adj x y).card ≤
      2 * d.toNat := by
  have hsub : (Finset.univ.filter fun y : Sites d L => (torusGraph d.toNat L).Adj x y) ⊆
      (Finset.univ : Finset (Fin d.toNat × Bool)).image
        (fun p => HubbardCoexistence.Phys.Crossover.stepBy p x) := by
    intro y hy
    obtain ⟨p, rfl⟩ :=
      HubbardCoexistence.Phys.Crossover.exists_stepBy (Finset.mem_filter.mp hy).2
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
  calc
    (Finset.univ.filter fun y : Sites d L => (torusGraph d.toNat L).Adj x y).card
      ≤ ((Finset.univ : Finset (Fin d.toNat × Bool)).image
          (fun p => HubbardCoexistence.Phys.Crossover.stepBy p x)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin d.toNat × Bool)).card := Finset.card_image_le
    _ = 2 * d.toNat := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      ring

private lemma pow_dim_ge_25_aux (d : Dim) {l : ℕ} (hl : 5 ≤ l) : 25 ≤ l ^ d.toNat := by
  have hd2 : 2 ≤ d.toNat := by cases d <;> decide
  calc
    25 = 5 ^ 2 := by norm_num
    _ ≤ 5 ^ d.toNat := Nat.pow_le_pow_right (by norm_num) hd2
    _ ≤ l ^ d.toNat := Nat.pow_le_pow_left hl d.toNat

/-- Sharper nearest-neighbor form of **Lemma 8.3 (Marks, `g:lem:marks`)** in dimensions
`2` and `3`: for all `Y`, `Ψ`, and `x`,
`∫ 1(x marked) ‖f_ω(X̂; x)‖² dω ≤ C ⟨Ψ, Σ_graph(x) Ψ⟩`. -/
theorem lemma_8_3_marks_graph (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]
        (l : ℕ) (cell : Sites d L → ι) (extCells : Finset ι)
        (Y : Finset (Sites d L)) (Ψ : Cfg (Sites d L) → ℂ) (x : Sites d L),
        5 ≤ l →
        IsCellPartition d l cell extCells →
        Integrable (fun ω : ExtLabel (Sites d L) extCells =>
          if ExtMarked d cell extCells Y ω Ψ x then
            sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0)
          (extLabelMeasure (Sites d L) extCells) ∧
        ∫ ω : ExtLabel (Sites d L) extCells,
          (if ExtMarked d cell extCells Y ω Ψ x then
            sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0)
          ∂extLabelMeasure (Sites d L) extCells ≤
          C * sigmaGraphForm d l Y x Ψ := by
  refine ⟨(2 * d.toNat : ℝ) * 128 + 8, by positivity, ?_⟩
  intro L _ ι _ _ l cell extCells Y Ψ x hl hpart
  have hfun_eq : (fun ω : ExtLabel (Sites d L) extCells =>
      if ExtMarked d cell extCells Y ω Ψ x then
        sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0) =
    fun ω => if HasMarkedNeighbor d cell extCells Y ω x then
        sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0 := by
    funext ω
    exact ite_extMarked_eq_ite_hasMarkedNeighbor d cell extCells Y ω Ψ x
  rw [hfun_eq]
  obtain ⟨hi_mark, hle_sqn⟩ := restricted_partAmpl_integral cell extCells (insert x Y) Ψ
    (HasMarkedNeighbor d cell extCells Y · x)
    (measurableSet_hasMarkedNeighbor d cell extCells Y x)
  refine ⟨hi_mark, ?_⟩
  have hl_pos : (0 : ℝ) < (l : ℝ) ^ d.toNat := by
    have : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    positivity
  by_cases hnear : ∃ z ∈ Y, torusMaxDist x z ≤ 4 * l
  · -- Near hole (including the case `x ∈ Y` via `z = x`): `sqn Ψ ≤ sigmaGraphForm`
    have hsig : sqn Ψ ≤ sigmaGraphForm d l Y x Ψ := by
      unfold sigmaGraphForm
      rw [if_pos hnear]
      have h1 : 0 ≤ (∑ y : Sites d L,
          if (torusGraph d.toNat L).Adj x y then sitePairs l Y x y Ψ else 0) /
            (l : ℝ) ^ d.toNat :=
        div_nonneg (Finset.sum_nonneg fun y _ => by
          split_ifs <;> [exact sitePairs_nonneg l Y x y Ψ; exact le_rfl]) hl_pos.le
      have h2 : 0 ≤ nearPairs l Y x Ψ / (l : ℝ) ^ (2 * d.toNat) :=
        div_nonneg (nearPairs_nonneg l Y x Ψ) (by positivity)
      linarith
    have hC1 : (1 : ℝ) ≤ (2 * d.toNat : ℝ) * 128 + 8 := by
      have : (0 : ℝ) ≤ (2 * d.toNat : ℝ) * 128 := by positivity
      linarith
    exact hle_sqn.trans (hsig.trans (le_mul_of_one_le_left
      (sigmaGraphForm_nonneg d l Y x Ψ) hC1))
  · -- Far from all holes in `Y` (in particular `x ∉ Y` and `y ∉ Y` for every neighbor `y ~ x`)
    let Nset : Finset (Sites d L) :=
      Finset.univ.filter fun y : Sites d L => (torusGraph d.toNat L).Adj x y ∧ cell y ∈ extCells
    -- For each exterior neighbor `y ∈ Nset`, split `y ∈ B_{D(y)}` into many flips vs few flips
    let Fy_many : Sites d L → ExtLabel (Sites d L) extCells → ℝ := fun y ω =>
      if hy : cell y ∈ extCells then
        if (cellSites cell (insert x Y) (cell y)).card < 16 * (ω ⟨cell y, hy⟩).2.card then
          sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0
      else 0
    let Fy_flip : Sites d L → ExtLabel (Sites d L) extCells → ℝ := fun y ω =>
      if hy : cell y ∈ extCells then
        if y ∈ (ω ⟨cell y, hy⟩).2 ∧
            4 * (ω ⟨cell y, hy⟩).2.card ≤ (cellSites cell (insert x Y) (cell y)).card then
          sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0
      else 0
    have hy_est : ∀ y ∈ Nset,
        Integrable (Fy_many y) (extLabelMeasure (Sites d L) extCells) ∧
        Integrable (Fy_flip y) (extLabelMeasure (Sites d L) extCells) ∧
        ∫ ω, Fy_many y ω ∂extLabelMeasure (Sites d L) extCells ≤
          128 * (nearPairs l Y x Ψ / (l : ℝ) ^ (2 * d.toNat)) ∧
        ∫ ω, Fy_flip y ω ∂extLabelMeasure (Sites d L) extCells ≤
          8 * (sitePairs l Y x y Ψ / (l : ℝ) ^ d.toNat) := by
      intro y hyN
      obtain ⟨hadj, hyE⟩ := (Finset.mem_filter.mp hyN).2
      let iy : ↥extCells := ⟨cell y, hyE⟩
      let Ay := cellSites cell (insert x Y) (cell y)
      have hxy_ne : x ≠ y := (torusGraph d.toNat L).ne_of_adj hadj
      have hyY : y ∉ Y := fun hm =>
        hnear ⟨y, hm, (torusMaxDist_le_one_of_adj hadj).trans (by omega)⟩
      have hy_mem : y ∈ Ay := by
        simp [Ay, cellSites, Finset.mem_insert, hxy_ne.symm, hyY]
      have hDy_near : ∀ z ∈ cellOf cell (cell y), torusMaxDist x z ≤ 4 * l := by
        intro z hz
        have hcz : cell z = cell y := (Finset.mem_filter.mp hz).2
        have h1 := torusMaxDist_le_one_of_adj hadj
        have h2 := hpart.diam_le y z hyE hcz.symm
        have htr := torusMaxDist_triangle x y z
        omega
      have hDy_sub : (cellOf cell (cell y)).erase x ⊆ Ay := by
        intro z hz
        obtain ⟨hzx, hzD⟩ := Finset.mem_erase.mp hz
        have hcz : cell z = cell y := (Finset.mem_filter.mp hzD).2
        have hzY : z ∉ Y := fun hm => hnear ⟨z, hm, hDy_near z hzD⟩
        simp [Ay, cellSites, hcz, hzx, hzY]
      have h25 : 25 ≤ l ^ d.toNat := pow_dim_ge_25_aux d hl
      have hD_lo : l ^ d.toNat ≤ (cellOf cell (cell y)).card := hpart.card_lo y hyE
      have hAy_lo : l ^ d.toNat - 1 ≤ Ay.card := by
        have herase : (cellOf cell (cell y)).card - 1 ≤
            ((cellOf cell (cell y)).erase x).card := Finset.pred_card_le_card_erase
        have hsub_c := Finset.card_le_card hDy_sub
        omega
      have h2Ay : (l : ℝ) ^ d.toNat ≤ 2 * (Ay.card : ℝ) := by
        exact_mod_cast (show l ^ d.toNat ≤ 2 * Ay.card by omega)
      have hAy_pos : (0 : ℝ) < Ay.card := by
        exact_mod_cast (show 0 < Ay.card by omega)
      have hAy_valid : ∀ q ∈ Ay, q ∉ insert x Y ∧ Near (4 * l) x q := by
        intro q hq
        obtain ⟨hqc, hqX⟩ := (Finset.mem_filter.mp hq).2
        have hqd : torusMaxDist x q ≤ 4 * l :=
          hDy_near q (by simp [cellOf, hqc])
        exact ⟨hqX, (near_iff_torusMaxDist_le (4 * l) x q).mpr hqd⟩
      have hfm_eq : Fy_many y = fun ω =>
          if Ay.card < 16 * (ω iy).2.card then
            sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0 := by
        funext ω; simp [Fy_many, hyE, iy, Ay]
      have hff_eq : Fy_flip y = fun ω =>
          if y ∈ (ω iy).2 ∧ 4 * (ω iy).2.card ≤ Ay.card then
            sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0 := by
        funext ω; simp [Fy_flip, hyE, iy, Ay]
      obtain ⟨him, heqm⟩ := integral_partAmpl_one_cell cell extCells (insert x Y) Ψ iy
        (fun p => Ay.card < 16 * p.2.card)
        (measurable_flips_label fun B => Ay.card < 16 * B.card)
      obtain ⟨hif, heqf⟩ := integral_partAmpl_one_cell cell extCells (insert x Y) Ψ iy
        (fun p => y ∈ p.2 ∧ 4 * p.2.card ≤ Ay.card)
        (measurable_flips_label fun B => y ∈ B ∧ 4 * B.card ≤ Ay.card)
      rw [hfm_eq, hff_eq]
      refine ⟨him, hif, ?_, ?_⟩
      · rw [heqm]
        change ∫ p : Label (Sites d L), (if Ay.card < 16 * p.2.card then
            partNorm Ay (cellVec Ay p) Ψ else 0) ∂labelMeasure (Sites d L) ≤ _
        refine (many_flips Ay Ψ).trans ?_
        have hnear_Ay : ∑ p ∈ Ay, ∑ q ∈ Ay.erase p, pairE p q Ψ ≤ nearPairs l Y x Ψ := by
          unfold nearPairs
          calc
            ∑ p ∈ Ay, ∑ q ∈ Ay.erase p, pairE p q Ψ
              ≤ ∑ p ∈ Ay, (if Near (4 * l) x p then sitePairs l Y x p Ψ else 0) := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hpv := hAy_valid p hp
                rw [if_pos hpv.2]
                unfold sitePairs
                calc
                  ∑ q ∈ Ay.erase p, pairE p q Ψ =
                      ∑ q ∈ Ay.erase p,
                        (if p ≠ q ∧ p ∉ insert x Y ∧ q ∉ insert x Y ∧ Near (4 * l) x q then
                          pairE p q Ψ else 0) := by
                    refine Finset.sum_congr rfl fun q hq => ?_
                    have hqv := hAy_valid q (Finset.mem_of_mem_erase hq)
                    rw [if_pos ⟨(Finset.ne_of_mem_erase hq).symm, hpv.1, hqv.1, hqv.2⟩]
                  _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                      fun q _ _ => by split_ifs <;> [exact spinPairE_nn p q Ψ; exact le_rfl]
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun p _ _ => by split_ifs <;> [exact sitePairs_nonneg l Y x p Ψ; exact le_rfl]
        have hinv2 : 32 / (Ay.card : ℝ) ^ 2 ≤ 128 / (l : ℝ) ^ (2 * d.toNat) := by
          have hpow2 : (l : ℝ) ^ (2 * d.toNat) = ((l : ℝ) ^ d.toNat) ^ 2 := by
            rw [mul_comm, pow_mul]
          rw [hpow2, div_le_div_iff₀ (pow_pos hAy_pos 2) (pow_pos hl_pos 2)]
          nlinarith
        calc
          32 / (Ay.card : ℝ) ^ 2 * ∑ p ∈ Ay, ∑ q ∈ Ay.erase p, pairE p q Ψ
            ≤ 128 / (l : ℝ) ^ (2 * d.toNat) * nearPairs l Y x Ψ :=
              mul_le_mul hinv2 hnear_Ay
                (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => spinPairE_nn p q Ψ)
                (by positivity)
          _ = 128 * (nearPairs l Y x Ψ / (l : ℝ) ^ (2 * d.toNat)) := by ring
      · rw [heqf]
        change ∫ p : Label (Sites d L), (if y ∈ p.2 ∧ 4 * p.2.card ≤ Ay.card then
            partNorm Ay (cellVec Ay p) Ψ else 0) ∂labelMeasure (Sites d L) ≤ _
        refine (lemma_3_2_flip Ay y hy_mem Ψ).trans ?_
        have hsite_Ay : ∑ q ∈ Ay.erase y, pairE y q Ψ ≤ sitePairs l Y x y Ψ := by
          unfold sitePairs
          have hyv := hAy_valid y hy_mem
          calc
            ∑ q ∈ Ay.erase y, pairE y q Ψ =
                ∑ q ∈ Ay.erase y,
                  (if y ≠ q ∧ y ∉ insert x Y ∧ q ∉ insert x Y ∧ Near (4 * l) x q then
                    pairE y q Ψ else 0) := by
              refine Finset.sum_congr rfl fun q hq => ?_
              have hqv := hAy_valid q (Finset.mem_of_mem_erase hq)
              rw [if_pos ⟨(Finset.ne_of_mem_erase hq).symm, hyv.1, hqv.1, hqv.2⟩]
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun q _ _ => by split_ifs <;> [exact spinPairE_nn y q Ψ; exact le_rfl]
        have hinv1 : 4 / (Ay.card : ℝ) ≤ 8 / (l : ℝ) ^ d.toNat := by
          rw [div_le_div_iff₀ hAy_pos hl_pos]; linarith
        calc
          4 / (Ay.card : ℝ) * ∑ q ∈ Ay.erase y, pairE y q Ψ
            ≤ 8 / (l : ℝ) ^ d.toNat * sitePairs l Y x y Ψ :=
              mul_le_mul hinv1 hsite_Ay
                (Finset.sum_nonneg fun q _ => spinPairE_nn y q Ψ) (by positivity)
          _ = 8 * (sitePairs l Y x y Ψ / (l : ℝ) ^ d.toNat) := by ring
    -- Sum over `y ∈ Nset`
    have hsum_int : Integrable (fun ω => ∑ y ∈ Nset, (Fy_many y ω + Fy_flip y ω))
        (extLabelMeasure (Sites d L) extCells) :=
      integrable_finsetSum Nset fun y hyN =>
        integrable_add_pt (hy_est y hyN).1 (hy_est y hyN).2.1
    have hpt_le : ∀ ω : ExtLabel (Sites d L) extCells,
        (if HasMarkedNeighbor d cell extCells Y ω x then
          sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0) ≤
        ∑ y ∈ Nset, (Fy_many y ω + Fy_flip y ω) := by
      intro ω
      have hnn : ∀ y ∈ Nset, 0 ≤ Fy_many y ω + Fy_flip y ω := by
        intro y _
        dsimp only [Fy_many, Fy_flip]
        refine add_nonneg ?_ ?_
        · split_ifs <;> [exact sqn_nn _; exact le_rfl; exact le_rfl]
        · split_ifs <;> [exact sqn_nn _; exact le_rfl; exact le_rfl]
      split_ifs with hmark
      · obtain ⟨_, y, hadj, hyE, hy_or⟩ := hmark
        have hyN : y ∈ Nset := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hadj, hyE⟩
        have hyY : y ∉ Y := fun hm =>
          hnear ⟨y, hm, (torusMaxDist_le_one_of_adj hadj).trans (by omega)⟩
        have hyB : y ∈ (ω ⟨cell y, hyE⟩).2 := hy_or.resolve_left hyY
        refine le_trans ?_ (Finset.single_le_sum hnn hyN)
        dsimp only [Fy_many, Fy_flip]
        rw [dif_pos hyE, dif_pos hyE]
        by_cases h16 : (cellSites cell (insert x Y) (cell y)).card <
            16 * (ω ⟨cell y, hyE⟩).2.card
        · rw [if_pos h16]
          have h2 : 0 ≤ if y ∈ (ω ⟨cell y, hyE⟩).2 ∧
              4 * (ω ⟨cell y, hyE⟩).2.card ≤ (cellSites cell (insert x Y) (cell y)).card then
            sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0 :=
            by split_ifs <;> [exact sqn_nn _; exact le_rfl]
          linarith
        · have h4 : 4 * (ω ⟨cell y, hyE⟩).2.card ≤
              (cellSites cell (insert x Y) (cell y)).card := by omega
          rw [if_neg h16, if_pos ⟨hyB, h4⟩, zero_add]
      · exact Finset.sum_nonneg hnn
    refine (integral_mono hi_mark hsum_int hpt_le).trans ?_
    rw [integral_finsetSum Nset fun y hyN =>
      integrable_add_pt (hy_est y hyN).1 (hy_est y hyN).2.1]
    calc
      ∑ y ∈ Nset, ∫ ω, (Fy_many y ω + Fy_flip y ω) ∂extLabelMeasure (Sites d L) extCells
        = ∑ y ∈ Nset, (∫ ω, Fy_many y ω ∂extLabelMeasure (Sites d L) extCells +
            ∫ ω, Fy_flip y ω ∂extLabelMeasure (Sites d L) extCells) :=
          Finset.sum_congr rfl fun y hyN =>
            integral_add (hy_est y hyN).1 (hy_est y hyN).2.1
      _ ≤ ∑ y ∈ Nset, (128 * (nearPairs l Y x Ψ / (l : ℝ) ^ (2 * d.toNat)) +
            8 * (sitePairs l Y x y Ψ / (l : ℝ) ^ d.toNat)) :=
          Finset.sum_le_sum fun y hyN =>
            add_le_add (hy_est y hyN).2.2.1 (hy_est y hyN).2.2.2
      _ = (Nset.card : ℝ) * 128 * (nearPairs l Y x Ψ / (l : ℝ) ^ (2 * d.toNat)) +
            8 * ((∑ y ∈ Nset, sitePairs l Y x y Ψ) / (l : ℝ) ^ d.toNat) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum, ← Finset.sum_div]
          ring
      _ ≤ ((2 * d.toNat : ℝ) * 128 + 8) * sigmaGraphForm d l Y x Ψ := by
          have hcardN : Nset.card ≤ 2 * d.toNat := by
            refine (Finset.card_le_card fun y hy => ?_).trans (card_torusGraph_neighbors_le d x)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2.1⟩
          have hcardR : (Nset.card : ℝ) ≤ 2 * d.toNat := by exact_mod_cast hcardN
          have hsub_site : ∑ y ∈ Nset, sitePairs l Y x y Ψ ≤
              ∑ y : Sites d L, if (torusGraph d.toNat L).Adj x y then
                sitePairs l Y x y Ψ else 0 := by
            calc
              ∑ y ∈ Nset, sitePairs l Y x y Ψ =
                  ∑ y ∈ Nset, (if (torusGraph d.toNat L).Adj x y then
                    sitePairs l Y x y Ψ else 0) :=
                Finset.sum_congr rfl fun y hy =>
                  (if_pos (Finset.mem_filter.mp hy).2.1).symm
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Nset)
                  fun y _ _ => by split_ifs <;> [exact sitePairs_nonneg l Y x y Ψ; exact le_rfl]
          have h1 : (Nset.card : ℝ) * 128 * (nearPairs l Y x Ψ / (l : ℝ) ^ (2 * d.toNat)) ≤
              (2 * d.toNat : ℝ) * 128 * (nearPairs l Y x Ψ / (l : ℝ) ^ (2 * d.toNat)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcardR (by norm_num))
              (div_nonneg (nearPairs_nonneg l Y x Ψ) (by positivity))
          have h2 : 8 * ((∑ y ∈ Nset, sitePairs l Y x y Ψ) / (l : ℝ) ^ d.toNat) ≤
              8 * ((∑ y : Sites d L, if (torusGraph d.toNat L).Adj x y then
                sitePairs l Y x y Ψ else 0) / (l : ℝ) ^ d.toNat) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub_site hl_pos.le)
              (by norm_num)
          have hsp_nn : 0 ≤ (∑ y : Sites d L, if (torusGraph d.toNat L).Adj x y then
              sitePairs l Y x y Ψ else 0) / (l : ℝ) ^ d.toNat :=
            div_nonneg (Finset.sum_nonneg fun y _ => by
              split_ifs <;> [exact sitePairs_nonneg l Y x y Ψ; exact le_rfl]) hl_pos.le
          have hnp_nn : 0 ≤ nearPairs l Y x Ψ / (l : ℝ) ^ (2 * d.toNat) :=
            div_nonneg (nearPairs_nonneg l Y x Ψ) (by positivity)
          have h2d_nn : (0 : ℝ) ≤ (2 * d.toNat : ℝ) * 128 := by positivity
          unfold sigmaGraphForm
          rw [if_neg hnear, add_zero]
          nlinarith

/-- **Lemma 8.3 (Marks, `g:lem:marks`)** in dimensions `2` and `3`:
for all `Y = X̂`, `Ψ = f(X̂; x)`, and `x`,
`∫ 1(x marked) ‖f_ω(X̂; x)‖² dω ≤ C ⟨f(X̂; x), Σ(x) f(X̂; x)⟩`. -/
theorem lemma_8_3_marks (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]
        (l : ℕ) (cell : Sites d L → ι) (extCells : Finset ι)
        (Y : Finset (Sites d L)) (Ψ : Cfg (Sites d L) → ℂ) (x : Sites d L),
        5 ≤ l →
        IsCellPartition d l cell extCells →
        Integrable (fun ω : ExtLabel (Sites d L) extCells =>
          if ExtMarked d cell extCells Y ω Ψ x then
            sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0)
          (extLabelMeasure (Sites d L) extCells) ∧
        ∫ ω : ExtLabel (Sites d L) extCells,
          (if ExtMarked d cell extCells Y ω Ψ x then
            sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0)
          ∂extLabelMeasure (Sites d L) extCells ≤
          C * sigmaForm d l Y x Ψ := by
  obtain ⟨C, hC, hest⟩ := lemma_8_3_marks_graph d
  refine ⟨C, hC, ?_⟩
  intro L _ ι _ _ l cell extCells Y Ψ x hl hpart
  obtain ⟨hi, hle⟩ := hest l cell extCells Y Ψ x hl hpart
  exact ⟨hi, hle.trans (mul_le_mul_of_nonneg_left
    (sigmaGraphForm_le_sigmaForm d l Y x Ψ) hC.le)⟩

/-- Specialization of **Lemma 8.3** to a hole family `g` (`IsHoleFamily Y g`). -/
theorem lemma_8_3_marks_holeFamily (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]
        (l : ℕ) (cell : Sites d L → ι) (extCells : Finset ι)
        (Y : Finset (Sites d L)) (g : Sites d L → Cfg (Sites d L) → ℂ) (x : Sites d L),
        5 ≤ l →
        IsCellPartition d l cell extCells →
        IsHoleFamily Y g →
        Integrable (fun ω : ExtLabel (Sites d L) extCells =>
          if ExtMarked d cell extCells Y ω (g x) x then
            sqn (partAmpl cell extCells (insert x Y) ω (g x)) else 0)
          (extLabelMeasure (Sites d L) extCells) ∧
        ∫ ω : ExtLabel (Sites d L) extCells,
          (if ExtMarked d cell extCells Y ω (g x) x then
            sqn (partAmpl cell extCells (insert x Y) ω (g x)) else 0)
          ∂extLabelMeasure (Sites d L) extCells ≤
          C * sigmaForm d l Y x (g x) := by
  obtain ⟨C, hC, hest⟩ := lemma_8_3_marks d
  exact ⟨C, hC, fun l cell extCells Y g x hl hpart _ => hest l cell extCells Y (g x) x hl hpart⟩

end MarkedSites

/-! ## Transformation of `cellVec` and `partAmpl` under site exchanges inside `E` -/

section ExteriorSwapTransform

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

private lemma swap_mem_of_notMem_pair (B : Finset V) {x y : V}
    (hx : x ∉ B) (hy : y ∉ B) (z : V) :
    Equiv.swap x y z ∈ B ↔ z ∈ B := by
  by_cases hzx : z = x
  · subst hzx; simp [hx, hy]
  · by_cases hzy : z = y
    · subst hzy; simp [hx, hy]
    · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]

private lemma prodVec_swap_image (A : Finset V) (χ : Fin 2 → ℂ) (B : Finset V)
    {x y : V} (hx : x ∉ B) (hy : y ∉ B) (σ : Cfg V) :
    prodVec (A.image (Equiv.swap x y)) χ B σ = prodVec A χ B (swapCfg x y σ) := by
  unfold prodVec
  rw [Finset.prod_image (fun z _ w _ h => (Equiv.swap x y).injective h)]
  refine Finset.prod_congr rfl fun z _ => ?_
  change flipVec χ B (Equiv.swap x y z) (σ (Equiv.swap x y z)) =
    flipVec χ B z (σ (Equiv.swap x y z))
  simp only [flipVec, swap_mem_of_notMem_pair B hx hy z]

private lemma siteOp_swap_image (x y z : V) (m : Matrix (Fin 2) (Fin 2) ℂ) (σ τ : Cfg V) :
    siteOp (Equiv.swap x y z) m σ τ = siteOp z m (swapCfg x y σ) (swapCfg x y τ) := by
  have hcond : (∀ w, w ≠ Equiv.swap x y z → σ w = τ w) ↔
      (∀ w, w ≠ z → swapCfg x y σ w = swapCfg x y τ w) := by
    constructor
    · intro h w hw
      exact h (Equiv.swap x y w) (fun heq => hw ((Equiv.swap x y).injective heq))
    · intro h w hw
      have hne : Equiv.swap x y w ≠ z := fun heq => hw (by
        have hh := congrArg (Equiv.swap x y) heq
        simpa using hh)
      simpa [swapCfg] using h (Equiv.swap x y w) hne
  change (if ∀ w, w ≠ Equiv.swap x y z → σ w = τ w then
      m (σ (Equiv.swap x y z)) (τ (Equiv.swap x y z)) else 0) =
    (if ∀ w, w ≠ z → swapCfg x y σ w = swapCfg x y τ w then
      m (swapCfg x y σ z) (swapCfg x y τ z) else 0)
  by_cases h : ∀ w, w ≠ z → swapCfg x y σ w = swapCfg x y τ w
  · rw [if_pos (hcond.mpr h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (hcond.mp h')), if_neg h]

private lemma spinA_swap_image (A : Finset V) (x y : V) (a : Fin 3) (σ τ : Cfg V) :
    spinA (A.image (Equiv.swap x y)) a σ τ = spinA A a (swapCfg x y σ) (swapCfg x y τ) := by
  simp only [spinA, Matrix.sum_apply]
  rw [Finset.sum_image (fun z _ w _ h => (Equiv.swap x y).injective h)]
  exact Finset.sum_congr rfl fun z _ => siteOp_swap_image x y z _ σ τ

private lemma totSq_swap_image (A : Finset V) (x y : V) (σ τ : Cfg V) :
    totSq (A.image (Equiv.swap x y)) σ τ = totSq A (swapCfg x y σ) (swapCfg x y τ) := by
  simp only [totSq, Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [spinA_swap_image]
  exact sum_swapCfg x y (fun ρ => spinA A a (swapCfg x y σ) ρ * spinA A a ρ (swapCfg x y τ))

private def swapOpHom (x y : V) : Op V →⋆ₐ[ℝ] Op V where
  toFun M := fun σ τ => M (swapCfg x y σ) (swapCfg x y τ)
  map_one' := by
    funext σ τ
    simp only [Matrix.one_apply]
    have hinj : Function.Injective (swapCfg x y) :=
      (Function.Involutive.toPerm (swapCfg x y) (swapCfg_swapCfg x y)).injective
    by_cases h : σ = τ
    · simp [h]
    · rw [if_neg h, if_neg (fun h' => h (hinj h'))]
  map_mul' M N := by
    funext σ τ
    simp only [Matrix.mul_apply]
    exact (sum_swapCfg x y fun ρ => M (swapCfg x y σ) ρ * N ρ (swapCfg x y τ)).symm
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    funext σ τ
    simp only [Matrix.algebraMap_matrix_apply]
    have hinj : Function.Injective (swapCfg x y) :=
      (Function.Involutive.toPerm (swapCfg x y) (swapCfg_swapCfg x y)).injective
    by_cases h : σ = τ
    · simp [h]
    · rw [if_neg h, if_neg (fun h' => h (hinj h'))]
  map_star' _ := rfl

private lemma spinProj_swap_image (A : Finset V) (x y : V) (k : ℕ) (σ τ : Cfg V) :
    spinProj (A.image (Equiv.swap x y)) k σ τ = spinProj A k (swapCfg x y σ) (swapCfg x y τ) := by
  have hM : totSq (A.image (Equiv.swap x y)) =
      fun σ' τ' => totSq A (swapCfg x y σ') (swapCfg x y τ') :=
    funext fun σ' => funext fun τ' => totSq_swap_image A x y σ' τ'
  have hSA : IsSelfAdjoint (totSq A) := totSq_isSelfAdjoint A
  have hSA' : IsSelfAdjoint (swapOpHom x y (totSq A)) := hSA.map (swapOpHom x y)
  have hc : Continuous (swapOpHom (V := V) x y) :=
    continuous_matrix fun σ' τ' => continuous_id.matrix_elem (swapCfg x y σ') (swapCfg x y τ')
  unfold spinProj
  rw [hM]
  set lam := (k : ℝ) / 2 * ((k : ℝ) / 2 + 1)
  exact congrFun (congrFun ((StarAlgHom.map_cfc (swapOpHom x y)
    (fun t : ℝ => if t = lam then (1 : ℝ) else 0) (totSq A)
    ((Matrix.finite_real_spectrum (A := totSq A)).continuousOn _) hc hSA hSA').symm) σ) τ

/-- Equivariance of `cellVec` under exchanging two sites `x, y` outside the flipped set `p.2`. -/
theorem cellVec_swap_image (A : Finset V) (x y : V) (p : Label V)
    (hx : x ∉ p.2) (hy : y ∉ p.2) (σ : Cfg V) :
    cellVec (A.image (Equiv.swap x y)) p σ = cellVec A p (swapCfg x y σ) := by
  have hfix : ∀ z ∈ p.2, Equiv.swap x y z = z := fun z hz =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ hz)) (fun h => hy (h ▸ hz))
  have hsub : p.2 ⊆ A.image (Equiv.swap x y) ↔ p.2 ⊆ A := by
    constructor
    · intro h z hz
      obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp (h hz)
      have hwz' : w = z := (Equiv.swap x y).injective (hwz.trans (hfix z hz).symm)
      exact hwz' ▸ hw
    · intro h z hz
      exact Finset.mem_image.mpr ⟨z, h hz, hfix z hz⟩
  have hcard : (A.image (Equiv.swap x y)).card = A.card :=
    Finset.card_image_of_injective A (Equiv.swap x y).injective
  simp only [cellVec, hsub, hcard]
  by_cases hv : p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card
  · simp only [if_pos hv, Pi.smul_apply, smul_eq_mul]
    congr 1
    change (∑ τ : Cfg V, spinProj (A.image (Equiv.swap x y)) (A.card - 2 * p.2.card) σ τ *
        prodVec (A.image (Equiv.swap x y)) (dirVec p.1) p.2 τ) =
      ∑ τ : Cfg V, spinProj A (A.card - 2 * p.2.card) (swapCfg x y σ) τ *
        prodVec A (dirVec p.1) p.2 τ
    calc
      _ = ∑ τ : Cfg V,
          spinProj A (A.card - 2 * p.2.card) (swapCfg x y σ) (swapCfg x y τ) *
            prodVec A (dirVec p.1) p.2 (swapCfg x y τ) := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [spinProj_swap_image, prodVec_swap_image A (dirVec p.1) p.2 hx hy τ]
      _ = _ := sum_swapCfg x y (fun τ =>
        spinProj A (A.card - 2 * p.2.card) (swapCfg x y σ) τ *
          prodVec A (dirVec p.1) p.2 τ)
  · simp only [if_neg hv, Pi.zero_apply]

/-- Matching of `extSpinSites` spin configurations across an exterior hop between `x, y ∈ E \ Y`:
when `τ` carries dummy spin `0` on `(E \ Y)` (including at `x` and `y`), agreeing with `τ`
outside `T_y = E \ ({y} ∪ Y)` on `swapCfg x y σ` is equivalent to agreeing with `τ` outside
`T_x = E \ ({x} ∪ Y)` on `σ`. -/
private lemma extSpinSites_hop_match {cell : V → ι} {extCells : Finset ι} {Y : Finset V}
    {x y : V} (hxE : cell x ∈ extCells) (hyE : cell y ∈ extCells)
    (hxY : x ∉ Y) (hyY : y ∉ Y) {τ : Cfg V} (hτx : τ x = 0) (hτy : τ y = 0) (σ : Cfg V) :
    (∀ w, w ∉ extSpinSites cell extCells (insert y Y) → swapCfg x y σ w = τ w) ↔
      (∀ w, w ∉ extSpinSites cell extCells (insert x Y) → σ w = τ w) := by
  by_cases hxy : x = y
  · subst hxy
    simp [swapCfg]
  · have hxTx : x ∉ extSpinSites cell extCells (insert x Y) := by
      simp [mem_extSpinSites_iff]
    have hyTx : y ∈ extSpinSites cell extCells (insert x Y) := by
      simp [mem_extSpinSites_iff, hyE, Ne.symm hxy, hyY]
    have hyTy : y ∉ extSpinSites cell extCells (insert y Y) := by
      simp [mem_extSpinSites_iff]
    have hxTy : x ∈ extSpinSites cell extCells (insert y Y) := by
      simp [mem_extSpinSites_iff, hxE, hxy, hxY]
    constructor
    · intro h w hwTx
      by_cases hwx : w = x
      · subst hwx
        have hy := h y hyTy
        simpa [swapCfg, hτy, hτx] using hy
      · have hwy : w ≠ y := fun e => hwTx (e ▸ hyTx)
        have hwTy : w ∉ extSpinSites cell extCells (insert y Y) := by
          rw [mem_extSpinSites_iff, Finset.mem_insert, not_or] at hwTx ⊢
          intro h'
          exact hwTx ⟨h'.1, hwx, h'.2.2⟩
        simpa [swapCfg, Equiv.swap_apply_of_ne_of_ne hwx hwy] using h w hwTy
    · intro h w hwTy
      by_cases hwy : w = y
      · subst hwy
        have hx := h x hxTx
        simpa [swapCfg, hτx, hτy] using hx
      · have hwx : w ≠ x := fun e => hwTy (e ▸ hxTy)
        have hwTx : w ∉ extSpinSites cell extCells (insert x Y) := by
          rw [mem_extSpinSites_iff, Finset.mem_insert, not_or] at hwTy ⊢
          intro h'
          exact hwTy ⟨h'.1, hwy, h'.2.2⟩
        simpa [swapCfg, Equiv.swap_apply_of_ne_of_ne hwx hwy] using h w hwTx

/-- Invariance of `partAmpl` when a hole hops inside a single exterior cell `D ⊆ E`
between two unflipped sites `x, y ∉ B_D` (`cell x = cell y ∈ extCells`). -/
theorem partAmpl_swap_same_cell (cell : V → ι) (extCells : Finset ι) (Y : Finset V)
    {x y : V} (hxE : cell x ∈ extCells) (hcell : cell x = cell y)
    (hxY : x ∉ Y) (hyY : y ∉ Y) (ω : ExtLabel V extCells)
    (hBx : x ∉ (ω ⟨cell x, hxE⟩).2) (hBy : y ∉ (ω ⟨cell x, hxE⟩).2)
    (Ψ : Cfg V → ℂ) (hΨ : Dummy (insert x Y) Ψ) :
    partAmpl cell extCells (insert y Y) ω (fun σ => Ψ (swapCfg x y σ)) =
      partAmpl cell extCells (insert x Y) ω Ψ := by
  have hyE : cell y ∈ extCells := hcell ▸ hxE
  have hΨx : ∀ σ : Cfg V, σ x ≠ 0 → Ψ σ = 0 :=
    fun σ hne => hΨ σ ⟨x, Finset.mem_insert_self x Y, hne⟩
  have hcell_img : ∀ k : ↥extCells,
      cellSites cell (insert y Y) k.1 =
        (cellSites cell (insert x Y) k.1).image (Equiv.swap x y) := by
    intro k
    have hmem : ∀ z : V, Equiv.swap x y z ∈ cellSites cell (insert x Y) k.1 ↔
        z ∈ cellSites cell (insert y Y) k.1 := by
      intro z
      by_cases hzx : z = x
      · rw [hzx]
        by_cases hxy : x = y
        · rw [hxy]; simp [cellSites]
        · simp [cellSites, hcell, hxY, hyY, hxy, Ne.symm hxy]
      · by_cases hzy : z = y
        · rw [hzy]; simp [cellSites]
        · simp [cellSites, Equiv.swap_apply_of_ne_of_ne hzx hzy, hzx, hzy]
    ext z
    constructor
    · intro hz
      exact Finset.mem_image.mpr ⟨Equiv.swap x y z, (hmem z).mpr hz, by simp⟩
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      exact (hmem (Equiv.swap x y w)).mp (by simpa using hw)
  have hprod_swap : ∀ σ : Cfg V,
      extProdVec cell extCells (insert y Y) ω (swapCfg x y σ) =
        extProdVec cell extCells (insert x Y) ω σ := by
    intro σ
    unfold extProdVec
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk : k = ⟨cell x, hxE⟩
    · subst hk
      rw [hcell_img, cellVec_swap_image _ x y _ hBx hBy, swapCfg_swapCfg]
    · by_cases hB : x ∉ (ω k).2 ∧ y ∉ (ω k).2
      · rw [hcell_img, cellVec_swap_image _ x y _ hB.1 hB.2, swapCfg_swapCfg]
      · have hck : cell x ≠ k.1 := fun he => hk (Subtype.ext he.symm)
        have hnot_sub : ∀ X : Finset V, ¬ (ω k).2 ⊆ cellSites cell X k.1 := by
          intro X hs
          apply hB
          refine ⟨fun hx' => hck (Finset.mem_filter.mp (hs hx')).2.1,
            fun hy' => hck (hcell.trans (Finset.mem_filter.mp (hs hy')).2.1)⟩
        simp [cellVec, hnot_sub]
  funext τ
  unfold partAmpl partialInner
  set T_x := extSpinSites cell extCells (insert x Y)
  set T_y := extSpinSites cell extCells (insert y Y)
  by_cases hxy : x = y
  · subst hxy
    have hsw_id : ∀ σ, swapCfg x x σ = σ := fun σ => by funext z; simp [swapCfg]
    simp [T_x, T_y, hsw_id]
  · have hxTx : x ∉ T_x := by simp [T_x, mem_extSpinSites_iff]
    have hyTx : y ∈ T_x := by simp [T_x, mem_extSpinSites_iff, hyE, Ne.symm hxy, hyY]
    have hyTy : y ∉ T_y := by simp [T_y, mem_extSpinSites_iff]
    have hxTy : x ∈ T_y := by simp [T_y, mem_extSpinSites_iff, hxE, hxy, hxY]
    by_cases hτTx : ∀ z ∈ T_x, τ z = 0
    · rw [if_pos hτTx]
      have hτy : τ y = 0 := hτTx y hyTx
      by_cases hτx : τ x = 0
      · have hτTy : ∀ z ∈ T_y, τ z = 0 := by
          intro z hz
          by_cases hzx : z = x
          · exact hzx ▸ hτx
          · exact hτTx z (mem_extSpinSites_iff.mpr ⟨(mem_extSpinSites_iff.mp hz).1, by
              rw [Finset.mem_insert, not_or]
              exact ⟨hzx, fun hzY => (mem_extSpinSites_iff.mp hz).2
                (Finset.mem_insert_of_mem hzY)⟩⟩)
        rw [if_pos hτTy, ← sum_swapCfg x y (fun σ =>
          if ∀ z, z ∉ T_y → σ z = τ z then
            conj (extProdVec cell extCells (insert y Y) ω σ) * Ψ (swapCfg x y σ) else 0)]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hcond := extSpinSites_hop_match hxE hyE hxY hyY hτx hτy σ
        by_cases hc : ∀ z, z ∉ T_x → σ z = τ z
        · rw [if_pos (hcond.mpr hc), if_pos hc, swapCfg_swapCfg, hprod_swap]
        · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]
      · have hnotTy : ¬ (∀ z ∈ T_y, τ z = 0) := fun h => hτx (h x hxTy)
        rw [if_neg hnotTy]
        symm
        refine Finset.sum_eq_zero fun σ _ => ?_
        split_ifs with hσ
        · rw [hΨx σ (by rw [hσ x hxTx]; exact hτx), mul_zero]
        · rfl
    · rw [if_neg hτTx]
      by_cases hτTy : ∀ z ∈ T_y, τ z = 0
      · rw [if_pos hτTy]
        have hτy_ne : τ y ≠ 0 := by
          intro hy0
          apply hτTx
          intro z hz
          by_cases hzy : z = y
          · exact hzy ▸ hy0
          · exact hτTy z (mem_extSpinSites_iff.mpr ⟨(mem_extSpinSites_iff.mp hz).1, by
              rw [Finset.mem_insert, not_or]
              exact ⟨hzy, fun hzY => (mem_extSpinSites_iff.mp hz).2
                (Finset.mem_insert_of_mem hzY)⟩⟩)
        refine Finset.sum_eq_zero fun σ _ => ?_
        split_ifs with hσ
        · have hsw : swapCfg x y σ x ≠ 0 := by
            simpa [swapCfg, hσ y hyTy] using hτy_ne
          dsimp only
          rw [hΨx (swapCfg x y σ) hsw, mul_zero]
        · rfl
      · rw [if_neg hτTy]

/-- Exterior free-bond bound inside a single cell `D ⊆ E` (`cell x = cell y ∈ extCells`):
over unflipped endpoints `x, y ∉ B_D`, `∫ ‖F_ω(X̂; y) - F_ω(X̂; x)‖² dω ≤ ‖f(X̂; y) - U_{yx} f(X̂; x)‖²`. -/
theorem free_bond_ext_bound (cell : V → ι) (extCells : Finset ι) (Y : Finset V)
    {x y : V} (hxE : cell x ∈ extCells) (hcell : cell x = cell y)
    (hxY : x ∉ Y) (hyY : y ∉ Y) (Ψ Φ : Cfg V → ℂ) (hΨ : Dummy (insert x Y) Ψ) :
    let i₀ : ↥extCells := ⟨cell x, hxE⟩
    Integrable (fun ω : ExtLabel V extCells =>
      if x ∉ (ω i₀).2 ∧ y ∉ (ω i₀).2 then
        spinorSqn (fun j τ =>
          extSpinorVec cell extCells Y ω Φ y j τ -
            extSpinorVec cell extCells Y ω Ψ x j τ)
      else 0) (extLabelMeasure V extCells) ∧
    ∫ ω : ExtLabel V extCells,
      (if x ∉ (ω i₀).2 ∧ y ∉ (ω i₀).2 then
        spinorSqn (fun j τ =>
          extSpinorVec cell extCells Y ω Φ y j τ -
            extSpinorVec cell extCells Y ω Ψ x j τ)
      else 0) ∂extLabelMeasure V extCells ≤
      sqn (hopFromTo Ψ Φ x y) := by
  intro i₀
  have hyE : cell y ∈ extCells := hcell ▸ hxE
  have hi_eq : (⟨cell y, hyE⟩ : ↥extCells) = i₀ := Subtype.ext hcell.symm
  have hfun : (fun ω : ExtLabel V extCells =>
      if x ∉ (ω i₀).2 ∧ y ∉ (ω i₀).2 then
        spinorSqn (fun j τ =>
          extSpinorVec cell extCells Y ω Φ y j τ -
            extSpinorVec cell extCells Y ω Ψ x j τ)
      else 0) =
    fun ω => if x ∉ (ω i₀).2 ∧ y ∉ (ω i₀).2 then
        sqn (partAmpl cell extCells (insert y Y) ω (hopFromTo Ψ Φ x y)) else 0 := by
    funext ω
    by_cases hB : x ∉ (ω i₀).2 ∧ y ∉ (ω i₀).2
    · rw [if_pos hB, if_pos hB]
      have hx_eq : (⟨cell x, hxE⟩ : ↥extCells) = i₀ := rfl
      have hsw := partAmpl_swap_same_cell cell extCells Y hxE hcell hxY hyY ω hB.1 hB.2 Ψ hΨ
      have hsub := partAmpl_sub cell extCells (insert y Y) ω Φ (fun σ => Ψ (swapCfg x y σ))
      unfold spinorSqn extSpinorVec sqn hopFromTo
      simp only [dif_pos hxE, dif_pos hyE, hi_eq, hx_eq, hsub, hsw, ← mul_sub, norm_mul,
        RCLike.norm_conj, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul,
        dirVec_norm_sq_sum, one_mul]
    · rw [if_neg hB, if_neg hB]
  rw [hfun]
  exact restricted_partAmpl_integral cell extCells (insert y Y) (hopFromTo Ψ Φ x y)
    (fun ω => x ∉ (ω i₀).2 ∧ y ∉ (ω i₀).2)
    ((measurable_flips_label fun B : Finset V => x ∉ B).inter
      (measurable_flips_label fun B : Finset V => y ∉ B) |>.preimage (measurable_pi_apply i₀))

/-- Exact representation of `f_ω(X̂; y)(U_{yx} Ψ) - π f_ω(X̂; x)(Ψ)` via `wallVec` for a hop
across an exterior wall bond (`hxE : cell x ∈ extCells`, `hyE : cell y ∈ extCells`,
`cell x ≠ cell y`), generalizing `HubbardDoping.Body.ampl_hop_error` to partial exterior labels. -/
theorem partAmpl_wall_hop_error (cell : V → ι) (extCells : Finset ι) (Y : Finset V)
    {x y : V} (hxE : cell x ∈ extCells) (hyE : cell y ∈ extCells) (hc : cell x ≠ cell y)
    (hxY : x ∉ Y) (hyY : y ∉ Y) (ω : ExtLabel V extCells)
    (hBx : x ∉ (ω ⟨cell x, hxE⟩).2) (hBy_x : y ∉ (ω ⟨cell x, hxE⟩).2)
    (Ψ : Cfg V → ℂ) (hΨ : Dummy (insert x Y) Ψ) :
    let i₀ : ↥extCells := ⟨cell x, hxE⟩
    let i₁ : ↥extCells := ⟨cell y, hyE⟩
    let A := cellSites cell (insert x Y) (cell x)
    let A' := cellSites cell (insert y Y) (cell y)
    let S := ((Finset.univ : Finset ↥extCells).erase i₀).erase i₁
    (fun τ =>
      partAmpl cell extCells (insert y Y) ω (fun σ => Ψ (swapCfg x y σ)) τ -
        wallPhase (dirVec (ω i₀).1) (dirVec (ω i₁).1) *
          partAmpl cell extCells (insert x Y) ω Ψ τ) =
      partialInner (extSpinSites cell extCells (insert x Y))
        (fun σ => wallVec A A' y (ω i₀) (ω i₁) σ *
          ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ := by
  intro i₀ i₁ A A' S
  have hi_ne : i₀ ≠ i₁ := fun h => hc (congrArg Subtype.val h)
  have hxy : x ≠ y := fun h => hc (congrArg cell h)
  have hΨx : ∀ σ : Cfg V, σ x ≠ 0 → Ψ σ = 0 :=
    fun σ hne => hΨ σ ⟨x, Finset.mem_insert_self x Y, hne⟩
  have hcell_yx : cellSites cell (insert y Y) (cell x) = insert x A := by
    ext z
    simp only [A, cellSites, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      not_or]
    constructor
    · rintro ⟨h1, _, h3⟩
      by_cases hzx : z = x
      · exact Or.inl hzx
      · exact Or.inr ⟨h1, hzx, h3⟩
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨rfl, hxy, hxY⟩
      · exact ⟨h1, fun h => hc (h1.symm.trans (congrArg cell h)), h3⟩
  have hcell_xy : cellSites cell (insert x Y) (cell y) = insert y A' := by
    ext z
    simp only [A', cellSites, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      not_or]
    constructor
    · rintro ⟨h1, _, h3⟩
      by_cases hzy : z = y
      · exact Or.inl hzy
      · exact Or.inr ⟨h1, hzy, h3⟩
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨rfl, hxy.symm, hyY⟩
      · exact ⟨h1, fun h => hc ((congrArg cell h).symm.trans h1), h3⟩
  have hxA : x ∉ A := by simp [A, cellSites]
  have hyA : y ∉ A := by simp [A, cellSites, hc.symm]
  have hxA' : x ∉ A' := by simp [A', cellSites, hc]
  have hyA' : y ∉ A' := by simp [A', cellSites]
  have himg_A : (insert y A).image (Equiv.swap x y) = insert x A := by
    rw [Finset.image_insert, Equiv.swap_apply_right]
    congr 1
    ext z
    constructor
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      rwa [swap_mem_of_notMem_pair A hxA hyA w]
    · intro hz
      exact Finset.mem_image.mpr
        ⟨Equiv.swap x y z, (swap_mem_of_notMem_pair A hxA hyA z).mpr hz, by simp⟩
  have hprod_y_swap : ∀ σ : Cfg V,
      extProdVec cell extCells (insert y Y) ω (swapCfg x y σ) =
        (cellVec (insert y A) (ω i₀) σ * cellVec A' (ω i₁) σ) *
          ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ := by
    intro σ
    unfold extProdVec
    rw [← Finset.mul_prod_erase Finset.univ
        (fun k : ↥extCells => cellVec (cellSites cell (insert y Y) k.1) (ω k) (swapCfg x y σ))
        (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀)
        (fun k : ↥extCells => cellVec (cellSites cell (insert y Y) k.1) (ω k) (swapCfg x y σ))
        (Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₁⟩),
      ← mul_assoc]
    congr 1
    · congr 1
      · change cellVec (cellSites cell (insert y Y) (cell x)) (ω i₀) (swapCfg x y σ) = _
        rw [hcell_yx, ← himg_A, cellVec_swap_image _ x y _ hBx hBy_x, swapCfg_swapCfg]
      · change cellVec A' (ω i₁) (swapCfg x y σ) = cellVec A' (ω i₁) σ
        refine cellVec_congr A' (ω i₁) _ _ fun z hz => ?_
        have hzx : z ≠ x := fun e => hxA' (e ▸ hz)
        have hzy : z ≠ y := fun e => hyA' (e ▸ hz)
        simp [swapCfg, Equiv.swap_apply_of_ne_of_ne hzx hzy]
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hk1 : k ≠ i₁ := (Finset.mem_erase.mp hk).1
      have hk0 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hkx : cell x ≠ k.1 := fun e => hk0 (Subtype.ext e.symm)
      have hky : cell y ≠ k.1 := fun e => hk1 (Subtype.ext e.symm)
      have hcs : cellSites cell (insert y Y) k.1 = cellSites cell (insert x Y) k.1 := by
        ext z
        simp only [cellSites, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          not_or]
        exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, fun e => hkx ((congrArg cell e).symm.trans h1), h3⟩,
          fun ⟨h1, _, h3⟩ => ⟨h1, fun e => hky ((congrArg cell e).symm.trans h1), h3⟩⟩
      rw [hcs]
      refine cellVec_congr _ _ _ _ fun z hz => ?_
      have hzc : cell z = k.1 := (Finset.mem_filter.mp hz).2.1
      simp [swapCfg,
        Equiv.swap_apply_of_ne_of_ne (fun e => hkx ((congrArg cell e).symm.trans hzc))
          (fun e => hky ((congrArg cell e).symm.trans hzc))]
  have hprod_x : ∀ σ : Cfg V,
      extProdVec cell extCells (insert x Y) ω σ =
        (cellVec A (ω i₀) σ * cellVec (insert y A') (ω i₁) σ) *
          ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ := by
    intro σ
    unfold extProdVec
    rw [← Finset.mul_prod_erase Finset.univ
        (fun k : ↥extCells => cellVec (cellSites cell (insert x Y) k.1) (ω k) σ)
        (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀)
        (fun k : ↥extCells => cellVec (cellSites cell (insert x Y) k.1) (ω k) σ)
        (Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₁⟩),
      ← mul_assoc]
    change (cellVec A (ω i₀) σ * cellVec (cellSites cell (insert x Y) (cell y)) (ω i₁) σ) * _ = _
    rw [hcell_xy]
  funext τ
  unfold partAmpl partialInner
  set T_x := extSpinSites cell extCells (insert x Y)
  set T_y := extSpinSites cell extCells (insert y Y)
  have hxTx : x ∉ T_x := by simp [T_x, mem_extSpinSites_iff]
  have hyTx : y ∈ T_x := by simp [T_x, mem_extSpinSites_iff, hyE, hxy.symm, hyY]
  have hyTy : y ∉ T_y := by simp [T_y, mem_extSpinSites_iff]
  have hxTy : x ∈ T_y := by simp [T_y, mem_extSpinSites_iff, hxE, hxy, hxY]
  by_cases hτTx : ∀ z ∈ T_x, τ z = 0
  · rw [if_pos hτTx, if_pos hτTx]
    have hτy : τ y = 0 := hτTx y hyTx
    by_cases hτx : τ x = 0
    · have hτTy : ∀ z ∈ T_y, τ z = 0 := by
        intro z hz
        by_cases hzx : z = x
        · exact hzx ▸ hτx
        · exact hτTx z (mem_extSpinSites_iff.mpr ⟨(mem_extSpinSites_iff.mp hz).1, by
            rw [Finset.mem_insert, not_or]
            exact ⟨hzx, fun hzY => (mem_extSpinSites_iff.mp hz).2
              (Finset.mem_insert_of_mem hzY)⟩⟩)
      rw [if_pos hτTy, ← sum_swapCfg x y (fun σ =>
        if ∀ z, z ∉ T_y → σ z = τ z then
          conj (extProdVec cell extCells (insert y Y) ω σ) * Ψ (swapCfg x y σ) else 0),
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hcond := extSpinSites_hop_match hxE hyE hxY hyY hτx hτy σ
      by_cases hc_out : ∀ z, z ∉ T_x → σ z = τ z
      · rw [if_pos (hcond.mpr hc_out), if_pos hc_out, if_pos hc_out, swapCfg_swapCfg,
          hprod_y_swap σ, hprod_x σ]
        simp only [wallVec, map_mul, map_sub, Complex.conj_conj]
        ring
      · rw [if_neg (fun h => hc_out (hcond.mp h)), if_neg hc_out, if_neg hc_out]
        ring
    · have hnotTy : ¬ (∀ z ∈ T_y, τ z = 0) := fun h => hτx (h x hxTy)
      rw [if_neg hnotTy]
      have hz1 : (∑ σ : Cfg V, if ∀ z, z ∉ T_x → σ z = τ z then
          conj (extProdVec cell extCells (insert x Y) ω σ) * Ψ σ else 0) = 0 := by
        refine Finset.sum_eq_zero fun σ _ => ?_
        split_ifs with hσ
        · rw [hΨx σ (by rw [hσ x hxTx]; exact hτx), mul_zero]
        · rfl
      have hz2 : (∑ σ : Cfg V, if ∀ z, z ∉ T_x → σ z = τ z then
          conj (wallVec A A' y (ω i₀) (ω i₁) σ *
            ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) * Ψ σ else 0) = 0 := by
        refine Finset.sum_eq_zero fun σ _ => ?_
        split_ifs with hσ
        · rw [hΨx σ (by rw [hσ x hxTx]; exact hτx), mul_zero]
        · rfl
      rw [hz1, hz2, mul_zero, sub_zero]
  · rw [if_neg hτTx, if_neg hτTx, mul_zero, sub_zero]
    by_cases hτTy : ∀ z ∈ T_y, τ z = 0
    · rw [if_pos hτTy]
      have hτy_ne : τ y ≠ 0 := by
        intro hy0
        apply hτTx
        intro z hz
        by_cases hzy : z = y
        · exact hzy ▸ hy0
        · exact hτTy z (mem_extSpinSites_iff.mpr ⟨(mem_extSpinSites_iff.mp hz).1, by
            rw [Finset.mem_insert, not_or]
            exact ⟨hzy, fun hzY => (mem_extSpinSites_iff.mp hz).2
              (Finset.mem_insert_of_mem hzY)⟩⟩)
      refine Finset.sum_eq_zero fun σ _ => ?_
      split_ifs with hσ
      · have hsw : swapCfg x y σ x ≠ 0 := by
          simpa [swapCfg, hσ y hyTy] using hτy_ne
        dsimp only
        rw [hΨx (swapCfg x y σ) hsw, mul_zero]
      · rfl
    · rw [if_neg hτTy]

end ExteriorSwapTransform

/-! ## Lemma 8.4: Exterior wall bonds -/

section WallBonds

section WallMeasurability

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma measurable_angle_pair_label :
    Measurable fun q : Label V × Label V => angle (dirVec q.1.1) (dirVec q.2.1) := by
  unfold angle ip
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def]
  have hd1 : ∀ j : Fin 2, Measurable fun q : Label V × Label V => dirVec q.1.1 j :=
    fun j => (measurable_dirVec_label j).comp measurable_fst
  have hd2 : ∀ j : Fin 2, Measurable fun q : Label V × Label V => dirVec q.2.1 j :=
    fun j => (measurable_dirVec_label j).comp measurable_snd
  have hip : Measurable fun q : Label V × Label V =>
      conj (dirVec q.1.1 0) * dirVec q.2.1 0 + conj (dirVec q.1.1 1) * dirVec q.2.1 1 :=
    ((Complex.continuous_conj.measurable.comp (hd1 0)).mul (hd2 0)).add
      ((Complex.continuous_conj.measurable.comp (hd1 1)).mul (hd2 1))
  exact measurable_const.sub (hip.norm.pow_const 2)

private lemma measurable_wallPhase_pair_label :
    Measurable fun q : Label V × Label V => wallPhase (dirVec q.1.1) (dirVec q.2.1) := by
  unfold wallPhase ip
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def]
  have hd1 : ∀ j : Fin 2, Measurable fun q : Label V × Label V => dirVec q.1.1 j :=
    fun j => (measurable_dirVec_label j).comp measurable_fst
  have hd2 : ∀ j : Fin 2, Measurable fun q : Label V × Label V => dirVec q.2.1 j :=
    fun j => (measurable_dirVec_label j).comp measurable_snd
  have hip : Measurable fun q : Label V × Label V =>
      conj (dirVec q.1.1 0) * dirVec q.2.1 0 + conj (dirVec q.1.1 1) * dirVec q.2.1 1 :=
    ((Complex.continuous_conj.measurable.comp (hd1 0)).mul (hd2 0)).add
      ((Complex.continuous_conj.measurable.comp (hd1 1)).mul (hd2 1))
  exact Measurable.ite (measurableSet_eq_fun hip measurable_const) measurable_const
    (hip.div (Complex.continuous_ofReal.measurable.comp hip.norm))

private lemma wallPhase_norm_le_one (χ χ' : Fin 2 → ℂ) : ‖wallPhase χ χ'‖ ≤ 1 := by
  unfold wallPhase
  split_ifs with h0
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr h0)]

private lemma angle_dir_bounds (z z' : Dir) :
    0 ≤ angle (dirVec z) (dirVec z') ∧ angle (dirVec z) (dirVec z') ≤ 1 := by
  have hlag := lagrange_dir z z'
  unfold angle
  exact ⟨by nlinarith [sq_nonneg ‖det2 (dirVec z) (dirVec z')‖],
    by nlinarith [sq_nonneg ‖ip (dirVec z) (dirVec z')‖]⟩

private lemma measurable_wallVec_pair (A A' : Finset V) (y : V) (σ : Cfg V) :
    Measurable fun q : Label V × Label V => wallVec A A' y q.1 q.2 σ := by
  unfold wallVec
  exact (((measurable_cellVec_label (insert y A) σ).comp measurable_fst).mul
      ((measurable_cellVec_label A' σ).comp measurable_snd)).sub
    ((Complex.continuous_conj.measurable.comp measurable_wallPhase_pair_label).mul
      (((measurable_cellVec_label A σ).comp measurable_fst).mul
        ((measurable_cellVec_label (insert y A') σ).comp measurable_snd)))

private lemma wallVec_pair_bounded (A A' : Finset V) (y : V) :
    ∃ M : ℝ, ∀ p p' σ, ‖wallVec A A' y p p' σ‖ ≤ M := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := cellVec_bounded (insert y A)
  obtain ⟨M₂, _, hM₂⟩ := cellVec_bounded A'
  obtain ⟨M₃, hM₃0, hM₃⟩ := cellVec_bounded A
  obtain ⟨M₄, _, hM₄⟩ := cellVec_bounded (insert y A')
  refine ⟨M₁ * M₂ + M₃ * M₄, fun p p' σ => ?_⟩
  unfold wallVec
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (hM₁ p σ) (hM₂ p' σ) (norm_nonneg _) hM₁0
  · rw [norm_mul, RCLike.norm_conj, norm_mul]
    refine (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (wallPhase_norm_le_one _ _)).trans ?_
    exact mul_le_mul (hM₃ p σ) (hM₄ p' σ) (norm_nonneg _) hM₃0

end WallMeasurability

private lemma dim_two_pow_le_eight (d : Dim) : 2 ^ d.toNat ≤ 8 := by
  cases d <;> decide

private lemma ext_many_flips_bound {V ι : Type} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι]
    (cell : V → ι) (extCells : Finset ι) (X : Finset V) (Ψ : Cfg V → ℂ) (i : ↥extCells) :
    let Bset := cellSites cell X i.1
    Integrable (fun ω : ExtLabel V extCells =>
      if Bset.card < 16 * (ω i).2.card then sqn (partAmpl cell extCells X ω Ψ) else 0)
      (extLabelMeasure V extCells) ∧
    ∫ ω : ExtLabel V extCells,
      (if Bset.card < 16 * (ω i).2.card then sqn (partAmpl cell extCells X ω Ψ) else 0)
      ∂extLabelMeasure V extCells ≤
      32 / (Bset.card : ℝ) ^ 2 * pairSum Bset Ψ := by
  intro Bset
  obtain ⟨hi, heq⟩ := integral_partAmpl_one_cell cell extCells X Ψ i
    (fun p => Bset.card < 16 * p.2.card)
    (measurable_flips_label fun B => Bset.card < 16 * B.card)
  refine ⟨hi, ?_⟩
  rw [heq]
  exact many_flips Bset Ψ

private lemma pairSum_nn {V : Type} [Fintype V] [DecidableEq V]
    (T : Finset V) (Ψ : Cfg V → ℂ) : 0 ≤ pairSum T Ψ :=
  Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => spinPairE_nn p q Ψ

private lemma ite_zero_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (a : ℝ) :
    (if P then a else 0) = (if Q then a else 0) := by
  by_cases hP : P
  · rw [if_pos hP, if_pos (h.mp hP)]
  · rw [if_neg hP, if_neg (fun hQ => hP (h.mpr hQ))]

private lemma ite_nonneg_zero {P : Prop} [Decidable P] {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ if P then a else 0 := by
  by_cases hP : P
  · rw [if_pos hP]; exact ha
  · rw [if_neg hP]

private lemma c_spinor_split (c₁ c₂ p a b : ℂ) :
    c₂ * a - c₁ * b = c₂ * (a - p * b) + (p * c₂ - c₁) * b := by ring

private lemma c_sub_add_sub (a b c : ℂ) :
    a - c = (a - b) + (b - c) := by ring

private lemma nine_zero_le {t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ : ℝ}
    (h1 : 0 ≤ t₁) (h2 : 0 ≤ t₂) (h3 : 0 ≤ t₃) (h4 : 0 ≤ t₄) (h5 : 0 ≤ t₅)
    (h6 : 0 ≤ t₆) (h7 : 0 ≤ t₇) (h8 : 0 ≤ t₈) (h9 : 0 ≤ t₉) :
    0 ≤ 4 * t₁ + 4 * t₂ + 4 * t₃ + 2 * t₄ + 2 * t₅ + 2 * t₆ + 2 * t₇ + 2 * t₈ + 2 * t₉ := by
  linarith

private lemma nine_weak_le {a b c t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ : ℝ}
    (h4 : 0 ≤ t₄) (h5 : 0 ≤ t₅) (h6 : 0 ≤ t₆) (h7 : 0 ≤ t₇) (h8 : 0 ≤ t₈) (h9 : 0 ≤ t₉)
    (hab : a ≤ 2 * b + 2 * c) (hc : c ≤ 2 * t₃) (hb : b ≤ 2 * t₁ + 2 * t₂) :
    a ≤ 4 * t₁ + 4 * t₂ + 4 * t₃ + 2 * t₄ + 2 * t₅ + 2 * t₆ + 2 * t₇ + 2 * t₈ + 2 * t₉ := by
  linarith

private lemma nine_pair89_le {a t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ : ℝ}
    (h1 : 0 ≤ t₁) (h2 : 0 ≤ t₂) (h3 : 0 ≤ t₃) (h4 : 0 ≤ t₄) (h5 : 0 ≤ t₅)
    (h6 : 0 ≤ t₆) (h7 : 0 ≤ t₇) (ha : a ≤ 2 * t₉ + 2 * t₈) :
    a ≤ 4 * t₁ + 4 * t₂ + 4 * t₃ + 2 * t₄ + 2 * t₅ + 2 * t₆ + 2 * t₇ + 2 * t₈ + 2 * t₉ := by
  linarith

private lemma nine_pair57_le {a t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ : ℝ}
    (h1 : 0 ≤ t₁) (h2 : 0 ≤ t₂) (h3 : 0 ≤ t₃) (h4 : 0 ≤ t₄)
    (h6 : 0 ≤ t₆) (h8 : 0 ≤ t₈) (h9 : 0 ≤ t₉) (ha : a ≤ 2 * t₇ + 2 * t₅) :
    a ≤ 4 * t₁ + 4 * t₂ + 4 * t₃ + 2 * t₄ + 2 * t₅ + 2 * t₆ + 2 * t₇ + 2 * t₈ + 2 * t₉ := by
  linarith

private lemma nine_pair46_le {a t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ : ℝ}
    (h1 : 0 ≤ t₁) (h2 : 0 ≤ t₂) (h3 : 0 ≤ t₃) (h5 : 0 ≤ t₅)
    (h7 : 0 ≤ t₇) (h8 : 0 ≤ t₈) (h9 : 0 ≤ t₉) (ha : a ≤ 2 * t₆ + 2 * t₄) :
    a ≤ 4 * t₁ + 4 * t₂ + 4 * t₃ + 2 * t₄ + 2 * t₅ + 2 * t₆ + 2 * t₇ + 2 * t₈ + 2 * t₉ := by
  linarith

private lemma integral_nine_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : Ω → ℝ}
    {b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ R : ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hi₁ : Integrable f₁ μ) (hi₂ : Integrable f₂ μ) (hi₃ : Integrable f₃ μ)
    (hi₄ : Integrable f₄ μ) (hi₅ : Integrable f₅ μ) (hi₆ : Integrable f₆ μ)
    (hi₇ : Integrable f₇ μ) (hi₈ : Integrable f₈ μ) (hi₉ : Integrable f₉ μ)
    (hle : ∀ ω, f ω ≤ 4 * f₁ ω + 4 * f₂ ω + 4 * f₃ ω +
      2 * f₄ ω + 2 * f₅ ω + 2 * f₆ ω + 2 * f₇ ω + 2 * f₈ ω + 2 * f₉ ω)
    (hb₁ : ∫ ω, f₁ ω ∂μ ≤ b₁) (hb₂ : ∫ ω, f₂ ω ∂μ ≤ b₂) (hb₃ : ∫ ω, f₃ ω ∂μ ≤ b₃)
    (hb₄ : ∫ ω, f₄ ω ∂μ ≤ b₄) (hb₅ : ∫ ω, f₅ ω ∂μ ≤ b₅) (hb₆ : ∫ ω, f₆ ω ∂μ ≤ b₆)
    (hb₇ : ∫ ω, f₇ ω ∂μ ≤ b₇) (hb₈ : ∫ ω, f₈ ω ∂μ ≤ b₈) (hb₉ : ∫ ω, f₉ ω ∂μ ≤ b₉)
    (hR : 4 * b₁ + 4 * b₂ + 4 * b₃ + 2 * b₄ + 2 * b₅ + 2 * b₆ + 2 * b₇ + 2 * b₈ + 2 * b₉ ≤ R) :
    Integrable f μ ∧ ∫ ω, f ω ∂μ ≤ R := by
  have g1 := hi₁.const_mul 4
  have g2 := hi₂.const_mul 4
  have g3 := hi₃.const_mul 4
  have g4 := hi₄.const_mul 2
  have g5 := hi₅.const_mul 2
  have g6 := hi₆.const_mul 2
  have g7 := hi₇.const_mul 2
  have g8 := hi₈.const_mul 2
  have g9 := hi₉.const_mul 2
  have g12 := integrable_add_pt g1 g2
  have g13 := integrable_add_pt g12 g3
  have g14 := integrable_add_pt g13 g4
  have g15 := integrable_add_pt g14 g5
  have g16 := integrable_add_pt g15 g6
  have g17 := integrable_add_pt g16 g7
  have g18 := integrable_add_pt g17 g8
  have hG_int := integrable_add_pt g18 g9
  have hf_int : Integrable f μ :=
    hG_int.mono' hf_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (hf_nn ω)]; exact hle ω)
  refine ⟨hf_int, (integral_mono hf_int hG_int hle).trans ?_⟩
  rw [integral_add_pt g18 g9, integral_add_pt g17 g8, integral_add_pt g16 g7,
    integral_add_pt g15 g6, integral_add_pt g14 g5, integral_add_pt g13 g4,
    integral_add_pt g12 g3, integral_add_pt g1 g2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul]
  linarith

private lemma nearPairs_div_le_sigmaGraphForm (d : Dim) {L : ℕ} [NeZero L]
    (l : ℕ) (Y : Finset (Sites d L)) (z : Sites d L) (Ξ : Cfg (Sites d L) → ℂ) :
    nearPairs l Y z Ξ / (l : ℝ) ^ (2 * d.toNat) ≤ sigmaGraphForm d l Y z Ξ := by
  unfold sigmaGraphForm
  have h1 : 0 ≤ (∑ y' : Sites d L, if (torusGraph d.toNat L).Adj z y' then
      sitePairs l Y z y' Ξ else 0) / (l : ℝ) ^ d.toNat :=
    div_nonneg (Finset.sum_nonneg fun y' _ => by
      split_ifs <;> [exact sitePairs_nonneg l Y z y' Ξ; exact le_rfl]) (by positivity)
  have h2 : 0 ≤ if ∃ w ∈ Y, torusMaxDist z w ≤ 4 * l then sqn Ξ else 0 := by
    split_ifs <;> [exact sqn_nn Ξ; exact le_rfl]
  exact (le_add_of_nonneg_left h1).trans (le_add_of_nonneg_right h2)

private lemma site_and_near_le_sigmaGraphForm (d : Dim) {L : ℕ} [NeZero L]
    (l : ℕ) (Y : Finset (Sites d L)) (z : Sites d L) (Ξ : Cfg (Sites d L) → ℂ) :
    (∑ y' : Sites d L, if (torusGraph d.toNat L).Adj z y' then
        sitePairs l Y z y' Ξ else 0) / (l : ℝ) ^ d.toNat +
      nearPairs l Y z Ξ / (l : ℝ) ^ (2 * d.toNat) ≤
      sigmaGraphForm d l Y z Ξ := by
  unfold sigmaGraphForm
  refine le_add_of_nonneg_right ?_
  split_ifs <;> [exact sqn_nn Ξ; exact le_rfl]

private lemma scale_many_flips_sigma (d : Dim) {L : ℕ} [NeZero L]
    (l m : ℕ) (Y : Finset (Sites d L)) (z : Sites d L) (Ξ : Cfg (Sites d L) → ℂ)
    (Bset : Finset (Sites d L))
    (_hl_pos : (0 : ℝ) < (l : ℝ) ^ d.toNat)
    (hm_pos : (0 : ℝ) < m)
    (hinv_m2 : 1 / (m : ℝ) ^ 2 ≤ 4 / (l : ℝ) ^ (2 * d.toNat))
    (hm_le : m ≤ Bset.card)
    (hps : pairSum Bset Ξ ≤ nearPairs l Y z Ξ) :
    32 / (Bset.card : ℝ) ^ 2 * pairSum Bset Ξ ≤ 128 * sigmaGraphForm d l Y z Ξ := by
  have hB_m : (m : ℝ) ≤ Bset.card := by exact_mod_cast hm_le
  have hinvB : 32 / (Bset.card : ℝ) ^ 2 ≤ 128 / (l : ℝ) ^ (2 * d.toNat) := by
    refine (div_le_div_of_nonneg_left (by norm_num) (pow_pos hm_pos 2)
      (pow_le_pow_left₀ hm_pos.le hB_m 2)).trans ?_
    calc 32 / (m : ℝ) ^ 2 = 32 * (1 / (m : ℝ) ^ 2) := by ring
      _ ≤ 32 * (4 / (l : ℝ) ^ (2 * d.toNat)) :=
          mul_le_mul_of_nonneg_left hinv_m2 (by norm_num)
      _ = 128 / (l : ℝ) ^ (2 * d.toNat) := by ring
  have h1 : 32 / (Bset.card : ℝ) ^ 2 * pairSum Bset Ξ ≤
      128 * (nearPairs l Y z Ξ / (l : ℝ) ^ (2 * d.toNat)) := by
    calc 32 / (Bset.card : ℝ) ^ 2 * pairSum Bset Ξ ≤
          128 / (l : ℝ) ^ (2 * d.toNat) * nearPairs l Y z Ξ :=
          mul_le_mul hinvB hps (pairSum_nn Bset Ξ) (by positivity)
      _ = _ := by ring
  exact h1.trans (mul_le_mul_of_nonneg_left (nearPairs_div_le_sigmaGraphForm d l Y z Ξ)
    (by norm_num))

private lemma wall_bond_pointwise_le {V ι : Type} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι]
    (cell : V → ι) (extCells : Finset ι) (Y : Finset V)
    {x y : V} (hxE : cell x ∈ extCells) (hyE : cell y ∈ extCells) (hc : cell x ≠ cell y)
    (hxY : x ∉ Y) (hyY : y ∉ Y) (Ψ Φ : Cfg V → ℂ) (hΨ : Dummy (insert x Y) Ψ)
    (ω : ExtLabel V extCells) :
    let i₀ : ↥extCells := ⟨cell x, hxE⟩
    let i₁ : ↥extCells := ⟨cell y, hyE⟩
    let A := cellSites cell (insert x Y) (cell x)
    let A' := cellSites cell (insert y Y) (cell y)
    let S := ((Finset.univ : Finset ↥extCells).erase i₀).erase i₁
    let ρ_ang : Label V → Label V → Cfg V → ℂ := fun p p' σ =>
      ((Real.sqrt (angle (dirVec p.1) (dirVec p'.1)) : ℝ) : ℂ) *
        (cellVec A p σ * cellVec (insert y A') p' σ)
    (if x ∉ Y ∧ y ∉ Y ∧ x ∉ (ω i₀).2 ∧ y ∉ (ω i₁).2 then
      spinorSqn (fun j τ =>
        extSpinorVec cell extCells Y ω Φ y j τ -
          extSpinorVec cell extCells Y ω Ψ x j τ)
    else 0) ≤
      4 * sqn (partAmpl cell extCells (insert y Y) ω (hopFromTo Ψ Φ x y)) +
      4 * (if (ω i₀).2 ⊆ A ∧ (ω i₁).2 ⊆ A' ∧ 4 * (ω i₀).2.card ≤ A.card ∧
            4 * (ω i₁).2.card ≤ A'.card ∧
            angle (dirVec (ω i₀).1) (dirVec (ω i₁).1) ≤ (1 / 2 : ℝ) ^ 2 then
          partNorm (extSpinSites cell extCells (insert x Y))
            (fun σ => wallVec A A' y (ω i₀) (ω i₁) σ *
              ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0) +
      4 * (if 4 * (ω i₀).2.card ≤ A.card ∧ 4 * (ω i₁).2.card ≤ (insert y A').card then
          partNorm (extSpinSites cell extCells (insert x Y))
            (fun σ => ρ_ang (ω i₀) (ω i₁) σ *
              ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0) +
      2 * (if A.card < 16 * (ω i₀).2.card then
          sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0) +
      2 * (if (insert y A').card < 16 * (ω i₁).2.card then
          sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0) +
      2 * (if (insert x A).card < 16 * (ω i₀).2.card then
          sqn (partAmpl cell extCells (insert y Y) ω Φ) else 0) +
      2 * (if A'.card < 16 * (ω i₁).2.card then
          sqn (partAmpl cell extCells (insert y Y) ω Φ) else 0) +
      2 * (if 4 * (ω i₀).2.card ≤ A.card ∧ 4 * (ω i₁).2.card ≤ (insert y A').card ∧
            (1 / 2 : ℝ) ^ 2 < angle (dirVec (ω i₀).1) (dirVec (ω i₁).1) then
          partNorm (extSpinSites cell extCells (insert x Y))
            (fun σ => (cellVec A (ω i₀) σ * cellVec (insert y A') (ω i₁) σ) *
              ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0) +
      2 * (if 4 * (ω i₀).2.card ≤ (insert x A).card ∧ 4 * (ω i₁).2.card ≤ A'.card ∧
            (1 / 2 : ℝ) ^ 2 < angle (dirVec (ω i₀).1) (dirVec (ω i₁).1) then
          partNorm (extSpinSites cell extCells (insert y Y))
            (fun σ => (cellVec (insert x A) (ω i₀) σ * cellVec A' (ω i₁) σ) *
              ∏ k ∈ S, cellVec (cellSites cell (insert y Y) k.1) (ω k) σ) Φ else 0) := by
  intro i₀ i₁ A A' S ρ_ang
  have hi_ne : i₀ ≠ i₁ := fun h => hc (congrArg Subtype.val h)
  have hxy : x ≠ y := fun h => hc (congrArg cell h)
  have hcell_yx : cellSites cell (insert y Y) (cell x) = insert x A := by
    ext z
    simp only [A, cellSites, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, not_or]
    constructor
    · rintro ⟨h1, _, h3⟩
      by_cases hzx : z = x
      · exact Or.inl hzx
      · exact Or.inr ⟨h1, hzx, h3⟩
    · rintro (rfl | ⟨h1, _, h3⟩)
      · exact ⟨rfl, hxy, hxY⟩
      · exact ⟨h1, fun e => hc (h1.symm.trans (congrArg cell e)), h3⟩
  have hcell_xy : cellSites cell (insert x Y) (cell y) = insert y A' := by
    ext z
    simp only [A', cellSites, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, not_or]
    constructor
    · rintro ⟨h1, _, h3⟩
      by_cases hzy : z = y
      · exact Or.inl hzy
      · exact Or.inr ⟨h1, hzy, h3⟩
    · rintro (rfl | ⟨h1, _, h3⟩)
      · exact ⟨rfl, hxy.symm, hyY⟩
      · exact ⟨h1, fun e => hc ((congrArg cell e).symm.trans h1), h3⟩
  have hxA : x ∉ A := by simp [A, cellSites]
  have hyA : y ∉ A := by simp [A, cellSites, hc.symm]
  have hyA' : y ∉ A' := by simp [A', cellSites]
  have hprod_Tx : ∀ σ,
      (cellVec A (ω i₀) σ * cellVec (insert y A') (ω i₁) σ) *
        ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ =
      extProdVec cell extCells (insert x Y) ω σ := by
    intro σ
    unfold extProdVec
    rw [← Finset.mul_prod_erase Finset.univ
        (fun k : ↥extCells => cellVec (cellSites cell (insert x Y) k.1) (ω k) σ)
        (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀)
        (fun k : ↥extCells => cellVec (cellSites cell (insert x Y) k.1) (ω k) σ)
        (Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₁⟩),
      ← mul_assoc]
    change (cellVec A (ω i₀) σ * _) * _ =
      (cellVec A (ω i₀) σ * cellVec (cellSites cell (insert x Y) (cell y)) (ω i₁) σ) * _
    rw [hcell_xy]
  have hprod_Ty : ∀ σ,
      (cellVec (insert x A) (ω i₀) σ * cellVec A' (ω i₁) σ) *
        ∏ k ∈ S, cellVec (cellSites cell (insert y Y) k.1) (ω k) σ =
      extProdVec cell extCells (insert y Y) ω σ := by
    intro σ
    unfold extProdVec
    rw [← Finset.mul_prod_erase Finset.univ
        (fun k : ↥extCells => cellVec (cellSites cell (insert y Y) k.1) (ω k) σ)
        (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀)
        (fun k : ↥extCells => cellVec (cellSites cell (insert y Y) k.1) (ω k) σ)
        (Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₁⟩),
      ← mul_assoc]
    change (_ * cellVec A' (ω i₁) σ) * _ =
      (cellVec (cellSites cell (insert y Y) (cell x)) (ω i₀) σ * cellVec A' (ω i₁) σ) * _
    rw [hcell_yx]
  have hρ_ang_norm_ext :
      partNorm (extSpinSites cell extCells (insert x Y))
        (fun σ => ρ_ang (ω i₀) (ω i₁) σ *
          ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ =
      angle (dirVec (ω i₀).1) (dirVec (ω i₁).1) *
        sqn (partAmpl cell extCells (insert x Y) ω Ψ) := by
    have hmul : (fun σ => ρ_ang (ω i₀) (ω i₁) σ *
        ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) =
      fun σ => ((Real.sqrt (angle (dirVec (ω i₀).1) (dirVec (ω i₁).1)) : ℝ) : ℂ) *
        extProdVec cell extCells (insert x Y) ω σ := by
      funext σ; dsimp only [ρ_ang]; rw [mul_assoc, hprod_Tx σ]
    rw [hmul, partNorm_smul_fun, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (angle_dir_bounds (ω i₀).1 (ω i₁).1).1, sqn_partAmpl]
  have h0_1 : 0 ≤ sqn (partAmpl cell extCells (insert y Y) ω (hopFromTo Ψ Φ x y)) := sqn_nn _
  have h0_2 : 0 ≤ if (ω i₀).2 ⊆ A ∧ (ω i₁).2 ⊆ A' ∧ 4 * (ω i₀).2.card ≤ A.card ∧
      4 * (ω i₁).2.card ≤ A'.card ∧
      angle (dirVec (ω i₀).1) (dirVec (ω i₁).1) ≤ (1 / 2 : ℝ) ^ 2 then
      partNorm (extSpinSites cell extCells (insert x Y))
        (fun σ => wallVec A A' y (ω i₀) (ω i₁) σ *
          ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0 :=
    ite_nonneg_zero (partNorm_nn _ _ _)
  have h0_3 : 0 ≤ if 4 * (ω i₀).2.card ≤ A.card ∧ 4 * (ω i₁).2.card ≤ (insert y A').card then
      partNorm (extSpinSites cell extCells (insert x Y))
        (fun σ => ρ_ang (ω i₀) (ω i₁) σ *
          ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0 :=
    ite_nonneg_zero (partNorm_nn _ _ _)
  have h0_4 : 0 ≤ if A.card < 16 * (ω i₀).2.card then
      sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0 :=
    ite_nonneg_zero (sqn_nn _)
  have h0_5 : 0 ≤ if (insert y A').card < 16 * (ω i₁).2.card then
      sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0 :=
    ite_nonneg_zero (sqn_nn _)
  have h0_6 : 0 ≤ if (insert x A).card < 16 * (ω i₀).2.card then
      sqn (partAmpl cell extCells (insert y Y) ω Φ) else 0 :=
    ite_nonneg_zero (sqn_nn _)
  have h0_7 : 0 ≤ if A'.card < 16 * (ω i₁).2.card then
      sqn (partAmpl cell extCells (insert y Y) ω Φ) else 0 :=
    ite_nonneg_zero (sqn_nn _)
  have h0_8 : 0 ≤ if 4 * (ω i₀).2.card ≤ A.card ∧ 4 * (ω i₁).2.card ≤ (insert y A').card ∧
      (1 / 2 : ℝ) ^ 2 < angle (dirVec (ω i₀).1) (dirVec (ω i₁).1) then
      partNorm (extSpinSites cell extCells (insert x Y))
        (fun σ => (cellVec A (ω i₀) σ * cellVec (insert y A') (ω i₁) σ) *
          ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0 :=
    ite_nonneg_zero (partNorm_nn _ _ _)
  have h0_9 : 0 ≤ if 4 * (ω i₀).2.card ≤ (insert x A).card ∧ 4 * (ω i₁).2.card ≤ A'.card ∧
      (1 / 2 : ℝ) ^ 2 < angle (dirVec (ω i₀).1) (dirVec (ω i₁).1) then
      partNorm (extSpinSites cell extCells (insert y Y))
        (fun σ => (cellVec (insert x A) (ω i₀) σ * cellVec A' (ω i₁) σ) *
          ∏ k ∈ S, cellVec (cellSites cell (insert y Y) k.1) (ω k) σ) Φ else 0 :=
    ite_nonneg_zero (partNorm_nn _ _ _)
  by_cases hpr : x ∉ Y ∧ y ∉ Y ∧ x ∉ (ω i₀).2 ∧ y ∉ (ω i₁).2
  · rw [if_pos hpr]
    obtain ⟨_, _, hBx, hBy⟩ := hpr
    by_cases hsubA : (ω i₀).2 ⊆ A
    · by_cases hsubA' : (ω i₁).2 ⊆ A'
      · by_cases h8A : 8 * (ω i₀).2.card ≤ A.card
        · by_cases h8A' : 8 * (ω i₁).2.card ≤ A'.card
          · by_cases hang : angle (dirVec (ω i₀).1) (dirVec (ω i₁).1) ≤ (1 / 2 : ℝ) ^ 2
            · set χ := dirVec (ω i₀).1
              set χ' := dirVec (ω i₁).1
              set π := wallPhase χ χ'
              set fx := partAmpl cell extCells (insert x Y) ω Ψ
              set fy := partAmpl cell extCells (insert y Y) ω Φ
              have hsp_split : (fun j τ =>
                  extSpinorVec cell extCells Y ω Φ y j τ -
                    extSpinorVec cell extCells Y ω Ψ x j τ) =
                fun j τ =>
                  conj (χ' j) * (fy τ - π * fx τ) +
                    (π * conj (χ' j) - conj (χ j)) * fx τ := by
                funext j τ
                unfold extSpinorVec
                simp only [dif_pos hxE, dif_pos hyE]
                exact c_spinor_split (conj (χ j)) (conj (χ' j)) π (fy τ) (fx τ)
              have hsp1 : spinorSqn (fun j τ =>
                  extSpinorVec cell extCells Y ω Φ y j τ -
                    extSpinorVec cell extCells Y ω Ψ x j τ) ≤
                2 * spinorSqn (fun j τ => conj (χ' j) * (fy τ - π * fx τ)) +
                2 * spinorSqn (fun j τ => (π * conj (χ' j) - conj (χ j)) * fx τ) := by
                rw [hsp_split]
                exact spinorSqn_add_le _ _
              have hsp_t1 : spinorSqn (fun j τ => conj (χ' j) * (fy τ - π * fx τ)) =
                  sqn (fun τ => fy τ - π * fx τ) := by
                unfold spinorSqn sqn
                dsimp only [χ']
                simp only [norm_mul, RCLike.norm_conj, mul_pow, ← Finset.mul_sum,
                  ← Finset.sum_mul, dirVec_norm_sq_sum, one_mul]
              have hsp_t2 : spinorSqn (fun j τ => (π * conj (χ' j) - conj (χ j)) * fx τ) ≤
                  2 * (angle χ χ' * sqn fx) := by
                unfold spinorSqn sqn
                simp only [norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
                have hph := spinor_phase_angle_le χ χ'
                  (dirVec_unit (ω i₀).1) (dirVec_unit (ω i₁).1)
                calc (∑ j : Fin 2, ‖π * conj (χ' j) - conj (χ j)‖ ^ 2) *
                      (∑ τ, ‖fx τ‖ ^ 2) ≤ (2 * angle χ χ') * sqn fx :=
                      mul_le_mul_of_nonneg_right hph (sqn_nn fx)
                  _ = 2 * (angle χ χ' * sqn fx) := mul_assoc 2 (angle χ χ') (sqn fx)
              have hy_not_Bx : y ∉ (ω i₀).2 := fun hm => hyA (hsubA hm)
              have herr := partAmpl_wall_hop_error cell extCells Y hxE hyE hc hxY hyY ω
                hBx hy_not_Bx Ψ hΨ
              have hfy_split : (fun τ => fy τ - π * fx τ) =
                  fun τ => partAmpl cell extCells (insert y Y) ω (hopFromTo Ψ Φ x y) τ +
                    partialInner (extSpinSites cell extCells (insert x Y))
                      (fun σ => wallVec A A' y (ω i₀) (ω i₁) σ *
                        ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ τ := by
                rw [← herr]
                funext τ
                have hsub := congrFun (partAmpl_sub cell extCells (insert y Y) ω Φ
                  (fun σ => Ψ (swapCfg x y σ))) τ
                dsimp only [fy, fx]
                unfold hopFromTo
                rw [hsub]
                exact c_sub_add_sub
                  (partAmpl cell extCells (insert y Y) ω Φ τ)
                  (partAmpl cell extCells (insert y Y) ω (fun σ => Ψ (swapCfg x y σ)) τ)
                  (π * partAmpl cell extCells (insert x Y) ω Ψ τ)
              have hfy_le : sqn (fun τ => fy τ - π * fx τ) ≤
                  2 * sqn (partAmpl cell extCells (insert y Y) ω (hopFromTo Ψ Φ x y)) +
                  2 * partNorm (extSpinSites cell extCells (insert x Y))
                    (fun σ => wallVec A A' y (ω i₀) (ω i₁) σ *
                      ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ := by
                rw [hfy_split, ← sqn_partialInner]
                exact sqn_add_le _ _
              have hwc : (ω i₀).2 ⊆ A ∧ (ω i₁).2 ⊆ A' ∧
                  4 * (ω i₀).2.card ≤ A.card ∧ 4 * (ω i₁).2.card ≤ A'.card ∧
                  angle (dirVec (ω i₀).1) (dirVec (ω i₁).1) ≤ (1 / 2 : ℝ) ^ 2 :=
                ⟨hsubA, hsubA', by omega, by omega, hang⟩
              have hfc : 4 * (ω i₀).2.card ≤ A.card ∧
                  4 * (ω i₁).2.card ≤ (insert y A').card := by
                have : A'.card ≤ (insert y A').card :=
                  Finset.card_le_card (Finset.subset_insert y A')
                exact ⟨by omega, by omega⟩
              rw [if_pos hwc]
              rw [if_pos hfc, hρ_ang_norm_ext]
              rw [hsp_t1] at hsp1
              exact nine_weak_le h0_4 h0_5 h0_6 h0_7 h0_8 h0_9 hsp1 hsp_t2 hfy_le
            · have hlt : (1 / 2 : ℝ) ^ 2 < angle (dirVec (ω i₀).1) (dirVec (ω i₁).1) :=
                lt_of_not_ge hang
              have hsp_le := (spinorSqn_sub_le
                (extSpinorVec cell extCells Y ω Φ y)
                (extSpinorVec cell extCells Y ω Ψ x)).trans
                (by rw [spinorSqn_extSpinorVec Φ hyE, spinorSqn_extSpinorVec Ψ hxE])
              have hlx : 4 * (ω i₀).2.card ≤ A.card ∧
                  4 * (ω i₁).2.card ≤ (insert y A').card ∧
                  (1 / 2 : ℝ) ^ 2 < angle (dirVec (ω i₀).1) (dirVec (ω i₁).1) := by
                have : A'.card ≤ (insert y A').card :=
                  Finset.card_le_card (Finset.subset_insert y A')
                exact ⟨by omega, by omega, hlt⟩
              have hly : 4 * (ω i₀).2.card ≤ (insert x A).card ∧
                  4 * (ω i₁).2.card ≤ A'.card ∧
                  (1 / 2 : ℝ) ^ 2 < angle (dirVec (ω i₀).1) (dirVec (ω i₁).1) := by
                have : A.card ≤ (insert x A).card :=
                  Finset.card_le_card (Finset.subset_insert x A)
                exact ⟨by omega, by omega, hlt⟩
              have hpx : partNorm (extSpinSites cell extCells (insert x Y))
                  (fun σ => (cellVec A (ω i₀) σ * cellVec (insert y A') (ω i₁) σ) *
                    ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ =
                  sqn (partAmpl cell extCells (insert x Y) ω Ψ) := by
                rw [sqn_partAmpl]; congr 1; funext σ; exact hprod_Tx σ
              have hpy : partNorm (extSpinSites cell extCells (insert y Y))
                  (fun σ => (cellVec (insert x A) (ω i₀) σ * cellVec A' (ω i₁) σ) *
                    ∏ k ∈ S, cellVec (cellSites cell (insert y Y) k.1) (ω k) σ) Φ =
                  sqn (partAmpl cell extCells (insert y Y) ω Φ) := by
                rw [sqn_partAmpl]; congr 1; funext σ; exact hprod_Ty σ
              rw [if_pos hlx, hpx]
              rw [if_pos hly, hpy]
              exact nine_pair89_le h0_1 h0_2 h0_3 h0_4 h0_5 h0_6 h0_7 hsp_le
          · have hsp_le := (spinorSqn_sub_le
              (extSpinorVec cell extCells Y ω Φ y)
              (extSpinorVec cell extCells Y ω Ψ x)).trans
              (by rw [spinorSqn_extSpinorVec Φ hyE, spinorSqn_extSpinorVec Ψ hxE])
            have hc_ins : (insert y A').card = A'.card + 1 :=
              Finset.card_insert_of_notMem hyA'
            have hm1 : (insert y A').card < 16 * (ω i₁).2.card := by omega
            have hm2 : A'.card < 16 * (ω i₁).2.card := by omega
            rw [if_pos hm1, if_pos hm2]
            exact nine_pair57_le h0_1 h0_2 h0_3 h0_4 h0_6 h0_8 h0_9 hsp_le
        · have hsp_le := (spinorSqn_sub_le
            (extSpinorVec cell extCells Y ω Φ y)
            (extSpinorVec cell extCells Y ω Ψ x)).trans
            (by rw [spinorSqn_extSpinorVec Φ hyE, spinorSqn_extSpinorVec Ψ hxE])
          have hc_ins : (insert x A).card = A.card + 1 :=
            Finset.card_insert_of_notMem hxA
          have hm1 : A.card < 16 * (ω i₀).2.card := by omega
          have hm2 : (insert x A).card < 16 * (ω i₀).2.card := by omega
          rw [if_pos hm1, if_pos hm2]
          exact nine_pair46_le h0_1 h0_2 h0_3 h0_5 h0_7 h0_8 h0_9 hsp_le
      · have hnot_insA' : ¬ (ω i₁).2 ⊆ cellSites cell (insert x Y) i₁.1 := by
          change ¬ (ω i₁).2 ⊆ cellSites cell (insert x Y) (cell y)
          rw [hcell_xy]
          intro hs
          apply hsubA'
          intro z hz
          rcases Finset.mem_insert.mp (hs hz) with rfl | hz'
          · exact absurd hz hBy
          · exact hz'
        have hfx0 := partAmpl_eq_zero_of_not_valid Ψ i₁ (fun h => hnot_insA' h.1)
        have hfy0 := partAmpl_eq_zero_of_not_valid Φ i₁ (fun h => hsubA' h.1)
        have hsp0 : spinorSqn (fun j τ =>
            extSpinorVec cell extCells Y ω Φ y j τ -
              extSpinorVec cell extCells Y ω Ψ x j τ) = 0 := by
          unfold spinorSqn extSpinorVec sqn
          simp only [dif_pos hxE, dif_pos hyE, hfx0, hfy0, Pi.zero_apply, mul_zero,
            sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, Finset.sum_const_zero]
        rw [hsp0]
        exact nine_zero_le h0_1 h0_2 h0_3 h0_4 h0_5 h0_6 h0_7 h0_8 h0_9
    · have hnot_insA : ¬ (ω i₀).2 ⊆ cellSites cell (insert y Y) i₀.1 := by
        change ¬ (ω i₀).2 ⊆ cellSites cell (insert y Y) (cell x)
        rw [hcell_yx]
        intro hs
        apply hsubA
        intro z hz
        rcases Finset.mem_insert.mp (hs hz) with rfl | hz'
        · exact absurd hz hBx
        · exact hz'
      have hfx0 := partAmpl_eq_zero_of_not_valid Ψ i₀ (fun h => hsubA h.1)
      have hfy0 := partAmpl_eq_zero_of_not_valid Φ i₀ (fun h => hnot_insA h.1)
      have hsp0 : spinorSqn (fun j τ =>
          extSpinorVec cell extCells Y ω Φ y j τ -
            extSpinorVec cell extCells Y ω Ψ x j τ) = 0 := by
        unfold spinorSqn extSpinorVec sqn
        simp only [dif_pos hxE, dif_pos hyE, hfx0, hfy0, Pi.zero_apply, mul_zero,
          sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, Finset.sum_const_zero]
      rw [hsp0]
      exact nine_zero_le h0_1 h0_2 h0_3 h0_4 h0_5 h0_6 h0_7 h0_8 h0_9
  · rw [if_neg hpr]
    exact nine_zero_le h0_1 h0_2 h0_3 h0_4 h0_5 h0_6 h0_7 h0_8 h0_9

private lemma lemma_8_4_no_hole (d : Dim) {L : ℕ} [NeZero L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {Cw Ca : ℝ} (hCw0 : 0 < Cw) (hCa0 : 0 < Ca)
    (hwall_err : ∀ (V : Type) [Fintype V] [DecidableEq V] (A A' : Finset V) (s : V)
      (m : ℕ) (κ : ℝ) (Ψ : Cfg V → ℂ),
      Disjoint A A' → s ∉ A → s ∉ A' → 4 ≤ m → m ≤ A.card → m ≤ A'.card →
      A.card ≤ 16 * m → A'.card ≤ 16 * m → 0 < κ → κ ≤ 1 →
      ∫ p : Label V × Label V,
        (if p.1.2 ⊆ A ∧ p.2.2 ⊆ A' ∧ 4 * p.1.2.card ≤ A.card ∧ 4 * p.2.2.card ≤ A'.card ∧
            angle (dirVec p.1.1) (dirVec p.2.1) ≤ κ ^ 2 then
          partNorm (insert s (A ∪ A')) (wallVec A A' s p.1 p.2) Ψ else 0)
        ∂(labelMeasure V).prod (labelMeasure V) ≤
        Cw * ((κ ^ 2 + 1 / m) * ((∑ q ∈ A ∪ A', pairE s q Ψ) / m +
          pairSum (insert s (A ∪ A')) Ψ / (m : ℝ) ^ 2) + sqn Ψ / (m : ℝ) ^ 2))
    (hlarge_ang : ∀ (V : Type) [Fintype V] [DecidableEq V] (A A' : Finset V)
      (m : ℕ) (κ : ℝ) (Ψ : Cfg V → ℂ),
      Disjoint A A' → 4 ≤ m → m ≤ A.card → m ≤ A'.card →
      A.card ≤ 16 * m → A'.card ≤ 16 * m → 0 < κ → κ ≤ 1 →
      ∫ p : Label V × Label V,
        (if 4 * p.1.2.card ≤ A.card ∧ 4 * p.2.2.card ≤ A'.card ∧
            κ ^ 2 < angle (dirVec p.1.1) (dirVec p.2.1) then
          partNorm (A ∪ A') (fun σ => cellVec A p.1 σ * cellVec A' p.2 σ) Ψ else 0)
        ∂(labelMeasure V).prod (labelMeasure V) ≤
        Ca / κ ^ 4 * (pairSum (A ∪ A') Ψ / (m : ℝ) ^ 2 + sqn Ψ / (m : ℝ) ^ 2))
    (l : ℕ) (cell : Sites d L → ι) (extCells : Finset ι)
    (Y : Finset (Sites d L)) (Ψ Φ : Cfg (Sites d L) → ℂ)
    (x y : Sites d L) (hxE : cell x ∈ extCells) (hyE : cell y ∈ extCells)
    (hl : 5 ≤ l) (hpart : IsCellPartition d l cell extCells)
    (hc : cell x ≠ cell y) (hadj : (torusGraph d.toNat L).Adj x y)
    (hxY : x ∉ Y) (hyY : y ∉ Y) (hΨ : Dummy (insert x Y) Ψ)
    (hf_meas : Measurable (fun ω : ExtLabel (Sites d L) extCells =>
      if x ∉ Y ∧ y ∉ Y ∧ x ∉ (ω ⟨cell x, hxE⟩).2 ∧ y ∉ (ω ⟨cell y, hyE⟩).2 then
        spinorSqn (fun j τ =>
          extSpinorVec cell extCells Y ω Φ y j τ -
            extSpinorVec cell extCells Y ω Ψ x j τ)
      else 0))
    (hhole : ¬ ∃ z ∈ Y, cell z = cell x ∨ cell z = cell y) :
    let Ctot : ℝ := 4 + 32 * Cw + 384 * Ca + 576
    Integrable (fun ω : ExtLabel (Sites d L) extCells =>
      if x ∉ Y ∧ y ∉ Y ∧ x ∉ (ω ⟨cell x, hxE⟩).2 ∧ y ∉ (ω ⟨cell y, hyE⟩).2 then
        spinorSqn (fun j τ =>
          extSpinorVec cell extCells Y ω Φ y j τ -
            extSpinorVec cell extCells Y ω Ψ x j τ)
      else 0) (extLabelMeasure (Sites d L) extCells) ∧
    ∫ ω : ExtLabel (Sites d L) extCells,
      (if x ∉ Y ∧ y ∉ Y ∧ x ∉ (ω ⟨cell x, hxE⟩).2 ∧ y ∉ (ω ⟨cell y, hyE⟩).2 then
        spinorSqn (fun j τ =>
          extSpinorVec cell extCells Y ω Φ y j τ -
            extSpinorVec cell extCells Y ω Ψ x j τ)
      else 0) ∂extLabelMeasure (Sites d L) extCells ≤
      Ctot * sqn (hopFromTo Ψ Φ x y) +
        Ctot * (sqn Ψ / (l : ℝ) ^ d.toNat + sigmaGraphForm d l Y x Ψ) +
        Ctot * sigmaGraphForm d l Y y Φ := by
  intro Ctot
  let i₀ : ↥extCells := ⟨cell x, hxE⟩
  let i₁ : ↥extCells := ⟨cell y, hyE⟩
  have hi_ne : i₀ ≠ i₁ := fun h => hc (congrArg Subtype.val h)
  have hxy : x ≠ y := fun h => hc (congrArg cell h)
  have hl_pos : (0 : ℝ) < (l : ℝ) ^ d.toNat := by
    have : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    positivity
  let f : ExtLabel (Sites d L) extCells → ℝ := fun ω =>
    if x ∉ Y ∧ y ∉ Y ∧ x ∉ (ω i₀).2 ∧ y ∉ (ω i₁).2 then
      spinorSqn (fun j τ =>
        extSpinorVec cell extCells Y ω Φ y j τ -
          extSpinorVec cell extCells Y ω Ψ x j τ)
    else 0
  have hf_nn : ∀ ω, 0 ≤ f ω := fun ω => by
    dsimp only [f]; split_ifs <;> [exact Finset.sum_nonneg fun _ _ => sqn_nn _; exact le_rfl]
  have hno_hole : ∀ z ∈ Y, cell z ≠ cell x ∧ cell z ≠ cell y :=
    fun z hz => ⟨fun h1 => hhole ⟨z, hz, Or.inl h1⟩, fun h2 => hhole ⟨z, hz, Or.inr h2⟩⟩
  let A := cellSites cell (insert x Y) (cell x)
  let A' := cellSites cell (insert y Y) (cell y)
  have hcell_yx : cellSites cell (insert y Y) (cell x) = insert x A := by
    ext z
    simp only [A, cellSites, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, not_or]
    constructor
    · rintro ⟨h1, _, h3⟩
      by_cases hzx : z = x
      · exact Or.inl hzx
      · exact Or.inr ⟨h1, hzx, h3⟩
    · rintro (rfl | ⟨h1, _, h3⟩)
      · exact ⟨rfl, hxy, hxY⟩
      · exact ⟨h1, fun e => hc (h1.symm.trans (congrArg cell e)), h3⟩
  have hcell_xy : cellSites cell (insert x Y) (cell y) = insert y A' := by
    ext z
    simp only [A', cellSites, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, not_or]
    constructor
    · rintro ⟨h1, _, h3⟩
      by_cases hzy : z = y
      · exact Or.inl hzy
      · exact Or.inr ⟨h1, hzy, h3⟩
    · rintro (rfl | ⟨h1, _, h3⟩)
      · exact ⟨rfl, hxy.symm, hyY⟩
      · exact ⟨h1, fun e => hc ((congrArg cell e).symm.trans h1), h3⟩
  have hA_eq : A = (cellOf cell (cell x)).erase x := by
    ext z
    simp only [A, cellSites, cellOf, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, Finset.mem_insert, not_or]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩,
      fun ⟨h2, h1⟩ => ⟨h1, h2, fun hzY => (hno_hole z hzY).1 h1⟩⟩
  have hA'_eq : A' = (cellOf cell (cell y)).erase y := by
    ext z
    simp only [A', cellSites, cellOf, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, Finset.mem_insert, not_or]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩,
      fun ⟨h2, h1⟩ => ⟨h1, h2, fun hzY => (hno_hole z hzY).2 h1⟩⟩
  have hxA : x ∉ A := by rw [hA_eq]; exact Finset.notMem_erase x _
  have hyA : y ∉ A := by simp [A, cellSites, hc.symm]
  have hxA' : x ∉ A' := by simp [A', cellSites, hc]
  have hyA' : y ∉ A' := by rw [hA'_eq]; exact Finset.notMem_erase y _
  have hAA'_disj : Disjoint A A' := by
    rw [Finset.disjoint_left]
    intro z hzA hzA'
    exact hc (((Finset.mem_filter.mp hzA).2.1).symm.trans (Finset.mem_filter.mp hzA').2.1)
  have hA_insA'_disj : Disjoint A (insert y A') :=
    Finset.disjoint_insert_right.mpr ⟨hyA, hAA'_disj⟩
  have hinsA_A'_disj : Disjoint (insert x A) A' :=
    Finset.disjoint_insert_left.mpr ⟨hxA', hAA'_disj⟩
  let m : ℕ := l ^ d.toNat - 1
  have h25 : 25 ≤ l ^ d.toNat := pow_dim_ge_25_aux d hl
  have hm4 : 4 ≤ m := by dsimp only [m]; omega
  have h2m_ge : l ^ d.toNat ≤ 2 * m := by dsimp only [m]; omega
  have h2m_real : (l : ℝ) ^ d.toNat ≤ 2 * (m : ℝ) := by exact_mod_cast h2m_ge
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hpow_hi : (2 * l) ^ d.toNat ≤ 16 * m := by
    rw [mul_pow]
    have h28 : 2 ^ d.toNat ≤ 8 := dim_two_pow_le_eight d
    calc
      2 ^ d.toNat * l ^ d.toNat ≤ 8 * l ^ d.toNat := Nat.mul_le_mul_right _ h28
      _ ≤ 8 * (2 * m) := Nat.mul_le_mul_left 8 h2m_ge
      _ = 16 * m := by ring
  have hx_memD : x ∈ cellOf cell (cell x) := by simp [cellOf]
  have hy_memD' : y ∈ cellOf cell (cell y) := by simp [cellOf]
  have hins_xA : insert x A = cellOf cell (cell x) := by
    rw [hA_eq, Finset.insert_erase hx_memD]
  have hins_yA' : insert y A' = cellOf cell (cell y) := by
    rw [hA'_eq, Finset.insert_erase hy_memD']
  have hD_lo : l ^ d.toNat ≤ (cellOf cell (cell x)).card := hpart.card_lo x hxE
  have hD_hi : (cellOf cell (cell x)).card ≤ (2 * l) ^ d.toNat := hpart.card_hi x hxE
  have hD'_lo : l ^ d.toNat ≤ (cellOf cell (cell y)).card := hpart.card_lo y hyE
  have hD'_hi : (cellOf cell (cell y)).card ≤ (2 * l) ^ d.toNat := hpart.card_hi y hyE
  have hA_card : A.card = (cellOf cell (cell x)).card - 1 := by
    rw [hA_eq, Finset.card_erase_of_mem hx_memD]
  have hA'_card : A'.card = (cellOf cell (cell y)).card - 1 := by
    rw [hA'_eq, Finset.card_erase_of_mem hy_memD']
  have hm_le_A : m ≤ A.card := by dsimp only [m]; omega
  have hm_le_A' : m ≤ A'.card := by dsimp only [m]; omega
  have hm_le_insA : m ≤ (insert x A).card := by rw [hins_xA]; omega
  have hm_le_insA' : m ≤ (insert y A').card := by rw [hins_yA']; omega
  have hA_le_16m : A.card ≤ 16 * m := by omega
  have hA'_le_16m : A'.card ≤ 16 * m := by omega
  have hinsA_le_16m : (insert x A).card ≤ 16 * m := by rw [hins_xA]; omega
  have hinsA'_le_16m : (insert y A').card ≤ 16 * m := by rw [hins_yA']; omega
  have hvalid_at_x : ∀ q ∈ A ∪ insert y A', q ∉ insert x Y ∧ Near (4 * l) x q := by
    intro q hq
    rcases Finset.mem_union.mp hq with hqA | hqyA'
    · obtain ⟨hqc, hqX⟩ := (Finset.mem_filter.mp hqA).2
      have hqd : torusMaxDist x q ≤ 4 * l :=
        (hpart.diam_le x q hxE hqc.symm).trans (by omega)
      exact ⟨hqX, (near_iff_torusMaxDist_le (4 * l) x q).mpr hqd⟩
    · rw [← hcell_xy] at hqyA'
      obtain ⟨hqc, hqX⟩ := (Finset.mem_filter.mp hqyA').2
      have h1 := torusMaxDist_le_one_of_adj hadj
      have h2 := hpart.diam_le y q hyE hqc.symm
      have htr := torusMaxDist_triangle x y q
      exact ⟨hqX, (near_iff_torusMaxDist_le (4 * l) x q).mpr (by omega)⟩
  have hvalid_at_y : ∀ q ∈ insert x A ∪ A', q ∉ insert y Y ∧ Near (4 * l) y q := by
    intro q hq
    rcases Finset.mem_union.mp hq with hqxA | hqA'
    · rw [← hcell_yx] at hqxA
      obtain ⟨hqc, hqX⟩ := (Finset.mem_filter.mp hqxA).2
      have h1 : torusMaxDist y x ≤ 1 := by
        rw [torusMaxDist_comm]; exact torusMaxDist_le_one_of_adj hadj
      have h2 := hpart.diam_le x q hxE hqc.symm
      have htr := torusMaxDist_triangle y x q
      exact ⟨hqX, (near_iff_torusMaxDist_le (4 * l) y q).mpr (by omega)⟩
    · obtain ⟨hqc, hqX⟩ := (Finset.mem_filter.mp hqA').2
      have hqd : torusMaxDist y q ≤ 4 * l :=
        (hpart.diam_le y q hyE hqc.symm).trans (by omega)
      exact ⟨hqX, (near_iff_torusMaxDist_le (4 * l) y q).mpr hqd⟩
  have hpairSum_le_near_x : ∀ T : Finset (Sites d L), T ⊆ A ∪ insert y A' →
      pairSum T Ψ ≤ nearPairs l Y x Ψ := by
    intro T hT
    unfold pairSum nearPairs
    calc
      ∑ p ∈ T, ∑ q ∈ T.erase p, pairE p q Ψ
        ≤ ∑ p ∈ T, (if Near (4 * l) x p then sitePairs l Y x p Ψ else 0) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpv := hvalid_at_x p (hT hp)
          rw [if_pos hpv.2]
          unfold sitePairs
          calc
            ∑ q ∈ T.erase p, pairE p q Ψ =
                ∑ q ∈ T.erase p,
                  (if p ≠ q ∧ p ∉ insert x Y ∧ q ∉ insert x Y ∧ Near (4 * l) x q then
                    pairE p q Ψ else 0) := by
              refine Finset.sum_congr rfl fun q hq => ?_
              have hqv := hvalid_at_x q (hT (Finset.mem_of_mem_erase hq))
              rw [if_pos ⟨(Finset.ne_of_mem_erase hq).symm, hpv.1, hqv.1, hqv.2⟩]
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun q _ _ => by split_ifs <;> [exact spinPairE_nn p q Ψ; exact le_rfl]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun p _ _ => by split_ifs <;> [exact sitePairs_nonneg l Y x p Ψ; exact le_rfl]
  have hpairSum_le_near_y : ∀ T : Finset (Sites d L), T ⊆ insert x A ∪ A' →
      pairSum T Φ ≤ nearPairs l Y y Φ := by
    intro T hT
    unfold pairSum nearPairs
    calc
      ∑ p ∈ T, ∑ q ∈ T.erase p, pairE p q Φ
        ≤ ∑ p ∈ T, (if Near (4 * l) y p then sitePairs l Y y p Φ else 0) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpv := hvalid_at_y p (hT hp)
          rw [if_pos hpv.2]
          unfold sitePairs
          calc
            ∑ q ∈ T.erase p, pairE p q Φ =
                ∑ q ∈ T.erase p,
                  (if p ≠ q ∧ p ∉ insert y Y ∧ q ∉ insert y Y ∧ Near (4 * l) y q then
                    pairE p q Φ else 0) := by
              refine Finset.sum_congr rfl fun q hq => ?_
              have hqv := hvalid_at_y q (hT (Finset.mem_of_mem_erase hq))
              rw [if_pos ⟨(Finset.ne_of_mem_erase hq).symm, hpv.1, hqv.1, hqv.2⟩]
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun q _ _ => by split_ifs <;> [exact spinPairE_nn p q Φ; exact le_rfl]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun p _ _ => by split_ifs <;> [exact sitePairs_nonneg l Y y p Φ; exact le_rfl]
  have hsite_y_le : ∑ q ∈ A ∪ A', pairE y q Ψ ≤
      ∑ y' : Sites d L, if (torusGraph d.toNat L).Adj x y' then sitePairs l Y x y' Ψ else 0 := by
    have hy_valid := hvalid_at_x y
      (Finset.mem_union_right _ (Finset.mem_insert_self y A'))
    have h1 : ∑ q ∈ A ∪ A', pairE y q Ψ ≤ sitePairs l Y x y Ψ := by
      unfold sitePairs
      calc
        ∑ q ∈ A ∪ A', pairE y q Ψ =
            ∑ q ∈ A ∪ A',
              (if y ≠ q ∧ y ∉ insert x Y ∧ q ∉ insert x Y ∧ Near (4 * l) x q then
                pairE y q Ψ else 0) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          have hq_sub : q ∈ A ∪ insert y A' := by
            rcases Finset.mem_union.mp hq with hqA | hqA'
            · exact Finset.mem_union_left _ hqA
            · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hqA')
          have hqv := hvalid_at_x q hq_sub
          have hyq : y ≠ q := by
            rintro rfl
            rcases Finset.mem_union.mp hq with hyA'2 | hyA'3
            · exact hyA hyA'2
            · exact hyA' hyA'3
          rw [if_pos ⟨hyq, hy_valid.1, hqv.1, hqv.2⟩]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun q _ _ => by split_ifs <;> [exact spinPairE_nn y q Ψ; exact le_rfl]
    refine h1.trans ?_
    have hsingle := Finset.single_le_sum
      (f := fun y' : Sites d L =>
        if (torusGraph d.toNat L).Adj x y' then sitePairs l Y x y' Ψ else 0)
      (fun y' _ => by split_ifs <;> [exact sitePairs_nonneg l Y x y' Ψ; exact le_rfl])
      (Finset.mem_univ y)
    simpa [hadj] using hsingle
  have hinv_m : 1 / (m : ℝ) ≤ 2 / (l : ℝ) ^ d.toNat := by
    rw [div_le_div_iff₀ hm_pos hl_pos]; linarith
  have hinv_m2 : 1 / (m : ℝ) ^ 2 ≤ 4 / (l : ℝ) ^ (2 * d.toNat) := by
    have hpow2 : (l : ℝ) ^ (2 * d.toNat) = ((l : ℝ) ^ d.toNat) ^ 2 := by
      rw [mul_comm, pow_mul]
    rw [hpow2, div_le_div_iff₀ (pow_pos hm_pos 2) (pow_pos hl_pos 2)]
    nlinarith
  have hinv_m2_1 : 1 / (m : ℝ) ^ 2 ≤ 1 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      nlinarith
    exact div_le_one_of_le₀ hm1 (sq_nonneg _)
  have hinv_m2_ld : 1 / (m : ℝ) ^ 2 ≤ 2 / (l : ℝ) ^ d.toNat := by
    refine le_trans ?_ hinv_m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    rw [pow_two]
    exact div_le_div_of_nonneg_left zero_le_one hm_pos
      (le_mul_of_one_le_right hm_pos.le hm1)
  let S := ((Finset.univ : Finset ↥extCells).erase i₀).erase i₁
  have hTx_two : (A ∪ insert y A') ∪
      S.biUnion (fun k => cellSites cell (insert x Y) k.1) =
      extSpinSites cell extCells (insert x Y) := by
    rw [← hcell_xy, extSpinSites_eq_biUnion]
    ext z
    simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ,
      and_true, true_and]
    constructor
    · rintro ((h0 | h1) | ⟨k, _, hk⟩)
      · exact ⟨i₀, h0⟩
      · exact ⟨i₁, h1⟩
      · exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      by_cases hk0 : k = i₀
      · subst hk0; exact Or.inl (Or.inl hk)
      · by_cases hk1 : k = i₁
        · subst hk1; exact Or.inl (Or.inr hk)
        · exact Or.inr ⟨k, ⟨hk1, hk0⟩, hk⟩
  have hTx_wall : insert y (A ∪ A') = A ∪ insert y A' := by rw [Finset.union_insert]
  have hTx_wall_two : insert y (A ∪ A') ∪
      S.biUnion (fun k => cellSites cell (insert x Y) k.1) =
      extSpinSites cell extCells (insert x Y) := by
    rw [hTx_wall, hTx_two]
  have hTy_two : (insert x A ∪ A') ∪
      S.biUnion (fun k => cellSites cell (insert y Y) k.1) =
      extSpinSites cell extCells (insert y Y) := by
    rw [← hcell_yx, extSpinSites_eq_biUnion]
    ext z
    simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ,
      and_true, true_and]
    constructor
    · rintro ((h0 | h1) | ⟨k, _, hk⟩)
      · exact ⟨i₀, h0⟩
      · exact ⟨i₁, h1⟩
      · exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      by_cases hk0 : k = i₀
      · subst hk0; exact Or.inl (Or.inl hk)
      · by_cases hk1 : k = i₁
        · subst hk1; exact Or.inl (Or.inr hk)
        · exact Or.inr ⟨k, ⟨hk1, hk0⟩, hk⟩
  have hdisj_Tx : ∀ k : ↥extCells, k ≠ i₀ → k ≠ i₁ →
      Disjoint (cellSites cell (insert x Y) k.1) (A ∪ insert y A') := by
    intro k hk0 hk1
    rw [Finset.disjoint_union_right, ← hcell_xy]
    exact ⟨cellSites_disjoint_of_ne cell (insert x Y) (fun e => hk0 (Subtype.ext e)),
      cellSites_disjoint_of_ne cell (insert x Y) (fun e => hk1 (Subtype.ext e))⟩
  have hdisj_Ty : ∀ k : ↥extCells, k ≠ i₀ → k ≠ i₁ →
      Disjoint (cellSites cell (insert y Y) k.1) (insert x A ∪ A') := by
    intro k hk0 hk1
    rw [Finset.disjoint_union_right, ← hcell_yx]
    exact ⟨cellSites_disjoint_of_ne cell (insert y Y) (fun e => hk0 (Subtype.ext e)),
      cellSites_disjoint_of_ne cell (insert y Y) (fun e => hk1 (Subtype.ext e))⟩
  -- (1) Hop term
  obtain ⟨hi_hop, heq_hop⟩ :=
    integral_sqn_partAmpl cell extCells (insert y Y) (hopFromTo Ψ Φ x y)
  -- (2) Wall-hop error
  let WallCond : Label (Sites d L) → Label (Sites d L) → Prop := fun p p' =>
    p.2 ⊆ A ∧ p'.2 ⊆ A' ∧ 4 * p.2.card ≤ A.card ∧ 4 * p'.2.card ≤ A'.card ∧
      angle (dirVec p.1) (dirVec p'.1) ≤ (1 / 2 : ℝ) ^ 2
  have hm_WallCond : MeasurableSet {q : Label (Sites d L) × Label (Sites d L) |
      WallCond q.1 q.2} := by
    have h1 : MeasurableSet {q : Label (Sites d L) × Label (Sites d L) |
        q.1.2 ⊆ A ∧ 4 * q.1.2.card ≤ A.card} :=
      (measurable_flips_label fun B => B ⊆ A ∧ 4 * B.card ≤ A.card).preimage measurable_fst
    have h2 : MeasurableSet {q : Label (Sites d L) × Label (Sites d L) |
        q.2.2 ⊆ A' ∧ 4 * q.2.2.card ≤ A'.card} :=
      (measurable_flips_label fun B => B ⊆ A' ∧ 4 * B.card ≤ A'.card).preimage measurable_snd
    have h3 : MeasurableSet {q : Label (Sites d L) × Label (Sites d L) |
        angle (dirVec q.1.1) (dirVec q.2.1) ≤ (1 / 2 : ℝ) ^ 2} :=
      measurableSet_le measurable_angle_pair_label measurable_const
    have heq_s : {q : Label (Sites d L) × Label (Sites d L) | WallCond q.1 q.2} =
        ({q | q.1.2 ⊆ A ∧ 4 * q.1.2.card ≤ A.card} ∩
          {q | q.2.2 ⊆ A' ∧ 4 * q.2.2.card ≤ A'.card}) ∩
          {q | angle (dirVec q.1.1) (dirVec q.2.1) ≤ (1 / 2 : ℝ) ^ 2} := by
      ext q; simp [WallCond]; tauto
    rw [heq_s]
    exact (h1.inter h2).inter h3
  obtain ⟨hi_wall, heq_wall⟩ := integral_ext_two_cells cell extCells (insert x Y)
    (insert y (A ∪ A')) i₀ i₁ hi_ne
    (fun k hk0 hk1 => by rw [hTx_wall]; exact hdisj_Tx k hk0 hk1)
    Ψ (wallVec A A' y) (measurable_wallVec_pair A A' y) (wallVec_pair_bounded A A' y)
    WallCond hm_WallCond
  rw [hTx_wall_two] at hi_wall heq_wall
  have hb_wall : ∫ ω, (if WallCond (ω i₀) (ω i₁) then
        partNorm (extSpinSites cell extCells (insert x Y))
          (fun σ => wallVec A A' y (ω i₀) (ω i₁) σ *
            ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0)
      ∂extLabelMeasure (Sites d L) extCells ≤
      8 * Cw * (sqn Ψ / (l : ℝ) ^ d.toNat + sigmaGraphForm d l Y x Ψ) := by
    rw [heq_wall]
    have hite_w : (fun p : Label (Sites d L) × Label (Sites d L) =>
        if WallCond p.1 p.2 then
          partNorm (insert y (A ∪ A')) (wallVec A A' y p.1 p.2) Ψ else 0) =
      fun p => if p.1.2 ⊆ A ∧ p.2.2 ⊆ A' ∧ 4 * p.1.2.card ≤ A.card ∧
          4 * p.2.2.card ≤ A'.card ∧ angle (dirVec p.1.1) (dirVec p.2.1) ≤ (1 / 2 : ℝ) ^ 2 then
        partNorm (insert y (A ∪ A')) (wallVec A A' y p.1 p.2) Ψ else 0 :=
      funext fun p => ite_zero_congr Iff.rfl _
    rw [hite_w]
    have hw := hwall_err (Sites d L) A A' y m (1 / 2 : ℝ) Ψ hAA'_disj hyA hyA'
      hm4 hm_le_A hm_le_A' hA_le_16m hA'_le_16m (by norm_num) (by norm_num)
    refine hw.trans ?_
    have hkap : (1 / 2 : ℝ) ^ 2 + 1 / (m : ℝ) ≤ 2 := by
      have : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀
        (by exact_mod_cast (show 1 ≤ m by omega)) hm_pos.le
      linarith
    have hps : pairSum (insert y (A ∪ A')) Ψ ≤ nearPairs l Y x Ψ :=
      hpairSum_le_near_x (insert y (A ∪ A')) (by rw [hTx_wall])
    have h1 : (∑ q ∈ A ∪ A', pairE y q Ψ) / (m : ℝ) ≤
        2 * ((∑ y' : Sites d L, if (torusGraph d.toNat L).Adj x y' then
          sitePairs l Y x y' Ψ else 0) / (l : ℝ) ^ d.toNat) := by
      calc
        (∑ q ∈ A ∪ A', pairE y q Ψ) / (m : ℝ) =
            (1 / (m : ℝ)) * ∑ q ∈ A ∪ A', pairE y q Ψ := by ring
        _ ≤ (2 / (l : ℝ) ^ d.toNat) *
            ∑ y' : Sites d L, if (torusGraph d.toNat L).Adj x y' then
              sitePairs l Y x y' Ψ else 0 :=
            mul_le_mul hinv_m hsite_y_le
              (Finset.sum_nonneg fun q _ => spinPairE_nn y q Ψ) (by positivity)
        _ = _ := by ring
    have h2 : pairSum (insert y (A ∪ A')) Ψ / (m : ℝ) ^ 2 ≤
        4 * (nearPairs l Y x Ψ / (l : ℝ) ^ (2 * d.toNat)) := by
      calc
        pairSum (insert y (A ∪ A')) Ψ / (m : ℝ) ^ 2 =
            (1 / (m : ℝ) ^ 2) * pairSum (insert y (A ∪ A')) Ψ := by ring
        _ ≤ (4 / (l : ℝ) ^ (2 * d.toNat)) * nearPairs l Y x Ψ :=
            mul_le_mul hinv_m2 hps (pairSum_nn _ Ψ) (by positivity)
        _ = _ := by ring
    have h3 : sqn Ψ / (m : ℝ) ^ 2 ≤ 2 * (sqn Ψ / (l : ℝ) ^ d.toNat) := by
      calc
        sqn Ψ / (m : ℝ) ^ 2 = (1 / (m : ℝ) ^ 2) * sqn Ψ := by ring
        _ ≤ (2 / (l : ℝ) ^ d.toNat) * sqn Ψ :=
            mul_le_mul_of_nonneg_right hinv_m2_ld (sqn_nn Ψ)
        _ = _ := by ring
    have hsp_nn : 0 ≤ (∑ y' : Sites d L, if (torusGraph d.toNat L).Adj x y' then
        sitePairs l Y x y' Ψ else 0) / (l : ℝ) ^ d.toNat :=
      div_nonneg (Finset.sum_nonneg fun y' _ => by
        split_ifs <;> [exact sitePairs_nonneg l Y x y' Ψ; exact le_rfl]) hl_pos.le
    have hnp_nn : 0 ≤ nearPairs l Y x Ψ / (l : ℝ) ^ (2 * d.toNat) :=
      div_nonneg (nearPairs_nonneg l Y x Ψ) (by positivity)
    have hql_nn : 0 ≤ sqn Ψ / (l : ℝ) ^ d.toNat := div_nonneg (sqn_nn Ψ) hl_pos.le
    have hmul_kap := mul_le_mul hkap (add_le_add h1 h2)
      (add_nonneg (div_nonneg (Finset.sum_nonneg fun q _ => spinPairE_nn y q Ψ) hm_pos.le)
        (div_nonneg (pairSum_nn _ Ψ) (sq_nonneg _)))
      (by norm_num)
    have hsn := site_and_near_le_sigmaGraphForm d l Y x Ψ
    have hstep : ((1 / 2 : ℝ) ^ 2 + 1 / (m : ℝ)) *
        ((∑ q ∈ A ∪ A', pairE y q Ψ) / (m : ℝ) +
          pairSum (insert y (A ∪ A')) Ψ / (m : ℝ) ^ 2) + sqn Ψ / (m : ℝ) ^ 2 ≤
        8 * (sqn Ψ / (l : ℝ) ^ d.toNat + sigmaGraphForm d l Y x Ψ) := by
      linarith
    calc Cw * (((1 / 2 : ℝ) ^ 2 + 1 / (m : ℝ)) *
          ((∑ q ∈ A ∪ A', pairE y q Ψ) / (m : ℝ) +
            pairSum (insert y (A ∪ A')) Ψ / (m : ℝ) ^ 2) + sqn Ψ / (m : ℝ) ^ 2)
        ≤ Cw * (8 * (sqn Ψ / (l : ℝ) ^ d.toNat + sigmaGraphForm d l Y x Ψ)) :=
          mul_le_mul_of_nonneg_left hstep hCw0.le
      _ = 8 * Cw * (sqn Ψ / (l : ℝ) ^ d.toNat + sigmaGraphForm d l Y x Ψ) := by ring
  -- (3) Angle first-moment term
  let FewCond_x : Label (Sites d L) → Label (Sites d L) → Prop := fun p p' =>
    4 * p.2.card ≤ A.card ∧ 4 * p'.2.card ≤ (insert y A').card
  have hm_FewCond_x : MeasurableSet {q : Label (Sites d L) × Label (Sites d L) |
      FewCond_x q.1 q.2} :=
    ((measurable_flips_label fun B => 4 * B.card ≤ A.card).preimage measurable_fst).inter
      ((measurable_flips_label fun B => 4 * B.card ≤ (insert y A').card).preimage
        measurable_snd)
  let ρ_ang : Label (Sites d L) → Label (Sites d L) → Cfg (Sites d L) → ℂ := fun p p' σ =>
    ((Real.sqrt (angle (dirVec p.1) (dirVec p'.1)) : ℝ) : ℂ) *
      (cellVec A p σ * cellVec (insert y A') p' σ)
  have hρ_ang_meas : ∀ σ, Measurable fun q : Label (Sites d L) × Label (Sites d L) =>
      ρ_ang q.1 q.2 σ := fun σ =>
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp measurable_angle_pair_label)).mul
      (((measurable_cellVec_label A σ).comp measurable_fst).mul
        ((measurable_cellVec_label (insert y A') σ).comp measurable_snd))
  have hρ_ang_bd : ∃ M : ℝ, ∀ p p' σ, ‖ρ_ang p p' σ‖ ≤ M := by
    obtain ⟨M₁, hM₁0, hM₁⟩ := cellVec_bounded A
    obtain ⟨M₂, _, hM₂⟩ := cellVec_bounded (insert y A')
    refine ⟨M₁ * M₂, fun p p' σ => ?_⟩
    dsimp only [ρ_ang]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      norm_mul]
    have hs1 : Real.sqrt (angle (dirVec p.1) (dirVec p'.1)) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (angle_dir_bounds p.1 p'.1).2
    exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hs1).trans
      (mul_le_mul (hM₁ p σ) (hM₂ p' σ) (norm_nonneg _) hM₁0)
  obtain ⟨hi_ang1, heq_ang1⟩ := integral_ext_two_cells cell extCells (insert x Y)
    (A ∪ insert y A') i₀ i₁ hi_ne hdisj_Tx Ψ ρ_ang hρ_ang_meas hρ_ang_bd
    FewCond_x hm_FewCond_x
  rw [hTx_two] at hi_ang1 heq_ang1
  have hb_ang1 : ∫ ω, (if FewCond_x (ω i₀) (ω i₁) then
        partNorm (extSpinSites cell extCells (insert x Y))
          (fun σ => ρ_ang (ω i₀) (ω i₁) σ *
            ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0)
      ∂extLabelMeasure (Sites d L) extCells ≤
      16 * (sqn Ψ / (l : ℝ) ^ d.toNat + sigmaGraphForm d l Y x Ψ) := by
    rw [heq_ang1]
    have heq_rhs : (fun q : Label (Sites d L) × Label (Sites d L) =>
        if FewCond_x q.1 q.2 then partNorm (A ∪ insert y A') (ρ_ang q.1 q.2) Ψ else 0) =
      fun q => if 4 * q.1.2.card ≤ A.card ∧ 4 * q.2.2.card ≤ (insert y A').card then
        angle (dirVec q.1.1) (dirVec q.2.1) *
          partNorm (A ∪ insert y A')
            (fun σ => cellVec A q.1 σ * cellVec (insert y A') q.2 σ) Ψ else 0 := by
      funext q
      rw [ite_zero_congr (P := FewCond_x q.1 q.2)
        (Q := 4 * q.1.2.card ≤ A.card ∧ 4 * q.2.2.card ≤ (insert y A').card) Iff.rfl]
      dsimp only [ρ_ang]
      rw [partNorm_smul_fun, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (angle_dir_bounds q.1.1 q.2.1).1]
    rw [heq_rhs]
    refine (angle_first_moment A (insert y A') m Ψ hA_insA'_disj
      (by omega) hm_le_A hm_le_insA').trans ?_
    have hps : pairSum (A ∪ insert y A') Ψ ≤ nearPairs l Y x Ψ :=
      hpairSum_le_near_x (A ∪ insert y A') Finset.Subset.rfl
    have h1 : 4 / (m : ℝ) * sqn Ψ ≤ 8 * (sqn Ψ / (l : ℝ) ^ d.toNat) := by
      have : 4 / (m : ℝ) ≤ 8 / (l : ℝ) ^ d.toNat := by
        calc 4 / (m : ℝ) = 4 * (1 / (m : ℝ)) := by ring
          _ ≤ 4 * (2 / (l : ℝ) ^ d.toNat) := mul_le_mul_of_nonneg_left hinv_m (by norm_num)
          _ = 8 / (l : ℝ) ^ d.toNat := by ring
      calc 4 / (m : ℝ) * sqn Ψ ≤ 8 / (l : ℝ) ^ d.toNat * sqn Ψ :=
            mul_le_mul_of_nonneg_right this (sqn_nn Ψ)
        _ = _ := by ring
    have h2 : 4 / (m : ℝ) ^ 2 * pairSum (A ∪ insert y A') Ψ ≤
        16 * (nearPairs l Y x Ψ / (l : ℝ) ^ (2 * d.toNat)) := by
      have : 4 / (m : ℝ) ^ 2 ≤ 16 / (l : ℝ) ^ (2 * d.toNat) := by
        calc 4 / (m : ℝ) ^ 2 = 4 * (1 / (m : ℝ) ^ 2) := by ring
          _ ≤ 4 * (4 / (l : ℝ) ^ (2 * d.toNat)) :=
              mul_le_mul_of_nonneg_left hinv_m2 (by norm_num)
          _ = 16 / (l : ℝ) ^ (2 * d.toNat) := by ring
      calc 4 / (m : ℝ) ^ 2 * pairSum (A ∪ insert y A') Ψ ≤
            16 / (l : ℝ) ^ (2 * d.toNat) * nearPairs l Y x Ψ :=
            mul_le_mul this hps (pairSum_nn _ Ψ) (by positivity)
        _ = _ := by ring
    have hns := nearPairs_div_le_sigmaGraphForm d l Y x Ψ
    have hql_nn : 0 ≤ sqn Ψ / (l : ℝ) ^ d.toNat := div_nonneg (sqn_nn Ψ) hl_pos.le
    linarith
  -- (4)-(7) Many-flip terms via `ext_many_flips_bound` and `scale_many_flips_sigma`
  obtain ⟨hi_mx0, hb_mx0_raw⟩ := ext_many_flips_bound cell extCells (insert x Y) Ψ i₀
  obtain ⟨hi_mx1, hb_mx1_raw⟩ := ext_many_flips_bound cell extCells (insert x Y) Ψ i₁
  obtain ⟨hi_my0, hb_my0_raw⟩ := ext_many_flips_bound cell extCells (insert y Y) Φ i₀
  obtain ⟨hi_my1, hb_my1_raw⟩ := ext_many_flips_bound cell extCells (insert y Y) Φ i₁
  change Integrable (fun ω => if (cellSites cell (insert x Y) (cell y)).card <
      16 * (ω i₁).2.card then sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0) _ at hi_mx1
  change ∫ ω, (if (cellSites cell (insert x Y) (cell y)).card < 16 * (ω i₁).2.card then
      sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0) ∂_ ≤
    32 / ((cellSites cell (insert x Y) (cell y)).card : ℝ) ^ 2 *
      pairSum (cellSites cell (insert x Y) (cell y)) Ψ at hb_mx1_raw
  rw [hcell_xy] at hi_mx1 hb_mx1_raw
  change Integrable (fun ω => if (cellSites cell (insert y Y) (cell x)).card <
      16 * (ω i₀).2.card then sqn (partAmpl cell extCells (insert y Y) ω Φ) else 0) _ at hi_my0
  change ∫ ω, (if (cellSites cell (insert y Y) (cell x)).card < 16 * (ω i₀).2.card then
      sqn (partAmpl cell extCells (insert y Y) ω Φ) else 0) ∂_ ≤
    32 / ((cellSites cell (insert y Y) (cell x)).card : ℝ) ^ 2 *
      pairSum (cellSites cell (insert y Y) (cell x)) Φ at hb_my0_raw
  rw [hcell_yx] at hi_my0 hb_my0_raw
  have hb_mx0 : ∫ ω, (if A.card < 16 * (ω i₀).2.card then
        sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0)
      ∂extLabelMeasure (Sites d L) extCells ≤ 128 * sigmaGraphForm d l Y x Ψ :=
    hb_mx0_raw.trans (scale_many_flips_sigma d l m Y x Ψ A hl_pos hm_pos hinv_m2 hm_le_A
      (hpairSum_le_near_x A Finset.subset_union_left))
  have hb_mx1 : ∫ ω, (if (insert y A').card < 16 * (ω i₁).2.card then
        sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0)
      ∂extLabelMeasure (Sites d L) extCells ≤ 128 * sigmaGraphForm d l Y x Ψ :=
    hb_mx1_raw.trans (scale_many_flips_sigma d l m Y x Ψ (insert y A') hl_pos hm_pos hinv_m2
      hm_le_insA' (hpairSum_le_near_x (insert y A') Finset.subset_union_right))
  have hb_my0 : ∫ ω, (if (insert x A).card < 16 * (ω i₀).2.card then
        sqn (partAmpl cell extCells (insert y Y) ω Φ) else 0)
      ∂extLabelMeasure (Sites d L) extCells ≤ 128 * sigmaGraphForm d l Y y Φ :=
    hb_my0_raw.trans (scale_many_flips_sigma d l m Y y Φ (insert x A) hl_pos hm_pos hinv_m2
      hm_le_insA (hpairSum_le_near_y (insert x A) Finset.subset_union_left))
  have hb_my1 : ∫ ω, (if A'.card < 16 * (ω i₁).2.card then
        sqn (partAmpl cell extCells (insert y Y) ω Φ) else 0)
      ∂extLabelMeasure (Sites d L) extCells ≤ 128 * sigmaGraphForm d l Y y Φ :=
    hb_my1_raw.trans (scale_many_flips_sigma d l m Y y Φ A' hl_pos hm_pos hinv_m2 hm_le_A'
      (hpairSum_le_near_y A' Finset.subset_union_right))
  -- (8) & (9) Large-angle terms
  let LargeCond_x : Label (Sites d L) → Label (Sites d L) → Prop := fun p p' =>
    4 * p.2.card ≤ A.card ∧ 4 * p'.2.card ≤ (insert y A').card ∧
      (1 / 2 : ℝ) ^ 2 < angle (dirVec p.1) (dirVec p'.1)
  let LargeCond_y : Label (Sites d L) → Label (Sites d L) → Prop := fun p p' =>
    4 * p.2.card ≤ (insert x A).card ∧ 4 * p'.2.card ≤ A'.card ∧
      (1 / 2 : ℝ) ^ 2 < angle (dirVec p.1) (dirVec p'.1)
  have hm_Large_x : MeasurableSet {q : Label (Sites d L) × Label (Sites d L) |
      LargeCond_x q.1 q.2} :=
    ((measurable_flips_label fun B => 4 * B.card ≤ A.card).preimage measurable_fst).inter
      (((measurable_flips_label fun B => 4 * B.card ≤ (insert y A').card).preimage
        measurable_snd).inter
        (measurableSet_lt measurable_const measurable_angle_pair_label))
  have hm_Large_y : MeasurableSet {q : Label (Sites d L) × Label (Sites d L) |
      LargeCond_y q.1 q.2} :=
    ((measurable_flips_label fun B => 4 * B.card ≤ (insert x A).card).preimage
      measurable_fst).inter
      (((measurable_flips_label fun B => 4 * B.card ≤ A'.card).preimage
        measurable_snd).inter
        (measurableSet_lt measurable_const measurable_angle_pair_label))
  obtain ⟨Mb1, hMb1_0, hMb1⟩ := cellVec_bounded A
  obtain ⟨Mb2, _, hMb2⟩ := cellVec_bounded (insert y A')
  obtain ⟨Mb3, hMb3_0, hMb3⟩ := cellVec_bounded (insert x A)
  obtain ⟨Mb4, _, hMb4⟩ := cellVec_bounded A'
  obtain ⟨hi_lx, heq_lx⟩ := integral_ext_two_cells cell extCells (insert x Y)
    (A ∪ insert y A') i₀ i₁ hi_ne hdisj_Tx Ψ
    (fun p p' σ => cellVec A p σ * cellVec (insert y A') p' σ)
    (fun σ => ((measurable_cellVec_label A σ).comp measurable_fst).mul
      ((measurable_cellVec_label (insert y A') σ).comp measurable_snd))
    ⟨Mb1 * Mb2, fun p p' σ => by
      rw [norm_mul]; exact mul_le_mul (hMb1 p σ) (hMb2 p' σ) (norm_nonneg _) hMb1_0⟩
    LargeCond_x hm_Large_x
  obtain ⟨hi_ly, heq_ly⟩ := integral_ext_two_cells cell extCells (insert y Y)
    (insert x A ∪ A') i₀ i₁ hi_ne hdisj_Ty Φ
    (fun p p' σ => cellVec (insert x A) p σ * cellVec A' p' σ)
    (fun σ => ((measurable_cellVec_label (insert x A) σ).comp measurable_fst).mul
      ((measurable_cellVec_label A' σ).comp measurable_snd))
    ⟨Mb3 * Mb4, fun p p' σ => by
      rw [norm_mul]; exact mul_le_mul (hMb3 p σ) (hMb4 p' σ) (norm_nonneg _) hMb3_0⟩
    LargeCond_y hm_Large_y
  rw [hTx_two] at hi_lx heq_lx
  rw [hTy_two] at hi_ly heq_ly
  have hb_lx : ∫ ω, (if LargeCond_x (ω i₀) (ω i₁) then
        partNorm (extSpinSites cell extCells (insert x Y))
          (fun σ => (cellVec A (ω i₀) σ * cellVec (insert y A') (ω i₁) σ) *
            ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0)
      ∂extLabelMeasure (Sites d L) extCells ≤
      64 * Ca * (sqn Ψ / (l : ℝ) ^ d.toNat + sigmaGraphForm d l Y x Ψ) := by
    rw [heq_lx]
    have hite_lx : (fun p : Label (Sites d L) × Label (Sites d L) =>
        if LargeCond_x p.1 p.2 then
          partNorm (A ∪ insert y A')
            (fun σ => cellVec A p.1 σ * cellVec (insert y A') p.2 σ) Ψ else 0) =
      fun p => if 4 * p.1.2.card ≤ A.card ∧ 4 * p.2.2.card ≤ (insert y A').card ∧
          (1 / 2 : ℝ) ^ 2 < angle (dirVec p.1.1) (dirVec p.2.1) then
        partNorm (A ∪ insert y A')
          (fun σ => cellVec A p.1 σ * cellVec (insert y A') p.2 σ) Ψ else 0 :=
      funext fun p => ite_zero_congr Iff.rfl _
    rw [hite_lx]
    have hla := hlarge_ang (Sites d L) A (insert y A') m (1 / 2 : ℝ) Ψ hA_insA'_disj
      hm4 hm_le_A hm_le_insA' hA_le_16m hinsA'_le_16m (by norm_num) (by norm_num)
    refine hla.trans ?_
    have hps : pairSum (A ∪ insert y A') Ψ ≤ nearPairs l Y x Ψ :=
      hpairSum_le_near_x (A ∪ insert y A') Finset.Subset.rfl
    have h1 : pairSum (A ∪ insert y A') Ψ / (m : ℝ) ^ 2 ≤
        4 * (nearPairs l Y x Ψ / (l : ℝ) ^ (2 * d.toNat)) := by
      calc pairSum (A ∪ insert y A') Ψ / (m : ℝ) ^ 2 =
            (1 / (m : ℝ) ^ 2) * pairSum (A ∪ insert y A') Ψ := by ring
        _ ≤ (4 / (l : ℝ) ^ (2 * d.toNat)) * nearPairs l Y x Ψ :=
            mul_le_mul hinv_m2 hps (pairSum_nn _ Ψ) (by positivity)
        _ = _ := by ring
    have h2 : sqn Ψ / (m : ℝ) ^ 2 ≤ 2 * (sqn Ψ / (l : ℝ) ^ d.toNat) := by
      calc sqn Ψ / (m : ℝ) ^ 2 = (1 / (m : ℝ) ^ 2) * sqn Ψ := by ring
        _ ≤ (2 / (l : ℝ) ^ d.toNat) * sqn Ψ :=
            mul_le_mul_of_nonneg_right hinv_m2_ld (sqn_nn Ψ)
        _ = _ := by ring
    have hql_nn : 0 ≤ sqn Ψ / (l : ℝ) ^ d.toNat := div_nonneg (sqn_nn Ψ) hl_pos.le
    have hns := nearPairs_div_le_sigmaGraphForm d l Y x Ψ
    have hstep : pairSum (A ∪ insert y A') Ψ / (m : ℝ) ^ 2 + sqn Ψ / (m : ℝ) ^ 2 ≤
        4 * (sqn Ψ / (l : ℝ) ^ d.toNat + sigmaGraphForm d l Y x Ψ) := by
      linarith
    have hkap16 : Ca / (1 / 2 : ℝ) ^ 4 = 16 * Ca := by ring
    rw [hkap16]
    calc 16 * Ca * (pairSum (A ∪ insert y A') Ψ / (m : ℝ) ^ 2 + sqn Ψ / (m : ℝ) ^ 2)
        ≤ 16 * Ca * (4 * (sqn Ψ / (l : ℝ) ^ d.toNat + sigmaGraphForm d l Y x Ψ)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 64 * Ca * (sqn Ψ / (l : ℝ) ^ d.toNat + sigmaGraphForm d l Y x Ψ) := by ring
  have hb_ly : ∫ ω, (if LargeCond_y (ω i₀) (ω i₁) then
        partNorm (extSpinSites cell extCells (insert y Y))
          (fun σ => (cellVec (insert x A) (ω i₀) σ * cellVec A' (ω i₁) σ) *
            ∏ k ∈ S, cellVec (cellSites cell (insert y Y) k.1) (ω k) σ) Φ else 0)
      ∂extLabelMeasure (Sites d L) extCells ≤
      32 * Ca * sqn (hopFromTo Ψ Φ x y) +
        64 * Ca * (sqn Ψ / (l : ℝ) ^ d.toNat) +
        64 * Ca * sigmaGraphForm d l Y y Φ := by
    rw [heq_ly]
    have hite_ly : (fun p : Label (Sites d L) × Label (Sites d L) =>
        if LargeCond_y p.1 p.2 then
          partNorm (insert x A ∪ A')
            (fun σ => cellVec (insert x A) p.1 σ * cellVec A' p.2 σ) Φ else 0) =
      fun p => if 4 * p.1.2.card ≤ (insert x A).card ∧ 4 * p.2.2.card ≤ A'.card ∧
          (1 / 2 : ℝ) ^ 2 < angle (dirVec p.1.1) (dirVec p.2.1) then
        partNorm (insert x A ∪ A')
          (fun σ => cellVec (insert x A) p.1 σ * cellVec A' p.2 σ) Φ else 0 :=
      funext fun p => ite_zero_congr Iff.rfl _
    rw [hite_ly]
    have hla := hlarge_ang (Sites d L) (insert x A) A' m (1 / 2 : ℝ) Φ hinsA_A'_disj
      hm4 hm_le_insA hm_le_A' hinsA_le_16m hA'_le_16m (by norm_num) (by norm_num)
    refine hla.trans ?_
    have hps : pairSum (insert x A ∪ A') Φ ≤ nearPairs l Y y Φ :=
      hpairSum_le_near_y (insert x A ∪ A') Finset.Subset.rfl
    have h1 : pairSum (insert x A ∪ A') Φ / (m : ℝ) ^ 2 ≤
        4 * (nearPairs l Y y Φ / (l : ℝ) ^ (2 * d.toNat)) := by
      calc pairSum (insert x A ∪ A') Φ / (m : ℝ) ^ 2 =
            (1 / (m : ℝ) ^ 2) * pairSum (insert x A ∪ A') Φ := by ring
        _ ≤ (4 / (l : ℝ) ^ (2 * d.toNat)) * nearPairs l Y y Φ :=
            mul_le_mul hinv_m2 hps (pairSum_nn _ Φ) (by positivity)
        _ = _ := by ring
    have hΦ_sqn : sqn Φ ≤ 2 * sqn (hopFromTo Ψ Φ x y) + 2 * sqn Ψ := by
      have hΦ_eq : Φ = fun σ => hopFromTo Ψ Φ x y σ + Ψ (swapCfg x y σ) := by
        funext σ; unfold hopFromTo; ring
      have hsw := sqn_add_le (hopFromTo Ψ Φ x y) (fun σ => Ψ (swapCfg x y σ))
      rw [← hΦ_eq, sqn_swapCfg] at hsw
      exact hsw
    have h2 : sqn Φ / (m : ℝ) ^ 2 ≤
        2 * sqn (hopFromTo Ψ Φ x y) + 4 * (sqn Ψ / (l : ℝ) ^ d.toNat) := by
      have hd1 : sqn Φ / (m : ℝ) ^ 2 ≤
          (2 * sqn (hopFromTo Ψ Φ x y)) * (1 / (m : ℝ) ^ 2) +
            (2 * sqn Ψ) * (1 / (m : ℝ) ^ 2) := by
        calc sqn Φ / (m : ℝ) ^ 2 = sqn Φ * (1 / (m : ℝ) ^ 2) := by ring
          _ ≤ (2 * sqn (hopFromTo Ψ Φ x y) + 2 * sqn Ψ) * (1 / (m : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hΦ_sqn (by positivity)
          _ = _ := by ring
      have hd2 : (2 * sqn (hopFromTo Ψ Φ x y)) * (1 / (m : ℝ) ^ 2) ≤
          2 * sqn (hopFromTo Ψ Φ x y) :=
        mul_le_of_le_one_right (mul_nonneg zero_le_two (sqn_nn _)) hinv_m2_1
      have hd3 : (2 * sqn Ψ) * (1 / (m : ℝ) ^ 2) ≤ 4 * (sqn Ψ / (l : ℝ) ^ d.toNat) := by
        calc (2 * sqn Ψ) * (1 / (m : ℝ) ^ 2) ≤ (2 * sqn Ψ) * (2 / (l : ℝ) ^ d.toNat) :=
              mul_le_mul_of_nonneg_left hinv_m2_ld (mul_nonneg zero_le_two (sqn_nn Ψ))
          _ = 4 * (sqn Ψ / (l : ℝ) ^ d.toNat) := by ring
      linarith
    have hns := nearPairs_div_le_sigmaGraphForm d l Y y Φ
    have hstep : pairSum (insert x A ∪ A') Φ / (m : ℝ) ^ 2 + sqn Φ / (m : ℝ) ^ 2 ≤
        2 * sqn (hopFromTo Ψ Φ x y) + 4 * (sqn Ψ / (l : ℝ) ^ d.toNat) +
          4 * sigmaGraphForm d l Y y Φ := by
      linarith
    have hkap16 : Ca / (1 / 2 : ℝ) ^ 4 = 16 * Ca := by ring
    rw [hkap16]
    calc 16 * Ca * (pairSum (insert x A ∪ A') Φ / (m : ℝ) ^ 2 + sqn Φ / (m : ℝ) ^ 2)
        ≤ 16 * Ca * (2 * sqn (hopFromTo Ψ Φ x y) + 4 * (sqn Ψ / (l : ℝ) ^ d.toNat) +
            4 * sigmaGraphForm d l Y y Φ) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 32 * Ca * sqn (hopFromTo Ψ Φ x y) +
            64 * Ca * (sqn Ψ / (l : ℝ) ^ d.toNat) +
            64 * Ca * sigmaGraphForm d l Y y Φ := by ring
  -- Combine the 9 pieces via `integral_nine_le`
  have hle_pt : ∀ ω : ExtLabel (Sites d L) extCells,
      f ω ≤
        4 * sqn (partAmpl cell extCells (insert y Y) ω (hopFromTo Ψ Φ x y)) +
        4 * (if WallCond (ω i₀) (ω i₁) then
          partNorm (extSpinSites cell extCells (insert x Y))
            (fun σ => wallVec A A' y (ω i₀) (ω i₁) σ *
              ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0) +
        4 * (if FewCond_x (ω i₀) (ω i₁) then
          partNorm (extSpinSites cell extCells (insert x Y))
            (fun σ => ρ_ang (ω i₀) (ω i₁) σ *
              ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0) +
        2 * (if A.card < 16 * (ω i₀).2.card then
          sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0) +
        2 * (if (insert y A').card < 16 * (ω i₁).2.card then
          sqn (partAmpl cell extCells (insert x Y) ω Ψ) else 0) +
        2 * (if (insert x A).card < 16 * (ω i₀).2.card then
          sqn (partAmpl cell extCells (insert y Y) ω Φ) else 0) +
        2 * (if A'.card < 16 * (ω i₁).2.card then
          sqn (partAmpl cell extCells (insert y Y) ω Φ) else 0) +
        2 * (if LargeCond_x (ω i₀) (ω i₁) then
          partNorm (extSpinSites cell extCells (insert x Y))
            (fun σ => (cellVec A (ω i₀) σ * cellVec (insert y A') (ω i₁) σ) *
              ∏ k ∈ S, cellVec (cellSites cell (insert x Y) k.1) (ω k) σ) Ψ else 0) +
        2 * (if LargeCond_y (ω i₀) (ω i₁) then
          partNorm (extSpinSites cell extCells (insert y Y))
            (fun σ => (cellVec (insert x A) (ω i₀) σ * cellVec A' (ω i₁) σ) *
              ∏ k ∈ S, cellVec (cellSites cell (insert y Y) k.1) (ω k) σ) Φ else 0) := by
    intro ω
    have hpt := wall_bond_pointwise_le cell extCells Y hxE hyE hc hxY hyY Ψ Φ hΨ ω
    dsimp only [f]
    rw [ite_zero_congr (P := WallCond (ω i₀) (ω i₁))
        (Q := (ω i₀).2 ⊆ A ∧ (ω i₁).2 ⊆ A' ∧ 4 * (ω i₀).2.card ≤ A.card ∧
          4 * (ω i₁).2.card ≤ A'.card ∧
          angle (dirVec (ω i₀).1) (dirVec (ω i₁).1) ≤ (1 / 2 : ℝ) ^ 2) Iff.rfl,
      ite_zero_congr (P := FewCond_x (ω i₀) (ω i₁))
        (Q := 4 * (ω i₀).2.card ≤ A.card ∧ 4 * (ω i₁).2.card ≤ (insert y A').card) Iff.rfl,
      ite_zero_congr (P := LargeCond_x (ω i₀) (ω i₁))
        (Q := 4 * (ω i₀).2.card ≤ A.card ∧ 4 * (ω i₁).2.card ≤ (insert y A').card ∧
          (1 / 2 : ℝ) ^ 2 < angle (dirVec (ω i₀).1) (dirVec (ω i₁).1)) Iff.rfl,
      ite_zero_congr (P := LargeCond_y (ω i₀) (ω i₁))
        (Q := 4 * (ω i₀).2.card ≤ (insert x A).card ∧ 4 * (ω i₁).2.card ≤ A'.card ∧
          (1 / 2 : ℝ) ^ 2 < angle (dirVec (ω i₀).1) (dirVec (ω i₁).1)) Iff.rfl]
    exact hpt
  have hnn_hop : 0 ≤ sqn (hopFromTo Ψ Φ x y) := sqn_nn _
  have hnn_ql : 0 ≤ sqn Ψ / (l : ℝ) ^ d.toNat := div_nonneg (sqn_nn _) hl_pos.le
  have hnn_sx : 0 ≤ sigmaGraphForm d l Y x Ψ := sigmaGraphForm_nonneg d l Y x Ψ
  have hnn_sy : 0 ≤ sigmaGraphForm d l Y y Φ := sigmaGraphForm_nonneg d l Y y Φ
  have c_hop : (4 + 64 * Ca) * sqn (hopFromTo Ψ Φ x y) ≤
      Ctot * sqn (hopFromTo Ψ Φ x y) :=
    mul_le_mul_of_nonneg_right (by dsimp only [Ctot]; linarith) hnn_hop
  have c_ql : (32 * Cw + 256 * Ca + 64) * (sqn Ψ / (l : ℝ) ^ d.toNat) ≤
      Ctot * (sqn Ψ / (l : ℝ) ^ d.toNat) :=
    mul_le_mul_of_nonneg_right (by dsimp only [Ctot]; linarith) hnn_ql
  have c_sx : (32 * Cw + 128 * Ca + 576) * sigmaGraphForm d l Y x Ψ ≤
      Ctot * sigmaGraphForm d l Y x Ψ :=
    mul_le_mul_of_nonneg_right (by dsimp only [Ctot]; linarith) hnn_sx
  have c_sy : (128 * Ca + 512) * sigmaGraphForm d l Y y Φ ≤
      Ctot * sigmaGraphForm d l Y y Φ :=
    mul_le_mul_of_nonneg_right (by dsimp only [Ctot]; linarith) hnn_sy
  exact integral_nine_le hf_meas hf_nn
    hi_hop hi_wall hi_ang1 hi_mx0 hi_mx1 hi_my0 hi_my1 hi_lx hi_ly hle_pt
    (le_of_eq heq_hop) hb_wall hb_ang1 hb_mx0 hb_mx1 hb_my0 hb_my1 hb_lx hb_ly
    (by linarith)

/-- Sharper nearest-neighbor form of **Lemma 8.4 (Wall bonds, `g:lem:walls`)** in dimensions
`2` and `3`: for an exterior wall bond `x ∈ D ⊆ E`, `y ∈ D' ⊆ E` (`cell x ≠ cell y`,
`(torusGraph d.toNat L).Adj x y`), integrating `‖F_ω(X̂; y) - F_ω(X̂; x)‖²` over labels with
`x ∉ X̂ ∪ B_D` and `y ∉ X̂ ∪ B_{D'}` is bounded by
`C ‖f(X̂; y) - U_{yx} f(X̂; x)‖² + C ⟨f(X̂; x), (l^{-d} + Σ_graph(x)) f(X̂; x)⟩ + C ⟨f(X̂; y), Σ_graph(y) f(X̂; y)⟩`. -/
theorem lemma_8_4_walls_graph (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]
        (l : ℕ) (cell : Sites d L → ι) (extCells : Finset ι)
        (Y : Finset (Sites d L)) (Ψ Φ : Cfg (Sites d L) → ℂ)
        (x y : Sites d L) (hxE : cell x ∈ extCells) (hyE : cell y ∈ extCells),
        5 ≤ l →
        IsCellPartition d l cell extCells →
        cell x ≠ cell y →
        (torusGraph d.toNat L).Adj x y →
        (x ∉ Y → Dummy (insert x Y) Ψ) →
        Integrable (fun ω : ExtLabel (Sites d L) extCells =>
          if x ∉ Y ∧ y ∉ Y ∧ x ∉ (ω ⟨cell x, hxE⟩).2 ∧ y ∉ (ω ⟨cell y, hyE⟩).2 then
            spinorSqn (fun j τ =>
              extSpinorVec cell extCells Y ω Φ y j τ -
                extSpinorVec cell extCells Y ω Ψ x j τ)
          else 0) (extLabelMeasure (Sites d L) extCells) ∧
        ∫ ω : ExtLabel (Sites d L) extCells,
          (if x ∉ Y ∧ y ∉ Y ∧ x ∉ (ω ⟨cell x, hxE⟩).2 ∧ y ∉ (ω ⟨cell y, hyE⟩).2 then
            spinorSqn (fun j τ =>
              extSpinorVec cell extCells Y ω Φ y j τ -
                extSpinorVec cell extCells Y ω Ψ x j τ)
          else 0) ∂extLabelMeasure (Sites d L) extCells ≤
          C * sqn (hopFromTo Ψ Φ x y) +
            C * (sqn Ψ / (l : ℝ) ^ d.toNat + sigmaGraphForm d l Y x Ψ) +
            C * sigmaGraphForm d l Y y Φ := by
  obtain ⟨Cw, hCw0, hwall_err⟩ := wall_error 16
  obtain ⟨Ca, hCa0, hlarge_ang⟩ := large_angle 16
  let Ctot : ℝ := 4 + 32 * Cw + 384 * Ca + 576
  have hCtot_pos : 0 < Ctot := by dsimp only [Ctot]; positivity
  refine ⟨Ctot, hCtot_pos, ?_⟩
  intro L _ ι _ _ l cell extCells Y Ψ Φ x y hxE hyE hl hpart hc hadj hΨ_cond
  let i₀ : ↥extCells := ⟨cell x, hxE⟩
  let i₁ : ↥extCells := ⟨cell y, hyE⟩
  have hi_ne : i₀ ≠ i₁ := fun h => hc (congrArg Subtype.val h)
  have hxy : x ≠ y := fun h => hc (congrArg cell h)
  have hl_pos : (0 : ℝ) < (l : ℝ) ^ d.toNat := by
    have : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    positivity
  have hR_nn : 0 ≤ Ctot * sqn (hopFromTo Ψ Φ x y) +
      Ctot * (sqn Ψ / (l : ℝ) ^ d.toNat + sigmaGraphForm d l Y x Ψ) +
      Ctot * sigmaGraphForm d l Y y Φ :=
    add_nonneg (add_nonneg (mul_nonneg hCtot_pos.le (sqn_nn _))
      (mul_nonneg hCtot_pos.le (add_nonneg (div_nonneg (sqn_nn _) hl_pos.le)
        (sigmaGraphForm_nonneg d l Y x Ψ))))
      (mul_nonneg hCtot_pos.le (sigmaGraphForm_nonneg d l Y y Φ))
  -- Trivial case when `x ∈ Y` or `y ∈ Y`: the indicator is identically `0`
  by_cases hxyY : x ∉ Y ∧ y ∉ Y
  · obtain ⟨hxY, hyY⟩ := hxyY
    have hΨ : Dummy (insert x Y) Ψ := hΨ_cond hxY
    -- Measurability of the target integrand
    let PrimeCond : ExtLabel (Sites d L) extCells → Prop :=
      fun ω => x ∉ Y ∧ y ∉ Y ∧ x ∉ (ω i₀).2 ∧ y ∉ (ω i₁).2
    let f : ExtLabel (Sites d L) extCells → ℝ := fun ω =>
      if PrimeCond ω then
        spinorSqn (fun j τ =>
          extSpinorVec cell extCells Y ω Φ y j τ -
            extSpinorVec cell extCells Y ω Ψ x j τ)
      else 0
    have hm_Prime : MeasurableSet {ω : ExtLabel (Sites d L) extCells | PrimeCond ω} := by
      have h1 : MeasurableSet {ω : ExtLabel (Sites d L) extCells | x ∉ Y ∧ y ∉ Y} := by
        simp [hxY, hyY]
      have h2 : MeasurableSet {ω : ExtLabel (Sites d L) extCells | x ∉ (ω i₀).2} :=
        (measurable_flips_label fun B : Finset (Sites d L) => x ∉ B).preimage
          (measurable_pi_apply i₀)
      have h3 : MeasurableSet {ω : ExtLabel (Sites d L) extCells | y ∉ (ω i₁).2} :=
        (measurable_flips_label fun B : Finset (Sites d L) => y ∉ B).preimage
          (measurable_pi_apply i₁)
      have heq_set : {ω : ExtLabel (Sites d L) extCells | PrimeCond ω} =
          {ω | x ∉ Y ∧ y ∉ Y} ∩ ({ω | x ∉ (ω i₀).2} ∩ {ω | y ∉ (ω i₁).2}) := by
        ext ω; simp [PrimeCond, and_assoc]
      rw [heq_set]
      exact h1.inter (h2.inter h3)
    have hf_meas : Measurable f := by
      refine Measurable.ite hm_Prime ?_ measurable_const
      unfold spinorSqn extSpinorVec sqn
      refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun τ _ => ?_
      simp only [dif_pos hxE, dif_pos hyE]
      have hmy := ((Complex.continuous_conj.measurable.comp
        ((measurable_dirVec_label j).comp (measurable_pi_apply i₁)))).mul
        (measurable_partAmpl_apply cell extCells (insert y Y) Φ τ)
      have hmx := ((Complex.continuous_conj.measurable.comp
        ((measurable_dirVec_label j).comp (measurable_pi_apply i₀)))).mul
        (measurable_partAmpl_apply cell extCells (insert x Y) Ψ τ)
      exact (hmy.sub hmx).norm.pow_const 2
    have hf_nn : ∀ ω, 0 ≤ f ω := fun ω => by
      dsimp only [f]
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => sqn_nn _
      · exact le_rfl
    -- Split according to whether `Y` has a hole in `D_x ∪ D_y`
    by_cases hhole : ∃ z ∈ Y, cell z = cell x ∨ cell z = cell y
    · -- Any hole in `D_x ∪ D_y` lies within distance `2l + 1 ≤ 4l` of BOTH `x` and `y`!
      obtain ⟨z₀, hz₀Y, hz₀_cell⟩ := hhole
      have hnear_x : ∃ z ∈ Y, torusMaxDist x z ≤ 4 * l := by
        refine ⟨z₀, hz₀Y, ?_⟩
        rcases hz₀_cell with hzx | hzy
        · exact (hpart.diam_le x z₀ hxE hzx.symm).trans (by omega)
        · have h1 := torusMaxDist_le_one_of_adj hadj
          have h2 := hpart.diam_le y z₀ hyE hzy.symm
          have htr := torusMaxDist_triangle x y z₀
          omega
      have hnear_y : ∃ z ∈ Y, torusMaxDist y z ≤ 4 * l := by
        refine ⟨z₀, hz₀Y, ?_⟩
        rcases hz₀_cell with hzx | hzy
        · have h1 : torusMaxDist y x ≤ 1 := by
            rw [torusMaxDist_comm]; exact torusMaxDist_le_one_of_adj hadj
          have h2 := hpart.diam_le x z₀ hxE hzx.symm
          have htr := torusMaxDist_triangle y x z₀
          omega
        · exact (hpart.diam_le y z₀ hyE hzy.symm).trans (by omega)
      obtain ⟨hi_x, heq_x⟩ := integral_sqn_partAmpl cell extCells (insert x Y) Ψ
      obtain ⟨hi_y, heq_y⟩ := integral_sqn_partAmpl cell extCells (insert y Y) Φ
      let G0 : ExtLabel (Sites d L) extCells → ℝ := fun ω =>
        2 * sqn (partAmpl cell extCells (insert y Y) ω Φ) +
        2 * sqn (partAmpl cell extCells (insert x Y) ω Ψ)
      have hG0_int : Integrable G0 (extLabelMeasure (Sites d L) extCells) :=
        (hi_y.const_mul 2).add (hi_x.const_mul 2)
      have hle_G0 : ∀ ω, f ω ≤ G0 ω := by
        intro ω
        dsimp only [f, G0]
        split_ifs
        · refine (spinorSqn_sub_le _ _).trans ?_
          rw [spinorSqn_extSpinorVec Φ hyE, spinorSqn_extSpinorVec Ψ hxE]
        · exact add_nonneg (mul_nonneg zero_le_two (sqn_nn _))
            (mul_nonneg zero_le_two (sqn_nn _))
      have hf_int : Integrable f (extLabelMeasure (Sites d L) extCells) :=
        hG0_int.mono' hf_meas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_of_nonneg (hf_nn ω)]; exact hle_G0 ω)
      refine ⟨hf_int, (integral_mono hf_int hG0_int hle_G0).trans ?_⟩
      have hG0_val : ∫ ω, G0 ω ∂extLabelMeasure (Sites d L) extCells =
          2 * sqn Φ + 2 * sqn Ψ := by
        dsimp only [G0]
        rw [integral_add_pt (hi_y.const_mul 2) (hi_x.const_mul 2),
          integral_const_mul, integral_const_mul, heq_y, heq_x]
      rw [hG0_val]
      have hsig_x : sqn Ψ ≤ sigmaGraphForm d l Y x Ψ := by
        unfold sigmaGraphForm; rw [if_pos hnear_x]
        have h1 : 0 ≤ (∑ y' : Sites d L,
            if (torusGraph d.toNat L).Adj x y' then sitePairs l Y x y' Ψ else 0) /
              (l : ℝ) ^ d.toNat :=
          div_nonneg (Finset.sum_nonneg fun y' _ => by
            split_ifs <;> [exact sitePairs_nonneg l Y x y' Ψ; exact le_rfl]) hl_pos.le
        have h2 : 0 ≤ nearPairs l Y x Ψ / (l : ℝ) ^ (2 * d.toNat) :=
          div_nonneg (nearPairs_nonneg l Y x Ψ) (by positivity)
        exact le_add_of_nonneg_left (add_nonneg h1 h2)
      have hsig_y : sqn Φ ≤ sigmaGraphForm d l Y y Φ := by
        unfold sigmaGraphForm; rw [if_pos hnear_y]
        have h1 : 0 ≤ (∑ y' : Sites d L,
            if (torusGraph d.toNat L).Adj y y' then sitePairs l Y y y' Φ else 0) /
              (l : ℝ) ^ d.toNat :=
          div_nonneg (Finset.sum_nonneg fun y' _ => by
            split_ifs <;> [exact sitePairs_nonneg l Y y y' Φ; exact le_rfl]) hl_pos.le
        have h2 : 0 ≤ nearPairs l Y y Φ / (l : ℝ) ^ (2 * d.toNat) :=
          div_nonneg (nearPairs_nonneg l Y y Φ) (by positivity)
        exact le_add_of_nonneg_left (add_nonneg h1 h2)
      have hC_ge2 : (2 : ℝ) ≤ Ctot := by dsimp only [Ctot]; linarith
      have hhop_nn : 0 ≤ Ctot * sqn (hopFromTo Ψ Φ x y) :=
        mul_nonneg hCtot_pos.le (sqn_nn _)
      have hql_nn : 0 ≤ Ctot * (sqn Ψ / (l : ℝ) ^ d.toNat) :=
        mul_nonneg hCtot_pos.le (div_nonneg (sqn_nn _) hl_pos.le)
      have hsx2 : 2 * sqn Ψ ≤ Ctot * sigmaGraphForm d l Y x Ψ :=
        (mul_le_mul_of_nonneg_left hsig_x zero_le_two).trans
          (mul_le_mul_of_nonneg_right hC_ge2 (sigmaGraphForm_nonneg d l Y x Ψ))
      have hsy2 : 2 * sqn Φ ≤ Ctot * sigmaGraphForm d l Y y Φ :=
        (mul_le_mul_of_nonneg_left hsig_y zero_le_two).trans
          (mul_le_mul_of_nonneg_right hC_ge2 (sigmaGraphForm_nonneg d l Y y Φ))
      linarith
    · exact lemma_8_4_no_hole d hCw0 hCa0 hwall_err hlarge_ang l cell extCells Y Ψ Φ x y
        hxE hyE hl hpart hc hadj hxY hyY hΨ hf_meas hhole
  · -- `x ∈ Y ∨ y ∈ Y`: the integrand vanishes identically
    have hzero : (fun ω : ExtLabel (Sites d L) extCells =>
        if x ∉ Y ∧ y ∉ Y ∧ x ∉ (ω ⟨cell x, hxE⟩).2 ∧ y ∉ (ω ⟨cell y, hyE⟩).2 then
          spinorSqn (fun j τ =>
            extSpinorVec cell extCells Y ω Φ y j τ -
              extSpinorVec cell extCells Y ω Ψ x j τ)
        else 0) = fun _ => 0 := by
      funext ω
      rw [if_neg (fun h => hxyY ⟨h.1, h.2.1⟩)]
    rw [hzero]
    exact ⟨integrable_zero _ _ _, by simpa using hR_nn⟩

/-- **Lemma 8.4 (Wall bonds, `g:lem:walls`)** in dimensions `2` and `3`:
for an exterior wall bond `x ∈ D ⊆ E`, `y ∈ D' ⊆ E` (`cell x ≠ cell y`,
`(torusGraph d.toNat L).Adj x y`), integrating `‖F_ω(X̂; y) - F_ω(X̂; x)‖²` over labels with
`x ∉ X̂ ∪ B_D` and `y ∉ X̂ ∪ B_{D'}` is bounded by
`C ‖f(X̂; y) - U_{yx} f(X̂; x)‖² + C ⟨f(X̂; x), (l^{-d} + Σ(x)) f(X̂; x)⟩ + C ⟨f(X̂; y), Σ(y) f(X̂; y)⟩`. -/
theorem lemma_8_4_walls (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]
        (l : ℕ) (cell : Sites d L → ι) (extCells : Finset ι)
        (Y : Finset (Sites d L)) (Ψ Φ : Cfg (Sites d L) → ℂ)
        (x y : Sites d L) (hxE : cell x ∈ extCells) (hyE : cell y ∈ extCells),
        5 ≤ l →
        IsCellPartition d l cell extCells →
        cell x ≠ cell y →
        (torusGraph d.toNat L).Adj x y →
        (x ∉ Y → Dummy (insert x Y) Ψ) →
        Integrable (fun ω : ExtLabel (Sites d L) extCells =>
          if x ∉ Y ∧ y ∉ Y ∧ x ∉ (ω ⟨cell x, hxE⟩).2 ∧ y ∉ (ω ⟨cell y, hyE⟩).2 then
            spinorSqn (fun j τ =>
              extSpinorVec cell extCells Y ω Φ y j τ -
                extSpinorVec cell extCells Y ω Ψ x j τ)
          else 0) (extLabelMeasure (Sites d L) extCells) ∧
        ∫ ω : ExtLabel (Sites d L) extCells,
          (if x ∉ Y ∧ y ∉ Y ∧ x ∉ (ω ⟨cell x, hxE⟩).2 ∧ y ∉ (ω ⟨cell y, hyE⟩).2 then
            spinorSqn (fun j τ =>
              extSpinorVec cell extCells Y ω Φ y j τ -
                extSpinorVec cell extCells Y ω Ψ x j τ)
          else 0) ∂extLabelMeasure (Sites d L) extCells ≤
          C * sqn (hopFromTo Ψ Φ x y) +
            C * (sqn Ψ / (l : ℝ) ^ d.toNat + sigmaForm d l Y x Ψ) +
            C * sigmaForm d l Y y Φ := by
  obtain ⟨C, hC, hest⟩ := lemma_8_4_walls_graph d
  refine ⟨C, hC, ?_⟩
  intro L _ ι _ _ l cell extCells Y Ψ Φ x y hxE hyE hl hpart hc hadj hΨ
  obtain ⟨hi, hle⟩ := hest l cell extCells Y Ψ Φ x y hxE hyE hl hpart hc hadj hΨ
  refine ⟨hi, hle.trans ?_⟩
  have hsx := sigmaGraphForm_le_sigmaForm d l Y x Ψ
  have hsy := sigmaGraphForm_le_sigmaForm d l Y y Φ
  linarith [mul_le_mul_of_nonneg_left hsx hC.le, mul_le_mul_of_nonneg_left hsy hC.le]

/-- Specialization of **Lemma 8.4** to a hole family `g` (`IsHoleFamily Y g`). -/
theorem lemma_8_4_walls_holeFamily (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]
        (l : ℕ) (cell : Sites d L → ι) (extCells : Finset ι)
        (Y : Finset (Sites d L)) (g : Sites d L → Cfg (Sites d L) → ℂ)
        (x y : Sites d L) (hxE : cell x ∈ extCells) (hyE : cell y ∈ extCells),
        5 ≤ l →
        IsCellPartition d l cell extCells →
        cell x ≠ cell y →
        (torusGraph d.toNat L).Adj x y →
        IsHoleFamily Y g →
        Integrable (fun ω : ExtLabel (Sites d L) extCells =>
          if x ∉ Y ∧ y ∉ Y ∧ x ∉ (ω ⟨cell x, hxE⟩).2 ∧ y ∉ (ω ⟨cell y, hyE⟩).2 then
            spinorSqn (fun j τ =>
              extSpinorVec cell extCells Y ω (g y) y j τ -
                extSpinorVec cell extCells Y ω (g x) x j τ)
          else 0) (extLabelMeasure (Sites d L) extCells) ∧
        ∫ ω : ExtLabel (Sites d L) extCells,
          (if x ∉ Y ∧ y ∉ Y ∧ x ∉ (ω ⟨cell x, hxE⟩).2 ∧ y ∉ (ω ⟨cell y, hyE⟩).2 then
            spinorSqn (fun j τ =>
              extSpinorVec cell extCells Y ω (g y) y j τ -
                extSpinorVec cell extCells Y ω (g x) x j τ)
          else 0) ∂extLabelMeasure (Sites d L) extCells ≤
          C * sqn (hopFromTo (g x) (g y) x y) +
            C * (sqn (g x) / (l : ℝ) ^ d.toNat + sigmaForm d l Y x (g x)) +
            C * sigmaForm d l Y y (g y) := by
  obtain ⟨C, hC, hest⟩ := lemma_8_4_walls d
  exact ⟨C, hC, fun l cell extCells Y g x y hxE hyE hl hpart hc hadj hg =>
    hest l cell extCells Y (g x) (g y) x y hxE hyE hl hpart hc hadj (fun _ => hg.2 x)⟩

end WallBonds

/-! ## Bridges to `TJConf (Sites d L) → ℂ` and `WeakExchange` bond costs -/

section WaveBridges

/-- For any projected `t-J` wave `ψ : TJConf (Sites d L) → ℂ`, sign rule `s`, and fixed other
holes `Y`, the antisymmetrized hole-sector vectors `x ↦ amp s.sgn (holeVec ψ) Y x` form a
valid `IsHoleFamily Y`. -/
theorem isHoleFamily_amp_holeVec {d : Dim} {L : ℕ} [NeZero L]
    (s : HubbardCoexistence.Phys.SignRule (Sites d L))
    (ψ : HubbardCoexistence.Phys.TJConf (Sites d L) → ℂ)
    (Y : Finset (Sites d L)) :
    IsHoleFamily Y (amp s.sgn (holeVec ψ) Y) := by
  refine ⟨fun x hx => amp_mem s.sgn (holeVec ψ) hx, fun x σ hσ => ?_⟩
  by_cases hx : x ∈ Y
  · simp [amp_mem s.sgn (holeVec ψ) hx]
  · rw [amp_apply s.sgn (holeVec ψ) hx σ, holeVec_dummy ψ (insert x Y) σ hσ, mul_zero]

/-- Summing `sqn (hopFromTo ...)` for `amp s.sgn (holeVec ψ) Y` over all other-hole sets `Y`
equals the symmetric bond kinetic cost `ordCost s x y ψ + ordCost s y x ψ` appearing in
`WeakExchange.kinetic`. -/
theorem sum_sqn_hopFromTo_eq_ordCost {V : Type} [Fintype V] [DecidableEq V]
    (s : HubbardCoexistence.Phys.SignRule V)
    (ψ : HubbardCoexistence.Phys.TJConf V → ℂ) {x y : V} (hxy : x ≠ y) :
    ∑ Y : Finset V,
        sqn (hopFromTo (amp s.sgn (holeVec ψ) Y x) (amp s.sgn (holeVec ψ) Y y) x y) =
      HubbardCoexistence.Phys.ordCost s x y ψ +
        HubbardCoexistence.Phys.ordCost s y x ψ :=
  bond_eq s ψ hxy

end WaveBridges

end WeakExchange.Wall
