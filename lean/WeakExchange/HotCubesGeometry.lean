-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Local
public import WeakExchange.Surface
public import WeakExchange.Grid
public import WeakExchange.Collar
public import WeakExchange.RegionExchange
public import WeakExchange.Whitney
public import WeakExchange.LabelTrace
public import WeakExchange.EdgeRemovalsCutoff
public import WeakExchange.EdgeRemovalsBoxes
public import WeakExchange.EdgeRemovalsState
public import WeakExchange.GluePriceWeights
public import WeakExchange.GluePriceExchange
public import WeakExchange.FullCells
public import WeakExchange.Crude
import Mathlib

/-!
# Section 14.2 hot cubes, boundary removal sets, separation, and overlap counting

Formalizes the geometric definitions and separation/counting lemmas of Section 14.2:
* the Section 13.4 cube prices `B(Q)`, `V(Q)`, `Z_p(Q)` (`cubeB`, `cubeV`, `cubeZp`) and the
  Section 14.2 hot-cube family `hotCubes`, cold-cube complement `coldCubes`, hot union `hotRegion`,
  boundary removal set `hotBoundary` (`S = ∂I ∩ ℋ^{(10)}`), global cutoff profile `globalThetaS`
  and amplitude `globalChiS`, forced non-full cells `hotForcedCells` within `10 w` of `hotRegion`,
  and modified collar weights `hotKeepWeight`, `hotSeaWeightOne`, `hotSeaWeightTwo`;
* lattice-path realization of `distSet x I` on `rim d I` (`exists_mem_rim_eq_distSet`), proving
  that `globalChiS = 0` on near-surface exterior sites and boundary bonds near hot cubes, and that
  `hotKeepWeight = 0` identically on `Iᶜ ∩ thicken d R (hotRegion q H_cubes)`;
* Whitney-kernel separation (`whitney_support_cold_of_chiS_ne_zero`), showing that whenever
  `χ_S` does not vanish on a near-surface exterior bond (`u ≤ 4 ζ`), `whitneyKernel` cannot
  reach the `5R` neighborhood of hot cubes and stays in the exterior within `5 ζ R` of `I`.
  Inclusion in surface cubes uses a separate localization estimate.
* exact far-zone invariance beyond `15 w` (and on `farHotCells`, distance `> 20 w`) and
  deep-exterior invariance (`u ≥ 4 w + 1`);
* plane-slab bounds on `vol d R (lostSites d R S I)` and `#(unitCubesMeeting d L R S)`, the
  `O(A (s₁ / w)^{d - 1} #ℋ)` count of active cells within `20 w` of hot cubes (`card_nearHotCells_le`),
  and the `O(w^{d - 1})` cell-face boundary-shell volume bound (`vol_cell_faceShell_le`).
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace HotCubes

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators Classical

/-! ## Section 1: Active collar cells, Section 13.4 cube functionals, and Section 14.2 hot sets -/

section Definitions

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Cells `z_K ∈ K.origins` meeting `{x ∈ Iᶜ : u(x) ≤ 5 w}` (Section 13.2). -/
def activeCells {R w : ℝ} (K : Cells d L R w) (I : Region d L) : Finset (Sites d L) :=
  K.origins.filter fun z_K =>
    ∃ x ∈ K.box z_K, x ∉ I ∧ GluePrice.rescaledDist R I x ≤ 5 * w

/-- Cells `z_K ∈ K.origins` meeting `cube q z_Q ∩ Iᶜ ∩ {u ≤ 5 w}` (counted in `B(Q)` and `Z_p(Q)`). -/
def cubeActiveCells {R w : ℝ} (K : Cells d L R w) (q : ℕ) (I : Region d L)
    (z_Q : Sites d L) : Finset (Sites d L) :=
  K.origins.filter fun z_K =>
    ∃ x ∈ K.box z_K ∩ cube q z_Q, x ∉ I ∧ GluePrice.rescaledDist R I x ≤ 5 * w

/-- Cells `z_K ∈ K.origins` meeting `cube q z_Q ∩ Iᶜ ∩ ({u ≤ 3} ∪ {4 w - 1 ≤ u ≤ 4 w + 1})`
(counted in `V(Q)`, Section 13.4). -/
def cubeEmptyShellCells {R w : ℝ} (K : Cells d L R w) (q : ℕ) (I : Region d L)
    (z_Q : Sites d L) : Finset (Sites d L) :=
  K.origins.filter fun z_K =>
    ∃ x ∈ K.box z_K ∩ cube q z_Q, x ∉ I ∧
      (GluePrice.rescaledDist R I x ≤ 3 ∨
        (4 * w - 1 ≤ GluePrice.rescaledDist R I x ∧
          GluePrice.rescaledDist R I x ≤ 4 * w + 1))

/-- Active cells meeting `cube q z_Q ∩ Iᶜ ∩ {u ≤ 5 w}` that contain an exterior point with
`u(x) ≥ 3 ζ` and `|n'(x) + p| ≤ 2 / w` (counted in `Z_p(Q)`, Section 13.4). -/
def cubeZpCells {R w : ℝ} (K : Cells d L R w) (q : ℕ) (ζ : ℝ) (p_dir : Fin 3 → ℝ)
    (I : Region d L) (n' : Sites d L → Fin 3 → ℝ) (z_Q : Sites d L) : Finset (Sites d L) :=
  (cubeActiveCells K q I z_Q).filter fun z_K =>
    ∃ x ∈ K.box z_K, x ∉ I ∧ 3 * ζ ≤ GluePrice.rescaledDist R I x ∧
      GluePrice.vecNorm (n' x + p_dir) ≤ 2 / w

lemma cubeActiveCells_subset_activeCells {R w : ℝ} (K : Cells d L R w) (q : ℕ)
    (I : Region d L) (z_Q : Sites d L) :
    cubeActiveCells K q I z_Q ⊆ activeCells K I := by
  intro z_K hz
  obtain ⟨horig, x, hxinter, hxI, hxu⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨horig, x, (Finset.mem_inter.mp hxinter).1, hxI, hxu⟩

/-- Single-label `E`-bad cell sum on `cube q z_Q` (Section 13.4). -/
def badSample {R w : ℝ} (K : Cells d L R w) (η' : ℝ) (q : ℕ) (I : Region d L)
    (pair : Pair d L) (z_Q : Sites d L) : ℝ :=
  ∑ z_K ∈ cubeActiveCells K q I z_Q,
    if pair.eBad R η' Iᶜ (K.large z_K) then 1 + pair.localTrace (K.large z_K ∩ Iᶜ) else 0

/-- Single-label `E`-empty cell price `w^{d - 1} * #{K E-empty}` on `cube q z_Q` (Section 13.4). -/
def emptySample {R w : ℝ} (K : Cells d L R w) (η' : ℝ) (q : ℕ) (I : Region d L)
    (pair : Pair d L) (z_Q : Sites d L) : ℝ :=
  w ^ (d.toNat - 1) *
    (((cubeEmptyShellCells K q I z_Q).filter fun z_K =>
      pair.eEmpty η' Iᶜ (K.large z_K)).card : ℝ)

/-- Single-label `E`-full antipodal cell price `w^d * #{K E-full with |n' + p| ≤ 2 / w}`
on `cube q z_Q` (Section 13.4). -/
def zpSample {R w : ℝ} (K : Cells d L R w) (η' ζ : ℝ) (p_dir : Fin 3 → ℝ) (q : ℕ)
    (I : Region d L) (pair : Pair d L) (n' : Sites d L → Fin 3 → ℝ) (z_Q : Sites d L) : ℝ :=
  w ^ d.toNat *
    (((cubeZpCells K q ζ p_dir I n' z_Q).filter fun z_K =>
      pair.eFull R η' Iᶜ (K.large z_K)).card : ℝ)

lemma badSample_nonneg {R w : ℝ} (K : Cells d L R w) (η' : ℝ) (q : ℕ) (I : Region d L)
    (pair : Pair d L) (z_Q : Sites d L) :
    0 ≤ badSample K η' q I pair z_Q := by
  refine Finset.sum_nonneg fun z_K _ => ?_
  split_ifs
  · have htr : 0 ≤ pair.localTrace (K.large z_K ∩ Iᶜ) :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ => pair.diag_re_nonneg x i
    linarith
  · exact le_rfl

lemma emptySample_nonneg {R w : ℝ} (hw : 0 ≤ w) (K : Cells d L R w) (η' : ℝ) (q : ℕ)
    (I : Region d L) (pair : Pair d L) (z_Q : Sites d L) :
    0 ≤ emptySample K η' q I pair z_Q :=
  mul_nonneg (pow_nonneg hw _) (Nat.cast_nonneg _)

lemma zpSample_nonneg {R w : ℝ} (hw : 0 ≤ w) (K : Cells d L R w) (η' ζ : ℝ)
    (p_dir : Fin 3 → ℝ) (q : ℕ) (I : Region d L) (pair : Pair d L)
    (n' : Sites d L → Fin 3 → ℝ) (z_Q : Sites d L) :
    0 ≤ zpSample K η' ζ p_dir q I pair n' z_Q :=
  mul_nonneg (pow_nonneg hw _) (Nat.cast_nonneg _)

/-- Expected `E`-bad cell charge `B(Q)` over exterior labels `(Ω', μ', wt)` (Section 13.4). -/
def cubeB {Ω' : Type*} [MeasurableSpace Ω'] (μ' : Measure Ω') (wt : Ω' → ℝ)
    {R w : ℝ} (K : Cells d L R w) (η' : ℝ) (q : ℕ) (I : Region d L)
    (pair : Ω' → Pair d L) (z_Q : Sites d L) : ℝ :=
  ∫ σ', wt σ' * badSample K η' q I (pair σ') z_Q ∂μ'

/-- Expected `E`-empty shell price `V(Q)` over exterior labels `(Ω', μ', wt)` (Section 13.4). -/
def cubeV {Ω' : Type*} [MeasurableSpace Ω'] (μ' : Measure Ω') (wt : Ω' → ℝ)
    {R w : ℝ} (K : Cells d L R w) (η' : ℝ) (q : ℕ) (I : Region d L)
    (pair : Ω' → Pair d L) (z_Q : Sites d L) : ℝ :=
  ∫ σ', wt σ' * emptySample K η' q I (pair σ') z_Q ∂μ'

/-- Expected `E`-full antipodal price `Z_p(Q)` over exterior labels `(Ω', μ', wt)` (Section 13.4). -/
def cubeZp {Ω' : Type*} [MeasurableSpace Ω'] (μ' : Measure Ω') (wt : Ω' → ℝ)
    {R w : ℝ} (K : Cells d L R w) (η' ζ : ℝ) (p_dir : Fin 3 → ℝ) (q : ℕ) (I : Region d L)
    (pair : Ω' → Pair d L) (n' : Ω' → Sites d L → Fin 3 → ℝ) (z_Q : Sites d L) : ℝ :=
  ∫ σ', wt σ' * zpSample K η' ζ p_dir q I (pair σ') (n' σ') z_Q ∂μ'

lemma cubeB_nonneg {Ω' : Type*} [MeasurableSpace Ω'] (μ' : Measure Ω') {wt : Ω' → ℝ}
    (hwt : ∀ σ', 0 ≤ wt σ') {R w : ℝ} (K : Cells d L R w) (η' : ℝ) (q : ℕ) (I : Region d L)
    (pair : Ω' → Pair d L) (z_Q : Sites d L) :
    0 ≤ cubeB μ' wt K η' q I pair z_Q :=
  integral_nonneg fun σ' => mul_nonneg (hwt σ') (badSample_nonneg K η' q I (pair σ') z_Q)

lemma cubeV_nonneg {Ω' : Type*} [MeasurableSpace Ω'] (μ' : Measure Ω') {wt : Ω' → ℝ}
    (hwt : ∀ σ', 0 ≤ wt σ') {R w : ℝ} (hw : 0 ≤ w) (K : Cells d L R w) (η' : ℝ) (q : ℕ)
    (I : Region d L) (pair : Ω' → Pair d L) (z_Q : Sites d L) :
    0 ≤ cubeV μ' wt K η' q I pair z_Q :=
  integral_nonneg fun σ' => mul_nonneg (hwt σ') (emptySample_nonneg hw K η' q I (pair σ') z_Q)

lemma cubeZp_nonneg {Ω' : Type*} [MeasurableSpace Ω'] (μ' : Measure Ω') {wt : Ω' → ℝ}
    (hwt : ∀ σ', 0 ≤ wt σ') {R w : ℝ} (hw : 0 ≤ w) (K : Cells d L R w) (η' ζ : ℝ)
    (p_dir : Fin 3 → ℝ) (q : ℕ) (I : Region d L) (pair : Ω' → Pair d L)
    (n' : Ω' → Sites d L → Fin 3 → ℝ) (z_Q : Sites d L) :
    0 ≤ cubeZp μ' wt K η' ζ p_dir q I pair n' z_Q :=
  integral_nonneg fun σ' => mul_nonneg (hwt σ')
    (zpSample_nonneg hw K η' ζ p_dir q I (pair σ') (n' σ') z_Q)

/-- The Lemma 13.2 per-cube price bracket
`C R² q_Q + C_w B(Q) + C V(Q) + C Z_p(Q) + (C / w) s₁^{d - 1}`. -/
def priceBracket (d : Dim) (R w s₁ C C_w : ℝ)
    (qCube BCube VCube ZpCube : Sites d L → ℝ) (z_Q : Sites d L) : ℝ :=
  C * (R ^ 2 * qCube z_Q) + C_w * BCube z_Q + C * VCube z_Q + C * ZpCube z_Q +
    (C / w) * s₁ ^ (d.toNat - 1)

/-- The Lemma 14.2 hot-cube replacement bracket `C s₁^{d - 1} + C V(Q)` (`C s₁² + C V(Q)` in 3D). -/
def hotPriceBracket (d : Dim) (s₁ C : ℝ) (VCube : Sites d L → ℝ) (z_Q : Sites d L) : ℝ :=
  C * s₁ ^ (d.toNat - 1) + C * VCube z_Q

/-- Hot-cube criterion of Section 14.2: `R² q_Q + B(Q) > s₁^{d - 1}` (`> s₁²` for `d = 3`). -/
def isHotCube (d : Dim) (R s₁ : ℝ) (qCube BCube : Sites d L → ℝ) (z_Q : Sites d L) : Prop :=
  s₁ ^ (d.toNat - 1) < R ^ 2 * qCube z_Q + BCube z_Q

/-- The set of hot boundary cubes `Q ∈ 𝒬_O` (`surfaceCubes d q O`) of Section 14.2. -/
def hotCubes (d : Dim) {L : ℕ} [NeZero L] (q : ℕ) (R : ℝ)
    (O : Region d L) (qCube BCube : Sites d L → ℝ) : Finset (Sites d L) :=
  (surfaceCubes d q O).filter (isHotCube d R ((q : ℝ) / R) qCube BCube)

/-- The complementary set of non-hot ("cold") boundary cubes `Q ∈ 𝒬_O \ hotCubes`. -/
def coldCubes (d : Dim) {L : ℕ} [NeZero L] (q : ℕ) (R : ℝ)
    (O : Region d L) (qCube BCube : Sites d L → ℝ) : Finset (Sites d L) :=
  (surfaceCubes d q O).filter fun z_Q => ¬ isHotCube d R ((q : ℝ) / R) qCube BCube z_Q

lemma hotCubes_subset_surfaceCubes (q : ℕ) (R : ℝ) (O : Region d L)
    (qCube BCube : Sites d L → ℝ) :
    hotCubes d q R O qCube BCube ⊆ surfaceCubes d q O :=
  Finset.filter_subset _ _

lemma coldCubes_subset_surfaceCubes (q : ℕ) (R : ℝ) (O : Region d L)
    (qCube BCube : Sites d L → ℝ) :
    coldCubes d q R O qCube BCube ⊆ surfaceCubes d q O :=
  Finset.filter_subset _ _

lemma disjoint_hotCubes_coldCubes (q : ℕ) (R : ℝ) (O : Region d L)
    (qCube BCube : Sites d L → ℝ) :
    Disjoint (hotCubes d q R O qCube BCube) (coldCubes d q R O qCube BCube) :=
  Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1

lemma hotCubes_union_coldCubes (q : ℕ) (R : ℝ) (O : Region d L)
    (qCube BCube : Sites d L → ℝ) :
    hotCubes d q R O qCube BCube ∪ coldCubes d q R O qCube BCube = surfaceCubes d q O := by
  ext z
  by_cases hz : isHotCube d R ((q : ℝ) / R) qCube BCube z <;>
    simp [hotCubes, coldCubes, hz]

omit [NeZero L] in
/-- Section 14.3 truncation inequality on hot cubes: if `Q` is hot and `q_Q, B(Q) ≥ 0`, then
`s₁^{d - 1} ≤ 2 min(R² q_Q, s₁^{d - 1}) + 2 min(B(Q), s₁^{d - 1})`. -/
lemma hotCube_le_two_min_add_two_min {R s₁ : ℝ} {qCube BCube : Sites d L → ℝ}
    {z_Q : Sites d L} (hs₁ : 0 ≤ s₁) (hq : 0 ≤ qCube z_Q) (hB : 0 ≤ BCube z_Q)
    (hhot : isHotCube d R s₁ qCube BCube z_Q) :
    s₁ ^ (d.toNat - 1) ≤
      2 * min (R ^ 2 * qCube z_Q) (s₁ ^ (d.toNat - 1)) +
        2 * min (BCube z_Q) (s₁ ^ (d.toNat - 1)) := by
  set H := s₁ ^ (d.toNat - 1)
  have hH : 0 ≤ H := pow_nonneg hs₁ _
  have hRq : 0 ≤ R ^ 2 * qCube z_Q := mul_nonneg (sq_nonneg R) hq
  unfold isHotCube at hhot
  change H < R ^ 2 * qCube z_Q + BCube z_Q at hhot
  by_cases h1 : H ≤ R ^ 2 * qCube z_Q
  · rw [min_eq_right h1]
    have hm2 : 0 ≤ min (BCube z_Q) H := le_min hB hH
    linarith
  · push Not at h1
    by_cases h2 : H ≤ BCube z_Q
    · rw [min_eq_right h2]
      have hm1 : 0 ≤ min (R ^ 2 * qCube z_Q) H := le_min hRq hH
      linarith
    · push Not at h2
      rw [min_eq_left h1.le, min_eq_left h2.le]
      linarith

/-- Union of the hot `q`-cubes `⋃_{z_Q ∈ H_cubes} cube q z_Q`. -/
def hotRegion (q : ℕ) (H_cubes : Finset (Sites d L)) : Region d L :=
  H_cubes.biUnion (cube q)

/-- The Section 14.2 boundary removal set `S = ∂I ∩ ℋ^{(10)}`: points of `rim d I`
at lattice distance at most `10 R` from a hot cube. -/
def hotBoundary (d : Dim) {L : ℕ} [NeZero L] (R : ℝ) (q : ℕ)
    (I : Region d L) (H_cubes : Finset (Sites d L)) : Region d L :=
  rim d I ∩ thicken d (10 * R) (hotRegion q H_cubes)

lemma hotBoundary_subset_rim (R : ℝ) (q : ℕ) (I : Region d L)
    (H_cubes : Finset (Sites d L)) :
    hotBoundary d R q I H_cubes ⊆ rim d I :=
  Finset.inter_subset_left

lemma rim_subset_self (I : Region d L) : rim d I ⊆ I := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
  exact (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1

lemma hotBoundary_subset_I (R : ℝ) (q : ℕ) (I : Region d L)
    (H_cubes : Finset (Sites d L)) :
    hotBoundary d R q I H_cubes ⊆ I :=
  (hotBoundary_subset_rim R q I H_cubes).trans (rim_subset_self I)

/-- Global Section 14.1 angle `ϑ_S(x)` evaluated on all sites `x ∈ Λ` (both `I` and `Iᶜ`). -/
def globalThetaS (R : ℝ) (S : Region d L) (x : Sites d L) : ℝ :=
  cutoffProfile (scaledDist R S x)

/-- Global Section 14.1 retained amplitude `χ_S(x) = cos ϑ_S(x)` on all sites `x ∈ Λ`. -/
def globalChiS (R : ℝ) (S : Region d L) (x : Sites d L) : ℝ :=
  cutoffAmp (scaledDist R S x)

lemma globalThetaS_mem_Icc (R : ℝ) (S : Region d L) (x : Sites d L) :
    globalThetaS R S x ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
  ⟨cutoffProfile_nonneg _, cutoffProfile_le_pi_div_two _⟩

lemma globalChiS_mem_Icc (R : ℝ) (S : Region d L) (x : Sites d L) :
    globalChiS R S x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cutoffAmp_nonneg _, cutoffAmp_le_one _⟩

lemma globalChiS_eq_cos (R : ℝ) (S : Region d L) (x : Sites d L) :
    globalChiS R S x = Real.cos (globalThetaS R S x) := rfl

lemma thetaS_eq_if_globalThetaS (R : ℝ) (S I : Region d L) (x : Sites d L) :
    thetaS d R S I x = if x ∈ I then globalThetaS R S x else 0 := rfl

lemma chiS_eq_globalChiS_of_mem_I (R : ℝ) (S I : Region d L) {x : Sites d L} (hx : x ∈ I) :
    chiS d R S I x = globalChiS R S x := by
  simp [chiS, thetaS, hx, globalChiS, cutoffAmp]

lemma globalChiS_eq_zero_of_le_three {R : ℝ} {S : Region d L} {x : Sites d L}
    (hv : scaledDist R S x ≤ 3) :
    globalChiS R S x = 0 :=
  cutoffAmp_of_le_three hv

lemma globalChiS_eq_one_of_four_le {R : ℝ} {S : Region d L} {x : Sites d L}
    (hv : 4 ≤ scaledDist R S x) :
    globalChiS R S x = 1 :=
  cutoffAmp_of_four_le hv

/-- Active collar cells within distance `10 w` of a hot cube, forced into `𝔑` in Section 14.2. -/
def hotForcedCells {R w : ℝ} (K : Cells d L R w) (q : ℕ) (I : Region d L)
    (H_cubes : Finset (Sites d L)) : Finset (Sites d L) :=
  (activeCells K I).filter fun z_K =>
    (K.box z_K ∩ thicken d (10 * w * R) (hotRegion q H_cubes)).Nonempty

/-- Active collar cells within distance `20 w` of a hot cube (the modified collar zone of
Lemma 14.2). -/
def nearHotCells {R w : ℝ} (K : Cells d L R w) (q : ℕ) (I : Region d L)
    (H_cubes : Finset (Sites d L)) : Finset (Sites d L) :=
  (activeCells K I).filter fun z_K =>
    (K.box z_K ∩ thicken d (20 * w * R) (hotRegion q H_cubes)).Nonempty

/-- Active collar cells at distance strictly greater than `20 w` from all hot cubes. -/
def farHotCells {R w : ℝ} (K : Cells d L R w) (q : ℕ) (I : Region d L)
    (H_cubes : Finset (Sites d L)) : Finset (Sites d L) :=
  (activeCells K I).filter fun z_K =>
    ¬ (K.box z_K ∩ thicken d (20 * w * R) (hotRegion q H_cubes)).Nonempty

lemma disjoint_nearHotCells_farHotCells {R w : ℝ} (K : Cells d L R w) (q : ℕ)
    (I : Region d L) (H_cubes : Finset (Sites d L)) :
    Disjoint (nearHotCells K q I H_cubes) (farHotCells K q I H_cubes) :=
  Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1

lemma nearHotCells_union_farHotCells {R w : ℝ} (K : Cells d L R w) (q : ℕ)
    (I : Region d L) (H_cubes : Finset (Sites d L)) :
    nearHotCells K q I H_cubes ∪ farHotCells K q I H_cubes = activeCells K I := by
  ext z
  simp only [nearHotCells, farHotCells, Finset.mem_union, Finset.mem_filter]
  tauto

/-- Modified non-full region `𝔑^S` obtained by adding all active cells within `10 w` of a hot cube. -/
def hotNonFullRegion {R w : ℝ} (K : Cells d L R w) (q : ℕ) (I 𝔑_orig : Region d L)
    (H_cubes : Finset (Sites d L)) : Region d L :=
  𝔑_orig ∪ (hotForcedCells K q I H_cubes).biUnion K.box

/-- Modified kept-hole weight `φ^S(x) = φ_new(x) χ_S(x)` of Section 14.2. -/
def hotKeepWeight {R w : ℝ} (K : Cells d L R w) (q : ℕ) (I 𝔑_orig : Region d L)
    (H_cubes : Finset (Sites d L)) (x : Sites d L) : ℝ :=
  GluePrice.keepWeight R w I (hotNonFullRegion K q I 𝔑_orig H_cubes) x *
    globalChiS R (hotBoundary d R q I H_cubes) x

/-- Modified one-side sea weight `ψ_1^S(x)` of Section 14.2. -/
def hotSeaWeightOne {R w : ℝ} (K : Cells d L R w) (q : ℕ) (p_dir : Fin 3 → ℝ)
    (I 𝔑_orig : Region d L) (n' : Sites d L → Fin 3 → ℝ)
    (H_cubes : Finset (Sites d L)) (x : Sites d L) : ℝ :=
  GluePrice.seaWeightOne R w p_dir I (hotNonFullRegion K q I 𝔑_orig H_cubes) n' x

/-- Modified two-side sea weight `ψ^S(x) = ψ_1^S(x) ψ_2(x)` of Section 14.2 (`Φ` side unchanged). -/
def hotSeaWeightTwo {R w : ℝ} (K : Cells d L R w) (q : ℕ) (p_dir : Fin 3 → ℝ)
    (I 𝔑_orig : Region d L) (n₁ : Sites d L → Fin 3 → ℝ)
    (I' 𝔑₂ : Region d L) (n₂ : Sites d L → Fin 3 → ℝ)
    (H_cubes : Finset (Sites d L)) (x : Sites d L) : ℝ :=
  hotSeaWeightOne K q p_dir I 𝔑_orig n₁ H_cubes x *
    GluePrice.seaWeightOne R w p_dir I' 𝔑₂ n₂ x

/-- Partition cells `D ∈ P_cells` carrying the Section 13.2 antiferromagnetic state `η_D`:
`D ⊆ Iᶜ` and all sites within lattice distance `2` of `D` lie in `𝔑 ∩ {3 ≤ u ≤ 4 w - 1}`. -/
def antiferroCells (R w : ℝ) (I 𝔑 : Region d L) (P_cells : Finset (Region d L)) :
    Finset (Region d L) :=
  P_cells.filter fun D =>
    D ⊆ Iᶜ ∧
    thicken d 2 D ⊆
      𝔑 ∩ (Iᶜ.filter fun x =>
        3 ≤ GluePrice.rescaledDist R I x ∧ GluePrice.rescaledDist R I x ≤ 4 * w - 1)

end Definitions

/-! ## Section 2: Lattice-path realization on `rim d I` and cutoff vanishing near hot cubes -/

section Separation

variable {d : Dim} {L : ℕ} [NeZero L]

private lemma zmodDist_step_towards {a b : ZMod L} (hne : GluePrice.zmodDist a b ≠ 0) :
    2 ≤ L ∧
    ∃ δ : ZMod L, (δ = 1 ∨ δ = -1) ∧
      b + δ ≠ b ∧
      GluePrice.zmodDist a (b + δ) + 1 = GluePrice.zmodDist a b := by
  have hL2 : 2 ≤ L := by
    by_contra hlt
    have hL1 : L = 1 := by have := NeZero.pos L; omega
    subst hL1
    have : a = b := Subsingleton.elim a b
    subst this
    exact hne (GluePrice.zmodDist_self a)
  have hone_val : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
  have hone_ne : (1 : ZMod L) ≠ 0 := by
    intro h0
    have := congrArg ZMod.val h0
    rw [hone_val, ZMod.val_zero] at this
    omega
  let u : ZMod L := a - b
  have hu_lt : u.val < L := ZMod.val_lt u
  have hu_pos : 1 ≤ u.val := by
    by_contra h0
    have huv0 : u.val = 0 := by omega
    have hzd : GluePrice.zmodDist a b = 0 := by
      unfold GluePrice.zmodDist
      change min u.val (L - u.val) = 0
      rw [huv0]
      simp
    exact hne hzd
  refine ⟨hL2, ?_⟩
  by_cases hhalf : u.val ≤ L - u.val
  · refine ⟨1, Or.inl rfl, ?_, ?_⟩
    · intro heq
      exact hone_ne (add_left_cancel (heq.trans (add_zero b).symm))
    · have hsub : a - (b + 1) = u - 1 := by dsimp [u]; ring
      have hval : (u - 1).val = u.val - 1 := by
        rw [ZMod.val_sub (by omega : (1 : ZMod L).val ≤ u.val), hone_val]
      unfold GluePrice.zmodDist
      rw [hsub, hval]
      change min (u.val - 1) (L - (u.val - 1)) + 1 = min u.val (L - u.val)
      rw [min_eq_left (by omega), min_eq_left hhalf]
      omega
  · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
    · intro heq
      have h0 : (-1 : ZMod L) = 0 := add_left_cancel (heq.trans (add_zero b).symm)
      exact hone_ne (neg_eq_zero.mp h0)
    · have hsub : a - (b + -1) = u + 1 := by dsimp [u]; ring
      unfold GluePrice.zmodDist
      rw [hsub]
      change min (u + 1).val (L - (u + 1).val) + 1 = min u.val (L - u.val)
      rw [min_eq_right (by omega : L - u.val ≤ u.val)]
      by_cases htop : u.val + 1 = L
      · have hu1 : u + 1 = 0 := by
          calc u + 1 = (u.val : ZMod L) + 1 := by rw [ZMod.natCast_zmod_val]
            _ = ((u.val + 1 : ℕ) : ZMod L) := by push_cast; rfl
            _ = (L : ZMod L) := by rw [htop]
            _ = 0 := ZMod.natCast_self L
        rw [hu1, ZMod.val_zero]
        simp
        omega
      · have hu1_val : (u + 1).val = u.val + 1 := by
          have heq : u + 1 = ((u.val + 1 : ℕ) : ZMod L) := by
            calc u + 1 = (u.val : ZMod L) + 1 := by rw [ZMod.natCast_zmod_val]
              _ = ((u.val + 1 : ℕ) : ZMod L) := by push_cast; rfl
          rw [heq, ZMod.val_natCast_of_lt (by omega)]
        rw [hu1_val, min_eq_right (by omega)]
        omega

private lemma exists_mem_rim_le_aux (I : Region d L) (x : Sites d L) (hx : x ∉ I) :
    ∀ (n : ℕ) (z : Sites d L), z ∈ I →
      (∑ j : Fin d.toNat, GluePrice.zmodDist (x j) (z j)) = n →
      ∃ z' ∈ rim d I, torusMaxDist x z' ≤ torusMaxDist x z := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hzI hsum
    by_cases hall0 : ∀ j : Fin d.toNat, GluePrice.zmodDist (x j) (z j) = 0
    · have hmax0 : torusMaxDist x z = 0 := by
        unfold torusMaxDist
        refine le_antisymm (Finset.sup_le fun j _ => ?_) (Nat.zero_le _)
        exact (hall0 j).le
      have hxz : x = z := (GluePrice.torusMaxDist_eq_zero_iff' x z).mp hmax0
      exact (hx (hxz ▸ hzI)).elim
    · push Not at hall0
      obtain ⟨j₀, hj₀⟩ := hall0
      obtain ⟨_, δ, hδ, hne_j₀, hstep_j₀⟩ := zmodDist_step_towards hj₀
      let z₁ : Sites d L := Function.update z j₀ (z j₀ + δ)
      have hz_ne_z₁ : z ≠ z₁ := by
        intro heq
        have := congrFun heq j₀
        simp only [z₁, Function.update_self] at this
        exact hne_j₀ this.symm
      have hadj : (torusGraph d.toNat L).Adj z z₁ := by
        refine ⟨hz_ne_z₁, j₀, ?_⟩
        rcases hδ with rfl | rfl
        · left
          ext j
          by_cases hj : j = j₀
          · subst hj; simp [z₁]
          · simp [z₁, hj]
        · right
          ext j
          by_cases hj : j = j₀
          · subst hj; simp [z₁]
          · simp [z₁, hj]
      have hcoord_le : ∀ j : Fin d.toNat,
          GluePrice.zmodDist (x j) (z₁ j) ≤ GluePrice.zmodDist (x j) (z j) := by
        intro j
        by_cases hj : j = j₀
        · subst hj
          simp only [z₁, Function.update_self]
          omega
        · simp [z₁, hj]
      have hmax_le : torusMaxDist x z₁ ≤ torusMaxDist x z := by
        unfold torusMaxDist
        refine Finset.sup_le fun j _ => ?_
        exact (hcoord_le j).trans
          (Finset.le_sup (f := fun i : Fin d.toNat =>
            min (x i - z i).val (L - (x i - z i).val)) (Finset.mem_univ j))
      by_cases hz₁I : z₁ ∈ I
      · have hsum₁ : (∑ j : Fin d.toNat, GluePrice.zmodDist (x j) (z₁ j)) < n := by
          rw [← hsum]
          refine Finset.sum_lt_sum (fun j _ => hcoord_le j) ⟨j₀, Finset.mem_univ j₀, ?_⟩
          simp only [z₁, Function.update_self]
          omega
        obtain ⟨z', hz'rim, hz'le⟩ := ih _ hsum₁ z₁ hz₁I rfl
        exact ⟨z', hz'rim, hz'le.trans hmax_le⟩
      · have hz_rim : z ∈ rim d I := by
          unfold rim boundary
          exact Finset.mem_image.mpr ⟨(z, z₁),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hzI, Finset.mem_compl.mpr hz₁I⟩, hadj⟩,
            rfl⟩
        exact ⟨z, hz_rim, le_rfl⟩

/-- Every exterior site `x ∉ I` has at least as small a maximum-norm distance to `rim d I`
as to any point `z ∈ I`. -/
theorem exists_mem_rim_le (I : Region d L) {x z : Sites d L} (hx : x ∉ I) (hz : z ∈ I) :
    ∃ z' ∈ rim d I, torusMaxDist x z' ≤ torusMaxDist x z :=
  exists_mem_rim_le_aux I x hx _ z hz rfl

/-- For every nonempty region `I` and every exterior site `x ∉ I`, the distance `distSet x I`
is realized by a boundary point `z' ∈ rim d I`. -/
theorem exists_mem_rim_eq_distSet {I : Region d L} (hI : I.Nonempty)
    {x : Sites d L} (hx : x ∉ I) :
    ∃ z' ∈ rim d I, torusMaxDist x z' = GluePrice.distSet x I := by
  obtain ⟨z₀, hz₀, heq₀⟩ := GluePrice.exists_mem_distSet_eq x hI
  obtain ⟨z', hz'rim, hle⟩ := exists_mem_rim_le I hx hz₀
  have hge : GluePrice.distSet x I ≤ torusMaxDist x z' :=
    GluePrice.distSet_le_of_mem x (rim_subset_self I hz'rim)
  exact ⟨z', hz'rim, le_antisymm (heq₀ ▸ hle) hge⟩

/-- If an exterior site `x ∉ I` has `u(x) ≤ 3` and lies within `7 R` of `hotRegion`, then
`v(x) = scaledDist R S x ≤ u(x) ≤ 3` and `globalChiS R S x = 0`. -/
theorem globalChiS_eq_zero_of_near_hot {R : ℝ} (hR : 0 < R) (q : ℕ)
    {I : Region d L} (hI : I.Nonempty) (H_cubes : Finset (Sites d L))
    {x : Sites d L} (hx : x ∉ I) (hu : GluePrice.rescaledDist R I x ≤ 3)
    (hnear : x ∈ thicken d (7 * R) (hotRegion q H_cubes)) :
    scaledDist R (hotBoundary d R q I H_cubes) x ≤ GluePrice.rescaledDist R I x ∧
      globalChiS R (hotBoundary d R q I H_cubes) x = 0 := by
  let S := hotBoundary d R q I H_cubes
  obtain ⟨z', hz'rim, hdist_eq⟩ := exists_mem_rim_eq_distSet hI hx
  obtain ⟨y, hy_hot, hxy⟩ := (Finset.mem_filter.mp hnear).2
  have hxz' : (torusMaxDist x z' : ℝ) ≤ 3 * R := by
    rw [hdist_eq]
    exact (div_le_iff₀ hR).mp hu
  have hz'y : (torusMaxDist z' y : ℝ) ≤ 10 * R := by
    have htri : (torusMaxDist z' y : ℝ) ≤
        (torusMaxDist z' x : ℝ) + (torusMaxDist x y : ℝ) := by
      exact_mod_cast GluePrice.torusMaxDist_triangle z' x y
    rw [GluePrice.torusMaxDist_comm' z' x] at htri
    linarith
  have hz'S : z' ∈ S := Finset.mem_inter.mpr
    ⟨hz'rim, Finset.mem_filter.mpr ⟨Finset.mem_univ z', y, hy_hot, hz'y⟩⟩
  have hSne : S.Nonempty := ⟨z', hz'S⟩
  have hle_dist : scaledDist R S x ≤ GluePrice.rescaledDist R I x := by
    rw [scaledDist_eq_div hSne]
    unfold GluePrice.rescaledDist
    refine div_le_div_of_nonneg_right ?_ hR.le
    exact_mod_cast (siteDist_le_of_mem hz'S x).trans hdist_eq.le
  exact ⟨hle_dist, globalChiS_eq_zero_of_le_three (hle_dist.trans hu)⟩

/-- On any interface bond `e = (x, y) ∈ boundary d L I` whose exterior endpoint `y` lies within
`9 R` of `hotRegion` (`1 ≤ R`), both `globalChiS R S x = 0` and `globalChiS R S y = 0`. -/
theorem globalChiS_eq_zero_on_hot_boundary {R : ℝ} (hR : 1 ≤ R) (q : ℕ)
    (I : Region d L) (H_cubes : Finset (Sites d L))
    {e : Sites d L × Sites d L} (he : e ∈ boundary d L I)
    (hnear : e.2 ∈ thicken d (9 * R) (hotRegion q H_cubes)) :
    let S := hotBoundary d R q I H_cubes
    globalChiS R S e.1 = 0 ∧ globalChiS R S e.2 = 0 := by
  intro S
  have hR0 : 0 < R := by linarith
  have hadj : (torusGraph d.toNat L).Adj e.1 e.2 := (Finset.mem_filter.mp he).2
  have hxy1 : (torusMaxDist e.1 e.2 : ℝ) ≤ 1 := by
    exact_mod_cast GluePrice.torusMaxDist_le_one_of_adj hadj
  have hx_rim : e.1 ∈ rim d I := Finset.mem_image.mpr ⟨e, he, rfl⟩
  obtain ⟨z_hot, hz_hot, hyz⟩ := (Finset.mem_filter.mp hnear).2
  have hxz : (torusMaxDist e.1 z_hot : ℝ) ≤ 10 * R := by
    have htri : (torusMaxDist e.1 z_hot : ℝ) ≤
        (torusMaxDist e.1 e.2 : ℝ) + (torusMaxDist e.2 z_hot : ℝ) := by
      exact_mod_cast GluePrice.torusMaxDist_triangle e.1 e.2 z_hot
    linarith
  have hxS : e.1 ∈ S := Finset.mem_inter.mpr
    ⟨hx_rim, Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, z_hot, hz_hot, hxz⟩⟩
  have hSne : S.Nonempty := ⟨e.1, hxS⟩
  have hv1 : scaledDist R S e.1 ≤ 3 := by
    rw [scaledDist_eq_div hSne]
    have h0 : siteDist S e.1 ≤ 0 := by
      simpa [GluePrice.torusMaxDist_self'] using siteDist_le_of_mem hxS e.1
    have h0' : siteDist S e.1 = 0 := Nat.eq_zero_of_le_zero h0
    rw [h0', Nat.cast_zero, zero_div]
    norm_num
  have hv2 : scaledDist R S e.2 ≤ 3 := by
    rw [scaledDist_eq_div hSne]
    have h1 : (siteDist S e.2 : ℝ) ≤ (torusMaxDist e.2 e.1 : ℝ) := by
      exact_mod_cast siteDist_le_of_mem hxS e.2
    rw [GluePrice.torusMaxDist_comm' e.2 e.1] at h1
    have hdiv : (siteDist S e.2 : ℝ) / R ≤ 1 :=
      (div_le_one hR0).mpr ((h1.trans hxy1).trans hR)
    linarith
  exact ⟨globalChiS_eq_zero_of_le_three hv1, globalChiS_eq_zero_of_le_three hv2⟩

/-- **Complete vanishing of kept holes of `Ψ` near hot cubes**: for `1 ≤ R` and `1 ≤ w`,
`hotKeepWeight` vanishes identically on `Iᶜ ∩ thicken d R (hotRegion q H_cubes)` (in particular
on `Iᶜ ∩ cube q z_Q` and all exterior neighbors for every hot cube `z_Q ∈ H_cubes`). -/
theorem hotKeepWeight_eq_zero_near_hot {R w : ℝ} (hR : 1 ≤ R) (hw : 1 ≤ w)
    (K : Cells d L R w) (q : ℕ) {I : Region d L} (hI : I.Nonempty)
    (𝔑_orig : Region d L) (H_cubes : Finset (Sites d L))
    {x : Sites d L} (hx : x ∉ I) (hnear : x ∈ thicken d R (hotRegion q H_cubes)) :
    hotKeepWeight K q I 𝔑_orig H_cubes x = 0 := by
  have hR0 : 0 < R := by linarith
  have hw0 : 0 < w := by linarith
  by_cases hu2w : 2 * w ≤ GluePrice.rescaledDist R I x
  · unfold hotKeepWeight
    rw [GluePrice.keepWeight_of_two_w_le hw0 _ hu2w, zero_mul]
  · push Not at hu2w
    by_cases hu2 : GluePrice.rescaledDist R I x ≤ 2
    · have h7 : x ∈ thicken d (7 * R) (hotRegion q H_cubes) := by
        obtain ⟨y, hy, hxy⟩ := (Finset.mem_filter.mp hnear).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, y, hy, hxy.trans (by linarith)⟩
      have hchi := (globalChiS_eq_zero_of_near_hot hR0 q hI H_cubes hx
        (hu2.trans (by norm_num)) h7).2
      unfold hotKeepWeight
      rw [hchi, mul_zero]
    · push Not at hu2
      have hx_bi : x ∈ K.origins.biUnion K.box :=
        (GluePrice.cells_origins_biUnion_box K).symm ▸ Finset.mem_univ x
      obtain ⟨z_K, hz_K_orig, hx_box⟩ := Finset.mem_biUnion.mp hx_bi
      have hz_act : z_K ∈ activeCells K I := Finset.mem_filter.mpr
        ⟨hz_K_orig, x, hx_box, hx, hu2w.le.trans (by linarith)⟩
      have hx_10w : x ∈ thicken d (10 * w * R) (hotRegion q H_cubes) := by
        obtain ⟨y, hy, hxy⟩ := (Finset.mem_filter.mp hnear).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, y, hy, hxy.trans (by nlinarith)⟩
      have hz_forced : z_K ∈ hotForcedCells K q I H_cubes := Finset.mem_filter.mpr
        ⟨hz_act, ⟨x, Finset.mem_inter.mpr ⟨hx_box, hx_10w⟩⟩⟩
      have hx_𝔑 : x ∈ hotNonFullRegion K q I 𝔑_orig H_cubes :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z_K, hz_forced, hx_box⟩)
      have hkeep : GluePrice.keepWeight R w I (hotNonFullRegion K q I 𝔑_orig H_cubes) x = 0 :=
        GluePrice.keepWeight_eq_zero_of_near_𝔑 hR0 hx_𝔑
          (by simp [GluePrice.torusMaxDist_self', hR0.le]) hu2.le
      unfold hotKeepWeight
      rw [hkeep, zero_mul]

end Separation

/-! ## Section 3: Whitney-kernel separation from hot cubes -/

section WhitneySeparation

variable {d : Dim} {L : ℕ} [NeZero L]

/-- **Parenthetical Whitney-separation lemma of Section 14.2**:
if `x, y ∈ Iᶜ` are adjacent with `u(x) ≤ 4 ζ` (`0 < ζ ≤ 1 / 100`, `0 < ς ≤ 1`, `2 ≤ R`,
`2 ^ kc ∣ L`, `2 ^ kc ≤ ς ζ R`) and `χ_S(x) ≠ 0 ∨ χ_S(y) ≠ 0`, then every site `z`
in the support of `Whitney.whitneyKernel d L ς kc Iᶜ y` satisfies:
1. `z ∈ Iᶜ` and `z ∉ thicken d (5 * R) (hotRegion q H_cubes)` (in particular `z ∉ hotRegion q H_cubes`),
2. `1 ≤ Whitney.torusDist I z` and `(Whitney.torusDist I z : ℝ) ≤ 5 * ζ * R` (so `z` lies in
   `Crude.crudeLayer d I Y (5 * ζ * R)` for every region `Y` containing `z`). -/
theorem whitney_support_cold_of_chiS_ne_zero
    {R ζ ς : ℝ} (hR : 2 ≤ R) (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1 / 100)
    (hς₀ : 0 < ς) (hς₁ : ς ≤ 1)
    {kc : ℕ} (hL : 2 ^ kc ∣ L) (hac : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (q : ℕ) {I : Region d L} (hI : I.Nonempty) (H_cubes : Finset (Sites d L))
    {x y z : Sites d L} (hx : x ∈ Iᶜ) (hy : y ∈ Iᶜ)
    (hadj : (torusGraph d.toNat L).Adj x y)
    (hu : GluePrice.rescaledDist R I x ≤ 4 * ζ)
    (hchi : globalChiS R (hotBoundary d R q I H_cubes) x ≠ 0 ∨
      globalChiS R (hotBoundary d R q I H_cubes) y ≠ 0)
    (hker : Whitney.whitneyKernel d L ς kc Iᶜ y z ≠ 0) :
    z ∈ Iᶜ ∧
      z ∉ thicken d (5 * R) (hotRegion q H_cubes) ∧
      1 ≤ Whitney.torusDist I z ∧
      (Whitney.torusDist I z : ℝ) ≤ 5 * ζ * R := by
  have hR0 : 0 < R := by linarith
  have hx_notI : x ∉ I := Finset.mem_compl.mp hx
  have hy_notI : y ∉ I := Finset.mem_compl.mp hy
  have hz : z ∈ Iᶜ := by
    by_contra hz_not
    exact hker (Whitney.whitneyKernel_eq_zero_of_notMem_right y hz_not)
  have hz_notI : z ∉ I := Finset.mem_compl.mp hz
  have hIcc : (Iᶜ)ᶜ.Nonempty := by simpa only [compl_compl] using hI
  have hyz_lt : (torusMaxDist y z : ℝ) < Whitney.whitneyScale ς kc I y := by
    by_contra hge
    push Not at hge
    have hge' : Whitney.whitneyScale ς kc (Iᶜ)ᶜ y ≤ (torusMaxDist y z : ℝ) := by
      simpa only [compl_compl] using hge
    exact hker (Whitney.whitneyKernel_eq_zero_of_dist_ge hL hIcc hge')
  have hscale_max : Whitney.whitneyScale ς kc I y ≤ ((2 ^ kc : ℕ) : ℝ) :=
    Whitney.whitneyScale_le_maxScale ς kc I y
  have hyz_lt_nat : torusMaxDist y z < 2 ^ kc := by
    exact_mod_cast hyz_lt.trans_le hscale_max
  have hyz_add_one : (torusMaxDist y z : ℝ) + 1 ≤ ς * ζ * R := by
    have hnat : torusMaxDist y z + 1 ≤ 2 ^ kc := hyz_lt_nat
    have hcast : (torusMaxDist y z : ℝ) + 1 ≤ ((2 ^ kc : ℕ) : ℝ) := by
      exact_mod_cast hnat
    exact hcast.trans hac
  have hscale_le_R : Whitney.whitneyScale ς kc I y ≤ R := by
    refine hscale_max.trans (hac.trans ?_)
    have hςζ : ς * ζ ≤ 1 := by nlinarith
    nlinarith
  have hxy1 : (torusMaxDist x y : ℝ) ≤ 1 := by
    exact_mod_cast GluePrice.torusMaxDist_le_one_of_adj hadj
  have hu_y : GluePrice.rescaledDist R I y ≤ 4 * ζ + 1 / R := by
    have hdiff := GluePrice.abs_rescaledDist_sub_le hR0 I y x
    rw [GluePrice.torusMaxDist_comm' y x] at hdiff
    have h1 : (torusMaxDist x y : ℝ) / R ≤ 1 / R :=
      div_le_div_of_nonneg_right hxy1 hR0.le
    linarith [(abs_le.mp hdiff).2]
  have hu_x3 : GluePrice.rescaledDist R I x ≤ 3 := hu.trans (by linarith)
  have hu_y3 : GluePrice.rescaledDist R I y ≤ 3 := by
    have h1R : 1 / R ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hR0 (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  have hy_far : y ∉ thicken d (6 * R) (hotRegion q H_cubes) := by
    intro hy6
    obtain ⟨w_hot, hw_hot, hyw⟩ := (Finset.mem_filter.mp hy6).2
    have hy7 : y ∈ thicken d (7 * R) (hotRegion q H_cubes) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, w_hot, hw_hot, hyw.trans (by linarith)⟩
    have hx7 : x ∈ thicken d (7 * R) (hotRegion q H_cubes) := by
      have htri : (torusMaxDist x w_hot : ℝ) ≤
          (torusMaxDist x y : ℝ) + (torusMaxDist y w_hot : ℝ) := by
        exact_mod_cast GluePrice.torusMaxDist_triangle x y w_hot
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, w_hot, hw_hot, by linarith⟩
    have hx0 := (globalChiS_eq_zero_of_near_hot hR0 q hI H_cubes hx_notI hu_x3 hx7).2
    have hy0 := (globalChiS_eq_zero_of_near_hot hR0 q hI H_cubes hy_notI hu_y3 hy7).2
    rcases hchi with hcx | hcy
    · exact hcx hx0
    · exact hcy hy0
  have hz_far5 : z ∉ thicken d (5 * R) (hotRegion q H_cubes) := by
    intro hz5
    obtain ⟨w_hot, hw_hot, hzw⟩ := (Finset.mem_filter.mp hz5).2
    have htri : (torusMaxDist y w_hot : ℝ) ≤
        (torusMaxDist y z : ℝ) + (torusMaxDist z w_hot : ℝ) := by
      exact_mod_cast GluePrice.torusMaxDist_triangle y z w_hot
    have hy6 : y ∈ thicken d (6 * R) (hotRegion q H_cubes) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, w_hot, hw_hot,
        by linarith [hyz_lt, hscale_le_R]⟩
    exact hy_far hy6
  have htd_eq : ∀ w : Sites d L, Whitney.torusDist I w = GluePrice.distSet w I := fun w => by
    simp only [Whitney.torusDist, GluePrice.distSet, dite_eq_left hI]
  have hz_pos : 1 ≤ Whitney.torusDist I z := by
    rw [htd_eq z]
    exact GluePrice.distSet_pos_of_notMem hz_notI
  have hry_le : (Whitney.torusDist I y : ℝ) ≤ 4 * ζ * R + 1 := by
    rw [htd_eq y]
    have h1 : (GluePrice.distSet y I : ℝ) ≤ (4 * ζ + 1 / R) * R :=
      (div_le_iff₀ hR0).mp hu_y
    have h2 : (4 * ζ + 1 / R) * R = 4 * ζ * R + 1 := by field_simp [hR0.ne']
    linarith
  have hrz_le : (Whitney.torusDist I z : ℝ) ≤ 5 * ζ * R := by
    rw [htd_eq z]
    have hdiff := GluePrice.abs_distSet_sub_le z y I
    rw [GluePrice.torusMaxDist_comm' z y] at hdiff
    have htri_d : (GluePrice.distSet z I : ℝ) ≤
        (GluePrice.distSet y I : ℝ) + (torusMaxDist y z : ℝ) := by
      linarith [(abs_le.mp hdiff).2]
    rw [← htd_eq y] at htri_d
    have hςζR : ς * ζ * R ≤ ζ * R := by nlinarith
    linarith
  exact ⟨hz, hz_far5, hz_pos, hrz_le⟩

end WhitneySeparation

/-! ## Section 4: Far-zone (`> 15 w` / `farHotCells`) and deep-exterior (`u ≥ 4 w + 1`) invariance -/

section Invariance

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Beyond distance `15 w R` from `hotRegion` (in fact beyond `14 R`, hence for `w ≥ 1, R ≥ 1`),
`globalChiS R S x = 1`. -/
theorem globalChiS_eq_one_of_far_hot {R w : ℝ} (hR : 1 ≤ R) (hw : 1 ≤ w) (q : ℕ)
    (I : Region d L) (H_cubes : Finset (Sites d L))
    {x : Sites d L} (hfar : x ∉ thicken d (15 * w * R) (hotRegion q H_cubes)) :
    globalChiS R (hotBoundary d R q I H_cubes) x = 1 := by
  let S := hotBoundary d R q I H_cubes
  have hR0 : 0 < R := by linarith
  apply globalChiS_eq_one_of_four_le
  by_cases hSne : S.Nonempty
  · rw [scaledDist_eq_div hSne, le_div_iff₀ hR0]
    obtain ⟨z, hzS, hzeq⟩ := exists_mem_siteDist hSne x
    rw [← hzeq]
    obtain ⟨y, hy_hot, hzy⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hzS).2).2
    have hxy_gt : 15 * w * R < (torusMaxDist x y : ℝ) := by
      by_contra hle
      push Not at hle
      exact hfar (Finset.mem_filter.mpr ⟨Finset.mem_univ x, y, hy_hot, hle⟩)
    have htri : (torusMaxDist x y : ℝ) ≤
        (torusMaxDist x z : ℝ) + (torusMaxDist z y : ℝ) := by
      exact_mod_cast GluePrice.torusMaxDist_triangle x z y
    nlinarith
  · dsimp only [S] at hSne
    simp [scaledDist, hSne]

/-- Beyond distance `15 w R` from `hotRegion` (`w ≥ 1, R ≥ 1`), `gWeight` for `hotNonFullRegion`
is identical to `gWeight` for `𝔑_orig`. -/
theorem gWeight_hotNonFull_eq_of_far_hot {R w : ℝ} (hR : 1 ≤ R) (hw : 1 ≤ w)
    (K : Cells d L R w) (q : ℕ) (I 𝔑_orig : Region d L) (H_cubes : Finset (Sites d L))
    {x : Sites d L} (hfar : x ∉ thicken d (15 * w * R) (hotRegion q H_cubes)) :
    GluePrice.gWeight R (hotNonFullRegion K q I 𝔑_orig H_cubes) x =
      GluePrice.gWeight R 𝔑_orig x := by
  have hR0 : 0 < R := by linarith
  let F := (hotForcedCells K q I H_cubes).biUnion K.box
  have hF_far : ∀ y ∈ F, 2 * R ≤ (torusMaxDist x y : ℝ) := by
    intro y hyF
    obtain ⟨z_K, hz_forced, hy_box⟩ := Finset.mem_biUnion.mp hyF
    obtain ⟨_, ⟨u, hu_inter⟩⟩ := Finset.mem_filter.mp hz_forced
    obtain ⟨hu_box, hu_10w⟩ := Finset.mem_inter.mp hu_inter
    obtain ⟨w_hot, hw_hot, huw⟩ := (Finset.mem_filter.mp hu_10w).2
    have hyu : (torusMaxDist y u : ℝ) ≤ w * R / 4 := by
      have h1 : (torusMaxDist y u : ℝ) ≤ (K.k : ℝ) := by
        exact_mod_cast GluePrice.torusMaxDist_le_of_mem_cube hy_box hu_box
      exact h1.trans K.size.2
    have hx_gt : 15 * w * R < (torusMaxDist x w_hot : ℝ) := by
      by_contra hle
      push Not at hle
      exact hfar (Finset.mem_filter.mpr ⟨Finset.mem_univ x, w_hot, hw_hot, hle⟩)
    have htri1 : (torusMaxDist x w_hot : ℝ) ≤
        (torusMaxDist x y : ℝ) + (torusMaxDist y w_hot : ℝ) := by
      exact_mod_cast GluePrice.torusMaxDist_triangle x y w_hot
    have htri2 : (torusMaxDist y w_hot : ℝ) ≤
        (torusMaxDist y u : ℝ) + (torusMaxDist u w_hot : ℝ) := by
      exact_mod_cast GluePrice.torusMaxDist_triangle y u w_hot
    nlinarith
  by_cases horig_far : ∀ y ∈ 𝔑_orig, 2 * R ≤ (torusMaxDist x y : ℝ)
  · have hhot_far : ∀ y ∈ hotNonFullRegion K q I 𝔑_orig H_cubes,
        2 * R ≤ (torusMaxDist x y : ℝ) := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · exact horig_far y hy1
      · exact hF_far y hy2
    rw [GluePrice.gWeight_eq_one_of_far hR0 hhot_far,
      GluePrice.gWeight_eq_one_of_far hR0 horig_far]
  · push Not at horig_far
    obtain ⟨y₀, hy₀, hy₀_lt⟩ := horig_far
    have hne1 : 𝔑_orig.Nonempty := ⟨y₀, hy₀⟩
    have hne2 : (hotNonFullRegion K q I 𝔑_orig H_cubes).Nonempty :=
      ⟨y₀, Finset.mem_union_left _ hy₀⟩
    have hinf_eq :
        (hotNonFullRegion K q I 𝔑_orig H_cubes).inf' hne2 (fun y => torusMaxDist x y) =
          𝔑_orig.inf' hne1 (fun y => torusMaxDist x y) := by
      apply le_antisymm
      · refine Finset.le_inf' hne1 _ fun y hy => ?_
        exact Finset.inf'_le _ (Finset.mem_union_left _ hy)
      · refine Finset.le_inf' hne2 _ fun y hy => ?_
        rcases Finset.mem_union.mp hy with hy1 | hy2
        · exact Finset.inf'_le _ hy1
        · have h1 : (torusMaxDist x y₀ : ℝ) < (torusMaxDist x y : ℝ) :=
            hy₀_lt.trans_le (hF_far y hy2)
          have h2 : torusMaxDist x y₀ ≤ torusMaxDist x y := le_of_lt (by exact_mod_cast h1)
          exact (Finset.inf'_le _ hy₀).trans h2
    simp only [GluePrice.gWeight, dite_eq_left hne2, dite_eq_left hne1, hinf_eq]

/-- Beyond distance `15 w R` from `hotRegion`, `hotKeepWeight`, `hotSeaWeightOne`, and
`hotSeaWeightTwo` coincide identically with the unmodified Section 13 weights. -/
theorem hotWeights_eq_of_far_hot {R w : ℝ} (hR : 1 ≤ R) (hw : 1 ≤ w)
    (K : Cells d L R w) (q : ℕ) (p_dir : Fin 3 → ℝ)
    (I 𝔑_orig : Region d L) (n₁ : Sites d L → Fin 3 → ℝ)
    (I' 𝔑₂ : Region d L) (n₂ : Sites d L → Fin 3 → ℝ)
    (H_cubes : Finset (Sites d L))
    {x : Sites d L} (hfar : x ∉ thicken d (15 * w * R) (hotRegion q H_cubes)) :
    hotKeepWeight K q I 𝔑_orig H_cubes x = GluePrice.keepWeight R w I 𝔑_orig x ∧
    hotSeaWeightOne K q p_dir I 𝔑_orig n₁ H_cubes x =
      GluePrice.seaWeightOne R w p_dir I 𝔑_orig n₁ x ∧
    hotSeaWeightTwo K q p_dir I 𝔑_orig n₁ I' 𝔑₂ n₂ H_cubes x =
      GluePrice.seaWeightTwo R w p_dir I 𝔑_orig n₁ I' 𝔑₂ n₂ x := by
  have hchi := globalChiS_eq_one_of_far_hot hR hw q I H_cubes hfar
  have hg := gWeight_hotNonFull_eq_of_far_hot hR hw K q I 𝔑_orig H_cubes hfar
  have hkeep : hotKeepWeight K q I 𝔑_orig H_cubes x = GluePrice.keepWeight R w I 𝔑_orig x := by
    unfold hotKeepWeight GluePrice.keepWeight
    rw [hchi, mul_one, hg]
  have hsea1 : hotSeaWeightOne K q p_dir I 𝔑_orig n₁ H_cubes x =
      GluePrice.seaWeightOne R w p_dir I 𝔑_orig n₁ x := by
    unfold hotSeaWeightOne GluePrice.seaWeightOne
    rw [hg]
  refine ⟨hkeep, hsea1, ?_⟩
  unfold hotSeaWeightTwo GluePrice.seaWeightTwo
  rw [hsea1]

/-- Every site `x ∈ thicken d (2 * R) (K.box z_K)` of a cell `z_K ∈ farHotCells K q I H_cubes`
(`w ≥ 1, R ≥ 1`) lies outside `thicken d (15 * w * R) (hotRegion q H_cubes)`. -/
lemma notMem_thicken_15w_of_farHotCell {R w : ℝ} (hR : 1 ≤ R) (hw : 1 ≤ w)
    (K : Cells d L R w) (q : ℕ) (I : Region d L) (H_cubes : Finset (Sites d L))
    {z_K : Sites d L} (hz_K : z_K ∈ farHotCells K q I H_cubes)
    {x : Sites d L} (hx : x ∈ thicken d (2 * R) (K.box z_K)) :
    x ∉ thicken d (15 * w * R) (hotRegion q H_cubes) := by
  intro hx15
  obtain ⟨_, hnot20⟩ := Finset.mem_filter.mp hz_K
  obtain ⟨u, hu_box, hxu⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨w_hot, hw_hot, hxw⟩ := (Finset.mem_filter.mp hx15).2
  have huw : (torusMaxDist u w_hot : ℝ) ≤ 20 * w * R := by
    have htri : (torusMaxDist u w_hot : ℝ) ≤
        (torusMaxDist u x : ℝ) + (torusMaxDist x w_hot : ℝ) := by
      exact_mod_cast GluePrice.torusMaxDist_triangle u x w_hot
    rw [GluePrice.torusMaxDist_comm' u x] at htri
    nlinarith
  exact hnot20 ⟨u, Finset.mem_inter.mpr
    ⟨hu_box, Finset.mem_filter.mpr ⟨Finset.mem_univ u, w_hot, hw_hot, huw⟩⟩⟩

/-- Deep-exterior (`u(x) ≥ 4 w + 1`) invariance: on `{u ≥ 4 w + 1}`, `hotKeepWeight = 0` and
`hotSeaWeightOne = 1 = seaWeightOne` everywhere on `Λ` (even near hot cubes). -/
theorem hotWeights_deep_exterior {R w : ℝ} (hw : 0 < w)
    (K : Cells d L R w) (q : ℕ) (p_dir : Fin 3 → ℝ)
    (I 𝔑_orig : Region d L) (n₁ : Sites d L → Fin 3 → ℝ)
    (I' 𝔑₂ : Region d L) (n₂ : Sites d L → Fin 3 → ℝ)
    (H_cubes : Finset (Sites d L))
    {x : Sites d L} (hu : 4 * w + 1 ≤ GluePrice.rescaledDist R I x) :
    hotKeepWeight K q I 𝔑_orig H_cubes x = 0 ∧
    GluePrice.keepWeight R w I 𝔑_orig x = 0 ∧
    hotSeaWeightOne K q p_dir I 𝔑_orig n₁ H_cubes x = 1 ∧
    GluePrice.seaWeightOne R w p_dir I 𝔑_orig n₁ x = 1 ∧
    hotSeaWeightTwo K q p_dir I 𝔑_orig n₁ I' 𝔑₂ n₂ H_cubes x =
      GluePrice.seaWeightTwo R w p_dir I 𝔑_orig n₁ I' 𝔑₂ n₂ x := by
  have hu2 : 2 * w ≤ GluePrice.rescaledDist R I x := by linarith
  have hk1 := GluePrice.keepWeight_of_two_w_le hw (hotNonFullRegion K q I 𝔑_orig H_cubes) hu2
  have hk2 := GluePrice.keepWeight_of_two_w_le hw 𝔑_orig hu2
  have hs1 := GluePrice.seaWeightOne_of_four_w_add_one_le p_dir
    (hotNonFullRegion K q I 𝔑_orig H_cubes) n₁ hu
  have hs2 := GluePrice.seaWeightOne_of_four_w_add_one_le p_dir 𝔑_orig n₁ hu
  refine ⟨?_, hk2, hs1, hs2, ?_⟩
  · unfold hotKeepWeight; rw [hk1, zero_mul]
  · unfold hotSeaWeightTwo GluePrice.seaWeightTwo hotSeaWeightOne
    rw [hs1, hs2]

/-- Monotonicity of `antiferroCells` under `𝔑_orig ⊆ hotNonFullRegion`, and exact local agreement
on any partition cell `D` meeting `K.box z_K` for `z_K ∈ farHotCells K q I H_cubes`
when `diam(D) ≤ 2 w R`. -/
theorem antiferroCells_mono_and_far_eq {R w : ℝ} (hR : 1 ≤ R) (hw : 1 ≤ w)
    (K : Cells d L R w) (q : ℕ) (I 𝔑_orig : Region d L)
    (H_cubes : Finset (Sites d L)) (P_cells : Finset (Region d L)) :
    antiferroCells R w I 𝔑_orig P_cells ⊆
      antiferroCells R w I (hotNonFullRegion K q I 𝔑_orig H_cubes) P_cells ∧
    (∀ z_K ∈ farHotCells K q I H_cubes, ∀ D ∈ P_cells,
      (D ∩ K.box z_K).Nonempty →
      (∀ u ∈ D, ∀ v ∈ D, (torusMaxDist u v : ℝ) ≤ 2 * w * R) →
      (D ∈ antiferroCells R w I (hotNonFullRegion K q I 𝔑_orig H_cubes) P_cells ↔
        D ∈ antiferroCells R w I 𝔑_orig P_cells)) := by
  have hsub : antiferroCells R w I 𝔑_orig P_cells ⊆
      antiferroCells R w I (hotNonFullRegion K q I 𝔑_orig H_cubes) P_cells := by
    intro D hD
    obtain ⟨hDP, hDI, hth⟩ := Finset.mem_filter.mp hD
    refine Finset.mem_filter.mpr ⟨hDP, hDI, hth.trans fun x hx => ?_⟩
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
  refine ⟨hsub, fun z_K hz_K D hDP hmeet hdiam => ⟨fun hhot => ?_, fun horig => hsub horig⟩⟩
  obtain ⟨_, hDI, hth⟩ := Finset.mem_filter.mp hhot
  refine Finset.mem_filter.mpr ⟨hDP, hDI, fun y hy2 => ?_⟩
  have hy_mem := hth hy2
  obtain ⟨hy_𝔑, hy_shell⟩ := Finset.mem_inter.mp hy_mem
  refine Finset.mem_inter.mpr ⟨?_, hy_shell⟩
  rcases Finset.mem_union.mp hy_𝔑 with hy_orig | hy_forced
  · exact hy_orig
  · exfalso
    obtain ⟨u₀, hu₀⟩ := hmeet
    obtain ⟨hu₀D, hu₀K⟩ := Finset.mem_inter.mp hu₀
    obtain ⟨v₀, hv₀D, hyv₀⟩ := (Finset.mem_filter.mp hy2).2
    obtain ⟨z_F, hz_F, hyF⟩ := Finset.mem_biUnion.mp hy_forced
    obtain ⟨_, ⟨p₀, hp₀⟩⟩ := Finset.mem_filter.mp hz_F
    obtain ⟨hp₀F, hp₀_10w⟩ := Finset.mem_inter.mp hp₀
    obtain ⟨w_hot, hw_hot, hp₀w⟩ := (Finset.mem_filter.mp hp₀_10w).2
    have huv : (torusMaxDist u₀ v₀ : ℝ) ≤ 2 * w * R := hdiam u₀ hu₀D v₀ hv₀D
    have hyp₀ : (torusMaxDist y p₀ : ℝ) ≤ w * R / 4 := by
      have h1 : (torusMaxDist y p₀ : ℝ) ≤ (K.k : ℝ) := by
        exact_mod_cast GluePrice.torusMaxDist_le_of_mem_cube hyF hp₀F
      exact h1.trans K.size.2
    have htri1 : (torusMaxDist u₀ w_hot : ℝ) ≤
        (torusMaxDist u₀ v₀ : ℝ) + (torusMaxDist v₀ w_hot : ℝ) := by
      exact_mod_cast GluePrice.torusMaxDist_triangle u₀ v₀ w_hot
    have htri2 : (torusMaxDist v₀ w_hot : ℝ) ≤
        (torusMaxDist v₀ y : ℝ) + (torusMaxDist y w_hot : ℝ) := by
      exact_mod_cast GluePrice.torusMaxDist_triangle v₀ y w_hot
    have htri3 : (torusMaxDist y w_hot : ℝ) ≤
        (torusMaxDist y p₀ : ℝ) + (torusMaxDist p₀ w_hot : ℝ) := by
      exact_mod_cast GluePrice.torusMaxDist_triangle y p₀ w_hot
    rw [GluePrice.torusMaxDist_comm' v₀ y] at htri2
    have hu₀_20w : (torusMaxDist u₀ w_hot : ℝ) ≤ 20 * w * R := by nlinarith
    exact (Finset.mem_filter.mp hz_K).2 ⟨u₀, Finset.mem_inter.mpr
      ⟨hu₀K, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, w_hot, hw_hot, hu₀_20w⟩⟩⟩

end Invariance

/-! ## Section 5: Plane-slab volume bounds, unit-cube overlap count, `20 w` cell count, and cell face shells -/

section OverlapCounting

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Cardinality of a torus cube `cube m c` when `m ≤ L`. -/
lemma card_cube_eq {m : ℕ} (hm : m ≤ L) (c : Sites d L) :
    (cube m c).card = m ^ d.toNat := by
  let box := Fintype.piFinset fun _ : Fin d.toNat => Finset.range m
  have hcard_box : box.card = m ^ d.toNat := by
    simp [box, Fintype.card_piFinset]
  rw [← hcard_box]
  refine Finset.card_bij (fun (x : Sites d L) _ (j : Fin d.toNat) => (x j - c j).val)
    (fun x hx => ?_) (fun x₁ _ x₂ _ h => ?_) (fun u hu => ?_)
  · exact Fintype.mem_piFinset.mpr fun j =>
      Finset.mem_range.mpr ((Finset.mem_filter.mp hx).2 j)
  · ext j
    have hj := congrFun h j
    have hcast : ((x₁ j - c j).val : ZMod L) = ((x₂ j - c j).val : ZMod L) := by
      rw [hj]
    simp only [ZMod.natCast_zmod_val] at hcast
    exact sub_left_injective hcast
  · refine ⟨fun j => c j + (u j : ZMod L), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      have huj : u j < m := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hu) j)
      simpa [add_sub_cancel_left, ZMod.val_natCast_of_lt (huj.trans_le hm)] using huj
    · ext j
      have huj : u j < m := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hu) j)
      simp [add_sub_cancel_left, ZMod.val_natCast_of_lt (huj.trans_le hm)]

/-- Explicit dimension-only constant `26 * d * 9^d` bounding `vol d R (thicken d (4 * R) S)`
per hot cube under the plane-count bound `A`. -/
def hotSlabVolConst (d : Dim) : ℝ :=
  26 * (d.toNat : ℝ) * (9 : ℝ) ^ d.toNat

/-- Explicit dimension-only constant `2^d * hotSlabVolConst d` bounding
`(unitCubesMeeting d L R S).card` per hot cube under the plane-count bound `A`. -/
def hotUnitCubesConst (d : Dim) : ℝ :=
  (2 : ℝ) ^ d.toNat * hotSlabVolConst d

/-- Explicit dimension-only constant `3^d * activeCellsConst d` bounding
`(nearHotCells K q I H_cubes).card` per hot cube times `A * (s₁ / w)^{d - 1}`. -/
def nearHotCellsConst (d : Dim) : ℝ :=
  (3 : ℝ) ^ d.toNat * GluePrice.activeCellsConst d

lemma hotSlabVolConst_pos (d : Dim) : 0 < hotSlabVolConst d := by
  have hd : 0 < (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toNat]
  unfold hotSlabVolConst; positivity

lemma hotUnitCubesConst_pos (d : Dim) : 0 < hotUnitCubesConst d := by
  have := hotSlabVolConst_pos d
  unfold hotUnitCubesConst; positivity

lemma nearHotCellsConst_pos (d : Dim) : 0 < nearHotCellsConst d := by
  have := GluePrice.activeCellsConst_pos d
  unfold nearHotCellsConst; positivity

/-- **Rescaled volume bound on the `4 R`-neighborhood of `hotBoundary`**:
for `1 ≤ R`, `14 R ≤ q`, `q ≤ L`, and `2 q < L`, if every `q`-cube meets at most `A` planes of `I`
in each coordinate, then
`vol d R (thicken d (4 * R) (hotBoundary d R q I H_cubes)) ≤ hotSlabVolConst d * A * (q / R)^{d - 1} * #H_cubes`. -/
theorem vol_thicken_hotBoundary_le {q : ℕ} (hq : 1 ≤ q) (hqL : q ≤ L) (h2q : 2 * q < L)
    {R A : ℝ} (hR : 1 ≤ R) (h14Rq : 14 * R ≤ (q : ℝ))
    {I : Region d L}
    (hplanes : ∀ z : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q z) j).card : ℝ) ≤ A)
    (H_cubes : Finset (Sites d L)) :
    vol d R (thicken d (4 * R) (hotBoundary d R q I H_cubes)) ≤
      hotSlabVolConst d * A * ((q : ℝ) / R) ^ (d.toNat - 1) * (H_cubes.card : ℝ) := by
  have hR0 : 0 < R := by linarith
  have hj₀ : Fin d.toNat := ⟨0, by cases d <;> decide⟩
  have hA_nn : 0 ≤ A := (Nat.cast_nonneg _).trans (hplanes 0 hj₀)
  let S := hotBoundary d R q I H_cubes
  let localCover (z_hot : Sites d L) : Region d L :=
    (Finset.univ : Finset (Fin d.toNat → Fin 3)).biUnion fun s =>
      let z' := GluePrice.shift3 z_hot q s
      ((cube q z').filter fun x =>
        x ∉ I ∧ 0 ≤ GluePrice.rescaledDist R I x ∧ GluePrice.rescaledDist R I x ≤ 4) ∪
      ((cube q z').filter fun x =>
        x ∉ Iᶜ ∧ 0 ≤ GluePrice.rescaledDist R Iᶜ x ∧ GluePrice.rescaledDist R Iᶜ x ≤ 5)
  have hcover : thicken d (4 * R) S ⊆ H_cubes.biUnion localCover := by
    intro x hx
    obtain ⟨z, hzS, hxz⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hz_rim, hz_10⟩ := Finset.mem_inter.mp hzS
    obtain ⟨w, hw_hot, hzw⟩ := (Finset.mem_filter.mp hz_10).2
    obtain ⟨z_hot, hz_hot, hw_cube⟩ := Finset.mem_biUnion.mp hw_hot
    have hxw : (torusMaxDist x w : ℝ) ≤ 14 * R := by
      have htri : (torusMaxDist x w : ℝ) ≤
          (torusMaxDist x z : ℝ) + (torusMaxDist z w : ℝ) := by
        exact_mod_cast GluePrice.torusMaxDist_triangle x z w
      linarith
    have hx_th : x ∈ thicken d (14 * R) (cube q z_hot) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, w, hw_cube, hxw⟩
    obtain ⟨s, _, hxs⟩ := Finset.mem_biUnion.mp
      (GluePrice.thicken_cube_subset_three_shifts hqL le_rfl h14Rq z_hot hx_th)
    refine Finset.mem_biUnion.mpr ⟨z_hot, hz_hot, Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, ?_⟩⟩
    obtain ⟨e, he_bdry, rfl⟩ := Finset.mem_image.mp hz_rim
    obtain ⟨he_prod, he_adj⟩ := Finset.mem_filter.mp he_bdry
    obtain ⟨he1I, he2Ic⟩ := Finset.mem_product.mp he_prod
    by_cases hxI : x ∈ I
    · apply Finset.mem_union_right
      have hx_notIc : x ∉ Iᶜ := by simp [hxI]
      have he12 : (torusMaxDist e.1 e.2 : ℝ) ≤ 1 := by
        exact_mod_cast GluePrice.torusMaxDist_le_one_of_adj he_adj
      have hxe2 : (torusMaxDist x e.2 : ℝ) ≤ 5 * R := by
        have htri : (torusMaxDist x e.2 : ℝ) ≤
            (torusMaxDist x e.1 : ℝ) + (torusMaxDist e.1 e.2 : ℝ) := by
          exact_mod_cast GluePrice.torusMaxDist_triangle x e.1 e.2
        linarith
      have hdist_Ic : (GluePrice.distSet x Iᶜ : ℝ) ≤ 5 * R := by
        have h1 : GluePrice.distSet x Iᶜ ≤ torusMaxDist x e.2 :=
          GluePrice.distSet_le_of_mem x he2Ic
        exact (show (GluePrice.distSet x Iᶜ : ℝ) ≤ (torusMaxDist x e.2 : ℝ) by
          exact_mod_cast h1).trans hxe2
      exact Finset.mem_filter.mpr ⟨hxs, hx_notIc,
        GluePrice.rescaledDist_nonneg hR0 Iᶜ x, (div_le_iff₀ hR0).mpr hdist_Ic⟩
    · apply Finset.mem_union_left
      have hdist_I : (GluePrice.distSet x I : ℝ) ≤ 4 * R := by
        have h1 : GluePrice.distSet x I ≤ torusMaxDist x e.1 :=
          GluePrice.distSet_le_of_mem x he1I
        exact (show (GluePrice.distSet x I : ℝ) ≤ (torusMaxDist x e.1 : ℝ) by
          exact_mod_cast h1).trans hxz
      exact Finset.mem_filter.mpr ⟨hxs, hxI,
        GluePrice.rescaledDist_nonneg hR0 I x, (div_le_iff₀ hR0).mpr hdist_I⟩
  have hplanes_compl : ∀ z : Sites d L, ∀ j : Fin d.toNat,
      ((planes d Iᶜ (cube q z) j).card : ℝ) ≤ A := fun z j => by
    rw [GluePrice.planes_compl]; exact hplanes z j
  have hvol_mono : vol d R (thicken d (4 * R) S) ≤
      ∑ z_hot ∈ H_cubes, vol d R (localCover z_hot) := by
    unfold vol
    have hc : ((thicken d (4 * R) S).card : ℝ) ≤
        ∑ z_hot ∈ H_cubes, ((localCover z_hot).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hc (pow_nonneg hR0.le _)
  have hlocal_le : ∀ z_hot ∈ H_cubes,
      vol d R (localCover z_hot) ≤
        hotSlabVolConst d * A * ((q : ℝ) / R) ^ (d.toNat - 1) := by
    intro z_hot _
    have hbi : vol d R (localCover z_hot) ≤
        ∑ s : Fin d.toNat → Fin 3,
          (vol d R ((cube q (GluePrice.shift3 z_hot q s)).filter fun x =>
              x ∉ I ∧ 0 ≤ GluePrice.rescaledDist R I x ∧ GluePrice.rescaledDist R I x ≤ 4) +
            vol d R ((cube q (GluePrice.shift3 z_hot q s)).filter fun x =>
              x ∉ Iᶜ ∧ 0 ≤ GluePrice.rescaledDist R Iᶜ x ∧ GluePrice.rescaledDist R Iᶜ x ≤ 5)) := by
      unfold vol
      have hc1 : (localCover z_hot).card ≤
          ∑ s : Fin d.toNat → Fin 3,
            (((cube q (GluePrice.shift3 z_hot q s)).filter fun x =>
                x ∉ I ∧ 0 ≤ GluePrice.rescaledDist R I x ∧ GluePrice.rescaledDist R I x ≤ 4).card +
              ((cube q (GluePrice.shift3 z_hot q s)).filter fun x =>
                x ∉ Iᶜ ∧ 0 ≤ GluePrice.rescaledDist R Iᶜ x ∧ GluePrice.rescaledDist R Iᶜ x ≤ 5).card) :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ => Finset.card_union_le _ _)
      have hc1R := Nat.cast_le (α := ℝ) |>.mpr hc1
      push_cast at hc1R
      refine (div_le_div_of_nonneg_right hc1R (pow_nonneg hR0.le _)).trans (le_of_eq ?_)
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => add_div _ _ _
    have h2R : 2 / R ≤ 2 := (div_le_iff₀ hR0).mpr (by linarith)
    have hshift_le : ∀ s : Fin d.toNat → Fin 3,
        vol d R ((cube q (GluePrice.shift3 z_hot q s)).filter fun x =>
            x ∉ I ∧ 0 ≤ GluePrice.rescaledDist R I x ∧ GluePrice.rescaledDist R I x ≤ 4) +
          vol d R ((cube q (GluePrice.shift3 z_hot q s)).filter fun x =>
            x ∉ Iᶜ ∧ 0 ≤ GluePrice.rescaledDist R Iᶜ x ∧ GluePrice.rescaledDist R Iᶜ x ≤ 5) ≤
        26 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A * ((q : ℝ) / R) ^ (d.toNat - 1) := by
      intro s
      have hv1 := GluePrice.vol_rescaledShell_cube_le hqL h2q hq le_rfl hR0 le_rfl
        (by norm_num : (0 : ℝ) ≤ 4) (by linarith) hplanes (GluePrice.shift3 z_hot q s)
      have hv2 := GluePrice.vol_rescaledShell_cube_le hqL h2q hq le_rfl hR0 le_rfl
        (by norm_num : (0 : ℝ) ≤ 5) (by linarith) hplanes_compl (GluePrice.shift3 z_hot q s)
      have hfac : (4 - 0 + 2 / R) + (5 - 0 + 2 / R) ≤ 13 := by linarith
      calc _ ≤ 2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A *
              ((4 - 0 + 2 / R) + (5 - 0 + 2 / R)) * ((q : ℝ) / R) ^ (d.toNat - 1) := by
            linarith
        _ ≤ 2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A * 13 * ((q : ℝ) / R) ^ (d.toNat - 1) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfac (by positivity)) (by positivity)
        _ = 26 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A * ((q : ℝ) / R) ^ (d.toNat - 1) := by
            ring
    refine hbi.trans ((Finset.sum_le_sum fun s _ => hshift_le s).trans (le_of_eq ?_))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, hotSlabVolConst]
    rw [show (9 : ℝ) ^ d.toNat = (3 : ℝ) ^ d.toNat * (3 : ℝ) ^ d.toNat by
      rw [← mul_pow]; norm_num]
    ring
  refine hvol_mono.trans ((Finset.sum_le_sum hlocal_le).trans (le_of_eq ?_))
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Section 14.2 bound on `vol d R (lostSites d R S I)` near hot cubes**:
the scaled lost volume `{x ∈ I : v(x) < 4}` is at most
`hotSlabVolConst d * A * s₁^{d - 1} * #H_cubes` (`C A s₁² #ℋ` in 3D). -/
theorem lostSites_hotBoundary_vol_le {q : ℕ} (hq : 1 ≤ q) (hqL : q ≤ L) (h2q : 2 * q < L)
    {R A : ℝ} (hR : 1 ≤ R) (h14Rq : 14 * R ≤ (q : ℝ))
    {I : Region d L}
    (hplanes : ∀ z : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q z) j).card : ℝ) ≤ A)
    (H_cubes : Finset (Sites d L)) :
    let S := hotBoundary d R q I H_cubes
    vol d R (lostSites d R S I) ≤
      hotSlabVolConst d * A * ((q : ℝ) / R) ^ (d.toNat - 1) * (H_cubes.card : ℝ) := by
  intro S
  have hR0 : 0 < R := by linarith
  have hsub : lostSites d R S I ⊆ thicken d (4 * R) S := by
    intro x hx
    obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hx
    have hSne : S.Nonempty := by
      by_contra hempty
      simp [scaledDist, hempty] at hlt
    rw [scaledDist_eq_div hSne, div_lt_iff₀ hR0] at hlt
    obtain ⟨z, hzS, hzeq⟩ := exists_mem_siteDist hSne x
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, z, hzS, (hzeq ▸ hlt).le⟩
  have hvol_le : vol d R (lostSites d R S I) ≤ vol d R (thicken d (4 * R) S) := by
    unfold vol
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
      (pow_nonneg hR0.le _)
  exact hvol_le.trans (vol_thicken_hotBoundary_le hq hqL h2q hR h14Rq hplanes H_cubes)

/-- Bounded multiplicity (`≤ 2^d`) of `unitGridOrigins d L R` cubes at any torus site when
`2 * unitSide R ≤ L`. -/
lemma card_unitGridOrigins_containing_le {R : ℝ} (hL : 2 * unitSide R ≤ L)
    (x : Sites d L) :
    ((unitGridOrigins d L R).filter fun a => x ∈ cube (unitSide R) a).card ≤ 2 ^ d.toNat := by
  let q₀ := unitSide R
  have hq₀ : 0 < q₀ := unitSide_pos R
  have hLpos : 0 < L := NeZero.pos L
  let choices (j : Fin d.toNat) : Finset (ZMod L) :=
    ({(((x j).val / q₀) * q₀ : ℕ), (((L - 1) / q₀) * q₀ : ℕ)} : Finset ℕ).image
      (fun m : ℕ => (m : ZMod L))
  have hsub : ((unitGridOrigins d L R).filter fun a => x ∈ cube q₀ a) ⊆
      Fintype.piFinset choices := by
    intro a ha
    obtain ⟨ha_orig, hx_cube⟩ := Finset.mem_filter.mp ha
    refine Fintype.mem_piFinset.mpr fun j => ?_
    have ha_j := (Fintype.mem_piFinset.mp ha_orig) j
    rcases Finset.mem_image.mp ha_j with ⟨k, hk_range, ha_eq⟩
    have hk_le : k ≤ (L - 1) / q₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_range)
    have hkq_lt_L : k * q₀ < L := by
      have h1 : k * q₀ ≤ ((L - 1) / q₀) * q₀ := Nat.mul_le_mul_right q₀ hk_le
      have h2 : ((L - 1) / q₀) * q₀ ≤ L - 1 := Nat.div_mul_le_self _ _
      omega
    have hlt_q₀ : (x j - a j).val < q₀ := (Finset.mem_filter.mp hx_cube).2 j
    have haj_val : (a j).val = k * q₀ := by
      rw [← ha_eq, ZMod.val_natCast_of_lt hkq_lt_L]
    by_cases hle_x : k * q₀ ≤ (x j).val
    · have hsub_val : (x j - a j).val = (x j).val - k * q₀ := by
        rw [ZMod.val_sub (haj_val ▸ hle_x), haj_val]
      have hk_eq : k = (x j).val / q₀ := by
        have hrem : (x j).val - k * q₀ < q₀ := hsub_val ▸ hlt_q₀
        have hsucc : (k + 1) * q₀ = k * q₀ + q₀ := Nat.succ_mul k q₀
        symm
        apply Nat.div_eq_of_lt_le hle_x
        omega
      refine Finset.mem_image.mpr ⟨((x j).val / q₀) * q₀, by simp, ?_⟩
      rw [← hk_eq, ha_eq]
    · push Not at hle_x
      -- Wrap-around: `(x j - a j).val = L + (x j).val - k * q₀ < q₀`, so `L - q₀ < k * q₀`,
      -- forcing `k = (L - 1) / q₀`.
      have hwrap_val : (x j - a j).val = L - (k * q₀ - (x j).val) := by
        have hneg : x j - a j = -(a j - x j) := by abel
        have hpos_diff : (a j - x j).val = k * q₀ - (x j).val := by
          rw [ZMod.val_sub (haj_val ▸ hle_x.le), haj_val]
        have hne0 : a j - x j ≠ 0 := by
          intro h0
          have := congrArg ZMod.val h0
          rw [hpos_diff, ZMod.val_zero] at this
          omega
        rw [hneg, ZMod.neg_val, ite_eq_right hne0, hpos_diff]
      have hkq_gt : L - q₀ < k * q₀ := by omega
      have hk_top : k = (L - 1) / q₀ := by
        apply le_antisymm hk_le
        by_contra hlt_top
        have hk1 : k + 1 ≤ (L - 1) / q₀ := by omega
        have h1 : (k + 1) * q₀ ≤ ((L - 1) / q₀) * q₀ := Nat.mul_le_mul_right q₀ hk1
        have h2 : ((L - 1) / q₀) * q₀ ≤ L - 1 := Nat.div_mul_le_self _ _
        have h3 : (k + 1) * q₀ = k * q₀ + q₀ := Nat.succ_mul k q₀
        omega
      refine Finset.mem_image.mpr ⟨((L - 1) / q₀) * q₀, by simp, ?_⟩
      rw [← hk_top, ha_eq]
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  have hcard2 : ∀ j : Fin d.toNat, (choices j).card ≤ 2 := fun j =>
    Finset.card_image_le.trans (Finset.card_insert_le _ _)
  have hprod_le : ∀ S : Finset (Fin d.toNat),
      (∏ j ∈ S, (choices j).card) ≤ 2 ^ S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [ha, not_false_eq_true, Finset.prod_insert, Finset.card_insert_of_notMem,
        pow_succ']
      exact Nat.mul_le_mul (hcard2 a) ih
  simpa using hprod_le Finset.univ

/-- **Section 14.2 bound on `#(unitCubesMeeting d L R S)` near hot cubes**:
for `1 ≤ R`, `14 R ≤ q`, `q ≤ L`, and `2 q < L`, the number of unit cubes meeting `hotBoundary`
is at most `hotUnitCubesConst d * A * s₁^{d - 1} * #H_cubes` (`C A s₁² #ℋ` in 3D). -/
theorem unitCubesMeeting_hotBoundary_card_le
    {q : ℕ} (hq : 1 ≤ q) (hqL : q ≤ L) (h2q : 2 * q < L)
    {R A : ℝ} (hR : 1 ≤ R) (h14Rq : 14 * R ≤ (q : ℝ))
    {I : Region d L}
    (hplanes : ∀ z : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q z) j).card : ℝ) ≤ A)
    (H_cubes : Finset (Sites d L)) :
    let S := hotBoundary d R q I H_cubes
    ((unitCubesMeeting d L R S).card : ℝ) ≤
      hotUnitCubesConst d * A * ((q : ℝ) / R) ^ (d.toNat - 1) * (H_cubes.card : ℝ) := by
  intro S
  let q₀ := unitSide R
  have hR0 : 0 < R := by linarith
  have hq₀_le_2R : (q₀ : ℝ) ≤ 2 * R := unitSide_le_two_mul hR
  have h2q₀_L : 2 * q₀ ≤ L := by
    have h1 : (2 : ℝ) * (q₀ : ℝ) ≤ (q : ℝ) := by linarith
    have h2 : 2 * q₀ ≤ q := by exact_mod_cast h1
    exact h2.trans hqL
  have hq₀L : q₀ ≤ L := by omega
  let U := unitCubesMeeting d L R S
  let T := thicken d (4 * R) S
  have hcube_sub : ∀ a ∈ U, cube q₀ a ⊆ T := by
    intro a ha x hx
    obtain ⟨_, ⟨z, hz_inter⟩⟩ := Finset.mem_filter.mp ha
    obtain ⟨hz_cube, hzS⟩ := Finset.mem_inter.mp hz_inter
    have hxz : (torusMaxDist x z : ℝ) ≤ 4 * R := by
      have h1 : (torusMaxDist x z : ℝ) ≤ (q₀ : ℝ) := by
        exact_mod_cast GluePrice.torusMaxDist_le_of_mem_cube hx hz_cube
      linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, z, hzS, hxz⟩
  -- Double counting `(a, x)` with `a ∈ U` and `x ∈ cube q₀ a`:
  have hdouble : U.card * q₀ ^ d.toNat ≤ 2 ^ d.toNat * T.card := by
    have hsum1 : ∑ a ∈ U, (cube q₀ a).card = U.card * q₀ ^ d.toNat := by
      have hcard_eq : ∀ a ∈ U, (cube q₀ a).card = q₀ ^ d.toNat := fun a _ =>
        card_cube_eq hq₀L a
      rw [Finset.sum_congr rfl hcard_eq, Finset.sum_const, smul_eq_mul]
    have hsum2 : ∑ a ∈ U, (cube q₀ a).card =
        ∑ x ∈ T, (U.filter fun a => x ∈ cube q₀ a).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha => ?_
      symm
      exact Finset.sum_ite_mem T (cube q₀ a) (fun _ => 1) |>.trans
        (by rw [Finset.inter_eq_right.mpr (hcube_sub a ha)])
    have hmult : ∀ x ∈ T, (U.filter fun a => x ∈ cube q₀ a).card ≤ 2 ^ d.toNat := by
      intro x _
      have hsub_f : (U.filter fun a => x ∈ cube q₀ a) ⊆
          ((unitGridOrigins d L R).filter fun a => x ∈ cube q₀ a) :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      exact (Finset.card_le_card hsub_f).trans (card_unitGridOrigins_containing_le h2q₀_L x)
    rw [← hsum1, hsum2]
    refine (Finset.sum_le_sum hmult).trans ?_
    simp [mul_comm]
  have hRd_le : R ^ d.toNat ≤ (q₀ : ℝ) ^ d.toNat :=
    pow_le_pow_left₀ hR0.le (le_unitSide R) d.toNat
  have hcard_vol : (U.card : ℝ) ≤ (2 : ℝ) ^ d.toNat * vol d R T := by
    unfold vol
    rw [mul_div_assoc', le_div_iff₀ (pow_pos hR0 d.toNat)]
    calc (U.card : ℝ) * R ^ d.toNat
        ≤ (U.card : ℝ) * (q₀ : ℝ) ^ d.toNat :=
          mul_le_mul_of_nonneg_left hRd_le (Nat.cast_nonneg _)
      _ ≤ (2 : ℝ) ^ d.toNat * (T.card : ℝ) := by exact_mod_cast hdouble
  refine hcard_vol.trans ?_
  have hvol := vol_thicken_hotBoundary_le hq hqL h2q hR h14Rq hplanes H_cubes
  unfold hotUnitCubesConst
  calc (2 : ℝ) ^ d.toNat * vol d R T
      ≤ (2 : ℝ) ^ d.toNat *
          (hotSlabVolConst d * A * ((q : ℝ) / R) ^ (d.toNat - 1) * (H_cubes.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hvol (by positivity)
    _ = ((2 : ℝ) ^ d.toNat * hotSlabVolConst d) * A *
          ((q : ℝ) / R) ^ (d.toNat - 1) * (H_cubes.card : ℝ) := by ring

/-- **Section 14.2 count of active collar cells within distance `20 w` of hot cubes**:
when `21 w R ≤ q` (`s₁ ≥ 21 w`), `q ≤ L`, `2 q < L`, `2 ≤ R`, and `1 ≤ w`, the number of
active cells `z_K ∈ nearHotCells K q I H_cubes` is at most
`nearHotCellsConst d * A * ((q / R) / w)^{d - 1} * #H_cubes` (`C A s₁² w⁻² #ℋ` in 3D). -/
theorem card_nearHotCells_le {q : ℕ} (hq : 1 ≤ q) (hqL : q ≤ L) (h2q : 2 * q < L)
    {R w A : ℝ} (hR : 2 ≤ R) (hw : 1 ≤ w) (h21wq : 21 * w * R ≤ (q : ℝ))
    (K : Cells d L R w)
    {I : Region d L}
    (hplanes : ∀ z : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q z) j).card : ℝ) ≤ A)
    (H_cubes : Finset (Sites d L)) :
    ((nearHotCells K q I H_cubes).card : ℝ) ≤
      nearHotCellsConst d * A * (((q : ℝ) / R) / w) ^ (d.toNat - 1) * (H_cubes.card : ℝ) := by
  have h6wq : 6 * w * R ≤ (q : ℝ) := by nlinarith
  have hsub : nearHotCells K q I H_cubes ⊆
      H_cubes.biUnion (fun z_hot =>
        (Finset.univ : Finset (Fin d.toNat → Fin 3)).biUnion fun s =>
          cubeActiveCells K q I (GluePrice.shift3 z_hot q s)) := by
    intro z_K hz_K
    obtain ⟨hz_act, ⟨u, hu_inter⟩⟩ := Finset.mem_filter.mp hz_K
    obtain ⟨hz_orig, ⟨x₀, hx₀_box, hx₀_notI, hx₀_u⟩⟩ := Finset.mem_filter.mp hz_act
    obtain ⟨hu_box, hu_20w⟩ := Finset.mem_inter.mp hu_inter
    obtain ⟨w_hot, hw_hot, huw⟩ := (Finset.mem_filter.mp hu_20w).2
    obtain ⟨z_hot, hz_hot, hw_cube⟩ := Finset.mem_biUnion.mp hw_hot
    have hx₀u : (torusMaxDist x₀ u : ℝ) ≤ w * R / 4 := by
      have h1 : (torusMaxDist x₀ u : ℝ) ≤ (K.k : ℝ) := by
        exact_mod_cast GluePrice.torusMaxDist_le_of_mem_cube hx₀_box hu_box
      exact h1.trans K.size.2
    have hx₀w : (torusMaxDist x₀ w_hot : ℝ) ≤ 21 * w * R := by
      have htri : (torusMaxDist x₀ w_hot : ℝ) ≤
          (torusMaxDist x₀ u : ℝ) + (torusMaxDist u w_hot : ℝ) := by
        exact_mod_cast GluePrice.torusMaxDist_triangle x₀ u w_hot
      nlinarith
    have hx₀_th : x₀ ∈ thicken d (21 * w * R) (cube q z_hot) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, w_hot, hw_cube, hx₀w⟩
    obtain ⟨s, _, hx₀_shift⟩ := Finset.mem_biUnion.mp
      (GluePrice.thicken_cube_subset_three_shifts hqL le_rfl h21wq z_hot hx₀_th)
    refine Finset.mem_biUnion.mpr ⟨z_hot, hz_hot, Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, ?_⟩⟩
    exact Finset.mem_filter.mpr
      ⟨hz_orig, x₀, Finset.mem_inter.mpr ⟨hx₀_box, hx₀_shift⟩, hx₀_notI, hx₀_u⟩
  have hcard_nat : (nearHotCells K q I H_cubes).card ≤
      ∑ z_hot ∈ H_cubes, ∑ s : Fin d.toNat → Fin 3,
        (cubeActiveCells K q I (GluePrice.shift3 z_hot q s)).card :=
    (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
  calc ((nearHotCells K q I H_cubes).card : ℝ)
      ≤ ∑ z_hot ∈ H_cubes, ∑ s : Fin d.toNat → Fin 3,
          ((cubeActiveCells K q I (GluePrice.shift3 z_hot q s)).card : ℝ) := by
        exact_mod_cast hcard_nat
    _ ≤ ∑ _z_hot ∈ H_cubes, ∑ _s : Fin d.toNat → Fin 3,
          GluePrice.activeCellsConst d * A * (((q : ℝ) / R) / w) ^ (d.toNat - 1) :=
        Finset.sum_le_sum fun z_hot _ => Finset.sum_le_sum fun s _ =>
          GluePrice.card_activeCells_cube_le hq hqL h2q hR hw h6wq K hplanes _
    _ = nearHotCellsConst d * A * (((q : ℝ) / R) / w) ^ (d.toNat - 1) * (H_cubes.card : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, nearHotCellsConst]
        ring

/-- Face boundary shell `{x ∈ K.box z_K : x ∉ away d (r₀ * R) (K.box z_K)ᶜ}` of thickness `r₀`
inside a cell `K.box z_K`. -/
def cellFaceShell {R w : ℝ} (K : Cells d L R w) (r₀ : ℝ) (z_K : Sites d L) : Region d L :=
  (K.box z_K).filter fun x => x ∉ away d (r₀ * R) (K.box z_K)ᶜ

/-- **Absolute-constant `O(w^{d - 1})` rescaled volume bound on the face shell of any cell `K`**:
for `0 < R`, `0 ≤ w`, `0 ≤ r₀`, and `2 * K.k ≤ L`,
`vol d R (cellFaceShell K r₀ z_K) ≤ 2 * d * (r₀ + 1 / R) * (w / 4)^{d - 1}`. -/
theorem vol_cell_faceShell_le {R w r₀ : ℝ} (hR : 0 < R) (_hw : 0 ≤ w) (hr₀ : 0 ≤ r₀)
    (K : Cells d L R w) (hkL : 2 * K.k ≤ L) (z_K : Sites d L) :
    vol d R (cellFaceShell K r₀ z_K) ≤
      2 * (d.toNat : ℝ) * (r₀ + 1 / R) * (w / 4) ^ (d.toNat - 1) := by
  let m := K.k
  have hm1 : 1 ≤ m := K.pos
  have hmL : m ≤ L := by omega
  let t : ℕ := ⌊r₀ * R⌋₊
  have hd1 : 1 ≤ d.toNat := by cases d <;> decide
  have hcard_le : (cellFaceShell K r₀ z_K).card ≤ 2 * d.toNat * (t + 1) * m ^ (d.toNat - 1) := by
    by_cases hsmall : m ≤ 2 * (t + 1)
    · have hsub : cellFaceShell K r₀ z_K ⊆ cube m z_K := Finset.filter_subset _ _
      calc (cellFaceShell K r₀ z_K).card
          ≤ (cube m z_K).card := Finset.card_le_card hsub
        _ = m ^ d.toNat := card_cube_eq hmL z_K
        _ = m * m ^ (d.toNat - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ']
        _ ≤ (2 * (t + 1)) * m ^ (d.toNat - 1) := Nat.mul_le_mul_right _ hsmall
        _ ≤ (2 * d.toNat * (t + 1)) * m ^ (d.toNat - 1) := by
            refine Nat.mul_le_mul_right _ ?_
            have : 2 * (t + 1) = 2 * 1 * (t + 1) := by ring
            rw [this]
            exact Nat.mul_le_mul_right (t + 1) (Nat.mul_le_mul_left 2 hd1)
    · push Not at hsmall
      let coordVals (j : Fin d.toNat) : Finset (ZMod L) :=
        ((Finset.range (t + 1)) ∪ (Finset.Ico (m - (t + 1)) m)).image
          fun a : ℕ => z_K j + (a : ZMod L)
      have hcover : cellFaceShell K r₀ z_K ⊆
          (Finset.univ : Finset (Fin d.toNat)).biUnion fun j =>
            (coordVals j).biUnion fun p₀ => (cube m z_K).filter fun x => x j = p₀ := by
        intro x hx
        obtain ⟨hx_cube, hx_not_away⟩ := Finset.mem_filter.mp hx
        have hex : ∃ y ∈ (K.box z_K)ᶜ, (torusMaxDist x y : ℝ) < r₀ * R := by
          by_contra hall
          push Not at hall
          exact hx_not_away (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hall⟩)
        obtain ⟨y, hy_compl, hxy_lt⟩ := hex
        have hxy_t : torusMaxDist x y ≤ t := Nat.le_floor hxy_lt.le
        have hy_not_cube : y ∉ cube m z_K := Finset.mem_compl.mp hy_compl
        have hex_j : ∃ j : Fin d.toNat, m ≤ (y j - z_K j).val := by
          by_contra hall_lt
          push Not at hall_lt
          exact hy_not_cube (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hall_lt⟩)
        obtain ⟨j, hj_ge⟩ := hex_j
        let a : ℕ := (x j - z_K j).val
        let b : ℕ := (y j - z_K j).val
        have ha_lt_m : a < m := (Finset.mem_filter.mp hx_cube).2 j
        have hb_lt_L : b < L := ZMod.val_lt (y j - z_K j)
        have hzd_le : GluePrice.zmodDist (x j) (y j) ≤ t :=
          (Finset.le_sup (f := fun i : Fin d.toNat =>
            min (x i - y i).val (L - (x i - y i).val)) (Finset.mem_univ j)).trans hxy_t
        rw [GluePrice.zmodDist_comm] at hzd_le
        have hyx_eq : y j - x j = ((b - a : ℕ) : ZMod L) := by
          have h1 : (a : ZMod L) = x j - z_K j := ZMod.natCast_zmod_val _
          have h2 : (b : ZMod L) = y j - z_K j := ZMod.natCast_zmod_val _
          rw [Nat.cast_sub (ha_lt_m.le.trans hj_ge), h1, h2]
          abel
        have hyx_val : (y j - x j).val = b - a := by
          rw [hyx_eq, ZMod.val_natCast_of_lt (by omega)]
        have hmin_t : min (b - a) (L - (b - a)) ≤ t := by
          unfold GluePrice.zmodDist at hzd_le
          rwa [hyx_val] at hzd_le
        have ha_mem : a ∈ Finset.range (t + 1) ∪ Finset.Ico (m - (t + 1)) m := by
          by_cases hba : b - a ≤ t
          · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, ha_lt_m⟩)
          · have hLba : L - (b - a) ≤ t := by omega
            exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
        have hxj : x j = z_K j + (a : ZMod L) := by
          dsimp [a]; rw [ZMod.natCast_zmod_val]; abel
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨x j,
          Finset.mem_image.mpr ⟨a, ha_mem, hxj.symm⟩,
          Finset.mem_filter.mpr ⟨hx_cube, rfl⟩⟩
      refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
      have hcoord_card : ∀ j : Fin d.toNat, (coordVals j).card ≤ 2 * (t + 1) := by
        intro j
        refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
        rw [Finset.card_range, Nat.card_Ico]
        omega
      have hj_le : ∀ j ∈ (Finset.univ : Finset (Fin d.toNat)),
          ((coordVals j).biUnion fun p₀ => (cube m z_K).filter fun x => x j = p₀).card ≤
            (2 * (t + 1)) * m ^ (d.toNat - 1) := by
        intro j _
        refine Finset.card_biUnion_le.trans ?_
        calc ∑ p₀ ∈ coordVals j, ((cube m z_K).filter fun x => x j = p₀).card
            ≤ ∑ _p₀ ∈ coordVals j, m ^ (d.toNat - 1) :=
              Finset.sum_le_sum fun p₀ _ => GluePrice.card_cube_slice_le hm1 hmL z_K j p₀
          _ = (coordVals j).card * m ^ (d.toNat - 1) := by simp
          _ ≤ (2 * (t + 1)) * m ^ (d.toNat - 1) := Nat.mul_le_mul_right _ (hcoord_card j)
      refine (Finset.sum_le_sum hj_le).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact le_of_eq (by ring)
  unfold vol
  have hRd : R ^ d.toNat = R * R ^ (d.toNat - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ, mul_comm]
  have htR : ((t + 1 : ℕ) : ℝ) ≤ (r₀ + 1 / R) * R := by
    have h1 : (t : ℝ) ≤ r₀ * R := Nat.floor_le (mul_nonneg hr₀ hR.le)
    have h2 : (r₀ + 1 / R) * R = r₀ * R + 1 := by field_simp [hR.ne']
    push_cast
    linarith
  have hmR : ((m : ℝ) / R) ^ (d.toNat - 1) ≤ (w / 4) ^ (d.toNat - 1) := by
    have h1 : (m : ℝ) / R ≤ w / 4 := by
      rw [div_le_iff₀ hR]
      have := K.size.2
      linarith
    exact pow_le_pow_left₀ (by positivity) h1 _
  have hcardR : ((cellFaceShell K r₀ z_K).card : ℝ) ≤
      2 * (d.toNat : ℝ) * ((t + 1 : ℕ) : ℝ) * (m : ℝ) ^ (d.toNat - 1) := by
    exact_mod_cast hcard_le
  calc ((cellFaceShell K r₀ z_K).card : ℝ) / R ^ d.toNat
      ≤ (2 * (d.toNat : ℝ) * ((t + 1 : ℕ) : ℝ) * (m : ℝ) ^ (d.toNat - 1)) / R ^ d.toNat :=
        div_le_div_of_nonneg_right hcardR (pow_nonneg hR.le _)
    _ ≤ (2 * (d.toNat : ℝ) * ((r₀ + 1 / R) * R) * (m : ℝ) ^ (d.toNat - 1)) / R ^ d.toNat :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left htR (by positivity)) (by positivity))
          (pow_nonneg hR.le _)
    _ = 2 * (d.toNat : ℝ) * (r₀ + 1 / R) * ((m : ℝ) / R) ^ (d.toNat - 1) := by
        rw [hRd, div_pow]
        have hR_ne := hR.ne'
        have hRd1_ne : R ^ (d.toNat - 1) ≠ 0 := pow_ne_zero _ hR_ne
        field_simp [hR_ne, hRd1_ne]
    _ ≤ 2 * (d.toNat : ℝ) * (r₀ + 1 / R) * (w / 4) ^ (d.toNat - 1) :=
        mul_le_mul_of_nonneg_left hmR (by positivity)

end OverlapCounting

end HotCubes
end WeakExchange
