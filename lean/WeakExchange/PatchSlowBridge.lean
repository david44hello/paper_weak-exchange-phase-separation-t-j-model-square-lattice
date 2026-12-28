-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TruncatedSmooth
public import WeakExchange.JointSlow
public import WeakExchange.JointSpinScale
public import WeakExchange.HotCubesPrice
import Mathlib

/-! # One-body Whitney matrix bridge and slow variation on full cells

Connects the Section 15.1 one-body collar operators (`scalarLift`, `smoothedBloch`,
`blochContraction`, `retainedFactor`, and `collarTexDir`) to the Whitney operator
`whitneyMatrix` / `whitneyS` and the full-cell estimates, bridges the full-region
spin assumptions (`Pair.full`, `Pair.eFull`, `Pair.efull`, and hot-modified non-full
regions `hotNonFullRegion`), proves `JointState.SlowOn` on full cells as the one-body
analogue of `JointSlow`, and instantiates `TruncatedPair.patchCollar` and
`TruncatedPair.smooth_pair_spec` without any unproved `SlowOn` hypothesis.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.PatchSlow

open HubbardCoexistence HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped BigOperators Matrix ComplexConjugate ComplexOrder Classical

variable {d : Dim} {L : ℕ} [NeZero L]

/-! ## Section 1: One-body Whitney matrix, smoothed Bloch field, and `collarTexDir` bridges -/

lemma truncEuclidNorm3_eq (v : Fin 3 → ℝ) :
    TruncatedPair.euclidNorm3 v = WeakExchange.euclidNorm3 v := rfl

lemma vecNorm_eq_euclidNorm3 (v : Fin 3 → ℝ) :
    GluePrice.vecNorm v = WeakExchange.euclidNorm3 v := rfl

/-- The spin-diagonal kernel lift `TruncatedPair.scalarLift` of `Whitney.whitneyKernel`
agrees identically with the one-body Whitney matrix `whitneyMatrix`. -/
theorem scalarLift_whitneyKernel_eq_whitneyMatrix (ς : ℝ) (kc : ℕ) (E : Region d L) :
    TruncatedPair.scalarLift E (Whitney.whitneyKernel d L ς kc E) =
      whitneyMatrix d L ς kc E := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [TruncatedPair.scalarLift, whitneyMatrix, Matrix.of_apply]
  by_cases hx : x ∈ E
  · by_cases hy : y ∈ E
    · by_cases hij : i = j <;> simp [hx, hy, hij]
    · have h0 : Whitney.whitneyKernel d L ς kc E x y = 0 := by
        rw [Whitney.whitneyKernel_comm]
        exact Whitney.whitneyKernel_eq_zero_of_notMem_left hy x
      simp [hy, h0]
  · have h0 : Whitney.whitneyKernel d L ς kc E x y = 0 :=
      Whitney.whitneyKernel_eq_zero_of_notMem_left hx y
    simp [hx, h0]

/-- `TruncatedPair.smoothedBloch` with `Whitney.whitneyKernel` equals `Whitney.whitneyS`
applied to `blochVec ∘ χ`. -/
theorem smoothedBloch_whitneyKernel_eq_whitneyS (ς : ℝ) (kc : ℕ) (E : Region d L)
    (χ : Sites d L → Spinor) (x : Sites d L) :
    TruncatedPair.smoothedBloch E (Whitney.whitneyKernel d L ς kc E) χ x =
      Whitney.whitneyS d L ς kc E (fun y => blochVec (χ y)) x := by
  funext a
  simp only [TruncatedPair.smoothedBloch, Whitney.whitneyS_eq_sum_kernel,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- `TruncatedPair.smoothedCol` with `Whitney.whitneyKernel` equals `Whitney.whitneyS`
applied to column `k` of `p.F`. -/
theorem smoothedCol_whitneyKernel_eq_whitneyS (ς : ℝ) (kc : ℕ) (E : Region d L)
    (p : Pair d L) (k : Orb d L) (x : Sites d L) :
    TruncatedPair.smoothedCol E (Whitney.whitneyKernel d L ς kc E) p k x =
      fun i => Whitney.whitneyS d L ς kc E (fun y => p.F (y, i) k) x := by
  funext i
  simp only [TruncatedPair.smoothedCol, Whitney.whitneyS_eq_sum_kernel, Complex.real_smul]

/-- For any radial cutoff `ϑ`, `TruncatedPair.blochContraction ϑ` agrees identically with
`WeakExchange.textureMatrix ϑ`. -/
theorem blochContraction_eq_textureMatrix {ϑ : ℝ → ℝ} {Lϑ : ℝ}
    (hϑ : TruncatedPair.IsRadialCutoff ϑ Lϑ) (v : Fin 3 → ℝ) :
    TruncatedPair.blochContraction ϑ v = textureMatrix ϑ v := by
  unfold TruncatedPair.blochContraction textureMatrix
  rw [truncEuclidNorm3_eq]
  by_cases hv : euclidNorm3 v ≤ 1 / 2
  · rw [ite_eq_left hv, hϑ.zero_of_le_half _ hv, Complex.ofReal_zero, zero_smul]
  · rw [ite_eq_right hv]
    have heq : (euclidNorm3 v)⁻¹ • v = unitVec3 v := by
      funext j
      simp [unitVec3, div_eq_inv_mul]
    rw [heq]

/-- On `Iᶜ`, `TruncatedPair.retainedFactor` with `Whitney.whitneyKernel` agrees identically
with the modulated `smoothedFactor` of Lemma 12.3. -/
theorem retainedFactor_exterior_eq_smoothedFactor {ϑ : ℝ → ℝ} {Lϑ : ℝ}
    (hϑ : TruncatedPair.IsRadialCutoff ϑ Lϑ) (ς : ℝ) (kc : ℕ)
    (I : Region d L) (χ_S φ : Sites d L → ℝ) (p : Pair d L)
    {x : Sites d L} (hx : x ∈ Iᶜ) (i : Fin 2) (k : Orb d L) :
    let S := Whitney.whitneyKernel d L ς kc Iᶜ
    let N := Whitney.whitneyS d L ς kc Iᶜ (fun y => blochVec (p.χ y))
    let G := smoothedFactor d ς kc Iᶜ (fun z => textureMatrix ϑ (N z)) p.F
    TruncatedPair.retainedFactor ϑ I S χ_S φ p (x, i) k =
      (scalarSiteDiag d L (fun z => χ_S z * φ z) * G) (x, i) k := by
  intro S N G
  rw [TruncatedPair.retainedFactor_apply_of_mem_exterior ϑ I S χ_S φ p hx i k,
    smoothedBloch_whitneyKernel_eq_whitneyS,
    blochContraction_eq_textureMatrix hϑ,
    smoothedCol_whitneyKernel_eq_whitneyS]
  rw [HotCubes.scalarSiteDiag_mul_apply]
  dsimp only [G, smoothedFactor]
  rw [spinBlockDiag_mul_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcol : (whitneyMatrix d L ς kc Iᶜ * p.F) (x, j) k =
      (whitneyMatrix d L ς kc Iᶜ *ᵥ fun q => p.F q k) (x, j) := rfl
  rw [hcol, whitneyMatrix_mulVec_apply]

/-- Wherever the smoothed Bloch vector has norm `> 1 / 2`, `collarTexDir` is `unitVec3`. -/
lemma collarTexDir_eq_unitVec3 (I : Region d L) (S : Sites d L → Sites d L → ℝ)
    (p : Pair d L) (u : Spinor) {x : Sites d L}
    (h : 1 / 2 < euclidNorm3 (TruncatedPair.smoothedBloch Iᶜ S p.χ x)) :
    TruncatedPair.collarTexDir I S p u x =
      unitVec3 (TruncatedPair.smoothedBloch Iᶜ S p.χ x) := by
  unfold TruncatedPair.collarTexDir
  have h' : 1 / 2 < TruncatedPair.euclidNorm3 (TruncatedPair.smoothedBloch Iᶜ S p.χ x) := h
  rw [ite_eq_left h']
  funext j
  simp [unitVec3, truncEuclidNorm3_eq, div_eq_inv_mul]

/-! ## Section 2: Bridging full-region and `E`-localized spin-direction assumptions -/

/-- Exterior spin-oscillation part of the `E`-full condition on `B ∩ E`. -/
def SpinFullOn (R η : ℝ) (E B : Region d L) (p : Pair d L) : Prop :=
  ∃ v : Fin 3 → ℝ, euclidNorm3 v = 1 ∧
    (∑ y ∈ B ∩ E, ∑ j : Fin 3, (blochVec (p.χ y) j - v j) ^ 2) / R ^ d.toNat ≤ η

lemma spinFullOn_of_eFull {R η : ℝ} {E B : Region d L} {p : Pair d L}
    (h : p.eFull R η E B) : SpinFullOn R η E B p := by
  obtain ⟨χ, hχ, hspin, _⟩ := h
  exact ⟨blochVec χ, euclidNorm3_blochVec_unit hχ, hspin⟩

lemma eFull_iff_efull (R η : ℝ) (E B : Region d L) (p : Pair d L) :
    p.eFull R η E B ↔ p.efull R η B E := Iff.rfl

lemma spinFullOn_of_efull {R η : ℝ} {E B : Region d L} {p : Pair d L}
    (h : p.efull R η B E) : SpinFullOn R η E B p :=
  spinFullOn_of_eFull h

/-- Direct bridge from full-region `Pair.full R η B` (Section 7 / 15.1) to exterior
`SpinFullOn R η E B p` for any `E : Region d L` (requiring only `0 ≤ R`). -/
theorem spinFullOn_of_full {R η : ℝ} (hR : 0 ≤ R) (E : Region d L)
    {B : Region d L} {p : Pair d L} (h : p.full R η B) :
    SpinFullOn R η E B p := by
  obtain ⟨_, χ, hχ, hspin, _⟩ := h
  refine ⟨blochVec χ, euclidNorm3_blochVec_unit hχ, ?_⟩
  refine le_trans ?_ hspin
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hR _)
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
    fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Bridge from full-region `Pair.full R η B` to `Pair.eFull R η E B` for any `E`. -/
theorem eFull_of_full {R η : ℝ} (hR : 0 ≤ R) (E : Region d L)
    {B : Region d L} {p : Pair d L} (h : p.full R η B) :
    p.eFull R η E B :=
  h.efull hR E

/-- Active collar cells failing `SpinFullOn R η Iᶜ (K.large z) p`. -/
def spinNonfullCells {R w : ℝ} (K : Cells d L R w) (η : ℝ) (I : Region d L)
    (p : Pair d L) : Finset (Sites d L) :=
  (HotCubes.activeCells K I).filter fun z => ¬ SpinFullOn R η Iᶜ (K.large z) p

/-- Minimal non-full region `𝔑_spin` excluding all active cells that fail `SpinFullOn`. -/
def spinNonfullRegion {R w : ℝ} (K : Cells d L R w) (η : ℝ) (I : Region d L)
    (p : Pair d L) : Region d L :=
  (spinNonfullCells K η I p).biUnion K.box

/-- Section 15.1 active collar cells failing the full-cell predicate `p.full R η (K.large z)`. -/
def fullNonfullCells {R w : ℝ} (K : Cells d L R w) (η : ℝ) (I : Region d L)
    (p : Pair d L) : Finset (Sites d L) :=
  (HotCubes.activeCells K I).filter fun z => ¬ p.full R η (K.large z)

/-- Section 15.1 non-full region `𝔑` built from full-region `p.full R η (K.large z)`. -/
def fullNonfullRegion {R w : ℝ} (K : Cells d L R w) (η : ℝ) (I : Region d L)
    (p : Pair d L) : Region d L :=
  (fullNonfullCells K η I p).biUnion K.box

lemma activeCells_eq_activeBoxes {R w : ℝ} (K : Cells d L R w) (I : Region d L) :
    HotCubes.activeCells K I = JointState.activeBoxes K I := rfl

lemma spinNonfullRegion_subset_origNonFullRegion {R w : ℝ} (K : Cells d L R w)
    (η : ℝ) (I : Region d L) (p : Pair d L) :
    spinNonfullRegion K η I p ⊆ HotCubes.origNonFullRegion K η I p := by
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨z, hz, hxz⟩
  rcases Finset.mem_filter.mp hz with ⟨hz_act, hnot⟩
  exact Finset.mem_biUnion.mpr ⟨z,
    Finset.mem_filter.mpr ⟨hz_act, fun he => hnot (spinFullOn_of_eFull he)⟩, hxz⟩

lemma origNonFullRegion_subset_fullNonfullRegion {R w : ℝ} (hR : 0 ≤ R)
    (K : Cells d L R w) (η : ℝ) (I : Region d L) (p : Pair d L) :
    HotCubes.origNonFullRegion K η I p ⊆ fullNonfullRegion K η I p := by
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨z, hz, hxz⟩
  rcases Finset.mem_filter.mp hz with ⟨hz_act, hnot⟩
  exact Finset.mem_biUnion.mpr ⟨z,
    Finset.mem_filter.mpr ⟨hz_act, fun hf => hnot (eFull_of_full hR Iᶜ hf)⟩, hxz⟩

lemma spinNonfullRegion_subset_fullNonfullRegion {R w : ℝ} (hR : 0 ≤ R)
    (K : Cells d L R w) (η : ℝ) (I : Region d L) (p : Pair d L) :
    spinNonfullRegion K η I p ⊆ fullNonfullRegion K η I p :=
  (spinNonfullRegion_subset_origNonFullRegion K η I p).trans
    (origNonFullRegion_subset_fullNonfullRegion hR K η I p)

lemma spinNonfullRegion_subset_hotNonFullRegion {R w : ℝ} (K : Cells d L R w)
    (q : ℕ) (η : ℝ) (I N₀ : Region d L) (p : Pair d L)
    (H_cubes : Finset (Sites d L)) (hN₀ : spinNonfullRegion K η I p ⊆ N₀) :
    spinNonfullRegion K η I p ⊆ HotCubes.hotNonFullRegion K q I N₀ H_cubes :=
  hN₀.trans Finset.subset_union_left

/-- Every exterior collar site `x ∉ N` with `u(x) ≤ 5 w` lies in an active box `K.box z`
satisfying `SpinFullOn R η Iᶜ (K.large z) p` whenever `spinNonfullRegion K η I p ⊆ N`. -/
lemma exists_spinFullOn_of_notMem {R w η : ℝ} (K : Cells d L R w)
    {I N : Region d L} {p : Pair d L} (hN : spinNonfullRegion K η I p ⊆ N)
    {x : Sites d L} (hxN : x ∉ N) (hxI : x ∉ I)
    (hu : GluePrice.rescaledDist R I x ≤ 5 * w) :
    ∃ z ∈ HotCubes.activeCells K I, x ∈ K.box z ∧ SpinFullOn R η Iᶜ (K.large z) p := by
  have hx_univ : x ∈ K.origins.biUnion K.box := by
    rw [GluePrice.cells_origins_biUnion_box]
    exact Finset.mem_univ x
  obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.mp hx_univ
  have hz_act : z ∈ HotCubes.activeCells K I := Finset.mem_filter.mpr ⟨hz, x, hxz, hxI, hu⟩
  refine ⟨z, hz_act, hxz, ?_⟩
  by_contra hnot
  apply hxN
  apply hN
  exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨hz_act, hnot⟩, hxz⟩

/-- Full-cell specialization: when `fullNonfullRegion K η I p ⊆ N`, every exterior collar site
`x ∉ N` with `u(x) ≤ 5 w` belongs to an active box `K.box z` with `p.full R η (K.large z)`. -/
lemma exists_full_of_notMem {R w η : ℝ} (K : Cells d L R w)
    {I N : Region d L} {p : Pair d L} (hN : fullNonfullRegion K η I p ⊆ N)
    {x : Sites d L} (hxN : x ∉ N) (hxI : x ∉ I)
    (hu : GluePrice.rescaledDist R I x ≤ 5 * w) :
    ∃ z ∈ HotCubes.activeCells K I, x ∈ K.box z ∧ p.full R η (K.large z) := by
  have hx_univ : x ∈ K.origins.biUnion K.box := by
    rw [GluePrice.cells_origins_biUnion_box]
    exact Finset.mem_univ x
  obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.mp hx_univ
  have hz_act : z ∈ HotCubes.activeCells K I := Finset.mem_filter.mpr ⟨hz, x, hxz, hxI, hu⟩
  refine ⟨z, hz_act, hxz, ?_⟩
  by_contra hnot
  apply hxN
  apply hN
  exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨hz_act, hnot⟩, hxz⟩

/-! ## Section 3: One-body analogue of `JointSlow` and `SlowOn` on full cells -/

section OneBodySlow

variable {R w ς ζ η : ℝ} {kc : ℕ}
variable (H : JointState.SpinScales d L R w ς ζ η kc)

include H in
/-- One-body analogue of `JointState.Side.near_mean` on an `E`-spin-full box `B`. -/
theorem near_mean_oneBody {I B : Region d L} {p : Pair d L} {v : Fin 3 → ℝ}
    (hv : euclidNorm3 v = 1)
    (hspin : (∑ z ∈ B ∩ Iᶜ, ∑ j : Fin 3, (blochVec (p.χ z) j - v j) ^ 2) / R ^ d.toNat ≤ η)
    {x : Sites d L} (hxB : x ∈ away d R Bᶜ) (hd : 3 * ζ ≤ GluePrice.rescaledDist R I x) :
    let M := Whitney.whitneyS d L ς kc Iᶜ (fun z => blochVec (p.χ z))
    euclidNorm3 (M x - v) +
      ∑ a : Fin d.toNat, euclidNorm3 (scaledGrad a R M x) ≤ (w ^ 3)⁻¹ ∧
    (3 / 4 : ℝ) ≤ euclidNorm3 (M x) := by
  intro M
  have hR : 0 < R := by linarith [H.hR]
  have ht := (mean_spin_and_grad_le_uniform H.hς H.small.le H.hζ hR H.thick H.divides
    H.lower H.upper H.reach hspin hxB (JointState.away_of_depth hR hd)).trans H.osc
  refine ⟨ht, euclidNorm3_ge_three_quarters_of_sub_le hv ?_⟩
  have hw3 : (24 : ℝ) ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ (by norm_num) H.hw 3
  exact le_trans ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    euclidNorm3_nonneg _)).trans ht) (by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith : 0 < w ^ 3) (by norm_num : (0 : ℝ) < 4)]
      linarith)

include H in
/-- One-body analogue of `JointState.Side.near_direction`: `collarTexDir` stays within
`3 / w³` of the cell reference direction `v` throughout `away d R Bᶜ ∩ {u ≥ 3 ζ}`. -/
theorem near_collarTexDir {I B : Region d L} {p : Pair d L} (u : Spinor) {v : Fin 3 → ℝ}
    (hv : euclidNorm3 v = 1)
    (hspin : (∑ z ∈ B ∩ Iᶜ, ∑ j : Fin 3, (blochVec (p.χ z) j - v j) ^ 2) / R ^ d.toNat ≤ η)
    {x : Sites d L} (hxB : x ∈ away d R Bᶜ) (hd : 3 * ζ ≤ GluePrice.rescaledDist R I x) :
    euclidNorm3
      (TruncatedPair.collarTexDir I (Whitney.whitneyKernel d L ς kc Iᶜ) p u x - v) ≤
        3 / w ^ 3 := by
  obtain ⟨ht, hge⟩ := near_mean_oneBody H hv hspin hxB hd
  let S := Whitney.whitneyKernel d L ς kc Iᶜ
  have hM_eq : TruncatedPair.smoothedBloch Iᶜ S p.χ x =
      Whitney.whitneyS d L ς kc Iᶜ (fun z => blochVec (p.χ z)) x :=
    smoothedBloch_whitneyKernel_eq_whitneyS ς kc Iᶜ p.χ x
  have hgt : 1 / 2 < euclidNorm3 (TruncatedPair.smoothedBloch Iᶜ S p.χ x) := by
    rw [hM_eq]; linarith
  rw [collarTexDir_eq_unitVec3 I S p u hgt, hM_eq]
  have hpos : 0 < euclidNorm3 (Whitney.whitneyS d L ς kc Iᶜ (fun z => blochVec (p.χ z)) x) := by
    linarith
  refine (euclidNorm3_unitVec3_sub_unit_le hpos hv).trans ?_
  rw [div_eq_mul_one_div (3 : ℝ), one_div]
  exact mul_le_mul ((div_le_iff₀ hpos).mpr (by linarith))
    ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => euclidNorm3_nonneg _)).trans ht)
    (euclidNorm3_nonneg _) (by norm_num)

omit [NeZero L] in
/-- Monotonicity of `JointState.SlowOn` when enlarging the excluded non-full region `N`. -/
lemma slowOn_mono {I N₁ N₂ : Region d L} {n : Sites d L → Fin 3 → ℝ}
    (hsub : N₁ ⊆ N₂) (hs : JointState.SlowOn R w I N₁ n) :
    JointState.SlowOn R w I N₂ n :=
  fun x y hxN₂ => hs x y (fun hxN₁ => hxN₂ (hsub hxN₁))

include H in
/-- **Main Slow-Variation Theorem on Full Cells (One-Body Analogue of `JointSlow.Side.slow`)**:
for any `K : Cells d L R w`, surface `I`, `p : Pair d L`, spinor `u`, and excluded region `N`
containing `spinNonfullRegion K η I p` (in particular `fullNonfullRegion K η I p`,
`HotCubes.origNonFullRegion K η I p`, or their hot-cube enlargements `hotNonFullRegion`),
`collarTexDir` with `Whitney.whitneyKernel d L ς kc Iᶜ` satisfies `JointState.SlowOn R w I N`. -/
theorem slowOn_collarTexDir (K : Cells d L R w) (I N : Region d L)
    (p : Pair d L) (u : Spinor) (hN : spinNonfullRegion K η I p ⊆ N) :
    JointState.SlowOn R w I N
      (TruncatedPair.collarTexDir I (Whitney.whitneyKernel d L ς kc Iᶜ) p u) := by
  intro x y hxN hx1 hx2 hy1 _ hxy
  have hw1 : 1 ≤ w := by linarith [H.hw]
  have hR0 : 0 < R := by linarith [H.hR]
  have hxI : x ∉ I := fun ha => by
    rw [GluePrice.rescaledDist_eq_zero_of_mem R ha] at hx1
    linarith
  obtain ⟨z, _, hxz, v, hv, hspin⟩ :=
    exists_spinFullOn_of_notMem K hN hxN hxI (by linarith)
  have hxx : (torusMaxDist x x : ℝ) / R ≤ w / 16 := by
    rw [GluePrice.torusMaxDist_self', Nat.cast_zero, zero_div]
    linarith
  have hi := near_collarTexDir H u hv hspin
    (JointState.near_box hR0 hw1 hxz hxx) (H.narrow.trans hx1.le)
  have hj := near_collarTexDir H u hv hspin
    (JointState.near_box hR0 hw1 hxz hxy) (H.narrow.trans hy1.le)
  rw [vecNorm_eq_euclidNorm3]
  let n' := TruncatedPair.collarTexDir I (Whitney.whitneyKernel d L ς kc Iᶜ) p u
  have he : n' x - n' y = (n' x - v) + -(n' y - v) := by abel
  change euclidNorm3 (n' x - n' y) ≤ 6 / w ^ 3
  rw [he]
  refine (euclidNorm3_add_le _ _).trans ?_
  rw [euclidNorm3_neg]
  exact (add_le_add hi hj).trans_eq (by ring)

include H in
/-- Specialization of `slowOn_collarTexDir` to the Section 15.1 full-cell non-full region
`fullNonfullRegion K η I p` defined directly from `Pair.full`. -/
theorem slowOn_fullNonfullRegion (K : Cells d L R w) (I : Region d L)
    (p : Pair d L) (u : Spinor) :
    JointState.SlowOn R w I (fullNonfullRegion K η I p)
      (TruncatedPair.collarTexDir I (Whitney.whitneyKernel d L ς kc Iᶜ) p u) :=
  slowOn_collarTexDir H K I _ p u
    (spinNonfullRegion_subset_fullNonfullRegion (by linarith [H.hR]) K η I p)

include H in
/-- Specialization of `slowOn_collarTexDir` to `HotCubes.origNonFullRegion K η I p` (`¬ eFull`). -/
theorem slowOn_origNonFullRegion (K : Cells d L R w) (I : Region d L)
    (p : Pair d L) (u : Spinor) :
    JointState.SlowOn R w I (HotCubes.origNonFullRegion K η I p)
      (TruncatedPair.collarTexDir I (Whitney.whitneyKernel d L ς kc Iᶜ) p u) :=
  slowOn_collarTexDir H K I _ p u (spinNonfullRegion_subset_origNonFullRegion K η I p)

include H in
/-- Specialization of `slowOn_collarTexDir` to the Section 14.2 / 15.3 hot-modified non-full region
`HotCubes.hotNonFullRegion K q I (fullNonfullRegion K η I p) H_cubes`. -/
theorem slowOn_hotFullNonfullRegion (K : Cells d L R w) (q : ℕ) (I : Region d L)
    (p : Pair d L) (u : Spinor) (H_cubes : Finset (Sites d L)) :
    JointState.SlowOn R w I
      (HotCubes.hotNonFullRegion K q I (fullNonfullRegion K η I p) H_cubes)
      (TruncatedPair.collarTexDir I (Whitney.whitneyKernel d L ς kc Iᶜ) p u) :=
  slowOn_collarTexDir H K I _ p u
    (spinNonfullRegion_subset_hotNonFullRegion K q η I _ p H_cubes
      (spinNonfullRegion_subset_fullNonfullRegion (by linarith [H.hR]) K η I p))

/-! ## Section 4: Unconditional `patchCollar` and `smooth_pair_spec` on full cells -/

/-- The actual radius-`⌊w R / 32⌋₊` one-body `CollarDatum` of `TruncatedPatch.patchCollar`
constructed directly from `SpinScales` and `spinNonfullRegion K η I p ⊆ N` with no `SlowOn`
hypothesis. -/
def fullPatchCollar (H : JointState.SpinScales d L R w ς ζ η kc) (hwR : 64 ≤ w * R)
    (K : Cells d L R w) (I N : Region d L)
    {S_hot : Region d L} (hot : S_hot ⊆ Iᶜ)
    (ϑ : ℝ → ℝ) (p : Pair d L) {u : Spinor} (hu : sq2 u = 1)
    (hN : spinNonfullRegion K η I p ⊆ N) :
    TruncatedPair.CollarDatum (ι := Option (Sites d L)) d L R w I ϑ
      (Whitney.whitneyKernel d L ς kc Iᶜ) p :=
  TruncatedPair.patchCollar (by linarith [H.hR]) H.hw hwR I N hot ϑ
    (Whitney.whitneyKernel d L ς kc Iᶜ) p hu (slowOn_collarTexDir H K I N p u hN)

@[simp]
lemma fullPatchCollar_eq (H : JointState.SpinScales d L R w ς ζ η kc) (hwR : 64 ≤ w * R)
    (K : Cells d L R w) (I N : Region d L)
    {S_hot : Region d L} (hot : S_hot ⊆ Iᶜ)
    (ϑ : ℝ → ℝ) (p : Pair d L) {u : Spinor} (hu : sq2 u = 1)
    (hN : spinNonfullRegion K η I p ⊆ N) :
    fullPatchCollar H hwR K I N hot ϑ p hu hN =
      TruncatedPair.patchCollar (by linarith [H.hR]) H.hw hwR I N hot ϑ
        (Whitney.whitneyKernel d L ς kc Iᶜ) p hu (slowOn_collarTexDir H K I N p u hN) := rfl

/-- Section 15.1 smooth-cutoff one-body collar replacement theorem discharging the `SlowOn`
assumption of `TruncatedPair.smooth_pair_spec` from full-cell spin control. -/
theorem full_smooth_pair_spec
    (H : JointState.SpinScales d L R w ς ζ η kc) (hwR : 64 ≤ w * R)
    (K : Cells d L R w) (I N : Region d L)
    {S_hot : Finset (Sites d L)} (hot : S_hot ⊆ Iᶜ)
    (p : Pair d L) {u : Spinor} (hu : sq2 u = 1)
    (W : Window) (μ : ℝ)
    (hN : spinNonfullRegion K η I p ⊆ N) :
    let C := fullPatchCollar H hwR K I N hot WeakExchange.textureCutoff p hu hN
    let r := C.toPair TruncatedPair.isRadialCutoff_smooth
      (TruncatedPair.whitneyKernel_isSubMarkovKernel H.divides ς Iᶜ) W μ
    let ρ_sea := ((fermiModes d L W μ).card : ℝ) / (torusSites d L : ℝ)
    Pair.preserves R p r I ∧
    Pair.joinsSea W R μ w r I ∧
    r.excess W R μ Finset.univ ≤
      (TruncatedPair.truncateKeep p C.χ_S C.hχ_S).excess W R μ I +
      TruncatedPair.exteriorTouchQ W R C.factorTilde Iᶜ -
      R ^ 2 * μ * TruncatedPair.factorTrace C.factorTilde Iᶜ +
      exchangeDensity d.toNat * (∑ x ∈ C.Ω_E, (1 - (C.ψ x) ^ 2)) / R ^ d.toNat +
      ρ_sea * TruncatedPair.seaMultiscaleGrad W R C.K_patch C.ψ C.ξ_E C.θ +
      TruncatedPair.seaBulkDefect d L W R μ * vol d R (Finset.univ : Region d L) :=
  TruncatedPair.smooth_pair_spec (by linarith [H.hR]) H.hw hwR H.divides ς I N hot p hu W μ
    (slowOn_collarTexDir H K I N p u hN)

end OneBodySlow

/-- Large-`R` and small-`η` threshold theorem (combining `JointState.spinScales_large` with
`slowOn_collarTexDir`) producing `64 ≤ w * R`, `SpinScales`, and `SlowOn` on full cells at
`kc = Crude.dyadicCutoff ς ζ R` whenever `2 ^ dyadicCutoff ς ζ R ∣ L`. -/
theorem exists_full_slowOn_thresholds (d : Dim) {w ς ζ : ℝ}
    (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1) (hζ : 0 < ζ) (hz : ζ ≤ 1 / 2) :
    ∃ η₀ R₀ : ℝ, 0 < η₀ ∧ 1 ≤ R₀ ∧
      ∀ {R η : ℝ}, R₀ ≤ R → η ≤ η₀ →
        64 ≤ w * R ∧
        ∀ {L : ℕ} [NeZero L], 2 ^ Crude.dyadicCutoff ς ζ R ∣ L →
          JointState.SpinScales d L R w ς ζ η (Crude.dyadicCutoff ς ζ R) ∧
          ∀ (K : Cells d L R w) (I N : Region d L) (p : Pair d L) (u : Spinor),
            spinNonfullRegion K η I p ⊆ N →
            JointState.SlowOn R w I N
              (TruncatedPair.collarTexDir I
                (Whitney.whitneyKernel d L ς (Crude.dyadicCutoff ς ζ R) Iᶜ) p u) := by
  obtain ⟨η₀, R₀, hη₀, hR₀, hscales⟩ := JointState.spinScales_large d hw hς hs hζ hz
  refine ⟨η₀, R₀, hη₀, hR₀, fun {R η} hR hη => ?_⟩
  obtain ⟨hwR, hL_scales⟩ := hscales hR hη
  refine ⟨hwR, fun {L} _ hL => ?_⟩
  have H := hL_scales hL
  exact ⟨H, fun K I N p u hN => slowOn_collarTexDir H K I N p u hN⟩

end WeakExchange.PatchSlow
