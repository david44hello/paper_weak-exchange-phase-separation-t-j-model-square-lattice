-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.HotCubesGeometry
import Mathlib

/-!
# Section 14.2 attenuated bond costs, far-cell invariance and non-full box prices

The following estimates enter the removal of hot cubes in Lemma 14.2.
1. **Modified Section 14.2 weight bounds**:
   * global Lipschitz bounds for `globalChiS` (`3 π / 2`) and `hotKeepWeight`
     (`hotKeepLipConst = 2 + 3 π / 2`, independent of `w`),
   * two-side quadratic budget `(φ^S)² + (ψ^S)² + (φ')² ≤ 1` and orthogonality `φ^S φ' = 0`
     wherever `u + u' > 4 w`;
2. **Attenuated interface `(I, E)` and near-surface (`u ≤ 4 ζ`) kinetic comparisons**:
   * vector attenuation split `‖c₂ • b - c₁ • a‖² ≤ 2 ‖b - a‖² + 2 (c₂ - c₁)² ‖b‖²` and
     two-hole kept + removed vacancy identity `cos² ϑ₁ (1 + c₂²) + sin² ϑ₁ c₂² = cos² ϑ₁ + c₂² ≤ 2`,
   * `interface_attenuated_sum_le`: bounds the attenuated `(I, E)` boundary sum purely over
     `coldCubes` (vanishing on hot boundary bonds),
   * `nearSurface_attenuated_sum_le`: bounds the attenuated near-surface (`u ≤ 4 ζ`) smoothed
     gradient sum purely over `coldCubes` via `whitney_support_cold_of_chiS_ne_zero`;
3. **Collar cell excess decomposition, `farHotCells` / deep-cell invariance, and `nearHotCells`
   price bounds**:
   * defines the concrete Section 13.3–13.4 per-cell excess `cellCollarExcess` (kept-hole
     smoothed kinetic-minus-chemical-potential + sea local energy + exchange excess),
   * proves equality of modified and original cell excesses on far and deep cells,
   * bounds the sea and exchange contribution on boxes inside the prescribed non-full region,
   * bounds the smoothed hole energy through the local trace on an enlarged box.
The separate regular-cell and exceptional-cell summations are still needed.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace HotCubes

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped BigOperators Matrix ComplexConjugate Classical

/-! ## Section 1: Lipschitz and quadratic-budget bounds for modified Section 14.2 weights -/

section WeightBounds

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Global Lipschitz constant `2 + 3 π / 2` for `hotKeepWeight` (independent of `w`). -/
def hotKeepLipConst : ℝ :=
  2 + 3 * Real.pi / 2

lemma hotKeepLipConst_nonneg : 0 ≤ hotKeepLipConst := by
  unfold hotKeepLipConst; positivity

lemma hotKeepLipConst_pos : 0 < hotKeepLipConst := by
  unfold hotKeepLipConst; positivity

/-- Pointwise Lipschitz bound `|χ_S(x) - χ_S(y)| ≤ (3 π / 2) (|x - y|_∞ / R)` for `0 < R`. -/
theorem abs_globalChiS_sub_le {R : ℝ} (hR : 0 < R) (S : Region d L) (x y : Sites d L) :
    |globalChiS R S x - globalChiS R S y| ≤
      (3 * Real.pi / 2) * ((torusMaxDist x y : ℝ) / R) := by
  unfold globalChiS cutoffAmp
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  have hprof := abs_cutoffProfile_sub_le (scaledDist R S x) (scaledDist R S y)
  have hmax_le : max (clamp01 (4 - scaledDist R S x)) (clamp01 (4 - scaledDist R S y)) ≤ 1 :=
    max_le (clamp01_le_one _) (clamp01_le_one _)
  have hmax_nn : 0 ≤ max (clamp01 (4 - scaledDist R S x)) (clamp01 (4 - scaledDist R S y)) :=
    (clamp01_nonneg _).trans (le_max_left _ _)
  have hsq : (max (clamp01 (4 - scaledDist R S x)) (clamp01 (4 - scaledDist R S y))) ^ 2 ≤ 1 := by
    nlinarith
  have h1 : |cutoffProfile (scaledDist R S x) - cutoffProfile (scaledDist R S y)| ≤
      (3 * Real.pi / 2) * |scaledDist R S x - scaledDist R S y| :=
    hprof.trans (by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 3 * Real.pi / 2))
        (abs_nonneg (scaledDist R S x - scaledDist R S y))
      linarith)
  exact h1.trans (mul_le_mul_of_nonneg_left (abs_scaledDist_sub_le hR S x y) (by positivity))

lemma globalChiS_lipschitz_step {R : ℝ} (hR : 0 < R) (S : Region d L) {x y : Sites d L}
    (hadj : torusMaxDist x y ≤ 1) :
    R * |globalChiS R S x - globalChiS R S y| ≤ 3 * Real.pi / 2 := by
  have hadjR : (torusMaxDist x y : ℝ) ≤ 1 := by exact_mod_cast hadj
  have h1 := (abs_globalChiS_sub_le hR S x y).trans
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hadjR hR.le) (by positivity))
  calc R * |globalChiS R S x - globalChiS R S y|
      ≤ R * ((3 * Real.pi / 2) * (1 / R)) := mul_le_mul_of_nonneg_left h1 hR.le
    _ = 3 * Real.pi / 2 := by field_simp [hR.ne']

lemma globalChiS_sub_sq_le_of_adj {R : ℝ} (hR : 0 < R) (S : Region d L) {x y : Sites d L}
    (hadj : (torusGraph d.toNat L).Adj x y) :
    2 * (globalChiS R S y - globalChiS R S x) ^ 2 ≤ (9 * Real.pi ^ 2 / 2) / R ^ 2 := by
  have hd : torusMaxDist y x ≤ 1 := GluePrice.torusMaxDist_le_one_of_adj hadj.symm
  have hdR : (torusMaxDist y x : ℝ) ≤ 1 := by exact_mod_cast hd
  have hlip := (abs_globalChiS_sub_le hR S y x).trans
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hdR hR.le) (by positivity))
  have hsq : (globalChiS R S y - globalChiS R S x) ^ 2 ≤
      ((3 * Real.pi / 2) * (1 / R)) ^ 2 := by
    rw [← sq_abs (globalChiS R S y - globalChiS R S x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
  calc 2 * (globalChiS R S y - globalChiS R S x) ^ 2
      ≤ 2 * ((3 * Real.pi / 2) * (1 / R)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq zero_le_two
    _ = (9 * Real.pi ^ 2 / 2) / R ^ 2 := by
        field_simp [hR.ne']; ring

lemma hotKeepWeight_mem_Icc {R w : ℝ} (K : Cells d L R w) (q : ℕ)
    (I 𝔑_orig : Region d L) (H_cubes : Finset (Sites d L)) (x : Sites d L) :
    hotKeepWeight K q I 𝔑_orig H_cubes x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold hotKeepWeight
  have hk := GluePrice.keepWeight_mem_Icc R w I (hotNonFullRegion K q I 𝔑_orig H_cubes) x
  have hc := globalChiS_mem_Icc R (hotBoundary d R q I H_cubes) x
  exact ⟨mul_nonneg hk.1 hc.1, (mul_le_of_le_one_right hk.1 hc.2).trans hk.2⟩

lemma hotKeepWeight_le_keepWeight {R w : ℝ} (K : Cells d L R w) (q : ℕ)
    (I 𝔑_orig : Region d L) (H_cubes : Finset (Sites d L)) (x : Sites d L) :
    hotKeepWeight K q I 𝔑_orig H_cubes x ≤
      GluePrice.keepWeight R w I (hotNonFullRegion K q I 𝔑_orig H_cubes) x := by
  unfold hotKeepWeight
  have hk := GluePrice.keepWeight_mem_Icc R w I (hotNonFullRegion K q I 𝔑_orig H_cubes) x
  have hc := globalChiS_mem_Icc R (hotBoundary d R q I H_cubes) x
  exact mul_le_of_le_one_right hk.1 hc.2

/-- Global rescaled Lipschitz bound `R |φ^S(x) - φ^S(y)| ≤ 2 + 3 π / 2` for `2 ≤ w` and `0 < R`. -/
theorem hotKeepWeight_lipschitz_global {R w : ℝ} (hR : 0 < R) (hw : 2 ≤ w)
    (K : Cells d L R w) (q : ℕ) (I 𝔑_orig : Region d L)
    (H_cubes : Finset (Sites d L)) {x y : Sites d L} (hadj : torusMaxDist x y ≤ 1) :
    R * |hotKeepWeight K q I 𝔑_orig H_cubes x - hotKeepWeight K q I 𝔑_orig H_cubes y| ≤
      hotKeepLipConst := by
  unfold hotKeepWeight hotKeepLipConst
  let 𝔑 := hotNonFullRegion K q I 𝔑_orig H_cubes
  let S := hotBoundary d R q I H_cubes
  have hprod := GluePrice.abs_mul_sub_mul_le_of_Icc
    (GluePrice.keepWeight_mem_Icc R w I 𝔑 x) (globalChiS_mem_Icc R S y)
    (b₁ := globalChiS R S x) (a₂ := GluePrice.keepWeight R w I 𝔑 y)
  have h1 := GluePrice.keepWeight_lipschitz_global hR hw I 𝔑 hadj
  have h2 := globalChiS_lipschitz_step hR S hadj
  calc R * |GluePrice.keepWeight R w I 𝔑 x * globalChiS R S x -
            GluePrice.keepWeight R w I 𝔑 y * globalChiS R S y|
      ≤ R * (|GluePrice.keepWeight R w I 𝔑 x - GluePrice.keepWeight R w I 𝔑 y| +
          |globalChiS R S x - globalChiS R S y|) :=
        mul_le_mul_of_nonneg_left hprod hR.le
    _ = R * |GluePrice.keepWeight R w I 𝔑 x - GluePrice.keepWeight R w I 𝔑 y| +
          R * |globalChiS R S x - globalChiS R S y| := by ring
    _ ≤ 2 + 3 * Real.pi / 2 := add_le_add h1 h2

/-- Two-side contraction inequality `(φ^S)² + (ψ^S)² + (φ')² ≤ 1` and `φ^S φ' = 0`
whenever `4 * w < u(x) + u'(x)`. -/
theorem hotWeights_sq_sum_le_one {R w : ℝ} (hw : 0 < w)
    (K : Cells d L R w) (q : ℕ) (p_dir : Fin 3 → ℝ)
    (I 𝔑_orig : Region d L) (n₁ : Sites d L → Fin 3 → ℝ)
    (I' 𝔑₂ : Region d L) (n₂ : Sites d L → Fin 3 → ℝ)
    (H_cubes : Finset (Sites d L)) {x : Sites d L}
    (hsep : 4 * w < GluePrice.rescaledDist R I x + GluePrice.rescaledDist R I' x) :
    (hotKeepWeight K q I 𝔑_orig H_cubes x) ^ 2 +
      (hotSeaWeightTwo K q p_dir I 𝔑_orig n₁ I' 𝔑₂ n₂ H_cubes x) ^ 2 +
      (GluePrice.keepWeight R w I' 𝔑₂ x) ^ 2 ≤ 1 ∧
    hotKeepWeight K q I 𝔑_orig H_cubes x * GluePrice.keepWeight R w I' 𝔑₂ x = 0 := by
  let 𝔑₁ := hotNonFullRegion K q I 𝔑_orig H_cubes
  obtain ⟨hsq, horth⟩ :=
    GluePrice.two_side_weights_sq_sum_le_one hw p_dir I 𝔑₁ n₁ I' 𝔑₂ n₂ hsep
  have hle := hotKeepWeight_le_keepWeight K q I 𝔑_orig H_cubes x
  have hnn := (hotKeepWeight_mem_Icc K q I 𝔑_orig H_cubes x).1
  have hsq_le : (hotKeepWeight K q I 𝔑_orig H_cubes x) ^ 2 ≤
      (GluePrice.keepWeight R w I 𝔑₁ x) ^ 2 :=
    pow_le_pow_left₀ hnn hle 2
  have hsea_eq : hotSeaWeightTwo K q p_dir I 𝔑_orig n₁ I' 𝔑₂ n₂ H_cubes x =
      GluePrice.seaWeightTwo R w p_dir I 𝔑₁ n₁ I' 𝔑₂ n₂ x := rfl
  refine ⟨by rw [hsea_eq]; linarith, ?_⟩
  unfold hotKeepWeight
  calc (GluePrice.keepWeight R w I 𝔑₁ x * globalChiS R (hotBoundary d R q I H_cubes) x) *
        GluePrice.keepWeight R w I' 𝔑₂ x
      = (GluePrice.keepWeight R w I 𝔑₁ x * GluePrice.keepWeight R w I' 𝔑₂ x) *
          globalChiS R (hotBoundary d R q I H_cubes) x := by ring
    _ = 0 := by rw [horth, zero_mul]

end WeightBounds

/-! ## Section 2: Surface-cube localization and pointwise attenuation inequalities -/

section AttenuationHelpers

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Under `SurfaceLaw` localization, every exterior site `x ∉ I` with `u(x) ≤ 10 * w`
belongs to `cube q z_Q` for a unique `z_Q ∈ surfaceCubes d q O`; if `x ∉ hotRegion`,
that cube lies in `coldCubes`. -/
lemma mem_surfaceCubes_of_rescaledDist_le {q : ℕ} (hq : 0 < q) (hdvd : q ∣ L)
    {R w : ℝ} (hR : 0 < R) {I O : Region d L} (hI : I.Nonempty)
    (hloc : ∀ z ∈ corners d L q,
      ((cube q z) ∩ thicken d (10 * w * R) (rim d I ∪ rim d Iᶜ)).Nonempty →
      z ∈ surfaceCubes d q O)
    {x : Sites d L} (hx : x ∉ I) (hu : GluePrice.rescaledDist R I x ≤ 10 * w) :
    ∃ z_Q ∈ surfaceCubes d q O, x ∈ cube q z_Q ∧
      ∀ z' ∈ surfaceCubes d q O, x ∈ cube q z' → z' = z_Q := by
  have hx_univ : x ∈ (corners d L q).biUnion (cube q) := by
    rw [GluePrice.corners_biUnion_cube hq]
    exact Finset.mem_univ x
  obtain ⟨z_Q, hz_corner, hx_cube⟩ := Finset.mem_biUnion.mp hx_univ
  obtain ⟨z_rim, hz_rim, hdist_eq⟩ := exists_mem_rim_eq_distSet hI hx
  have hdist_le : (torusMaxDist x z_rim : ℝ) ≤ 10 * w * R := by
    rw [hdist_eq]
    exact (div_le_iff₀ hR).mp hu
  have hx_th : x ∈ thicken d (10 * w * R) (rim d I ∪ rim d Iᶜ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, z_rim, Finset.mem_union_left _ hz_rim, hdist_le⟩
  have hz_surf : z_Q ∈ surfaceCubes d q O :=
    hloc z_Q hz_corner ⟨x, Finset.mem_inter.mpr ⟨hx_cube, hx_th⟩⟩
  refine ⟨z_Q, hz_surf, hx_cube, fun z' hz' hx' => ?_⟩
  have hz'_corner : z' ∈ corners d L q := (Finset.mem_filter.mp hz').1
  by_contra hne
  exact Finset.disjoint_left.mp
    (GluePrice.corners_cube_pairwiseDisjoint hq hdvd hz'_corner hz_corner hne) hx' hx_cube

lemma mem_coldCubes_of_notMem_hotRegion {q : ℕ} {R : ℝ} {O : Region d L}
    {qCube BCube : Sites d L → ℝ} {z_Q x : Sites d L}
    (hz_surf : z_Q ∈ surfaceCubes d q O) (hx_cube : x ∈ cube q z_Q)
    (hx_not_hot : x ∉ hotRegion q (hotCubes d q R O qCube BCube)) :
    z_Q ∈ coldCubes d q R O qCube BCube := by
  have hnot : z_Q ∉ hotCubes d q R O qCube BCube := fun hhot =>
    hx_not_hot (Finset.mem_biUnion.mpr ⟨z_Q, hhot, hx_cube⟩)
  have hunion : z_Q ∈ hotCubes d q R O qCube BCube ∪ coldCubes d q R O qCube BCube := by
    rwa [hotCubes_union_coldCubes]
  exact (Finset.mem_union.mp hunion).resolve_left hnot

/-- Vector attenuation split `‖c₂ • b - c₁ • a‖² ≤ 2 ‖b - a‖² + 2 (c₂ - c₁)² ‖b‖²`
for `|c₁| ≤ 1`, vanishing when `c₁ = 0 ∧ c₂ = 0`. -/
lemma norm_attenuated_sub_sq_le {E_vec : Type*} [SeminormedAddCommGroup E_vec]
    [NormedSpace ℝ E_vec] {c₁ c₂ : ℝ} (hc₁ : |c₁| ≤ 1) (a b : E_vec) :
    ‖c₂ • b - c₁ • a‖ ^ 2 ≤ 2 * ‖b - a‖ ^ 2 + 2 * (c₂ - c₁) ^ 2 * ‖b‖ ^ 2 := by
  have hsplit : c₂ • b - c₁ • a = c₁ • (b - a) + (c₂ - c₁) • b := by
    rw [smul_sub, sub_smul]
    abel
  rw [hsplit]
  have htri : ‖c₁ • (b - a) + (c₂ - c₁) • b‖ ≤ ‖c₁ • (b - a)‖ + ‖(c₂ - c₁) • b‖ :=
    norm_add_le _ _
  have hsq : ‖c₁ • (b - a) + (c₂ - c₁) • b‖ ^ 2 ≤
      2 * ‖c₁ • (b - a)‖ ^ 2 + 2 * ‖(c₂ - c₁) • b‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖c₁ • (b - a)‖ - ‖(c₂ - c₁) • b‖)]
  have ht1 : ‖c₁ • (b - a)‖ ^ 2 ≤ ‖b - a‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow]
    have hsq1 : |c₁| ^ 2 ≤ 1 := by nlinarith [abs_nonneg c₁]
    exact mul_le_of_le_one_left (sq_nonneg _) hsq1
  have ht2 : ‖(c₂ - c₁) • b‖ ^ 2 = (c₂ - c₁) ^ 2 * ‖b‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith

/-- Two-hole kept + removed vacancy weight identity across an interface bond `(x ∈ I, y ∈ E)`:
kept two-hole fallback `cos² ϑ₁ (1 + c₂²)` plus removed-vacancy hopping `sin² ϑ₁ c₂²`
equals `cos² ϑ₁ + c₂² ≤ 2`, and vanishes when `cos ϑ₁ = 0 ∧ c₂ = 0`. -/
lemma interface_twoHole_attenuated_weight_le (ϑ₁ : ℝ) {c₂ : ℝ} (hc₂ : c₂ ∈ Set.Icc (0 : ℝ) 1) :
    Real.cos ϑ₁ ^ 2 * (1 + c₂ ^ 2) + Real.sin ϑ₁ ^ 2 * c₂ ^ 2 = Real.cos ϑ₁ ^ 2 + c₂ ^ 2 ∧
    Real.cos ϑ₁ ^ 2 + c₂ ^ 2 ≤ 2 ∧
    (Real.cos ϑ₁ = 0 ∧ c₂ = 0 →
      Real.cos ϑ₁ ^ 2 * (1 + c₂ ^ 2) + Real.sin ϑ₁ ^ 2 * c₂ ^ 2 = 0) := by
  have hcs := Real.cos_sq_add_sin_sq ϑ₁
  have hid : Real.cos ϑ₁ ^ 2 * (1 + c₂ ^ 2) + Real.sin ϑ₁ ^ 2 * c₂ ^ 2 =
      Real.cos ϑ₁ ^ 2 + c₂ ^ 2 := by
    linear_combination c₂ ^ 2 * hcs
  have hcos1 : Real.cos ϑ₁ ^ 2 ≤ 1 := by
    have := Real.abs_cos_le_one ϑ₁
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.cos ϑ₁)]
  have hc₂1 : c₂ ^ 2 ≤ 1 := by nlinarith [hc₂.1, hc₂.2]
  refine ⟨hid, by linarith, fun ⟨h1, h2⟩ => ?_⟩
  rw [hid, h1, h2]
  norm_num

end AttenuationHelpers

/-! ## Section 3: Attenuated interface `(I, E)` and near-surface (`u ≤ 4 ζ`) kinetic bounds -/

section AttenuatedNearSurface

variable {d : Dim} {L : ℕ} [NeZero L]

/-- **Attenuated `(I, E)` interface cost bound**:
under `SurfaceLaw` localization, hot boundary bonds vanish identically and cold boundary bonds
are bounded by `2` times the unattenuated boundary bond sum on `coldCubes` plus
`2d * ((9 π² / 2) / R²) * ∑_{z_Q ∈ coldCubes} ∑_{y ∈ crudeLayer (5 ζ R)} wt_E y`. -/
theorem interface_attenuated_sum_le
    {q : ℕ} (hq : 0 < q) (hdvd : q ∣ L)
    {R w ζ : ℝ} (hR : 1 ≤ R) (hw : 1 ≤ 10 * w) (hζR : 1 ≤ 5 * ζ * R)
    {I O : Region d L}
    (hloc : ∀ z ∈ corners d L q,
      ((cube q z) ∩ thicken d (10 * w * R) (rim d I ∪ rim d Iᶜ)).Nonempty →
      z ∈ surfaceCubes d q O)
    (qCube BCube : Sites d L → ℝ)
    {edge₀ edge_S : Sites d L → Sites d L → ℝ} {wt_E : Sites d L → ℝ}
    (_hedge₀_nn : ∀ x y, 0 ≤ edge₀ x y)
    (hwt_nn : ∀ y, 0 ≤ wt_E y)
    (hzero : ∀ e ∈ boundary d L I,
      let S := hotBoundary d R q I (hotCubes d q R O qCube BCube)
      globalChiS R S e.1 = 0 ∧ globalChiS R S e.2 = 0 → edge_S e.1 e.2 = 0)
    (hsplit : ∀ e ∈ boundary d L I,
      let S := hotBoundary d R q I (hotCubes d q R O qCube BCube)
      edge_S e.1 e.2 ≤
        2 * edge₀ e.1 e.2 + 2 * (globalChiS R S e.2 - globalChiS R S e.1) ^ 2 * wt_E e.2) :
    let C_cubes := coldCubes d q R O qCube BCube
    ∑ e ∈ boundary d L I, edge_S e.1 e.2 ≤
      ∑ z_Q ∈ C_cubes,
        (2 * (∑ e ∈ Crude.boundaryBondsIn d L I (cube q z_Q), edge₀ e.1 e.2) +
          (2 * (d.toNat : ℝ) * ((9 * Real.pi ^ 2 / 2) / R ^ 2)) *
            (∑ y ∈ Crude.crudeLayer d I (cube q z_Q) (5 * ζ * R), wt_E y)) := by
  intro C_cubes
  let H_cubes := hotCubes d q R O qCube BCube
  let S := hotBoundary d R q I H_cubes
  have hR0 : 0 < R := by linarith
  -- Partition `boundary d L I` into bonds whose exterior endpoint `e.2` lies in some `z_Q ∈ C_cubes`:
  let B_cold := C_cubes.biUnion (fun z_Q => Crude.boundaryBondsIn d L I (cube q z_Q))
  have hvanish_outside : ∀ e ∈ boundary d L I, e ∉ B_cold → edge_S e.1 e.2 = 0 := by
    intro e he hnot
    obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨he1I, he2Ic⟩ := Finset.mem_product.mp hprod
    have hI_ne : I.Nonempty := ⟨e.1, he1I⟩
    have he2_notI : e.2 ∉ I := Finset.mem_compl.mp he2Ic
    have hu_e2 : GluePrice.rescaledDist R I e.2 ≤ 10 * w := by
      have hd1 : GluePrice.distSet e.2 I ≤ 1 :=
        (GluePrice.distSet_le_of_mem e.2 he1I).trans
          (GluePrice.torusMaxDist_le_one_of_adj hadj.symm)
      have hdiv : GluePrice.rescaledDist R I e.2 ≤ 1 :=
        (div_le_one hR0).mpr ((show (GluePrice.distSet e.2 I : ℝ) ≤ 1 by exact_mod_cast hd1).trans hR)
      linarith
    obtain ⟨z_Q, hz_surf, hy_cube, _⟩ :=
      mem_surfaceCubes_of_rescaledDist_le hq hdvd hR0 hI_ne hloc he2_notI hu_e2
    have hy_hot : e.2 ∈ hotRegion q H_cubes := by
      by_contra hy_not_hot
      have hz_cold : z_Q ∈ C_cubes :=
        mem_coldCubes_of_notMem_hotRegion hz_surf hy_cube hy_not_hot
      exact hnot (Finset.mem_biUnion.mpr
        ⟨z_Q, hz_cold, Finset.mem_filter.mpr ⟨he, hy_cube⟩⟩)
    have hy_th9 : e.2 ∈ thicken d (9 * R) (hotRegion q H_cubes) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ e.2, e.2, hy_hot,
        by simp [GluePrice.torusMaxDist_self']; positivity⟩
    exact hzero e he (globalChiS_eq_zero_on_hot_boundary hR q I H_cubes he hy_th9)
  have hB_sub : B_cold ⊆ boundary d L I := by
    intro e he
    obtain ⟨_, _, he'⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_filter.mp he').1
  have hB_disj : Set.PairwiseDisjoint (C_cubes : Set (Sites d L))
      (fun z_Q => Crude.boundaryBondsIn d L I (cube q z_Q)) := by
    intro z₁ hz₁ z₂ hz₂ hne
    apply Finset.disjoint_left.mpr
    intro e he₁ he₂
    have hc₁ : z₁ ∈ corners d L q := (Finset.mem_filter.mp (coldCubes_subset_surfaceCubes _ _ _ _ _ hz₁)).1
    have hc₂ : z₂ ∈ corners d L q := (Finset.mem_filter.mp (coldCubes_subset_surfaceCubes _ _ _ _ _ hz₂)).1
    exact Finset.disjoint_left.mp
      (GluePrice.corners_cube_pairwiseDisjoint hq hdvd hc₁ hc₂ hne)
      (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
  have hsum_eq : ∑ e ∈ boundary d L I, edge_S e.1 e.2 = ∑ e ∈ B_cold, edge_S e.1 e.2 :=
    (Finset.sum_subset hB_sub fun e he hnot => hvanish_outside e he hnot).symm
  rw [hsum_eq, Finset.sum_biUnion hB_disj]
  refine Finset.sum_le_sum fun z_Q _ => ?_
  have hcube_le : ∀ e ∈ Crude.boundaryBondsIn d L I (cube q z_Q),
      edge_S e.1 e.2 ≤
        2 * edge₀ e.1 e.2 + ((9 * Real.pi ^ 2 / 2) / R ^ 2) * wt_E e.2 := by
    intro e he
    have he_bdry := (Finset.mem_filter.mp he).1
    have hadj := (Finset.mem_filter.mp he_bdry).2
    refine (hsplit e he_bdry).trans ?_
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (globalChiS_sub_sq_le_of_adj hR0 S hadj) (hwt_nn e.2))
  refine (Finset.sum_le_sum hcube_le).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine add_le_add le_rfl ?_
  -- For each `z_Q`, every `e ∈ boundaryBondsIn` has `e.2 ∈ crudeLayer d I (cube q z_Q) (5 * ζ * R)`
  -- and at most `2 * d` neighbors `e.1 ∈ I`:
  let L_Q := Crude.crudeLayer d I (cube q z_Q) (5 * ζ * R)
  have he2_mem : ∀ e ∈ Crude.boundaryBondsIn d L I (cube q z_Q), e.2 ∈ L_Q := by
    intro e he
    obtain ⟨he_bdry, hy_cube⟩ := Finset.mem_filter.mp he
    obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp he_bdry
    obtain ⟨he1I, he2Ic⟩ := Finset.mem_product.mp hprod
    have hI_ne : I.Nonempty := ⟨e.1, he1I⟩
    have hlo : 1 ≤ Whitney.torusDist I e.2 :=
      Crude.one_le_torusDist_iff.mpr ⟨hI_ne, he2Ic⟩
    have hhi : Whitney.torusDist I e.2 ≤ 1 :=
      (Whitney.torusDist_le_of_mem he1I).trans (by rw [Whitney.torusMaxDist_of_adj hadj.symm])
    have heq1 : (Whitney.torusDist I e.2 : ℝ) = 1 := by exact_mod_cast le_antisymm hhi hlo
    exact Crude.mem_crudeLayer_iff.mpr ⟨hy_cube, hlo, heq1 ▸ hζR⟩
  have hfiber : ∑ e ∈ Crude.boundaryBondsIn d L I (cube q z_Q), wt_E e.2 ≤
      (2 * (d.toNat : ℝ)) * ∑ y ∈ L_Q, wt_E y := by
    rw [← Finset.sum_fiberwise_of_maps_to he2_mem, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have hconst : ∑ e ∈ (Crude.boundaryBondsIn d L I (cube q z_Q)).filter (fun e => e.2 = y),
        wt_E e.2 =
        (((Crude.boundaryBondsIn d L I (cube q z_Q)).filter (fun e => e.2 = y)).card : ℝ) *
          wt_E y := by
      rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hdeg_nat :
        ((Crude.boundaryBondsIn d L I (cube q z_Q)).filter (fun e => e.2 = y)).card ≤
          2 * d.toNat := by
      refine (Finset.card_le_card_of_injOn Prod.fst
        (t := I.filter fun x => (torusGraph d.toNat L).Adj y x) ?_ ?_).trans
        (Crude.card_neighbors_in_le I y)
      · intro e he
        obtain ⟨he_in, rfl⟩ := Finset.mem_filter.mp he
        obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp he_in).1
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).1, hadj.symm⟩
      · intro e₁ he₁ e₂ he₂ hfst
        exact Prod.ext hfst ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg_nat) (hwt_nn y)
  calc ((9 * Real.pi ^ 2 / 2) / R ^ 2) *
        ∑ e ∈ Crude.boundaryBondsIn d L I (cube q z_Q), wt_E e.2
      ≤ ((9 * Real.pi ^ 2 / 2) / R ^ 2) * ((2 * (d.toNat : ℝ)) * ∑ y ∈ L_Q, wt_E y) :=
        mul_le_mul_of_nonneg_left hfiber (by positivity)
    _ = (2 * (d.toNat : ℝ) * ((9 * Real.pi ^ 2 / 2) / R ^ 2)) * ∑ y ∈ L_Q, wt_E y := by ring

/-- **Near-surface (`u ≤ 4 ζ`) attenuated smoothed-gradient bound**:
summing the modulated smoothed gradient of `φ^S · G` (`G = smoothedFactor d ς kc Iᶜ M F`)
over all near-surface exterior bonds of `surfaceCubes d q O` eliminates all hot cubes and
is bounded purely by `coldCubes` (`2` times the unmodulated near-surface gradient plus
`((9 d π²) / R²)` times the `5 ζ R`-layer density `Tr_{crudeLayer (5 ζ R)} (F Fᴴ)`). -/
theorem nearSurface_attenuated_sum_le {α : Type*} [Fintype α]
    {q : ℕ} (hq : 0 < q) (hdvd : q ∣ L)
    {R w ζ ς : ℝ} (hR : 2 ≤ R) (hw : 1 ≤ w)
    (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1 / 100) (hζ_one : 4 * ζ + 1 / R ≤ 1)
    (hς₀ : 0 < ς) (hς₁ : ς ≤ 1)
    {kc : ℕ} (hL : 2 ^ kc ∣ L) (hac : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (K : Cells d L R w) {I O 𝔑_orig : Region d L} (hI : I.Nonempty)
    (hloc : ∀ z ∈ corners d L q,
      ((cube q z) ∩ thicken d (10 * w * R) (rim d I ∪ rim d Iᶜ)).Nonempty →
      z ∈ surfaceCubes d q O)
    (qCube BCube : Sites d L → ℝ)
    {M : Sites d L → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ y : Sites d L, ∀ ψ : Spinor, sq2 (M y *ᵥ ψ) ≤ sq2 ψ)
    (F : Matrix (Orb d L) α ℂ) :
    let H_cubes := hotCubes d q R O qCube BCube
    let C_cubes := coldCubes d q R O qCube BCube
    let φS := hotKeepWeight K q I 𝔑_orig H_cubes
    let G := smoothedFactor d ς kc Iᶜ M F
    let B_all := (surfaceCubes d q O).biUnion
      (fun z_Q => Crude.nearSurfaceBonds d L I (cube q z_Q) (4 * ζ * R))
    (∑ e ∈ B_all, ∑ s : Fin 2, ∑ k : α,
        ‖(φS e.2 : ℂ) * G (e.2, s) k - (φS e.1 : ℂ) * G (e.1, s) k‖ ^ 2) ≤
      ∑ z_Q ∈ C_cubes,
        (2 * (∑ e ∈ Crude.nearSurfaceBonds d L I (cube q z_Q) (4 * ζ * R),
            ∑ s : Fin 2, ∑ k : α, ‖G (e.2, s) k - G (e.1, s) k‖ ^ 2) +
          ((9 * (d.toNat : ℝ) * Real.pi ^ 2) / R ^ 2) *
            ∑ z ∈ Crude.crudeLayer d I (cube q z_Q) (5 * ζ * R),
              ∑ s : Fin 2, ((F * Fᴴ) (z, s) (z, s)).re) := by
  intro H_cubes C_cubes φS G B_all
  let S := hotBoundary d R q I H_cubes
  have hR0 : 0 < R := by linarith
  have htd_eq : ∀ u : Sites d L, Whitney.torusDist I u = GluePrice.distSet u I := fun u => by
    simp only [Whitney.torusDist, GluePrice.distSet, dite_eq_left hI]
  -- On every `e ∈ B_all`, `φS e.1 = globalChiS R S e.1` and `φS e.2 = globalChiS R S e.2`:
  have hφS_eq : ∀ e ∈ B_all,
      e.1 ∈ Iᶜ ∧ e.2 ∈ Iᶜ ∧ (torusGraph d.toNat L).Adj e.1 e.2 ∧
      GluePrice.rescaledDist R I e.1 ≤ 4 * ζ ∧
      φS e.1 = globalChiS R S e.1 ∧ φS e.2 = globalChiS R S e.2 := by
    intro e he
    obtain ⟨z_Q, _, heQ⟩ := Finset.mem_biUnion.mp he
    obtain ⟨hbonds, he1_layer⟩ := Finset.mem_filter.mp heQ
    obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hbonds
    obtain ⟨he1Ic, he2Ic⟩ := Finset.mem_product.mp hprod
    obtain ⟨_, _, htd_le⟩ := Crude.mem_crudeLayer_iff.mp he1_layer
    have hu1 : GluePrice.rescaledDist R I e.1 ≤ 4 * ζ := by
      unfold GluePrice.rescaledDist
      rw [← htd_eq e.1, div_le_iff₀ hR0]
      exact htd_le
    have hu2 : GluePrice.rescaledDist R I e.2 ≤ 4 * ζ + 1 / R := by
      have hdiff := GluePrice.abs_rescaledDist_sub_le hR0 I e.2 e.1
      have hadjR : (torusMaxDist e.2 e.1 : ℝ) ≤ 1 := by
        exact_mod_cast GluePrice.torusMaxDist_le_one_of_adj hadj.symm
      have h1 : (torusMaxDist e.2 e.1 : ℝ) / R ≤ 1 / R :=
        div_le_div_of_nonneg_right hadjR hR0.le
      linarith [(abs_le.mp hdiff).2]
    have hk1 : GluePrice.keepWeight R w I (hotNonFullRegion K q I 𝔑_orig H_cubes) e.1 = 1 :=
      GluePrice.keepWeight_of_le_one hw _ (hu1.trans (by linarith [div_nonneg zero_le_one hR0.le]))
    have hk2 : GluePrice.keepWeight R w I (hotNonFullRegion K q I 𝔑_orig H_cubes) e.2 = 1 :=
      GluePrice.keepWeight_of_le_one hw _ (hu2.trans hζ_one)
    refine ⟨he1Ic, he2Ic, hadj, hu1, ?_, ?_⟩
    · dsimp only [φS, hotKeepWeight]; rw [hk1, one_mul]
    · dsimp only [φS, hotKeepWeight]; rw [hk2, one_mul]
  -- Active near-surface bonds where `χ_S(e.1) ≠ 0 ∨ χ_S(e.2) ≠ 0`:
  let B_act := B_all.filter fun e => globalChiS R S e.1 ≠ 0 ∨ globalChiS R S e.2 ≠ 0
  let B_cold := C_cubes.biUnion
    (fun z_Q => Crude.nearSurfaceBonds d L I (cube q z_Q) (4 * ζ * R))
  have hact_sub_cold : B_act ⊆ B_cold := by
    intro e he
    obtain ⟨he_all, hchi⟩ := Finset.mem_filter.mp he
    obtain ⟨he1Ic, he2Ic, hadj, hu1, _, _⟩ := hφS_eq e he_all
    obtain ⟨z_Q, hz_surf, heQ⟩ := Finset.mem_biUnion.mp he_all
    have hx_cube : e.1 ∈ cube q z_Q :=
      (Crude.mem_crudeLayer_iff.mp (Finset.mem_filter.mp heQ).2).1
    have hx_not_hot : e.1 ∉ hotRegion q H_cubes := by
      intro hx_hot
      have hx7 : e.1 ∈ thicken d (7 * R) (hotRegion q H_cubes) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.1, hx_hot,
          by simp [GluePrice.torusMaxDist_self']; positivity⟩
      have hy7 : e.2 ∈ thicken d (7 * R) (hotRegion q H_cubes) := by
        have hxy1 : (torusMaxDist e.2 e.1 : ℝ) ≤ 1 := by
          exact_mod_cast GluePrice.torusMaxDist_le_one_of_adj hadj.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ e.2, e.1, hx_hot, by linarith⟩
      have hx0 := (globalChiS_eq_zero_of_near_hot hR0 q hI H_cubes
        (Finset.mem_compl.mp he1Ic) (hu1.trans (by linarith)) hx7).2
      have hu2_3 : GluePrice.rescaledDist R I e.2 ≤ 3 := by
        have hdiff := GluePrice.abs_rescaledDist_sub_le hR0 I e.2 e.1
        have h1 : (torusMaxDist e.2 e.1 : ℝ) / R ≤ 1 :=
          (div_le_one hR0).mpr ((show (torusMaxDist e.2 e.1 : ℝ) ≤ 1 by
            exact_mod_cast GluePrice.torusMaxDist_le_one_of_adj hadj.symm).trans (by linarith))
        linarith [(abs_le.mp hdiff).2]
      have hy0 := (globalChiS_eq_zero_of_near_hot hR0 q hI H_cubes
        (Finset.mem_compl.mp he2Ic) hu2_3 hy7).2
      exact hchi.elim (fun h => h hx0) (fun h => h hy0)
    have hz_cold : z_Q ∈ C_cubes :=
      mem_coldCubes_of_notMem_hotRegion hz_surf hx_cube hx_not_hot
    exact Finset.mem_biUnion.mpr ⟨z_Q, hz_cold, heQ⟩
  have hsum_act :
      (∑ e ∈ B_all, ∑ s : Fin 2, ∑ k : α,
        ‖(φS e.2 : ℂ) * G (e.2, s) k - (φS e.1 : ℂ) * G (e.1, s) k‖ ^ 2) =
      ∑ e ∈ B_act, ∑ s : Fin 2, ∑ k : α,
        ‖(globalChiS R S e.2 : ℂ) * G (e.2, s) k -
          (globalChiS R S e.1 : ℂ) * G (e.1, s) k‖ ^ 2 := by
    have hact_sub_all : B_act ⊆ B_all := Finset.filter_subset _ B_all
    rw [← Finset.sum_subset hact_sub_all]
    · refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨_, _, _, _, h1, h2⟩ := hφS_eq e (Finset.mem_filter.mp he).1
      simp_rw [h1, h2]
    · intro e he_all hnot_act
      obtain ⟨_, _, _, _, h1, h2⟩ := hφS_eq e he_all
      have hboth : globalChiS R S e.1 = 0 ∧ globalChiS R S e.2 = 0 := by
        have h := mt (fun h => Finset.mem_filter.mpr ⟨he_all, h⟩) hnot_act
        tauto
      simp [h1, h2, hboth.1, hboth.2]
  rw [hsum_act]
  -- Pointwise split on each `e ∈ B_act`:
  have hpt_split : ∀ e ∈ B_act,
      (∑ s : Fin 2, ∑ k : α,
        ‖(globalChiS R S e.2 : ℂ) * G (e.2, s) k -
          (globalChiS R S e.1 : ℂ) * G (e.1, s) k‖ ^ 2) ≤
      2 * (∑ s : Fin 2, ∑ k : α, ‖G (e.2, s) k - G (e.1, s) k‖ ^ 2) +
        ((9 * Real.pi ^ 2 / 2) / R ^ 2) * (∑ s : Fin 2, ∑ k : α, ‖G (e.2, s) k‖ ^ 2) := by
    intro e he
    obtain ⟨_, _, hadj, _, _, _⟩ := hφS_eq e (Finset.mem_filter.mp he).1
    have hc1 : |globalChiS R S e.1| ≤ 1 := by
      have hc := globalChiS_mem_Icc R S e.1
      exact abs_le.mpr ⟨by linarith [hc.1], hc.2⟩
    have hchi_sq := globalChiS_sub_sq_le_of_adj hR0 S hadj
    have hsk : ∀ s : Fin 2, ∀ k : α,
        ‖(globalChiS R S e.2 : ℂ) * G (e.2, s) k -
          (globalChiS R S e.1 : ℂ) * G (e.1, s) k‖ ^ 2 ≤
        2 * ‖G (e.2, s) k - G (e.1, s) k‖ ^ 2 +
          ((9 * Real.pi ^ 2 / 2) / R ^ 2) * ‖G (e.2, s) k‖ ^ 2 := by
      intro s k
      have hvec := norm_attenuated_sub_sq_le hc1 (G (e.1, s) k) (G (e.2, s) k)
        (c₂ := globalChiS R S e.2)
      simp only [Complex.real_smul] at hvec
      exact hvec.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hchi_sq (sq_nonneg _)))
    calc (∑ s : Fin 2, ∑ k : α, _)
        ≤ ∑ s : Fin 2, ∑ k : α,
            (2 * ‖G (e.2, s) k - G (e.1, s) k‖ ^ 2 +
              ((9 * Real.pi ^ 2 / 2) / R ^ 2) * ‖G (e.2, s) k‖ ^ 2) :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun k _ => hsk s k
      _ = _ := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine (Finset.sum_le_sum hpt_split).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- Pairwise disjointness of `coldCubes` near-surface bond sets and `5 ζ R` crude layers:
  have hB_disj : Set.PairwiseDisjoint (C_cubes : Set (Sites d L))
      (fun z_Q => Crude.nearSurfaceBonds d L I (cube q z_Q) (4 * ζ * R)) := by
    intro z₁ hz₁ z₂ hz₂ hne
    apply Finset.disjoint_left.mpr
    intro e he₁ he₂
    have hc₁ : z₁ ∈ corners d L q :=
      (Finset.mem_filter.mp (coldCubes_subset_surfaceCubes _ _ _ _ _ hz₁)).1
    have hc₂ : z₂ ∈ corners d L q :=
      (Finset.mem_filter.mp (coldCubes_subset_surfaceCubes _ _ _ _ _ hz₂)).1
    exact Finset.disjoint_left.mp
      (GluePrice.corners_cube_pairwiseDisjoint hq hdvd hc₁ hc₂ hne)
      (Crude.mem_crudeLayer_iff.mp (Finset.mem_filter.mp he₁).2).1
      (Crude.mem_crudeLayer_iff.mp (Finset.mem_filter.mp he₂).2).1
  have hL_disj : Set.PairwiseDisjoint (C_cubes : Set (Sites d L))
      (fun z_Q => Crude.crudeLayer d I (cube q z_Q) (5 * ζ * R)) := by
    intro z₁ hz₁ z₂ hz₂ hne
    apply Finset.disjoint_left.mpr
    intro z hzL₁ hzL₂
    have hc₁ : z₁ ∈ corners d L q :=
      (Finset.mem_filter.mp (coldCubes_subset_surfaceCubes _ _ _ _ _ hz₁)).1
    have hc₂ : z₂ ∈ corners d L q :=
      (Finset.mem_filter.mp (coldCubes_subset_surfaceCubes _ _ _ _ _ hz₂)).1
    exact Finset.disjoint_left.mp
      (GluePrice.corners_cube_pairwiseDisjoint hq hdvd hc₁ hc₂ hne)
      (Crude.mem_crudeLayer_iff.mp hzL₁).1
      (Crude.mem_crudeLayer_iff.mp hzL₂).1
  -- Term 1: `∑_{e ∈ B_act} grad1 ≤ ∑_{z_Q ∈ C_cubes} ∑_{e ∈ nearSurfaceBonds z_Q} grad1`:
  have hterm1 :
      2 * (∑ e ∈ B_act, ∑ s : Fin 2, ∑ k : α, ‖G (e.2, s) k - G (e.1, s) k‖ ^ 2) ≤
      ∑ z_Q ∈ C_cubes,
        2 * (∑ e ∈ Crude.nearSurfaceBonds d L I (cube q z_Q) (4 * ζ * R),
          ∑ s : Fin 2, ∑ k : α, ‖G (e.2, s) k - G (e.1, s) k‖ ^ 2) := by
    rw [← Finset.mul_sum, ← Finset.sum_biUnion hB_disj]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hact_sub_cold
        fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      zero_le_two
  -- Term 2: Whitney-kernel expansion + `whitney_support_cold_of_chiS_ne_zero`:
  let diagF (z : Sites d L) : ℝ := ∑ s : Fin 2, ((F * Fᴴ) (z, s) (z, s)).re
  have hdiagF_eq : ∀ z : Sites d L, diagF z = ∑ s : Fin 2, ∑ k : α, ‖F (z, s) k‖ ^ 2 := by
    intro z
    unfold diagF
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_apply, mul_comm, RCLike.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hdiagF_nn : ∀ z : Sites d L, 0 ≤ diagF z := fun z => by
    rw [hdiagF_eq z]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let L_cold := C_cubes.biUnion (fun z_Q => Crude.crudeLayer d I (cube q z_Q) (5 * ζ * R))
  have hG_mass_le : ∀ e ∈ B_act,
      (∑ s : Fin 2, ∑ k : α, ‖G (e.2, s) k‖ ^ 2) ≤
      ∑ z ∈ L_cold, Whitney.whitneyKernel d L ς kc Iᶜ e.2 z * diagF z := by
    intro e he
    obtain ⟨he_all, hchi⟩ := Finset.mem_filter.mp he
    obtain ⟨he1Ic, he2Ic, hadj, hu1, _, _⟩ := hφS_eq e he_all
    rw [Finset.sum_comm]
    have hk_le : ∀ k : α,
        (∑ s : Fin 2, ‖G (e.2, s) k‖ ^ 2) ≤
        ∑ z ∈ Iᶜ, Whitney.whitneyKernel d L ς kc Iᶜ e.2 z * (∑ s : Fin 2, ‖F (z, s) k‖ ^ 2) := by
      intro k
      have hsp := smoothedFactor_spinor_eq ς kc Iᶜ M F e.2 k
      have h1 : (∑ s : Fin 2, ‖G (e.2, s) k‖ ^ 2) = sq2 (fun s => G (e.2, s) k) := rfl
      rw [h1, hsp]
      refine (hM e.2 _).trans ?_
      -- Apply `Whitney.norm_whitneyS_sq_le` coordinatewise for `s : Fin 2`:
      unfold sq2
      have hcoord : ∀ s : Fin 2,
          ‖Whitney.whitneyS d L ς kc Iᶜ (fun y s' => F (y, s') k) e.2 s‖ ^ 2 ≤
          ∑ z ∈ Iᶜ, Whitney.whitneyKernel d L ς kc Iᶜ e.2 z * ‖F (z, s) k‖ ^ 2 := by
        intro s
        have happly : Whitney.whitneyS d L ς kc Iᶜ (fun y s' => F (y, s') k) e.2 s =
            Whitney.whitneyS d L ς kc Iᶜ (fun y => F (y, s) k) e.2 := by
          simp only [Whitney.whitneyS_eq_sum_kernel, Finset.sum_apply, Pi.smul_apply]
        rw [happly]
        simpa only [Whitney.whitneyS_eq_sum_kernel, smul_eq_mul] using
          Whitney.norm_whitneyS_sq_le (ς := ς) hL Iᶜ (fun y => F (y, s) k) e.2
      refine (Finset.sum_le_sum fun s _ => hcoord s).trans (le_of_eq ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    have hIc_sum : (∑ k : α, ∑ s : Fin 2, ‖G (e.2, s) k‖ ^ 2) ≤
        ∑ z ∈ Iᶜ, Whitney.whitneyKernel d L ς kc Iᶜ e.2 z * diagF z := by
      refine (Finset.sum_le_sum fun k _ => hk_le k).trans (le_of_eq ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm, ← hdiagF_eq z]
    refine hIc_sum.trans (le_of_eq ?_)
    have hL_sub_Ic : L_cold ⊆ Iᶜ := by
      intro z hz
      obtain ⟨_, _, hzQ⟩ := Finset.mem_biUnion.mp hz
      exact (Crude.one_le_torusDist_iff.mp (Crude.mem_crudeLayer_iff.mp hzQ).2.1).2
    symm
    refine Finset.sum_subset hL_sub_Ic fun z hzIc hz_not_cold => ?_
    by_cases hker : Whitney.whitneyKernel d L ς kc Iᶜ e.2 z = 0
    · rw [hker, zero_mul]
    · exfalso
      obtain ⟨_, hz_far5, hz1, hz5ζ⟩ :=
        whitney_support_cold_of_chiS_ne_zero hR hζ₀ hζ₁ hς₀ hς₁ hL hac q hI H_cubes
          he1Ic he2Ic hadj hu1 hchi hker
      have hz_notI : z ∉ I := Finset.mem_compl.mp hzIc
      have huz_10w : GluePrice.rescaledDist R I z ≤ 10 * w := by
        unfold GluePrice.rescaledDist
        rw [← htd_eq z]
        have h1 : (Whitney.torusDist I z : ℝ) / R ≤ 5 * ζ :=
          (div_le_iff₀ hR0).mpr hz5ζ
        linarith
      obtain ⟨z_Q', hz_Q'_surf, hz_cube', _⟩ :=
        mem_surfaceCubes_of_rescaledDist_le hq hdvd hR0 hI hloc hz_notI huz_10w
      have hz_not_hot : z ∉ hotRegion q H_cubes := fun hz_hot =>
        hz_far5 (Finset.mem_filter.mpr ⟨Finset.mem_univ z, z, hz_hot,
          by simp [GluePrice.torusMaxDist_self']; positivity⟩)
      have hz_Q'_cold : z_Q' ∈ C_cubes :=
        mem_coldCubes_of_notMem_hotRegion hz_Q'_surf hz_cube' hz_not_hot
      exact hz_not_cold (Finset.mem_biUnion.mpr ⟨z_Q', hz_Q'_cold,
        Crude.mem_crudeLayer_iff.mpr ⟨hz_cube', hz1, hz5ζ⟩⟩)
  have hker_sum_le : ∀ z ∈ L_cold,
      ∑ e ∈ B_act, Whitney.whitneyKernel d L ς kc Iᶜ e.2 z ≤ 2 * (d.toNat : ℝ) := by
    intro z hz
    have hzIc : z ∈ Iᶜ := by
      obtain ⟨_, _, hzQ⟩ := Finset.mem_biUnion.mp hz
      exact (Crude.one_le_torusDist_iff.mp (Crude.mem_crudeLayer_iff.mp hzQ).2.1).2
    have hB_sub_bonds : B_act ⊆ bonds d L Iᶜ := by
      intro e he
      obtain ⟨_, _, heQ⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
      exact (Finset.mem_filter.mp heQ).1
    calc ∑ e ∈ B_act, Whitney.whitneyKernel d L ς kc Iᶜ e.2 z
        ≤ ∑ e ∈ bonds d L Iᶜ, Whitney.whitneyKernel d L ς kc Iᶜ e.2 z :=
          Finset.sum_le_sum_of_subset_of_nonneg hB_sub_bonds
            fun e _ _ => Whitney.whitneyKernel_nonneg ς kc Iᶜ e.2 z
      _ ≤ (2 * (d.toNat : ℝ)) * ∑ y ∈ Iᶜ, Whitney.whitneyKernel d L ς kc Iᶜ y z :=
          Crude.sum_bonds_snd_le Iᶜ fun y _ => Whitney.whitneyKernel_nonneg ς kc Iᶜ y z
      _ = (2 * (d.toNat : ℝ)) * ∑ y ∈ Iᶜ, Whitney.whitneyKernel d L ς kc Iᶜ z y := by
          congr 1
          exact Finset.sum_congr rfl fun y _ => Whitney.whitneyKernel_comm ς kc Iᶜ y z
      _ = 2 * (d.toNat : ℝ) := by
          rw [Whitney.sum_whitneyKernel_eq_one hL hzIc, mul_one]
  have hterm2 :
      ((9 * Real.pi ^ 2 / 2) / R ^ 2) *
        (∑ e ∈ B_act, ∑ s : Fin 2, ∑ k : α, ‖G (e.2, s) k‖ ^ 2) ≤
      ∑ z_Q ∈ C_cubes,
        ((9 * (d.toNat : ℝ) * Real.pi ^ 2) / R ^ 2) *
          (∑ z ∈ Crude.crudeLayer d I (cube q z_Q) (5 * ζ * R), diagF z) := by
    have h1 : (∑ e ∈ B_act, ∑ s : Fin 2, ∑ k : α, ‖G (e.2, s) k‖ ^ 2) ≤
        ∑ z ∈ L_cold, (2 * (d.toNat : ℝ)) * diagF z := by
      refine (Finset.sum_le_sum hG_mass_le).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun z hz => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hker_sum_le z hz) (hdiagF_nn z)
    rw [← Finset.mul_sum] at h1 ⊢
    rw [← Finset.sum_biUnion hL_disj]
    calc ((9 * Real.pi ^ 2 / 2) / R ^ 2) *
          (∑ e ∈ B_act, ∑ s : Fin 2, ∑ k : α, ‖G (e.2, s) k‖ ^ 2)
        ≤ ((9 * Real.pi ^ 2 / 2) / R ^ 2) * ((2 * (d.toNat : ℝ)) * ∑ z ∈ L_cold, diagF z) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((9 * (d.toNat : ℝ) * Real.pi ^ 2) / R ^ 2) * ∑ z ∈ L_cold, diagF z := by ring
  refine (add_le_add hterm1 hterm2).trans (le_of_eq ?_)
  rw [← Finset.sum_add_distrib]

end AttenuatedNearSurface

/-! ## Section 4: Collar cell excess functional, `farHotCells` invariance, and `20 w` cell bounds -/

section CollarCellBounds

variable {d : Dim} {L : ℕ} [NeZero L]

lemma vecNorm_eq_euclidNorm3 (v : Fin 3 → ℝ) :
    GluePrice.vecNorm v = euclidNorm3 v := rfl

lemma unitDir_eq_unitVec3_of_pos (p : Fin 3 → ℝ) {v : Fin 3 → ℝ} (hv : 0 < euclidNorm3 v) :
    GluePrice.unitDir p v = unitVec3 v := by
  unfold GluePrice.unitDir unitVec3
  rw [vecNorm_eq_euclidNorm3, ite_eq_right hv.ne']

/-- Unmodified Section 13.2 non-full active cells (`¬ eFull`). -/
def origNonFullCells {R w : ℝ} (K : Cells d L R w) (η' : ℝ) (I : Region d L)
    (pair : Pair d L) : Finset (Sites d L) :=
  (activeCells K I).filter fun z_K => ¬ pair.eFull R η' Iᶜ (K.large z_K)

/-- Unmodified Section 13.2 non-full region `𝔑_orig`. -/
def origNonFullRegion {R w : ℝ} (K : Cells d L R w) (η' : ℝ) (I : Region d L)
    (pair : Pair d L) : Region d L :=
  (origNonFullCells K η' I pair).biUnion K.box

/-- Dimension-only sea partition gradient constant `12 + 8 * 6^d * 64²` of Section 13.3. -/
def seaThetaGradConst (d : Dim) : ℝ :=
  12 + 8 * (6 : ℝ) ^ d.toNat * (64 : ℝ) ^ 2

lemma seaThetaGradConst_pos (d : Dim) : 0 < seaThetaGradConst d := by
  unfold seaThetaGradConst; positivity

/-- Kept-hole smoothed kinetic-minus-chemical-potential contribution on
`Y_K = K.box z_K ∩ away d (4 * ζ * R) I`. -/
def cellHoleExcess {α : Type*} [Fintype α] {R w : ℝ} (K : Cells d L R w) (ζ μ : ℝ)
    (I : Region d L) (G : Matrix (Orb d L) α ℂ) (φ : Sites d L → ℝ)
    (z_K : Sites d L) : ℝ :=
  let Y_K := K.box z_K ∩ away d (4 * ζ * R) I
  smoothedGradEnergy d R Y_K (scalarSiteDiag d L φ * G) -
    μ * smoothedMass d Y_K (scalarSiteDiag d L φ * G)

/-- Section 13.3 sea local energy contribution on `E_K = K.box z_K ∩ Iᶜ`. -/
def cellSeaExcess {R w : ℝ} (K : Cells d L R w) (δ_sea ρ_cap : ℝ) (I : Region d L)
    (ψ₁ : Sites d L → ℝ) (n_turn : Sites d L → Fin 3 → ℝ) (z_K : Sites d L) : ℝ :=
  (∑ x ∈ K.box z_K ∩ Iᶜ,
    ((-exchangeDensity d.toNat + δ_sea) * (ψ₁ x) ^ 2 +
      ρ_cap * ∑ a : Fin d.toNat,
        let y := x + Pi.single a 1
        (R ^ 2 * (ψ₁ y - ψ₁ x) ^ 2 +
          (1 / 6 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
            (R ^ 2 * GluePrice.vecNormSq (n_turn y - n_turn x)) +
          (1 / 2 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
            (if 4 * w ≤ GluePrice.rescaledDist R I x ∧
                4 * w ≤ GluePrice.rescaledDist R I y
              then 0 else seaThetaGradConst d / w ^ 2)))) / R ^ d.toNat

/-- Section 13.2 exchange excess contribution on `E_K = K.box z_K ∩ Iᶜ`. -/
def cellExchangeExcess {R w : ℝ} (K : Cells d L R w) (l : ℕ) (I : Region d L)
    (𝒜 : Finset (Region d L)) (z_K : Sites d L) : ℝ :=
  let E_K := K.box z_K ∩ Iᶜ
  let A_tot := 𝒜.biUnion id
  exchangeDensity d.toNat * vol d R (E_K \ A_tot) +
    (4 * d.toReal / (l : ℝ)) * vol d R (E_K ∩ A_tot)

/-- Total Section 13.3–13.4 per-cell collar excess on `K.box z_K`. -/
def cellCollarExcess {α : Type*} [Fintype α] {R w : ℝ} (K : Cells d L R w)
    (l : ℕ) (ζ μ δ_sea ρ_cap : ℝ) (I : Region d L)
    (G : Matrix (Orb d L) α ℂ) (φ ψ₁ : Sites d L → ℝ)
    (n_turn : Sites d L → Fin 3 → ℝ) (𝒜 : Finset (Region d L))
    (z_K : Sites d L) : ℝ :=
  cellHoleExcess K ζ μ I G φ z_K +
    cellSeaExcess K δ_sea ρ_cap I ψ₁ n_turn z_K +
    cellExchangeExcess K l I 𝒜 z_K

lemma scalarSiteDiag_mul_apply {α : Type*} (φ : Sites d L → ℝ)
    (G : Matrix (Orb d L) α ℂ) (x : Sites d L) (s : Fin 2) (k : α) :
    (scalarSiteDiag d L φ * G) (x, s) k = (φ x : ℂ) * G (x, s) k := by
  simp only [scalarSiteDiag, Matrix.diagonal_mul]

/-- Exact local congruence of `cellCollarExcess` whenever `(φ, ψ₁)` agree on `K.box z_K` and
its `1`-step neighbors and `𝒜` has identical intersection with `K.box z_K ∩ Iᶜ`. -/
lemma cellCollarExcess_congr {α : Type*} [Fintype α] {R w : ℝ} (K : Cells d L R w)
    (l : ℕ) (ζ μ δ_sea ρ_cap : ℝ) (I : Region d L)
    (G : Matrix (Orb d L) α ℂ) (φ₁ φ₂ ψ₁ ψ₂ : Sites d L → ℝ)
    (n_turn : Sites d L → Fin 3 → ℝ) (𝒜₁ 𝒜₂ : Finset (Region d L))
    (z_K : Sites d L)
    (hφ : ∀ x ∈ thicken d 1 (K.box z_K), φ₁ x = φ₂ x)
    (hψ : ∀ x ∈ thicken d 1 (K.box z_K), ψ₁ x = ψ₂ x)
    (h𝒜 : (K.box z_K ∩ Iᶜ) ∩ 𝒜₁.biUnion id = (K.box z_K ∩ Iᶜ) ∩ 𝒜₂.biUnion id) :
    cellCollarExcess K l ζ μ δ_sea ρ_cap I G φ₁ ψ₁ n_turn 𝒜₁ z_K =
      cellCollarExcess K l ζ μ δ_sea ρ_cap I G φ₂ ψ₂ n_turn 𝒜₂ z_K := by
  have hmem0 : ∀ x ∈ K.box z_K, x ∈ thicken d 1 (K.box z_K) := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, x, hx,
      by simp [GluePrice.torusMaxDist_self']⟩
  have hmem1 : ∀ x ∈ K.box z_K, ∀ a : Fin d.toNat,
      x + Pi.single a 1 ∈ thicken d 1 (K.box z_K) := fun x hx a =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, by
      rw [GluePrice.torusMaxDist_comm']
      exact_mod_cast GluePrice.torusMaxDist_add_single_le_one x a⟩
  have hhole : cellHoleExcess K ζ μ I G φ₁ z_K = cellHoleExcess K ζ μ I G φ₂ z_K := by
    unfold cellHoleExcess smoothedGradEnergy smoothedMass
    refine congr_arg₂ (· - ·) (congr_arg (R ^ 2 * ·) ?_) (congr_arg (μ * ·) ?_)
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x hx => ?_
      have hxK := (Finset.mem_inter.mp hx).1
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => ?_
      rw [scalarSiteDiag_mul_apply, scalarSiteDiag_mul_apply,
        scalarSiteDiag_mul_apply, scalarSiteDiag_mul_apply,
        hφ x (hmem0 x hxK), hφ (x + Pi.single a 1) (hmem1 x hxK a)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hxK := (Finset.mem_inter.mp hx).1
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => ?_
      rw [scalarSiteDiag_mul_apply, scalarSiteDiag_mul_apply, hφ x (hmem0 x hxK)]
  have hsea : cellSeaExcess K δ_sea ρ_cap I ψ₁ n_turn z_K =
      cellSeaExcess K δ_sea ρ_cap I ψ₂ n_turn z_K := by
    unfold cellSeaExcess
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxK := (Finset.mem_inter.mp hx).1
    rw [hψ x (hmem0 x hxK)]
    congr 2
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [hψ (x + Pi.single a 1) (hmem1 x hxK a)]
  have hex : cellExchangeExcess K l I 𝒜₁ z_K = cellExchangeExcess K l I 𝒜₂ z_K := by
    unfold cellExchangeExcess
    have hsdiff : (K.box z_K ∩ Iᶜ) \ 𝒜₁.biUnion id = (K.box z_K ∩ Iᶜ) \ 𝒜₂.biUnion id := by
      ext x
      have hiff := Finset.ext_iff.mp h𝒜 x
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hiff ⊢
      tauto
    dsimp only
    rw [hsdiff, h𝒜]
  unfold cellCollarExcess
  rw [hhole, hsea, hex]

/-- **Exact invariance of `cellCollarExcess` on `farHotCells` (distance `> 20 w`)**:
every active cell at distance `> 20 w` from `hotRegion` has identical Section 14.2 and
Section 13 cell collar excess. -/
theorem farHotCell_collarExcess_eq {α : Type*} [Fintype α]
    {R w : ℝ} (hR : 1 ≤ R) (hw : 1 ≤ w)
    (K : Cells d L R w) (l q : ℕ) (ζ μ δ_sea ρ_cap : ℝ) (p_dir : Fin 3 → ℝ)
    (I 𝔑_orig : Region d L) (n₁ n_turn : Sites d L → Fin 3 → ℝ)
    (G : Matrix (Orb d L) α ℂ) (H_cubes : Finset (Sites d L))
    (P_cells : Finset (Region d L))
    (hdiam : ∀ D ∈ P_cells, ∀ u ∈ D, ∀ v ∈ D, (torusMaxDist u v : ℝ) ≤ 2 * w * R)
    {z_K : Sites d L} (hz_K : z_K ∈ farHotCells K q I H_cubes) :
    let 𝔑_hot := hotNonFullRegion K q I 𝔑_orig H_cubes
    cellCollarExcess K l ζ μ δ_sea ρ_cap I G
        (hotKeepWeight K q I 𝔑_orig H_cubes)
        (hotSeaWeightOne K q p_dir I 𝔑_orig n₁ H_cubes)
        n_turn (antiferroCells R w I 𝔑_hot P_cells) z_K =
      cellCollarExcess K l ζ μ δ_sea ρ_cap I G
        (GluePrice.keepWeight R w I 𝔑_orig)
        (GluePrice.seaWeightOne R w p_dir I 𝔑_orig n₁)
        n_turn (antiferroCells R w I 𝔑_orig P_cells) z_K := by
  intro 𝔑_hot
  have hth_sub : thicken d 1 (K.box z_K) ⊆ thicken d (2 * R) (K.box z_K) := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, u, hu, hxu.trans (by linarith)⟩
  apply cellCollarExcess_congr
  · intro x hx
    have hfar := notMem_thicken_15w_of_farHotCell hR hw K q I H_cubes hz_K (hth_sub hx)
    exact (hotWeights_eq_of_far_hot hR hw K q p_dir I 𝔑_orig n₁ I 𝔑_orig n₁ H_cubes hfar).1
  · intro x hx
    have hfar := notMem_thicken_15w_of_farHotCell hR hw K q I H_cubes hz_K (hth_sub hx)
    exact (hotWeights_eq_of_far_hot hR hw K q p_dir I 𝔑_orig n₁ I 𝔑_orig n₁ H_cubes hfar).2.1
  · ext x
    simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq]
    refine and_congr_right fun ⟨hxK, _⟩ => ⟨?_, ?_⟩
    · rintro ⟨D, hD, hxD⟩
      have hDP : D ∈ P_cells := (Finset.mem_filter.mp hD).1
      have hiff := (antiferroCells_mono_and_far_eq hR hw K q I 𝔑_orig H_cubes P_cells).2
        z_K hz_K D hDP ⟨x, Finset.mem_inter.mpr ⟨hxD, hxK⟩⟩ (hdiam D hDP)
      exact ⟨D, hiff.mp hD, hxD⟩
    · rintro ⟨D, hD, hxD⟩
      exact ⟨D, (antiferroCells_mono_and_far_eq hR hw K q I 𝔑_orig H_cubes P_cells).1 hD, hxD⟩

/-- **Exact invariance of `cellCollarExcess` on inactive deep cells (`z_K ∉ activeCells K I`)**:
when `1 ≤ R` and `2 ≤ w`, every exterior site in `K.box z_K` and each of its neighbors has
`u ≥ 4 w + 1`, so `hotKeepWeight = keepWeight = 0`, `hotSeaWeightOne = seaWeightOne = 1`, and
no `antiferroCells` (`u ≤ 4 w - 1`) meet `K.box z_K`. -/
theorem deepCell_collarExcess_eq {α : Type*} [Fintype α]
    {R w : ℝ} (hR : 1 ≤ R) (hw : 2 ≤ w)
    (K : Cells d L R w) (l q : ℕ) {ζ : ℝ} (hζ : 0 < ζ) (μ δ_sea ρ_cap : ℝ) (p_dir : Fin 3 → ℝ)
    (I 𝔑_orig : Region d L) (n₁ n_turn : Sites d L → Fin 3 → ℝ)
    (G : Matrix (Orb d L) α ℂ) (H_cubes : Finset (Sites d L))
    (P_cells : Finset (Region d L))
    {z_K : Sites d L} (hz_orig : z_K ∈ K.origins) (hz_not_act : z_K ∉ activeCells K I) :
    let 𝔑_hot := hotNonFullRegion K q I 𝔑_orig H_cubes
    cellCollarExcess K l ζ μ δ_sea ρ_cap I G
        (hotKeepWeight K q I 𝔑_orig H_cubes)
        (hotSeaWeightOne K q p_dir I 𝔑_orig n₁ H_cubes)
        n_turn (antiferroCells R w I 𝔑_hot P_cells) z_K =
      cellCollarExcess K l ζ μ δ_sea ρ_cap I G
        (GluePrice.keepWeight R w I 𝔑_orig)
        (GluePrice.seaWeightOne R w p_dir I 𝔑_orig n₁)
        n_turn (antiferroCells R w I 𝔑_orig P_cells) z_K := by
  intro 𝔑_hot
  have hR0 : 0 < R := by linarith
  have hw0 : 0 < w := by linarith
  have hbox_deep : ∀ u ∈ K.box z_K, u ∉ I → 5 * w < GluePrice.rescaledDist R I u := by
    intro u huK huI
    by_contra hle
    push Not at hle
    exact hz_not_act (Finset.mem_filter.mpr ⟨hz_orig, u, huK, huI, hle⟩)
  have hstep_deep : ∀ u ∈ K.box z_K, u ∉ I → ∀ y : Sites d L,
      torusMaxDist u y ≤ 1 → 4 * w + 1 ≤ GluePrice.rescaledDist R I y := by
    intro u huK huI y huy
    have hu5 := hbox_deep u huK huI
    have hdiff := GluePrice.abs_rescaledDist_sub_le hR0 I y u
    rw [GluePrice.torusMaxDist_comm' y u] at hdiff
    have h1R : (torusMaxDist u y : ℝ) / R ≤ 1 :=
      (div_le_one hR0).mpr ((show (torusMaxDist u y : ℝ) ≤ 1 by exact_mod_cast huy).trans hR)
    linarith [(abs_le.mp hdiff).1]
  have hY_notI : ∀ x ∈ K.box z_K ∩ away d (4 * ζ * R) I, x ∉ I := by
    intro x hx hxI
    have h := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2 x hxI
    rw [GluePrice.torusMaxDist_self', Nat.cast_zero] at h
    nlinarith
  have hhole : cellHoleExcess K ζ μ I G (hotKeepWeight K q I 𝔑_orig H_cubes) z_K =
      cellHoleExcess K ζ μ I G (GluePrice.keepWeight R w I 𝔑_orig) z_K := by
    unfold cellHoleExcess smoothedGradEnergy smoothedMass
    refine congr_arg₂ (· - ·) (congr_arg (R ^ 2 * ·) ?_) (congr_arg (μ * ·) ?_)
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x hx => ?_
      have hxK := (Finset.mem_inter.mp hx).1
      have hxI := hY_notI x hx
      have hd0 := hotWeights_deep_exterior hw0 K q p_dir I 𝔑_orig n₁ I 𝔑_orig n₁ H_cubes
        (hstep_deep x hxK hxI x (by simp [GluePrice.torusMaxDist_self']))
      have hd1 := hotWeights_deep_exterior hw0 K q p_dir I 𝔑_orig n₁ I 𝔑_orig n₁ H_cubes
        (hstep_deep x hxK hxI (x + Pi.single a 1) (GluePrice.torusMaxDist_add_single_le_one x a))
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => ?_
      rw [scalarSiteDiag_mul_apply, scalarSiteDiag_mul_apply,
        scalarSiteDiag_mul_apply, scalarSiteDiag_mul_apply,
        hd0.1, hd0.2.1, hd1.1, hd1.2.1]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hxK := (Finset.mem_inter.mp hx).1
      have hxI := hY_notI x hx
      have hd0 := hotWeights_deep_exterior hw0 K q p_dir I 𝔑_orig n₁ I 𝔑_orig n₁ H_cubes
        (hstep_deep x hxK hxI x (by simp [GluePrice.torusMaxDist_self']))
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => ?_
      rw [scalarSiteDiag_mul_apply, scalarSiteDiag_mul_apply, hd0.1, hd0.2.1]
  have hsea : cellSeaExcess K δ_sea ρ_cap I
        (hotSeaWeightOne K q p_dir I 𝔑_orig n₁ H_cubes) n_turn z_K =
      cellSeaExcess K δ_sea ρ_cap I
        (GluePrice.seaWeightOne R w p_dir I 𝔑_orig n₁) n_turn z_K := by
    unfold cellSeaExcess
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hxK, hxIc⟩ := Finset.mem_inter.mp hx
    have hxI := Finset.mem_compl.mp hxIc
    have hd0 := hotWeights_deep_exterior hw0 K q p_dir I 𝔑_orig n₁ I 𝔑_orig n₁ H_cubes
      (hstep_deep x hxK hxI x (by simp [GluePrice.torusMaxDist_self']))
    rw [hd0.2.2.1, hd0.2.2.2.1]
    congr 2
    refine Finset.sum_congr rfl fun a _ => ?_
    have hd1 := hotWeights_deep_exterior hw0 K q p_dir I 𝔑_orig n₁ I 𝔑_orig n₁ H_cubes
      (hstep_deep x hxK hxI (x + Pi.single a 1) (GluePrice.torusMaxDist_add_single_le_one x a))
    dsimp only
    rw [hd1.2.2.1, hd1.2.2.2.1]
  have hex_empty : ∀ 𝔑 : Region d L,
      (K.box z_K ∩ Iᶜ) ∩ (antiferroCells R w I 𝔑 P_cells).biUnion id = ∅ := by
    intro 𝔑
    ext x
    simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hxK, hxIc⟩, D, hD, hxD⟩
    have hx_th : x ∈ thicken d 2 D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, x, hxD,
        by simp [GluePrice.torusMaxDist_self']⟩
    have hx_shell := (Finset.mem_filter.mp (Finset.mem_inter.mp ((Finset.mem_filter.mp hD).2.2 hx_th)).2).2.2
    have hu5 := hbox_deep x hxK (Finset.mem_compl.mp hxIc)
    linarith
  have hex : cellExchangeExcess K l I (antiferroCells R w I 𝔑_hot P_cells) z_K =
      cellExchangeExcess K l I (antiferroCells R w I 𝔑_orig P_cells) z_K := by
    unfold cellExchangeExcess
    dsimp only
    have hs1 : (K.box z_K ∩ Iᶜ) \ (antiferroCells R w I 𝔑_hot P_cells).biUnion id =
        K.box z_K ∩ Iᶜ := by
      rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_iff_inter_eq_empty]
      exact hex_empty 𝔑_hot
    have hs2 : (K.box z_K ∩ Iᶜ) \ (antiferroCells R w I 𝔑_orig P_cells).biUnion id =
        K.box z_K ∩ Iᶜ := by
      rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_iff_inter_eq_empty]
      exact hex_empty 𝔑_orig
    rw [hs1, hs2, hex_empty 𝔑_hot, hex_empty 𝔑_orig]
  unfold cellCollarExcess
  rw [hhole, hsea, hex]

/-- **Total cell-sum collapse to `nearHotCells`**:
summing `cellCollarExcess` over all `K.origins`, the modified Section 14.2 sum equals the
unmodified Section 13 sum over `farHotCells` and inactive deep cells plus the modified sum
over `nearHotCells` alone! -/
theorem sum_origins_collarExcess_split {α : Type*} [Fintype α]
    {R w : ℝ} (hR : 1 ≤ R) (hw : 2 ≤ w)
    (K : Cells d L R w) (l q : ℕ) {ζ : ℝ} (hζ : 0 < ζ) (μ δ_sea ρ_cap : ℝ) (p_dir : Fin 3 → ℝ)
    (I 𝔑_orig : Region d L) (n₁ n_turn : Sites d L → Fin 3 → ℝ)
    (G : Matrix (Orb d L) α ℂ) (H_cubes : Finset (Sites d L))
    (P_cells : Finset (Region d L))
    (hdiam : ∀ D ∈ P_cells, ∀ u ∈ D, ∀ v ∈ D, (torusMaxDist u v : ℝ) ≤ 2 * w * R) :
    let 𝔑_hot := hotNonFullRegion K q I 𝔑_orig H_cubes
    let F_hot := cellCollarExcess K l ζ μ δ_sea ρ_cap I G
      (hotKeepWeight K q I 𝔑_orig H_cubes)
      (hotSeaWeightOne K q p_dir I 𝔑_orig n₁ H_cubes)
      n_turn (antiferroCells R w I 𝔑_hot P_cells)
    let F_orig := cellCollarExcess K l ζ μ δ_sea ρ_cap I G
      (GluePrice.keepWeight R w I 𝔑_orig)
      (GluePrice.seaWeightOne R w p_dir I 𝔑_orig n₁)
      n_turn (antiferroCells R w I 𝔑_orig P_cells)
    ∑ z_K ∈ K.origins, F_hot z_K =
      (∑ z_K ∈ K.origins \ nearHotCells K q I H_cubes, F_orig z_K) +
        ∑ z_K ∈ nearHotCells K q I H_cubes, F_hot z_K := by
  intro 𝔑_hot F_hot F_orig
  have hnear_sub : nearHotCells K q I H_cubes ⊆ K.origins :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  rw [← Finset.sum_sdiff hnear_sub]
  refine congr_arg (· + ∑ z_K ∈ nearHotCells K q I H_cubes, F_hot z_K) ?_
  refine Finset.sum_congr rfl fun z_K hz => ?_
  obtain ⟨hz_orig, hz_not_near⟩ := Finset.mem_sdiff.mp hz
  by_cases hz_act : z_K ∈ activeCells K I
  · have hz_far : z_K ∈ farHotCells K q I H_cubes := by
      have hunion : z_K ∈ nearHotCells K q I H_cubes ∪ farHotCells K q I H_cubes := by
        rwa [nearHotCells_union_farHotCells]
      exact (Finset.mem_union.mp hunion).resolve_left hz_not_near
    exact farHotCell_collarExcess_eq hR (by linarith) K l q ζ μ δ_sea ρ_cap p_dir
      I 𝔑_orig n₁ n_turn G H_cubes P_cells hdiam hz_far
  · exact deepCell_collarExcess_eq hR hw K l q hζ μ δ_sea ρ_cap p_dir
      I 𝔑_orig n₁ n_turn G H_cubes P_cells hz_orig hz_act

/-- Explicit dimension-only constant bounding sea + exchange excess per cell `K.box z_K ⊆ 𝔑`. -/
def nonFullSeaExConst (d : Dim) : ℝ :=
  4 + 16 * (d.toNat : ℝ) +
    30 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat *
      (1 + 27 * (d.toNat : ℝ) * (1 + seaThetaGradConst d) + 6 * (d.toNat : ℝ))

lemma nonFullSeaExConst_pos (d : Dim) : 0 < nonFullSeaExConst d := by
  have hd : 0 < (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toNat]
  have hs := seaThetaGradConst_pos d
  unfold nonFullSeaExConst; positivity

private def nonFullTransConst (d : Dim) : ℝ :=
  1 + 27 * (d.toNat : ℝ) * (1 + seaThetaGradConst d) + 6 * (d.toNat : ℝ)

private lemma nonFullTransConst_pos (d : Dim) : 0 < nonFullTransConst d := by
  have hd : 0 < (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toNat]
  have hs := seaThetaGradConst_pos d
  unfold nonFullTransConst; positivity

private def seaAxisTerm (d : Dim) {L : ℕ} [NeZero L] (R w : ℝ) (I : Region d L)
    (ψ₁ : Sites d L → ℝ) (n_turn : Sites d L → Fin 3 → ℝ)
    (x : Sites d L) (a : Fin d.toNat) : ℝ :=
  let y := x + Pi.single a 1
  R ^ 2 * (ψ₁ y - ψ₁ x) ^ 2 +
    (1 / 6 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
      (R ^ 2 * GluePrice.vecNormSq (n_turn y - n_turn x)) +
    (1 / 2 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
      (if 4 * w ≤ GluePrice.rescaledDist R I x ∧
          4 * w ≤ GluePrice.rescaledDist R I y
        then 0 else seaThetaGradConst d / w ^ 2)

private lemma nonFullBox_sea_add_exchange_pt_le
    {l : ℕ} (hl : 1 ≤ l)
    {R w δ_sea ρ_cap : ℝ} (hR : 2 ≤ R) (hw : 4 ≤ w)
    (hlR : (2 * (l : ℝ) + 4) / R ≤ 1)
    (_hδ_nn : 0 ≤ δ_sea) (hδ_le : δ_sea ≤ 1)
    (hρ_nn : 0 ≤ ρ_cap) (hρ_le : ρ_cap ≤ 27)
    (K : Cells d L R w) {χ_sea : Spinor} (hχ_sea : sq2 χ_sea = 1)
    {I 𝔑 : Region d L}
    {n' : Sites d L → Fin 3 → ℝ} (hn' : ∀ x, GluePrice.vecNormSq (n' x) = 1)
    {P_cells : Finset (Region d L)}
    (hP_cover : ∀ x : Sites d L, ∃ D ∈ P_cells, x ∈ D)
    (hP_diam : ∀ D ∈ P_cells, ∀ u ∈ D, ∀ v ∈ D, torusMaxDist u v ≤ 2 * l + 2)
    {z_K : Sites d L} (hbox_sub : K.box z_K ⊆ 𝔑)
    {x : Sites d L} (hxEK : x ∈ K.box z_K ∩ Iᶜ) :
    let p_dir := blochVec χ_sea
    let ψ₁ := GluePrice.seaWeightOne R w p_dir I 𝔑 n'
    let n_turn := GluePrice.turnedDirOne R w χ_sea I n'
    let A_tot := (antiferroCells R w I 𝔑 P_cells).biUnion id
    let S_near : Finset (Sites d L) := (K.box z_K).filter fun u =>
      u ∉ I ∧ 0 ≤ GluePrice.rescaledDist R I u ∧ GluePrice.rescaledDist R I u ≤ 4
    let S_trans : Finset (Sites d L) := (K.box z_K).filter fun u =>
      u ∉ I ∧ 4 * w - 2 ≤ GluePrice.rescaledDist R I u ∧ GluePrice.rescaledDist R I u ≤ 4 * w + 2
    ((-exchangeDensity d.toNat + δ_sea) * (ψ₁ x) ^ 2 +
      ρ_cap * ∑ a : Fin d.toNat, seaAxisTerm d R w I ψ₁ n_turn x a) +
      (if x ∈ A_tot then 4 * d.toReal / (l : ℝ) else exchangeDensity d.toNat) ≤
    δ_sea + (4 * d.toReal / (l : ℝ)) +
      (if x ∈ cellFaceShell K 2 z_K then 6 * (d.toNat : ℝ) else 0) +
      (if x ∈ S_near then nonFullTransConst d else 0) +
      (if x ∈ S_trans then nonFullTransConst d else 0) := by
  intro p_dir ψ₁ n_turn A_tot S_near S_trans
  have hR0 : 0 < R := by linarith
  have hw0 : 0 < w := by linarith
  have ha_pos := Sec1.exchangeDensity_pos d
  have ha_le : exchangeDensity d.toNat ≤ 2 * (d.toNat : ℝ) := by
    have h := Sec1.exchangeDensity_le_two_dim d
    have hd_eq : d.toReal = (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
    linarith
  have hxK := (Finset.mem_inter.mp hxEK).1
  have hx_notI := Finset.mem_compl.mp (Finset.mem_inter.mp hxEK).2
  have hψ₁_eq : ∀ z : Sites d L, torusMaxDist x z ≤ 1 →
      ψ₁ z = GluePrice.ramp01 (GluePrice.rescaledDist R I z - 4 * w) := by
    intro z hxz
    have hzxR : (torusMaxDist z x : ℝ) ≤ R := by
      rw [GluePrice.torusMaxDist_comm']
      exact (show (torusMaxDist x z : ℝ) ≤ 1 by exact_mod_cast hxz).trans (by linarith)
    have hg0 : GluePrice.gWeight R 𝔑 z = 0 :=
      GluePrice.gWeight_eq_zero_of_near hR0 (hbox_sub hxK) hzxR
    change GluePrice.seaWeightOne R w p_dir I 𝔑 n' z = _
    rw [GluePrice.seaWeightOne_eq_max hw0, hg0, mul_zero, zero_mul,
      max_eq_right (GluePrice.ramp01_mem_Icc _).1]
  have hC_trans_nn : 0 ≤ nonFullTransConst d := (nonFullTransConst_pos d).le
  have h4dl_nn : 0 ≤ 4 * d.toReal / (l : ℝ) := by
    have := Sec1.dim_toReal_pos d; positivity
  have hface_nn : 0 ≤ (if x ∈ cellFaceShell K 2 z_K then 6 * (d.toNat : ℝ) else 0) := by
    split_ifs <;> positivity
  have hnear_nn : 0 ≤ (if x ∈ S_near then nonFullTransConst d else 0) := by
    split_ifs <;> linarith
  have htrans_nn : 0 ≤ (if x ∈ S_trans then nonFullTransConst d else 0) := by
    split_ifs <;> linarith
  have hex_le_6d : (if x ∈ A_tot then 4 * d.toReal / (l : ℝ) else exchangeDensity d.toNat) ≤
      6 * (d.toNat : ℝ) := by
    have hd_eq : d.toReal = (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
    split_ifs
    · rw [hd_eq]
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      have hdiv : 4 * (d.toNat : ℝ) / (l : ℝ) ≤ 4 * (d.toNat : ℝ) :=
        div_le_self (by positivity) hl1
      linarith [show (0 : ℝ) ≤ (d.toNat : ℝ) by positivity]
    · linarith [show (0 : ℝ) ≤ (d.toNat : ℝ) by positivity]
  by_cases h1 : 4 * w + 2 ≤ GluePrice.rescaledDist R I x
  · -- Case 1 (`u(x) ≥ 4 w + 2`):
    have hψx : ψ₁ x = 1 := by
      rw [hψ₁_eq x (by simp [GluePrice.torusMaxDist_self'])]
      exact GluePrice.ramp01_of_one_le (by linarith)
    have hntx : n_turn x = blochVec χ_sea :=
      GluePrice.turnedDirOne_of_three_w_le hw0 hχ_sea hn' (by linarith)
    have hgrad0 : ∑ a : Fin d.toNat, seaAxisTerm d R w I ψ₁ n_turn x a = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      let y := x + Pi.single a 1
      have hxy : torusMaxDist x y ≤ 1 := GluePrice.torusMaxDist_add_single_le_one x a
      have hdu := GluePrice.abs_rescaledDist_sub_le hR0 I y x
      rw [GluePrice.torusMaxDist_comm' y x] at hdu
      have h1R : (torusMaxDist x y : ℝ) / R ≤ 1 :=
        (div_le_one hR0).mpr ((show (torusMaxDist x y : ℝ) ≤ 1 by exact_mod_cast hxy).trans (by linarith))
      have huy : 4 * w + 1 ≤ GluePrice.rescaledDist R I y := by linarith [(abs_le.mp hdu).1]
      have hψy : ψ₁ y = 1 := by
        rw [hψ₁_eq y hxy]
        exact GluePrice.ramp01_of_one_le (by linarith)
      have hnty : n_turn y = blochVec χ_sea :=
        GluePrice.turnedDirOne_of_three_w_le hw0 hχ_sea hn' (by linarith)
      have h4w : 4 * w ≤ GluePrice.rescaledDist R I x ∧ 4 * w ≤ GluePrice.rescaledDist R I y :=
        ⟨by linarith, by linarith⟩
      unfold seaAxisTerm
      change R ^ 2 * (ψ₁ y - ψ₁ x) ^ 2 +
          (1 / 6 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
            (R ^ 2 * GluePrice.vecNormSq (n_turn y - n_turn x)) +
          (1 / 2 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
            (if 4 * w ≤ GluePrice.rescaledDist R I x ∧ 4 * w ≤ GluePrice.rescaledDist R I y
              then 0 else seaThetaGradConst d / w ^ 2) = 0
      rw [hψx, hψy, hntx, hnty, ite_eq_left h4w, sub_self]
      simp [GluePrice.vecNormSq]
    have hx_not_A : x ∉ A_tot := by
      intro hxA
      obtain ⟨D, hD, hxD⟩ := Finset.mem_biUnion.mp hxA
      have hx_th : x ∈ thicken d 2 D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, x, hxD,
          by simp [GluePrice.torusMaxDist_self']⟩
      have hu_hi := (Finset.mem_filter.mp (Finset.mem_inter.mp ((Finset.mem_filter.mp hD).2.2 hx_th)).2).2.2
      linarith
    rw [hgrad0, hψx, ite_eq_right hx_not_A]
    linarith
  · push Not at h1
    by_cases h2 : 4 * w - 2 < GluePrice.rescaledDist R I x
    · -- Case 2 (`4 w - 2 < u(x) < 4 w + 2`):
      have hmem_t : x ∈ S_trans := Finset.mem_filter.mpr ⟨hxK, hx_notI, h2.le, h1.le⟩
      rw [ite_eq_left hmem_t]
      have hψx := GluePrice.seaWeightOne_mem_Icc R w p_dir I 𝔑 n' x
      have hψx_sq : (ψ₁ x) ^ 2 ≤ 1 := by nlinarith [hψx.1, hψx.2]
      have hbulk : (-exchangeDensity d.toNat + δ_sea) * (ψ₁ x) ^ 2 ≤ 1 := by
        have : (-exchangeDensity d.toNat + δ_sea) * (ψ₁ x) ^ 2 ≤ δ_sea * (ψ₁ x) ^ 2 := by
          nlinarith [ha_pos, sq_nonneg (ψ₁ x)]
        nlinarith
      have hntx : n_turn x = blochVec χ_sea :=
        GluePrice.turnedDirOne_of_three_w_le hw0 hχ_sea hn' (by linarith)
      have haxis : ∀ a : Fin d.toNat,
          seaAxisTerm d R w I ψ₁ n_turn x a ≤ 1 + seaThetaGradConst d := by
        intro a
        let y := x + Pi.single a 1
        have hxy : torusMaxDist x y ≤ 1 := GluePrice.torusMaxDist_add_single_le_one x a
        have hdu := GluePrice.abs_rescaledDist_sub_le hR0 I y x
        rw [GluePrice.torusMaxDist_comm' y x] at hdu
        have hxyR : (torusMaxDist x y : ℝ) ≤ 1 := by exact_mod_cast hxy
        have hdu1 : |GluePrice.rescaledDist R I y - GluePrice.rescaledDist R I x| ≤ 1 / R :=
          hdu.trans (div_le_div_of_nonneg_right hxyR hR0.le)
        have h1R : 1 / R ≤ 1 := (div_le_one hR0).mpr (by linarith)
        have huy_3w : 3 * w ≤ GluePrice.rescaledDist R I y := by
          linarith [(abs_le.mp hdu1).1]
        have hnty : n_turn y = blochVec χ_sea :=
          GluePrice.turnedDirOne_of_three_w_le hw0 hχ_sea hn' huy_3w
        have hψ_diff : R * |ψ₁ y - ψ₁ x| ≤ 1 := by
          rw [hψ₁_eq y hxy, hψ₁_eq x (by simp [GluePrice.torusMaxDist_self'])]
          have hr := GluePrice.abs_ramp01_sub_le
            (GluePrice.rescaledDist R I y - 4 * w) (GluePrice.rescaledDist R I x - 4 * w)
          have hsub : (GluePrice.rescaledDist R I y - 4 * w) -
              (GluePrice.rescaledDist R I x - 4 * w) =
              GluePrice.rescaledDist R I y - GluePrice.rescaledDist R I x := by ring
          rw [hsub] at hr
          calc R * |GluePrice.ramp01 (GluePrice.rescaledDist R I y - 4 * w) -
                  GluePrice.ramp01 (GluePrice.rescaledDist R I x - 4 * w)|
              ≤ R * (1 / R) := mul_le_mul_of_nonneg_left (hr.trans hdu1) hR0.le
            _ = 1 := mul_div_cancel₀ 1 hR0.ne'
        have hψ_diff_sq : R ^ 2 * (ψ₁ y - ψ₁ x) ^ 2 ≤ 1 := by
          have hp := pow_le_pow_left₀ (by positivity) hψ_diff 2
          simpa [mul_pow, sq_abs] using hp
        have hψy := GluePrice.seaWeightOne_mem_Icc R w p_dir I 𝔑 n' y
        have hψy_sq : (ψ₁ y) ^ 2 ≤ 1 := by nlinarith [hψy.1, hψy.2]
        have hth_le : (if 4 * w ≤ GluePrice.rescaledDist R I x ∧
              4 * w ≤ GluePrice.rescaledDist R I y
            then (0 : ℝ) else seaThetaGradConst d / w ^ 2) ≤ seaThetaGradConst d := by
          split_ifs
          · exact (seaThetaGradConst_pos d).le
          · exact div_le_self (seaThetaGradConst_pos d).le (by nlinarith : (1 : ℝ) ≤ w ^ 2)
        unfold seaAxisTerm
        change R ^ 2 * (ψ₁ y - ψ₁ x) ^ 2 +
            (1 / 6 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
              (R ^ 2 * GluePrice.vecNormSq (n_turn y - n_turn x)) +
            (1 / 2 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
              (if 4 * w ≤ GluePrice.rescaledDist R I x ∧ 4 * w ≤ GluePrice.rescaledDist R I y
                then 0 else seaThetaGradConst d / w ^ 2) ≤ 1 + seaThetaGradConst d
        rw [hntx, hnty, sub_self]
        have hv0 : GluePrice.vecNormSq (0 : Fin 3 → ℝ) = 0 := by simp [GluePrice.vecNormSq]
        rw [hv0, mul_zero, mul_zero, add_zero]
        have hhalf : (1 / 2 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) ≤ 1 := by linarith
        have hmul := mul_le_mul hhalf hth_le
          (by split_ifs <;>
            [exact le_rfl; exact div_nonneg (seaThetaGradConst_pos d).le (sq_nonneg w)])
          zero_le_one
        linarith
      have hsum_ax := (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => haxis a).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have hsum_nn : 0 ≤ (d.toNat : ℝ) * (1 + seaThetaGradConst d) := by
        have := seaThetaGradConst_pos d; positivity
      have hρ_mul := (mul_le_mul_of_nonneg_left hsum_ax hρ_nn).trans
        (mul_le_mul_of_nonneg_right hρ_le hsum_nn)
      have hCt_eq : nonFullTransConst d =
          1 + 27 * (d.toNat : ℝ) * (1 + seaThetaGradConst d) + 6 * (d.toNat : ℝ) := rfl
      linarith
    · -- Case 3 (`u(x) ≤ 4 w - 2`): `ψ₁ x = 0` and `ψ₁ (x + e_a) = 0`:
      push Not at h2
      have hψx : ψ₁ x = 0 := by
        rw [hψ₁_eq x (by simp [GluePrice.torusMaxDist_self'])]
        exact GluePrice.ramp01_of_nonpos (sub_nonpos.mpr (h2.trans (by linarith only [hw0])))
      have hsum0 : ∑ a : Fin d.toNat, seaAxisTerm d R w I ψ₁ n_turn x a = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        let y := x + Pi.single a 1
        have hxy : torusMaxDist x y ≤ 1 := GluePrice.torusMaxDist_add_single_le_one x a
        have hdu := GluePrice.abs_rescaledDist_sub_le hR0 I y x
        rw [GluePrice.torusMaxDist_comm' y x] at hdu
        have h1R : (torusMaxDist x y : ℝ) / R ≤ 1 :=
          (div_le_one hR0).mpr
            ((show (torusMaxDist x y : ℝ) ≤ 1 by exact_mod_cast hxy).trans (by linarith only [hR]))
        have huy : GluePrice.rescaledDist R I y ≤ 4 * w := by
          linarith only [(abs_le.mp hdu).2, h1R, h2]
        have hψy : ψ₁ y = 0 := by
          rw [hψ₁_eq y hxy]
          exact GluePrice.ramp01_of_nonpos (sub_nonpos.mpr huy)
        unfold seaAxisTerm
        change R ^ 2 * (ψ₁ y - ψ₁ x) ^ 2 +
          (1 / 6 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
            (R ^ 2 * GluePrice.vecNormSq (n_turn y - n_turn x)) +
          (1 / 2 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
            (if 4 * w ≤ GluePrice.rescaledDist R I x ∧ 4 * w ≤ GluePrice.rescaledDist R I y
              then 0 else seaThetaGradConst d / w ^ 2) = 0
        rw [hψx, hψy]
        ring
      have hsea0 : ((-exchangeDensity d.toNat + δ_sea) * (ψ₁ x) ^ 2 +
          ρ_cap * ∑ a : Fin d.toNat, seaAxisTerm d R w I ψ₁ n_turn x a) = 0 := by
        rw [hsum0, hψx]; ring
      rw [hsea0, zero_add]
      by_cases h3 : GluePrice.rescaledDist R I x < 4
      · have hmem_n : x ∈ S_near := Finset.mem_filter.mpr
          ⟨hxK, hx_notI, GluePrice.rescaledDist_nonneg hR0 I x, h3.le⟩
        rw [ite_eq_left hmem_n]
        have h6C : 6 * (d.toNat : ℝ) ≤ nonFullTransConst d := by
          have := seaThetaGradConst_pos d
          unfold nonFullTransConst
          exact le_add_of_nonneg_left (by positivity)
        linarith
      · push Not at h3
        by_cases hface : x ∈ cellFaceShell K 2 z_K
        · rw [ite_eq_left hface]; linarith
        · have hx_away : x ∈ away d (2 * R) (K.box z_K)ᶜ := by
            by_contra hna
            exact hface (Finset.mem_filter.mpr ⟨hxK, hna⟩)
          obtain ⟨D, hDP, hxD⟩ := hP_cover x
          have h2l4_le_R : 2 * (l : ℝ) + 4 ≤ R := (div_le_one hR0).mp hlR
          have hthD_dist : ∀ z ∈ thicken d 2 D, (torusMaxDist x z : ℝ) ≤ 2 * (l : ℝ) + 4 := by
            intro z hz
            obtain ⟨v, hvD, hzv⟩ := (Finset.mem_filter.mp hz).2
            have hxv : (torusMaxDist x v : ℝ) ≤ 2 * (l : ℝ) + 2 := by
              exact_mod_cast hP_diam D hDP x hxD v hvD
            have htri : (torusMaxDist x z : ℝ) ≤
                (torusMaxDist x v : ℝ) + (torusMaxDist v z : ℝ) := by
              exact_mod_cast GluePrice.torusMaxDist_triangle x v z
            rw [GluePrice.torusMaxDist_comm' v z] at htri
            linarith
          have hthD_sub_K : thicken d 2 D ⊆ K.box z_K := by
            intro z hz
            by_contra hz_notK
            have haway_z := (Finset.mem_filter.mp hx_away).2 z (Finset.mem_compl.mpr hz_notK)
            linarith [hthD_dist z hz]
          have hxA : x ∈ A_tot := by
            refine Finset.mem_biUnion.mpr ⟨D, Finset.mem_filter.mpr ⟨hDP, ?_, ?_⟩, hxD⟩
            · intro z hzD
              have hz2 : z ∈ thicken d 2 D :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ z, z, hzD,
                  by simp [GluePrice.torusMaxDist_self']⟩
              have hdu := GluePrice.abs_rescaledDist_sub_le hR0 I z x
              rw [GluePrice.torusMaxDist_comm' z x] at hdu
              have hdist1 : (torusMaxDist x z : ℝ) / R ≤ 1 :=
                (div_le_one hR0).mpr ((hthD_dist z hz2).trans h2l4_le_R)
              have huz_pos : 0 < GluePrice.rescaledDist R I z := by linarith [(abs_le.mp hdu).1]
              exact Finset.mem_compl.mpr fun hzI => by
                rw [GluePrice.rescaledDist_eq_zero_of_mem R hzI] at huz_pos
                exact lt_irrefl 0 huz_pos
            · intro z hz2
              have hdu := GluePrice.abs_rescaledDist_sub_le hR0 I z x
              rw [GluePrice.torusMaxDist_comm' z x] at hdu
              have hdist1 : (torusMaxDist x z : ℝ) / R ≤ 1 :=
                (div_le_one hR0).mpr ((hthD_dist z hz2).trans h2l4_le_R)
              have huz3 : 3 ≤ GluePrice.rescaledDist R I z := by linarith [(abs_le.mp hdu).1]
              have huz_hi : GluePrice.rescaledDist R I z ≤ 4 * w - 1 := by
                linarith [(abs_le.mp hdu).2]
              have hzIc : z ∈ Iᶜ := Finset.mem_compl.mpr fun hzI => by
                rw [GluePrice.rescaledDist_eq_zero_of_mem R hzI] at huz3
                linarith
              exact Finset.mem_inter.mpr
                ⟨hbox_sub (hthD_sub_K hz2), Finset.mem_filter.mpr ⟨hzIc, huz3, huz_hi⟩⟩
          rw [ite_eq_left hxA]
          linarith

set_option maxHeartbeats 850000 in
/-- **Unified `O((1 + A) w^{d - 1})` sea + exchange bound on any cell `K.box z_K ⊆ 𝔑`**:
applies simultaneously to forced `E`-full cells, `E`-empty cells, and `E`-bad cells. -/
theorem nonFullBox_sea_add_exchange_le
    {q l : ℕ} (hl : 1 ≤ l) (hqL : q ≤ L) (h2q : 2 * q < L)
    {R w δ_sea ρ_cap A : ℝ} (hR : 2 ≤ R) (hw : 4 ≤ w)
    (hlR : (2 * (l : ℝ) + 4) / R ≤ 1)
    (hl_ex : (4 * d.toReal / (l : ℝ)) * (w / 4) ^ d.toNat ≤ w ^ (d.toNat - 2))
    (hδ_nn : 0 ≤ δ_sea) (hδ_le : δ_sea ≤ 1)
    (hδ_vol : δ_sea * (w / 4) ^ d.toNat ≤ w ^ (d.toNat - 2))
    (hρ_nn : 0 ≤ ρ_cap) (hρ_le : ρ_cap ≤ 27)
    (hwq : (4 * w + 3) * R ≤ (q : ℝ))
    (K : Cells d L R w) (h2kL : 2 * K.k ≤ L) {χ_sea : Spinor} (hχ_sea : sq2 χ_sea = 1)
    {I 𝔑 : Region d L}
    (hplanes : ∀ z : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q z) j).card : ℝ) ≤ A)
    {n' : Sites d L → Fin 3 → ℝ} (hn' : ∀ x, GluePrice.vecNormSq (n' x) = 1)
    {P_cells : Finset (Region d L)}
    (hP_cover : ∀ x : Sites d L, ∃ D ∈ P_cells, x ∈ D)
    (hP_diam : ∀ D ∈ P_cells, ∀ u ∈ D, ∀ v ∈ D, torusMaxDist u v ≤ 2 * l + 2)
    {z_K : Sites d L} (hbox_sub : K.box z_K ⊆ 𝔑) :
    let p_dir := blochVec χ_sea
    let ψ₁ := GluePrice.seaWeightOne R w p_dir I 𝔑 n'
    let n_turn := GluePrice.turnedDirOne R w χ_sea I n'
    let 𝒜 := antiferroCells R w I 𝔑 P_cells
    cellSeaExcess K δ_sea ρ_cap I ψ₁ n_turn z_K +
      cellExchangeExcess K l I 𝒜 z_K ≤
      nonFullSeaExConst d * (1 + A) * w ^ (d.toNat - 1) := by
  intro p_dir ψ₁ n_turn 𝒜
  have hR0 : 0 < R := by linarith
  have hw0 : 0 < w := by linarith
  have hj₀ : Fin d.toNat := ⟨0, by cases d <;> decide⟩
  have hA_nn : 0 ≤ A := (Nat.cast_nonneg _).trans (hplanes 0 hj₀)
  have hd_le3 : (d.toNat : ℝ) ≤ 3 := by cases d <;> norm_num [Dim.toNat]
  have hd1 : 1 ≤ d.toNat := by cases d <;> decide
  have hw_d2_le : w ^ (d.toNat - 2) ≤ w ^ (d.toNat - 1) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hw4_le : (w / 4) ^ (d.toNat - 1) ≤ w ^ (d.toNat - 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hmk_le : ((K.k : ℝ) / R) ^ (d.toNat - 1) ≤ (w / 4) ^ (d.toNat - 1) := by
    have hk : (K.k : ℝ) / R ≤ w / 4 := (div_le_iff₀ hR0).mpr (by linarith [K.size.2])
    exact pow_le_pow_left₀ (by positivity) hk _
  have hmkq : K.k ≤ q := by
    have h1 : (K.k : ℝ) ≤ (q : ℝ) := K.size.2.trans (by nlinarith)
    exact_mod_cast h1
  let E_K : Finset (Sites d L) := K.box z_K ∩ Iᶜ
  let A_tot := 𝒜.biUnion id
  let exPt (x : Sites d L) : ℝ :=
    if x ∈ A_tot then 4 * d.toReal / (l : ℝ) else exchangeDensity d.toNat
  have hex_eq : cellExchangeExcess K l I 𝒜 z_K = (∑ x ∈ E_K, exPt x) / R ^ d.toNat := by
    unfold cellExchangeExcess vol
    dsimp only
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    congr 1
    have hsplit_sum := Finset.sum_filter_add_sum_filter_not E_K (· ∈ A_tot) exPt
    rw [← hsplit_sum]
    have h1 : ∑ x ∈ E_K.filter (· ∈ A_tot), exPt x =
        (4 * d.toReal / (l : ℝ)) * ((E_K ∩ A_tot).card : ℝ) := by
      have hf1 : E_K.filter (· ∈ A_tot) = E_K ∩ A_tot := Finset.filter_mem_eq_inter
      have hc1 : ∑ x ∈ E_K ∩ A_tot, exPt x = ∑ _x ∈ E_K ∩ A_tot, (4 * d.toReal / (l : ℝ)) :=
        Finset.sum_congr rfl fun x hx => ite_eq_left (Finset.mem_inter.mp hx).2
      rw [hf1, hc1, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h2 : ∑ x ∈ E_K.filter (· ∉ A_tot), exPt x =
        exchangeDensity d.toNat * ((E_K \ A_tot).card : ℝ) := by
      have hf2 : E_K.filter (· ∉ A_tot) = E_K \ A_tot := by
        ext x; simp [Finset.mem_sdiff]
      have hc2 : ∑ x ∈ E_K \ A_tot, exPt x = ∑ _x ∈ E_K \ A_tot, exchangeDensity d.toNat :=
        Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.mem_sdiff.mp hx).2
      rw [hf2, hc2, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h1, h2, add_comm]
  let S_near : Finset (Sites d L) := (K.box z_K).filter fun x =>
    x ∉ I ∧ 0 ≤ GluePrice.rescaledDist R I x ∧ GluePrice.rescaledDist R I x ≤ 4
  let S_trans : Finset (Sites d L) := (K.box z_K).filter fun x =>
    x ∉ I ∧ 4 * w - 2 ≤ GluePrice.rescaledDist R I x ∧ GluePrice.rescaledDist R I x ≤ 4 * w + 2
  have hC_trans_nn : 0 ≤ nonFullTransConst d := (nonFullTransConst_pos d).le
  have hpt_all : ∀ x ∈ E_K,
      ((-exchangeDensity d.toNat + δ_sea) * (ψ₁ x) ^ 2 +
        ρ_cap * ∑ a : Fin d.toNat, seaAxisTerm d R w I ψ₁ n_turn x a) + exPt x ≤
      δ_sea + (4 * d.toReal / (l : ℝ)) +
        (if x ∈ cellFaceShell K 2 z_K then 6 * (d.toNat : ℝ) else 0) +
        (if x ∈ S_near then nonFullTransConst d else 0) +
        (if x ∈ S_trans then nonFullTransConst d else 0) :=
    fun _ hxEK => nonFullBox_sea_add_exchange_pt_le hl hR hw hlR hδ_nn hδ_le hρ_nn hρ_le
      K hχ_sea hn' hP_cover hP_diam hbox_sub hxEK
  have hvol_EK : vol d R E_K ≤ (w / 4) ^ d.toNat := by
    have hc : (E_K.card : ℝ) ≤ ((K.box z_K).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
    exact (div_le_div_of_nonneg_right hc (pow_nonneg hR0.le _)).trans (K.vol_box_le hR0 z_K)
  have hvol_face : vol d R (cellFaceShell K 2 z_K) ≤ 6 * (d.toNat : ℝ) * w ^ (d.toNat - 1) := by
    have hv := vol_cell_faceShell_le hR0 hw0.le (by norm_num : (0 : ℝ) ≤ 2) K h2kL z_K
    have h1R : 2 + 1 / R ≤ 3 := by
      have : 1 / R ≤ 1 := (div_le_one hR0).mpr (by linarith)
      linarith
    calc vol d R (cellFaceShell K 2 z_K)
        ≤ 2 * (d.toNat : ℝ) * (2 + 1 / R) * (w / 4) ^ (d.toNat - 1) := hv
      _ ≤ 2 * (d.toNat : ℝ) * 3 * w ^ (d.toNat - 1) := by
          have h1 : 2 * (d.toNat : ℝ) * (2 + 1 / R) ≤ 2 * (d.toNat : ℝ) * 3 :=
            mul_le_mul_of_nonneg_left h1R (by positivity)
          exact mul_le_mul h1 hw4_le (by positivity) (by positivity)
      _ = 6 * (d.toNat : ℝ) * w ^ (d.toNat - 1) := by ring
  have hvol_near : vol d R S_near ≤
      12 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A * w ^ (d.toNat - 1) := by
    have hv := GluePrice.vol_rescaledShell_cube_le hqL h2q K.pos hmkq hR0
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 4) (by nlinarith [mul_nonneg (sub_nonneg.mpr hw) hR0.le]) hplanes z_K
    have h2R : 4 - 0 + 2 / R ≤ 6 := by
      have : 2 / R ≤ 2 := (div_le_iff₀ hR0).mpr (by linarith)
      linarith
    have hmw : ((K.k : ℝ) / R) ^ (d.toNat - 1) ≤ w ^ (d.toNat - 1) := hmk_le.trans hw4_le
    calc vol d R S_near
        ≤ 2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A * (4 - 0 + 2 / R) *
            ((K.k : ℝ) / R) ^ (d.toNat - 1) := hv
      _ ≤ 2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A * 6 * w ^ (d.toNat - 1) := by
          have h1 : 2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A * (4 - 0 + 2 / R) ≤
              2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A * 6 :=
            mul_le_mul_of_nonneg_left h2R (by positivity)
          exact mul_le_mul h1 hmw (by positivity) (by positivity)
      _ = 12 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A * w ^ (d.toNat - 1) := by ring
  have hvol_trans : vol d R S_trans ≤
      12 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A * w ^ (d.toNat - 1) := by
    have hv := GluePrice.vol_rescaledShell_cube_le hqL h2q K.pos hmkq hR0
      (by linarith : (0 : ℝ) ≤ 4 * w - 2) (by linarith : 4 * w - 2 ≤ 4 * w + 2)
      (by linarith) hplanes z_K
    have h2R : (4 * w + 2) - (4 * w - 2) + 2 / R ≤ 6 := by
      have : 2 / R ≤ 2 := (div_le_iff₀ hR0).mpr (by linarith)
      linarith
    have hmw : ((K.k : ℝ) / R) ^ (d.toNat - 1) ≤ w ^ (d.toNat - 1) := hmk_le.trans hw4_le
    calc vol d R S_trans
        ≤ 2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A *
            ((4 * w + 2) - (4 * w - 2) + 2 / R) * ((K.k : ℝ) / R) ^ (d.toNat - 1) := hv
      _ ≤ 2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A * 6 * w ^ (d.toNat - 1) := by
          have h1 : 2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A *
              ((4 * w + 2) - (4 * w - 2) + 2 / R) ≤
              2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A * 6 :=
            mul_le_mul_of_nonneg_left h2R (by positivity)
          exact mul_le_mul h1 hmw (by positivity) (by positivity)
      _ = 12 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A * w ^ (d.toNat - 1) := by ring
  have hind_vol : ∀ (T : Finset (Sites d L)) (c : ℝ), 0 ≤ c →
      (∑ x ∈ E_K, if x ∈ T then c else 0) / R ^ d.toNat ≤ c * vol d R T := by
    intro T c hc
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm _ c]
    unfold vol
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))
        (pow_nonneg hR0.le _)) hc
  have hsea_def : cellSeaExcess K δ_sea ρ_cap I ψ₁ n_turn z_K =
      (∑ x ∈ E_K, ((-exchangeDensity d.toNat + δ_sea) * (ψ₁ x) ^ 2 +
        ρ_cap * ∑ a : Fin d.toNat, seaAxisTerm d R w I ψ₁ n_turn x a)) / R ^ d.toNat := rfl
  rw [hsea_def, hex_eq, ← add_div, ← Finset.sum_add_distrib]
  have hsum_le : (∑ x ∈ E_K, (((-exchangeDensity d.toNat + δ_sea) * (ψ₁ x) ^ 2 +
        ρ_cap * ∑ a : Fin d.toNat, seaAxisTerm d R w I ψ₁ n_turn x a) + exPt x)) / R ^ d.toNat ≤
      δ_sea * vol d R E_K + (4 * d.toReal / (l : ℝ)) * vol d R E_K +
        (6 * (d.toNat : ℝ)) * vol d R (cellFaceShell K 2 z_K) +
        nonFullTransConst d * vol d R S_near + nonFullTransConst d * vol d R S_trans := by
    have h1 := div_le_div_of_nonneg_right (Finset.sum_le_sum hpt_all) (pow_nonneg hR0.le d.toNat)
    refine h1.trans ?_
    simp only [Finset.sum_add_distrib, add_div]
    have hc1 : (∑ _x ∈ E_K, δ_sea) / R ^ d.toNat = δ_sea * vol d R E_K := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_assoc]; rfl
    have hc2 : (∑ _x ∈ E_K, (4 * d.toReal / (l : ℝ))) / R ^ d.toNat =
        (4 * d.toReal / (l : ℝ)) * vol d R E_K := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_assoc]; rfl
    rw [hc1, hc2]
    have hf := hind_vol (cellFaceShell K 2 z_K) (6 * (d.toNat : ℝ)) (by positivity)
    have hn := hind_vol S_near (nonFullTransConst d) hC_trans_nn
    have ht := hind_vol S_trans (nonFullTransConst d) hC_trans_nn
    linarith
  have hd_4dl_nn : 0 ≤ 4 * d.toReal / (l : ℝ) := by
    have := Sec1.dim_toReal_pos d; positivity
  have hterm_δ : δ_sea * vol d R E_K ≤ w ^ (d.toNat - 1) :=
    ((mul_le_mul_of_nonneg_left hvol_EK hδ_nn).trans hδ_vol).trans hw_d2_le
  have hterm_l : (4 * d.toReal / (l : ℝ)) * vol d R E_K ≤ w ^ (d.toNat - 1) :=
    ((mul_le_mul_of_nonneg_left hvol_EK hd_4dl_nn).trans hl_ex).trans hw_d2_le
  have hterm_f : (6 * (d.toNat : ℝ)) * vol d R (cellFaceShell K 2 z_K) ≤
      108 * (d.toNat : ℝ) * w ^ (d.toNat - 1) := by
    have h1 := mul_le_mul_of_nonneg_left hvol_face (by positivity : 0 ≤ 6 * (d.toNat : ℝ))
    have h2 : 6 * (d.toNat : ℝ) * (6 * (d.toNat : ℝ) * w ^ (d.toNat - 1)) ≤
        108 * (d.toNat : ℝ) * w ^ (d.toNat - 1) := by
      have h36 : 36 * (d.toNat : ℝ) ^ 2 ≤ 108 * (d.toNat : ℝ) := by nlinarith [hd_le3]
      nlinarith [pow_nonneg hw0.le (d.toNat - 1)]
    exact h1.trans h2
  have hterm_nt : nonFullTransConst d * vol d R S_near +
      nonFullTransConst d * vol d R S_trans ≤
      24 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * nonFullTransConst d * A * w ^ (d.toNat - 1) := by
    have h1 := mul_le_mul_of_nonneg_left hvol_near hC_trans_nn
    have h2 := mul_le_mul_of_nonneg_left hvol_trans hC_trans_nn
    linarith
  refine hsum_le.trans ?_
  have h108 : 108 * (d.toNat : ℝ) ≤
      6 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * nonFullTransConst d := by
    have h3d : (9 : ℝ) ≤ (3 : ℝ) ^ d.toNat := by cases d <;> norm_num [Dim.toNat]
    have hCt1 : 3 ≤ nonFullTransConst d := by
      have := seaThetaGradConst_pos d
      have hd_pos : (1 : ℝ) ≤ (d.toNat : ℝ) := by exact_mod_cast hd1
      unfold nonFullTransConst; nlinarith
    have hprod : (18 : ℝ) ≤ (3 : ℝ) ^ d.toNat * nonFullTransConst d := by nlinarith
    nlinarith [show (0 : ℝ) ≤ (d.toNat : ℝ) by positivity]
  have hconst_eq : nonFullSeaExConst d =
      4 + 16 * (d.toNat : ℝ) +
        30 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * nonFullTransConst d := rfl
  rw [hconst_eq]
  have hw_nn : 0 ≤ w ^ (d.toNat - 1) := pow_nonneg hw0.le _
  have hcoef :
      2 + 108 * (d.toNat : ℝ) +
        24 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * nonFullTransConst d * A ≤
      (4 + 16 * (d.toNat : ℝ) +
        30 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * nonFullTransConst d) * (1 + A) := by
    have hX_nn : 0 ≤ (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * nonFullTransConst d := by positivity
    nlinarith [h108, hA_nn, hX_nn, show (0 : ℝ) ≤ (d.toNat : ℝ) by positivity]
  calc δ_sea * vol d R E_K + (4 * d.toReal / (l : ℝ)) * vol d R E_K +
        6 * (d.toNat : ℝ) * vol d R (cellFaceShell K 2 z_K) +
        nonFullTransConst d * vol d R S_near + nonFullTransConst d * vol d R S_trans
      ≤ (2 + 108 * (d.toNat : ℝ) +
          24 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * nonFullTransConst d * A) *
          w ^ (d.toNat - 1) := by linarith
    _ ≤ (4 + 16 * (d.toNat : ℝ) +
          30 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * nonFullTransConst d) *
          (1 + A) * w ^ (d.toNat - 1) :=
        mul_le_mul_of_nonneg_right hcoef hw_nn

/-- Modulated smoothed gradient bound in terms of unmodulated `smoothedGradEnergy` and
`smoothedMass` on any region `Y`, when `0 ≤ φ ≤ 1` and `|R (φ(x + e_a) - φ(x))| ≤ Cφ`. -/
lemma cellHoleExcess_le_simple {α : Type*} [Fintype α]
    {R w ζ μ Cφ : ℝ} (hR : 0 < R) (_hCφ : 0 ≤ Cφ)
    (K : Cells d L R w) (I : Region d L) (G : Matrix (Orb d L) α ℂ)
    {z_K : Sites d L}
    {φ : Sites d L → ℝ} (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hφ_lip : ∀ a : Fin d.toNat, ∀ x ∈ K.box z_K ∩ away d (4 * ζ * R) I,
      |R * (φ (x + Pi.single a 1) - φ x)| ≤ Cφ) :
    let Y_K := K.box z_K ∩ away d (4 * ζ * R) I
    cellHoleExcess K ζ μ I G φ z_K ≤
      2 * smoothedGradEnergy d R Y_K G +
        (2 * (d.toNat : ℝ) * Cφ ^ 2 + |μ|) * smoothedMass d Y_K G := by
  intro Y_K
  unfold cellHoleExcess
  have hmass_le : smoothedMass d Y_K (scalarSiteDiag d L φ * G) ≤ smoothedMass d Y_K G := by
    unfold smoothedMass
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun k _ => ?_
    simp only [scalarSiteDiag, Matrix.diagonal_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    have h1 : (φ x) ^ 2 ≤ 1 := by nlinarith [(hφ x).1, (hφ x).2]
    exact mul_le_of_le_one_left (sq_nonneg _) h1
  have hmass_nn : 0 ≤ smoothedMass d Y_K (scalarSiteDiag d L φ * G) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      sq_nonneg _
  have hμ_le : -μ * smoothedMass d Y_K (scalarSiteDiag d L φ * G) ≤
      |μ| * smoothedMass d Y_K G := by
    calc -μ * smoothedMass d Y_K (scalarSiteDiag d L φ * G)
        ≤ |μ| * smoothedMass d Y_K (scalarSiteDiag d L φ * G) :=
          mul_le_mul_of_nonneg_right (neg_le_abs μ) hmass_nn
      _ ≤ |μ| * smoothedMass d Y_K G :=
          mul_le_mul_of_nonneg_left hmass_le (abs_nonneg μ)
  have hgrad_le : smoothedGradEnergy d R Y_K (scalarSiteDiag d L φ * G) ≤
      2 * smoothedGradEnergy d R Y_K G +
        2 * (d.toNat : ℝ) * Cφ ^ 2 * smoothedMass d Y_K G := by
    unfold smoothedGradEnergy smoothedMass
    have hpt : ∀ (a : Fin d.toNat), ∀ x ∈ Y_K, ∀ (s : Fin 2) (k : α),
        ‖(scalarSiteDiag d L φ * G) (x + Pi.single a 1, s) k -
            (scalarSiteDiag d L φ * G) (x, s) k‖ ^ 2 ≤
          2 * ‖G (x + Pi.single a 1, s) k - G (x, s) k‖ ^ 2 +
            (2 * (Cφ / R) ^ 2) * ‖G (x, s) k‖ ^ 2 := by
      intro a x hx s k
      rw [scalarSiteDiag_mul_apply, scalarSiteDiag_mul_apply]
      let y := x + Pi.single a 1
      have hrev : ‖(φ y : ℂ) * G (y, s) k - (φ x : ℂ) * G (x, s) k‖ =
          ‖(φ x : ℂ) * G (x, s) k - (φ y : ℂ) * G (y, s) k‖ := norm_sub_rev _ _
      have hrevG : ‖G (x, s) k - G (y, s) k‖ = ‖G (y, s) k - G (x, s) k‖ := norm_sub_rev _ _
      rw [hrev]
      have hc1 : |φ y| ≤ 1 := abs_le.mpr ⟨by linarith [(hφ y).1], (hφ y).2⟩
      have hvec := norm_attenuated_sub_sq_le hc1 (G (y, s) k) (G (x, s) k) (c₂ := φ x)
      simp only [Complex.real_smul, hrevG] at hvec
      have hlip_div : (φ x - φ y) ^ 2 ≤ (Cφ / R) ^ 2 := by
        have h1 := hφ_lip a x hx
        have h2 : |φ x - φ y| ≤ Cφ / R := by
          rw [le_div_iff₀ hR, mul_comm, ← abs_of_pos hR, ← abs_mul]
          have : R * (φ x - φ y) = -(R * (φ y - φ x)) := by ring
          rwa [this, abs_neg]
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h2 2
      calc ‖(φ x : ℂ) * G (x, s) k - (φ y : ℂ) * G (y, s) k‖ ^ 2
          ≤ 2 * ‖G (y, s) k - G (x, s) k‖ ^ 2 +
              2 * (φ x - φ y) ^ 2 * ‖G (x, s) k‖ ^ 2 := hvec
        _ ≤ 2 * ‖G (y, s) k - G (x, s) k‖ ^ 2 +
              (2 * (Cφ / R) ^ 2) * ‖G (x, s) k‖ ^ 2 :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlip_div zero_le_two) (sq_nonneg _))
    have hsum_unscaled :
        (∑ a : Fin d.toNat, ∑ x ∈ Y_K, ∑ s : Fin 2, ∑ k : α,
          ‖(scalarSiteDiag d L φ * G) (x + Pi.single a 1, s) k -
            (scalarSiteDiag d L φ * G) (x, s) k‖ ^ 2) ≤
        2 * (∑ a : Fin d.toNat, ∑ x ∈ Y_K, ∑ s : Fin 2, ∑ k : α,
          ‖G (x + Pi.single a 1, s) k - G (x, s) k‖ ^ 2) +
          (d.toNat : ℝ) * (2 * (Cφ / R) ^ 2) *
            (∑ x ∈ Y_K, ∑ s : Fin 2, ∑ k : α, ‖G (x, s) k‖ ^ 2) := by
      calc (∑ a : Fin d.toNat, ∑ x ∈ Y_K, ∑ s : Fin 2, ∑ k : α, _)
          ≤ ∑ a : Fin d.toNat, ∑ x ∈ Y_K, ∑ s : Fin 2, ∑ k : α,
              (2 * ‖G (x + Pi.single a 1, s) k - G (x, s) k‖ ^ 2 +
                (2 * (Cφ / R) ^ 2) * ‖G (x, s) k‖ ^ 2) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x hx =>
              Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun k _ => hpt a x hx s k
        _ = 2 * (∑ a : Fin d.toNat, ∑ x ∈ Y_K, ∑ s : Fin 2, ∑ k : α,
              ‖G (x + Pi.single a 1, s) k - G (x, s) k‖ ^ 2) +
            (d.toNat : ℝ) * (2 * (Cφ / R) ^ 2) *
              (∑ x ∈ Y_K, ∑ s : Fin 2, ∑ k : α, ‖G (x, s) k‖ ^ 2) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hm := mul_le_mul_of_nonneg_left hsum_unscaled (sq_nonneg R)
    refine hm.trans (le_of_eq ?_)
    field_simp [hR.ne']
  linarith

/-- Reserved dimension-only coefficient for aligned/forced/empty/hot-bad `20 w`-collar cells. -/
def hotCollarCellConst (d : Dim) : ℝ :=
  nonFullSeaExConst d +
    (12 * (d.toNat : ℝ) ^ 2 * (3 : ℝ) ^ d.toNat * (hotKeepLipConst ^ 2 + 1) + 4) +
    (8 * (d.toNat : ℝ) + 4 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat) *
      ((d.toNat : ℝ) * hotKeepLipConst ^ 2 + 1 +
        27 * (d.toNat : ℝ) * (16 + (412 : ℝ) ^ 2 + seaThetaGradConst d) + 2 * (d.toNat : ℝ)) +
    (4 + (d.toNat : ℝ) * (4 + 27 * (9 + (412 : ℝ) ^ 2 + seaThetaGradConst d)))

lemma hotCollarCellConst_pos (d : Dim) : 0 < hotCollarCellConst d := by
  have := nonFullSeaExConst_pos d
  have := seaThetaGradConst_pos d
  have := hotKeepLipConst_pos
  have hd : 0 < (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toNat]
  unfold hotCollarCellConst; positivity

/-- Reserved dimension-only coefficient for antipodal unforced `E`-full cells (`* w^d`). -/
def hotZpCellConst (d : Dim) : ℝ :=
  1 + (d.toNat : ℝ) * hotKeepLipConst ^ 2 +
    1 + 27 * (d.toNat : ℝ) * (16 + (412 : ℝ) ^ 2 + seaThetaGradConst d) +
    2 * (d.toNat : ℝ)

lemma hotZpCellConst_pos (d : Dim) : 0 < hotZpCellConst d := by
  have := seaThetaGradConst_pos d
  have := hotKeepLipConst_pos
  have hd : 0 < (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toNat]
  unfold hotZpCellConst; positivity

/-- Reserved coefficient for cold-meeting `E`-bad cells
(`* (1 + localTrace)`). -/
def hotBadCellConst (d : Dim) (w ς ζ Lϑ : ℝ) : ℝ :=
  let cK := (2 : ℝ) ^ (d.toNat + 1) / (ς * ζ)
  let C_simple := 2 * (d.toNat : ℝ) * ((Lϑ + 5) * cK) ^ 2 +
    2 * (d.toNat : ℝ) * hotKeepLipConst ^ 2 + 26
  C_simple + nonFullSeaExConst d * w ^ (d.toNat - 1)

lemma hotBadCellConst_pos (d : Dim) {w : ℝ} (hw : 0 < w) (ς ζ Lϑ : ℝ) :
    0 < hotBadCellConst d w ς ζ Lϑ := by
  have := nonFullSeaExConst_pos d
  have := hotKeepLipConst_pos
  unfold hotBadCellConst; positivity

lemma unitDir_blochVec_normSq {χ_sea : Spinor} (hχ : sq2 χ_sea = 1) (v : Fin 3 → ℝ) :
    GluePrice.vecNormSq (GluePrice.unitDir (blochVec χ_sea) v) = 1 := by
  by_cases hv : GluePrice.vecNorm v = 0
  · simp only [GluePrice.unitDir, hv, ↓reduceIte]
    unfold GluePrice.vecNormSq
    rw [blochVec_norm_sq, hχ, one_pow]
  · exact GluePrice.unitDir_normSq (lt_of_le_of_ne (GluePrice.vecNorm_nonneg v) (Ne.symm hv))

lemma isEFull_of_pair_eFull {R η' : ℝ} {E B : Region d L} {pair : Pair d L}
    (h : pair.eFull R η' E B) :
    ∃ χ₀ : Spinor,
      IsEFull d R η' B E (fun x => blochVec (pair.χ x)) (pair.F * pair.Fᴴ) χ₀ := by
  obtain ⟨χ₀, h1, h2, h3⟩ := h
  have hΓ : pair.Γ = pair.F * pair.Fᴴ := rfl
  rw [hΓ] at h3
  exact ⟨χ₀, h1, h2, h3⟩

def hotSimpleConst (d : Dim) (ς ζ Lϑ : ℝ) : ℝ :=
  let cK := (2 : ℝ) ^ (d.toNat + 1) / (ς * ζ)
  2 * (d.toNat : ℝ) * ((Lϑ + 5) * cK) ^ 2 +
    2 * (d.toNat : ℝ) * hotKeepLipConst ^ 2 + 26

lemma hotSimpleConst_nonneg (d : Dim) (ς ζ Lϑ : ℝ) :
    0 ≤ hotSimpleConst d ς ζ Lϑ := by
  unfold hotSimpleConst; positivity

lemma nearHotCell_simple_hole_le
    {kc : ℕ} (hL_kc : 2 ^ kc ∣ L)
    {R w ς ζ μ Lϑ : ℝ} (hw : 2 ≤ w) (hς₀ : 0 < ς) (hς₁ : ς ≤ 1)
    (hζ_pos : 0 < ζ) (hζ_le : ζ ≤ 1 / 200) (hR_ζ : 2 / ζ ≤ R)
    (hμ26 : |μ| ≤ 26) (hLϑ : 0 ≤ Lϑ)
    {ϑ : ℝ → ℝ}
    (hϑ_range : ∀ u : ℝ, ϑ u ∈ Set.Icc (0 : ℝ) 1)
    (hϑ₀ : ∀ u : ℝ, u ≤ 1 / 2 → ϑ u = 0)
    (hϑ_lip : ∀ u₁ u₂ : ℝ, |ϑ u₁ - ϑ u₂| ≤ Lϑ * |u₁ - u₂|)
    (hac_lo : ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ))
    (hac_hi : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (K : Cells d L R w) (I : Region d L) (pair : Pair d L) (z_K : Sites d L)
    {φ : Sites d L → ℝ} (hφ_Icc : ∀ x : Sites d L, 0 ≤ φ x ∧ φ x ≤ 1)
    (hφ_lip : ∀ a : Fin d.toNat, ∀ x : Sites d L,
      |R * (φ (x + Pi.single a 1) - φ x)| ≤ hotKeepLipConst) :
    let N := Whitney.whitneyS d L ς kc Iᶜ (fun x => blochVec (pair.χ x))
    let M := fun x => textureMatrix ϑ (N x)
    let G := smoothedFactor d ς kc Iᶜ M pair.F
    cellHoleExcess K ζ μ I G φ z_K ≤
      hotSimpleConst d ς ζ Lϑ * pair.localTrace (K.large z_K ∩ Iᶜ) := by
  intro N M G
  have hR_pos : 0 < R := lt_of_lt_of_le (div_pos two_pos hζ_pos) hR_ζ
  have hR1 : 1 ≤ R := by
    have : 2 ≤ R * ζ := (div_le_iff₀ hζ_pos).mp hR_ζ
    nlinarith
  let Y_K : Finset (Sites d L) := K.box z_K ∩ away d (4 * ζ * R) I
  let E_K : Finset (Sites d L) := K.box z_K ∩ Iᶜ
  have hYK_sub_EK : Y_K ⊆ E_K := by
    intro x hx
    refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, Finset.mem_compl.mpr fun hxI => ?_⟩
    have h := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2 x hxI
    rw [GluePrice.torusMaxDist_self', Nat.cast_zero] at h
    nlinarith
  have hmod := cellHoleExcess_le_simple hR_pos hotKeepLipConst_nonneg K I G hφ_Icc
    (fun a x _ => hφ_lip a x) (z_K := z_K) (ζ := ζ) (μ := μ)
  have hn_unit : ∀ y ∈ K.large z_K ∩ Iᶜ, euclidNorm3 (blochVec (pair.χ y)) ≤ 1 :=
    fun y _ => (euclidNorm3_blochVec_unit (pair.unit y)).le
  have hcells := cells_arbitrary_simple_bounds (d := d) (L := L)
    hw hς₀ hς₁ hζ_pos hζ_le hR_ζ hLϑ hϑ_range hϑ₀ hϑ_lip hL_kc hac_lo hac_hi
    K z_K Iᶜ hn_unit pair.F
  have htr_eq : (Pair.block (d := d) (K.large z_K ∩ Iᶜ) (pair.F * pair.Fᴴ)).trace.re =
      pair.localTrace (K.large z_K ∩ Iᶜ) :=
    (pair.localTrace_eq_re_trace_block (K.large z_K ∩ Iᶜ)).symm
  have hcells1 : smoothedMass d E_K G ≤ pair.localTrace (K.large z_K ∩ Iᶜ) := by
    have h1 : smoothedMass d E_K G ≤
        (Pair.block (d := d) (K.large z_K ∩ Iᶜ) (pair.F * pair.Fᴴ)).trace.re := hcells.1
    rwa [htr_eq] at h1
  have hcells2 : smoothedGradEnergy d R Y_K G ≤
      (d.toNat : ℝ) * ((Lϑ + 5) * ((2 : ℝ) ^ (d.toNat + 1) / (ς * ζ))) ^ 2 *
        pair.localTrace (K.large z_K ∩ Iᶜ) := by
    have h2 : smoothedGradEnergy d R (K.box z_K ∩ away d (4 * ζ * R) (Iᶜ)ᶜ) G ≤
        (d.toNat : ℝ) * ((Lϑ + 5) * ((2 : ℝ) ^ (d.toNat + 1) / (ς * ζ))) ^ 2 *
          (Pair.block (d := d) (K.large z_K ∩ Iᶜ) (pair.F * pair.Fᴴ)).trace.re := hcells.2
    have hcompl : away d (4 * ζ * R) (Iᶜ)ᶜ = away d (4 * ζ * R) I := by simp only [compl_compl]
    rw [hcompl, htr_eq] at h2
    exact h2
  have hmass_tr : smoothedMass d Y_K G ≤ pair.localTrace (K.large z_K ∩ Iᶜ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hYK_sub_EK
      fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans
      hcells1
  have hmass_nn : 0 ≤ smoothedMass d Y_K G :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      sq_nonneg _
  have hcoef_μ : (2 * (d.toNat : ℝ) * hotKeepLipConst ^ 2 + |μ|) * smoothedMass d Y_K G ≤
      (2 * (d.toNat : ℝ) * hotKeepLipConst ^ 2 + 26) * pair.localTrace (K.large z_K ∩ Iᶜ) := by
    have h1 : 2 * (d.toNat : ℝ) * hotKeepLipConst ^ 2 + |μ| ≤
        2 * (d.toNat : ℝ) * hotKeepLipConst ^ 2 + 26 := by linarith
    exact (mul_le_mul_of_nonneg_right h1 hmass_nn).trans
      (mul_le_mul_of_nonneg_left hmass_tr (by positivity))
  unfold hotSimpleConst
  dsimp only
  linarith [hmod, hcells2, hcoef_μ]


end CollarCellBounds

end HotCubes
end WeakExchange
