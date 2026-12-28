-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TruncatedSmooth
public import WeakExchange.TruncatedRemoval
public import WeakExchange.HotCubesPrice
import Mathlib

@[expose] public section
noncomputable section

/-!
# Near-surface one-body kinetic estimate with the actual hot cutoff

For Section 15.1, compares the hot-attenuated retained-hole factor
`retainedFactor` (`CollarDatum.factorTilde`) on near-surface multiscale edges
with the unscaled near-surface field `NearSurface.nearSurfaceField`, localized trace
charges in the near layer and the remaining nearest-neighbor energy.
The cutoff lies on the exterior rim. The far estimate retains an extra
half layer for the full-cell estimate.
-/

namespace WeakExchange.HotNearQ

open HubbardCoexistence HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open WeakExchange.TruncatedPair
open scoped BigOperators Matrix ComplexConjugate

set_option autoImplicit false

/-! ## Section 1: Exterior hot boundary, `interiorCutoff` Lipschitz bound, and hot vanishing -/

section HotCutoff

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Explicit dimensional factor `9 d π²` multiplying the near-layer trace and `\tilde q`
after hot scaling on near-surface multiscale edges. -/
def hotNearFactorConst (d : Dim) : ℝ :=
  9 * (d.toNat : ℝ) * Real.pi ^ 2

lemma hotNearFactorConst_nonneg (d : Dim) : 0 ≤ hotNearFactorConst d := by
  unfold hotNearFactorConst
  positivity

lemma two_le_hotNearFactorConst (d : Dim) : 2 ≤ hotNearFactorConst d := by
  have hd1 : (1 : ℝ) ≤ (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toNat]
  have hpi3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  unfold hotNearFactorConst
  nlinarith

/-- Exterior boundary removal set `S_hot = rim d Iᶜ ∩ ℋ^{(10 R)} ⊆ Iᶜ` for Section 15.1,
placing the Section 14.2 hot boundary on the exterior rim `rim d Iᶜ` so that `S_hot ⊆ Iᶜ`
holds directly as required by `mkConcreteCollarDatum`, `patchCollar`, and `interior_price`. -/
def extHotBoundary (d : Dim) {L : ℕ} [NeZero L] (R : ℝ) (q : ℕ)
    (I : Region d L) (H_cubes : Finset (Sites d L)) : Region d L :=
  HotCubes.hotBoundary d R q Iᶜ H_cubes

lemma extHotBoundary_subset_compl (R : ℝ) (q : ℕ) (I : Region d L)
    (H_cubes : Finset (Sites d L)) :
    extHotBoundary d R q I H_cubes ⊆ Iᶜ :=
  HotCubes.hotBoundary_subset_I R q Iᶜ H_cubes

/-- Section 15.3 hot boundary cubes `{z ∈ surfaceCubes d q O : (q / R)^(d - 1) < qTilde z + B z}`,
matching the hot/cold threshold of `TruncatedPair.replacement_of_section15_bounds`. -/
def oneBodyHotCubes (d : Dim) {L : ℕ} [NeZero L] (q : ℕ) (R : ℝ)
    (O : Region d L) (qTilde B_surf : Sites d L → ℝ) : Finset (Sites d L) :=
  (surfaceCubes d q O).filter fun z =>
    ((q : ℝ) / R) ^ (d.toNat - 1) < qTilde z + B_surf z

/-- Complementary Section 15.3 cold boundary cubes `{z ∈ surfaceCubes d q O : ¬ hot}`. -/
def oneBodyColdCubes (d : Dim) {L : ℕ} [NeZero L] (q : ℕ) (R : ℝ)
    (O : Region d L) (qTilde B_surf : Sites d L → ℝ) : Finset (Sites d L) :=
  (surfaceCubes d q O).filter fun z =>
    ¬ (((q : ℝ) / R) ^ (d.toNat - 1) < qTilde z + B_surf z)

lemma oneBodyHotCubes_subset_surfaceCubes (q : ℕ) (R : ℝ) (O : Region d L)
    (qTilde B_surf : Sites d L → ℝ) :
    oneBodyHotCubes d q R O qTilde B_surf ⊆ surfaceCubes d q O :=
  Finset.filter_subset _ _

lemma oneBodyColdCubes_subset_surfaceCubes (q : ℕ) (R : ℝ) (O : Region d L)
    (qTilde B_surf : Sites d L → ℝ) :
    oneBodyColdCubes d q R O qTilde B_surf ⊆ surfaceCubes d q O :=
  Finset.filter_subset _ _

lemma oneBodyColdCubes_eq_sdiff (q : ℕ) (R : ℝ) (O : Region d L)
    (qTilde B_surf : Sites d L → ℝ) :
    oneBodyColdCubes d q R O qTilde B_surf =
      surfaceCubes d q O \ oneBodyHotCubes d q R O qTilde B_surf := by
  ext z
  simp only [oneBodyColdCubes, oneBodyHotCubes, Finset.mem_filter, Finset.mem_sdiff]
  tauto

/-- Global identity `interiorCutoff R S x = HotCubes.globalChiS R S x` on all sites `x`,
deduced from `TruncatedPair.cutoff_same` (`TruncatedRemoval`). -/
lemma interiorCutoff_eq_globalChiS (R : ℝ) (S : Region d L) (x : Sites d L) :
    interiorCutoff R S x = HotCubes.globalChiS R S x :=
  (TruncatedPair.cutoff_same (I := Finset.univ) R S (Finset.mem_univ x)).trans
    (HotCubes.chiS_eq_globalChiS_of_mem_I R S Finset.univ (Finset.mem_univ x))

/-- Global Lipschitz bound `|interiorCutoff R S x - interiorCutoff R S y| ≤ (3 π / 2) |x - y|_∞ / R`. -/
theorem abs_interiorCutoff_sub_le {R : ℝ} (hR : 0 < R) (S : Region d L)
    (x y : Sites d L) :
    |interiorCutoff R S x - interiorCutoff R S y| ≤
      (3 * Real.pi / 2) * ((torusMaxDist x y : ℝ) / R) := by
  rw [interiorCutoff_eq_globalChiS, interiorCutoff_eq_globalChiS]
  exact HotCubes.abs_globalChiS_sub_le hR S x y

lemma abs_interiorCutoff_le_one (R : ℝ) (S : Region d L) (x : Sites d L) :
    |interiorCutoff R S x| ≤ 1 := by
  have h := interiorCutoff_mem_Icc R S x
  exact abs_le.mpr ⟨by linarith [h.1], h.2⟩

/-- Exact multiscale cancellation `(R / t)² * (2 * (χ_S(x + t e_a) - χ_S(x))²) ≤ 9 π² / 2`
for every displacement step `1 ≤ t` and axis `a`. -/
lemma mul_interiorCutoff_sub_sq_le {R : ℝ} (hR : 0 < R) (S : Region d L)
    (a : Fin d.toNat) {t : ℕ} (ht : 1 ≤ t) (x : Sites d L) :
    let y := x + Pi.single a (t : ZMod L)
    (R / (t : ℝ)) ^ 2 * (2 * (interiorCutoff R S y - interiorCutoff R S x) ^ 2) ≤
      9 * Real.pi ^ 2 / 2 := by
  intro y
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  have hdist : (torusMaxDist x y : ℝ) ≤ (t : ℝ) := by
    have h1 := torusMaxDist_add_single_le x a t
    rw [Whitney.torusMaxDist_comm y x] at h1
    exact_mod_cast h1
  have hlip : |interiorCutoff R S y - interiorCutoff R S x| ≤
      (3 * Real.pi / 2) * ((t : ℝ) / R) := by
    rw [abs_sub_comm]
    refine (abs_interiorCutoff_sub_le hR S x y).trans ?_
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdist hR.le) (by positivity)
  have hsq : (interiorCutoff R S y - interiorCutoff R S x) ^ 2 ≤
      ((3 * Real.pi / 2) * ((t : ℝ) / R)) ^ 2 := by
    rw [← sq_abs (interiorCutoff R S y - interiorCutoff R S x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
  calc (R / (t : ℝ)) ^ 2 * (2 * (interiorCutoff R S y - interiorCutoff R S x) ^ 2)
      ≤ (R / (t : ℝ)) ^ 2 * (2 * ((3 * Real.pi / 2) * ((t : ℝ) / R)) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq zero_le_two) (sq_nonneg _)
    _ = 9 * Real.pi ^ 2 / 2 := by
        field_simp [hR.ne', ht_pos.ne']
        ring

/-- Every exterior site `u ∉ I` admits an exterior-rim witness `z₁ ∈ rim d Iᶜ` within
distance `(torusMaxDist u z₀ : ℝ) + 1` of `u` for any `z₀ ∈ I`. -/
lemma exists_mem_rim_compl_le_add_one (I : Region d L) {u z₀ : Sites d L}
    (hu : u ∉ I) (hz₀ : z₀ ∈ I) :
    ∃ z₁ ∈ rim d Iᶜ, (torusMaxDist u z₁ : ℝ) ≤ (torusMaxDist u z₀ : ℝ) + 1 := by
  obtain ⟨z', hz'rim, huz'⟩ := HotCubes.exists_mem_rim_le I hu hz₀
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz'rim
  obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp he
  obtain ⟨he1I, he2Ic⟩ := Finset.mem_product.mp hprod
  have hz₁_rim : e.2 ∈ rim d Iᶜ := by
    refine Finset.mem_image.mpr ⟨(e.2, e.1), ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he2Ic, ?_⟩, hadj.symm⟩
    simpa only [compl_compl] using he1I
  have hadj1 : (torusMaxDist e.1 e.2 : ℝ) ≤ 1 := by
    exact_mod_cast GluePrice.torusMaxDist_le_one_of_adj hadj
  have htri : (torusMaxDist u e.2 : ℝ) ≤
      (torusMaxDist u e.1 : ℝ) + (torusMaxDist e.1 e.2 : ℝ) := by
    exact_mod_cast GluePrice.torusMaxDist_triangle u e.1 e.2
  have huz'_r : (torusMaxDist u e.1 : ℝ) ≤ (torusMaxDist u z₀ : ℝ) := by
    exact_mod_cast huz'
  exact ⟨e.2, hz₁_rim, by linarith⟩

/-- If `u ∈ NearSurface.nearExt d ζ R I Y` lies within `8 * R` of `HotCubes.hotRegion q H_cubes`
and `v` is within `b` of `u` (`1 ≤ R`, `0 ≤ b`, `4 * ζ * R + b ≤ R`), then
`interiorCutoff R (extHotBoundary d R q I H_cubes)` vanishes at both `u` and `v`. -/
theorem interiorCutoff_eq_zero_of_nearExt_near_hot
    {R ζ b : ℝ} (hR : 1 ≤ R) (hb : 0 ≤ b) (hζb : 4 * ζ * R + b ≤ R)
    (q : ℕ) (I Y : Region d L) (H_cubes : Finset (Sites d L))
    {u v : Sites d L} (hu : u ∈ NearSurface.nearExt d ζ R I Y)
    (hhot : u ∈ thicken d (8 * R) (HotCubes.hotRegion q H_cubes))
    (huv : (torusMaxDist u v : ℝ) ≤ b) :
    let S_hot := extHotBoundary d R q I H_cubes
    interiorCutoff R S_hot u = 0 ∧ interiorCutoff R S_hot v = 0 := by
  intro S_hot
  have hR0 : 0 < R := by linarith
  rcases Finset.mem_inter.mp hu with ⟨huEY, huTh⟩
  have hu_notI : u ∉ I := Finset.mem_compl.mp (Finset.mem_inter.mp huEY).1
  obtain ⟨z₀, hz₀I, huz₀⟩ := (Finset.mem_filter.mp huTh).2
  obtain ⟨z₁, hz₁_rim, huz₁⟩ := exists_mem_rim_compl_le_add_one I hu_notI hz₀I
  obtain ⟨w_hot, hw_hot, huw⟩ := (Finset.mem_filter.mp hhot).2
  have hz₁u_le : (torusMaxDist z₁ u : ℝ) ≤ 2 * R := by
    rw [Whitney.torusMaxDist_comm z₁ u]
    linarith
  have hz₁w : (torusMaxDist z₁ w_hot : ℝ) ≤ 10 * R := by
    have htri : (torusMaxDist z₁ w_hot : ℝ) ≤
        (torusMaxDist z₁ u : ℝ) + (torusMaxDist u w_hot : ℝ) := by
      exact_mod_cast GluePrice.torusMaxDist_triangle z₁ u w_hot
    linarith
  have hz₁S : z₁ ∈ S_hot := Finset.mem_inter.mpr
    ⟨hz₁_rim, Finset.mem_filter.mpr ⟨Finset.mem_univ z₁, w_hot, hw_hot, hz₁w⟩⟩
  have hSne : S_hot.Nonempty := ⟨z₁, hz₁S⟩
  have hu_dist : (Whitney.torusDist S_hot u : ℝ) ≤ 3 * R := by
    have h1 : (Whitney.torusDist S_hot u : ℝ) ≤ (torusMaxDist u z₁ : ℝ) := by
      exact_mod_cast Whitney.torusDist_le_of_mem hz₁S
    linarith
  have hv_dist : (Whitney.torusDist S_hot v : ℝ) ≤ 3 * R := by
    have h1 : (Whitney.torusDist S_hot v : ℝ) ≤ (torusMaxDist v z₁ : ℝ) := by
      exact_mod_cast Whitney.torusDist_le_of_mem hz₁S
    have htri : (torusMaxDist v z₁ : ℝ) ≤
        (torusMaxDist v u : ℝ) + (torusMaxDist u z₁ : ℝ) := by
      exact_mod_cast GluePrice.torusMaxDist_triangle v u z₁
    rw [Whitney.torusMaxDist_comm v u] at htri
    linarith
  exact ⟨interiorCutoff_eq_zero_of_dist_le_three hR0 hSne hu_dist,
    interiorCutoff_eq_zero_of_dist_le_three hR0 hSne hv_dist⟩

end HotCutoff

/-! ## Section 2: Matching `retainedFactor` (`factorTilde`) with `NearSurface.nearSurfaceField` -/

section FactorComparison

variable {d : Dim} {L : ℕ} [NeZero L]

/-- `TruncatedPair.blochContraction ϑ v` agrees identically with `NearSurface.textureMatrix ϑ v`
for any `IsRadialCutoff ϑ Lϑ`. -/
lemma blochContraction_eq_textureMatrix {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsRadialCutoff ϑ Lϑ)
    (v : Fin 3 → ℝ) :
    blochContraction ϑ v = NearSurface.textureMatrix ϑ v := by
  unfold blochContraction NearSurface.textureMatrix
  have hnorm : NearSurface.vecNorm v = TruncatedPair.euclidNorm3 v := rfl
  have hdir : NearSurface.dirOf v = (TruncatedPair.euclidNorm3 v)⁻¹ • v := rfl
  rw [hnorm, hdir]
  by_cases hv : TruncatedPair.euclidNorm3 v ≤ 1 / 2
  · rw [ite_eq_left hv, hϑ.zero_of_le_half _ hv, Complex.ofReal_zero, zero_smul]
  · rw [ite_eq_right hv]

lemma smoothedBloch_whitney_eq (ς : ℝ) (kc : ℕ) (I : Region d L) (p : Pair d L)
    (x : Sites d L) :
    smoothedBloch Iᶜ (Whitney.whitneyKernel d L ς kc Iᶜ) p.χ x =
      NearSurface.whitneyDir ς kc I p x := by
  funext a
  rw [NearSurface.whitneyDir_apply, Whitney.whitneyS_eq_sum_kernel]
  rfl

lemma smoothedCol_whitney_eq (ς : ℝ) (kc : ℕ) (I : Region d L) (p : Pair d L)
    (k : Orb d L) (x : Sites d L) :
    smoothedCol Iᶜ (Whitney.whitneyKernel d L ς kc Iᶜ) p k x =
      NearSurface.col (NearSurface.whitneyField ς kc I p) x k := by
  funext i
  rw [NearSurface.whitneyField_eq_sum_kernel]
  simp [smoothedCol]

/-- Exact entrywise relationship between `retainedFactor` and `NearSurface.nearSurfaceField`:
on `I` it scales by `χ_S x`, and on `Iᶜ` it scales by `χ_S x * φ x`. -/
theorem retainedFactor_whitney_apply {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsRadialCutoff ϑ Lϑ)
    (ς : ℝ) (kc : ℕ) (I : Region d L) (χ_S φ : Sites d L → ℝ) (p : Pair d L)
    (x : Sites d L) (i : Fin 2) (k : Orb d L) :
    let S := Whitney.whitneyKernel d L ς kc Iᶜ
    let F1 := NearSurface.nearSurfaceField ϑ ς kc I p
    retainedFactor ϑ I S χ_S φ p (x, i) k =
      ((if x ∈ I then χ_S x else χ_S x * φ x : ℝ) : ℂ) * F1 (x, i) k := by
  intro S F1
  by_cases hx : x ∈ I
  · rw [ite_eq_left hx, retainedFactor_apply_of_mem_interior ϑ I S χ_S φ p hx i k]
    have hF1 : F1 (x, i) k = p.F (x, i) k :=
      congrFun (NearSurface.col_nearSurfaceField_of_mem hx k) i
    rw [hF1]
  · have hxE : x ∈ Iᶜ := Finset.mem_compl.mpr hx
    rw [ite_eq_right hx, retainedFactor_apply_of_mem_exterior ϑ I S χ_S φ p hxE i k,
      smoothedBloch_whitney_eq, smoothedCol_whitney_eq,
      blochContraction_eq_textureMatrix hϑ]
    have hF1 : F1 (x, i) k = NearSurface.textureField ϑ ς kc I p (x, i) k :=
      congrFun (NearSurface.col_nearSurfaceField_of_notMem hx k) i
    rw [hF1]
    rfl

/-- Near the surface (`scaledIntDist R w I x ≤ 1`, `1 ≤ w`), `collarPhi R w I N_cells x = 1`
for every exterior site `x ∈ Iᶜ`, independently of `N_cells` (even when `N_cells` is enlarged
near hot cubes). -/
lemma collarPhi_eq_one_of_scaledIntDist_le_one {R w : ℝ} (hw : 1 ≤ w)
    (I N_cells : Region d L) {x : Sites d L} (hx : x ∈ Iᶜ)
    (hu : scaledIntDist R w I x ≤ 1) :
    collarPhi R w I N_cells x = 1 := by
  have hw0 : 0 < w := by linarith
  unfold collarPhi
  rw [ite_eq_left hx]
  dsimp only
  have hdiv : scaledIntDist R w I x / w - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hw0]
    exact hu.trans hw
  have hphi1 : collarPhi1 w (scaledIntDist R w I x) = 1 := by
    unfold collarPhi1 collarPhiAngle
    rw [clampUnit_of_nonpos hdiv, mul_zero, Real.cos_zero]
  have hj1 : collarJ (scaledIntDist R w I x) = 1 := by
    unfold collarJ
    exact clampUnit_of_one_le (by linarith)
  have hmax1 : max (collarG R N_cells x) (collarJ (scaledIntDist R w I x)) = 1 := by
    rw [hj1]
    exact max_eq_right (clampUnit_le_one _)
  rw [hphi1, hmax1, mul_one]

/-- On every site `x` (interior or exterior) with `x ∈ I ∨ scaledIntDist R w I x ≤ 1` (`1 ≤ w`),
`retainedFactor` with `φ = collarPhi R w I N_cells` equals `χ_S(x) * F¹(x)`. -/
theorem retainedFactor_eq_mul_nearSurfaceField_of_le_one
    {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsRadialCutoff ϑ Lϑ)
    {R w : ℝ} (hw : 1 ≤ w) (ς : ℝ) (kc : ℕ) (I N_cells : Region d L)
    (χ_S : Sites d L → ℝ) (p : Pair d L)
    {x : Sites d L} (hx : x ∈ I ∨ scaledIntDist R w I x ≤ 1)
    (i : Fin 2) (k : Orb d L) :
    let S := Whitney.whitneyKernel d L ς kc Iᶜ
    let F1 := NearSurface.nearSurfaceField ϑ ς kc I p
    retainedFactor ϑ I S χ_S (collarPhi R w I N_cells) p (x, i) k =
      (χ_S x : ℂ) * F1 (x, i) k := by
  intro S F1
  rw [retainedFactor_whitney_apply hϑ ς kc I χ_S (collarPhi R w I N_cells) p x i k]
  by_cases hxI : x ∈ I
  · rw [ite_eq_left hxI]
  · have hxE : x ∈ Iᶜ := Finset.mem_compl.mpr hxI
    have hu : scaledIntDist R w I x ≤ 1 := hx.resolve_left hxI
    rw [ite_eq_right hxI, collarPhi_eq_one_of_scaledIntDist_le_one hw I N_cells hxE hu, mul_one]

/-- Both endpoints of any active near-surface shifted pair `(x, x + t e_a)` (`t < W.stop`,
`4 * ζ * R + W.stop ≤ R`, `0 < R`) satisfy `w_pt ∈ I ∨ scaledIntDist R w I w_pt ≤ 1`. -/
lemma nearExt_pair_scaledIntDist_le_one
    {R w ζ : ℝ} (hR : 0 < R) {W : Window} (hζW : 4 * ζ * R + (W.stop : ℝ) ≤ R)
    {I Y : Region d L} {a : Fin d.toNat} {t : ℕ} (ht : t < W.stop) {x : Sites d L}
    (hact : x ∈ NearSurface.nearExt d ζ R I Y ∨
      x + Pi.single a (t : ZMod L) ∈ NearSurface.nearExt d ζ R I Y) :
    let y := x + Pi.single a (t : ZMod L)
    I.Nonempty ∧
      (x ∈ I ∨ scaledIntDist R w I x ≤ 1) ∧
      (y ∈ I ∨ scaledIntDist R w I y ≤ 1) := by
  set y := x + Pi.single a (t : ZMod L)
  have ht_stop : (t : ℝ) ≤ (W.stop : ℝ) := by exact_mod_cast ht.le
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hxy : (torusMaxDist x y : ℝ) ≤ (t : ℝ) := by
    have h1 := torusMaxDist_add_single_le x a t
    rw [Whitney.torusMaxDist_comm y x] at h1
    exact_mod_cast h1
  have haux : ∀ u v : Sites d L,
      u ∈ NearSurface.nearExt d ζ R I Y →
      (torusMaxDist u v : ℝ) ≤ (t : ℝ) →
      I.Nonempty ∧
        (u ∈ I ∨ scaledIntDist R w I u ≤ 1) ∧
        (v ∈ I ∨ scaledIntDist R w I v ≤ 1) := by
    intro u v hu huv
    rcases Finset.mem_inter.mp hu with ⟨_, huTh⟩
    obtain ⟨z₀, hz₀I, huz₀⟩ := (Finset.mem_filter.mp huTh).2
    have hIne : I.Nonempty := ⟨z₀, hz₀I⟩
    have hu_le : scaledIntDist R w I u ≤ 1 := by
      unfold scaledIntDist
      rw [ite_eq_left hIne, div_le_one hR]
      have h1 : (Whitney.torusDist I u : ℝ) ≤ (torusMaxDist u z₀ : ℝ) := by
        exact_mod_cast Whitney.torusDist_le_of_mem hz₀I
      linarith
    have hv_le : scaledIntDist R w I v ≤ 1 := by
      unfold scaledIntDist
      rw [ite_eq_left hIne, div_le_one hR]
      have h1 : (Whitney.torusDist I v : ℝ) ≤ (torusMaxDist v z₀ : ℝ) := by
        exact_mod_cast Whitney.torusDist_le_of_mem hz₀I
      have htri : (torusMaxDist v z₀ : ℝ) ≤
          (torusMaxDist v u : ℝ) + (torusMaxDist u z₀ : ℝ) := by
        exact_mod_cast GluePrice.torusMaxDist_triangle v u z₀
      rw [Whitney.torusMaxDist_comm v u] at htri
      linarith
    exact ⟨hIne, Or.inr hu_le, Or.inr hv_le⟩
  rcases hact with hxZ | hyZ
  · exact haux x y hxZ hxy
  · rw [Whitney.torusMaxDist_comm x y] at hxy
    obtain ⟨hIne, hy1, hx1⟩ := haux y x hyZ hxy
    exact ⟨hIne, hx1, hy1⟩

@[simp]
lemma mkConcreteCollarDatum_χ_S {ι₀ : Type*} [DecidableEq ι₀]
    {R w : ℝ} (hR : 0 < R) (hw : 2 ≤ w)
    (I N_cells : Region d L)
    {S_hot : Finset (Sites d L)} (hShot : S_hot ⊆ Iᶜ)
    (ϑ : ℝ → ℝ) (S : Sites d L → Sites d L → ℝ)
    (p : Pair d L) {χ₀ : Spinor} (hχ₀ : sq2 χ₀ = 1)
    (K_inner : Finset ι₀) (τ_inner : ι₀ → Sites d L → ℝ)
    (hτ_part : ∀ x, collarPsi R w I N_cells S p χ₀ x ≠ 0 →
      seaExtTheta R w I x < 1 → ∑ k ∈ K_inner, (τ_inner k x) ^ 2 = 1)
    (hτ_var : ∀ k ∈ K_inner, ∀ x y : Sites d L,
      collarPsi R w I N_cells S p χ₀ x *
        seaCombinedTheta R w I τ_inner (some k) x ≠ 0 →
      collarPsi R w I N_cells S p χ₀ y *
        seaCombinedTheta R w I τ_inner (some k) y ≠ 0 →
      ∑ a : Fin 3,
        (collarTurnDir R w I S p χ₀ x a - collarTurnDir R w I S p χ₀ y a) ^ 2 ≤ 1) :
    (mkConcreteCollarDatum hR hw I N_cells hShot ϑ S p hχ₀
      K_inner τ_inner hτ_part hτ_var).χ_S = interiorCutoff R S_hot := rfl

@[simp]
lemma mkConcreteCollarDatum_factorTilde {ι₀ : Type*} [DecidableEq ι₀]
    {R w : ℝ} (hR : 0 < R) (hw : 2 ≤ w)
    (I N_cells : Region d L)
    {S_hot : Finset (Sites d L)} (hShot : S_hot ⊆ Iᶜ)
    (ϑ : ℝ → ℝ) (S : Sites d L → Sites d L → ℝ)
    (p : Pair d L) {χ₀ : Spinor} (hχ₀ : sq2 χ₀ = 1)
    (K_inner : Finset ι₀) (τ_inner : ι₀ → Sites d L → ℝ)
    (hτ_part : ∀ x, collarPsi R w I N_cells S p χ₀ x ≠ 0 →
      seaExtTheta R w I x < 1 → ∑ k ∈ K_inner, (τ_inner k x) ^ 2 = 1)
    (hτ_var : ∀ k ∈ K_inner, ∀ x y : Sites d L,
      collarPsi R w I N_cells S p χ₀ x *
        seaCombinedTheta R w I τ_inner (some k) x ≠ 0 →
      collarPsi R w I N_cells S p χ₀ y *
        seaCombinedTheta R w I τ_inner (some k) y ≠ 0 →
      ∑ a : Fin 3,
        (collarTurnDir R w I S p χ₀ x a - collarTurnDir R w I S p χ₀ y a) ^ 2 ≤ 1) :
    (mkConcreteCollarDatum hR hw I N_cells hShot ϑ S p hχ₀
      K_inner τ_inner hτ_part hτ_var).factorTilde =
      retainedFactor ϑ I S (interiorCutoff R S_hot) (collarPhi R w I N_cells) p := rfl

@[simp]
lemma patchCollar_χ_S
    {R w : ℝ} (hR : 0 < R) (hw : 24 ≤ w) (hwR : 64 ≤ w * R)
    (I N : Region d L) {S_hot : Region d L} (hot : S_hot ⊆ Iᶜ)
    (ϑ : ℝ → ℝ) (S : Sites d L → Sites d L → ℝ) (p : Pair d L)
    {u : Spinor} (hu : sq2 u = 1)
    (hs : JointState.SlowOn R w I N (collarTexDir I S p u)) :
    (patchCollar hR hw hwR I N hot ϑ S p hu hs).χ_S = interiorCutoff R S_hot := rfl

@[simp]
lemma patchCollar_factorTilde
    {R w : ℝ} (hR : 0 < R) (hw : 24 ≤ w) (hwR : 64 ≤ w * R)
    (I N : Region d L) {S_hot : Region d L} (hot : S_hot ⊆ Iᶜ)
    (ϑ : ℝ → ℝ) (S : Sites d L → Sites d L → ℝ) (p : Pair d L)
    {u : Spinor} (hu : sq2 u = 1)
    (hs : JointState.SlowOn R w I N (collarTexDir I S p u)) :
    (patchCollar hR hw hwR I N hot ϑ S p hu hs).factorTilde =
      retainedFactor ϑ I S (interiorCutoff R S_hot) (collarPhi R w I N) p := rfl

end FactorComparison

/-! ## Section 3: Local hot-scaled near-edge kinetic bound and hot-region vanishing -/

section LocalNearBound

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Two-orientation spinor attenuation inequality: for `|c₁| ≤ 1` and `|c₂| ≤ 1`,
`sq2 ((c₂ : ℂ) • v₂ - (c₁ : ℂ) • v₁)` is bounded both with `sq2 v₁` and with `sq2 v₂`. -/
lemma sq2_attenuated_sub_le_left {c₁ c₂ : ℝ} (hc₂ : |c₂| ≤ 1) (v₁ v₂ : Spinor) :
    sq2 ((c₂ : ℂ) • v₂ - (c₁ : ℂ) • v₁) ≤
      2 * sq2 (v₂ - v₁) + 2 * (c₂ - c₁) ^ 2 * sq2 v₁ := by
  have hcoord : ∀ i : Fin 2,
      ‖(c₂ : ℂ) * v₂ i - (c₁ : ℂ) * v₁ i‖ ^ 2 ≤
        2 * ‖v₂ i - v₁ i‖ ^ 2 + 2 * (c₂ - c₁) ^ 2 * ‖v₁ i‖ ^ 2 := by
    intro i
    have h1 := HotCubes.norm_attenuated_sub_sq_le hc₂ (v₂ i) (v₁ i) (c₂ := c₁)
    simp only [Complex.real_smul] at h1
    rw [norm_sub_rev ((c₁ : ℂ) * v₁ i) ((c₂ : ℂ) * v₂ i),
      norm_sub_rev (v₁ i) (v₂ i),
      show (c₁ - c₂) ^ 2 = (c₂ - c₁) ^ 2 by ring] at h1
    exact h1
  unfold sq2
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  linarith [hcoord 0, hcoord 1]

lemma sq2_attenuated_sub_le_right {c₁ c₂ : ℝ} (hc₁ : |c₁| ≤ 1) (v₁ v₂ : Spinor) :
    sq2 ((c₂ : ℂ) • v₂ - (c₁ : ℂ) • v₁) ≤
      2 * sq2 (v₂ - v₁) + 2 * (c₂ - c₁) ^ 2 * sq2 v₂ := by
  have hcoord : ∀ i : Fin 2,
      ‖(c₂ : ℂ) * v₂ i - (c₁ : ℂ) * v₁ i‖ ^ 2 ≤
        2 * ‖v₂ i - v₁ i‖ ^ 2 + 2 * (c₂ - c₁) ^ 2 * ‖v₂ i‖ ^ 2 := by
    intro i
    have h1 := HotCubes.norm_attenuated_sub_sq_le hc₁ (v₁ i) (v₂ i) (c₂ := c₂)
    simpa only [Complex.real_smul] using h1
  unfold sq2
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  linarith [hcoord 0, hcoord 1]

lemma nearPairQ_nonneg (F : Kernel d L) (W : Window) (ζ R : ℝ) (I Y : Region d L) :
    0 ≤ NearSurface.nearPairQ F W ζ R I Y := by
  unfold NearSurface.nearPairQ HubbardFerro.scaleAvg NearSurface.nearShifted
  refine Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => ?_)))
  dsimp only
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
  · exact le_rfl

lemma tildeQGen_nonneg (ϑ : ℝ → ℝ) (W : Window) (ς : ℝ) (kc : ℕ) (ζ R : ℝ)
    (p : Pair d L) (I Y : Region d L) :
    0 ≤ NearSurface.tildeQGen ϑ W ς kc ζ R p I Y :=
  add_nonneg (nearPairQ_nonneg _ W ζ R I Y) (NearSurface.localTrace_nonneg p _)

/-- Support localization of `Whitney.whitneyKernel d L ς kc Iᶜ u z` for `u ∈ nearExt d ζ R I Y`:
every `z` with `whitneyKernel ... u z ≠ 0` lies in `Iᶜ`, within `ζ * R` of `Y`, at distance
at most `5 * ζ * R` from `I` (hence in `thicken d (ζ * R) Y ∩ thicken d (5 * ζ * R) (rim d I ∪ rim d Iᶜ)`). -/
lemma whitneyKernel_support_of_nearExt
    {R ζ ς : ℝ} (hR : 0 < R) (hζ : 0 < ζ) (_hς₀ : 0 < ς) (hς₁ : ς ≤ 1)
    {kc : ℕ} (hL : 2 ^ kc ∣ L) (hkc : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    {I Y : Region d L} {u z : Sites d L}
    (hu : u ∈ NearSurface.nearExt d ζ R I Y)
    (hker : Whitney.whitneyKernel d L ς kc Iᶜ u z ≠ 0) :
    z ∈ Iᶜ ∧
      (torusMaxDist u z : ℝ) ≤ ς * ζ * R ∧
      1 ≤ Whitney.torusDist I z ∧
      (Whitney.torusDist I z : ℝ) ≤ 5 * ζ * R ∧
      z ∈ thicken d (ζ * R) Y ∩ thicken d (5 * ζ * R) (rim d I ∪ rim d Iᶜ) := by
  rcases Finset.mem_inter.mp hu with ⟨huEY, huTh⟩
  rcases Finset.mem_inter.mp huEY with ⟨huE, huY⟩
  obtain ⟨z₀, hz₀I, huz₀⟩ := (Finset.mem_filter.mp huTh).2
  have hIne : I.Nonempty := ⟨z₀, hz₀I⟩
  have hIcc : (Iᶜ)ᶜ.Nonempty := by simpa only [compl_compl] using hIne
  have hzE : z ∈ Iᶜ := by
    by_contra hz_not
    exact hker (Whitney.whitneyKernel_eq_zero_of_notMem_right u hz_not)
  have huz_lt : (torusMaxDist u z : ℝ) < Whitney.whitneyScale ς kc I u := by
    by_contra hge
    push Not at hge
    have hge' : Whitney.whitneyScale ς kc (Iᶜ)ᶜ u ≤ (torusMaxDist u z : ℝ) := by
      simpa only [compl_compl] using hge
    exact hker (Whitney.whitneyKernel_eq_zero_of_dist_ge hL hIcc hge')
  have huz_le : (torusMaxDist u z : ℝ) ≤ ς * ζ * R :=
    huz_lt.le.trans ((Whitney.whitneyScale_le_maxScale ς kc I u).trans hkc)
  have hζR_nn : 0 ≤ ζ * R := by positivity
  have h5ζR_nn : 0 ≤ 5 * ζ * R := by positivity
  have huz_ζ : (torusMaxDist u z : ℝ) ≤ ζ * R :=
    huz_le.trans (by nlinarith)
  have hz1 : 1 ≤ Whitney.torusDist I z :=
    Whitney.torusDist_pos_of_notMem hIne (Finset.mem_compl.mp hzE)
  have hu_dist : (Whitney.torusDist I u : ℝ) ≤ 4 * ζ * R := by
    have h1 : (Whitney.torusDist I u : ℝ) ≤ (torusMaxDist u z₀ : ℝ) := by
      exact_mod_cast Whitney.torusDist_le_of_mem hz₀I
    exact h1.trans huz₀
  have hz_dist : (Whitney.torusDist I z : ℝ) ≤ 5 * ζ * R := by
    have htri : (Whitney.torusDist I z : ℝ) ≤
        (Whitney.torusDist I u : ℝ) + (torusMaxDist z u : ℝ) := by
      exact_mod_cast Whitney.torusDist_le_add_torusMaxDist I z u
    rw [Whitney.torusMaxDist_comm z u] at htri
    linarith
  have hz_Ystar : z ∈ thicken d (ζ * R) Y := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, u, huY, ?_⟩
    rw [Whitney.torusMaxDist_comm z u]
    exact huz_ζ
  have hz_thI : z ∈ thicken d (5 * ζ * R) I := by
    obtain ⟨wI, hwI, hzwI⟩ := Whitney.exists_mem_torusDist hIne z
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, wI, hwI, ?_⟩
    have heq : (torusMaxDist z wI : ℝ) = (Whitney.torusDist I z : ℝ) := by
      exact_mod_cast hzwI.symm
    linarith
  have hz_thIc : z ∈ thicken d (5 * ζ * R) Iᶜ :=
    NearSurface.mem_thicken_self h5ζR_nn hzE
  have hz_rim : z ∈ thicken d (5 * ζ * R) (rim d I ∪ rim d Iᶜ) :=
    NearSurface.thicken_inter_thicken_compl_subset_rim I (Finset.mem_inter.mpr ⟨hz_thI, hz_thIc⟩)
  exact ⟨hzE, huz_le, hz1, hz_dist, Finset.mem_inter.mpr ⟨hz_Ystar, hz_rim⟩⟩

/-- Pointwise bound on `siteNormSq (nearSurfaceField ϑ ς kc I p) u` for `u ∈ Iᶜ` via the
sub-Markov Whitney kernel and `IsRadialCutoff` contraction. -/
lemma siteNormSq_nearSurfaceField_le {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsRadialCutoff ϑ Lϑ)
    {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L) (I : Region d L) (p : Pair d L)
    {u : Sites d L} (hu : u ∈ Iᶜ) :
    NearSurface.siteNormSq (NearSurface.nearSurfaceField ϑ ς kc I p) u ≤
      ∑ z ∈ Iᶜ, Whitney.whitneyKernel d L ς kc Iᶜ u z * NearSurface.siteNormSq p.F z := by
  have hu_notI : u ∉ I := Finset.mem_compl.mp hu
  have hcol_le : ∀ k : Orb d L,
      sq2 (NearSurface.col (NearSurface.nearSurfaceField ϑ ς kc I p) u k) ≤
        sq2 (NearSurface.col (NearSurface.whitneyField ς kc I p) u k) := by
    intro k
    rw [NearSurface.col_nearSurfaceField_of_notMem hu_notI k, NearSurface.col_textureField,
      ← blochContraction_eq_textureMatrix hϑ]
    exact sq2_blochContraction_mulVec_le hϑ _ _
  calc NearSurface.siteNormSq (NearSurface.nearSurfaceField ϑ ς kc I p) u
      ≤ NearSurface.siteNormSq (NearSurface.whitneyField ς kc I p) u :=
        Finset.sum_le_sum fun k _ => hcol_le k
    _ ≤ Whitney.whitneyS d L ς kc Iᶜ (NearSurface.siteNormSq p.F) u :=
        NearSurface.siteNormSq_whitneyField_le hL I p u
    _ = ∑ z ∈ Iᶜ, Whitney.whitneyKernel d L ς kc Iᶜ u z * NearSurface.siteNormSq p.F z := by
        rw [Whitney.whitneyS_eq_sum_kernel]
        simp [smul_eq_mul]

/-- Summing `siteNormSq F¹` over any subset `U ⊆ NearSurface.nearExt d ζ R I Y` is bounded by
`p.localTrace` on any subset `L_trace ⊆ Iᶜ` containing the Whitney-kernel support of `U`. -/
lemma sum_siteNormSq_nearExt_le_localTrace
    {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsRadialCutoff ϑ Lϑ)
    {ς ζ R : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (I Y : Region d L) (p : Pair d L)
    {U L_trace : Region d L}
    (hU : U ⊆ NearSurface.nearExt d ζ R I Y)
    (hL_sub : L_trace ⊆ Iᶜ)
    (hsupp : ∀ u ∈ U, ∀ z ∈ Iᶜ, Whitney.whitneyKernel d L ς kc Iᶜ u z ≠ 0 → z ∈ L_trace) :
    (∑ u ∈ U, NearSurface.siteNormSq (NearSurface.nearSurfaceField ϑ ς kc I p) u) ≤
      p.localTrace L_trace := by
  have hU_Ic : ∀ u ∈ U, u ∈ Iᶜ := fun u hu =>
    (Finset.mem_inter.mp (Finset.mem_inter.mp (hU hu)).1).1
  have hpt : ∀ u ∈ U,
      NearSurface.siteNormSq (NearSurface.nearSurfaceField ϑ ς kc I p) u ≤
        ∑ z ∈ L_trace, Whitney.whitneyKernel d L ς kc Iᶜ u z * NearSurface.siteNormSq p.F z := by
    intro u hu
    refine (siteNormSq_nearSurfaceField_le hϑ hL I p (hU_Ic u hu)).trans (le_of_eq ?_)
    symm
    refine Finset.sum_subset hL_sub fun z hzIc hz_not => ?_
    by_cases hker : Whitney.whitneyKernel d L ς kc Iᶜ u z = 0
    · rw [hker, zero_mul]
    · exact (hz_not (hsupp u hu z hzIc hker)).elim
  calc (∑ u ∈ U, NearSurface.siteNormSq (NearSurface.nearSurfaceField ϑ ς kc I p) u)
      ≤ ∑ u ∈ U, ∑ z ∈ L_trace,
          Whitney.whitneyKernel d L ς kc Iᶜ u z * NearSurface.siteNormSq p.F z :=
        Finset.sum_le_sum hpt
    _ = ∑ z ∈ L_trace,
          (∑ u ∈ U, Whitney.whitneyKernel d L ς kc Iᶜ z u) * NearSurface.siteNormSq p.F z := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ => by rw [Whitney.whitneyKernel_comm]
    _ ≤ ∑ z ∈ L_trace, NearSurface.siteNormSq p.F z := by
        refine Finset.sum_le_sum fun z hz => ?_
        have hU_sub_Ic : U ⊆ Iᶜ := fun u hu => hU_Ic u hu
        have hsum1 : (∑ u ∈ U, Whitney.whitneyKernel d L ς kc Iᶜ z u) ≤ 1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg hU_sub_Ic
            fun _ _ _ => Whitney.whitneyKernel_nonneg ς kc Iᶜ z _).trans_eq
            (Whitney.sum_whitneyKernel_eq_one hL (hL_sub hz))
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hsum1 (NearSurface.siteNormSq_nonneg p.F z)
    _ = p.localTrace L_trace := NearSurface.sum_siteNormSq_eq_localTrace p L_trace

/-- **Local Near-Surface Hot-Cutoff Kinetic Bound (for arbitrary `S_hot` and `Y`)**:
uses `TruncatedPair.nearPairQ_eq` (`TruncatedSmooth.nearPairQ_eq`) to bound the new pair form
`exteriorTouchQ W R F̃ (NearSurface.nearExt d ζ R I Y)` after hot scaling `χ_S = interiorCutoff R S_hot`
by `2` times the unscaled near energy `NearSurface.nearPairQ F¹ W ζ R I Y` plus
`hotNearFactorConst d` (`9 d π²`) times a trace charge localized to the near layer
`Y^* ∩ (∂I)^{(5 ζ R)}`. -/
theorem exteriorTouchQ_nearExt_retainedFactor_le
    {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsRadialCutoff ϑ Lϑ)
    {R w ζ ς : ℝ} (hR : 0 < R) (hw : 1 ≤ w) (hζ : 0 < ζ)
    (hς₀ : 0 < ς) (hς₁ : ς ≤ 1)
    {kc : ℕ} (hL : 2 ^ kc ∣ L) (hkc : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (W : Window) (hζW : 4 * ζ * R + (W.stop : ℝ) ≤ R)
    (I N_cells S_hot Y : Region d L) (p : Pair d L) :
    let S := Whitney.whitneyKernel d L ς kc Iᶜ
    let χ_S := interiorCutoff R S_hot
    let φ := collarPhi R w I N_cells
    let F_tilde := retainedFactor ϑ I S χ_S φ p
    let F1 := NearSurface.nearSurfaceField ϑ ς kc I p
    let L_Y := thicken d (ζ * R) Y ∩ thicken d (5 * ζ * R) (rim d I ∪ rim d Iᶜ)
    exteriorTouchQ W R F_tilde (NearSurface.nearExt d ζ R I Y) ≤
      2 * NearSurface.nearPairQ F1 W ζ R I Y +
        hotNearFactorConst d * p.localTrace L_Y := by
  intro S χ_S φ F_tilde F1 L_Y
  rw [← TruncatedPair.nearPairQ_eq F_tilde W ζ R I Y]
  let Z := NearSurface.nearExt d ζ R I Y
  let massZ := ∑ u ∈ Z, NearSurface.siteNormSq F1 u
  -- Step 1: Bound `nearPairQ F_tilde` by `2 * nearPairQ F1 + hotNearFactorConst d * massZ`
  have hstep1 :
      NearSurface.nearPairQ F_tilde W ζ R I Y ≤
        2 * NearSurface.nearPairQ F1 W ζ R I Y +
          hotNearFactorConst d * massZ := by
    have hconst_sum :
        hotNearFactorConst d * massZ =
          ∑ _a : Fin d.toNat, (9 * Real.pi ^ 2) * massZ := by
      unfold hotNearFactorConst
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hconst_sum]
    unfold NearSurface.nearPairQ
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← scaleAvg_const_mul W.n W.s 2,
      ← scaleAvg_const_eq W.blocks W.first ((9 * Real.pi ^ 2) * massZ),
      ← scaleAvg_add]
    refine scaleAvg_mono_window W fun t ht_lo ht_hi => ?_
    have ht1 : 1 ≤ t := W.first.trans ht_lo
    unfold NearSurface.nearShifted
    change (R / (t : ℝ)) ^ 2 * (∑ x : Sites d L,
        if x ∈ Z ∨ x + Pi.single a (t : ZMod L) ∈ Z then
          ∑ k : Orb d L, sq2 (NearSurface.kernelDelta F_tilde x (x + Pi.single a (t : ZMod L)) k)
        else 0) ≤
      2 * ((R / (t : ℝ)) ^ 2 * ∑ x : Sites d L,
        if x ∈ Z ∨ x + Pi.single a (t : ZMod L) ∈ Z then
          ∑ k : Orb d L, sq2 (NearSurface.kernelDelta F1 x (x + Pi.single a (t : ZMod L)) k)
        else 0) +
      9 * Real.pi ^ 2 * massZ
    have hmass_shift :
        9 * Real.pi ^ 2 * massZ =
          ∑ x : Sites d L,
            (9 * Real.pi ^ 2 / 2) *
              ((if x ∈ Z then NearSurface.siteNormSq F1 x else 0) +
               (if x + Pi.single a (t : ZMod L) ∈ Z then
                 NearSurface.siteNormSq F1 (x + Pi.single a (t : ZMod L))
                else 0)) := by
      have h1 : (∑ x : Sites d L, if x ∈ Z then NearSurface.siteNormSq F1 x else 0) = massZ := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have h2 : (∑ x : Sites d L,
          if x + Pi.single a (t : ZMod L) ∈ Z then
            NearSurface.siteNormSq F1 (x + Pi.single a (t : ZMod L))
          else 0) = massZ := by
        rw [← h1]
        exact Fintype.sum_equiv (Equiv.addRight (Pi.single a (t : ZMod L))) _ _ fun _ => rfl
      rw [← Finset.mul_sum, Finset.sum_add_distrib, h1, h2]
      ring
    have hlhs_sum :
        (R / (t : ℝ)) ^ 2 * (∑ x : Sites d L,
          if x ∈ Z ∨ x + Pi.single a (t : ZMod L) ∈ Z then
            ∑ k : Orb d L, sq2 (NearSurface.kernelDelta F_tilde x (x + Pi.single a (t : ZMod L)) k)
          else 0) =
        ∑ x : Sites d L,
          (R / (t : ℝ)) ^ 2 *
            (if x ∈ Z ∨ x + Pi.single a (t : ZMod L) ∈ Z then
              ∑ k : Orb d L, sq2 (NearSurface.kernelDelta F_tilde x (x + Pi.single a (t : ZMod L)) k)
             else 0) := Finset.mul_sum _ _ _
    have hrhs1_sum :
        2 * ((R / (t : ℝ)) ^ 2 * ∑ x : Sites d L,
          if x ∈ Z ∨ x + Pi.single a (t : ZMod L) ∈ Z then
            ∑ k : Orb d L, sq2 (NearSurface.kernelDelta F1 x (x + Pi.single a (t : ZMod L)) k)
          else 0) =
        ∑ x : Sites d L,
          2 * ((R / (t : ℝ)) ^ 2 *
            (if x ∈ Z ∨ x + Pi.single a (t : ZMod L) ∈ Z then
              ∑ k : Orb d L, sq2 (NearSurface.kernelDelta F1 x (x + Pi.single a (t : ZMod L)) k)
             else 0)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hlhs_sum, hrhs1_sum, hmass_shift, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    set y := x + Pi.single a (t : ZMod L)
    by_cases hact : x ∈ Z ∨ y ∈ Z
    · rw [ite_eq_left hact, ite_eq_left hact]
      obtain ⟨_, hx_le1, hy_le1⟩ := nearExt_pair_scaledIntDist_le_one hR hζW ht_hi hact
      have hFx : ∀ (i : Fin 2) (k : Orb d L), F_tilde (x, i) k = (χ_S x : ℂ) * F1 (x, i) k :=
        retainedFactor_eq_mul_nearSurfaceField_of_le_one hϑ hw ς kc I N_cells χ_S p hx_le1
      have hFy : ∀ (i : Fin 2) (k : Orb d L), F_tilde (y, i) k = (χ_S y : ℂ) * F1 (y, i) k :=
        retainedFactor_eq_mul_nearSurfaceField_of_le_one hϑ hw ς kc I N_cells χ_S p hy_le1
      have hdelta_eq : ∀ k : Orb d L,
          NearSurface.kernelDelta F_tilde x y k =
            (χ_S y : ℂ) • NearSurface.col F1 y k - (χ_S x : ℂ) • NearSurface.col F1 x k := by
        intro k
        funext i
        simp [NearSurface.kernelDelta, NearSurface.col, hFx i k, hFy i k]
      have hchi_step := mul_interiorCutoff_sub_sq_le hR S_hot a ht1 x
      by_cases hxZ : x ∈ Z
      · have hpt_k : ∀ k : Orb d L,
            sq2 (NearSurface.kernelDelta F_tilde x y k) ≤
              2 * sq2 (NearSurface.kernelDelta F1 x y k) +
                2 * (χ_S y - χ_S x) ^ 2 * sq2 (NearSurface.col F1 x k) := by
          intro k
          rw [hdelta_eq k]
          exact sq2_attenuated_sub_le_left (abs_interiorCutoff_le_one R S_hot y)
            (NearSurface.col F1 x k) (NearSurface.col F1 y k)
        have hsum_k :
            (∑ k : Orb d L, sq2 (NearSurface.kernelDelta F_tilde x y k)) ≤
              2 * (∑ k : Orb d L, sq2 (NearSurface.kernelDelta F1 x y k)) +
                2 * (χ_S y - χ_S x) ^ 2 * NearSurface.siteNormSq F1 x := by
          refine (Finset.sum_le_sum fun k _ => hpt_k k).trans (le_of_eq ?_)
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          rfl
        have hm := mul_le_mul_of_nonneg_left hsum_k (sq_nonneg (R / (t : ℝ)))
        have hnn_y : 0 ≤ if y ∈ Z then NearSurface.siteNormSq F1 y else 0 := by
          split_ifs
          · exact NearSurface.siteNormSq_nonneg F1 y
          · exact le_rfl
        have hmass_x := mul_le_mul_of_nonneg_right hchi_step (NearSurface.siteNormSq_nonneg F1 x)
        rw [ite_eq_left hxZ]
        nlinarith
      · have hyZ : y ∈ Z := hact.resolve_left hxZ
        have hpt_k : ∀ k : Orb d L,
            sq2 (NearSurface.kernelDelta F_tilde x y k) ≤
              2 * sq2 (NearSurface.kernelDelta F1 x y k) +
                2 * (χ_S y - χ_S x) ^ 2 * sq2 (NearSurface.col F1 y k) := by
          intro k
          rw [hdelta_eq k]
          exact sq2_attenuated_sub_le_right (abs_interiorCutoff_le_one R S_hot x)
            (NearSurface.col F1 x k) (NearSurface.col F1 y k)
        have hsum_k :
            (∑ k : Orb d L, sq2 (NearSurface.kernelDelta F_tilde x y k)) ≤
              2 * (∑ k : Orb d L, sq2 (NearSurface.kernelDelta F1 x y k)) +
                2 * (χ_S y - χ_S x) ^ 2 * NearSurface.siteNormSq F1 y := by
          refine (Finset.sum_le_sum fun k _ => hpt_k k).trans (le_of_eq ?_)
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          rfl
        have hm := mul_le_mul_of_nonneg_left hsum_k (sq_nonneg (R / (t : ℝ)))
        have hmass_y := mul_le_mul_of_nonneg_right hchi_step (NearSurface.siteNormSq_nonneg F1 y)
        rw [ite_eq_right hxZ, ite_eq_left hyZ, zero_add]
        nlinarith
    · rw [ite_eq_right hact, ite_eq_right hact, mul_zero, mul_zero, zero_add]
      have h1 : 0 ≤ if x ∈ Z then NearSurface.siteNormSq F1 x else 0 := by
        split_ifs
        · exact NearSurface.siteNormSq_nonneg F1 x
        · exact le_rfl
      have h2 : 0 ≤ if y ∈ Z then NearSurface.siteNormSq F1 y else 0 := by
        split_ifs
        · exact NearSurface.siteNormSq_nonneg F1 y
        · exact le_rfl
      exact mul_nonneg (by positivity) (add_nonneg h1 h2)
  -- Step 2: Localize `massZ` to `L_Y ∩ Iᶜ ⊆ L_Y`
  have hstep2 : massZ ≤ p.localTrace L_Y := by
    refine (sum_siteNormSq_nearExt_le_localTrace hϑ hL I Y p (Finset.Subset.refl Z)
      (L_trace := L_Y ∩ Iᶜ) Finset.inter_subset_right fun u hu z hzIc hker => ?_).trans
      (NearSurface.localTrace_mono p Finset.inter_subset_left)
    exact Finset.mem_inter.mpr
      ⟨(whitneyKernel_support_of_nearExt hR hζ hς₀ hς₁ hL hkc hu hker).2.2.2.2, hzIc⟩
  linarith [mul_le_mul_of_nonneg_left hstep2 (hotNearFactorConst_nonneg d)]

/-- Single-constant corollary bounding `exteriorTouchQ W R F_tilde (NearSurface.nearExt d ζ R I Y)`
directly by `hotNearFactorConst d * NearSurface.tildeQGen ϑ W ς kc ζ R p I Y`. -/
theorem exteriorTouchQ_nearExt_retainedFactor_le_tildeQGen
    {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsRadialCutoff ϑ Lϑ)
    {R w ζ ς : ℝ} (hR : 0 < R) (hw : 1 ≤ w) (hζ : 0 < ζ)
    (hς₀ : 0 < ς) (hς₁ : ς ≤ 1)
    {kc : ℕ} (hL : 2 ^ kc ∣ L) (hkc : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (W : Window) (hζW : 4 * ζ * R + (W.stop : ℝ) ≤ R)
    (I N_cells S_hot Y : Region d L) (p : Pair d L) :
    let S := Whitney.whitneyKernel d L ς kc Iᶜ
    let χ_S := interiorCutoff R S_hot
    let φ := collarPhi R w I N_cells
    let F_tilde := retainedFactor ϑ I S χ_S φ p
    exteriorTouchQ W R F_tilde (NearSurface.nearExt d ζ R I Y) ≤
      hotNearFactorConst d * NearSurface.tildeQGen ϑ W ς kc ζ R p I Y := by
  intro S χ_S φ F_tilde
  have hbase := exteriorTouchQ_nearExt_retainedFactor_le hϑ hR hw hζ hς₀ hς₁ hL hkc
    W hζW I N_cells S_hot Y p
  have hF1_nn := nearPairQ_nonneg (NearSurface.nearSurfaceField ϑ ς kc I p) W ζ R I Y
  have h2 := mul_le_mul_of_nonneg_right (two_le_hotNearFactorConst d) hF1_nn
  unfold NearSurface.tildeQGen
  dsimp only at hbase ⊢
  linarith

/-- **Hot-Region Near-Surface Vanishing**:
with the actual Section 15.1 hot cutoff `S_hot = extHotBoundary d R q I H_cubes`,
`exteriorTouchQ W R F_tilde (NearSurface.nearExt d ζ R I Y) = 0` on every region
`Y ⊆ thicken d (8 * R) (HotCubes.hotRegion q H_cubes)` (in particular on `Y = cube q z`
for every hot cube `z ∈ H_cubes`). -/
theorem exteriorTouchQ_nearExt_eq_zero_of_near_hot
    (ϑ : ℝ → ℝ) (S_ker : Sites d L → Sites d L → ℝ) (φ : Sites d L → ℝ)
    {R ζ : ℝ} (hR : 1 ≤ R) (W : Window) (hζW : 4 * ζ * R + (W.stop : ℝ) ≤ R)
    (q : ℕ) (I Y : Region d L) (H_cubes : Finset (Sites d L))
    (hY : Y ⊆ thicken d (8 * R) (HotCubes.hotRegion q H_cubes))
    (p : Pair d L) :
    let S_hot := extHotBoundary d R q I H_cubes
    let F_tilde := retainedFactor ϑ I S_ker (interiorCutoff R S_hot) φ p
    exteriorTouchQ W R F_tilde (NearSurface.nearExt d ζ R I Y) = 0 := by
  intro S_hot F_tilde
  let Z := NearSurface.nearExt d ζ R I Y
  have hzero_at : ∀ z : Sites d L, interiorCutoff R S_hot z = 0 →
      ∀ (i : Fin 2) (k : Orb d L), F_tilde (z, i) k = 0 := by
    intro z hz0 i k
    by_cases hzI : z ∈ I
    · dsimp only [F_tilde]
      rw [retainedFactor_apply_of_mem_interior ϑ I S_ker (interiorCutoff R S_hot) φ p hzI i k,
        hz0, Complex.ofReal_zero, zero_mul]
    · have hzE : z ∈ Iᶜ := Finset.mem_compl.mpr hzI
      dsimp only [F_tilde]
      rw [retainedFactor_apply_of_mem_exterior ϑ I S_ker (interiorCutoff R S_hot) φ p hzE i k,
        hz0, zero_mul, Complex.ofReal_zero, zero_mul]
  unfold exteriorTouchQ HubbardFerro.scaleAvg Window.stop at *
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [mul_eq_zero]
  right
  refine Finset.sum_eq_zero fun idx hidx => ?_
  rw [mul_eq_zero]
  right
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [mul_eq_zero]
  right
  have ht_stop : (t : ℝ) ≤ ((2 ^ W.n * W.s : ℕ) : ℝ) := by
    have hidx_lt : idx < W.n := Finset.mem_range.mp hidx
    have ht_hi : t < 2 ^ (idx + 1) * W.s := (Finset.mem_Ico.mp ht).2
    have hle_nat : t ≤ 2 ^ W.n * W.s :=
      ht_hi.le.trans (Nat.mul_le_mul_right W.s (Nat.pow_le_pow_right (by norm_num) (by omega)))
    exact_mod_cast hle_nat
  refine Finset.sum_eq_zero fun x _ => ?_
  dsimp only
  set y := x + Pi.single a (t : ZMod L)
  by_cases hact : x ∈ Z ∨ y ∈ Z
  · rw [ite_eq_left hact]
    have hxy : (torusMaxDist x y : ℝ) ≤ ((2 ^ W.n * W.s : ℕ) : ℝ) := by
      have h1 := torusMaxDist_add_single_le x a t
      rw [Whitney.torusMaxDist_comm y x] at h1
      exact (show (torusMaxDist x y : ℝ) ≤ (t : ℝ) by exact_mod_cast h1).trans ht_stop
    have hboth0 : interiorCutoff R S_hot x = 0 ∧ interiorCutoff R S_hot y = 0 := by
      rcases hact with hxZ | hyZ
      · have hxY : x ∈ Y := (Finset.mem_inter.mp (Finset.mem_inter.mp hxZ).1).2
        exact interiorCutoff_eq_zero_of_nearExt_near_hot hR (Nat.cast_nonneg _) hζW
          q I Y H_cubes hxZ (hY hxY) hxy
      · have hyY : y ∈ Y := (Finset.mem_inter.mp (Finset.mem_inter.mp hyZ).1).2
        rw [Whitney.torusMaxDist_comm x y] at hxy
        obtain ⟨hy0, hx0⟩ := interiorCutoff_eq_zero_of_nearExt_near_hot hR (Nat.cast_nonneg _) hζW
          q I Y H_cubes hyZ (hY hyY) hxy
        exact ⟨hx0, hy0⟩
    refine Finset.sum_eq_zero fun k _ => ?_
    have hfd0 : factorDelta F_tilde x y k = 0 := by
      funext i
      simp [factorDelta, hzero_at x hboth0.1 i k, hzero_at y hboth0.2 i k]
    rw [hfd0]
    unfold sq2
    simp
  · exact ite_eq_right hact

theorem exteriorTouchQ_nearExt_cube_eq_zero_of_hot
    (ϑ : ℝ → ℝ) (S_ker : Sites d L → Sites d L → ℝ) (φ : Sites d L → ℝ)
    {R ζ : ℝ} (hR : 1 ≤ R) (W : Window) (hζW : 4 * ζ * R + (W.stop : ℝ) ≤ R)
    (q : ℕ) (I : Region d L) (H_cubes : Finset (Sites d L))
    {z : Sites d L} (hz : z ∈ H_cubes) (p : Pair d L) :
    let S_hot := extHotBoundary d R q I H_cubes
    let F_tilde := retainedFactor ϑ I S_ker (interiorCutoff R S_hot) φ p
    exteriorTouchQ W R F_tilde (NearSurface.nearExt d ζ R I (cube q z)) = 0 := by
  refine exteriorTouchQ_nearExt_eq_zero_of_near_hot ϑ S_ker φ hR W hζW q I (cube q z) H_cubes ?_ p
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, x,
    Finset.mem_biUnion.mpr ⟨z, hz, hx⟩,
    by rw [Whitney.torusMaxDist_self, Nat.cast_zero]; positivity⟩

end LocalNearBound

/-! ## Section 4: Global surface-cube decomposition, cold-layer localization, and exterior split -/

section GlobalNearAndSplit

variable {d : Dim} {L : ℕ} [NeZero L]

private lemma scaleAvg_sum {α : Type*} (n₀ s₀ : ℕ) (S : Finset α) (φ : α → ℕ → ℝ) :
    scaleAvg n₀ s₀ (fun t => ∑ z ∈ S, φ z t) = ∑ z ∈ S, scaleAvg n₀ s₀ (φ z) := by
  unfold scaleAvg
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

/-- Under `SurfaceLaw` localization and `4 * ζ ≤ 10 * w`, `NearSurface.nearExt d ζ R I Finset.univ`
is covered by `surfaceCubes d q O`. -/
lemma nearExt_univ_eq_biUnion_surfaceCubes
    {q : ℕ} (hq : 0 < q) {R w ζ : ℝ} (hR : 0 < R) (hζw : 4 * ζ ≤ 10 * w)
    {I O : Region d L}
    (hloc : ∀ z ∈ corners d L q,
      ((cube q z) ∩ thicken d (10 * w * R) (rim d I ∪ rim d Iᶜ)).Nonempty →
      z ∈ surfaceCubes d q O) :
    NearSurface.nearExt d ζ R I Finset.univ =
      (surfaceCubes d q O).biUnion (fun z_Q => NearSurface.nearExt d ζ R I (cube q z_Q)) := by
  ext u
  constructor
  · intro hu
    rcases Finset.mem_inter.mp hu with ⟨huE_univ, huTh⟩
    have huE : u ∈ Iᶜ := (Finset.mem_inter.mp huE_univ).1
    have hu_notI : u ∉ I := Finset.mem_compl.mp huE
    obtain ⟨z₀, hz₀I, huz₀⟩ := (Finset.mem_filter.mp huTh).2
    obtain ⟨z', hz'rim, huz'⟩ := HotCubes.exists_mem_rim_le I hu_notI hz₀I
    have huz'_10w : (torusMaxDist u z' : ℝ) ≤ 10 * w * R := by
      have h1 : (torusMaxDist u z' : ℝ) ≤ (torusMaxDist u z₀ : ℝ) := by exact_mod_cast huz'
      have h2 : 4 * ζ * R ≤ 10 * w * R := mul_le_mul_of_nonneg_right hζw hR.le
      linarith
    have hu_th10 : u ∈ thicken d (10 * w * R) (rim d I ∪ rim d Iᶜ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, z', Finset.mem_union_left _ hz'rim, huz'_10w⟩
    have hu_all : u ∈ (corners d L q).biUnion (cube q) := by
      rw [GluePrice.corners_biUnion_cube hq]
      exact Finset.mem_univ u
    obtain ⟨z_Q, hz_corner, hu_cube⟩ := Finset.mem_biUnion.mp hu_all
    have hz_surf : z_Q ∈ surfaceCubes d q O :=
      hloc z_Q hz_corner ⟨u, Finset.mem_inter.mpr ⟨hu_cube, hu_th10⟩⟩
    exact Finset.mem_biUnion.mpr
      ⟨z_Q, hz_surf, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨huE, hu_cube⟩, huTh⟩⟩
  · intro hu
    obtain ⟨z_Q, _, huQ⟩ := Finset.mem_biUnion.mp hu
    rcases Finset.mem_inter.mp huQ with ⟨huEQ, huTh⟩
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp huEQ).1, Finset.mem_univ u⟩, huTh⟩

/-- Subadditivity of `NearSurface.nearPairQ` over `surfaceCubes d q O` under `SurfaceLaw` localization. -/
theorem nearPairQ_univ_le_sum_surfaceCubes
    (F : Kernel d L) (W : Window)
    {q : ℕ} (hq : 0 < q) {R w ζ : ℝ} (hR : 0 < R) (hζw : 4 * ζ ≤ 10 * w)
    {I O : Region d L}
    (hloc : ∀ z ∈ corners d L q,
      ((cube q z) ∩ thicken d (10 * w * R) (rim d I ∪ rim d Iᶜ)).Nonempty →
      z ∈ surfaceCubes d q O) :
    NearSurface.nearPairQ F W ζ R I Finset.univ ≤
      ∑ z_Q ∈ surfaceCubes d q O, NearSurface.nearPairQ F W ζ R I (cube q z_Q) := by
  have hcover := nearExt_univ_eq_biUnion_surfaceCubes hq hR hζw hloc
  unfold NearSurface.nearPairQ
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← scaleAvg_sum]
  refine scaleAvg_mono_all W.n W.s fun t => ?_
  unfold NearSurface.nearShifted
  dsimp only
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  set y := x + Pi.single a (t : ZMod L)
  let val := ∑ k : Orb d L, sq2 (NearSurface.kernelDelta F x y k)
  have hval_nn : 0 ≤ val := Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
  by_cases hact : x ∈ NearSurface.nearExt d ζ R I Finset.univ ∨
      y ∈ NearSurface.nearExt d ζ R I Finset.univ
  · rw [ite_eq_left hact]
    have hex : ∃ z₀ ∈ surfaceCubes d q O,
        x ∈ NearSurface.nearExt d ζ R I (cube q z₀) ∨
          y ∈ NearSurface.nearExt d ζ R I (cube q z₀) := by
      rcases hact with hx | hy
      · rw [hcover] at hx
        obtain ⟨z₀, hz₀, hx₀⟩ := Finset.mem_biUnion.mp hx
        exact ⟨z₀, hz₀, Or.inl hx₀⟩
      · rw [hcover] at hy
        obtain ⟨z₀, hz₀, hy₀⟩ := Finset.mem_biUnion.mp hy
        exact ⟨z₀, hz₀, Or.inr hy₀⟩
    obtain ⟨z₀, hz₀, hact₀⟩ := hex
    calc val = (if x ∈ NearSurface.nearExt d ζ R I (cube q z₀) ∨
                  y ∈ NearSurface.nearExt d ζ R I (cube q z₀) then val else 0) :=
            (ite_eq_left hact₀).symm
      _ ≤ ∑ z_Q ∈ surfaceCubes d q O,
            (if x ∈ NearSurface.nearExt d ζ R I (cube q z_Q) ∨
                y ∈ NearSurface.nearExt d ζ R I (cube q z_Q) then val else 0) :=
          Finset.single_le_sum
            (f := fun z_Q =>
              if x ∈ NearSurface.nearExt d ζ R I (cube q z_Q) ∨
                  y ∈ NearSurface.nearExt d ζ R I (cube q z_Q) then val else 0)
            (fun z_Q _ => by split_ifs <;> [exact hval_nn; exact le_rfl]) hz₀
  · rw [ite_eq_right hact]
    exact Finset.sum_nonneg fun z_Q _ => by split_ifs <;> [exact hval_nn; exact le_rfl]

/-- **Sharper Global Cold-Cube Disjoint-Layer Bound**:
on all near-surface edges `NearSurface.nearExt d ζ R I Finset.univ` with the actual hot cutoff
`S_hot = extHotBoundary d R q I H_cubes`, all hot cubes vanish and the trace term localizes
purely to the pairwise-disjoint cold layers `Crude.crudeLayer d I (cube q z) (5 * ζ * R)`
for `z ∈ surfaceCubes d q O \ H_cubes`. -/
theorem exteriorTouchQ_nearExt_univ_le_coldCubes_crudeLayer
    {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsRadialCutoff ϑ Lϑ)
    {q : ℕ} (hq : 0 < q) (hdvd : q ∣ L)
    {R w ζ ς : ℝ} (hR : 1 ≤ R) (hw : 1 ≤ w) (hζ : 0 < ζ)
    (hς₀ : 0 < ς) (hς₁ : ς ≤ 1)
    {kc : ℕ} (hL : 2 ^ kc ∣ L) (hkc : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (W : Window) (hζW : 4 * ζ * R + (W.stop : ℝ) ≤ R)
    {I O : Region d L} (N_cells : Region d L) (H_cubes : Finset (Sites d L))
    (hloc : ∀ z ∈ corners d L q,
      ((cube q z) ∩ thicken d (10 * w * R) (rim d I ∪ rim d Iᶜ)).Nonempty →
      z ∈ surfaceCubes d q O)
    (p : Pair d L) :
    let S := Whitney.whitneyKernel d L ς kc Iᶜ
    let S_hot := extHotBoundary d R q I H_cubes
    let F_tilde := retainedFactor ϑ I S (interiorCutoff R S_hot) (collarPhi R w I N_cells) p
    let F1 := NearSurface.nearSurfaceField ϑ ς kc I p
    let C_cubes := surfaceCubes d q O \ H_cubes
    exteriorTouchQ W R F_tilde (NearSurface.nearExt d ζ R I Finset.univ) ≤
      ∑ z_Q ∈ C_cubes,
        (2 * NearSurface.nearPairQ F1 W ζ R I (cube q z_Q) +
          hotNearFactorConst d *
            p.localTrace (Crude.crudeLayer d I (cube q z_Q) (5 * ζ * R))) := by
  intro S S_hot F_tilde F1 C_cubes
  have hR0 : 0 < R := by linarith
  have hW_nn : 0 ≤ (W.stop : ℝ) := Nat.cast_nonneg _
  have h4ζ_le1 : 4 * ζ ≤ 1 := by
    have h1 : 4 * ζ * R ≤ 1 * R := by linarith
    exact le_of_mul_le_mul_right h1 hR0
  have h5ζ_10w : 5 * ζ ≤ 10 * w := by linarith
  rw [← TruncatedPair.nearPairQ_eq F_tilde W ζ R I Finset.univ]
  let Z := NearSurface.nearExt d ζ R I Finset.univ
  let T_hot8 := thicken d (8 * R) (HotCubes.hotRegion q H_cubes)
  let Z_cold := Z \ T_hot8
  let χ_S := interiorCutoff R S_hot
  have hzero_at : ∀ z : Sites d L, χ_S z = 0 →
      ∀ (i : Fin 2) (k : Orb d L), F_tilde (z, i) k = 0 := by
    intro z hz0 i k
    by_cases hzI : z ∈ I
    · dsimp only [F_tilde]
      rw [retainedFactor_apply_of_mem_interior ϑ I S χ_S (collarPhi R w I N_cells) p hzI i k,
        hz0, Complex.ofReal_zero, zero_mul]
    · have hzE : z ∈ Iᶜ := Finset.mem_compl.mpr hzI
      dsimp only [F_tilde]
      rw [retainedFactor_apply_of_mem_exterior ϑ I S χ_S (collarPhi R w I N_cells) p hzE i k,
        hz0, zero_mul, Complex.ofReal_zero, zero_mul]
  -- Every `u ∈ Z_cold` lies in `NearSurface.nearExt d ζ R I (cube q z_Q)` for some `z_Q ∈ C_cubes`
  have hZ_cold_cover :
      Z_cold ⊆ C_cubes.biUnion (fun z_Q => NearSurface.nearExt d ζ R I (cube q z_Q)) := by
    intro u hu
    obtain ⟨huZ, hu_not8⟩ := Finset.mem_sdiff.mp hu
    have hu_bi : u ∈ (surfaceCubes d q O).biUnion
        (fun z_Q => NearSurface.nearExt d ζ R I (cube q z_Q)) := by
      have heq := nearExt_univ_eq_biUnion_surfaceCubes (ζ := ζ) hq hR0 (by linarith) hloc
      simpa only [Z, heq] using huZ
    obtain ⟨z_Q, hz_surf, huQ⟩ := Finset.mem_biUnion.mp hu_bi
    have hz_not_hot : z_Q ∉ H_cubes := by
      intro hz_hot
      have hu_cube : u ∈ cube q z_Q := (Finset.mem_inter.mp (Finset.mem_inter.mp huQ).1).2
      exact hu_not8 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, u,
        Finset.mem_biUnion.mpr ⟨z_Q, hz_hot, hu_cube⟩,
        by rw [Whitney.torusMaxDist_self, Nat.cast_zero]; positivity⟩)
    exact Finset.mem_biUnion.mpr ⟨z_Q, Finset.mem_sdiff.mpr ⟨hz_surf, hz_not_hot⟩, huQ⟩
  let massCold := ∑ u ∈ Z_cold, NearSurface.siteNormSq F1 u
  -- Step 1: Bound `nearPairQ F_tilde` by `2 * ∑_{z_Q ∈ C_cubes} nearPairQ F1 + hotNearFactorConst d * massCold`
  have hstep1 :
      NearSurface.nearPairQ F_tilde W ζ R I Finset.univ ≤
        (∑ z_Q ∈ C_cubes, 2 * NearSurface.nearPairQ F1 W ζ R I (cube q z_Q)) +
          hotNearFactorConst d * massCold := by
    have hconst_sum :
        hotNearFactorConst d * massCold =
          ∑ _a : Fin d.toNat, (9 * Real.pi ^ 2) * massCold := by
      unfold hotNearFactorConst
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hpull2 :
        (∑ z_Q ∈ C_cubes, 2 * NearSurface.nearPairQ F1 W ζ R I (cube q z_Q)) =
          ∑ a : Fin d.toNat, scaleAvg W.n W.s
            (fun t => 2 * ∑ z_Q ∈ C_cubes, NearSurface.nearShifted F1 ζ R I (cube q z_Q) a t) := by
      rw [← Finset.mul_sum]
      unfold NearSurface.nearPairQ
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← scaleAvg_sum, scaleAvg_const_mul]
    rw [hpull2, hconst_sum]
    unfold NearSurface.nearPairQ
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← scaleAvg_const_eq W.blocks W.first ((9 * Real.pi ^ 2) * massCold), ← scaleAvg_add]
    refine scaleAvg_mono_window W fun t ht_lo ht_hi => ?_
    have ht1 : 1 ≤ t := W.first.trans ht_lo
    have ht_stop : (t : ℝ) ≤ (W.stop : ℝ) := by exact_mod_cast ht_hi.le
    have hmass_shift :
        9 * Real.pi ^ 2 * massCold =
          ∑ x : Sites d L,
            (9 * Real.pi ^ 2 / 2) *
              ((if x ∈ Z_cold then NearSurface.siteNormSq F1 x else 0) +
               (if x + Pi.single a (t : ZMod L) ∈ Z_cold then
                 NearSurface.siteNormSq F1 (x + Pi.single a (t : ZMod L))
                else 0)) := by
      have h1 : (∑ x : Sites d L, if x ∈ Z_cold then NearSurface.siteNormSq F1 x else 0) =
          massCold := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have h2 : (∑ x : Sites d L,
          if x + Pi.single a (t : ZMod L) ∈ Z_cold then
            NearSurface.siteNormSq F1 (x + Pi.single a (t : ZMod L))
          else 0) = massCold := by
        rw [← h1]
        exact Fintype.sum_equiv (Equiv.addRight (Pi.single a (t : ZMod L))) _ _ fun _ => rfl
      rw [← Finset.mul_sum, Finset.sum_add_distrib, h1, h2]
      ring
    unfold NearSurface.nearShifted
    dsimp only
    have hlhs_sum :
        (R / (t : ℝ)) ^ 2 * (∑ x : Sites d L,
          if x ∈ Z ∨ x + Pi.single a (t : ZMod L) ∈ Z then
            ∑ k : Orb d L, sq2 (NearSurface.kernelDelta F_tilde x (x + Pi.single a (t : ZMod L)) k)
          else 0) =
        ∑ x : Sites d L,
          (R / (t : ℝ)) ^ 2 *
            (if x ∈ Z ∨ x + Pi.single a (t : ZMod L) ∈ Z then
              ∑ k : Orb d L, sq2 (NearSurface.kernelDelta F_tilde x (x + Pi.single a (t : ZMod L)) k)
             else 0) := Finset.mul_sum _ _ _
    have hrhs1_sum :
        2 * ∑ z_Q ∈ C_cubes,
          (R / (t : ℝ)) ^ 2 * ∑ x : Sites d L,
            (if x ∈ NearSurface.nearExt d ζ R I (cube q z_Q) ∨
                x + Pi.single a (t : ZMod L) ∈ NearSurface.nearExt d ζ R I (cube q z_Q) then
              ∑ k : Orb d L, sq2 (NearSurface.kernelDelta F1 x (x + Pi.single a (t : ZMod L)) k)
             else 0) =
        ∑ x : Sites d L,
          2 * ((R / (t : ℝ)) ^ 2 * ∑ z_Q ∈ C_cubes,
            (if x ∈ NearSurface.nearExt d ζ R I (cube q z_Q) ∨
                x + Pi.single a (t : ZMod L) ∈ NearSurface.nearExt d ζ R I (cube q z_Q) then
              ∑ k : Orb d L, sq2 (NearSurface.kernelDelta F1 x (x + Pi.single a (t : ZMod L)) k)
             else 0)) := by
      rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    rw [hlhs_sum, hrhs1_sum, hmass_shift, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    set y := x + Pi.single a (t : ZMod L)
    let val1 := ∑ k : Orb d L, sq2 (NearSurface.kernelDelta F1 x y k)
    have hval1_nn : 0 ≤ val1 := Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
    have hcold_sum_nn : 0 ≤ ∑ z_Q ∈ C_cubes,
        (if x ∈ NearSurface.nearExt d ζ R I (cube q z_Q) ∨
            y ∈ NearSurface.nearExt d ζ R I (cube q z_Q) then val1 else 0) :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hval1_nn; exact le_rfl]
    have hnn_xc : 0 ≤ if x ∈ Z_cold then NearSurface.siteNormSq F1 x else 0 := by
      split_ifs <;> [exact NearSurface.siteNormSq_nonneg F1 x; exact le_rfl]
    have hnn_yc : 0 ≤ if y ∈ Z_cold then NearSurface.siteNormSq F1 y else 0 := by
      split_ifs <;> [exact NearSurface.siteNormSq_nonneg F1 y; exact le_rfl]
    have hxy_stop : (torusMaxDist x y : ℝ) ≤ (W.stop : ℝ) := by
      have h1 := torusMaxDist_add_single_le x a t
      rw [Whitney.torusMaxDist_comm y x] at h1
      exact (show (torusMaxDist x y : ℝ) ≤ (t : ℝ) by exact_mod_cast h1).trans ht_stop
    by_cases hact : x ∈ Z ∨ y ∈ Z
    · rw [ite_eq_left hact]
      obtain ⟨_, hx_le1, hy_le1⟩ := nearExt_pair_scaledIntDist_le_one hR0 hζW ht_hi hact
      have hFx : ∀ (i : Fin 2) (k : Orb d L), F_tilde (x, i) k = (χ_S x : ℂ) * F1 (x, i) k :=
        retainedFactor_eq_mul_nearSurfaceField_of_le_one hϑ hw ς kc I N_cells χ_S p hx_le1
      have hFy : ∀ (i : Fin 2) (k : Orb d L), F_tilde (y, i) k = (χ_S y : ℂ) * F1 (y, i) k :=
        retainedFactor_eq_mul_nearSurfaceField_of_le_one hϑ hw ς kc I N_cells χ_S p hy_le1
      have hdelta_eq : ∀ k : Orb d L,
          NearSurface.kernelDelta F_tilde x y k =
            (χ_S y : ℂ) • NearSurface.col F1 y k - (χ_S x : ℂ) • NearSurface.col F1 x k := by
        intro k; funext i; simp [NearSurface.kernelDelta, NearSurface.col, hFx i k, hFy i k]
      have hchi_step := mul_interiorCutoff_sub_sq_le hR0 S_hot a ht1 x
      by_cases hxZ : x ∈ Z
      · by_cases hx_hot8 : x ∈ T_hot8
        · have hboth0 := interiorCutoff_eq_zero_of_nearExt_near_hot hR hW_nn hζW
            q I Finset.univ H_cubes hxZ hx_hot8 hxy_stop
          have hzero_sum : (∑ k : Orb d L, sq2 (NearSurface.kernelDelta F_tilde x y k)) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            have h0 : NearSurface.kernelDelta F_tilde x y k = 0 := by
              funext i
              simp [NearSurface.kernelDelta, hzero_at x hboth0.1 i k, hzero_at y hboth0.2 i k]
            rw [h0]; unfold sq2; simp
          rw [hzero_sum, mul_zero]
          positivity
        · have hx_cold : x ∈ Z_cold := Finset.mem_sdiff.mpr ⟨hxZ, hx_hot8⟩
          obtain ⟨z₀, hz₀, hx₀⟩ := Finset.mem_biUnion.mp (hZ_cold_cover hx_cold)
          have hval_le : val1 ≤ ∑ z_Q ∈ C_cubes,
              (if x ∈ NearSurface.nearExt d ζ R I (cube q z_Q) ∨
                  y ∈ NearSurface.nearExt d ζ R I (cube q z_Q) then val1 else 0) := by
            calc val1 = (if x ∈ NearSurface.nearExt d ζ R I (cube q z₀) ∨
                            y ∈ NearSurface.nearExt d ζ R I (cube q z₀) then val1 else 0) :=
                    (ite_eq_left (Or.inl hx₀)).symm
              _ ≤ _ := Finset.single_le_sum
                  (f := fun z_Q =>
                    if x ∈ NearSurface.nearExt d ζ R I (cube q z_Q) ∨
                        y ∈ NearSurface.nearExt d ζ R I (cube q z_Q) then val1 else 0)
                  (fun _ _ => by split_ifs <;> [exact hval1_nn; exact le_rfl]) hz₀
          have hpt_k : ∀ k : Orb d L,
              sq2 (NearSurface.kernelDelta F_tilde x y k) ≤
                2 * sq2 (NearSurface.kernelDelta F1 x y k) +
                  2 * (χ_S y - χ_S x) ^ 2 * sq2 (NearSurface.col F1 x k) := by
            intro k
            rw [hdelta_eq k]
            exact sq2_attenuated_sub_le_left (abs_interiorCutoff_le_one R S_hot y)
              (NearSurface.col F1 x k) (NearSurface.col F1 y k)
          have hsum_k :
              (∑ k : Orb d L, sq2 (NearSurface.kernelDelta F_tilde x y k)) ≤
                2 * val1 + 2 * (χ_S y - χ_S x) ^ 2 * NearSurface.siteNormSq F1 x := by
            refine (Finset.sum_le_sum fun k _ => hpt_k k).trans (le_of_eq ?_)
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            rfl
          have hm := mul_le_mul_of_nonneg_left hsum_k (sq_nonneg (R / (t : ℝ)))
          have hmass_x := mul_le_mul_of_nonneg_right hchi_step (NearSurface.siteNormSq_nonneg F1 x)
          have hval_sc := mul_le_mul_of_nonneg_left hval_le (by positivity : (0 : ℝ) ≤ 2 * (R / (t : ℝ)) ^ 2)
          rw [ite_eq_left hx_cold]
          nlinarith
      · have hyZ : y ∈ Z := hact.resolve_left hxZ
        by_cases hy_hot8 : y ∈ T_hot8
        · rw [Whitney.torusMaxDist_comm x y] at hxy_stop
          have hboth0 := interiorCutoff_eq_zero_of_nearExt_near_hot hR hW_nn hζW
            q I Finset.univ H_cubes hyZ hy_hot8 hxy_stop
          have hzero_sum : (∑ k : Orb d L, sq2 (NearSurface.kernelDelta F_tilde x y k)) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            have h0 : NearSurface.kernelDelta F_tilde x y k = 0 := by
              funext i
              simp [NearSurface.kernelDelta, hzero_at x hboth0.2 i k, hzero_at y hboth0.1 i k]
            rw [h0]; unfold sq2; simp
          rw [hzero_sum, mul_zero]
          positivity
        · have hy_cold : y ∈ Z_cold := Finset.mem_sdiff.mpr ⟨hyZ, hy_hot8⟩
          obtain ⟨z₀, hz₀, hy₀⟩ := Finset.mem_biUnion.mp (hZ_cold_cover hy_cold)
          have hval_le : val1 ≤ ∑ z_Q ∈ C_cubes,
              (if x ∈ NearSurface.nearExt d ζ R I (cube q z_Q) ∨
                  y ∈ NearSurface.nearExt d ζ R I (cube q z_Q) then val1 else 0) := by
            calc val1 = (if x ∈ NearSurface.nearExt d ζ R I (cube q z₀) ∨
                            y ∈ NearSurface.nearExt d ζ R I (cube q z₀) then val1 else 0) :=
                    (ite_eq_left (Or.inr hy₀)).symm
              _ ≤ _ := Finset.single_le_sum
                  (f := fun z_Q =>
                    if x ∈ NearSurface.nearExt d ζ R I (cube q z_Q) ∨
                        y ∈ NearSurface.nearExt d ζ R I (cube q z_Q) then val1 else 0)
                  (fun _ _ => by split_ifs <;> [exact hval1_nn; exact le_rfl]) hz₀
          have hpt_k : ∀ k : Orb d L,
              sq2 (NearSurface.kernelDelta F_tilde x y k) ≤
                2 * sq2 (NearSurface.kernelDelta F1 x y k) +
                  2 * (χ_S y - χ_S x) ^ 2 * sq2 (NearSurface.col F1 y k) := by
            intro k
            rw [hdelta_eq k]
            exact sq2_attenuated_sub_le_right (abs_interiorCutoff_le_one R S_hot x)
              (NearSurface.col F1 x k) (NearSurface.col F1 y k)
          have hsum_k :
              (∑ k : Orb d L, sq2 (NearSurface.kernelDelta F_tilde x y k)) ≤
                2 * val1 + 2 * (χ_S y - χ_S x) ^ 2 * NearSurface.siteNormSq F1 y := by
            refine (Finset.sum_le_sum fun k _ => hpt_k k).trans (le_of_eq ?_)
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            rfl
          have hm := mul_le_mul_of_nonneg_left hsum_k (sq_nonneg (R / (t : ℝ)))
          have hmass_y := mul_le_mul_of_nonneg_right hchi_step (NearSurface.siteNormSq_nonneg F1 y)
          have hval_sc := mul_le_mul_of_nonneg_left hval_le (by positivity : (0 : ℝ) ≤ 2 * (R / (t : ℝ)) ^ 2)
          rw [ite_eq_left hy_cold]
          nlinarith
    · rw [ite_eq_right hact, mul_zero]
      positivity
  -- Step 2: Localize `massCold` to `C_cubes.biUnion (Crude.crudeLayer d I (cube q ·) (5 * ζ * R))`
  let L_cold := C_cubes.biUnion (fun z_Q => Crude.crudeLayer d I (cube q z_Q) (5 * ζ * R))
  have hL_disj : Set.PairwiseDisjoint (C_cubes : Set (Sites d L))
      (fun z_Q => Crude.crudeLayer d I (cube q z_Q) (5 * ζ * R)) := by
    intro z₁ hz₁ z₂ hz₂ hne
    apply Finset.disjoint_left.mpr
    intro z h1 h2
    have hc₁ : z₁ ∈ corners d L q := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz₁).1).1
    have hc₂ : z₂ ∈ corners d L q := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz₂).1).1
    exact Finset.disjoint_left.mp
      (GluePrice.corners_cube_pairwiseDisjoint hq hdvd hc₁ hc₂ hne)
      (Crude.mem_crudeLayer_iff.mp h1).1 (Crude.mem_crudeLayer_iff.mp h2).1
  have hL_sub_Ic : L_cold ⊆ Iᶜ := by
    intro z hz
    obtain ⟨_, _, hzQ⟩ := Finset.mem_biUnion.mp hz
    exact (Crude.one_le_torusDist_iff.mp (Crude.mem_crudeLayer_iff.mp hzQ).2.1).2
  have hstep2 : massCold ≤ ∑ z_Q ∈ C_cubes,
      p.localTrace (Crude.crudeLayer d I (cube q z_Q) (5 * ζ * R)) := by
    rw [← ShiftBounds.localTrace_biUnion p C_cubes _ hL_disj]
    refine sum_siteNormSq_nearExt_le_localTrace hϑ hL I Finset.univ p
      Finset.sdiff_subset hL_sub_Ic fun u hu z hzIc hker => ?_
    obtain ⟨huZ, hu_not8⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨_, huz_le, hz1, hz5, _⟩ :=
      whitneyKernel_support_of_nearExt hR0 hζ hς₀ hς₁ hL hkc huZ hker
    have hIne : I.Nonempty := (Crude.one_le_torusDist_iff.mp hz1).1
    have hz_notI : z ∉ I := Finset.mem_compl.mp hzIc
    obtain ⟨wI, hwI, hzwI⟩ := Whitney.exists_mem_torusDist hIne z
    obtain ⟨z', hz'rim, hzz'⟩ := HotCubes.exists_mem_rim_le I hz_notI hwI
    have hzz'_10w : (torusMaxDist z z' : ℝ) ≤ 10 * w * R := by
      have h1 : (torusMaxDist z z' : ℝ) ≤ (torusMaxDist z wI : ℝ) := by exact_mod_cast hzz'
      have h2 : (torusMaxDist z wI : ℝ) = (Whitney.torusDist I z : ℝ) := by
        exact_mod_cast hzwI.symm
      have h3 : 5 * ζ * R ≤ 10 * w * R := mul_le_mul_of_nonneg_right h5ζ_10w hR0.le
      linarith
    have hz_th10 : z ∈ thicken d (10 * w * R) (rim d I ∪ rim d Iᶜ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, z', Finset.mem_union_left _ hz'rim, hzz'_10w⟩
    have hz_all : z ∈ (corners d L q).biUnion (cube q) := by
      rw [GluePrice.corners_biUnion_cube hq]
      exact Finset.mem_univ z
    obtain ⟨z_Q, hz_corner, hz_cube⟩ := Finset.mem_biUnion.mp hz_all
    have hz_surf : z_Q ∈ surfaceCubes d q O :=
      hloc z_Q hz_corner ⟨z, Finset.mem_inter.mpr ⟨hz_cube, hz_th10⟩⟩
    have hz_not_hot : z_Q ∉ H_cubes := by
      intro hz_hot
      have huz_8R : (torusMaxDist u z : ℝ) ≤ 8 * R := by
        have hςζ : ς * ζ ≤ 1 := by nlinarith
        linarith [mul_le_mul_of_nonneg_right hςζ hR0.le]
      exact hu_not8 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, z,
        Finset.mem_biUnion.mpr ⟨z_Q, hz_hot, hz_cube⟩, huz_8R⟩)
    exact Finset.mem_biUnion.mpr
      ⟨z_Q, Finset.mem_sdiff.mpr ⟨hz_surf, hz_not_hot⟩,
        Crude.mem_crudeLayer_iff.mpr ⟨hz_cube, hz1, hz5⟩⟩
  calc NearSurface.nearPairQ F_tilde W ζ R I Finset.univ
      ≤ (∑ z_Q ∈ C_cubes, 2 * NearSurface.nearPairQ F1 W ζ R I (cube q z_Q)) +
          hotNearFactorConst d * massCold := hstep1
    _ ≤ (∑ z_Q ∈ C_cubes, 2 * NearSurface.nearPairQ F1 W ζ R I (cube q z_Q)) +
          hotNearFactorConst d *
            ∑ z_Q ∈ C_cubes, p.localTrace (Crude.crudeLayer d I (cube q z_Q) (5 * ζ * R)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hstep2 (hotNearFactorConst_nonneg d))
    _ = ∑ z_Q ∈ C_cubes,
          (2 * NearSurface.nearPairQ F1 W ζ R I (cube q z_Q) +
            hotNearFactorConst d *
              p.localTrace (Crude.crudeLayer d I (cube q z_Q) (5 * ζ * R))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]

/-- **Per-Cube Hot/Cold `tildeQGen` Sum Bound on `NearSurface.nearExt d ζ R I Finset.univ`**:
directly produces the `if z ∈ H_cubes then 0 else hotNearFactorConst d * tildeQGen ... (cube q z)`
sum over `surfaceCubes d q O` matching `hdraw` in `TruncatedPair.replacement_of_section15_bounds`. -/
theorem exteriorTouchQ_nearExt_univ_le_hot_cold_tildeQGen
    {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsRadialCutoff ϑ Lϑ)
    {q : ℕ} (hq : 0 < q)
    {R w ζ ς : ℝ} (hR : 1 ≤ R) (hw : 1 ≤ w) (hζ : 0 < ζ)
    (hς₀ : 0 < ς) (hς₁ : ς ≤ 1)
    {kc : ℕ} (hL : 2 ^ kc ∣ L) (hkc : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (W : Window) (hζW : 4 * ζ * R + (W.stop : ℝ) ≤ R)
    {I O : Region d L} (N_cells : Region d L) (H_cubes : Finset (Sites d L))
    (hloc : ∀ z ∈ corners d L q,
      ((cube q z) ∩ thicken d (10 * w * R) (rim d I ∪ rim d Iᶜ)).Nonempty →
      z ∈ surfaceCubes d q O)
    (p : Pair d L) :
    let S := Whitney.whitneyKernel d L ς kc Iᶜ
    let S_hot := extHotBoundary d R q I H_cubes
    let F_tilde := retainedFactor ϑ I S (interiorCutoff R S_hot) (collarPhi R w I N_cells) p
    exteriorTouchQ W R F_tilde (NearSurface.nearExt d ζ R I Finset.univ) ≤
      ∑ z ∈ surfaceCubes d q O,
        if z ∈ H_cubes then 0
        else hotNearFactorConst d * NearSurface.tildeQGen ϑ W ς kc ζ R p I (cube q z) := by
  intro S S_hot F_tilde
  have hR0 : 0 < R := by linarith
  have hW_nn : 0 ≤ (W.stop : ℝ) := Nat.cast_nonneg _
  have h4ζ_le1 : 4 * ζ ≤ 1 := by
    have h1 : 4 * ζ * R ≤ 1 * R := by linarith
    exact le_of_mul_le_mul_right h1 hR0
  rw [← TruncatedPair.nearPairQ_eq F_tilde W ζ R I Finset.univ]
  refine (nearPairQ_univ_le_sum_surfaceCubes F_tilde W hq hR0 (by linarith) hloc).trans ?_
  refine Finset.sum_le_sum fun z _ => ?_
  rw [TruncatedPair.nearPairQ_eq F_tilde W ζ R I (cube q z)]
  by_cases hz : z ∈ H_cubes
  · rw [ite_eq_left hz,
      exteriorTouchQ_nearExt_cube_eq_zero_of_hot ϑ S (collarPhi R w I N_cells) hR W hζW q I H_cubes hz p]
  · rw [ite_eq_right hz]
    exact exteriorTouchQ_nearExt_retainedFactor_le_tildeQGen hϑ hR0 hw hζ hς₀ hς₁ hL hkc
      W hζW I N_cells S_hot (cube q z) p

/-- **Full Exterior `exteriorTouchQ` Decomposition into Near Edges + Far Nearest-Neighbor Edges**:
for `(W.stop : ℝ) ≤ ζ * R / 2`, splits `exteriorTouchQ W R F Iᶜ` into
`NearSurface.nearPairQ F W ζ R I Finset.univ` (`exteriorTouchQ` on `NearSurface.nearExt`)
plus the nearest-neighbor step energy on `{x ∈ Iᶜ : dist(x, I) > 3.5 ζ R}`. -/
theorem exteriorTouchQ_compl_le_nearPairQ_add_far_nn
    (F : Kernel d L) (W : Window) {R ζ : ℝ}
    (hhalf : (W.stop : ℝ) ≤ ζ * R / 2) (I : Region d L) :
    exteriorTouchQ W R F Iᶜ ≤
      NearSurface.nearPairQ F W ζ R I Finset.univ +
        R ^ 2 * ∑ a : Fin d.toNat, ∑ z ∈ Iᶜ \ thicken d ((7 / 2) * ζ * R) I,
          ∑ k : Orb d L, sq2 (factorDelta F z (z + Pi.single a (1 : ZMod L)) k) := by
  have hstop : (W.stop : ℝ) ≤ ζ * R := by linarith [Nat.cast_nonneg (α := ℝ) W.stop]
  have hζR_nn : 0 ≤ ζ * R := (Nat.cast_nonneg W.stop).trans hstop
  let Z := NearSurface.nearExt d ζ R I Finset.univ
  let E_far := Iᶜ \ thicken d (4 * ζ * R) I
  -- Step 1: Multiscale split `exteriorTouchQ W R F Iᶜ ≤ exteriorTouchQ W R F Z + factorQ W R F E_far`
  have hsplit : exteriorTouchQ W R F Iᶜ ≤
      exteriorTouchQ W R F Z + factorQ W R F E_far := by
    unfold exteriorTouchQ factorQ
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← scaleAvg_add]
    refine scaleAvg_mono_window W fun t _ ht_hi => ?_
    have ht_stop : (t : ℝ) ≤ (W.stop : ℝ) := by exact_mod_cast ht_hi.le
    have ht_4ζ : (t : ℝ) ≤ 4 * ζ * R := ht_stop.trans (hstop.trans (by nlinarith))
    unfold factorShifted
    have hE_univ : (∑ x ∈ E_far,
          if x + Pi.single a (t : ZMod L) ∈ E_far then
            ∑ k : Orb d L, sq2 (factorDelta F x (x + Pi.single a (t : ZMod L)) k)
          else 0) =
        ∑ x : Sites d L,
          if x ∈ E_far ∧ x + Pi.single a (t : ZMod L) ∈ E_far then
            ∑ k : Orb d L, sq2 (factorDelta F x (x + Pi.single a (t : ZMod L)) k)
          else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ E_far)]
      · refine Finset.sum_congr rfl fun x hx => ?_
        by_cases hy : x + Pi.single a (t : ZMod L) ∈ E_far
        · rw [ite_eq_left hy, ite_eq_left ⟨hx, hy⟩]
        · rw [ite_eq_right hy, ite_eq_right (fun h => hy h.2)]
      · intro x _ hx; exact ite_eq_right (fun h => hx h.1)
    rw [hE_univ, ← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg _)
    dsimp only
    set y := x + Pi.single a (t : ZMod L)
    let val := ∑ k : Orb d L, sq2 (factorDelta F x y k)
    have hval_nn : 0 ≤ val := Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
    have hxy : (torusMaxDist x y : ℝ) ≤ (t : ℝ) := by
      have h1 := torusMaxDist_add_single_le x a t
      rw [Whitney.torusMaxDist_comm y x] at h1
      exact_mod_cast h1
    by_cases hE : x ∈ Iᶜ ∨ y ∈ Iᶜ
    · rw [ite_eq_left hE]
      by_cases hnear : x ∈ Z ∨ y ∈ Z
      · rw [ite_eq_left hnear]
        have hnn2 : 0 ≤ if x ∈ E_far ∧ y ∈ E_far then val else 0 := by
          split_ifs <;> [exact hval_nn; exact le_rfl]
        linarith
      · rw [ite_eq_right hnear, zero_add]
        have hboth_far : x ∈ E_far ∧ y ∈ E_far := by
          have hxIc : x ∈ Iᶜ := by
            by_contra hx_notIc
            have hxI : x ∈ I := by simpa using hx_notIc
            have hyIc : y ∈ Iᶜ := hE.resolve_left hx_notIc
            have hyTh : y ∈ thicken d (4 * ζ * R) I := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, x, hxI, ?_⟩
              rw [Whitney.torusMaxDist_comm y x]
              exact hxy.trans ht_4ζ
            exact hnear (Or.inr (Finset.mem_inter.mpr
              ⟨Finset.mem_inter.mpr ⟨hyIc, Finset.mem_univ y⟩, hyTh⟩))
          have hyIc : y ∈ Iᶜ := by
            by_contra hy_notIc
            have hyI : y ∈ I := by simpa using hy_notIc
            have hxTh : x ∈ thicken d (4 * ζ * R) I :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ x, y, hyI, hxy.trans ht_4ζ⟩
            exact hnear (Or.inl (Finset.mem_inter.mpr
              ⟨Finset.mem_inter.mpr ⟨hxIc, Finset.mem_univ x⟩, hxTh⟩))
          have hx_notTh : x ∉ thicken d (4 * ζ * R) I := fun h =>
            hnear (Or.inl (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hxIc, Finset.mem_univ x⟩, h⟩))
          have hy_notTh : y ∉ thicken d (4 * ζ * R) I := fun h =>
            hnear (Or.inr (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hyIc, Finset.mem_univ y⟩, h⟩))
          exact ⟨Finset.mem_sdiff.mpr ⟨hxIc, hx_notTh⟩, Finset.mem_sdiff.mpr ⟨hyIc, hy_notTh⟩⟩
        rw [ite_eq_left hboth_far]
    · rw [ite_eq_right hE]
      have h1 : 0 ≤ if x ∈ Z ∨ y ∈ Z then val else 0 := by
        split_ifs <;> [exact hval_nn; exact le_rfl]
      have h2 : 0 ≤ if x ∈ E_far ∧ y ∈ E_far then val else 0 := by
        split_ifs <;> [exact hval_nn; exact le_rfl]
      exact add_nonneg h1 h2
  -- Step 2: Telescope `factorQ W R F E_far` and show `thicken d W.stop E_far ⊆ Iᶜ \ thicken d ((7 / 2) * ζ * R) I`
  rw [← TruncatedPair.nearPairQ_eq F W ζ R I Finset.univ] at hsplit
  have hth_sub : thicken d (W.stop : ℝ) E_far ⊆ Iᶜ \ thicken d ((7 / 2) * ζ * R) I := by
    intro z hz
    obtain ⟨u, hu_far, hzu⟩ := (Finset.mem_filter.mp hz).2
    obtain ⟨huIc, hu_not4⟩ := Finset.mem_sdiff.mp hu_far
    have hzIc : z ∈ Iᶜ := by
      rw [Finset.mem_compl]
      intro hzI
      apply hu_not4
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, z, hzI, ?_⟩
      rw [Whitney.torusMaxDist_comm u z]
      exact hzu.trans (hstop.trans (by nlinarith))
    have hz_not3 : z ∉ thicken d ((7 / 2) * ζ * R) I := by
      intro hz3
      obtain ⟨wI, hwI, hzwI⟩ := (Finset.mem_filter.mp hz3).2
      apply hu_not4
      have htri : (torusMaxDist u wI : ℝ) ≤
          (torusMaxDist u z : ℝ) + (torusMaxDist z wI : ℝ) := by
        exact_mod_cast GluePrice.torusMaxDist_triangle u z wI
      rw [Whitney.torusMaxDist_comm u z] at htri
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, wI, hwI, by linarith⟩
    exact Finset.mem_sdiff.mpr ⟨hzIc, hz_not3⟩
  have hnn_step := (multiscale_factor_region_le_nn W R F E_far).trans
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hth_sub
          fun _ _ _ => Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _)
      (sq_nonneg R))
  linarith

end GlobalNearAndSplit

end WeakExchange.HotNearQ
