-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.KernelTailsFourier
import Mathlib

/-!
# Lattice Fourier multipliers, coordinate commutators, and off-diagonal operator decay

We construct concrete bounded linear operators on `ℓ²(ℤ^d)`:
- the unitary lattice-to-torus Fourier isomorphism `fourierTransformEquiv`,
- scalar and finite-dimensional Hilbert-valued Fourier multipliers
  `scalarFourierMultiplier` and `vecFourierMultiplier`,
- discrete matrix kernels `operatorKernel` and their identification with
  `UnitAddTorus.mFourierCoeff`,
- spatial projections `indicatorOp`, rescaled unit cubes `unitCube`, bounded
  local coordinate multiplication operators `cubeCoordOp`, and iterated
  coordinate commutators `iteratedCubeCommutator`,
- off-diagonal operator norm decay `‖1_A T 1_{A'}‖ ≤ C_N (1 + dist(A, A'))^{-N}`
  via repeated coordinate commutators on unit cubes and Schur summation.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails

open HubbardCoexistence MeasureTheory
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace

section LatticeSpacesAndFourierEquiv

/-- `ℓ²(ℤ^d; ℂ)` on the infinite discrete lattice. -/
abbrev LatticeL2 (d : Dim) := lp (fun _ : Lattice d => ℂ) 2

/-- `ℓ²(ℤ^d; E)` valued in a normed space `E`. -/
abbrev VectorLatticeL2 (d : Dim) (E : Type*) [NormedAddCommGroup E] :=
  lp (fun _ : Lattice d => E) 2

/-- Normalized Haar product measure on `TorMom d`, matching `UnitAddTorus.mFourierBasis`. -/
abbrev TorusHaar (d : Dim) : Measure (HubbardTexture.TorMom d.toNat) :=
  Measure.pi (fun _ : Fin d.toNat => (AddCircle.haarAddCircle : Measure UnitAddCircle))

/-- `L²(𝕋^d; ℂ)` with respect to `TorusHaar d`. -/
abbrev TorusL2 (d : Dim) := Lp ℂ 2 (TorusHaar d)

lemma torusHaar_eq_volume (d : Dim) :
    TorusHaar d = (volume : Measure (HubbardTexture.TorMom d.toNat)) :=
  (unitAddTorus_volume_eq (Fin d.toNat)).symm

lemma memℓp_comp_equiv {α : Type*} {E : Type*} [NormedAddCommGroup E]
    (e : α ≃ α) (F : lp (fun _ : α => E) 2) :
    Memℓp (fun x : α => F (e x)) 2 := by
  have hsum : Summable (fun x : α => ‖F x‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp F).summable (by simp)
  exact memℓp_gen (e.summable_iff.mpr hsum)

lemma norm_comp_equiv_le {α : Type*} {E : Type*} [NormedAddCommGroup E]
    (e : α ≃ α) (F : lp (fun _ : α => E) 2) :
    ‖(⟨fun x => F (e x), memℓp_comp_equiv e F⟩ : lp (fun _ : α => E) 2)‖ ≤ ‖F‖ := by
  refine lp.norm_le_of_tsum_le (by simp) (norm_nonneg F) ?_
  change ∑' x : α, ‖F (e x)‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖F‖ ^ (2 : ℝ≥0∞).toReal
  rw [e.tsum_eq (fun x => ‖F x‖ ^ (2 : ℝ≥0∞).toReal)]
  exact (lp.hasSum_norm (by simp) F).tsum_eq.le

/-- Isometric spatial translation `(shiftEquiv d z F)(x) = F(x + z)` on `ℓ²(ℤ^d; ℂ)`. -/
def shiftEquiv (d : Dim) (z : Lattice d) : LatticeL2 d ≃ₗᵢ[ℂ] LatticeL2 d where
  toFun F := ⟨fun x => F (x + z), memℓp_comp_equiv (Equiv.addRight z) F⟩
  invFun F := ⟨fun x => F (x - z), memℓp_comp_equiv (Equiv.subRight z) F⟩
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  left_inv F := by ext x; simp
  right_inv F := by ext x; simp
  norm_map' F := by
    apply le_antisymm (norm_comp_equiv_le (Equiv.addRight z) F)
    let G : LatticeL2 d := ⟨fun x => F (x + z), memℓp_comp_equiv (Equiv.addRight z) F⟩
    have hFG : F = ⟨fun x => G (x - z), memℓp_comp_equiv (Equiv.subRight z) G⟩ := by
      ext x; change F x = F ((x - z) + z); simp
    conv_lhs => rw [hFG]
    exact norm_comp_equiv_le (Equiv.subRight z) G

/-- Bounded shift operator `(shiftOp d z F)(x) = F(x + z)` on `ℓ²(ℤ^d; ℂ)`. -/
def shiftOp (d : Dim) (z : Lattice d) : LatticeL2 d →L[ℂ] LatticeL2 d :=
  (shiftEquiv d z).toLinearIsometry.toContinuousLinearMap

@[simp]
lemma shiftOp_apply (d : Dim) (z : Lattice d) (F : LatticeL2 d) (x : Lattice d) :
    shiftOp d z F x = F (x + z) := rfl

/-- Lattice reflection `(latticeNegEquiv d F)(x) = F(-x)` on `ℓ²(ℤ^d; ℂ)`. -/
def latticeNegEquiv (d : Dim) : LatticeL2 d ≃ₗᵢ[ℂ] LatticeL2 d where
  toFun F := ⟨fun x => F (-x), memℓp_comp_equiv (Equiv.neg (Lattice d)) F⟩
  invFun F := ⟨fun x => F (-x), memℓp_comp_equiv (Equiv.neg (Lattice d)) F⟩
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  left_inv F := by ext x; change F (-(-x)) = F x; simp
  right_inv F := by ext x; change F (-(-x)) = F x; simp
  norm_map' F := by
    apply le_antisymm (norm_comp_equiv_le (Equiv.neg (Lattice d)) F)
    let G : LatticeL2 d := ⟨fun x => F (-x), memℓp_comp_equiv (Equiv.neg (Lattice d)) F⟩
    have hFG : F = ⟨fun x => G (-x), memℓp_comp_equiv (Equiv.neg (Lattice d)) G⟩ := by
      ext x; change F x = F (-(-x)); simp
    conv_lhs => rw [hFG]
    exact norm_comp_equiv_le (Equiv.neg (Lattice d)) G

@[simp]
lemma latticeNegEquiv_single (d : Dim) (y : Lattice d) (c : ℂ) :
    latticeNegEquiv d (lp.single 2 y c) = lp.single 2 (-y) c := by
  ext x
  change (lp.single 2 y c : Lattice d → ℂ) (-x) = (lp.single 2 (-y) c : Lattice d → ℂ) x
  simp only [lp.coeFn_single, Pi.single_apply]
  by_cases h : -x = y
  · have hx : x = -y := by rw [← h, neg_neg]
    simp [hx]
  · have hx : x ≠ -y := fun hx' => h (by rw [hx', neg_neg])
    simp [h, hx]

/-- Unitary Fourier transform `ℱ : ℓ²(ℤ^d; ℂ) ≃ₗᵢ[ℂ] L²(𝕋^d; ℂ)` sending the site basis
vector `δ_y` to `p ↦ e^{-2π i y · p}`. -/
def fourierTransformEquiv (d : Dim) : LatticeL2 d ≃ₗᵢ[ℂ] TorusL2 d :=
  (latticeNegEquiv d).trans (UnitAddTorus.mFourierBasis (d := Fin d.toNat)).repr.symm

lemma fourierTransformEquiv_single (d : Dim) (y : Lattice d) :
    fourierTransformEquiv d (lp.single 2 y (1 : ℂ)) =
      UnitAddTorus.mFourierLp 2 (-y) := by
  simp only [fourierTransformEquiv, LinearIsometryEquiv.trans_apply, latticeNegEquiv_single,
    HilbertBasis.repr_symm_single, UnitAddTorus.coe_mFourierBasis]

lemma fourierTransformEquiv_symm_apply (d : Dim) (g : TorusL2 d) (x : Lattice d) :
    (fourierTransformEquiv d).symm g x = UnitAddTorus.mFourierCoeff g (-x) := by
  change ((UnitAddTorus.mFourierBasis (d := Fin d.toNat)).repr g) (-x) = _
  exact UnitAddTorus.mFourierBasis_repr g (-x)

end LatticeSpacesAndFourierEquiv

section CLMSumHelpers

lemma clm_sum_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃]
    {ι : Type*} (s : Finset ι) (f : ι → E₂ →L[𝕜] E₃) (g : E₁ →L[𝕜] E₂) :
    (∑ i ∈ s, f i).comp g = ∑ i ∈ s, (f i).comp g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ContinuousLinearMap.add_comp, ih]

lemma clm_comp_sum {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃]
    {ι : Type*} (s : Finset ι) (f : E₂ →L[𝕜] E₃) (g : ι → E₁ →L[𝕜] E₂) :
    f.comp (∑ i ∈ s, g i) = ∑ i ∈ s, f.comp (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ContinuousLinearMap.comp_add, ih]

lemma lp_finset_sum_apply {α : Type*} {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} (s : Finset ι) (v : ι → lp (fun _ : α => E) 2) (x : α) :
    (∑ i ∈ s, v i) x = ∑ i ∈ s, (v i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (v a) x + (∑ i ∈ s, v i) x = (v a) x + ∑ i ∈ s, (v i) x
    rw [ih]

end CLMSumHelpers

section FourierMultipliers

/-- Pointwise multiplication by an `L^∞(𝕋^d)` symbol on `L²(𝕋^d)`. -/
def torusMulCLM (d : Dim) {m : HubbardTexture.TorMom d.toNat → ℂ}
    (hm : MemLp m ∞ (TorusHaar d)) : TorusL2 d →L[ℂ] TorusL2 d :=
  LinearMap.mkContinuous
    { toFun := fun g => hm.toLp m • g
      map_add' := fun g₁ g₂ => Lp.add_smul (hm.toLp m) g₁ g₂
      map_smul' := fun c g => by
        simp only [RingHom.id_apply]
        exact (Lp.smul_comm c (hm.toLp m) g).symm }
    ‖hm.toLp m‖
    (fun g => Lp.norm_smul_le (hm.toLp m) g)

lemma memLp_top_torus_of_bound {d : Dim} {m : HubbardTexture.TorMom d.toNat → ℂ}
    (hm : AEStronglyMeasurable m (volume : Measure (HubbardTexture.TorMom d.toNat)))
    {C : ℝ} (hC : ∀ t, ‖m t‖ ≤ C) :
    MemLp m ∞ (TorusHaar d) := by
  rw [torusHaar_eq_volume]
  exact memLp_top_of_bound hm C (Filter.Eventually.of_forall hC)

lemma memLp_top_torus_of_continuous {d : Dim} {m : HubbardTexture.TorMom d.toNat → ℂ}
    (hm : Continuous m) :
    MemLp m ∞ (TorusHaar d) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hm.continuousOn
  exact memLp_top_torus_of_bound hm.aestronglyMeasurable (fun t => hC t (Set.mem_univ t))

lemma norm_toLp_top_le_of_bound {d : Dim} {m : HubbardTexture.TorMom d.toNat → ℂ}
    (hm : MemLp m ∞ (TorusHaar d)) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t, ‖m t‖ ≤ C) :
    ‖hm.toLp m‖ ≤ C := by
  rw [Lp.norm_toLp]
  have he : eLpNorm m ∞ (TorusHaar d) ≤ ENNReal.ofReal C := by
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall hb)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans (ENNReal.toReal_ofReal hC).le

open Classical in
/-- Scalar Fourier multiplier `T_m : ℓ²(ℤ^d; ℂ) →L[ℂ] ℓ²(ℤ^d; ℂ)` with periodic symbol `m`. -/
def scalarFourierMultiplier (d : Dim) (m : HubbardTexture.TorMom d.toNat → ℂ) :
    LatticeL2 d →L[ℂ] LatticeL2 d :=
  if hm : MemLp m ∞ (TorusHaar d) then
    (fourierTransformEquiv d).symm.toLinearIsometry.toContinuousLinearMap.comp
      ((torusMulCLM d hm).comp (fourierTransformEquiv d).toLinearIsometry.toContinuousLinearMap)
  else 0

lemma scalarFourierMultiplier_eq_of_memLp (d : Dim) {m : HubbardTexture.TorMom d.toNat → ℂ}
    (hm : MemLp m ∞ (TorusHaar d)) :
    scalarFourierMultiplier d m =
      (fourierTransformEquiv d).symm.toLinearIsometry.toContinuousLinearMap.comp
        ((torusMulCLM d hm).comp (fourierTransformEquiv d).toLinearIsometry.toContinuousLinearMap) := by
  simp only [scalarFourierMultiplier, hm, ↓reduceDIte]

theorem norm_scalarFourierMultiplier_le (d : Dim) (m : HubbardTexture.TorMom d.toNat → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t, ‖m t‖ ≤ C) :
    ‖scalarFourierMultiplier d m‖ ≤ C := by
  by_cases hm : MemLp m ∞ (TorusHaar d)
  · rw [scalarFourierMultiplier_eq_of_memLp d hm]
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun F => ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map]
    calc ‖torusMulCLM d hm (fourierTransformEquiv d F)‖
        ≤ ‖hm.toLp m‖ * ‖fourierTransformEquiv d F‖ :=
          Lp.norm_smul_le (hm.toLp m) (fourierTransformEquiv d F)
      _ = ‖hm.toLp m‖ * ‖F‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ C * ‖F‖ := mul_le_mul_of_nonneg_right (norm_toLp_top_le_of_bound hm hC hb) (norm_nonneg F)
  · simp only [scalarFourierMultiplier, hm, ↓reduceDIte, norm_zero]
    exact hC

theorem scalarFourierMultiplier_comp (d : Dim)
    {m₁ m₂ : HubbardTexture.TorMom d.toNat → ℂ}
    (hm₁ : MemLp m₁ ∞ (TorusHaar d)) (hm₂ : MemLp m₂ ∞ (TorusHaar d)) :
    (scalarFourierMultiplier d m₁).comp (scalarFourierMultiplier d m₂) =
      scalarFourierMultiplier d (fun t => m₁ t * m₂ t) := by
  have hm₁₂ : MemLp (fun t => m₁ t * m₂ t) ∞ (TorusHaar d) := hm₁.smul hm₂
  rw [scalarFourierMultiplier_eq_of_memLp d hm₁,
    scalarFourierMultiplier_eq_of_memLp d hm₂,
    scalarFourierMultiplier_eq_of_memLp d hm₁₂]
  ext F : 1
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
  congr 1
  let g : TorusL2 d := fourierTransformEquiv d F
  change (hm₁.toLp m₁ • (hm₂.toLp m₂ • g : TorusL2 d) : TorusL2 d) =
    (hm₁₂.toLp (fun t => m₁ t * m₂ t) • g : TorusL2 d)
  apply Subtype.ext
  refine AEEqFun.ext ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hm₁.toLp m₁) (hm₂.toLp m₂ • g : TorusL2 d),
    Lp.coeFn_lpSMul (r := 2) (hm₂.toLp m₂) g,
    Lp.coeFn_lpSMul (r := 2) (hm₁₂.toLp (fun t => m₁ t * m₂ t)) g,
    hm₁.coeFn_toLp, hm₂.coeFn_toLp, hm₁₂.coeFn_toLp] with t h1 h2 h12 e1 e2 e12
  rw [h1, h12]
  simp only [Pi.smul_apply', smul_eq_mul]
  rw [h2]
  simp only [Pi.smul_apply', smul_eq_mul, e1, e2, e12, mul_assoc]

theorem scalarFourierMultiplier_one (d : Dim) :
    scalarFourierMultiplier d (fun _ => (1 : ℂ)) = ContinuousLinearMap.id ℂ (LatticeL2 d) := by
  have hm : MemLp (fun _ : HubbardTexture.TorMom d.toNat => (1 : ℂ)) ∞ (TorusHaar d) :=
    memLp_top_torus_of_continuous continuous_const
  rw [scalarFourierMultiplier_eq_of_memLp d hm]
  ext F : 1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  have hone : torusMulCLM d hm (fourierTransformEquiv d F) = fourierTransformEquiv d F := by
    change (hm.toLp _ • fourierTransformEquiv d F : TorusL2 d) = fourierTransformEquiv d F
    apply Subtype.ext
    refine AEEqFun.ext ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (hm.toLp _) (fourierTransformEquiv d F), hm.coeFn_toLp]
      with t h1 h2
    rw [h1, Pi.smul_apply', h2, one_smul]
  rw [hone, LinearIsometryEquiv.symm_apply_apply]

theorem scalarFourierMultiplier_sub (d : Dim)
    {m₁ m₂ : HubbardTexture.TorMom d.toNat → ℂ}
    (hm₁ : MemLp m₁ ∞ (TorusHaar d)) (hm₂ : MemLp m₂ ∞ (TorusHaar d)) :
    scalarFourierMultiplier d (fun t => m₁ t - m₂ t) =
      scalarFourierMultiplier d m₁ - scalarFourierMultiplier d m₂ := by
  have hsub : MemLp (m₁ - m₂) ∞ (TorusHaar d) := hm₁.sub hm₂
  change scalarFourierMultiplier d (m₁ - m₂) = _
  rw [scalarFourierMultiplier_eq_of_memLp d hm₁,
    scalarFourierMultiplier_eq_of_memLp d hm₂,
    scalarFourierMultiplier_eq_of_memLp d hsub]
  ext F : 1
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, ← map_sub]
  congr 1
  let g : TorusL2 d := fourierTransformEquiv d F
  change (hsub.toLp (m₁ - m₂) • g : TorusL2 d) =
    (hm₁.toLp m₁ • g : TorusL2 d) - (hm₂.toLp m₂ • g : TorusL2 d)
  apply Subtype.ext
  refine AEEqFun.ext ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hsub.toLp (m₁ - m₂)) g,
    Lp.coeFn_sub (hm₁.toLp m₁ • g : TorusL2 d) (hm₂.toLp m₂ • g : TorusL2 d),
    Lp.coeFn_lpSMul (r := 2) (hm₁.toLp m₁) g,
    Lp.coeFn_lpSMul (r := 2) (hm₂.toLp m₂) g,
    hsub.coeFn_toLp, hm₁.coeFn_toLp, hm₂.coeFn_toLp] with t h12 hdiff h1 h2 e12 e1 e2
  rw [h12, hdiff]
  simp only [Pi.sub_apply, Pi.smul_apply', smul_eq_mul]
  rw [h1, h2]
  simp only [Pi.smul_apply', smul_eq_mul, e12, e1, e2, Pi.sub_apply, sub_mul]

/-- Isometric coordinate injection `ℓ²(ℤ^d; ℂ) →L[ℂ] ℓ²(ℤ^d; EuclideanSpace ℂ κ)` into slot `k`. -/
def fiberSingleCLM (d : Dim) {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ) :
    LatticeL2 d →L[ℂ] VectorLatticeL2 d (EuclideanSpace ℂ κ) :=
  LinearMap.mkContinuous
    { toFun := fun F =>
        ⟨fun x => EuclideanSpace.single k (F x), by
          refine (lp.memℓp F).mono' fun x => ?_
          rw [PiLp.norm_single]⟩
      map_add' := fun F₁ F₂ => by
        ext x j
        change (EuclideanSpace.single k (F₁ x + F₂ x)) j =
          (EuclideanSpace.single k (F₁ x)) j + (EuclideanSpace.single k (F₂ x)) j
        by_cases hjk : j = k <;> simp [EuclideanSpace.single, hjk]
      map_smul' := fun c F => by
        ext x j
        change (EuclideanSpace.single k (c * F x)) j =
          c * (EuclideanSpace.single k (F x)) j
        by_cases hjk : j = k <;> simp [EuclideanSpace.single, hjk] }
    1
    (fun F => by
      rw [one_mul]
      refine lp.norm_le_of_tsum_le (by simp) (norm_nonneg F) ?_
      have hpt : (fun x : Lattice d =>
          ‖(EuclideanSpace.single k (F x) : EuclideanSpace ℂ κ)‖ ^ (2 : ℝ≥0∞).toReal) =
          fun x => ‖F x‖ ^ (2 : ℝ≥0∞).toReal := by
        funext x
        rw [PiLp.norm_single]
      change ∑' x : Lattice d,
        ‖(EuclideanSpace.single k (F x) : EuclideanSpace ℂ κ)‖ ^ (2 : ℝ≥0∞).toReal ≤ _
      rw [hpt]
      exact (lp.hasSum_norm (by simp) F).tsum_eq.le)

/-- Vector-valued Fourier multiplier `T_M : ℓ²(ℤ^d; ℂ) →L[ℂ] ℓ²(ℤ^d; EuclideanSpace ℂ κ)`. -/
def vecFourierMultiplier (d : Dim) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : HubbardTexture.TorMom d.toNat → EuclideanSpace ℂ κ) :
    LatticeL2 d →L[ℂ] VectorLatticeL2 d (EuclideanSpace ℂ κ) :=
  ∑ k : κ, (fiberSingleCLM d k).comp (scalarFourierMultiplier d (fun t => M t k))

@[simp]
lemma vecFourierMultiplier_apply_coord (d : Dim) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : HubbardTexture.TorMom d.toNat → EuclideanSpace ℂ κ)
    (F : LatticeL2 d) (x : Lattice d) (k : κ) :
    (vecFourierMultiplier d M F x) k =
      scalarFourierMultiplier d (fun t => M t k) F x := by
  unfold vecFourierMultiplier
  rw [sum_apply, lp_finset_sum_apply]
  have hsum : (∑ j : κ, ((fiberSingleCLM d j).comp (scalarFourierMultiplier d (fun t => M t j))) F x) k =
      ∑ j : κ, (((fiberSingleCLM d j).comp (scalarFourierMultiplier d (fun t => M t j))) F x) k := by
    let proj : EuclideanSpace ℂ κ →L[ℂ] ℂ := EuclideanSpace.proj k
    exact map_sum proj _ Finset.univ
  rw [hsum, Finset.sum_eq_single k]
  · change (EuclideanSpace.single k (scalarFourierMultiplier d (fun t => M t k) F x)) k = _
    simp [EuclideanSpace.single]
  · intro j _ hjk
    change (EuclideanSpace.single j (scalarFourierMultiplier d (fun t => M t j) F x)) k = 0
    have hkj : k ≠ j := Ne.symm hjk
    simp [EuclideanSpace.single, hkj]
  · intro habs; exact (habs (Finset.mem_univ k)).elim

theorem vecFourierMultiplier_comp_scalar (d : Dim) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : HubbardTexture.TorMom d.toNat → EuclideanSpace ℂ κ}
    {m : HubbardTexture.TorMom d.toNat → ℂ}
    (hM : ∀ k : κ, MemLp (fun t => M t k) ∞ (TorusHaar d))
    (hm : MemLp m ∞ (TorusHaar d)) :
    (vecFourierMultiplier d M).comp (scalarFourierMultiplier d m) =
      vecFourierMultiplier d (fun t => m t • M t) := by
  unfold vecFourierMultiplier
  rw [clm_sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousLinearMap.comp_assoc, scalarFourierMultiplier_comp d (hM k) hm]
  congr 2
  funext t
  change M t k * m t = (m t • M t) k
  simp [mul_comm]

/-- Sharp `κ`-independent operator norm bound `‖T_M‖ ≤ sup_t ‖M(t)‖` on `ℓ²(ℤ^d)`. -/
theorem norm_vecFourierMultiplier_le (d : Dim) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : HubbardTexture.TorMom d.toNat → EuclideanSpace ℂ κ)
    {C : ℝ} (hC : 0 ≤ C)
    (hM_meas : ∀ k : κ,
      AEStronglyMeasurable (fun t => M t k) (volume : Measure (HubbardTexture.TorMom d.toNat)))
    (hb : ∀ t, ‖M t‖ ≤ C) :
    ‖vecFourierMultiplier d M‖ ≤ C := by
  have hm : ∀ k : κ, MemLp (fun t => M t k) ∞ (TorusHaar d) := fun k =>
    memLp_top_torus_of_bound (hM_meas k) fun t => (PiLp.norm_apply_le (M t) k).trans (hb t)
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun F => ?_
  refine lp.norm_le_of_forall_sum_le (by simp) (mul_nonneg hC (norm_nonneg F)) fun S => ?_
  change ∑ x ∈ S, ‖vecFourierMultiplier d M F x‖ ^ (2 : ℝ≥0∞).toReal ≤
    (C * ‖F‖) ^ (2 : ℝ≥0∞).toReal
  have htwo : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by simp
  rw [htwo, Real.rpow_natCast]
  simp_rw [Real.rpow_natCast, EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  let g : TorusL2 d := fourierTransformEquiv d F
  have hL2_norm_sq : ∀ u : TorusL2 d, ‖u‖ ^ 2 = ∫ t, ‖u t‖ ^ 2 ∂(TorusHaar d) := by
    intro u
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) u, MeasureTheory.L2.inner_def,
      ← integral_re (MeasureTheory.L2.integrable_inner u u)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hcoord : ∀ k : κ,
      ∑ x ∈ S, ‖(vecFourierMultiplier d M F x) k‖ ^ 2 ≤
        ∫ t, ‖M t k‖ ^ 2 * ‖g t‖ ^ 2 ∂(TorusHaar d) := by
    intro k
    simp_rw [vecFourierMultiplier_apply_coord]
    have hle_norm : ∑ x ∈ S, ‖scalarFourierMultiplier d (fun t => M t k) F x‖ ^ 2 ≤
        ‖scalarFourierMultiplier d (fun t => M t k) F‖ ^ 2 := by
      have hsum := lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal)
        (scalarFourierMultiplier d (fun t => M t k) F)
      have h1 := sum_le_hasSum S (fun x _ => by positivity) hsum
      simpa [htwo] using h1
    refine hle_norm.trans ?_
    rw [scalarFourierMultiplier_eq_of_memLp d (hm k)]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map]
    change ‖((hm k).toLp (fun t => M t k) • g : TorusL2 d)‖ ^ 2 ≤ _
    rw [hL2_norm_sq ((hm k).toLp (fun t => M t k) • g)]
    refine le_of_eq (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_lpSMul (r := 2) ((hm k).toLp (fun t => M t k)) g, (hm k).coeFn_toLp]
      with t ht1 ht2
    rw [ht1, Pi.smul_apply', ht2, smul_eq_mul, norm_mul, mul_pow]
  have hfg_int : ∀ k : κ, Integrable (fun t => ‖M t k‖ ^ 2 * ‖g t‖ ^ 2) (TorusHaar d) := by
    intro k
    have hg2 : Integrable (fun t => ‖g t‖ ^ 2) (TorusHaar d) := (Lp.memLp g).norm.integrable_sq
    refine hg2.bdd_mul (c := C ^ 2) ?_ (Filter.Eventually.of_forall fun t => ?_)
    · rw [torusHaar_eq_volume] at *
      exact ((hM_meas k).norm.pow 2)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le (M t) k).trans (hb t)) 2
  calc ∑ k : κ, ∑ x ∈ S, ‖(vecFourierMultiplier d M F x) k‖ ^ 2
      ≤ ∑ k : κ, ∫ t, ‖M t k‖ ^ 2 * ‖g t‖ ^ 2 ∂(TorusHaar d) :=
        Finset.sum_le_sum fun k _ => hcoord k
    _ = ∫ t, (∑ k : κ, ‖M t k‖ ^ 2) * ‖g t‖ ^ 2 ∂(TorusHaar d) := by
        rw [← integral_finsetSum _ fun k _ => hfg_int k]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [← Finset.sum_mul]
    _ ≤ ∫ t, C ^ 2 * ‖g t‖ ^ 2 ∂(TorusHaar d) := by
        have hg2 : Integrable (fun t => ‖g t‖ ^ 2) (TorusHaar d) := (Lp.memLp g).norm.integrable_sq
        have hsum_int : Integrable (fun t => (∑ k : κ, ‖M t k‖ ^ 2) * ‖g t‖ ^ 2) (TorusHaar d) := by
          simpa only [Finset.sum_mul] using integrable_finsetSum Finset.univ (fun k _ => hfg_int k)
        refine integral_mono hsum_int (hg2.const_mul (C ^ 2)) fun t => ?_
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← EuclideanSpace.norm_sq_eq (M t)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb t) 2
    _ = C ^ 2 * ∫ t, ‖g t‖ ^ 2 ∂(TorusHaar d) := integral_const_mul (C ^ 2) _
    _ = (C * ‖F‖) ^ 2 := by
        rw [← hL2_norm_sq g,
          show ‖g‖ = ‖F‖ from LinearIsometryEquiv.norm_map (fourierTransformEquiv d) F]
        ring

/-- Discrete position-space matrix kernel `K_S(x, y) = (S δ_y)(x)` of an operator on `ℓ²(ℤ^d)`. -/
def operatorKernel {d : Dim} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : LatticeL2 d →L[ℂ] VectorLatticeL2 d E) (x y : Lattice d) : E :=
  (S (lp.single 2 y (1 : ℂ))) x

theorem operatorKernel_scalarFourierMultiplier (d : Dim)
    {m : HubbardTexture.TorMom d.toNat → ℂ} (hm : MemLp m ∞ (TorusHaar d))
    (x y : Lattice d) :
    operatorKernel (scalarFourierMultiplier d m) x y =
      UnitAddTorus.mFourierCoeff m (y - x) := by
  unfold operatorKernel
  rw [scalarFourierMultiplier_eq_of_memLp d hm]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, fourierTransformEquiv_single,
    fourierTransformEquiv_symm_apply]
  change UnitAddTorus.mFourierCoeff ((hm.toLp m • UnitAddTorus.mFourierLp 2 (-y) : TorusL2 d)) (-x) =
    UnitAddTorus.mFourierCoeff m (y - x)
  unfold UnitAddTorus.mFourierCoeff
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hm.toLp m) (UnitAddTorus.mFourierLp 2 (-y)),
    hm.coeFn_toLp, UnitAddTorus.coeFn_mFourierLp 2 (-y)] with t h1 h2 h3
  rw [h1, Pi.smul_apply', h2, h3]
  simp only [smul_eq_mul, neg_neg]
  have hadd : UnitAddTorus.mFourier x t * (m t * UnitAddTorus.mFourier (-y) t) =
      (UnitAddTorus.mFourier x t * UnitAddTorus.mFourier (-y) t) * m t := by ring
  rw [hadd, ← UnitAddTorus.mFourier_add, show x + -y = -(y - x) by abel]

theorem operatorKernel_vecFourierMultiplier (d : Dim) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : HubbardTexture.TorMom d.toNat → EuclideanSpace ℂ κ}
    (hM : ∀ k : κ, MemLp (fun t => M t k) ∞ (TorusHaar d))
    (x y : Lattice d) :
    operatorKernel (vecFourierMultiplier d M) x y =
      UnitAddTorus.mFourierCoeff M (y - x) := by
  have hprob := unitAddTorus_isProbabilityMeasure (Fin d.toNat)
  have hM_int : Integrable M (volume : Measure (HubbardTexture.TorMom d.toNat)) := by
    have heq : M = fun t => ∑ k : κ, M t k • (EuclideanSpace.single k (1 : ℂ) : EuclideanSpace ℂ κ) := by
      funext t; ext j
      have hproj : (∑ k : κ, M t k • (EuclideanSpace.single k (1 : ℂ) : EuclideanSpace ℂ κ)) j =
          ∑ k : κ, (M t k • (EuclideanSpace.single k (1 : ℂ) : EuclideanSpace ℂ κ)) j :=
        map_sum (EuclideanSpace.proj j : EuclideanSpace ℂ κ →L[ℂ] ℂ) _ Finset.univ
      rw [hproj, Finset.sum_eq_single j]
      · simp [EuclideanSpace.single]
      · intro k _ hkj
        have hjk : j ≠ k := Ne.symm hkj
        simp [EuclideanSpace.single, hjk]
      · intro habs; exact (habs (Finset.mem_univ j)).elim
    rw [heq]
    refine integrable_finsetSum Finset.univ fun k _ => ?_
    have hk_haar : Integrable (fun t => M t k) (TorusHaar d) := (hM k).integrable le_top
    rw [torusHaar_eq_volume] at hk_haar
    exact hk_haar.smul_const _
  ext k
  unfold operatorKernel
  rw [vecFourierMultiplier_apply_coord]
  change operatorKernel (scalarFourierMultiplier d (fun t => M t k)) x y =
    (UnitAddTorus.mFourierCoeff M (y - x)) k
  rw [operatorKernel_scalarFourierMultiplier d (hM k) x y,
    mFourierCoeff_eq_volume_integral, mFourierCoeff_eq_volume_integral]
  let proj : EuclideanSpace ℂ κ →L[ℂ] ℂ := EuclideanSpace.proj k
  have hint : Integrable (fun t => UnitAddTorus.mFourier (-(y - x)) t • M t) := by
    refine hM_int.bdd_smul 1 (UnitAddTorus.mFourier (-(y - x))).continuous.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t => (norm_mFourier_apply _ t).le
  have hcomm : (∫ t, proj (UnitAddTorus.mFourier (-(y - x)) t • M t)) =
      proj (∫ t, UnitAddTorus.mFourier (-(y - x)) t • M t) :=
    (proj.restrictScalars ℝ).integral_comp_comm hint
  change ∫ t, UnitAddTorus.mFourier (-(y - x)) t • M t k =
    proj (∫ t, UnitAddTorus.mFourier (-(y - x)) t • M t)
  rw [← hcomm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [proj.map_smul]
  rfl

end FourierMultipliers

section DiagonalOperatorsAndCubes

/-- Bounded diagonal scalar multiplication operator `(diagBoundedOp w F)(x) = w(x) • F(x)`
on `ℓ²(ℤ^d; E)`. -/
def diagBoundedOp {d : Dim} (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : Lattice d → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ x, ‖w x‖ ≤ C) :
    VectorLatticeL2 d E →L[ℂ] VectorLatticeL2 d E :=
  LinearMap.mkContinuous
    { toFun := fun F =>
        ⟨fun x => w x • F x, by
          have h1 : Memℓp (fun x : Lattice d => C * ‖F x‖) 2 := (lp.memℓp F).norm.const_mul C
          refine h1.mono fun x => ?_
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hw x) (norm_nonneg _)⟩
      map_add' := fun _ _ => by ext x; exact smul_add (w x) _ _
      map_smul' := fun c F => by ext x; exact smul_comm (w x) c (F x) }
    C
    (fun F => by
      refine lp.norm_le_of_forall_sum_le (by simp) (mul_nonneg hC (norm_nonneg F)) fun S => ?_
      change ∑ x ∈ S, ‖w x • F x‖ ^ (2 : ℝ≥0∞).toReal ≤ (C * ‖F‖) ^ (2 : ℝ≥0∞).toReal
      have htwo : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by simp
      rw [htwo, Real.rpow_natCast, mul_pow]
      simp_rw [Real.rpow_natCast, norm_smul, mul_pow]
      calc ∑ x ∈ S, ‖w x‖ ^ 2 * ‖F x‖ ^ 2
          ≤ ∑ x ∈ S, C ^ 2 * ‖F x‖ ^ 2 :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hw x) 2) (sq_nonneg _)
        _ = C ^ 2 * ∑ x ∈ S, ‖F x‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ C ^ 2 * ‖F‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
            have hsum := lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal) F
            simpa [htwo] using sum_le_hasSum S (fun _ _ => by positivity) hsum)

@[simp]
lemma diagBoundedOp_apply {d : Dim} (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : Lattice d → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ x, ‖w x‖ ≤ C)
    (F : VectorLatticeL2 d E) (x : Lattice d) :
    diagBoundedOp E w C hC hw F x = w x • F x := rfl

lemma norm_diagBoundedOp_le {d : Dim} (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : Lattice d → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ x, ‖w x‖ ≤ C) :
    ‖diagBoundedOp E w C hC hw‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

open Classical in
/-- Spatial indicator projection `1_A` on `ℓ²(ℤ^d; E)`. -/
def indicatorOp {d : Dim} (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : Set (Lattice d)) : VectorLatticeL2 d E →L[ℂ] VectorLatticeL2 d E :=
  diagBoundedOp E (fun x => if x ∈ A then (1 : ℂ) else 0) 1 zero_le_one
    (fun x => by split_ifs <;> simp)

@[simp]
lemma indicatorOp_apply {d : Dim} (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : Set (Lattice d)) (F : VectorLatticeL2 d E) (x : Lattice d) :
    indicatorOp E A F x = open Classical in if x ∈ A then F x else 0 := by
  classical
  unfold indicatorOp
  rw [diagBoundedOp_apply]
  split_ifs <;> simp

lemma norm_indicatorOp_le {d : Dim} (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : Set (Lattice d)) :
    ‖indicatorOp (d := d) E A‖ ≤ 1 :=
  norm_diagBoundedOp_le _ _ 1 zero_le_one _

lemma indicatorOp_comp_indicatorOp {d : Dim} (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : Set (Lattice d)) :
    (indicatorOp E A).comp (indicatorOp E B) = indicatorOp E (A ∩ B) := by
  classical
  ext F x
  simp only [ContinuousLinearMap.comp_apply, indicatorOp_apply, Set.mem_inter_iff]
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]

lemma indicatorOp_empty {d : Dim} (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    indicatorOp (d := d) E ∅ = 0 := by
  ext F x
  simp [indicatorOp_apply]

/-- Rescaled unit cube `Q_m = {x ∈ ℤ^d : ∀ a, m_a ≤ x_a / R < m_a + 1}` in `ℤ^d`. -/
def unitCube {d : Dim} (R : ℝ) (m : Lattice d) : Set (Lattice d) :=
  {x | ∀ a : Fin d.toNat, (m a : ℝ) ≤ (x a : ℝ) / R ∧ (x a : ℝ) / R < (m a : ℝ) + 1}

/-- The unique unit-cube index `m_a = ⌊x_a / R⌋` containing `x ∈ ℤ^d`. -/
def cubeIndex {d : Dim} (R : ℝ) (x : Lattice d) : Lattice d :=
  fun a => ⌊(x a : ℝ) / R⌋

lemma mem_unitCube_iff_cubeIndex {d : Dim} (R : ℝ) (x m : Lattice d) :
    x ∈ unitCube R m ↔ cubeIndex R x = m := by
  simp only [unitCube, cubeIndex, funext_iff, Int.floor_eq_iff]
  rfl

lemma mem_unitCube_cubeIndex {d : Dim} (R : ℝ) (x : Lattice d) :
    x ∈ unitCube R (cubeIndex R x) :=
  (mem_unitCube_iff_cubeIndex R x (cubeIndex R x)).mpr rfl

lemma unitCube_offset_abs_le {d : Dim} {R : ℝ} {m : Lattice d} {x : Lattice d}
    (hx : x ∈ unitCube R m) (a : Fin d.toNat) :
    |(x a : ℝ) / R - ((m a : ℝ) + 1 / 2)| ≤ 1 / 2 := by
  obtain ⟨h1, h2⟩ := hx a
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma unitCube_coord_abs_le {d : Dim} (R : ℝ) (m : Lattice d) {x : Lattice d}
    (hx : x ∈ unitCube R m) (a : Fin d.toNat) :
    |(x a : ℝ) / R| ≤ |(m a : ℝ) + 1 / 2| + 1 / 2 := by
  have h1 := unitCube_offset_abs_le hx a
  have h2 := abs_add_le ((x a : ℝ) / R - ((m a : ℝ) + 1 / 2)) ((m a : ℝ) + 1 / 2)
  rw [sub_add_cancel] at h2
  linarith

open Classical in
/-- Local rescaled coordinate multiplication `(X_{a, m} F)(x) = 1_{Q_m}(x) (x_a / R) F(x)`. -/
def cubeCoordOp {d : Dim} (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℝ) (a : Fin d.toNat) (m : Lattice d) :
    VectorLatticeL2 d E →L[ℂ] VectorLatticeL2 d E :=
  diagBoundedOp E
    (fun x => if x ∈ unitCube R m then (((x a : ℝ) / R : ℝ) : ℂ) else 0)
    (|(m a : ℝ) + 1 / 2| + 1 / 2)
    (by positivity)
    (fun x => by
      split_ifs with hx
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact unitCube_coord_abs_le R m hx a
      · rw [norm_zero]; positivity)

@[simp]
lemma cubeCoordOp_apply {d : Dim} (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℝ) (a : Fin d.toNat) (m : Lattice d) (F : VectorLatticeL2 d E) (x : Lattice d) :
    cubeCoordOp E R a m F x =
      open Classical in if x ∈ unitCube R m then (((x a : ℝ) / R : ℝ) : ℂ) • F x else 0 := by
  classical
  unfold cubeCoordOp
  rw [diagBoundedOp_apply]
  by_cases hx : x ∈ unitCube R m <;> simp [hx]

lemma cubeCoordOp_comm_indicatorOp {d : Dim} (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℝ) (a : Fin d.toNat) (m : Lattice d) :
    (cubeCoordOp E R a m).comp (indicatorOp E (unitCube R m)) =
      (indicatorOp E (unitCube R m)).comp (cubeCoordOp E R a m) := by
  classical
  ext F x
  simp only [ContinuousLinearMap.comp_apply, cubeCoordOp_apply, indicatorOp_apply]
  by_cases hx : x ∈ unitCube R m <;> simp [hx]

open Classical in
/-- Centered offset multiplication `(U_{a, m} F)(x) = 1_{Q_m}(x) (x_a / R - (m_a + 1/2)) F(x)`,
whose operator norm on `ℓ²(ℤ^d; E)` is at most `1/2`. -/
def cubeOffsetOp {d : Dim} (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℝ) (a : Fin d.toNat) (m : Lattice d) :
    VectorLatticeL2 d E →L[ℂ] VectorLatticeL2 d E :=
  diagBoundedOp E
    (fun x => if x ∈ unitCube R m then ((((x a : ℝ) / R - ((m a : ℝ) + 1 / 2)) : ℝ) : ℂ) else 0)
    (1 / 2)
    (by norm_num)
    (fun x => by
      split_ifs with hx
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact unitCube_offset_abs_le hx a
      · rw [norm_zero]; norm_num)

lemma norm_cubeOffsetOp_le {d : Dim} (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℝ) (a : Fin d.toNat) (m : Lattice d) :
    ‖cubeOffsetOp E R a m‖ ≤ 1 / 2 :=
  norm_diagBoundedOp_le _ _ (1 / 2) (by norm_num) _

lemma cubeCoordOp_eq_center_add_offset {d : Dim} (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] (R : ℝ) (a : Fin d.toNat) (m : Lattice d) :
    cubeCoordOp E R a m =
      (((m a : ℝ) + 1 / 2 : ℝ) : ℂ) • indicatorOp E (unitCube R m) + cubeOffsetOp E R a m := by
  classical
  ext F x
  simp only [add_apply, smul_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    cubeCoordOp_apply, cubeOffsetOp, diagBoundedOp_apply, indicatorOp_apply]
  by_cases hx : x ∈ unitCube R m
  · simp only [hx, ↓reduceIte, ← add_smul]
    congr 1
    push_cast
    ring
  · simp [hx]

/-- Single coordinate commutator `X_{a, m} S - S X_{a, m'}` between unit cubes `Q_m` and `Q_{m'}`. -/
def cubeCommutator {d : Dim} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℝ) (a : Fin d.toNat) (m m' : Lattice d)
    (S : LatticeL2 d →L[ℂ] VectorLatticeL2 d E) :
    LatticeL2 d →L[ℂ] VectorLatticeL2 d E :=
  (cubeCoordOp E R a m).comp S - S.comp (cubeCoordOp ℂ R a m')

/-- `N`-fold iterated coordinate commutator `ad_{X_a}^N(S)` between unit cubes `Q_m` and `Q_{m'}`. -/
def iteratedCubeCommutator {d : Dim} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (R : ℝ) (a : Fin d.toNat) (m m' : Lattice d)
    (S : LatticeL2 d →L[ℂ] VectorLatticeL2 d E) :
    LatticeL2 d →L[ℂ] VectorLatticeL2 d E :=
  match N with
  | 0 => S
  | N + 1 => cubeCommutator R a m m' (iteratedCubeCommutator N R a m m' S)

lemma cubeCommutator_localized {d : Dim} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℝ) (a : Fin d.toNat) (m m' : Lattice d)
    (S : LatticeL2 d →L[ℂ] VectorLatticeL2 d E) :
    (indicatorOp E (unitCube R m)).comp
        ((cubeCommutator R a m m' S).comp (indicatorOp ℂ (unitCube R m'))) =
      cubeCommutator R a m m'
        ((indicatorOp E (unitCube R m)).comp (S.comp (indicatorOp ℂ (unitCube R m')))) := by
  unfold cubeCommutator
  simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
    ← ContinuousLinearMap.comp_assoc]
  rw [← cubeCoordOp_comm_indicatorOp E R a m]
  simp only [ContinuousLinearMap.comp_assoc, cubeCoordOp_comm_indicatorOp ℂ R a m']

/-- Key commutator inversion estimate on separated unit cubes: if `|m_a - m'_a| ≥ 2` and `S`
is supported on `Q_m × Q_{m'}`, then `‖S‖ ≤ (2 / |m_a - m'_a|) ‖[X_a, S]‖`. -/
theorem norm_le_of_cubeCommutator {d : Dim} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℝ) (a : Fin d.toNat) (m m' : Lattice d)
    (S : LatticeL2 d →L[ℂ] VectorLatticeL2 d E)
    (hloc : (indicatorOp E (unitCube R m)).comp (S.comp (indicatorOp ℂ (unitCube R m'))) = S)
    (hsep : (2 : ℝ) ≤ |((m a - m' a : ℤ) : ℝ)|) :
    ‖S‖ ≤ (2 / |((m a - m' a : ℤ) : ℝ)|) * ‖cubeCommutator R a m m' S‖ := by
  let δ : ℝ := ((m a - m' a : ℤ) : ℝ)
  have hδ : (2 : ℝ) ≤ |δ| := hsep
  have hδ_pos : 0 < |δ| := by linarith
  let U := cubeOffsetOp E R a m
  let U' := cubeOffsetOp ℂ R a m'
  have hS_left : (indicatorOp E (unitCube R m)).comp S = S := by
    calc (indicatorOp E (unitCube R m)).comp S
        = (indicatorOp E (unitCube R m)).comp
            ((indicatorOp E (unitCube R m)).comp (S.comp (indicatorOp ℂ (unitCube R m')))) := by
          rw [hloc]
      _ = ((indicatorOp E (unitCube R m)).comp (indicatorOp E (unitCube R m))).comp
            (S.comp (indicatorOp ℂ (unitCube R m'))) := by rw [ContinuousLinearMap.comp_assoc]
      _ = S := by
          rw [indicatorOp_comp_indicatorOp, Set.inter_self, hloc]
  have hS_right : S.comp (indicatorOp ℂ (unitCube R m')) = S := by
    calc S.comp (indicatorOp ℂ (unitCube R m'))
        = ((indicatorOp E (unitCube R m)).comp (S.comp (indicatorOp ℂ (unitCube R m')))).comp
            (indicatorOp ℂ (unitCube R m')) := by rw [hloc]
      _ = (indicatorOp E (unitCube R m)).comp
            (S.comp ((indicatorOp ℂ (unitCube R m')).comp (indicatorOp ℂ (unitCube R m')))) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = S := by
          rw [indicatorOp_comp_indicatorOp, Set.inter_self, hloc]
  have hcomm_eq : cubeCommutator R a m m' S =
      (δ : ℂ) • S + (U.comp S - S.comp U') := by
    unfold cubeCommutator
    rw [cubeCoordOp_eq_center_add_offset E R a m,
      cubeCoordOp_eq_center_add_offset ℂ R a m',
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      hS_left, hS_right]
    ext F x
    simp only [sub_apply, add_apply, smul_apply, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, δ, U, U']
    have hc : ((((m a : ℝ) + 1 / 2 : ℝ) : ℂ) - (((m' a : ℝ) + 1 / 2 : ℝ) : ℂ)) =
        (((m a - m' a : ℤ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [← hc, sub_smul]
    abel
  have hsolve : (δ : ℂ) • S = cubeCommutator R a m m' S - (U.comp S - S.comp U') :=
    eq_sub_of_add_eq hcomm_eq.symm
  have hnorm_δ : |δ| * ‖S‖ = ‖(δ : ℂ) • S‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hU_le : ‖U.comp S - S.comp U'‖ ≤ ‖S‖ := by
    calc ‖U.comp S - S.comp U'‖
        ≤ ‖U.comp S‖ + ‖S.comp U'‖ := norm_sub_le _ _
      _ ≤ ‖U‖ * ‖S‖ + ‖S‖ * ‖U'‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le U S)
            (ContinuousLinearMap.opNorm_comp_le S U')
      _ ≤ (1 / 2) * ‖S‖ + ‖S‖ * (1 / 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (norm_cubeOffsetOp_le E R a m) (norm_nonneg S))
            (mul_le_mul_of_nonneg_left (norm_cubeOffsetOp_le ℂ R a m') (norm_nonneg S))
      _ = ‖S‖ := by ring
  have htri : |δ| * ‖S‖ ≤ ‖cubeCommutator R a m m' S‖ + ‖S‖ := by
    rw [hnorm_δ, hsolve]
    linarith [norm_sub_le (cubeCommutator R a m m' S) (U.comp S - S.comp U'), hU_le]
  have hhalf : (|δ| / 2) * ‖S‖ ≤ (|δ| - 1) * ‖S‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg S)
  have hsub : (|δ| / 2) * ‖S‖ ≤ ‖cubeCommutator R a m m' S‖ := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]
  linarith

/-- Iterated commutator norm bound on separated unit cubes (`|m_a - m'_a| ≥ 2`). -/
theorem norm_le_of_iteratedCubeCommutator {d : Dim} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (R : ℝ) (a : Fin d.toNat) (m m' : Lattice d)
    (S : LatticeL2 d →L[ℂ] VectorLatticeL2 d E)
    (hsep : (2 : ℝ) ≤ |((m a - m' a : ℤ) : ℝ)|) :
    ‖(indicatorOp E (unitCube R m)).comp (S.comp (indicatorOp ℂ (unitCube R m')))‖ ≤
      (2 / |((m a - m' a : ℤ) : ℝ)|) ^ N *
        ‖iteratedCubeCommutator N R a m m'
          ((indicatorOp E (unitCube R m)).comp (S.comp (indicatorOp ℂ (unitCube R m'))))‖ := by
  induction N with
  | zero =>
    simp [iteratedCubeCommutator]
  | succ N ih =>
    let S₀ := (indicatorOp E (unitCube R m)).comp (S.comp (indicatorOp ℂ (unitCube R m')))
    have hlocN : ∀ k : ℕ,
        (indicatorOp E (unitCube R m)).comp
          ((iteratedCubeCommutator k R a m m' S₀).comp (indicatorOp ℂ (unitCube R m'))) =
        iteratedCubeCommutator k R a m m' S₀ := by
      intro k
      induction k with
      | zero =>
        simp only [iteratedCubeCommutator]
        calc (indicatorOp E (unitCube R m)).comp (S₀.comp (indicatorOp ℂ (unitCube R m')))
            = ((indicatorOp E (unitCube R m)).comp (indicatorOp E (unitCube R m))).comp
                (S.comp ((indicatorOp ℂ (unitCube R m')).comp (indicatorOp ℂ (unitCube R m')))) := by
              simp only [S₀, ContinuousLinearMap.comp_assoc]
          _ = S₀ := by
              simp only [indicatorOp_comp_indicatorOp, Set.inter_self, S₀]
      | succ k ihk =>
        simp only [iteratedCubeCommutator]
        rw [cubeCommutator_localized, ihk]
    have hstep := norm_le_of_cubeCommutator R a m m'
      (iteratedCubeCommutator N R a m m' S₀) (hlocN N) hsep
    have hc_nn : 0 ≤ 2 / |((m a - m' a : ℤ) : ℝ)| := by positivity
    calc ‖S₀‖ ≤ (2 / |((m a - m' a : ℤ) : ℝ)|) ^ N *
            ‖iteratedCubeCommutator N R a m m' S₀‖ := ih
      _ ≤ (2 / |((m a - m' a : ℤ) : ℝ)|) ^ N *
            ((2 / |((m a - m' a : ℤ) : ℝ)|) *
              ‖cubeCommutator R a m m' (iteratedCubeCommutator N R a m m' S₀)‖) :=
          mul_le_mul_of_nonneg_left hstep (pow_nonneg hc_nn N)
      _ = (2 / |((m a - m' a : ℤ) : ℝ)|) ^ (N + 1) *
            ‖iteratedCubeCommutator (N + 1) R a m m' S₀‖ := by
          change (2 / |((m a - m' a : ℤ) : ℝ)|) ^ N *
              ((2 / |((m a - m' a : ℤ) : ℝ)|) *
                ‖cubeCommutator R a m m' (iteratedCubeCommutator N R a m m' S₀)‖) =
            (2 / |((m a - m' a : ℤ) : ℝ)|) ^ (N + 1) *
              ‖cubeCommutator R a m m' (iteratedCubeCommutator N R a m m' S₀)‖
          rw [pow_succ]
          ring

/-- One-step identification of `[X_a, 1_{Q_m} T 1_{Q_{m'}}]` with `1_{Q_m} T' 1_{Q_{m'}}`
whenever `K_{T'}(x, y) = ((x_a - y_a) / R) K_T(x, y)`. -/
lemma cubeCommutator_eq_of_kernel_step {d : Dim} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℝ) (a : Fin d.toNat) (m m' : Lattice d)
    (T T' : LatticeL2 d →L[ℂ] VectorLatticeL2 d E)
    (hstep : ∀ x y : Lattice d,
      operatorKernel T' x y = ((((x a - y a : ℤ) : ℝ) / R : ℝ) : ℂ) • operatorKernel T x y) :
    cubeCommutator R a m m'
        ((indicatorOp E (unitCube R m)).comp (T.comp (indicatorOp ℂ (unitCube R m')))) =
      (indicatorOp E (unitCube R m)).comp (T'.comp (indicatorOp ℂ (unitCube R m'))) := by
  classical
  refine lp.ext_continuousLinearMap (by simp : (2 : ℝ≥0∞) ≠ ⊤) fun y => ?_
  apply ContinuousLinearMap.ext_ring
  ext x
  have h1 : (lp.singleContinuousLinearMap ℂ (fun _ : Lattice d => ℂ) 2 y) (1 : ℂ) =
      lp.single 2 y (1 : ℂ) := rfl
  simp only [ContinuousLinearMap.comp_apply, h1, cubeCommutator, sub_apply,
    lp.coeFn_sub, Pi.sub_apply, cubeCoordOp_apply, indicatorOp_apply]
  have hind : ∀ (z : Lattice d) (r : ℂ),
      indicatorOp ℂ (unitCube R m') (if z ∈ unitCube R m' then r • lp.single 2 z (1 : ℂ) else 0) =
        if z ∈ unitCube R m' then r • lp.single 2 z (1 : ℂ) else 0 := by
    intro z r
    ext w
    simp only [indicatorOp_apply]
    by_cases hz : z ∈ unitCube R m'
    · simp only [hz, ↓reduceIte]
      by_cases hwz : w = z
      · subst hwz; simp [hz]
      · simp [lp.coeFn_smul, lp.coeFn_single, Pi.single_eq_of_ne hwz]
    · simp [hz]
  have hsingle_ind : indicatorOp ℂ (unitCube R m') (lp.single 2 y (1 : ℂ)) =
      if y ∈ unitCube R m' then lp.single 2 y (1 : ℂ) else 0 := by
    ext w
    simp only [indicatorOp_apply]
    by_cases hwy : w = y
    · subst hwy
      by_cases hy : w ∈ unitCube R m' <;> simp [hy]
    · by_cases hy : y ∈ unitCube R m' <;>
        simp [hy, Pi.single_eq_of_ne hwy]
  have hcoord_single :
      cubeCoordOp ℂ R a m' (lp.single 2 y (1 : ℂ)) =
      if y ∈ unitCube R m' then (((y a : ℝ) / R : ℝ) : ℂ) • lp.single 2 y (1 : ℂ) else 0 := by
    ext w
    simp only [cubeCoordOp_apply]
    by_cases hwy : w = y
    · subst hwy
      by_cases hy : w ∈ unitCube R m' <;> simp [hy, lp.coeFn_smul, lp.coeFn_single]
    · by_cases hy : y ∈ unitCube R m' <;>
        simp [hy, lp.coeFn_smul, lp.coeFn_single, Pi.single_eq_of_ne hwy]
  rw [hsingle_ind, hcoord_single, hind y (((y a : ℝ) / R : ℝ) : ℂ)]
  by_cases hx : x ∈ unitCube R m
  · by_cases hy : y ∈ unitCube R m'
    · simp only [hx, hy, ↓reduceIte, map_smul, lp.coeFn_smul, Pi.smul_apply]
      change (((x a : ℝ) / R : ℝ) : ℂ) • operatorKernel T x y -
          (((y a : ℝ) / R : ℝ) : ℂ) • operatorKernel T x y =
        operatorKernel T' x y
      rw [hstep x y, ← sub_smul]
      congr 1
      push_cast
      ring
    · simp [hx, hy]
  · simp [hx]

/-- `N`-step identification of `ad_{X_a}^N (1_{Q_m} (T 0) 1_{Q_{m'}})` with `1_{Q_m} (T N) 1_{Q_{m'}}`. -/
theorem iteratedCubeCommutator_eq_of_kernel_chain {d : Dim} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (R : ℝ) (a : Fin d.toNat) (m m' : Lattice d)
    (T : ℕ → LatticeL2 d →L[ℂ] VectorLatticeL2 d E)
    (hchain : ∀ k < N, ∀ x y : Lattice d,
      operatorKernel (T (k + 1)) x y =
        ((((x a - y a : ℤ) : ℝ) / R : ℝ) : ℂ) • operatorKernel (T k) x y) :
    iteratedCubeCommutator N R a m m'
        ((indicatorOp E (unitCube R m)).comp ((T 0).comp (indicatorOp ℂ (unitCube R m')))) =
      (indicatorOp E (unitCube R m)).comp ((T N).comp (indicatorOp ℂ (unitCube R m'))) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [iteratedCubeCommutator]
    rw [ih (fun k hk => hchain k (Nat.lt_succ_of_lt hk))]
    exact cubeCommutator_eq_of_kernel_step R a m m' (T N) (T (N + 1)) (hchain N (Nat.lt_succ_self N))

end DiagonalOperatorsAndCubes

section SchurOffDiagonalDecay

/-- Integer `ℓ^∞` distance `max_a |m_a - m'_a|` between cube indices in `ℤ^d`. -/
def cubeMaxDist {d : Dim} (m m' : Lattice d) : ℕ :=
  (Finset.univ.sup' (fin_d_nonempty d) fun a => (m a - m' a).natAbs)

lemma exists_coord_cubeMaxDist {d : Dim} (m m' : Lattice d) :
    ∃ a : Fin d.toNat, cubeMaxDist m m' = (m a - m' a).natAbs := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' (fin_d_nonempty d)
    (fun b : Fin d.toNat => (m b - m' b).natAbs)
  exact ⟨a, ha⟩

lemma rescaledSetDist_le_cubeMaxDist {d : Dim} {R : ℝ} (hR : 0 < R)
    {A A' : Set (Lattice d)} {m m' : Lattice d}
    {x y : Lattice d} (hxA : x ∈ A) (hxQ : x ∈ unitCube R m)
    (hyA : y ∈ A') (hyQ : y ∈ unitCube R m') :
    1 + rescaledSetDist R A A' ≤
      (1 + Real.sqrt d.toReal) * (1 + (cubeMaxDist m m' : ℝ)) := by
  have h1 : rescaledSetDist R A A' ≤ rescaledDist R x y := rescaledSetDist_le hR hxA hyA
  have hcoord : ∀ a : Fin d.toNat,
      |((x a - y a : ℤ) : ℝ)| / R ≤ (cubeMaxDist m m' : ℝ) + 1 := by
    intro a
    have hxm := unitCube_offset_abs_le hxQ a
    have hym := unitCube_offset_abs_le hyQ a
    have hdiff : ((x a - y a : ℤ) : ℝ) / R =
        (((m a - m' a : ℤ) : ℝ)) +
          (((x a : ℝ) / R - ((m a : ℝ) + 1 / 2)) - ((y a : ℝ) / R - ((m' a : ℝ) + 1 / 2))) := by
      push_cast
      ring
    have habs_m : |((m a - m' a : ℤ) : ℝ)| = ((m a - m' a).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hle_sup : ((m a - m' a).natAbs : ℝ) ≤ (cubeMaxDist m m' : ℝ) := by
      exact_mod_cast Finset.le_sup' (f := fun b : Fin d.toNat => (m b - m' b).natAbs)
        (Finset.mem_univ a)
    have htri := abs_add_le (((m a - m' a : ℤ) : ℝ))
      (((x a : ℝ) / R - ((m a : ℝ) + 1 / 2)) - ((y a : ℝ) / R - ((m' a : ℝ) + 1 / 2)))
    have htri2 := abs_sub ((x a : ℝ) / R - ((m a : ℝ) + 1 / 2))
      ((y a : ℝ) / R - ((m' a : ℝ) + 1 / 2))
    rw [← abs_of_pos hR, ← abs_div, hdiff]
    linarith
  have hdist : rescaledDist R x y ≤ Real.sqrt d.toReal * ((cubeMaxDist m m' : ℝ) + 1) := by
    obtain ⟨a, ha⟩ := exists_coord_rescaledDist_le hR x y
    exact ha.trans (mul_le_mul_of_nonneg_left (hcoord a) (Real.sqrt_nonneg _))
  have hd : 0 ≤ Real.sqrt d.toReal := Real.sqrt_nonneg _
  have hc : 0 ≤ (cubeMaxDist m m' : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma finset_sum_union_le_of_nonneg {α : Type*} [DecidableEq α]
    (A B : Finset α) {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ A ∪ B, g x ≤ ∑ x ∈ A, g x + ∑ x ∈ B, g x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := g)
  have hnn : 0 ≤ ∑ x ∈ A ∩ B, g x := Finset.sum_nonneg fun x _ => hg x
  linarith

private lemma sum_inv_one_add_natAbs_sq_le (I : Finset ℤ) :
    ∑ k ∈ I, (1 : ℝ) / (1 + (k.natAbs : ℝ)) ^ 2 ≤ 3 := by
  let M : ℕ := I.sup Int.natAbs
  have hsub : I ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro k hk
    have hkM : k.natAbs ≤ M := Finset.le_sup hk
    have habs : |k| ≤ (M : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hkM
    exact Finset.mem_Icc.mpr (abs_le.mp habs)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  have hnat : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 : ℝ) / (2 + (j : ℝ)) ^ 2 ≤ 1 := by
    intro n
    calc ∑ j ∈ Finset.range n, (1 : ℝ) / (2 + (j : ℝ)) ^ 2
        ≤ ∑ j ∈ Finset.range n, (1 / (1 + (j : ℝ)) - 1 / (1 + ((j + 1 : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          push_cast
          have h1 : 0 < 1 + (j : ℝ) := by positivity
          have h2 : 0 < 2 + (j : ℝ) := by positivity
          have hsub_eq : 1 / (1 + (j : ℝ)) - 1 / (1 + ((j : ℝ) + 1)) =
              1 / ((1 + (j : ℝ)) * (2 + (j : ℝ))) := by
            field_simp
            ring
          rw [hsub_eq]
          refine one_div_le_one_div_of_le (by positivity) ?_
          nlinarith
      _ = 1 / (1 + ((0 : ℕ) : ℝ)) - 1 / (1 + (n : ℝ)) := by
          have htele := Finset.sum_range_sub' (fun j : ℕ => 1 / (1 + (j : ℝ))) n
          simpa using htele
      _ ≤ 1 := by
          have : 0 ≤ 1 / (1 + (n : ℝ)) := by positivity
          norm_num at *
          linarith
  have hpos_sum : ∑ j ∈ Finset.range M, (1 : ℝ) / (1 + (((j + 1 : ℕ) : ℤ).natAbs : ℝ)) ^ 2 ≤ 1 := by
    convert hnat M using 2 with j
    rw [Int.natAbs_natCast]
    push_cast
    ring
  have hneg_sum : ∑ j ∈ Finset.range M, (1 : ℝ) / (1 + ((-((j + 1 : ℕ) : ℤ)).natAbs : ℝ)) ^ 2 ≤ 1 := by
    convert hnat M using 2 with j
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    push_cast
    ring
  let S₀ : Finset ℤ := {0}
  let S_pos : Finset ℤ := (Finset.range M).image (fun j : ℕ => ((j + 1 : ℕ) : ℤ))
  let S_neg : Finset ℤ := (Finset.range M).image (fun j : ℕ => -((j + 1 : ℕ) : ℤ))
  have hcover : Finset.Icc (-(M : ℤ)) (M : ℤ) ⊆ S₀ ∪ (S_pos ∪ S_neg) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rcases lt_trichotomy k 0 with hlt | rfl | hgt
    · apply Finset.mem_union_right
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(-k).toNat - 1, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · omega
    · exact Finset.mem_union_left _ (Finset.mem_singleton_self 0)
    · apply Finset.mem_union_right
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨k.toNat - 1, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · omega
  have hg_nn : ∀ k : ℤ, 0 ≤ (1 : ℝ) / (1 + (k.natAbs : ℝ)) ^ 2 := fun _ => by positivity
  calc ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (1 : ℝ) / (1 + (k.natAbs : ℝ)) ^ 2
      ≤ ∑ k ∈ S₀ ∪ (S_pos ∪ S_neg), (1 : ℝ) / (1 + (k.natAbs : ℝ)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
    _ ≤ (∑ k ∈ S₀, (1 : ℝ) / (1 + (k.natAbs : ℝ)) ^ 2) +
          ((∑ k ∈ S_pos, (1 : ℝ) / (1 + (k.natAbs : ℝ)) ^ 2) +
            (∑ k ∈ S_neg, (1 : ℝ) / (1 + (k.natAbs : ℝ)) ^ 2)) := by
        refine (finset_sum_union_le_of_nonneg S₀ (S_pos ∪ S_neg) hg_nn).trans ?_
        exact add_le_add_right (finset_sum_union_le_of_nonneg S_pos S_neg hg_nn) _
    _ ≤ 1 + (1 + 1) := by
        have h0 : ∑ k ∈ S₀, (1 : ℝ) / (1 + (k.natAbs : ℝ)) ^ 2 = 1 := by simp [S₀]
        have hp : ∑ k ∈ S_pos, (1 : ℝ) / (1 + (k.natAbs : ℝ)) ^ 2 =
            ∑ j ∈ Finset.range M, (1 : ℝ) / (1 + (((j + 1 : ℕ) : ℤ).natAbs : ℝ)) ^ 2 := by
          refine Finset.sum_image fun i _ j _ hij => by omega
        have hn : ∑ k ∈ S_neg, (1 : ℝ) / (1 + (k.natAbs : ℝ)) ^ 2 =
            ∑ j ∈ Finset.range M, (1 : ℝ) / (1 + ((-((j + 1 : ℕ) : ℤ)).natAbs : ℝ)) ^ 2 := by
          refine Finset.sum_image fun i _ j _ hij => by omega
        rw [h0, hp, hn]
        linarith
    _ = 3 := by norm_num

private lemma finset_prod_le_prod_of_nonneg {α : Type*} (s : Finset α)
    (f g : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.prod_insert hb]
    have hfb : 0 ≤ f b := hf b (Finset.mem_insert_self b s)
    have hbg : f b ≤ g b := hfg b (Finset.mem_insert_self b s)
    have hgb : 0 ≤ g b := hfb.trans hbg
    have hfs : 0 ≤ ∏ a ∈ s, f a :=
      Finset.prod_nonneg fun a ha => hf a (Finset.mem_insert_of_mem ha)
    exact mul_le_mul hbg
      (ih (fun a ha => hf a (Finset.mem_insert_of_mem ha))
        (fun a ha => hfg a (Finset.mem_insert_of_mem ha)))
      hfs hgb

private lemma sum_inv_one_add_cubeMaxDist_pow_le {d : Dim} (H : Finset (Lattice d)) :
    ∑ h ∈ H, (1 : ℝ) / (1 + (cubeMaxDist h 0 : ℝ)) ^ (2 * d.toNat) ≤ (3 : ℝ) ^ d.toNat := by
  classical
  let I : Finset ℤ := H.biUnion fun h => Finset.univ.image fun a : Fin d.toNat => h a
  let P : Finset (Lattice d) := Fintype.piFinset fun _ : Fin d.toNat => I
  have hHP : H ⊆ P := by
    intro h hh
    refine Fintype.mem_piFinset.mpr fun a => ?_
    exact Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  have hpt : ∀ h : Lattice d,
      (1 : ℝ) / (1 + (cubeMaxDist h 0 : ℝ)) ^ (2 * d.toNat) ≤
        ∏ a : Fin d.toNat, (1 : ℝ) / (1 + ((h a).natAbs : ℝ)) ^ 2 := by
    intro h
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
    refine one_div_le_one_div_of_le (Finset.prod_pos fun a _ => by positivity) ?_
    calc ∏ a : Fin d.toNat, (1 + ((h a).natAbs : ℝ)) ^ 2
        ≤ ∏ _a : Fin d.toNat, (1 + (cubeMaxDist h 0 : ℝ)) ^ 2 := by
          refine finset_prod_le_prod_of_nonneg Finset.univ
            (fun a => (1 + ((h a).natAbs : ℝ)) ^ 2)
            (fun _ => (1 + (cubeMaxDist h 0 : ℝ)) ^ 2)
            (fun _ _ => sq_nonneg _) fun a _ => ?_
          have hle : ((h a).natAbs : ℝ) ≤ (cubeMaxDist h 0 : ℝ) := by
            have : (h a).natAbs = (h a - (0 : Lattice d) a).natAbs := by simp
            rw [this]
            exact_mod_cast Finset.le_sup'
              (f := fun b : Fin d.toNat => (h b - (0 : Lattice d) b).natAbs) (Finset.mem_univ a)
          exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = (1 + (cubeMaxDist h 0 : ℝ)) ^ (2 * d.toNat) := by
          simp [← pow_mul]
  calc ∑ h ∈ H, (1 : ℝ) / (1 + (cubeMaxDist h 0 : ℝ)) ^ (2 * d.toNat)
      ≤ ∑ h ∈ H, ∏ a : Fin d.toNat, (1 : ℝ) / (1 + ((h a).natAbs : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun h _ => hpt h
    _ ≤ ∑ h ∈ P, ∏ a : Fin d.toNat, (1 : ℝ) / (1 + ((h a).natAbs : ℝ)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hHP fun _ _ _ =>
          Finset.prod_nonneg fun _ _ => by positivity
    _ = ∏ _a : Fin d.toNat, ∑ k ∈ I, (1 : ℝ) / (1 + (k.natAbs : ℝ)) ^ 2 := by
        exact (Finset.prod_univ_sum (fun _ : Fin d.toNat => I)
          (fun _ k => (1 : ℝ) / (1 + (k.natAbs : ℝ)) ^ 2)).symm
    _ = (∑ k ∈ I, (1 : ℝ) / (1 + (k.natAbs : ℝ)) ^ 2) ^ d.toNat := by simp
    _ ≤ (3 : ℝ) ^ d.toNat :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
          (sum_inv_one_add_natAbs_sq_le I) d.toNat

private lemma finset_schur_bound {d : Dim} (M₁ M₂ : Finset (Lattice d))
    (u v : Lattice d → ℝ) :
    ∑ m ∈ M₁, ∑ m' ∈ M₂,
        ((1 : ℝ) / (1 + (cubeMaxDist m m' : ℝ)) ^ (2 * d.toNat)) * u m * v m' ≤
      (3 : ℝ) ^ d.toNat *
        Real.sqrt (∑ m ∈ M₁, u m ^ 2) * Real.sqrt (∑ m' ∈ M₂, v m' ^ 2) := by
  classical
  let w : Lattice d → Lattice d → ℝ := fun m m' =>
    (1 : ℝ) / (1 + (cubeMaxDist m m' : ℝ)) ^ (2 * d.toNat)
  have hw_nn : ∀ m m', 0 ≤ w m m' := fun _ _ => by unfold w; positivity
  have hrow : ∀ m : Lattice d, ∑ m' ∈ M₂, w m m' ≤ (3 : ℝ) ^ d.toNat := by
    intro m
    let H : Finset (Lattice d) := M₂.image (fun m' => m - m')
    have heq : ∑ m' ∈ M₂, w m m' =
        ∑ h ∈ H, (1 : ℝ) / (1 + (cubeMaxDist h 0 : ℝ)) ^ (2 * d.toNat) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun m' _ => ?_
        have hdist : cubeMaxDist m m' = cubeMaxDist (m - m') 0 := by
          unfold cubeMaxDist
          congr 1; funext a; simp
        simp [w, hdist]
      · intro a _ b _ hab
        dsimp only at hab
        have : m - (m - a) = m - (m - b) := by rw [hab]
        simpa using this
    rw [heq]
    exact sum_inv_one_add_cubeMaxDist_pow_le H
  have hcol : ∀ m' : Lattice d, ∑ m ∈ M₁, w m m' ≤ (3 : ℝ) ^ d.toNat := by
    intro m'
    let H : Finset (Lattice d) := M₁.image (fun m => m - m')
    have heq : ∑ m ∈ M₁, w m m' =
        ∑ h ∈ H, (1 : ℝ) / (1 + (cubeMaxDist h 0 : ℝ)) ^ (2 * d.toNat) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun m _ => ?_
        have hdist : cubeMaxDist m m' = cubeMaxDist (m - m') 0 := by
          unfold cubeMaxDist
          congr 1; funext a; simp
        simp [w, hdist]
      · intro a _ b _ hab
        dsimp only at hab
        have : (a - m') + m' = (b - m') + m' := by rw [hab]
        simpa using this
    rw [heq]
    exact sum_inv_one_add_cubeMaxDist_pow_le H
  let P := M₁ ×ˢ M₂
  let A : Lattice d × Lattice d → ℝ := fun p => Real.sqrt (w p.1 p.2) * u p.1
  let B : Lattice d × Lattice d → ℝ := fun p => Real.sqrt (w p.1 p.2) * v p.2
  have hLHS_eq : ∑ m ∈ M₁, ∑ m' ∈ M₂, w m m' * u m * v m' = ∑ p ∈ P, A p * B p := by
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [A, B]
    have hsq := Real.mul_self_sqrt (hw_nn p.1 p.2)
    calc w p.1 p.2 * u p.1 * v p.2
        = (Real.sqrt (w p.1 p.2) * Real.sqrt (w p.1 p.2)) * u p.1 * v p.2 := by rw [hsq]
      _ = (Real.sqrt (w p.1 p.2) * u p.1) * (Real.sqrt (w p.1 p.2) * v p.2) := by ring
  have hcs : (∑ p ∈ P, A p * B p) ^ 2 ≤ (∑ p ∈ P, A p ^ 2) * (∑ p ∈ P, B p ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq P A B
  have hA_le : ∑ p ∈ P, A p ^ 2 ≤ (3 : ℝ) ^ d.toNat * ∑ m ∈ M₁, u m ^ 2 := by
    rw [Finset.sum_product]
    calc ∑ m ∈ M₁, ∑ m' ∈ M₂, (Real.sqrt (w m m') * u m) ^ 2
        = ∑ m ∈ M₁, u m ^ 2 * ∑ m' ∈ M₂, w m m' := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m' _ => ?_
          rw [mul_pow, Real.sq_sqrt (hw_nn m m'), mul_comm]
      _ ≤ ∑ m ∈ M₁, u m ^ 2 * (3 : ℝ) ^ d.toNat :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hrow m) (sq_nonneg _)
      _ = (3 : ℝ) ^ d.toNat * ∑ m ∈ M₁, u m ^ 2 := by rw [← Finset.sum_mul, mul_comm]
  have hB_le : ∑ p ∈ P, B p ^ 2 ≤ (3 : ℝ) ^ d.toNat * ∑ m' ∈ M₂, v m' ^ 2 := by
    rw [Finset.sum_product_right]
    calc ∑ m' ∈ M₂, ∑ m ∈ M₁, (Real.sqrt (w m m') * v m') ^ 2
        = ∑ m' ∈ M₂, v m' ^ 2 * ∑ m ∈ M₁, w m m' := by
          refine Finset.sum_congr rfl fun m' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [mul_pow, Real.sq_sqrt (hw_nn m m'), mul_comm]
      _ ≤ ∑ m' ∈ M₂, v m' ^ 2 * (3 : ℝ) ^ d.toNat :=
          Finset.sum_le_sum fun m' _ => mul_le_mul_of_nonneg_left (hcol m') (sq_nonneg _)
      _ = (3 : ℝ) ^ d.toNat * ∑ m' ∈ M₂, v m' ^ 2 := by rw [← Finset.sum_mul, mul_comm]
  have hsq_le : (∑ p ∈ P, A p * B p) ^ 2 ≤
      ((3 : ℝ) ^ d.toNat * Real.sqrt (∑ m ∈ M₁, u m ^ 2) *
        Real.sqrt (∑ m' ∈ M₂, v m' ^ 2)) ^ 2 := by
    refine hcs.trans ?_
    have hprod := mul_le_mul hA_le hB_le
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    refine hprod.trans (le_of_eq ?_)
    have hu_sq := Real.sq_sqrt (Finset.sum_nonneg fun m (_ : m ∈ M₁) => sq_nonneg (u m))
    have hv_sq := Real.sq_sqrt (Finset.sum_nonneg fun m' (_ : m' ∈ M₂) => sq_nonneg (v m'))
    calc ((3 : ℝ) ^ d.toNat * ∑ m ∈ M₁, u m ^ 2) *
          ((3 : ℝ) ^ d.toNat * ∑ m' ∈ M₂, v m' ^ 2)
        = ((3 : ℝ) ^ d.toNat) ^ 2 * (Real.sqrt (∑ m ∈ M₁, u m ^ 2) ^ 2) *
            (Real.sqrt (∑ m' ∈ M₂, v m' ^ 2) ^ 2) := by
          rw [hu_sq, hv_sq]; ring
      _ = _ := by ring
  rw [hLHS_eq]
  exact le_of_sq_le_sq hsq_le (by positivity)

/-- Unit-cube off-diagonal operator bound from coordinate commutator chains along all axes. -/
lemma unitCube_offDiag_bound_of_commutators {d : Dim} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : ℕ) (R : ℝ) (T₀ : LatticeL2 d →L[ℂ] VectorLatticeL2 d E)
    {B : ℝ} (hB : 0 ≤ B) (hT₀ : ‖T₀‖ ≤ B)
    (hcomm : ∀ a : Fin d.toNat, ∃ T : ℕ → LatticeL2 d →L[ℂ] VectorLatticeL2 d E,
      T 0 = T₀ ∧ ‖T M‖ ≤ B ∧
      ∀ k < M, ∀ x y : Lattice d,
        operatorKernel (T (k + 1)) x y =
          ((((x a - y a : ℤ) : ℝ) / R : ℝ) : ℂ) • operatorKernel (T k) x y)
    (m m' : Lattice d) :
    ‖(indicatorOp E (unitCube R m)).comp (T₀.comp (indicatorOp ℂ (unitCube R m')))‖ ≤
      ((4 : ℝ) ^ M * B) / (1 + (cubeMaxDist m m' : ℝ)) ^ M := by
  have hpos : 0 < (1 + (cubeMaxDist m m' : ℝ)) ^ M := by positivity
  rw [le_div_iff₀ hpos]
  by_cases hnear : cubeMaxDist m m' ≤ 1
  · have h1 : (1 + (cubeMaxDist m m' : ℝ)) ≤ 4 := by
      have : (cubeMaxDist m m' : ℝ) ≤ 1 := by exact_mod_cast hnear
      linarith
    have hnorm : ‖(indicatorOp E (unitCube R m)).comp (T₀.comp (indicatorOp ℂ (unitCube R m')))‖ ≤ B := by
      calc ‖(indicatorOp E (unitCube R m)).comp (T₀.comp (indicatorOp ℂ (unitCube R m')))‖
          ≤ ‖indicatorOp E (unitCube R m)‖ * ‖T₀.comp (indicatorOp ℂ (unitCube R m'))‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖T₀‖ * ‖indicatorOp ℂ (unitCube R m')‖) :=
            mul_le_mul (norm_indicatorOp_le E _) (ContinuousLinearMap.opNorm_comp_le _ _)
              (norm_nonneg _) zero_le_one
        _ ≤ 1 * (B * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hT₀ (norm_indicatorOp_le ℂ _) (norm_nonneg _) hB) zero_le_one
        _ = B := by ring
    calc ‖(indicatorOp E (unitCube R m)).comp (T₀.comp (indicatorOp ℂ (unitCube R m')))‖ *
            (1 + (cubeMaxDist m m' : ℝ)) ^ M
        ≤ B * (4 : ℝ) ^ M :=
          mul_le_mul hnorm (pow_le_pow_left₀ (by positivity) h1 M) (by positivity) hB
      _ = (4 : ℝ) ^ M * B := mul_comm _ _
  · push Not at hnear
    obtain ⟨a, ha⟩ := exists_coord_cubeMaxDist m m'
    obtain ⟨T, hT_zero, hTM_norm, hchain⟩ := hcomm a
    have habs_eq : |((m a - m' a : ℤ) : ℝ)| = (cubeMaxDist m m' : ℝ) := by
      rw [ha, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hsep : (2 : ℝ) ≤ |((m a - m' a : ℤ) : ℝ)| := by
      rw [habs_eq]; exact_mod_cast (show 2 ≤ cubeMaxDist m m' by omega)
    have hiter := norm_le_of_iteratedCubeCommutator M R a m m' T₀ hsep
    rw [← hT_zero, iteratedCubeCommutator_eq_of_kernel_chain M R a m m' T hchain] at hiter
    have hTM_loc : ‖(indicatorOp E (unitCube R m)).comp ((T M).comp (indicatorOp ℂ (unitCube R m')))‖ ≤ B := by
      calc ‖(indicatorOp E (unitCube R m)).comp ((T M).comp (indicatorOp ℂ (unitCube R m')))‖
          ≤ ‖indicatorOp E (unitCube R m)‖ * (‖T M‖ * ‖indicatorOp ℂ (unitCube R m')‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ 1 * (B * 1) :=
            mul_le_mul (norm_indicatorOp_le E _)
              (mul_le_mul hTM_norm (norm_indicatorOp_le ℂ _) (norm_nonneg _) hB)
              (by positivity) zero_le_one
        _ = B := by ring
    have h1 : 1 + (cubeMaxDist m m' : ℝ) ≤ 2 * (cubeMaxDist m m' : ℝ) := by
      have : (2 : ℝ) ≤ (cubeMaxDist m m' : ℝ) := by exact_mod_cast (show 2 ≤ cubeMaxDist m m' by omega)
      linarith
    have hc_pos : 0 < (cubeMaxDist m m' : ℝ) := by
      have : (2 : ℝ) ≤ (cubeMaxDist m m' : ℝ) := by exact_mod_cast (show 2 ≤ cubeMaxDist m m' by omega)
      linarith
    rw [hT_zero, habs_eq] at hiter
    calc ‖(indicatorOp E (unitCube R m)).comp (T₀.comp (indicatorOp ℂ (unitCube R m')))‖ *
            (1 + (cubeMaxDist m m' : ℝ)) ^ M
        ≤ ((2 / (cubeMaxDist m m' : ℝ)) ^ M * B) * (2 * (cubeMaxDist m m' : ℝ)) ^ M :=
          mul_le_mul
            (hiter.trans (mul_le_mul_of_nonneg_left hTM_loc (by positivity)))
            (pow_le_pow_left₀ (by positivity) h1 M) (by positivity) (by positivity)
      _ = (4 : ℝ) ^ M * B := by
          rw [div_pow, mul_pow]
          have hne : (cubeMaxDist m m' : ℝ) ^ M ≠ 0 := pow_ne_zero M hc_pos.ne'
          have h4 : (2 : ℝ) ^ M * (2 : ℝ) ^ M = (4 : ℝ) ^ M := by
            rw [← mul_pow]; norm_num
          calc (2 : ℝ) ^ M / (cubeMaxDist m m' : ℝ) ^ M * B *
                ((2 : ℝ) ^ M * (cubeMaxDist m m' : ℝ) ^ M)
              = ((2 : ℝ) ^ M * (2 : ℝ) ^ M) * B *
                  ((cubeMaxDist m m' : ℝ) ^ M / (cubeMaxDist m m' : ℝ) ^ M) := by ring
            _ = (4 : ℝ) ^ M * B := by rw [h4, div_self hne, mul_one]

/-- **General operator off-diagonal decay theorem**: if `T₀ : ℓ²(ℤ^d; ℂ) →L[ℂ] ℓ²(ℤ^d; E)` (with `E`
a complex Hilbert space) admits coordinate commutator chains up to order `M = N + 2 d` bounded in
operator norm by `B`, then for all subsets `A, A' ⊆ ℤ^d`,
`‖1_A T₀ 1_{A'}‖ ≤ C_{d, N} B (1 + dist_R(A, A'))^{-N}`. -/
theorem operator_offDiag_decay_of_commutators {d : Dim} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {R : ℝ} (hR : 0 < R) (N : ℕ)
    (T₀ : LatticeL2 d →L[ℂ] VectorLatticeL2 d E)
    {B : ℝ} (hB : 0 ≤ B) (hT₀ : ‖T₀‖ ≤ B)
    (hcomm : ∀ a : Fin d.toNat, ∃ T : ℕ → LatticeL2 d →L[ℂ] VectorLatticeL2 d E,
      T 0 = T₀ ∧ ‖T (N + 2 * d.toNat)‖ ≤ B ∧
      ∀ k < N + 2 * d.toNat, ∀ x y : Lattice d,
        operatorKernel (T (k + 1)) x y =
          ((((x a - y a : ℤ) : ℝ) / R : ℝ) : ℂ) • operatorKernel (T k) x y)
    (A A' : Set (Lattice d)) :
    ‖(indicatorOp E A).comp (T₀.comp (indicatorOp ℂ A'))‖ ≤
      ((3 : ℝ) ^ d.toNat * (4 : ℝ) ^ (N + 2 * d.toNat) *
        (1 + Real.sqrt d.toReal) ^ N * B) *
        (1 + rescaledSetDist R A A') ^ (-(N : ℝ)) := by
  classical
  let M : ℕ := N + 2 * d.toNat
  let K : ℝ := ((3 : ℝ) ^ d.toNat * (4 : ℝ) ^ M * (1 + Real.sqrt d.toReal) ^ N * B) *
    (1 + rescaledSetDist R A A') ^ (-(N : ℝ))
  have hdist_nn : 0 ≤ rescaledSetDist R A A' := rescaledSetDist_nonneg hR A A'
  have h1dist : 0 < 1 + rescaledSetDist R A A' := by linarith
  have hK_nn : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg h1dist.le _)
  have hcube := unitCube_offDiag_bound_of_commutators M R T₀ hB hT₀ hcomm
  -- Step 1: Bound `‖(1_{A ∩ S} ∘ T₀ ∘ 1_{A' ∩ S'}) f‖ ≤ K * ‖f‖` for finite subsets `S, S'`.
  have hfinite : ∀ (S S' : Finset (Lattice d)) (f : LatticeL2 d),
      ‖(indicatorOp E (A ∩ (S : Set (Lattice d)))).comp
          (T₀.comp (indicatorOp ℂ (A' ∩ (S' : Set (Lattice d))))) f‖ ≤ K * ‖f‖ := by
    intro S S' f
    let SA : Finset (Lattice d) := S.filter (· ∈ A)
    let S'A : Finset (Lattice d) := S'.filter (· ∈ A')
    let M₁ : Finset (Lattice d) := SA.image (cubeIndex R)
    let M₂ : Finset (Lattice d) := S'A.image (cubeIndex R)
    have hSA_eq : A ∩ (S : Set (Lattice d)) = (SA : Set (Lattice d)) := by
      ext x; simp [SA, and_comm]
    have hS'A_eq : A' ∩ (S' : Set (Lattice d)) = (S'A : Set (Lattice d)) := by
      ext x; simp [S'A, and_comm]
    have hpart₁ : indicatorOp E (A ∩ (S : Set (Lattice d))) =
        ∑ m ∈ M₁, (indicatorOp E (A ∩ (S : Set (Lattice d)))).comp
          (indicatorOp E (unitCube R m)) := by
      ext g x
      rw [sum_apply, lp_finset_sum_apply]
      by_cases hx : x ∈ A ∩ (S : Set (Lattice d))
      · have hxSA : x ∈ SA := by rwa [hSA_eq] at hx
        have hm₀ : cubeIndex R x ∈ M₁ := Finset.mem_image_of_mem _ hxSA
        rw [Finset.sum_eq_single (cubeIndex R x)]
        · simp [indicatorOp_apply, hx, mem_unitCube_cubeIndex]
        · intro m _ hne
          have hnot : x ∉ unitCube R m := by
            rw [mem_unitCube_iff_cubeIndex]; exact Ne.symm hne
          simp [indicatorOp_apply, hnot]
        · intro habs; exact (habs hm₀).elim
      · simp [indicatorOp_apply, hx]
    have hpart₂ : indicatorOp ℂ (A' ∩ (S' : Set (Lattice d))) =
        ∑ m' ∈ M₂, (indicatorOp ℂ (unitCube R m')).comp
          (indicatorOp ℂ (A' ∩ (S' : Set (Lattice d)))) := by
      ext g x
      rw [sum_apply, lp_finset_sum_apply]
      by_cases hx : x ∈ A' ∩ (S' : Set (Lattice d))
      · have hxS'A : x ∈ S'A := by rwa [hS'A_eq] at hx
        have hm₀ : cubeIndex R x ∈ M₂ := Finset.mem_image_of_mem _ hxS'A
        rw [Finset.sum_eq_single (cubeIndex R x)]
        · simp [indicatorOp_apply, hx, mem_unitCube_cubeIndex]
        · intro m' _ hne
          have hnot : x ∉ unitCube R m' := by
            rw [mem_unitCube_iff_cubeIndex]; exact Ne.symm hne
          simp [indicatorOp_apply, hnot]
        · intro habs; exact (habs hm₀).elim
      · simp [indicatorOp_apply, hx]
    let g : VectorLatticeL2 d E :=
      (indicatorOp E (A ∩ (S : Set (Lattice d)))).comp
        (T₀.comp (indicatorOp ℂ (A' ∩ (S' : Set (Lattice d))))) f
    by_cases hg0 : ‖g‖ = 0
    · rw [hg0]; exact mul_nonneg hK_nn (norm_nonneg f)
    have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
    have hdecomp : g = ∑ m ∈ M₁, ∑ m' ∈ M₂,
        (indicatorOp E (A ∩ (S : Set (Lattice d)))).comp
          (((indicatorOp E (unitCube R m)).comp (T₀.comp (indicatorOp ℂ (unitCube R m')))).comp
            (indicatorOp ℂ (A' ∩ (S' : Set (Lattice d))))) f := by
      dsimp only [g]
      conv_lhs => rw [hpart₁, hpart₂]
      rw [clm_sum_comp, sum_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [clm_comp_sum, clm_comp_sum, sum_apply]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rfl
    have hg_sq : ‖g‖ ^ 2 = ‖⟪g, g⟫_ℂ‖ := by
      simp [inner_self_eq_norm_sq_to_K]
    have hpair_bound : ∀ m ∈ M₁, ∀ m' ∈ M₂,
        ‖(indicatorOp E (unitCube R m)).comp (T₀.comp (indicatorOp ℂ (unitCube R m')))‖ ≤
          ((4 : ℝ) ^ M * (1 + Real.sqrt d.toReal) ^ N * B *
            (1 + rescaledSetDist R A A') ^ (-(N : ℝ))) *
            ((1 : ℝ) / (1 + (cubeMaxDist m m' : ℝ)) ^ (2 * d.toNat)) := by
      intro m hm m' hm'
      obtain ⟨x, hxSA, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨y, hyS'A, rfl⟩ := Finset.mem_image.mp hm'
      have hxA : x ∈ A := (Finset.mem_filter.mp hxSA).2
      have hyA : y ∈ A' := (Finset.mem_filter.mp hyS'A).2
      have hdist_cmp := rescaledSetDist_le_cubeMaxDist hR hxA (mem_unitCube_cubeIndex R x)
        hyA (mem_unitCube_cubeIndex R y)
      have hpow_cmp : (1 + rescaledSetDist R A A') ^ N ≤
          (1 + Real.sqrt d.toReal) ^ N * (1 + (cubeMaxDist (cubeIndex R x) (cubeIndex R y) : ℝ)) ^ N := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ h1dist.le hdist_cmp N
      have hinv_cmp : (1 : ℝ) / (1 + (cubeMaxDist (cubeIndex R x) (cubeIndex R y) : ℝ)) ^ N ≤
          (1 + Real.sqrt d.toReal) ^ N * (1 + rescaledSetDist R A A') ^ (-(N : ℝ)) := by
        rw [Real.rpow_neg h1dist.le, Real.rpow_natCast, ← div_eq_mul_inv,
          div_le_div_iff₀ (by positivity) (pow_pos h1dist N), one_mul]
        exact hpow_cmp
      refine (hcube (cubeIndex R x) (cubeIndex R y)).trans ?_
      have hsplit : ((4 : ℝ) ^ M * B) /
            (1 + (cubeMaxDist (cubeIndex R x) (cubeIndex R y) : ℝ)) ^ M =
          ((4 : ℝ) ^ M * B) *
            ((1 : ℝ) / (1 + (cubeMaxDist (cubeIndex R x) (cubeIndex R y) : ℝ)) ^ N) *
            ((1 : ℝ) / (1 + (cubeMaxDist (cubeIndex R x) (cubeIndex R y) : ℝ)) ^ (2 * d.toNat)) := by
        have hM_pow : (1 + (cubeMaxDist (cubeIndex R x) (cubeIndex R y) : ℝ)) ^ M =
            (1 + (cubeMaxDist (cubeIndex R x) (cubeIndex R y) : ℝ)) ^ N *
              (1 + (cubeMaxDist (cubeIndex R x) (cubeIndex R y) : ℝ)) ^ (2 * d.toNat) :=
          pow_add _ N (2 * d.toNat)
        rw [hM_pow]
        ring
      rw [hsplit]
      have h1 := mul_le_mul_of_nonneg_left hinv_cmp (by positivity : 0 ≤ (4 : ℝ) ^ M * B)
      have h2 := mul_le_mul_of_nonneg_right h1
        (by positivity : 0 ≤ (1 : ℝ) / (1 + (cubeMaxDist (cubeIndex R x) (cubeIndex R y) : ℝ)) ^ (2 * d.toNat))
      refine h2.trans (le_of_eq ?_)
      ring
    have dinner : ∀ (m : Lattice d) (v : VectorLatticeL2 d E),
        ⟪g, indicatorOp E (A ∩ (S : Set (Lattice d))) (indicatorOp E (unitCube R m) v)⟫_ℂ =
          ⟪indicatorOp E (unitCube R m) g,
            indicatorOp E (A ∩ (S : Set (Lattice d))) (indicatorOp E (unitCube R m) v)⟫_ℂ := by
      intro m v
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun x => ?_
      simp only [indicatorOp_apply]
      by_cases hxQ : x ∈ unitCube R m <;> by_cases hxA : x ∈ A ∩ (S : Set (Lattice d)) <;>
        simp [hxQ, hxA]
    let u : Lattice d → ℝ := fun m => ‖indicatorOp E (unitCube R m) g‖
    let v : Lattice d → ℝ := fun m' =>
      ‖indicatorOp ℂ (unitCube R m') (indicatorOp ℂ (A' ∩ (S' : Set (Lattice d))) f)‖
    have hu_sq : ∑ m ∈ M₁, u m ^ 2 ≤ ‖g‖ ^ 2 := by
      have htwo : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by simp
      have hEach : ∀ m : Lattice d, u m ^ 2 = ∑ x ∈ SA, if x ∈ unitCube R m then ‖g x‖ ^ 2 else 0 := by
        intro m
        dsimp only [u]
        have hsum := lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal)
          (indicatorOp E (unitCube R m) g)
        have hsupp : ∀ x ∉ SA, ‖(indicatorOp E (unitCube R m) g) x‖ ^ (2 : ℝ≥0∞).toReal = 0 := by
          intro x hxSA
          have hxAS : x ∉ A ∩ (S : Set (Lattice d)) := by rwa [hSA_eq]
          have hgx : g x = 0 := by
            dsimp only [g]
            simp [indicatorOp_apply, hxAS]
          rw [htwo, Real.rpow_natCast]
          simp [indicatorOp_apply, hgx]
        have heq_sum := hsum.tsum_eq.symm.trans (tsum_eq_sum hsupp)
        rw [htwo, Real.rpow_natCast] at heq_sum
        rw [heq_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Real.rpow_natCast, indicatorOp_apply]
        split_ifs <;> simp
      simp_rw [hEach]
      rw [Finset.sum_comm]
      calc ∑ x ∈ SA, ∑ m ∈ M₁, (if x ∈ unitCube R m then ‖g x‖ ^ 2 else 0)
          ≤ ∑ x ∈ SA, ‖g x‖ ^ 2 := by
            refine Finset.sum_le_sum fun x hxSA => ?_
            have hm₀ : cubeIndex R x ∈ M₁ := Finset.mem_image_of_mem _ hxSA
            rw [Finset.sum_eq_single (cubeIndex R x)]
            · simp [mem_unitCube_cubeIndex]
            · intro m _ hne
              have hnot : x ∉ unitCube R m := by
                rw [mem_unitCube_iff_cubeIndex]; exact Ne.symm hne
              simp [hnot]
            · intro habs; exact (habs hm₀).elim
        _ ≤ ‖g‖ ^ 2 := by
            have hsum := lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal) g
            simpa [htwo] using sum_le_hasSum SA (fun _ _ => by positivity) hsum
    have hv_sq : ∑ m' ∈ M₂, v m' ^ 2 ≤ ‖f‖ ^ 2 := by
      have htwo : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by simp
      let f' := indicatorOp ℂ (A' ∩ (S' : Set (Lattice d))) f
      have hEach : ∀ m' : Lattice d, v m' ^ 2 = ∑ y ∈ S'A, if y ∈ unitCube R m' then ‖f' y‖ ^ 2 else 0 := by
        intro m'
        change ‖indicatorOp ℂ (unitCube R m') f'‖ ^ 2 = _
        have hsum := lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal)
          (indicatorOp ℂ (unitCube R m') f')
        have hsupp : ∀ y ∉ S'A, ‖(indicatorOp ℂ (unitCube R m') f') y‖ ^ (2 : ℝ≥0∞).toReal = 0 := by
          intro y hyS'A
          have hyAS : y ∉ A' ∩ (S' : Set (Lattice d)) := by rwa [hS'A_eq]
          have hfy : f' y = 0 := by
            dsimp only [f']
            simp [indicatorOp_apply, hyAS]
          rw [htwo, Real.rpow_natCast]
          simp [indicatorOp_apply, hfy]
        have heq_sum := hsum.tsum_eq.symm.trans (tsum_eq_sum hsupp)
        rw [htwo, Real.rpow_natCast] at heq_sum
        rw [heq_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Real.rpow_natCast, indicatorOp_apply]
        by_cases hy : y ∈ unitCube R m' <;> simp [hy]
      simp_rw [hEach]
      rw [Finset.sum_comm]
      calc ∑ y ∈ S'A, ∑ m' ∈ M₂, (if y ∈ unitCube R m' then ‖f' y‖ ^ 2 else 0)
          ≤ ∑ y ∈ S'A, ‖f y‖ ^ 2 := by
            refine Finset.sum_le_sum fun y hyS'A => ?_
            have hm₀ : cubeIndex R y ∈ M₂ := Finset.mem_image_of_mem _ hyS'A
            rw [Finset.sum_eq_single (cubeIndex R y)]
            · have hyAS : y ∈ A' ∩ (S' : Set (Lattice d)) := by
                rw [hS'A_eq]; exact hyS'A
              have hf'y : f' y = f y := by
                dsimp only [f']
                simp [indicatorOp_apply, hyAS]
              simp [mem_unitCube_cubeIndex, hf'y]
            · intro m' _ hne
              have hnot : y ∉ unitCube R m' := by
                rw [mem_unitCube_iff_cubeIndex]; exact Ne.symm hne
              simp [hnot]
            · intro habs; exact (habs hm₀).elim
        _ ≤ ‖f‖ ^ 2 := by
            have hsum := lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal) f
            simpa [htwo] using sum_le_hasSum S'A (fun _ _ => by positivity) hsum
    let C₀ : ℝ := (4 : ℝ) ^ M * (1 + Real.sqrt d.toReal) ^ N * B *
      (1 + rescaledSetDist R A A') ^ (-(N : ℝ))
    have hC₀_nn : 0 ≤ C₀ := mul_nonneg (by positivity) (Real.rpow_nonneg h1dist.le _)
    have hinner_est : ‖g‖ ^ 2 ≤ K * ‖g‖ * ‖f‖ := by
      rw [hg_sq]
      nth_rw 2 [hdecomp]
      rw [inner_sum]
      simp_rw [inner_sum]
      calc ‖∑ m ∈ M₁, ∑ m' ∈ M₂,
              ⟪g, (indicatorOp E (A ∩ (S : Set (Lattice d)))).comp
                (((indicatorOp E (unitCube R m)).comp (T₀.comp (indicatorOp ℂ (unitCube R m')))).comp
                  (indicatorOp ℂ (A' ∩ (S' : Set (Lattice d))))) f⟫_ℂ‖
          ≤ ∑ m ∈ M₁, ∑ m' ∈ M₂,
              ‖⟪g, (indicatorOp E (A ∩ (S : Set (Lattice d)))).comp
                (((indicatorOp E (unitCube R m)).comp (T₀.comp (indicatorOp ℂ (unitCube R m')))).comp
                  (indicatorOp ℂ (A' ∩ (S' : Set (Lattice d))))) f⟫_ℂ‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => norm_sum_le _ _)
        _ ≤ ∑ m ∈ M₁, ∑ m' ∈ M₂,
              u m * ‖(indicatorOp E (unitCube R m)).comp
                (T₀.comp (indicatorOp ℂ (unitCube R m')))‖ * v m' := by
            refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun m' _ => ?_
            let Tm' := (indicatorOp E (unitCube R m)).comp (T₀.comp (indicatorOp ℂ (unitCube R m')))
            let f' := indicatorOp ℂ (A' ∩ (S' : Set (Lattice d))) f
            have hidem : Tm' f' = indicatorOp E (unitCube R m) (Tm' (indicatorOp ℂ (unitCube R m') f')) := by
              dsimp only [Tm']
              simp only [← ContinuousLinearMap.comp_apply]
              congr 1
              calc (indicatorOp E (unitCube R m)).comp (T₀.comp (indicatorOp ℂ (unitCube R m')))
                  = ((indicatorOp E (unitCube R m)).comp (indicatorOp E (unitCube R m))).comp
                      (T₀.comp ((indicatorOp ℂ (unitCube R m')).comp (indicatorOp ℂ (unitCube R m')))) := by
                    simp only [indicatorOp_comp_indicatorOp, Set.inter_self]
                _ = _ := by simp only [ContinuousLinearMap.comp_assoc]
            change ‖⟪g, indicatorOp E (A ∩ (S : Set (Lattice d))) (Tm' f')⟫_ℂ‖ ≤ _
            rw [hidem, dinner m (Tm' (indicatorOp ℂ (unitCube R m') f'))]
            calc ‖⟪indicatorOp E (unitCube R m) g,
                    indicatorOp E (A ∩ (S : Set (Lattice d)))
                      (indicatorOp E (unitCube R m) (Tm' (indicatorOp ℂ (unitCube R m') f')))⟫_ℂ‖
                ≤ u m * ‖indicatorOp E (A ∩ (S : Set (Lattice d)))
                    (indicatorOp E (unitCube R m) (Tm' (indicatorOp ℂ (unitCube R m') f')))‖ :=
                  norm_inner_le_norm _ _
              _ ≤ u m * (1 * (1 * (‖Tm'‖ * v m'))) := by
                  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                  refine (ContinuousLinearMap.le_opNorm _ _).trans
                    (mul_le_mul (norm_indicatorOp_le E _) ?_ (norm_nonneg _) zero_le_one)
                  refine (ContinuousLinearMap.le_opNorm _ _).trans
                    (mul_le_mul (norm_indicatorOp_le E _)
                      (ContinuousLinearMap.le_opNorm Tm' _) (norm_nonneg _) zero_le_one)
              _ = u m * ‖Tm'‖ * v m' := by ring
        _ ≤ ∑ m ∈ M₁, ∑ m' ∈ M₂,
              C₀ * (((1 : ℝ) / (1 + (cubeMaxDist m m' : ℝ)) ^ (2 * d.toNat)) * u m * v m') := by
            refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun m' hm' => ?_
            have hb := hpair_bound m hm m' hm'
            have h1 := mul_le_mul_of_nonneg_left hb (show 0 ≤ u m from norm_nonneg _)
            have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ v m' from norm_nonneg _)
            refine h2.trans (le_of_eq ?_)
            dsimp only [C₀]; ring
        _ = C₀ * ∑ m ∈ M₁, ∑ m' ∈ M₂,
              ((1 : ℝ) / (1 + (cubeMaxDist m m' : ℝ)) ^ (2 * d.toNat)) * u m * v m' := by
            simp_rw [← Finset.mul_sum]
        _ ≤ C₀ * ((3 : ℝ) ^ d.toNat * Real.sqrt (∑ m ∈ M₁, u m ^ 2) *
              Real.sqrt (∑ m' ∈ M₂, v m' ^ 2)) :=
            mul_le_mul_of_nonneg_left (finset_schur_bound M₁ M₂ u v) hC₀_nn
        _ ≤ C₀ * ((3 : ℝ) ^ d.toNat * ‖g‖ * ‖f‖) := by
            refine mul_le_mul_of_nonneg_left ?_ hC₀_nn
            have hgu : Real.sqrt (∑ m ∈ M₁, u m ^ 2) ≤ ‖g‖ :=
              (Real.sqrt_le_sqrt hu_sq).trans (Real.sqrt_sq (norm_nonneg g)).le
            have hfv : Real.sqrt (∑ m' ∈ M₂, v m' ^ 2) ≤ ‖f‖ :=
              (Real.sqrt_le_sqrt hv_sq).trans (Real.sqrt_sq (norm_nonneg f)).le
            exact mul_le_mul (mul_le_mul_of_nonneg_left hgu (by positivity)) hfv
              (Real.sqrt_nonneg _) (by positivity)
        _ = K * ‖g‖ * ‖f‖ := by dsimp only [K, C₀]; ring
    nlinarith [sq_nonneg ‖g‖, mul_pos hg_pos (show (0 : ℝ) < 1 by norm_num),
      show ‖g‖ * ‖g‖ ≤ ‖g‖ * (K * ‖f‖) by linarith]
  -- Step 2: Pass `S' → univ` and `S → univ`.
  refine ContinuousLinearMap.opNorm_le_bound _ hK_nn fun f => ?_
  refine lp.norm_le_of_forall_sum_le (by simp) (mul_nonneg hK_nn (norm_nonneg f)) fun S => ?_
  have htwo : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by simp
  rw [htwo, Real.rpow_natCast]
  simp_rw [Real.rpow_natCast]
  let L_S := (indicatorOp E (A ∩ (S : Set (Lattice d)))).comp T₀
  have hsum_single : HasSum (fun y : Lattice d => lp.single 2 y ((indicatorOp ℂ A' f) y))
      (indicatorOp ℂ A' f) :=
    lp.hasSum_single (by simp) (indicatorOp ℂ A' f)
  have htend : Filter.Tendsto
      (fun S' : Finset (Lattice d) =>
        ‖L_S (∑ y ∈ S', lp.single 2 y ((indicatorOp ℂ A' f) y))‖)
      Filter.atTop (nhds ‖L_S (indicatorOp ℂ A' f)‖) :=
    (L_S.continuous.tendsto _).comp hsum_single |>.norm
  have hfin_eq : ∀ S' : Finset (Lattice d),
      ∑ y ∈ S', lp.single 2 y ((indicatorOp ℂ A' f) y) =
        indicatorOp ℂ (A' ∩ (S' : Set (Lattice d))) f := by
    intro S'
    ext z
    rw [lp_finset_sum_apply, indicatorOp_apply]
    by_cases hzS' : z ∈ S'
    · rw [Finset.sum_eq_single z]
      · simp [indicatorOp_apply, hzS']
      · intro y _ hyz
        change (lp.single 2 y ((indicatorOp ℂ A' f) y) : Lattice d → ℂ) z = 0
        rw [lp.coeFn_single, Pi.single_eq_of_ne (Ne.symm hyz)]
      · intro habs; exact (habs hzS').elim
    · simp only [Set.mem_inter_iff, Finset.mem_coe, hzS', and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun y hy => ?_
      have hzy : z ≠ y := fun h => hzS' (h ▸ hy)
      change (lp.single 2 y ((indicatorOp ℂ A' f) y) : Lattice d → ℂ) z = 0
      rw [lp.coeFn_single, Pi.single_eq_of_ne hzy]
  have hlim_le : ‖L_S (indicatorOp ℂ A' f)‖ ≤ K * ‖f‖ := by
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun S' => ?_)
    rw [hfin_eq S']
    exact hfinite S S' f
  have hsum_le : ∑ x ∈ S, ‖((indicatorOp E A).comp (T₀.comp (indicatorOp ℂ A')) f) x‖ ^ 2 ≤
      ‖L_S (indicatorOp ℂ A' f)‖ ^ 2 := by
    have heq_S : ∑ x ∈ S, ‖((indicatorOp E A).comp (T₀.comp (indicatorOp ℂ A')) f) x‖ ^ 2 =
        ∑ x ∈ S, ‖(L_S (indicatorOp ℂ A' f)) x‖ ^ 2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      dsimp only [L_S]
      simp [ContinuousLinearMap.comp_apply, indicatorOp_apply, hx]
    rw [heq_S]
    have hsum := lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal) (L_S (indicatorOp ℂ A' f))
    simpa [htwo] using sum_le_hasSum S (fun _ _ => by positivity) hsum
  exact hsum_le.trans (pow_le_pow_left₀ (norm_nonneg _) hlim_le 2)

private lemma rescaledTorusDeriv_succ_eq_one {ι : Type*} [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℝ) (M k : ℕ) (hk : k < M) (a : ι) (f : UnitAddTorus ι → E)
    (hsmooth : ∀ t, ContDiff ℝ (M : ℕ) (torusSlice f a t)) :
    rescaledTorusDeriv R (k + 1) a f =
      rescaledTorusDeriv R 1 a (rescaledTorusDeriv R k a f) := by
  funext t
  let u₀ : ℝ := (AddCircle.equivIoc (1 : ℝ) 0 (t a)).1
  have hu₀ : (u₀ : UnitAddCircle) = t a :=
    AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (0 : ℝ))
  have ht_upd : Function.update t a (u₀ : UnitAddCircle) = t := by
    rw [hu₀, Function.update_eq_self]
  conv_lhs => rw [← ht_upd]
  conv_rhs => rw [← ht_upd]
  rw [rescaledTorusDeriv, rescaledTorusDeriv, torusPartial_update_coe, torusPartial_update_coe]
  have hslice_eq : torusSlice (rescaledTorusDeriv R k a f) a t =
      fun u => (Complex.I / (2 * (Real.pi : ℂ) * (R : ℂ))) ^ k •
        iteratedDeriv k (torusSlice f a t) u := by
    funext u
    simp [torusSlice, rescaledTorusDeriv, torusPartial_update_coe]
  rw [hslice_eq, pow_one, iteratedDeriv_one]
  have hdiff_k : ContDiff ℝ (1 : ℕ) (iteratedDeriv k (torusSlice f a t)) := by
    rw [iteratedDeriv_eq_iterate]
    exact ContDiff.iterate_deriv' 1 k
      ((hsmooth t).of_le (by exact_mod_cast (show 1 + k ≤ M by omega)))
  have hderiv_smul : deriv (fun u => (Complex.I / (2 * (Real.pi : ℂ) * (R : ℂ))) ^ k •
      iteratedDeriv k (torusSlice f a t) u) u₀ =
      (Complex.I / (2 * (Real.pi : ℂ) * (R : ℂ))) ^ k •
        deriv (iteratedDeriv k (torusSlice f a t)) u₀ :=
    ((hdiff_k.differentiable (by norm_num) u₀).hasDerivAt.const_smul
      ((Complex.I / (2 * (Real.pi : ℂ) * (R : ℂ))) ^ k)).deriv
  rw [hderiv_smul, ← iteratedDeriv_succ, smul_smul, ← pow_succ']

/-- **Reusable scalar Fourier multiplier off-diagonal tail theorem**: if a periodic symbol
`m : TorMom d → ℂ` has bounded rescaled directional derivatives up to order `N + 2 d`, then
`‖1_A T_m 1_{A'}‖ ≤ C_{d, N} B (1 + dist_R(A, A'))^{-N}`. -/
theorem scalarFourierMultiplier_offDiag_decay {d : Dim}
    {R : ℝ} (hR : 0 < R) (N : ℕ)
    (m : HubbardTexture.TorMom d.toNat → ℂ)
    {B : ℝ} (hB : 0 ≤ B)
    (hmeas : ∀ a : Fin d.toNat, ∀ k ≤ N + 2 * d.toNat,
      AEStronglyMeasurable (rescaledTorusDeriv R k a m)
        (volume : Measure (HubbardTexture.TorMom d.toNat)))
    (hsmooth : ∀ a : Fin d.toNat, ∀ t, ContDiff ℝ (N + 2 * d.toNat : ℕ) (torusSlice m a t))
    (hbdd : ∀ a : Fin d.toNat, ∀ k ≤ N + 2 * d.toNat, ∀ t,
      ‖rescaledTorusDeriv R k a m t‖ ≤ B)
    (A A' : Set (Lattice d)) :
    ‖(indicatorOp ℂ A).comp ((scalarFourierMultiplier d m).comp (indicatorOp ℂ A'))‖ ≤
      ((3 : ℝ) ^ d.toNat * (4 : ℝ) ^ (N + 2 * d.toNat) *
        (1 + Real.sqrt d.toReal) ^ N * B) *
        (1 + rescaledSetDist R A A') ^ (-(N : ℝ)) := by
  let M : ℕ := N + 2 * d.toNat
  have ha0 : Fin d.toNat := ⟨0, by cases d <;> decide⟩
  have hm0_bdd : ∀ t, ‖m t‖ ≤ B := by
    intro t
    have h := hbdd ha0 0 (Nat.zero_le M) t
    rwa [rescaledTorusDeriv_zero] at h
  have hT₀ : ‖scalarFourierMultiplier d m‖ ≤ B :=
    norm_scalarFourierMultiplier_le d m hB hm0_bdd
  refine operator_offDiag_decay_of_commutators hR N (scalarFourierMultiplier d m) hB hT₀
    (fun a => ?_) A A'
  refine ⟨fun k => scalarFourierMultiplier d (rescaledTorusDeriv R k a m),
    by simp [rescaledTorusDeriv_zero],
    norm_scalarFourierMultiplier_le d _ hB (hbdd a M le_rfl), ?_⟩
  intro k hk x y
  have hk_le : k ≤ M := Nat.le_of_lt hk
  have hk1_le : k + 1 ≤ M := hk
  have hprob := unitAddTorus_isProbabilityMeasure (Fin d.toNat)
  have hmem_k : MemLp (rescaledTorusDeriv R k a m) ∞ (TorusHaar d) :=
    memLp_top_torus_of_bound (hmeas a k hk_le) (hbdd a k hk_le)
  have hmem_k1 : MemLp (rescaledTorusDeriv R (k + 1) a m) ∞ (TorusHaar d) :=
    memLp_top_torus_of_bound (hmeas a (k + 1) hk1_le) (hbdd a (k + 1) hk1_le)
  rw [operatorKernel_scalarFourierMultiplier d hmem_k1 x y,
    operatorKernel_scalarFourierMultiplier d hmem_k x y]
  have hiter_eq := rescaledTorusDeriv_succ_eq_one R M k hk a m (hsmooth a)
  have hfk_int : Integrable (rescaledTorusDeriv R k a m) :=
    Integrable.of_bound (hmeas a k hk_le) B (Filter.Eventually.of_forall (hbdd a k hk_le))
  let c₁ : ℂ := Complex.I / (2 * (Real.pi : ℂ) * (R : ℂ))
  have hc_ne : c₁ ≠ 0 :=
    div_ne_zero Complex.I_ne_zero
      (by exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hR.ne')
  have hpart1_eq : torusPartial 1 a (rescaledTorusDeriv R k a m) =
      c₁⁻¹ • rescaledTorusDeriv R (k + 1) a m := by
    funext t
    rw [hiter_eq]
    change torusPartial 1 a (rescaledTorusDeriv R k a m) t =
      c₁⁻¹ • (c₁ ^ 1 • torusPartial 1 a (rescaledTorusDeriv R k a m) t)
    rw [pow_one, inv_smul_smul₀ hc_ne]
  have hpart1_int : Integrable (torusPartial 1 a (rescaledTorusDeriv R k a m)) := by
    rw [hpart1_eq]
    exact (Integrable.of_bound (hmeas a (k + 1) hk1_le) B
      (Filter.Eventually.of_forall (hbdd a (k + 1) hk1_le))).smul _
  have hslice_k_smooth : ∀ t, ContDiff ℝ (1 : ℕ) (torusSlice (rescaledTorusDeriv R k a m) a t) := by
    intro t
    have hslice_eq : torusSlice (rescaledTorusDeriv R k a m) a t =
        fun u => c₁ ^ k • iteratedDeriv k (torusSlice m a t) u := by
      funext u
      simp [c₁, torusSlice, rescaledTorusDeriv, torusPartial_update_coe]
    rw [hslice_eq]
    have hdiff_k : ContDiff ℝ (1 : ℕ) (iteratedDeriv k (torusSlice m a t)) := by
      rw [iteratedDeriv_eq_iterate]
      exact ContDiff.iterate_deriv' 1 k
        ((hsmooth a t).of_le (by exact_mod_cast (show 1 + k ≤ M by omega)))
    exact (contDiff_const (c := c₁ ^ k)).smul hdiff_k
  have hdisp := rescaled_disp_mFourierCoeff hR.ne' 1 a (rescaledTorusDeriv R k a m) x y
    hfk_int hpart1_int hslice_k_smooth
  rw [pow_one, ← hiter_eq] at hdisp
  exact hdisp.symm

/-- **Reusable vector Fourier multiplier off-diagonal tail theorem**: if a periodic symbol
`M : TorMom d → EuclideanSpace ℂ κ` has bounded rescaled directional derivatives up to order
`N + 2 d` (with bound `B` independent of `κ`), then
`‖1_A T_M 1_{A'}‖ ≤ C_{d, N} B (1 + dist_R(A, A'))^{-N}` with constant independent of `κ`. -/
theorem vecFourierMultiplier_offDiag_decay {d : Dim} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {R : ℝ} (hR : 0 < R) (N : ℕ)
    (M : HubbardTexture.TorMom d.toNat → EuclideanSpace ℂ κ)
    {B : ℝ} (hB : 0 ≤ B)
    (hmeas : ∀ a : Fin d.toNat, ∀ k ≤ N + 2 * d.toNat, ∀ j : κ,
      AEStronglyMeasurable (fun t => rescaledTorusDeriv R k a M t j)
        (volume : Measure (HubbardTexture.TorMom d.toNat)))
    (hsmooth : ∀ a : Fin d.toNat, ∀ t, ContDiff ℝ (N + 2 * d.toNat : ℕ) (torusSlice M a t))
    (hbdd : ∀ a : Fin d.toNat, ∀ k ≤ N + 2 * d.toNat, ∀ t,
      ‖rescaledTorusDeriv R k a M t‖ ≤ B)
    (A A' : Set (Lattice d)) :
    ‖(indicatorOp (EuclideanSpace ℂ κ) A).comp
        ((vecFourierMultiplier d M).comp (indicatorOp ℂ A'))‖ ≤
      ((3 : ℝ) ^ d.toNat * (4 : ℝ) ^ (N + 2 * d.toNat) *
        (1 + Real.sqrt d.toReal) ^ N * B) *
        (1 + rescaledSetDist R A A') ^ (-(N : ℝ)) := by
  let Kmax : ℕ := N + 2 * d.toNat
  have ha0 : Fin d.toNat := ⟨0, by cases d <;> decide⟩
  have hM0_bdd : ∀ t, ‖M t‖ ≤ B := by
    intro t
    have h := hbdd ha0 0 (Nat.zero_le Kmax) t
    rwa [rescaledTorusDeriv_zero] at h
  have hM0_meas : ∀ j : κ,
      AEStronglyMeasurable (fun t => M t j) (volume : Measure (HubbardTexture.TorMom d.toNat)) := by
    intro j
    have h := hmeas ha0 0 (Nat.zero_le Kmax) j
    rwa [rescaledTorusDeriv_zero] at h
  have hT₀ : ‖vecFourierMultiplier d M‖ ≤ B :=
    norm_vecFourierMultiplier_le d M hB hM0_meas hM0_bdd
  refine operator_offDiag_decay_of_commutators hR N (vecFourierMultiplier d M) hB hT₀
    (fun a => ?_) A A'
  refine ⟨fun k => vecFourierMultiplier d (rescaledTorusDeriv R k a M),
    by simp [rescaledTorusDeriv_zero],
    norm_vecFourierMultiplier_le d _ hB (hmeas a Kmax le_rfl) (hbdd a Kmax le_rfl), ?_⟩
  intro k hk x y
  have hk_le : k ≤ Kmax := Nat.le_of_lt hk
  have hk1_le : k + 1 ≤ Kmax := hk
  have hprob := unitAddTorus_isProbabilityMeasure (Fin d.toNat)
  have hmem_k : ∀ j : κ, MemLp (fun t => rescaledTorusDeriv R k a M t j) ∞ (TorusHaar d) := fun j =>
    memLp_top_torus_of_bound (hmeas a k hk_le j) fun t =>
      (PiLp.norm_apply_le _ j).trans (hbdd a k hk_le t)
  have hmem_k1 : ∀ j : κ, MemLp (fun t => rescaledTorusDeriv R (k + 1) a M t j) ∞ (TorusHaar d) := fun j =>
    memLp_top_torus_of_bound (hmeas a (k + 1) hk1_le j) fun t =>
      (PiLp.norm_apply_le _ j).trans (hbdd a (k + 1) hk1_le t)
  rw [operatorKernel_vecFourierMultiplier d hmem_k1 x y,
    operatorKernel_vecFourierMultiplier d hmem_k x y]
  have hiter_eq := rescaledTorusDeriv_succ_eq_one R Kmax k hk a M (hsmooth a)
  have hmeas_vec : ∀ m ≤ Kmax,
      AEStronglyMeasurable (rescaledTorusDeriv R m a M)
        (volume : Measure (HubbardTexture.TorMom d.toNat)) := by
    intro m hm
    have heq : rescaledTorusDeriv R m a M =
        ∑ j : κ, fun t => (rescaledTorusDeriv R m a M t j) •
          (EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ κ) := by
      funext t; ext l
      rw [Finset.sum_apply]
      have hproj : (∑ j : κ, (rescaledTorusDeriv R m a M t j) •
          (EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ κ)) l =
          ∑ j : κ, ((rescaledTorusDeriv R m a M t j) •
            (EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ κ)) l :=
        map_sum (EuclideanSpace.proj l : EuclideanSpace ℂ κ →L[ℂ] ℂ) _ Finset.univ
      rw [hproj, Finset.sum_eq_single l]
      · simp [EuclideanSpace.single]
      · intro j _ hjl
        have hlj : l ≠ j := Ne.symm hjl
        simp [EuclideanSpace.single, hlj]
      · intro habs; exact (habs (Finset.mem_univ l)).elim
    rw [heq]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun j _ =>
      (hmeas a m hm j).smul_const ((EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ κ))
  have hfk_int : Integrable (rescaledTorusDeriv R k a M) :=
    Integrable.of_bound (hmeas_vec k hk_le) B (Filter.Eventually.of_forall (hbdd a k hk_le))
  let c₁ : ℂ := Complex.I / (2 * (Real.pi : ℂ) * (R : ℂ))
  have hc_ne : c₁ ≠ 0 :=
    div_ne_zero Complex.I_ne_zero
      (by exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hR.ne')
  have hpart1_eq : torusPartial 1 a (rescaledTorusDeriv R k a M) =
      c₁⁻¹ • rescaledTorusDeriv R (k + 1) a M := by
    funext t
    rw [hiter_eq]
    change torusPartial 1 a (rescaledTorusDeriv R k a M) t =
      c₁⁻¹ • (c₁ ^ 1 • torusPartial 1 a (rescaledTorusDeriv R k a M) t)
    rw [pow_one, inv_smul_smul₀ hc_ne]
  have hpart1_int : Integrable (torusPartial 1 a (rescaledTorusDeriv R k a M)) := by
    rw [hpart1_eq]
    exact (Integrable.of_bound (hmeas_vec (k + 1) hk1_le) B
      (Filter.Eventually.of_forall (hbdd a (k + 1) hk1_le))).smul _
  have hslice_k_smooth : ∀ t, ContDiff ℝ (1 : ℕ) (torusSlice (rescaledTorusDeriv R k a M) a t) := by
    intro t
    have hslice_eq : torusSlice (rescaledTorusDeriv R k a M) a t =
        fun u => c₁ ^ k • iteratedDeriv k (torusSlice M a t) u := by
      funext u
      simp [c₁, torusSlice, rescaledTorusDeriv, torusPartial_update_coe]
    rw [hslice_eq]
    have hdiff_k : ContDiff ℝ (1 : ℕ) (iteratedDeriv k (torusSlice M a t)) := by
      rw [iteratedDeriv_eq_iterate]
      exact ContDiff.iterate_deriv' 1 k
        ((hsmooth a t).of_le (by exact_mod_cast (show 1 + k ≤ Kmax by omega)))
    exact (contDiff_const (c := c₁ ^ k)).smul hdiff_k
  have hdisp := rescaled_disp_mFourierCoeff hR.ne' 1 a (rescaledTorusDeriv R k a M) x y
    hfk_int hpart1_int hslice_k_smooth
  rw [pow_one, ← hiter_eq] at hdisp
  exact hdisp.symm

end SchurOffDiagonalDecay

end WeakExchange.Tails
