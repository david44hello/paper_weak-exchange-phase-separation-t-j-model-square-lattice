-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.LabelTrace
public import WeakExchange.LocalReading
public import HubbardCoexistence.Phys.PhaseMeasure.Abstract
public import HubbardCoexistence.Phys.PhaseMeasure.Cells
public import HubbardDoping.Body.Labels
public import HubbardDoping.Body.Pauli
import Mathlib

/-!
# Pauli density-matrix inequality and conditioning of spin and exchange measurements

This module formalizes Sections 8.2--8.3 and 12.1--12.2 for projected `t-J` wavefunctions
and ensembles:

1. Construction of one-particle hole density matrices `Γ` from antisymmetric multi-hole
   amplitudes, proving the exact Pauli Loewner inequality `0 ≤ Γ ≤ spinProjection E χ`
   via `HubbardDoping.Body.pauli_bound`, packaging normalized `Pair d L` instances, and
   identifying `localTrace Y` with the conditional expectation of the hole count in `Y`.
2. Factorization and polarization of the `HubbardDoping.Spin.cellVec` coherent-state
   spin resolution across `E` and `I = Λ \ E`, proving marginal probability conservation
   and exact conditioning of the `E`-localized one-particle density matrix over `ω_I`.
3. Factorization of commuting phase measurements and conditioning for any pair of
   local readings on complementary regions. Forgetting the interior readings preserves both
   the `E`-localized weight and every `(x, y) ∈ E × E` matrix element of the `E`-localized
   one-particle density matrix.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface
open HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement
open HubbardCoexistence.Phys.PhaseMeasure
open HubbardDoping
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

instance instIsFiniteMeasureLabelMeasure (V : Type*) [Fintype V] [DecidableEq V] :
    IsFiniteMeasure (Spin.labelMeasure V) := by
  unfold Spin.labelMeasure
  infer_instance

instance instIsFiniteMeasureAllMeasure (V ι : Type) [Fintype V] [DecidableEq V] [Fintype ι] :
    IsFiniteMeasure (Body.allMeasure V ι) := by
  unfold Body.allMeasure
  infer_instance

/-! ## Section 1: Pauli Loewner bound `0 ≤ Γ ≤ P` and `Pair` construction -/

section PauliPair

private lemma ofReal_complex_nonneg {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; exact hr, Complex.ofReal_im r⟩

private lemma posSemidef_real_smul {n : Type*} [Fintype n] [DecidableEq n]
    {r : ℝ} (hr : 0 ≤ r) {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ((r : ℂ) • A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, fun v => ?_⟩
  · change ((r : ℂ) • A)ᴴ = (r : ℂ) • A
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, hA.1.eq]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hv := Complex.nonneg_iff.mp (hA.2 v)
    refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · simp [Complex.mul_re, ← hv.2]
      exact mul_nonneg hr hv.1
    · simp [Complex.mul_im, ← hv.2]

/-- Conjugated spinor `χ̄_D` associated to a direction label `z : Spin.Dir`, matching the
convention of `WeakExchange.OneBody` and Section 12.1. -/
def conjDirVec (z : Spin.Dir) : Spinor :=
  star (Spin.dirVec z)

lemma conjDirVec_unit (z : Spin.Dir) : ∑ i : Fin 2, ‖conjDirVec z i‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (Spin.dirVec_unit z)
  simp only [Spin.ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.add_re, Complex.ofReal_re,
    Complex.one_re] at h
  simpa only [conjDirVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
    Complex.norm_conj] using h

/-- Total squared norm `∑_r ∑_X ‖F r X‖²` of an auxiliary-indexed multi-hole amplitude `F`. -/
def holeWeight {V α : Type*} [Fintype V] [Fintype α] (F : α → Finset V → ℂ) : ℝ :=
  ∑ r : α, ∑ X : Finset V, ‖F r X‖ ^ 2

lemma holeWeight_nonneg {V α : Type*} [Fintype V] [Fintype α] (F : α → Finset V → ℂ) :
    0 ≤ holeWeight F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma holeAmp_eq_zero_of_holeWeight_eq_zero {V α : Type*} [Fintype V] [Fintype α]
    {F : α → Finset V → ℂ} (h0 : holeWeight F = 0) (r : α) (X : Finset V) :
    F r X = 0 := by
  have hr : (∑ X' : Finset V, ‖F r X'‖ ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun r' _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h0 r (Finset.mem_univ r)
  have hX : ‖F r X‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hr X (Finset.mem_univ X)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hX)

/-- Unnormalized one-particle hole density matrix localized to `E`, built from an
auxiliary-indexed multi-hole amplitude `F` and local unit spinors `χ` (Section 12.1--12.2). -/
def unnormHoleGamma {d : Dim} {L : ℕ} [NeZero L]
    (s : SignRule (Sites d L)) (E : Region d L) (χ : Sites d L → Spinor)
    {α : Type*} [Fintype α] (F : α → Finset (Sites d L) → ℂ) : Kernel d L :=
  Matrix.of fun i j =>
    if i.1 ∈ E ∧ j.1 ∈ E then
      (∑ r : α, ∑ Xhat : Finset (Sites d L),
        Body.amp s.sgn (F r) Xhat i.1 * conj (Body.amp s.sgn (F r) Xhat j.1)) *
      (χ i.1 i.2 * conj (χ j.1 j.2))
    else 0

lemma unnormHoleGamma_eq_zero_of_holeWeight_eq_zero {d : Dim} {L : ℕ} [NeZero L]
    (s : SignRule (Sites d L)) (E : Region d L) (χ : Sites d L → Spinor)
    {α : Type*} [Fintype α] {F : α → Finset (Sites d L) → ℂ} (h0 : holeWeight F = 0) :
    unnormHoleGamma s E χ F = 0 := by
  ext i j
  have hF : ∀ r, F r = 0 := fun r => funext fun X => holeAmp_eq_zero_of_holeWeight_eq_zero h0 r X
  simp [unnormHoleGamma, Body.amp, hF]

lemma unnormHoleGamma_conjTranspose {d : Dim} {L : ℕ} [NeZero L]
    (s : SignRule (Sites d L)) (E : Region d L) (χ : Sites d L → Spinor)
    {α : Type*} [Fintype α] (F : α → Finset (Sites d L) → ℂ) :
    (unnormHoleGamma s E χ F)ᴴ = unnormHoleGamma s E χ F := by
  ext i j
  simp only [unnormHoleGamma, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def]
  by_cases hij : j.1 ∈ E ∧ i.1 ∈ E
  · have hji : i.1 ∈ E ∧ j.1 ∈ E := ⟨hij.2, hij.1⟩
    rw [ite_eq_left hij, ite_eq_left hji]
    simp only [map_mul, map_sum, Complex.conj_conj]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun Xhat _ => mul_comm _ _
    · ring
  · have hji : ¬(i.1 ∈ E ∧ j.1 ∈ E) := fun h => hij ⟨h.2, h.1⟩
    simp [hij, hji]

private lemma spinProjection_quad_eq {d : Dim} {L : ℕ} [NeZero L]
    (E : Region d L) (χ : Sites d L → Spinor) (v : Orb d L → ℂ) :
    let u : Sites d L → ℂ := fun x =>
      if x ∈ E then ∑ a : Fin 2, conj (v (x, a)) * χ x a else 0
    star v ⬝ᵥ spinProjection E χ *ᵥ v = ((∑ x : Sites d L, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
  intro u
  have h1 : star v ⬝ᵥ spinProjection E χ *ᵥ v =
      ∑ x : Sites d L, ∑ a : Fin 2, ∑ y : Sites d L, ∑ b : Fin 2,
        conj (v (x, a)) * (spinProjection E χ (x, a) (y, b) * v (y, b)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
    exact Fintype.sum_prod_type _
  rw [h1, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h2 : (∑ a : Fin 2, ∑ y : Sites d L, ∑ b : Fin 2,
      conj (v (x, a)) * (spinProjection E χ (x, a) (y, b) * v (y, b))) =
      ∑ a : Fin 2, ∑ b : Fin 2,
        conj (v (x, a)) * (spinProjection E χ (x, a) (x, b) * v (x, b)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single x]
    · intro y _ hyx
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [spinProjection, hyx.symm]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [h2]
  by_cases hx : x ∈ E
  · have hns : ((‖u x‖ ^ 2 : ℝ) : ℂ) = u x * conj (u x) := by
      rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hns]
    simp only [u, hx, ↓reduceIte, spinProjection, and_self, rankOneProj, Matrix.of_apply,
      RCLike.star_def, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  · simp [u, hx, spinProjection]

private lemma unnormHoleGamma_quad_eq {d : Dim} {L : ℕ} [NeZero L]
    (s : SignRule (Sites d L)) (E : Region d L) (χ : Sites d L → Spinor)
    {α : Type*} [Fintype α] (F : α → Finset (Sites d L) → ℂ) (v : Orb d L → ℂ) :
    let u : Sites d L → ℂ := fun x =>
      if x ∈ E then ∑ a : Fin 2, conj (v (x, a)) * χ x a else 0
    star v ⬝ᵥ unnormHoleGamma s E χ F *ᵥ v =
      ((∑ r : α, ∑ Xhat : Finset (Sites d L),
        ‖∑ x : Sites d L, u x * Body.amp s.sgn (F r) Xhat x‖ ^ 2 : ℝ) : ℂ) := by
  intro u
  have h1 : star v ⬝ᵥ unnormHoleGamma s E χ F *ᵥ v =
      ∑ i : Orb d L, ∑ j : Orb d L,
        conj (v i) * (unnormHoleGamma s E χ F i j * v j) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
  have hterm : ∀ i j : Orb d L,
      conj (v i) * (unnormHoleGamma s E χ F i j * v j) =
        ∑ r : α, ∑ Xhat : Finset (Sites d L),
          ((if i.1 ∈ E then conj (v i) * χ i.1 i.2 else 0) * Body.amp s.sgn (F r) Xhat i.1) *
          conj ((if j.1 ∈ E then conj (v j) * χ j.1 j.2 else 0) * Body.amp s.sgn (F r) Xhat j.1) := by
    intro i j
    simp only [unnormHoleGamma, Matrix.of_apply]
    by_cases hi : i.1 ∈ E <;> by_cases hj : j.1 ∈ E
    · simp only [hi, hj, and_self, ↓reduceIte, map_mul, Complex.conj_conj,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun Xhat _ => ?_
      ring
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  rw [h1]
  simp_rw [hterm]
  have hswap :
      (∑ i : Orb d L, ∑ j : Orb d L, ∑ r : α, ∑ Xhat : Finset (Sites d L),
        ((if i.1 ∈ E then conj (v i) * χ i.1 i.2 else 0) * Body.amp s.sgn (F r) Xhat i.1) *
        conj ((if j.1 ∈ E then conj (v j) * χ j.1 j.2 else 0) * Body.amp s.sgn (F r) Xhat j.1)) =
      ∑ r : α, ∑ Xhat : Finset (Sites d L),
        (∑ i : Orb d L,
          (if i.1 ∈ E then conj (v i) * χ i.1 i.2 else 0) * Body.amp s.sgn (F r) Xhat i.1) *
        conj (∑ j : Orb d L,
          (if j.1 ∈ E then conj (v j) * χ j.1 j.2 else 0) * Body.amp s.sgn (F r) Xhat j.1) := by
    calc
      _ = ∑ i : Orb d L, ∑ r : α, ∑ Xhat : Finset (Sites d L), ∑ j : Orb d L,
            ((if i.1 ∈ E then conj (v i) * χ i.1 i.2 else 0) * Body.amp s.sgn (F r) Xhat i.1) *
            conj ((if j.1 ∈ E then conj (v j) * χ j.1 j.2 else 0) * Body.amp s.sgn (F r) Xhat j.1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ r : α, ∑ Xhat : Finset (Sites d L), ∑ i : Orb d L, ∑ j : Orb d L,
            ((if i.1 ∈ E then conj (v i) * χ i.1 i.2 else 0) * Body.amp s.sgn (F r) Xhat i.1) *
            conj ((if j.1 ∈ E then conj (v j) * χ j.1 j.2 else 0) * Body.amp s.sgn (F r) Xhat j.1) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun Xhat _ => ?_
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [hswap, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun Xhat _ => ?_
  have horb (r : α) (Xhat : Finset (Sites d L)) :
      (∑ i : Orb d L,
        (if i.1 ∈ E then conj (v i) * χ i.1 i.2 else 0) * Body.amp s.sgn (F r) Xhat i.1) =
      ∑ x : Sites d L, u x * Body.amp s.sgn (F r) Xhat x := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ E
    · simp only [u, hx, ↓reduceIte, Finset.sum_mul]
    · simp [u, hx]
  rw [horb r Xhat]
  set S := ∑ x : Sites d L, u x * Body.amp s.sgn (F r) Xhat x
  rw [mul_comm S, Complex.conj_mul', ← Complex.ofReal_pow]

theorem spinProjection_posSemidef {d : Dim} {L : ℕ} [NeZero L]
    (E : Region d L) (χ : Sites d L → Spinor) :
    (spinProjection E χ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    simp only [spinProjection, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hij : j.1 = i.1 ∧ j.1 ∈ E
    · have hji : i.1 = j.1 ∧ i.1 ∈ E := ⟨hij.1.symm, hij.1 ▸ hij.2⟩
      rw [ite_eq_left hij, ite_eq_left hji, hij.1]
      simp only [rankOneProj, Matrix.of_apply, star_mul', star_star]
      ring
    · have hji : ¬(i.1 = j.1 ∧ i.1 ∈ E) := fun h => hij ⟨h.1.symm, h.1 ▸ h.2⟩
      simp [hij, hji]
  · rw [spinProjection_quad_eq]
    dsimp only
    exact ofReal_complex_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Positive semidefiniteness `0 ≤ unnormHoleGamma`. -/
theorem unnormHoleGamma_posSemidef {d : Dim} {L : ℕ} [NeZero L]
    (s : SignRule (Sites d L)) (E : Region d L) (χ : Sites d L → Spinor)
    {α : Type*} [Fintype α] (F : α → Finset (Sites d L) → ℂ) :
    (unnormHoleGamma s E χ F).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨unnormHoleGamma_conjTranspose s E χ F, fun v => ?_⟩
  rw [unnormHoleGamma_quad_eq]
  dsimp only
  exact ofReal_complex_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The finite Pauli density-matrix inequality `unnormHoleGamma ≤ holeWeight F • spinProjection E χ`. -/
theorem unnormHoleGamma_cap {d : Dim} {L : ℕ} [NeZero L]
    (s : SignRule (Sites d L)) (E : Region d L) (χ : Sites d L → Spinor)
    {α : Type*} [Fintype α] (F : α → Finset (Sites d L) → ℂ) :
    (((holeWeight F : ℝ) : ℂ) • spinProjection E χ - unnormHoleGamma s E χ F).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · change (((holeWeight F : ℝ) : ℂ) • spinProjection E χ - unnormHoleGamma s E χ F)ᴴ = _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, RCLike.star_def,
      Complex.conj_ofReal, (spinProjection_posSemidef E χ).isHermitian.eq,
      unnormHoleGamma_conjTranspose]
  · let u : Sites d L → ℂ := fun x =>
      if x ∈ E then ∑ a : Fin 2, conj (v (x, a)) * χ x a else 0
    have hsub : star v ⬝ᵥ (((holeWeight F : ℝ) : ℂ) • spinProjection E χ -
        unnormHoleGamma s E χ F) *ᵥ v =
        (((holeWeight F * ∑ x : Sites d L, ‖u x‖ ^ 2 -
          ∑ r : α, ∑ Xhat : Finset (Sites d L),
            ‖∑ x : Sites d L, u x * Body.amp s.sgn (F r) Xhat x‖ ^ 2 : ℝ)) : ℂ) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        spinProjection_quad_eq, unnormHoleGamma_quad_eq]
      push_cast; rfl
    have hpauli : (∑ r : α, ∑ Xhat : Finset (Sites d L),
        ‖∑ x : Sites d L, u x * Body.amp s.sgn (F r) Xhat x‖ ^ 2) ≤
        holeWeight F * ∑ x : Sites d L, ‖u x‖ ^ 2 := by
      calc
        _ ≤ ∑ r : α, (∑ x : Sites d L, ‖u x‖ ^ 2) * ∑ X : Finset (Sites d L), ‖F r X‖ ^ 2 :=
          Finset.sum_le_sum fun r _ => Body.pauli_bound s.sgn s.sq_one s.anti (F r) u
        _ = holeWeight F * ∑ x : Sites d L, ‖u x‖ ^ 2 := by
          rw [← Finset.mul_sum, mul_comm]; rfl
    rw [hsub]
    exact ofReal_complex_nonneg (sub_nonneg.mpr hpauli)

/-- Normalized one-particle hole density matrix on `E` (zero if `holeWeight F = 0`). -/
def normHoleGamma {d : Dim} {L : ℕ} [NeZero L]
    (s : SignRule (Sites d L)) (E : Region d L) (χ : Sites d L → Spinor)
    {α : Type*} [Fintype α] (F : α → Finset (Sites d L) → ℂ) : Kernel d L :=
  if holeWeight F = 0 then 0
  else (((holeWeight F)⁻¹ : ℝ) : ℂ) • unnormHoleGamma s E χ F

lemma normHoleGamma_posSemidef {d : Dim} {L : ℕ} [NeZero L]
    (s : SignRule (Sites d L)) (E : Region d L) (χ : Sites d L → Spinor)
    {α : Type*} [Fintype α] (F : α → Finset (Sites d L) → ℂ) :
    (normHoleGamma s E χ F).PosSemidef := by
  unfold normHoleGamma
  by_cases h0 : holeWeight F = 0
  · simp [h0, Matrix.PosSemidef.zero]
  · rw [ite_eq_right h0]
    exact posSemidef_real_smul (inv_nonneg.mpr (holeWeight_nonneg F))
      (unnormHoleGamma_posSemidef s E χ F)

lemma normHoleGamma_cap {d : Dim} {L : ℕ} [NeZero L]
    (s : SignRule (Sites d L)) (E : Region d L) (χ : Sites d L → Spinor)
    {α : Type*} [Fintype α] (F : α → Finset (Sites d L) → ℂ) :
    (spinProjection E χ - normHoleGamma s E χ F).PosSemidef := by
  unfold normHoleGamma
  by_cases h0 : holeWeight F = 0
  · simp [h0, spinProjection_posSemidef E χ]
  · rw [ite_eq_right h0]
    have heq : spinProjection E χ - (((holeWeight F)⁻¹ : ℝ) : ℂ) • unnormHoleGamma s E χ F =
        (((holeWeight F)⁻¹ : ℝ) : ℂ) •
          (((holeWeight F : ℝ) : ℂ) • spinProjection E χ - unnormHoleGamma s E χ F) := by
      rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ h0,
        Complex.ofReal_one, one_smul]
    rw [heq]
    exact posSemidef_real_smul (inv_nonneg.mpr (holeWeight_nonneg F))
      (unnormHoleGamma_cap s E χ F)

/-- Genuine `WeakExchange.Pair d L` associated to an antisymmetric multi-hole amplitude `F`
localized to `E`, satisfying the finite Pauli density-matrix inequality `0 ≤ Γ ≤ P`. -/
def pauliPair {d : Dim} {L : ℕ} [NeZero L]
    (s : SignRule (Sites d L)) (E : Region d L)
    (χ : Sites d L → Spinor) (hχ : ∀ x, ∑ i, ‖χ x i‖ ^ 2 = 1)
    {α : Type*} [Fintype α] (F : α → Finset (Sites d L) → ℂ) : Pair d L where
  Ω := E
  χ := χ
  unit := hχ
  F := Classical.choose (posSemidef_exists_herm_sqrt' (normHoleGamma_posSemidef s E χ F))
  cap := by
    have hS := Classical.choose_spec
      (posSemidef_exists_herm_sqrt' (normHoleGamma_posSemidef s E χ F))
    rw [hS.1, hS.2]
    exact normHoleGamma_cap s E χ F

@[simp]
lemma pauliPair_Ω {d : Dim} {L : ℕ} [NeZero L]
    (s : SignRule (Sites d L)) (E : Region d L)
    (χ : Sites d L → Spinor) (hχ : ∀ x, ∑ i, ‖χ x i‖ ^ 2 = 1)
    {α : Type*} [Fintype α] (F : α → Finset (Sites d L) → ℂ) :
    (pauliPair s E χ hχ F).Ω = E := rfl

@[simp]
lemma pauliPair_χ {d : Dim} {L : ℕ} [NeZero L]
    (s : SignRule (Sites d L)) (E : Region d L)
    (χ : Sites d L → Spinor) (hχ : ∀ x, ∑ i, ‖χ x i‖ ^ 2 = 1)
    {α : Type*} [Fintype α] (F : α → Finset (Sites d L) → ℂ) :
    (pauliPair s E χ hχ F).χ = χ := rfl

lemma pauliPair_Γ {d : Dim} {L : ℕ} [NeZero L]
    (s : SignRule (Sites d L)) (E : Region d L)
    (χ : Sites d L → Spinor) (hχ : ∀ x, ∑ i, ‖χ x i‖ ^ 2 = 1)
    {α : Type*} [Fintype α] (F : α → Finset (Sites d L) → ℂ) :
    (pauliPair s E χ hχ F).Γ = normHoleGamma s E χ F := by
  unfold Pair.Γ pauliPair
  dsimp only
  have hS := Classical.choose_spec
    (posSemidef_exists_herm_sqrt' (normHoleGamma_posSemidef s E χ F))
  rw [hS.1, hS.2]

/-- Unconditional weight-times-density identity `holeWeight F • (pauliPair ...).Γ = unnormHoleGamma`,
valid even when `holeWeight F = 0`. -/
theorem holeWeight_smul_pauliPair_Γ {d : Dim} {L : ℕ} [NeZero L]
    (s : SignRule (Sites d L)) (E : Region d L)
    (χ : Sites d L → Spinor) (hχ : ∀ x, ∑ i, ‖χ x i‖ ^ 2 = 1)
    {α : Type*} [Fintype α] (F : α → Finset (Sites d L) → ℂ) :
    ((holeWeight F : ℝ) : ℂ) • (pauliPair s E χ hχ F).Γ = unnormHoleGamma s E χ F := by
  rw [pauliPair_Γ]
  unfold normHoleGamma
  by_cases h0 : holeWeight F = 0
  · rw [unnormHoleGamma_eq_zero_of_holeWeight_eq_zero s E χ h0, h0]
    simp
  · rw [ite_eq_right h0, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0,
      Complex.ofReal_one, one_smul]

/-- Particle-count identity: `holeWeight F * (pauliPair ...).localTrace Y` equals the weighted
sum of hole counts `|(X ∩ (Y ∩ E))|` over all hole configurations `X`. -/
theorem holeWeight_mul_pauliPair_localTrace {d : Dim} {L : ℕ} [NeZero L]
    (s : SignRule (Sites d L)) (E : Region d L)
    (χ : Sites d L → Spinor) (hχ : ∀ x, ∑ i, ‖χ x i‖ ^ 2 = 1)
    {α : Type*} [Fintype α] (F : α → Finset (Sites d L) → ℂ) (Y : Region d L) :
    holeWeight F * (pauliPair s E χ hχ F).localTrace Y =
      ∑ r : α, ∑ X : Finset (Sites d L), ((X ∩ (Y ∩ E)).card : ℝ) * ‖F r X‖ ^ 2 := by
  have h1 : holeWeight F * (pauliPair s E χ hχ F).localTrace Y =
      ∑ x ∈ Y, ∑ a : Fin 2, (unnormHoleGamma s E χ F (x, a) (x, a)).re := by
    unfold Pair.localTrace
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hentry := congrFun (congrFun (holeWeight_smul_pauliPair_Γ s E χ hχ F) (x, a)) (x, a)
    simp only [Matrix.smul_apply, smul_eq_mul] at hentry
    rw [← Complex.re_ofReal_mul, hentry]
  rw [h1]
  have hsite : ∀ x : Sites d L,
      (∑ a : Fin 2, (unnormHoleGamma s E χ F (x, a) (x, a)).re) =
        if x ∈ E then ∑ r : α, ∑ Xhat : Finset (Sites d L), ‖Body.amp s.sgn (F r) Xhat x‖ ^ 2
        else 0 := fun x => by
    by_cases hx : x ∈ E
    · have hdiag : ∀ a : Fin 2,
          (unnormHoleGamma s E χ F (x, a) (x, a)).re =
            (∑ r : α, ∑ Xhat : Finset (Sites d L), ‖Body.amp s.sgn (F r) Xhat x‖ ^ 2) *
              ‖χ x a‖ ^ 2 := fun a => by
        simp only [unnormHoleGamma, Matrix.of_apply, hx, and_self, ↓reduceIte]
        have hc1 : (∑ r : α, ∑ Xhat : Finset (Sites d L),
            Body.amp s.sgn (F r) Xhat x * conj (Body.amp s.sgn (F r) Xhat x)) =
            ((∑ r : α, ∑ Xhat : Finset (Sites d L),
              ‖Body.amp s.sgn (F r) Xhat x‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun Xhat _ => ?_
          rw [mul_comm, Complex.conj_mul']
        have hc2 : χ x a * conj (χ x a) = ((‖χ x a‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow]
        rw [hc1, hc2, ← Complex.ofReal_mul, Complex.ofReal_re]
      simp_rw [hdiag, ← Finset.mul_sum, hχ x, mul_one, ite_eq_left hx]
    · simp [unnormHoleGamma, hx]
  calc
    (∑ x ∈ Y, ∑ a : Fin 2, (unnormHoleGamma s E χ F (x, a) (x, a)).re)
      = ∑ x : Sites d L, (if x ∈ Y ∩ E then (1 : ℝ) else 0) *
          ∑ r : α, ∑ Xhat : Finset (Sites d L), ‖Body.amp s.sgn (F r) Xhat x‖ ^ 2 := by
        simp_rw [hsite]
        have hu : Finset.univ ∩ Y = Y := Finset.univ_inter Y
        conv_lhs => rw [← hu, ← Finset.sum_ite_mem Finset.univ Y]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hxY : x ∈ Y <;> by_cases hxE : x ∈ E <;> simp [hxY, hxE]
    _ = ∑ r : α, ∑ Xhat : Finset (Sites d L), ∑ x : Sites d L,
          (if x ∈ Y ∩ E then (1 : ℝ) else 0) * ‖Body.amp s.sgn (F r) Xhat x‖ ^ 2 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ r : α, ∑ X : Finset (Sites d L), ((X ∩ (Y ∩ E)).card : ℝ) * ‖F r X‖ ^ 2 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Body.sum_amp_sq s.sgn s.sq_one (F r) (fun x => if x ∈ Y ∩ E then (1 : ℝ) else 0)]
        refine Finset.sum_congr rfl fun X _ => ?_
        congr 1
        rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]

end PauliPair

/-! ## Section 2: `TJConf` decomposition and coherent spin conditioning on `I = Eᶜ` -/

section SpinConditioning

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- Extract the spin configuration in `Spin.Cfg V` from `η : TJConf V`, setting dummy spin `0`
on vacancies. -/
def cfgOf (η : TJConf V) : Spin.Cfg V :=
  fun z => (η z).getD 0

/-- Reconstruct `η : TJConf V` from its vacancy set `X` and spin configuration `τ`. -/
def mkTJ (X : Finset V) (τ : Spin.Cfg V) : TJConf V :=
  fun z => if z ∈ X then none else some (τ z)

@[simp]
lemma holes_mkTJ (X : Finset V) (τ : Spin.Cfg V) : holes (mkTJ X τ) = X := by
  ext z; simp [holes, mkTJ]

omit [Fintype V] in
lemma cfgOf_mkTJ {X : Finset V} {τ : Spin.Cfg V} (h : ∀ z ∈ X, τ z = 0) :
    cfgOf (mkTJ X τ) = τ := by
  funext z
  by_cases hz : z ∈ X
  · simp [cfgOf, mkTJ, hz, h z hz]
  · simp [cfgOf, mkTJ, hz]

lemma mkTJ_holes_cfgOf (η : TJConf V) : mkTJ (holes η) (cfgOf η) = η := by
  funext z
  cases h : η z <;> simp [mkTJ, holes, cfgOf, h]

omit [DecidableEq V] in
lemma cfgOf_eq_zero_of_mem_holes (η : TJConf V) {z : V} (hz : z ∈ holes η) :
    cfgOf η z = 0 := by
  have h : η z = none := (Finset.mem_filter.mp hz).2
  simp [cfgOf, h]

/-- Spin-sector slice `Ψ_X : Spin.Cfg V → ℂ` of a projected `t-J` state `φ : Amp V`
at fixed vacancy set `X`. -/
def toHoleCfg (X : Finset V) (φ : Amp V) : Spin.Cfg V → ℂ :=
  fun τ => if ∀ z ∈ X, τ z = 0 then φ (mkTJ X τ) else 0

lemma dummy_toHoleCfg (X : Finset V) (φ : Amp V) : Body.Dummy X (toHoleCfg X φ) := by
  intro τ ⟨z, hz, hne⟩
  unfold toHoleCfg
  rw [ite_eq_right fun h => hne (h z hz)]

lemma sum_sqn_toHoleCfg (φ : Amp V) :
    (∑ X : Finset V, Spin.sqn (toHoleCfg X φ)) = ‖φ‖ ^ 2 := by
  rw [Measurement.norm_sq_eq]
  unfold Spin.sqn toHoleCfg
  have hsplit : (∑ η : TJConf V, ‖φ η‖ ^ 2) =
      ∑ X : Finset V, ∑ η : TJConf V, if holes η = X then ‖φ η‖ ^ 2 else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun η _ => by simp
  rw [hsplit]
  refine Finset.sum_congr rfl fun X _ => ?_
  have hl : (∑ τ : Spin.Cfg V, ‖if ∀ z ∈ X, τ z = 0 then φ (mkTJ X τ) else 0‖ ^ 2) =
      ∑ τ ∈ Finset.univ.filter (fun τ : Spin.Cfg V => ∀ z ∈ X, τ z = 0), ‖φ (mkTJ X τ)‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases h : ∀ z ∈ X, τ z = 0
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]; simp
  rw [hl, ← Finset.sum_filter]
  refine Finset.sum_nbij' (mkTJ X) cfgOf ?_ ?_ ?_ ?_ ?_
  · intro τ _; simp
  · intro η hη
    have hX := (Finset.mem_filter.mp hη).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => ?_⟩
    exact cfgOf_eq_zero_of_mem_holes η (hX ▸ hz)
  · intro τ hτ
    exact cfgOf_mkTJ (Finset.mem_filter.mp hτ).2
  · intro η hη
    rw [← (Finset.mem_filter.mp hη).2]
    exact mkTJ_holes_cfgOf η
  · intro τ _; rfl

/-! ### Agreement of `Spin.cellVec A p` outside `A` -/

omit [Fintype V] in
private lemma prodVec_agrees' (A : Finset V) (χ : Fin 2 → ℂ) (B : Finset V)
    (σ τ : Spin.Cfg V) (h : ∀ y ∈ A, σ y = τ y) :
    Spin.prodVec A χ B σ = Spin.prodVec A χ B τ :=
  Finset.prod_congr rfl fun y hy => by rw [h y hy]

omit [Fintype V] in
private lemma prodVec_update_of_not_mem' (A : Finset V) (χ : Fin 2 → ℂ)
    (B : Finset V) (x : V) (hx : x ∉ A) (σ : Spin.Cfg V) (b : Fin 2) :
    Spin.prodVec A χ B (Function.update σ x b) = Spin.prodVec A χ B σ :=
  prodVec_agrees' A χ B _ _ fun y hy => by
    have hyx : y ≠ x := fun h => hx (h ▸ hy)
    simp [Function.update_of_ne hyx]

private lemma spinA_siteOp_commute' (A : Finset V) (a : Fin 3)
    (x : V) (hx : x ∉ A) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (Spin.spinA A a) (Spin.siteOp x m) := by
  change Spin.spinA A a * Spin.siteOp x m = Spin.siteOp x m * Spin.spinA A a
  simp only [Spin.spinA, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hyx : y ≠ x := fun h => hx (h ▸ hy)
  exact (Spin.siteOp_commute hyx _ _).eq

private lemma totSq_siteOp_commute' (A : Finset V)
    (x : V) (hx : x ∉ A) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (Spin.totSq A) (Spin.siteOp x m) := by
  change Spin.totSq A * Spin.siteOp x m = Spin.siteOp x m * Spin.totSq A
  simp only [Spin.totSq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := spinA_siteOp_commute' A a x hx m
  calc
    (Spin.spinA A a * Spin.spinA A a) * Spin.siteOp x m =
        Spin.spinA A a * (Spin.spinA A a * Spin.siteOp x m) := mul_assoc _ _ _
    _ = Spin.spinA A a * (Spin.siteOp x m * Spin.spinA A a) := by rw [h.eq]
    _ = (Spin.spinA A a * Spin.siteOp x m) * Spin.spinA A a := (mul_assoc _ _ _).symm
    _ = (Spin.siteOp x m * Spin.spinA A a) * Spin.spinA A a := by rw [h.eq]
    _ = Spin.siteOp x m * (Spin.spinA A a * Spin.spinA A a) := mul_assoc _ _ _

private lemma siteOp_reset_mulVec' (x : V) (b : Fin 2)
    (f : Spin.Cfg V → ℂ) (σ : Spin.Cfg V) :
    (Spin.siteOp x (Matrix.of fun _ j => if j = b then (1 : ℂ) else 0) *ᵥ f) σ =
      f (Function.update σ x b) := by
  have hm (τ : Spin.Cfg V) :
      Spin.siteOp x (Matrix.of fun _ j => if j = b then (1 : ℂ) else 0) σ τ =
        if τ = Function.update σ x b then 1 else 0 := by
    simp only [Spin.siteOp, Matrix.of_apply]
    by_cases hτ : τ = Function.update σ x b
    · subst hτ
      have he : ∀ y, y ≠ x → σ y = Function.update σ x b y := fun y hy => by
        simp [Function.update_of_ne hy]
      rw [ite_eq_left he]
      simp
    · by_cases ho : ∀ y, y ≠ x → σ y = τ y
      · have hb : τ x ≠ b := fun hb => hτ (funext fun y => by
          by_cases hy : y = x
          · subst hy; simpa using hb
          · simpa [Function.update_of_ne hy] using (ho y hy).symm)
        rw [ite_eq_left ho]
        simp [hb, hτ]
      · rw [ite_eq_right ho, ite_eq_right hτ]
  change (∑ τ : Spin.Cfg V,
    Spin.siteOp x (Matrix.of fun _ j => if j = b then (1 : ℂ) else 0) σ τ * f τ) = _
  simp_rw [hm]
  simp [ite_mul]

private lemma cellVec_update_of_not_mem' (A : Finset V) (p : Spin.Label V)
    (x : V) (hx : x ∉ A) (σ : Spin.Cfg V) (b : Fin 2) :
    Spin.cellVec A p (Function.update σ x b) = Spin.cellVec A p σ := by
  by_cases hp : p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card
  · have he : Spin.cellVec A p =
        ((Real.sqrt ((A.card - 2 * p.2.card : ℕ) + 1) : ℝ) : ℂ) •
          (Spin.spinProj A (A.card - 2 * p.2.card) *ᵥ
            Spin.prodVec A (Spin.dirVec p.1) p.2) := ite_eq_left hp
    simp only [he, Pi.smul_apply, smul_eq_mul]
    congr 1
    let P : Spin.Op V := Spin.spinProj A (A.card - 2 * p.2.card)
    let f : Spin.Cfg V → ℂ := Spin.prodVec A (Spin.dirVec p.1) p.2
    let R : Spin.Op V := Spin.siteOp x (Matrix.of fun _ j => if j = b then (1 : ℂ) else 0)
    have hc : Commute P R :=
      Spin.spinProj_commute A (A.card - 2 * p.2.card) R (totSq_siteOp_commute' A x hx _)
    have hf : R *ᵥ f = f := funext fun τ =>
      (siteOp_reset_mulVec' x b f τ).trans
        (prodVec_update_of_not_mem' A (Spin.dirVec p.1) p.2 x hx τ b)
    calc
      (P *ᵥ f) (Function.update σ x b) = (R *ᵥ (P *ᵥ f)) σ :=
        (siteOp_reset_mulVec' x b (P *ᵥ f) σ).symm
      _ = ((R * P) *ᵥ f) σ := by rw [Matrix.mulVec_mulVec]
      _ = ((P * R) *ᵥ f) σ := by rw [← hc.eq]
      _ = (P *ᵥ (R *ᵥ f)) σ := by rw [Matrix.mulVec_mulVec]
      _ = (P *ᵥ f) σ := by rw [hf]
  · simp [Spin.cellVec, hp]

lemma cellVec_agrees' (A : Finset V) (p : Spin.Label V)
    (σ τ : Spin.Cfg V) (hστ : ∀ y ∈ A, σ y = τ y) :
    Spin.cellVec A p σ = Spin.cellVec A p τ := by
  have haux (S : Finset V) :
      Spin.cellVec A p (fun y => if y ∈ S then τ y else σ y) = Spin.cellVec A p σ := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S hx ih =>
      have heq : (fun y => if y ∈ insert x S then τ y else σ y) =
          Function.update (fun y => if y ∈ S then τ y else σ y) x (τ x) := by
        funext y
        by_cases hy : y = x
        · subst hy; simp
        · simp [hy]
      rw [heq]
      by_cases hxA : x ∈ A
      · have hu : Function.update (fun y => if y ∈ S then τ y else σ y) x (τ x) =
            (fun y => if y ∈ S then τ y else σ y) := by
          funext y
          by_cases hy : y = x
          · subst hy; simpa [hx] using (hστ y hxA).symm
          · simp [Function.update_of_ne hy]
        rw [hu]; exact ih
      · rw [cellVec_update_of_not_mem' A p x hxA]; exact ih
  simpa using (haux Finset.univ).symm

/-! ### Full vs `E`-localized coherent spin amplitudes and `ω_I` conditioning -/

/-- Combine coherent spin labels on `cellsE` and `cellsEᶜ` into a full label `ι → Spin.Label V`. -/
def joinSpinLabels (cellsE : Finset ι)
    (ω_E : {c : ι // c ∈ cellsE} → Spin.Label V)
    (ω_I : {c : ι // c ∉ cellsE} → Spin.Label V) : ι → Spin.Label V :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Spin.Label V) (· ∈ cellsE)).symm (ω_E, ω_I)

omit [Fintype V] [DecidableEq V] [Fintype ι] in
@[simp]
lemma joinSpinLabels_of_mem (cellsE : Finset ι)
    (ω_E : {c : ι // c ∈ cellsE} → Spin.Label V)
    (ω_I : {c : ι // c ∉ cellsE} → Spin.Label V) {c : ι} (hc : c ∈ cellsE) :
    joinSpinLabels cellsE ω_E ω_I c = ω_E ⟨c, hc⟩ := by
  simp [joinSpinLabels, MeasurableEquiv.piEquivPiSubtypeProd,
    Equiv.piEquivPiSubtypeProd, hc]

omit [Fintype V] [DecidableEq V] [Fintype ι] in
@[simp]
lemma joinSpinLabels_of_not_mem (cellsE : Finset ι)
    (ω_E : {c : ι // c ∈ cellsE} → Spin.Label V)
    (ω_I : {c : ι // c ∉ cellsE} → Spin.Label V) {c : ι} (hc : c ∉ cellsE) :
    joinSpinLabels cellsE ω_E ω_I c = ω_I ⟨c, hc⟩ := by
  simp [joinSpinLabels, MeasurableEquiv.piEquivPiSubtypeProd,
    Equiv.piEquivPiSubtypeProd, hc]

/-- Full multi-hole coherent-spin amplitude (Section 12.1). -/
def fullHoleAmp (cell : V → ι) (ω : ι → Spin.Label V) (φ : Amp V) (X : Finset V) : ℂ :=
  Body.ampl cell X ω (toHoleCfg X φ)

/-- Product of `cellVec`s over the exterior cells `c ∈ cellsE` (Section 8.3). -/
def vecE (cell : V → ι) (cellsE : Finset ι) (X : Finset V)
    (ω_E : {c : ι // c ∈ cellsE} → Spin.Label V) (σ : Spin.Cfg V) : ℂ :=
  ∏ c : {c : ι // c ∈ cellsE}, Spin.cellVec (Body.cellSites cell X c.1) (ω_E c) σ

omit [Fintype ι] in
lemma vecE_agrees_on_E {cell : V → ι} {E : Finset V} {cellsE : Finset ι}
    (hE : ∀ z : V, z ∈ E ↔ cell z ∈ cellsE)
    (X : Finset V) (ω_E : {c : ι // c ∈ cellsE} → Spin.Label V)
    {σ₁ σ₂ : Spin.Cfg V} (h : ∀ z ∈ E, σ₁ z = σ₂ z) :
    vecE cell cellsE X ω_E σ₁ = vecE cell cellsE X ω_E σ₂ := by
  unfold vecE
  refine Finset.prod_congr rfl fun c _ => ?_
  refine cellVec_agrees' _ _ σ₁ σ₂ fun y hy => ?_
  have hyc : cell y = c.1 := (Finset.mem_filter.mp hy).2.1
  exact h y ((hE y).mpr (hyc ▸ c.2))

/-- `E`-localized multi-hole amplitude `f_{ω_E}(X) ∈ S_{I \ X}` of equation (8.2), indexed by
`τ_I : Spin.Cfg V` carrying dummy spin `0` on `E` (and vanishing off `Dummy X`). -/
def locHoleAmp (cell : V → ι) (E : Finset V) (cellsE : Finset ι)
    (ω_E : {c : ι // c ∈ cellsE} → Spin.Label V) (φ : Amp V)
    (τ_I : Spin.Cfg V) (X : Finset V) : ℂ :=
  if ∀ z ∈ E, τ_I z = 0 then
    ∑ σ : Spin.Cfg V,
      if ∀ z, z ∉ E → σ z = τ_I z then
        conj (vecE cell cellsE X ω_E σ) * toHoleCfg X φ σ
      else 0
  else 0

omit [Fintype ι] in
lemma dummy_locHoleAmp (cell : V → ι) (E : Finset V) (cellsE : Finset ι)
    (ω_E : {c : ι // c ∈ cellsE} → Spin.Label V) (φ : Amp V) (X : Finset V) :
    Body.Dummy (E ∪ X) (fun τ_I => locHoleAmp cell E cellsE ω_E φ τ_I X) := by
  intro τ_I ⟨z, hz, hne⟩
  dsimp only [locHoleAmp]
  rcases Finset.mem_union.mp hz with hzE | hzX
  · exact ite_eq_right fun h => hne (h z hzE)
  · by_cases hE0 : ∀ y ∈ E, τ_I y = 0
    · rw [ite_eq_left hE0]
      refine Finset.sum_eq_zero fun σ _ => ?_
      by_cases hσ : ∀ y, y ∉ E → σ y = τ_I y
      · rw [ite_eq_left hσ]
        have hz_not_E : z ∉ E := fun h => hne (hE0 z h)
        have hbad : ∃ w ∈ X, σ w ≠ 0 := ⟨z, hzX, by rw [hσ z hz_not_E]; exact hne⟩
        rw [dummy_toHoleCfg X φ σ hbad, mul_zero]
      · exact ite_eq_right hσ
    · exact ite_eq_right hE0

private lemma fullHoleAmp_factor {cell : V → ι} {E : Finset V} {cellsE : Finset ι}
    (hE : ∀ z : V, z ∈ E ↔ cell z ∈ cellsE)
    (ω_E : {c : ι // c ∈ cellsE} → Spin.Label V)
    (ω_I : {c : ι // c ∉ cellsE} → Spin.Label V)
    (φ : Amp V) {X Xhat : Finset V} (hX : X \ E = Xhat \ E) :
    fullHoleAmp cell (joinSpinLabels cellsE ω_E ω_I) φ X =
      ∑ τ_I : Spin.Cfg V,
        conj (∏ c : {c : ι // c ∉ cellsE},
          Spin.cellVec (Body.cellSites cell Xhat c.1) (ω_I c) τ_I) *
        locHoleAmp cell E cellsE ω_E φ τ_I X := by
  unfold fullHoleAmp Body.ampl
  have hsites : ∀ c : {c : ι // c ∉ cellsE},
      Body.cellSites cell X c.1 = Body.cellSites cell Xhat c.1 := fun c => by
    ext y
    simp only [Body.cellSites, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hyc, hyX⟩ <;> refine ⟨hyc, ?_⟩
    · have hyE : y ∉ E := fun h => c.2 (hyc ▸ (hE y).mp h)
      intro hyXh
      exact hyX (Finset.mem_sdiff.mp (hX.symm ▸ Finset.mem_sdiff.mpr ⟨hyXh, hyE⟩)).1
    · have hyE : y ∉ E := fun h => c.2 (hyc ▸ (hE y).mp h)
      intro hyX'
      exact hyX (Finset.mem_sdiff.mp (hX ▸ Finset.mem_sdiff.mpr ⟨hyX', hyE⟩)).1
  have hprod_split : ∀ σ : Spin.Cfg V,
      (∏ i : ι, Spin.cellVec (Body.cellSites cell X i) (joinSpinLabels cellsE ω_E ω_I i) σ) =
        vecE cell cellsE X ω_E σ *
          ∏ c : {c : ι // c ∉ cellsE},
            Spin.cellVec (Body.cellSites cell Xhat c.1) (ω_I c) σ := fun σ => by
    rw [← Equiv.prod_comp (Equiv.sumCompl (· ∈ cellsE)), Fintype.prod_sum_type]
    congr 1
    · unfold vecE
      refine Finset.prod_congr rfl fun c _ => by simp [c.2]
    · refine Finset.prod_congr rfl fun c _ => by simp [c.2, hsites c]
  let clr : Spin.Cfg V → Spin.Cfg V := fun σ z => if z ∈ E then 0 else σ z
  have hI_clr : ∀ (σ : Spin.Cfg V) (c : {c : ι // c ∉ cellsE}),
      Spin.cellVec (Body.cellSites cell Xhat c.1) (ω_I c) σ =
        Spin.cellVec (Body.cellSites cell Xhat c.1) (ω_I c) (clr σ) := fun σ c => by
    refine cellVec_agrees' _ _ _ _ fun y hy => ?_
    have hyc : cell y = c.1 := (Finset.mem_filter.mp hy).2.1
    have hyE : y ∉ E := fun h => c.2 (hyc ▸ (hE y).mp h)
    simp [clr, hyE]
  calc
    (∑ σ : Spin.Cfg V,
        conj (∏ i : ι, Spin.cellVec (Body.cellSites cell X i)
          (joinSpinLabels cellsE ω_E ω_I i) σ) * toHoleCfg X φ σ)
      = ∑ σ : Spin.Cfg V, ∑ τ_I : Spin.Cfg V,
          if τ_I = clr σ then
            conj (∏ c : {c : ι // c ∉ cellsE},
              Spin.cellVec (Body.cellSites cell Xhat c.1) (ω_I c) τ_I) *
            (conj (vecE cell cellsE X ω_E σ) * toHoleCfg X φ σ)
          else 0 := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_ite_eq' Finset.univ (clr σ)]
        simp only [Finset.mem_univ, ↓reduceIte, hprod_split σ, map_mul]
        have hpeq : (∏ c : {c : ι // c ∉ cellsE},
            Spin.cellVec (Body.cellSites cell Xhat c.1) (ω_I c) σ) =
            ∏ c : {c : ι // c ∉ cellsE},
              Spin.cellVec (Body.cellSites cell Xhat c.1) (ω_I c) (clr σ) :=
          Finset.prod_congr rfl fun c _ => hI_clr σ c
        rw [hpeq]; ring
    _ = ∑ τ_I : Spin.Cfg V,
          conj (∏ c : {c : ι // c ∉ cellsE},
            Spin.cellVec (Body.cellSites cell Xhat c.1) (ω_I c) τ_I) *
          locHoleAmp cell E cellsE ω_E φ τ_I X := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ_I _ => ?_
        unfold locHoleAmp
        by_cases hE0 : ∀ z ∈ E, τ_I z = 0
        · rw [ite_eq_left hE0, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          have hiff : (τ_I = clr σ) ↔ (∀ z, z ∉ E → σ z = τ_I z) := by
            constructor
            · rintro rfl z hz; simp [clr, hz]
            · intro h; funext z
              by_cases hz : z ∈ E
              · simp [clr, hz, hE0 z hz]
              · simp [clr, hz, h z hz]
          by_cases h : ∀ z, z ∉ E → σ z = τ_I z
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, mul_zero]
        · rw [ite_eq_right hE0, mul_zero]
          refine Finset.sum_eq_zero fun σ _ => ?_
          have hne : τ_I ≠ clr σ := fun h => hE0 fun z hz => by rw [h]; simp [clr, hz]
          rw [ite_eq_right hne]

private lemma polarization_identity (u v : ℂ) :
    u * conj v =
      (1 / 4 : ℂ) * (((((‖u + v‖ ^ 2 : ℝ) : ℂ) - ((‖u - v‖ ^ 2 : ℝ) : ℂ)) +
        (Complex.I * ((‖u + Complex.I * v‖ ^ 2 : ℝ) : ℂ) -
          Complex.I * ((‖u - Complex.I * v‖ ^ 2 : ℝ) : ℂ)))) := by
  have hsq : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * conj w := fun w => by
    rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
  simp only [hsq, map_add, map_sub, map_mul, Complex.conj_I]
  ring_nf
  rw [show Complex.I ^ 2 = -1 by rw [sq, Complex.I_mul_I]]
  ring

/-- Sesquilinear resolution of the identity on the `I`-cells `{c : ι // c ∉ cellsE}` for any two
spin vectors `Φ₁, Φ₂` having dummy spins on `E ∪ Xhat`. -/
theorem integral_ampl_cellsI_inner {cell : V → ι} {E : Finset V} {cellsE : Finset ι}
    (hE : ∀ z : V, z ∈ E ↔ cell z ∈ cellsE) (Xhat : Finset V)
    {Φ₁ Φ₂ : Spin.Cfg V → ℂ}
    (hΦ₁ : Body.Dummy (E ∪ Xhat) Φ₁) (hΦ₂ : Body.Dummy (E ∪ Xhat) Φ₂) :
    let CellsI := {c : ι // c ∉ cellsE}
    let g := fun (Φ : Spin.Cfg V → ℂ) (ω_I : CellsI → Spin.Label V) =>
      ∑ τ_I : Spin.Cfg V,
        conj (∏ c : CellsI, Spin.cellVec (Body.cellSites cell Xhat c.1) (ω_I c) τ_I) * Φ τ_I
    Integrable (fun ω_I => g Φ₁ ω_I * conj (g Φ₂ ω_I)) (Body.allMeasure V CellsI) ∧
      (∫ ω_I, g Φ₁ ω_I * conj (g Φ₂ ω_I) ∂Body.allMeasure V CellsI) =
        ∑ τ_I : Spin.Cfg V, Φ₁ τ_I * conj (Φ₂ τ_I) := by
  intro CellsI g
  have hquad : ∀ (Φ : Spin.Cfg V → ℂ), Body.Dummy (E ∪ Xhat) Φ →
      Integrable (fun ω_I => ‖g Φ ω_I‖ ^ 2) (Body.allMeasure V CellsI) ∧
        (∫ ω_I, ‖g Φ ω_I‖ ^ 2 ∂Body.allMeasure V CellsI) = Spin.sqn Φ := by
    intro Φ hΦ
    by_cases hne : Nonempty CellsI
    · obtain ⟨c₀⟩ := hne
      let cellI : V → CellsI := fun z => if hz : cell z ∉ cellsE then ⟨cell z, hz⟩ else c₀
      have hsites : ∀ c : CellsI,
          Body.cellSites cellI (E ∪ Xhat) c = Body.cellSites cell Xhat c.1 := fun c => by
        ext y
        simp only [Body.cellSites, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, not_or]
        constructor
        · rintro ⟨hyc, hyE, hyX⟩
          have hy_not : cell y ∉ cellsE := mt (hE y).mpr hyE
          dsimp only [cellI] at hyc
          rw [dite_eq_left hy_not] at hyc
          exact ⟨congrArg Subtype.val hyc, hyX⟩
        · rintro ⟨hyc, hyX⟩
          have hy_not : cell y ∉ cellsE := hyc ▸ c.2
          have hyE : y ∉ E := mt (hE y).mp hy_not
          refine ⟨?_, hyE, hyX⟩
          dsimp only [cellI]
          rw [dite_eq_left hy_not]
          exact Subtype.ext hyc
      have hg_eq : g Φ = fun ω_I => Body.ampl cellI (E ∪ Xhat) ω_I Φ := by
        funext ω_I
        unfold g Body.ampl
        refine Finset.sum_congr rfl fun τ_I _ => ?_
        congr 2
        exact Finset.prod_congr rfl fun c _ => by rw [hsites c]
      rw [hg_eq]
      exact Body.integral_ampl cellI (E ∪ Xhat) Φ hΦ
    · have hEmpty : IsEmpty CellsI := not_nonempty_iff.mp hne
      have hProbCell : ∀ c : CellsI, IsProbabilityMeasure (Spin.labelMeasure V) :=
        fun c => hEmpty.elim c
      have hProb : IsProbabilityMeasure (Body.allMeasure V CellsI) := by
        unfold Body.allMeasure; infer_instance
      have hE_univ : ∀ z : V, z ∈ E := fun z => by
        rw [hE z]
        by_contra hnot
        exact hEmpty.elim (⟨cell z, hnot⟩ : CellsI)
      let τ₀ : Spin.Cfg V := fun _ => 0
      have hΦ_other : ∀ τ_I : Spin.Cfg V, τ_I ≠ τ₀ → Φ τ_I = 0 := fun τ_I hne₀ => by
        have hex : ∃ z ∈ E ∪ Xhat, τ_I z ≠ 0 := by
          by_contra hno
          apply hne₀; funext z
          by_contra hnz
          exact hno ⟨z, Finset.mem_union_left _ (hE_univ z), hnz⟩
        exact hΦ τ_I hex
      have hg_const : ∀ ω_I : CellsI → Spin.Label V, g Φ ω_I = Φ τ₀ := fun ω_I => by
        unfold g
        rw [Finset.sum_eq_single τ₀]
        · have hp : (∏ c : CellsI,
              Spin.cellVec (Body.cellSites cell Xhat c.1) (ω_I c) τ₀) = 1 :=
            Finset.prod_eq_one fun c _ => hEmpty.elim c
          rw [hp, map_one, one_mul]
        · intro τ_I _ hne₀; rw [hΦ_other τ_I hne₀, mul_zero]
        · intro h; exact absurd (Finset.mem_univ τ₀) h
      have hsqn : Spin.sqn Φ = ‖Φ τ₀‖ ^ 2 := by
        unfold Spin.sqn
        rw [Finset.sum_eq_single τ₀]
        · intro τ_I _ hne₀; simp [hΦ_other τ_I hne₀]
        · intro h; exact absurd (Finset.mem_univ τ₀) h
      simp_rw [hg_const, hsqn]
      exact ⟨integrable_const _, by simp⟩
  have hd_lin : ∀ (a b : ℂ), Body.Dummy (E ∪ Xhat) (a • Φ₁ + b • Φ₂) := fun a b τ_I hbad => by
    simp [hΦ₁ τ_I hbad, hΦ₂ τ_I hbad]
  have hg_lin : ∀ (a b : ℂ) (ω_I : CellsI → Spin.Label V),
      g (a • Φ₁ + b • Φ₂) ω_I = a * g Φ₁ ω_I + b * g Φ₂ ω_I := fun a b ω_I => by
    dsimp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun τ_I _ => by ring
  have h1 := hquad ((1 : ℂ) • Φ₁ + (1 : ℂ) • Φ₂) (hd_lin 1 1)
  have h2 := hquad ((1 : ℂ) • Φ₁ + (-1 : ℂ) • Φ₂) (hd_lin 1 (-1))
  have h3 := hquad ((1 : ℂ) • Φ₁ + Complex.I • Φ₂) (hd_lin 1 Complex.I)
  have h4 := hquad ((1 : ℂ) • Φ₁ + (-Complex.I) • Φ₂) (hd_lin 1 (-Complex.I))
  have he1 : (fun ω_I => ‖g Φ₁ ω_I + g Φ₂ ω_I‖ ^ 2) =
      fun ω_I => ‖g ((1 : ℂ) • Φ₁ + (1 : ℂ) • Φ₂) ω_I‖ ^ 2 := by
    funext ω_I; exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (by rw [hg_lin]; ring)
  have he2 : (fun ω_I => ‖g Φ₁ ω_I - g Φ₂ ω_I‖ ^ 2) =
      fun ω_I => ‖g ((1 : ℂ) • Φ₁ + (-1 : ℂ) • Φ₂) ω_I‖ ^ 2 := by
    funext ω_I; exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (by rw [hg_lin]; ring)
  have he3 : (fun ω_I => ‖g Φ₁ ω_I + Complex.I * g Φ₂ ω_I‖ ^ 2) =
      fun ω_I => ‖g ((1 : ℂ) • Φ₁ + Complex.I • Φ₂) ω_I‖ ^ 2 := by
    funext ω_I; exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (by rw [hg_lin]; ring)
  have he4 : (fun ω_I => ‖g Φ₁ ω_I - Complex.I * g Φ₂ ω_I‖ ^ 2) =
      fun ω_I => ‖g ((1 : ℂ) • Φ₁ + (-Complex.I) • Φ₂) ω_I‖ ^ 2 := by
    funext ω_I; exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (by rw [hg_lin]; ring)
  let t1 : (CellsI → Spin.Label V) → ℂ := fun ω_I => ((‖g Φ₁ ω_I + g Φ₂ ω_I‖ ^ 2 : ℝ) : ℂ)
  let t2 : (CellsI → Spin.Label V) → ℂ := fun ω_I => ((‖g Φ₁ ω_I - g Φ₂ ω_I‖ ^ 2 : ℝ) : ℂ)
  let t3 : (CellsI → Spin.Label V) → ℂ :=
    fun ω_I => Complex.I * ((‖g Φ₁ ω_I + Complex.I * g Φ₂ ω_I‖ ^ 2 : ℝ) : ℂ)
  let t4 : (CellsI → Spin.Label V) → ℂ :=
    fun ω_I => Complex.I * ((‖g Φ₁ ω_I - Complex.I * g Φ₂ ω_I‖ ^ 2 : ℝ) : ℂ)
  have hi1 : Integrable t1 (Body.allMeasure V CellsI) := (he1.symm ▸ h1.1).ofReal
  have hi2 : Integrable t2 (Body.allMeasure V CellsI) := (he2.symm ▸ h2.1).ofReal
  have hi3 : Integrable t3 (Body.allMeasure V CellsI) :=
    ((he3.symm ▸ h3.1).ofReal).const_mul Complex.I
  have hi4 : Integrable t4 (Body.allMeasure V CellsI) :=
    ((he4.symm ▸ h4.1).ofReal).const_mul Complex.I
  have hpol_fun : (fun ω_I => g Φ₁ ω_I * conj (g Φ₂ ω_I)) =
      fun ω_I => (1 / 4 : ℂ) * ((t1 ω_I - t2 ω_I) + (t3 ω_I - t4 ω_I)) :=
    funext fun ω_I => polarization_identity _ _
  refine ⟨?_, ?_⟩
  · rw [hpol_fun]
    exact ((hi1.sub hi2).add (hi3.sub hi4)).const_mul (1 / 4 : ℂ)
  · rw [hpol_fun, integral_const_mul]
    have hint12 : Integrable (fun a => t1 a - t2 a) (Body.allMeasure V CellsI) := hi1.sub hi2
    have hint34 : Integrable (fun a => t3 a - t4 a) (Body.allMeasure V CellsI) := hi3.sub hi4
    have hofr : ∀ (f : (CellsI → Spin.Label V) → ℝ),
        Integrable f (Body.allMeasure V CellsI) →
        (∫ a, ((f a : ℝ) : ℂ) ∂Body.allMeasure V CellsI) =
          ((∫ a, f a ∂Body.allMeasure V CellsI : ℝ) : ℂ) :=
      fun f hf => Complex.ofRealCLM.integral_comp_comm hf
    rw [integral_add hint12 hint34, integral_sub hi1 hi2, integral_sub hi3 hi4]
    dsimp only [t1, t2, t3, t4]
    rw [integral_const_mul, integral_const_mul,
      hofr _ (he1.symm ▸ h1.1), hofr _ (he2.symm ▸ h2.1),
      hofr _ (he3.symm ▸ h3.1), hofr _ (he4.symm ▸ h4.1),
      he1, he2, he3, he4, h1.2, h2.2, h3.2, h4.2]
    unfold Spin.sqn
    simp only [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ_I _ => ?_
    have hp := polarization_identity (Φ₁ τ_I) (Φ₂ τ_I)
    simp only [Pi.add_apply, Pi.smul_apply, one_smul, neg_smul, smul_eq_mul] at hp ⊢
    exact hp.symm

/-- Integrating `‖fullHoleAmp‖²` over `ω_I` yields `∑_{τ_I} ‖locHoleAmp‖²`. -/
theorem integral_fullHoleAmp_sq_omegaI {cell : V → ι} {E : Finset V} {cellsE : Finset ι}
    (hE : ∀ z : V, z ∈ E ↔ cell z ∈ cellsE)
    (ω_E : {c : ι // c ∈ cellsE} → Spin.Label V) (φ : Amp V) (X : Finset V) :
    Integrable (fun ω_I => ‖fullHoleAmp cell (joinSpinLabels cellsE ω_E ω_I) φ X‖ ^ 2)
      (Body.allMeasure V {c : ι // c ∉ cellsE}) ∧
    (∫ ω_I, ‖fullHoleAmp cell (joinSpinLabels cellsE ω_E ω_I) φ X‖ ^ 2
        ∂Body.allMeasure V {c : ι // c ∉ cellsE}) =
      ∑ τ_I : Spin.Cfg V, ‖locHoleAmp cell E cellsE ω_E φ τ_I X‖ ^ 2 := by
  let Φ := fun τ_I => locHoleAmp cell E cellsE ω_E φ τ_I X
  have hΦ : Body.Dummy (E ∪ X) Φ := dummy_locHoleAmp cell E cellsE ω_E φ X
  obtain ⟨hint, heq⟩ := integral_ampl_cellsI_inner hE X hΦ hΦ
  have hfac : ∀ ω_I, fullHoleAmp cell (joinSpinLabels cellsE ω_E ω_I) φ X =
      ∑ τ_I : Spin.Cfg V,
        conj (∏ c : {c : ι // c ∉ cellsE},
          Spin.cellVec (Body.cellSites cell X c.1) (ω_I c) τ_I) * Φ τ_I :=
    fun ω_I => fullHoleAmp_factor hE ω_E ω_I φ rfl
  have hnorm_re : ∀ z : ℂ, ‖z‖ ^ 2 = (z * conj z).re := fun z => by
    rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  refine ⟨?_, ?_⟩
  · refine (Complex.reCLM.integrable_comp hint).congr (Filter.Eventually.of_forall fun ω_I => ?_)
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    rw [← hfac ω_I, ← hnorm_re]
  · have h1 := congrArg Complex.re heq
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint] at h1
    refine (integral_congr_ae (Filter.Eventually.of_forall fun ω_I => ?_)).trans
      (h1.trans ?_)
    · dsimp only [Function.comp_apply, Complex.reCLM_apply]
      rw [← hfac ω_I, ← hnorm_re]
    · simp only [Complex.re_sum, ← hnorm_re, Φ]

private lemma measurePreserving_joinSpinLabels (cellsE : Finset ι) :
    MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Spin.Label V) (· ∈ cellsE)).symm
      ((Body.allMeasure V {c : ι // c ∈ cellsE}).prod
        (Body.allMeasure V {c : ι // c ∉ cellsE}))
      (Body.allMeasure V ι) := by
  have h1 : Body.allMeasure V {c : ι // c ∈ cellsE} =
      @Measure.pi {x : ι // x ∈ cellsE} (fun _ => Spin.Label V)
        (Subtype.fintype (· ∈ cellsE)) _ (fun _ => Spin.labelMeasure V) := by
    unfold Body.allMeasure
    congr 1
    exact Subsingleton.elim _ _
  have h2 : Body.allMeasure V {c : ι // c ∉ cellsE} =
      @Measure.pi {x : ι // x ∉ cellsE} (fun _ => Spin.Label V)
        (Subtype.fintype (· ∉ cellsE)) _ (fun _ => Spin.labelMeasure V) := rfl
  have h3 : Body.allMeasure V ι = Measure.pi (fun _ : ι => Spin.labelMeasure V) := rfl
  rw [h1, h2, h3]
  exact (measurePreserving_piEquivPiSubtypeProd
    (fun _ : ι => Spin.labelMeasure V) (· ∈ cellsE)).symm

/-- Integrating `∑_{τ_I} ‖locHoleAmp‖²` over `ω_E` yields `Spin.sqn (toHoleCfg X φ)`. -/
theorem integral_locHoleAmp_sq_omegaE {cell : V → ι} {E : Finset V} {cellsE : Finset ι}
    (hE : ∀ z : V, z ∈ E ↔ cell z ∈ cellsE) (φ : Amp V) (X : Finset V) :
    Integrable (fun ω_E => ∑ τ_I : Spin.Cfg V, ‖locHoleAmp cell E cellsE ω_E φ τ_I X‖ ^ 2)
      (Body.allMeasure V {c : ι // c ∈ cellsE}) ∧
    (∫ ω_E, (∑ τ_I : Spin.Cfg V, ‖locHoleAmp cell E cellsE ω_E φ τ_I X‖ ^ 2)
        ∂Body.allMeasure V {c : ι // c ∈ cellsE}) =
      Spin.sqn (toHoleCfg X φ) := by
  obtain ⟨hint_all, heq_all⟩ := Body.integral_ampl cell X (toHoleCfg X φ) (dummy_toHoleCfg X φ)
  have mp := measurePreserving_joinSpinLabels (V := V) cellsE
  have hint_prod : Integrable
      (fun p : ({c : ι // c ∈ cellsE} → Spin.Label V) ×
          ({c : ι // c ∉ cellsE} → Spin.Label V) =>
        ‖fullHoleAmp cell (joinSpinLabels cellsE p.1 p.2) φ X‖ ^ 2)
      ((Body.allMeasure V {c : ι // c ∈ cellsE}).prod
        (Body.allMeasure V {c : ι // c ∉ cellsE})) :=
    mp.integrable_comp_of_integrable hint_all
  have heq_prod :
      (∫ p, ‖fullHoleAmp cell (joinSpinLabels cellsE p.1 p.2) φ X‖ ^ 2
        ∂(Body.allMeasure V {c : ι // c ∈ cellsE}).prod
          (Body.allMeasure V {c : ι // c ∉ cellsE})) =
      Spin.sqn (toHoleCfg X φ) :=
    (mp.integral_comp' (fun ω => ‖Body.ampl cell X ω (toHoleCfg X φ)‖ ^ 2)).trans heq_all
  have hfib : ∀ ω_E,
      (∫ ω_I, ‖fullHoleAmp cell (joinSpinLabels cellsE ω_E ω_I) φ X‖ ^ 2
        ∂Body.allMeasure V {c : ι // c ∉ cellsE}) =
      ∑ τ_I : Spin.Cfg V, ‖locHoleAmp cell E cellsE ω_E φ τ_I X‖ ^ 2 :=
    fun ω_E => (integral_fullHoleAmp_sq_omegaI hE ω_E φ X).2
  refine ⟨?_, ?_⟩
  · exact hint_prod.integral_prod_left.congr (Filter.Eventually.of_forall hfib)
  · rw [← heq_prod, integral_prod _ hint_prod]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω_E => (hfib ω_E).symm)

/-- Integrating the off-diagonal hole-amplitude product over `ω_I` for `x, y ∈ E`
recovers the `E`-localized hole-amplitude inner product summed over `τ_I`. -/
theorem integral_fullHoleAmp_amp_omegaI {cell : V → ι} {E : Finset V} {cellsE : Finset ι}
    (hE : ∀ z : V, z ∈ E ↔ cell z ∈ cellsE) (sg : V → V → ℝ)
    (ω_E : {c : ι // c ∈ cellsE} → Spin.Label V) (φ : Amp V)
    (Xhat : Finset V) {x y : V} (hx : x ∈ E) (hy : y ∈ E) :
    Integrable (fun ω_I =>
      Body.amp sg (fullHoleAmp cell (joinSpinLabels cellsE ω_E ω_I) φ) Xhat x *
        conj (Body.amp sg (fullHoleAmp cell (joinSpinLabels cellsE ω_E ω_I) φ) Xhat y))
      (Body.allMeasure V {c : ι // c ∉ cellsE}) ∧
    (∫ ω_I,
        Body.amp sg (fullHoleAmp cell (joinSpinLabels cellsE ω_E ω_I) φ) Xhat x *
          conj (Body.amp sg (fullHoleAmp cell (joinSpinLabels cellsE ω_E ω_I) φ) Xhat y)
        ∂Body.allMeasure V {c : ι // c ∉ cellsE}) =
      ∑ τ_I : Spin.Cfg V,
        Body.amp sg (locHoleAmp cell E cellsE ω_E φ τ_I) Xhat x *
          conj (Body.amp sg (locHoleAmp cell E cellsE ω_E φ τ_I) Xhat y) := by
  by_cases hxX : x ∈ Xhat
  · simp [Body.amp, hxX]
  by_cases hyX : y ∈ Xhat
  · simp [Body.amp, hyX]
  let X₁ := insert x Xhat
  let X₂ := insert y Xhat
  have hX₁ : X₁ \ E = Xhat \ E := by
    ext z; simp only [X₁, Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hz, hzE⟩
      · exact absurd hx hzE
      · exact ⟨hz, hzE⟩
    · rintro ⟨hz, hzE⟩; exact ⟨Or.inr hz, hzE⟩
  have hX₂ : X₂ \ E = Xhat \ E := by
    ext z; simp only [X₂, Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hz, hzE⟩
      · exact absurd hy hzE
      · exact ⟨hz, hzE⟩
    · rintro ⟨hz, hzE⟩; exact ⟨Or.inr hz, hzE⟩
  let Φ₁ := fun τ_I => locHoleAmp cell E cellsE ω_E φ τ_I X₁
  let Φ₂ := fun τ_I => locHoleAmp cell E cellsE ω_E φ τ_I X₂
  have hd₁ : Body.Dummy (E ∪ Xhat) Φ₁ := by
    have heu : E ∪ X₁ = E ∪ Xhat := by
      ext z; simp only [X₁, Finset.mem_union, Finset.mem_insert]
      exact ⟨fun h => h.elim Or.inl (fun h2 => h2.elim (fun hzx => Or.inl (hzx ▸ hx)) Or.inr),
        fun h => h.elim Or.inl (fun h2 => Or.inr (Or.inr h2))⟩
    rw [← heu]; exact dummy_locHoleAmp cell E cellsE ω_E φ X₁
  have hd₂ : Body.Dummy (E ∪ Xhat) Φ₂ := by
    have heu : E ∪ X₂ = E ∪ Xhat := by
      ext z; simp only [X₂, Finset.mem_union, Finset.mem_insert]
      exact ⟨fun h => h.elim Or.inl (fun h2 => h2.elim (fun hzy => Or.inl (hzy ▸ hy)) Or.inr),
        fun h => h.elim Or.inl (fun h2 => Or.inr (Or.inr h2))⟩
    rw [← heu]; exact dummy_locHoleAmp cell E cellsE ω_E φ X₂
  obtain ⟨hint, heq⟩ := integral_ampl_cellsI_inner hE Xhat hd₁ hd₂
  let c_sgn : ℂ := (((∏ z ∈ Xhat, sg z x) * (∏ z ∈ Xhat, sg z y) : ℝ) : ℂ)
  have hfun : (fun ω_I =>
      Body.amp sg (fullHoleAmp cell (joinSpinLabels cellsE ω_E ω_I) φ) Xhat x *
        conj (Body.amp sg (fullHoleAmp cell (joinSpinLabels cellsE ω_E ω_I) φ) Xhat y)) =
      fun ω_I => c_sgn *
        ((∑ τ_I : Spin.Cfg V,
            conj (∏ c : {c : ι // c ∉ cellsE},
              Spin.cellVec (Body.cellSites cell Xhat c.1) (ω_I c) τ_I) * Φ₁ τ_I) *
          conj (∑ τ_I : Spin.Cfg V,
            conj (∏ c : {c : ι // c ∉ cellsE},
              Spin.cellVec (Body.cellSites cell Xhat c.1) (ω_I c) τ_I) * Φ₂ τ_I)) := by
    funext ω_I
    simp only [Body.amp, hxX, hyX, ↓reduceIte, smul_eq_mul, map_mul, Complex.conj_ofReal,
      c_sgn, Complex.ofReal_mul]
    rw [← fullHoleAmp_factor hE ω_E ω_I φ hX₁, ← fullHoleAmp_factor hE ω_E ω_I φ hX₂]
    ring
  rw [hfun]
  refine ⟨hint.const_mul c_sgn, ?_⟩
  rw [integral_const_mul, heq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ_I _ => ?_
  simp only [Body.amp, hxX, hyX, ↓reduceIte, smul_eq_mul, map_mul, Complex.conj_ofReal,
    c_sgn, Complex.ofReal_mul, Φ₁, Φ₂, X₁, X₂]
  ring

end SpinConditioning

/-! ## Section 3: Factorization and conditioning of commuting cell exchange measurements -/

section ReadingConditioning

/-- Combine reading outcomes on `{i // p i}` and `{i // ¬p i}` into `I → ZMod N`. -/
def joinReadings {I : Type*} {N : ℕ} (p : I → Prop) [DecidablePred p]
    (s_E : {i : I // p i} → ZMod N) (s_I : {i : I // ¬p i} → ZMod N) : I → ZMod N :=
  fun i => if hi : p i then s_E ⟨i, hi⟩ else s_I ⟨i, hi⟩

/-- Equiv splitting `I → ZMod N` along `p : I → Prop`. -/
def splitReadingsEquiv {I : Type*} {N : ℕ} (p : I → Prop) [DecidablePred p] :
    (({i : I // p i} → ZMod N) × ({i : I // ¬p i} → ZMod N)) ≃ (I → ZMod N) where
  toFun q := joinReadings p q.1 q.2
  invFun s := (fun i => s i.1, fun j => s j.1)
  left_inv q := by
    ext i <;> simp [joinReadings, i.2]
  right_inv s := by
    funext i; by_cases hi : p i <;> simp [joinReadings, hi]

@[simp]
lemma joinReadings_of_pos {I : Type*} {N : ℕ} (p : I → Prop) [DecidablePred p]
    (s_E : {i : I // p i} → ZMod N) (s_I : {i : I // ¬p i} → ZMod N)
    {i : I} (hi : p i) :
    joinReadings p s_E s_I i = s_E ⟨i, hi⟩ := dite_eq_left hi

@[simp]
lemma joinReadings_of_neg {I : Type*} {N : ℕ} (p : I → Prop) [DecidablePred p]
    (s_E : {i : I // p i} → ZMod N) (s_I : {i : I // ¬p i} → ZMod N)
    {i : I} (hi : ¬p i) :
    joinReadings p s_E s_I i = s_I ⟨i, hi⟩ := dite_eq_right hi

/-- Exact factorization `meas A (joinReadings p s_E s_I) ψ = meas A_I s_I (meas A_E s_E ψ)`
of joint commuting measurements across complementary subsets of measured operators. -/
theorem meas_joinReadings {N : ℕ} [NeZero N] {I : Type*} [Fintype I] [DecidableEq I]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (p : I → Prop) [DecidablePred p] (A : I → H →L[ℂ] H)
    (hcomm : ∀ (i : {i : I // p i}) (j : {i : I // ¬p i}), Commute (A i.1) (A j.1))
    (s_E : {i : I // p i} → ZMod N) (s_I : {i : I // ¬p i} → ZMod N) (ψ : H) :
    Measurement.meas A (joinReadings p s_E s_I) ψ =
      Measurement.meas (fun j : {i : I // ¬p i} => A j.1) s_I
        (Measurement.meas (fun i : {i : I // p i} => A i.1) s_E ψ) := by
  let I₁ := {i : I // p i}
  let I₂ := {i : I // ¬p i}
  let A₁ : I₁ → H →L[ℂ] H := fun i => A i.1
  let A₂ : I₂ → H →L[ℂ] H := fun j => A j.1
  have hcard : Fintype.card I = Fintype.card I₁ + Fintype.card I₂ := by
    rw [← Fintype.card_sum]
    exact (Fintype.card_congr (Equiv.sumCompl p)).symm
  have hN_pos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hnorm_fac : ((Real.sqrt ((N : ℝ) ^ Fintype.card I))⁻¹ : ℝ) =
      (Real.sqrt ((N : ℝ) ^ Fintype.card I₂))⁻¹ *
        (Real.sqrt ((N : ℝ) ^ Fintype.card I₁))⁻¹ := by
    rw [hcard, add_comm (Fintype.card I₁), pow_add, Real.sqrt_mul (pow_nonneg hN_pos _), mul_inv]
  have hwt : ∀ (a₁ : I₁ → ZMod N) (a₂ : I₂ → ZMod N),
      Measurement.wt (joinReadings p a₁ a₂) = Measurement.wt a₁ * Measurement.wt a₂ := by
    intro a₁ a₂
    unfold Measurement.wt
    rw [← Equiv.prod_comp (Equiv.sumCompl p), Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => by simp [Equiv.sumCompl, i.2]
    · refine Finset.prod_congr rfl fun j _ => by simp [Equiv.sumCompl, j.2]
  have hphase : ∀ (a₁ : I₁ → ZMod N) (a₂ : I₂ → ZMod N),
      Measurement.phase (joinReadings p s_E s_I) (-(joinReadings p a₁ a₂)) =
        Measurement.phase s_E (-a₁) * Measurement.phase s_I (-a₂) := by
    intro a₁ a₂
    unfold Measurement.phase
    have hsum : (∑ i : I, joinReadings p s_E s_I i * (-(joinReadings p a₁ a₂)) i) =
        (∑ i : I₁, s_E i * (-a₁) i) + (∑ j : I₂, s_I j * (-a₂) j) := by
      rw [← Equiv.sum_comp (Equiv.sumCompl p), Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by simp [Equiv.sumCompl, i.2]
      · refine Finset.sum_congr rfl fun j _ => by simp [Equiv.sumCompl, j.2]
    rw [hsum, AddChar.map_add_eq_mul]
  have hgen : ∀ (a₁ : I₁ → ZMod N) (a₂ : I₂ → ZMod N),
      Measurement.gen A (joinReadings p a₁ a₂) =
        Measurement.gen A₂ a₂ + Measurement.gen A₁ a₁ := by
    intro a₁ a₂
    unfold Measurement.gen
    rw [add_comm, ← Equiv.sum_comp (Equiv.sumCompl p), Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by simp [Equiv.sumCompl, A₁, i.2]
    · refine Finset.sum_congr rfl fun j _ => by simp [Equiv.sumCompl, A₂, j.2]
  have hexp : ∀ (a₁ : I₁ → ZMod N) (a₂ : I₂ → ZMod N),
      Measurement.expI (Measurement.gen A (joinReadings p a₁ a₂)) ψ =
        Measurement.expI (Measurement.gen A₂ a₂)
          (Measurement.expI (Measurement.gen A₁ a₁) ψ) := by
    intro a₁ a₂
    have hc : Commute (Measurement.gen A₂ a₂) (Measurement.gen A₁ a₁) :=
      Commute.sum_left _ _ _ fun j _ => Commute.sum_right _ _ _ fun i _ =>
        ((hcomm i j).symm.smul_left _).smul_right _
    rw [hgen a₁ a₂, Measurement.expI_add hc]
    rfl
  unfold Measurement.meas Measurement.four
  dsimp only
  let term : (I → ZMod N) → H := fun a =>
    Measurement.phase (joinReadings p s_E s_I) (-a) •
      ((Measurement.wt a : ℂ) • Measurement.expI (Measurement.gen A a) ψ)
  have hsum_a : (∑ a : I → ZMod N, term a) =
      ∑ a₂ : I₂ → ZMod N, ∑ a₁ : I₁ → ZMod N, term (joinReadings p a₁ a₂) := by
    refine (Fintype.sum_equiv (splitReadingsEquiv (I := I) (N := N) p).symm
      term (fun x => term (joinReadings p x.1 x.2))
      (fun a => congrArg term ((splitReadingsEquiv (I := I) (N := N) p).right_inv a).symm)).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  change (((Real.sqrt ((N : ℝ) ^ Fintype.card I))⁻¹ : ℝ) : ℂ) • (∑ a : I → ZMod N, term a) = _
  rw [hsum_a, hnorm_fac, Complex.ofReal_mul, mul_smul, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  rw [Finset.smul_sum, (Measurement.expI (Measurement.gen A₂ a₂)).map_smul,
    _root_.map_sum (Measurement.expI (Measurement.gen A₂ a₂)),
    Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  dsimp only [term]
  rw [hphase a₁ a₂, hwt a₁ a₂, hexp a₁ a₂,
    (Measurement.expI (Measurement.gen A₂ a₂)).map_smul,
    (Measurement.expI (Measurement.gen A₂ a₂)).map_smul]
  simp only [Complex.ofReal_mul, smul_smul]
  congr 1; ring

/-! ### Bounded `E`-correlation operator on `Amp V` commuting with `I`-cell exchange -/

section LocCorrOp

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- Operator on `Amp V` whose expectation `⟪locCorrOp ... φ, φ⟫_ℂ` equals
`∑_{τ_I} locHoleAmp ... X₁ * conj (locHoleAmp ... X₂)` when `X₁ \ E = X₂ \ E`. -/
def locCorrOp (cell : V → ι) (E : Finset V) (cellsE : Finset ι)
    (ω_E : {c : ι // c ∈ cellsE} → Spin.Label V) (X₁ X₂ : Finset V) :
    Amp V →L[ℂ] Amp V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ => WithLp.toLp 2 fun η₁ =>
        if holes η₁ = X₁ then
          ∑ η₂ : TJConf V,
            if holes η₂ = X₂ ∧ (∀ z, z ∉ E → η₁ z = η₂ z) then
              vecE cell cellsE X₁ ω_E (cfgOf η₁) *
                conj (vecE cell cellsE X₂ ω_E (cfgOf η₂)) * φ η₂
            else 0
        else 0
      map_add' := fun φ χ => by
        ext η₁
        by_cases h₁ : holes η₁ = X₁
        · simp only [PiLp.add_apply, h₁, ↓reduceIte, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun η₂ _ => ?_
          split_ifs
          · ring
          · simp
        · simp [h₁]
      map_smul' := fun c φ => by
        ext η₁
        by_cases h₁ : holes η₁ = X₁
        · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
            h₁, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun η₂ _ => ?_
          split_ifs
          · ring
          · simp
        · simp [h₁] }

omit [Fintype ι] in
lemma inner_locCorrOp {cell : V → ι} {E : Finset V} {cellsE : Finset ι}
    (ω_E : {c : ι // c ∈ cellsE} → Spin.Label V)
    {X₁ X₂ : Finset V} (hX : X₁ \ E = X₂ \ E) (φ : Amp V) :
    ⟪locCorrOp cell E cellsE ω_E X₁ X₂ φ, φ⟫_ℂ =
      ∑ τ_I : Spin.Cfg V,
        locHoleAmp cell E cellsE ω_E φ τ_I X₁ *
          conj (locHoleAmp cell E cellsE ω_E φ τ_I X₂) := by
  let clrTJ : TJConf V → Spin.Cfg V := fun η z => if z ∈ E then 0 else cfgOf η z
  have hsum_τ : ∀ (η₁ η₂ : TJConf V), holes η₁ = X₁ → holes η₂ = X₂ →
      (∑ τ_I : Spin.Cfg V,
        if (∀ z ∈ E, τ_I z = 0) ∧
            (∀ z, z ∉ E → cfgOf η₁ z = τ_I z) ∧
            (∀ z, z ∉ E → cfgOf η₂ z = τ_I z) then (1 : ℂ) else 0) =
      if ∀ z, z ∉ E → η₁ z = η₂ z then 1 else 0 := by
    intro η₁ η₂ h₁ h₂
    by_cases hag : ∀ z, z ∉ E → η₁ z = η₂ z
    · rw [ite_eq_left hag, Finset.sum_eq_single (clrTJ η₁)]
      · have hc : (∀ z ∈ E, clrTJ η₁ z = 0) ∧
            (∀ z, z ∉ E → cfgOf η₁ z = clrTJ η₁ z) ∧
            (∀ z, z ∉ E → cfgOf η₂ z = clrTJ η₁ z) :=
          ⟨fun z hz => by simp [clrTJ, hz],
           fun z hz => by simp [clrTJ, hz],
           fun z hz => by simp only [clrTJ, hz, ↓reduceIte, cfgOf]; rw [hag z hz]⟩
        rw [ite_eq_left hc]
      · intro τ_I _ hne
        refine ite_eq_right fun hc => hne (funext fun z => ?_)
        by_cases hz : z ∈ E
        · simp [clrTJ, hz, hc.1 z hz]
        · simp [clrTJ, hz, (hc.2.1 z hz).symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hag]
      refine Finset.sum_eq_zero fun τ_I _ => ite_eq_right fun hc => hag fun z hzE => ?_
      have hcfg : cfgOf η₁ z = cfgOf η₂ z := (hc.2.1 z hzE).trans (hc.2.2 z hzE).symm
      by_cases hz1 : z ∈ X₁
      · have hz2 : z ∈ X₂ :=
          (Finset.mem_sdiff.mp (hX ▸ Finset.mem_sdiff.mpr ⟨hz1, hzE⟩)).1
        have hmem1 : z ∈ holes η₁ := by rwa [h₁]
        have hmem2 : z ∈ holes η₂ := by rwa [h₂]
        have hn1 : η₁ z = none := (Finset.mem_filter.mp hmem1).2
        have hn2 : η₂ z = none := (Finset.mem_filter.mp hmem2).2
        rw [hn1, hn2]
      · have hz2 : z ∉ X₂ := fun h =>
          hz1 (Finset.mem_sdiff.mp (hX.symm ▸ Finset.mem_sdiff.mpr ⟨h, hzE⟩)).1
        have hn1 : η₁ z ≠ none := fun hn =>
          hz1 (by rw [← h₁]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hn⟩)
        have hn2 : η₂ z ≠ none := fun hn =>
          hz2 (by rw [← h₂]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hn⟩)
        cases h1z : η₁ z with
        | none => exact absurd h1z hn1
        | some b1 =>
          cases h2z : η₂ z with
          | none => exact absurd h2z hn2
          | some b2 =>
            simp only [cfgOf, h1z, h2z, Option.getD_some] at hcfg
            rw [hcfg]
  have hexp_amp : ∀ (X : Finset V) (τ_I : Spin.Cfg V),
      (∀ z ∈ E, τ_I z = 0) →
      (∑ σ : Spin.Cfg V,
        if ∀ z, z ∉ E → σ z = τ_I z then
          conj (vecE cell cellsE X ω_E σ) * toHoleCfg X φ σ
        else 0) =
      ∑ η : TJConf V,
        if holes η = X ∧ (∀ z, z ∉ E → cfgOf η z = τ_I z) then
          conj (vecE cell cellsE X ω_E (cfgOf η)) * φ η
        else 0 := by
    intro X τ_I _
    unfold toHoleCfg
    have hl : (∑ σ : Spin.Cfg V,
        if ∀ z, z ∉ E → σ z = τ_I z then
          conj (vecE cell cellsE X ω_E σ) * (if ∀ z ∈ X, σ z = 0 then φ (mkTJ X σ) else 0)
        else 0) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Spin.Cfg V =>
            (∀ z ∈ X, σ z = 0) ∧ (∀ z, z ∉ E → σ z = τ_I z)),
          conj (vecE cell cellsE X ω_E σ) * φ (mkTJ X σ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases h1 : ∀ z ∈ X, σ z = 0 <;> by_cases h2 : ∀ z, z ∉ E → σ z = τ_I z
      · rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left ⟨h1, h2⟩]
      · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.2]
      · rw [ite_eq_left h2, ite_eq_right h1, mul_zero, ite_eq_right fun h => h1 h.1]
      · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.2]
    rw [hl, ← Finset.sum_filter]
    refine Finset.sum_nbij' (mkTJ X) cfgOf ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      obtain ⟨hX0, hE_ag⟩ := (Finset.mem_filter.mp hσ).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, holes_mkTJ X σ,
        by rw [cfgOf_mkTJ hX0]; exact hE_ag⟩
    · intro η hη
      obtain ⟨hXh, hE_ag⟩ := (Finset.mem_filter.mp hη).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun z hz => cfgOf_eq_zero_of_mem_holes η (hXh ▸ hz), hE_ag⟩
    · intro σ hσ
      exact cfgOf_mkTJ (Finset.mem_filter.mp hσ).2.1
    · intro η hη
      rw [← (Finset.mem_filter.mp hη).2.1]
      exact mkTJ_holes_cfgOf η
    · intro σ hσ
      rw [cfgOf_mkTJ (Finset.mem_filter.mp hσ).2.1]
  have hrhs : (∑ τ_I : Spin.Cfg V,
      locHoleAmp cell E cellsE ω_E φ τ_I X₁ *
        conj (locHoleAmp cell E cellsE ω_E φ τ_I X₂)) =
      ∑ η₁ : TJConf V, ∑ η₂ : TJConf V,
        if holes η₁ = X₁ ∧ holes η₂ = X₂ ∧ (∀ z, z ∉ E → η₁ z = η₂ z) then
          (conj (vecE cell cellsE X₁ ω_E (cfgOf η₁)) * φ η₁) *
            conj (conj (vecE cell cellsE X₂ ω_E (cfgOf η₂)) * φ η₂)
        else 0 := by
    calc
      _ = ∑ τ_I : Spin.Cfg V, ∑ η₁ : TJConf V, ∑ η₂ : TJConf V,
            if (∀ z ∈ E, τ_I z = 0) ∧
                (holes η₁ = X₁ ∧ ∀ z, z ∉ E → cfgOf η₁ z = τ_I z) ∧
                (holes η₂ = X₂ ∧ ∀ z, z ∉ E → cfgOf η₂ z = τ_I z) then
              (conj (vecE cell cellsE X₁ ω_E (cfgOf η₁)) * φ η₁) *
                conj (conj (vecE cell cellsE X₂ ω_E (cfgOf η₂)) * φ η₂)
            else 0 := by
          refine Finset.sum_congr rfl fun τ_I _ => ?_
          unfold locHoleAmp
          by_cases hE0 : ∀ z ∈ E, τ_I z = 0
          · rw [ite_eq_left hE0, ite_eq_left hE0, hexp_amp X₁ τ_I hE0, hexp_amp X₂ τ_I hE0,
              map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun η₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun η₂ _ => ?_
            by_cases c1 : holes η₁ = X₁ ∧ ∀ z, z ∉ E → cfgOf η₁ z = τ_I z <;>
              by_cases c2 : holes η₂ = X₂ ∧ ∀ z, z ∉ E → cfgOf η₂ z = τ_I z
            · rw [ite_eq_left c1, ite_eq_left c2, ite_eq_left ⟨hE0, c1, c2⟩]
            · rw [ite_eq_right c2, map_zero, mul_zero, ite_eq_right fun h => c2 h.2.2]
            · rw [ite_eq_right c1, zero_mul, ite_eq_right fun h => c1 h.2.1]
            · rw [ite_eq_right c1, zero_mul, ite_eq_right fun h => c1 h.2.1]
          · rw [ite_eq_right hE0, zero_mul]
            refine (Finset.sum_eq_zero fun η₁ _ => Finset.sum_eq_zero fun η₂ _ => ?_).symm
            exact ite_eq_right fun h => hE0 h.1
      _ = ∑ η₁ : TJConf V, ∑ η₂ : TJConf V, ∑ τ_I : Spin.Cfg V,
            if (∀ z ∈ E, τ_I z = 0) ∧
                (holes η₁ = X₁ ∧ ∀ z, z ∉ E → cfgOf η₁ z = τ_I z) ∧
                (holes η₂ = X₂ ∧ ∀ z, z ∉ E → cfgOf η₂ z = τ_I z) then
              (conj (vecE cell cellsE X₁ ω_E (cfgOf η₁)) * φ η₁) *
                conj (conj (vecE cell cellsE X₂ ω_E (cfgOf η₂)) * φ η₂)
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun η₁ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun η₁ _ => Finset.sum_congr rfl fun η₂ _ => ?_
          by_cases h12 : holes η₁ = X₁ ∧ holes η₂ = X₂
          · have hfactor :
                (∑ τ_I : Spin.Cfg V,
                  if (∀ z ∈ E, τ_I z = 0) ∧
                      (holes η₁ = X₁ ∧ ∀ z, z ∉ E → cfgOf η₁ z = τ_I z) ∧
                      (holes η₂ = X₂ ∧ ∀ z, z ∉ E → cfgOf η₂ z = τ_I z) then
                    (conj (vecE cell cellsE X₁ ω_E (cfgOf η₁)) * φ η₁) *
                      conj (conj (vecE cell cellsE X₂ ω_E (cfgOf η₂)) * φ η₂)
                  else 0) =
                (∑ τ_I : Spin.Cfg V,
                  if (∀ z ∈ E, τ_I z = 0) ∧
                      (∀ z, z ∉ E → cfgOf η₁ z = τ_I z) ∧
                      (∀ z, z ∉ E → cfgOf η₂ z = τ_I z) then (1 : ℂ) else 0) *
                ((conj (vecE cell cellsE X₁ ω_E (cfgOf η₁)) * φ η₁) *
                  conj (conj (vecE cell cellsE X₂ ω_E (cfgOf η₂)) * φ η₂)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun τ_I _ => ?_
              by_cases hc : (∀ z ∈ E, τ_I z = 0) ∧
                  (∀ z, z ∉ E → cfgOf η₁ z = τ_I z) ∧
                  (∀ z, z ∉ E → cfgOf η₂ z = τ_I z)
              · rw [ite_eq_left ⟨hc.1, ⟨h12.1, hc.2.1⟩, ⟨h12.2, hc.2.2⟩⟩, ite_eq_left hc, one_mul]
              · rw [ite_eq_right fun h => hc ⟨h.1, h.2.1.2, h.2.2.2⟩, ite_eq_right hc, zero_mul]
            rw [hfactor, hsum_τ η₁ η₂ h12.1 h12.2]
            by_cases hag : ∀ z, z ∉ E → η₁ z = η₂ z
            · rw [ite_eq_left hag, ite_eq_left ⟨h12.1, h12.2, hag⟩, one_mul]
            · rw [ite_eq_right hag, ite_eq_right fun h => hag h.2.2, zero_mul]
          · rw [ite_eq_right fun h => h12 ⟨h.1, h.2.1⟩]
            exact Finset.sum_eq_zero fun τ_I _ => ite_eq_right fun h => h12 ⟨h.2.1.1, h.2.2.1⟩
  rw [hrhs, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun η₁ _ => ?_
  change ⟪(if holes η₁ = X₁ then _ else 0), φ η₁⟫_ℂ = _
  by_cases h₁ : holes η₁ = X₁
  · simp only [h₁, ↓reduceIte, RCLike.inner_apply, map_sum, Finset.mul_sum, true_and]
    refine Finset.sum_congr rfl fun η₂ _ => ?_
    by_cases h₂ : holes η₂ = X₂ ∧ ∀ z, z ∉ E → η₁ z = η₂ z
    · rw [ite_eq_left h₂, ite_eq_left h₂]
      simp only [map_mul, Complex.conj_conj]
      ring
    · rw [ite_eq_right h₂, ite_eq_right h₂, map_zero, mul_zero]
  · simp [h₁]

omit [Fintype ι] in
/-- `locCorrOp` commutes with every singlet projection `sing u v` on `I = Eᶜ`. -/
theorem locCorrOp_comm_sing {cell : V → ι} {E : Finset V} {cellsE : Finset ι}
    (hE : ∀ z : V, z ∈ E ↔ cell z ∈ cellsE)
    (ω_E : {c : ι // c ∈ cellsE} → Spin.Label V) (X₁ X₂ : Finset V)
    {u v : V} (hu : u ∉ E) (hv : v ∉ E) :
    Commute (locCorrOp cell E cellsE ω_E X₁ X₂) (Measurement.sing u v) := by
  ext φ η₁
  change locCorrOp cell E cellsE ω_E X₁ X₂ (Measurement.sing u v φ) η₁ =
    Measurement.sing u v (locCorrOp cell E cellsE ω_E X₁ X₂ φ) η₁
  have hholes_sw : ∀ η : TJConf V, η u ≠ none ∧ η v ≠ none →
      holes (swapAt u v η) = holes η := fun η huv => by
    ext z
    simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Measurement.sw_none_iff huv z
  have hcfg_sw_on_E : ∀ η : TJConf V, ∀ z ∈ E,
      cfgOf (swapAt u v η) z = cfgOf η z := fun η z hz => by
    have hzu : z ≠ u := fun h => hu (h ▸ hz)
    have hzv : z ≠ v := fun h => hv (h ▸ hz)
    simp [cfgOf, Measurement.sw_other hzu hzv]
  by_cases huv₁ : η₁ u ≠ none ∧ η₁ v ≠ none
  · have huv₁' : swapAt u v η₁ u ≠ none ∧ swapAt u v η₁ v ≠ none :=
      Measurement.occ_sw.mpr huv₁
    rw [Measurement.sing_apply, ite_eq_left huv₁]
    change (if holes η₁ = X₁ then _ else 0) =
      ((if holes η₁ = X₁ then _ else 0) - (if holes (swapAt u v η₁) = X₁ then _ else 0)) / 2
    rw [hholes_sw η₁ huv₁]
    by_cases h₁ : holes η₁ = X₁
    · simp only [h₁, ↓reduceIte]
      have hsub_sum :
          (∑ η₂ : TJConf V,
            if holes η₂ = X₂ ∧ (∀ z, z ∉ E → η₁ z = η₂ z) then
              vecE cell cellsE X₁ ω_E (cfgOf η₁) *
                conj (vecE cell cellsE X₂ ω_E (cfgOf η₂)) * Measurement.sing u v φ η₂
            else 0) =
          (∑ η₂ : TJConf V,
            if holes η₂ = X₂ ∧ (∀ z, z ∉ E → η₁ z = η₂ z) then
              vecE cell cellsE X₁ ω_E (cfgOf η₁) *
                conj (vecE cell cellsE X₂ ω_E (cfgOf η₂)) * (φ η₂ / 2)
            else 0) -
          (∑ η₂ : TJConf V,
            if holes η₂ = X₂ ∧ (∀ z, z ∉ E → η₁ z = η₂ z) then
              vecE cell cellsE X₁ ω_E (cfgOf η₁) *
                conj (vecE cell cellsE X₂ ω_E (cfgOf η₂)) * (φ (swapAt u v η₂) / 2)
            else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun η₂ _ => ?_
        by_cases hc : holes η₂ = X₂ ∧ (∀ z, z ∉ E → η₁ z = η₂ z)
        · have huv₂ : η₂ u ≠ none ∧ η₂ v ≠ none := by
            rw [← hc.2 u hu, ← hc.2 v hv]; exact huv₁
          rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc, Measurement.sing_apply,
            ite_eq_left huv₂]
          ring
        · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc, sub_zero]
      rw [hsub_sum, sub_div]
      congr 1
      · rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun η₂ _ => by split_ifs <;> ring
      · rw [Finset.sum_div, ← Measurement.sum_sw u v]
        refine Finset.sum_congr rfl fun η₂ _ => ?_
        rw [Measurement.sw_sw]
        have hiff : (holes (swapAt u v η₂) = X₂ ∧ ∀ z, z ∉ E → η₁ z = swapAt u v η₂ z) ↔
            (holes η₂ = X₂ ∧ ∀ z, z ∉ E → swapAt u v η₁ z = η₂ z) := by
          constructor
          · rintro ⟨hh2, hag⟩
            have huv₂' : swapAt u v η₂ u ≠ none ∧ swapAt u v η₂ v ≠ none := by
              rw [← hag u hu, ← hag v hv]; exact huv₁
            have huv₂ : η₂ u ≠ none ∧ η₂ v ≠ none := Measurement.occ_sw.mp huv₂'
            refine ⟨(hholes_sw η₂ huv₂).symm.trans hh2, fun z hz => ?_⟩
            by_cases hzu : z = u
            · subst hzu; simpa [Measurement.sw_left, Measurement.sw_right] using hag v hv
            by_cases hzv : z = v
            · subst hzv; simpa [Measurement.sw_left, Measurement.sw_right] using hag u hu
            simpa [Measurement.sw_other hzu hzv] using hag z hz
          · rintro ⟨hh2, hag⟩
            have huv₂ : η₂ u ≠ none ∧ η₂ v ≠ none := by
              rw [← hag u hu, ← hag v hv]; exact huv₁'
            refine ⟨(hholes_sw η₂ huv₂).trans hh2, fun z hz => ?_⟩
            by_cases hzu : z = u
            · subst hzu; simpa [Measurement.sw_left, Measurement.sw_right] using hag v hv
            by_cases hzv : z = v
            · subst hzv; simpa [Measurement.sw_left, Measurement.sw_right] using hag u hu
            simpa [Measurement.sw_other hzu hzv] using hag z hz
        by_cases hc : holes η₂ = X₂ ∧ ∀ z, z ∉ E → swapAt u v η₁ z = η₂ z
        · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc,
            vecE_agrees_on_E hE X₁ ω_E (hcfg_sw_on_E η₁),
            vecE_agrees_on_E hE X₂ ω_E (hcfg_sw_on_E η₂)]
          ring
        · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc, zero_div]
    · simp [h₁]
  · rw [Measurement.sing_apply, ite_eq_right huv₁]
    change (if holes η₁ = X₁ then _ else 0) = 0
    by_cases h₁ : holes η₁ = X₁
    · rw [ite_eq_left h₁]
      refine Finset.sum_eq_zero fun η₂ _ => ?_
      by_cases hc : holes η₂ = X₂ ∧ (∀ z, z ∉ E → η₁ z = η₂ z)
      · have huv₂ : ¬(η₂ u ≠ none ∧ η₂ v ≠ none) := by
          rw [← hc.2 u hu, ← hc.2 v hv]; exact huv₁
        rw [ite_eq_left hc, Measurement.sing_apply, ite_eq_right huv₂, mul_zero]
      · exact ite_eq_right hc
    · simp [h₁]

omit [Fintype ι] in
theorem locCorrOp_comm_exOp {cell : V → ι} {E : Finset V} {cellsE : Finset ι}
    (hE : ∀ z : V, z ∈ E ↔ cell z ∈ cellsE)
    (ω_E : {c : ι // c ∈ cellsE} → Spin.Label V) (X₁ X₂ : Finset V)
    {w : V → V → ℝ} (hw : ∀ u v, w u v ≠ 0 → u ∉ E ∧ v ∉ E) :
    Commute (locCorrOp cell E cellsE ω_E X₁ X₂) (Measurement.exOp w) := by
  unfold Measurement.exOp
  refine Commute.sum_right _ _ _ fun u _ => Commute.sum_right _ _ _ fun v _ => ?_
  by_cases h0 : w u v = 0
  · rw [h0, Complex.ofReal_zero, zero_smul ℂ (Measurement.sing u v)]
    exact Commute.zero_right _
  · obtain ⟨hu, hv⟩ := hw u v h0
    exact (locCorrOp_comm_sing hE ω_E X₁ X₂ hu hv).smul_right _

end LocCorrOp

end ReadingConditioning

/-! ## Section 4: Complete quantum spin-exchange measurement conditioning (`SpinMeasurementSetup`) -/

private lemma integrable_count_prod_zmod {N : ℕ} [NeZero N]
    {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {g : (I → ZMod N) × Ω → E'}
    (hg : ∀ s : I → ZMod N, Integrable (fun ω => g (s, ω)) ν) :
    Integrable g (Measure.count.prod ν) := by
  have hcnt : Countable I := Finite.to_countable
  have hsingle : ∀ a : I → ZMod N,
      MeasurableSet ({a} : Set (I → ZMod N)) := fun a => by
    have heq : ({a} : Set (I → ZMod N)) = ⋂ i : I, (fun s : I → ZMod N => s i) ⁻¹' {a i} := by
      ext s; simp [funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      (measurable_pi_apply i) (show MeasurableSet ({a i} : Set (ZMod N)) from trivial)
  have hδ : ∀ a : I → ZMod N,
      Integrable (fun s : I → ZMod N => if s = a then (1 : ℝ) else 0) Measure.count := fun a => by
    have hm : Measurable (fun s : I → ZMod N => if s = a then (1 : ℝ) else 0) :=
      Measurable.ite (hsingle a) measurable_const measurable_const
    exact Integrable.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun s => by split_ifs <;> norm_num)
  have hsum : Integrable
      (fun p : (I → ZMod N) × Ω =>
        ∑ a : I → ZMod N, (if p.1 = a then (1 : ℝ) else 0) • g (a, p.2))
      (Measure.count.prod ν) :=
    integrable_finsetSum _ fun a _ => (hδ a).smul_prod (hg a)
  refine hsum.congr (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro a _ ha; simp [ha.symm]
  · intro h; exact absurd (Finset.mem_univ p.1) h

/-- Physical data for the two-stage quantum measurement of Sections 8.2--8.3 and 12.1--12.2:
a cell partition such that E is a union of cells, local measurements on E and its
complement, a fermion sign rule and an initial projected state or ensemble. -/
structure SpinMeasurementSetup (d : Dim) (L : ℕ) [NeZero L] where
  ι : Type
  instFintypeCell : Fintype ι
  instDecidableEqCell : DecidableEq ι
  cell : Sites d L → ι
  E : Region d L
  cellsE : Finset ι
  mem_E_iff : ∀ x : Sites d L, x ∈ E ↔ cell x ∈ cellsE
  P₀ : Type
  instFintypeRead : Fintype P₀
  instDecidableEqRead : DecidableEq P₀
  cellOf : P₀ → ι
  N : ℕ
  instNeZeroN : NeZero N
  two_le_N : 2 ≤ N
  exterior : LocalReading E ({p : P₀ // cellOf p ∈ cellsE} → ZMod N)
  interior : LocalReading Eᶜ ({p : P₀ // cellOf p ∉ cellsE} → ZMod N)
  lowReading : P₀ → ZMod N → Prop
  instDecidableLow : ∀ p a, Decidable (lowReading p a)
  sign : SignRule (Sites d L)
  κ : Type
  instFintypeAux : Fintype κ
  ψ : κ → Amp (Sites d L)

attribute [instance] SpinMeasurementSetup.instFintypeCell
attribute [instance] SpinMeasurementSetup.instDecidableEqCell
attribute [instance] SpinMeasurementSetup.instFintypeRead
attribute [instance] SpinMeasurementSetup.instDecidableEqRead
attribute [instance] SpinMeasurementSetup.instNeZeroN
attribute [instance] SpinMeasurementSetup.instDecidableLow
attribute [instance] SpinMeasurementSetup.instFintypeAux

namespace SpinMeasurementSetup

variable {d : Dim} {L : ℕ} [NeZero L] (M : SpinMeasurementSetup d L)

/-- Exterior cell subtype `D ⊆ E`. -/
abbrev CellsE : Type := {c : M.ι // c ∈ M.cellsE}

/-- Interior cell subtype `D ⊆ I = Λ \ E`. -/
abbrev CellsI : Type := {c : M.ι // c ∉ M.cellsE}

/-- Read cells inside `E`. -/
abbrev ReadE : Type := {p : M.P₀ // M.cellOf p ∈ M.cellsE}

/-- Read cells inside `I = Λ \ E` (forgotten in Section 12.2). -/
abbrev ReadI : Type := {p : M.P₀ // M.cellOf p ∉ M.cellsE}

/-- Complete Section 12.1 label `σ = (s, ω)`. -/
abbrev FullLabel : Type :=
  (M.P₀ → ZMod M.N) × (M.ι → Spin.Label (Sites d L))

/-- `E`-localized Section 12.2 label `σ' = (s_E, ω_E)`. -/
abbrev LocLabel : Type :=
  (M.ReadE → ZMod M.N) × (M.CellsE → Spin.Label (Sites d L))

/-- Forgotten `I`-cell label `σ'' = (s_I, ω_I)`. -/
abbrev CompLabel : Type :=
  (M.ReadI → ZMod M.N) × (M.CellsI → Spin.Label (Sites d L))

/-- Reassemble `σ = (s, ω)` from `σ' = (s_E, ω_E)` and `σ'' = (s_I, ω_I)`. -/
def join (σ' : M.LocLabel) (σ'' : M.CompLabel) : M.FullLabel :=
  (joinReadings (fun p => M.cellOf p ∈ M.cellsE) σ'.1 σ''.1,
   joinSpinLabels M.cellsE σ'.2 σ''.2)

/-- Product measure on complete labels `σ = (s, ω)`. -/
def fullMeasure : Measure M.FullLabel :=
  Measure.count.prod (Body.allMeasure (Sites d L) M.ι)

/-- Product measure on `E`-localized labels `σ' = (s_E, ω_E)`. -/
def locMeasure : Measure M.LocLabel :=
  Measure.count.prod (Body.allMeasure (Sites d L) M.CellsE)

/-- Product measure on forgotten `I`-labels `σ'' = (s_I, ω_I)`. -/
def compMeasure : Measure M.CompLabel :=
  Measure.count.prod (Body.allMeasure (Sites d L) M.CellsI)

/-- Exterior reading, retaining the unobserved inner spins. -/
def postReadE (s_E : M.ReadE → ZMod M.N) (r : M.κ) : Amp (Sites d L) :=
  M.exterior.apply s_E (M.ψ r)

/-- Apply the inner reading after the exterior one. -/
def postRead (s : M.P₀ → ZMod M.N) (r : M.κ) : Amp (Sites d L) :=
  M.interior.apply (fun p => s p.1) (M.postReadE (fun p => s p.1) r)

lemma postRead_join (s_E : M.ReadE → ZMod M.N) (s_I : M.ReadI → ZMod M.N) (r : M.κ) :
    M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) s_E s_I) r =
      M.interior.apply s_I (M.postReadE s_E r) := by
  have he : (fun p : M.ReadE => joinReadings (fun i => M.cellOf i ∈ M.cellsE)
      s_E s_I p.1) = s_E := by funext p; simp [joinReadings,p.2]
  have hi : (fun p : M.ReadI => joinReadings (fun i => M.cellOf i ∈ M.cellsE)
      s_E s_I p.1) = s_I := by funext p; simp [joinReadings,p.2]
  rw [postRead,he,hi]

/-- Full multi-hole amplitude `f_σ(r, X)` of Section 12.1. -/
def fullAmp (σ : M.FullLabel) (r : M.κ) (X : Finset (Sites d L)) : ℂ :=
  fullHoleAmp M.cell σ.2 (M.postRead σ.1 r) X

/-- `E`-localized multi-hole amplitude `f_{σ'}((r, τ_I), X)` of Section 12.2. -/
def locAmp (σ' : M.LocLabel) (p : M.κ × Spin.Cfg (Sites d L)) (X : Finset (Sites d L)) : ℂ :=
  locHoleAmp M.cell M.E M.cellsE σ'.2 (M.postReadE σ'.1 p.1) p.2 X

/-- Probability weight `‖f_σ‖²` of complete label `σ`. -/
def fullWeight (σ : M.FullLabel) : ℝ :=
  holeWeight (M.fullAmp σ)

/-- Probability weight `‖f_{σ'}‖²` of `E`-localized label `σ'`. -/
def locWeight (σ' : M.LocLabel) : ℝ :=
  holeWeight (M.locAmp σ')

/-- Sitewise conjugated spinor field `χ̄_{D(x)}` of complete label `σ`. -/
def fullSpinor (ω : M.ι → Spin.Label (Sites d L)) (x : Sites d L) : Spinor :=
  conjDirVec (ω (M.cell x)).1

/-- Sitewise conjugated spinor field on `E` of `E`-localized label `σ'`. -/
def locSpinor (ω_E : M.CellsE → Spin.Label (Sites d L)) (x : Sites d L) : Spinor :=
  if hx : M.cell x ∈ M.cellsE then conjDirVec (ω_E ⟨M.cell x, hx⟩).1 else ![1, 0]

lemma fullSpinor_unit (ω : M.ι → Spin.Label (Sites d L)) (x : Sites d L) :
    ∑ i : Fin 2, ‖M.fullSpinor ω x i‖ ^ 2 = 1 :=
  conjDirVec_unit _

lemma locSpinor_unit (ω_E : M.CellsE → Spin.Label (Sites d L)) (x : Sites d L) :
    ∑ i : Fin 2, ‖M.locSpinor ω_E x i‖ ^ 2 = 1 := by
  unfold locSpinor
  split_ifs
  · exact conjDirVec_unit _
  · simp [Fin.sum_univ_two]

/-- Low-exchange region `Ω_σ` determined by the cell readings `s` (Section 12.1). -/
def fullOmega (s : M.P₀ → ZMod M.N) : Region d L :=
  Finset.univ.filter fun x => ∃ p : M.P₀, M.cellOf p = M.cell x ∧ M.lowReading p (s p)

/-- `E`-localized low-exchange region `Ω'_{σ'} = Ω_σ ∩ E` determined by `s_E` alone. -/
def locOmega (s_E : M.ReadE → ZMod M.N) : Region d L :=
  M.E.filter fun x => ∃ p : M.ReadE, M.cellOf p.1 = M.cell x ∧ M.lowReading p.1 (s_E p)

/-- Complete Section 12.1 one-body `Pair d L` (`0 ≤ Γ_σ ≤ P_σ` on `Λ`). -/
def fullPair (σ : M.FullLabel) : Pair d L :=
  pauliPair M.sign Finset.univ (M.fullSpinor σ.2) (M.fullSpinor_unit σ.2) (M.fullAmp σ)

/-- `E`-localized Section 12.2 one-body `Pair d L` (`0 ≤ Γ_{σ'} ≤ 1_E P_{σ'} 1_E`). -/
def locPair (σ' : M.LocLabel) : Pair d L :=
  pauliPair M.sign M.E (M.locSpinor σ'.2) (M.locSpinor_unit σ'.2) (M.locAmp σ')

@[simp] lemma fullPair_Ω (σ : M.FullLabel) : (M.fullPair σ).Ω = Finset.univ := rfl
@[simp] lemma locPair_Ω (σ' : M.LocLabel) : (M.locPair σ').Ω = M.E := rfl

lemma spinor_agree_on_E (σ' : M.LocLabel) (σ'' : M.CompLabel) {x : Sites d L} (hx : x ∈ M.E) :
    (M.fullPair (M.join σ' σ'')).χ x = (M.locPair σ').χ x := by
  have hxc : M.cell x ∈ M.cellsE := (M.mem_E_iff x).mp hx
  change M.fullSpinor (joinSpinLabels M.cellsE σ'.2 σ''.2) x = M.locSpinor σ'.2 x
  simp [fullSpinor, locSpinor, hxc]

lemma fullOmega_inter_E (σ' : M.LocLabel) (σ'' : M.CompLabel) :
    M.fullOmega (M.join σ' σ'').1 ∩ M.E = M.locOmega σ'.1 := by
  ext x
  unfold fullOmega locOmega
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨⟨_, p, hp, h⟩, hxE⟩
    have hpc : M.cellOf p ∈ M.cellsE := hp ▸ (M.mem_E_iff x).mp hxE
    refine ⟨hxE, ⟨p,hpc⟩, hp, ?_⟩
    simpa [join, hpc] using h
  · rintro ⟨hxE,p,hp,h⟩
    refine ⟨⟨Finset.mem_univ x, p.1, hp, ?_⟩, hxE⟩
    simpa [join, p.2] using h

private lemma sum_readI_locHoleAmp_sq (s_E : M.ReadE → ZMod M.N)
    (ω_E : M.CellsE → Spin.Label (Sites d L)) (r : M.κ) (X : Finset (Sites d L)) :
    (∑ s_I : M.ReadI → ZMod M.N, ∑ τ_I : Spin.Cfg (Sites d L),
        ‖locHoleAmp M.cell M.E M.cellsE ω_E
          (M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) s_E s_I) r) τ_I X‖ ^ 2) =
      ∑ τ_I : Spin.Cfg (Sites d L),
        ‖locHoleAmp M.cell M.E M.cellsE ω_E (M.postReadE s_E r) τ_I X‖ ^ 2 := by
  let S := locCorrOp M.cell M.E M.cellsE ω_E X X
  have hid := M.interior.preserves S (fun u hu v hv =>
    locCorrOp_comm_sing M.mem_E_iff ω_E X X (Finset.mem_compl.mp hu)
      (Finset.mem_compl.mp hv)) (M.postReadE s_E r)
  have hre := congrArg Complex.re hid
  have hval : ∀ φ : Amp (Sites d L),
      (⟪S φ, φ⟫_ℂ).re =
        ∑ τ_I : Spin.Cfg (Sites d L),
          ‖locHoleAmp M.cell M.E M.cellsE ω_E φ τ_I X‖ ^ 2 := fun φ => by
    rw [inner_locCorrOp ω_E rfl φ, Complex.re_sum]
    refine Finset.sum_congr rfl fun τ_I _ => ?_
    rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Complex.re_sum, hval] at hre
  refine (Finset.sum_congr rfl fun s_I _ => ?_).trans hre
  rw [postRead_join, ← hval]

/-- Marginal weight conservation: integrating `fullWeight (join σ' σ'')` over `σ''` gives
`locWeight σ'`. -/
theorem marginal_weight (σ' : M.LocLabel) :
    Integrable (fun σ'' : M.CompLabel => M.fullWeight (M.join σ' σ'')) M.compMeasure ∧
      (∫ σ'' : M.CompLabel, M.fullWeight (M.join σ' σ'') ∂M.compMeasure) = M.locWeight σ' := by
  have hslice : ∀ s_I : M.ReadI → ZMod M.N,
      Integrable (fun ω_I : M.CellsI → Spin.Label (Sites d L) =>
        M.fullWeight (M.join σ' (s_I, ω_I))) (Body.allMeasure (Sites d L) M.CellsI) ∧
      (∫ ω_I, M.fullWeight (M.join σ' (s_I, ω_I))
        ∂Body.allMeasure (Sites d L) M.CellsI) =
      ∑ r : M.κ, ∑ X : Finset (Sites d L), ∑ τ_I : Spin.Cfg (Sites d L),
        ‖locHoleAmp M.cell M.E M.cellsE σ'.2
          (M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) σ'.1 s_I) r) τ_I X‖ ^ 2 := by
    intro s_I
    unfold fullWeight holeWeight fullAmp join
    dsimp only
    have hint_rX := fun (r : M.κ) (X : Finset (Sites d L)) =>
      integral_fullHoleAmp_sq_omegaI M.mem_E_iff σ'.2
        (M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) σ'.1 s_I) r) X
    refine ⟨integrable_finsetSum _ fun r _ =>
      integrable_finsetSum _ fun X _ => (hint_rX r X).1, ?_⟩
    rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun X _ => (hint_rX r X).1]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum _ fun X _ => (hint_rX r X).1]
    exact Finset.sum_congr rfl fun X _ => (hint_rX r X).2
  have hint : Integrable (fun σ'' : M.CompLabel => M.fullWeight (M.join σ' σ'')) M.compMeasure :=
    integrable_count_prod_zmod fun s_I => (hslice s_I).1
  refine ⟨hint, ?_⟩
  unfold compMeasure
  rw [integral_prod _ hint, integral_count]
  refine (Finset.sum_congr rfl fun s_I _ => (hslice s_I).2).trans ?_
  calc
    (∑ s_I : M.ReadI → ZMod M.N, ∑ r : M.κ, ∑ X : Finset (Sites d L),
        ∑ τ_I : Spin.Cfg (Sites d L),
          ‖locHoleAmp M.cell M.E M.cellsE σ'.2
            (M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) σ'.1 s_I) r) τ_I X‖ ^ 2)
      = ∑ r : M.κ, ∑ X : Finset (Sites d L), ∑ s_I : M.ReadI → ZMod M.N,
          ∑ τ_I : Spin.Cfg (Sites d L),
            ‖locHoleAmp M.cell M.E M.cellsE σ'.2
              (M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) σ'.1 s_I) r) τ_I X‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ r : M.κ, ∑ X : Finset (Sites d L), ∑ τ_I : Spin.Cfg (Sites d L),
          ‖locHoleAmp M.cell M.E M.cellsE σ'.2 (M.postReadE σ'.1 r) τ_I X‖ ^ 2 :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun X _ =>
          M.sum_readI_locHoleAmp_sq σ'.1 σ'.2 r X
    _ = M.locWeight σ' := by
        unfold locWeight holeWeight locAmp
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_comm

/-- Total probability mass of `locWeight` equals `∑ r, ‖ψ r‖²`. -/
theorem integral_locWeight :
    Integrable M.locWeight M.locMeasure ∧
      (∫ σ' : M.LocLabel, M.locWeight σ' ∂M.locMeasure) = ∑ r : M.κ, ‖M.ψ r‖ ^ 2 := by
  have hslice : ∀ s_E : M.ReadE → ZMod M.N,
      Integrable (fun ω_E : M.CellsE → Spin.Label (Sites d L) => M.locWeight (s_E, ω_E))
        (Body.allMeasure (Sites d L) M.CellsE) ∧
      (∫ ω_E, M.locWeight (s_E, ω_E) ∂Body.allMeasure (Sites d L) M.CellsE) =
        ∑ r : M.κ, ‖M.postReadE s_E r‖ ^ 2 := by
    intro s_E
    have hrw : (fun ω_E : M.CellsE → Spin.Label (Sites d L) => M.locWeight (s_E, ω_E)) =
        fun ω_E => ∑ r : M.κ, ∑ X : Finset (Sites d L), ∑ τ_I : Spin.Cfg (Sites d L),
          ‖locHoleAmp M.cell M.E M.cellsE ω_E (M.postReadE s_E r) τ_I X‖ ^ 2 := by
      funext ω_E
      unfold locWeight holeWeight locAmp
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
    rw [hrw]
    have hint_rX := fun (r : M.κ) (X : Finset (Sites d L)) =>
      integral_locHoleAmp_sq_omegaE M.mem_E_iff (M.postReadE s_E r) X
    refine ⟨integrable_finsetSum _ fun r _ =>
      integrable_finsetSum _ fun X _ => (hint_rX r X).1, ?_⟩
    rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun X _ => (hint_rX r X).1]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum _ fun X _ => (hint_rX r X).1]
    calc
      (∑ X : Finset (Sites d L),
          ∫ ω_E, (∑ τ_I, ‖locHoleAmp M.cell M.E M.cellsE ω_E (M.postReadE s_E r) τ_I X‖ ^ 2)
            ∂Body.allMeasure (Sites d L) M.CellsE)
        = ∑ X : Finset (Sites d L), Spin.sqn (toHoleCfg X (M.postReadE s_E r)) :=
          Finset.sum_congr rfl fun X _ => (hint_rX r X).2
      _ = ‖M.postReadE s_E r‖ ^ 2 := sum_sqn_toHoleCfg (M.postReadE s_E r)
  have hint : Integrable M.locWeight M.locMeasure :=
    integrable_count_prod_zmod fun s_E => (hslice s_E).1
  refine ⟨hint, ?_⟩
  unfold locMeasure
  rw [integral_prod _ hint, integral_count]
  refine (Finset.sum_congr rfl fun s_E _ => (hslice s_E).2).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold postReadE
  exact M.exterior.norm_sq (M.ψ r)

/-- Tower law on `(locMeasure, compMeasure)` -> `fullMeasure` for any integrable observable `G`. -/
theorem integral_fullMeasure_eq_iterated {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [CompleteSpace E'] {G : M.FullLabel → E'}
    (hG : ∀ s : M.P₀ → ZMod M.N,
      Integrable (fun ω => G (s, ω)) (Body.allMeasure (Sites d L) M.ι)) :
    Integrable G M.fullMeasure ∧
      Integrable (fun σ' : M.LocLabel => ∫ σ'', G (M.join σ' σ'') ∂M.compMeasure) M.locMeasure ∧
      (∫ σ' : M.LocLabel, (∫ σ'', G (M.join σ' σ'') ∂M.compMeasure) ∂M.locMeasure) =
        ∫ σ : M.FullLabel, G σ ∂M.fullMeasure := by
  have mp := measurePreserving_joinSpinLabels (V := Sites d L) M.cellsE
  have hint_full : Integrable G M.fullMeasure := integrable_count_prod_zmod hG
  have hprod : ∀ (s_E : M.ReadE → ZMod M.N) (s_I : M.ReadI → ZMod M.N),
      Integrable (fun p : (M.CellsE → Spin.Label (Sites d L)) ×
          (M.CellsI → Spin.Label (Sites d L)) =>
        G (M.join (s_E, p.1) (s_I, p.2)))
      ((Body.allMeasure (Sites d L) M.CellsE).prod
        (Body.allMeasure (Sites d L) M.CellsI)) := fun s_E s_I =>
    mp.integrable_comp_of_integrable
      (hG (joinReadings (fun p => M.cellOf p ∈ M.cellsE) s_E s_I))
  have hae_sE : ∀ s_E : M.ReadE → ZMod M.N,
      ∀ᵐ ω_E ∂(Body.allMeasure (Sites d L) M.CellsE),
        ∀ s_I : M.ReadI → ZMod M.N,
          Integrable (fun ω_I => G (M.join (s_E, ω_E) (s_I, ω_I)))
            (Body.allMeasure (Sites d L) M.CellsI) := fun s_E => by
    rw [eventually_all]
    exact fun s_I => (hprod s_E s_I).prod_right_ae
  have hslice_loc : ∀ s_E : M.ReadE → ZMod M.N,
      Integrable (fun ω_E => ∫ σ'', G (M.join (s_E, ω_E) σ'') ∂M.compMeasure)
        (Body.allMeasure (Sites d L) M.CellsE) ∧
      (∫ ω_E, (∫ σ'', G (M.join (s_E, ω_E) σ'') ∂M.compMeasure)
        ∂Body.allMeasure (Sites d L) M.CellsE) =
      ∑ s_I : M.ReadI → ZMod M.N,
        ∫ ω, G (joinReadings (fun p => M.cellOf p ∈ M.cellsE) s_E s_I, ω)
          ∂Body.allMeasure (Sites d L) M.ι := by
    intro s_E
    have hsum_int : Integrable
        (fun ω_E => ∑ s_I : M.ReadI → ZMod M.N,
          ∫ ω_I, G (M.join (s_E, ω_E) (s_I, ω_I))
            ∂Body.allMeasure (Sites d L) M.CellsI)
        (Body.allMeasure (Sites d L) M.CellsE) :=
      integrable_finsetSum _ fun s_I _ => (hprod s_E s_I).integral_prod_left
    have hae_eq : (fun ω_E => ∑ s_I : M.ReadI → ZMod M.N,
          ∫ ω_I, G (M.join (s_E, ω_E) (s_I, ω_I))
            ∂Body.allMeasure (Sites d L) M.CellsI) =ᵐ[Body.allMeasure (Sites d L) M.CellsE]
        fun ω_E => ∫ σ'', G (M.join (s_E, ω_E) σ'') ∂M.compMeasure := by
      filter_upwards [hae_sE s_E] with ω_E hω
      unfold compMeasure
      rw [integral_prod _ (integrable_count_prod_zmod hω), integral_count]
    refine ⟨hsum_int.congr hae_eq, ?_⟩
    rw [← integral_congr_ae hae_eq,
      integral_finsetSum _ fun s_I _ => (hprod s_E s_I).integral_prod_left]
    refine Finset.sum_congr rfl fun s_I _ => ?_
    rw [← integral_prod _ (hprod s_E s_I)]
    exact mp.integral_comp' (fun ω =>
      G (joinReadings (fun p => M.cellOf p ∈ M.cellsE) s_E s_I, ω))
  have hint_loc : Integrable
      (fun σ' : M.LocLabel => ∫ σ'', G (M.join σ' σ'') ∂M.compMeasure) M.locMeasure :=
    integrable_count_prod_zmod fun s_E => (hslice_loc s_E).1
  refine ⟨hint_full, hint_loc, ?_⟩
  unfold locMeasure fullMeasure
  rw [integral_prod _ hint_loc, integral_count, integral_prod _ hint_full, integral_count]
  refine (Finset.sum_congr rfl fun s_E _ => (hslice_loc s_E).2).trans ?_
  let fRead : (M.P₀ → ZMod M.N) → E' := fun s =>
    ∫ ω, G (s, ω) ∂Body.allMeasure (Sites d L) M.ι
  change (∑ s_E : M.ReadE → ZMod M.N, ∑ s_I : M.ReadI → ZMod M.N,
    fRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) s_E s_I)) = ∑ s : M.P₀ → ZMod M.N, fRead s
  rw [← Equiv.sum_comp (splitReadingsEquiv (N := M.N) (fun p => M.cellOf p ∈ M.cellsE)) fRead,
    Fintype.sum_prod_type]
  rfl

/-- Conditional density-matrix identity on `E` (Section 12.2, lines 908--911):
for every `σ'` and every `i, j : Orb d L` with `i.1 ∈ E` and `j.1 ∈ E`,
`locWeight σ' * (locPair σ').Γ i j = ∫ σ'', fullWeight (join σ' σ'') * (fullPair (join σ' σ'')).Γ i j`. -/
theorem conditional_gamma_entry (σ' : M.LocLabel) {i j : Orb d L}
    (hi : i.1 ∈ M.E) (hj : j.1 ∈ M.E) :
    Integrable (fun σ'' : M.CompLabel =>
        ((M.fullWeight (M.join σ' σ'') : ℝ) : ℂ) * (M.fullPair (M.join σ' σ'')).Γ i j)
      M.compMeasure ∧
    (∫ σ'' : M.CompLabel,
        ((M.fullWeight (M.join σ' σ'') : ℝ) : ℂ) * (M.fullPair (M.join σ' σ'')).Γ i j
        ∂M.compMeasure) =
      ((M.locWeight σ' : ℝ) : ℂ) * (M.locPair σ').Γ i j := by
  have hunnorm_full : ∀ σ'' : M.CompLabel,
      ((M.fullWeight (M.join σ' σ'') : ℝ) : ℂ) * (M.fullPair (M.join σ' σ'')).Γ i j =
        unnormHoleGamma M.sign Finset.univ (M.fullSpinor (M.join σ' σ'').2)
          (M.fullAmp (M.join σ' σ'')) i j := fun σ'' => by
    have h := congrFun (congrFun (holeWeight_smul_pauliPair_Γ M.sign Finset.univ
      (M.fullSpinor (M.join σ' σ'').2) (M.fullSpinor_unit _) (M.fullAmp (M.join σ' σ''))) i) j
    simpa [fullPair, fullWeight] using h
  have hunnorm_loc :
      ((M.locWeight σ' : ℝ) : ℂ) * (M.locPair σ').Γ i j =
        unnormHoleGamma M.sign M.E (M.locSpinor σ'.2) (M.locAmp σ') i j := by
    have h := congrFun (congrFun (holeWeight_smul_pauliPair_Γ M.sign M.E
      (M.locSpinor σ'.2) (M.locSpinor_unit _) (M.locAmp σ')) i) j
    simpa [locPair, locWeight] using h
  simp_rw [hunnorm_full, hunnorm_loc]
  let c_spin : ℂ := M.locSpinor σ'.2 i.1 i.2 * conj (M.locSpinor σ'.2 j.1 j.2)
  have hspin_eq : ∀ σ'' : M.CompLabel,
      M.fullSpinor (M.join σ' σ'').2 i.1 i.2 *
        conj (M.fullSpinor (M.join σ' σ'').2 j.1 j.2) = c_spin := fun σ'' => by
    have h1 := congrFun (M.spinor_agree_on_E σ' σ'' hi) i.2
    have h2 := congrFun (M.spinor_agree_on_E σ' σ'' hj) j.2
    dsimp only [fullPair, locPair, pauliPair_χ] at h1 h2
    rw [h1, h2]
  have hslice : ∀ s_I : M.ReadI → ZMod M.N,
      Integrable (fun ω_I : M.CellsI → Spin.Label (Sites d L) =>
        unnormHoleGamma M.sign Finset.univ
          (M.fullSpinor (M.join σ' (s_I, ω_I)).2) (M.fullAmp (M.join σ' (s_I, ω_I))) i j)
        (Body.allMeasure (Sites d L) M.CellsI) ∧
      (∫ ω_I, unnormHoleGamma M.sign Finset.univ
          (M.fullSpinor (M.join σ' (s_I, ω_I)).2) (M.fullAmp (M.join σ' (s_I, ω_I))) i j
          ∂Body.allMeasure (Sites d L) M.CellsI) =
      (∑ r : M.κ, ∑ Xhat : Finset (Sites d L), ∑ τ_I : Spin.Cfg (Sites d L),
        Body.amp M.sign.sgn
          (locHoleAmp M.cell M.E M.cellsE σ'.2
            (M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) σ'.1 s_I) r) τ_I)
          Xhat i.1 *
        conj (Body.amp M.sign.sgn
          (locHoleAmp M.cell M.E M.cellsE σ'.2
            (M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) σ'.1 s_I) r) τ_I)
          Xhat j.1)) * c_spin := by
    intro s_I
    have hfun : (fun ω_I : M.CellsI → Spin.Label (Sites d L) =>
        unnormHoleGamma M.sign Finset.univ
          (M.fullSpinor (M.join σ' (s_I, ω_I)).2) (M.fullAmp (M.join σ' (s_I, ω_I))) i j) =
        fun ω_I =>
          (∑ r : M.κ, ∑ Xhat : Finset (Sites d L),
            Body.amp M.sign.sgn
              (fullHoleAmp M.cell (joinSpinLabels M.cellsE σ'.2 ω_I)
                (M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) σ'.1 s_I) r))
              Xhat i.1 *
            conj (Body.amp M.sign.sgn
              (fullHoleAmp M.cell (joinSpinLabels M.cellsE σ'.2 ω_I)
                (M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) σ'.1 s_I) r))
              Xhat j.1)) * c_spin := by
      funext ω_I
      have hsp := hspin_eq (s_I, ω_I)
      simp only [unnormHoleGamma, Matrix.of_apply, Finset.mem_univ, and_self, ↓reduceIte]
      rw [hsp]
      rfl
    rw [hfun]
    have hint_rX := fun (r : M.κ) (Xhat : Finset (Sites d L)) =>
      integral_fullHoleAmp_amp_omegaI M.mem_E_iff M.sign.sgn σ'.2
        (M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) σ'.1 s_I) r)
        Xhat hi hj
    have hsum_int : Integrable (fun ω_I =>
        ∑ r : M.κ, ∑ Xhat : Finset (Sites d L),
          Body.amp M.sign.sgn
            (fullHoleAmp M.cell (joinSpinLabels M.cellsE σ'.2 ω_I)
              (M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) σ'.1 s_I) r))
            Xhat i.1 *
          conj (Body.amp M.sign.sgn
            (fullHoleAmp M.cell (joinSpinLabels M.cellsE σ'.2 ω_I)
              (M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) σ'.1 s_I) r))
            Xhat j.1))
        (Body.allMeasure (Sites d L) M.CellsI) :=
      integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun Xhat _ => (hint_rX r Xhat).1
    refine ⟨hsum_int.mul_const c_spin, ?_⟩
    rw [integral_mul_const,
      integral_finsetSum _ fun r _ => integrable_finsetSum _ fun Xhat _ => (hint_rX r Xhat).1]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum _ fun Xhat _ => (hint_rX r Xhat).1]
    exact Finset.sum_congr rfl fun Xhat _ => (hint_rX r Xhat).2
  have hint : Integrable (fun σ'' : M.CompLabel =>
      unnormHoleGamma M.sign Finset.univ
        (M.fullSpinor (M.join σ' σ'').2) (M.fullAmp (M.join σ' σ'')) i j) M.compMeasure :=
    integrable_count_prod_zmod fun s_I => (hslice s_I).1
  refine ⟨hint, ?_⟩
  unfold compMeasure
  rw [integral_prod _ hint, integral_count]
  have hsum_slice :
      (∑ s_I : M.ReadI → ZMod M.N,
        ∫ ω_I, unnormHoleGamma M.sign Finset.univ
          (M.fullSpinor (M.join σ' (s_I, ω_I)).2) (M.fullAmp (M.join σ' (s_I, ω_I))) i j
          ∂Body.allMeasure (Sites d L) M.CellsI) =
      (∑ s_I : M.ReadI → ZMod M.N, ∑ r : M.κ, ∑ Xhat : Finset (Sites d L),
        ∑ τ_I : Spin.Cfg (Sites d L),
          Body.amp M.sign.sgn
            (locHoleAmp M.cell M.E M.cellsE σ'.2
              (M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) σ'.1 s_I) r) τ_I)
            Xhat i.1 *
          conj (Body.amp M.sign.sgn
            (locHoleAmp M.cell M.E M.cellsE σ'.2
              (M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) σ'.1 s_I) r) τ_I)
            Xhat j.1)) * c_spin := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s_I _ => (hslice s_I).2
  rw [hsum_slice]
  have hsum_sI : ∀ (r : M.κ) (Xhat : Finset (Sites d L)),
      (∑ s_I : M.ReadI → ZMod M.N, ∑ τ_I : Spin.Cfg (Sites d L),
        Body.amp M.sign.sgn
          (locHoleAmp M.cell M.E M.cellsE σ'.2
            (M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) σ'.1 s_I) r) τ_I)
          Xhat i.1 *
        conj (Body.amp M.sign.sgn
          (locHoleAmp M.cell M.E M.cellsE σ'.2
            (M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) σ'.1 s_I) r) τ_I)
          Xhat j.1)) =
      ∑ τ_I : Spin.Cfg (Sites d L),
        Body.amp M.sign.sgn
          (locHoleAmp M.cell M.E M.cellsE σ'.2 (M.postReadE σ'.1 r) τ_I) Xhat i.1 *
        conj (Body.amp M.sign.sgn
          (locHoleAmp M.cell M.E M.cellsE σ'.2 (M.postReadE σ'.1 r) τ_I) Xhat j.1) := by
    intro r Xhat
    by_cases hiX : i.1 ∈ Xhat
    · simp [Body.amp, hiX]
    by_cases hjX : j.1 ∈ Xhat
    · simp [Body.amp, hjX]
    let X₁ := insert i.1 Xhat
    let X₂ := insert j.1 Xhat
    have hX12 : X₁ \ M.E = X₂ \ M.E := by
      ext z; simp only [X₁, X₂, Finset.mem_sdiff, Finset.mem_insert]
      constructor <;> rintro ⟨rfl | hz, hzE⟩
      · exact absurd hi hzE
      · exact ⟨Or.inr hz, hzE⟩
      · exact absurd hj hzE
      · exact ⟨Or.inr hz, hzE⟩
    let S := locCorrOp M.cell M.E M.cellsE σ'.2 X₁ X₂
    have hid := M.interior.preserves S (fun u hu v hv =>
      locCorrOp_comm_sing M.mem_E_iff σ'.2 X₁ X₂ (Finset.mem_compl.mp hu)
        (Finset.mem_compl.mp hv)) (M.postReadE σ'.1 r)
    rw [inner_locCorrOp σ'.2 hX12] at hid
    let c_sgn : ℂ := (((∏ z ∈ Xhat, M.sign.sgn z i.1) *
      (∏ z ∈ Xhat, M.sign.sgn z j.1) : ℝ) : ℂ)
    have hamp_rw : ∀ φ : Amp (Sites d L),
        (∑ τ_I : Spin.Cfg (Sites d L),
          Body.amp M.sign.sgn (locHoleAmp M.cell M.E M.cellsE σ'.2 φ τ_I) Xhat i.1 *
            conj (Body.amp M.sign.sgn (locHoleAmp M.cell M.E M.cellsE σ'.2 φ τ_I) Xhat j.1)) =
        c_sgn * ∑ τ_I : Spin.Cfg (Sites d L),
          locHoleAmp M.cell M.E M.cellsE σ'.2 φ τ_I X₁ *
            conj (locHoleAmp M.cell M.E M.cellsE σ'.2 φ τ_I X₂) := fun φ => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ_I _ => ?_
      simp only [Body.amp, hiX, hjX, ↓reduceIte, smul_eq_mul, map_mul, Complex.conj_ofReal,
        c_sgn, Complex.ofReal_mul, X₁, X₂]
      ring
    rw [hamp_rw]
    have hlhs_rw :
        (∑ s_I : M.ReadI → ZMod M.N, ∑ τ_I : Spin.Cfg (Sites d L),
          Body.amp M.sign.sgn
            (locHoleAmp M.cell M.E M.cellsE σ'.2
              (M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) σ'.1 s_I) r) τ_I)
            Xhat i.1 *
          conj (Body.amp M.sign.sgn
            (locHoleAmp M.cell M.E M.cellsE σ'.2
              (M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) σ'.1 s_I) r) τ_I)
            Xhat j.1)) =
        c_sgn * ∑ s_I : M.ReadI → ZMod M.N,
          ⟪S (M.interior.apply s_I (M.postReadE σ'.1 r)),
            M.interior.apply s_I (M.postReadE σ'.1 r)⟫_ℂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s_I _ => ?_
      rw [postRead_join, hamp_rw, inner_locCorrOp σ'.2 hX12]
    rw [hlhs_rw, hid]
  have hlhs_sum :
      (∑ s_I : M.ReadI → ZMod M.N, ∑ r : M.κ, ∑ Xhat : Finset (Sites d L),
        ∑ τ_I : Spin.Cfg (Sites d L),
          Body.amp M.sign.sgn
            (locHoleAmp M.cell M.E M.cellsE σ'.2
              (M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) σ'.1 s_I) r) τ_I)
            Xhat i.1 *
          conj (Body.amp M.sign.sgn
            (locHoleAmp M.cell M.E M.cellsE σ'.2
              (M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) σ'.1 s_I) r) τ_I)
            Xhat j.1)) =
      ∑ p : M.κ × Spin.Cfg (Sites d L), ∑ Xhat : Finset (Sites d L),
        Body.amp M.sign.sgn (M.locAmp σ' p) Xhat i.1 *
          conj (Body.amp M.sign.sgn (M.locAmp σ' p) Xhat j.1) := by
    calc
      _ = ∑ r : M.κ, ∑ Xhat : Finset (Sites d L), ∑ s_I : M.ReadI → ZMod M.N,
            ∑ τ_I : Spin.Cfg (Sites d L),
              Body.amp M.sign.sgn
                (locHoleAmp M.cell M.E M.cellsE σ'.2
                  (M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) σ'.1 s_I) r) τ_I)
                Xhat i.1 *
              conj (Body.amp M.sign.sgn
                (locHoleAmp M.cell M.E M.cellsE σ'.2
                  (M.postRead (joinReadings (fun p => M.cellOf p ∈ M.cellsE) σ'.1 s_I) r) τ_I)
                Xhat j.1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ r : M.κ, ∑ Xhat : Finset (Sites d L), ∑ τ_I : Spin.Cfg (Sites d L),
            Body.amp M.sign.sgn
              (locHoleAmp M.cell M.E M.cellsE σ'.2 (M.postReadE σ'.1 r) τ_I) Xhat i.1 *
            conj (Body.amp M.sign.sgn
              (locHoleAmp M.cell M.E M.cellsE σ'.2 (M.postReadE σ'.1 r) τ_I) Xhat j.1) :=
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun Xhat _ => hsum_sI r Xhat
      _ = _ := by
          unfold locAmp
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
  rw [hlhs_sum]
  simp [unnormHoleGamma, hi, hj, c_spin]

/-- Block-matrix form of the conditional density-matrix identity on `B ∩ E`:
`(locWeight σ') • block (B ∩ E) (locPair σ').Γ = ∫ σ'', (fullWeight (join σ' σ'')) • block (B ∩ E) (fullPair (join σ' σ'')).Γ`. -/
theorem conditional_block_gamma (σ' : M.LocLabel) (B : Region d L) :
    (∀ i j : Orb d L,
      Integrable (fun σ'' : M.CompLabel =>
        (((M.fullWeight (M.join σ' σ'') : ℝ) : ℂ) •
          Pair.block (B ∩ M.E) (M.fullPair (M.join σ' σ'')).Γ) i j) M.compMeasure) ∧
    matrixIntegral M.compMeasure (fun σ'' : M.CompLabel =>
        ((M.fullWeight (M.join σ' σ'') : ℝ) : ℂ) •
          Pair.block (B ∩ M.E) (M.fullPair (M.join σ' σ'')).Γ) =
      ((M.locWeight σ' : ℝ) : ℂ) • Pair.block (B ∩ M.E) (M.locPair σ').Γ := by
  refine ⟨fun i j => ?_, ?_⟩
  · by_cases hij : i.1 ∈ B ∩ M.E ∧ j.1 ∈ B ∩ M.E
    · have hiE : i.1 ∈ M.E := (Finset.mem_inter.mp hij.1).2
      have hjE : j.1 ∈ M.E := (Finset.mem_inter.mp hij.2).2
      refine (M.conditional_gamma_entry σ' hiE hjE).1.congr
        (Filter.Eventually.of_forall fun σ'' => ?_)
      dsimp only [Pair.block, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [ite_eq_left hij]
    · have hzero : (fun σ'' : M.CompLabel =>
          (((M.fullWeight (M.join σ' σ'') : ℝ) : ℂ) •
            Pair.block (B ∩ M.E) (M.fullPair (M.join σ' σ'')).Γ) i j) = fun _ => 0 := by
        funext σ''
        dsimp only [Pair.block, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        rw [ite_eq_right hij, mul_zero]
      rw [hzero]
      exact integrable_zero _ _ _
  · ext i j
    dsimp only [matrixIntegral, Pair.block, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    by_cases hij : i.1 ∈ B ∩ M.E ∧ j.1 ∈ B ∩ M.E
    · have hiE : i.1 ∈ M.E := (Finset.mem_inter.mp hij.1).2
      have hjE : j.1 ∈ M.E := (Finset.mem_inter.mp hij.2).2
      simp_rw [ite_eq_left hij]
      exact (M.conditional_gamma_entry σ' hiE hjE).2
    · simp_rw [ite_eq_right hij, mul_zero]
      exact integral_zero _ _

/-- Concrete instantiation of `SpinMeasurementSetup` from `torCell l` and
`PhaseMeasure.torWt d.toNat L l` of `HubbardCoexistence.Phys.PhaseMeasure.Cells`. -/
def ofTorCells (l : ℕ) (cellsE : Finset (Fin d.toNat → Fin (L + 1)))
    (P₀ : Finset (Fin d.toNat → Fin (L + 1)))
    (N : ℕ) [NeZero N] (hN : 2 ≤ N) (τ₀ : ℝ)
    {κ : Type} [Fintype κ] (ψ : κ → Amp (Sites d L)) :
    SpinMeasurementSetup d L where
  ι := Fin d.toNat → Fin (L + 1)
  instFintypeCell := inferInstance
  instDecidableEqCell := inferInstance
  cell := torCell l
  E := Finset.univ.filter fun x => torCell l x ∈ cellsE
  cellsE := cellsE
  mem_E_iff x := by simp
  P₀ := {c : Fin d.toNat → Fin (L + 1) // c ∈ P₀}
  instFintypeRead := inferInstance
  instDecidableEqRead := inferInstance
  cellOf p := p.1
  N := N
  instNeZeroN := inferInstance
  two_le_N := hN
  exterior := LocalReading.phase hN _ (fun p => PhaseMeasure.torWt d.toNat L l p.1.1) (by
    intro p u v hw
    by_cases h : (torusGraph d.toNat L).Adj u v ∧ torCell l u = p.1.1 ∧ torCell l v = p.1.1
    · simp [h.2.1,h.2.2,p.2]
    · exact (hw (by simp [PhaseMeasure.torWt,h])).elim)
  interior := LocalReading.phase hN _ (fun p => PhaseMeasure.torWt d.toNat L l p.1.1) (by
    intro p u v hw
    by_cases h : (torusGraph d.toNat L).Adj u v ∧ torCell l u = p.1.1 ∧ torCell l v = p.1.1
    · simp [h.2.1,h.2.2,p.2]
    · exact (hw (by simp [PhaseMeasure.torWt,h])).elim)
  lowReading _ a := Measurement.readAngle a ≤ τ₀
  instDecidableLow _ _ := Classical.dec _
  sign := stdSign (Sites d L)
  κ := κ
  instFintypeAux := inferInstance
  ψ := ψ

end SpinMeasurementSetup

end WeakExchange
