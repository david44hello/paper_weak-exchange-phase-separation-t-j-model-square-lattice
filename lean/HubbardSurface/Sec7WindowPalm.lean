-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Sec7WindowComparison
public import HubbardSurface.Sec7Palm
import all HubbardFerro.Typical.Section41Front

/-!
# Centering a finite determinantal configuration at an occupied site

The correlations for a marked site and an ordered tuple of other sites are the
Schur complement correlations, including the vanishing terms for collisions.
-/

@[expose] public section
noncomputable section

namespace HubbardSurface.Sec7

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface.Sec1
open scoped BigOperators Matrix ComplexOrder ENNReal

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Indices of the occupied sites in a smaller window, excluding the marked site. -/
def otherIndices (o : V) (v : U ↪ V) (T : Finset V) : Finset U :=
  Finset.univ.filter fun j => v j ≠ o ∧ v j ∈ T

/-- Point configuration obtained from a finite subset and a location for each index. -/
def indexedConfig {d : ℕ} {ℓ : ℝ} (z : U → Cube d ℓ) (S : Finset U) : PointConfig d ℓ :=
  ⟨S.card, Quotient.mk (symSetoid (Cube d ℓ) S.card) fun i => z (S.equivFin.symm i).1⟩

private lemma det_inclusion (G : Matrix V V ℂ) (hG : G.PosSemidef)
    {n : ℕ} (x : Fin n → V) :
    (∑ T : Finset V, if Function.Injective x ∧ ∀ a, x a ∈ T
      then (quasiFreeWeights G hG T : ℂ) else 0) = (G.submatrix x x).det := by
  classical
  by_cases hi : Function.Injective x
  · let e : Fin n ↪ V := ⟨x, hi⟩
    have him : (G.submatrix x x).det.im = 0 :=
      (HubbardFerro.Assembly.posSemidef_det_bounds _ (hG.submatrix x)).2.1
    have he := congrArg Complex.ofReal (quasiFreeWeights_inclusion G hG e)
    rw [Complex.ofReal_sum] at he
    refine Eq.trans ?_ (he.trans (Complex.ext rfl him.symm))
    refine Finset.sum_congr rfl fun T _ => ?_
    simp [hi, e, apply_ite Complex.ofReal]
  · have hz : (G.submatrix x x).det = 0 := by
      unfold Function.Injective at hi
      push Not at hi
      obtain ⟨a, b, hab, hne⟩ := hi
      exact Matrix.det_zero_of_row_eq hne (funext fun j => by
        simp only [Matrix.submatrix_apply, hab])
    simp [hi, hz]

omit [Fintype V] [DecidableEq U] in
private lemma marked_inclusion_iff (o : V) (v : U ↪ V) (T : Finset V)
    {n : ℕ} (x : Fin n → U) :
    let y : Fin (n + 1) → V := Fin.cons o (fun a => v (x a))
    (o ∈ T ∧ Function.Injective x ∧ ∀ a, x a ∈ otherIndices o v T) ↔
      Function.Injective y ∧ ∀ a, y a ∈ T := by
  intro y
  have h0 : y 0 = o := rfl
  have hs (a : Fin n) : y a.succ = v (x a) := by simp [y]
  simp only [otherIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ho, hx, hv⟩
    constructor
    · intro a b hab
      cases a using Fin.cases <;> cases b using Fin.cases
      · rfl
      · rw [h0, hs] at hab
        exact False.elim ((hv _).1 hab.symm)
      · rw [hs, h0] at hab
        exact False.elim ((hv _).1 hab)
      · rw [hs, hs] at hab
        exact congrArg Fin.succ (hx (v.injective hab))
    · intro a
      cases a using Fin.cases with
      | zero => exact ho
      | succ a => rw [hs]; exact (hv a).2
  · rintro ⟨hy, ht⟩
    refine ⟨ht 0, ?_, fun a => ⟨?_, hs a ▸ ht a.succ⟩⟩
    · intro a b hab
      exact Fin.succ_injective _ (hy (by rw [hs, hs, hab]))
    · intro he
      exact Fin.succ_ne_zero a (hy (by rw [hs, he, h0]))

/-- Probability of the marked tuple, expressed by the reduced kernel in coordinates
relative to the mark. A factor `s` appears for each lattice site, including the mark. -/
theorem marked_tuple_det (d : Dim) (s : ℝ) (G : Matrix V V ℂ) (hG : G.PosSemidef)
    (o : V) (v : U ↪ V) {ℓ : ℝ} (z : U → Cube d.toNat ℓ)
    (pos : V → Fin d.toNat → ℝ) (hzero : pos o = 0) (hv : ∀ a, pos (v a) = (z a).1)
    (hkernel : ∀ a b, G a b = (s : ℂ) * fermiKernel d (kappaConst d) (pos a - pos b))
    {n : ℕ} (x : Fin n → U) :
    (∑ T : Finset V, if o ∈ T ∧ Function.Injective x ∧ ∀ a, x a ∈ otherIndices o v T
      then (quasiFreeWeights G hG T : ℂ) else 0) =
      ((s * rhoStarConst d : ℝ) : ℂ) * (s : ℂ) ^ n *
        (Matrix.of fun a b : Fin n => palmKernel d (z (x a)).1 (z (x b)).1).det := by
  let y : Fin (n + 1) → V := Fin.cons o (fun a => v (x a))
  let t : Fin (n + 1) → Fin d.toNat → ℝ :=
    Fin.cons (α := fun _ => Fin d.toNat → ℝ) 0 (fun a => (z (x a)).1)
  have ht (a) : pos (y a) = t a := by
    cases a using Fin.cases <;> simp [y, t, hzero, hv]
  have he : G.submatrix y y = (s : ℂ) •
      Matrix.of fun a b => fermiKernel d (kappaConst d) (t a - t b) := by
    ext a b
    simp only [Matrix.submatrix_apply, hkernel, ht, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
  refine Eq.trans ?_ ((det_inclusion G hG y).trans ?_)
  · refine Finset.sum_congr rfl fun T _ => ?_
    exact if_congr (marked_inclusion_iff o v T x) rfl rfl
  · rw [he, Matrix.det_smul, Fintype.card_fin, pow_succ, Complex.ofReal_mul,
      Sec7Palm.palmKernel_schur_det d n (fun a => (z (x a)).1)]
    have hne : (rhoStarConst d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rhoStarConst_pos d).ne'
    change (s : ℂ) ^ n * s * _ = s * (rhoStarConst d : ℂ) * (s : ℂ) ^ n *
      ((rhoStarConst d : ℂ)⁻¹ * (Matrix.of fun a b =>
        fermiKernel d (kappaConst d) (t a - t b)).det)
    field_simp

private lemma factorialSum_indexed {d n : ℕ} {ℓ : ℝ} (z : U → Cube d ℓ) (S : Finset U)
    (φ : (Fin n → Cube d ℓ) → ℂ) :
    factorialSum φ (indexedConfig z S) =
      ∑ x : Fin n → U, if Function.Injective x ∧ ∀ a, x a ∈ S then φ (z ∘ x) else 0 := by
  classical
  unfold factorialSum indexedConfig
  dsimp only
  let e := S.equivFin.symm
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun f _ a => (e (f a)).1)
    (fun f _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun _ _ h => f.injective (e.injective (Subtype.ext h)), fun a => (e (f a)).2⟩)
    (fun f _ g _ h => Function.Embedding.ext fun a => e.injective (Subtype.ext (congrFun h a)))
    ?_ (fun _ _ => rfl)
  intro x hx
  obtain ⟨hi, hmem⟩ := (Finset.mem_filter.mp hx).2
  refine ⟨⟨fun a => e.symm ⟨x a, hmem a⟩, fun _ _ h =>
    hi (congrArg Subtype.val (e.symm.injective h))⟩, Finset.mem_univ _, ?_⟩
  funext a
  exact congrArg Subtype.val (e.apply_symm_apply ⟨x a, hmem a⟩)

/-- Finite sum against the reduced kernel over all ordered tuples. -/
def palmGridMoment (d : Dim) {ℓ : ℝ} (s : ℝ) (z : U → Cube d.toNat ℓ)
    {n : ℕ} (φ : (Fin n → Cube d.toNat ℓ) → ℂ) : ℂ :=
  (s : ℂ) ^ n * ∑ x : Fin n → U, φ (z ∘ x) *
    (Matrix.of fun a b : Fin n => palmKernel d (z (x a)).1 (z (x b)).1).det

/-- The factorial moments after conditioning agree exactly with the grid sums.
The mark has probability `s * rhoStarConst d`. -/
lemma marked_factorialSum (d : Dim) (s : ℝ) (G : Matrix V V ℂ) (hG : G.PosSemidef)
    (o : V) (v : U ↪ V) {ℓ : ℝ} (z : U → Cube d.toNat ℓ)
    (pos : V → Fin d.toNat → ℝ) (hzero : pos o = 0) (hv : ∀ a, pos (v a) = (z a).1)
    (hkernel : ∀ a b, G a b = (s : ℂ) * fermiKernel d (kappaConst d) (pos a - pos b))
    {n : ℕ} (φ : (Fin n → Cube d.toNat ℓ) → ℂ) :
    (∑ T : Finset V, (if o ∈ T then (quasiFreeWeights G hG T : ℂ) else 0) *
      factorialSum φ (indexedConfig z (otherIndices o v T))) =
      ((s * rhoStarConst d : ℝ) : ℂ) * palmGridMoment d s z φ := by
  simp_rw [factorialSum_indexed, Finset.mul_sum]
  rw [Finset.sum_comm, palmGridMoment, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_left_comm _ (φ (z ∘ x)), ← marked_tuple_det d s G hG o v z pos hzero hv hkernel x,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases ho : o ∈ T
  · simp [ho, mul_ite, mul_comm]
  · simp [ho]

omit [DecidableEq U] in
/-- A moment bound with the scaled volume of the sampling grid as its only geometric
input. It is uniform in the order of the moment. -/
lemma palmGridMoment_one_le (d : Dim) {ℓ : ℝ} {s : ℝ} (hs : 0 ≤ s)
    (z : U → Cube d.toNat ℓ) (n : ℕ) :
    (palmGridMoment d s z (fun _ : Fin n → Cube d.toNat ℓ => (1 : ℂ))).re ≤
      (s * (Fintype.card U : ℝ) * rhoStarConst d) ^ n := by
  apply (Complex.re_le_norm _).trans
  rw [palmGridMoment, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
    mul_assoc, mul_pow, mul_pow]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (pow_nonneg hs _)
  calc
    _ ≤ ∑ _x : Fin n → U, (rhoStarConst d) ^ n := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [one_mul]
      exact (Sec7Palm.palmKernel_det_bounds d (fun a => (z (x a)).1)).2.2
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]

/-- A probability law with the factorial moments of the finite sampling grid. -/
def IsGridPalm (d : Dim) {ℓ : ℝ} (s : ℝ) (z : U → Cube d.toNat ℓ)
    (μ : ProbabilityMeasure (PointConfig d.toNat ℓ)) : Prop :=
  ∀ (n : ℕ) (φ : (Fin n → Cube d.toNat ℓ) → ℂ), Continuous φ →
    ∫ ξ, factorialSum φ ξ ∂(μ : Measure (PointConfig d.toNat ℓ)) =
      palmGridMoment d s z φ

omit [DecidableEq U] in
lemma IsGridPalm.factorial_le {d : Dim} {ℓ s : ℝ} {z : U → Cube d.toNat ℓ}
    {μ : ProbabilityMeasure (PointConfig d.toNat ℓ)} (hμ : IsGridPalm d s z μ)
    (hs : 0 ≤ s) (n : ℕ) :
    ∫ ξ, (ξ.1.descFactorial n : ℝ) ∂(μ : Measure (PointConfig d.toNat ℓ)) ≤
      (s * (Fintype.card U : ℝ) * rhoStarConst d) ^ n := by
  have he := hμ n (fun _ => 1) continuous_const
  have hh : (factorialSum (fun _ : Fin n → Cube d.toNat ℓ => (1 : ℂ))) =
      (fun ξ => ((ξ.1.descFactorial n : ℝ) : ℂ)) := by
    funext ξ
    rcases ξ with ⟨k, q⟩
    refine Quotient.inductionOn q fun x => ?_
    change (∑ _f : Fin n ↪ Fin k, (1 : ℂ)) = ((k.descFactorial n : ℝ) : ℂ)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Complex.ofReal_natCast]
  rw [hh] at he
  change ∫ ξ, ((ξ.1.descFactorial n : ℝ) : ℂ) ∂(μ : Measure (PointConfig d.toNat ℓ)) = _ at he
  refine le_trans ?_ (palmGridMoment_one_le d hs z n)
  rw [← he]
  exact le_of_eq ((Complex.ofReal_re _).symm.trans
    (congrArg Complex.re (integral_ofReal (μ := (μ : Measure (PointConfig d.toNat ℓ)))
      (f := fun ξ => (ξ.1.descFactorial n : ℝ)))).symm)

/-- Conditioning on a single occupied site produces the reduced grid law. Its
expectations are normalized by the exact occupation probability of the mark. -/
theorem marked_grid_law (d : Dim) {s : ℝ} (hs : 0 < s) (G : Matrix V V ℂ)
    (hG : G.PosSemidef) (hG1 : (1 - G).PosSemidef)
    (o : V) (v : U ↪ V) {ℓ : ℝ} (z : U → Cube d.toNat ℓ)
    (pos : V → Fin d.toNat → ℝ) (hzero : pos o = 0) (hv : ∀ a, pos (v a) = (z a).1)
    (hkernel : ∀ a b, G a b = (s : ℂ) * fermiKernel d (kappaConst d) (pos a - pos b)) :
    ∃ μ : ProbabilityMeasure (PointConfig d.toNat ℓ), IsGridPalm d s z μ ∧
      ∀ Φ : PointConfig d.toNat ℓ → ℝ, Continuous Φ →
        (∑ T : Finset V, (if o ∈ T then quasiFreeWeights G hG T else 0) *
          Φ (indexedConfig z (otherIndices o v T))) =
          s * rhoStarConst d * ∫ ξ, Φ ξ ∂(μ : Measure (PointConfig d.toNat ℓ)) := by
  let a := s * rhoStarConst d
  have ha : 0 < a := mul_pos hs (rhoStarConst_pos d)
  let q (T : Finset V) := if o ∈ T then quasiFreeWeights G hG T else 0
  have hsum : ∑ T, q T = a := by
    let x : Fin 1 ↪ V := ⟨fun _ => o, fun _ _ _ => Subsingleton.elim _ _⟩
    have h := quasiFreeWeights_inclusion G hG x
    rw [Matrix.det_fin_one, Matrix.of_apply, hkernel, sub_self,
      Sec7Palm.fermiKernel_zero_eq_rhoStar, ← Complex.ofReal_mul, Complex.ofReal_re] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun T _ => ?_
    exact if_congr ⟨fun ho _ => ho, fun hall => hall 0⟩ rfl rfl
  let w (T : Finset V) := a⁻¹ * q T
  let point (T : Finset V) := indexedConfig z (otherIndices o v T)
  have hw (T) : 0 ≤ w T := mul_nonneg (inv_nonneg.mpr ha.le) (by
    unfold q
    split_ifs
    · exact quasiFreeWeights_nonneg G hG hG1 T
    · exact le_rfl)
  have hw1 : ∑ T, w T = 1 := by
    unfold w
    rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ ha.ne']
  let μ : ProbabilityMeasure (PointConfig d.toNat ℓ) :=
    ⟨∑ T, ENNReal.ofReal (w T) • Measure.dirac (point T), by
      constructor
      rw [HubbardFerro.Assembly.finset_sum_measure_univ']
      simp_rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
        mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun T _ => hw T), hw1, ENNReal.ofReal_one]⟩
  have hInt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [SecondCountableTopology E]
      (F : PointConfig d.toNat ℓ → E) (hF : Continuous F) :
      ∫ ξ, F ξ ∂(μ : Measure (PointConfig d.toNat ℓ)) = ∑ T, w T • F (point T) :=
    HubbardFerro.Assembly.integral_finset_sum_dirac Finset.univ w (fun T _ => hw T)
      point F hF.stronglyMeasurable
  refine ⟨μ, ?_, ?_⟩
  · intro n φ hφ
    rw [hInt _ (HubbardFerro.Assembly.factorialSum_continuous φ hφ)]
    have h := marked_factorialSum d s G hG o v z pos hzero hv hkernel φ
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    apply mul_left_cancel₀ ha'
    refine Eq.trans ?_ h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      show a * w T = q T by unfold w; rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]]
    simp only [point, q, apply_ite Complex.ofReal, Complex.ofReal_zero]
  · intro Φ hΦ
    rw [hInt _ hΦ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    change q T * Φ (point T) = a * (w T * Φ (point T))
    unfold w
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

end HubbardSurface.Sec7
