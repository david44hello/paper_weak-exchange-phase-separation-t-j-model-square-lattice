-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Hooks
import all HubbardFerro.Total.Section3
import all HubbardFerro.Typical.Section41Front
import all HubbardFerro.Typical.Section41Mid
import all HubbardFerro.Typical.Section41Back

/-!
# Local occupation statistics for number-conserving mixed states

A diagonal change of phase preserves the distribution of the occupied set. After this
change, a bound on the one-particle impurity in a larger window controls the impurity
needed in the finite-mode comparison in Section 4.2 of the preceding paper.
-/

public section
noncomputable section
namespace HubbardSurface.Sec7

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardFerro.Assembly
open HubbardFerro.Holes (matTraceNorm)
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Rotate the phases in each pure component. The mixtures still have the same diagonal,
and all moments with unequal numbers of creation and annihilation operators vanish. -/
private lemma phase_mixture (ρ : Module.End ℂ (Fock V)) (hpos : ρ.IsPositive)
    (htr : LinearMap.trace ℂ _ ρ = 1) {h : ℕ} (hsec : LinearMap.range ρ ≤ electronSector V h)
    (v : V → ℂ) (hv : ∀ x, ‖v x‖ = 1) :
    ∃ σ : Module.End ℂ (Fock V), σ.IsPositive ∧ LinearMap.trace ℂ _ σ = 1 ∧
      (∀ S, basisProb σ S = basisProb ρ S) ∧
      (∀ x y, oneRDM σ x y = v x * star (v y) * oneRDM ρ x y) ∧
      (∀ {p q : ℕ}, p ≠ q → ∀ (a : Fin p → (V → ℂ)) (b : Fin q → (V → ℂ)),
        LinearMap.trace ℂ (Fock V) (modeCreProd a * modeAnnProdRev b * σ) = 0) := by
  obtain ⟨k, w, ψ, hw, _, hψ, hρ⟩ := HubbardFerro.Total.density_spectral_decomp hpos htr hsec
  let φ : Fin k → Fock V := fun i => WithLp.toLp 2 fun S => (∏ x ∈ S, v x) * ψ i S
  let σ := ∑ i, (w i : ℂ) • pureOp (φ i)
  have hphase := fun i => gauge_phase_pureOp (ψ i) v hv
  refine ⟨σ, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro a b
      simp only [σ, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg ((w i : ℂ) * ·) ((HubbardFerro.Total.pureOp_isPositive (φ i)).isSymmetric a b)
    · intro a
      change 0 ≤ (⟪σ a, a⟫_ℂ).re
      simp only [σ, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_smul_left,
        Complex.conj_ofReal, Complex.re_sum, Complex.re_ofReal_mul]
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (hw i) ((HubbardFerro.Total.pureOp_isPositive (φ i)).re_inner_nonneg_left a)
  · unfold σ
    rw [← htr, hρ, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, map_smul, show LinearMap.trace ℂ _ (pureOp (φ i)) = _ from (hphase i).2.2.1]
  · intro S
    rw [hρ]
    simp only [σ, basisProb, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
      inner_smul_right, Complex.re_sum, Complex.re_ofReal_mul]
    exact Finset.sum_congr rfl fun i _ => congrArg (w i * ·) ((hphase i).1 S)
  · intro x y
    rw [hρ]
    simp only [σ, oneRDM, Matrix.of_apply, Finset.mul_sum, mul_smul_comm, map_sum,
      map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (w i : ℂ) * oneRDM (pureOp (φ i)) x y =
      v x * star (v y) * ((w i : ℂ) * oneRDM (pureOp (ψ i)) x y)
    rw [show oneRDM (pureOp (φ i)) x y = _ from (hphase i).2.2.2 x y, mul_left_comm]
  · intro p q hpq a b
    simp only [σ, Finset.mul_sum, mul_smul_comm, map_sum, map_smul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [pureOp_numberConserving h (φ i) ((hphase i).2.1 h (hψ i).2) hpq a b, smul_zero]

omit [DecidableEq V] in
/-- The diagonal loss from squaring a compression is the squared norm of the
omitted part of its row. In particular the loss is nonnegative. -/
private lemma impurity_compression (A : Matrix V V ℂ) (hA : A.IsHermitian)
    (D : Finset V) (x : ↥D) :
    ((A - A * A) x.1 x.1).re ≤
      ((A.submatrix (fun i : ↥D => i.1) (fun i : ↥D => i.1) -
        A.submatrix (fun i : ↥D => i.1) (fun i : ↥D => i.1) *
        A.submatrix (fun i : ↥D => i.1) (fun i : ↥D => i.1)) x x).re := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply, Complex.sub_re,
    Complex.re_sum]
  refine sub_le_sub_left ?_ _
  rw [Finset.sum_coe_sort D (fun j => (A x.1 j * A j x.1).re)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D) fun j _ _ => by
    rw [← hA.apply j x.1, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
    positivity

/-- An orthonormal basis of the column space gives the finite set of modes needed in
the local comparison. This also covers a rank-deficient or zero matrix. -/
private lemma orthogonal_modes {J : Type*} [Fintype J] (B : Matrix V J ℂ) :
    ∃ (K : ℕ) (u : Fin K → V → ℂ), K ≤ Fintype.card J ∧
      (∀ r s, star (u r) ⬝ᵥ u s = if r = s then 1 else 0) ∧
      let P := ∑ r, Matrix.vecMulVec (u r) (star (u r))
      (1 - P)ᴴ = 1 - P ∧ (1 - P) * (1 - P) = 1 - P ∧ (1 - P) * B = 0 := by
  let col (j : J) : EuclideanSpace ℂ V := WithLp.toLp 2 (fun i => B i j)
  let E := Submodule.span ℂ (Set.range col)
  let K := Module.finrank ℂ E
  let b := stdOrthonormalBasis ℂ E
  let u (r : Fin K) : V → ℂ := (b r).val.ofLp
  let P := ∑ r, Matrix.vecMulVec (u r) (star (u r))
  have hdot (r : Fin K) (x : E) : star (u r) ⬝ᵥ x.val.ofLp = ⟪b r, x⟫_ℂ := by
    change _ = ⟪(b r).val, x.val⟫_ℂ
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hfix (x : E) : P *ᵥ x.val.ofLp = x.val.ofLp := by
    funext i
    have hr := congrArg (fun y : E => y.val i) (b.sum_repr x)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, OrthonormalBasis.repr_apply_apply] at hr
    unfold P
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) hr
    rw [Matrix.vecMulVec_mulVec, hdot]
    change u r i * _ = _ * u r i
    exact mul_comm _ _
  have hHerm : Pᴴ = P := by
    unfold P
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hidem : P * P = P := by
    conv_lhs => rhs; unfold P
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_vecMulVec, show P *ᵥ u r = u r from hfix (b r)]
  refine ⟨K, u, finrank_range_le_card col, ?_, ?_⟩
  · intro r s
    rw [show star (u r) ⬝ᵥ u s = _ from hdot r (b s)]
    exact orthonormal_iff_ite.mp b.orthonormal r s
  · change (1 - P)ᴴ = 1 - P ∧ (1 - P) * (1 - P) = 1 - P ∧ (1 - P) * B = 0
    refine ⟨by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hHerm], ?_, ?_⟩
    · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hidem, sub_self, sub_zero]
    · rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero]
      ext i j
      exact (congrFun (hfix ⟨col j, Submodule.subset_span (Set.mem_range_self j)⟩) i).symm

/-- Probabilities of the occupied set in the finite quasi-free state with covariance
`G`. The construction depends only on `G`, independently of the state being compared. -/
def quasiFreeWeights (G : Matrix V V ℂ) (hG : G.PosSemidef) (S : Finset V) : ℝ :=
  basisProb (qfState G hG) S

lemma quasiFreeWeights_nonneg (G : Matrix V V ℂ) (hG : G.PosSemidef)
    (hG1 : (1 - G).PosSemidef) (S : Finset V) : 0 ≤ quasiFreeWeights G hG S :=
  basisProb_nonneg (qfState_isPositive G hG hG1) S

lemma quasiFreeWeights_sum (G : Matrix V V ℂ) (hG : G.PosSemidef) :
    ∑ S, quasiFreeWeights G hG S = 1 :=
  sum_basisProb_eq_one (qfState_trace G hG)

lemma quasiFreeWeights_inclusion (G : Matrix V V ℂ) (hG : G.PosSemidef)
    {n : ℕ} (x : Fin n ↪ V) :
    (∑ S, if ∀ a, x a ∈ S then quasiFreeWeights G hG S else 0) =
      (Matrix.of fun a b : Fin n => G (x a) (x b)).det.re :=
  qfState_site_det G hG x

/-- Cost of comparing the first `k` modes in the finite CAR algebra. -/
@[expose] def modeCost (k : ℕ) : ℝ := 8 ^ k * (2 * (k.factorial : ℝ) * k + 1)

private lemma modeCost_mono : Monotone modeCost := by
  intro k m hkm
  unfold modeCost
  gcongr
  norm_num

private lemma mode_tail {J : Type*} [Fintype J] (B : Matrix V J ℂ)
    (Q G : Matrix V V ℂ) (hQ : Qᴴ = Q) (hQ2 : Q * Q = Q)
    (hQB : Q * B = 0) (hG : G.PosSemidef) :
    (Q * G).trace.re ≤ matTraceNorm (G - B * Bᴴ) := by
  have hb := re_trace_proj_mul_le_matTraceNorm
    (hG.isHermitian.sub (Matrix.posSemidef_self_mul_conjTranspose B).isHermitian) hQ hQ2
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, hQB, Matrix.zero_mul, sub_zero] at hb
  exact (le_abs_self _).trans hb

/-- Compare a mixed state with its quasi-free approximation using a finite-rank
approximation of the target only. Neither dimension enters the error separately. -/
private lemma compare_finite_modes (W : Finset V) (σ : Module.End ℂ (Fock V))
    (hpos : σ.IsPositive) (htr : LinearMap.trace ℂ _ σ = 1)
    (hnum : ∀ {p q : ℕ}, p ≠ q → ∀ (a : Fin p → (V → ℂ)) (b : Fin q → (V → ℂ)),
      LinearMap.trace ℂ (Fock V) (modeCreProd a * modeAnnProdRev b * σ) = 0)
    (G : Matrix ↥W ↥W ℂ) (hG : G.PosSemidef) (hG1 : (1 - G).PosSemidef)
    {J : Type*} [Fintype J] (B : Matrix ↥W J ℂ)
    (f : Finset ↥W → ℝ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ T, |f T| ≤ M) :
    let γ := oneRDM σ
    let γW := γ.submatrix (fun x : ↥W => x.1) (fun x : ↥W => x.1)
    let imp := ∑ x : ↥W, ((γ - γ * γ) x.1 x.1).re
    let err := matTraceNorm (γW - G)
    let tail := matTraceNorm (G - B * Bᴴ)
    |∑ S, basisProb σ S * f (Finset.univ.filter fun x : ↥W => x.1 ∈ S) -
      ∑ T, quasiFreeWeights G hG T * f T| ≤
      4 * M * (Real.sqrt (err + tail) + Real.sqrt tail) +
        modeCost (Fintype.card J) * M * (Real.sqrt imp + err) := by
  intro γ γW imp err tail
  obtain ⟨k, u, hk, hu, hQ, hQ2, hQB⟩ := orthogonal_modes B
  let Q := 1 - ∑ r, Matrix.vecMulVec (u r) (star (u r))
  have ht : (Q * G).trace.re ≤ tail := mode_tail B Q G hQ hQ2 hQB hG
  have hγW : γW.PosSemidef := (oneRDM_posSemidef hpos).submatrix _
  have herr : |(Q * (γW - G)).trace.re| ≤ err :=
    re_trace_proj_mul_le_matTraceNorm (hγW.isHermitian.sub hG.isHermitian) hQ hQ2
  have he : 0 ≤ err := (abs_nonneg _).trans herr
  have ht' : (Q * γW).trace.re ≤ err + tail := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at herr
    linarith [(le_abs_self _).trans herr]
  refine (state_expect_sub_qfState_le W u hu σ hpos htr hnum G hG hG1 f hM hf).trans ?_
  change 4 * M * (Real.sqrt (Q * γW).trace.re + Real.sqrt (Q * G).trace.re) +
    modeCost k * M * (Real.sqrt imp + err) ≤ _
  have hcost := modeCost_mono hk
  gcongr

/-- Transfer a comparison on a larger window `D` to every bounded real observable of
the holes in `W`. The bound uses the defect on `W` of the square taken on `D`. -/
theorem window_quasiFree_comparison (W D : Finset V) (hsub : W ⊆ D)
    (ρ : Module.End ℂ (Fock V)) (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    {h : ℕ} (hsec : LinearMap.range ρ ≤ electronSector V h)
    (u : ↥D → ℂ) (hu : ∀ x, ‖u x‖ = 1)
    (G : Matrix ↥W ↥W ℂ) (hG : G.PosSemidef) (hG1 : (1 - G).PosSemidef)
    {J : Type*} [Fintype J] (B : Matrix ↥W J ℂ)
    (f : Finset ↥W → ℝ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ T, |f T| ≤ M) :
    let γ : Matrix ↥D ↥D ℂ := Matrix.of fun x y =>
      star (u x) * u y * LinearMap.trace ℂ (Fock V) (create y.1 * annihilate x.1 * ρ)
    let i : ↥W → ↥D := fun x => ⟨x.1, hsub x.2⟩
    let imp := ∑ x : ↥W, ((γ - γ * γ) (i x) (i x)).re
    let err := matTraceNorm (γ.submatrix i i - G)
    let tail := matTraceNorm (G - B * Bᴴ)
    |∑ S, basisProb ρ S * f (Finset.univ.filter fun x : ↥W => x.1 ∈ S) -
      ∑ T, quasiFreeWeights G hG T * f T| ≤
      4 * M * (Real.sqrt (err + tail) + Real.sqrt tail) +
        modeCost (Fintype.card J) * M * (Real.sqrt imp + err) := by
  intro γ i imp err tail
  let v (x : V) := if hx : x ∈ D then star (u ⟨x, hx⟩) else 1
  have hv : ∀ x, ‖v x‖ = 1 := by
    intro x
    unfold v
    split_ifs <;> simp [hu]
  obtain ⟨σ, hs, ht, hb, hγ, hnum⟩ := phase_mixture ρ hpos htr hsec v hv
  have hD : (oneRDM σ).submatrix (fun x : ↥D => x.1) (fun x : ↥D => x.1) = γ := by
    ext x y
    rw [Matrix.submatrix_apply, hγ]
    simp only [γ, Matrix.of_apply, v, dite_eq_left x.2, dite_eq_left y.2, star_star, oneRDM]
  have hW : (oneRDM σ).submatrix (fun x : ↥W => x.1) (fun x : ↥W => x.1) =
      γ.submatrix i i := congrArg (fun A => Matrix.submatrix A i i) hD
  have hdef : ∑ x : ↥W, ((oneRDM σ - oneRDM σ * oneRDM σ) x.1 x.1).re ≤ imp := by
    refine Finset.sum_le_sum fun x _ => ?_
    have hx := impurity_compression _ (oneRDM_posSemidef hs).isHermitian D (i x)
    rw [hD] at hx
    exact hx
  have hcmp := compare_finite_modes W σ hs ht hnum G hG hG1 B f hM hf
  dsimp only at hcmp
  simp only [hb, hW] at hcmp
  refine hcmp.trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt hdef) le_rfl)
    (by unfold modeCost; positivity)

/-- On a finite set, factorial moments are sums of principal minors over ordered
tuples of distinct sites. -/
lemma quasiFreeWeights_factorial (G : Matrix V V ℂ) (hG : G.PosSemidef) (n : ℕ) :
    ∑ S, quasiFreeWeights G hG S * (S.card.descFactorial n : ℝ) =
      ∑ x : Fin n ↪ V, (G.submatrix x x).det.re := by
  have hcard (S : Finset V) : (S.card.descFactorial n : ℝ) =
      ∑ x : Fin n ↪ V, if ∀ a, x a ∈ S then (1 : ℝ) else 0 := by
    have he : (S.card.descFactorial n : ℝ) = ∑ _x : Fin n ↪ ↥S, (1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
        Fintype.card_coe, nsmul_eq_mul, mul_one]
    rw [he, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun f _ => ⟨fun a => (f a).1, fun a b h => f.injective (Subtype.ext h)⟩)
      (fun f _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => (f a).2⟩)
      (fun _ _ _ _ h => ?_) ?_ (fun _ _ => rfl)
    · exact Function.Embedding.ext fun a =>
        Subtype.ext (congrArg (fun z : Fin n ↪ V => z a) h)
    · intro x hx
      have hxS : ∀ a, x a ∈ S := (Finset.mem_filter.mp hx).2
      exact ⟨⟨fun a => ⟨x a, hxS a⟩, fun _ _ h => x.injective (congrArg Subtype.val h)⟩,
        Finset.mem_univ _, rfl⟩
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mul_ite, mul_one, mul_zero]
  exact quasiFreeWeights_inclusion G hG x

/-- For a constant diagonal the factorial moments grow at most geometrically, with
the expected total number of points as base. -/
lemma quasiFreeWeights_factorial_le (G : Matrix V V ℂ) (hG : G.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) (hd : ∀ x, (G x x).re = r) (n : ℕ) :
    ∑ S, quasiFreeWeights G hG S * (S.card.descFactorial n : ℝ) ≤
      ((Fintype.card V : ℝ) * r) ^ n := by
  rw [quasiFreeWeights_factorial, mul_pow]
  calc
    _ ≤ ∑ _x : Fin n ↪ V, r ^ n := by
      refine Finset.sum_le_sum fun x _ => ?_
      refine (posSemidef_det_bounds _ (hG.submatrix x)).2.2.trans ?_
      simp only [Matrix.submatrix_apply, hd, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact le_rfl
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
        Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow _ n)
        (pow_nonneg hr n)

lemma quasiFreeWeights_second_moment_le (G : Matrix V V ℂ) (hG : G.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) (hd : ∀ x, (G x x).re = r) :
    ∑ S, quasiFreeWeights G hG S * (S.card : ℝ) ^ 2 ≤
      ((Fintype.card V : ℝ) * r) ^ 2 + Fintype.card V * r := by
  have he (n : ℕ) : (n : ℝ) ^ 2 = (n.descFactorial 2 : ℝ) + (n.descFactorial 1 : ℝ) := by
    cases n with
    | zero => norm_num [Nat.descFactorial_succ]
    | succ k => simp [Nat.descFactorial_succ]; ring
  simp_rw [he, mul_add, Finset.sum_add_distrib]
  exact add_le_add (quasiFreeWeights_factorial_le G hG hr hd 2)
    (by simpa only [pow_one] using quasiFreeWeights_factorial_le G hG hr hd 1)

/-- The mean number of points is the trace, including when the index set is empty. -/
lemma quasiFreeWeights_mean (G : Matrix V V ℂ) (hG : G.PosSemidef) :
    ∑ S, quasiFreeWeights G hG S * (S.card : ℝ) = G.trace.re := by
  have h := quasiFreeWeights_factorial G hG 1
  simp only [Nat.descFactorial_one, Matrix.det_fin_one, Matrix.submatrix_apply] at h
  rw [h, Matrix.trace, Complex.re_sum]
  refine Finset.sum_bij (fun f _ => f 0) (fun f _ => Finset.mem_univ _)
    (fun f _ g _ he => Function.Embedding.ext fun i => by rw [Subsingleton.elim i 0]; exact he)
    (fun x _ => ⟨⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

section Truncation

variable {I J : Type*} [Fintype I] [Fintype J]

/-- One-sided truncation uses a second moment only under the comparison law. -/
private lemma truncated_lower_bound (p : I → ℝ) (q : J → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hq : ∀ t, 0 ≤ q t) (r : I → J) (N : J → ℝ)
    {K δ : ℝ} (hK : 0 < K)
    (hcmp : ∀ g : J → ℝ, (∀ t, |g t| ≤ 2 * K) →
      |∑ s, p s * g (r s) - ∑ t, q t * g t| ≤ δ)
    (f : J → ℝ) (hf : ∀ t, |f t| ≤ N t) :
    (∑ t, q t * f t) + (∑ t, q t * N t) - (2 / K) * (∑ t, q t * N t ^ 2) - δ ≤
      (∑ s, p s * f (r s)) + (∑ s, p s * N (r s)) := by
  let g (t : J) := min (f t + N t) (2 * K)
  have hg (t : J) : |g t| ≤ 2 * K := by
    have h0 : 0 ≤ g t := le_min (by linarith [(abs_le.mp (hf t)).1]) (by positivity)
    rw [abs_of_nonneg h0]
    exact min_le_right _ _
  have hP : ∑ s, p s * g (r s) ≤
      (∑ s, p s * f (r s)) + (∑ s, p s * N (r s)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hp s)
  have hQ : (∑ t, q t * f t) + (∑ t, q t * N t) -
      (2 / K) * (∑ t, q t * N t ^ 2) ≤ ∑ t, q t * g t := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← mul_add, mul_left_comm (2 / K), ← mul_sub]
    refine mul_le_mul_of_nonneg_left (le_min (sub_le_self _ (by positivity)) ?_) (hq t)
    have hsq : 2 * N t - 2 * K ≤ 2 / K * N t ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hK]
      nlinarith [sq_nonneg (N t - K), sq_nonneg (N t)]
    linarith [(abs_le.mp (hf t)).2]
  linarith only [hP, hQ, (abs_le.mp (hcmp g hg)).1]

/-- Transfer the expectation of an observable bounded by the point count.
The first-moment difference is signed, so this estimate can be summed over a
subfamily of good windows before bounding the missing mass. -/
lemma count_weighted_comparison (p : I → ℝ) (q : J → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hq : ∀ t, 0 ≤ q t) (r : I → J) (N : J → ℝ)
    {K δ : ℝ} (hK : 0 < K)
    (hcmp : ∀ g : J → ℝ, (∀ t, |g t| ≤ 2 * K) →
      |∑ s, p s * g (r s) - ∑ t, q t * g t| ≤ δ)
    (f : J → ℝ) (hf : ∀ t, |f t| ≤ N t) :
    |∑ s, p s * f (r s) - ∑ t, q t * f t| ≤
      (∑ s, p s * N (r s)) - (∑ t, q t * N t) + (2 / K) * (∑ t, q t * N t ^ 2) + δ := by
  have h1 := truncated_lower_bound p q hp hq r N hK hcmp f hf
  have h2 := truncated_lower_bound p q hp hq r N hK hcmp (fun t => -f t)
    (fun t => by rw [abs_neg]; exact hf t)
  simp only [mul_neg, Finset.sum_neg_distrib] at h2
  rw [abs_le]
  constructor <;> linarith only [h1, h2]

end Truncation

end HubbardSurface.Sec7
