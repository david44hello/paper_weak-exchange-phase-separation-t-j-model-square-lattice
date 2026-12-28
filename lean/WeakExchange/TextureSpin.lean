-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TextureMatrix
public import WeakExchange.Local
public import HubbardTexture.Angle.Parts
import Mathlib

/-!
# Spin-label angle bounds and deterministic shell inequalities for Section 10.2

This module proves the deterministic inequalities underlying Lemma 10.2:

1. **First-moment two-cell spin-angle inequality (Equation (10.3))**:
   Using `HubbardDoping.Spin` (`integral_topProj`, `integral_topProj_one`,
   `sum_partNorm_cellVec_mul`, `sum_pairOp`, `spinProj_facts`) and
   `HubbardDoping.Body.integral_two_cells`, we prove with explicit universal
   constants independent of the cell and lattice scales that for any two disjoint
   sets of spin sites `A, A' ⊆ V` and any size threshold `m ≥ 1`:
   `∬ t(χ, χ') |⟨b_A ⊗ b_{A'}, Ψ⟩|² dω ≤ (4 / m) ‖Ψ‖² + (20 / m²) ∑_{p ≠ q ∈ A ∪ A'} ⟨P_{pq}⟩_Ψ + 1(|A| < m ∨ |A'| < m) ‖Ψ‖²`,
   together with its Bloch-direction squared-difference form (`|n - n'|² = 4 t`)
   and its multi-cell `allMeasure` form for `HubbardDoping.Body.ampl`.
2. **Bounded overlap of dyadic distance shells**:
   For any `1`-Lipschitz integer distance `r` (such as `torusDist I`) and widening
   factor `α ≤ 1/4`, every site or bond belongs to at most `3` thickened dyadic
   shells `{x : 2^m ≤ r(x) < 2^{m+1}}^{(α 2^{m+1})}`.
3. **Crowded-cell hole counting cancellation**:
   For `b ≥ l > 0` and any family of cells `𝒞` with `|𝒞| ≤ A (b / l)^d`, summing
   `b⁻² (l / b)^d m'` over all holes in `𝒞` (where `m'` counts cells with at least
   `h_crowd ≥ 2` holes) is bounded by `2 A l⁻² ∑_{h_j ≥ 2} h_j`, cancelling `l⁻²`
   against the two-hole cell Poincaré bound `h_j ≤ C_G l² k_{D_j}`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence HubbardFerro HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: Two-cell spin-label first-moment angle bound (Equation (10.3)) -/

section TwoCellAngle

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma quad_add_op (M N : Op V) (Ψ : Cfg V → ℂ) :
    quad (M + N) Ψ = quad M Ψ + quad N Ψ := by
  unfold quad
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]

private lemma quad_sub_op (M N : Op V) (Ψ : Cfg V → ℂ) :
    quad (M - N) Ψ = quad M Ψ - quad N Ψ := by
  unfold quad
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

private lemma quad_finset_sum_op {α : Type*} (S : Finset α) (f : α → Op V) (Ψ : Cfg V → ℂ) :
    quad (∑ i ∈ S, f i) Ψ = ∑ i ∈ S, quad (f i) Ψ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      unfold quad
      simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, quad_add_op, ih, Finset.sum_insert ha]

private lemma quad_real_smul_op (c : ℝ) (M : Op V) (Ψ : Cfg V → ℂ) :
    quad ((c : ℂ) • M) Ψ = c * quad M Ψ := by
  unfold quad
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

private lemma quad_one_eq_sqn (Ψ : Cfg V → ℂ) :
    quad (1 : Op V) Ψ = sqn Ψ := by
  unfold quad sqn
  rw [Matrix.one_mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Pi.star_apply]
  rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma quad_conj_selfAdjoint (P G : Op V) (hP : IsSelfAdjoint P) (Ψ : Cfg V → ℂ) :
    quad (P * G * P) Ψ = quad G (P *ᵥ Ψ) := by
  unfold quad
  congr 1
  have hstar : star (P *ᵥ Ψ) = star Ψ ᵥ* P := by
    rw [Matrix.star_mulVec]
    change star Ψ ᵥ* star P = star Ψ ᵥ* P
    rw [hP.star_eq]
  calc
    star Ψ ⬝ᵥ ((P * G * P) *ᵥ Ψ)
      = star Ψ ⬝ᵥ (P *ᵥ ((G * P) *ᵥ Ψ)) := by rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = (star Ψ ᵥ* P) ⬝ᵥ ((G * P) *ᵥ Ψ) := Matrix.dotProduct_mulVec _ _ _
    _ = star (P *ᵥ Ψ) ⬝ᵥ (G *ᵥ (P *ᵥ Ψ)) := by rw [hstar, Matrix.mulVec_mulVec]

private lemma quad_proj_nonneg_op (P : Op V) (hP1 : IsSelfAdjoint P) (hP2 : P * P = P)
    (Ψ : Cfg V → ℂ) : 0 ≤ quad P Ψ := by
  have heq : P = P * (1 : Op V) * P := by rw [mul_one, hP2]
  rw [heq, quad_conj_selfAdjoint P 1 hP1, quad_one_eq_sqn]
  exact sqn_nn _

/-- Sum of singlet projection operators `P_{pq}` over ordered distinct pairs in `T`. -/
def pairOpSum (T : Finset V) : Op V :=
  ∑ p ∈ T, ∑ q ∈ T.erase p, pairOp p q

lemma quad_pairOpSum_eq_pairSum (T : Finset V) (Ψ : Cfg V → ℂ) :
    quad (pairOpSum T) Ψ = pairSum T Ψ := by
  unfold pairOpSum pairSum
  rw [quad_finset_sum_op]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [quad_finset_sum_op]
  refine Finset.sum_congr rfl fun q hq => ?_
  exact (pairOp_proj (Finset.ne_of_mem_erase hq).symm).2.2 Ψ

lemma quad_pairOpSum_nonneg (T : Finset V) (Ψ : Cfg V → ℂ) :
    0 ≤ quad (pairOpSum T) Ψ := by
  rw [quad_pairOpSum_eq_pairSum]
  exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => spinPairE_nn p q Ψ

lemma pairSum_mono_subset {S T : Finset V} (hST : S ⊆ T) (Ψ : Cfg V → ℂ) :
    pairSum S Ψ ≤ pairSum T Ψ := by
  unfold pairSum
  refine (Finset.sum_le_sum fun p _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase p hST)
      fun q _ _ => spinPairE_nn p q Ψ).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hST fun p _ _ =>
    Finset.sum_nonneg fun q _ => spinPairE_nn p q Ψ

private lemma pairOpSum_eq_sub_totSq (T : Finset V) :
    pairOpSum T =
      ((((T.card : ℝ) / 2 * ((T.card : ℝ) / 2 + 1) : ℝ)) : ℂ) • (1 : Op V) - totSq T := by
  unfold pairOpSum
  rw [sum_pairOp T]
  congr 2
  push_cast
  ring

private lemma totSq_commute_totSq_of_subset {A C : Finset V} (h : A ⊆ C) :
    Commute (totSq A) (totSq C) := by
  unfold totSq
  exact Commute.sum_right _ _ _ fun a _ =>
    (totSq_commute_of_subset h a).mul_right (totSq_commute_of_subset h a)

private lemma totSq_commute_spinA_of_disjoint {A A' : Finset V}
    (hd : Disjoint A A') (a : Fin 3) :
    Commute (totSq A) (spinA A' a) := by
  unfold totSq
  exact Commute.sum_left _ _ _ fun b _ =>
    (spinA_commute_of_disjoint hd b a).mul_left (spinA_commute_of_disjoint hd b a)

private lemma totSq_commute_totSq_of_disjoint {A A' : Finset V} (hd : Disjoint A A') :
    Commute (totSq A) (totSq A') := by
  unfold totSq
  exact Commute.sum_right _ _ _ fun a _ =>
    (totSq_commute_spinA_of_disjoint hd a).mul_right (totSq_commute_spinA_of_disjoint hd a)

private lemma spinProj_commute_spinA_of_disjoint {A A' : Finset V}
    (hd : Disjoint A A') (k : ℕ) (a : Fin 3) :
    Commute (spinProj A k) (spinA A' a) :=
  spinProj_commute A k _ (totSq_commute_spinA_of_disjoint hd a)

private lemma spinProj_commute_spinProj_of_disjoint {A A' : Finset V}
    (hd : Disjoint A A') (k k' : ℕ) :
    Commute (spinProj A k) (spinProj A' k') :=
  spinProj_commute A k _
    (spinProj_commute A' k' _ (totSq_commute_totSq_of_disjoint hd).symm).symm

private lemma spinProj_commute_pairOpSum_of_subset {A C : Finset V}
    (h : A ⊆ C) (k : ℕ) :
    Commute (spinProj A k) (pairOpSum C) := by
  apply spinProj_commute
  rw [pairOpSum_eq_sub_totSq]
  exact ((Commute.one_right _).smul_right _).sub_right (totSq_commute_totSq_of_subset h)

private lemma totSq_union_of_disjoint {A A' : Finset V} (hd : Disjoint A A') :
    totSq (A ∪ A') =
      totSq A + totSq A' + (2 : ℂ) • ∑ a : Fin 3, spinA A a * spinA A' a := by
  have hS : ∀ a : Fin 3, spinA (A ∪ A') a = spinA A a + spinA A' a := fun a => by
    unfold spinA
    exact Finset.sum_union hd
  have hterm : ∀ a : Fin 3,
      spinA (A ∪ A') a * spinA (A ∪ A') a =
        spinA A a * spinA A a + spinA A' a * spinA A' a +
          (2 : ℂ) • (spinA A a * spinA A' a) := by
    intro a
    rw [hS a, mul_add, add_mul, add_mul, (spinA_commute_of_disjoint hd a a).eq, two_smul]
    abel
  unfold totSq
  rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.smul_sum]

/-! ### Direction-measure averages using `integral_topProj` and `integral_topProj_one` -/

private lemma dirVec_mem_closedBall (z : Dir) :
    dirVec z ∈ Metric.closedBall (0 : Fin 2 → ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hsum : ∑ k : Fin 2, ‖dirVec z k‖ ^ 2 = 1 := by
    simpa only [Fin.sum_univ_two, Complex.normSq_eq_norm_sq] using dirVec_normSq z
  have hsq : ‖dirVec z i‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun k : Fin 2 => ‖dirVec z k‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (dirVec z i)]

private lemma integrable_dirVec_comp {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {g : (Fin 2 → ℂ) → E} (hg : Continuous g) :
    Integrable (fun z : Dir => g (dirVec z)) dirMeasure := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin 2 → ℂ) 1).exists_bound_of_continuousOn
    hg.continuousOn
  exact Integrable.of_bound (hg.measurable.comp measurable_dirVec).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun z => hM _ (dirVec_mem_closedBall z))

private lemma measurable_twoDirVec :
    Measurable (fun w : Dir × Dir => (dirVec w.1, dirVec w.2)) :=
  (measurable_dirVec.comp measurable_fst).prodMk (measurable_dirVec.comp measurable_snd)

private lemma integrable_twoDirVec_comp {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {g : (Fin 2 → ℂ) × (Fin 2 → ℂ) → E} (hg : Continuous g) :
    Integrable (fun w : Dir × Dir => g (dirVec w.1, dirVec w.2))
      (dirMeasure.prod dirMeasure) := by
  have hcomp : IsCompact
      (Metric.closedBall (0 : Fin 2 → ℂ) 1 ×ˢ Metric.closedBall (0 : Fin 2 → ℂ) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound (hg.measurable.comp measurable_twoDirVec).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun w =>
      hM _ ⟨dirVec_mem_closedBall w.1, dirVec_mem_closedBall w.2⟩)

private lemma measurable_angle_dir {Ω : Type*} [MeasurableSpace Ω]
    {f₁ f₂ : Ω → Dir} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable (fun ω : Ω => angle (dirVec (f₁ ω)) (dirVec (f₂ ω))) := by
  have heq : (fun ω : Ω => angle (dirVec (f₁ ω)) (dirVec (f₂ ω))) =
      fun ω => 1 - ‖conj (dirVec (f₁ ω) 0) * dirVec (f₂ ω) 0 +
        conj (dirVec (f₁ ω) 1) * dirVec (f₂ ω) 1‖ ^ 2 := by
    funext ω
    simp [angle, ip, dotProduct, Fin.sum_univ_two]
  rw [heq]
  have hc1 (j : Fin 2) : Measurable (fun ω : Ω => dirVec (f₁ ω) j) :=
    ((measurable_pi_apply j).comp measurable_dirVec).comp hf₁
  have hc2 (j : Fin 2) : Measurable (fun ω : Ω => dirVec (f₂ ω) j) :=
    ((measurable_pi_apply j).comp measurable_dirVec).comp hf₂
  exact measurable_const.sub
    ((((Complex.continuous_conj.measurable.comp (hc1 0)).mul (hc2 0)).add
      ((Complex.continuous_conj.measurable.comp (hc1 1)).mul (hc2 1))).norm.pow_const 2)

private lemma continuous_nvec_coord (a : Fin 3) :
    Continuous (fun χ : Fin 2 → ℂ => nvec χ a) := by
  unfold nvec
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply]
  fun_prop

private lemma continuous_angle_pair :
    Continuous (fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) => angle p.1 p.2) := by
  unfold angle ip
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply]
  fun_prop

private def topTwoEntry (A A' : Finset V) (ν ν' : ℕ) (σ τ : Cfg V)
    (p : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : ℂ :=
  ((topProj A p.1 ν * topProj A' p.2 ν' : Op V) : Matrix (Cfg V) (Cfg V) ℂ) σ τ

private def avOneDir (A : Finset V) (ν : ℕ) (c : (Fin 2 → ℂ) → ℂ) : Op V :=
  Matrix.of fun σ τ => ∫ z, c (dirVec z) * topProj A (dirVec z) ν σ τ ∂dirMeasure

private def avTwoDir (A A' : Finset V) (ν ν' : ℕ)
    (g : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) : Op V :=
  Matrix.of fun σ τ =>
    ∫ w, g (dirVec w.1, dirVec w.2) *
      topTwoEntry A A' ν ν' σ τ (dirVec w.1, dirVec w.2)
      ∂(dirMeasure.prod dirMeasure)

private lemma continuous_topTwo_entry (A A' : Finset V) (ν ν' : ℕ) (σ τ : Cfg V) :
    Continuous (topTwoEntry A A' ν ν' σ τ) := by
  unfold topTwoEntry
  simp only [Matrix.mul_apply]
  exact continuous_finsetSum _ fun κ _ =>
    ((continuous_topProj A ν σ κ).comp continuous_fst).mul
      ((continuous_topProj A' ν' κ τ).comp continuous_snd)

private lemma integral_quad_twoDirVec (A A' : Finset V) (ν ν' : ℕ)
    (g : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℝ) (hg : Continuous g) (Ψ : Cfg V → ℂ) :
    ∫ w, g (dirVec w.1, dirVec w.2) *
      quad (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') Ψ
      ∂(dirMeasure.prod dirMeasure) =
      quad (avTwoDir A A' ν ν' (fun p => (g p : ℂ))) Ψ := by
  have hgc : Continuous (fun p => (g p : ℂ)) := Complex.continuous_ofReal.comp hg
  have hi : ∀ σ τ, Integrable (fun w : Dir × Dir =>
      (g (dirVec w.1, dirVec w.2) : ℂ) *
        topTwoEntry A A' ν ν' σ τ (dirVec w.1, dirVec w.2))
      (dirMeasure.prod dirMeasure) := fun σ τ =>
    integrable_twoDirVec_comp (hgc.mul (continuous_topTwo_entry A A' ν ν' σ τ))
  have hpt : ∀ w : Dir × Dir,
      g (dirVec w.1, dirVec w.2) *
        quad (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') Ψ =
      Complex.reCLM (∑ σ, conj (Ψ σ) * ∑ τ,
        (g (dirVec w.1, dirVec w.2) : ℂ) *
          topTwoEntry A A' ν ν' σ τ (dirVec w.1, dirVec w.2) * Ψ τ) := by
    intro w
    unfold quad topTwoEntry
    change _ = (∑ σ, conj (Ψ σ) * ∑ τ, _).re
    rw [← Complex.re_ofReal_mul]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, Complex.star_def]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hin : ∀ σ, Integrable (fun w : Dir × Dir =>
      ∑ τ, (g (dirVec w.1, dirVec w.2) : ℂ) *
        topTwoEntry A A' ν ν' σ τ (dirVec w.1, dirVec w.2) * Ψ τ)
      (dirMeasure.prod dirMeasure) :=
    fun σ => integrable_finsetSum _ fun τ _ => (hi σ τ).mul_const _
  have hall : Integrable (fun w : Dir × Dir =>
      ∑ σ, conj (Ψ σ) * ∑ τ,
        (g (dirVec w.1, dirVec w.2) : ℂ) *
          topTwoEntry A A' ν ν' σ τ (dirVec w.1, dirVec w.2) * Ψ τ)
      (dirMeasure.prod dirMeasure) :=
    integrable_finsetSum _ fun σ _ => (hin σ).const_mul _
  simp_rw [hpt]
  rw [Complex.reCLM.integral_comp_comm hall]
  unfold quad
  refine congrArg Complex.re ?_
  rw [integral_finsetSum _ fun σ _ => (hin σ).const_mul _]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun τ _ => (hi σ τ).mul_const _]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [integral_mul_const]
  rfl

private lemma avTwoDir_mul (A A' : Finset V) (ν ν' : ℕ)
    (c c' : (Fin 2 → ℂ) → ℂ) (hc : Continuous c) (hc' : Continuous c') :
    avTwoDir A A' ν ν' (fun p => c p.1 * c' p.2) = avOneDir A ν c * avOneDir A' ν' c' := by
  ext σ τ
  simp only [avTwoDir, topTwoEntry, avOneDir, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
  have hcont : ∀ κ, Continuous (fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) =>
      c p.1 * c' p.2 * (topProj A p.1 ν σ κ * topProj A' p.2 ν' κ τ)) := fun κ =>
    ((hc.comp continuous_fst).mul (hc'.comp continuous_snd)).mul
      (((continuous_topProj A ν σ κ).comp continuous_fst).mul
        ((continuous_topProj A' ν' κ τ).comp continuous_snd))
  rw [integral_finsetSum _ fun κ _ => integrable_twoDirVec_comp (hcont κ)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← integral_prod_mul
    (fun z => c (dirVec z) * topProj A (dirVec z) ν σ κ)
    (fun z' => c' (dirVec z') * topProj A' (dirVec z') ν' κ τ)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)

private lemma avOneDir_one (A : Finset V) (ν : ℕ) (hν : 2 * ν ≤ A.card) :
    avOneDir A ν (fun _ => 1) =
      (((A.card - 2 * ν : ℕ) : ℂ) + 1)⁻¹ • spinProj A (A.card - 2 * ν) := by
  rw [eq_inv_smul_iff₀ (Nat.cast_add_one_ne_zero _)]
  ext σ τ
  simp only [Matrix.smul_apply, smul_eq_mul, avOneDir, Matrix.of_apply, one_mul]
  exact integral_topProj A ν hν σ τ

private lemma half_add_one_ne_zero (k : ℕ) : (k : ℂ) / 2 + 1 ≠ 0 := by
  have h : (k : ℂ) / 2 + 1 = (((k : ℝ) / 2 + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [h]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

private lemma avOneDir_nvec (A : Finset V) (ν : ℕ) (hν : 2 * ν ≤ A.card) (a : Fin 3) :
    avOneDir A ν (fun χ => (nvec χ a : ℂ)) =
      ((((A.card - 2 * ν : ℕ) : ℂ) + 1) * (((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1))⁻¹ •
        (spinA A a * spinProj A (A.card - 2 * ν)) := by
  rw [eq_inv_smul_iff₀ (mul_ne_zero (Nat.cast_add_one_ne_zero _) (half_add_one_ne_zero _))]
  ext σ τ
  exact integral_topProj_one A ν hν a σ τ

private lemma smul_mul_smul_op (c₁ c₂ : ℂ) (M₁ M₂ : Op V) :
    (c₁ • M₁) * (c₂ • M₂) = (c₁ * c₂) • (M₁ * M₂) := by
  rw [smul_mul_assoc, Matrix.mul_smul, smul_smul]

private lemma avTwoDir_angle {A A' : Finset V} (hd : Disjoint A A')
    {ν ν' : ℕ} (hν : 2 * ν ≤ A.card) (hν' : 2 * ν' ≤ A'.card) :
    let k := A.card - 2 * ν
    let k' := A'.card - 2 * ν'
    let Q := spinProj A k * spinProj A' k'
    ((((k : ℝ) + 1) * ((k' : ℝ) + 1) : ℝ) : ℂ) •
        avTwoDir A A' ν ν' (fun p => (angle p.1 p.2 : ℂ)) =
      ((1 / 2 : ℝ) : ℂ) • Q -
        ((1 / (2 * ((k : ℝ) / 2 + 1) * ((k' : ℝ) / 2 + 1)) : ℝ) : ℂ) •
          ((∑ a : Fin 3, spinA A a * spinA A' a) * Q) := by
  intro k k' Q
  have hrew : avTwoDir A A' ν ν' (fun p => (angle p.1 p.2 : ℂ)) =
      ((1 / 2 : ℝ) : ℂ) • (avOneDir A ν (fun _ => 1) * avOneDir A' ν' (fun _ => 1)) -
        ((1 / 2 : ℝ) : ℂ) • ∑ a : Fin 3,
          avOneDir A ν (fun χ => (nvec χ a : ℂ)) * avOneDir A' ν' (fun χ => (nvec χ a : ℂ)) := by
    rw [← avTwoDir_mul A A' ν ν' (fun _ => 1) (fun _ => 1) continuous_const continuous_const]
    have hn : ∀ a : Fin 3,
        avOneDir A ν (fun χ => (nvec χ a : ℂ)) * avOneDir A' ν' (fun χ => (nvec χ a : ℂ)) =
          avTwoDir A A' ν ν' (fun p => (nvec p.1 a : ℂ) * (nvec p.2 a : ℂ)) := fun a =>
      (avTwoDir_mul A A' ν ν' _ _
        (Complex.continuous_ofReal.comp (continuous_nvec_coord a))
        (Complex.continuous_ofReal.comp (continuous_nvec_coord a))).symm
    simp_rw [hn]
    ext σ τ
    simp only [avTwoDir, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
    have hi1 : Integrable (fun w : Dir × Dir =>
        (1 : ℂ) * 1 * topTwoEntry A A' ν ν' σ τ (dirVec w.1, dirVec w.2))
        (dirMeasure.prod dirMeasure) :=
      integrable_twoDirVec_comp (continuous_const.mul (continuous_topTwo_entry A A' ν ν' σ τ))
    have hi2 : ∀ a : Fin 3, Integrable (fun w : Dir × Dir =>
        (nvec (dirVec w.1) a : ℂ) * (nvec (dirVec w.2) a : ℂ) *
          topTwoEntry A A' ν ν' σ τ (dirVec w.1, dirVec w.2))
        (dirMeasure.prod dirMeasure) := fun a =>
      integrable_twoDirVec_comp
        ((((Complex.continuous_ofReal.comp (continuous_nvec_coord a)).comp continuous_fst).mul
          ((Complex.continuous_ofReal.comp (continuous_nvec_coord a)).comp continuous_snd)).mul
          (continuous_topTwo_entry A A' ν ν' σ τ))
    rw [← integral_finsetSum _ fun a _ => hi2 a, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hi1.const_mul _) ((integrable_finsetSum _ fun a _ => hi2 a).const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only
    rw [angle_eq_nvec _ _ (dirVec_unit w.1) (dirVec_unit w.2)]
    simp only [← Finset.sum_mul]
    push_cast
    ring
  rw [hrew, avOneDir_one A ν hν, avOneDir_one A' ν' hν']
  simp_rw [avOneDir_nvec A ν hν, avOneDir_nvec A' ν' hν']
  have hcomm_spin : ∀ a : Fin 3,
      (spinA A a * spinProj A (A.card - 2 * ν)) *
        (spinA A' a * spinProj A' (A'.card - 2 * ν')) =
        (spinA A a * spinA A' a) * Q := by
    intro a
    dsimp only [Q, k, k']
    calc
      (spinA A a * spinProj A (A.card - 2 * ν)) *
          (spinA A' a * spinProj A' (A'.card - 2 * ν'))
        = spinA A a * (spinProj A (A.card - 2 * ν) * spinA A' a) *
            spinProj A' (A'.card - 2 * ν') := by
            simp only [Matrix.mul_assoc]
      _ = spinA A a * (spinA A' a * spinProj A (A.card - 2 * ν)) *
            spinProj A' (A'.card - 2 * ν') := by
            rw [(spinProj_commute_spinA_of_disjoint hd (A.card - 2 * ν) a).eq]
      _ = (spinA A a * spinA A' a) *
            (spinProj A (A.card - 2 * ν) * spinProj A' (A'.card - 2 * ν')) := by
            simp only [Matrix.mul_assoc]
  have hk1 : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
  have hk1' : ((k' : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k'
  have hk2 : ((k : ℂ) / 2 + 1) ≠ 0 := half_add_one_ne_zero k
  have hk2' : ((k' : ℂ) / 2 + 1) ≠ 0 := half_add_one_ne_zero k'
  simp only [smul_mul_smul_op]
  simp_rw [hcomm_spin]
  dsimp only [k, k', Q] at hk1 hk1' hk2 hk2' ⊢
  rw [← Finset.smul_sum, ← Finset.sum_mul, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  · congr 1
    push_cast
    field_simp
  · congr 1
    push_cast
    field_simp

/-! ### Sector bounds and decomposition of the product-label integral -/

private lemma sector_joint_proj {A A' : Finset V} (hd : Disjoint A A') (k k' : ℕ) :
    IsSelfAdjoint (spinProj A k * spinProj A' k') ∧
      (spinProj A k * spinProj A' k') * (spinProj A k * spinProj A' k') =
        spinProj A k * spinProj A' k' := by
  have fA := (spinProj_facts A).1 k
  have fA' := (spinProj_facts A').1 k'
  have hc := spinProj_commute_spinProj_of_disjoint hd k k'
  refine ⟨?_, ?_⟩
  · rw [isSelfAdjoint_iff, star_mul, fA.1.star_eq, fA'.1.star_eq, hc.eq]
  · calc
      (spinProj A k * spinProj A' k') * (spinProj A k * spinProj A' k')
        = spinProj A k * (spinProj A' k' * spinProj A k) * spinProj A' k' := by
            simp only [Matrix.mul_assoc]
      _ = spinProj A k * (spinProj A k * spinProj A' k') * spinProj A' k' := by
            rw [hc.symm.eq]
      _ = (spinProj A k * spinProj A k) * (spinProj A' k' * spinProj A' k') := by
            simp only [Matrix.mul_assoc]
      _ = spinProj A k * spinProj A' k' := by rw [fA.2.1, fA'.2.1]

private lemma quad_pairOpSum_mul_proj_nonneg {C : Finset V} {Q : Op V}
    (hQ1 : IsSelfAdjoint Q) (hQ2 : Q * Q = Q) (hcomm : Commute Q (pairOpSum C))
    (Ψ : Cfg V → ℂ) :
    0 ≤ quad (pairOpSum C * Q) Ψ := by
  have heq : pairOpSum C * Q = Q * pairOpSum C * Q := by
    calc
      pairOpSum C * Q = pairOpSum C * (Q * Q) := by rw [hQ2]
      _ = (pairOpSum C * Q) * Q := by rw [Matrix.mul_assoc]
      _ = (Q * pairOpSum C) * Q := by rw [hcomm.symm.eq]
  rw [heq, quad_conj_selfAdjoint Q (pairOpSum C) hQ1]
  exact quad_pairOpSum_nonneg C (Q *ᵥ Ψ)

private lemma sector_angle_integral_le_small_flips {A A' : Finset V} (hd : Disjoint A A')
    {m : ℕ} (hm1 : 1 ≤ m) (hmA : m ≤ A.card) (hmA' : m ≤ A'.card)
    {ν ν' : ℕ} (hν4 : 4 * ν ≤ A.card) (hν'4 : 4 * ν' ≤ A'.card) (Ψ : Cfg V → ℂ) :
    let k := A.card - 2 * ν
    let k' := A'.card - 2 * ν'
    let Q := spinProj A k * spinProj A' k'
    ∫ w : Dir × Dir,
      (((k : ℝ) + 1) * ((k' : ℝ) + 1)) * angle (dirVec w.1) (dirVec w.2) *
        quad (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') Ψ
      ∂(dirMeasure.prod dirMeasure) ≤
      (4 / (m : ℝ)) * quad Q Ψ +
        (4 / (m : ℝ) ^ 2) * quad (pairOpSum (A ∪ A') * Q) Ψ := by
  intro k k' Q
  have hν : 2 * ν ≤ A.card := by omega
  have hν' : 2 * ν' ≤ A'.card := by omega
  have hproj := sector_joint_proj hd k k'
  have hQ_nn : 0 ≤ quad Q Ψ := quad_proj_nonneg_op Q hproj.1 hproj.2 Ψ
  have hcomm_pair : Commute Q (pairOpSum (A ∪ A')) :=
    (spinProj_commute_pairOpSum_of_subset Finset.subset_union_left k).mul_left
      (spinProj_commute_pairOpSum_of_subset Finset.subset_union_right k')
  have hpair_nn : 0 ≤ quad (pairOpSum (A ∪ A') * Q) Ψ :=
    quad_pairOpSum_mul_proj_nonneg hproj.1 hproj.2 hcomm_pair Ψ
  have hint_eq : ∫ w : Dir × Dir,
      (((k : ℝ) + 1) * ((k' : ℝ) + 1)) * angle (dirVec w.1) (dirVec w.2) *
        quad (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') Ψ
      ∂(dirMeasure.prod dirMeasure) =
      quad (((((k : ℝ) + 1) * ((k' : ℝ) + 1) : ℝ) : ℂ) •
        avTwoDir A A' ν ν' (fun p => (angle p.1 p.2 : ℂ))) Ψ := by
    have hassoc : (fun w : Dir × Dir =>
        (((k : ℝ) + 1) * ((k' : ℝ) + 1)) * angle (dirVec w.1) (dirVec w.2) *
          quad (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') Ψ) =
        fun w => (((k : ℝ) + 1) * ((k' : ℝ) + 1)) *
          (angle (dirVec w.1) (dirVec w.2) *
            quad (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') Ψ) :=
      funext fun _ => mul_assoc _ _ _
    rw [hassoc, integral_const_mul, integral_quad_twoDirVec A A' ν ν' _ continuous_angle_pair Ψ,
      quad_real_smul_op]
  rw [hint_eq, avTwoDir_angle hd hν hν']
  set a : ℝ := (k : ℝ) / 2
  set b : ℝ := (k' : ℝ) / 2
  have ha_ge : (m : ℝ) / 4 ≤ a := by
    dsimp only [a, k]
    rw [Nat.cast_sub hν, Nat.cast_mul, Nat.cast_ofNat]
    have h1 : 4 * (ν : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hν4
    have h2 : (m : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hmA
    linarith
  have hb_ge : (m : ℝ) / 4 ≤ b := by
    dsimp only [b, k']
    rw [Nat.cast_sub hν', Nat.cast_mul, Nat.cast_ofNat]
    have h1 : 4 * (ν' : ℝ) ≤ (A'.card : ℝ) := by exact_mod_cast hν'4
    have h2 : (m : ℝ) ≤ (A'.card : ℝ) := by exact_mod_cast hmA'
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have ha1_pos : 0 < a + 1 := by linarith
  have hb1_pos : 0 < b + 1 := by linarith
  have hcross : (-2 : ℂ) • ((∑ c : Fin 3, spinA A c * spinA A' c) * Q) =
      ((a * (a + 1) + b * (b + 1) -
        (((A ∪ A').card : ℝ) / 2) * (((A ∪ A').card : ℝ) / 2 + 1) : ℝ) : ℂ) • Q +
        pairOpSum (A ∪ A') * Q := by
    have hu := totSq_union_of_disjoint hd
    have hp := pairOpSum_eq_sub_totSq (A ∪ A')
    have htotA : totSq A * Q = ((a * (a + 1) : ℝ) : ℂ) • Q := by
      dsimp only [Q, a]
      rw [← Matrix.mul_assoc, ((spinProj_facts A).1 k).2.2, smul_mul_assoc]
    have htotA' : totSq A' * Q = ((b * (b + 1) : ℝ) : ℂ) • Q := by
      dsimp only [Q, b]
      calc
        totSq A' * (spinProj A k * spinProj A' k')
          = (totSq A' * spinProj A k) * spinProj A' k' := by rw [Matrix.mul_assoc]
        _ = (spinProj A k * totSq A') * spinProj A' k' := by
              rw [(spinProj_commute A k (totSq A') (totSq_commute_totSq_of_disjoint hd)).symm.eq]
        _ = spinProj A k * (totSq A' * spinProj A' k') := by rw [Matrix.mul_assoc]
        _ = ((b * (b + 1) : ℝ) : ℂ) • (spinProj A k * spinProj A' k') := by
              rw [((spinProj_facts A').1 k').2.2, Matrix.mul_smul]
    have h2 : (2 : ℂ) • ∑ c : Fin 3, spinA A c * spinA A' c =
        totSq (A ∪ A') - totSq A - totSq A' := by
      rw [hu]
      abel
    have htotU : totSq (A ∪ A') =
        ((((A ∪ A').card : ℝ) / 2 * (((A ∪ A').card : ℝ) / 2 + 1) : ℝ) : ℂ) • (1 : Op V) -
          pairOpSum (A ∪ A') := by
      rw [hp]
      abel
    rw [neg_smul, ← smul_mul_assoc, h2, htotU, sub_mul, sub_mul, sub_mul,
      smul_mul_assoc, one_mul, htotA, htotA']
    have habel : -(((((((A ∪ A').card : ℝ) / 2 * (((A ∪ A').card : ℝ) / 2 + 1) : ℝ) : ℂ) • Q -
        pairOpSum (A ∪ A') * Q) - ((a * (a + 1) : ℝ) : ℂ) • Q) - ((b * (b + 1) : ℝ) : ℂ) • Q) =
        (((a * (a + 1) : ℝ) : ℂ) • Q + ((b * (b + 1) : ℝ) : ℂ) • Q -
          ((((A ∪ A').card : ℝ) / 2 * (((A ∪ A').card : ℝ) / 2 + 1) : ℝ) : ℂ) • Q) +
          pairOpSum (A ∪ A') * Q := by
      abel
    rw [habel, ← add_smul, ← sub_smul]
    congr 2
    push_cast
    ring
  have hid_op : ((1 / 2 : ℝ) : ℂ) • Q -
      ((1 / (2 * (a + 1) * (b + 1)) : ℝ) : ℂ) • ((∑ c : Fin 3, spinA A c * spinA A' c) * Q) =
      ((1 / 2 + (a * (a + 1) + b * (b + 1) -
        (((A ∪ A').card : ℝ) / 2) * (((A ∪ A').card : ℝ) / 2 + 1)) /
          (4 * (a + 1) * (b + 1)) : ℝ) : ℂ) • Q +
        ((1 / (4 * (a + 1) * (b + 1)) : ℝ) : ℂ) • (pairOpSum (A ∪ A') * Q) := by
    have hscale : -(((1 / (2 * (a + 1) * (b + 1)) : ℝ) : ℂ) •
        ((∑ c : Fin 3, spinA A c * spinA A' c) * Q)) =
        ((1 / (4 * (a + 1) * (b + 1)) : ℝ) : ℂ) •
          ((-2 : ℂ) • ((∑ c : Fin 3, spinA A c * spinA A' c) * Q)) := by
      rw [← neg_smul, smul_smul]
      congr 1
      push_cast
      field_simp [ha1_pos.ne', hb1_pos.ne']
      ring
    rw [sub_eq_add_neg, hscale, hcross, smul_add, smul_smul, ← add_assoc, ← add_smul]
    congr 2
    push_cast
    field_simp [ha1_pos.ne', hb1_pos.ne']
  change quad (((1 / 2 : ℝ) : ℂ) • Q -
    ((1 / (2 * (a + 1) * (b + 1)) : ℝ) : ℂ) • ((∑ c : Fin 3, spinA A c * spinA A' c) * Q)) Ψ ≤ _
  rw [hid_op, quad_add_op, quad_real_smul_op, quad_real_smul_op]
  have hab_le : a + b ≤ ((A ∪ A').card : ℝ) / 2 := by
    rw [Finset.card_union_of_disjoint hd, Nat.cast_add]
    have hk_le : (k : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Nat.sub_le A.card (2 * ν)
    have hk'_le : (k' : ℝ) ≤ (A'.card : ℝ) := by exact_mod_cast Nat.sub_le A'.card (2 * ν')
    dsimp only [a, b]
    linarith
  have hcas_le : a * (a + 1) + b * (b + 1) -
      (((A ∪ A').card : ℝ) / 2) * (((A ∪ A').card : ℝ) / 2 + 1) ≤ -2 * a * b := by
    have hmul : (a + b) * (a + b + 1) ≤
        (((A ∪ A').card : ℝ) / 2) * (((A ∪ A').card : ℝ) / 2 + 1) :=
      mul_le_mul hab_le (by linarith) (by positivity) (by positivity)
    nlinarith
  have hcoef1 : 1 / 2 + (a * (a + 1) + b * (b + 1) -
      (((A ∪ A').card : ℝ) / 2) * (((A ∪ A').card : ℝ) / 2 + 1)) /
        (4 * (a + 1) * (b + 1)) ≤ 4 / (m : ℝ) := by
    have hstep1 : 1 / 2 + (a * (a + 1) + b * (b + 1) -
        (((A ∪ A').card : ℝ) / 2) * (((A ∪ A').card : ℝ) / 2 + 1)) /
          (4 * (a + 1) * (b + 1)) ≤ (a + b + 1) / (2 * (a + 1) * (b + 1)) := by
      have hdiv := div_le_div_of_nonneg_right hcas_le (show 0 ≤ 4 * (a + 1) * (b + 1) by positivity)
      have heq : 1 / 2 + (-2 * a * b) / (4 * (a + 1) * (b + 1)) =
          (a + b + 1) / (2 * (a + 1) * (b + 1)) := by
        field_simp [ha1_pos.ne', hb1_pos.ne']
        ring
      linarith
    refine hstep1.trans ?_
    rw [div_le_div_iff₀ (by positivity) hm_pos]
    have hprod_ab : ((m : ℝ) / 4 + 1) * ((m : ℝ) / 4) ≤ (a + 1) * b := by
      nlinarith
    nlinarith
  have hcoef2 : 1 / (4 * (a + 1) * (b + 1)) ≤ 4 / (m : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact add_le_add (mul_le_mul_of_nonneg_right hcoef1 hQ_nn)
    (mul_le_mul_of_nonneg_right hcoef2 hpair_nn)

private lemma topTwo_quad_nonneg {A A' : Finset V} (hd : Disjoint A A')
    {ν ν' : ℕ} (hν : 2 * ν ≤ A.card) (hν' : 2 * ν' ≤ A'.card)
    (w : Dir × Dir) (Ψ : Cfg V → ℂ) :
    0 ≤ quad (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') Ψ := by
  have fA := topProj_facts A (dirVec w.1) (dirVec_unit w.1) ν hν
  have fA' := topProj_facts A' (dirVec w.2) (dirVec_unit w.2) ν' hν'
  have hc := topProj_commute_of_disjoint hd w.1 w.2 ν ν' hν hν'
  have hsa : IsSelfAdjoint (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') := by
    rw [isSelfAdjoint_iff, star_mul, fA.1.star_eq, fA'.1.star_eq, hc.eq]
  have hidem : (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') *
      (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') =
      topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν' := by
    calc
      (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') *
          (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν')
        = topProj A (dirVec w.1) ν *
            (topProj A' (dirVec w.2) ν' * topProj A (dirVec w.1) ν) *
            topProj A' (dirVec w.2) ν' := by simp only [Matrix.mul_assoc]
      _ = topProj A (dirVec w.1) ν *
            (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') *
            topProj A' (dirVec w.2) ν' := by rw [hc.symm.eq]
      _ = (topProj A (dirVec w.1) ν * topProj A (dirVec w.1) ν) *
            (topProj A' (dirVec w.2) ν' * topProj A' (dirVec w.2) ν') := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [fA.2.1, fA'.2.1]
  exact quad_proj_nonneg_op _ hsa hidem Ψ

private lemma sector_angle_integral_le_quad_disjoint {A A' : Finset V} (hd : Disjoint A A')
    {ν ν' : ℕ} (hν : 2 * ν ≤ A.card) (hν' : 2 * ν' ≤ A'.card) (Ψ : Cfg V → ℂ) :
    let k := A.card - 2 * ν
    let k' := A'.card - 2 * ν'
    ∫ w : Dir × Dir,
      (((k : ℝ) + 1) * ((k' : ℝ) + 1)) * angle (dirVec w.1) (dirVec w.2) *
        quad (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') Ψ
      ∂(dirMeasure.prod dirMeasure) ≤
      quad (spinProj A k * spinProj A' k') Ψ := by
  intro k k'
  have hq_cont : Continuous (fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) =>
      quad (topProj A p.1 ν * topProj A' p.2 ν') Ψ) := by
    unfold quad
    simp only [dotProduct, Matrix.mulVec]
    exact Complex.continuous_re.comp
      (continuous_finsetSum _ fun σ _ => continuous_const.mul
        (continuous_finsetSum _ fun τ _ =>
          (continuous_topTwo_entry A A' ν ν' σ τ).mul continuous_const))
  have hi_ang : Integrable (fun w : Dir × Dir =>
      (((k : ℝ) + 1) * ((k' : ℝ) + 1)) * angle (dirVec w.1) (dirVec w.2) *
        quad (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') Ψ)
      (dirMeasure.prod dirMeasure) :=
    integrable_twoDirVec_comp ((continuous_const.mul continuous_angle_pair).mul hq_cont)
  have hi_one : Integrable (fun w : Dir × Dir =>
      (((k : ℝ) + 1) * ((k' : ℝ) + 1)) * ((1 : ℝ) *
        quad (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') Ψ))
      (dirMeasure.prod dirMeasure) :=
    integrable_twoDirVec_comp (continuous_const.mul (continuous_const.mul hq_cont))
  have hmono : ∫ w : Dir × Dir,
      (((k : ℝ) + 1) * ((k' : ℝ) + 1)) * angle (dirVec w.1) (dirVec w.2) *
        quad (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') Ψ
      ∂(dirMeasure.prod dirMeasure) ≤
      ∫ w : Dir × Dir,
        (((k : ℝ) + 1) * ((k' : ℝ) + 1)) * ((1 : ℝ) *
          quad (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') Ψ)
      ∂(dirMeasure.prod dirMeasure) := by
    refine integral_mono hi_ang hi_one fun w => ?_
    have hang_le : angle (dirVec w.1) (dirVec w.2) ≤ 1 := by
      unfold angle
      nlinarith [sq_nonneg ‖ip (dirVec w.1) (dirVec w.2)‖]
    have hq_nn := topTwo_quad_nonneg hd hν hν' w Ψ
    have hk_nn : 0 ≤ ((k : ℝ) + 1) * ((k' : ℝ) + 1) := by positivity
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hang_le hq_nn) hk_nn
  refine hmono.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_quad_twoDirVec A A' ν ν' (fun _ => 1) continuous_const Ψ,
    ← quad_real_smul_op]
  congr 1
  have h1 := avTwoDir_mul A A' ν ν' (fun _ => 1) (fun _ => 1) continuous_const continuous_const
  simp only [one_mul] at h1
  simp only [Complex.ofReal_one]
  rw [h1, avOneDir_one A ν hν, avOneDir_one A' ν' hν', smul_mul_smul_op, smul_smul]
  have hk1 : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
  have hk1' : ((k' : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k'
  have hcancel : ((((k : ℝ) + 1) * ((k' : ℝ) + 1) : ℝ) : ℂ) *
      (((k : ℂ) + 1)⁻¹ * ((k' : ℂ) + 1)⁻¹) = 1 := by
    push_cast
    field_simp
  rw [hcancel, one_smul]

private lemma quad_spinProj_le_of_many_flips {A : Finset V} {m ν : ℕ}
    (hm1 : 1 ≤ m) (hmA : m ≤ A.card) (hν : 2 * ν ≤ A.card) (hmany : A.card < 4 * ν)
    (Ψ : Cfg V → ℂ) :
    quad (spinProj A (A.card - 2 * ν)) Ψ ≤
      (8 / (m : ℝ) ^ 2) * quad (pairOpSum A * spinProj A (A.card - 2 * ν)) Ψ := by
  set k := A.card - 2 * ν
  set a : ℝ := (k : ℝ) / 2
  have hP := (spinProj_facts A).1 k
  have hP_nn : 0 ≤ quad (spinProj A k) Ψ := quad_proj_nonneg_op _ hP.1 hP.2.1 Ψ
  have heig : pairOpSum A * spinProj A k =
      (((((A.card : ℝ) / 2) * ((A.card : ℝ) / 2 + 1) - a * (a + 1) : ℝ)) : ℂ) • spinProj A k := by
    rw [pairOpSum_eq_sub_totSq A, sub_mul, smul_mul_assoc, one_mul, hP.2.2, ← sub_smul]
    congr 1
    dsimp only [a]
    push_cast
    ring
  rw [heig, quad_real_smul_op, ← mul_assoc]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hgap : (m : ℝ) ^ 2 / 8 ≤
      ((A.card : ℝ) / 2) * ((A.card : ℝ) / 2 + 1) - a * (a + 1) := by
    have hfac : ((A.card : ℝ) / 2) * ((A.card : ℝ) / 2 + 1) - a * (a + 1) =
        (ν : ℝ) * ((A.card : ℝ) / 2 + a + 1) := by
      dsimp only [a, k]
      rw [Nat.cast_sub hν]
      push_cast
      ring
    rw [hfac]
    have hν_gt : (A.card : ℝ) / 4 ≤ (ν : ℝ) := by
      have h1 : (A.card : ℝ) < 4 * (ν : ℝ) := by exact_mod_cast hmany
      linarith
    have hm_le : (m : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hmA
    have ha_nn : 0 ≤ a := by positivity
    calc
      (m : ℝ) ^ 2 / 8 ≤ (A.card : ℝ) ^ 2 / 8 := by gcongr
      _ = ((A.card : ℝ) / 4) * ((A.card : ℝ) / 2) := by ring
      _ ≤ (ν : ℝ) * ((A.card : ℝ) / 2 + a + 1) :=
          mul_le_mul hν_gt (by linarith) (by positivity) (by positivity)
  have hone : 1 ≤ (8 / (m : ℝ) ^ 2) *
      (((A.card : ℝ) / 2) * ((A.card : ℝ) / 2 + 1) - a * (a + 1)) := by
    have hmul := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 8 / (m : ℝ) ^ 2 by positivity)
    have hcancel : (8 / (m : ℝ) ^ 2) * ((m : ℝ) ^ 2 / 8) = 1 := by
      field_simp [hm_pos.ne']
    rwa [hcancel] at hmul
  exact le_mul_of_one_le_left hP_nn hone

/-! ### Converting the `(labelMeasure V).prod (labelMeasure V)` integral to the sector sum -/

private lemma measurable_label_pair_fun {f : Label V × Label V → ℝ}
    (hf : ∀ B B' : Finset V, Measurable (fun w : Dir × Dir => f ((w.1, B), (w.2, B')))) :
    Measurable f := by
  have hdecomp : f = fun p => ∑ B : Finset V, ∑ B' : Finset V,
      if p.1.2 = B ∧ p.2.2 = B' then f ((p.1.1, B), (p.2.1, B')) else 0 := by
    funext p
    rw [Finset.sum_eq_single p.1.2, Finset.sum_eq_single p.2.2, ite_eq_left ⟨rfl, rfl⟩]
    · intro B' _ hne
      exact ite_eq_right fun h => hne h.2.symm
    · intro hn
      exact (hn (Finset.mem_univ _)).elim
    · intro B _ hne
      exact Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => hne h.1.symm
    · intro hn
      exact (hn (Finset.mem_univ _)).elim
  rw [hdecomp]
  refine Finset.measurable_sum _ fun B _ => Finset.measurable_sum _ fun B' _ => ?_
  have h1 : MeasurableSet {p : Label V × Label V | p.1.2 = B} :=
    (measurable_snd.comp measurable_fst) (show MeasurableSet ({B} : Set (Finset V)) from trivial)
  have h2 : MeasurableSet {p : Label V × Label V | p.2.2 = B'} :=
    (measurable_snd.comp measurable_snd) (show MeasurableSet ({B'} : Set (Finset V)) from trivial)
  exact Measurable.ite (h1.inter h2)
    ((hf B B').comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)))
    measurable_const

private lemma integral_label_pair_eq (f : Label V × Label V → ℝ)
    (hf : ∀ B B' : Finset V, Measurable (fun w : Dir × Dir => f ((w.1, B), (w.2, B'))))
    (hb : ∀ B B' : Finset V, ∃ C : ℝ, ∀ w : Dir × Dir, ‖f ((w.1, B), (w.2, B'))‖ ≤ C) :
    ∫ p : Label V × Label V, f p ∂((labelMeasure V).prod (labelMeasure V)) =
      ∑ B : Finset V, ∑ B' : Finset V,
        ∫ w : Dir × Dir, f ((w.1, B), (w.2, B')) ∂(dirMeasure.prod dirMeasure) := by
  have : IsFiniteMeasure (labelMeasure V) := labelMeasure_finite
  have hm := measurable_label_pair_fun hf
  choose C hC using hb
  let M : ℝ := ∑ B : Finset V, ∑ B' : Finset V, |C B B'|
  have hbd : ∀ p : Label V × Label V, ‖f p‖ ≤ M := by
    intro p
    refine (hC p.1.2 p.2.2 (p.1.1, p.2.1)).trans ((le_abs_self _).trans ?_)
    refine (Finset.single_le_sum (f := fun B' => |C p.1.2 B'|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ p.2.2)).trans ?_
    exact Finset.single_le_sum (f := fun B => ∑ B', |C B B'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p.1.2)
  have hi : Integrable f ((labelMeasure V).prod (labelMeasure V)) :=
    Integrable.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall hbd)
  have hsec : ∀ p : Label V, Integrable (fun p' => f (p, p')) (labelMeasure V) := fun p =>
    Integrable.of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun p' => hbd (p, p'))
  have htwo : ∀ B B' : Finset V,
      Integrable (fun w : Dir × Dir => f ((w.1, B), (w.2, B')))
        (dirMeasure.prod dirMeasure) := fun B B' =>
    Integrable.of_bound (hf B B').aestronglyMeasurable (C B B')
      (Filter.Eventually.of_forall (hC B B'))
  have hinner : ∀ p : Label V,
      ∫ p', f (p, p') ∂labelMeasure V =
        ∑ B' : Finset V, ∫ z', f (p, (z', B')) ∂dirMeasure := by
    intro p
    have h1 := integral_prod_symm (μ := dirMeasure) (ν := (Measure.count : Measure (Finset V)))
      (fun p' => f (p, p')) (hsec p)
    rwa [integral_count] at h1
  rw [integral_prod f hi]
  have h2 := integral_prod_symm (μ := dirMeasure) (ν := (Measure.count : Measure (Finset V)))
    (fun p => ∫ p', f (p, p') ∂labelMeasure V) hi.integral_prod_left
  rw [integral_count] at h2
  refine h2.trans (Finset.sum_congr rfl fun B _ => ?_)
  simp_rw [hinner]
  rw [integral_finsetSum _ fun B' _ => (htwo B B').integral_prod_left]
  exact Finset.sum_congr rfl fun B' _ => (integral_prod _ (htwo B B')).symm

omit [DecidableEq V] in
private lemma sum_finset_by_card (A : Finset V) (f : Finset V → ℝ)
    (hf0 : ∀ B : Finset V, ¬ (B ⊆ A ∧ 2 * B.card ≤ A.card) → f B = 0) :
    ∑ B : Finset V, f B =
      ∑ ν ∈ Finset.range (A.card / 2 + 1), ∑ B ∈ A.powersetCard ν, f B := by
  have h1 : ∑ B : Finset V, f B = ∑ B ∈ A.powerset, f B := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun B _ hnot =>
      hf0 B fun h => hnot (Finset.mem_powerset.mpr h.1)
  rw [h1, Finset.sum_powerset]
  symm
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun ν _ hnot => ?_
  refine Finset.sum_eq_zero fun B hB => hf0 B fun h => hnot ?_
  rw [Finset.mem_range, ← (Finset.mem_powersetCard.mp hB).2]
  omega

private lemma integral_angle_partNorm_eq_sectors {A A' : Finset V} (hd : Disjoint A A')
    (Ψ : Cfg V → ℂ) :
    ∫ p : Label V × Label V,
      angle (dirVec p.1.1) (dirVec p.2.1) *
        partNorm (A ∪ A') (fun σ => cellVec A p.1 σ * cellVec A' p.2 σ) Ψ
      ∂((labelMeasure V).prod (labelMeasure V)) =
    ∑ ν ∈ Finset.range (A.card / 2 + 1), ∑ ν' ∈ Finset.range (A'.card / 2 + 1),
      ∫ w : Dir × Dir,
        ((((A.card - 2 * ν : ℕ) : ℝ) + 1) * (((A'.card - 2 * ν' : ℕ) : ℝ) + 1)) *
          angle (dirVec w.1) (dirVec w.2) *
          quad (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') Ψ
        ∂(dirMeasure.prod dirMeasure) := by
  let F : Label V × Label V → ℝ := fun p =>
    angle (dirVec p.1.1) (dirVec p.2.1) *
      partNorm (A ∪ A') (fun σ => cellVec A p.1 σ * cellVec A' p.2 σ) Ψ
  have hmeasF : ∀ B B' : Finset V,
      Measurable (fun w : Dir × Dir => F ((w.1, B), (w.2, B'))) := by
    intro B B'
    have hang_m : Measurable (fun w : Dir × Dir => angle (dirVec w.1) (dirVec w.2)) :=
      measurable_angle_dir measurable_fst measurable_snd
    have hpn_m : Measurable (fun w : Dir × Dir =>
        partNorm (A ∪ A') (fun σ => cellVec A (w.1, B) σ * cellVec A' (w.2, B') σ) Ψ) := by
      refine measurable_partNorm_fun (A ∪ A')
        (fun w : Dir × Dir => fun σ => cellVec A (w.1, B) σ * cellVec A' (w.2, B') σ)
        (fun σ => ?_) Ψ
      have hm1 : Measurable (fun w : Dir × Dir => cellVec A (w.1, B) σ) :=
        (measurable_cellVec_label A σ).comp (measurable_fst.prodMk measurable_const)
      have hm2 : Measurable (fun w : Dir × Dir => cellVec A' (w.2, B') σ) :=
        (measurable_cellVec_label A' σ).comp (measurable_snd.prodMk measurable_const)
      exact hm1.mul hm2
    exact hang_m.mul hpn_m
  have hboundF : ∀ B B' : Finset V,
      ∃ C : ℝ, ∀ w : Dir × Dir, ‖F ((w.1, B), (w.2, B'))‖ ≤ C := by
    intro B B'
    obtain ⟨MA, hMA0, hMA⟩ := cellVec_bounded A
    obtain ⟨MA', hMA'0, hMA'⟩ := cellVec_bounded A'
    let K : ℝ := (Fintype.card (Cfg V) : ℝ) *
      ((Fintype.card (Cfg V) : ℝ) * (MA * MA' * ∑ σ : Cfg V, ‖Ψ σ‖)) ^ 2
    refine ⟨K, fun w => ?_⟩
    have hang0 : 0 ≤ angle (dirVec w.1) (dirVec w.2) :=
      angle_dir_nonneg _ _ (dirVec_unit w.1) (dirVec_unit w.2)
    have hang1 : angle (dirVec w.1) (dirVec w.2) ≤ 1 := by
      unfold angle; nlinarith [sq_nonneg ‖ip (dirVec w.1) (dirVec w.2)‖]
    have hpn0 : 0 ≤ partNorm (A ∪ A')
        (fun σ => cellVec A (w.1, B) σ * cellVec A' (w.2, B') σ) Ψ :=
      partNorm_nn _ _ _
    rw [Real.norm_of_nonneg (mul_nonneg hang0 hpn0)]
    refine (mul_le_of_le_one_left hpn0 hang1).trans ?_
    unfold partNorm
    refine (Finset.sum_le_sum
      (g := fun _ : Cfg V =>
        ((Fintype.card (Cfg V) : ℝ) * (MA * MA' * ∑ σ : Cfg V, ‖Ψ σ‖)) ^ 2)
      fun τ _ => ?_).trans ?_
    · split_ifs
      · have hinner_le : ‖∑ σ : Cfg V,
            if ∀ y, y ∉ A ∪ A' → σ y = τ y then
              conj (cellVec A (w.1, B) σ * cellVec A' (w.2, B') σ) * Ψ σ else 0‖ ≤
            (Fintype.card (Cfg V) : ℝ) * (MA * MA' * ∑ σ : Cfg V, ‖Ψ σ‖) := by
          refine (norm_sum_le _ _).trans ?_
          have hsum_ψ : 0 ≤ ∑ σ : Cfg V, ‖Ψ σ‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
          calc
            ∑ σ : Cfg V, ‖if ∀ y, y ∉ A ∪ A' → σ y = τ y then
                conj (cellVec A (w.1, B) σ * cellVec A' (w.2, B') σ) * Ψ σ else 0‖
              ≤ ∑ _σ : Cfg V, MA * MA' * ∑ σ' : Cfg V, ‖Ψ σ'‖ := by
                refine Finset.sum_le_sum fun σ _ => ?_
                split_ifs
                · rw [norm_mul, Complex.norm_conj, norm_mul]
                  have h1 : ‖cellVec A (w.1, B) σ‖ * ‖cellVec A' (w.2, B') σ‖ ≤ MA * MA' :=
                    mul_le_mul (hMA (w.1, B) σ) (hMA' (w.2, B') σ) (norm_nonneg _) hMA0
                  have h2 : ‖Ψ σ‖ ≤ ∑ σ' : Cfg V, ‖Ψ σ'‖ :=
                    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ σ)
                  exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hMA0 hMA'0)
                · rw [norm_zero]
                  positivity
            _ = (Fintype.card (Cfg V) : ℝ) * (MA * MA' * ∑ σ' : Cfg V, ‖Ψ σ'‖) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact pow_le_pow_left₀ (norm_nonneg _) hinner_le 2
      · positivity
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [integral_label_pair_eq F hmeasF hboundF]
  have hz : partNorm (A ∪ A') (fun _ => 0) Ψ = 0 := by simp [partNorm]
  have hz1 : ∀ B : Finset V, ¬ (B ⊆ A ∧ 2 * B.card ≤ A.card) →
      ∀ B' : Finset V, ∀ w : Dir × Dir, F ((w.1, B), (w.2, B')) = 0 := by
    intro B hB B' w
    dsimp only [F]
    have hcv : (fun σ => cellVec A (w.1, B) σ * cellVec A' (w.2, B') σ) = fun _ => 0 := by
      funext σ
      simp [cellVec, hB]
    rw [hcv, hz, mul_zero]
  have hz2 : ∀ B' : Finset V, ¬ (B' ⊆ A' ∧ 2 * B'.card ≤ A'.card) →
      ∀ B : Finset V, ∀ w : Dir × Dir, F ((w.1, B), (w.2, B')) = 0 := by
    intro B' hB' B w
    dsimp only [F]
    have hcv : (fun σ => cellVec A (w.1, B) σ * cellVec A' (w.2, B') σ) = fun _ => 0 := by
      funext σ
      have : cellVec A' (w.2, B') σ = 0 := by simp [cellVec, hB']
      rw [this, mul_zero]
    rw [hcv, hz, mul_zero]
  rw [sum_finset_by_card A _ fun B hB =>
    Finset.sum_eq_zero fun B' _ => by simp [hz1 B hB B']]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hinner_card : ∀ B : Finset V,
      ∑ B' : Finset V, ∫ w : Dir × Dir, F ((w.1, B), (w.2, B')) ∂(dirMeasure.prod dirMeasure) =
      ∑ ν' ∈ Finset.range (A'.card / 2 + 1), ∑ B' ∈ A'.powersetCard ν',
        ∫ w : Dir × Dir, F ((w.1, B), (w.2, B')) ∂(dirMeasure.prod dirMeasure) := fun B =>
    sum_finset_by_card A' _ fun B' hB' => by simp [hz2 B' hB' B]
  simp_rw [hinner_card]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν' hν' => ?_
  have hν_le : 2 * ν ≤ A.card := by rw [Finset.mem_range] at hν; omega
  have hν'_le : 2 * ν' ≤ A'.card := by rw [Finset.mem_range] at hν'; omega
  have hiF : ∀ B B' : Finset V,
      Integrable (fun w : Dir × Dir => F ((w.1, B), (w.2, B'))) (dirMeasure.prod dirMeasure) := by
    intro B B'
    obtain ⟨C, hC⟩ := hboundF B B'
    exact Integrable.of_bound (hmeasF B B').aestronglyMeasurable C
      (Filter.Eventually.of_forall (hC))
  rw [← Finset.sum_congr rfl fun B (_ : B ∈ A.powersetCard ν) =>
    integral_finsetSum (A'.powersetCard ν') fun B' _ => hiF B B',
    ← integral_finsetSum (A.powersetCard ν) fun B _ =>
      integrable_finsetSum (A'.powersetCard ν') fun B' _ => hiF B B']
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only [F]
  simp_rw [← Finset.mul_sum]
  rw [sum_partNorm_cellVec_mul hd w.1 w.2 ν ν' hν_le hν'_le Ψ]
  ring

/-- **First-moment two-cell spin-angle inequality (Equation (10.3) of Lemma 10.2)**:
For any two disjoint sets of spin sites `A, A' ⊆ V`, any spin threshold `m ≥ 1`, and
any spin state `Ψ : Cfg V → ℂ`,
`∬ t(χ, χ') |⟨b_A ⊗ b_{A'}, Ψ⟩|² dω ≤ (4 / m) ‖Ψ‖² + (20 / m²) ∑_{p ≠ q ∈ A ∪ A'} ⟨P_{pq}⟩_Ψ + 1(|A| < m ∨ |A'| < m) ‖Ψ‖²`,
with universal constants `4`, `20`, `1` independent of `V`, `|A|`, `|A'|`, and `m`. -/
theorem two_cell_angle_integral_le {A A' : Finset V} (hd : Disjoint A A')
    {m : ℕ} (hm1 : 1 ≤ m) (Ψ : Cfg V → ℂ) :
    ∫ p : Label V × Label V,
      angle (dirVec p.1.1) (dirVec p.2.1) *
        partNorm (A ∪ A') (fun σ => cellVec A p.1 σ * cellVec A' p.2 σ) Ψ
      ∂((labelMeasure V).prod (labelMeasure V)) ≤
    (4 / (m : ℝ)) * sqn Ψ +
      (20 / (m : ℝ) ^ 2) * pairSum (A ∪ A') Ψ +
      (if A.card < m ∨ A'.card < m then sqn Ψ else 0) := by
  rw [integral_angle_partNorm_eq_sectors hd Ψ]
  let RA := Finset.range (A.card / 2 + 1)
  let RA' := Finset.range (A'.card / 2 + 1)
  let Q (ν ν' : ℕ) : Op V := spinProj A (A.card - 2 * ν) * spinProj A' (A'.card - 2 * ν')
  have hQ_nn : ∀ ν ν', 0 ≤ quad (Q ν ν') Ψ := fun ν ν' => by
    have hp := sector_joint_proj hd (A.card - 2 * ν) (A'.card - 2 * ν')
    exact quad_proj_nonneg_op _ hp.1 hp.2 Ψ
  have hsumQ : ∑ ν ∈ RA, ∑ ν' ∈ RA', quad (Q ν ν') Ψ = sqn Ψ := by
    simp_rw [← quad_finset_sum_op]
    have hop : ∑ ν ∈ RA, ∑ ν' ∈ RA', Q ν ν' = (1 : Op V) := by
      dsimp only [Q, RA, RA']
      rw [← Finset.sum_mul_sum, (spinProj_facts A).2.2.2, (spinProj_facts A').2.2.2, one_mul]
    rw [hop, quad_one_eq_sqn]
  have hsumP_A : ∀ ν, ∑ ν' ∈ RA', quad (Q ν ν') Ψ = quad (spinProj A (A.card - 2 * ν)) Ψ := by
    intro ν
    rw [← quad_finset_sum_op]
    dsimp only [Q, RA']
    rw [← Finset.mul_sum, (spinProj_facts A').2.2.2, mul_one]
  have hsumP_A' : ∀ ν', ∑ ν ∈ RA, quad (Q ν ν') Ψ = quad (spinProj A' (A'.card - 2 * ν')) Ψ := by
    intro ν'
    rw [← quad_finset_sum_op]
    dsimp only [Q, RA]
    rw [← Finset.sum_mul, (spinProj_facts A).2.2.2, one_mul]
  by_cases hcrowd : A.card < m ∨ A'.card < m
  · rw [ite_eq_left hcrowd]
    have h1 : ∑ ν ∈ RA, ∑ ν' ∈ RA',
        ∫ w : Dir × Dir,
          ((((A.card - 2 * ν : ℕ) : ℝ) + 1) * (((A'.card - 2 * ν' : ℕ) : ℝ) + 1)) *
            angle (dirVec w.1) (dirVec w.2) *
            quad (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') Ψ
          ∂(dirMeasure.prod dirMeasure) ≤
        ∑ ν ∈ RA, ∑ ν' ∈ RA', quad (Q ν ν') Ψ := by
      refine Finset.sum_le_sum fun ν hν => Finset.sum_le_sum fun ν' hν' => ?_
      have hν_le : 2 * ν ≤ A.card := by dsimp [RA] at hν; rw [Finset.mem_range] at hν; omega
      have hν'_le : 2 * ν' ≤ A'.card := by dsimp [RA'] at hν'; rw [Finset.mem_range] at hν'; omega
      exact sector_angle_integral_le_quad_disjoint hd hν_le hν'_le Ψ
    rw [hsumQ] at h1
    have hsq_nn : 0 ≤ sqn Ψ := sqn_nn Ψ
    have hp_nn : 0 ≤ pairSum (A ∪ A') Ψ := by
      rw [← quad_pairOpSum_eq_pairSum]
      exact quad_pairOpSum_nonneg _ Ψ
    have hextra : 0 ≤ (4 / (m : ℝ)) * sqn Ψ + (20 / (m : ℝ) ^ 2) * pairSum (A ∪ A') Ψ := by
      positivity
    linarith
  · rw [ite_eq_right hcrowd, add_zero]
    rw [not_or, not_lt, not_lt] at hcrowd
    rcases hcrowd with ⟨hmA, hmA'⟩
    have hpairQ_nn : ∀ ν ν', 0 ≤ quad (pairOpSum (A ∪ A') * Q ν ν') Ψ := fun ν ν' => by
      have hp := sector_joint_proj hd (A.card - 2 * ν) (A'.card - 2 * ν')
      have hc : Commute (Q ν ν') (pairOpSum (A ∪ A')) :=
        (spinProj_commute_pairOpSum_of_subset Finset.subset_union_left (A.card - 2 * ν)).mul_left
          (spinProj_commute_pairOpSum_of_subset Finset.subset_union_right (A'.card - 2 * ν'))
      exact quad_pairOpSum_mul_proj_nonneg hp.1 hp.2 hc Ψ
    have hpairA_nn : ∀ ν, 0 ≤ quad (pairOpSum A * spinProj A (A.card - 2 * ν)) Ψ := fun ν => by
      have hp := (spinProj_facts A).1 (A.card - 2 * ν)
      exact quad_pairOpSum_mul_proj_nonneg hp.1 hp.2.1
        (spinProj_commute_pairOpSum_of_subset (Finset.Subset.refl A) _) Ψ
    have hpairA'_nn : ∀ ν', 0 ≤ quad (pairOpSum A' * spinProj A' (A'.card - 2 * ν')) Ψ := fun ν' => by
      have hp := (spinProj_facts A').1 (A'.card - 2 * ν')
      exact quad_pairOpSum_mul_proj_nonneg hp.1 hp.2.1
        (spinProj_commute_pairOpSum_of_subset (Finset.Subset.refl A') _) Ψ
    have hpt : ∀ ν ∈ RA, ∀ ν' ∈ RA',
        ∫ w : Dir × Dir,
          ((((A.card - 2 * ν : ℕ) : ℝ) + 1) * (((A'.card - 2 * ν' : ℕ) : ℝ) + 1)) *
            angle (dirVec w.1) (dirVec w.2) *
            quad (topProj A (dirVec w.1) ν * topProj A' (dirVec w.2) ν') Ψ
          ∂(dirMeasure.prod dirMeasure) ≤
        ((4 / (m : ℝ)) * quad (Q ν ν') Ψ +
          (4 / (m : ℝ) ^ 2) * quad (pairOpSum (A ∪ A') * Q ν ν') Ψ) +
        (if A.card < 4 * ν then quad (Q ν ν') Ψ else 0) +
        (if A'.card < 4 * ν' then quad (Q ν ν') Ψ else 0) := by
      intro ν hν ν' hν'
      have hν_le : 2 * ν ≤ A.card := by dsimp [RA] at hν; rw [Finset.mem_range] at hν; omega
      have hν'_le : 2 * ν' ≤ A'.card := by dsimp [RA'] at hν'; rw [Finset.mem_range] at hν'; omega
      by_cases h4A : 4 * ν ≤ A.card
      · by_cases h4A' : 4 * ν' ≤ A'.card
        · have hs := sector_angle_integral_le_small_flips hd hm1 hmA hmA' h4A h4A' Ψ
          have hnA : ¬ A.card < 4 * ν := not_lt.mpr h4A
          have hnA' : ¬ A'.card < 4 * ν' := not_lt.mpr h4A'
          rw [ite_eq_right hnA, ite_eq_right hnA', add_zero, add_zero]
          exact hs
        · have hltA' : A'.card < 4 * ν' := lt_of_not_ge h4A'
          have hs := sector_angle_integral_le_quad_disjoint hd hν_le hν'_le Ψ
          rw [ite_eq_left hltA']
          have h01 : 0 ≤ (4 / (m : ℝ)) * quad (Q ν ν') Ψ +
              (4 / (m : ℝ) ^ 2) * quad (pairOpSum (A ∪ A') * Q ν ν') Ψ :=
            add_nonneg (mul_nonneg (by positivity) (hQ_nn ν ν'))
              (mul_nonneg (by positivity) (hpairQ_nn ν ν'))
          have h02 : 0 ≤ (if A.card < 4 * ν then quad (Q ν ν') Ψ else 0) := by
            split_ifs <;> [exact hQ_nn ν ν'; exact le_rfl]
          linarith
      · have hltA : A.card < 4 * ν := lt_of_not_ge h4A
        have hs := sector_angle_integral_le_quad_disjoint hd hν_le hν'_le Ψ
        rw [ite_eq_left hltA]
        have h01 : 0 ≤ (4 / (m : ℝ)) * quad (Q ν ν') Ψ +
            (4 / (m : ℝ) ^ 2) * quad (pairOpSum (A ∪ A') * Q ν ν') Ψ :=
          add_nonneg (mul_nonneg (by positivity) (hQ_nn ν ν'))
            (mul_nonneg (by positivity) (hpairQ_nn ν ν'))
        have h02 : 0 ≤ (if A'.card < 4 * ν' then quad (Q ν ν') Ψ else 0) := by
          split_ifs <;> [exact hQ_nn ν ν'; exact le_rfl]
        linarith
    refine (Finset.sum_le_sum fun ν hν => Finset.sum_le_sum fun ν' hν' => hpt ν hν ν' hν').trans ?_
    simp_rw [Finset.sum_add_distrib]
    have hsum_pairQ : ∑ ν ∈ RA, ∑ ν' ∈ RA', quad (pairOpSum (A ∪ A') * Q ν ν') Ψ =
        pairSum (A ∪ A') Ψ := by
      simp_rw [← quad_finset_sum_op]
      have hop : ∑ ν ∈ RA, ∑ ν' ∈ RA', pairOpSum (A ∪ A') * Q ν ν' = pairOpSum (A ∪ A') := by
        simp_rw [← Finset.mul_sum]
        dsimp only [Q, RA, RA']
        rw [← Finset.sum_mul_sum, (spinProj_facts A).2.2.2, (spinProj_facts A').2.2.2,
          one_mul, mul_one]
      rw [hop, quad_pairOpSum_eq_pairSum]
    have hmain1 : ∑ ν ∈ RA, ∑ ν' ∈ RA', (4 / (m : ℝ)) * quad (Q ν ν') Ψ =
        (4 / (m : ℝ)) * sqn Ψ := by
      simp_rw [← Finset.mul_sum]
      rw [hsumQ]
    have hmain2 : ∑ ν ∈ RA, ∑ ν' ∈ RA',
        (4 / (m : ℝ) ^ 2) * quad (pairOpSum (A ∪ A') * Q ν ν') Ψ =
        (4 / (m : ℝ) ^ 2) * pairSum (A ∪ A') Ψ := by
      simp_rw [← Finset.mul_sum]
      rw [hsum_pairQ]
    have hmanyA : ∑ ν ∈ RA, ∑ ν' ∈ RA',
        (if A.card < 4 * ν then quad (Q ν ν') Ψ else 0) ≤
        (8 / (m : ℝ) ^ 2) * pairSum (A ∪ A') Ψ := by
      have h1 : ∑ ν ∈ RA, ∑ ν' ∈ RA', (if A.card < 4 * ν then quad (Q ν ν') Ψ else 0) =
          ∑ ν ∈ RA, if A.card < 4 * ν then quad (spinProj A (A.card - 2 * ν)) Ψ else 0 := by
        refine Finset.sum_congr rfl fun ν _ => ?_
        by_cases hlt : A.card < 4 * ν
        · simp only [ite_eq_left hlt, hsumP_A ν]
        · simp [ite_eq_right hlt]
      rw [h1]
      refine (Finset.sum_le_sum
        (g := fun ν => (8 / (m : ℝ) ^ 2) * quad (pairOpSum A * spinProj A (A.card - 2 * ν)) Ψ)
        fun ν hν => ?_).trans ?_
      · have hν_le : 2 * ν ≤ A.card := by dsimp [RA] at hν; rw [Finset.mem_range] at hν; omega
        split_ifs with hlt
        · exact quad_spinProj_le_of_many_flips hm1 hmA hν_le hlt Ψ
        · exact mul_nonneg (by positivity) (hpairA_nn ν)
      · rw [← Finset.mul_sum, ← quad_finset_sum_op, ← Finset.mul_sum]
        dsimp only [RA]
        rw [(spinProj_facts A).2.2.2, mul_one, quad_pairOpSum_eq_pairSum]
        exact mul_le_mul_of_nonneg_left
          (pairSum_mono_subset Finset.subset_union_left Ψ) (by positivity)
    have hmanyA' : ∑ ν ∈ RA, ∑ ν' ∈ RA',
        (if A'.card < 4 * ν' then quad (Q ν ν') Ψ else 0) ≤
        (8 / (m : ℝ) ^ 2) * pairSum (A ∪ A') Ψ := by
      rw [Finset.sum_comm]
      have h1 : ∑ ν' ∈ RA', ∑ ν ∈ RA, (if A'.card < 4 * ν' then quad (Q ν ν') Ψ else 0) =
          ∑ ν' ∈ RA', if A'.card < 4 * ν' then quad (spinProj A' (A'.card - 2 * ν')) Ψ else 0 := by
        refine Finset.sum_congr rfl fun ν' _ => ?_
        by_cases hlt : A'.card < 4 * ν'
        · simp only [ite_eq_left hlt, hsumP_A' ν']
        · simp [ite_eq_right hlt]
      rw [h1]
      refine (Finset.sum_le_sum
        (g := fun ν' => (8 / (m : ℝ) ^ 2) * quad (pairOpSum A' * spinProj A' (A'.card - 2 * ν')) Ψ)
        fun ν' hν' => ?_).trans ?_
      · have hν'_le : 2 * ν' ≤ A'.card := by dsimp [RA'] at hν'; rw [Finset.mem_range] at hν'; omega
        split_ifs with hlt
        · exact quad_spinProj_le_of_many_flips hm1 hmA' hν'_le hlt Ψ
        · exact mul_nonneg (by positivity) (hpairA'_nn ν')
      · rw [← Finset.mul_sum, ← quad_finset_sum_op, ← Finset.mul_sum]
        dsimp only [RA']
        rw [(spinProj_facts A').2.2.2, mul_one, quad_pairOpSum_eq_pairSum]
        exact mul_le_mul_of_nonneg_left
          (pairSum_mono_subset Finset.subset_union_right Ψ) (by positivity)
    rw [hmain1, hmain2]
    have h20 : (4 / (m : ℝ) ^ 2) * pairSum (A ∪ A') Ψ +
        (8 / (m : ℝ) ^ 2) * pairSum (A ∪ A') Ψ +
        (8 / (m : ℝ) ^ 2) * pairSum (A ∪ A') Ψ =
        (20 / (m : ℝ) ^ 2) * pairSum (A ∪ A') Ψ := by ring
    linarith

/-- Bloch-direction squared-difference version of Equation (10.3) on two disjoint cells,
combining `‖blochDir χ - blochDir χ'‖² = 4 * angle χ χ'` with `two_cell_angle_integral_le`. -/
theorem two_cell_blochDir_sub_sq_integral_le {A A' : Finset V} (hd : Disjoint A A')
    {m : ℕ} (hm1 : 1 ≤ m) (Ψ : Cfg V → ℂ) :
    ∫ p : Label V × Label V,
      ‖blochDir (dirVec p.1.1) - blochDir (dirVec p.2.1)‖ ^ 2 *
        partNorm (A ∪ A') (fun σ => cellVec A p.1 σ * cellVec A' p.2 σ) Ψ
      ∂((labelMeasure V).prod (labelMeasure V)) ≤
    (16 / (m : ℝ)) * sqn Ψ +
      (80 / (m : ℝ) ^ 2) * pairSum (A ∪ A') Ψ +
      (if A.card < m ∨ A'.card < m then 4 * sqn Ψ else 0) := by
  have hunit : ∀ z : Dir, ∑ i : Fin 2, ‖dirVec z i‖ ^ 2 = 1 := fun z => by
    have h := dirVec_normSq z
    simpa only [Fin.sum_univ_two, Complex.normSq_eq_norm_sq] using h
  have hcongr : (fun p : Label V × Label V =>
      ‖blochDir (dirVec p.1.1) - blochDir (dirVec p.2.1)‖ ^ 2 *
        partNorm (A ∪ A') (fun σ => cellVec A p.1 σ * cellVec A' p.2 σ) Ψ) =
      fun p : Label V × Label V =>
        4 * (angle (dirVec p.1.1) (dirVec p.2.1) *
          partNorm (A ∪ A') (fun σ => cellVec A p.1 σ * cellVec A' p.2 σ) Ψ) := by
    funext p
    rw [norm_blochDir_sub_sq_eq_four_mul_angle (hunit p.1.1) (hunit p.2.1), mul_assoc]
  rw [hcongr, integral_const_mul]
  have hmain := mul_le_mul_of_nonneg_left (two_cell_angle_integral_le hd hm1 Ψ)
    (by norm_num : (0 : ℝ) ≤ 4)
  refine hmain.trans (le_of_eq ?_)
  split_ifs <;> ring

/-! ## Section 2: Multi-cell `allMeasure` form for `ampl` (Equation (10.3) across all cells) -/

/-- **Equation (10.3) for multi-cell label amplitudes `ampl cell X ω Ψ`**:
For any partition `cell : V → ι` of `V` into cells, hole set `X`, spin vector `Ψ` with
dummy spins on `X` (`Dummy X Ψ`), any two cell indices `i, i' : ι`, and any spin threshold
`m ≥ 1`, the integral over all cell labels `ω` of `|n_{ω_i} - n_{ω_{i'}}|² ‖f_ω‖²` is
bounded by `1(i ≠ i')` times `(16 / m) ‖Ψ‖² + (80 / m²) pairSum(A_i ∪ A_{i'}, Ψ) + 4 · 1(|A_i| < m ∨ |A_{i'}| < m) ‖Ψ‖²`. -/
theorem ampl_blochDir_sub_sq_integral_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ) (hΨ : Dummy X Ψ)
    (i i' : ι) {m : ℕ} (hm1 : 1 ≤ m) :
    let A := cellSites cell X i
    let A' := cellSites cell X i'
    Integrable (fun ω : ι → Label V =>
      ‖blochDir (dirVec (ω i).1) - blochDir (dirVec (ω i').1)‖ ^ 2 *
        ‖ampl cell X ω Ψ‖ ^ 2) (allMeasure V ι) ∧
    ∫ ω : ι → Label V,
      ‖blochDir (dirVec (ω i).1) - blochDir (dirVec (ω i').1)‖ ^ 2 *
        ‖ampl cell X ω Ψ‖ ^ 2 ∂(allMeasure V ι) ≤
      if i = i' then 0
      else (16 / (m : ℝ)) * sqn Ψ +
        (80 / (m : ℝ) ^ 2) * pairSum (A ∪ A') Ψ +
        (if A.card < m ∨ A'.card < m then 4 * sqn Ψ else 0) := by
  intro A A'
  by_cases hii' : i = i'
  · subst hii'
    have : IsFiniteMeasure (labelMeasure V) := labelMeasure_finite
    have : IsFiniteMeasure (allMeasure V ι) := by unfold allMeasure; infer_instance
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, ↓reduceIte, integral_zero, le_rfl]
    exact ⟨integrable_const 0, trivial⟩
  · rw [ite_eq_right hii']
    have hd : Disjoint A A' := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      have h1 : cell y = i := (Finset.mem_filter.mp hy).2.1
      have h2 : cell y = i' := (Finset.mem_filter.mp hy').2.1
      exact hii' (h1.symm.trans h2)
    have hunit : ∀ z : Dir, ∑ j : Fin 2, ‖dirVec z j‖ ^ 2 = 1 := fun z => by
      have h := dirVec_normSq z
      simpa only [Fin.sum_univ_two, Complex.normSq_eq_norm_sq] using h
    let ρ : Label V → Label V → Cfg V → ℂ := fun p p' σ =>
      ((Real.sqrt (4 * angle (dirVec p.1) (dirVec p'.1)) : ℝ) : ℂ) *
        (cellVec A p σ * cellVec A' p' σ)
    have hρ_meas : ∀ σ : Cfg V, Measurable (fun q : Label V × Label V => ρ q.1 q.2 σ) := by
      intro σ
      have hang_m : Measurable (fun q : Label V × Label V =>
          angle (dirVec q.1.1) (dirVec q.2.1)) :=
        measurable_angle_dir (measurable_fst.comp measurable_fst)
          (measurable_fst.comp measurable_snd)
      have hsc_m : Measurable (fun q : Label V × Label V =>
          ((Real.sqrt (4 * angle (dirVec q.1.1) (dirVec q.2.1)) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          (Real.continuous_sqrt.measurable.comp (measurable_const.mul hang_m))
      exact hsc_m.mul
        (((measurable_cellVec_label A σ).comp measurable_fst).mul
          ((measurable_cellVec_label A' σ).comp measurable_snd))
    obtain ⟨MA, hMA0, hMA⟩ := cellVec_bounded A
    obtain ⟨MA', hMA'0, hMA'⟩ := cellVec_bounded A'
    have hρ_bd : ∃ M : ℝ, ∀ p p' σ, ‖ρ p p' σ‖ ≤ M := by
      refine ⟨2 * (MA * MA'), fun p p' σ => ?_⟩
      dsimp only [ρ]
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hang1 : angle (dirVec p.1) (dirVec p'.1) ≤ 1 := by
        unfold angle; nlinarith [sq_nonneg ‖ip (dirVec p.1) (dirVec p'.1)‖]
      have hsqrt_le : Real.sqrt (4 * angle (dirVec p.1) (dirVec p'.1)) ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      exact mul_le_mul hsqrt_le
        (mul_le_mul (hMA p σ) (hMA' p' σ) (norm_nonneg _) hMA0)
        (by positivity) zero_le_two
    have hρ_T : ∀ p p' σ τ, (∀ y ∈ A ∪ A', σ y = τ y) → ρ p p' σ = ρ p p' τ := by
      intro p p' σ τ hστ
      dsimp only [ρ]
      rw [cellVec_congr A p σ τ (fun y hy => hστ y (Finset.mem_union_left _ hy)),
        cellVec_congr A' p' σ τ (fun y hy => hστ y (Finset.mem_union_right _ hy))]
    have htwo := integral_two_cells cell X (A ∪ A') Ψ hΨ i i' hii' rfl ρ
      hρ_meas hρ_bd hρ_T (fun _ _ => True) MeasurableSet.univ
    simp only [ite_true] at htwo
    have hpoint_ω : (fun ω : ι → Label V =>
        ‖∑ σ : Cfg V, conj (ρ (ω i) (ω i') σ *
          ∏ k ∈ (Finset.univ.erase i).erase i',
            cellVec (cellSites cell X k) (ω k) σ) * Ψ σ‖ ^ 2) =
        fun ω : ι → Label V =>
          ‖blochDir (dirVec (ω i).1) - blochDir (dirVec (ω i').1)‖ ^ 2 *
            ‖ampl cell X ω Ψ‖ ^ 2 := by
      funext ω
      let c : ℝ := Real.sqrt (4 * angle (dirVec (ω i).1) (dirVec (ω i').1))
      have hc_sq : c ^ 2 = ‖blochDir (dirVec (ω i).1) - blochDir (dirVec (ω i').1)‖ ^ 2 := by
        dsimp only [c]
        have hang0 : 0 ≤ 4 * angle (dirVec (ω i).1) (dirVec (ω i').1) :=
          mul_nonneg (by norm_num)
            (angle_dir_nonneg _ _ (dirVec_unit _) (dirVec_unit _))
        rw [Real.sq_sqrt hang0,
          norm_blochDir_sub_sq_eq_four_mul_angle (hunit _) (hunit _)]
      have hprod_eq : ∀ σ : Cfg V,
          ρ (ω i) (ω i') σ *
            (∏ k ∈ (Finset.univ.erase i).erase i', cellVec (cellSites cell X k) (ω k) σ) =
          (c : ℂ) * ∏ k : ι, cellVec (cellSites cell X k) (ω k) σ := by
        intro σ
        dsimp only [ρ, c, A, A']
        rw [mul_assoc]
        congr 1
        have hi_mem : i' ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hii', Finset.mem_univ i'⟩
        rw [← Finset.mul_prod_erase (Finset.univ : Finset ι)
          (fun k => cellVec (cellSites cell X k) (ω k) σ) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i)
            (fun k => cellVec (cellSites cell X k) (ω k) σ) hi_mem,
          ← mul_assoc]
      simp_rw [hprod_eq, map_mul, Complex.conj_ofReal, mul_assoc, ← Finset.mul_sum]
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hc_sq]
      rfl
    have hpoint_p : (fun p : Label V × Label V => partNorm (A ∪ A') (ρ p.1 p.2) Ψ) =
        fun p : Label V × Label V =>
          ‖blochDir (dirVec p.1.1) - blochDir (dirVec p.2.1)‖ ^ 2 *
            partNorm (A ∪ A') (fun σ => cellVec A p.1 σ * cellVec A' p.2 σ) Ψ := by
      funext p
      dsimp only [ρ]
      rw [partNorm_smul_fun, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (mul_nonneg (by norm_num)
          (angle_dir_nonneg _ _ (dirVec_unit _) (dirVec_unit _))),
        norm_blochDir_sub_sq_eq_four_mul_angle (hunit _) (hunit _)]
    rw [hpoint_ω] at htwo
    rw [hpoint_p] at htwo
    exact ⟨htwo.1, htwo.2.le.trans (two_cell_blochDir_sub_sq_integral_le hd hm1 Ψ)⟩

end TwoCellAngle

/-! ## Section 3: Deterministic dyadic-shell overlap and crowded-cell hole bounds -/

section DeterministicShells

/-- Site `y` belongs to the `α`-thickened `m`-th dyadic shell `{x : 2^m ≤ r(x) < 2^{m+1}}`
when `dist(y, x) ≤ α · 2^{m+1}` for some `x` in that shell. -/
def InThickDyadicShell {α_type : Type*} (r : α_type → ℕ) (dist : α_type → α_type → ℕ)
    (α : ℝ) (m : ℕ) (y : α_type) : Prop :=
  ∃ x : α_type, 2 ^ m ≤ r x ∧ r x < 2 ^ (m + 1) ∧ (dist y x : ℝ) ≤ α * ((2 ^ (m + 1) : ℕ) : ℝ)

open Classical in
/-- **Deterministic bounded-overlap of thickened dyadic distance shells (Lemma 10.2)**:
For any `1`-Lipschitz integer distance `r` (`|r(y) - r(x)| ≤ dist(y, x)`) and widening
factor `0 ≤ α ≤ 1/4`, any point `y` lies in at most `3` thickened dyadic shells. -/
theorem card_thickDyadicShells_le_three {α_type : Type*}
    (r : α_type → ℕ) (dist : α_type → α_type → ℕ)
    (hlip₁ : ∀ x y, r x ≤ r y + dist y x)
    (hlip₂ : ∀ x y, r y ≤ r x + dist y x)
    {α : ℝ} (_hα0 : 0 ≤ α) (hα : α ≤ 1 / 4)
    (M : ℕ) (y : α_type) :
    ((Finset.range M).filter fun m => InThickDyadicShell r dist α m y).card ≤ 3 := by
  let S := (Finset.range M).filter fun m => InThickDyadicShell r dist α m y
  by_cases hS : S.Nonempty
  · let m₀ := S.min' hS
    have hm₀_mem : m₀ ∈ S := Finset.min'_mem S hS
    rcases (Finset.mem_filter.mp hm₀_mem).2 with ⟨x₀, _, hx₀_hi, hdist₀⟩
    have hry_lt : r y < 2 ^ (m₀ + 2) := by
      have hpow0 : ((2 ^ (m₀ + 1) : ℕ) : ℝ) = 2 * ((2 ^ m₀ : ℕ) : ℝ) := by
        rw [pow_succ']; push_cast; ring
      have hd₀ : (dist y x₀ : ℝ) ≤ (1 / 2 : ℝ) * ((2 ^ m₀ : ℕ) : ℝ) := by
        calc
          (dist y x₀ : ℝ) ≤ α * ((2 ^ (m₀ + 1) : ℕ) : ℝ) := hdist₀
          _ ≤ (1 / 4 : ℝ) * (2 * ((2 ^ m₀ : ℕ) : ℝ)) := by
              rw [hpow0]
              exact mul_le_mul_of_nonneg_right hα (by positivity)
          _ = (1 / 2 : ℝ) * ((2 ^ m₀ : ℕ) : ℝ) := by ring
      have hry_real : (r y : ℝ) < ((2 ^ (m₀ + 2) : ℕ) : ℝ) := by
        have h1 : (r y : ℝ) ≤ (r x₀ : ℝ) + (dist y x₀ : ℝ) := by exact_mod_cast hlip₂ x₀ y
        have h2 : (r x₀ : ℝ) < 2 * ((2 ^ m₀ : ℕ) : ℝ) := by
          rw [← hpow0]; exact_mod_cast hx₀_hi
        have hpow2 : ((2 ^ (m₀ + 2) : ℕ) : ℝ) = 4 * ((2 ^ m₀ : ℕ) : ℝ) := by
          rw [show m₀ + 2 = m₀ + 1 + 1 by omega, pow_succ', pow_succ']; push_cast; ring
        have hpos : (0 : ℝ) < ((2 ^ m₀ : ℕ) : ℝ) := by positivity
        rw [hpow2]
        linarith
      exact_mod_cast hry_real
    have hsub : S ⊆ Finset.Ico m₀ (m₀ + 3) := by
      intro m hm
      have hm₀_le : m₀ ≤ m := Finset.min'_le S m hm
      rcases (Finset.mem_filter.mp hm).2 with ⟨x, hx_lo, _, hdist⟩
      have hpow_m : ((2 ^ (m + 1) : ℕ) : ℝ) = 2 * ((2 ^ m : ℕ) : ℝ) := by
        rw [pow_succ']; push_cast; ring
      have hd_m : (dist y x : ℝ) ≤ (1 / 2 : ℝ) * ((2 ^ m : ℕ) : ℝ) := by
        calc
          (dist y x : ℝ) ≤ α * ((2 ^ (m + 1) : ℕ) : ℝ) := hdist
          _ ≤ (1 / 4 : ℝ) * (2 * ((2 ^ m : ℕ) : ℝ)) := by
              rw [hpow_m]
              exact mul_le_mul_of_nonneg_right hα (by positivity)
          _ = (1 / 2 : ℝ) * ((2 ^ m : ℕ) : ℝ) := by ring
      have h2m_le : 2 ^ m ≤ 2 * r y := by
        have h1 : (r x : ℝ) ≤ (r y : ℝ) + (dist y x : ℝ) := by exact_mod_cast hlip₁ x y
        have h2 : ((2 ^ m : ℕ) : ℝ) ≤ (r x : ℝ) := by exact_mod_cast hx_lo
        have hreal : ((2 ^ m : ℕ) : ℝ) ≤ 2 * (r y : ℝ) := by linarith
        exact_mod_cast hreal
      have h2m_lt : 2 ^ m < 2 ^ (m₀ + 3) := by
        calc
          2 ^ m ≤ 2 * r y := h2m_le
          _ < 2 * 2 ^ (m₀ + 2) := Nat.mul_lt_mul_of_pos_left hry_lt (by norm_num)
          _ = 2 ^ (m₀ + 3) := (pow_succ' 2 (m₀ + 2)).symm
      have hm_lt : m < m₀ + 3 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2m_lt
      exact Finset.mem_Ico.mpr ⟨hm₀_le, hm_lt⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Nat.card_Ico]
    omega
  · change S.card ≤ 3
    rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    norm_num

open Classical in
/-- Summed bounded-overlap inequality across all thickened dyadic distance shells:
for any nonnegative site or bond weights `w ≥ 0`, summing over all shells `0 ≤ m < M`
counts each point at most `3` times. -/
theorem sum_thickDyadicShells_le_three_mul {α_type : Type*}
    (r : α_type → ℕ) (dist : α_type → α_type → ℕ)
    (hlip₁ : ∀ x y, r x ≤ r y + dist y x)
    (hlip₂ : ∀ x y, r y ≤ r x + dist y x)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 4)
    (M : ℕ) (U : Finset α_type) (w : α_type → ℝ) (hw : ∀ y ∈ U, 0 ≤ w y) :
    ∑ m ∈ Finset.range M, ∑ y ∈ U.filter (InThickDyadicShell r dist α m), w y ≤
      3 * ∑ y ∈ U.filter (fun y => ∃ m ∈ Finset.range M, InThickDyadicShell r dist α m y),
        w y := by
  have hswap : ∑ m ∈ Finset.range M, ∑ y ∈ U.filter (InThickDyadicShell r dist α m), w y =
      ∑ y ∈ U, (((Finset.range M).filter fun m => InThickDyadicShell r dist α m y).card : ℝ) *
        w y := by
    simp_rw [Finset.sum_filter]
    have h1 : ∑ m ∈ Finset.range M, ∑ y ∈ U,
        (if InThickDyadicShell r dist α m y then w y else 0) =
        ∑ y ∈ U, ∑ m ∈ Finset.range M,
          (if InThickDyadicShell r dist α m y then w y else 0) := Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  by_cases hex : ∃ m ∈ Finset.range M, InThickDyadicShell r dist α m y
  · rw [ite_eq_left hex]
    have hcard : (((Finset.range M).filter
        fun m => InThickDyadicShell r dist α m y).card : ℝ) ≤ 3 := by
      exact_mod_cast card_thickDyadicShells_le_three r dist hlip₁ hlip₂ hα0 hα M y
    exact mul_le_mul_of_nonneg_right hcard (hw y hy)
  · rw [ite_eq_right hex]
    have hemp : ((Finset.range M).filter fun m => InThickDyadicShell r dist α m y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m hm hshell
      exact hex ⟨m, hm, hshell⟩
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero]

/-- **Deterministic crowded-cell hole-counting inequality (Lemma 10.2, `b ≥ l` shells)**:
For `0 < l ≤ b`, a family `𝒞` of cells with `|𝒞| ≤ A (b / l)^d`, hole counts `h : ι → ℕ`,
and any crowding threshold `h_crowd ≥ 2` (such as `⌈l^d / 2⌉` for `l ≥ 2`), let
`m' = #{j ∈ 𝒞 : h_j ≥ h_crowd}` and `H = ∑_{j ∈ 𝒞} h_j`. Then
`b⁻² (l / b)^d m' · H ≤ 2 A l⁻² ∑_{j ∈ 𝒞, h_j ≥ 2} h_j`. -/
theorem crowded_cells_hole_sum_le {ι : Type*} (C : Finset ι) (h : ι → ℕ)
    {h_crowd d : ℕ} (hcrowd : 2 ≤ h_crowd)
    {l b A : ℝ} (hl : 0 < l) (hlb : l ≤ b) (hA0 : 0 ≤ A)
    (hcard : (C.card : ℝ) ≤ A * (b / l) ^ d) :
    let m' := ((C.filter fun j => h_crowd ≤ h j).card : ℝ)
    let H := ∑ j ∈ C, (h j : ℝ)
    b⁻¹ ^ 2 * ((l / b) ^ d * m') * H ≤
      2 * A * l⁻¹ ^ 2 * ∑ j ∈ C.filter (fun j => 2 ≤ h j), (h j : ℝ) := by
  intro m' H
  have hb : 0 < b := hl.trans_le hlb
  let M2 : ℝ := ∑ j ∈ C.filter (fun j => 2 ≤ h j), (h j : ℝ)
  have hM2_nn : 0 ≤ M2 := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  by_cases hm0 : m' = 0
  · rw [hm0, mul_zero, mul_zero, zero_mul]
    positivity
  · have hm'_le_card : m' ≤ A * (b / l) ^ d := by
      have h1 : m' ≤ (C.card : ℝ) := by
        dsimp only [m']
        exact_mod_cast Finset.card_filter_le C _
      exact h1.trans hcard
    have hm'_le_M2 : m' ≤ M2 := by
      dsimp only [m', M2]
      have hsub : C.filter (fun j => h_crowd ≤ h j) ⊆ C.filter (fun j => 2 ≤ h j) :=
        fun j hj => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hj).1, hcrowd.trans (Finset.mem_filter.mp hj).2⟩
      calc
        ((C.filter fun j => h_crowd ≤ h j).card : ℝ)
          = ∑ _j ∈ C.filter (fun j => h_crowd ≤ h j), (1 : ℝ) := by simp
        _ ≤ ∑ j ∈ C.filter (fun j => h_crowd ≤ h j), (h j : ℝ) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have h2 : 2 ≤ h j := hcrowd.trans (Finset.mem_filter.mp hj).2
            have : 1 ≤ h j := by omega
            exact_mod_cast this
        _ ≤ ∑ j ∈ C.filter (fun j => 2 ≤ h j), (h j : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
    have hH_le : H ≤ A * (b / l) ^ d + M2 := by
      have hsplit : H = (∑ j ∈ C.filter (fun j => ¬ 2 ≤ h j), (h j : ℝ)) + M2 := by
        dsimp only [H, M2]
        rw [add_comm, Finset.sum_filter_add_sum_filter_not]
      have hsmall : ∑ j ∈ C.filter (fun j => ¬ 2 ≤ h j), (h j : ℝ) ≤ (C.card : ℝ) := by
        calc
          ∑ j ∈ C.filter (fun j => ¬ 2 ≤ h j), (h j : ℝ)
            ≤ ∑ _j ∈ C.filter (fun j => ¬ 2 ≤ h j), (1 : ℝ) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hlt : h j ≤ 1 := by have := (Finset.mem_filter.mp hj).2; omega
              exact_mod_cast hlt
          _ = ((C.filter fun j => ¬ 2 ≤ h j).card : ℝ) := by simp
          _ ≤ (C.card : ℝ) := by exact_mod_cast Finset.card_filter_le C _
      linarith
    have hratio_cancel : (l / b) ^ d * (b / l) ^ d = 1 := by
      rw [← mul_pow, div_mul_div_cancel₀ hb.ne', div_self hl.ne', one_pow]
    have hinv_sq : b⁻¹ ^ 2 ≤ l⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ hl hlb) 2
    have hm'_nn : 0 ≤ m' := Nat.cast_nonneg _
    calc
      b⁻¹ ^ 2 * ((l / b) ^ d * m') * H
        ≤ b⁻¹ ^ 2 * ((l / b) ^ d * m') * (A * (b / l) ^ d + M2) :=
          mul_le_mul_of_nonneg_left hH_le (by positivity)
      _ = b⁻¹ ^ 2 * (A * ((l / b) ^ d * (b / l) ^ d) * m') +
          b⁻¹ ^ 2 * ((l / b) ^ d * m' * M2) := by ring
      _ ≤ b⁻¹ ^ 2 * (A * 1 * M2) +
          b⁻¹ ^ 2 * ((l / b) ^ d * (A * (b / l) ^ d) * M2) := by
          rw [hratio_cancel]
          refine add_le_add
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hm'_le_M2 (by positivity)) (by positivity))
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hm'_le_card (by positivity)) hM2_nn)
              (by positivity))
      _ = 2 * A * b⁻¹ ^ 2 * M2 := by
          have h2 : (l / b) ^ d * (A * (b / l) ^ d) = A * ((l / b) ^ d * (b / l) ^ d) := by ring
          rw [h2, hratio_cancel]
          ring
      _ ≤ 2 * A * l⁻¹ ^ 2 * M2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinv_sq (by positivity)) hM2_nn

/-- Scale-free corollary combining `crowded_cells_hole_sum_le` with the two-hole cell
kinetic lower bound `h_j ≤ C_G l² k_{D_j}` for `h_j ≥ 2` (`[G, Lemma 2.1]`), cancelling `l²`. -/
theorem crowded_cells_kinetic_le {ι : Type*} (C : Finset ι) (h : ι → ℕ) (k : ι → ℝ)
    {h_crowd d : ℕ} (hcrowd : 2 ≤ h_crowd)
    {l b A CG : ℝ} (hl : 0 < l) (hlb : l ≤ b) (hA0 : 0 ≤ A) (hCG0 : 0 ≤ CG)
    (hcard : (C.card : ℝ) ≤ A * (b / l) ^ d)
    (hk_nn : ∀ j ∈ C, 0 ≤ k j)
    (htwo_hole : ∀ j ∈ C, 2 ≤ h j → (h j : ℝ) ≤ CG * l ^ 2 * k j) :
    let m' := ((C.filter fun j => h_crowd ≤ h j).card : ℝ)
    let H := ∑ j ∈ C, (h j : ℝ)
    b⁻¹ ^ 2 * ((l / b) ^ d * m') * H ≤ 2 * A * CG * ∑ j ∈ C, k j := by
  refine (crowded_cells_hole_sum_le C h hcrowd hl hlb hA0 hcard).trans ?_
  have hsum_k : ∑ j ∈ C.filter (fun j => 2 ≤ h j), (h j : ℝ) ≤
      CG * l ^ 2 * ∑ j ∈ C, k j := by
    calc
      ∑ j ∈ C.filter (fun j => 2 ≤ h j), (h j : ℝ)
        ≤ ∑ j ∈ C.filter (fun j => 2 ≤ h j), CG * l ^ 2 * k j := by
          refine Finset.sum_le_sum fun j hj => ?_
          rcases Finset.mem_filter.mp hj with ⟨hjC, hj2⟩
          exact htwo_hole j hjC hj2
      _ ≤ ∑ j ∈ C, CG * l ^ 2 * k j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ C) fun j hj _ =>
            mul_nonneg (by positivity) (hk_nn j hj)
      _ = CG * l ^ 2 * ∑ j ∈ C, k j := (Finset.mul_sum C k (CG * l ^ 2)).symm
  calc
    2 * A * l⁻¹ ^ 2 * ∑ j ∈ C.filter (fun j => 2 ≤ h j), (h j : ℝ)
      ≤ 2 * A * l⁻¹ ^ 2 * (CG * l ^ 2 * ∑ j ∈ C, k j) :=
        mul_le_mul_of_nonneg_left hsum_k (by positivity)
    _ = 2 * A * CG * ((l⁻¹ * l) ^ 2) * ∑ j ∈ C, k j := by ring
    _ = 2 * A * CG * ∑ j ∈ C, k j := by
        rw [inv_mul_cancel₀ hl.ne', one_pow, mul_one]

end DeterministicShells

end WeakExchange
