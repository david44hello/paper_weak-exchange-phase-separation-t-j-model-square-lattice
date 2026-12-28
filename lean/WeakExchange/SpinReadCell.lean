-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SpinReadCalc
public import HubbardDoping.Spin.Algebra
public import HubbardDoping.Main.Bridge
import Mathlib

/-!
# Finite-cell exchange operators and one-hole move perturbation bounds

This module defines the normalized finite-cell exchange operator `A_D = |D|⁻¹ ∑_{⟨u,v⟩ ⊂ D} P_{uv}`
in both representations used across the formalization:

1. `cellExSpin G D X : HubbardDoping.Spin.Op V` acting on fixed-hole spin states `Cfg V → ℂ`,
   together with the unitary spin-transport matrix `spinSwapOp y x` (`U_{yx}`).
2. `cellExMat G D : Matrix (TJConf V) (TJConf V) ℝ` acting on full projected `t-J` states
   `TJConf V → H`, together with the configuration site-swap matrix `confSwapMat x y`.

We prove self-adjointness, spectral bounds `[0, Δ / 2]`, commutation on disjoint cells (and
between an untouched cell and a swapped cell), dummy-spin and hole-set preservation under `cfc`,
exact intertwining via `HubbardDoping.holeVec`, and the `O(Δ / |D|)` operator-norm bound on the
exchange difference before and after moving one hole (vanishing identically when `x, y ∉ D`).
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Reading

open HubbardCoexistence HubbardCoexistence.Phys
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexConjugate

/-! ## Part 1: Matrix functional-calculus intertwining and C*-projection norm bound -/

private lemma cfc_eval_poly {K : Type*} [Fintype K] [DecidableEq K]
    (M : Matrix K K ℂ) (hM : IsSelfAdjoint M) (q : Polynomial ℝ) :
    cfc (fun x : ℝ => q.eval x) M = Polynomial.aeval M q := by
  induction q using Polynomial.induction_on with
  | C r =>
    simp only [Polynomial.eval_C, Polynomial.aeval_C]
    exact cfc_const r M hM
  | add q₁ q₂ h₁ h₂ =>
    have hc₁ : ContinuousOn (fun x : ℝ => q₁.eval x) (spectrum ℝ M) :=
      (Matrix.finite_real_spectrum (A := M)).continuousOn _
    have hc₂ : ContinuousOn (fun x : ℝ => q₂.eval x) (spectrum ℝ M) :=
      (Matrix.finite_real_spectrum (A := M)).continuousOn _
    have hadd : (fun x : ℝ => (q₁ + q₂).eval x) =
        (fun x : ℝ => q₁.eval x + q₂.eval x) := by
      funext x; exact Polynomial.eval_add
    rw [hadd, cfc_add (a := M) (hf := hc₁) (hg := hc₂), map_add, h₁, h₂]
  | monomial n r ih =>
    have hc₁ : ContinuousOn (fun x : ℝ => (Polynomial.C r * Polynomial.X ^ n).eval x)
        (spectrum ℝ M) :=
      (Matrix.finite_real_spectrum (A := M)).continuousOn _
    have hc₂ : ContinuousOn (fun x : ℝ => x) (spectrum ℝ M) := continuousOn_id
    have hmul : (fun x : ℝ => (Polynomial.C r * Polynomial.X ^ (n + 1)).eval x) =
        (fun x : ℝ => (Polynomial.C r * Polynomial.X ^ n).eval x * x) := by
      funext x
      simp [pow_succ, mul_assoc]
    have hpoly : Polynomial.C r * Polynomial.X ^ (n + 1) =
        (Polynomial.C r * Polynomial.X ^ n) * Polynomial.X := by
      rw [pow_succ, mul_assoc]
    rw [hmul, cfc_mul (a := M) (hf := hc₁) (hg := hc₂),
      ih, cfc_id' ℝ M hM, hpoly,
      map_mul (Polynomial.aeval M) (Polynomial.C r * Polynomial.X ^ n) Polynomial.X,
      Polynomial.aeval_X]

private lemma aeval_intertwine {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {A : Matrix M M ℂ} {B : Matrix N N ℂ}
    {E : Matrix M N ℂ} (hE : A * E = E * B) (q : Polynomial ℝ) :
    Polynomial.aeval A q * E = E * Polynomial.aeval B q := by
  induction q using Polynomial.induction_on with
  | C r =>
    simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  | add q₁ q₂ h₁ h₂ =>
    rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, h₁, h₂]
  | monomial n r ih =>
    have hpoly : Polynomial.C r * Polynomial.X ^ (n + 1) =
        (Polynomial.C r * Polynomial.X ^ n) * Polynomial.X := by
      rw [pow_succ, mul_assoc]
    rw [hpoly, map_mul (Polynomial.aeval A) (Polynomial.C r * Polynomial.X ^ n) Polynomial.X,
      map_mul (Polynomial.aeval B) (Polynomial.C r * Polynomial.X ^ n) Polynomial.X,
      Polynomial.aeval_X, Polynomial.aeval_X,
      Matrix.mul_assoc, hE, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- Any rectangular matrix `E` intertwining two self-adjoint matrices `A * E = E * B`
also intertwines `cfc θ A` and `cfc θ B` for every `θ : ℝ → ℝ`. -/
theorem matrix_cfc_intertwine {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] (θ : ℝ → ℝ)
    {A : Matrix M M ℂ} {B : Matrix N N ℂ}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (E : Matrix M N ℂ) (hE : A * E = E * B) :
    cfc θ A * E = E * cfc θ B := by
  classical
  let FA : Finset ℝ := (Matrix.finite_real_spectrum (A := A)).toFinset
  let FB : Finset ℝ := (Matrix.finite_real_spectrum (A := B)).toFinset
  let F : Finset ℝ := FA ∪ FB
  let p : Polynomial ℝ := Lagrange.interpolate F id θ
  have hp : ∀ x ∈ F, p.eval x = θ x := fun x hx =>
    Lagrange.eval_interpolate_at_node θ Function.injective_id.injOn hx
  have hcA : cfc θ A = cfc (fun x : ℝ => p.eval x) A := by
    refine cfc_congr fun x hx => (hp x ?_).symm
    exact Finset.mem_union_left FB ((Set.Finite.mem_toFinset _).mpr hx)
  have hcB : cfc θ B = cfc (fun x : ℝ => p.eval x) B := by
    refine cfc_congr fun x hx => (hp x ?_).symm
    exact Finset.mem_union_right FA ((Set.Finite.mem_toFinset _).mpr hx)
  rw [hcA, hcB, cfc_eval_poly A hA p, cfc_eval_poly B hB p]
  exact aeval_intertwine hE p

/-- Conjugation of `cfc θ M` by a self-adjoint involutive matrix `U` (`U * U = 1`). -/
theorem involutive_conj_cfc {N : Type*} [Fintype N] [DecidableEq N]
    (θ : ℝ → ℝ) {U M : Matrix N N ℂ} (hU_sa : IsSelfAdjoint U) (hU_sq : U * U = 1)
    (hM : IsSelfAdjoint M) :
    U * cfc θ M * U = cfc θ (U * M * U) := by
  have hUMU : IsSelfAdjoint (U * M * U) := by
    rw [isSelfAdjoint_iff, star_mul, star_mul, hU_sa.star_eq, hM.star_eq, mul_assoc]
  have hint : (U * M * U) * U = U * M := by
    rw [mul_assoc (U * M) U U, hU_sq, mul_one]
  have hcfc := matrix_cfc_intertwine θ hUMU hM U hint
  calc
    U * cfc θ M * U = (cfc θ (U * M * U) * U) * U := by rw [hcfc]
    _ = cfc θ (U * M * U) := by rw [mul_assoc, hU_sq, mul_one]

lemma map_ofReal_mul {N : Type*} [Fintype N] (A B : Matrix N N ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

/-- Conjugation of `realCfc θ M` by a real symmetric involutive matrix `W` (`W * W = 1`). -/
theorem involutive_conj_realCfc {N : Type*} [Fintype N] [DecidableEq N]
    (θ : ℝ → ℝ) {W M : Matrix N N ℝ} (hW_symm : W.IsSymm) (hW_sq : W * W = 1)
    (hM : M.IsSymm) :
    W * realCfc θ M * W = realCfc θ (W * M * W) := by
  have hWMW_symm : (W * M * W).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hW_symm.eq, hM.eq, mul_assoc]
  let WC : Matrix N N ℂ := W.map Complex.ofReal
  let MC : Matrix N N ℂ := M.map Complex.ofReal
  have hWC_sa : IsSelfAdjoint WC := isSelfAdjoint_map_ofReal hW_symm
  have hMC_sa : IsSelfAdjoint MC := isSelfAdjoint_map_ofReal hM
  have hWC_sq : WC * WC = 1 := by
    calc
      WC * WC = (W * W).map Complex.ofReal := (map_ofReal_mul W W).symm
      _ = (1 : Matrix N N ℝ).map Complex.ofReal := by rw [hW_sq]
      _ = 1 := by
        ext i j
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have h1 : (W * realCfc θ M * W).map Complex.ofReal =
      (realCfc θ (W * M * W)).map Complex.ofReal := by
    rw [map_ofReal_mul, map_ofReal_mul, realCfc_map_ofReal θ hM, realCfc_map_ofReal θ hWMW_symm]
    have hconj : (W * M * W).map Complex.ofReal = WC * MC * WC := by
      rw [map_ofReal_mul, map_ofReal_mul]
    rw [hconj]
    exact involutive_conj_cfc θ hWC_sa hWC_sq hMC_sa
  ext i j
  exact Complex.ofReal_injective (by simpa using congrFun (congrFun h1 i) j)

/-- Any self-adjoint idempotent matrix has `L²` operator norm at most `1`. -/
lemma opNorm_proj_le_one {N : Type*} [Fintype N] [DecidableEq N]
    {P : Matrix N N ℂ} (hP_sa : IsSelfAdjoint P) (hP_idem : P * P = P) :
    ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) P‖ ≤ 1 := by
  let T := Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) P
  have hT_sa : star T = T :=
    (hP_sa.map (Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ)).toStarAlgHom).star_eq
  have hT_idem : T * T = T := by
    change Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) P *
        Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) P = T
    rw [← map_mul, hP_idem]
  have hsq : ‖T‖ * ‖T‖ = ‖T‖ := by
    calc
      ‖T‖ * ‖T‖ = ‖star T * T‖ := CStarRing.norm_star_mul_self.symm
      _ = ‖T‖ := by rw [hT_sa, hT_idem]
  nlinarith [norm_nonneg T]

/-- Any self-adjoint involutive matrix (`U * U = 1`) has `L²` operator norm at most `1`. -/
lemma opNorm_involutive_le_one {N : Type*} [Fintype N] [DecidableEq N]
    {U : Matrix N N ℂ} (hU_sa : IsSelfAdjoint U) (hU_sq : U * U = 1) :
    ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) U‖ ≤ 1 := by
  let T := Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) U
  have hT_sa : star T = T :=
    (hU_sa.map (Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ)).toStarAlgHom).star_eq
  have hT_sq : T * T = 1 := by
    change Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) U *
        Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) U = 1
    rw [← map_mul, hU_sq, map_one]
  have hone : ‖(1 : EuclideanSpace ℂ N →L[ℂ] EuclideanSpace ℂ N)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  have hsq : ‖T‖ * ‖T‖ ≤ 1 := by
    calc
      ‖T‖ * ‖T‖ = ‖star T * T‖ := CStarRing.norm_star_mul_self.symm
      _ = ‖(1 : EuclideanSpace ℂ N →L[ℂ] EuclideanSpace ℂ N)‖ := by rw [hT_sa, hT_sq]
      _ ≤ 1 := hone
  nlinarith [norm_nonneg T]

/-! ## Part 2: Torus degree bound and permutation helpers -/

lemma torusGraph_degLe (d L : ℕ) [NeZero L] : DegLe (torusGraph d L) (2 * d) := by
  intro x
  have h1 := Crossover.sum_adj_le (d := d) (L := L) x (g := fun _ => (1 : ℝ))
    (fun _ => zero_le_one)
  have hlhs : (∑ y : Site d L, if (torusGraph d L).Adj x y then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun y => (torusGraph d L).Adj x y).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hrhs : (∑ _p : Fin d × Bool, (1 : ℝ)) = ((2 * d : ℕ) : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  rw [hlhs, hrhs] at h1
  exact Nat.cast_le.mp h1

lemma dim_toReal_le_three (d : Dim) : d.toReal ≤ 3 := by
  cases d <;> norm_num [Dim.toReal]

private lemma swap_conj_apply {V : Type*} [DecidableEq V] (a b u v z : V) :
    Equiv.swap a b (Equiv.swap u v (Equiv.swap a b z)) =
      Equiv.swap (Equiv.swap a b u) (Equiv.swap a b v) z := by
  let π := Equiv.swap a b
  have hπ_inv : ∀ w, π (π w) = w := Equiv.swap_apply_self a b
  have hπ_inj : Function.Injective π := (Equiv.swap a b).injective
  by_cases hzu : z = π u
  · subst hzu
    simp [π, hπ_inv]
  · by_cases hzv : z = π v
    · subst hzv
      by_cases huv : u = v
      · subst huv; simp [π, hπ_inv]
      · have hne : π v ≠ π u := fun h => huv (hπ_inj h).symm
        simp [π, hπ_inv, Equiv.swap_apply_right]
    · have h1 : π z ≠ u := fun h => hzu (by rw [← h, hπ_inv])
      have h2 : π z ≠ v := fun h => hzv (by rw [← h, hπ_inv])
      change π (Equiv.swap u v (π z)) = Equiv.swap (π u) (π v) z
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hπ_inv, Equiv.swap_apply_of_ne_of_ne hzu hzv]

private lemma swap_comm_apply_of_disjoint {V : Type*} [DecidableEq V]
    {u v u' v' : V} (huu' : u ≠ u') (huv' : u ≠ v') (hvu' : v ≠ u') (hvv' : v ≠ v') (z : V) :
    Equiv.swap u v (Equiv.swap u' v' z) = Equiv.swap u' v' (Equiv.swap u v z) := by
  have h := swap_conj_apply u v u' v' (Equiv.swap u v z)
  rw [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne huu'.symm hvu'.symm,
    Equiv.swap_apply_of_ne_of_ne huv'.symm hvv'.symm] at h
  exact h

private lemma card_adj_eq_site_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ) (a : V) :
    (∑ u : V, ∑ v : V, if G.Adj u v ∧ u = a then (1 : ℝ) else 0) ≤ Δ ∧
    (∑ u : V, ∑ v : V, if G.Adj u v ∧ v = a then (1 : ℝ) else 0) ≤ Δ := by
  have hfst : (∑ u : V, ∑ v : V, if G.Adj u v ∧ u = a then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun v => G.Adj a v).card : ℝ) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro u _ hua; exact Finset.sum_eq_zero fun v _ => ite_eq_right fun h => hua h.2
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have hsnd : (∑ u : V, ∑ v : V, if G.Adj u v ∧ v = a then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun u => G.Adj a u).card : ℝ) := by
    rw [Finset.sum_comm, Finset.sum_eq_single a]
    · simp_rw [and_true, G.adj_comm _ a]
      simp
    · intro v _ hva; exact Finset.sum_eq_zero fun u _ => ite_eq_right fun h => hva h.2
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  exact ⟨hfst.trans_le (Nat.cast_le.mpr (hG a)), hsnd.trans_le (Nat.cast_le.mpr (hG a))⟩

/-! ## Part 3: Spin-sector cell exchange operator `cellExSpin` and `spinSwapOp` -/

section SpinSector

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Normalized finite-cell exchange operator `A_D = |D|⁻¹ ∑_{⟨u, v⟩ ⊂ D \ X} P_{uv}` on `Op V`. -/
def cellExSpin (G : SimpleGraph V) [DecidableRel G.Adj] (D X : Finset V) : Op V :=
  (((2 * (D.card : ℝ))⁻¹ : ℝ) : ℂ) •
    ∑ u ∈ D, ∑ v ∈ D, if G.Adj u v ∧ u ∉ X ∧ v ∉ X then pairOp u v else 0

lemma cellExSpin_empty (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    cellExSpin G ∅ X = 0 := by
  simp [cellExSpin]

lemma opNorm_pairOp_le_one {u v : V} (huv : u ≠ v) :
    ‖Matrix.toEuclideanCLM (n := Cfg V) (𝕜 := ℂ) (pairOp u v)‖ ≤ 1 :=
  opNorm_proj_le_one (pairOp_proj huv).1 (pairOp_proj huv).2.1

lemma cellExSpin_isSelfAdjoint (G : SimpleGraph V) [DecidableRel G.Adj] (D X : Finset V) :
    IsSelfAdjoint (cellExSpin G D X) := by
  unfold cellExSpin
  rw [isSelfAdjoint_iff, star_smul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  rw [star_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with h
  · exact (pairOp_proj (G.ne_of_adj h.1)).1.star_eq
  · exact star_zero _

private lemma quad_sum_op {ι : Type*} (S : Finset ι) (M : ι → Op V) (Ψ : Cfg V → ℂ) :
    quad (∑ i ∈ S, M i) Ψ = ∑ i ∈ S, quad (M i) Ψ := by
  unfold quad
  simp [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

private lemma quad_real_smul_op (c : ℝ) (M : Op V) (Ψ : Cfg V → ℂ) :
    quad ((c : ℂ) • M) Ψ = c * quad M Ψ := by
  have hmul : star Ψ ⬝ᵥ (((c : ℂ) • M) *ᵥ Ψ) = (c : ℂ) * (star Ψ ⬝ᵥ (M *ᵥ Ψ)) := by
    simp [Matrix.smul_mulVec, dotProduct_smul]
  unfold quad
  rw [hmul]
  simp [Complex.mul_re]

lemma cellExSpin_quad_eq (G : SimpleGraph V) [DecidableRel G.Adj] (D X : Finset V)
    (Ψ : Cfg V → ℂ) :
    quad (cellExSpin G D X) Ψ =
      (2 * (D.card : ℝ))⁻¹ *
        ∑ u ∈ D, ∑ v ∈ D, if G.Adj u v ∧ u ∉ X ∧ v ∉ X then pairE u v Ψ else 0 := by
  unfold cellExSpin
  rw [quad_real_smul_op, quad_sum_op]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [quad_sum_op]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with h
  · exact (pairOp_proj (G.ne_of_adj h.1)).2.2 Ψ
  · simp [quad]

lemma pairE_nonneg (u v : V) (Ψ : Cfg V → ℂ) : 0 ≤ pairE u v Ψ :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma pairE_le_sqn (u v : V) (Ψ : Cfg V → ℂ) : pairE u v Ψ ≤ sqn Ψ := by
  have h1 : pairE u v Ψ ≤ ∑ τ : Cfg V, (‖Ψ τ‖ ^ 2 + ‖Ψ (swapCfg u v τ)‖ ^ 2) / 2 := by
    unfold pairE
    refine Finset.sum_le_sum fun τ _ => ?_
    have htr := norm_sub_le (Ψ τ) (Ψ (swapCfg u v τ))
    have hnn := norm_nonneg (Ψ τ - Ψ (swapCfg u v τ))
    nlinarith [sq_nonneg (‖Ψ τ‖ - ‖Ψ (swapCfg u v τ)‖)]
  refine h1.trans ?_
  have hsw : (∑ τ : Cfg V, ‖Ψ (swapCfg u v τ)‖ ^ 2) = ∑ τ : Cfg V, ‖Ψ τ‖ ^ 2 :=
    sum_swapCfg u v fun τ => ‖Ψ τ‖ ^ 2
  rw [← Finset.sum_div, Finset.sum_add_distrib, hsw, add_self_div_two]
  rfl

lemma cellExSpin_quad_bounds (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ)
    (D X : Finset V) (Ψ : Cfg V → ℂ) :
    0 ≤ quad (cellExSpin G D X) Ψ ∧
      quad (cellExSpin G D X) Ψ ≤ ((Δ : ℝ) / 2) * sqn Ψ := by
  rw [cellExSpin_quad_eq]
  have hsqn : 0 ≤ sqn Ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ =>
    Finset.sum_nonneg fun v _ => by split_ifs; exacts [pairE_nonneg u v Ψ, le_rfl]), ?_⟩
  by_cases hD : D.card = 0
  · simp [hD]; positivity
  · have hDpos : (0 : ℝ) < D.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)
    have hrow : ∀ u ∈ D,
        (∑ v ∈ D, if G.Adj u v ∧ u ∉ X ∧ v ∉ X then pairE u v Ψ else 0) ≤ (Δ : ℝ) * sqn Ψ := by
      intro u _
      calc
        (∑ v ∈ D, if G.Adj u v ∧ u ∉ X ∧ v ∉ X then pairE u v Ψ else 0)
            ≤ ∑ v ∈ D, if G.Adj u v then sqn Ψ else 0 := by
              refine Finset.sum_le_sum fun v _ => ?_
              split_ifs with h1 h2
              · exact pairE_le_sqn u v Ψ
              · exact absurd h1.1 h2
              · exact hsqn
              · exact le_rfl
        _ ≤ ∑ v : V, if G.Adj u v then sqn Ψ else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
                (fun _ _ _ => by split_ifs <;> positivity)
        _ = ((Finset.univ.filter fun v => G.Adj u v).card : ℝ) * sqn Ψ := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Δ : ℝ) * sqn Ψ :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hG u)) hsqn
    have hsum : (∑ u ∈ D, ∑ v ∈ D, if G.Adj u v ∧ u ∉ X ∧ v ∉ X then pairE u v Ψ else 0) ≤
        (D.card : ℝ) * ((Δ : ℝ) * sqn Ψ) := by
      refine (Finset.sum_le_sum hrow).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    calc
      (2 * (D.card : ℝ))⁻¹ *
          ∑ u ∈ D, ∑ v ∈ D, (if G.Adj u v ∧ u ∉ X ∧ v ∉ X then pairE u v Ψ else 0)
          ≤ (2 * (D.card : ℝ))⁻¹ * ((D.card : ℝ) * ((Δ : ℝ) * sqn Ψ)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((Δ : ℝ) / 2) * sqn Ψ := by
            field_simp [hDpos.ne']

theorem cellExSpin_spectrum_subset (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hG : DegLe G Δ) (D X : Finset V) :
    spectrum ℝ (cellExSpin G D X) ⊆ Set.Icc (0 : ℝ) ((Δ : ℝ) / 2) := by
  intro t ht
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at ht
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ht
  have heig : cellExSpin G D X *ᵥ v = (t : ℂ) • v := by
    have hsm : (algebraMap ℝ (Op V) t) = (t : ℂ) • (1 : Op V) := by
      rw [Algebra.algebraMap_eq_smul_one]
      ext σ τ
      simp [Complex.real_smul]
    rw [hsm, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
    exact (sub_eq_zero.mp h0).symm
  have hsqn_pos : 0 < sqn v := by
    obtain ⟨τ, hτ⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨τ, Finset.mem_univ τ, pow_pos (norm_pos_iff.mpr hτ) 2⟩
  have hquad : quad (cellExSpin G D X) v = t * sqn v := by
    unfold quad
    rw [heig, dotProduct_smul]
    have hsds : star v ⬝ᵥ v = ((sqn v : ℝ) : ℂ) := by
      unfold sqn
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Pi.star_apply, Complex.ofReal_pow]
      exact Complex.conj_mul' (v τ)
    rw [hsds, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  obtain ⟨hlo, hhi⟩ := cellExSpin_quad_bounds G hG D X v
  rw [hquad] at hlo hhi
  exact ⟨nonneg_of_mul_nonneg_left hlo hsqn_pos, le_of_mul_le_mul_right hhi hsqn_pos⟩

/-- Diagonal projection onto configurations with dummy spins `0` at `X`. -/
private def dummyProj (X : Finset V) : Op V :=
  Matrix.diagonal fun σ => if ∀ z ∈ X, σ z = 0 then 1 else 0

private lemma pairOp_commute_dummyProj {u v : V} {X : Finset V} (hu : u ∉ X) (hv : v ∉ X) :
    Commute (pairOp u v) (dummyProj X) := by
  rw [commute_iff_eq]
  ext σ τ
  simp only [dummyProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hp : pairOp u v σ τ = 0
  · simp [hp]
  · have hrel : σ = τ ∨ σ = swapCfg u v τ := by
      by_contra hnot
      push Not at hnot
      apply hp
      simp [pairOp, hnot.1, hnot.2]
    have heq : (∀ z ∈ X, σ z = 0) ↔ (∀ z ∈ X, τ z = 0) := by
      rcases hrel with rfl | rfl
      · rfl
      · refine ⟨fun h z hz => ?_, fun h z hz => ?_⟩
        · have hzu : z ≠ u := fun e => hu (e ▸ hz)
          have hzv : z ≠ v := fun e => hv (e ▸ hz)
          simpa [swapCfg, Equiv.swap_apply_of_ne_of_ne hzu hzv] using h z hz
        · have hzu : z ≠ u := fun e => hu (e ▸ hz)
          have hzv : z ≠ v := fun e => hv (e ▸ hz)
          simp [swapCfg, Equiv.swap_apply_of_ne_of_ne hzu hzv, h z hz]
    by_cases hd : ∀ z ∈ X, τ z = 0
    · rw [ite_eq_left hd, ite_eq_left (heq.mpr hd)]; ring
    · have hd' : ¬∀ z ∈ X, σ z = 0 := fun h => hd (heq.mp h)
      rw [ite_eq_right hd, ite_eq_right hd']; ring

private lemma cellExSpin_commute_dummyProj (G : SimpleGraph V) [DecidableRel G.Adj]
    (D X : Finset V) :
    Commute (cellExSpin G D X) (dummyProj X) := by
  unfold cellExSpin
  refine Commute.smul_left (Commute.sum_left _ _ _ fun u _ =>
    Commute.sum_left _ _ _ fun v _ => ?_) _
  split_ifs with h
  · exact pairOp_commute_dummyProj h.2.1 h.2.2
  · exact Commute.zero_left _

/-- Spectral functions of `cellExSpin G D X` preserve the dummy-spin condition `Dummy X`. -/
theorem cfc_cellExSpin_preserves_dummy (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : ℝ → ℝ) (D X : Finset V) {Ψ : Cfg V → ℂ} (hΨ : Dummy X Ψ) :
    Dummy X (cfc θ (cellExSpin G D X) *ᵥ Ψ) := by
  have hcomm : Commute (cfc θ (cellExSpin G D X)) (dummyProj X) :=
    (cellExSpin_commute_dummyProj G D X).cfc_real θ
  have hfix : dummyProj X *ᵥ Ψ = Ψ := by
    funext σ
    simp only [dummyProj, Matrix.mulVec_diagonal]
    by_cases h : ∀ z ∈ X, σ z = 0
    · rw [ite_eq_left h, one_mul]
    · rw [ite_eq_right h, zero_mul]
      push Not at h
      exact (hΨ σ h).symm
  rintro σ ⟨z, hz, hne⟩
  have hnot : ¬∀ w ∈ X, σ w = 0 := fun h => hne (h z hz)
  have h1 : (dummyProj X *ᵥ (cfc θ (cellExSpin G D X) *ᵥ Ψ)) σ = 0 := by
    simp [dummyProj, Matrix.mulVec_diagonal, hnot]
  have h2 : dummyProj X *ᵥ (cfc θ (cellExSpin G D X) *ᵥ Ψ) =
      cfc θ (cellExSpin G D X) *ᵥ Ψ := by
    rw [Matrix.mulVec_mulVec, ← hcomm.eq, ← Matrix.mulVec_mulVec, hfix]
  rwa [h2] at h1

/-- Unitary spin-transport matrix `U_{pq}` acting by `(U_{pq} Ψ) σ = Ψ (swapCfg p q σ)`. -/
def spinSwapOp (p q : V) : Op V :=
  Matrix.of fun σ τ => if τ = swapCfg p q σ then 1 else 0

lemma spinSwapOp_mulVec (p q : V) (Ψ : Cfg V → ℂ) (σ : Cfg V) :
    (spinSwapOp p q *ᵥ Ψ) σ = Ψ (swapCfg p q σ) := by
  change ∑ τ : Cfg V, (if τ = swapCfg p q σ then (1 : ℂ) else 0) * Ψ τ = Ψ (swapCfg p q σ)
  simp

lemma spinSwapOp_comm (p q : V) : spinSwapOp p q = spinSwapOp q p := by
  ext σ τ
  simp only [spinSwapOp, Matrix.of_apply, swapCfg_comm p q σ]

lemma spinSwapOp_isSelfAdjoint (p q : V) : IsSelfAdjoint (spinSwapOp p q) := by
  rw [isSelfAdjoint_iff]
  ext σ τ
  have hiff : σ = swapCfg p q τ ↔ τ = swapCfg p q σ :=
    ⟨fun h => by rw [h, swapCfg_swapCfg], fun h => by rw [h, swapCfg_swapCfg]⟩
  simp [spinSwapOp, Matrix.star_apply, hiff]

lemma spinSwapOp_mul_self (p q : V) : spinSwapOp p q * spinSwapOp p q = 1 := by
  refine Matrix.ext_iff_mulVec.mpr fun Ψ => funext fun σ => ?_
  rw [← Matrix.mulVec_mulVec, spinSwapOp_mulVec, spinSwapOp_mulVec, swapCfg_swapCfg,
    Matrix.one_mulVec]

lemma sqn_spinSwapOp (p q : V) (Ψ : Cfg V → ℂ) :
    sqn (spinSwapOp p q *ᵥ Ψ) = sqn Ψ := by
  unfold sqn
  simp_rw [spinSwapOp_mulVec]
  exact sum_swapCfg p q fun σ => ‖Ψ σ‖ ^ 2

lemma opNorm_spinSwapOp_le_one (p q : V) :
    ‖Matrix.toEuclideanCLM (n := Cfg V) (𝕜 := ℂ) (spinSwapOp p q)‖ ≤ 1 :=
  opNorm_involutive_le_one (spinSwapOp_isSelfAdjoint p q) (spinSwapOp_mul_self p q)

private lemma pairOp_mulVec_eq (u v : V) (Ψ : Cfg V → ℂ) (σ : Cfg V) :
    (pairOp u v *ᵥ Ψ) σ = (Ψ σ - Ψ (swapCfg u v σ)) / 2 := by
  have h1 : ∀ τ : Cfg V, pairOp u v σ τ * Ψ τ =
      ((if τ = σ then (1 : ℂ) else 0) * Ψ τ -
        (if τ = swapCfg u v σ then (1 : ℂ) else 0) * Ψ τ) / 2 := by
    intro τ
    have hiff : σ = swapCfg u v τ ↔ τ = swapCfg u v σ :=
      ⟨fun h => by rw [h, swapCfg_swapCfg], fun h => by rw [h, swapCfg_swapCfg]⟩
    unfold pairOp
    simp only [Matrix.of_apply, eq_comm (a := σ) (b := τ), hiff]
    ring
  change ∑ τ : Cfg V, pairOp u v σ τ * Ψ τ = _
  simp_rw [h1, ← Finset.sum_div, Finset.sum_sub_distrib]
  simp

lemma spinSwapOp_conj_pairOp (y x u v : V) :
    spinSwapOp y x * pairOp u v * spinSwapOp y x =
      pairOp (Equiv.swap y x u) (Equiv.swap y x v) := by
  refine Matrix.ext_iff_mulVec.mpr fun Ψ => funext fun σ => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    spinSwapOp_mulVec, pairOp_mulVec_eq, spinSwapOp_mulVec, spinSwapOp_mulVec,
    swapCfg_swapCfg, pairOp_mulVec_eq]
  congr 3
  funext z
  exact congrArg σ (swap_conj_apply y x u v z)

lemma spinSwapOp_conj_cfc (θ : ℝ → ℝ) (y x : V) {M : Op V} (hM : IsSelfAdjoint M) :
    spinSwapOp y x * cfc θ M * spinSwapOp y x =
      cfc θ (spinSwapOp y x * M * spinSwapOp y x) :=
  involutive_conj_cfc θ (spinSwapOp_isSelfAdjoint y x) (spinSwapOp_mul_self y x) hM

lemma pairOp_commute_of_disjoint {u v u' v' : V}
    (huu' : u ≠ u') (huv' : u ≠ v') (hvu' : v ≠ u') (hvv' : v ≠ v') :
    Commute (pairOp u v) (pairOp u' v') := by
  rw [commute_iff_eq]
  refine Matrix.ext_iff_mulVec.mpr fun Ψ => funext fun σ => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [pairOp_mulVec_eq]
  have hsw : swapCfg u' v' (swapCfg u v σ) = swapCfg u v (swapCfg u' v' σ) := by
    funext z
    exact congrArg σ (swap_comm_apply_of_disjoint huu' huv' hvu' hvv' z)
  rw [hsw]
  ring

theorem cellExSpin_commute_of_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    {D₁ D₂ : Finset V} (hdisj : Disjoint D₁ D₂) (X₁ X₂ : Finset V) :
    Commute (cellExSpin G D₁ X₁) (cellExSpin G D₂ X₂) := by
  unfold cellExSpin
  refine Commute.smul_left (Commute.smul_right
    (Commute.sum_left _ _ _ fun u₁ hu₁ => Commute.sum_left _ _ _ fun v₁ hv₁ =>
      Commute.sum_right _ _ _ fun u₂ hu₂ => Commute.sum_right _ _ _ fun v₂ hv₂ => ?_) _) _
  split_ifs with h₁ h₂
  · exact pairOp_commute_of_disjoint
      (fun e => Finset.disjoint_left.mp hdisj hu₁ (e ▸ hu₂))
      (fun e => Finset.disjoint_left.mp hdisj hu₁ (e ▸ hv₂))
      (fun e => Finset.disjoint_left.mp hdisj hv₁ (e ▸ hu₂))
      (fun e => Finset.disjoint_left.mp hdisj hv₁ (e ▸ hv₂))
  · exact Commute.zero_right _
  · exact Commute.zero_left _
  · exact Commute.zero_left _

theorem cellExSpin_commute_conj_of_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    {D₁ D₂ : Finset V} (hdisj : Disjoint D₁ D₂) {x y : V} (hx : x ∉ D₁) (hy : y ∉ D₁)
    (X₁ X₂ : Finset V) :
    Commute (cellExSpin G D₁ X₁) (spinSwapOp y x * cellExSpin G D₂ X₂ * spinSwapOp y x) := by
  have hconj : spinSwapOp y x * cellExSpin G D₂ X₂ * spinSwapOp y x =
      (((2 * (D₂.card : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ u₂ ∈ D₂, ∑ v₂ ∈ D₂,
          if G.Adj u₂ v₂ ∧ u₂ ∉ X₂ ∧ v₂ ∉ X₂ then
            pairOp (Equiv.swap y x u₂) (Equiv.swap y x v₂) else 0 := by
    unfold cellExSpin
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun v₂ _ => ?_
    split_ifs
    · exact spinSwapOp_conj_pairOp y x u₂ v₂
    · simp
  rw [hconj]
  unfold cellExSpin
  have hnotMem : ∀ w ∈ D₂, Equiv.swap y x w ∉ D₁ := by
    intro w hw
    by_cases hwy : w = y
    · subst hwy; simpa using hx
    · by_cases hwx : w = x
      · subst hwx; simpa using hy
      · rw [Equiv.swap_apply_of_ne_of_ne hwy hwx]
        exact Finset.disjoint_right.mp hdisj hw
  refine Commute.smul_left (Commute.smul_right
    (Commute.sum_left _ _ _ fun u₁ hu₁ => Commute.sum_left _ _ _ fun v₁ hv₁ =>
      Commute.sum_right _ _ _ fun u₂ hu₂ => Commute.sum_right _ _ _ fun v₂ hv₂ => ?_) _) _
  split_ifs with h₁ h₂
  · exact pairOp_commute_of_disjoint
      (fun e => hnotMem u₂ hu₂ (e ▸ hu₁))
      (fun e => hnotMem v₂ hv₂ (e ▸ hu₁))
      (fun e => hnotMem u₂ hu₂ (e ▸ hv₁))
      (fun e => hnotMem v₂ hv₂ (e ▸ hv₁))
  · exact Commute.zero_right _
  · exact Commute.zero_left _
  · exact Commute.zero_left _

/-- Exact invariance of `cellExSpin` under a one-hole move between sites `x, y ∉ D`. -/
theorem cellExSpin_move_eq_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj]
    (D Y : Finset V) {x y : V} (hx : x ∉ D) (hy : y ∉ D) :
    cellExSpin G D (insert y Y) =
      spinSwapOp y x * cellExSpin G D (insert x Y) * spinSwapOp y x := by
  unfold cellExSpin
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
  have hux : u ≠ x := fun e => hx (e ▸ hu)
  have huy : u ≠ y := fun e => hy (e ▸ hu)
  have hvx : v ≠ x := fun e => hx (e ▸ hv)
  have hvy : v ≠ y := fun e => hy (e ▸ hv)
  have hcond : (G.Adj u v ∧ u ∉ insert y Y ∧ v ∉ insert y Y) ↔
      (G.Adj u v ∧ u ∉ insert x Y ∧ v ∉ insert x Y) := by
    simp [Finset.mem_insert, hux, huy, hvx, hvy]
  by_cases h : G.Adj u v ∧ u ∉ insert x Y ∧ v ∉ insert x Y
  · rw [ite_eq_left (hcond.mpr h), ite_eq_left h, spinSwapOp_conj_pairOp,
      Equiv.swap_apply_of_ne_of_ne huy hux, Equiv.swap_apply_of_ne_of_ne hvy hvx]
  · rw [ite_eq_right (fun h' => h (hcond.mp h')), ite_eq_right h]
    simp

/-- Operator-norm bound on the finite-cell exchange difference before and after moving one hole
from `x` to `y`: bounded by `2 * Δ / |D|`, completely independent of lattice size `|V|`. -/
theorem norm_cellExSpin_move_sub_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hG : DegLe G Δ) (D Y : Finset V) (x y : V) :
    ‖Matrix.toEuclideanCLM (n := Cfg V) (𝕜 := ℂ)
      (cellExSpin G D (insert y Y) -
        spinSwapOp y x * cellExSpin G D (insert x Y) * spinSwapOp y x)‖ ≤
      (2 * (Δ : ℝ)) / (D.card : ℝ) := by
  by_cases hD : D.card = 0
  · have hDe : D = ∅ := Finset.card_eq_zero.mp hD
    subst hDe
    simp [cellExSpin]
  have hDpos : (0 : ℝ) < D.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)
  let T := Matrix.toEuclideanCLM (n := Cfg V) (𝕜 := ℂ)
  have hdiff : cellExSpin G D (insert y Y) -
      spinSwapOp y x * cellExSpin G D (insert x Y) * spinSwapOp y x =
      (((2 * (D.card : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ u ∈ D, ∑ v ∈ D,
          ((if G.Adj u v ∧ u ∉ insert y Y ∧ v ∉ insert y Y then pairOp u v else 0) -
           (if G.Adj u v ∧ u ∉ insert x Y ∧ v ∉ insert x Y then
              pairOp (Equiv.swap y x u) (Equiv.swap y x v) else 0)) := by
    unfold cellExSpin
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    congr 1
    split_ifs
    · exact spinSwapOp_conj_pairOp y x u v
    · simp
  rw [hdiff, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * (D.card : ℝ))⁻¹)]
  let term : V → V → Op V := fun u v =>
    (if G.Adj u v ∧ u ∉ insert y Y ∧ v ∉ insert y Y then pairOp u v else 0) -
    (if G.Adj u v ∧ u ∉ insert x Y ∧ v ∉ insert x Y then
      pairOp (Equiv.swap y x u) (Equiv.swap y x v) else 0)
  have hterm_le : ∀ u v : V, ‖T (term u v)‖ ≤
      (if G.Adj u v ∧ u = x then (1 : ℝ) else 0) +
      (if G.Adj u v ∧ v = x then (1 : ℝ) else 0) +
      (if G.Adj u v ∧ u = y then (1 : ℝ) else 0) +
      (if G.Adj u v ∧ v = y then (1 : ℝ) else 0) := by
    intro u v
    dsimp [term]
    have ha1 : (0 : ℝ) ≤ if G.Adj u v ∧ u = x then 1 else 0 := by split_ifs <;> positivity
    have ha2 : (0 : ℝ) ≤ if G.Adj u v ∧ v = x then 1 else 0 := by split_ifs <;> positivity
    have ha3 : (0 : ℝ) ≤ if G.Adj u v ∧ u = y then 1 else 0 := by split_ifs <;> positivity
    have ha4 : (0 : ℝ) ≤ if G.Adj u v ∧ v = y then 1 else 0 := by split_ifs <;> positivity
    by_cases htouch : u = x ∨ u = y ∨ v = x ∨ v = y
    · rw [map_sub]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖T (if G.Adj u v ∧ u ∉ insert y Y ∧ v ∉ insert y Y then pairOp u v else 0)‖ ≤
          (if G.Adj u v ∧ u = x then (1 : ℝ) else 0) +
          (if G.Adj u v ∧ v = x then (1 : ℝ) else 0) := by
        by_cases ha : G.Adj u v ∧ u ∉ insert y Y ∧ v ∉ insert y Y
        · rw [ite_eq_left ha]
          have huy : u ≠ y := fun e => ha.2.1 (by simp [e])
          have hvy : v ≠ y := fun e => ha.2.2 (by simp [e])
          have hx_or : u = x ∨ v = x := by tauto
          have hop : ‖T (pairOp u v)‖ ≤ 1 := opNorm_pairOp_le_one (G.ne_of_adj ha.1)
          rcases hx_or with hux | hvx
          · have h_one : (if G.Adj u v ∧ u = x then (1 : ℝ) else 0) = 1 :=
              ite_eq_left ⟨ha.1, hux⟩
            linarith
          · have h_one : (if G.Adj u v ∧ v = x then (1 : ℝ) else 0) = 1 :=
              ite_eq_left ⟨ha.1, hvx⟩
            linarith
        · rw [ite_eq_right ha, map_zero, norm_zero]
          linarith
      have h2 : ‖T (if G.Adj u v ∧ u ∉ insert x Y ∧ v ∉ insert x Y then
            pairOp (Equiv.swap y x u) (Equiv.swap y x v) else 0)‖ ≤
          (if G.Adj u v ∧ u = y then (1 : ℝ) else 0) +
          (if G.Adj u v ∧ v = y then (1 : ℝ) else 0) := by
        by_cases hb : G.Adj u v ∧ u ∉ insert x Y ∧ v ∉ insert x Y
        · rw [ite_eq_left hb]
          have hux : u ≠ x := fun e => hb.2.1 (by simp [e])
          have hvx : v ≠ x := fun e => hb.2.2 (by simp [e])
          have hy_or : u = y ∨ v = y := by tauto
          have hne_sw : Equiv.swap y x u ≠ Equiv.swap y x v :=
            fun e => G.ne_of_adj hb.1 ((Equiv.swap y x).injective e)
          have hop : ‖T (pairOp (Equiv.swap y x u) (Equiv.swap y x v))‖ ≤ 1 :=
            opNorm_pairOp_le_one hne_sw
          rcases hy_or with huy | hvy
          · have h_one : (if G.Adj u v ∧ u = y then (1 : ℝ) else 0) = 1 :=
              ite_eq_left ⟨hb.1, huy⟩
            linarith
          · have h_one : (if G.Adj u v ∧ v = y then (1 : ℝ) else 0) = 1 :=
              ite_eq_left ⟨hb.1, hvy⟩
            linarith
        · rw [ite_eq_right hb, map_zero, norm_zero]
          linarith
      linarith
    · push Not at htouch
      obtain ⟨hux, huy, hvx, hvy⟩ := htouch
      have hcond : (G.Adj u v ∧ u ∉ insert y Y ∧ v ∉ insert y Y) ↔
          (G.Adj u v ∧ u ∉ insert x Y ∧ v ∉ insert x Y) := by
        simp [Finset.mem_insert, hux, huy, hvx, hvy]
      have hzero : (if G.Adj u v ∧ u ∉ insert y Y ∧ v ∉ insert y Y then pairOp u v else 0) -
          (if G.Adj u v ∧ u ∉ insert x Y ∧ v ∉ insert x Y then
            pairOp (Equiv.swap y x u) (Equiv.swap y x v) else 0) = 0 := by
        rw [Equiv.swap_apply_of_ne_of_ne huy hux, Equiv.swap_apply_of_ne_of_ne hvy hvx]
        by_cases h : G.Adj u v ∧ u ∉ insert x Y ∧ v ∉ insert x Y
        · rw [ite_eq_left (hcond.mpr h), ite_eq_left h, sub_self]
        · rw [ite_eq_right (fun h' => h (hcond.mp h')), ite_eq_right h, sub_self]
      rw [hzero, map_zero, norm_zero]
      linarith
  have hsum_norm : ‖T (∑ u ∈ D, ∑ v ∈ D, term u v)‖ ≤ 4 * (Δ : ℝ) := by
    calc
      ‖T (∑ u ∈ D, ∑ v ∈ D, term u v)‖
          = ‖∑ u ∈ D, ∑ v ∈ D, T (term u v)‖ := by simp only [map_sum]
      _ ≤ ∑ u ∈ D, ‖∑ v ∈ D, T (term u v)‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ D, ∑ v ∈ D, ‖T (term u v)‖ :=
            Finset.sum_le_sum fun u _ => norm_sum_le _ _
      _ ≤ ∑ u : V, ∑ v : V, ‖T (term u v)‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) |>
            le_trans (Finset.sum_le_sum fun u _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
                (fun _ _ _ => norm_nonneg _))
      _ ≤ ∑ u : V, ∑ v : V,
            ((if G.Adj u v ∧ u = x then (1 : ℝ) else 0) +
             (if G.Adj u v ∧ v = x then (1 : ℝ) else 0) +
             (if G.Adj u v ∧ u = y then (1 : ℝ) else 0) +
             (if G.Adj u v ∧ v = y then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm_le u v
      _ ≤ 4 * (Δ : ℝ) := by
            obtain ⟨hx1, hx2⟩ := card_adj_eq_site_le G hG x
            obtain ⟨hy1, hy2⟩ := card_adj_eq_site_le G hG y
            simp only [Finset.sum_add_distrib]
            linarith
  calc
    (2 * (D.card : ℝ))⁻¹ * ‖T (∑ u ∈ D, ∑ v ∈ D, term u v)‖
        ≤ (2 * (D.card : ℝ))⁻¹ * (4 * (Δ : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_norm (by positivity)
    _ = (2 * (Δ : ℝ)) / (D.card : ℝ) := by
          field_simp [hDpos.ne']
          ring

end SpinSector

/-! ## Part 4: Configuration-space cell exchange matrix `cellExMat` and `confSwapMat` -/

section ConfSector

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `singletMat u v` packaged as an actual `Matrix (TJConf V) (TJConf V) ℝ`. -/
def singletOp (u v : V) : Matrix (TJConf V) (TJConf V) ℝ :=
  Matrix.of (singletMat u v)

@[simp]
lemma singletOp_apply (u v : V) (η' η : TJConf V) :
    singletOp u v η' η = singletMat u v η' η := rfl

/-- Normalized finite-cell exchange matrix `A_D` on `TJConf V`. -/
def cellExMat (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :
    Matrix (TJConf V) (TJConf V) ℝ :=
  (2 * (D.card : ℝ))⁻¹ •
    ∑ u ∈ D, ∑ v ∈ D, if G.Adj u v then singletOp u v else 0

lemma cellExMat_apply (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (η' η : TJConf V) :
    cellExMat G D η' η =
      (2 * (D.card : ℝ))⁻¹ *
        ∑ u ∈ D, ∑ v ∈ D, if G.Adj u v then singletMat u v η' η else 0 := by
  unfold cellExMat
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> rfl

lemma singletMat_eq_zero_of_holes_ne (u v : V) {η' η : TJConf V}
    (h : holes η' ≠ holes η) :
    singletMat u v η' η = 0 := by
  unfold singletMat
  by_cases ho : η u ≠ none ∧ η v ≠ none
  · rw [ite_eq_left ho]
    have h1 : η' ≠ η := fun e => h (congrArg holes e)
    have h2 : η' ≠ swapAt u v η := fun e =>
      h ((congrArg holes e).trans (Crossover.holes_swapAt ho.1 ho.2))
    simp [h1, h2]
  · rw [ite_eq_right ho]

lemma singletOp_isSymm (u v : V) : (singletOp u v).IsSymm := by
  ext η' η
  change singletMat u v η η' = singletMat u v η' η
  by_cases hrel : η' = η ∨ η' = swapAt u v η
  · rcases hrel with rfl | rfl
    · rfl
    · have hocc : (swapAt u v η u ≠ none ∧ swapAt u v η v ≠ none) ↔
          (η u ≠ none ∧ η v ≠ none) := by
        simp [Crossover.swapAt_fst, Crossover.swapAt_snd, and_comm]
      unfold singletMat
      by_cases ho : η u ≠ none ∧ η v ≠ none
      · rw [ite_eq_left (hocc.mpr ho), ite_eq_left ho, Crossover.swapAt_swapAt]
        by_cases heq : η = swapAt u v η
        · rw [← heq]
        · have heq' : swapAt u v η ≠ η := Ne.symm heq
          simp [heq, heq']
      · rw [ite_eq_right (fun h => ho (hocc.mp h)), ite_eq_right ho]
  · push Not at hrel
    have hrel' : η ≠ η' ∧ η ≠ swapAt u v η' :=
      ⟨hrel.1.symm, fun h => hrel.2 (by rw [h, Crossover.swapAt_swapAt])⟩
    unfold singletMat
    simp [hrel.1, hrel.2, hrel'.1, hrel'.2]

lemma singletOp_mul_self (u v : V) : singletOp u v * singletOp u v = singletOp u v := by
  ext η' η
  rw [Matrix.mul_apply]
  simp only [singletOp_apply]
  by_cases ho : η u ≠ none ∧ η v ≠ none
  · have ho_sw : swapAt u v η u ≠ none ∧ swapAt u v η v ≠ none := by
      simpa [Crossover.swapAt_fst, Crossover.swapAt_snd, and_comm] using ho
    have hcol : ∀ ξ : TJConf V,
        singletMat u v η' ξ * singletMat u v ξ η =
          (singletMat u v η' ξ * (if ξ = η then 1 else 0) -
           singletMat u v η' ξ * (if ξ = swapAt u v η then 1 else 0)) / 2 := by
      intro ξ
      unfold singletMat
      rw [ite_eq_left ho]
      ring
    simp_rw [hcol, ← Finset.sum_div, Finset.sum_sub_distrib]
    have hs1 : ∑ ξ : TJConf V, singletMat u v η' ξ * (if ξ = η then 1 else 0) =
        singletMat u v η' η := by simp
    have hs2 : ∑ ξ : TJConf V, singletMat u v η' ξ * (if ξ = swapAt u v η then 1 else 0) =
        singletMat u v η' (swapAt u v η) := by simp
    rw [hs1, hs2]
    unfold singletMat
    rw [ite_eq_left ho, ite_eq_left ho_sw, Crossover.swapAt_swapAt]
    ring
  · have hcol0 : ∀ ξ : TJConf V, singletMat u v ξ η = 0 := fun ξ => by
      unfold singletMat; rw [ite_eq_right ho]
    simp [hcol0]

lemma opNorm_singletOp_le_one (u v : V) :
    ‖Matrix.toEuclideanCLM (n := TJConf V) (𝕜 := ℂ)
      ((singletOp u v).map Complex.ofReal)‖ ≤ 1 := by
  let P : Matrix (TJConf V) (TJConf V) ℂ := (singletOp u v).map Complex.ofReal
  have hP_sa : IsSelfAdjoint P := isSelfAdjoint_map_ofReal (singletOp_isSymm u v)
  have hP_idem : P * P = P := by
    dsimp [P]
    rw [← map_ofReal_mul, singletOp_mul_self]
  exact opNorm_proj_le_one hP_sa hP_idem

lemma cellExMat_isSymm (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :
    (cellExMat G D).IsSymm := by
  ext η' η
  simp only [Matrix.transpose_apply, cellExMat_apply]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · exact (singletOp_isSymm u v).apply η' η
  · rfl

lemma cellExMat_eq_zero_of_holes_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) {η' η : TJConf V} (h : holes η' ≠ holes η) :
    cellExMat G D η' η = 0 := by
  rw [cellExMat_apply]
  convert mul_zero _
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  split_ifs
  · exact singletMat_eq_zero_of_holes_ne u v h
  · rfl

private def holeProjMat (X : Finset V) : Matrix (TJConf V) (TJConf V) ℝ :=
  Matrix.diagonal fun η => if holes η = X then 1 else 0

private lemma cellExMat_commute_holeProjMat (G : SimpleGraph V) [DecidableRel G.Adj]
    (D X : Finset V) :
    Commute (cellExMat G D) (holeProjMat X) := by
  rw [commute_iff_eq]
  ext η' η
  simp only [holeProjMat, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hh : holes η' = holes η
  · simp [hh, mul_comm]
  · simp [cellExMat_eq_zero_of_holes_ne G D hh]

/-- Every spectral function `realCfc θ (cellExMat G D)` preserves the vacancy set `holes`. -/
theorem realCfc_cellExMat_eq_zero_of_holes_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : ℝ → ℝ) (D : Finset V) {η' η : TJConf V} (h : holes η' ≠ holes η) :
    realCfc θ (cellExMat G D) η' η = 0 := by
  have hcommC : Commute ((cellExMat G D).map Complex.ofReal)
      ((holeProjMat (holes η)).map Complex.ofReal) := by
    rw [commute_iff_eq, ← map_ofReal_mul, ← map_ofReal_mul]
    exact congrArg (fun M : Matrix (TJConf V) (TJConf V) ℝ => M.map Complex.ofReal)
      (cellExMat_commute_holeProjMat G D (holes η)).eq
  have hcfc := hcommC.cfc_real θ
  rw [← realCfc_map_ofReal θ (cellExMat_isSymm G D)] at hcfc
  have hent := congrFun (congrFun hcfc.eq η') η
  rw [← map_ofReal_mul, ← map_ofReal_mul] at hent
  have hreal := Complex.ofReal_injective (by simpa using hent)
  simp only [holeProjMat, Matrix.mul_diagonal, Matrix.diagonal_mul,
    ite_true, ite_eq_right h, mul_one, zero_mul] at hreal
  exact hreal

lemma qf_cellExMat_eq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (f : TJConf V → H) :
    qf (cellExMat G D) f =
      (2 * (D.card : ℝ))⁻¹ * ∑ u ∈ D, ∑ v ∈ D, if G.Adj u v then qf (singletMat u v) f else 0 := by
  have hfun : (fun η' η => cellExMat G D η' η) =
      (fun η' η => (2 * (D.card : ℝ))⁻¹ *
        ∑ u ∈ D, ∑ v ∈ D, if G.Adj u v then singletMat u v η' η else 0) := by
    funext η' η; exact cellExMat_apply G D η' η
  change qf (fun η' η => cellExMat G D η' η) f = _
  rw [hfun, qf_mul_mat, Crossover.qf_sum_mat D]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Crossover.qf_sum_mat D]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rfl
  · simp [qf]

lemma qf_cellExMat_torus_eq_singlets {d : Dim} {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Finset (Sites d L)) (f : TJConf (Sites d L) → H) :
    qf (cellExMat (torusGraph d.toNat L) D) f = (D.card : ℝ)⁻¹ * singlets d D f := by
  rw [qf_cellExMat_eq]
  unfold singlets bonds
  rw [Finset.sum_filter, Finset.sum_product]
  ring

lemma cellExMat_qf_bounds {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ)
    (D : Finset V) (f : TJConf V → H) :
    0 ≤ qf (cellExMat G D) f ∧ qf (cellExMat G D) f ≤ ((Δ : ℝ) / 2) * nsq f := by
  rw [qf_cellExMat_eq]
  have hnsq : 0 ≤ nsq f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hqf_nn : ∀ u v : V, 0 ≤ qf (singletMat u v) f := fun u v => by
    rw [Crossover.qf_singletMat]; exact Crossover.sngl_nonneg u v f
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ =>
    Finset.sum_nonneg fun v _ => by split_ifs; exacts [hqf_nn u v, le_rfl]), ?_⟩
  by_cases hD : D.card = 0
  · simp [hD]; positivity
  · have hDpos : (0 : ℝ) < D.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)
    have hrow : ∀ u ∈ D,
        (∑ v ∈ D, if G.Adj u v then qf (singletMat u v) f else 0) ≤ (Δ : ℝ) * nsq f := by
      intro u _
      calc
        (∑ v ∈ D, if G.Adj u v then qf (singletMat u v) f else 0)
            ≤ ∑ v ∈ D, if G.Adj u v then nsq f else 0 := by
              refine Finset.sum_le_sum fun v _ => ?_
              split_ifs
              · exact CubeTrial.qf_singletMat_le u v f
              · exact le_rfl
        _ ≤ ∑ v : V, if G.Adj u v then nsq f else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
                (fun _ _ _ => by split_ifs <;> positivity)
        _ = ((Finset.univ.filter fun v => G.Adj u v).card : ℝ) * nsq f := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Δ : ℝ) * nsq f :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hG u)) hnsq
    have hsum : (∑ u ∈ D, ∑ v ∈ D, if G.Adj u v then qf (singletMat u v) f else 0) ≤
        (D.card : ℝ) * ((Δ : ℝ) * nsq f) := by
      refine (Finset.sum_le_sum hrow).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    calc
      (2 * (D.card : ℝ))⁻¹ * ∑ u ∈ D, ∑ v ∈ D, (if G.Adj u v then qf (singletMat u v) f else 0)
          ≤ (2 * (D.card : ℝ))⁻¹ * ((D.card : ℝ) * ((Δ : ℝ) * nsq f)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((Δ : ℝ) / 2) * nsq f := by
            field_simp [hDpos.ne']

theorem cellExMat_spectrum_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hG : DegLe G Δ) (D : Finset V) :
    spectrum ℝ ((cellExMat G D).map Complex.ofReal) ⊆ Set.Icc (0 : ℝ) ((Δ : ℝ) / 2) := by
  intro t ht
  let MC : Matrix (TJConf V) (TJConf V) ℂ := (cellExMat G D).map Complex.ofReal
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at ht
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ht
  have heig : MC *ᵥ v = (t : ℂ) • v := by
    have hsm : (algebraMap ℝ (Matrix (TJConf V) (TJConf V) ℂ) t) = (t : ℂ) • 1 := by
      rw [Algebra.algebraMap_eq_smul_one]
      ext η' η
      simp [Complex.real_smul]
    rw [hsm, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
    exact (sub_eq_zero.mp h0).symm
  have hnsq_pos : 0 < nsq v := by
    obtain ⟨η, hη⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨η, Finset.mem_univ η, pow_pos (norm_pos_iff.mpr hη) 2⟩
  have hqf : qf (cellExMat G D) v = t * nsq v := by
    have h1 : (star v ⬝ᵥ (MC *ᵥ v)).re = qf (cellExMat G D) v := by
      unfold qf
      change (∑ η', star (v η') * ∑ η, ((cellExMat G D η' η : ℝ) : ℂ) * v η).re = _
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun η' _ => ?_
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun η _ => ?_
      simp only [Complex.inner, Complex.star_def, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have h2 : (star v ⬝ᵥ (MC *ᵥ v)).re = t * nsq v := by
      rw [heig, dotProduct_smul]
      have hsds : star v ⬝ᵥ v = ((nsq v : ℝ) : ℂ) := by
        unfold nsq
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [Pi.star_apply, Complex.ofReal_pow]
        exact Complex.conj_mul' (v η)
      rw [hsds, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact h1.symm.trans h2
  obtain ⟨hlo, hhi⟩ := cellExMat_qf_bounds G hG D v
  rw [hqf] at hlo hhi
  exact ⟨nonneg_of_mul_nonneg_left hlo hnsq_pos, le_of_mul_le_mul_right hhi hnsq_pos⟩

/-- Configuration site-swap matrix `W_{xy}` acting by `(realMatAct W_{xy} f) η = f (swapAt x y η)`. -/
def confSwapMat (x y : V) : Matrix (TJConf V) (TJConf V) ℝ :=
  Matrix.of fun η' η => if η = swapAt x y η' then 1 else 0

lemma realMatAct_confSwapMat {H : Type} [NormedAddCommGroup H] [Module ℝ H]
    (x y : V) (f : TJConf V → H) (η : TJConf V) :
    realMatAct (confSwapMat x y) f η = f (swapAt x y η) := by
  simp [realMatAct, confSwapMat]

lemma confSwapMat_isSymm (x y : V) : (confSwapMat x y).IsSymm := by
  ext η' η
  simp [confSwapMat, CubeTrial.eq_swapAt_iff]

lemma confSwapMat_mul_self (x y : V) : confSwapMat x y * confSwapMat x y = 1 := by
  ext η' η
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (swapAt x y η')]
  · simp [confSwapMat, Crossover.swapAt_swapAt, eq_comm]
  · intro ξ _ hne; simp [confSwapMat, hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

lemma confSwapMat_conj_apply (x y : V) (M : Matrix (TJConf V) (TJConf V) ℝ) (η' η : TJConf V) :
    (confSwapMat x y * M * confSwapMat x y) η' η = M (swapAt x y η') (swapAt x y η) := by
  simp [confSwapMat, Matrix.mul_apply, CubeTrial.eq_swapAt_iff x y _ η]

lemma confSwapMat_conj_singletOp (x y u v : V) :
    confSwapMat x y * singletOp u v * confSwapMat x y =
      singletOp (Equiv.swap x y u) (Equiv.swap x y v) := by
  ext η' η
  rw [confSwapMat_conj_apply]
  simp only [singletOp_apply]
  unfold singletMat
  have hocc : (swapAt x y η u ≠ none ∧ swapAt x y η v ≠ none) ↔
      (η (Equiv.swap x y u) ≠ none ∧ η (Equiv.swap x y v) ≠ none) := Iff.rfl
  have heq1 : (swapAt x y η' = swapAt x y η) ↔ (η' = η) :=
    ⟨fun h => by simpa [Crossover.swapAt_swapAt] using congrArg (swapAt x y) h,
     fun h => congrArg (swapAt x y) h⟩
  have heq2 : (swapAt x y η' = swapAt u v (swapAt x y η)) ↔
      (η' = swapAt (Equiv.swap x y u) (Equiv.swap x y v) η) := by
    have hsw : swapAt x y (swapAt u v (swapAt x y η)) =
        swapAt (Equiv.swap x y u) (Equiv.swap x y v) η := by
      funext z
      exact congrArg η (swap_conj_apply x y u v z)
    constructor
    · intro h
      have := congrArg (swapAt x y) h
      rwa [Crossover.swapAt_swapAt, hsw] at this
    · intro h
      rw [h, ← hsw, Crossover.swapAt_swapAt]
  by_cases ho : η (Equiv.swap x y u) ≠ none ∧ η (Equiv.swap x y v) ≠ none
  · rw [ite_eq_left (hocc.mpr ho), ite_eq_left ho]
    simp only [heq1, heq2]
  · rw [ite_eq_right (fun h => ho (hocc.mp h)), ite_eq_right ho]

lemma confSwapMat_conj_realCfc (θ : ℝ → ℝ) (x y : V) {M : Matrix (TJConf V) (TJConf V) ℝ}
    (hM : M.IsSymm) :
    confSwapMat x y * realCfc θ M * confSwapMat x y =
      realCfc θ (confSwapMat x y * M * confSwapMat x y) :=
  involutive_conj_realCfc θ (confSwapMat_isSymm x y) (confSwapMat_mul_self x y) hM

lemma singletOp_commute_of_disjoint {u v u' v' : V}
    (huu' : u ≠ u') (huv' : u ≠ v') (hvu' : v ≠ u') (hvv' : v ≠ v') :
    Commute (singletOp u v) (singletOp u' v') := by
  rw [commute_iff_eq]
  ext η' η
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [singletOp_apply]
  have hsw : ∀ ξ : TJConf V,
      swapAt u v (swapAt u' v' ξ) = swapAt u' v' (swapAt u v ξ) := by
    intro ξ
    funext z
    exact congrArg ξ (swap_comm_apply_of_disjoint huu' huv' hvu' hvv' z).symm
  have hocc1 : ∀ ξ : TJConf V,
      (swapAt u' v' ξ u ≠ none ∧ swapAt u' v' ξ v ≠ none) ↔ (ξ u ≠ none ∧ ξ v ≠ none) := by
    intro ξ
    simp [Crossover.swapAt_of_ne huu' huv', Crossover.swapAt_of_ne hvu' hvv']
  have hocc2 : ∀ ξ : TJConf V,
      (swapAt u v ξ u' ≠ none ∧ swapAt u v ξ v' ≠ none) ↔ (ξ u' ≠ none ∧ ξ v' ≠ none) := by
    intro ξ
    simp [Crossover.swapAt_of_ne huu'.symm hvu'.symm, Crossover.swapAt_of_ne huv'.symm hvv'.symm]
  by_cases ho1 : η u ≠ none ∧ η v ≠ none <;> by_cases ho2 : η u' ≠ none ∧ η v' ≠ none
  · have lhs_eq : ∑ ξ : TJConf V, singletMat u v η' ξ * singletMat u' v' ξ η =
        (singletMat u v η' η - singletMat u v η' (swapAt u' v' η)) / 2 := by
      have hterm : ∀ ξ : TJConf V, singletMat u v η' ξ * singletMat u' v' ξ η =
          (singletMat u v η' ξ * (if ξ = η then 1 else 0) -
           singletMat u v η' ξ * (if ξ = swapAt u' v' η then 1 else 0)) / 2 := by
        intro ξ; unfold singletMat; rw [ite_eq_left ho2]; ring
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib]; simp
    have rhs_eq : ∑ ξ : TJConf V, singletMat u' v' η' ξ * singletMat u v ξ η =
        (singletMat u' v' η' η - singletMat u' v' η' (swapAt u v η)) / 2 := by
      have hterm : ∀ ξ : TJConf V, singletMat u' v' η' ξ * singletMat u v ξ η =
          (singletMat u' v' η' ξ * (if ξ = η then 1 else 0) -
           singletMat u' v' η' ξ * (if ξ = swapAt u v η then 1 else 0)) / 2 := by
        intro ξ; unfold singletMat; rw [ite_eq_left ho1]; ring
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib]; simp
    rw [lhs_eq, rhs_eq]
    unfold singletMat
    rw [ite_eq_left ho1, ite_eq_left ((hocc1 η).mpr ho1),
      ite_eq_left ho2, ite_eq_left ((hocc2 η).mpr ho2), hsw η]
    ring
  · have hcol : ∀ ξ : TJConf V, singletMat u' v' ξ η = 0 := fun ξ => by
      unfold singletMat; rw [ite_eq_right ho2]
    have hrow : ∀ ξ : TJConf V, singletMat u' v' η' ξ * singletMat u v ξ η = 0 := fun ξ => by
      by_cases hξ : ξ = η ∨ ξ = swapAt u v η
      · rcases hξ with rfl | rfl
        · unfold singletMat; rw [ite_eq_right ho2, zero_mul]
        · have hno : ¬(swapAt u v η u' ≠ none ∧ swapAt u v η v' ≠ none) :=
            fun h => ho2 ((hocc2 η).mp h)
          unfold singletMat; rw [ite_eq_right hno, zero_mul]
      · push Not at hξ
        have : singletMat u v ξ η = 0 := by unfold singletMat; simp [hξ.1, hξ.2]
        rw [this, mul_zero]
    simp [hcol, hrow]
  · have hcol : ∀ ξ : TJConf V, singletMat u v ξ η = 0 := fun ξ => by
      unfold singletMat; rw [ite_eq_right ho1]
    have hrow : ∀ ξ : TJConf V, singletMat u v η' ξ * singletMat u' v' ξ η = 0 := fun ξ => by
      by_cases hξ : ξ = η ∨ ξ = swapAt u' v' η
      · rcases hξ with rfl | rfl
        · unfold singletMat; rw [ite_eq_right ho1, zero_mul]
        · have hno : ¬(swapAt u' v' η u ≠ none ∧ swapAt u' v' η v ≠ none) :=
            fun h => ho1 ((hocc1 η).mp h)
          unfold singletMat; rw [ite_eq_right hno, zero_mul]
      · push Not at hξ
        have : singletMat u' v' ξ η = 0 := by unfold singletMat; simp [hξ.1, hξ.2]
        rw [this, mul_zero]
    simp [hcol, hrow]
  · have h1 : ∀ ξ : TJConf V, singletMat u' v' ξ η = 0 := fun ξ => by
      unfold singletMat; rw [ite_eq_right ho2]
    have h2 : ∀ ξ : TJConf V, singletMat u v ξ η = 0 := fun ξ => by
      unfold singletMat; rw [ite_eq_right ho1]
    simp [h1, h2]

theorem cellExMat_commute_of_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    {D₁ D₂ : Finset V} (hdisj : Disjoint D₁ D₂) :
    Commute (cellExMat G D₁) (cellExMat G D₂) := by
  unfold cellExMat
  refine Commute.smul_left (Commute.smul_right
    (Commute.sum_left _ _ _ fun u₁ hu₁ => Commute.sum_left _ _ _ fun v₁ hv₁ =>
      Commute.sum_right _ _ _ fun u₂ hu₂ => Commute.sum_right _ _ _ fun v₂ hv₂ => ?_) _) _
  split_ifs with h₁ h₂
  · exact singletOp_commute_of_disjoint
      (fun e => Finset.disjoint_left.mp hdisj hu₁ (e ▸ hu₂))
      (fun e => Finset.disjoint_left.mp hdisj hu₁ (e ▸ hv₂))
      (fun e => Finset.disjoint_left.mp hdisj hv₁ (e ▸ hu₂))
      (fun e => Finset.disjoint_left.mp hdisj hv₁ (e ▸ hv₂))
  · exact Commute.zero_right _
  · exact Commute.zero_left _
  · exact Commute.zero_left _

theorem cellExMat_commute_conj_of_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    {D₁ D₂ : Finset V} (hdisj : Disjoint D₁ D₂) {x y : V} (hx : x ∉ D₁) (hy : y ∉ D₁) :
    Commute (cellExMat G D₁) (confSwapMat x y * cellExMat G D₂ * confSwapMat x y) := by
  have hconj : confSwapMat x y * cellExMat G D₂ * confSwapMat x y =
      (2 * (D₂.card : ℝ))⁻¹ • ∑ u₂ ∈ D₂, ∑ v₂ ∈ D₂,
        if G.Adj u₂ v₂ then
          singletOp (Equiv.swap x y u₂) (Equiv.swap x y v₂)
        else 0 := by
    unfold cellExMat
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun v₂ _ => ?_
    split_ifs
    · exact confSwapMat_conj_singletOp x y u₂ v₂
    · simp
  rw [hconj]
  unfold cellExMat
  have hnotMem : ∀ w ∈ D₂, Equiv.swap x y w ∉ D₁ := by
    intro w hw
    by_cases hwx : w = x
    · subst hwx; simpa using hy
    · by_cases hwy : w = y
      · subst hwy; simpa using hx
      · rw [Equiv.swap_apply_of_ne_of_ne hwx hwy]
        exact Finset.disjoint_right.mp hdisj hw
  refine Commute.smul_left (Commute.smul_right
    (Commute.sum_left _ _ _ fun u₁ hu₁ => Commute.sum_left _ _ _ fun v₁ hv₁ =>
      Commute.sum_right _ _ _ fun u₂ hu₂ => Commute.sum_right _ _ _ fun v₂ hv₂ => ?_) _) _
  split_ifs with h₁ h₂
  · exact singletOp_commute_of_disjoint
      (fun e => hnotMem u₂ hu₂ (e ▸ hu₁))
      (fun e => hnotMem v₂ hv₂ (e ▸ hu₁))
      (fun e => hnotMem u₂ hu₂ (e ▸ hv₁))
      (fun e => hnotMem v₂ hv₂ (e ▸ hv₁))
  · exact Commute.zero_right _
  · exact Commute.zero_left _
  · exact Commute.zero_left _

/-- Exact invariance of `cellExMat G D` under `confSwapMat x y` when `x, y ∉ D`. -/
theorem cellExMat_conj_eq_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) {x y : V} (hx : x ∉ D) (hy : y ∉ D) :
    confSwapMat x y * cellExMat G D * confSwapMat x y = cellExMat G D := by
  unfold cellExMat
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
  split_ifs
  · rw [confSwapMat_conj_singletOp,
      Equiv.swap_apply_of_ne_of_ne (fun e : u = x => hx (e ▸ hu)) (fun e : u = y => hy (e ▸ hu)),
      Equiv.swap_apply_of_ne_of_ne (fun e : v = x => hx (e ▸ hv)) (fun e : v = y => hy (e ▸ hv))]
  · simp

/-- Operator-norm bound on `confSwapMat x y * cellExMat G D * confSwapMat x y - cellExMat G D`,
bounded by `4 * Δ / |D|` independent of configuration-space dimension `3^|V|`. -/
theorem norm_cellExMat_conj_sub_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hG : DegLe G Δ) (D : Finset V) (x y : V) :
    ‖Matrix.toEuclideanCLM (n := TJConf V) (𝕜 := ℂ)
      ((confSwapMat x y * cellExMat G D * confSwapMat x y - cellExMat G D).map Complex.ofReal)‖ ≤
      (4 * (Δ : ℝ)) / (D.card : ℝ) := by
  by_cases hD : D.card = 0
  · have hDe : D = ∅ := Finset.card_eq_zero.mp hD
    subst hDe
    have hz : cellExMat G ∅ = 0 := by simp [cellExMat]
    have hz0 : (0 : Matrix (TJConf V) (TJConf V) ℝ).map Complex.ofReal = 0 := by
      ext η' η; simp
    simp [hz, hz0]
  have hDpos : (0 : ℝ) < D.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)
  let T := Matrix.toEuclideanCLM (n := TJConf V) (𝕜 := ℂ)
  let term : V → V → Matrix (TJConf V) (TJConf V) ℝ := fun u v =>
    if G.Adj u v then
      singletOp (Equiv.swap x y u) (Equiv.swap x y v) - singletOp u v
    else 0
  have hdiff : confSwapMat x y * cellExMat G D * confSwapMat x y - cellExMat G D =
      (2 * (D.card : ℝ))⁻¹ • ∑ u ∈ D, ∑ v ∈ D, term u v := by
    unfold cellExMat
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    dsimp [term]
    split_ifs
    · rw [confSwapMat_conj_singletOp]
    · simp
  have hmap_diff :
      ((confSwapMat x y * cellExMat G D * confSwapMat x y - cellExMat G D).map Complex.ofReal) =
      (((2 * (D.card : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ u ∈ D, ∑ v ∈ D, (term u v).map Complex.ofReal := by
    rw [hdiff]
    ext η' η
    simp [Matrix.sum_apply]
  rw [hmap_diff, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * (D.card : ℝ))⁻¹)]
  have hz_map : (0 : Matrix (TJConf V) (TJConf V) ℝ).map Complex.ofReal = 0 := by
    ext η' η; simp
  have hterm_le : ∀ u v : V, ‖T ((term u v).map Complex.ofReal)‖ ≤
      2 * ((if G.Adj u v ∧ u = x then (1 : ℝ) else 0) +
           (if G.Adj u v ∧ v = x then (1 : ℝ) else 0) +
           (if G.Adj u v ∧ u = y then (1 : ℝ) else 0) +
           (if G.Adj u v ∧ v = y then (1 : ℝ) else 0)) := by
    intro u v
    have ha1 : (0 : ℝ) ≤ if G.Adj u v ∧ u = x then 1 else 0 := by split_ifs <;> positivity
    have ha2 : (0 : ℝ) ≤ if G.Adj u v ∧ v = x then 1 else 0 := by split_ifs <;> positivity
    have ha3 : (0 : ℝ) ≤ if G.Adj u v ∧ u = y then 1 else 0 := by split_ifs <;> positivity
    have ha4 : (0 : ℝ) ≤ if G.Adj u v ∧ v = y then 1 else 0 := by split_ifs <;> positivity
    by_cases ha : G.Adj u v
    · have ht_eq : term u v = singletOp (Equiv.swap x y u) (Equiv.swap x y v) - singletOp u v :=
        ite_eq_left ha
      rw [ht_eq]
      by_cases htouch : u = x ∨ u = y ∨ v = x ∨ v = y
      · have hsub_map :
            (singletOp (Equiv.swap x y u) (Equiv.swap x y v) - singletOp u v).map Complex.ofReal =
            (singletOp (Equiv.swap x y u) (Equiv.swap x y v)).map Complex.ofReal -
            (singletOp u v).map Complex.ofReal := by
          ext η' η; simp
        rw [hsub_map, map_sub]
        have h2norm :
            ‖T ((singletOp (Equiv.swap x y u) (Equiv.swap x y v)).map Complex.ofReal) -
             T ((singletOp u v).map Complex.ofReal)‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          linarith [opNorm_singletOp_le_one (Equiv.swap x y u) (Equiv.swap x y v),
            opNorm_singletOp_le_one u v]
        have h1 : (1 : ℝ) ≤
            (if G.Adj u v ∧ u = x then (1 : ℝ) else 0) +
            (if G.Adj u v ∧ v = x then (1 : ℝ) else 0) +
            (if G.Adj u v ∧ u = y then (1 : ℝ) else 0) +
            (if G.Adj u v ∧ v = y then (1 : ℝ) else 0) := by
          rcases htouch with hux | huy | hvx | hvy
          · have h_one : (if G.Adj u v ∧ u = x then (1 : ℝ) else 0) = 1 :=
              ite_eq_left ⟨ha, hux⟩
            linarith
          · have h_one : (if G.Adj u v ∧ u = y then (1 : ℝ) else 0) = 1 :=
              ite_eq_left ⟨ha, huy⟩
            linarith
          · have h_one : (if G.Adj u v ∧ v = x then (1 : ℝ) else 0) = 1 :=
              ite_eq_left ⟨ha, hvx⟩
            linarith
          · have h_one : (if G.Adj u v ∧ v = y then (1 : ℝ) else 0) = 1 :=
              ite_eq_left ⟨ha, hvy⟩
            linarith
        linarith
      · push Not at htouch
        obtain ⟨hux, huy, hvx, hvy⟩ := htouch
        rw [Equiv.swap_apply_of_ne_of_ne hux huy, Equiv.swap_apply_of_ne_of_ne hvx hvy,
          sub_self, hz_map, map_zero, norm_zero]
        linarith
    · have ht_eq : term u v = 0 := ite_eq_right ha
      rw [ht_eq, hz_map, map_zero, norm_zero]
      linarith
  have hsum_norm : ‖T (∑ u ∈ D, ∑ v ∈ D, (term u v).map Complex.ofReal)‖ ≤ 8 * (Δ : ℝ) := by
    calc
      ‖T (∑ u ∈ D, ∑ v ∈ D, (term u v).map Complex.ofReal)‖
          = ‖∑ u ∈ D, ∑ v ∈ D, T ((term u v).map Complex.ofReal)‖ := by simp only [map_sum]
      _ ≤ ∑ u ∈ D, ‖∑ v ∈ D, T ((term u v).map Complex.ofReal)‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ D, ∑ v ∈ D, ‖T ((term u v).map Complex.ofReal)‖ :=
            Finset.sum_le_sum fun u _ => norm_sum_le _ _
      _ ≤ ∑ u : V, ∑ v : V, ‖T ((term u v).map Complex.ofReal)‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) |>
            le_trans (Finset.sum_le_sum fun u _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
                (fun _ _ _ => norm_nonneg _))
      _ ≤ ∑ u : V, ∑ v : V,
            2 * ((if G.Adj u v ∧ u = x then (1 : ℝ) else 0) +
                 (if G.Adj u v ∧ v = x then (1 : ℝ) else 0) +
                 (if G.Adj u v ∧ u = y then (1 : ℝ) else 0) +
                 (if G.Adj u v ∧ v = y then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm_le u v
      _ ≤ 8 * (Δ : ℝ) := by
            obtain ⟨hx1, hx2⟩ := card_adj_eq_site_le G hG x
            obtain ⟨hy1, hy2⟩ := card_adj_eq_site_le G hG y
            simp only [← Finset.mul_sum, Finset.sum_add_distrib]
            linarith
  calc
    (2 * (D.card : ℝ))⁻¹ * ‖T (∑ u ∈ D, ∑ v ∈ D, (term u v).map Complex.ofReal)‖
        ≤ (2 * (D.card : ℝ))⁻¹ * (8 * (Δ : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_norm (by positivity)
    _ = (4 * (Δ : ℝ)) / (D.card : ℝ) := by
          field_simp [hDpos.ne']
          ring

/-! ## Part 5: Exact intertwining between `cellExMat` and `cellExSpin` via `holeVec` -/

private def holeEmbedMat (X : Finset V) : Matrix (Cfg V) (TJConf V) ℂ :=
  Matrix.of fun σ η => if (∀ z ∈ X, σ z = 0) ∧ η = mkConf X σ then 1 else 0

private lemma holeEmbedMat_mulVec (X : Finset V) (ψ : TJConf V → ℂ) :
    holeEmbedMat X *ᵥ ψ = holeVec ψ X := by
  funext σ
  change ∑ η : TJConf V,
      (if (∀ z ∈ X, σ z = 0) ∧ η = mkConf X σ then (1 : ℂ) else 0) * ψ η = _
  rw [holeVec_eq]
  by_cases h : ∀ z ∈ X, σ z = 0
  · rw [ite_eq_left h, Finset.sum_eq_single (mkConf X σ)]
    · rw [ite_eq_left ⟨h, rfl⟩, one_mul]
    · intro η _ hne; rw [ite_eq_right (fun hh => hne hh.2), zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun η _ => by rw [ite_eq_right (fun hh => h hh.1), zero_mul]

private lemma cellExSpin_intertwine_holeEmbedMat (G : SimpleGraph V) [DecidableRel G.Adj]
    (D X : Finset V) :
    cellExSpin G D X * holeEmbedMat X =
      holeEmbedMat X * (cellExMat G D).map Complex.ofReal := by
  have hpair : ∀ u v : V,
      (if u ∉ X ∧ v ∉ X then pairOp u v else 0) * holeEmbedMat X =
        holeEmbedMat X * (singletOp u v).map Complex.ofReal := by
    intro u v
    ext σ η
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hrhs : (∑ ξ : TJConf V, holeEmbedMat X σ ξ *
        ((singletMat u v ξ η : ℝ) : ℂ)) =
        if ∀ z ∈ X, σ z = 0 then ((singletMat u v η (mkConf X σ) : ℝ) : ℂ) else 0 := by
      by_cases hd : ∀ z ∈ X, σ z = 0
      · rw [ite_eq_left hd, Finset.sum_eq_single (mkConf X σ)]
        · dsimp [holeEmbedMat]
          rw [ite_eq_left ⟨hd, rfl⟩, one_mul]
          exact congrArg Complex.ofReal (((singletOp_isSymm u v).apply (mkConf X σ) η).symm)
        · intro ξ _ hne
          dsimp [holeEmbedMat]
          rw [ite_eq_right (fun hh => hne hh.2), zero_mul]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · rw [ite_eq_right hd]
        exact Finset.sum_eq_zero fun ξ _ => by
          dsimp [holeEmbedMat]
          rw [ite_eq_right (fun hh => hd hh.1), zero_mul]
    change _ = ∑ ξ : TJConf V, holeEmbedMat X σ ξ * ((singletMat u v ξ η : ℝ) : ℂ)
    rw [hrhs]
    by_cases huv : u ∉ X ∧ v ∉ X
    · rw [ite_eq_left huv]
      have hhlhs : (∑ τ : Cfg V, pairOp u v σ τ * holeEmbedMat X τ η) =
          (holeEmbedMat X σ η - holeEmbedMat X (swapCfg u v σ) η) / 2 := by
        have h1 : ∀ τ : Cfg V, pairOp u v σ τ * holeEmbedMat X τ η =
            ((if τ = σ then (1 : ℂ) else 0) * holeEmbedMat X τ η -
             (if τ = swapCfg u v σ then (1 : ℂ) else 0) * holeEmbedMat X τ η) / 2 := by
          intro τ
          have hiff : σ = swapCfg u v τ ↔ τ = swapCfg u v σ :=
            ⟨fun h => by rw [h, swapCfg_swapCfg], fun h => by rw [h, swapCfg_swapCfg]⟩
          unfold pairOp
          simp only [Matrix.of_apply, eq_comm (a := σ) (b := τ), hiff]
          ring
        simp_rw [h1, ← Finset.sum_div, Finset.sum_sub_distrib]; simp
      rw [hhlhs]
      have hd_sw : (∀ z ∈ X, swapCfg u v σ z = 0) ↔ (∀ z ∈ X, σ z = 0) := by
        refine ⟨fun h z hz => ?_, fun h z hz => ?_⟩
        · have hzu : z ≠ u := fun e => huv.1 (e ▸ hz)
          have hzv : z ≠ v := fun e => huv.2 (e ▸ hz)
          simpa [swapCfg, Equiv.swap_apply_of_ne_of_ne hzu hzv] using h z hz
        · have hzu : z ≠ u := fun e => huv.1 (e ▸ hz)
          have hzv : z ≠ v := fun e => huv.2 (e ▸ hz)
          simp [swapCfg, Equiv.swap_apply_of_ne_of_ne hzu hzv, h z hz]
      by_cases hd : ∀ z ∈ X, σ z = 0
      · rw [ite_eq_left hd]
        have hocc : mkConf X σ u ≠ none ∧ mkConf X σ v ≠ none := by
          simp [mkConf, huv.1, huv.2]
        have hsw_mk : swapAt u v (mkConf X σ) = mkConf X (swapCfg u v σ) :=
          swapAt_mkConf (swap_mem_of_notMem huv.1 huv.2) σ
        have hemb1 : holeEmbedMat X σ η = if η = mkConf X σ then 1 else 0 := by
          dsimp [holeEmbedMat]
          by_cases h1 : η = mkConf X σ
          · rw [ite_eq_left ⟨hd, h1⟩, ite_eq_left h1]
          · rw [ite_eq_right (fun hh => h1 hh.2), ite_eq_right h1]
        have hemb2 : holeEmbedMat X (swapCfg u v σ) η =
            if η = mkConf X (swapCfg u v σ) then 1 else 0 := by
          dsimp [holeEmbedMat]
          by_cases h2 : η = mkConf X (swapCfg u v σ)
          · rw [ite_eq_left ⟨hd_sw.mpr hd, h2⟩, ite_eq_left h2]
          · rw [ite_eq_right (fun hh => h2 hh.2), ite_eq_right h2]
        rw [hemb1, hemb2]
        unfold singletMat
        rw [ite_eq_left hocc, hsw_mk]
        split_ifs <;> norm_num
      · rw [ite_eq_right hd]
        have hd2 : ¬∀ z ∈ X, swapCfg u v σ z = 0 := fun h => hd (hd_sw.mp h)
        have hemb1 : holeEmbedMat X σ η = 0 := by
          dsimp [holeEmbedMat]; exact ite_eq_right fun hh => hd hh.1
        have hemb2 : holeEmbedMat X (swapCfg u v σ) η = 0 := by
          dsimp [holeEmbedMat]; exact ite_eq_right fun hh => hd2 hh.1
        rw [hemb1, hemb2]; ring
    · rw [ite_eq_right huv]
      simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
      by_cases hd : ∀ z ∈ X, σ z = 0
      · rw [ite_eq_left hd]
        have hno : ¬(mkConf X σ u ≠ none ∧ mkConf X σ v ≠ none) := by
          simpa [mkConf] using huv
        unfold singletMat
        rw [ite_eq_right hno, Complex.ofReal_zero]
      · rw [ite_eq_right hd]
  have hmatC : (cellExMat G D).map Complex.ofReal =
      (((2 * (D.card : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ u ∈ D, ∑ v ∈ D,
          if G.Adj u v then (singletOp u v).map Complex.ofReal else 0 := by
    ext η' η
    simp only [Matrix.map_apply, cellExMat_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sum_apply, Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases ha : G.Adj u v
    · rw [ite_eq_left ha, ite_eq_left ha, Matrix.map_apply, singletOp_apply]
    · rw [ite_eq_right ha, ite_eq_right ha, Matrix.zero_apply, Complex.ofReal_zero]
  have hrect_sum_mul : ∀ (f : V → Op V),
      (∑ u ∈ D, f u) * holeEmbedMat X = ∑ u ∈ D, f u * holeEmbedMat X := by
    intro f; ext r c; simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hrect_mul_sum : ∀ (f : V → Matrix (TJConf V) (TJConf V) ℂ),
      holeEmbedMat X * (∑ u ∈ D, f u) = ∑ u ∈ D, holeEmbedMat X * f u := by
    intro f; ext r c; simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hmatC]
  unfold cellExSpin
  rw [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  rw [hrect_sum_mul, hrect_mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hrect_sum_mul, hrect_mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases ha : G.Adj u v
  · have hcond : (if G.Adj u v ∧ u ∉ X ∧ v ∉ X then pairOp u v else 0) =
        if u ∉ X ∧ v ∉ X then pairOp u v else 0 :=
      if_congr ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩ rfl rfl
    rw [hcond, ite_eq_left ha, hpair u v]
  · have hno : ¬(G.Adj u v ∧ u ∉ X ∧ v ∉ X) := fun h => ha h.1
    rw [ite_eq_right hno, ite_eq_right ha, Matrix.zero_mul, Matrix.mul_zero]

/-- Exact intertwining between `realMatAct (realCfc θ (cellExMat G D))` on `TJConf V → ℂ`
and `cfc θ (cellExSpin G D X)` on the fixed-hole spin sector `holeVec ψ X`. -/
theorem holeVec_realMatAct_realCfc_cellExMat (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : ℝ → ℝ) (D X : Finset V) (ψ : TJConf V → ℂ) :
    holeVec (realMatAct (realCfc θ (cellExMat G D)) ψ) X =
      cfc θ (cellExSpin G D X) *ᵥ holeVec ψ X := by
  have hact : realMatAct (realCfc θ (cellExMat G D)) ψ =
      ((realCfc θ (cellExMat G D)).map Complex.ofReal) *ᵥ ψ := by
    funext η'
    unfold realMatAct Matrix.mulVec dotProduct
    simp only [Matrix.map_apply, Complex.real_smul]
  rw [hact, realCfc_map_ofReal θ (cellExMat_isSymm G D),
    ← holeEmbedMat_mulVec, ← holeEmbedMat_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hint := matrix_cfc_intertwine θ (cellExSpin_isSelfAdjoint G D X)
    (isSelfAdjoint_map_ofReal (cellExMat_isSymm G D)) (holeEmbedMat X)
    (cellExSpin_intertwine_holeEmbedMat G D X)
  rw [hint]

end ConfSector

end WeakExchange.Reading
