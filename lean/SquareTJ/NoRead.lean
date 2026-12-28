-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardDoping.Spin.Algebra
public import HubbardCoexistence.Defs.Model
import Mathlib

/-!
# Lemma 2.2 (`lem:noread`): Singlet bounds from total spin alone (no exchange readings)

Proves both parts of Lemma 2.2 of the paper directly from Lean's three axioms:
* **Part (a) (`lemma_2_2_a_matching`, `lemma_2_2_a_torus`):** On the total spin `n/2 - ν` sector
  of a cell `D` with `n` spins (`ν ≤ n/2`), any matching `M` of disjoint pairs in the spin set
  `A` satisfies `∑_{e ∈ M} P_e ≤ ν`, and hence the sum over all nearest-neighbor bonds of a 2D
  cell `D` (which decomposes into 4 matchings, two per coordinate direction) satisfies
  `∑_{⟨x,y⟩ ⊂ A} P_{xy} ≤ 4 ν`.
* **Part (b) (`lemma_2_2_b`):** The projection onto total spins `n/2 - ν` with `ν > τ₀ |D|` is
  bounded by `2 τ₀⁻² |D|⁻² ∑_{{p,q} ⊂ A} P_{pq}`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.NoRead

open HubbardDoping.Spin HubbardCoexistence
open scoped BigOperators Matrix ComplexConjugate

section GeneralCell

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma quad_add (M N : Op V) (Ψ : Cfg V → ℂ) :
    quad (M + N) Ψ = quad M Ψ + quad N Ψ := by
  unfold quad
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]

private lemma quad_sum {ι : Type*} (s : Finset ι) (f : ι → Op V) (Ψ : Cfg V → ℂ) :
    quad (∑ i ∈ s, f i) Ψ = ∑ i ∈ s, quad (f i) Ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quad]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, quad_add, ih]

private lemma quad_smul_real (c : ℝ) (M : Op V) (Ψ : Cfg V → ℂ) :
    quad ((c : ℂ) • M) Ψ = c * quad M Ψ := by
  unfold quad
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma quad_one (Ψ : Cfg V → ℂ) : quad (1 : Op V) Ψ = sqn Ψ := by
  unfold quad sqn
  rw [Matrix.one_mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  exact_mod_cast (rfl : (‖Ψ σ‖ ^ 2 : ℝ) = ‖Ψ σ‖ ^ 2)

private lemma quad_proj_nonneg {P : Op V} (hsa : IsSelfAdjoint P) (hid : P * P = P)
    (Ψ : Cfg V → ℂ) : 0 ≤ quad P Ψ := by
  have h1 : quad P Ψ = sqn (P *ᵥ Ψ) := by
    unfold quad sqn
    have hP : Pᴴ = P := hsa
    have hmul : star Ψ ⬝ᵥ P *ᵥ Ψ = star (P *ᵥ Ψ) ⬝ᵥ (P *ᵥ Ψ) := by
      rw [Matrix.star_mulVec, hP, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hid]
    rw [hmul, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    exact_mod_cast (rfl : (‖(P *ᵥ Ψ) σ‖ ^ 2 : ℝ) = ‖(P *ᵥ Ψ) σ‖ ^ 2)
  rw [h1]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- On a singlet pair `{u, v}`, the pair spin `(S_u + S_v)_a` annihilates `pairOp u v`. -/
lemma spinA_pair_mul_pairOp {u v : V} (huv : u ≠ v) (a : Fin 3) :
    spinA {u, v} a * pairOp u v = 0 := by
  have hspin : spinA {u, v} a = siteOp u ((1 / 2 : ℂ) • sigma a) + siteOp v ((1 / 2 : ℂ) • sigma a) := by
    unfold spinA
    rw [Finset.sum_pair huv]
  have hpair : pairOp u v = (1 / 4 : ℂ) • (1 : Op V) -
      ∑ b : Fin 3, siteOp u ((1 / 2 : ℂ) • sigma b) * siteOp v ((1 / 2 : ℂ) • sigma b) :=
    pairOp_eq huv
  -- Check on each of the 3 Pauli axes via exact 2x2 matrix algebra (`siteOp_mul` + `siteOp_commute`)
  have hsq : ∀ b : Fin 3, ((1 / 2 : ℂ) • sigma b) * ((1 / 2 : ℂ) • sigma b) = (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro b; fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [sigma, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have hanti : ∀ b c : Fin 3, b ≠ c →
      ((1 / 2 : ℂ) • sigma b) * ((1 / 2 : ℂ) • sigma c) +
      ((1 / 2 : ℂ) • sigma c) * ((1 / 2 : ℂ) • sigma b) = 0 := by
    intro b c hbc
    fin_cases b <;> fin_cases c <;> try exact absurd rfl hbc
    all_goals ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [sigma, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hsite1 : ∀ x : V, siteOp x (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    intro x; ext σ τ
    simp only [siteOp, Matrix.of_apply, Matrix.one_apply]
    by_cases h : σ = τ
    · subst h; simp
    · split_ifs with h1 h2
      · exfalso; apply h; funext y
        by_cases hy : y = x
        · subst hy; exact h2
        · exact h1 y hy
      · rfl
      · rfl
  have hsite_smul : ∀ (x : V) (c : ℂ) (m : Matrix (Fin 2) (Fin 2) ℂ),
      siteOp x (c • m) = c • siteOp x m := by
    intro x c m; ext σ τ
    simp only [siteOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hsite_add : ∀ (x : V) (m₁ m₂ : Matrix (Fin 2) (Fin 2) ℂ),
      siteOp x (m₁ + m₂) = siteOp x m₁ + siteOp x m₂ := by
    intro x m₁ m₂; ext σ τ
    simp only [siteOp, Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> ring
  have hsite_zero : ∀ x : V, siteOp x (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    intro x; ext σ τ; simp [siteOp]
  -- Define shorthand U_b = siteOp u (½ σ_b), V_b = siteOp v (½ σ_b)
  let U : Fin 3 → Op V := fun b => siteOp u ((1 / 2 : ℂ) • sigma b)
  let W : Fin 3 → Op V := fun b => siteOp v ((1 / 2 : ℂ) • sigma b)
  have hUW : ∀ b c : Fin 3, Commute (U b) (W c) := fun b c => siteOp_commute huv _ _
  have hU_sq : ∀ b : Fin 3, U b * U b = (1 / 4 : ℂ) • (1 : Op V) := fun b => by
    dsimp only [U]; rw [siteOp_mul, hsq b, hsite_smul, hsite1]
  have hW_sq : ∀ b : Fin 3, W b * W b = (1 / 4 : ℂ) • (1 : Op V) := fun b => by
    dsimp only [W]; rw [siteOp_mul, hsq b, hsite_smul, hsite1]
  have hprod :
      ((1 / 2 : ℂ) • sigma 0) * ((1 / 2 : ℂ) • sigma 1) = (Complex.I / 2) • ((1 / 2 : ℂ) • sigma 2) ∧
      ((1 / 2 : ℂ) • sigma 1) * ((1 / 2 : ℂ) • sigma 0) = (-(Complex.I / 2)) • ((1 / 2 : ℂ) • sigma 2) ∧
      ((1 / 2 : ℂ) • sigma 1) * ((1 / 2 : ℂ) • sigma 2) = (Complex.I / 2) • ((1 / 2 : ℂ) • sigma 0) ∧
      ((1 / 2 : ℂ) • sigma 2) * ((1 / 2 : ℂ) • sigma 1) = (-(Complex.I / 2)) • ((1 / 2 : ℂ) • sigma 0) ∧
      ((1 / 2 : ℂ) • sigma 2) * ((1 / 2 : ℂ) • sigma 0) = (Complex.I / 2) • ((1 / 2 : ℂ) • sigma 1) ∧
      ((1 / 2 : ℂ) • sigma 0) * ((1 / 2 : ℂ) • sigma 2) = (-(Complex.I / 2)) • ((1 / 2 : ℂ) • sigma 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [sigma, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring)
  have hU01 : U 0 * U 1 = (Complex.I / 2) • U 2 := by dsimp only [U]; rw [siteOp_mul, hprod.1, hsite_smul]
  have hU10 : U 1 * U 0 = (-(Complex.I / 2)) • U 2 := by dsimp only [U]; rw [siteOp_mul, hprod.2.1, hsite_smul]
  have hU12 : U 1 * U 2 = (Complex.I / 2) • U 0 := by dsimp only [U]; rw [siteOp_mul, hprod.2.2.1, hsite_smul]
  have hU21 : U 2 * U 1 = (-(Complex.I / 2)) • U 0 := by dsimp only [U]; rw [siteOp_mul, hprod.2.2.2.1, hsite_smul]
  have hU20 : U 2 * U 0 = (Complex.I / 2) • U 1 := by dsimp only [U]; rw [siteOp_mul, hprod.2.2.2.2.1, hsite_smul]
  have hU02 : U 0 * U 2 = (-(Complex.I / 2)) • U 1 := by dsimp only [U]; rw [siteOp_mul, hprod.2.2.2.2.2, hsite_smul]
  have hW01 : W 0 * W 1 = (Complex.I / 2) • W 2 := by dsimp only [W]; rw [siteOp_mul, hprod.1, hsite_smul]
  have hW10 : W 1 * W 0 = (-(Complex.I / 2)) • W 2 := by dsimp only [W]; rw [siteOp_mul, hprod.2.1, hsite_smul]
  have hW12 : W 1 * W 2 = (Complex.I / 2) • W 0 := by dsimp only [W]; rw [siteOp_mul, hprod.2.2.1, hsite_smul]
  have hW21 : W 2 * W 1 = (-(Complex.I / 2)) • W 0 := by dsimp only [W]; rw [siteOp_mul, hprod.2.2.2.1, hsite_smul]
  have hW20 : W 2 * W 0 = (Complex.I / 2) • W 1 := by dsimp only [W]; rw [siteOp_mul, hprod.2.2.2.2.1, hsite_smul]
  have hW02 : W 0 * W 2 = (-(Complex.I / 2)) • W 1 := by dsimp only [W]; rw [siteOp_mul, hprod.2.2.2.2.2, hsite_smul]
  rw [hspin, hpair]
  change (U a + W a) * ((1 / 4 : ℂ) • (1 : Op V) - ∑ b : Fin 3, U b * W b) = 0
  rw [Fin.sum_univ_three]
  have hWU : ∀ b c : Fin 3, W b * (U c * W c) = U c * (W b * W c) := fun b c => by
    rw [← mul_assoc, ← (hUW c b).eq, mul_assoc]
  fin_cases a
  · change (U 0 + W 0) * ((1 / 4 : ℂ) • (1 : Op V) - (U 0 * W 0 + U 1 * W 1 + U 2 * W 2)) = 0
    simp only [add_mul, mul_sub, mul_add, Matrix.mul_smul, mul_one, hWU, hW_sq, hW01, hW02]
    simp only [← mul_assoc, hU_sq, hU01, hU02, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    module
  · change (U 1 + W 1) * ((1 / 4 : ℂ) • (1 : Op V) - (U 0 * W 0 + U 1 * W 1 + U 2 * W 2)) = 0
    simp only [add_mul, mul_sub, mul_add, Matrix.mul_smul, mul_one, hWU, hW_sq, hW10, hW12]
    simp only [← mul_assoc, hU_sq, hU10, hU12, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    module
  · change (U 2 + W 2) * ((1 / 4 : ℂ) • (1 : Op V) - (U 0 * W 0 + U 1 * W 1 + U 2 * W 2)) = 0
    simp only [add_mul, mul_sub, mul_add, Matrix.mul_smul, mul_one, hWU, hW_sq, hW20, hW21]
    simp only [← mul_assoc, hU_sq, hU20, hU21, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    module

/-- `pairOp u v` commutes with `pairOp u' v'` whenever `{u, v}` and `{u', v'}` are disjoint. -/
lemma pairOp_commute_of_disjoint {u v u' v' : V} (huv : u ≠ v) (huv' : u' ≠ v')
    (hdisj : Disjoint ({u, v} : Finset V) {u', v'}) :
    Commute (pairOp u v) (pairOp u' v') := by
  rw [pairOp_eq huv, pairOp_eq huv']
  refine Commute.sub_left (Commute.smul_left (Commute.one_left _) _) ?_
  refine Commute.sub_right (Commute.smul_right (Commute.one_right _) _) ?_
  refine Commute.sum_left _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => ?_
  have h1 : u ≠ u' := fun h => (Finset.disjoint_left.mp hdisj) (by simp : u ∈ ({u, v} : Finset V)) (by simp [h])
  have h2 : u ≠ v' := fun h => (Finset.disjoint_left.mp hdisj) (by simp : u ∈ ({u, v} : Finset V)) (by simp [h])
  have h3 : v ≠ u' := fun h => (Finset.disjoint_left.mp hdisj) (by simp : v ∈ ({u, v} : Finset V)) (by simp [h])
  have h4 : v ≠ v' := fun h => (Finset.disjoint_left.mp hdisj) (by simp : v ∈ ({u, v} : Finset V)) (by simp [h])
  exact ((siteOp_commute h1 _ _).mul_right (siteOp_commute h2 _ _)).mul_left
    ((siteOp_commute h3 _ _).mul_right (siteOp_commute h4 _ _))

/-- `pairOp u v` commutes with `totSq A` whenever `{u, v} ⊆ A`. -/
lemma totSq_commute_pairOp {A : Finset V} {u v : V} (huv : u ≠ v) (hu : u ∈ A) (hv : v ∈ A) :
    Commute (totSq A) (pairOp u v) := by
  have hcomm_spin : ∀ a : Fin 3, Commute (spinA A a) (pairOp u v) := by
    intro a
    have hsplit : A = {u, v} ∪ (A \ {u, v}) := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx; tauto
      · rintro ((rfl | rfl) | ⟨hx, _⟩) <;> assumption
    have hdisj : Disjoint ({u, v} : Finset V) (A \ {u, v}) := Finset.disjoint_sdiff
    have hA : spinA A a = spinA {u, v} a + spinA (A \ {u, v}) a := by
      unfold spinA; conv_lhs => rw [hsplit]
      exact Finset.sum_union hdisj
    rw [hA]
    refine Commute.add_left ?_ ?_
    · rw [commute_iff_eq]
      have hl : spinA {u, v} a * pairOp u v = 0 := spinA_pair_mul_pairOp huv a
      have hr : pairOp u v * spinA {u, v} a = 0 := by
        have hst := congrArg star hl
        rw [star_mul, star_zero, (spinA_isSelfAdjoint {u, v} a).star_eq,
          (pairOp_proj huv).1.star_eq] at hst
        exact hst
      rw [hl, hr]
    · rw [pairOp_eq huv]
      refine Commute.sub_right (Commute.smul_right (Commute.one_right _) _) ?_
      refine Commute.sum_right _ _ _ fun b _ => ?_
      unfold spinA
      refine Commute.sum_left _ _ _ fun x hx => ?_
      have hxu : x ≠ u := fun h => by
        subst h; exact (Finset.mem_sdiff.mp hx).2 (by simp)
      have hxv : x ≠ v := fun h => by
        subst h; exact (Finset.mem_sdiff.mp hx).2 (by simp)
      exact (siteOp_commute hxu _ _).mul_right (siteOp_commute hxv _ _)
  unfold totSq
  refine Commute.sum_left _ _ _ fun a _ => (hcomm_spin a).mul_left (hcomm_spin a)

/-- If two self-adjoint operators `M, N` agree on an invariant projection `Q` (`M * Q = N * Q`
and `Q` commutes with both `M` and `N`), then their spectral projections agree on `Q`:
`specProj M lam * Q = specProj N lam * Q`. -/
lemma specProj_mul_eq_of_eq_on_proj {M N Q : Op V} (hM : IsSelfAdjoint M) (hN : IsSelfAdjoint N)
    (hMQ : Commute M Q) (hNQ : Commute N Q) (heq : M * Q = N * Q) (lam : ℝ) :
    specProj M lam * Q = specProj N lam * Q := by
  have hpoly : ∀ p : Polynomial ℝ, Polynomial.aeval M p * Q = Polynomial.aeval N p * Q := by
    intro p
    induction p using Polynomial.induction_on with
    | C r => simp [Algebra.algebraMap_eq_smul_one]
    | add p₁ p₂ h₁ h₂ => simp [map_add, add_mul, h₁, h₂]
    | monomial n r ih =>
      rw [pow_succ, ← mul_assoc, map_mul (Polynomial.aeval M), map_mul (Polynomial.aeval N),
        Polynomial.aeval_X, Polynomial.aeval_X,
        mul_assoc, heq, hNQ.eq, ← mul_assoc, ih, mul_assoc, ← hNQ.eq, ← mul_assoc]
  -- Over finite spectrum, the indicator function agrees with a Lagrange interpolating polynomial
  let S : Finset ℝ := (Matrix.finite_real_spectrum (A := M)).toFinset ∪
    (Matrix.finite_real_spectrum (A := N)).toFinset
  let f : ℝ → ℝ := fun t => if t = lam then 1 else 0
  have hnodup : Set.InjOn id (S : Set ℝ) := fun _ _ _ _ h => h
  let p : Polynomial ℝ := Lagrange.interpolate S id f
  have hp : ∀ t ∈ S, p.eval t = f t := fun t ht =>
    Lagrange.eval_interpolate_at_node f hnodup ht
  have hcM : cfc f M = Polynomial.aeval M p := by
    have h1 : cfc f M = cfc (fun t : ℝ => p.eval t) M := by
      refine cfc_congr fun t ht => (hp t ?_).symm
      exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ht)
    rw [h1]
    clear h1
    induction p using Polynomial.induction_on with
    | C r =>
      simpa [Polynomial.eval_C, Polynomial.aeval_C] using cfc_const r M hM
    | add q₁ q₂ h₁ h₂ =>
      have hc₁ : ContinuousOn (fun x : ℝ => q₁.eval x) (spectrum ℝ M) :=
        (Matrix.finite_real_spectrum (A := M)).continuousOn _
      have hc₂ : ContinuousOn (fun x : ℝ => q₂.eval x) (spectrum ℝ M) :=
        (Matrix.finite_real_spectrum (A := M)).continuousOn _
      have hadd : (fun x : ℝ => (q₁ + q₂).eval x) = fun x => q₁.eval x + q₂.eval x :=
        funext fun _ => Polynomial.eval_add
      rw [hadd, cfc_add (a := M) (hf := hc₁) (hg := hc₂), map_add, h₁, h₂]
    | monomial n r ih =>
      have hc₁ : ContinuousOn (fun x : ℝ => (Polynomial.C r * Polynomial.X ^ n).eval x)
          (spectrum ℝ M) := (Matrix.finite_real_spectrum (A := M)).continuousOn _
      have hc₂ : ContinuousOn (fun x : ℝ => x) (spectrum ℝ M) := continuousOn_id
      have hmul : (fun x : ℝ => (Polynomial.C r * Polynomial.X ^ (n + 1)).eval x) =
          fun x => (Polynomial.C r * Polynomial.X ^ n).eval x * x :=
        funext fun _ => by simp [pow_succ, mul_assoc]
      rw [hmul, cfc_mul (a := M) (hf := hc₁) (hg := hc₂), ih, cfc_id' ℝ M hM]
      simp [pow_succ, mul_assoc]
  have hcN : cfc f N = Polynomial.aeval N p := by
    have h1 : cfc f N = cfc (fun t : ℝ => p.eval t) N := by
      refine cfc_congr fun t ht => (hp t ?_).symm
      exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr ht)
    rw [h1]
    clear h1
    induction p using Polynomial.induction_on with
    | C r =>
      simpa [Polynomial.eval_C, Polynomial.aeval_C] using cfc_const r N hN
    | add q₁ q₂ h₁ h₂ =>
      have hc₁ : ContinuousOn (fun x : ℝ => q₁.eval x) (spectrum ℝ N) :=
        (Matrix.finite_real_spectrum (A := N)).continuousOn _
      have hc₂ : ContinuousOn (fun x : ℝ => q₂.eval x) (spectrum ℝ N) :=
        (Matrix.finite_real_spectrum (A := N)).continuousOn _
      have hadd : (fun x : ℝ => (q₁ + q₂).eval x) = fun x => q₁.eval x + q₂.eval x :=
        funext fun _ => Polynomial.eval_add
      rw [hadd, cfc_add (a := N) (hf := hc₁) (hg := hc₂), map_add, h₁, h₂]
    | monomial n r ih =>
      have hc₁ : ContinuousOn (fun x : ℝ => (Polynomial.C r * Polynomial.X ^ n).eval x)
          (spectrum ℝ N) := (Matrix.finite_real_spectrum (A := N)).continuousOn _
      have hc₂ : ContinuousOn (fun x : ℝ => x) (spectrum ℝ N) := continuousOn_id
      have hmul : (fun x : ℝ => (Polynomial.C r * Polynomial.X ^ (n + 1)).eval x) =
          fun x => (Polynomial.C r * Polynomial.X ^ n).eval x * x :=
        funext fun _ => by simp [pow_succ, mul_assoc]
      rw [hmul, cfc_mul (a := N) (hf := hc₁) (hg := hc₂), ih, cfc_id' ℝ N hN]
      simp [pow_succ, mul_assoc]
  unfold specProj
  change cfc f M * Q = cfc f N * Q
  rw [hcM, hcN, hpoly p]

/-- A matching of disjoint edges inside `A`. -/
structure IsMatching (A : Finset V) (M : Finset (V × V)) : Prop where
  mem_left : ∀ e ∈ M, e.1 ∈ A
  mem_right : ∀ e ∈ M, e.2 ∈ A
  ne : ∀ e ∈ M, e.1 ≠ e.2
  disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint ({e₁.1, e₁.2} : Finset V) {e₂.1, e₂.2}

/-- Joint spectral projection for a subset `T ⊆ M` of singlet edges in a matching `M`. -/
def matchingFactor (T : Finset (V × V)) (e : V × V) : Op V :=
  if e ∈ T then pairOp e.1 e.2 else 1 - pairOp e.1 e.2

lemma matchingFactor_commute {A : Finset V} {M : Finset (V × V)} (hM : IsMatching A M)
    (T : Finset (V × V)) :
    (M : Set (V × V)).Pairwise fun e₁ e₂ => Commute (matchingFactor T e₁) (matchingFactor T e₂) := by
  intro e₁ he₁ e₂ he₂ hne
  have hc := pairOp_commute_of_disjoint (hM.ne e₁ he₁) (hM.ne e₂ he₂) (hM.disj e₁ he₁ e₂ he₂ hne)
  unfold matchingFactor
  split_ifs
  · exact hc
  · exact Commute.sub_right (Commute.one_right _) hc
  · exact Commute.sub_left (Commute.one_left _) hc
  · exact Commute.sub_left (Commute.one_left _) (Commute.sub_right (Commute.one_right _) hc)

/-- Product of `pairOp` on `T` and `1 - pairOp` on `M \ T`. -/
def matchingProj {A : Finset V} {M : Finset (V × V)} (hM : IsMatching A M)
    (T : Finset (V × V)) : Op V :=
  M.noncommProd (matchingFactor T) (matchingFactor_commute hM T)

lemma matchingFactor_proj {A : Finset V} {M : Finset (V × V)} (hM : IsMatching A M)
    (T : Finset (V × V)) {e : V × V} (he : e ∈ M) :
    IsSelfAdjoint (matchingFactor T e) ∧
    matchingFactor T e * matchingFactor T e = matchingFactor T e := by
  have hp := pairOp_proj (hM.ne e he)
  unfold matchingFactor
  split_ifs
  · exact ⟨hp.1, hp.2.1⟩
  · refine ⟨(IsSelfAdjoint.one _).sub hp.1, ?_⟩
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hp.2.1]
    abel

lemma matchingFactor_commute_other {A : Finset V} {M : Finset (V × V)} (hM : IsMatching A M)
    (T : Finset (V × V)) {e : V × V} (he : e ∈ M) (X : Op V)
    (hX : Commute (pairOp e.1 e.2) X) : Commute (matchingFactor T e) X := by
  unfold matchingFactor
  split_ifs
  · exact hX
  · exact Commute.sub_left (Commute.one_left _) hX

lemma matchingProj_insert {A : Finset V} {M : Finset (V × V)} {e : V × V} (he : e ∉ M)
    (hM' : IsMatching A (insert e M)) (T : Finset (V × V)) :
    matchingProj hM' T =
      matchingFactor T e *
        matchingProj ⟨fun x hx => hM'.mem_left x (Finset.mem_insert_of_mem hx),
          fun x hx => hM'.mem_right x (Finset.mem_insert_of_mem hx),
          fun x hx => hM'.ne x (Finset.mem_insert_of_mem hx),
          fun x hx y hy hxy => hM'.disj x (Finset.mem_insert_of_mem hx) y
            (Finset.mem_insert_of_mem hy) hxy⟩ T := by
  unfold matchingProj
  exact Finset.noncommProd_insert_of_notMem M e (matchingFactor T) _ he

lemma matchingProj_commute_op {A : Finset V} {M : Finset (V × V)} (hM : IsMatching A M)
    (T : Finset (V × V)) (X : Op V)
    (hX : ∀ e ∈ M, Commute (pairOp e.1 e.2) X) : Commute (matchingProj hM T) X := by
  induction M using Finset.induction_on with
  | empty => simp [matchingProj, Commute.one_left]
  | insert e M' he ih =>
    have hMsub : IsMatching A M' :=
      ⟨fun x hx => hM.mem_left x (Finset.mem_insert_of_mem hx),
       fun x hx => hM.mem_right x (Finset.mem_insert_of_mem hx),
       fun x hx => hM.ne x (Finset.mem_insert_of_mem hx),
       fun x hx y hy hxy => hM.disj x (Finset.mem_insert_of_mem hx) y
         (Finset.mem_insert_of_mem hy) hxy⟩
    rw [matchingProj_insert he hM T]
    exact (matchingFactor_commute_other hM T (Finset.mem_insert_self e M') X
      (hX e (Finset.mem_insert_self e M'))).mul_left
      (ih hMsub fun x hx => hX x (Finset.mem_insert_of_mem hx))

lemma matchingProj_proj {A : Finset V} {M : Finset (V × V)} (hM : IsMatching A M)
    (T : Finset (V × V)) :
    IsSelfAdjoint (matchingProj hM T) ∧ matchingProj hM T * matchingProj hM T = matchingProj hM T := by
  induction M using Finset.induction_on with
  | empty => simp [matchingProj, IsSelfAdjoint.one]
  | insert e M' he ih =>
    have hMsub : IsMatching A M' :=
      ⟨fun x hx => hM.mem_left x (Finset.mem_insert_of_mem hx),
       fun x hx => hM.mem_right x (Finset.mem_insert_of_mem hx),
       fun x hx => hM.ne x (Finset.mem_insert_of_mem hx),
       fun x hx y hy hxy => hM.disj x (Finset.mem_insert_of_mem hx) y
         (Finset.mem_insert_of_mem hy) hxy⟩
    rw [matchingProj_insert he hM T]
    obtain ⟨hs1, hi1⟩ := matchingFactor_proj hM T (Finset.mem_insert_self e M')
    obtain ⟨hs2, hi2⟩ := ih hMsub
    have hcomm : Commute (matchingFactor T e) (matchingProj hMsub T) := by
      refine (matchingProj_commute_op hMsub T (matchingFactor T e) fun x hx => ?_).symm
      have hdisj := hM.disj x (Finset.mem_insert_of_mem hx) e (Finset.mem_insert_self e M')
        (fun h => he (h ▸ hx))
      have hc := pairOp_commute_of_disjoint (hMsub.ne x hx)
        (hM.ne e (Finset.mem_insert_self e M')) hdisj
      exact (matchingFactor_commute_other hM T (Finset.mem_insert_self e M')
        (pairOp x.1 x.2) hc.symm).symm
    constructor
    · change star (matchingFactor T e * matchingProj hMsub T) = _
      rw [star_mul, hs1.star_eq, hs2.star_eq, ← hcomm.eq]
    · calc (matchingFactor T e * matchingProj hMsub T) * (matchingFactor T e * matchingProj hMsub T)
          = (matchingFactor T e * matchingFactor T e) * (matchingProj hMsub T * matchingProj hMsub T) := by
            rw [mul_assoc, ← mul_assoc (matchingProj hMsub T), ← hcomm.eq, mul_assoc, ← mul_assoc]
        _ = matchingFactor T e * matchingProj hMsub T := by rw [hi1, hi2]

lemma matchingProj_eq_of_inter {A : Finset V} {M : Finset (V × V)} (hM : IsMatching A M)
    (T₁ T₂ : Finset (V × V)) (h : ∀ e ∈ M, (e ∈ T₁ ↔ e ∈ T₂)) :
    matchingProj hM T₁ = matchingProj hM T₂ := by
  unfold matchingProj
  refine Finset.noncommProd_congr rfl (fun e he => ?_) _
  simp [matchingFactor, h e he]

lemma sum_matchingProj {A : Finset V} {M : Finset (V × V)} (hM : IsMatching A M) :
    ∑ T ∈ M.powerset, matchingProj hM T = 1 := by
  induction M using Finset.induction_on with
  | empty => simp [matchingProj]
  | insert e M' he ih =>
    have hMsub : IsMatching A M' :=
      ⟨fun x hx => hM.mem_left x (Finset.mem_insert_of_mem hx),
       fun x hx => hM.mem_right x (Finset.mem_insert_of_mem hx),
       fun x hx => hM.ne x (Finset.mem_insert_of_mem hx),
       fun x hx y hy hxy => hM.disj x (Finset.mem_insert_of_mem hx) y
         (Finset.mem_insert_of_mem hy) hxy⟩
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ T ∈ M'.powerset, matchingProj hM T =
          (1 - pairOp e.1 e.2) * ∑ T ∈ M'.powerset, matchingProj hMsub T := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        have heT : e ∉ T := fun h => he (Finset.mem_powerset.mp hT h)
        rw [matchingProj_insert he hM T]
        simp [matchingFactor, heT]
      have h2 : ∑ T ∈ M'.powerset.image (insert e), matchingProj hM T =
          pairOp e.1 e.2 * ∑ T ∈ M'.powerset, matchingProj hMsub T := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun T hT => ?_
          rw [matchingProj_insert he hM (insert e T)]
          have heq : matchingProj hMsub (insert e T) = matchingProj hMsub T :=
            matchingProj_eq_of_inter hMsub _ _ fun x hx => by
              simp [show x ≠ e from fun h => he (h ▸ hx)]
          rw [heq]
          simp [matchingFactor]
        · intro T₁ hT₁ T₂ hT₂ heq
          have h1' : e ∉ T₁ := fun h => he (Finset.mem_powerset.mp hT₁ h)
          have h2' : e ∉ T₂ := fun h => he (Finset.mem_powerset.mp hT₂ h)
          have := congrArg (fun S => S.erase e) heq
          simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this
      rw [h1, h2, ih hMsub, mul_one, mul_one]
      abel
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨S, _, rfl⟩
      exact he (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self e S))

lemma sum_card_matchingProj {A : Finset V} {M : Finset (V × V)} (hM : IsMatching A M) :
    ∑ T ∈ M.powerset, ((T.card : ℂ) • matchingProj hM T) = ∑ e ∈ M, pairOp e.1 e.2 := by
  induction M using Finset.induction_on with
  | empty => simp [matchingProj]
  | insert e M' he ih =>
    have hMsub : IsMatching A M' :=
      ⟨fun x hx => hM.mem_left x (Finset.mem_insert_of_mem hx),
       fun x hx => hM.mem_right x (Finset.mem_insert_of_mem hx),
       fun x hx => hM.ne x (Finset.mem_insert_of_mem hx),
       fun x hx y hy hxy => hM.disj x (Finset.mem_insert_of_mem hx) y
         (Finset.mem_insert_of_mem hy) hxy⟩
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_insert he]
    · have h1 : ∑ T ∈ M'.powerset, ((T.card : ℂ) • matchingProj hM T) =
          (1 - pairOp e.1 e.2) * ∑ T ∈ M'.powerset, ((T.card : ℂ) • matchingProj hMsub T) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        have heT : e ∉ T := fun h => he (Finset.mem_powerset.mp hT h)
        rw [matchingProj_insert he hM T, Matrix.mul_smul]
        simp [matchingFactor, heT]
      have h2 : ∑ T ∈ M'.powerset.image (insert e), ((T.card : ℂ) • matchingProj hM T) =
          pairOp e.1 e.2 * (∑ T ∈ M'.powerset, matchingProj hMsub T) +
          pairOp e.1 e.2 * (∑ T ∈ M'.powerset, ((T.card : ℂ) • matchingProj hMsub T)) := by
        rw [Finset.sum_image, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        · refine Finset.sum_congr rfl fun T hT => ?_
          have heT : e ∉ T := fun h => he (Finset.mem_powerset.mp hT h)
          rw [Finset.card_insert_of_notMem heT, Nat.cast_add, Nat.cast_one, add_smul, one_smul,
            matchingProj_insert he hM (insert e T)]
          have heq : matchingProj hMsub (insert e T) = matchingProj hMsub T :=
            matchingProj_eq_of_inter hMsub _ _ fun x hx => by
              simp [show x ≠ e from fun h => he (h ▸ hx)]
          rw [heq, Matrix.mul_smul]
          simp [matchingFactor, add_comm]
        · intro T₁ hT₁ T₂ hT₂ heq
          have h1' : e ∉ T₁ := fun h => he (Finset.mem_powerset.mp hT₁ h)
          have h2' : e ∉ T₂ := fun h => he (Finset.mem_powerset.mp hT₂ h)
          have := congrArg (fun S => S.erase e) heq
          simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this
      rw [h1, h2, sum_matchingProj hMsub, ih hMsub, mul_one, sub_mul, one_mul]
      abel
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨S, _, rfl⟩
      exact he (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self e S))

lemma pairOp_mul_matchingProj {A : Finset V} {M : Finset (V × V)} (hM : IsMatching A M)
    {T : Finset (V × V)} {e : V × V} (heM : e ∈ M) (heT : e ∈ T) :
    pairOp e.1 e.2 * matchingProj hM T = matchingProj hM T := by
  induction M using Finset.induction_on with
  | empty => exact absurd heM (Finset.notMem_empty e)
  | insert a M' ha ih =>
    have hMsub : IsMatching A M' :=
      ⟨fun x hx => hM.mem_left x (Finset.mem_insert_of_mem hx),
       fun x hx => hM.mem_right x (Finset.mem_insert_of_mem hx),
       fun x hx => hM.ne x (Finset.mem_insert_of_mem hx),
       fun x hx y hy hxy => hM.disj x (Finset.mem_insert_of_mem hx) y
         (Finset.mem_insert_of_mem hy) hxy⟩
    rw [matchingProj_insert ha hM T]
    rcases Finset.mem_insert.mp heM with rfl | heM'
    · simp only [matchingFactor, heT, ite_true, ← mul_assoc,
        (pairOp_proj (hM.ne e (Finset.mem_insert_self e M'))).2.1]
    · have hne : e ≠ a := fun h => ha (h ▸ heM')
      have hcomm : Commute (pairOp e.1 e.2) (matchingFactor T a) :=
        (matchingFactor_commute_other hM T (Finset.mem_insert_self a M') (pairOp e.1 e.2)
          (pairOp_commute_of_disjoint (hM.ne a (Finset.mem_insert_self a M'))
            (hMsub.ne e heM')
            (hM.disj a (Finset.mem_insert_self a M') e (Finset.mem_insert_of_mem heM') hne.symm))).symm
      rw [← mul_assoc, hcomm.eq, mul_assoc, ih hMsub heM']

/-- Covered vertices of a subset `T ⊆ M` of matching edges. -/
def covered (T : Finset (V × V)) : Finset V :=
  T.biUnion fun e => ({e.1, e.2} : Finset V)

lemma covered_subset {A : Finset V} {M : Finset (V × V)} (hM : IsMatching A M)
    {T : Finset (V × V)} (hTM : T ⊆ M) : covered T ⊆ A := by
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨e, heT, hxe⟩
  rcases Finset.mem_insert.mp hxe with rfl | hx2
  · exact hM.mem_left e (hTM heT)
  · rw [Finset.mem_singleton.mp hx2]
    exact hM.mem_right e (hTM heT)

lemma card_covered {A : Finset V} {M : Finset (V × V)} (hM : IsMatching A M)
    {T : Finset (V × V)} (hTM : T ⊆ M) : (covered T).card = 2 * T.card := by
  unfold covered
  rw [Finset.card_biUnion]
  · calc ∑ e ∈ T, ({e.1, e.2} : Finset V).card
        = ∑ e ∈ T, 2 := Finset.sum_congr rfl fun e he => Finset.card_pair (hM.ne e (hTM he))
      _ = 2 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro e₁ he₁ e₂ he₂ hne
    exact hM.disj e₁ (hTM he₁) e₂ (hTM he₂) hne

lemma spinA_mul_matchingProj {A : Finset V} {M : Finset (V × V)} (hM : IsMatching A M)
    {T : Finset (V × V)} (hTM : T ⊆ M) (a : Fin 3) :
    spinA A a * matchingProj hM T = spinA (A \ covered T) a * matchingProj hM T := by
  have hsub := covered_subset hM hTM
  have hsplit : A = covered T ∪ (A \ covered T) := (Finset.union_sdiff_of_subset hsub).symm
  have hA : spinA A a = spinA (covered T) a + spinA (A \ covered T) a := by
    unfold spinA; conv_lhs => rw [hsplit]
    exact Finset.sum_union Finset.disjoint_sdiff
  rw [hA, add_mul]
  have hcov : spinA (covered T) a * matchingProj hM T = 0 := by
    have hsum : spinA (covered T) a = ∑ e ∈ T, spinA {e.1, e.2} a := by
      unfold spinA covered
      rw [Finset.sum_biUnion]
      intro e₁ he₁ e₂ he₂ hne
      exact hM.disj e₁ (hTM he₁) e₂ (hTM he₂) hne
    rw [hsum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun e heT => ?_
    rw [← pairOp_mul_matchingProj hM (hTM heT) heT, ← mul_assoc,
      spinA_pair_mul_pairOp (hM.ne e (hTM heT)) a, zero_mul]
  rw [hcov, zero_add]

lemma totSq_mul_matchingProj {A : Finset V} {M : Finset (V × V)} (hM : IsMatching A M)
    {T : Finset (V × V)} (hTM : T ⊆ M) :
    totSq A * matchingProj hM T = totSq (A \ covered T) * matchingProj hM T := by
  have hcommA : Commute (totSq A) (matchingProj hM T) :=
    (matchingProj_commute_op hM T (totSq A) fun e he =>
      (totSq_commute_pairOp (hM.ne e he) (hM.mem_left e he) (hM.mem_right e he)).symm).symm
  have hcomm_spin : ∀ a : Fin 3, Commute (spinA (A \ covered T) a) (matchingProj hM T) := by
    intro a
    refine (matchingProj_commute_op hM T (spinA (A \ covered T) a) fun e he => ?_).symm
    by_cases heT : e ∈ T
    · rw [pairOp_eq (hM.ne e he)]
      refine Commute.sub_left (Commute.smul_left (Commute.one_left _) _) ?_
      refine Commute.sum_left _ _ _ fun b _ => ?_
      unfold spinA
      refine Commute.sum_right _ _ _ fun x hx => ?_
      have hx_not : x ∉ covered T := (Finset.mem_sdiff.mp hx).2
      have h1 : e.1 ≠ x := fun h => hx_not (Finset.mem_biUnion.mpr ⟨e, heT, by simp [h]⟩)
      have h2 : e.2 ≠ x := fun h => hx_not (Finset.mem_biUnion.mpr ⟨e, heT, by simp [h]⟩)
      exact (siteOp_commute h1 _ _).mul_left (siteOp_commute h2 _ _)
    · -- Wait: e ∈ M \ T has {e.1, e.2} ⊆ A \ covered T, so pairOp commutes with spinA (A \ covered T)
      have hu : e.1 ∈ A \ covered T := Finset.mem_sdiff.mpr ⟨hM.mem_left e he, fun hc => by
        rcases Finset.mem_biUnion.mp hc with ⟨e', he'T, hxe'⟩
        have hne : e ≠ e' := fun h => heT (h ▸ he'T)
        exact Finset.disjoint_left.mp (hM.disj e he e' (hTM he'T) hne) (by simp) hxe'⟩
      have hv : e.2 ∈ A \ covered T := Finset.mem_sdiff.mpr ⟨hM.mem_right e he, fun hc => by
        rcases Finset.mem_biUnion.mp hc with ⟨e', he'T, hxe'⟩
        have hne : e ≠ e' := fun h => heT (h ▸ he'T)
        exact Finset.disjoint_left.mp (hM.disj e he e' (hTM he'T) hne) (by simp) hxe'⟩
      have hsplit : A \ covered T = {e.1, e.2} ∪ ((A \ covered T) \ {e.1, e.2}) := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hx; tauto
        · rintro ((rfl | rfl) | ⟨hx, _⟩)
          · exact Finset.mem_sdiff.mp hu
          · exact Finset.mem_sdiff.mp hv
          · exact hx
      have hsp : spinA (A \ covered T) a =
          spinA {e.1, e.2} a + spinA ((A \ covered T) \ {e.1, e.2}) a := by
        unfold spinA; conv_lhs => rw [hsplit]
        exact Finset.sum_union Finset.disjoint_sdiff
      rw [hsp]
      refine Commute.add_right ?_ ?_
      · rw [commute_iff_eq]
        have hr : spinA {e.1, e.2} a * pairOp e.1 e.2 = 0 := spinA_pair_mul_pairOp (hM.ne e he) a
        have hl : pairOp e.1 e.2 * spinA {e.1, e.2} a = 0 := by
          have hst := congrArg star hr
          rw [star_mul, star_zero, (spinA_isSelfAdjoint {e.1, e.2} a).star_eq,
            (pairOp_proj (hM.ne e he)).1.star_eq] at hst
          exact hst
        rw [hl, hr]
      · rw [pairOp_eq (hM.ne e he)]
        refine Commute.sub_left (Commute.smul_left (Commute.one_left _) _) ?_
        refine Commute.sum_left _ _ _ fun b _ => ?_
        unfold spinA
        refine Commute.sum_right _ _ _ fun x hx => ?_
        have h1 : e.1 ≠ x := fun h => (Finset.mem_sdiff.mp hx).2 (by simp [h])
        have h2 : e.2 ≠ x := fun h => (Finset.mem_sdiff.mp hx).2 (by simp [h])
        exact (siteOp_commute h1 _ _).mul_left (siteOp_commute h2 _ _)
  unfold totSq
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc spinA A a * spinA A a * matchingProj hM T
      = spinA A a * (spinA (A \ covered T) a * matchingProj hM T) := by
          rw [mul_assoc, spinA_mul_matchingProj hM hTM a]
    _ = spinA A a * (matchingProj hM T * spinA (A \ covered T) a) := by
          rw [(hcomm_spin a).eq]
    _ = (spinA (A \ covered T) a * matchingProj hM T) * spinA (A \ covered T) a := by
          rw [← mul_assoc, spinA_mul_matchingProj hM hTM a]
    _ = spinA (A \ covered T) a * spinA (A \ covered T) a * matchingProj hM T := by
          rw [mul_assoc, ← (hcomm_spin a).eq, ← mul_assoc]

/-- If `T ⊆ M` has strictly more than `ν` singlet pairs, then `matchingProj hM T` is annihilated
by the total-spin `(|A| - 2ν)/2` projection `spinProj A (A.card - 2 * ν)`. -/
lemma spinProj_mul_matchingProj_eq_zero {A : Finset V} {M : Finset (V × V)} (hM : IsMatching A M)
    {T : Finset (V × V)} (hTM : T ⊆ M) {ν : ℕ} (hν : 2 * ν ≤ A.card) (hgt : ν < T.card) :
    spinProj A (A.card - 2 * ν) * matchingProj hM T = 0 := by
  have hcommA : Commute (totSq A) (matchingProj hM T) :=
    (matchingProj_commute_op hM T (totSq A) fun e he =>
      (totSq_commute_pairOp (hM.ne e he) (hM.mem_left e he) (hM.mem_right e he)).symm).symm
  have hcommW : Commute (totSq (A \ covered T)) (matchingProj hM T) := by
    refine (matchingProj_commute_op hM T (totSq (A \ covered T)) fun e he => ?_).symm
    by_cases heT : e ∈ T
    · unfold totSq
      refine Commute.sum_right _ _ _ fun a _ => ?_
      have hs : Commute (pairOp e.1 e.2) (spinA (A \ covered T) a) := by
        rw [pairOp_eq (hM.ne e he)]
        refine Commute.sub_left (Commute.smul_left (Commute.one_left _) _) ?_
        refine Commute.sum_left _ _ _ fun b _ => ?_
        unfold spinA
        refine Commute.sum_right _ _ _ fun x hx => ?_
        have hx_not : x ∉ covered T := (Finset.mem_sdiff.mp hx).2
        have h1 : e.1 ≠ x := fun h => hx_not (Finset.mem_biUnion.mpr ⟨e, heT, by simp [h]⟩)
        have h2 : e.2 ≠ x := fun h => hx_not (Finset.mem_biUnion.mpr ⟨e, heT, by simp [h]⟩)
        exact (siteOp_commute h1 _ _).mul_left (siteOp_commute h2 _ _)
      exact hs.mul_right hs
    · have hu : e.1 ∈ A \ covered T := Finset.mem_sdiff.mpr ⟨hM.mem_left e he, fun hc => by
        rcases Finset.mem_biUnion.mp hc with ⟨e', he'T, hxe'⟩
        exact Finset.disjoint_left.mp (hM.disj e he e' (hTM he'T) (fun h => heT (h ▸ he'T)))
          (by simp) hxe'⟩
      have hv : e.2 ∈ A \ covered T := Finset.mem_sdiff.mpr ⟨hM.mem_right e he, fun hc => by
        rcases Finset.mem_biUnion.mp hc with ⟨e', he'T, hxe'⟩
        exact Finset.disjoint_left.mp (hM.disj e he e' (hTM he'T) (fun h => heT (h ▸ he'T)))
          (by simp) hxe'⟩
      exact (totSq_commute_pairOp (hM.ne e he) hu hv).symm
  have hsp : spinProj A (A.card - 2 * ν) * matchingProj hM T =
      spinProj (A \ covered T) (A.card - 2 * ν) * matchingProj hM T :=
    specProj_mul_eq_of_eq_on_proj (totSq_isSelfAdjoint A) (totSq_isSelfAdjoint (A \ covered T))
      hcommA hcommW (totSq_mul_matchingProj hM hTM) _
  rw [hsp]
  have hcard : (A \ covered T).card < A.card - 2 * ν := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (covered_subset hM hTM), card_covered hM hTM]
    have hcov_le : 2 * T.card ≤ A.card := by
      rw [← card_covered hM hTM]
      exact Finset.card_le_card (covered_subset hM hTM)
    omega
  have hzero : spinProj (A \ covered T) (A.card - 2 * ν) = 0 := by
    by_contra hne
    have hle := ((spinProj_facts (A \ covered T)).2.2.1 _ hne).1
    omega
  rw [hzero, zero_mul]

/-- **Lemma 2.2(a) for a single matching**: on total spin `(|A| - 2ν)/2`, the sum of `pairE` over
any matching `M` inside `A` is at most `ν * sqn Ψ`. -/
theorem lemma_2_2_a_matching {A : Finset V} {M : Finset (V × V)} (hM : IsMatching A M)
    {ν : ℕ} (hν : 2 * ν ≤ A.card) {Ψ : Cfg V → ℂ}
    (hΨ : spinProj A (A.card - 2 * ν) *ᵥ Ψ = Ψ) :
    ∑ e ∈ M, pairE e.1 e.2 Ψ ≤ (ν : ℝ) * sqn Ψ := by
  have hsum_eq : ∑ e ∈ M, pairE e.1 e.2 Ψ =
      ∑ T ∈ M.powerset, (T.card : ℝ) * quad (matchingProj hM T) Ψ := by
    calc ∑ e ∈ M, pairE e.1 e.2 Ψ
        = ∑ e ∈ M, quad (pairOp e.1 e.2) Ψ :=
          Finset.sum_congr rfl fun e he => ((pairOp_proj (hM.ne e he)).2.2 Ψ).symm
      _ = quad (∑ e ∈ M, pairOp e.1 e.2) Ψ := (quad_sum M _ Ψ).symm
      _ = quad (∑ T ∈ M.powerset, ((T.card : ℂ) • matchingProj hM T)) Ψ := by
          rw [sum_card_matchingProj hM]
      _ = ∑ T ∈ M.powerset, quad (((T.card : ℝ) : ℂ) • matchingProj hM T) Ψ := by
          simpa using quad_sum M.powerset (fun T => ((T.card : ℂ) • matchingProj hM T)) Ψ
      _ = ∑ T ∈ M.powerset, (T.card : ℝ) * quad (matchingProj hM T) Ψ :=
          Finset.sum_congr rfl fun T _ => quad_smul_real (T.card : ℝ) _ Ψ
  have hterm : ∀ T ∈ M.powerset,
      (T.card : ℝ) * quad (matchingProj hM T) Ψ ≤ (ν : ℝ) * quad (matchingProj hM T) Ψ := by
    intro T hT
    obtain ⟨hsQ, hiQ⟩ := matchingProj_proj hM T
    have hnn := quad_proj_nonneg hsQ hiQ Ψ
    by_cases hle : T.card ≤ ν
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hnn
    · have hgt : ν < T.card := by omega
      have h0 : quad (matchingProj hM T) Ψ = 0 := by
        have hcomm : Commute (spinProj A (A.card - 2 * ν)) (matchingProj hM T) :=
          spinProj_commute A (A.card - 2 * ν) (matchingProj hM T)
            (matchingProj_commute_op hM T (totSq A) fun e he =>
              (totSq_commute_pairOp (hM.ne e he) (hM.mem_left e he) (hM.mem_right e he)).symm).symm
        have hmul0 : matchingProj hM T *ᵥ Ψ = 0 := by
          rw [← hΨ, Matrix.mulVec_mulVec, ← hcomm.eq,
            spinProj_mul_matchingProj_eq_zero hM (Finset.mem_powerset.mp hT) hν hgt,
            Matrix.zero_mulVec]
        unfold quad
        rw [hmul0, dotProduct_zero, Complex.zero_re]
      rw [h0, mul_zero, mul_zero]
  calc ∑ e ∈ M, pairE e.1 e.2 Ψ
      = ∑ T ∈ M.powerset, (T.card : ℝ) * quad (matchingProj hM T) Ψ := hsum_eq
    _ ≤ ∑ T ∈ M.powerset, (ν : ℝ) * quad (matchingProj hM T) Ψ := Finset.sum_le_sum hterm
    _ = (ν : ℝ) * ∑ T ∈ M.powerset, quad (matchingProj hM T) Ψ := (Finset.mul_sum _ _ _).symm
    _ = (ν : ℝ) * quad (∑ T ∈ M.powerset, matchingProj hM T) Ψ := by rw [quad_sum]
    _ = (ν : ℝ) * quad 1 Ψ := by rw [sum_matchingProj hM]
    _ = (ν : ℝ) * sqn Ψ := by rw [quad_one]

/-- **Lemma 2.2(b)**: for a cell `D` with occupied spin subset `A ⊆ D` and `τ₀ > 0`, the projection
onto total spins `|A|/2 - ν` with `ν > τ₀ |D|` is bounded by
`2 τ₀⁻² |D|⁻² * ((1 / 2) ∑_{p ∈ A} ∑_{q ∈ A \ {p}} P_{pq})`. -/
theorem lemma_2_2_b (D A : Finset V) (hAD : A ⊆ D) {τ₀ : ℝ} (hτ : 0 < τ₀) (Ψ : Cfg V → ℂ) :
    let P_hi : Op V :=
      ∑ ν ∈ (Finset.range (A.card / 2 + 1)).filter (fun (ν : ℕ) => τ₀ * (D.card : ℝ) < (ν : ℝ)),
        spinProj A (A.card - 2 * ν)
    quad P_hi Ψ ≤
      2 * τ₀⁻¹ ^ 2 * (D.card : ℝ)⁻¹ ^ 2 *
        ((1 / 2 : ℝ) * ∑ p ∈ A, ∑ q ∈ A.erase p, pairE p q Ψ) := by
  intro P_hi
  have hfacts := spinProj_facts A
  have hpair_eq : (1 / 2 : ℝ) * ∑ p ∈ A, ∑ q ∈ A.erase p, pairE p q Ψ =
      ∑ ν ∈ Finset.range (A.card / 2 + 1),
        ((ν : ℝ) * ((A.card : ℝ) - (ν : ℝ) + 1) / 2) *
          quad (spinProj A (A.card - 2 * ν)) Ψ := by
    have hcas := sum_pairOp A
    have htot : ∑ p ∈ A, ∑ q ∈ A.erase p, pairE p q Ψ =
        quad (∑ p ∈ A, ∑ q ∈ A.erase p, pairOp p q) Ψ := by
      rw [quad_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [quad_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      exact ((pairOp_proj (Finset.ne_of_mem_erase hq).symm).2.2 Ψ).symm
    have hmul_one : (∑ p ∈ A, ∑ q ∈ A.erase p, pairOp p q) =
        ∑ ν ∈ Finset.range (A.card / 2 + 1),
          ((((ν : ℝ) * ((A.card : ℝ) - (ν : ℝ) + 1) : ℝ) : ℂ) •
            spinProj A (A.card - 2 * ν)) := by
      have h1 : (∑ p ∈ A, ∑ q ∈ A.erase p, pairOp p q) =
          (∑ p ∈ A, ∑ q ∈ A.erase p, pairOp p q) *
            ∑ ν ∈ Finset.range (A.card / 2 + 1), spinProj A (A.card - 2 * ν) := by
        rw [hfacts.2.2.2, mul_one]
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν hν => ?_
      have h2ν : 2 * ν ≤ A.card := by have := Finset.mem_range.mp hν; omega
      rw [hcas, sub_mul, Matrix.smul_mul, one_mul, (hfacts.1 (A.card - 2 * ν)).2.2, ← sub_smul]
      congr 1
      have hsub : ((A.card - 2 * ν : ℕ) : ℝ) = (A.card : ℝ) - 2 * (ν : ℝ) := by
        rw [Nat.cast_sub h2ν]; push_cast; ring
      rw [hsub]
      push_cast
      ring
    rw [htot, hmul_one, quad_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [quad_smul_real]
    ring
  rw [hpair_eq]
  unfold P_hi
  rw [quad_sum, Finset.mul_sum]
  calc ∑ ν ∈ (Finset.range (A.card / 2 + 1)).filter (fun (ν : ℕ) => τ₀ * (D.card : ℝ) < (ν : ℝ)),
        quad (spinProj A (A.card - 2 * ν)) Ψ
      ≤ ∑ ν ∈ (Finset.range (A.card / 2 + 1)).filter (fun (ν : ℕ) => τ₀ * (D.card : ℝ) < (ν : ℝ)),
          2 * τ₀⁻¹ ^ 2 * (D.card : ℝ)⁻¹ ^ 2 *
            (((ν : ℝ) * ((A.card : ℝ) - (ν : ℝ) + 1) / 2) *
              quad (spinProj A (A.card - 2 * ν)) Ψ) := by
        refine Finset.sum_le_sum fun ν hν => ?_
        obtain ⟨hνr, hνgt⟩ := Finset.mem_filter.mp hν
        have h2ν : 2 * ν ≤ A.card := by have := Finset.mem_range.mp hνr; omega
        have h2νR : 2 * (ν : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast h2ν
        have hnn := quad_proj_nonneg (hfacts.1 (A.card - 2 * ν)).1 (hfacts.1 (A.card - 2 * ν)).2.1 Ψ
        have hDpos : 0 < (D.card : ℝ) := by
          have hApos : 0 < A.card := by
            have hνpos : 0 < (ν : ℝ) := lt_of_le_of_lt (mul_nonneg hτ.le (Nat.cast_nonneg _)) hνgt
            have : 0 < ν := by exact_mod_cast hνpos
            omega
          exact_mod_cast lt_of_lt_of_le hApos (Finset.card_le_card hAD)
        have hτD_pos : 0 < τ₀ * (D.card : ℝ) := mul_pos hτ hDpos
        have hcoef : 1 ≤ 2 * τ₀⁻¹ ^ 2 * (D.card : ℝ)⁻¹ ^ 2 *
            ((ν : ℝ) * ((A.card : ℝ) - (ν : ℝ) + 1) / 2) := by
          have hlow : τ₀ ^ 2 * (D.card : ℝ) ^ 2 ≤ (ν : ℝ) * ((A.card : ℝ) - (ν : ℝ) + 1) := by
            have h1 : (ν : ℝ) ≤ (A.card : ℝ) - (ν : ℝ) + 1 := by linarith
            have h2 : (τ₀ * (D.card : ℝ)) ^ 2 ≤ (ν : ℝ) ^ 2 := by nlinarith
            nlinarith
          have hinv : τ₀⁻¹ ^ 2 * (D.card : ℝ)⁻¹ ^ 2 = (τ₀ ^ 2 * (D.card : ℝ) ^ 2)⁻¹ := by
            rw [mul_inv, inv_pow, inv_pow]
          have hmul : 1 ≤ τ₀⁻¹ ^ 2 * (D.card : ℝ)⁻¹ ^ 2 * ((ν : ℝ) * ((A.card : ℝ) - (ν : ℝ) + 1)) := by
            have h1 := mul_le_mul_of_nonneg_left hlow
              (show 0 ≤ (τ₀ ^ 2 * (D.card : ℝ) ^ 2)⁻¹ by positivity)
            rw [inv_mul_cancel₀ (by positivity), ← hinv] at h1
            exact h1
          linarith
        calc quad (spinProj A (A.card - 2 * ν)) Ψ
            = 1 * quad (spinProj A (A.card - 2 * ν)) Ψ := (one_mul _).symm
          _ ≤ (2 * τ₀⁻¹ ^ 2 * (D.card : ℝ)⁻¹ ^ 2 *
                ((ν : ℝ) * ((A.card : ℝ) - (ν : ℝ) + 1) / 2)) *
                quad (spinProj A (A.card - 2 * ν)) Ψ :=
              mul_le_mul_of_nonneg_right hcoef hnn
          _ = _ := by ring
    _ ≤ ∑ ν ∈ Finset.range (A.card / 2 + 1),
          2 * τ₀⁻¹ ^ 2 * (D.card : ℝ)⁻¹ ^ 2 *
            (((ν : ℝ) * ((A.card : ℝ) - (ν : ℝ) + 1) / 2) *
              quad (spinProj A (A.card - 2 * ν)) Ψ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ν hν _ => ?_
        have h2ν : 2 * ν ≤ A.card := by have := Finset.mem_range.mp hν; omega
        have h2νR : 2 * (ν : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast h2ν
        have hnn := quad_proj_nonneg (hfacts.1 (A.card - 2 * ν)).1 (hfacts.1 (A.card - 2 * ν)).2.1 Ψ
        have hfac : 0 ≤ (ν : ℝ) * ((A.card : ℝ) - (ν : ℝ) + 1) / 2 := by nlinarith
        exact mul_nonneg (by positivity) (mul_nonneg hfac hnn)

end GeneralCell

section Torus2D

/-- Directed nearest-neighbor bonds inside `A ⊆ Site 2 L`, one representative `(x, x + e_a)` per
undirected bond. -/
def torusCellBonds (L : ℕ) [NeZero L] (A : Finset (Site 2 L)) : Finset (Site 2 L × Site 2 L) :=
  (Finset.univ : Finset (Fin 2)).biUnion fun a =>
    (A.filter fun x => x + Pi.single a (1 : ZMod L) ∈ A).image fun x =>
      (x, x + Pi.single a (1 : ZMod L))

/-- One of the 4 matchings on an even 2D torus `(ℤ/Lℤ)²`: direction `a ∈ Fin 2`, parity `p ∈ Fin 2`. -/
def torusCellMatching (L : ℕ) [NeZero L] (A : Finset (Site 2 L)) (a p : Fin 2) :
    Finset (Site 2 L × Site 2 L) :=
  (A.filter fun x => x + Pi.single a (1 : ZMod L) ∈ A ∧ (x a).val % 2 = p.val).image fun x =>
    (x, x + Pi.single a (1 : ZMod L))

private lemma zmod_add_one_val_mod_two {L : ℕ} [NeZero L] (hL : IsEvenTorusSize L) (z : ZMod L) :
    (z + 1).val % 2 ≠ z.val % 2 := by
  have h2L : 2 ∣ L := even_iff_two_dvd.mp hL.2
  have hLpos : 0 < L := by have := hL.1; omega
  have hlt : z.val < L := ZMod.val_lt z
  have : Fact (1 < L) := ⟨by have := hL.1; omega⟩
  have hval : (z + 1).val = (z.val + 1) % L := by
    rw [ZMod.val_add, ZMod.val_one L]
  rw [hval]
  by_cases hlast : z.val + 1 = L
  · rw [hlast, Nat.mod_self]
    obtain ⟨k, hk⟩ := h2L
    omega
  · have hlt' : z.val + 1 < L := by omega
    rw [Nat.mod_eq_of_lt hlt']
    omega

lemma torusCellMatching_isMatching {L : ℕ} [NeZero L] (hL : IsEvenTorusSize L)
    (A : Finset (Site 2 L)) (a p : Fin 2) :
    IsMatching A (torusCellMatching L A a p) := by
  have hne1 : ∀ x : Site 2 L, x ≠ x + Pi.single a (1 : ZMod L) := by
    intro x heq
    have hcoord := congrFun heq a
    simp only [Pi.add_apply, Pi.single_eq_same] at hcoord
    exact zmod_add_one_val_mod_two hL (x a) (congrArg (fun z : ZMod L => z.val % 2) hcoord.symm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.mp hx).1
  · intro e he
    rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.mp hx).2.1
  · intro e he
    rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
    exact hne1 x
  · intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_image.mp he₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨x₂, hx₂, rfl⟩
    have hx₁p : (x₁ a).val % 2 = p.val := (Finset.mem_filter.mp hx₁).2.2
    have hx₂p : (x₂ a).val % 2 = p.val := (Finset.mem_filter.mp hx₂).2.2
    have hxne : x₁ ≠ x₂ := fun h => hne (by subst h; rfl)
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
    · exact hxne h
    · have hcoord := congrFun h a
      simp only [Pi.add_apply, Pi.single_eq_same] at hcoord
      have hm := congrArg (fun w : ZMod L => w.val % 2) hcoord
      rw [hx₁p, ← hx₂p] at hm
      exact zmod_add_one_val_mod_two hL (x₂ a) hm.symm
    · have hcoord := congrFun h a
      simp only [Pi.add_apply, Pi.single_eq_same] at hcoord
      have hm := congrArg (fun w : ZMod L => w.val % 2) hcoord
      rw [hx₂p, ← hx₁p] at hm
      exact zmod_add_one_val_mod_two hL (x₁ a) hm
    · exact hxne (add_right_cancel h)

/-- **Lemma 2.2(a) on the 2D square torus `(ℤ/Lℤ)²` (`L ≥ 4` even)**:
on the total spin `|A|/2 - ν` sector (`2ν ≤ |A|`), the sum of nearest-neighbor singlet
projections over all bonds inside `A` is at most `4 ν ‖Ψ‖²`. -/
theorem lemma_2_2_a_torus {L : ℕ} [NeZero L] (hL : IsEvenTorusSize L)
    (A : Finset (Site 2 L)) {ν : ℕ} (hν : 2 * ν ≤ A.card) {Ψ : Cfg (Site 2 L) → ℂ}
    (hΨ : spinProj A (A.card - 2 * ν) *ᵥ Ψ = Ψ) :
    ∑ e ∈ torusCellBonds L A, pairE e.1 e.2 Ψ ≤ 4 * (ν : ℝ) * sqn Ψ := by
  have hsub : torusCellBonds L A ⊆
      (Finset.univ : Finset (Fin 2 × Fin 2)).biUnion fun ap =>
        torusCellMatching L A ap.1 ap.2 := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨a, _, he'⟩
    rcases Finset.mem_image.mp he' with ⟨x, hx, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨(a, ⟨(x a).val % 2, Nat.mod_lt _ (by decide)⟩),
      Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2, rfl⟩, rfl⟩
  have hpairE_nn : ∀ e : Site 2 L × Site 2 L, 0 ≤ pairE e.1 e.2 Ψ := fun e =>
    Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)
  calc ∑ e ∈ torusCellBonds L A, pairE e.1 e.2 Ψ
      ≤ ∑ e ∈ (Finset.univ : Finset (Fin 2 × Fin 2)).biUnion
          (fun ap => torusCellMatching L A ap.1 ap.2), pairE e.1 e.2 Ψ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hpairE_nn e
    _ ≤ ∑ ap : Fin 2 × Fin 2, ∑ e ∈ torusCellMatching L A ap.1 ap.2, pairE e.1 e.2 Ψ := by
        have hbi : ∀ (S : Finset (Fin 2 × Fin 2)),
            ∑ e ∈ S.biUnion (fun ap => torusCellMatching L A ap.1 ap.2), pairE e.1 e.2 Ψ ≤
              ∑ ap ∈ S, ∑ e ∈ torusCellMatching L A ap.1 ap.2, pairE e.1 e.2 Ψ := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            have hun : ∑ e ∈ torusCellMatching L A a.1 a.2 ∪ s.biUnion (fun ap => torusCellMatching L A ap.1 ap.2),
                  pairE e.1 e.2 Ψ ≤
                (∑ e ∈ torusCellMatching L A a.1 a.2, pairE e.1 e.2 Ψ) +
                  ∑ e ∈ s.biUnion (fun ap => torusCellMatching L A ap.1 ap.2), pairE e.1 e.2 Ψ := by
              have h1 := Finset.sum_union_inter
                (s₁ := torusCellMatching L A a.1 a.2)
                (s₂ := s.biUnion (fun ap => torusCellMatching L A ap.1 ap.2))
                (f := fun e => pairE e.1 e.2 Ψ)
              have h2 : 0 ≤ ∑ e ∈ torusCellMatching L A a.1 a.2 ∩
                  s.biUnion (fun ap => torusCellMatching L A ap.1 ap.2), pairE e.1 e.2 Ψ :=
                Finset.sum_nonneg fun e _ => hpairE_nn e
              linarith
            exact hun.trans (add_le_add le_rfl ih)
        exact hbi Finset.univ
    _ ≤ ∑ _ap : Fin 2 × Fin 2, (ν : ℝ) * sqn Ψ :=
        Finset.sum_le_sum fun ap _ =>
          lemma_2_2_a_matching (torusCellMatching_isMatching hL A ap.1 ap.2) hν hΨ
    _ = 4 * (ν : ℝ) * sqn Ψ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        norm_num
        ring

end Torus2D

end SquareTJ.NoRead

