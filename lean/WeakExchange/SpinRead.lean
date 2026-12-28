-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Local
public import WeakExchange.SpinReadCalc
public import WeakExchange.SpinReadCell
public import WeakExchange.SpinReadLabels
import Mathlib

/-!
# Spectral readings of the finite-cell exchange energy (Lemma 8.2)

This module proves Lemma 8.2 on spectral readings of the finite-cell exchange operators
`A_D = |D|⁻¹ ∑_{⟨u, v⟩ ⊂ D} P_{uv}` via the smooth partition-angle spectral functions
`readTheta τ₀ 3 s` in both dimensions `d : Dim` (`d = 2` and `d = 3`), together with the
`d = 2` omitted-readings case (`P₀ = ∅`), spectral localization on low/high exchange cells,
and joint norm/perturbation estimates with the Section 8.3 partial-region coherent spin labels:

1. **Exact norm and hole-observable identities** (`lemma_8_2_spin_norm_eq`,
   `lemma_8_2_wave_hole_weight_eq`, `lemma_8_2_wave_nsq_eq`, `lemma_8_2_wave_occupation_eq`):
   `∑_s ‖f_s(X)‖² = ‖f⁰(X)‖²`, preserving hole support, sector, occupation, and commuting with
   vacancy-position labels `labelState`.
2. **Quadratic perturbation bound on bonds** (`lemma_8_2_spin_bond_le`,
   `lemma_8_2_spin_bond_d3_le`, `lemma_8_2_ordCost_le`, `lemma_8_2_kinetic_le`):
   `∑_s ‖f_s(X̂; y) - U_{yx} f_s(X̂; x)‖² ≤ (1 + δ) ‖f⁰(X̂; y) - U_{yx} f⁰(X̂; x)‖² + C_{d,δ,τ₀} l⁻²ᵈ ‖f⁰(X̂; x)‖²`
   (giving `l⁻⁶` for `d = 3`), proved uniformly in the number of read cells `|P₀|` and torus
   side `L`, both for fixed-hole spin states and for `ordCost` / `kinetic` on `H`-valued waves.
3. **Omitted-readings modification** (`P₀ = ∅`, `lemma_8_2_omitted_readings_kinetic_eq`):
   zero perturbation error.
4. **Spectral localization** (`readSpinState_cellExSpin_le_two_tau`,
   `readSpinState_tau_le_cellExSpin`, `readWave_singlets_le_two_tau`,
   `readWave_tau_le_singlets`): exact `≤ 2 τ₀` and `≥ τ₀` singlet bounds on low/high cells.
5. **Joint exchange readings and coherent spin labels** (`lemma_8_2_joint_labeled_norm_eq`,
   `lemma_8_2_labeled_bond_proj_le`): `∑_s ∫ ‖f_{s,ω}(X)‖² dω = ‖f⁰(X)‖²` and the labeled bond
   perturbation estimate.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Reading

open MeasureTheory Classical
open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate Function

/-! ## Part 1: General CFC partition-of-unity, telescoping, and indexing helpers -/

private lemma cfc_finset_sum {N : Type*} [Fintype N] [DecidableEq N] {ι : Type*}
    (S : Finset ι) (f : ι → ℝ → ℝ) (A : Matrix N N ℂ) :
    cfc (fun t : ℝ => ∑ i ∈ S, f i t) A = ∑ i ∈ S, cfc (f i) A := by
  induction S using Finset.induction_on with
  | empty =>
    simp
  | insert i S hi ih =>
    have h1 : (fun t : ℝ => ∑ j ∈ insert i S, f j t) =
        (fun t : ℝ => f i t + ∑ j ∈ S, f j t) := by
      funext t; exact Finset.sum_insert hi
    rw [h1, cfc_add (a := A)
        (hf := (Matrix.finite_real_spectrum (A := A)).continuousOn _)
        (hg := (Matrix.finite_real_spectrum (A := A)).continuousOn _),
      ih, Finset.sum_insert hi]

private lemma realCfc_mul {N : Type*} [Fintype N] [DecidableEq N]
    (f g : ℝ → ℝ) {M : Matrix N N ℝ} (hM : M.IsSymm) :
    realCfc (fun t : ℝ => f t * g t) M = realCfc f M * realCfc g M := by
  have h1 : (realCfc (fun t : ℝ => f t * g t) M).map Complex.ofReal =
      (realCfc f M * realCfc g M).map Complex.ofReal := by
    rw [realCfc_map_ofReal _ hM, map_ofReal_mul, realCfc_map_ofReal _ hM,
      realCfc_map_ofReal _ hM]
    exact cfc_mul (a := M.map Complex.ofReal)
      (hf := (Matrix.finite_real_spectrum (A := M.map Complex.ofReal)).continuousOn _)
      (hg := (Matrix.finite_real_spectrum (A := M.map Complex.ofReal)).continuousOn _)
  ext i j
  exact Complex.ofReal_injective (by simpa using congrFun (congrFun h1 i) j)

private lemma realCfc_finset_sum {N : Type*} [Fintype N] [DecidableEq N] {ι : Type*}
    (S : Finset ι) (f : ι → ℝ → ℝ) {M : Matrix N N ℝ} (hM : M.IsSymm) :
    realCfc (fun t : ℝ => ∑ i ∈ S, f i t) M = ∑ i ∈ S, realCfc (f i) M := by
  have hmap_sum : (∑ i ∈ S, realCfc (f i) M).map Complex.ofReal =
      ∑ i ∈ S, (realCfc (f i) M).map Complex.ofReal := by
    ext r c; simp [Matrix.sum_apply]
  have h1 : (realCfc (fun t : ℝ => ∑ i ∈ S, f i t) M).map Complex.ofReal =
      (∑ i ∈ S, realCfc (f i) M).map Complex.ofReal := by
    rw [realCfc_map_ofReal _ hM, hmap_sum, cfc_finset_sum]
    exact Finset.sum_congr rfl fun i _ => (realCfc_map_ofReal (f i) hM).symm
  ext i j
  exact Complex.ofReal_injective (by simpa using congrFun (congrFun h1 i) j)

private lemma realCfc_const_one {N : Type*} [Fintype N] [DecidableEq N]
    {M : Matrix N N ℝ} (hM : M.IsSymm) :
    realCfc (fun _ : ℝ => (1 : ℝ)) M = 1 := by
  have h1 : (realCfc (fun _ : ℝ => (1 : ℝ)) M).map Complex.ofReal =
      (1 : Matrix N N ℝ).map Complex.ofReal := by
    rw [realCfc_map_ofReal _ hM, cfc_const_one ℝ _ (isSelfAdjoint_map_ofReal hM)]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  ext i j
  exact Complex.ofReal_injective (by simpa using congrFun (congrFun h1 i) j)

private lemma sum_cfc_readTheta_sq_eq_one {N : Type*} [Fintype N] [DecidableEq N]
    {τ₀ B : ℝ} (hτ : 0 < τ₀) {A : Matrix N N ℂ} (hA : IsSelfAdjoint A)
    (hspec : spectrum ℝ A ⊆ Set.Icc 0 B) :
    ∑ a : Fin (numWindows τ₀ B), cfc (readTheta τ₀ B a) A * cfc (readTheta τ₀ B a) A = 1 := by
  have hsq : ∀ a : Fin (numWindows τ₀ B),
      cfc (readTheta τ₀ B a) A * cfc (readTheta τ₀ B a) A =
        cfc (fun t : ℝ => (readTheta τ₀ B a t) ^ 2) A := fun a => by
    have hm := cfc_mul (f := readTheta τ₀ B a) (g := readTheta τ₀ B a) (a := A)
      (hf := (Matrix.finite_real_spectrum (A := A)).continuousOn _)
      (hg := (Matrix.finite_real_spectrum (A := A)).continuousOn _)
    simpa only [sq] using hm.symm
  simp_rw [hsq, ← cfc_finset_sum]
  refine (cfc_congr (g := fun _ : ℝ => (1 : ℝ)) fun t ht => ?_).trans (cfc_const_one ℝ A hA)
  exact sum_readTheta_sq_eq_one hτ (hspec ht)

private lemma sum_nsq_cfc_readTheta {N : Type*} [Fintype N] [DecidableEq N]
    {τ₀ B : ℝ} (hτ : 0 < τ₀) {A : Matrix N N ℂ} (hA : IsSelfAdjoint A)
    (hspec : spectrum ℝ A ⊆ Set.Icc 0 B) (v : N → ℂ) :
    ∑ a : Fin (numWindows τ₀ B), nsq (cfc (readTheta τ₀ B a) A *ᵥ v) = nsq v := by
  have hsds : ∀ u : N → ℂ, (star u ⬝ᵥ u).re = nsq u := fun u => by
    unfold nsq
    change (∑ i : N, star (u i) * u i).re = _
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul' (u i), ← Complex.ofReal_pow, Complex.ofReal_re]
  have hterm : ∀ a : Fin (numWindows τ₀ B),
      nsq (cfc (readTheta τ₀ B a) A *ᵥ v) =
        (star v ⬝ᵥ ((cfc (readTheta τ₀ B a) A * cfc (readTheta τ₀ B a) A) *ᵥ v)).re := by
    intro a
    let K := cfc (readTheta τ₀ B a) A
    have hK : IsSelfAdjoint K := cfc_predicate _ A
    rw [← hsds (K *ᵥ v)]
    have hst : star (K *ᵥ v) = star v ᵥ* K := by
      rw [Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, hK.star_eq]
    rw [hst, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  simp_rw [hterm, ← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec,
    sum_cfc_readTheta_sq_eq_one hτ hA hspec, Matrix.one_mulVec, hsds]

private lemma opNorm_cfc_readTheta_le_one {N : Type*} [Fintype N] [DecidableEq N]
    {τ₀ B : ℝ} (hτ : 0 < τ₀) {A : Matrix N N ℂ} (hA : IsSelfAdjoint A)
    (hspec : spectrum ℝ A ⊆ Set.Icc 0 B) (a : Fin (numWindows τ₀ B)) :
    ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (cfc (readTheta τ₀ B a) A)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [one_mul]
  have h1 : ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (cfc (readTheta τ₀ B a) A) w‖ ^ 2 =
      nsq (cfc (readTheta τ₀ B a) A *ᵥ w.ofLp) :=
    (nsq_eq_euclidean_norm_sq _).symm
  have h2 : ‖w‖ ^ 2 = nsq w.ofLp := (nsq_eq_euclidean_norm_sq _).symm
  have hle : nsq (cfc (readTheta τ₀ B a) A *ᵥ w.ofLp) ≤ nsq w.ofLp := by
    rw [← sum_nsq_cfc_readTheta hτ hA hspec w.ofLp]
    exact Finset.single_le_sum
      (f := fun b : Fin (numWindows τ₀ B) => nsq (cfc (readTheta τ₀ B b) A *ᵥ w.ofLp))
      (fun b _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ a)
  rw [← h1, ← h2] at hle
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (cfc (readTheta τ₀ B a) A) w),
    norm_nonneg w]

private lemma sum_realCfc_readTheta_sq_eq_one {N : Type*} [Fintype N] [DecidableEq N]
    {τ₀ B : ℝ} (hτ : 0 < τ₀) {M : Matrix N N ℝ} (hM : M.IsSymm)
    (hspec : spectrum ℝ (M.map Complex.ofReal) ⊆ Set.Icc 0 B) :
    ∑ a : Fin (numWindows τ₀ B),
      realCfc (readTheta τ₀ B a) M * realCfc (readTheta τ₀ B a) M = 1 := by
  have hsq : ∀ a : Fin (numWindows τ₀ B),
      realCfc (readTheta τ₀ B a) M * realCfc (readTheta τ₀ B a) M =
        realCfc (fun t : ℝ => (readTheta τ₀ B a t) ^ 2) M := fun a => by
    simpa only [sq] using (realCfc_mul (readTheta τ₀ B a) (readTheta τ₀ B a) hM).symm
  simp_rw [hsq, ← realCfc_finset_sum _ _ hM]
  have heq : realCfc (fun t : ℝ => ∑ a : Fin (numWindows τ₀ B), (readTheta τ₀ B a t) ^ 2) M =
      realCfc (fun _ : ℝ => (1 : ℝ)) M := by
    unfold realCfc
    congr 1
    exact cfc_congr fun t ht => sum_readTheta_sq_eq_one hτ (hspec ht)
  rw [heq, realCfc_const_one hM]

private lemma sum_nsq_realCfc_readTheta {N : Type*} [Fintype N] [DecidableEq N]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ₀ B : ℝ} (hτ : 0 < τ₀) {M : Matrix N N ℝ} (hM : M.IsSymm)
    (hspec : spectrum ℝ (M.map Complex.ofReal) ⊆ Set.Icc 0 B) (f : N → H) :
    ∑ a : Fin (numWindows τ₀ B),
      nsq (realMatAct (realCfc (readTheta τ₀ B a) M) f) = nsq f := by
  have hterm : ∀ a : Fin (numWindows τ₀ B),
      nsq (realMatAct (realCfc (readTheta τ₀ B a) M) f) =
        ∑ j : N, ∑ k : N,
          (realCfc (readTheta τ₀ B a) M * realCfc (readTheta τ₀ B a) M) j k * ⟪f j, f k⟫_ℝ := by
    intro a
    let K := realCfc (readTheta τ₀ B a) M
    have hK : K.IsSymm := realCfc_isSymm _ hM
    calc
      nsq (realMatAct K f)
          = ∑ i : N, ∑ j : N, ∑ k : N, K i j * K i k * ⟪f j, f k⟫_ℝ := by
            unfold nsq realMatAct
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← real_inner_self_eq_norm_sq, sum_inner]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [inner_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [real_inner_smul_left, real_inner_smul_right]
            ring
      _ = ∑ j : N, ∑ k : N, (∑ i : N, K j i * K i k) * ⟪f j, f k⟫_ℝ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hK.apply i j]
      _ = ∑ j : N, ∑ k : N, (K * K) j k * ⟪f j, f k⟫_ℝ := by
            simp only [Matrix.mul_apply]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  calc
    ∑ j : N, ∑ a : Fin (numWindows τ₀ B), ∑ k : N,
        (realCfc (readTheta τ₀ B a) M * realCfc (readTheta τ₀ B a) M) j k * ⟪f j, f k⟫_ℝ
        = ∑ j : N, ∑ k : N,
            (∑ a : Fin (numWindows τ₀ B),
              realCfc (readTheta τ₀ B a) M * realCfc (readTheta τ₀ B a) M) j k * ⟪f j, f k⟫_ℝ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_mul, Matrix.sum_apply]
    _ = nsq f := by
          rw [sum_realCfc_readTheta_sq_eq_one hτ hM hspec]
          unfold nsq
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Matrix.one_apply]

private lemma opNorm_noncommProd_le_one {N α : Type*} [Fintype N] [DecidableEq N]
    (S : Finset α) (f : α → Matrix N N ℂ)
    (cf : (S : Set α).Pairwise (Commute on f))
    (hf1 : ∀ a ∈ S, ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (f a)‖ ≤ 1) :
    ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (S.noncommProd f cf)‖ ≤ 1 := by
  let T := Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ)
  refine S.noncommProd_induction f cf (fun M => ‖T M‖ ≤ 1)
    (fun A B hA hB => ?_) ?_ hf1
  · rw [map_mul]
    exact (norm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans (by linarith))
  · rw [map_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp

private lemma opNorm_noncommProd_sub_le {N α : Type*} [Fintype N] [DecidableEq N]
    [DecidableEq α] (S : Finset α) (f g : α → Matrix N N ℂ)
    (cf : (S : Set α).Pairwise (Commute on f))
    (cg : (S : Set α).Pairwise (Commute on g))
    (hf1 : ∀ a ∈ S, ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (f a)‖ ≤ 1)
    (hg1 : ∀ a ∈ S, ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (g a)‖ ≤ 1) :
    ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ)
      (S.noncommProd f cf - S.noncommProd g cg)‖ ≤
      ∑ a ∈ S, ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (f a - g a)‖ := by
  let T := Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ)
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.sum_insert ha]
    let cf' := cf.mono fun _ => Finset.mem_insert_of_mem
    let cg' := cg.mono fun _ => Finset.mem_insert_of_mem
    let Pf := S.noncommProd f cf'
    let Pg := S.noncommProd g cg'
    have hsplit : f a * Pf - g a * Pg = (f a - g a) * Pf + g a * (Pf - Pg) := by
      noncomm_ring
    have hPf1 : ‖T Pf‖ ≤ 1 :=
      opNorm_noncommProd_le_one S f cf' fun b hb => hf1 b (Finset.mem_insert_of_mem hb)
    have hga1 : ‖T (g a)‖ ≤ 1 := hg1 a (Finset.mem_insert_self a S)
    have hih : ‖T (Pf - Pg)‖ ≤ ∑ b ∈ S, ‖T (f b - g b)‖ :=
      ih cf' cg'
        (fun b hb => hf1 b (Finset.mem_insert_of_mem hb))
        (fun b hb => hg1 b (Finset.mem_insert_of_mem hb))
    rw [hsplit, map_add, map_mul, map_mul]
    calc
      ‖T (f a - g a) * T Pf + T (g a) * T (Pf - Pg)‖
          ≤ ‖T (f a - g a) * T Pf‖ + ‖T (g a) * T (Pf - Pg)‖ := norm_add_le _ _
      _ ≤ ‖T (f a - g a)‖ * ‖T Pf‖ + ‖T (g a)‖ * ‖T (Pf - Pg)‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖T (f a - g a)‖ * 1 + 1 * ‖T (Pf - Pg)‖ :=
            add_le_add
              (mul_le_mul_of_nonneg_left hPf1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hga1 (norm_nonneg _))
      _ ≤ ‖T (f a - g a)‖ + ∑ b ∈ S, ‖T (f b - g b)‖ := by linarith

private lemma nsq_add_le_young {N : Type*} [Fintype N] {E : Type*} [NormedAddCommGroup E]
    {δ : ℝ} (hδ : 0 < δ) (u v : N → E) :
    nsq (fun i => u i + v i) ≤ (1 + δ) * nsq u + (1 + δ⁻¹) * nsq v := by
  unfold nsq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have htr : ‖u i + v i‖ ^ 2 ≤ (‖u i‖ + ‖v i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u i) (v i)) 2
  refine htr.trans ?_
  rw [← mul_le_mul_iff_right₀ hδ]
  have hdiff : δ * ((1 + δ) * ‖u i‖ ^ 2 + (1 + δ⁻¹) * ‖v i‖ ^ 2) -
      δ * (‖u i‖ + ‖v i‖) ^ 2 = (δ * ‖u i‖ - ‖v i‖) ^ 2 := by
    field_simp [hδ.ne']
    ring
  linarith [sq_nonneg (δ * ‖u i‖ - ‖v i‖)]

/-! ### Dependent finite-index splitting equivalences -/

def extendWindow {α : Type*} [DecidableEq α] {W : ℕ} [NeZero W]
    {S : Finset α} (s : ↥S → Fin W) (a : α) : Fin W :=
  if h : a ∈ S then s ⟨a, h⟩ else 0

lemma extendWindow_mem {α : Type*} [DecidableEq α] {W : ℕ} [NeZero W]
    {S : Finset α} (s : ↥S → Fin W) {a : α} (ha : a ∈ S) :
    extendWindow s a = s ⟨a, ha⟩ := by
  unfold extendWindow
  split_ifs
  rfl

private def piInsertEquiv {α β : Type*} [DecidableEq α] {S : Finset α} {a₀ : α}
    (ha₀ : a₀ ∉ S) :
    (↥(insert a₀ S) → β) ≃ β × (↥S → β) where
  toFun s := (s ⟨a₀, Finset.mem_insert_self a₀ S⟩,
    fun a => s ⟨a.1, Finset.mem_insert_of_mem a.2⟩)
  invFun p a :=
    if h : a.1 = a₀ then p.1
    else p.2 ⟨a.1, (Finset.mem_insert.mp a.2).resolve_left h⟩
  left_inv s := funext fun ⟨a, ha⟩ => by
    by_cases h : a = a₀
    · subst h; simp
    · simp [h]
  right_inv p := Prod.ext (by simp) <| funext fun ⟨a, ha⟩ => by
    have h : a ≠ a₀ := fun e => ha₀ (e ▸ ha)
    simp [h]

private def piUnionEquiv {α β : Type*} [DecidableEq α] {S₁ S₂ : Finset α}
    (hdisj : Disjoint S₁ S₂) :
    (↥(S₁ ∪ S₂) → β) ≃ (↥S₁ → β) × (↥S₂ → β) where
  toFun s := (fun a => s ⟨a.1, Finset.mem_union_left S₂ a.2⟩,
    fun a => s ⟨a.1, Finset.mem_union_right S₁ a.2⟩)
  invFun p a :=
    if h : a.1 ∈ S₁ then p.1 ⟨a.1, h⟩
    else p.2 ⟨a.1, (Finset.mem_union.mp a.2).resolve_left h⟩
  left_inv s := funext fun ⟨a, ha⟩ => by
    by_cases h : a ∈ S₁ <;> simp [h]
  right_inv p := Prod.ext
    (funext fun ⟨a, ha⟩ => by simp [ha])
    (funext fun ⟨a, ha⟩ => by
      have h : a ∉ S₁ := Finset.disjoint_right.mp hdisj ha
      simp [h])

/-! ## Part 2: Torus exchange-reading operators and read states -/

/-- Number of spectral windows of length `τ₀` covering the torus cell-exchange spectrum `[0, 3]`
in both dimensions `d = 2` and `d = 3`. -/
abbrev torusReadWindows (τ₀ : ℝ) : ℕ := numWindows τ₀ 3

/-- Partition-angle spectral window `θ_a` on `[0, 3]`. -/
abbrev torusReadTheta (τ₀ : ℝ) (a : Fin (torusReadWindows τ₀)) : ℝ → ℝ :=
  readTheta τ₀ 3 a

/-- Finite type of spectral reading tuples `s = (s_D)_{D ∈ P₀}`. -/
abbrev ReadOutcome (d : Dim) (L : ℕ) (τ₀ : ℝ) (P₀ : Finset (Finset (Sites d L))) : Type :=
  ↥P₀ → Fin (torusReadWindows τ₀)

/-- Uniform Fourier-transform Lipschitz bound across all spectral windows at scale `τ₀`. -/
def maxReadLip (τ₀ : ℝ) : ℝ :=
  ∑ a : Fin (torusReadWindows τ₀), fourierLipConst (torusReadTheta τ₀ a)

lemma maxReadLip_nonneg (τ₀ : ℝ) : 0 ≤ maxReadLip τ₀ :=
  Finset.sum_nonneg fun a _ => fourierLipConst_nonneg (torusReadTheta τ₀ a)

lemma fourierLipConst_le_maxReadLip (τ₀ : ℝ) (a : Fin (torusReadWindows τ₀)) :
    fourierLipConst (torusReadTheta τ₀ a) ≤ maxReadLip τ₀ :=
  Finset.single_le_sum (fun b _ => fourierLipConst_nonneg (torusReadTheta τ₀ b))
    (Finset.mem_univ a)

lemma torus_cellExSpin_spectrum_subset (d : Dim) (L : ℕ) [NeZero L]
    (D X : Finset (Sites d L)) :
    spectrum ℝ (cellExSpin (torusGraph d.toNat L) D X) ⊆ Set.Icc (0 : ℝ) 3 := by
  refine (cellExSpin_spectrum_subset (torusGraph d.toNat L)
    (torusGraph_degLe d.toNat L) D X).trans (Set.Icc_subset_Icc_right ?_)
  have hd : ((2 * d.toNat : ℕ) : ℝ) / 2 = d.toReal := by
    cases d <;> norm_num [Dim.toNat, Dim.toReal]
  rw [hd]
  exact dim_toReal_le_three d

lemma torus_cellExMat_spectrum_subset (d : Dim) (L : ℕ) [NeZero L]
    (D : Finset (Sites d L)) :
    spectrum ℝ ((cellExMat (torusGraph d.toNat L) D).map Complex.ofReal) ⊆
      Set.Icc (0 : ℝ) 3 := by
  refine (cellExMat_spectrum_subset (torusGraph d.toNat L)
    (torusGraph_degLe d.toNat L) D).trans (Set.Icc_subset_Icc_right ?_)
  have hd : ((2 * d.toNat : ℕ) : ℝ) / 2 = d.toReal := by
    cases d <;> norm_num [Dim.toNat, Dim.toReal]
  rw [hd]
  exact dim_toReal_le_three d

lemma cfc_cellExSpin_pairwise_commute {d : Dim} {L : ℕ} [NeZero L]
    (τ₀ : ℝ) {P₀ : Finset (Finset (Sites d L))}
    (hP₀ : (P₀ : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (X : Finset (Sites d L)) (w : Finset (Sites d L) → Fin (torusReadWindows τ₀)) :
    (P₀ : Set (Finset (Sites d L))).Pairwise
      (Commute on fun D => cfc (torusReadTheta τ₀ (w D))
        (cellExSpin (torusGraph d.toNat L) D X)) := by
  intro D₁ hD₁ D₂ hD₂ hne
  dsimp only [Function.onFun]
  exact (((cellExSpin_commute_of_disjoint (torusGraph d.toNat L)
    (hP₀ hD₁ hD₂ hne) X X).cfc_real _).symm.cfc_real _).symm

lemma realCfc_cellExMat_pairwise_commute {d : Dim} {L : ℕ} [NeZero L]
    (τ₀ : ℝ) {P₀ : Finset (Finset (Sites d L))}
    (hP₀ : (P₀ : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (w : Finset (Sites d L) → Fin (torusReadWindows τ₀)) :
    (P₀ : Set (Finset (Sites d L))).Pairwise
      (Commute on fun D => realCfc (torusReadTheta τ₀ (w D))
        (cellExMat (torusGraph d.toNat L) D)) := by
  intro D₁ hD₁ D₂ hD₂ hne
  dsimp only [Function.onFun]
  have hc : Commute ((cellExMat (torusGraph d.toNat L) D₁).map Complex.ofReal)
      ((cellExMat (torusGraph d.toNat L) D₂).map Complex.ofReal) := by
    rw [commute_iff_eq, ← map_ofReal_mul, ← map_ofReal_mul]
    exact congrArg (fun M => M.map Complex.ofReal)
      (cellExMat_commute_of_disjoint (torusGraph d.toNat L) (hP₀ hD₁ hD₂ hne)).eq
  have hcfc : Commute
      (cfc (torusReadTheta τ₀ (w D₁)) ((cellExMat (torusGraph d.toNat L) D₁).map Complex.ofReal))
      (cfc (torusReadTheta τ₀ (w D₂)) ((cellExMat (torusGraph d.toNat L) D₂).map Complex.ofReal)) :=
    ((hc.cfc_real _).symm.cfc_real _).symm
  rw [← realCfc_map_ofReal _ (cellExMat_isSymm _ D₁),
    ← realCfc_map_ofReal _ (cellExMat_isSymm _ D₂), commute_iff_eq,
    ← map_ofReal_mul, ← map_ofReal_mul] at hcfc
  rw [commute_iff_eq]
  ext η' η
  exact Complex.ofReal_injective (by simpa using congrFun (congrFun hcfc η') η)

/-- Product spectral-reading operator `∏_{D ∈ P₀} θ_{s_D}(A_D)` on fixed-hole spin space `Op (Sites d L)`.
Defaults to `1` if `P₀` is not pairwise disjoint. -/
def readSpinOp (d : Dim) (L : ℕ) [NeZero L] (τ₀ : ℝ)
    (P₀ : Finset (Finset (Sites d L))) (X : Finset (Sites d L))
    (s : ReadOutcome d L τ₀ P₀) : Op (Sites d L) :=
  if hP₀ : (P₀ : Set (Finset (Sites d L))).PairwiseDisjoint id then
    P₀.noncommProd
      (fun D => cfc (torusReadTheta τ₀ (extendWindow s D))
        (cellExSpin (torusGraph d.toNat L) D X))
      (cfc_cellExSpin_pairwise_commute τ₀ hP₀ X (extendWindow s))
  else 1

/-- Product spectral-reading matrix `∏_{D ∈ P₀} θ_{s_D}(A_D)` on projected configuration space
`TJConf (Sites d L)`. Defaults to `1` if `P₀` is not pairwise disjoint. -/
def readConfMat (d : Dim) (L : ℕ) [NeZero L] (τ₀ : ℝ)
    (P₀ : Finset (Finset (Sites d L))) (s : ReadOutcome d L τ₀ P₀) :
    Matrix (TJConf (Sites d L)) (TJConf (Sites d L)) ℝ :=
  if hP₀ : (P₀ : Set (Finset (Sites d L))).PairwiseDisjoint id then
    P₀.noncommProd
      (fun D => realCfc (torusReadTheta τ₀ (extendWindow s D))
        (cellExMat (torusGraph d.toNat L) D))
      (realCfc_cellExMat_pairwise_commute τ₀ hP₀ (extendWindow s))
  else 1

/-- Read spin-sector state `f_s(X) = (∏_{D ∈ P₀} θ_{s_D}(A_D)) f⁰(X)`. -/
def readSpinState (d : Dim) (L : ℕ) [NeZero L] (τ₀ : ℝ)
    (P₀ : Finset (Finset (Sites d L))) (s : ReadOutcome d L τ₀ P₀)
    (f : Finset (Sites d L) → Cfg (Sites d L) → ℂ) (X : Finset (Sites d L)) :
    Cfg (Sites d L) → ℂ :=
  readSpinOp d L τ₀ P₀ X s *ᵥ f X

/-- Read `H`-valued projected wave `f_s = (∏_{D ∈ P₀} θ_{s_D}(A_D)) f⁰`, applicable both to
`Wave d L` (`H = ℝ`) and to purified or complex states (`TJConf (Sites d L) → H`). -/
def readWave (d : Dim) {L : ℕ} [NeZero L] {H : Type} [NormedAddCommGroup H] [Module ℝ H]
    (τ₀ : ℝ) (P₀ : Finset (Finset (Sites d L))) (s : ReadOutcome d L τ₀ P₀)
    (f : TJConf (Sites d L) → H) : TJConf (Sites d L) → H :=
  realMatAct (readConfMat d L τ₀ P₀ s) f

/-! ## Part 3: Structural properties, hole-sector preservation, and intertwining -/

lemma readSpinOp_empty (d : Dim) (L : ℕ) [NeZero L] (τ₀ : ℝ)
    (X : Finset (Sites d L)) (s : ReadOutcome d L τ₀ ∅) :
    readSpinOp d L τ₀ ∅ X s = 1 := by
  unfold readSpinOp
  split_ifs <;> simp

lemma readConfMat_empty (d : Dim) (L : ℕ) [NeZero L] (τ₀ : ℝ)
    (s : ReadOutcome d L τ₀ ∅) :
    readConfMat d L τ₀ ∅ s = 1 := by
  unfold readConfMat
  split_ifs <;> simp

lemma readWave_empty (d : Dim) {L : ℕ} [NeZero L] {H : Type}
    [NormedAddCommGroup H] [Module ℝ H]
    (τ₀ : ℝ) (s : ReadOutcome d L τ₀ ∅) (f : TJConf (Sites d L) → H) :
    readWave d τ₀ ∅ s f = f := by
  funext η
  simp [readWave, readConfMat_empty, realMatAct, Matrix.one_apply]

theorem readSpinState_dummy (d : Dim) (L : ℕ) [NeZero L] (τ₀ : ℝ)
    (P₀ : Finset (Finset (Sites d L))) (s : ReadOutcome d L τ₀ P₀)
    {f : Finset (Sites d L) → Cfg (Sites d L) → ℂ} (X : Finset (Sites d L))
    (hf : Dummy X (f X)) :
    Dummy X (readSpinState d L τ₀ P₀ s f X) := by
  unfold readSpinState readSpinOp
  split_ifs with hP₀
  · have hind : ∀ M : Op (Sites d L),
        (∀ Ψ, Dummy X Ψ → Dummy X (M *ᵥ Ψ)) → Dummy X (M *ᵥ f X) := fun _ h => h _ hf
    refine hind _ (P₀.noncommProd_induction _ _
      (fun M => ∀ Ψ, Dummy X Ψ → Dummy X (M *ᵥ Ψ))
      (fun A B hA hB Ψ hΨ => ?_)
      (fun Ψ hΨ => by rwa [Matrix.one_mulVec])
      (fun D _ Ψ hΨ => cfc_cellExSpin_preserves_dummy _ _ D X hΨ))
    rw [← Matrix.mulVec_mulVec]
    exact hA _ (hB _ hΨ)
  · rwa [Matrix.one_mulVec]

theorem readConfMat_eq_zero_of_holes_ne (d : Dim) (L : ℕ) [NeZero L] (τ₀ : ℝ)
    (P₀ : Finset (Finset (Sites d L))) (s : ReadOutcome d L τ₀ P₀)
    {η' η : TJConf (Sites d L)} (h : holes η' ≠ holes η) :
    readConfMat d L τ₀ P₀ s η' η = 0 := by
  let P : Matrix (TJConf (Sites d L)) (TJConf (Sites d L)) ℝ → Prop :=
    fun M => ∀ ξ' ξ : TJConf (Sites d L), holes ξ' ≠ holes ξ → M ξ' ξ = 0
  have hP : P (readConfMat d L τ₀ P₀ s) := by
    unfold readConfMat
    split_ifs with hP₀
    · refine P₀.noncommProd_induction _ _ P (fun A B hA hB ξ' ξ hne => ?_)
        (fun ξ' ξ hne => ?_) (fun D _ ξ' ξ hne => realCfc_cellExMat_eq_zero_of_holes_ne _ _ D hne)
      · rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun ζ _ => ?_
        by_cases hζ : holes ζ = holes ξ
        · rw [hA ξ' ζ (fun e => hne (e.trans hζ)), zero_mul]
        · rw [hB ζ ξ hζ, mul_zero]
      · have hne' : ξ' ≠ ξ := fun e => hne (congrArg holes e)
        simp [hne']
    · intro ξ' ξ hne
      have hne' : ξ' ≠ ξ := fun e => hne (congrArg holes e)
      simp [hne']
  exact hP η' η h

/-- Spectral readings preserve any support predicate depending only on `holes η`
(in particular fixed-hole-number sectors `sector d L h`). -/
theorem readWave_suppOn_holes (d : Dim) {L : ℕ} [NeZero L] {H : Type}
    [NormedAddCommGroup H] [Module ℝ H]
    (τ₀ : ℝ) (P₀ : Finset (Finset (Sites d L))) (s : ReadOutcome d L τ₀ P₀)
    (Q : Finset (Sites d L) → Prop) {f : TJConf (Sites d L) → H}
    (hf : SuppOn (fun η => Q (holes η)) f) :
    SuppOn (fun η => Q (holes η)) (readWave d τ₀ P₀ s f) := by
  intro η' hQ
  unfold readWave realMatAct
  refine Finset.sum_eq_zero fun η _ => ?_
  by_cases hh : holes η' = holes η
  · rw [hf η (fun h => hQ (by dsimp at h ⊢; rwa [hh])), smul_zero]
  · rw [readConfMat_eq_zero_of_holes_ne d L τ₀ P₀ s hh, zero_smul]

/-- Spectral readings commute exactly with vacancy-position multiplications `labelState`. -/
theorem readWave_labelState (d : Dim) {L : ℕ} [NeZero L] {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (τ₀ : ℝ) (P₀ : Finset (Finset (Sites d L))) (s : ReadOutcome d L τ₀ P₀)
    (f : TJConf (Sites d L) → H) (w : Finset (Sites d L) → ℝ) :
    readWave d τ₀ P₀ s (labelState f w) = labelState (readWave d τ₀ P₀ s f) w := by
  funext η'
  unfold readWave labelState weigh realMatAct
  simp only [Function.comp_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hh : holes η' = holes η
  · rw [hh, smul_comm]
  · simp [readConfMat_eq_zero_of_holes_ne d L τ₀ P₀ s hh]

/-- Exact intertwining between `readWave` on `TJConf (Sites d L) → ℂ` and `readSpinState` on
`holeVec ψ`. -/
theorem holeVec_readWave (d : Dim) (L : ℕ) [NeZero L] (τ₀ : ℝ)
    (P₀ : Finset (Finset (Sites d L))) (s : ReadOutcome d L τ₀ P₀)
    (ψ : TJConf (Sites d L) → ℂ) (X : Finset (Sites d L)) :
    holeVec (readWave d τ₀ P₀ s ψ) X =
      readSpinState d L τ₀ P₀ s (holeVec ψ) X := by
  have hprod : ∀ (S : Finset (Finset (Sites d L)))
      (hS : (S : Set (Finset (Sites d L))).PairwiseDisjoint id)
      (w : Finset (Sites d L) → Fin (torusReadWindows τ₀))
      (ψ : TJConf (Sites d L) → ℂ),
      holeVec (realMatAct (S.noncommProd
        (fun D => realCfc (torusReadTheta τ₀ (w D)) (cellExMat (torusGraph d.toNat L) D))
        (realCfc_cellExMat_pairwise_commute τ₀ hS w)) ψ) X =
      S.noncommProd
        (fun D => cfc (torusReadTheta τ₀ (w D)) (cellExSpin (torusGraph d.toNat L) D X))
        (cfc_cellExSpin_pairwise_commute τ₀ hS X w) *ᵥ holeVec ψ X := by
    intro S hS w
    induction S using Finset.induction_on with
    | empty =>
      intro ψ
      simp only [Finset.noncommProd_empty, Matrix.one_mulVec]
      congr 1
      funext η
      simp [realMatAct, Matrix.one_apply]
    | insert D₀ S hD₀ ih =>
      intro ψ
      have hS' : (S : Set (Finset (Sites d L))).PairwiseDisjoint id :=
        hS.subset (Finset.subset_insert D₀ S)
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hD₀,
        Finset.noncommProd_insert_of_notMem _ _ _ _ hD₀,
        ← realMatAct_mul, holeVec_realMatAct_realCfc_cellExMat,
        ← Matrix.mulVec_mulVec]
      congr 1
      exact ih hS' ψ
  unfold readWave readSpinState readConfMat readSpinOp
  split_ifs with hP₀
  · exact hprod P₀ hP₀ (extendWindow s) ψ
  · simp only [Matrix.one_mulVec]
    congr 1
    funext η
    simp [realMatAct, Matrix.one_apply]

lemma amp_readSpinState (d : Dim) (L : ℕ) [NeZero L] (τ₀ : ℝ)
    (P₀ : Finset (Finset (Sites d L))) (s : ReadOutcome d L τ₀ P₀)
    (sg : Sites d L → Sites d L → ℝ)
    (f : Finset (Sites d L) → Cfg (Sites d L) → ℂ)
    (Y : Finset (Sites d L)) (z : Sites d L) :
    amp sg (readSpinState d L τ₀ P₀ s f) Y z =
      readSpinOp d L τ₀ P₀ (insert z Y) s *ᵥ amp sg f Y z := by
  by_cases hz : z ∈ Y
  · rw [amp_mem _ _ hz, amp_mem _ _ hz, Matrix.mulVec_zero]
  · have heq : ∀ F : Finset (Sites d L) → Cfg (Sites d L) → ℂ,
        amp sg F Y z = (((∏ w ∈ Y, sg w z : ℝ) : ℂ)) • F (insert z Y) := by
      intro F
      funext σ
      rw [amp_apply _ _ hz]
      rfl
    rw [heq (readSpinState d L τ₀ P₀ s f), heq f, Matrix.mulVec_smul]
    rfl

/-! ## Part 4: Spectral localization on low-exchange and high-exchange cells -/

/-- The subset of read cells `D ∈ P₀` placed in the low-exchange regime (`isLowWindow = true`). -/
def lowExchangeCells {d : Dim} {L : ℕ} {τ₀ : ℝ}
    (P₀ : Finset (Finset (Sites d L))) (s : ReadOutcome d L τ₀ P₀) :
    Finset (Finset (Sites d L)) :=
  P₀.filter fun D => isLowWindow (extendWindow s D)

/-- The low-exchange region `Ω_s = ⋃_{D ∈ lowExchangeCells P₀ s} D`. -/
def lowExchangeRegion {d : Dim} {L : ℕ} {τ₀ : ℝ}
    (P₀ : Finset (Finset (Sites d L))) (s : ReadOutcome d L τ₀ P₀) :
    Finset (Sites d L) :=
  (lowExchangeCells P₀ s).biUnion id

private lemma quad_cfc_nonneg_of_nonneg {V : Type} [Fintype V] [DecidableEq V]
    {g : ℝ → ℝ} (hg : ∀ t : ℝ, 0 ≤ g t) {A : Op V} (Ψ : Cfg V → ℂ) :
    0 ≤ quad (cfc g A) Ψ := by
  let r : ℝ → ℝ := fun t => Real.sqrt (g t)
  have hr_sq : g = fun t : ℝ => r t * r t := by
    funext t; exact (Real.mul_self_sqrt (hg t)).symm
  rw [hr_sq, cfc_mul (a := A)
    (hf := (Matrix.finite_real_spectrum (A := A)).continuousOn _)
    (hg := (Matrix.finite_real_spectrum (A := A)).continuousOn _)]
  let R := cfc r A
  have hR : IsSelfAdjoint R := cfc_predicate r A
  have hq : quad (R * R) Ψ = sqn (R *ᵥ Ψ) := by
    unfold quad sqn
    have hst : star (R *ᵥ Ψ) = star Ψ ᵥ* R := by
      rw [Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, hR.star_eq]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hst]
    change (∑ τ : Cfg V, star ((R *ᵥ Ψ) τ) * (R *ᵥ Ψ) τ).re = _
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Complex.star_def, Complex.conj_mul' _, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma qf_realCfc_nonneg_of_nonneg {V : Type} [Fintype V] [DecidableEq V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : ℝ → ℝ} (hg : ∀ t : ℝ, 0 ≤ g t) {M : Matrix (TJConf V) (TJConf V) ℝ}
    (hM : M.IsSymm) (f : TJConf V → H) :
    0 ≤ qf (realCfc g M) f := by
  let r : ℝ → ℝ := fun t => Real.sqrt (g t)
  have hr_sq : g = fun t : ℝ => r t * r t := by
    funext t; exact (Real.mul_self_sqrt (hg t)).symm
  rw [hr_sq, realCfc_mul r r hM]
  let R := realCfc r M
  have hR : R.IsSymm := realCfc_isSymm r hM
  have hq : qf (R * R) f = nsq (realMatAct R f) := by
    unfold qf nsq realMatAct
    calc
      ∑ j, ∑ k, (R * R) j k * ⟪f j, f k⟫_ℝ
          = ∑ j, ∑ k, (∑ i, R i j * R i k) * ⟪f j, f k⟫_ℝ := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            rw [Matrix.mul_apply]
            congr 1
            exact Finset.sum_congr rfl fun i _ => by rw [hR.apply j i]
      _ = ∑ i, ‖∑ j, R i j • f j‖ ^ 2 := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← real_inner_self_eq_norm_sq, sum_inner]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [inner_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (f j) (f k)]
            ring
  rw [hq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- On every low-exchange read cell (`isLowWindow (s D) = true`), the cell exchange expectation
in `readSpinState` is at most `2 * τ₀ * ‖f_s(X)‖²`. -/
theorem readSpinState_cellExSpin_le_two_tau (d : Dim) (L : ℕ) [NeZero L]
    {τ₀ : ℝ} (hτ : 0 < τ₀) {P₀ : Finset (Finset (Sites d L))}
    (hP₀ : (P₀ : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (s : ReadOutcome d L τ₀ P₀) (D : ↥P₀) (hlow : isLowWindow (s D) = true)
    (f : Finset (Sites d L) → Cfg (Sites d L) → ℂ) (X : Finset (Sites d L)) :
    quad (cellExSpin (torusGraph d.toNat L) D.1 X) (readSpinState d L τ₀ P₀ s f X) ≤
      2 * τ₀ * sqn (readSpinState d L τ₀ P₀ s f X) := by
  let A := cellExSpin (torusGraph d.toNat L) D.1 X
  have hA : IsSelfAdjoint A := cellExSpin_isSelfAdjoint _ D.1 X
  let θ := torusReadTheta τ₀ (s D)
  have hfac : ∃ Ψ : Cfg (Sites d L) → ℂ,
      readSpinState d L τ₀ P₀ s f X = cfc θ A *ᵥ Ψ := by
    unfold readSpinState readSpinOp
    split_ifs
    rw [← Finset.mul_noncommProd_erase P₀ D.2 _
      (cfc_cellExSpin_pairwise_commute τ₀ hP₀ X (extendWindow s)),
      ← Matrix.mulVec_mulVec, extendWindow_mem s D.2]
    exact ⟨_, rfl⟩
  rcases hfac with ⟨Ψ, hΨ⟩
  rw [hΨ]
  let g : ℝ → ℝ := fun t => (2 * τ₀ - t) * (θ t) ^ 2
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t => by
    dsimp [g]
    by_cases h0 : θ t = 0
    · simp [h0]
    · have hle := readTheta_le_two_mul_of_low hτ 3 (s D) hlow h0
      exact mul_nonneg (by linarith) (sq_nonneg _)
  have hdiff : 2 * τ₀ * sqn (cfc θ A *ᵥ Ψ) - quad A (cfc θ A *ᵥ Ψ) = quad (cfc g A) Ψ := by
    have hK : IsSelfAdjoint (cfc θ A) := cfc_predicate θ A
    have h1 : sqn (cfc θ A *ᵥ Ψ) = quad (cfc (fun t => (θ t) ^ 2) A) Ψ := by
      have hm : cfc (fun t => (θ t) ^ 2) A = cfc θ A * cfc θ A := by
        simpa only [sq] using (cfc_mul (f := θ) (g := θ) (a := A)
          (hf := (Matrix.finite_real_spectrum (A := A)).continuousOn _)
          (hg := (Matrix.finite_real_spectrum (A := A)).continuousOn _))
      rw [hm]
      unfold quad sqn
      have hst : star (cfc θ A *ᵥ Ψ) = star Ψ ᵥ* cfc θ A := by
        rw [Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, hK.star_eq]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hst]
      change _ = (∑ τ, star ((cfc θ A *ᵥ Ψ) τ) * (cfc θ A *ᵥ Ψ) τ).re
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun τ _ => by
        rw [Complex.star_def, Complex.conj_mul' _, ← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : quad A (cfc θ A *ᵥ Ψ) = quad (cfc (fun t => t * (θ t) ^ 2) A) Ψ := by
      have hm : cfc (fun t => t * (θ t) ^ 2) A = cfc θ A * (A * cfc θ A) := by
        have hm1 := cfc_mul (f := fun t => t) (g := fun t => (θ t) ^ 2) (a := A)
          (hf := continuousOn_id)
          (hg := (Matrix.finite_real_spectrum (A := A)).continuousOn _)
        have hm2 : cfc (fun t => (θ t) ^ 2) A = cfc θ A * cfc θ A := by
          simpa only [sq] using (cfc_mul (f := θ) (g := θ) (a := A)
            (hf := (Matrix.finite_real_spectrum (A := A)).continuousOn _)
            (hg := (Matrix.finite_real_spectrum (A := A)).continuousOn _))
        have hc : A * cfc θ A = cfc θ A * A := (((Commute.refl A).cfc_real θ).symm).eq
        calc
          cfc (fun t => t * (θ t) ^ 2) A
              = A * (cfc θ A * cfc θ A) := by rw [hm1, cfc_id' ℝ A hA, hm2]
          _ = (A * cfc θ A) * cfc θ A := (Matrix.mul_assoc _ _ _).symm
          _ = (cfc θ A * A) * cfc θ A := by rw [hc]
          _ = cfc θ A * (A * cfc θ A) := Matrix.mul_assoc _ _ _
      rw [hm]
      unfold quad
      have hst : star (cfc θ A *ᵥ Ψ) = star Ψ ᵥ* cfc θ A := by
        rw [Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, hK.star_eq]
      rw [hst, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hg_split : cfc g A =
        ((2 * τ₀ : ℝ) : ℂ) • cfc (fun t => (θ t) ^ 2) A - cfc (fun t => t * (θ t) ^ 2) A := by
      have heq : g = fun t : ℝ => (2 * τ₀) * (θ t) ^ 2 + (-(t * (θ t) ^ 2)) := by
        funext t; dsimp [g]; ring
      rw [heq, cfc_add (a := A)
        (hf := (Matrix.finite_real_spectrum (A := A)).continuousOn _)
        (hg := (Matrix.finite_real_spectrum (A := A)).continuousOn _),
        cfc_const_mul (2 * τ₀) (fun t => (θ t) ^ 2) A
          ((Matrix.finite_real_spectrum (A := A)).continuousOn _),
        cfc_neg (fun t => t * (θ t) ^ 2) A]
      ext σ τ
      simp [Complex.real_smul, sub_eq_add_neg]
    rw [h1, h2, hg_split]
    unfold quad
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.mul_re]
  linarith [quad_cfc_nonneg_of_nonneg hg_nn (A := A) Ψ]

/-- On every non-low read cell (`isLowWindow (s D) = false`), the cell exchange expectation
in `readSpinState` is at least `τ₀ * ‖f_s(X)‖²`. -/
theorem readSpinState_tau_le_cellExSpin (d : Dim) (L : ℕ) [NeZero L]
    {τ₀ : ℝ} (hτ : 0 < τ₀) {P₀ : Finset (Finset (Sites d L))}
    (hP₀ : (P₀ : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (s : ReadOutcome d L τ₀ P₀) (D : ↥P₀) (hhi : isLowWindow (s D) = false)
    (f : Finset (Sites d L) → Cfg (Sites d L) → ℂ) (X : Finset (Sites d L)) :
    τ₀ * sqn (readSpinState d L τ₀ P₀ s f X) ≤
      quad (cellExSpin (torusGraph d.toNat L) D.1 X) (readSpinState d L τ₀ P₀ s f X) := by
  let A := cellExSpin (torusGraph d.toNat L) D.1 X
  have hA : IsSelfAdjoint A := cellExSpin_isSelfAdjoint _ D.1 X
  let θ := torusReadTheta τ₀ (s D)
  have hfac : ∃ Ψ : Cfg (Sites d L) → ℂ,
      readSpinState d L τ₀ P₀ s f X = cfc θ A *ᵥ Ψ := by
    unfold readSpinState readSpinOp
    split_ifs
    rw [← Finset.mul_noncommProd_erase P₀ D.2 _
      (cfc_cellExSpin_pairwise_commute τ₀ hP₀ X (extendWindow s)),
      ← Matrix.mulVec_mulVec, extendWindow_mem s D.2]
    exact ⟨_, rfl⟩
  rcases hfac with ⟨Ψ, hΨ⟩
  rw [hΨ]
  let g : ℝ → ℝ := fun t => (t - τ₀) * (θ t) ^ 2
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t => by
    dsimp [g]
    by_cases h0 : θ t = 0
    · simp [h0]
    · have hge := readTheta_ge_of_not_low hτ 3 (s D) hhi h0
      exact mul_nonneg (by linarith) (sq_nonneg _)
  have hdiff : quad A (cfc θ A *ᵥ Ψ) - τ₀ * sqn (cfc θ A *ᵥ Ψ) = quad (cfc g A) Ψ := by
    have hK : IsSelfAdjoint (cfc θ A) := cfc_predicate θ A
    have h1 : sqn (cfc θ A *ᵥ Ψ) = quad (cfc (fun t => (θ t) ^ 2) A) Ψ := by
      have hm : cfc (fun t => (θ t) ^ 2) A = cfc θ A * cfc θ A := by
        simpa only [sq] using (cfc_mul (f := θ) (g := θ) (a := A)
          (hf := (Matrix.finite_real_spectrum (A := A)).continuousOn _)
          (hg := (Matrix.finite_real_spectrum (A := A)).continuousOn _))
      rw [hm]
      unfold quad sqn
      have hst : star (cfc θ A *ᵥ Ψ) = star Ψ ᵥ* cfc θ A := by
        rw [Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, hK.star_eq]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hst]
      change _ = (∑ τ, star ((cfc θ A *ᵥ Ψ) τ) * (cfc θ A *ᵥ Ψ) τ).re
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun τ _ => by
        rw [Complex.star_def, Complex.conj_mul' _, ← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : quad A (cfc θ A *ᵥ Ψ) = quad (cfc (fun t => t * (θ t) ^ 2) A) Ψ := by
      have hm : cfc (fun t => t * (θ t) ^ 2) A = cfc θ A * (A * cfc θ A) := by
        have hm1 := cfc_mul (f := fun t => t) (g := fun t => (θ t) ^ 2) (a := A)
          (hf := continuousOn_id)
          (hg := (Matrix.finite_real_spectrum (A := A)).continuousOn _)
        have hm2 : cfc (fun t => (θ t) ^ 2) A = cfc θ A * cfc θ A := by
          simpa only [sq] using (cfc_mul (f := θ) (g := θ) (a := A)
            (hf := (Matrix.finite_real_spectrum (A := A)).continuousOn _)
            (hg := (Matrix.finite_real_spectrum (A := A)).continuousOn _))
        have hc : A * cfc θ A = cfc θ A * A := (((Commute.refl A).cfc_real θ).symm).eq
        calc
          cfc (fun t => t * (θ t) ^ 2) A
              = A * (cfc θ A * cfc θ A) := by rw [hm1, cfc_id' ℝ A hA, hm2]
          _ = (A * cfc θ A) * cfc θ A := (Matrix.mul_assoc _ _ _).symm
          _ = (cfc θ A * A) * cfc θ A := by rw [hc]
          _ = cfc θ A * (A * cfc θ A) := Matrix.mul_assoc _ _ _
      rw [hm]
      unfold quad
      have hst : star (cfc θ A *ᵥ Ψ) = star Ψ ᵥ* cfc θ A := by
        rw [Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, hK.star_eq]
      rw [hst, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hg_split : cfc g A =
        cfc (fun t => t * (θ t) ^ 2) A - (τ₀ : ℂ) • cfc (fun t => (θ t) ^ 2) A := by
      have heq : g = fun t : ℝ => t * (θ t) ^ 2 + (-(τ₀ * (θ t) ^ 2)) := by
        funext t; dsimp [g]; ring
      rw [heq, cfc_add (a := A)
        (hf := (Matrix.finite_real_spectrum (A := A)).continuousOn _)
        (hg := (Matrix.finite_real_spectrum (A := A)).continuousOn _),
        cfc_neg (fun t => τ₀ * (θ t) ^ 2) A,
        cfc_const_mul τ₀ (fun t => (θ t) ^ 2) A
          ((Matrix.finite_real_spectrum (A := A)).continuousOn _)]
      ext σ τ
      simp [Complex.real_smul, sub_eq_add_neg]
    rw [h1, h2, hg_split]
    unfold quad
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.mul_re]
  linarith [quad_cfc_nonneg_of_nonneg hg_nn (A := A) Ψ]

private lemma qf_realMatAct_symm {N : Type*} [Fintype N] {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M K : Matrix N N ℝ) (hK : K.IsSymm) (φ : N → H) :
    qf M (realMatAct K φ) = qf (K * M * K) φ := by
  unfold qf realMatAct
  calc
    ∑ i, ∑ j, M i j * ⟪∑ p, K i p • φ p, ∑ q, K j q • φ q⟫_ℝ
        = ∑ i, ∑ j, ∑ p, ∑ q, M i j * K i p * K j q * ⟪φ p, φ q⟫_ℝ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [sum_inner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [inner_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [real_inner_smul_left, real_inner_smul_right]
          ring
    _ = ∑ p, ∑ q, (K * M * K) p q * ⟪φ p, φ q⟫_ℝ := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext p; rw [Finset.sum_comm]
            arg 2; ext j; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          simp only [Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hK.apply j p]
          ring

/-- On every low-exchange read cell (`isLowWindow (s D) = true`), the `WeakExchange.Local`
singlet expectation of `readWave` satisfies `singlets d D f_s ≤ 2 * τ₀ * |D| * nsq f_s`. -/
theorem readWave_singlets_le_two_tau (d : Dim) {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ₀ : ℝ} (hτ : 0 < τ₀) {P₀ : Finset (Finset (Sites d L))}
    (hP₀ : (P₀ : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (s : ReadOutcome d L τ₀ P₀) (D : ↥P₀) (hlow : isLowWindow (s D) = true)
    (f : TJConf (Sites d L) → H) :
    singlets d D.1 (readWave d τ₀ P₀ s f) ≤
      2 * τ₀ * (D.1.card : ℝ) * nsq (readWave d τ₀ P₀ s f) := by
  by_cases hD0 : D.1.card = 0
  · have hDe : D.1 = ∅ := Finset.card_eq_zero.mp hD0
    have hs0 : singlets d ∅ (readWave d τ₀ P₀ s f) = 0 := by
      simp [singlets, bonds]
    rw [hDe, hs0, Finset.card_empty]
    simp
  have hDpos : (0 : ℝ) < D.1.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
  have hsing : singlets d D.1 (readWave d τ₀ P₀ s f) =
      (D.1.card : ℝ) * qf (cellExMat (torusGraph d.toNat L) D.1) (readWave d τ₀ P₀ s f) := by
    rw [qf_cellExMat_torus_eq_singlets, ← mul_assoc, mul_inv_cancel₀ hDpos.ne', one_mul]
  rw [hsing]
  suffices hqf : qf (cellExMat (torusGraph d.toNat L) D.1) (readWave d τ₀ P₀ s f) ≤
      2 * τ₀ * nsq (readWave d τ₀ P₀ s f) by
    nlinarith
  let M := cellExMat (torusGraph d.toNat L) D.1
  have hM : M.IsSymm := cellExMat_isSymm _ D.1
  let θ := torusReadTheta τ₀ (s D)
  have hfac : ∃ φ : TJConf (Sites d L) → H,
      readWave d τ₀ P₀ s f = realMatAct (realCfc θ M) φ := by
    unfold readWave readConfMat
    split_ifs
    rw [← Finset.mul_noncommProd_erase P₀ D.2 _
      (realCfc_cellExMat_pairwise_commute τ₀ hP₀ (extendWindow s)),
      ← realMatAct_mul, extendWindow_mem s D.2]
    exact ⟨_, rfl⟩
  rcases hfac with ⟨φ, hφ⟩
  rw [hφ]
  let g : ℝ → ℝ := fun t => (2 * τ₀ - t) * (θ t) ^ 2
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t => by
    dsimp [g]
    by_cases h0 : θ t = 0
    · simp [h0]
    · exact mul_nonneg (by linarith [readTheta_le_two_mul_of_low hτ 3 (s D) hlow h0]) (sq_nonneg _)
  have hK : (realCfc θ M).IsSymm := realCfc_isSymm θ hM
  have hid : realCfc (fun t : ℝ => t) M = M := by
    have h1 : (realCfc (fun t : ℝ => t) M).map Complex.ofReal = M.map Complex.ofReal := by
      rw [realCfc_map_ofReal _ hM, cfc_id' ℝ _ (isSelfAdjoint_map_ofReal hM)]
    ext η' η; exact Complex.ofReal_injective (by simpa using congrFun (congrFun h1 η') η)
  have h1 : nsq (realMatAct (realCfc θ M) φ) = qf (realCfc (fun t => (θ t) ^ 2) M) φ := by
    have hm : realCfc (fun t => (θ t) ^ 2) M = realCfc θ M * 1 * realCfc θ M := by
      rw [Matrix.mul_one]; simpa only [sq] using realCfc_mul θ θ hM
    have hq1 : qf (1 : Matrix (TJConf (Sites d L)) (TJConf (Sites d L)) ℝ)
        (realMatAct (realCfc θ M) φ) = nsq (realMatAct (realCfc θ M) φ) := by
      unfold qf nsq
      refine Finset.sum_congr rfl fun η _ => ?_
      simp [Matrix.one_apply]
    rw [← hq1, qf_realMatAct_symm 1 (realCfc θ M) hK φ, hm]
  have h2 : qf M (realMatAct (realCfc θ M) φ) = qf (realCfc (fun t => t * (θ t) ^ 2) M) φ := by
    rw [qf_realMatAct_symm M (realCfc θ M) hK φ]
    have hm : realCfc (fun t => t * (θ t) ^ 2) M = realCfc θ M * M * realCfc θ M := by
      have hm1 := realCfc_mul (fun t => t) (fun t => (θ t) ^ 2) hM
      have hm2 := realCfc_mul θ θ hM
      have hm3 := realCfc_mul θ (fun t => t) hM
      have hm4 := realCfc_mul (fun t => t) θ hM
      have hcomm : realCfc θ M * M = M * realCfc θ M := by
        have hfun : (fun t : ℝ => θ t * t) = (fun t : ℝ => t * θ t) := by funext t; ring
        have := (hm3.symm.trans (congrArg (fun k => realCfc k M) hfun)).trans hm4
        simpa only [hid] using this
      rw [hm1, hid]
      simpa only [sq] using (congrArg (M * ·) hm2).trans (by rw [← Matrix.mul_assoc, hcomm])
    rw [hm]
  have hg_eq : qf (realCfc g M) φ =
      2 * τ₀ * qf (realCfc (fun t => (θ t) ^ 2) M) φ -
        qf (realCfc (fun t => t * (θ t) ^ 2) M) φ := by
    have hmat : realCfc g M =
        (2 * τ₀) • realCfc (fun t => (θ t) ^ 2) M - realCfc (fun t => t * (θ t) ^ 2) M := by
      have hmap : (realCfc g M).map Complex.ofReal =
          ((2 * τ₀) • realCfc (fun t => (θ t) ^ 2) M -
            realCfc (fun t => t * (θ t) ^ 2) M).map Complex.ofReal := by
        have hg_fun : g = fun t : ℝ => (2 * τ₀) * (θ t) ^ 2 + (-(t * (θ t) ^ 2)) := by
          funext t; dsimp [g]; ring
        rw [realCfc_map_ofReal _ hM, hg_fun,
          cfc_add (a := M.map Complex.ofReal)
            (hf := (Matrix.finite_real_spectrum (A := M.map Complex.ofReal)).continuousOn _)
            (hg := (Matrix.finite_real_spectrum (A := M.map Complex.ofReal)).continuousOn _),
          cfc_const_mul (2 * τ₀) (fun t => (θ t) ^ 2) (M.map Complex.ofReal)
            ((Matrix.finite_real_spectrum (A := M.map Complex.ofReal)).continuousOn _),
          cfc_neg (fun t => t * (θ t) ^ 2) (M.map Complex.ofReal),
          ← realCfc_map_ofReal _ hM, ← realCfc_map_ofReal _ hM]
        ext η' η
        simp [Complex.real_smul, sub_eq_add_neg]
      ext η' η
      exact Complex.ofReal_injective (by simpa using congrFun (congrFun hmap η') η)
    rw [hmat]
    unfold qf
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
  rw [← h1, ← h2] at hg_eq
  change qf M (realMatAct (realCfc θ M) φ) ≤ 2 * τ₀ * nsq (realMatAct (realCfc θ M) φ)
  linarith [qf_realCfc_nonneg_of_nonneg hg_nn hM φ]

/-- On every non-low read cell (`isLowWindow (s D) = false`), the `WeakExchange.Local`
singlet expectation of `readWave` satisfies `τ₀ * |D| * nsq f_s ≤ singlets d D f_s`. -/
theorem readWave_tau_le_singlets (d : Dim) {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ₀ : ℝ} (hτ : 0 < τ₀) {P₀ : Finset (Finset (Sites d L))}
    (hP₀ : (P₀ : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (s : ReadOutcome d L τ₀ P₀) (D : ↥P₀) (hhi : isLowWindow (s D) = false)
    (f : TJConf (Sites d L) → H) :
    τ₀ * (D.1.card : ℝ) * nsq (readWave d τ₀ P₀ s f) ≤
      singlets d D.1 (readWave d τ₀ P₀ s f) := by
  by_cases hD0 : D.1.card = 0
  · have hDe : D.1 = ∅ := Finset.card_eq_zero.mp hD0
    have hs0 : singlets d ∅ (readWave d τ₀ P₀ s f) = 0 := by
      simp [singlets, bonds]
    rw [hDe, hs0, Finset.card_empty]
    simp
  have hDpos : (0 : ℝ) < D.1.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
  have hsing : singlets d D.1 (readWave d τ₀ P₀ s f) =
      (D.1.card : ℝ) * qf (cellExMat (torusGraph d.toNat L) D.1) (readWave d τ₀ P₀ s f) := by
    rw [qf_cellExMat_torus_eq_singlets, ← mul_assoc, mul_inv_cancel₀ hDpos.ne', one_mul]
  rw [hsing]
  suffices hqf : τ₀ * nsq (readWave d τ₀ P₀ s f) ≤
      qf (cellExMat (torusGraph d.toNat L) D.1) (readWave d τ₀ P₀ s f) by
    nlinarith
  let M := cellExMat (torusGraph d.toNat L) D.1
  have hM : M.IsSymm := cellExMat_isSymm _ D.1
  let θ := torusReadTheta τ₀ (s D)
  have hfac : ∃ φ : TJConf (Sites d L) → H,
      readWave d τ₀ P₀ s f = realMatAct (realCfc θ M) φ := by
    unfold readWave readConfMat
    split_ifs
    rw [← Finset.mul_noncommProd_erase P₀ D.2 _
      (realCfc_cellExMat_pairwise_commute τ₀ hP₀ (extendWindow s)),
      ← realMatAct_mul, extendWindow_mem s D.2]
    exact ⟨_, rfl⟩
  rcases hfac with ⟨φ, hφ⟩
  rw [hφ]
  let g : ℝ → ℝ := fun t => (t - τ₀) * (θ t) ^ 2
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t => by
    dsimp [g]
    by_cases h0 : θ t = 0
    · simp [h0]
    · exact mul_nonneg (by linarith [readTheta_ge_of_not_low hτ 3 (s D) hhi h0]) (sq_nonneg _)
  have hK : (realCfc θ M).IsSymm := realCfc_isSymm θ hM
  have hid : realCfc (fun t : ℝ => t) M = M := by
    have h1 : (realCfc (fun t : ℝ => t) M).map Complex.ofReal = M.map Complex.ofReal := by
      rw [realCfc_map_ofReal _ hM, cfc_id' ℝ _ (isSelfAdjoint_map_ofReal hM)]
    ext η' η; exact Complex.ofReal_injective (by simpa using congrFun (congrFun h1 η') η)
  have h1 : nsq (realMatAct (realCfc θ M) φ) = qf (realCfc (fun t => (θ t) ^ 2) M) φ := by
    have hm : realCfc (fun t => (θ t) ^ 2) M = realCfc θ M * 1 * realCfc θ M := by
      rw [Matrix.mul_one]; simpa only [sq] using realCfc_mul θ θ hM
    have hq1 : qf (1 : Matrix (TJConf (Sites d L)) (TJConf (Sites d L)) ℝ)
        (realMatAct (realCfc θ M) φ) = nsq (realMatAct (realCfc θ M) φ) := by
      unfold qf nsq
      refine Finset.sum_congr rfl fun η _ => ?_
      simp [Matrix.one_apply]
    rw [← hq1, qf_realMatAct_symm 1 (realCfc θ M) hK φ, hm]
  have h2 : qf M (realMatAct (realCfc θ M) φ) = qf (realCfc (fun t => t * (θ t) ^ 2) M) φ := by
    rw [qf_realMatAct_symm M (realCfc θ M) hK φ]
    have hm : realCfc (fun t => t * (θ t) ^ 2) M = realCfc θ M * M * realCfc θ M := by
      have hm1 := realCfc_mul (fun t => t) (fun t => (θ t) ^ 2) hM
      have hm2 := realCfc_mul θ θ hM
      have hm3 := realCfc_mul θ (fun t => t) hM
      have hm4 := realCfc_mul (fun t => t) θ hM
      have hcomm : realCfc θ M * M = M * realCfc θ M := by
        have hfun : (fun t : ℝ => θ t * t) = (fun t : ℝ => t * θ t) := by funext t; ring
        have := (hm3.symm.trans (congrArg (fun k => realCfc k M) hfun)).trans hm4
        simpa only [hid] using this
      rw [hm1, hid]
      simpa only [sq] using (congrArg (M * ·) hm2).trans (by rw [← Matrix.mul_assoc, hcomm])
    rw [hm]
  have hg_eq : qf (realCfc g M) φ =
      qf (realCfc (fun t => t * (θ t) ^ 2) M) φ -
        τ₀ * qf (realCfc (fun t => (θ t) ^ 2) M) φ := by
    have hmat : realCfc g M =
        realCfc (fun t => t * (θ t) ^ 2) M - τ₀ • realCfc (fun t => (θ t) ^ 2) M := by
      have hmap : (realCfc g M).map Complex.ofReal =
          (realCfc (fun t => t * (θ t) ^ 2) M -
            τ₀ • realCfc (fun t => (θ t) ^ 2) M).map Complex.ofReal := by
        have hg_fun : g = fun t : ℝ => t * (θ t) ^ 2 + (-(τ₀ * (θ t) ^ 2)) := by
          funext t; dsimp [g]; ring
        rw [realCfc_map_ofReal _ hM, hg_fun,
          cfc_add (a := M.map Complex.ofReal)
            (hf := (Matrix.finite_real_spectrum (A := M.map Complex.ofReal)).continuousOn _)
            (hg := (Matrix.finite_real_spectrum (A := M.map Complex.ofReal)).continuousOn _),
          cfc_neg (fun t => τ₀ * (θ t) ^ 2) (M.map Complex.ofReal),
          cfc_const_mul τ₀ (fun t => (θ t) ^ 2) (M.map Complex.ofReal)
            ((Matrix.finite_real_spectrum (A := M.map Complex.ofReal)).continuousOn _),
          ← realCfc_map_ofReal _ hM, ← realCfc_map_ofReal _ hM]
        ext η' η
        simp [Complex.real_smul, sub_eq_add_neg]
      ext η' η
      exact Complex.ofReal_injective (by simpa using congrFun (congrFun hmap η') η)
    rw [hmat]
    unfold qf
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
  rw [← h1, ← h2] at hg_eq
  change τ₀ * nsq (realMatAct (realCfc θ M) φ) ≤ qf M (realMatAct (realCfc θ M) φ)
  linarith [qf_realCfc_nonneg_of_nonneg hg_nn hM φ]

/-! ## Part 5: Lemma 8.2 — Exact norm and hole-observable identities (both dimensions) -/

private lemma sum_sqn_readSpinOp_eq (d : Dim) (L : ℕ) [NeZero L]
    {τ₀ : ℝ} (hτ : 0 < τ₀) (S : Finset (Finset (Sites d L)))
    (hS : (S : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (X : Finset (Sites d L)) (Ψ : Cfg (Sites d L) → ℂ) :
    ∑ s : ReadOutcome d L τ₀ S, sqn (readSpinOp d L τ₀ S X s *ᵥ Ψ) = sqn Ψ := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Fintype.sum_unique]
    simp [readSpinOp_empty]
  | insert D₀ S hD₀ ih =>
    have hS' : (S : Set (Finset (Sites d L))).PairwiseDisjoint id :=
      hS.subset (Finset.subset_insert D₀ S)
    rw [← (piInsertEquiv hD₀).symm.sum_comp, Fintype.sum_prod_type]
    have hsplit : ∀ (a : Fin (torusReadWindows τ₀)) (s' : ReadOutcome d L τ₀ S),
        readSpinOp d L τ₀ (insert D₀ S) X ((piInsertEquiv hD₀).symm (a, s')) =
          cfc (torusReadTheta τ₀ a) (cellExSpin (torusGraph d.toNat L) D₀ X) *
            readSpinOp d L τ₀ S X s' := by
      intro a s'
      unfold readSpinOp
      rw [dite_eq_left hS, dite_eq_left hS', Finset.noncommProd_insert_of_notMem _ _ _ _ hD₀]
      have ha : extendWindow ((piInsertEquiv hD₀).symm (a, s')) D₀ = a := by
        rw [extendWindow_mem _ (Finset.mem_insert_self D₀ S)]
        simp [piInsertEquiv]
      rw [ha]
      congr 1
      refine Finset.noncommProd_congr rfl (fun D hD => ?_) _
      have hne : D ≠ D₀ := fun e => hD₀ (e ▸ hD)
      have hext : extendWindow ((piInsertEquiv hD₀).symm (a, s')) D = extendWindow s' D := by
        rw [extendWindow_mem _ (Finset.mem_insert_of_mem hD), extendWindow_mem _ hD]
        simp [piInsertEquiv, hne]
      rw [hext]
    simp_rw [hsplit, ← Matrix.mulVec_mulVec]
    rw [Finset.sum_comm]
    have hinner : ∀ s' : ReadOutcome d L τ₀ S,
        ∑ a : Fin (torusReadWindows τ₀),
          sqn (cfc (torusReadTheta τ₀ a) (cellExSpin (torusGraph d.toNat L) D₀ X) *ᵥ
            (readSpinOp d L τ₀ S X s' *ᵥ Ψ)) =
          sqn (readSpinOp d L τ₀ S X s' *ᵥ Ψ) := fun s' =>
      sum_nsq_cfc_readTheta hτ (cellExSpin_isSelfAdjoint _ D₀ X)
        (torus_cellExSpin_spectrum_subset d L D₀ X) _
    simp_rw [hinner]
    exact ih hS'

/-- **Lemma 8.2 (Exact spin-sector norm identity, both dimensions `d = 2` and `d = 3`):**
`∑_s ‖f_s(X)‖² = ‖f⁰(X)‖²`. -/
theorem lemma_8_2_spin_norm_eq (d : Dim) (L : ℕ) [NeZero L]
    {τ₀ : ℝ} (hτ : 0 < τ₀) {P₀ : Finset (Finset (Sites d L))}
    (hP₀ : (P₀ : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (f : Finset (Sites d L) → Cfg (Sites d L) → ℂ) (X : Finset (Sites d L)) :
    ∑ s : ReadOutcome d L τ₀ P₀, sqn (readSpinState d L τ₀ P₀ s f X) = sqn (f X) :=
  sum_sqn_readSpinOp_eq d L hτ P₀ hP₀ X (f X)

private lemma sum_nsq_readWave_eq (d : Dim) {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ₀ : ℝ} (hτ : 0 < τ₀) (S : Finset (Finset (Sites d L)))
    (hS : (S : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (f : TJConf (Sites d L) → H) :
    ∑ s : ReadOutcome d L τ₀ S, nsq (readWave d τ₀ S s f) = nsq f := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Fintype.sum_unique, readWave_empty]
  | insert D₀ S hD₀ ih =>
    have hS' : (S : Set (Finset (Sites d L))).PairwiseDisjoint id :=
      hS.subset (Finset.subset_insert D₀ S)
    rw [← (piInsertEquiv hD₀).symm.sum_comp, Fintype.sum_prod_type]
    have hsplit : ∀ (a : Fin (torusReadWindows τ₀)) (s' : ReadOutcome d L τ₀ S),
        readConfMat d L τ₀ (insert D₀ S) ((piInsertEquiv hD₀).symm (a, s')) =
          realCfc (torusReadTheta τ₀ a) (cellExMat (torusGraph d.toNat L) D₀) *
            readConfMat d L τ₀ S s' := by
      intro a s'
      unfold readConfMat
      rw [dite_eq_left hS, dite_eq_left hS', Finset.noncommProd_insert_of_notMem _ _ _ _ hD₀]
      have ha : extendWindow ((piInsertEquiv hD₀).symm (a, s')) D₀ = a := by
        rw [extendWindow_mem _ (Finset.mem_insert_self D₀ S)]
        simp [piInsertEquiv]
      rw [ha]
      congr 1
      refine Finset.noncommProd_congr rfl (fun D hD => ?_) _
      have hne : D ≠ D₀ := fun e => hD₀ (e ▸ hD)
      have hext : extendWindow ((piInsertEquiv hD₀).symm (a, s')) D = extendWindow s' D := by
        rw [extendWindow_mem _ (Finset.mem_insert_of_mem hD), extendWindow_mem _ hD]
        simp [piInsertEquiv, hne]
      rw [hext]
    have hwave : ∀ (a : Fin (torusReadWindows τ₀)) (s' : ReadOutcome d L τ₀ S),
        readWave d τ₀ (insert D₀ S) ((piInsertEquiv hD₀).symm (a, s')) f =
          realMatAct (realCfc (torusReadTheta τ₀ a) (cellExMat (torusGraph d.toNat L) D₀))
            (readWave d τ₀ S s' f) := fun a s' => by
      unfold readWave
      rw [hsplit a s', realMatAct_mul]
    simp_rw [hwave]
    rw [Finset.sum_comm]
    have hinner : ∀ s' : ReadOutcome d L τ₀ S,
        ∑ a : Fin (torusReadWindows τ₀),
          nsq (realMatAct (realCfc (torusReadTheta τ₀ a) (cellExMat (torusGraph d.toNat L) D₀))
            (readWave d τ₀ S s' f)) = nsq (readWave d τ₀ S s' f) := fun s' =>
      sum_nsq_realCfc_readTheta hτ (cellExMat_isSymm _ D₀)
        (torus_cellExMat_spectrum_subset d L D₀) _
    simp_rw [hinner]
    exact ih hS'

/-- **Lemma 8.2 (Exact `H`-valued wave norm identity, both dimensions):**
`∑_s nsq (readWave d τ₀ P₀ s f) = nsq f`. -/
theorem lemma_8_2_wave_nsq_eq (d : Dim) {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ₀ : ℝ} (hτ : 0 < τ₀) {P₀ : Finset (Finset (Sites d L))}
    (hP₀ : (P₀ : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (f : TJConf (Sites d L) → H) :
    ∑ s : ReadOutcome d L τ₀ P₀, nsq (readWave d τ₀ P₀ s f) = nsq f :=
  sum_nsq_readWave_eq d hτ P₀ hP₀ f

/-- **Lemma 8.2 (Exact preservation of arbitrary hole-position observables):**
any function `φ (holes η)` of the vacancy positions sums over `s` to its value on `f⁰`. -/
theorem lemma_8_2_wave_hole_weight_eq (d : Dim) {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ₀ : ℝ} (hτ : 0 < τ₀) {P₀ : Finset (Finset (Sites d L))}
    (hP₀ : (P₀ : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (φ : Finset (Sites d L) → ℝ) (f : TJConf (Sites d L) → H) :
    ∑ s : ReadOutcome d L τ₀ P₀,
        (∑ η : TJConf (Sites d L), φ (holes η) * ‖readWave d τ₀ P₀ s f η‖ ^ 2) =
      ∑ η : TJConf (Sites d L), φ (holes η) * ‖f η‖ ^ 2 := by
  have hpart : ∀ (s : ReadOutcome d L τ₀ P₀) (X : Finset (Sites d L)),
      Crossover.holePart X (readWave d τ₀ P₀ s f) =
        readWave d τ₀ P₀ s (Crossover.holePart X f) := by
    intro s X
    funext η'
    unfold Crossover.holePart readWave realMatAct
    dsimp only
    by_cases hX : holes η' = X
    · rw [ite_eq_left hX]
      refine Finset.sum_congr rfl fun η _ => ?_
      by_cases hh : holes η = X
      · rw [ite_eq_left hh]
      · have hne : holes η' ≠ holes η := fun e => hh (e.symm.trans hX)
        rw [readConfMat_eq_zero_of_holes_ne d L τ₀ P₀ s hne, zero_smul, zero_smul]
    · rw [ite_eq_right hX]
      symm
      refine Finset.sum_eq_zero fun η _ => ?_
      by_cases hh : holes η = X
      · have hne : holes η' ≠ holes η := fun e => hX (e.trans hh)
        rw [readConfMat_eq_zero_of_holes_ne d L τ₀ P₀ s hne, zero_smul]
      · rw [ite_eq_right hh, smul_zero]
  have hfib : ∀ g : TJConf (Sites d L) → H,
      (∑ η : TJConf (Sites d L), φ (holes η) * ‖g η‖ ^ 2) =
        ∑ X : Finset (Sites d L), φ X * nsq (Crossover.holePart X g) := by
    intro g
    calc
      (∑ η, φ (holes η) * ‖g η‖ ^ 2)
          = ∑ X, ∑ η, (φ (holes η)) * ‖Crossover.holePart X g η‖ ^ 2 :=
            (Crossover.sum_holePart_weight (fun η => φ (holes η)) g).symm
      _ = ∑ X, φ X * nsq (Crossover.holePart X g) := by
            refine Finset.sum_congr rfl fun X _ => ?_
            unfold nsq
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun η _ => ?_
            unfold Crossover.holePart
            by_cases hX : holes η = X
            · rw [ite_eq_left hX, hX]
            · simp [hX]
  simp_rw [hfib, hpart]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← Finset.mul_sum, lemma_8_2_wave_nsq_eq d hτ hP₀ (Crossover.holePart X f)]

/-- **Lemma 8.2 (Exact local occupation preservation, both dimensions):**
`∑_s occupation d Y (readWave d τ₀ P₀ s f) = occupation d Y f`. -/
theorem lemma_8_2_wave_occupation_eq (d : Dim) {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ₀ : ℝ} (hτ : 0 < τ₀) {P₀ : Finset (Finset (Sites d L))}
    (hP₀ : (P₀ : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (Y : Finset (Sites d L)) (f : TJConf (Sites d L) → H) :
    ∑ s : ReadOutcome d L τ₀ P₀, occupation d Y (readWave d τ₀ P₀ s f) = occupation d Y f :=
  lemma_8_2_wave_hole_weight_eq d hτ hP₀ (fun X => ((X ∩ Y).card : ℝ)) f

/-! ## Part 6: Lemma 8.2 — Quadratic perturbation bound on bonds (both dimensions) -/

/-- Explicit bond perturbation constant `C_{d, δ, τ₀}` for Lemma 8.2, depending only on
dimension `d`, tolerance `δ`, and reading accuracy `τ₀` (independent of `|P₀|`, `l`, and `L`). -/
def readBondConst (d : Dim) (δ τ₀ : ℝ) : ℝ :=
  (1 + δ⁻¹) * (torusReadWindows τ₀ : ℝ) ^ 2 * (16 * d.toReal * maxReadLip τ₀) ^ 2

lemma readBondConst_nonneg (d : Dim) {δ : ℝ} (hδ : 0 < δ) (τ₀ : ℝ) :
    0 ≤ readBondConst d δ τ₀ := by
  unfold readBondConst
  positivity

private lemma card_touching_cells_le_two {V : Type} [DecidableEq V]
    {P₀ : Finset (Finset V)} (hP₀ : (P₀ : Set (Finset V)).PairwiseDisjoint id)
    (x y : V) :
    (P₀.filter fun D => ¬(x ∉ D ∧ y ∉ D)).card ≤ 2 := by
  let Fx := P₀.filter fun D => x ∈ D
  let Fy := P₀.filter fun D => y ∈ D
  have hsub : (P₀.filter fun D => ¬(x ∉ D ∧ y ∉ D)) ⊆ Fx ∪ Fy := by
    intro D hD
    obtain ⟨hDP, hnot⟩ := Finset.mem_filter.mp hD
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hx : x ∈ D
    · exact Or.inl ⟨hDP, hx⟩
    · have hy : y ∈ D := by tauto
      exact Or.inr ⟨hDP, hy⟩
  have hcard1 : ∀ z : V, (P₀.filter fun D => z ∈ D).card ≤ 1 := by
    intro z
    rw [Finset.card_le_one]
    intro D₁ h₁ D₂ h₂
    obtain ⟨h1P, hz1⟩ := Finset.mem_filter.mp h₁
    obtain ⟨h2P, hz2⟩ := Finset.mem_filter.mp h₂
    by_contra hne
    exact Finset.disjoint_left.mp (hP₀ h1P h2P hne) hz1 hz2
  calc
    (P₀.filter fun D => ¬(x ∉ D ∧ y ∉ D)).card
        ≤ (Fx ∪ Fy).card := Finset.card_le_card hsub
    _ ≤ Fx.card + Fy.card := Finset.card_union_le Fx Fy
    _ ≤ 1 + 1 := add_le_add (hcard1 x) (hcard1 y)

/-- **Lemma 8.2 (Quadratic perturbation bound on bonds, fixed-hole spin representation,
both dimensions `d = 2` and `d = 3`):**
For any `0 < δ` (in particular `0 < δ ≤ 1`), `0 < τ₀`, pairwise-disjoint read cells `P₀` of size
`|D| ≥ l^d` (`1 ≤ l`), and sites `x, y`:
`∑_s ‖f_s(X̂; y) - U_{yx} f_s(X̂; x)‖² ≤ (1 + δ) ‖f⁰(X̂; y) - U_{yx} f⁰(X̂; x)‖² + C_{d,δ,τ₀} l⁻²ᵈ ‖f⁰(X̂; x)‖²`. -/
theorem lemma_8_2_spin_bond_le (d : Dim) (L : ℕ) [NeZero L]
    {τ₀ δ : ℝ} (hτ : 0 < τ₀) (hδ : 0 < δ)
    {P₀ : Finset (Finset (Sites d L))}
    (hP₀ : (P₀ : Set (Finset (Sites d L))).PairwiseDisjoint id)
    {l : ℕ} (hl : 1 ≤ l) (hcard : ∀ D ∈ P₀, l ^ d.toNat ≤ D.card)
    (sg : Sites d L → Sites d L → ℝ)
    (f : Finset (Sites d L) → Cfg (Sites d L) → ℂ)
    (Xhat : Finset (Sites d L)) (x y : Sites d L) :
    ∑ s : ReadOutcome d L τ₀ P₀,
        sqn (amp sg (readSpinState d L τ₀ P₀ s f) Xhat y -
          spinSwapOp y x *ᵥ amp sg (readSpinState d L τ₀ P₀ s f) Xhat x) ≤
      (1 + δ) * sqn (amp sg f Xhat y - spinSwapOp y x *ᵥ amp sg f Xhat x) +
        readBondConst d δ τ₀ / ((l : ℝ) ^ (2 * d.toNat)) * sqn (amp sg f Xhat x) := by
  let P_out := P₀.filter fun D => x ∉ D ∧ y ∉ D
  let P_in := P₀.filter fun D => ¬(x ∉ D ∧ y ∉ D)
  have hunion : P_out ∪ P_in = P₀ := Finset.filter_union_filter_not_eq _ P₀
  have hdisj_oi : Disjoint P_out P_in := Finset.disjoint_filter_filter_not P₀ P₀ _
  have hP_out : (P_out : Set (Finset (Sites d L))).PairwiseDisjoint id :=
    hP₀.subset (Finset.filter_subset _ P₀)
  have hP_in : (P_in : Set (Finset (Sites d L))).PairwiseDisjoint id :=
    hP₀.subset (Finset.filter_subset _ P₀)
  let U : Op (Sites d L) := spinSwapOp y x
  let ay := amp sg f Xhat y
  let ax := amp sg f Xhat x
  simp_rw [amp_readSpinState]
  -- Conj by self-adjoint involutive `U` as a monoid hom on `Op (Sites d L)`.
  let conjU : Op (Sites d L) →* Op (Sites d L) :=
    { toFun := fun M => U * M * U
      map_one' := by dsimp [U]; rw [Matrix.mul_one, spinSwapOp_mul_self]
      map_mul' := fun A B => by
        dsimp [U]
        calc
          spinSwapOp y x * (A * B) * spinSwapOp y x
              = spinSwapOp y x * A * (spinSwapOp y x * spinSwapOp y x) * B * spinSwapOp y x := by
                rw [spinSwapOp_mul_self, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
          _ = (spinSwapOp y x * A * spinSwapOp y x) * (spinSwapOp y x * B * spinSwapOp y x) := by
                simp only [Matrix.mul_assoc] }
  have hU_mulVec : ∀ (M : Op (Sites d L)),
      spinSwapOp y x *ᵥ (M *ᵥ amp sg f Xhat x) = (conjU M) *ᵥ (U *ᵥ ax) := by
    intro M
    dsimp [conjU, U, ax]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (spinSwapOp y x * M),
      spinSwapOp_mul_self, Matrix.mul_one]
  simp_rw [hU_mulVec]
  change ∑ s : ReadOutcome d L τ₀ P₀,
      sqn (readSpinOp d L τ₀ P₀ (insert y Xhat) s *ᵥ ay -
        conjU (readSpinOp d L τ₀ P₀ (insert x Xhat) s) *ᵥ (U *ᵥ ax)) ≤
    (1 + δ) * sqn (ay - U *ᵥ ax) +
      readBondConst d δ τ₀ / ((l : ℝ) ^ (2 * d.toNat)) * sqn ax
  -- Factor `P₀ = P_out ∪ P_in`.
  have hfac_y : ∀ s : ReadOutcome d L τ₀ (P_out ∪ P_in),
      readSpinOp d L τ₀ (P_out ∪ P_in) (insert y Xhat) s =
        readSpinOp d L τ₀ P_out (insert y Xhat) ((piUnionEquiv hdisj_oi s).1) *
          readSpinOp d L τ₀ P_in (insert y Xhat) ((piUnionEquiv hdisj_oi s).2) := by
    intro s
    have hP_u : ((P_out ∪ P_in : Finset _) : Set (Finset (Sites d L))).PairwiseDisjoint id := by
      rwa [hunion]
    unfold readSpinOp
    rw [dite_eq_left hP_u, dite_eq_left hP_out, dite_eq_left hP_in,
      Finset.noncommProd_union_of_disjoint hdisj_oi]
    congr 1
    · refine Finset.noncommProd_congr rfl (fun D hD => ?_) _
      rw [extendWindow_mem s (Finset.mem_union_left P_in hD), extendWindow_mem _ hD]
      rfl
    · refine Finset.noncommProd_congr rfl (fun D hD => ?_) _
      rw [extendWindow_mem s (Finset.mem_union_right P_out hD), extendWindow_mem _ hD]
      rfl
  have hfac_x : ∀ s : ReadOutcome d L τ₀ (P_out ∪ P_in),
      conjU (readSpinOp d L τ₀ (P_out ∪ P_in) (insert x Xhat) s) =
        readSpinOp d L τ₀ P_out (insert y Xhat) ((piUnionEquiv hdisj_oi s).1) *
          conjU (readSpinOp d L τ₀ P_in (insert x Xhat) ((piUnionEquiv hdisj_oi s).2)) := by
    intro s
    have hP_u : ((P_out ∪ P_in : Finset _) : Set (Finset (Sites d L))).PairwiseDisjoint id := by
      rwa [hunion]
    have h1 : readSpinOp d L τ₀ (P_out ∪ P_in) (insert x Xhat) s =
        readSpinOp d L τ₀ P_out (insert x Xhat) ((piUnionEquiv hdisj_oi s).1) *
          readSpinOp d L τ₀ P_in (insert x Xhat) ((piUnionEquiv hdisj_oi s).2) := by
      unfold readSpinOp
      rw [dite_eq_left hP_u, dite_eq_left hP_out, dite_eq_left hP_in,
        Finset.noncommProd_union_of_disjoint hdisj_oi]
      congr 1
      · refine Finset.noncommProd_congr rfl (fun D hD => ?_) _
        rw [extendWindow_mem s (Finset.mem_union_left P_in hD), extendWindow_mem _ hD]; rfl
      · refine Finset.noncommProd_congr rfl (fun D hD => ?_) _
        rw [extendWindow_mem s (Finset.mem_union_right P_out hD), extendWindow_mem _ hD]; rfl
    rw [h1, map_mul]
    congr 1
    unfold readSpinOp
    rw [dite_eq_left hP_out, dite_eq_left hP_out, Finset.map_noncommProd]
    refine Finset.noncommProd_congr rfl (fun D hD => ?_) _
    obtain ⟨_, hxD, hyD⟩ := Finset.mem_filter.mp hD
    dsimp [conjU, U]
    rw [spinSwapOp_conj_cfc _ y x (cellExSpin_isSelfAdjoint _ D (insert x Xhat)),
      ← cellExSpin_move_eq_of_notMem _ D Xhat hxD hyD]
  -- Rewrite sum over `P₀` as sum over `P_out ∪ P_in`, then eliminate `P_out` with zero error!
  have hlhs_reduce :
      ∑ s : ReadOutcome d L τ₀ P₀,
          sqn (readSpinOp d L τ₀ P₀ (insert y Xhat) s *ᵥ ay -
            conjU (readSpinOp d L τ₀ P₀ (insert x Xhat) s) *ᵥ (U *ᵥ ax)) =
        ∑ s_in : ReadOutcome d L τ₀ P_in,
          sqn (readSpinOp d L τ₀ P_in (insert y Xhat) s_in *ᵥ ay -
            conjU (readSpinOp d L τ₀ P_in (insert x Xhat) s_in) *ᵥ (U *ᵥ ax)) := by
    have hlhs_union : ∀ (P : Finset (Finset (Sites d L))), P = P_out ∪ P_in →
        ∑ s : ReadOutcome d L τ₀ P,
            sqn (readSpinOp d L τ₀ P (insert y Xhat) s *ᵥ ay -
              conjU (readSpinOp d L τ₀ P (insert x Xhat) s) *ᵥ (U *ᵥ ax)) =
          ∑ s_in : ReadOutcome d L τ₀ P_in,
            sqn (readSpinOp d L τ₀ P_in (insert y Xhat) s_in *ᵥ ay -
              conjU (readSpinOp d L τ₀ P_in (insert x Xhat) s_in) *ᵥ (U *ᵥ ax)) := by
      rintro _ rfl
      simp_rw [hfac_y, hfac_x, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]
      rw [← (piUnionEquiv hdisj_oi).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s_in _ => ?_
      simp_rw [Equiv.apply_symm_apply]
      exact sum_sqn_readSpinOp_eq d L hτ P_out hP_out (insert y Xhat) _
    exact hlhs_union P₀ hunion.symm
  rw [hlhs_reduce]
  -- Apply Young's inequality on `P_in`.
  have hpoint : ∀ s_in : ReadOutcome d L τ₀ P_in,
      sqn (readSpinOp d L τ₀ P_in (insert y Xhat) s_in *ᵥ ay -
          conjU (readSpinOp d L τ₀ P_in (insert x Xhat) s_in) *ᵥ (U *ᵥ ax)) ≤
        (1 + δ) * sqn (readSpinOp d L τ₀ P_in (insert y Xhat) s_in *ᵥ (ay - U *ᵥ ax)) +
          (1 + δ⁻¹) * sqn ((readSpinOp d L τ₀ P_in (insert y Xhat) s_in -
            conjU (readSpinOp d L τ₀ P_in (insert x Xhat) s_in)) *ᵥ (U *ᵥ ax)) := by
    intro s_in
    have hvec : readSpinOp d L τ₀ P_in (insert y Xhat) s_in *ᵥ ay -
        conjU (readSpinOp d L τ₀ P_in (insert x Xhat) s_in) *ᵥ (U *ᵥ ax) =
        fun σ =>
          (readSpinOp d L τ₀ P_in (insert y Xhat) s_in *ᵥ (ay - U *ᵥ ax)) σ +
          ((readSpinOp d L τ₀ P_in (insert y Xhat) s_in -
            conjU (readSpinOp d L τ₀ P_in (insert x Xhat) s_in)) *ᵥ (U *ᵥ ax)) σ := by
      funext σ
      simp only [Matrix.mulVec_sub, Matrix.sub_mulVec, Pi.sub_apply]
      ring
    rw [hvec]
    exact nsq_add_le_young hδ _ _
  refine (Finset.sum_le_sum fun s_in _ => hpoint s_in).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_sqn_readSpinOp_eq d L hτ P_in hP_in (insert y Xhat) (ay - U *ᵥ ax)]
  refine add_le_add le_rfl ?_
  -- Bound the remainder on `P_in` (`|P_in| ≤ 2`).
  have hl_pos : (0 : ℝ) < (l : ℝ) ^ d.toNat :=
    pow_pos (Nat.cast_pos.mpr (by omega)) d.toNat
  let T := Matrix.toEuclideanCLM (n := Cfg (Sites d L)) (𝕜 := ℂ)
  have hdiff_op : ∀ s_in : ReadOutcome d L τ₀ P_in,
      ‖T (readSpinOp d L τ₀ P_in (insert y Xhat) s_in -
          conjU (readSpinOp d L τ₀ P_in (insert x Xhat) s_in))‖ ≤
        (16 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat) := by
    intro s_in
    unfold readSpinOp
    rw [dite_eq_left hP_in, dite_eq_left hP_in, Finset.map_noncommProd]
    have hf1 : ∀ D ∈ P_in,
        ‖T (cfc (torusReadTheta τ₀ (extendWindow s_in D))
          (cellExSpin (torusGraph d.toNat L) D (insert y Xhat)))‖ ≤ 1 := fun D _ =>
      opNorm_cfc_readTheta_le_one hτ (cellExSpin_isSelfAdjoint _ D _)
        (torus_cellExSpin_spectrum_subset d L D _) _
    have hg1 : ∀ D ∈ P_in,
        ‖T (conjU (cfc (torusReadTheta τ₀ (extendWindow s_in D))
          (cellExSpin (torusGraph d.toNat L) D (insert x Xhat))))‖ ≤ 1 := fun D _ => by
      dsimp [conjU, U]
      rw [spinSwapOp_conj_cfc _ y x (cellExSpin_isSelfAdjoint _ D _)]
      have hsa : IsSelfAdjoint (spinSwapOp y x *
          cellExSpin (torusGraph d.toNat L) D (insert x Xhat) * spinSwapOp y x) := by
        rw [isSelfAdjoint_iff, star_mul, star_mul, (spinSwapOp_isSelfAdjoint y x).star_eq,
          (cellExSpin_isSelfAdjoint _ D _).star_eq, Matrix.mul_assoc]
      have hsp : spectrum ℝ (spinSwapOp y x *
          cellExSpin (torusGraph d.toNat L) D (insert x Xhat) * spinSwapOp y x) ⊆ Set.Icc 0 3 := by
        intro r hr
        rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det] at hr
        have hdet : ((algebraMap ℝ (Op (Sites d L)) r) -
            (spinSwapOp y x * cellExSpin (torusGraph d.toNat L) D (insert x Xhat) *
              spinSwapOp y x)).det =
            (spinSwapOp y x *
              ((algebraMap ℝ (Op (Sites d L)) r) -
                cellExSpin (torusGraph d.toNat L) D (insert x Xhat)) *
              spinSwapOp y x).det := by
          congr 1
          rw [Matrix.mul_sub, Matrix.sub_mul, Algebra.algebraMap_eq_smul_one,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, spinSwapOp_mul_self]
        rw [hdet, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
          spinSwapOp_mul_self, Matrix.det_one, one_mul] at hr
        exact torus_cellExSpin_spectrum_subset d L D (insert x Xhat)
          ((spectrum.mem_iff.mpr fun hu => hr ((Matrix.isUnit_iff_isUnit_det _).mp hu)))
      exact opNorm_cfc_readTheta_le_one hτ hsa hsp _
    refine (opNorm_noncommProd_sub_le P_in _ _ _ _ hf1 hg1).trans ?_
    have hper_D : ∀ D ∈ P_in,
        ‖T (cfc (torusReadTheta τ₀ (extendWindow s_in D))
            (cellExSpin (torusGraph d.toNat L) D (insert y Xhat)) -
          conjU (cfc (torusReadTheta τ₀ (extendWindow s_in D))
            (cellExSpin (torusGraph d.toNat L) D (insert x Xhat))))‖ ≤
          (4 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat) := by
      intro D hD
      dsimp [conjU, U]
      rw [spinSwapOp_conj_cfc _ y x (cellExSpin_isSelfAdjoint _ D _)]
      have hsa_x : IsSelfAdjoint (spinSwapOp y x *
          cellExSpin (torusGraph d.toNat L) D (insert x Xhat) * spinSwapOp y x) := by
        rw [isSelfAdjoint_iff, star_mul, star_mul, (spinSwapOp_isSelfAdjoint y x).star_eq,
          (cellExSpin_isSelfAdjoint _ D _).star_eq, Matrix.mul_assoc]
      have hcfc_lip := matrix_cfc_perturbation_compactSupport
        (readTheta_contDiff_three τ₀ 3 (extendWindow s_in D))
        (readTheta_hasCompactSupport hτ 3 (extendWindow s_in D))
        (cellExSpin (torusGraph d.toNat L) D (insert y Xhat))
        (spinSwapOp y x * cellExSpin (torusGraph d.toNat L) D (insert x Xhat) * spinSwapOp y x)
        (cellExSpin_isSelfAdjoint (torusGraph d.toNat L) D (insert y Xhat)) hsa_x
      have hmove := norm_cellExSpin_move_sub_le (torusGraph d.toNat L)
        (torusGraph_degLe d.toNat L) D Xhat x y
      have hdeg_eq : (2 * ((2 * d.toNat : ℕ) : ℝ)) = 4 * d.toReal := by
        cases d <;> norm_num [Dim.toNat, Dim.toReal]
      rw [hdeg_eq] at hmove
      have hD_card : (l : ℝ) ^ d.toNat ≤ (D.card : ℝ) := by
        exact_mod_cast hcard D (Finset.mem_filter.mp hD).1
      have hdiv_le : (4 * d.toReal) / (D.card : ℝ) ≤ (4 * d.toReal) / ((l : ℝ) ^ d.toNat) :=
        div_le_div_of_nonneg_left (by cases d <;> norm_num [Dim.toReal]) hl_pos hD_card
      have hlip_le := fourierLipConst_le_maxReadLip τ₀ (extendWindow s_in D)
      calc
        ‖T (cfc (torusReadTheta τ₀ (extendWindow s_in D))
            (cellExSpin (torusGraph d.toNat L) D (insert y Xhat)) -
          cfc (torusReadTheta τ₀ (extendWindow s_in D))
            (spinSwapOp y x * cellExSpin (torusGraph d.toNat L) D (insert x Xhat) *
              spinSwapOp y x))‖
            ≤ fourierLipConst (torusReadTheta τ₀ (extendWindow s_in D)) *
                ((4 * d.toReal) / ((l : ℝ) ^ d.toNat)) :=
              hcfc_lip.trans (mul_le_mul_of_nonneg_left (hmove.trans hdiv_le)
                (fourierLipConst_nonneg _))
        _ ≤ maxReadLip τ₀ * ((4 * d.toReal) / ((l : ℝ) ^ d.toNat)) :=
              mul_le_mul_of_nonneg_right hlip_le
                (div_nonneg (by cases d <;> norm_num [Dim.toReal]) hl_pos.le)
        _ = (4 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat) := by ring
    have hcard_in : (P_in.card : ℝ) ≤ 2 := by
      exact_mod_cast card_touching_cells_le_two hP₀ x y
    have hc_nn : 0 ≤ (4 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat) :=
      div_nonneg (mul_nonneg (by cases d <;> norm_num [Dim.toReal]) (maxReadLip_nonneg τ₀))
        hl_pos.le
    calc
      ∑ D ∈ P_in, ‖T (cfc (torusReadTheta τ₀ (extendWindow s_in D))
          (cellExSpin (torusGraph d.toNat L) D (insert y Xhat)) -
        conjU (cfc (torusReadTheta τ₀ (extendWindow s_in D))
          (cellExSpin (torusGraph d.toNat L) D (insert x Xhat))))‖
          ≤ ∑ _D ∈ P_in, ((4 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat)) :=
            Finset.sum_le_sum hper_D
      _ = (P_in.card : ℝ) * ((4 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ((4 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat)) :=
            mul_le_mul_of_nonneg_right hcard_in hc_nn
      _ = (8 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat) := by ring
      _ ≤ (16 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat) := by
            refine div_le_div_of_nonneg_right ?_ hl_pos.le
            have hd0 : 0 ≤ d.toReal := by cases d <;> norm_num [Dim.toReal]
            have hm0 := maxReadLip_nonneg τ₀
            nlinarith
  have hU_sqn : sqn (U *ᵥ ax) = sqn ax := sqn_spinSwapOp y x ax
  have hcard_outcomes : (Fintype.card (ReadOutcome d L τ₀ P_in) : ℝ) ≤
      (torusReadWindows τ₀ : ℝ) ^ 2 := by
    have h1 : Fintype.card (ReadOutcome d L τ₀ P_in) = (torusReadWindows τ₀) ^ P_in.card := by
      simp [ReadOutcome, Fintype.card_fin]
    have h2 : (torusReadWindows τ₀) ^ P_in.card ≤ (torusReadWindows τ₀) ^ 2 :=
      Nat.pow_le_pow_right (numWindows_pos τ₀ 3) (card_touching_cells_le_two hP₀ x y)
    rw [h1]
    exact_mod_cast h2
  calc
    ∑ s_in : ReadOutcome d L τ₀ P_in,
        (1 + δ⁻¹) * sqn ((readSpinOp d L τ₀ P_in (insert y Xhat) s_in -
          conjU (readSpinOp d L τ₀ P_in (insert x Xhat) s_in)) *ᵥ (U *ᵥ ax))
        ≤ ∑ _s_in : ReadOutcome d L τ₀ P_in,
            (1 + δ⁻¹) *
              (((16 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat)) ^ 2 * sqn ax) := by
          refine Finset.sum_le_sum fun s_in _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← hU_sqn]
          refine (nsq_mulVec_le_opNorm_sq _ _).trans ?_
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hdiff_op s_in) 2)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = (Fintype.card (ReadOutcome d L τ₀ P_in) : ℝ) *
          ((1 + δ⁻¹) * (((16 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat)) ^ 2 * sqn ax)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (torusReadWindows τ₀ : ℝ) ^ 2 *
          ((1 + δ⁻¹) * (((16 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat)) ^ 2 * sqn ax)) :=
          mul_le_mul_of_nonneg_right hcard_outcomes
            (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    _ = readBondConst d δ τ₀ / ((l : ℝ) ^ (2 * d.toNat)) * sqn ax := by
          unfold readBondConst
          rw [div_pow, ← pow_mul, mul_comm d.toNat 2]
          ring

/-- **Dimension-3 specialization of Lemma 8.2 (`l⁻⁶` remainder):**
For `d = .d3` and `0 < δ ≤ 1`, the remainder scales as `l⁻⁶ ‖f⁰(X̂; x)‖²`. -/
theorem lemma_8_2_spin_bond_d3_le (L : ℕ) [NeZero L]
    {τ₀ δ : ℝ} (hτ : 0 < τ₀) (hδ : 0 < δ) (_hδ1 : δ ≤ 1)
    {P₀ : Finset (Finset (Sites .d3 L))}
    (hP₀ : (P₀ : Set (Finset (Sites .d3 L))).PairwiseDisjoint id)
    {l : ℕ} (hl : 1 ≤ l) (hcard : ∀ D ∈ P₀, l ^ 3 ≤ D.card)
    (sg : Sites .d3 L → Sites .d3 L → ℝ)
    (f : Finset (Sites .d3 L) → Cfg (Sites .d3 L) → ℂ)
    (Xhat : Finset (Sites .d3 L)) (x y : Sites .d3 L) :
    ∑ s : ReadOutcome .d3 L τ₀ P₀,
        sqn (amp sg (readSpinState .d3 L τ₀ P₀ s f) Xhat y -
          spinSwapOp y x *ᵥ amp sg (readSpinState .d3 L τ₀ P₀ s f) Xhat x) ≤
      (1 + δ) * sqn (amp sg f Xhat y - spinSwapOp y x *ᵥ amp sg f Xhat x) +
        readBondConst .d3 δ τ₀ * (l : ℝ) ^ (-6 : ℤ) * sqn (amp sg f Xhat x) := by
  have h := lemma_8_2_spin_bond_le .d3 L hτ hδ hP₀ hl hcard sg f Xhat x y
  have hexp : readBondConst .d3 δ τ₀ / ((l : ℝ) ^ (2 * (Dim.d3).toNat)) =
      readBondConst .d3 δ τ₀ * (l : ℝ) ^ (-6 : ℤ) := by
    change readBondConst .d3 δ τ₀ / ((l : ℝ) ^ 6) = _
    rw [zpow_neg, zpow_ofNat, div_eq_mul_inv]
  rwa [hexp] at h

/-- **Lemma 8.2 (`ordCost` perturbation bound on `H`-valued projected waves, both dimensions):**
`∑_s ordCost sg x y (readWave d τ₀ P₀ s f) ≤ (1 + δ) * ordCost sg x y f + C_{d,δ,τ₀} l⁻²ᵈ ∑_{η x = none} ‖f η‖²`. -/
theorem lemma_8_2_ordCost_le (d : Dim) {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ₀ δ : ℝ} (hτ : 0 < τ₀) (hδ : 0 < δ)
    {P₀ : Finset (Finset (Sites d L))}
    (hP₀ : (P₀ : Set (Finset (Sites d L))).PairwiseDisjoint id)
    {l : ℕ} (hl : 1 ≤ l) (hcard : ∀ D ∈ P₀, l ^ d.toNat ≤ D.card)
    (sg : SignRule (Sites d L)) (x y : Sites d L) (f : TJConf (Sites d L) → H) :
    ∑ s : ReadOutcome d L τ₀ P₀, ordCost sg x y (readWave d τ₀ P₀ s f) ≤
      (1 + δ) * ordCost sg x y f +
        readBondConst d δ τ₀ / ((l : ℝ) ^ (2 * d.toNat)) *
          ∑ η : TJConf (Sites d L), if η x = none then ‖f η‖ ^ 2 else 0 := by
  -- Split `ordCost` into its double-hole diagonal part and its single-hole hopping part.
  let u : TJConf (Sites d L) → H := fun η =>
    if η x = none ∧ η y ≠ none then f (swapAt x y η) - holeSign sg x y η • f η else 0
  let w : TJConf (Sites d L) → H := fun η =>
    if η x = none ∧ η y ≠ none then holeSign sg x y η • f η else 0
  let W : Matrix (TJConf (Sites d L)) (TJConf (Sites d L)) ℝ := confSwapMat x y
  let conjW : Matrix (TJConf (Sites d L)) (TJConf (Sites d L)) ℝ →*
      Matrix (TJConf (Sites d L)) (TJConf (Sites d L)) ℝ :=
    { toFun := fun M => W * M * W
      map_one' := by dsimp [W]; rw [Matrix.mul_one, confSwapMat_mul_self]
      map_mul' := fun A B => by
        dsimp [W]
        calc
          confSwapMat x y * (A * B) * confSwapMat x y
              = confSwapMat x y * A * (confSwapMat x y * confSwapMat x y) * B * confSwapMat x y := by
                rw [confSwapMat_mul_self, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
          _ = (confSwapMat x y * A * confSwapMat x y) * (confSwapMat x y * B * confSwapMat x y) := by
                simp only [Matrix.mul_assoc] }
  have hord_split : ∀ g : TJConf (Sites d L) → H,
      ordCost sg x y g =
        (∑ η : TJConf (Sites d L),
          (if x ∈ holes η ∧ y ∈ holes η then (1 : ℝ) else 0) * ‖g η‖ ^ 2) +
        (1 / 2) * ∑ η : TJConf (Sites d L),
          if η x = none ∧ η y ≠ none then ‖g (swapAt x y η) - holeSign sg x y η • g η‖ ^ 2 else 0 := by
    intro g
    unfold ordCost
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η _ => ?_
    simp only [Crossover.mem_holes]
    by_cases hx : η x = none <;> by_cases hy : η y = none <;> simp [hx, hy]
  simp_rw [hord_split]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    lemma_8_2_wave_hole_weight_eq d hτ hP₀
      (fun X => if x ∈ X ∧ y ∈ X then (1 : ℝ) else 0) f]
  have hdiag_le :
      (∑ η : TJConf (Sites d L),
        (if x ∈ holes η ∧ y ∈ holes η then (1 : ℝ) else 0) * ‖f η‖ ^ 2) ≤
      (1 + δ) * (∑ η : TJConf (Sites d L),
        (if x ∈ holes η ∧ y ∈ holes η then (1 : ℝ) else 0) * ‖f η‖ ^ 2) := by
    have hnn : 0 ≤ ∑ η : TJConf (Sites d L),
        (if x ∈ holes η ∧ y ∈ holes η then (1 : ℝ) else 0) * ‖f η‖ ^ 2 :=
      Finset.sum_nonneg fun η _ => mul_nonneg (by split_ifs <;> positivity) (sq_nonneg _)
    nlinarith
  -- Express the hopping difference of `readWave` via `conjW (readConfMat ... s) u` and remainder.
  have hhop_vec : ∀ (S : Finset (Finset (Sites d L)))
      (hS : (S : Set (Finset (Sites d L))).PairwiseDisjoint id)
      (s : ReadOutcome d L τ₀ S),
      (∑ η : TJConf (Sites d L),
        if η x = none ∧ η y ≠ none then
          ‖readWave d τ₀ S s f (swapAt x y η) -
            holeSign sg x y η • readWave d τ₀ S s f η‖ ^ 2
        else 0) =
      nsq (fun η =>
        realMatAct (conjW (readConfMat d L τ₀ S s)) u η +
        realMatAct (conjW (readConfMat d L τ₀ S s) - readConfMat d L τ₀ S s) w η) := by
    intro S hS s
    let K := readConfMat d L τ₀ S s
    have hK_holes : ∀ η' η, holes η' ≠ holes η → K η' η = 0 :=
      fun _ _ => readConfMat_eq_zero_of_holes_ne d L τ₀ S s
    have hWKW_holes : ∀ η' η, holes η' ≠ holes η → (conjW K) η' η = 0 := by
      intro η' η hne
      dsimp [conjW, W]
      rw [confSwapMat_conj_apply]
      refine hK_holes _ _ fun hsw => hne ?_
      ext z
      have hz : Equiv.swap x y z ∈ holes (swapAt x y η') ↔
          Equiv.swap x y z ∈ holes (swapAt x y η) := by rw [hsw]
      simp only [Crossover.mem_holes, swapAt, Function.comp_apply, Equiv.swap_apply_self] at hz ⊢
      exact hz
    unfold nsq
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases hQ : η x = none ∧ η y ≠ none
    · rw [ite_eq_left hQ]
      congr 2
      have hQ_iff : ∀ ξ, holes η = holes ξ → (ξ x = none ∧ ξ y ≠ none) := by
        intro ξ hh
        have hx' : x ∈ holes ξ := hh ▸ Crossover.mem_holes.mpr hQ.1
        have hy' : y ∉ holes ξ := hh ▸ fun hy => hQ.2 (Crossover.mem_holes.mp hy)
        exact ⟨Crossover.mem_holes.mp hx', fun hy => hy' (Crossover.mem_holes.mpr hy)⟩
      have hsign_eq : ∀ ξ, holes η = holes ξ → holeSign sg x y ξ = holeSign sg x y η := by
        intro ξ hh; unfold holeSign; rw [hh]
      have h1 : realMatAct (conjW K) u η =
          readWave d τ₀ S s f (swapAt x y η) - realMatAct (conjW K) w η := by
        have hlin : realMatAct (conjW K) u η + realMatAct (conjW K) w η =
            readWave d τ₀ S s f (swapAt x y η) := by
          unfold realMatAct
          rw [← Finset.sum_add_distrib]
          have hsum1 : ∑ ξ, ((conjW K) η ξ • u ξ + (conjW K) η ξ • w ξ) =
              ∑ ξ, (conjW K) η ξ • f (swapAt x y ξ) := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            by_cases hh : holes η = holes ξ
            · have hQξ := hQ_iff ξ hh
              dsimp [u, w]
              rw [ite_eq_left hQξ, ite_eq_left hQξ, ← smul_add, sub_add_cancel]
            · rw [hWKW_holes η ξ hh, zero_smul, zero_smul, zero_smul, add_zero]
          rw [hsum1]
          dsimp [conjW, W, readWave, realMatAct]
          simp_rw [confSwapMat_conj_apply]
          exact (Crossover.swapEquiv x y).sum_comp fun ζ => K (swapAt x y η) ζ • f ζ
        exact eq_sub_of_add_eq hlin
      have h2 : realMatAct (conjW K - K) w η =
          realMatAct (conjW K) w η - holeSign sg x y η • readWave d τ₀ S s f η := by
        unfold readWave realMatAct
        dsimp only [K]
        simp_rw [Matrix.sub_apply, sub_smul]
        rw [Finset.sum_sub_distrib, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun ξ _ => ?_
        by_cases hh : holes η = holes ξ
        · dsimp [w]
          rw [ite_eq_left (hQ_iff ξ hh), hsign_eq ξ hh, smul_comm]
        · simp [readConfMat_eq_zero_of_holes_ne d L τ₀ S s hh]
      dsimp only [K] at h1 h2 ⊢
      rw [h1, h2]
      abel
    · rw [ite_eq_right hQ]
      have hnot_iff : ∀ ξ, holes η = holes ξ → ¬(ξ x = none ∧ ξ y ≠ none) := by
        intro ξ hh hQξ
        apply hQ
        have hx' : x ∈ holes η := hh.symm ▸ Crossover.mem_holes.mpr hQξ.1
        have hy' : y ∉ holes η := hh.symm ▸ fun hy => hQξ.2 (Crossover.mem_holes.mp hy)
        exact ⟨Crossover.mem_holes.mp hx', fun hy => hy' (Crossover.mem_holes.mpr hy)⟩
      have hu0 : realMatAct (conjW K) u η = 0 := by
        unfold realMatAct
        refine Finset.sum_eq_zero fun ξ _ => ?_
        by_cases hh : holes η = holes ξ
        · dsimp [u]; rw [ite_eq_right (hnot_iff ξ hh), smul_zero]
        · rw [hWKW_holes η ξ hh, zero_smul]
      have hw0 : realMatAct (conjW K - K) w η = 0 := by
        unfold realMatAct
        refine Finset.sum_eq_zero fun ξ _ => ?_
        by_cases hh : holes η = holes ξ
        · dsimp [w]; rw [ite_eq_right (hnot_iff ξ hh), smul_zero]
        · rw [Matrix.sub_apply, hWKW_holes η ξ hh, hK_holes η ξ hh, sub_zero, zero_smul]
      dsimp only [K] at hu0 hw0 ⊢
      rw [hu0, hw0, add_zero, norm_zero, sq, mul_zero]
  simp_rw [hhop_vec P₀ hP₀]
  -- Factor `P₀ = P_out ∪ P_in` to sum out `P_out` with zero error!
  let P_out := P₀.filter fun D => x ∉ D ∧ y ∉ D
  let P_in := P₀.filter fun D => ¬(x ∉ D ∧ y ∉ D)
  have hunion : P_out ∪ P_in = P₀ := Finset.filter_union_filter_not_eq _ P₀
  have hdisj_oi : Disjoint P_out P_in := Finset.disjoint_filter_filter_not P₀ P₀ _
  have hP_out : (P_out : Set (Finset (Sites d L))).PairwiseDisjoint id :=
    hP₀.subset (Finset.filter_subset _ P₀)
  have hP_in : (P_in : Set (Finset (Sites d L))).PairwiseDisjoint id :=
    hP₀.subset (Finset.filter_subset _ P₀)
  have hnsq_conjW : ∀ g : TJConf (Sites d L) → H,
      nsq (realMatAct W g) = nsq g := fun g => by
    unfold nsq
    dsimp only [W]
    simp_rw [realMatAct_confSwapMat]
    exact (Crossover.swapEquiv x y).sum_comp fun η => ‖g η‖ ^ 2
  have hsum_conjW : ∀ (S : Finset (Finset (Sites d L)))
      (hS : (S : Set (Finset (Sites d L))).PairwiseDisjoint id)
      (g : TJConf (Sites d L) → H),
      ∑ s : ReadOutcome d L τ₀ S, nsq (realMatAct (conjW (readConfMat d L τ₀ S s)) g) =
        nsq g := by
    intro S hS g
    have heq : ∀ s : ReadOutcome d L τ₀ S,
        nsq (realMatAct (conjW (readConfMat d L τ₀ S s)) g) =
          nsq (readWave d τ₀ S s (realMatAct W g)) := fun s => by
      dsimp [conjW, readWave]
      rw [← realMatAct_mul, ← realMatAct_mul, hnsq_conjW]
    simp_rw [heq]
    rw [sum_nsq_readWave_eq d hτ S hS, hnsq_conjW]
  have hlhs_reduce :
      ∑ s : ReadOutcome d L τ₀ P₀,
          nsq (fun η =>
            realMatAct (conjW (readConfMat d L τ₀ P₀ s)) u η +
            realMatAct (conjW (readConfMat d L τ₀ P₀ s) - readConfMat d L τ₀ P₀ s) w η) =
        ∑ s_in : ReadOutcome d L τ₀ P_in,
          nsq (fun η =>
            realMatAct (conjW (readConfMat d L τ₀ P_in s_in)) u η +
            realMatAct (conjW (readConfMat d L τ₀ P_in s_in) - readConfMat d L τ₀ P_in s_in) w η) := by
    have hlhs_union : ∀ (P : Finset (Finset (Sites d L))), P = P_out ∪ P_in →
        (P : Set (Finset (Sites d L))).PairwiseDisjoint id →
        ∑ s : ReadOutcome d L τ₀ P,
            nsq (fun η =>
              realMatAct (conjW (readConfMat d L τ₀ P s)) u η +
              realMatAct (conjW (readConfMat d L τ₀ P s) - readConfMat d L τ₀ P s) w η) =
          ∑ s_in : ReadOutcome d L τ₀ P_in,
            nsq (fun η =>
              realMatAct (conjW (readConfMat d L τ₀ P_in s_in)) u η +
              realMatAct (conjW (readConfMat d L τ₀ P_in s_in) - readConfMat d L τ₀ P_in s_in) w η) := by
      rintro _ rfl hP_u
      have hsplit_mat : ∀ s : ReadOutcome d L τ₀ (P_out ∪ P_in),
          readConfMat d L τ₀ (P_out ∪ P_in) s =
            readConfMat d L τ₀ P_out ((piUnionEquiv hdisj_oi s).1) *
              readConfMat d L τ₀ P_in ((piUnionEquiv hdisj_oi s).2) := by
        intro s
        unfold readConfMat
        rw [dite_eq_left hP_u, dite_eq_left hP_out, dite_eq_left hP_in,
          Finset.noncommProd_union_of_disjoint hdisj_oi]
        congr 1
        · refine Finset.noncommProd_congr rfl (fun D hD => ?_) _
          rw [extendWindow_mem s (Finset.mem_union_left P_in hD), extendWindow_mem _ hD]; rfl
        · refine Finset.noncommProd_congr rfl (fun D hD => ?_) _
          rw [extendWindow_mem s (Finset.mem_union_right P_out hD), extendWindow_mem _ hD]; rfl
      have hout_inv : ∀ s_out : ReadOutcome d L τ₀ P_out,
          conjW (readConfMat d L τ₀ P_out s_out) = readConfMat d L τ₀ P_out s_out := by
        intro s_out
        unfold readConfMat
        rw [dite_eq_left hP_out, Finset.map_noncommProd]
        refine Finset.noncommProd_congr rfl (fun D hD => ?_) _
        obtain ⟨_, hxD, hyD⟩ := Finset.mem_filter.mp hD
        dsimp [conjW, W]
        rw [confSwapMat_conj_realCfc _ x y (cellExMat_isSymm _ D),
          cellExMat_conj_eq_of_notMem _ D hxD hyD]
      have hvec_fac : ∀ s : ReadOutcome d L τ₀ (P_out ∪ P_in),
          (fun η =>
            realMatAct (conjW (readConfMat d L τ₀ (P_out ∪ P_in) s)) u η +
            realMatAct (conjW (readConfMat d L τ₀ (P_out ∪ P_in) s) -
              readConfMat d L τ₀ (P_out ∪ P_in) s) w η) =
          realMatAct (readConfMat d L τ₀ P_out ((piUnionEquiv hdisj_oi s).1))
            (fun η =>
              realMatAct (conjW (readConfMat d L τ₀ P_in ((piUnionEquiv hdisj_oi s).2))) u η +
              realMatAct (conjW (readConfMat d L τ₀ P_in ((piUnionEquiv hdisj_oi s).2)) -
                readConfMat d L τ₀ P_in ((piUnionEquiv hdisj_oi s).2)) w η) := by
        intro s
        rw [hsplit_mat s, map_mul, hout_inv ((piUnionEquiv hdisj_oi s).1), ← Matrix.mul_sub]
        funext η
        rw [← realMatAct_mul, ← realMatAct_mul]
        unfold realMatAct
        simp [Finset.sum_add_distrib]
      simp_rw [hvec_fac]
      rw [← (piUnionEquiv hdisj_oi).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s_in _ => ?_
      simp_rw [Equiv.apply_symm_apply]
      exact sum_nsq_readWave_eq d hτ P_out hP_out _
    exact hlhs_union P₀ hunion.symm hP₀
  rw [hlhs_reduce]
  -- Young's inequality on `P_in`.
  have hyoung :
      ∑ s_in : ReadOutcome d L τ₀ P_in,
          nsq (fun η =>
            realMatAct (conjW (readConfMat d L τ₀ P_in s_in)) u η +
            realMatAct (conjW (readConfMat d L τ₀ P_in s_in) - readConfMat d L τ₀ P_in s_in) w η) ≤
        (1 + δ) * nsq u +
          ∑ s_in : ReadOutcome d L τ₀ P_in,
            (1 + δ⁻¹) * nsq (realMatAct
              (conjW (readConfMat d L τ₀ P_in s_in) - readConfMat d L τ₀ P_in s_in) w) := by
    refine (Finset.sum_le_sum fun s_in _ => nsq_add_le_young hδ _ _).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_conjW P_in hP_in u]
  -- Bound the remainder on `P_in` via `nsq_realMatAct_le`.
  have hl_pos : (0 : ℝ) < (l : ℝ) ^ d.toNat :=
    pow_pos (Nat.cast_pos.mpr (by omega)) d.toNat
  let TC := Matrix.toEuclideanCLM (n := TJConf (Sites d L)) (𝕜 := ℂ)
  have hrem_op : ∀ s_in : ReadOutcome d L τ₀ P_in,
      ‖TC ((conjW (readConfMat d L τ₀ P_in s_in) -
          readConfMat d L τ₀ P_in s_in).map Complex.ofReal)‖ ≤
        (16 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat) := by
    intro s_in
    let mapC : Matrix (TJConf (Sites d L)) (TJConf (Sites d L)) ℝ →*
        Matrix (TJConf (Sites d L)) (TJConf (Sites d L)) ℂ :=
      { toFun := fun M => M.map Complex.ofReal
        map_one' := by ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
        map_mul' := map_ofReal_mul }
    let mapConjW : Matrix (TJConf (Sites d L)) (TJConf (Sites d L)) ℝ →*
        Matrix (TJConf (Sites d L)) (TJConf (Sites d L)) ℂ :=
      mapC.comp conjW
    have hsub_map : ((conjW (readConfMat d L τ₀ P_in s_in) -
        readConfMat d L τ₀ P_in s_in).map Complex.ofReal) =
        mapConjW (readConfMat d L τ₀ P_in s_in) -
          mapC (readConfMat d L τ₀ P_in s_in) := by
      ext i j; simp [mapConjW, mapC]
    rw [hsub_map]
    unfold readConfMat
    rw [dite_eq_left hP_in, Finset.map_noncommProd P_in _ _ mapConjW,
      Finset.map_noncommProd P_in _ _ mapC]
    have hf1 : ∀ D ∈ P_in,
        ‖TC (mapConjW (realCfc (torusReadTheta τ₀ (extendWindow s_in D))
          (cellExMat (torusGraph d.toNat L) D)))‖ ≤ 1 := fun D _ => by
      dsimp [mapConjW, mapC, conjW, W]
      rw [confSwapMat_conj_realCfc _ x y (cellExMat_isSymm _ D)]
      have hsymm : (confSwapMat x y * cellExMat (torusGraph d.toNat L) D * confSwapMat x y).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
          (confSwapMat_isSymm x y).eq, (cellExMat_isSymm _ D).eq, Matrix.mul_assoc]
      rw [realCfc_map_ofReal _ hsymm]
      have hsp : spectrum ℝ ((confSwapMat x y * cellExMat (torusGraph d.toNat L) D *
          confSwapMat x y).map Complex.ofReal) ⊆ Set.Icc 0 3 := by
        intro r hr
        rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det] at hr
        let WC := (confSwapMat x y).map Complex.ofReal
        have hWC_sq : WC * WC = 1 := by
          dsimp [WC]; rw [← map_ofReal_mul, confSwapMat_mul_self]; exact mapC.map_one
        have hdet : ((algebraMap ℝ _ r) -
            (confSwapMat x y * cellExMat (torusGraph d.toNat L) D *
              confSwapMat x y).map Complex.ofReal).det =
            (WC * ((algebraMap ℝ _ r) -
              (cellExMat (torusGraph d.toNat L) D).map Complex.ofReal) * WC).det := by
          congr 1
          dsimp [WC]
          rw [map_ofReal_mul, map_ofReal_mul, Matrix.mul_sub, Matrix.sub_mul,
            Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, hWC_sq]
        rw [hdet, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
          hWC_sq, Matrix.det_one, one_mul] at hr
        exact torus_cellExMat_spectrum_subset d L D
          (spectrum.mem_iff.mpr fun hu => hr ((Matrix.isUnit_iff_isUnit_det _).mp hu))
      exact opNorm_cfc_readTheta_le_one hτ (isSelfAdjoint_map_ofReal hsymm) hsp _
    have hg1 : ∀ D ∈ P_in,
        ‖TC (mapC (realCfc (torusReadTheta τ₀ (extendWindow s_in D))
          (cellExMat (torusGraph d.toNat L) D)))‖ ≤ 1 := fun D _ => by
      dsimp [mapC]
      rw [realCfc_map_ofReal _ (cellExMat_isSymm _ D)]
      exact opNorm_cfc_readTheta_le_one hτ
        (isSelfAdjoint_map_ofReal (cellExMat_isSymm _ D))
        (torus_cellExMat_spectrum_subset d L D) _
    refine (opNorm_noncommProd_sub_le P_in _ _ _ _ hf1 hg1).trans ?_
    have hper_D : ∀ D ∈ P_in,
        ‖TC (mapConjW (realCfc (torusReadTheta τ₀ (extendWindow s_in D))
            (cellExMat (torusGraph d.toNat L) D)) -
          mapC (realCfc (torusReadTheta τ₀ (extendWindow s_in D))
            (cellExMat (torusGraph d.toNat L) D)))‖ ≤
          (8 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat) := by
      intro D hD
      dsimp [mapConjW, mapC, conjW, W]
      have hsymm : (confSwapMat x y * cellExMat (torusGraph d.toNat L) D * confSwapMat x y).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
          (confSwapMat_isSymm x y).eq, (cellExMat_isSymm _ D).eq, Matrix.mul_assoc]
      rw [confSwapMat_conj_realCfc _ x y (cellExMat_isSymm _ D),
        realCfc_map_ofReal _ hsymm, realCfc_map_ofReal _ (cellExMat_isSymm _ D)]
      have hcfc_lip := matrix_cfc_perturbation_compactSupport
        (readTheta_contDiff_three τ₀ 3 (extendWindow s_in D))
        (readTheta_hasCompactSupport hτ 3 (extendWindow s_in D))
        ((confSwapMat x y * cellExMat (torusGraph d.toNat L) D * confSwapMat x y).map Complex.ofReal)
        ((cellExMat (torusGraph d.toNat L) D).map Complex.ofReal)
        (isSelfAdjoint_map_ofReal hsymm)
        (isSelfAdjoint_map_ofReal (cellExMat_isSymm (torusGraph d.toNat L) D))
      have hsub_map2 :
          (confSwapMat x y * cellExMat (torusGraph d.toNat L) D * confSwapMat x y).map Complex.ofReal -
            (cellExMat (torusGraph d.toNat L) D).map Complex.ofReal =
          (confSwapMat x y * cellExMat (torusGraph d.toNat L) D * confSwapMat x y -
            cellExMat (torusGraph d.toNat L) D).map Complex.ofReal := by
        ext i j; simp
      rw [hsub_map2] at hcfc_lip
      have hmove := norm_cellExMat_conj_sub_le (torusGraph d.toNat L)
        (torusGraph_degLe d.toNat L) D x y
      have hdeg_eq : (4 * ((2 * d.toNat : ℕ) : ℝ)) = 8 * d.toReal := by
        cases d <;> norm_num [Dim.toNat, Dim.toReal]
      rw [hdeg_eq] at hmove
      have hD_card : (l : ℝ) ^ d.toNat ≤ (D.card : ℝ) := by
        exact_mod_cast hcard D (Finset.mem_filter.mp hD).1
      have hdiv_le : (8 * d.toReal) / (D.card : ℝ) ≤ (8 * d.toReal) / ((l : ℝ) ^ d.toNat) :=
        div_le_div_of_nonneg_left (by cases d <;> norm_num [Dim.toReal]) hl_pos hD_card
      have hlip_le := fourierLipConst_le_maxReadLip τ₀ (extendWindow s_in D)
      calc
        ‖TC (cfc (torusReadTheta τ₀ (extendWindow s_in D))
            ((confSwapMat x y * cellExMat (torusGraph d.toNat L) D *
              confSwapMat x y).map Complex.ofReal) -
          cfc (torusReadTheta τ₀ (extendWindow s_in D))
            ((cellExMat (torusGraph d.toNat L) D).map Complex.ofReal))‖
            ≤ fourierLipConst (torusReadTheta τ₀ (extendWindow s_in D)) *
                ((8 * d.toReal) / ((l : ℝ) ^ d.toNat)) :=
              hcfc_lip.trans (mul_le_mul_of_nonneg_left (hmove.trans hdiv_le)
                (fourierLipConst_nonneg _))
        _ ≤ maxReadLip τ₀ * ((8 * d.toReal) / ((l : ℝ) ^ d.toNat)) :=
              mul_le_mul_of_nonneg_right hlip_le
                (div_nonneg (by cases d <;> norm_num [Dim.toReal]) hl_pos.le)
        _ = (8 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat) := by ring
    have hcard_in : (P_in.card : ℝ) ≤ 2 := by
      exact_mod_cast card_touching_cells_le_two hP₀ x y
    have hc_nn : 0 ≤ (8 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat) :=
      div_nonneg (mul_nonneg (by cases d <;> norm_num [Dim.toReal]) (maxReadLip_nonneg τ₀))
        hl_pos.le
    calc
      ∑ D ∈ P_in, ‖TC (mapConjW (realCfc (torusReadTheta τ₀ (extendWindow s_in D))
          (cellExMat (torusGraph d.toNat L) D)) -
        mapC (realCfc (torusReadTheta τ₀ (extendWindow s_in D))
          (cellExMat (torusGraph d.toNat L) D)))‖
          ≤ ∑ _D ∈ P_in, ((8 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat)) :=
            Finset.sum_le_sum hper_D
      _ = (P_in.card : ℝ) * ((8 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ((8 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat)) :=
            mul_le_mul_of_nonneg_right hcard_in hc_nn
      _ = (16 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat) := by ring
  have hnsq_w : nsq w ≤ ∑ η : TJConf (Sites d L), if η x = none then ‖f η‖ ^ 2 else 0 := by
    unfold nsq
    refine Finset.sum_le_sum fun η _ => ?_
    dsimp [w]
    by_cases hQ : η x = none ∧ η y ≠ none
    · rw [ite_eq_left hQ, ite_eq_left hQ.1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hsign2 : holeSign sg x y η ^ 2 = 1 := by
        unfold holeSign
        rw [sq, ← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun z _ => ?_
        calc
          (sg.sgn z x * sg.sgn z y) * (sg.sgn z x * sg.sgn z y)
              = (sg.sgn z x * sg.sgn z x) * (sg.sgn z y * sg.sgn z y) := by ring
          _ = 1 := by rw [sg.sq_one, sg.sq_one, one_mul]
      rw [hsign2, one_mul]
    · rw [ite_eq_right hQ, norm_zero, sq, mul_zero]
      split_ifs <;> positivity
  have hcard_outcomes : (Fintype.card (ReadOutcome d L τ₀ P_in) : ℝ) ≤
      (torusReadWindows τ₀ : ℝ) ^ 2 := by
    have h1 : Fintype.card (ReadOutcome d L τ₀ P_in) = (torusReadWindows τ₀) ^ P_in.card := by
      simp [ReadOutcome, Fintype.card_fin]
    have h2 : (torusReadWindows τ₀) ^ P_in.card ≤ (torusReadWindows τ₀) ^ 2 :=
      Nat.pow_le_pow_right (numWindows_pos τ₀ 3) (card_touching_cells_le_two hP₀ x y)
    rw [h1]
    exact_mod_cast h2
  have hrem_sum :
      ∑ s_in : ReadOutcome d L τ₀ P_in,
          (1 + δ⁻¹) * nsq (realMatAct
            (conjW (readConfMat d L τ₀ P_in s_in) - readConfMat d L τ₀ P_in s_in) w) ≤
        readBondConst d δ τ₀ / ((l : ℝ) ^ (2 * d.toNat)) *
          ∑ η : TJConf (Sites d L), if η x = none then ‖f η‖ ^ 2 else 0 := by
    calc
      ∑ s_in : ReadOutcome d L τ₀ P_in,
          (1 + δ⁻¹) * nsq (realMatAct
            (conjW (readConfMat d L τ₀ P_in s_in) - readConfMat d L τ₀ P_in s_in) w)
          ≤ ∑ _s_in : ReadOutcome d L τ₀ P_in,
              (1 + δ⁻¹) *
                (((16 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat)) ^ 2 *
                  ∑ η, if η x = none then ‖f η‖ ^ 2 else 0) := by
            refine Finset.sum_le_sum fun s_in _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (nsq_realMatAct_le _ (hrem_op s_in) w).trans
              (mul_le_mul_of_nonneg_left hnsq_w (sq_nonneg _))
      _ = (Fintype.card (ReadOutcome d L τ₀ P_in) : ℝ) *
            ((1 + δ⁻¹) *
              (((16 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat)) ^ 2 *
                ∑ η, if η x = none then ‖f η‖ ^ 2 else 0)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (torusReadWindows τ₀ : ℝ) ^ 2 *
            ((1 + δ⁻¹) *
              (((16 * d.toReal * maxReadLip τ₀) / ((l : ℝ) ^ d.toNat)) ^ 2 *
                ∑ η, if η x = none then ‖f η‖ ^ 2 else 0)) :=
            mul_le_mul_of_nonneg_right hcard_outcomes
              (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _)
                (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)))
      _ = readBondConst d δ τ₀ / ((l : ℝ) ^ (2 * d.toNat)) *
            ∑ η, if η x = none then ‖f η‖ ^ 2 else 0 := by
            unfold readBondConst
            rw [div_pow, ← pow_mul, mul_comm d.toNat 2]
            ring
  have hnsq_u : nsq u = ∑ η : TJConf (Sites d L),
      if η x = none ∧ η y ≠ none then ‖f (swapAt x y η) - holeSign sg x y η • f η‖ ^ 2 else 0 := by
    unfold nsq
    refine Finset.sum_congr rfl fun η _ => ?_
    dsimp [u]
    split_ifs <;> simp
  have hrem_nn : 0 ≤ readBondConst d δ τ₀ / ((l : ℝ) ^ (2 * d.toNat)) *
      ∑ η : TJConf (Sites d L), if η x = none then ‖f η‖ ^ 2 else 0 :=
    mul_nonneg (div_nonneg (readBondConst_nonneg d hδ τ₀) (by positivity))
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  rw [hnsq_u] at hyoung
  linarith [mul_le_mul_of_nonneg_left (hyoung.trans (add_le_add le_rfl hrem_sum))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- **Lemma 8.2 (`WeakExchange.Local` kinetic energy perturbation bound on any region `Y`,
both dimensions `d = 2` and `d = 3`):**
`∑_s kinetic d Y (readWave d τ₀ P₀ s f) ≤ (1 + δ) * kinetic d Y f + (2 d) C_{d,δ,τ₀} l⁻²ᵈ occupation d Y f`. -/
theorem lemma_8_2_kinetic_le (d : Dim) {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ₀ δ : ℝ} (hτ : 0 < τ₀) (hδ : 0 < δ)
    {P₀ : Finset (Finset (Sites d L))}
    (hP₀ : (P₀ : Set (Finset (Sites d L))).PairwiseDisjoint id)
    {l : ℕ} (hl : 1 ≤ l) (hcard : ∀ D ∈ P₀, l ^ d.toNat ≤ D.card)
    (Y : Finset (Sites d L)) (f : TJConf (Sites d L) → H) :
    ∑ s : ReadOutcome d L τ₀ P₀, kinetic d Y (readWave d τ₀ P₀ s f) ≤
      (1 + δ) * kinetic d Y f +
        (2 * d.toReal) * readBondConst d δ τ₀ / ((l : ℝ) ^ (2 * d.toNat)) *
          occupation d Y f := by
  unfold kinetic
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun e _ =>
    lemma_8_2_ordCost_le d hτ hδ hP₀ hl hcard (stdSign _) e.1 e.2 f).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine add_le_add le_rfl ?_
  have hocc_le :
      (∑ e ∈ bonds d L Y, ∑ η : TJConf (Sites d L), if η e.1 = none then ‖f η‖ ^ 2 else 0) ≤
        (2 * d.toReal) * occupation d Y f := by
    rw [Finset.sum_comm]
    unfold occupation
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun η _ => ?_
    have h1 : (∑ e ∈ bonds d L Y, if η e.1 = none then ‖f η‖ ^ 2 else 0) =
        ((∑ e ∈ bonds d L Y, if η e.1 = none then (1 : ℝ) else 0)) * ‖f η‖ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    rw [h1, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    unfold bonds
    rw [Finset.sum_filter, Finset.sum_product]
    have hrow : ∀ x ∈ Y,
        (∑ y ∈ Y, if (torusGraph d.toNat L).Adj x y then
          (if η x = none then (1 : ℝ) else 0) else 0) ≤
        if x ∈ holes η then 2 * d.toReal else 0 := by
      intro x _
      by_cases hx : x ∈ holes η
      · have hx' : η x = none := Crossover.mem_holes.mp hx
        simp only [hx, hx', ite_true]
        calc
          (∑ y ∈ Y, if (torusGraph d.toNat L).Adj x y then (1 : ℝ) else 0)
              ≤ ∑ y : Sites d L, if (torusGraph d.toNat L).Adj x y then (1 : ℝ) else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Y)
                  (fun _ _ _ => by split_ifs <;> positivity)
          _ = ((Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y).card : ℝ) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ((2 * d.toNat : ℕ) : ℝ) := Nat.cast_le.mpr (torusGraph_degLe d.toNat L x)
          _ = 2 * d.toReal := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
      · have hx' : η x ≠ none := fun h => hx (Crossover.mem_holes.mpr h)
        simp [hx, hx']
    calc
      (∑ x ∈ Y, ∑ y ∈ Y, if (torusGraph d.toNat L).Adj x y then
          (if η x = none then (1 : ℝ) else 0) else 0)
          ≤ ∑ x ∈ Y, if x ∈ holes η then 2 * d.toReal else 0 := Finset.sum_le_sum hrow
      _ = (2 * d.toReal) * ((holes η ∩ Y).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 3
          ext x
          simp [and_comm]
  have hcoeff_nn : 0 ≤ readBondConst d δ τ₀ / ((l : ℝ) ^ (2 * d.toNat)) :=
    div_nonneg (readBondConst_nonneg d hδ τ₀) (by positivity)
  calc
    readBondConst d δ τ₀ / ((l : ℝ) ^ (2 * d.toNat)) *
        ∑ e ∈ bonds d L Y, ∑ η, (if η e.1 = none then ‖f η‖ ^ 2 else 0)
        ≤ readBondConst d δ τ₀ / ((l : ℝ) ^ (2 * d.toNat)) *
            ((2 * d.toReal) * occupation d Y f) :=
          mul_le_mul_of_nonneg_left hocc_le hcoeff_nn
    _ = (2 * d.toReal) * readBondConst d δ τ₀ / ((l : ℝ) ^ (2 * d.toNat)) * occupation d Y f := by
          ring

/-! ## Part 7: Dimension-2 modification omitting exchange readings (`P₀ = ∅`) -/

theorem lemma_8_2_omitted_readings_spin_bond_eq (d : Dim) (L : ℕ) [NeZero L]
    (τ₀ : ℝ) (sg : Sites d L → Sites d L → ℝ)
    (f : Finset (Sites d L) → Cfg (Sites d L) → ℂ)
    (Xhat : Finset (Sites d L)) (x y : Sites d L) :
    ∑ s : ReadOutcome d L τ₀ ∅,
        sqn (amp sg (readSpinState d L τ₀ ∅ s f) Xhat y -
          spinSwapOp y x *ᵥ amp sg (readSpinState d L τ₀ ∅ s f) Xhat x) =
      sqn (amp sg f Xhat y - spinSwapOp y x *ᵥ amp sg f Xhat x) := by
  rw [Fintype.sum_unique]
  simp [amp_readSpinState, readSpinOp_empty]

theorem lemma_8_2_omitted_readings_kinetic_eq (d : Dim) {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (τ₀ : ℝ) (Y : Finset (Sites d L)) (f : TJConf (Sites d L) → H) :
    ∑ s : ReadOutcome d L τ₀ ∅, kinetic d Y (readWave d τ₀ ∅ s f) = kinetic d Y f ∧
    ∑ s : ReadOutcome d L τ₀ ∅, singlets d Y (readWave d τ₀ ∅ s f) = singlets d Y f ∧
    ∑ s : ReadOutcome d L τ₀ ∅, occupation d Y (readWave d τ₀ ∅ s f) = occupation d Y f := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Fintype.sum_unique, readWave_empty]

/-! ## Part 8: Joint exchange readings and coherent spin labels `σ = (s, ω)` -/

/-- Jointly read and labeled spin state `f_{s, ω}(X)` obtained by first reading the finite-cell
exchange energies on `P₀` (`f_s`) and then projecting onto the partial-region coherent spin
labels `ω` on `cellsE` (equation (8.2)). -/
def readLabeledSpinState (d : Dim) (L : ℕ) [NeZero L] (τ₀ : ℝ)
    (P₀ cellsE : Finset (Finset (Sites d L)))
    (s : ReadOutcome d L τ₀ P₀) (ω : ↥cellsE → Label (Sites d L))
    (f : Finset (Sites d L) → Cfg (Sites d L) → ℂ) (X : Finset (Sites d L)) :
    Cfg (Sites d L) → ℂ :=
  partialLabelVec cellsE X ω (readSpinState d L τ₀ P₀ s f X)

/-- **Lemma 8.2 + Section 8.3 (Joint exchange-reading and coherent-spin-label norm identity):**
`∑_s ∫ ‖f_{s, ω}(X)‖² dω = ‖f⁰(X)‖²` in both dimensions `d = 2` and `d = 3`. -/
theorem lemma_8_2_joint_labeled_norm_eq (d : Dim) (L : ℕ) [NeZero L]
    {τ₀ : ℝ} (hτ : 0 < τ₀)
    {P₀ cellsE : Finset (Finset (Sites d L))}
    (hP₀ : (P₀ : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (hcellsE : (cellsE : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (f : Finset (Sites d L) → Cfg (Sites d L) → ℂ) (X : Finset (Sites d L)) :
    ∑ s : ReadOutcome d L τ₀ P₀,
        (∫ ω, sqn (readLabeledSpinState d L τ₀ P₀ cellsE s ω f X)
          ∂partialLabelMeasure (Sites d L) cellsE) =
      sqn (f X) := by
  unfold readLabeledSpinState
  simp_rw [integral_sqn_partialLabelVec cellsE hcellsE X]
  exact lemma_8_2_spin_norm_eq d L hτ hP₀ f X

/-- **Lemma 8.2 + Section 8.3 (Labeled bond-difference projection perturbation bound):**
Summing over exchange readings `s` and integrating over partial-region coherent spin labels `ω`
of the bond difference `f_s(X̂; y) - U_{yx} f_s(X̂; x)` (the first splitting term in Lemma 8.4)
satisfies the quadratic perturbation bound `(1 + δ) ‖f⁰(X̂; y) - U_{yx} f⁰(X̂; x)‖² + C_{d,δ,τ₀} l⁻²ᵈ ‖f⁰(X̂; x)‖²`. -/
theorem lemma_8_2_labeled_bond_proj_le (d : Dim) (L : ℕ) [NeZero L]
    {τ₀ δ : ℝ} (hτ : 0 < τ₀) (hδ : 0 < δ)
    {P₀ cellsE : Finset (Finset (Sites d L))}
    (hP₀ : (P₀ : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (hcellsE : (cellsE : Set (Finset (Sites d L))).PairwiseDisjoint id)
    {l : ℕ} (hl : 1 ≤ l) (hcard : ∀ D ∈ P₀, l ^ d.toNat ≤ D.card)
    (sg : Sites d L → Sites d L → ℝ)
    (f : Finset (Sites d L) → Cfg (Sites d L) → ℂ)
    (Xhat : Finset (Sites d L)) (x y : Sites d L) :
    ∑ s : ReadOutcome d L τ₀ P₀,
        (∫ ω, sqn (partialLabelVec cellsE (insert y Xhat) ω
            (amp sg (readSpinState d L τ₀ P₀ s f) Xhat y -
              spinSwapOp y x *ᵥ amp sg (readSpinState d L τ₀ P₀ s f) Xhat x))
          ∂partialLabelMeasure (Sites d L) cellsE) ≤
      (1 + δ) * sqn (amp sg f Xhat y - spinSwapOp y x *ᵥ amp sg f Xhat x) +
        readBondConst d δ τ₀ / ((l : ℝ) ^ (2 * d.toNat)) * sqn (amp sg f Xhat x) := by
  simp_rw [integral_sqn_partialLabelVec cellsE hcellsE (insert y Xhat)]
  exact lemma_8_2_spin_bond_le d L hτ hδ hP₀ hl hcard sg f Xhat x y

end WeakExchange.Reading
