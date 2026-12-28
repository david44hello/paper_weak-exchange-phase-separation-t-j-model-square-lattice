-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TruncatedPairMatrix
import Mathlib

/-!
# Section 15.3 one-body collar matrix construction, Loewner cap, and energy decomposition

Constructs the matrix-level one-body replacement `r : Pair d L` of Section 15.3 on `(ℤ / Lℤ)^d`:
* spin-line support of `p.F` (`siteP_mulVec_row`, `rankOneProj_mulVec_row`),
* sub-Markov averaging kernel lift `scalarLift E S` (instantiated by `Whitney.whitneyKernel`)
  and its operator contraction `1 - (scalarLift E S) (scalarLift E S)ᴴ ≥ 0`,
* Section 10 Bloch radial contraction `blochContraction ϑ N` and its universal Lipschitz bound,
* the retained-hole matrix operator `collarOpA = χ_S (1_I + φ M 𝒮 1_E)` and combined density
  `newDensity = (A * p.F) (A * p.F)ᴴ + patchedSeaKernel ...`,
* the positive-contraction Loewner cap `0 ≤ newDensity ≤ spinProjection newOmega newSpinor`
  preserving `p.Ω ∩ I` and `p.χ` throughout `I` (even off `p.Ω` and where `χ_S = 0`),
* `Pair.preserves` on `I`, `Pair.joinsSea` on `away d (5 * w * R) I`, and the direct
  `excess` / `qbar` decomposition into the interior truncated excess `(p.truncateKeep χ_S).excess`,
  the exterior shifted differences of `A * p.F`, the sea gradient cost, and the finite-torus
  sea bulk defect.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace TruncatedPair

open HubbardCoexistence HubbardFerro HubbardSurface
open HubbardTexture (sq2 IsProj)
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-! ## Section 1: Spin-line support of `p.F` and positivity of `spinProjection` -/

section SpinSupport

variable {d : Dim} {L : ℕ} [NeZero L]

lemma spinProjection_posSemidef (Ω : Finset (Sites d L)) {χ : Sites d L → Spinor}
    (hχ : ∀ x, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) :
    (spinProjection (d := d) Ω χ).PosSemidef := by
  let P := spinProjection (d := d) Ω χ
  have hPP : P * Pᴴ = P := by
    dsimp only [P]
    rw [spinProjection_eq_siteBlock, siteBlock_conjTranspose, siteBlock_mul]
    congr 1
    funext x
    by_cases hx : x ∈ Ω
    · simp [hx, rankOneProj_conjTranspose_eq, rankOneProj_mul_self_eq (hχ x)]
    · simp [hx]
  change P.PosSemidef
  rw [← hPP]
  exact Matrix.posSemidef_self_mul_conjTranspose P

/-- Every row spinor `i ↦ p.F (x, i) k` of `p : Pair d L` lies in the range of `p.siteP x`. -/
theorem siteP_mulVec_row (p : Pair d L) (x : Sites d L) (k : Orb d L) :
    p.siteP x *ᵥ (fun i => p.F (x, i) k) = fun i => p.F (x, i) k := by
  let Qx : Matrix (Fin 2) (Fin 2) ℂ := 1 - p.siteP x
  have hQx_herm : Qxᴴ = Qx := by
    dsimp only [Qx, Pair.siteP]
    by_cases hx : x ∈ p.Ω
    · simp [hx, rankOneProj_conjTranspose_eq]
    · simp [hx]
  have hQx_ann : Qx * p.siteP x = 0 := by
    dsimp only [Qx, Pair.siteP]
    by_cases hx : x ∈ p.Ω
    · simp only [hx, ↓reduceIte, sub_mul, one_mul, rankOneProj_mul_self_eq (p.unit x), sub_self]
    · simp [hx]
  let B : Kernel d L := siteBlock (fun z => if z = x then Qx else 0)
  have hBPB : B * spinProjection (d := d) p.Ω p.χ * Bᴴ = 0 := by
    have hP : spinProjection (d := d) p.Ω p.χ = siteBlock p.siteP := by
      rw [spinProjection_eq_siteBlock]
      rfl
    rw [hP, siteBlock_conjTranspose, siteBlock_mul, siteBlock_mul, ← siteBlock_zero]
    congr 1
    funext z
    by_cases hz : z = x
    · subst hz
      simp [hQx_herm, hQx_ann]
    · simp [hz]
  have hpsd := p.cap.mul_mul_conjTranspose_same B
  rw [Matrix.mul_sub, Matrix.sub_mul, hBPB, zero_sub] at hpsd
  have hBF_zero : ∀ i : Fin 2, (B * p.F) (x, i) k = 0 := by
    intro i
    have hdiag := (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := (x, i)))).1
    have hentry : (-(B * (p.F * p.Fᴴ) * Bᴴ) (x, i) (x, i)).re =
        -∑ m : Orb d L, ‖(B * p.F) (x, i) m‖ ^ 2 := by
      have hmul : B * (p.F * p.Fᴴ) * Bᴴ = (B * p.F) * (B * p.F)ᴴ := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hmul, Matrix.mul_apply, Complex.neg_re, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Matrix.neg_apply, hentry] at hdiag
    have hle : ‖(B * p.F) (x, i) k‖ ^ 2 ≤ ∑ m : Orb d L, ‖(B * p.F) (x, i) m‖ ^ 2 :=
      Finset.single_le_sum (f := fun m => ‖(B * p.F) (x, i) m‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    have h0 : ‖(B * p.F) (x, i) k‖ = 0 := by nlinarith [norm_nonneg ((B * p.F) (x, i) k)]
    exact norm_eq_zero.mp h0
  funext i
  have hi := hBF_zero i
  have hBF_eval : (B * p.F) (x, i) k =
      p.F (x, i) k - (p.siteP x *ᵥ (fun j => p.F (x, j) k)) i := by
    simp only [B, siteBlock, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, Qx, Matrix.sub_apply, Matrix.one_apply, sub_mul,
        Finset.sum_sub_distrib, Matrix.mulVec, dotProduct]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
    · intro z _ hzx
      exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hzx]
    · intro hm; exact (hm (Finset.mem_univ x)).elim
  rw [hBF_eval, sub_eq_zero] at hi
  exact hi.symm

lemma row_eq_zero_of_notMem (p : Pair d L) {x : Sites d L} (hx : x ∉ p.Ω)
    (i : Fin 2) (k : Orb d L) :
    p.F (x, i) k = 0 := by
  have h := congrFun (siteP_mulVec_row p x k) i
  simpa [Pair.siteP, hx] using h.symm

lemma rankOneProj_mulVec_row (p : Pair d L) (x : Sites d L) (k : Orb d L) :
    rankOneProj (p.χ x) *ᵥ (fun i => p.F (x, i) k) = fun i => p.F (x, i) k := by
  by_cases hx : x ∈ p.Ω
  · have h := siteP_mulVec_row p x k
    simpa [Pair.siteP, hx] using h
  · have hz : (fun i => p.F (x, i) k) = 0 := funext fun i => row_eq_zero_of_notMem p hx i k
    simp [hz]

end SpinSupport

/-! ## Section 2: Sub-Markov averaging kernel lift and `ℓ²` operator contraction -/

section SubMarkovKernel

variable {d : Dim} {L : ℕ}

/-- Symmetric nonnegative sub-Markov kernel supported on `E ⊆ Sites d L`. -/
structure IsSubMarkovKernel (E : Finset (Sites d L))
    (S : Sites d L → Sites d L → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ S x y
  symm : ∀ x y, S x y = S y x
  zero_left : ∀ x, x ∉ E → ∀ y, S x y = 0
  row_sum_le_one : ∀ x ∈ E, ∑ y ∈ E, S x y ≤ 1

/-- Boundary identity property of `S` at site `x ∈ E`. -/
def IsKernelIdentityAt [DecidableEq (Sites d L)] (E : Finset (Sites d L))
    (S : Sites d L → Sites d L → ℝ) (x : Sites d L) : Prop :=
  x ∈ E ∧ ∀ y ∈ E, S x y = if y = x then 1 else 0

/-- `Whitney.whitneyKernel` is a symmetric sub-Markov kernel on `E` whenever `2^kc ∣ L`. -/
theorem whitneyKernel_isSubMarkovKernel [NeZero L] {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (ς : ℝ) (E : Finset (Sites d L)) :
    IsSubMarkovKernel E (Whitney.whitneyKernel d L ς kc E) where
  nonneg := Whitney.whitneyKernel_nonneg ς kc E
  symm := Whitney.whitneyKernel_comm ς kc E
  zero_left := fun _ hx y => Whitney.whitneyKernel_eq_zero_of_notMem_left hx y
  row_sum_le_one := fun _ hx => (Whitney.sum_whitneyKernel_eq_one hL hx).le

/-- `Whitney.whitneyKernel` satisfies `IsKernelIdentityAt` wherever `r(x) < ς⁻¹`. -/
theorem whitneyKernel_isIdentityAt [NeZero L] {ς : ℝ} (hς : 0 < ς) (kc : ℕ)
    {E : Finset (Sites d L)} (hI : Eᶜ.Nonempty) {x : Sites d L} (hx : x ∈ E)
    (hr : (Whitney.torusDist Eᶜ x : ℝ) < ς⁻¹) :
    IsKernelIdentityAt E (Whitney.whitneyKernel d L ς kc E) x := by
  refine ⟨hx, fun y hy => ?_⟩
  have h := Whitney.whitneyS_eq_self_of_dist_lt_inv (kc := kc) hς hI hx hr
    (fun z => if z = y then (1 : ℝ) else 0)
  rw [Whitney.whitneyS_eq_sum_kernel] at h
  simpa [mul_ite, hy, eq_comm] using h

/-- Spin-diagonal lift of a scalar kernel `S` on `E` to `Kernel d L`. -/
def scalarLift [DecidableEq (Sites d L)] (E : Finset (Sites d L))
    (S : Sites d L → Sites d L → ℝ) : Kernel d L :=
  Matrix.of fun p q => if p.1 ∈ E ∧ q.1 ∈ E ∧ p.2 = q.2 then (S p.1 q.1 : ℂ) else 0

lemma scalarLift_conjTranspose [DecidableEq (Sites d L)] {E : Finset (Sites d L)}
    {S : Sites d L → Sites d L → ℝ} (hS : IsSubMarkovKernel E S) :
    (scalarLift E S)ᴴ = scalarLift E S := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [scalarLift, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def]
  by_cases h : y ∈ E ∧ x ∈ E ∧ j = i
  · have h' : x ∈ E ∧ y ∈ E ∧ i = j := ⟨h.2.1, h.1, h.2.2.symm⟩
    rw [ite_eq_left h, ite_eq_left h', Complex.conj_ofReal, hS.symm y x]
  · have h' : ¬(x ∈ E ∧ y ∈ E ∧ i = j) := fun ⟨hx, hy, hij⟩ => h ⟨hy, hx, hij.symm⟩
    rw [ite_eq_right h, ite_eq_right h', map_zero]

lemma scalarLift_mul_spinProjection_eq_zero [NeZero L]
    (E Ω₀ : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (χ : Sites d L → Spinor) (hdisj : Disjoint E Ω₀) :
    scalarLift E S * spinProjection (d := d) Ω₀ χ = 0 := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [Matrix.mul_apply, Matrix.zero_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun k _ => ?_
  by_cases hzE : z ∈ E
  · have hzΩ : z ∉ Ω₀ := Finset.disjoint_left.mp hdisj hzE
    simp [spinProjection, hzΩ]
  · simp [scalarLift, hzE]

lemma scalarLift_mul_compl_multiplier [NeZero L]
    (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ) :
    scalarLift E S * Pair.multiplier d L (fun x => if x ∈ E then (1 : ℝ) else 0) =
      scalarLift E S := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [Pair.multiplier, Matrix.mul_diagonal, scalarLift, Matrix.of_apply]
  by_cases hy : y ∈ E <;> simp [hy]

private lemma subMarkov_weighted_sq_le {α : Type*} (T : Finset α) (w a : α → ℝ)
    (hw : ∀ y ∈ T, 0 ≤ w y) :
    (∑ y ∈ T, w y * a y) ^ 2 ≤ (∑ y ∈ T, w y) * ∑ y ∈ T, w y * (a y) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T
    (fun y => Real.sqrt (w y)) (fun y => Real.sqrt (w y) * a y)
  have h1 : (∑ y ∈ T, Real.sqrt (w y) * (Real.sqrt (w y) * a y)) = ∑ y ∈ T, w y * a y :=
    Finset.sum_congr rfl fun y hy => by
      rw [← mul_assoc, ← sq, Real.sq_sqrt (hw y hy)]
  have h2 : (∑ y ∈ T, Real.sqrt (w y) ^ 2) = ∑ y ∈ T, w y :=
    Finset.sum_congr rfl fun y hy => Real.sq_sqrt (hw y hy)
  have h3 : (∑ y ∈ T, (Real.sqrt (w y) * a y) ^ 2) = ∑ y ∈ T, w y * (a y) ^ 2 :=
    Finset.sum_congr rfl fun y hy => by rw [mul_pow, Real.sq_sqrt (hw y hy)]
  rwa [h1, h2, h3] at hcs

/-- `1 - (scalarLift E S) * (scalarLift E S)ᴴ` is positive semidefinite for any sub-Markov `S`. -/
theorem one_sub_scalarLift_sq_posSemidef [NeZero L] {E : Finset (Sites d L)}
    {S : Sites d L → Sites d L → ℝ} (hS : IsSubMarkovKernel E S) :
    ((1 : Kernel d L) - scalarLift E S * (scalarLift E S)ᴴ).PosSemidef := by
  let A : Kernel d L := scalarLift E S
  have hAherm : Aᴴ = A := scalarLift_conjTranspose hS
  have hM_herm : ((1 : Kernel d L) - A * Aᴴ).IsHermitian :=
    Matrix.isHermitian_one.sub (Matrix.isHermitian_mul_conjTranspose_self A)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun v => ?_
  have hdot : star v ⬝ᵥ (((1 : Kernel d L) - A * Aᴴ) *ᵥ v) =
      (((∑ p : Orb d L, ‖v p‖ ^ 2) - (∑ p : Orb d L, ‖(A *ᵥ v) p‖ ^ 2) : ℝ) : ℂ) := by
    have hnorm_dot : ∀ u : Orb d L → ℂ,
        star u ⬝ᵥ u = ((∑ p : Orb d L, ‖u p‖ ^ 2 : ℝ) : ℂ) := by
      intro u
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    have hAA : star v ⬝ᵥ ((A * Aᴴ) *ᵥ v) = star (Aᴴ *ᵥ v) ⬝ᵥ (Aᴴ *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      congr 1
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hAA, hAherm,
      hnorm_dot v, hnorm_dot (A *ᵥ v), Complex.ofReal_sub]
  rw [hdot, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨sub_nonneg.mpr ?_, rfl⟩
  simp only [Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have hE_eval : ∀ x : Sites d L,
      (A *ᵥ v) (x, i) = if x ∈ E then ∑ y ∈ E, (S x y : ℂ) * v (y, i) else 0 := by
    intro x
    simp only [A, scalarLift, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
    by_cases hx : x ∈ E
    · rw [ite_eq_left hx, ← Finset.sum_subset (Finset.subset_univ E)]
      · refine Finset.sum_congr rfl fun y hy => ?_
        rw [Finset.sum_eq_single i]
        · simp [hx, hy]
        · intro j _ hji; simp [Ne.symm hji]
        · intro hm; exact (hm (Finset.mem_univ i)).elim
      · intro y _ hyE
        exact Finset.sum_eq_zero fun j _ => by simp [hyE]
    · rw [ite_eq_right hx]
      exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun j _ => by simp [hx]
  have hpt : ∀ x ∈ E, ‖(A *ᵥ v) (x, i)‖ ^ 2 ≤ ∑ y ∈ E, S x y * ‖v (y, i)‖ ^ 2 := by
    intro x hx
    rw [hE_eval x, ite_eq_left hx]
    have h1 : ‖∑ y ∈ E, (S x y : ℂ) * v (y, i)‖ ≤ ∑ y ∈ E, S x y * ‖v (y, i)‖ := by
      refine (norm_sum_le E _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS.nonneg x y)]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    refine (subMarkov_weighted_sq_le E (S x) (fun y => ‖v (y, i)‖)
      (fun y _ => hS.nonneg x y)).trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hS.row_sum_le_one x hx)
      (Finset.sum_nonneg fun y _ => mul_nonneg (hS.nonneg x y) (sq_nonneg _))
  have hsum_split : (∑ x : Sites d L, ‖(A *ᵥ v) (x, i)‖ ^ 2) =
      ∑ x ∈ E, ‖(A *ᵥ v) (x, i)‖ ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ E) fun x _ hx => ?_).symm
    rw [hE_eval x, ite_eq_right hx, norm_zero, sq, zero_mul]
  rw [hsum_split]
  calc (∑ x ∈ E, ‖(A *ᵥ v) (x, i)‖ ^ 2)
      ≤ ∑ x ∈ E, ∑ y ∈ E, S x y * ‖v (y, i)‖ ^ 2 := Finset.sum_le_sum hpt
    _ = ∑ y ∈ E, (∑ x ∈ E, S y x) * ‖v (y, i)‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [hS.symm x y]
    _ ≤ ∑ y ∈ E, ‖v (y, i)‖ ^ 2 :=
        Finset.sum_le_sum fun y hy => by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (hS.row_sum_le_one y hy) (sq_nonneg _)
    _ ≤ ∑ y : Sites d L, ‖v (y, i)‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) (fun _ _ _ => sq_nonneg _)

end SubMarkovKernel

/-! ## Section 3: Section 10 Bloch radial contraction `blochContraction` -/

section BlochContraction

/-- Euclidean norm on `ℝ³` (`Fin 3 → ℝ`). -/
def euclidNorm3 (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ a : Fin 3, (v a) ^ 2)

lemma euclidNorm3_nonneg (v : Fin 3 → ℝ) : 0 ≤ euclidNorm3 v :=
  Real.sqrt_nonneg _

lemma euclidNorm3_sq (v : Fin 3 → ℝ) :
    (euclidNorm3 v) ^ 2 = ∑ a : Fin 3, (v a) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma euclidNorm3_blochVec_of_unit {χ : Spinor} (hχ : sq2 χ = 1) :
    euclidNorm3 (blochVec χ) = 1 := by
  unfold euclidNorm3
  rw [blochVec_norm_sq, hχ, one_pow, Real.sqrt_one]

lemma abs_euclidNorm3_sub_le (v₁ v₂ : Fin 3 → ℝ) :
    |euclidNorm3 v₁ - euclidNorm3 v₂| ≤ euclidNorm3 (v₁ - v₂) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) v₁ v₂
  have htri : (euclidNorm3 v₁ - euclidNorm3 v₂) ^ 2 ≤ (euclidNorm3 (v₁ - v₂)) ^ 2 := by
    rw [euclidNorm3_sq (v₁ - v₂)]
    simp only [Pi.sub_apply]
    have hdot : 2 * (∑ a : Fin 3, v₁ a * v₂ a) ≤ 2 * (euclidNorm3 v₁ * euclidNorm3 v₂) := by
      by_cases hneg : ∑ a : Fin 3, v₁ a * v₂ a ≤ 0
      · have hnn : 0 ≤ euclidNorm3 v₁ * euclidNorm3 v₂ :=
          mul_nonneg (euclidNorm3_nonneg v₁) (euclidNorm3_nonneg v₂)
        linarith
      · push Not at hneg
        have hsq : (∑ a : Fin 3, v₁ a * v₂ a) ^ 2 ≤ (euclidNorm3 v₁ * euclidNorm3 v₂) ^ 2 := by
          rw [mul_pow, euclidNorm3_sq, euclidNorm3_sq]
          exact hcs
        have hle := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq hneg.le,
          Real.sqrt_sq (mul_nonneg (euclidNorm3_nonneg v₁) (euclidNorm3_nonneg v₂))] at hle
        linarith
    have hexp : (∑ a : Fin 3, (v₁ a - v₂ a) ^ 2) =
        (∑ a : Fin 3, (v₁ a) ^ 2) + (∑ a : Fin 3, (v₂ a) ^ 2) -
          2 * (∑ a : Fin 3, v₁ a * v₂ a) := by
      simp only [Fin.sum_univ_three]
      ring
    rw [hexp]
    have h1 := euclidNorm3_sq v₁
    have h2 := euclidNorm3_sq v₂
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt htri
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (euclidNorm3_nonneg _)] at hsqrt

/-- Section 10 radial Bloch cutoff specification: values in `[0, 1]`, vanishes on `(-∞, 1/2]`,
equals `1` on `[3/4, ∞)`, and is `Lϑ`-Lipschitz. -/
structure IsRadialCutoff (ϑ : ℝ → ℝ) (Lϑ : ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ ϑ t
  le_one : ∀ t, ϑ t ≤ 1
  zero_of_le_half : ∀ t, t ≤ 1 / 2 → ϑ t = 0
  one_of_three_quarters_le : ∀ t, 3 / 4 ≤ t → ϑ t = 1
  lip : ∀ t₁ t₂, |ϑ t₁ - ϑ t₂| ≤ Lϑ * |t₁ - t₂|

/-- Concrete piecewise-linear radial cutoff `min(1, max(0, 4t - 2))` with Lipschitz constant `4`. -/
def radialCutoff (t : ℝ) : ℝ :=
  min 1 (max 0 (4 * t - 2))

theorem isRadialCutoff_radialCutoff : IsRadialCutoff radialCutoff 4 where
  nonneg t := le_min zero_le_one (le_max_left 0 _)
  le_one t := min_le_left 1 _
  zero_of_le_half t ht := by
    unfold radialCutoff
    rw [max_eq_left (by linarith), min_eq_right zero_le_one]
  one_of_three_quarters_le t ht := by
    unfold radialCutoff
    have h1 : (1 : ℝ) ≤ 4 * t - 2 := by linarith
    rw [max_eq_right (zero_le_one.trans h1), min_eq_left h1]
  lip t₁ t₂ := by
    have haux : ∀ a b : ℝ, min 1 (max 0 a) - min 1 (max 0 b) ≤ |a - b| := by
      intro a b
      have hm : max 0 a ≤ max 0 b + |a - b| :=
        max_le (by linarith [le_max_left (0 : ℝ) b, abs_nonneg (a - b)])
          (by linarith [le_max_right (0 : ℝ) b, le_abs_self (a - b)])
      rcases le_total (1 : ℝ) (max 0 b) with hb | hb
      · rw [min_eq_left hb]
        linarith [min_le_left (1 : ℝ) (max 0 a), abs_nonneg (a - b)]
      · rw [min_eq_right hb]
        linarith [(min_le_right (1 : ℝ) (max 0 a)).trans hm]
    have h1 : |radialCutoff t₁ - radialCutoff t₂| ≤ |(4 * t₁ - 2) - (4 * t₂ - 2)| := by
      rw [abs_le]
      refine ⟨?_, haux _ _⟩
      have h2 := haux (4 * t₂ - 2) (4 * t₁ - 2)
      rw [abs_sub_comm] at h2
      unfold radialCutoff
      linarith
    refine h1.trans (le_of_eq ?_)
    have heq : (4 * t₁ - 2) - (4 * t₂ - 2) = 4 * (t₁ - t₂) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]

lemma unitVec3_norm_sq {v : Fin 3 → ℝ} (hv : 0 < euclidNorm3 v) :
    ∑ a : Fin 3, (((euclidNorm3 v)⁻¹ • v) a) ^ 2 = 1 := by
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← euclidNorm3_sq]
  rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hv.ne')]

/-- The `2 × 2` Bloch contraction matrix `M(v) = ϑ(|v|) P(v / |v|)` of Section 10 / 15.2. -/
def blochContraction (ϑ : ℝ → ℝ) (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if euclidNorm3 v ≤ 1 / 2 then 0
  else ((ϑ (euclidNorm3 v) : ℝ) : ℂ) • blochProj ((euclidNorm3 v)⁻¹ • v)

lemma blochContraction_eq_smul_rankOneProj {ϑ : ℝ → ℝ} {Lϑ : ℝ}
    (hϑ : IsRadialCutoff ϑ Lϑ) (v : Fin 3 → ℝ) {ξ : Spinor} (hξ : sq2 ξ = 1)
    (hdir : 1 / 2 < euclidNorm3 v → blochVec ξ = (euclidNorm3 v)⁻¹ • v) :
    blochContraction ϑ v = ((ϑ (euclidNorm3 v) : ℝ) : ℂ) • rankOneProj ξ := by
  unfold blochContraction
  by_cases hv : euclidNorm3 v ≤ 1 / 2
  · rw [ite_eq_left hv, hϑ.zero_of_le_half _ hv, Complex.ofReal_zero, zero_smul]
  · push Not at hv
    rw [ite_eq_right (not_le.mpr hv), rankOneProj_eq_blochProj hξ, hdir hv]

lemma blochContraction_conjTranspose (ϑ : ℝ → ℝ) (v : Fin 3 → ℝ) :
    (blochContraction ϑ v)ᴴ = blochContraction ϑ v := by
  unfold blochContraction
  by_cases hv : euclidNorm3 v ≤ 1 / 2
  · rw [ite_eq_left hv, Matrix.conjTranspose_zero]
  · rw [ite_eq_right hv, Matrix.conjTranspose_smul, RCLike.star_def,
      Complex.conj_ofReal, blochProj_conjTranspose]

lemma blochContraction_mul_conjTranspose {ϑ : ℝ → ℝ} {Lϑ : ℝ}
    (hϑ : IsRadialCutoff ϑ Lϑ) (v : Fin 3 → ℝ) {ξ : Spinor} (hξ : sq2 ξ = 1)
    (hdir : 1 / 2 < euclidNorm3 v → blochVec ξ = (euclidNorm3 v)⁻¹ • v) :
    blochContraction ϑ v * (blochContraction ϑ v)ᴴ =
      (((ϑ (euclidNorm3 v)) ^ 2 : ℝ) : ℂ) • rankOneProj ξ := by
  rw [blochContraction_eq_smul_rankOneProj hϑ v hξ hdir, Matrix.conjTranspose_smul,
    RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
    rankOneProj_conjTranspose_eq, rankOneProj_mul_self_eq hξ, smul_smul,
    ← Complex.ofReal_mul, ← sq]

lemma blochContraction_of_unit_spinor {ϑ : ℝ → ℝ} {Lϑ : ℝ}
    (hϑ : IsRadialCutoff ϑ Lϑ) {χ : Spinor} (hχ : sq2 χ = 1) :
    blochContraction ϑ (blochVec χ) = rankOneProj χ := by
  have hnorm : euclidNorm3 (blochVec χ) = 1 := euclidNorm3_blochVec_of_unit hχ
  rw [blochContraction_eq_smul_rankOneProj hϑ (blochVec χ) hχ
    (fun _ => by rw [hnorm, inv_one, one_smul])]
  rw [hnorm, hϑ.one_of_three_quarters_le 1 (by norm_num), Complex.ofReal_one, one_smul]

end BlochContraction

/-! ## Section 4: Section 15.3 collar matrix operator `A`, cap `0 ≤ Γ^{new} ≤ P^{new}`, and `Pair` -/

section CollarOperator

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Smoothed Bloch vector field `N(x) = ∑_{y ∈ E} S(x, y) blochVec(χ(y))`. -/
def smoothedBloch (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (χ : Sites d L → Spinor) (x : Sites d L) : Fin 3 → ℝ :=
  fun a => ∑ y ∈ E, S x y * blochVec (χ y) a

/-- Smoothed spinor column `(𝒮 F_k)(x) = ∑_{y ∈ E} S(x, y) F(y, ·)_k`. -/
def smoothedCol (E : Finset (Sites d L)) (S : Sites d L → Sites d L → ℝ)
    (p : Pair d L) (k : Orb d L) (x : Sites d L) : Spinor :=
  fun i => ∑ y ∈ E, (S x y : ℂ) * p.F (y, i) k

omit [NeZero L] in
lemma smoothedBloch_of_identityAt {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ}
    (χ : Sites d L → Spinor) {x : Sites d L} (hid : IsKernelIdentityAt E S x) :
    smoothedBloch E S χ x = blochVec (χ x) := by
  funext a
  unfold smoothedBloch
  have hcongr : (∑ y ∈ E, S x y * blochVec (χ y) a) =
      ∑ y ∈ E, (if y = x then (1 : ℝ) else 0) * blochVec (χ y) a :=
    Finset.sum_congr rfl fun y hy => by rw [hid.2 y hy]
  rw [hcongr]
  simp [hid.1]

lemma smoothedCol_of_identityAt {E : Finset (Sites d L)} {S : Sites d L → Sites d L → ℝ}
    (p : Pair d L) (k : Orb d L) {x : Sites d L} (hid : IsKernelIdentityAt E S x) :
    smoothedCol E S p k x = fun i => p.F (x, i) k := by
  funext i
  unfold smoothedCol
  have hcongr : (∑ y ∈ E, (S x y : ℂ) * p.F (y, i) k) =
      ∑ y ∈ E, if y = x then p.F (y, i) k else 0 :=
    Finset.sum_congr rfl fun y hy => by
      rw [hid.2 y hy]
      by_cases hyx : y = x <;> simp [hyx]
  rw [hcongr, Finset.sum_ite_eq' E x, ite_eq_left hid.1]

/-- Interior diagonal operator `A_I = χ_S 1_I` on `Kernel d L`. -/
def interiorOpA (I : Region d L) (χ_S : Sites d L → ℝ) : Kernel d L :=
  Pair.multiplier d L (fun x => if x ∈ I then χ_S x else 0)

/-- Exterior site-diagonal contraction `χ_S(x) φ(x) M(N(x)) 1_{Iᶜ}(x)` on `Kernel d L`. -/
def exteriorSiteMat (ϑ : ℝ → ℝ) (I : Region d L) (S : Sites d L → Sites d L → ℝ)
    (χ_S φ : Sites d L → ℝ) (p : Pair d L) : Kernel d L :=
  siteBlock fun x =>
    if x ∈ Iᶜ then ((χ_S x * φ x : ℝ) : ℂ) • blochContraction ϑ (smoothedBloch Iᶜ S p.χ x)
    else 0

/-- Exterior operator `A_E = χ_S φ M 𝒮 1_{Iᶜ}` on `Kernel d L`. -/
def exteriorOpA (ϑ : ℝ → ℝ) (I : Region d L) (S : Sites d L → Sites d L → ℝ)
    (χ_S φ : Sites d L → ℝ) (p : Pair d L) : Kernel d L :=
  exteriorSiteMat ϑ I S χ_S φ p * scalarLift Iᶜ S

/-- Full Section 15.3 retained-hole operator `A = χ_S (1_I + φ M 𝒮 1_{Iᶜ})`. -/
def collarOpA (ϑ : ℝ → ℝ) (I : Region d L) (S : Sites d L → Sites d L → ℝ)
    (χ_S φ : Sites d L → ℝ) (p : Pair d L) : Kernel d L :=
  interiorOpA I χ_S + exteriorOpA ϑ I S χ_S φ p

/-- Retained-hole square factor `F̃ = A * p.F` on `Orb d L`. -/
def retainedFactor (ϑ : ℝ → ℝ) (I : Region d L) (S : Sites d L → Sites d L → ℝ)
    (χ_S φ : Sites d L → ℝ) (p : Pair d L) : Kernel d L :=
  collarOpA ϑ I S χ_S φ p * p.F

lemma retainedFactor_apply_of_mem_interior (ϑ : ℝ → ℝ) (I : Region d L)
    (S : Sites d L → Sites d L → ℝ) (χ_S φ : Sites d L → ℝ) (p : Pair d L)
    {x : Sites d L} (hx : x ∈ I) (i : Fin 2) (k : Orb d L) :
    retainedFactor ϑ I S χ_S φ p (x, i) k = (χ_S x : ℂ) * p.F (x, i) k := by
  have hxE : x ∉ Iᶜ := fun h => (Finset.mem_compl.mp h) hx
  unfold retainedFactor collarOpA
  rw [Matrix.add_mul, Matrix.add_apply]
  have hI : (interiorOpA I χ_S * p.F) (x, i) k = (χ_S x : ℂ) * p.F (x, i) k := by
    simp [interiorOpA, Pair.multiplier, Matrix.diagonal_mul, hx]
  have hE : (exteriorOpA ϑ I S χ_S φ p * p.F) (x, i) k = 0 := by
    unfold exteriorOpA
    rw [Matrix.mul_assoc]
    simp only [exteriorSiteMat, siteBlock, Matrix.mul_apply, Matrix.of_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hxz : x = z
    · subst hxz; simp [hxE]
    · simp [hxz]
  rw [hI, hE, add_zero]

lemma retainedFactor_apply_of_mem_exterior (ϑ : ℝ → ℝ) (I : Region d L)
    (S : Sites d L → Sites d L → ℝ) (χ_S φ : Sites d L → ℝ) (p : Pair d L)
    {x : Sites d L} (hx : x ∈ Iᶜ) (i : Fin 2) (k : Orb d L) :
    retainedFactor ϑ I S χ_S φ p (x, i) k =
      ((χ_S x * φ x : ℝ) : ℂ) *
        (blochContraction ϑ (smoothedBloch Iᶜ S p.χ x) *ᵥ smoothedCol Iᶜ S p k x) i := by
  have hxI : x ∉ I := Finset.mem_compl.mp hx
  unfold retainedFactor collarOpA
  rw [Matrix.add_mul, Matrix.add_apply]
  have hI : (interiorOpA I χ_S * p.F) (x, i) k = 0 := by
    simp [interiorOpA, Pair.multiplier, Matrix.diagonal_mul, hxI]
  have hSF : ∀ j : Fin 2,
      (scalarLift Iᶜ S * p.F) (x, j) k = smoothedCol Iᶜ S p k x j := by
    intro j
    simp only [scalarLift, smoothedCol, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [← Finset.sum_subset (Finset.subset_univ Iᶜ)]
    · refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.sum_eq_single j]
      · simp [hx, hy]
      · intro m _ hmj; simp [Ne.symm hmj]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    · intro y _ hyE
      exact Finset.sum_eq_zero fun m _ => by simp [hyE]
  have hE : (exteriorOpA ϑ I S χ_S φ p * p.F) (x, i) k =
      ((χ_S x * φ x : ℝ) : ℂ) *
        (blochContraction ϑ (smoothedBloch Iᶜ S p.χ x) *ᵥ smoothedCol Iᶜ S p k x) i := by
    let B : Kernel d L := scalarLift Iᶜ S * p.F
    have hmulB : exteriorOpA ϑ I S χ_S φ p * p.F = exteriorSiteMat ϑ I S χ_S φ p * B := by
      unfold exteriorOpA
      exact Matrix.mul_assoc _ _ _
    rw [hmulB, Matrix.mul_apply]
    simp only [exteriorSiteMat, siteBlock, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, hx, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        dsimp only [B]
        rw [hSF j, mul_assoc]
    · intro z _ hzx
      exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hzx]
    · intro hm; exact (hm (Finset.mem_univ x)).elim
  rw [hI, hE, zero_add]

/-- Near the boundary of `I` where `S` acts as the identity, `G(x) = F(x)`, so
`retainedFactor (x, i) k = (χ_S x * φ x) * p.F (x, i) k` on `Iᶜ` as well. -/
lemma retainedFactor_apply_of_identityAt {ϑ : ℝ → ℝ} {Lϑ : ℝ} (hϑ : IsRadialCutoff ϑ Lϑ)
    (I : Region d L) (S : Sites d L → Sites d L → ℝ) (χ_S φ : Sites d L → ℝ)
    (p : Pair d L) {x : Sites d L} (hid : IsKernelIdentityAt Iᶜ S x)
    (i : Fin 2) (k : Orb d L) :
    retainedFactor ϑ I S χ_S φ p (x, i) k =
      ((χ_S x * φ x : ℝ) : ℂ) * p.F (x, i) k := by
  rw [retainedFactor_apply_of_mem_exterior ϑ I S χ_S φ p hid.1 i k,
    smoothedBloch_of_identityAt p.χ hid, smoothedCol_of_identityAt p k hid,
    blochContraction_of_unit_spinor hϑ (p.unit x),
    congrFun (rankOneProj_mulVec_row p x k) i]

/-- Collar profile data on a fixed surface `I` for Section 15.3 (containing only the
collar weights, spinors, and sea partition of unity, with no energy conclusions). -/
structure CollarDatum {ι : Type*} (d : Dim) (L : ℕ) [NeZero L]
    (R w : ℝ) (I : Region d L) (ϑ : ℝ → ℝ) (S : Sites d L → Sites d L → ℝ)
    (p : Pair d L) where
  χ_S : Sites d L → ℝ
  hχ_S : ∀ x, χ_S x ∈ Set.Icc (0 : ℝ) 1
  hχ_S_away : ∀ x ∈ I, x ∈ away d (4 * R) Iᶜ → χ_S x = 1
  φ : Sites d L → ℝ
  ψ : Sites d L → ℝ
  hφ_nonneg : ∀ x, 0 ≤ φ x
  hψ_nonneg : ∀ x, 0 ≤ ψ x
  hψ_interior : ∀ x ∈ I, ψ x = 0
  hpart_le : ∀ x ∈ Iᶜ, (φ x) ^ 2 + (ψ x) ^ 2 ≤ 1
  Ω_E : Finset (Sites d L)
  hΩ_E_sub : Ω_E ⊆ Iᶜ
  hφ_supp : ∀ x ∈ Iᶜ, χ_S x * φ x * ϑ (euclidNorm3 (smoothedBloch Iᶜ S p.χ x)) ≠ 0 → x ∈ Ω_E
  hψ_supp : ∀ x, ψ x ≠ 0 → x ∈ Ω_E
  ξ_E : Sites d L → Spinor
  hξ_E_unit : ∀ x, ∑ i : Fin 2, ‖ξ_E x i‖ ^ 2 = 1
  hξ_E_dir : ∀ x ∈ Iᶜ, χ_S x * φ x ≠ 0 →
    1 / 2 < euclidNorm3 (smoothedBloch Iᶜ S p.χ x) →
    blochVec (ξ_E x) =
      (euclidNorm3 (smoothedBloch Iᶜ S p.χ x))⁻¹ • smoothedBloch Iᶜ S p.χ x
  K_patch : Finset ι
  θ : ι → Sites d L → ℝ
  χ_patch : ι → Sites d L → Spinor
  hθ_part : ∀ x, ψ x ≠ 0 → ∑ k ∈ K_patch, (θ k x) ^ 2 = 1
  hχ_patch_unit : ∀ k ∈ K_patch, ∀ x, ψ x * θ k x ≠ 0 → sq2 (χ_patch k x) = 1
  hχ_patch_align : ∀ k ∈ K_patch, ∀ x, ψ x * θ k x ≠ 0 →
    rankOneProj (χ_patch k x) = rankOneProj (ξ_E x)
  hχ_patch_lip : ∀ k ∈ K_patch, ∀ x y, ψ x * θ k x ≠ 0 → ψ y * θ k y ≠ 0 →
    sq2 (χ_patch k y - χ_patch k x) ≤
      (1 / 3 : ℝ) * ∑ b : Fin 3, (blochVec (ξ_E y) b - blochVec (ξ_E x) b) ^ 2
  χ₀ : Spinor
  hχ₀_unit : ∑ i : Fin 2, ‖χ₀ i‖ ^ 2 = 1
  k₀ : ι
  hk₀_mem : k₀ ∈ K_patch
  hsea_Ω : ∀ x ∈ away d (5 * w * R) I, x ∈ Ω_E
  hsea_proj : ∀ x ∈ away d (5 * w * R) I, rankOneProj (ξ_E x) = rankOneProj χ₀
  hsea_φ : ∀ x ∈ away d (5 * w * R) I, φ x = 0
  hsea_ψ : ∀ x ∈ away d (5 * w * R) I, ψ x = 1
  hsea_θ₀ : ∀ x ∈ away d (5 * w * R) I, θ k₀ x = 1
  hsea_χ₀ : ∀ x ∈ away d (5 * w * R) I, χ_patch k₀ x = χ₀

namespace CollarDatum

variable {ι : Type*} {R w : ℝ} {I : Region d L} {ϑ : ℝ → ℝ} {Lϑ : ℝ}
  {S : Sites d L → Sites d L → ℝ} {p : Pair d L}

/-- Combined support `Ω^{new} = (p.Ω ∩ I) ∪ Ω_E`. -/
def newOmega (C : CollarDatum (ι := ι) d L R w I ϑ S p) : Finset (Sites d L) :=
  (p.Ω ∩ I) ∪ C.Ω_E

/-- Combined spinor field `χ^{new}` agreeing exactly with `p.χ` throughout `I`. -/
def newSpinor (C : CollarDatum (ι := ι) d L R w I ϑ S p) (x : Sites d L) : Spinor :=
  if x ∈ I then p.χ x else C.ξ_E x

lemma newSpinor_unit (C : CollarDatum (ι := ι) d L R w I ϑ S p) (x : Sites d L) :
    ∑ i : Fin 2, ‖C.newSpinor x i‖ ^ 2 = 1 := by
  unfold newSpinor
  by_cases hx : x ∈ I
  · simp [hx, p.unit x]
  · simp [hx, C.hξ_E_unit x]

/-- Retained-hole square factor `F̃ = A * p.F` associated with `C`. -/
def factorTilde (C : CollarDatum (ι := ι) d L R w I ϑ S p) : Kernel d L :=
  retainedFactor ϑ I S C.χ_S C.φ p

/-- Patched Fermi-sea density matrix `Γ_sea` associated with `C` and `(W, μ)`. -/
def seaDensity (C : CollarDatum (ι := ι) d L R w I ϑ S p) (W : Window) (μ : ℝ) : Kernel d L :=
  patchedSeaKernel C.K_patch (torusSeaR d L (fermiModes d L W μ))
    (seaModVec C.ψ C.θ C.χ_patch)

/-- Combined Section 15.3 density matrix `Γ^{new} = F̃ F̃ᴴ + Γ_sea`. -/
def newDensity (C : CollarDatum (ι := ι) d L R w I ϑ S p) (W : Window) (μ : ℝ) : Kernel d L :=
  C.factorTilde * C.factorTildeᴴ + C.seaDensity W μ

lemma seaDensity_posSemidef (C : CollarDatum (ι := ι) d L R w I ϑ S p) (W : Window) (μ : ℝ) :
    (C.seaDensity W μ).PosSemidef :=
  patchedSeaKernel_posSemidef C.K_patch (fermiModes_isRealProjKernel d L W μ)
    (seaModVec C.ψ C.θ C.χ_patch)

lemma newDensity_posSemidef (C : CollarDatum (ι := ι) d L R w I ϑ S p) (W : Window) (μ : ℝ) :
    (C.newDensity W μ).PosSemidef :=
  (Matrix.posSemidef_self_mul_conjTranspose C.factorTilde).add (C.seaDensity_posSemidef W μ)

private def weightedExtProj (C : CollarDatum (ι := ι) d L R w I ϑ S p)
    (wt : Sites d L → ℝ) : Kernel d L :=
  siteBlock fun x =>
    if x ∈ C.Ω_E then ((wt x : ℝ) : ℂ) • rankOneProj (C.ξ_E x) else 0

private lemma weightedExtProj_posSemidef (C : CollarDatum (ι := ι) d L R w I ϑ S p)
    {wt : Sites d L → ℝ} (hwt : ∀ x ∈ C.Ω_E, 0 ≤ wt x) :
    (C.weightedExtProj wt).PosSemidef := by
  let D : Kernel d L := siteBlock fun x =>
    if x ∈ C.Ω_E then ((Real.sqrt (wt x) : ℝ) : ℂ) • rankOneProj (C.ξ_E x) else 0
  have hDD : D * Dᴴ = C.weightedExtProj wt := by
    dsimp only [D, weightedExtProj]
    rw [siteBlock_conjTranspose, siteBlock_mul]
    congr 1
    funext x
    by_cases hx : x ∈ C.Ω_E
    · rw [ite_eq_left hx, ite_eq_left hx, Matrix.conjTranspose_smul, RCLike.star_def,
        Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
        rankOneProj_conjTranspose_eq, rankOneProj_mul_self_eq (C.hξ_E_unit x),
        smul_smul, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (hwt x hx)]
    · simp [hx]
  rw [← hDD]
  exact Matrix.posSemidef_self_mul_conjTranspose D

/-- **Main Positive-Contraction Loewner Cap (`0 ≤ Γ^{new} ≤ P^{new}`)**:
combines `p.cap : p.Γ ≤ P_I + P_E` (eliminating `I`--`E` cross terms in `A * P * Aᴴ`),
`P_E ≤ 1`, `𝒮 𝒮ᴴ ≤ 1`, `M Mᴴ ≤ P_{ξ_E}`, `patchedSeaKernel` projection complementarity,
and `φ² + ψ² ≤ 1` on `Iᶜ`. -/
theorem newDensity_cap (C : CollarDatum (ι := ι) d L R w I ϑ S p)
    (hϑ : IsRadialCutoff ϑ Lϑ) (hS : IsSubMarkovKernel Iᶜ S)
    (W : Window) (μ : ℝ) :
    (spinProjection (d := d) C.newOmega C.newSpinor - C.newDensity W μ).PosSemidef := by
  let P_I : Kernel d L := spinProjection (d := d) (p.Ω ∩ I) p.χ
  let P_E : Kernel d L := spinProjection (d := d) (p.Ω \ I) p.χ
  let A_I : Kernel d L := interiorOpA I C.χ_S
  let B_E : Kernel d L := exteriorSiteMat ϑ I S C.χ_S C.φ p
  let S_E : Kernel d L := scalarLift Iᶜ S
  let A_E : Kernel d L := B_E * S_E
  let A : Kernel d L := A_I + A_E
  -- Step 1: `A * P * Aᴴ - F̃ * F̃ᴴ ≥ 0` from `p.cap`
  have h1 : (A * spinProjection (d := d) p.Ω p.χ * Aᴴ -
      C.factorTilde * C.factorTildeᴴ).PosSemidef := by
    have hc := p.cap.mul_mul_conjTranspose_same A
    have heq : A * (spinProjection (d := d) p.Ω p.χ - p.F * p.Fᴴ) * Aᴴ =
        A * spinProjection (d := d) p.Ω p.χ * Aᴴ - C.factorTilde * C.factorTildeᴴ := by
      have hFA : C.factorTilde = A * p.F := rfl
      rw [hFA, Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rwa [heq] at hc
  -- Cross-term cancellation: `A * (P_I + P_E) * Aᴴ = A_I * P_I * A_Iᴴ + A_E * P_E * A_Eᴴ`
  have hAI_PE : A_I * P_E = 0 := by
    dsimp only [A_I, interiorOpA, P_E]
    rw [multiplier_eq_siteBlock, spinProjection_eq_siteBlock, siteBlock_mul, ← siteBlock_zero]
    congr 1; funext x
    by_cases hx : x ∈ I <;> simp [Finset.mem_sdiff, hx]
  have hAE_PI : A_E * P_I = 0 := by
    dsimp only [A_E, P_I]
    rw [Matrix.mul_assoc]
    have hdisj : Disjoint Iᶜ (p.Ω ∩ I) := by
      rw [Finset.disjoint_left]
      intro z hzE hzI
      exact (Finset.mem_compl.mp hzE) (Finset.mem_inter.mp hzI).2
    rw [scalarLift_mul_spinProjection_eq_zero Iᶜ (p.Ω ∩ I) S p.χ hdisj, mul_zero]
  have hPI_herm : P_Iᴴ = P_I := (spinProjection_posSemidef (p.Ω ∩ I) p.unit).isHermitian
  have hPE_herm : P_Eᴴ = P_E := (spinProjection_posSemidef (p.Ω \ I) p.unit).isHermitian
  have hPI_AEh : P_I * A_Eᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose hAE_PI
    rw [Matrix.conjTranspose_mul, hPI_herm, Matrix.conjTranspose_zero] at h
    exact h
  have hPE_AIh : P_E * A_Iᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose hAI_PE
    rw [Matrix.conjTranspose_mul, hPE_herm, Matrix.conjTranspose_zero] at h
    exact h
  have hAPA : A * spinProjection (d := d) p.Ω p.χ * Aᴴ =
      A_I * P_I * A_Iᴴ + A_E * P_E * A_Eᴴ := by
    rw [spinProjection_split_region p.Ω p.χ I]
    change (A_I + A_E) * (P_I + P_E) * (A_I + A_E)ᴴ = _
    have hAI_PE2 : A_I * (P_E * A_Eᴴ) = 0 := by rw [← Matrix.mul_assoc, hAI_PE, zero_mul]
    have hAE_PI' : A_E * (P_I * A_Iᴴ) = 0 := by rw [← Matrix.mul_assoc, hAE_PI, zero_mul]
    simp only [Matrix.conjTranspose_add, add_mul, mul_add, Matrix.mul_assoc,
      hPI_AEh, hPE_AIh, hAI_PE2, hAE_PI', mul_zero, add_zero, zero_add]
  rw [hAPA] at h1
  -- Step 2: `P_I - A_I * P_I * A_Iᴴ ≥ 0`
  have hu_I : ∀ x, (if x ∈ I then C.χ_S x else 0) ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    by_cases hx : x ∈ I
    · simpa [hx] using C.hχ_S x
    · simp [hx]
  have h2 : (P_I - A_I * P_I * A_Iᴴ).PosSemidef := by
    let E_I := Pair.multiplier d L (compCut (fun x => if x ∈ I then C.χ_S x else 0))
    have hid := spinProjection_cut_keep_identity (p.Ω ∩ I) p.χ
      (fun x => if x ∈ I then C.χ_S x else 0) hu_I
    have heq : P_I - A_I * P_I * A_Iᴴ = E_I * P_I * E_Iᴴ :=
      (eq_sub_of_add_eq' hid.symm).symm
    rw [heq]
    exact (spinProjection_posSemidef (p.Ω ∩ I) p.unit).mul_mul_conjTranspose_same E_I
  -- Step 3: `A_E * A_Eᴴ - A_E * P_E * A_Eᴴ ≥ 0` from `1 - P_E ≥ 0`
  have h3 : (A_E * A_Eᴴ - A_E * P_E * A_Eᴴ).PosSemidef := by
    have hc := (one_sub_spinProjection_posSemidef (p.Ω \ I) p.unit).mul_mul_conjTranspose_same A_E
    rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] at hc
  -- Step 4: `B_E * B_Eᴴ - A_E * A_Eᴴ ≥ 0` from `1 - S_E * S_Eᴴ ≥ 0`
  have h4 : (B_E * B_Eᴴ - A_E * A_Eᴴ).PosSemidef := by
    have hc := (one_sub_scalarLift_sq_posSemidef hS).mul_mul_conjTranspose_same B_E
    have heq : B_E * ((1 : Kernel d L) - S_E * S_Eᴴ) * B_Eᴴ = B_E * B_Eᴴ - A_E * A_Eᴴ := by
      dsimp only [A_E]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rwa [heq] at hc
  -- Step 5: `weightedExtProj φ² - B_E * B_Eᴴ ≥ 0`
  have h5 : (C.weightedExtProj (fun x => (C.φ x) ^ 2) - B_E * B_Eᴴ).PosSemidef := by
    let c : Sites d L → ℝ := fun x =>
      C.χ_S x * C.φ x * ϑ (euclidNorm3 (smoothedBloch Iᶜ S p.χ x))
    have hBE_sq : B_E * B_Eᴴ = C.weightedExtProj (fun x => (c x) ^ 2) := by
      dsimp only [B_E, exteriorSiteMat, weightedExtProj]
      rw [siteBlock_conjTranspose, siteBlock_mul]
      congr 1; funext x
      by_cases hxE : x ∈ Iᶜ
      · rw [ite_eq_left hxE]
        by_cases hcx : c x = 0
        · have hzero_blk : ((C.χ_S x * C.φ x : ℝ) : ℂ) •
              blochContraction ϑ (smoothedBloch Iᶜ S p.χ x) = 0 := by
            rcases mul_eq_zero.mp hcx with hχφ | hϑ0
            · rw [hχφ, Complex.ofReal_zero, zero_smul]
            · unfold blochContraction
              by_cases hle : euclidNorm3 (smoothedBloch Iᶜ S p.χ x) ≤ 1 / 2
              · rw [ite_eq_left hle, smul_zero]
              · rw [ite_eq_right hle, hϑ0, Complex.ofReal_zero, zero_smul, smul_zero]
          rw [hzero_blk, Matrix.conjTranspose_zero, mul_zero, hcx, zero_pow (by norm_num),
            Complex.ofReal_zero, zero_smul, ite_self]
        · have hxΩ : x ∈ C.Ω_E := C.hφ_supp x hxE hcx
          have hχφ_ne : C.χ_S x * C.φ x ≠ 0 := fun h => hcx (by simp [c, h])
          have hM := blochContraction_mul_conjTranspose hϑ (smoothedBloch Iᶜ S p.χ x)
            (C.hξ_E_unit x) (C.hξ_E_dir x hxE hχφ_ne)
          rw [ite_eq_left hxΩ, Matrix.conjTranspose_smul, RCLike.star_def,
            Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, hM, smul_smul, smul_smul]
          congr 1
          dsimp only [c]
          push_cast
          ring
      · have hxΩ : x ∉ C.Ω_E := fun h => hxE (C.hΩ_E_sub h)
        simp [hxE, hxΩ]
    rw [hBE_sq]
    have hdiff : C.weightedExtProj (fun x => (C.φ x) ^ 2) -
        C.weightedExtProj (fun x => (c x) ^ 2) =
        C.weightedExtProj (fun x => (C.φ x) ^ 2 - (c x) ^ 2) := by
      dsimp only [weightedExtProj]
      rw [siteBlock_sub]
      congr 1; funext x
      by_cases hx : x ∈ C.Ω_E
      · simp [hx, sub_smul]
      · simp [hx]
    rw [hdiff]
    refine C.weightedExtProj_posSemidef fun x _ => ?_
    have hχ0 := (C.hχ_S x).1
    have hχ1 := (C.hχ_S x).2
    have hϑ0 := hϑ.nonneg (euclidNorm3 (smoothedBloch Iᶜ S p.χ x))
    have hϑ1 := hϑ.le_one (euclidNorm3 (smoothedBloch Iᶜ S p.χ x))
    have hprod_nonneg : 0 ≤ C.χ_S x * ϑ (euclidNorm3 (smoothedBloch Iᶜ S p.χ x)) :=
      mul_nonneg hχ0 hϑ0
    have hprod_le : C.χ_S x * ϑ (euclidNorm3 (smoothedBloch Iᶜ S p.χ x)) ≤ 1 := by
      nlinarith
    have hsq_le : (C.χ_S x * ϑ (euclidNorm3 (smoothedBloch Iᶜ S p.χ x))) ^ 2 ≤ 1 := by
      nlinarith
    have hc_eq : (c x) ^ 2 =
        (C.χ_S x * ϑ (euclidNorm3 (smoothedBloch Iᶜ S p.χ x))) ^ 2 * (C.φ x) ^ 2 := by
      dsimp only [c]; ring
    rw [hc_eq]
    nlinarith [sq_nonneg (C.φ x)]
  -- Step 6: `weightedExtProj ψ² - seaDensity ≥ 0`
  have h6 : (C.weightedExtProj (fun x => (C.ψ x) ^ 2) - C.seaDensity W μ).PosSemidef := by
    let G := torusSeaR d L (fermiModes d L W μ)
    let v := seaModVec C.ψ C.θ C.χ_patch
    have hG : IsRealProjKernel G := fermiModes_isRealProjKernel d L W μ
    have hrem : C.weightedExtProj (fun x => (C.ψ x) ^ 2) - C.seaDensity W μ =
        patchedSeaKernel C.K_patch (1 - G) v := by
      ext ⟨x, i⟩ ⟨y, j⟩
      have hsplit : C.seaDensity W μ (x, i) (y, j) +
          patchedSeaKernel C.K_patch (1 - G) v (x, i) (y, j) =
          patchedSeaKernel C.K_patch (1 : Matrix (Sites d L) (Sites d L) ℝ) v (x, i) (y, j) := by
        simp only [seaDensity, G, v, patchedSeaKernel, Matrix.of_apply, Matrix.sub_apply,
          Matrix.one_apply, Complex.ofReal_sub, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hone : patchedSeaKernel C.K_patch (1 : Matrix (Sites d L) (Sites d L) ℝ) v (x, i) (y, j) =
          C.weightedExtProj (fun z => (C.ψ z) ^ 2) (x, i) (y, j) := by
        simp only [patchedSeaKernel, weightedExtProj, siteBlock, Matrix.of_apply, Matrix.one_apply]
        by_cases hxy : x = y
        · subst hxy
          simp only [↓reduceIte]
          by_cases hψ0 : C.ψ x = 0
          · have hz : (∑ k ∈ C.K_patch, v k x i * ((1 : ℝ) : ℂ) * star (v k x j)) = 0 :=
              Finset.sum_eq_zero fun k _ => by simp [v, seaModVec, hψ0]
            rw [hz]
            by_cases hxΩ : x ∈ C.Ω_E <;> simp [hxΩ, hψ0]
          · have hxΩ : x ∈ C.Ω_E := C.hψ_supp x hψ0
            simp only [↓reduceIte, hxΩ, Matrix.smul_apply, smul_eq_mul]
            calc (∑ k ∈ C.K_patch, v k x i * ((1 : ℝ) : ℂ) * star (v k x j))
                = ∑ k ∈ C.K_patch,
                    (((C.ψ x * C.θ k x) ^ 2 : ℝ) : ℂ) * rankOneProj (C.ξ_E x) i j := by
                  refine Finset.sum_congr rfl fun k hk => ?_
                  by_cases hkt : C.θ k x = 0
                  · simp [v, seaModVec, hkt]
                  · have hal := congrFun (congrFun
                      (C.hχ_patch_align k hk x (mul_ne_zero hψ0 hkt)) i) j
                    simp only [v, seaModVec, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one,
                      mul_one, star_mul, RCLike.star_def, Complex.conj_ofReal,
                      rankOneProj, Matrix.of_apply] at hal ⊢
                    rw [← hal]
                    push_cast; ring
              _ = (((C.ψ x) ^ 2 : ℝ) : ℂ) * rankOneProj (C.ξ_E x) i j := by
                  rw [← Finset.sum_mul]
                  congr 1
                  have hsumR : (∑ k ∈ C.K_patch, (C.ψ x * C.θ k x) ^ 2) = (C.ψ x) ^ 2 := by
                    calc (∑ k ∈ C.K_patch, (C.ψ x * C.θ k x) ^ 2)
                        = (C.ψ x) ^ 2 * ∑ k ∈ C.K_patch, (C.θ k x) ^ 2 := by
                          rw [Finset.mul_sum]
                          exact Finset.sum_congr rfl fun _ _ => by ring
                      _ = (C.ψ x) ^ 2 := by rw [C.hθ_part x hψ0, mul_one]
                  exact_mod_cast hsumR
        · simp [hxy]
      rw [Matrix.sub_apply, ← hone, ← hsplit]
      ring
    rw [hrem]
    exact patchedSeaKernel_posSemidef C.K_patch hG.one_sub v
  -- Step 7: `spinProjection Ω_E ξ_E - (weightedExtProj φ² + weightedExtProj ψ²) ≥ 0`
  have h7 : (spinProjection (d := d) C.Ω_E C.ξ_E -
      (C.weightedExtProj (fun x => (C.φ x) ^ 2) +
        C.weightedExtProj (fun x => (C.ψ x) ^ 2))).PosSemidef := by
    have heq : spinProjection (d := d) C.Ω_E C.ξ_E -
        (C.weightedExtProj (fun x => (C.φ x) ^ 2) +
          C.weightedExtProj (fun x => (C.ψ x) ^ 2)) =
        C.weightedExtProj (fun x => 1 - (C.φ x) ^ 2 - (C.ψ x) ^ 2) := by
      rw [spinProjection_eq_siteBlock]
      dsimp only [weightedExtProj]
      rw [siteBlock_add, siteBlock_sub]
      congr 1; funext x
      by_cases hx : x ∈ C.Ω_E
      · simp only [hx, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_one,
          sub_smul, one_smul]
        abel
      · simp [hx]
    rw [heq]
    refine C.weightedExtProj_posSemidef fun x hx => ?_
    have h := C.hpart_le x (C.hΩ_E_sub hx)
    linarith
  -- Sum Steps 1--7 and simplify via `spinProjection_union_compl`
  have htotal := (((((h1.add h2).add h3).add h4).add h5).add h6).add h7
  have hP_new : spinProjection (d := d) C.newOmega C.newSpinor =
      P_I + spinProjection (d := d) C.Ω_E C.ξ_E :=
    spinProjection_union_compl C.hΩ_E_sub p.χ C.ξ_E
  have htel :
      ((A_I * P_I * A_Iᴴ + A_E * P_E * A_Eᴴ - C.factorTilde * C.factorTildeᴴ) +
        (P_I - A_I * P_I * A_Iᴴ) +
        (A_E * A_Eᴴ - A_E * P_E * A_Eᴴ) +
        (B_E * B_Eᴴ - A_E * A_Eᴴ) +
        (C.weightedExtProj (fun x => (C.φ x) ^ 2) - B_E * B_Eᴴ) +
        (C.weightedExtProj (fun x => (C.ψ x) ^ 2) - C.seaDensity W μ) +
        (spinProjection (d := d) C.Ω_E C.ξ_E -
          (C.weightedExtProj (fun x => (C.φ x) ^ 2) +
            C.weightedExtProj (fun x => (C.ψ x) ^ 2)))) =
      spinProjection (d := d) C.newOmega C.newSpinor - C.newDensity W μ := by
    rw [hP_new]
    unfold newDensity
    abel
  rwa [htel] at htotal

/-- The Section 15.3 one-body replacement `Pair d L` constructed from `C`. -/
def toPair (C : CollarDatum (ι := ι) d L R w I ϑ S p)
    (hϑ : IsRadialCutoff ϑ Lϑ) (hS : IsSubMarkovKernel Iᶜ S)
    (W : Window) (μ : ℝ) : Pair d L :=
  pairOfDensity C.newOmega C.newSpinor C.newSpinor_unit
    (C.newDensity_posSemidef W μ)
    (C.newDensity_cap hϑ hS W μ)

@[simp]
lemma toPair_Ω (C : CollarDatum (ι := ι) d L R w I ϑ S p)
    (hϑ : IsRadialCutoff ϑ Lϑ) (hS : IsSubMarkovKernel Iᶜ S)
    (W : Window) (μ : ℝ) :
    (C.toPair hϑ hS W μ).Ω = (p.Ω ∩ I) ∪ C.Ω_E := rfl

@[simp]
lemma toPair_χ (C : CollarDatum (ι := ι) d L R w I ϑ S p)
    (hϑ : IsRadialCutoff ϑ Lϑ) (hS : IsSubMarkovKernel Iᶜ S)
    (W : Window) (μ : ℝ) :
    (C.toPair hϑ hS W μ).χ = C.newSpinor := rfl

@[simp]
lemma toPair_Γ (C : CollarDatum (ι := ι) d L R w I ϑ S p)
    (hϑ : IsRadialCutoff ϑ Lϑ) (hS : IsSubMarkovKernel Iᶜ S)
    (W : Window) (μ : ℝ) :
    (C.toPair hϑ hS W μ).Γ = C.factorTilde * C.factorTildeᴴ + C.seaDensity W μ :=
  pairOfDensity_Γ _ _ _ _ _

/-- **Proposition 15.1(a) (`Pair.preserves`)**: `C.toPair` preserves `p.Ω` and `p.χ` throughout `I`
(even off `p.Ω` and where `χ_S = 0`), compresses `p.Γ` on `I × I` by `χ_S`, and leaves `p.Γ`
exact on `I ∩ away d (4 * R) Iᶜ`. -/
theorem toPair_preserves (C : CollarDatum (ι := ι) d L R w I ϑ S p)
    (hϑ : IsRadialCutoff ϑ Lϑ) (hS : IsSubMarkovKernel Iᶜ S)
    (W : Window) (μ : ℝ) :
    Pair.preserves R p (C.toPair hϑ hS W μ) I := by
  refine ⟨fun x hx => ⟨?_, ?_⟩, C.χ_S, C.hχ_S, C.hχ_S_away, fun x hx y hy i j => ?_⟩
  · have hxE : x ∉ C.Ω_E := fun h => (Finset.mem_compl.mp (C.hΩ_E_sub h)) hx
    simp [toPair_Ω, Finset.mem_union, Finset.mem_inter, hx, hxE]
  · simp [toPair_χ, newSpinor, hx]
  · rw [toPair_Γ, Matrix.add_apply]
    have hsea0 : C.seaDensity W μ (x, i) (y, j) = 0 := by
      simp only [seaDensity, patchedSeaKernel, Matrix.of_apply]
      exact Finset.sum_eq_zero fun k _ => by simp [seaModVec, C.hψ_interior x hx]
    have htilde : (C.factorTilde * C.factorTildeᴴ) (x, i) (y, j) =
        (C.χ_S x : ℂ) * p.Γ (x, i) (y, j) * (C.χ_S y : ℂ) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, factorTilde,
        retainedFactor_apply_of_mem_interior ϑ I S C.χ_S C.φ p hx,
        retainedFactor_apply_of_mem_interior ϑ I S C.χ_S C.φ p hy,
        map_mul, Complex.conj_ofReal]
      unfold Pair.Γ
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [htilde, hsea0, add_zero]

/-- **Proposition 15.1(b) (`Pair.joinsSea`)**: beyond distance `5 w R` from `I`, `C.toPair`
has supporting spin projection `rankOneProj χ₀` and density matrix `Pair.periodicSea d L W μ χ₀`. -/
theorem toPair_joinsSea [DecidableEq ι] (C : CollarDatum (ι := ι) d L R w I ϑ S p)
    (hϑ : IsRadialCutoff ϑ Lϑ) (hS : IsSubMarkovKernel Iᶜ S)
    (W : Window) (μ : ℝ) (hwR : 0 < 5 * w * R) :
    Pair.joinsSea W R μ w (C.toPair hϑ hS W μ) I := by
  have haway_compl : ∀ x ∈ away d (5 * w * R) I, x ∈ Iᶜ := by
    intro x hx
    rw [Finset.mem_compl]
    intro hxI
    have hdist := (Finset.mem_filter.mp hx).2 x hxI
    rw [Whitney.torusMaxDist_self, Nat.cast_zero] at hdist
    linarith
  refine ⟨C.χ₀, C.hχ₀_unit, fun x hx => ?_, fun x hx y hy i j => ?_⟩
  · have hxE : x ∈ Iᶜ := haway_compl x hx
    have hxI : x ∉ I := Finset.mem_compl.mp hxE
    have hxΩ : x ∈ (C.toPair hϑ hS W μ).Ω := by
      rw [toPair_Ω]
      exact Finset.mem_union_right _ (C.hsea_Ω x hx)
    simp only [Pair.siteP, hxΩ, ↓reduceIte, toPair_χ, newSpinor, hxI, C.hsea_proj x hx]
  · rw [toPair_Γ, Matrix.add_apply]
    have hxE : x ∈ Iᶜ := haway_compl x hx
    have hrow0 : ∀ k : Orb d L, C.factorTilde (x, i) k = 0 := by
      intro k
      unfold factorTilde
      rw [retainedFactor_apply_of_mem_exterior ϑ I S C.χ_S C.φ p hxE i k,
        C.hsea_φ x hx, mul_zero, Complex.ofReal_zero, zero_mul]
    have htilde0 : (C.factorTilde * C.factorTildeᴴ) (x, i) (y, j) = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by rw [hrow0 k, zero_mul]
    have hψx_ne : C.ψ x ≠ 0 := by rw [C.hsea_ψ x hx]; exact one_ne_zero
    have hsea : C.seaDensity W μ (x, i) (y, j) = Pair.periodicSea d L W μ C.χ₀ (x, i) (y, j) :=
      patchedSeaKernel_eq_periodicSea_at W μ C.K_patch C.hk₀_mem C.ψ C.θ C.χ_patch C.χ₀
        (C.hsea_ψ x hx) (C.hsea_ψ y hy) (C.hsea_θ₀ x hx) (C.hsea_θ₀ y hy)
        (C.hθ_part x hψx_ne) (C.hsea_χ₀ x hx) (C.hsea_χ₀ y hy) i j
    rw [htilde0, zero_add, hsea]

end CollarDatum
end CollarOperator

/-! ## Section 5: Direct energy decomposition of `(C.toPair ...).excess` via `F` and `qbar` -/

section EnergyDecomposition

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Multiscale unrestricted `sq2` energy of a rectangular factor `F` over all shifted pairs
`(x, x + t e_a)` on the torus that touch the exterior region `E` (`x ∈ E ∨ x + t e_a ∈ E`). -/
def exteriorTouchQ {κ : Type*} [Fintype κ] (W : Window) (R : ℝ)
    (F : Matrix (Orb d L) κ ℂ) (E : Region d L) : ℝ :=
  ∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
    (R / (t : ℝ)) ^ 2 * ∑ x : Sites d L,
      let y := x + Pi.single a (t : ZMod L)
      if x ∈ E ∨ y ∈ E then ∑ m : κ, sq2 (factorDelta F x y m) else 0

/-- Multiscale Fermi-sea gradient functional on `(ℤ / Lℤ)^d` appearing in `sea_price_pair`. -/
def seaMultiscaleGrad {ι : Type*} (W : Window) (R : ℝ) (K : Finset ι)
    (ψ : Sites d L → ℝ) (ξ : Sites d L → Spinor) (θ : ι → Sites d L → ℝ) : ℝ :=
  ∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
    (R / (t : ℝ)) ^ 2 * ∑ x : Sites d L,
      let y := x + Pi.single a (t : ZMod L)
      ((ψ y - ψ x) ^ 2 +
        (1 / 6 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) *
          (∑ b : Fin 3, (blochVec (ξ y) b - blochVec (ξ x) b) ^ 2) +
        (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) *
          (∑ k ∈ K, (θ k y - θ k x) ^ 2))

/-- Rescaled finite-torus sea bulk energy discrepancy `|a - R^(d+2) |Λ|⁻¹ ∑_k (μ - multiW k)_+|`,
which tends to `0` as `L → ∞` at fixed balanced `(R, μ, W)` by `tendsto_torus_sea_bulk`. -/
def seaBulkDefect (d : Dim) (L : ℕ) [NeZero L] (W : Window) (R μ : ℝ) : ℝ :=
  |exchangeDensity d.toNat -
    R ^ d.toNat *
      (R ^ 2 * (∑ k : Sites d L, negPartE d W.n W.s μ (Pair.frequency d L k)) /
        (torusSites d L : ℝ))|

/-- Splitting `factorQbar W R r F̃ Finset.univ` across `I × I` and pairs touching `Iᶜ`:
when `r` preserves `p` on `I` and `F̃` agrees with `χ_S • p.F` on `I`, the `I × I` part equals
`(truncateKeep p χ_S hχ_S).qbar W R I` identically, and the remaining pairs are bounded by
`exteriorTouchQ W R F̃ Iᶜ`. -/
theorem factorQbar_univ_le_interior_add_exterior {R : ℝ} {p r : Pair d L} {I : Region d L}
    (hpres : Pair.preserves R p r I)
    (χ_S : Sites d L → ℝ) (hχ_S : ∀ x, χ_S x ∈ Set.Icc (0 : ℝ) 1)
    (F_tilde : Kernel d L)
    (hF_I : ∀ x ∈ I, ∀ i : Fin 2, ∀ k : Orb d L,
      F_tilde (x, i) k = (χ_S x : ℂ) * p.F (x, i) k)
    (W : Window) :
    factorQbar W R r F_tilde Finset.univ ≤
      (truncateKeep p χ_S hχ_S).qbar W R I + exteriorTouchQ W R F_tilde Iᶜ := by
  have hbond_I : ∀ x ∈ I, ∀ y ∈ I, ∀ v : Spinor,
      r.bondForm W x y v = (truncateKeep p χ_S hχ_S).bondForm W x y v := by
    intro x hx y hy v
    rw [truncateKeep_bondForm]
    unfold Pair.bondForm
    rw [hpres.line_eq hx, hpres.line_eq hy]
  have hdelta_I : ∀ x ∈ I, ∀ y ∈ I, ∀ k : Orb d L,
      factorDelta F_tilde x y k = (truncateKeep p χ_S hχ_S).deltaColumn x y k := by
    intro x hx y hy k
    funext j
    simp only [factorDelta, Pair.deltaColumn, hF_I y hy j k, hF_I x hx j k,
      truncateKeep_F_apply]
  unfold factorQbar Pair.qbar exteriorTouchQ
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← scaleAvg_add]
  refine scaleAvg_mono_all W.n W.s fun t => ?_
  unfold factorShifted Pair.shifted
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hI_univ : (∑ x ∈ I,
      let y := x + Pi.single a (t : ZMod L)
      if y ∈ I then
        ∑ k : Orb d L, (truncateKeep p χ_S hχ_S).bondForm W x y
          ((truncateKeep p χ_S hχ_S).deltaColumn x y k)
      else 0) =
    ∑ x : Sites d L,
      let y := x + Pi.single a (t : ZMod L)
      if x ∈ I ∧ y ∈ I then
        ∑ k : Orb d L, (truncateKeep p χ_S hχ_S).bondForm W x y
          ((truncateKeep p χ_S hχ_S).deltaColumn x y k)
      else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ I)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      dsimp only
      set y := x + Pi.single a (t : ZMod L)
      by_cases hy : y ∈ I
      · exact (ite_eq_left hy).trans (ite_eq_left ⟨hx, hy⟩).symm
      · exact (ite_eq_right hy).trans (ite_eq_right (fun h => hy h.2)).symm
    · intro x _ hxI
      dsimp only
      exact ite_eq_right (fun h => hxI h.1)
  rw [hI_univ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  dsimp only
  set y := x + Pi.single a (t : ZMod L)
  have hlhs : (if y ∈ (Finset.univ : Finset (Sites d L)) then
      ∑ k : Orb d L, r.bondForm W x y (factorDelta F_tilde x y k) else 0) =
      ∑ k : Orb d L, r.bondForm W x y (factorDelta F_tilde x y k) :=
    ite_eq_left (Finset.mem_univ y)
  by_cases hxy : x ∈ I ∧ y ∈ I
  · have hnotE : ¬(x ∈ Iᶜ ∨ y ∈ Iᶜ) := by
      rintro (hxE | hyE)
      · exact (Finset.mem_compl.mp hxE) hxy.1
      · exact (Finset.mem_compl.mp hyE) hxy.2
    have hrhs : (if x ∈ I ∧ y ∈ I then
          ∑ k : Orb d L, (truncateKeep p χ_S hχ_S).bondForm W x y
            ((truncateKeep p χ_S hχ_S).deltaColumn x y k)
        else 0) +
        (if x ∈ Iᶜ ∨ y ∈ Iᶜ then ∑ k : Orb d L, sq2 (factorDelta F_tilde x y k) else 0) =
        ∑ k : Orb d L, (truncateKeep p χ_S hχ_S).bondForm W x y
          ((truncateKeep p χ_S hχ_S).deltaColumn x y k) :=
      (congrArg₂ (· + ·) (ite_eq_left hxy) (ite_eq_right hnotE)).trans (add_zero _)
    have hmid : (∑ k : Orb d L, r.bondForm W x y (factorDelta F_tilde x y k)) =
        ∑ k : Orb d L, (truncateKeep p χ_S hχ_S).bondForm W x y
          ((truncateKeep p χ_S hχ_S).deltaColumn x y k) :=
      Finset.sum_congr rfl fun k _ => by
        rw [hbond_I x hxy.1 y hxy.2, hdelta_I x hxy.1 y hxy.2]
    exact hlhs.le.trans (hmid.le.trans hrhs.symm.le)
  · have hE : x ∈ Iᶜ ∨ y ∈ Iᶜ := by
      by_cases hx : x ∈ I
      · have hy : y ∉ I := fun hy => hxy ⟨hx, hy⟩
        exact Or.inr (Finset.mem_compl.mpr hy)
      · exact Or.inl (Finset.mem_compl.mpr hx)
    have hrhs : (if x ∈ I ∧ y ∈ I then
          ∑ k : Orb d L, (truncateKeep p χ_S hχ_S).bondForm W x y
            ((truncateKeep p χ_S hχ_S).deltaColumn x y k)
        else 0) +
        (if x ∈ Iᶜ ∨ y ∈ Iᶜ then ∑ k : Orb d L, sq2 (factorDelta F_tilde x y k) else 0) =
        ∑ k : Orb d L, sq2 (factorDelta F_tilde x y k) :=
      (congrArg₂ (· + ·) (ite_eq_right hxy) (ite_eq_left hE)).trans (zero_add _)
    exact hlhs.le.trans
      ((Finset.sum_le_sum fun k _ => (r.bond_bounds W x y _).2).trans hrhs.symm.le)

/-- **Master Section 15.3 Excess Inequality for `C.toPair`**:
decomposes `(C.toPair hϑ hS W μ).excess W R μ Finset.univ` directly into:
1. the interior truncated excess `(truncateKeep p C.χ_S C.hχ_S).excess W R μ I`
   (using the exact `p.bondForm W` and exact preserved `p.Ω ∩ I` and `p.χ`),
2. the exterior/boundary shifted differences `exteriorTouchQ W R C.factorTilde Iᶜ`,
3. minus the exterior hole chemical-potential term `R² μ factorTrace C.factorTilde Iᶜ`,
4. the uncovered exterior exchange volume `a R⁻ᵈ ∑_{x ∈ Ω_E} (1 - ψ(x)²)`
   (vanishing identically where `ψ = 1`),
5. the multiscale Fermi-sea modulation gradient `ρ_sea * seaMultiscaleGrad`, and
6. the finite-torus sea bulk error `seaBulkDefect d L W R μ * vol d R Finset.univ`. -/
theorem toPair_excess_le {ι : Type*} {R w : ℝ} {I : Region d L} {ϑ : ℝ → ℝ} {Lϑ : ℝ}
    {S : Sites d L → Sites d L → ℝ} {p : Pair d L}
    (C : CollarDatum (ι := ι) d L R w I ϑ S p)
    (hϑ : IsRadialCutoff ϑ Lϑ) (hS : IsSubMarkovKernel Iᶜ S)
    (W : Window) (μ : ℝ) (hR : 0 < R) :
    let r := C.toPair hϑ hS W μ
    let ρ_sea := ((fermiModes d L W μ).card : ℝ) / (torusSites d L : ℝ)
    r.excess W R μ Finset.univ ≤
      (truncateKeep p C.χ_S C.hχ_S).excess W R μ I +
      exteriorTouchQ W R C.factorTilde Iᶜ -
      R ^ 2 * μ * factorTrace C.factorTilde Iᶜ +
      exchangeDensity d.toNat * (∑ x ∈ C.Ω_E, (1 - (C.ψ x) ^ 2)) / R ^ d.toNat +
      ρ_sea * seaMultiscaleGrad W R C.K_patch C.ψ C.ξ_E C.θ +
      seaBulkDefect d L W R μ * vol d R (Finset.univ : Region d L) := by
  intro r ρ_sea
  have hRd_pos : 0 < R ^ d.toNat := pow_pos hR d.toNat
  -- 1. Exact column-combination decomposition of `r.qbar` and `r.localTrace`
  have hqbar_split : r.qbar W R Finset.univ =
      factorQbar W R r C.factorTilde Finset.univ +
        kernelQbar W R r (C.seaDensity W μ) Finset.univ := by
    dsimp only [r]
    rw [pair_qbar_eq_kernelQbar, C.toPair_Γ, kernelQbar_add, ← factorQbar_eq_kernelQbar]
  have htrace_split : r.localTrace Finset.univ =
      factorTrace C.factorTilde I + factorTrace C.factorTilde Iᶜ +
        kernelTrace (C.seaDensity W μ) Finset.univ := by
    dsimp only [r]
    rw [localTrace_eq_kernelTrace, C.toPair_Γ, kernelTrace_add, ← factorTrace_eq_kernelTrace]
    have huniv : factorTrace C.factorTilde Finset.univ =
        factorTrace C.factorTilde I + factorTrace C.factorTilde Iᶜ := by
      unfold factorTrace
      exact (Finset.sum_add_sum_compl I _).symm
    rw [huniv]
  -- 2. Match interior `factorTrace C.factorTilde I` to `(truncateKeep p C.χ_S C.hχ_S).localTrace I`
  have htrace_I : factorTrace C.factorTilde I =
      (truncateKeep p C.χ_S C.hχ_S).localTrace I := by
    rw [localTrace_eq_kernelTrace]
    unfold Pair.Γ
    rw [← factorTrace_eq_kernelTrace]
    unfold factorTrace
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun k _ => ?_
    congr 1; funext i
    rw [CollarDatum.factorTilde,
      retainedFactor_apply_of_mem_interior ϑ I S C.χ_S C.φ p hx i k,
      truncateKeep_F_apply]
  -- 3. Disjoint volume decomposition `|r.Ω| = |p.Ω ∩ I| + |Ω_E|`
  have hΩ_card : ((r.Ω ∩ Finset.univ).card : ℝ) =
      (((truncateKeep p C.χ_S C.hχ_S).Ω ∩ I).card : ℝ) + (C.Ω_E.card : ℝ) := by
    dsimp only [r]
    rw [Finset.inter_univ, C.toPair_Ω, truncateKeep_Ω]
    have hdisj : Disjoint (p.Ω ∩ I) C.Ω_E := by
      rw [Finset.disjoint_left]
      intro x hxI hxE
      exact (Finset.mem_compl.mp (C.hΩ_E_sub hxE)) (Finset.mem_inter.mp hxI).2
    exact_mod_cast Finset.card_union_of_disjoint hdisj
  -- 4. Interior/exterior split of `factorQbar W R r C.factorTilde Finset.univ`
  have hqbar_tilde : factorQbar W R r C.factorTilde Finset.univ ≤
      (truncateKeep p C.χ_S C.hχ_S).qbar W R I + exteriorTouchQ W R C.factorTilde Iᶜ :=
    factorQbar_univ_le_interior_add_exterior (C.toPair_preserves hϑ hS W μ) C.χ_S C.hχ_S
      C.factorTilde
      (fun x hx i k => retainedFactor_apply_of_mem_interior ϑ I S C.χ_S C.φ p hx i k) W
  -- 5. Patched Fermi-sea energy bound
  let M := fermiModes d L W μ
  let G := torusSeaR d L M
  have hG : IsRealProjKernel G := fermiModes_isRealProjKernel d L W μ
  have hdiag : ∀ z : Sites d L, G z z = ρ_sea := torusSeaR_diag d L M
  have hsea_trace : kernelTrace (C.seaDensity W μ) Finset.univ =
      ρ_sea * ∑ x : Sites d L, (C.ψ x) ^ 2 := by
    unfold kernelTrace CollarDatum.seaDensity
    calc (∑ x : Sites d L, ∑ i : Fin 2,
          (patchedSeaKernel C.K_patch G (seaModVec C.ψ C.θ C.χ_patch) (x, i) (x, i)).re)
        = ∑ x : Sites d L, (C.ψ x) ^ 2 * ρ_sea := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [patchedSeaKernel_siteTrace C.K_patch G C.ψ C.θ C.χ_patch x
            (C.hθ_part x) (fun k hk => C.hχ_patch_unit k hk x), hdiag x]
      _ = ρ_sea * ∑ x : Sites d L, (C.ψ x) ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
  have hsea_qbar_le : kernelQbar W R r (C.seaDensity W μ) Finset.univ ≤
      kernelQ W R (C.seaDensity W μ) Finset.univ :=
    kernelQbar_le_kernelQ (C.seaDensity_posSemidef W μ) W R r Finset.univ
  have hsea_q_le : kernelQ W R (C.seaDensity W μ) Finset.univ ≤
      (∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
        (R / (t : ℝ)) ^ 2 * (2 * (ρ_sea - G 0 (Pi.single a (t : ZMod L))))) *
          (∑ x : Sites d L, (C.ψ x) ^ 2) +
        ρ_sea * seaMultiscaleGrad W R C.K_patch C.ψ C.ξ_E C.θ := by
    unfold kernelQ seaMultiscaleGrad
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have hmul_c : ∀ (c : ℝ) (φ : ℕ → ℝ),
        scaleAvg W.n W.s φ * c = scaleAvg W.n W.s (fun t => φ t * c) := by
      intro c φ
      simp_rw [mul_comm _ c]
      exact (scaleAvg_const_mul W.n W.s c φ).symm
    rw [hmul_c, ← scaleAvg_const_mul, ← scaleAvg_add]
    refine scaleAvg_mono_all W.n W.s fun t => ?_
    let s_vec : Sites d L := Pi.single a (t : ZMod L)
    have hshift_psi : (∑ x : Sites d L, ((C.ψ x) ^ 2 + (C.ψ (x + s_vec)) ^ 2)) =
        2 * ∑ x : Sites d L, (C.ψ x) ^ 2 := by
      rw [Finset.sum_add_distrib]
      have heq : (∑ x : Sites d L, (C.ψ (x + s_vec)) ^ 2) = ∑ x : Sites d L, (C.ψ x) ^ 2 :=
        Fintype.sum_equiv (Equiv.addRight s_vec) _ _ (fun _ => rfl)
      rw [heq]; ring
    have hsum_x : (∑ x : Sites d L,
        if x + s_vec ∈ (Finset.univ : Finset (Sites d L)) then
          ∑ i : Fin 2, (diffGram (C.seaDensity W μ) x (x + s_vec) i i).re
        else 0) ≤
        2 * (ρ_sea - G 0 s_vec) * (∑ x : Sites d L, (C.ψ x) ^ 2) +
          ρ_sea * ∑ x : Sites d L,
            ((C.ψ (x + s_vec) - C.ψ x) ^ 2 +
              (1 / 6 : ℝ) * (C.ψ x ^ 2 + C.ψ (x + s_vec) ^ 2) *
                (∑ b : Fin 3, (blochVec (C.ξ_E (x + s_vec)) b - blochVec (C.ξ_E x) b) ^ 2) +
              (1 / 2 : ℝ) * (C.ψ x ^ 2 + C.ψ (x + s_vec) ^ 2) *
                (∑ k ∈ C.K_patch, (C.θ k (x + s_vec) - C.θ k x) ^ 2)) := by
      calc (∑ x : Sites d L,
            if x + s_vec ∈ (Finset.univ : Finset (Sites d L)) then
              ∑ i : Fin 2, (diffGram (C.seaDensity W μ) x (x + s_vec) i i).re
            else 0)
          ≤ ∑ x : Sites d L,
              (((C.ψ x) ^ 2 + (C.ψ (x + s_vec)) ^ 2) * (ρ_sea - G 0 s_vec) +
                ρ_sea * ((C.ψ (x + s_vec) - C.ψ x) ^ 2 +
                  (1 / 6 : ℝ) * (C.ψ x ^ 2 + C.ψ (x + s_vec) ^ 2) *
                    (∑ b : Fin 3, (blochVec (C.ξ_E (x + s_vec)) b - blochVec (C.ξ_E x) b) ^ 2) +
                  (1 / 2 : ℝ) * (C.ψ x ^ 2 + C.ψ (x + s_vec) ^ 2) *
                    (∑ k ∈ C.K_patch, (C.θ k (x + s_vec) - C.θ k x) ^ 2))) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [ite_eq_left (Finset.mem_univ _)]
            have hdt : (∑ i : Fin 2, (diffGram (C.seaDensity W μ) x (x + s_vec) i i).re) =
                ∑ k ∈ C.K_patch, ∑ z : Sites d L,
                  sq2 ((G (x + s_vec) z : ℂ) • seaModVec C.ψ C.θ C.χ_patch k (x + s_vec) -
                    (G x z : ℂ) • seaModVec C.ψ C.θ C.χ_patch k x) :=
              patchedSeaKernel_diff_trace C.K_patch hG (seaModVec C.ψ C.θ C.χ_patch) x (x + s_vec)
            rw [hdt]
            have hxy : G x (x + s_vec) = G 0 s_vec := by
              have h1 := torusSeaR_translate d L M 0 s_vec x
              simpa only [G, zero_add, add_comm s_vec x] using h1
            have hbd := lattice_sea_modulated_bound C.K_patch hG hdiag C.ψ C.θ C.χ_patch
              (fun z => blochVec (C.ξ_E z)) (show (0 : ℝ) ≤ 1 / 3 by norm_num)
              C.hθ_part C.hχ_patch_unit C.hχ_patch_lip x (x + s_vec)
            rw [hxy] at hbd
            exact hbd.trans (le_of_eq (by ring))
        _ = 2 * (ρ_sea - G 0 s_vec) * (∑ x : Sites d L, (C.ψ x) ^ 2) +
              ρ_sea * ∑ x : Sites d L,
                ((C.ψ (x + s_vec) - C.ψ x) ^ 2 +
                  (1 / 6 : ℝ) * (C.ψ x ^ 2 + C.ψ (x + s_vec) ^ 2) *
                    (∑ b : Fin 3, (blochVec (C.ξ_E (x + s_vec)) b - blochVec (C.ξ_E x) b) ^ 2) +
                  (1 / 2 : ℝ) * (C.ψ x ^ 2 + C.ψ (x + s_vec) ^ 2) *
                    (∑ k ∈ C.K_patch, (C.θ k (x + s_vec) - C.θ k x) ^ 2)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hshift_psi]
            ring
    have hm := mul_le_mul_of_nonneg_left hsum_x (sq_nonneg (R / (t : ℝ)))
    refine hm.trans (le_of_eq ?_)
    ring
  -- 6. Combine sea bulk identity with exterior exchange volume `a |Ω_E| / R^d`
  have hbulk := torusSeaR_fermiModes_bulk d L W R μ
  have hψ_sum_Ω : (∑ x : Sites d L, (C.ψ x) ^ 2) = ∑ x ∈ C.Ω_E, (C.ψ x) ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ C.Ω_E) fun x _ hx => ?_).symm
    have h0 : C.ψ x = 0 := by
      by_contra hne
      exact hx (C.hψ_supp x hne)
    simp [h0]
  have hψ_sum_le : (∑ x ∈ C.Ω_E, (C.ψ x) ^ 2) ≤ ((Finset.univ : Region d L).card : ℝ) := by
    calc (∑ x ∈ C.Ω_E, (C.ψ x) ^ 2)
        ≤ ∑ _x ∈ C.Ω_E, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have h := C.hpart_le x (C.hΩ_E_sub hx)
          nlinarith [sq_nonneg (C.φ x)]
      _ = (C.Ω_E.card : ℝ) := by simp
      _ ≤ ((Finset.univ : Region d L).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.subset_univ C.Ω_E)
  let e_tor := R ^ 2 * (∑ k : Sites d L, negPartE d W.n W.s μ (Pair.frequency d L k)) /
    (torusSites d L : ℝ)
  have hsea_vol :
      ((∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
        (R / (t : ℝ)) ^ 2 * (2 * (ρ_sea - G 0 (Pi.single a (t : ZMod L))))) - R ^ 2 * μ * ρ_sea) *
          (∑ x : Sites d L, (C.ψ x) ^ 2) +
        exchangeDensity d.toNat * (C.Ω_E.card : ℝ) / R ^ d.toNat ≤
      exchangeDensity d.toNat * (∑ x ∈ C.Ω_E, (1 - (C.ψ x) ^ 2)) / R ^ d.toNat +
        seaBulkDefect d L W R μ * vol d R (Finset.univ : Region d L) := by
    have hbulk_eq :
        ((∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
          (R / (t : ℝ)) ^ 2 * (2 * (ρ_sea - G 0 (Pi.single a (t : ZMod L))))) -
            R ^ 2 * μ * ρ_sea) = -e_tor := by
      simpa only [M, G, ρ_sea, e_tor, neg_div, neg_mul] using hbulk
    rw [hbulk_eq, hψ_sum_Ω]
    have hΩ_ones : (C.Ω_E.card : ℝ) = ∑ _x ∈ C.Ω_E, (1 : ℝ) := by simp
    have hsplit_vol :
        -e_tor * (∑ x ∈ C.Ω_E, (C.ψ x) ^ 2) +
          exchangeDensity d.toNat * (C.Ω_E.card : ℝ) / R ^ d.toNat =
        exchangeDensity d.toNat * (∑ x ∈ C.Ω_E, (1 - (C.ψ x) ^ 2)) / R ^ d.toNat +
          ((exchangeDensity d.toNat - R ^ d.toNat * e_tor) / R ^ d.toNat) *
            (∑ x ∈ C.Ω_E, (C.ψ x) ^ 2) := by
      rw [hΩ_ones, Finset.sum_sub_distrib, ← hΩ_ones]
      field_simp [hRd_pos.ne']
      ring
    rw [hsplit_vol]
    refine add_le_add le_rfl ?_
    have habs : (exchangeDensity d.toNat - R ^ d.toNat * e_tor) / R ^ d.toNat ≤
        seaBulkDefect d L W R μ / R ^ d.toNat :=
      div_le_div_of_nonneg_right (le_abs_self _) hRd_pos.le
    have hψ_nn : 0 ≤ ∑ x ∈ C.Ω_E, (C.ψ x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ((exchangeDensity d.toNat - R ^ d.toNat * e_tor) / R ^ d.toNat) *
            (∑ x ∈ C.Ω_E, (C.ψ x) ^ 2)
        ≤ (seaBulkDefect d L W R μ / R ^ d.toNat) * (∑ x ∈ C.Ω_E, (C.ψ x) ^ 2) :=
          mul_le_mul_of_nonneg_right habs hψ_nn
      _ ≤ (seaBulkDefect d L W R μ / R ^ d.toNat) * ((Finset.univ : Region d L).card : ℝ) :=
          mul_le_mul_of_nonneg_left hψ_sum_le
            (div_nonneg (abs_nonneg _) hRd_pos.le)
      _ = seaBulkDefect d L W R μ * vol d R (Finset.univ : Region d L) := by
          unfold vol
          ring
  -- 7. Assemble `r.excess W R μ Finset.univ`
  have h_rearrange :
      r.excess W R μ Finset.univ =
        (truncateKeep p C.χ_S C.hχ_S).excess W R μ I +
        (factorQbar W R r C.factorTilde Finset.univ - (truncateKeep p C.χ_S C.hχ_S).qbar W R I) -
        R ^ 2 * μ * factorTrace C.factorTilde Iᶜ +
        (kernelQbar W R r (C.seaDensity W μ) Finset.univ -
          R ^ 2 * μ * (ρ_sea * ∑ x : Sites d L, (C.ψ x) ^ 2) +
          exchangeDensity d.toNat * (C.Ω_E.card : ℝ) / R ^ d.toNat) := by
    unfold Pair.excess
    rw [hqbar_split, htrace_split, htrace_I, hsea_trace, hΩ_card]
    ring
  rw [h_rearrange]
  have hsea_comb :
      kernelQbar W R r (C.seaDensity W μ) Finset.univ -
          R ^ 2 * μ * (ρ_sea * ∑ x : Sites d L, (C.ψ x) ^ 2) +
          exchangeDensity d.toNat * (C.Ω_E.card : ℝ) / R ^ d.toNat ≤
        exchangeDensity d.toNat * (∑ x ∈ C.Ω_E, (1 - (C.ψ x) ^ 2)) / R ^ d.toNat +
          ρ_sea * seaMultiscaleGrad W R C.K_patch C.ψ C.ξ_E C.θ +
          seaBulkDefect d L W R μ * vol d R (Finset.univ : Region d L) := by
    have h1 := hsea_qbar_le.trans hsea_q_le
    have h2 :
        ((∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
          (R / (t : ℝ)) ^ 2 * (2 * (ρ_sea - G 0 (Pi.single a (t : ZMod L))))) *
            (∑ x : Sites d L, (C.ψ x) ^ 2)) -
          R ^ 2 * μ * (ρ_sea * ∑ x : Sites d L, (C.ψ x) ^ 2) =
        ((∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
          (R / (t : ℝ)) ^ 2 * (2 * (ρ_sea - G 0 (Pi.single a (t : ZMod L))))) -
            R ^ 2 * μ * ρ_sea) *
          (∑ x : Sites d L, (C.ψ x) ^ 2) := by ring
    linarith [h1, h2, hsea_vol]
  linarith [hqbar_tilde, hsea_comb]

/-- Large-torus convergence of `seaBulkDefect d L W R μ` to `0` at fixed balanced `(R, μ, W)`. -/
theorem eventually_seaBulkDefect_le (d : Dim) (W : Window) {R μ : ℝ}
    (hR : 0 < R) (hb : balanced d R μ W.n W.s) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ L : ℕ in Filter.atTop, ∀ [NeZero L], seaBulkDefect d L W R μ ≤ ξ := by
  let Lseq : ℕ → ℕ := fun m => m + 1
  have : ∀ m, NeZero (Lseq m) := fun m => ⟨Nat.succ_ne_zero m⟩
  have hLseq : Filter.Tendsto Lseq Filter.atTop Filter.atTop :=
    Filter.tendsto_add_atTop_nat 1
  have hconv := (tendsto_torus_sea_bulk d W hb Lseq hLseq).const_mul (R ^ d.toNat)
  have hlim : R ^ d.toNat * (exchangeDensity d.toNat / R ^ d.toNat) = exchangeDensity d.toNat :=
    mul_div_cancel₀ _ (pow_ne_zero d.toNat hR.ne')
  rw [hlim] at hconv
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hconv) ξ hξ
  filter_upwards [Filter.eventually_ge_atTop (N + 1)] with L hL _
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  have hm : N ≤ m := by omega
  have hdist := (hN m hm).le
  rw [Real.dist_eq, abs_sub_comm] at hdist
  exact hdist

end EnergyDecomposition

end TruncatedPair
end WeakExchange
