-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullCellsKernel
public import WeakExchange.FullCellsTrace
public import WeakExchange.FullCellsSea
import Mathlib

/-!
# Interior spin, trace-norm, and energy estimates on E-full cells (Remark 12.2 & Lemma 12.3)

Top-level assembly module for Section 12.2–12.3 of the weak-exchange `t-J` model:
* **Remark 12.2 (`g:rem:coarse`)**: invariance of `IsEFull`, `EFull`, and `Pair.eempty` under
  label refinements preserving `n` on `B ∩ E` and the conditional expectation of
  `1_{B ∩ E} Γ 1_{B ∩ E}` (`IsEFull.congr_block`, `EFull.congr_block`, `isEFull_of_law_mean`);
* **Quantitative interior theorem (`efull_interior_estimates_explicit`)**: explicit uniform-in-`R`
  bounds on `|N(x) - p| + ∑_a |∇_a N(x)|`, uniform-in-`v` (`|v| ≤ 1`) weighted integral bounds
  comparing `‖G‖_*²`, `‖∇_a G‖_*²`, and `⟨G, ∇_a G⟩_*` to the smoothed Fermi ball, and
  explicit finite-`R` modulated energy estimate on `Y`;
* **Lemma 12.3 (`lemma_12_3` and `lemma_12_3_d3`, `g:lem:full`)**: uniform-in-`R` interior spin
  and modulated energy estimates on an `E`-full cell `K` (`+ w^{d - 2}` in dimension `d`,
  specializing to `+ w` in `d = 3`);
* **Cell-adapted simple bounds (`cells_arbitrary_simple_bounds`, eq. (12.2) `g:eq:simple`)** and
  **Section 15 `Pair.full` corollary (`Pair.full_lemma_12_3`)**.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface
open HubbardTexture (Mom sq2)
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-! ### Numerical bound on `κ_d` -/

/-- Explicit numerical upper bound `κ_d ≤ 25` in both `d = 2` and `d = 3`. -/
lemma kappaConst_le_twenty_five (d : Dim) : kappaConst d ≤ 25 := by
  have ha_le := Sec1.exchangeDensity_le_two_dim d
  have ha_pos := Sec1.exchangeDensity_pos d
  have hL_pos := Sec1.fermiL1_pos d
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  unfold kappaConst
  cases d with
  | d2 =>
    have hratio : exchangeDensity Dim.d2.toNat / fermiL1 .d2 ≤ (25 : ℝ) ^ 2 := by
      unfold Dim.toNat Dim.toReal at ha_le
      unfold fermiL1 unitBallVol Dim.toNat Dim.toReal
      have h1 : exchangeDensity 2 /
          ((1 + (2 : ℝ) / 2)⁻¹ * (Real.pi / (2 * Real.pi) ^ 2)) =
          8 * Real.pi * exchangeDensity 2 := by
        field_simp [hpi_pos.ne']; ring
      rw [h1]
      nlinarith only [ha_le, ha_pos, hpi_lt, hpi_pos]
    have hpow : (exchangeDensity Dim.d2.toNat / fermiL1 .d2) ^ (2 / (2 + Dim.d2.toReal)) ≤
        ((25 : ℝ) ^ 2) ^ (2 / (2 + Dim.d2.toReal)) :=
      Real.rpow_le_rpow (div_nonneg ha_pos.le hL_pos.le) hratio (by norm_num [Dim.toReal])
    refine hpow.trans (le_of_eq ?_)
    simp only [Dim.toReal]
    rw [← Real.rpow_natCast (25 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 25)]
    norm_num
  | d3 =>
    have hratio : exchangeDensity Dim.d3.toNat / fermiL1 .d3 ≤ (5 : ℝ) ^ 5 := by
      unfold Dim.toNat Dim.toReal at ha_le
      unfold fermiL1 unitBallVol Dim.toNat Dim.toReal
      have h1 : exchangeDensity 3 /
          ((1 + (3 : ℝ) / 2)⁻¹ * ((4 * Real.pi / 3) / (2 * Real.pi) ^ 3)) =
          15 * Real.pi ^ 2 * exchangeDensity 3 := by
        field_simp [hpi_pos.ne']; ring
      have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith only [hpi_lt, hpi_pos]
      rw [h1]
      nlinarith only [ha_le, ha_pos, hpi2]
    have hpow : (exchangeDensity Dim.d3.toNat / fermiL1 .d3) ^ (2 / (Dim.d3.toReal + 2)) ≤
        ((5 : ℝ) ^ 5) ^ (2 / (Dim.d3.toReal + 2)) :=
      Real.rpow_le_rpow (div_nonneg ha_pos.le hL_pos.le) hratio (by norm_num [Dim.toReal])
    refine hpow.trans (le_of_eq ?_)
    simp only [Dim.toReal]
    rw [← Real.rpow_natCast (5 : ℝ) 5, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num

/-! ### Remark 12.2: Label-refinement and conditional-expectation invariance -/

section Remark12_2
variable {d : Dim} {L : ℕ} [NeZero L]

/-- **Remark 12.2 (`g:rem:coarse`, block invariance)**: `IsEFull` depends on `n` and `Γ` only
through `n|_{B ∩ E}` and `1_{B ∩ E} Γ 1_{B ∩ E}`. -/
theorem IsEFull.congr_block {R η' : ℝ} {B E : Region d L}
    {n₁ n₂ : Sites d L → Fin 3 → ℝ} {Γ₁ Γ₂ : Kernel d L} {χ₀ : Spinor}
    (hn : ∀ x ∈ B ∩ E, n₁ x = n₂ x)
    (hΓ : Pair.block (d := d) (B ∩ E) Γ₁ = Pair.block (d := d) (B ∩ E) Γ₂) :
    IsEFull d R η' B E n₁ Γ₁ χ₀ ↔ IsEFull d R η' B E n₂ Γ₂ χ₀ := by
  unfold IsEFull
  have hsum : (∑ x ∈ B ∩ E, ∑ j : Fin 3, (n₁ x j - blochVec χ₀ j) ^ 2) =
      ∑ x ∈ B ∩ E, ∑ j : Fin 3, (n₂ x j - blochVec χ₀ j) ^ 2 :=
    Finset.sum_congr rfl fun x hx => by rw [hn x hx]
  have hblk : Pair.block (d := d) (B ∩ E) (Γ₁ - Pair.ballKernel d L R χ₀) =
      Pair.block (d := d) (B ∩ E) (Γ₂ - Pair.ballKernel d L R χ₀) := by
    rw [block_sub, block_sub, hΓ]
  rw [hsum, hblk]

theorem EFull.congr_block {R η' : ℝ} {B E : Region d L}
    {n₁ n₂ : Sites d L → Fin 3 → ℝ} {Γ₁ Γ₂ : Kernel d L}
    (hn : ∀ x ∈ B ∩ E, n₁ x = n₂ x)
    (hΓ : Pair.block (d := d) (B ∩ E) Γ₁ = Pair.block (d := d) (B ∩ E) Γ₂) :
    EFull d R η' B E n₁ Γ₁ ↔ EFull d R η' B E n₂ Γ₂ :=
  exists_congr fun _ => IsEFull.congr_block hn hΓ

private lemma matTraceNorm_real_smul_le {n : Type*} [Fintype n] [DecidableEq n]
    {r : ℝ} (hr : 0 ≤ r) (A : Matrix n n ℂ) :
    Holes.matTraceNorm ((r : ℂ) • A) ≤ r * Holes.matTraceNorm A := by
  have heq : (r : ℂ) • A = Matrix.diagonal (fun _ : n => (r : ℂ)) * A * (1 : Matrix n n ℂ) := by
    rw [Matrix.mul_one]
    ext i j
    simp [Matrix.diagonal_mul]
  rw [heq]
  have hOp : OpBound (Matrix.diagonal (fun _ : n => (r : ℂ))) r :=
    opBound_diagonal _ hr fun _ => by simp [Complex.norm_real, Real.norm_of_nonneg hr]
  simpa using matTraceNorm_mul_mul_le hOp (OpBound.one n) A

private lemma matTraceNorm_sum_real_smul_le {ι n : Type*} [Fintype n] [DecidableEq n]
    (S : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (A : ι → Matrix n n ℂ) :
    Holes.matTraceNorm (∑ i ∈ S, (w i : ℂ) • A i) ≤
      ∑ i ∈ S, w i * Holes.matTraceNorm (A i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    obtain ⟨W, _, htr⟩ := exists_opBound_trace_eq_matTraceNorm (0 : Matrix n n ℂ)
    rw [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re] at htr
    linarith only [htr]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_nn : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hih := ih fun i hi => hw i (Finset.mem_insert_of_mem hi)
    calc Holes.matTraceNorm ((w a : ℂ) • A a + ∑ i ∈ s, (w i : ℂ) • A i)
        ≤ Holes.matTraceNorm ((w a : ℂ) • A a) +
            Holes.matTraceNorm (∑ i ∈ s, (w i : ℂ) • A i) :=
          Holes.matTraceNorm_add_le _ _
      _ ≤ w a * Holes.matTraceNorm (A a) + ∑ i ∈ s, w i * Holes.matTraceNorm (A i) :=
          add_le_add (matTraceNorm_real_smul_le ha_nn (A a)) hih

/-- **Remark 12.2 (`g:rem:coarse`, conditional expectation over finer labels)**:
if `1_{B ∩ E} Γ_coarse 1_{B ∩ E}` is the conditional expectation under `π : Law ι` of refined
density matrices `1_{B ∩ E} (Γ_fine i) 1_{B ∩ E}` that share the spin field `n` on `B ∩ E`, then
`E`-full bounds on the refined labels pass directly to `Γ_coarse` with tolerance `π.mean η_fine`. -/
theorem isEFull_of_law_mean {ι : Type} [Fintype ι] (π : Law ι)
    {R : ℝ} {η_fine : ι → ℝ} {B E : Region d L}
    {n : Sites d L → Fin 3 → ℝ} {Γ_coarse : Kernel d L} {Γ_fine : ι → Kernel d L}
    {χ₀ : Spinor} (hχ₀ : ∑ s : Fin 2, ‖χ₀ s‖ ^ 2 = 1)
    (hspin : (∑ x ∈ B ∩ E, ∑ j : Fin 3, (n x j - blochVec χ₀ j) ^ 2) / R ^ d.toNat ≤
      π.mean η_fine)
    (hcond : Pair.block (d := d) (B ∩ E) Γ_coarse =
      ∑ i : ι, (π.weight i : ℂ) • Pair.block (d := d) (B ∩ E) (Γ_fine i))
    (htr : ∀ i : ι, 0 < π.weight i →
      Holes.matTraceNorm
        (Pair.block (d := d) (B ∩ E) (Γ_fine i - Pair.ballKernel d L R χ₀)) ≤ η_fine i) :
    IsEFull d R (π.mean η_fine) B E n Γ_coarse χ₀ := by
  refine ⟨hχ₀, hspin, ?_⟩
  have hdiff : Pair.block (d := d) (B ∩ E) (Γ_coarse - Pair.ballKernel d L R χ₀) =
      ∑ i : ι, (π.weight i : ℂ) •
        Pair.block (d := d) (B ∩ E) (Γ_fine i - Pair.ballKernel d L R χ₀) := by
    rw [block_sub, hcond]
    have h1 : Pair.block (d := d) (B ∩ E) (Pair.ballKernel d L R χ₀) =
        ∑ i : ι, (π.weight i : ℂ) • Pair.block (d := d) (B ∩ E) (Pair.ballKernel d L R χ₀) := by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, π.total, Complex.ofReal_one, one_smul]
    conv_lhs => rhs; rw [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [block_sub, smul_sub]
  rw [hdiff]
  refine (matTraceNorm_sum_real_smul_le Finset.univ π.weight
    (fun i _ => π.nonnegative i) _).trans ?_
  unfold Law.mean
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (π.nonnegative i).eq_or_lt with heq | hpos
  · rw [← heq, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (htr i hpos) hpos.le

end Remark12_2

/-! ### Explicit finite-`R` interior estimates on an `E`-full cell -/

section ExplicitInterior
variable {d : Dim} {L : ℕ} [NeZero L]

/-- **Quantitative Lemma 12.3**: uniform-in-`R` spin, spin-gradient, weighted trace-norm
(uniform in `|v| ≤ 1` for `‖G‖_*²`, `‖∇_a G‖_*²`, and `⟨G, ∇_a G⟩_*`), and modulated energy
bounds on an `E`-full cell `B` for arbitrary finite `R > 0`. -/
theorem efull_interior_estimates_explicit {α : Type*} [Fintype α]
    {ς ζ R η' μ Cφ : ℝ}
    (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) (hζ : 0 < ζ) (hR : 0 < R)
    (hζR : 1 ≤ ζ * R) (hCφ : 0 ≤ Cφ)
    {kc : ℕ} (hL : 2 ^ kc ∣ L) (hL4 : 4 * (2 ^ kc) ≤ L)
    (hac_lo : ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ))
    (hac_hi : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hac_R : ((2 ^ kc : ℕ) : ℝ) + 1 ≤ R)
    {B E : Region d L} (hlift : CommonLift (B ∩ E))
    {n : Sites d L → Fin 3 → ℝ} {F : Matrix (Orb d L) α ℂ} {χ₀ : Spinor}
    (hefull : IsEFull d R η' B E n (F * Fᴴ) χ₀)
    (hη_small : spinOscFactor d ς ζ * Real.sqrt (max 0 η') ≤ 1 / 4)
    {M : Sites d L → Matrix (Fin 2) (Fin 2) ℂ}
    (hM_eq : ∀ x ∈ away d R Bᶜ ∩ away d (3 * ζ * R) Eᶜ,
      (3 / 4 : ℝ) ≤ euclidNorm3 (Whitney.whitneyS d L ς kc E n x) →
      M x = blochProj (unitVec3 (Whitney.whitneyS d L ς kc E n x))) :
    let N := Whitney.whitneyS d L ς kc E n
    let G := smoothedFactor d ς kc E M F
    let Γref := refSmoothedMatrix d L R kc B E χ₀
    let δN := spinOscFactor d ς ζ * Real.sqrt (max 0 η')
    let cK := (2 : ℝ) ^ (d.toNat + 1) / (ς * ζ)
    let trErr := η' + ((8 / 3 : ℝ) * δN) * (rhoStarConst d * vol d R (B ∩ E))
    (∀ x ∈ away d R Bᶜ ∩ away d (3 * ζ * R) Eᶜ,
      euclidNorm3 (N x - blochVec χ₀) +
        ∑ a : Fin d.toNat, euclidNorm3 (scaledGrad a R N x) ≤ δN ∧
      (3 / 4 : ℝ) ≤ euclidNorm3 (N x)) ∧
    (∀ (Y : Region d L),
      Y ⊆ away d (R + 1) Bᶜ → Y ⊆ away d (3 * ζ * R + 1) Eᶜ →
      (∀ v : Sites d L → ℝ, (∀ x ∈ Y, |v x| ≤ 1) →
        |∑ x ∈ Y, v x * ∑ s : Fin 2, ((G * Gᴴ) (x, s) (x, s) - Γref (x, s) (x, s)).re| ≤
          trErr ∧
        (∀ a : Fin d.toNat,
          let Da := scaledDiffMat d L a R
          |∑ x ∈ Y, v x * ∑ s : Fin 2,
              (((Da * G) * (Da * G)ᴴ) (x, s) (x, s) -
                (Da * Γref * Daᴴ) (x, s) (x, s)).re| ≤
            (1 + cK) ^ 2 * trErr) ∧
        (∀ a : Fin d.toNat,
          let Da := scaledDiffMat d L a R
          ‖∑ x ∈ Y, (v x : ℂ) * ∑ s : Fin 2,
              ((G * (Da * G)ᴴ) (x, s) (x, s) - (Γref * Daᴴ) (x, s) (x, s))‖ ≤
            (1 + cK) * trErr)) ∧
      (∀ φ : Sites d L → ℝ,
        (∀ x : Sites d L, 0 ≤ φ x ∧ φ x ≤ 1) →
        (∀ a : Fin d.toNat, ∀ x ∈ Y, |R * (φ (x + Pi.single a 1) - φ x)| ≤ Cφ) →
        smoothedGradEnergy d R Y (scalarSiteDiag d L φ * G) -
          μ * smoothedMass d Y (scalarSiteDiag d L φ * G) ≤
        targetBulkEnergy d R φ Y +
          (kappaConst d ^ 2 * rhoStarConst d * (((2 ^ kc : ℕ) : ℝ) / R) ^ 2 +
            |μ - kappaConst d| * rhoStarConst d +
            Cφ * kappaConst d * rhoStarConst d / R) * vol d R Y +
          ((d.toNat : ℝ) * (Cφ + 1 + cK) ^ 2 + |μ|) * trErr)) := by
  intro N G Γref δN cK trErr
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxB, hxE⟩
    have hbd := mean_spin_and_grad_le_uniform hς₀ hς₁ hζ hR hζR hL hac_lo hac_hi hac_R
      hefull.2.1 hxB hxE
    have hsum_nn : 0 ≤ ∑ a : Fin d.toNat, euclidNorm3 (scaledGrad a R N x) :=
      Finset.sum_nonneg fun _ _ => euclidNorm3_nonneg _
    have hdiff_le : euclidNorm3 (N x - blochVec χ₀) ≤ δN := by linarith
    exact ⟨hbd, euclidNorm3_ge_three_quarters_of_sub_le
      (euclidNorm3_blochVec_unit hefull.1) (hdiff_le.trans hη_small)⟩
  · intro Y hYB hYE
    have hYB0 : Y ⊆ away d R Bᶜ := hYB.trans (away_mono_dist (by linarith) Bᶜ)
    have hYE0 : Y ⊆ away d (3 * ζ * R) Eᶜ := hYE.trans (away_mono_dist (by linarith) Eᶜ)
    have hM_on_Y : ∀ x ∈ Y, (3 / 4 : ℝ) ≤ euclidNorm3 (N x) →
        M x = blochProj (unitVec3 (N x)) :=
      fun x hx => hM_eq x (Finset.mem_inter.mpr ⟨hYB0 hx, hYE0 hx⟩)
    have htr_dens : Holes.matTraceNorm (Pair.block (d := d) Y (G * Gᴴ - Γref)) ≤ trErr :=
      traceNorm_smoothed_density_sub_le hς₀ hς₁ hζ hR hζR hL hac_lo hac_hi hac_R
        hlift hYB0 hYE0 hefull hη_small hM_on_Y
    refine ⟨?_, ?_⟩
    · intro v hv
      refine ⟨?_, ?_, ?_⟩
      · have hrew : (∑ x ∈ Y, v x * ∑ s : Fin 2,
            ((G * Gᴴ) (x, s) (x, s) - Γref (x, s) (x, s)).re) =
            ∑ x ∈ Y, v x * ∑ s : Fin 2, ((G * Gᴴ - Γref) (x, s) (x, s)).re := by
          rfl
        rw [hrew]
        exact (abs_weighted_re_diag_sum_le_matTraceNorm Y (G * Gᴴ - Γref) v hv).trans htr_dens
      · intro a
        let Da := scaledDiffMat d L a R
        have h1id : scalarSiteDiag d L (fun _ : Sites d L => (1 : ℝ)) = 1 := by
          ext i j; by_cases h : i = j <;> simp [scalarSiteDiag, Matrix.one_apply, h]
        have htr_grad := traceNorm_modulated_grad_sub_le (Cφ := 0)
          hς₀ hς₁ hζ hR hζR le_rfl hL hac_lo hac_hi hac_R hlift hYB hYE hefull hη_small hM_eq
          a (φ := fun _ => 1) (fun _ _ => by simp) (fun _ _ => by simp)
        dsimp only at htr_grad
        rw [h1id, Matrix.mul_one] at htr_grad
        have hrew : (∑ x ∈ Y, v x * ∑ s : Fin 2,
            (((Da * G) * (Da * G)ᴴ) (x, s) (x, s) - (Da * Γref * Daᴴ) (x, s) (x, s)).re) =
            ∑ x ∈ Y, v x * ∑ s : Fin 2,
              (((Da * G) * (Da * G)ᴴ - Da * Γref * Daᴴ) (x, s) (x, s)).re := rfl
        change |∑ x ∈ Y, v x * ∑ s : Fin 2,
            (((Da * G) * (Da * G)ᴴ) (x, s) (x, s) - (Da * Γref * Daᴴ) (x, s) (x, s)).re| ≤
          (1 + cK) ^ 2 * trErr
        rw [hrew]
        refine (abs_weighted_re_diag_sum_le_matTraceNorm Y _ v hv).trans (htr_grad.trans ?_)
        dsimp only [trErr]
        linarith
      · intro a
        let Da := scaledDiffMat d L a R
        have htr_mix := traceNorm_mixed_grad_sub_le hς₀ hς₁ hζ hR hζR hL hac_lo hac_hi hac_R
          hlift hYB hYE hefull hη_small hM_eq a
        dsimp only at htr_mix
        have hrew : (∑ x ∈ Y, (v x : ℂ) * ∑ s : Fin 2,
            ((G * (Da * G)ᴴ) (x, s) (x, s) - (Γref * Daᴴ) (x, s) (x, s))) =
            ∑ x ∈ Y, (v x : ℂ) * ∑ s : Fin 2,
              ((G * (Da * G)ᴴ - Γref * Daᴴ) (x, s) (x, s)) := rfl
        change ‖∑ x ∈ Y, (v x : ℂ) * ∑ s : Fin 2,
            ((G * (Da * G)ᴴ) (x, s) (x, s) - (Γref * Daᴴ) (x, s) (x, s))‖ ≤
          (1 + cK) * trErr
        rw [hrew]
        refine (norm_weighted_diag_sum_le_matTraceNorm Y _ v hv).trans (htr_mix.trans ?_)
        dsimp only [trErr]
        linarith
    · intro φ hφ hφ_lip
      have hφ_abs : ∀ z : Sites d L, |φ z| ≤ 1 := fun z =>
        abs_le.mpr ⟨by linarith [(hφ z).1], (hφ z).2⟩
      have hφ_sq_abs : ∀ x ∈ Y, |(φ x) ^ 2| ≤ 1 := fun x _ => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        nlinarith [abs_nonneg (φ x), hφ_abs x]
      have hYB_ac : Y ⊆ away d (((2 ^ kc : ℕ) : ℝ) + 1) Bᶜ :=
        hYB.trans (away_mono_dist (by linarith) Bᶜ)
      have hYE_ac : Y ⊆ away d (((2 ^ kc : ℕ) : ℝ) + 1) Eᶜ :=
        hYE.trans (away_mono_dist (by nlinarith) Eᶜ)
      have href_en := refSmoothedMatrix_modulated_energy_le (μ := μ)
        hR hCφ hL4 hlift hYB_ac hYE_ac hefull.1
        (fun x _ => hφ_abs x) hφ_lip
      dsimp only at href_en
      have hgrad_diff :
          smoothedGradEnergy d R Y (scalarSiteDiag d L φ * G) -
            (∑ a : Fin d.toNat, ∑ x ∈ Y, ∑ s : Fin 2,
              let Dφ := scaledDiffMat d L a R * scalarSiteDiag d L φ
              ((Dφ * Γref * Dφᴴ) (x, s) (x, s)).re) ≤
          (d.toNat : ℝ) * (Cφ + 1 + cK) ^ 2 * trErr := by
        rw [smoothedGradEnergy_modulated_eq hR.le Y φ G, ← Finset.sum_sub_distrib]
        have haxis : ∀ a : Fin d.toNat,
            (∑ x ∈ Y, ∑ s : Fin 2,
                let Dφ := scaledDiffMat d L a R * scalarSiteDiag d L φ
                (((Dφ * G) * (Dφ * G)ᴴ) (x, s) (x, s)).re) -
              (∑ x ∈ Y, ∑ s : Fin 2,
                let Dφ := scaledDiffMat d L a R * scalarSiteDiag d L φ
                ((Dφ * Γref * Dφᴴ) (x, s) (x, s)).re) ≤
            (Cφ + 1 + cK) ^ 2 * trErr := by
          intro a
          let Dφ := scaledDiffMat d L a R * scalarSiteDiag d L φ
          have h1 : (∑ x ∈ Y, ∑ s : Fin 2, (((Dφ * G) * (Dφ * G)ᴴ) (x, s) (x, s)).re) -
              (∑ x ∈ Y, ∑ s : Fin 2, ((Dφ * Γref * Dφᴴ) (x, s) (x, s)).re) =
              ∑ x ∈ Y, (1 : ℝ) * ∑ s : Fin 2,
                ((((Dφ * G) * (Dφ * G)ᴴ - Dφ * Γref * Dφᴴ) (x, s) (x, s))).re := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [one_mul, ← Finset.sum_sub_distrib]
            rfl
          rw [h1]
          have habs := abs_weighted_re_diag_sum_le_matTraceNorm Y
            ((Dφ * G) * (Dφ * G)ᴴ - Dφ * Γref * Dφᴴ) (fun _ => 1) (fun _ _ => by simp)
          have htr := traceNorm_modulated_grad_sub_le hς₀ hς₁ hζ hR hζR hCφ hL
            hac_lo hac_hi hac_R hlift hYB hYE hefull hη_small hM_eq
            a (fun x _ => hφ_abs _) (hφ_lip a)
          dsimp only at htr
          refine (le_abs_self _).trans (habs.trans (htr.trans ?_))
          dsimp only [trErr]
          linarith
        calc ∑ a : Fin d.toNat, _
            ≤ ∑ _a : Fin d.toNat, (Cφ + 1 + cK) ^ 2 * trErr :=
              Finset.sum_le_sum fun a _ => haxis a
          _ = (d.toNat : ℝ) * (Cφ + 1 + cK) ^ 2 * trErr := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      have hmass_diff :
          |(∑ x ∈ Y, (φ x) ^ 2 * ∑ s : Fin 2, (Γref (x, s) (x, s)).re) -
            smoothedMass d Y (scalarSiteDiag d L φ * G)| ≤ trErr := by
        rw [smoothedMass_modulated_eq, abs_sub_comm]
        have h1 : (∑ x ∈ Y, (φ x) ^ 2 * ∑ s : Fin 2, ((G * Gᴴ) (x, s) (x, s)).re) -
            (∑ x ∈ Y, (φ x) ^ 2 * ∑ s : Fin 2, (Γref (x, s) (x, s)).re) =
            ∑ x ∈ Y, (φ x) ^ 2 * ∑ s : Fin 2, ((G * Gᴴ - Γref) (x, s) (x, s)).re := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          rfl
        rw [h1]
        exact (abs_weighted_re_diag_sum_le_matTraceNorm Y (G * Gᴴ - Γref)
          (fun x => (φ x) ^ 2) hφ_sq_abs).trans htr_dens
      have hμ_diff :
          μ * ((∑ x ∈ Y, (φ x) ^ 2 * ∑ s : Fin 2, (Γref (x, s) (x, s)).re) -
            smoothedMass d Y (scalarSiteDiag d L φ * G)) ≤ |μ| * trErr := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hmass_diff (abs_nonneg μ)
      linarith

end ExplicitInterior

/-! ### Lemma 12.3: Uniform-in-`R` interior spin and energy bounds on an `E`-full cell -/

section Lemma12_3

/-- **Lemma 12.3 (`g:lem:full`, general dimension `d ∈ {2, 3}`)**:
for every cell width `w ≥ 2`, collar ratio parameter `0 < c₀ ≤ 1 / 100` (`ζ = c₀ / w`),
Whitney scale ratio `0 < ς ≤ 1`, and modulation Lipschitz constant `Cφ ≥ 0`, there exist
explicit positive thresholds `η'₀ > 0`, `δμ > 0`, and `R₀ ≥ 1` (depending only on
`d, w, ς, c₀, Cφ`, uniformly in `R` and `L`) such that on any `E`-full cell `K` (`B_K = K.large z`)
with `R ≥ R₀`, `80 w R ≤ L`, `2^kc ∣ L`, `ς ζ R / 2 ≤ 2^kc ≤ ς ζ R`, `η' ≤ η'₀`, and
`|μ - κ_d| ≤ δμ`:
1. `|N(x) - p| + ∑_a |∇_a N(x)| ≤ w⁻³` (and `|N(x)| ≥ 3/4`) for all `x ∈ B_K` at scaled distance
   at least `1` from `B_Kᶜ` with `u(x) ≥ 3 ζ`;
2. for every `Y ⊆ K ∩ {u ≥ 4 ζ}` and every `0 ≤ φ ≤ 1` with `|∇_a φ| ≤ Cφ` on `Y`,
   `∫_Y (‖∇(φ G)‖_*² - μ ‖φ G‖_*²) dx ≤ ∫_Y (-a φ² + ρ_F |∇ φ|²) dx + w^{d - 2}`. -/
theorem lemma_12_3 (d : Dim) {w ς c₀ Cφ : ℝ}
    (hw : 2 ≤ w) (hς₀ : 0 < ς) (hς₁ : ς ≤ 1)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 100) (hCφ : 0 ≤ Cφ) :
    let ζ := c₀ / w
    ∃ (η'₀ δμ R₀ : ℝ), 0 < η'₀ ∧ 0 < δμ ∧ 1 ≤ R₀ ∧
      ∀ {L : ℕ} [NeZero L] {α : Type*} [Fintype α] {R η' μ : ℝ},
        R₀ ≤ R → 80 * w * R ≤ (L : ℝ) → η' ≤ η'₀ → |μ - kappaConst d| ≤ δμ →
        ∀ {kc : ℕ}, 2 ^ kc ∣ L →
          ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ) → ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R →
          ∀ (K : Cells d L R w) (z : Sites d L) (E : Region d L)
            {n : Sites d L → Fin 3 → ℝ} {F : Matrix (Orb d L) α ℂ} {χ₀ : Spinor},
            IsEFull d R η' (K.large z) E n (F * Fᴴ) χ₀ →
            ∀ {M : Sites d L → Matrix (Fin 2) (Fin 2) ℂ},
              (∀ x ∈ away d R (K.large z)ᶜ ∩ away d (3 * ζ * R) Eᶜ,
                (3 / 4 : ℝ) ≤ euclidNorm3 (Whitney.whitneyS d L ς kc E n x) →
                M x = blochProj (unitVec3 (Whitney.whitneyS d L ς kc E n x))) →
              let N := Whitney.whitneyS d L ς kc E n
              let G := smoothedFactor d ς kc E M F
              (∀ x ∈ away d R (K.large z)ᶜ ∩ away d (3 * ζ * R) Eᶜ,
                euclidNorm3 (N x - blochVec χ₀) +
                  ∑ a : Fin d.toNat, euclidNorm3 (scaledGrad a R N x) ≤ (w ^ 3)⁻¹ ∧
                (3 / 4 : ℝ) ≤ euclidNorm3 (N x)) ∧
              (∀ Y : Region d L, Y ⊆ K.box z ∩ away d (4 * ζ * R) Eᶜ →
                ∀ φ : Sites d L → ℝ,
                  (∀ x : Sites d L, 0 ≤ φ x ∧ φ x ≤ 1) →
                  (∀ a : Fin d.toNat, ∀ x ∈ Y, |R * (φ (x + Pi.single a 1) - φ x)| ≤ Cφ) →
                  smoothedGradEnergy d R Y (scalarSiteDiag d L φ * G) -
                    μ * smoothedMass d Y (scalarSiteDiag d L φ * G) ≤
                  targetBulkEnergy d R φ Y + w ^ (d.toNat - 2)) := by
  intro ζ
  have hw_pos : 0 < w := by linarith only [hw]
  have hζ_pos : 0 < ζ := div_pos hc₀_pos hw_pos
  have hζ_le : ζ ≤ 1 / 200 := by
    dsimp only [ζ]
    rw [div_le_iff₀ hw_pos]
    linarith only [hc₀_le, hw]
  let E_target : ℝ := w ^ (d.toNat - 2)
  have hE_pos : 0 < E_target := pow_pos hw_pos _
  let cK : ℝ := (2 : ℝ) ^ (d.toNat + 1) / (ς * ζ)
  let S : ℝ := spinOscFactor d ς ζ + 1
  have hS_pos : 0 < S := add_pos_of_nonneg_of_pos (spinOscFactor_nonneg d ς ζ) zero_lt_one
  let M₁ : ℝ := 3 * (Cφ + 1 + cK) ^ 2 + 27
  have hM₁_pos : 0 < M₁ := by dsimp only [M₁]; positivity
  let M₂ : ℝ := (8 / 3 : ℝ) * (40 * w + 3) ^ d.toNat + 1
  have hM₂_pos : 0 < M₂ := by dsimp only [M₂]; positivity
  have hthresh : ∃ (η'₀ δμ R₀ : ℝ),
      0 < η'₀ ∧ 0 < δμ ∧ 1 ≤ R₀ ∧
      2 ≤ R₀ ∧ 2 / ζ ≤ R₀ ∧
      100 * (Cφ + 1) * (w / 4) ^ d.toNat / E_target ≤ R₀ ∧
      δμ ≤ 1 ∧ δμ ≤ (1 / 4 : ℝ) * E_target / ((w / 4) ^ d.toNat + 1) ∧
      Real.sqrt η'₀ ≤ (w ^ 3)⁻¹ / S ∧
      M₁ * η'₀ ≤ (1 / 8 : ℝ) * E_target ∧
      Real.sqrt η'₀ ≤ (1 / 8 : ℝ) * E_target / (M₁ * M₂ * S) := by
    let η'₀ : ℝ :=
      min (((w ^ 3)⁻¹ / S) ^ 2)
        (min ((1 / 8 : ℝ) * E_target / M₁) (((1 / 8 : ℝ) * E_target / (M₁ * M₂ * S)) ^ 2))
    let δμ : ℝ := min 1 ((1 / 4 : ℝ) * E_target / ((w / 4) ^ d.toNat + 1))
    let R₀ : ℝ := max (2 / ζ) (100 * (Cφ + 1) * (w / 4) ^ d.toNat / E_target + 2)
    have hR2 : (2 : ℝ) ≤ R₀ :=
      (le_add_of_nonneg_left (by positivity)).trans (le_max_right _ _)
    have hRφ : 100 * (Cφ + 1) * (w / 4) ^ d.toNat / E_target ≤ R₀ :=
      (le_add_of_nonneg_right (by norm_num)).trans (le_max_right _ _)
    have hη1 : Real.sqrt η'₀ ≤ (w ^ 3)⁻¹ / S := by
      calc Real.sqrt η'₀ ≤ Real.sqrt (((w ^ 3)⁻¹ / S) ^ 2) :=
            Real.sqrt_le_sqrt (min_le_left _ _)
        _ = (w ^ 3)⁻¹ / S := Real.sqrt_sq (by positivity)
    have hη2 : M₁ * η'₀ ≤ (1 / 8 : ℝ) * E_target := by
      have h : η'₀ ≤ (1 / 8 : ℝ) * E_target / M₁ :=
        (min_le_right _ _).trans (min_le_left _ _)
      rwa [le_div_iff₀ hM₁_pos, mul_comm] at h
    have hη3 : Real.sqrt η'₀ ≤ (1 / 8 : ℝ) * E_target / (M₁ * M₂ * S) := by
      calc Real.sqrt η'₀ ≤ Real.sqrt (((1 / 8 : ℝ) * E_target / (M₁ * M₂ * S)) ^ 2) :=
            Real.sqrt_le_sqrt ((min_le_right _ _).trans (min_le_right _ _))
        _ = (1 / 8 : ℝ) * E_target / (M₁ * M₂ * S) := Real.sqrt_sq (by positivity)
    exact ⟨η'₀, δμ, R₀, by positivity, by positivity, by linarith only [hR2],
      hR2, le_max_left _ _, hRφ, min_le_left _ _, min_le_right _ _, hη1, hη2, hη3⟩
  obtain ⟨η'₀, δμ, R₀, hη'₀_pos, hδμ_pos, hR₀_ge1,
    hR₀_2, hR₀_ζ, hR₀_φ, hδμ_1, hδμ_2, hη_w3, hη_M1, hη_M2⟩ := hthresh
  refine ⟨η'₀, δμ, R₀, hη'₀_pos, hδμ_pos, hR₀_ge1, ?_⟩
  intro L _ α _ R η' μ hR hL_large hη' hμ kc hL_dvd hac_lo hac_hi K z E n F χ₀ hefull M hM_eq N G
  have hR1 : 1 ≤ R := hR₀_ge1.trans hR
  have hR_pos : 0 < R := by linarith only [hR1]
  have hR2 : 2 ≤ R := hR₀_2.trans hR
  have hζR : 2 ≤ ζ * R := by
    have h1 : 2 ≤ R * ζ := (div_le_iff₀ hζ_pos).mp (hR₀_ζ.trans hR)
    linarith only [h1]
  have hςζ_le : ς * ζ ≤ 1 / 2 := by
    calc ς * ζ ≤ 1 * (1 / 200) := mul_le_mul hς₁ hζ_le hζ_pos.le zero_le_one
      _ ≤ 1 / 2 := by norm_num
  have hac_hi_R : ((2 ^ kc : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * R :=
    hac_hi.trans (mul_le_mul_of_nonneg_right hςζ_le hR_pos.le)
  have hac_R : ((2 ^ kc : ℕ) : ℝ) + 1 ≤ R := by linarith only [hac_hi_R, hR2]
  have hwR : 2 * R ≤ w * R := mul_le_mul_of_nonneg_right hw hR_pos.le
  have hL4 : 4 * (2 ^ kc) ≤ L := by
    have hreal : ((4 * (2 ^ kc) : ℕ) : ℝ) ≤ (L : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have h80 : 160 * R ≤ 80 * w * R := by
        calc 160 * R = 80 * (2 * R) := by ring
          _ ≤ 80 * (w * R) := mul_le_mul_of_nonneg_left hwR (by norm_num)
          _ = 80 * w * R := by ring
      linarith only [hac_hi_R, h80, hL_large]
    exact_mod_cast hreal
  have hlift : CommonLift (K.large z ∩ E) :=
    (K.large_commonLift hL_large z).mono Finset.inter_subset_left
  have hsqrt_le : Real.sqrt (max 0 η') ≤ Real.sqrt η'₀ :=
    Real.sqrt_le_sqrt (max_le hη'₀_pos.le hη')
  have hδN_w3 : spinOscFactor d ς ζ * Real.sqrt (max 0 η') ≤ (w ^ 3)⁻¹ := by
    have hosc_le : spinOscFactor d ς ζ ≤ S := by dsimp only [S]; linarith only
    calc spinOscFactor d ς ζ * Real.sqrt (max 0 η')
        ≤ S * ((w ^ 3)⁻¹ / S) :=
          mul_le_mul hosc_le (hsqrt_le.trans hη_w3) (Real.sqrt_nonneg _) hS_pos.le
      _ = (w ^ 3)⁻¹ := mul_div_cancel₀ _ hS_pos.ne'
  have hw3_inv_le : (w ^ 3)⁻¹ ≤ (1 / 4 : ℝ) := by
    have hw3 : (4 : ℝ) ≤ w ^ 3 := by
      have h23 : (2 : ℝ) ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ (by norm_num) hw 3
      linarith only [h23]
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hw3
  have hη_small : spinOscFactor d ς ζ * Real.sqrt (max 0 η') ≤ 1 / 4 :=
    hδN_w3.trans hw3_inv_le
  have hexpl := efull_interior_estimates_explicit (μ := μ)
    hς₀ hς₁ hζ_pos hR_pos (by linarith only [hζR]) hCφ hL_dvd hL4 hac_lo hac_hi hac_R
    hlift hefull hη_small hM_eq
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := hexpl.1 x hx
    exact ⟨h1.trans hδN_w3, h2⟩
  · intro Y hY φ hφ hφ_lip
    have hYB : Y ⊆ away d (R + 1) (K.large z)ᶜ := by
      refine (hY.trans Finset.inter_subset_left).trans ?_
      refine (K.box_subset_away_large_compl z).trans ?_
      have hdist : R + 1 ≤ 19 * w * R := by
        have : 19 * (2 * R) ≤ 19 * (w * R) := mul_le_mul_of_nonneg_left hwR (by norm_num)
        linarith only [this, hR2]
      exact away_mono_dist hdist _
    have hYE : Y ⊆ away d (3 * ζ * R + 1) Eᶜ :=
      (hY.trans Finset.inter_subset_right).trans (away_mono_dist (by linarith only [hζR]) Eᶜ)
    have hen := (hexpl.2 Y hYB hYE).2 φ hφ hφ_lip
    have hvolY : vol d R Y ≤ (w / 4) ^ d.toNat := by
      have hcard : (Y.card : ℝ) ≤ ((K.box z).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (hY.trans Finset.inter_subset_left)
      exact (div_le_div_of_nonneg_right hcard (pow_nonneg hR_pos.le _)).trans (K.vol_box_le hR_pos z)
    have hvolBE : vol d R (K.large z ∩ E) ≤ (40 * w + 3) ^ d.toNat := by
      have hcard : ((K.large z ∩ E).card : ℝ) ≤ ((K.large z).card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      exact (div_le_div_of_nonneg_right hcard (pow_nonneg hR_pos.le _)).trans
        (K.vol_large_le_full hR1 hw_pos.le z)
    have hvolY_nn : 0 ≤ vol d R Y := div_nonneg (Nat.cast_nonneg _) (pow_nonneg hR_pos.le _)
    have hvolBE_nn : 0 ≤ vol d R (K.large z ∩ E) :=
      div_nonneg (Nat.cast_nonneg _) (pow_nonneg hR_pos.le _)
    have hκ25 : kappaConst d ≤ 25 := kappaConst_le_twenty_five d
    have hκ_pos : 0 < kappaConst d := Sec1.kappaConst_pos d
    have hρ1 : rhoStarConst d ≤ 1 := (Sec1.rhoStar_lt_one d).le
    have hρ_pos : 0 < rhoStarConst d := Sec1.rhoStarConst_pos d
    -- Quarter 1: convolution smoothing error ≤ (1/4) E_target
    have hQ1 : kappaConst d ^ 2 * rhoStarConst d * (((2 ^ kc : ℕ) : ℝ) / R) ^ 2 * vol d R Y ≤
        (1 / 4 : ℝ) * E_target := by
      have hrat : ((2 ^ kc : ℕ) : ℝ) / R ≤ c₀ / w := by
        rw [div_le_iff₀ hR_pos]
        have : ς * ζ ≤ ζ := mul_le_of_le_one_left hζ_pos.le hς₁
        exact hac_hi.trans (mul_le_mul_of_nonneg_right this hR_pos.le)
      have hκρ : kappaConst d ^ 2 * rhoStarConst d ≤ 625 := by
        have hκ2 : kappaConst d ^ 2 ≤ 625 :=
          (pow_le_pow_left₀ hκ_pos.le hκ25 2).trans (by norm_num)
        calc kappaConst d ^ 2 * rhoStarConst d
            ≤ 625 * 1 := mul_le_mul hκ2 hρ1 hρ_pos.le (by norm_num)
          _ = 625 := mul_one _
      have hprod1 : kappaConst d ^ 2 * rhoStarConst d * (((2 ^ kc : ℕ) : ℝ) / R) ^ 2 * vol d R Y ≤
          625 * (c₀ / w) ^ 2 * (w / 4) ^ d.toNat := by
        have ha : (((2 ^ kc : ℕ) : ℝ) / R) ^ 2 ≤ (c₀ / w) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hrat 2
        calc kappaConst d ^ 2 * rhoStarConst d * (((2 ^ kc : ℕ) : ℝ) / R) ^ 2 * vol d R Y
            ≤ (625 * (c₀ / w) ^ 2) * (w / 4) ^ d.toNat :=
              mul_le_mul (mul_le_mul hκρ ha (sq_nonneg _) (by norm_num))
                hvolY hvolY_nn (by positivity)
          _ = 625 * (c₀ / w) ^ 2 * (w / 4) ^ d.toNat := by ring
      refine hprod1.trans ?_
      have hc0_2 : c₀ ^ 2 ≤ 1 / 10000 :=
        (pow_le_pow_left₀ hc₀_pos.le hc₀_le 2).trans (by norm_num)
      cases d with
      | d2 =>
        dsimp only [E_target, Dim.toNat]
        have heq : 625 * (c₀ / w) ^ 2 * (w / 4) ^ 2 = (625 / 16 : ℝ) * c₀ ^ 2 := by
          field_simp [hw_pos.ne']; ring
        rw [heq]
        norm_num
        linarith only [hc0_2]
      | d3 =>
        dsimp only [E_target, Dim.toNat]
        have heq : 625 * (c₀ / w) ^ 2 * (w / 4) ^ 3 = (625 / 64 : ℝ) * c₀ ^ 2 * w := by
          field_simp [hw_pos.ne']; ring
        rw [heq, show 3 - 2 = 1 by rfl, pow_one]
        have hcoef : (625 / 64 : ℝ) * c₀ ^ 2 ≤ 1 / 4 := by linarith only [hc0_2]
        exact mul_le_mul_of_nonneg_right hcoef hw_pos.le
    -- Quarter 2: chemical potential deviation ≤ (1/4) E_target
    have hQ2 : |μ - kappaConst d| * rhoStarConst d * vol d R Y ≤ (1 / 4 : ℝ) * E_target := by
      have hμ_le : |μ - kappaConst d| ≤ (1 / 4 : ℝ) * E_target / ((w / 4) ^ d.toNat + 1) :=
        hμ.trans hδμ_2
      have hden_pos : 0 < (w / 4) ^ d.toNat + 1 := by positivity
      calc |μ - kappaConst d| * rhoStarConst d * vol d R Y
          ≤ ((1 / 4 : ℝ) * E_target / ((w / 4) ^ d.toNat + 1)) * 1 * (w / 4) ^ d.toNat := by
            refine mul_le_mul (mul_le_mul hμ_le hρ1 hρ_pos.le (by positivity))
              hvolY hvolY_nn (by positivity)
        _ ≤ ((1 / 4 : ℝ) * E_target / ((w / 4) ^ d.toNat + 1)) * ((w / 4) ^ d.toNat + 1) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
        _ = (1 / 4 : ℝ) * E_target := div_mul_cancel₀ _ hden_pos.ne'
    -- Quarter 3: O(1/R) modulation shift term ≤ (1/4) E_target
    have hQ3 : (Cφ * kappaConst d * rhoStarConst d / R) * vol d R Y ≤ (1 / 4 : ℝ) * E_target := by
      have hR_ge : 100 * (Cφ + 1) * (w / 4) ^ d.toNat / E_target ≤ R := hR₀_φ.trans hR
      have hnum : Cφ * kappaConst d * rhoStarConst d * vol d R Y ≤
          25 * (Cφ + 1) * (w / 4) ^ d.toNat := by
        have hκρ25 : kappaConst d * rhoStarConst d ≤ 25 := by
          calc kappaConst d * rhoStarConst d
              ≤ 25 * 1 := mul_le_mul hκ25 hρ1 hρ_pos.le (by norm_num)
            _ = 25 := mul_one _
        have h1 : Cφ * (kappaConst d * rhoStarConst d) ≤ (Cφ + 1) * 25 :=
          mul_le_mul (by linarith only) hκρ25 (mul_nonneg hκ_pos.le hρ_pos.le)
            (by linarith only [hCφ])
        have h1' : Cφ * kappaConst d * rhoStarConst d ≤ 25 * (Cφ + 1) := by linarith only [h1]
        exact mul_le_mul h1' hvolY hvolY_nn (by positivity)
      rw [div_mul_eq_mul_div, div_le_iff₀ hR_pos]
      calc Cφ * kappaConst d * rhoStarConst d * vol d R Y
          ≤ 25 * (Cφ + 1) * (w / 4) ^ d.toNat := hnum
        _ = (1 / 4 : ℝ) * E_target *
              (100 * (Cφ + 1) * (w / 4) ^ d.toNat / E_target) := by
            field_simp [hE_pos.ne']; ring
        _ ≤ (1 / 4 : ℝ) * E_target * R :=
            mul_le_mul_of_nonneg_left hR_ge (by positivity)
    -- Quarter 4: trace-norm perturbation error ≤ (1/4) E_target
    have hQ4 : ((d.toNat : ℝ) * (Cφ + 1 + cK) ^ 2 + |μ|) *
        (η' + ((8 / 3 : ℝ) * (spinOscFactor d ς ζ * Real.sqrt (max 0 η'))) *
          (rhoStarConst d * vol d R (K.large z ∩ E))) ≤ (1 / 4 : ℝ) * E_target := by
      have hμ_abs : |μ| ≤ 26 := by
        have h1 : |μ - kappaConst d| ≤ 1 := hμ.trans hδμ_1
        have h2 := abs_sub_abs_le_abs_sub μ (kappaConst d)
        rw [abs_of_pos hκ_pos] at h2
        linarith only [h1, h2, hκ25]
      have hd_le : (d.toNat : ℝ) ≤ 3 := by cases d <;> norm_num [Dim.toNat]
      have hM₁_bd : (d.toNat : ℝ) * (Cφ + 1 + cK) ^ 2 + |μ| ≤ M₁ := by
        have h1 : (d.toNat : ℝ) * (Cφ + 1 + cK) ^ 2 ≤ 3 * (Cφ + 1 + cK) ^ 2 :=
          mul_le_mul_of_nonneg_right hd_le (sq_nonneg _)
        dsimp only [M₁]
        linarith only [h1, hμ_abs]
      have hη_part1 : M₁ * η' ≤ (1 / 8 : ℝ) * E_target :=
        (mul_le_mul_of_nonneg_left hη' hM₁_pos.le).trans hη_M1
      have hη_part2 : M₁ *
          (((8 / 3 : ℝ) * (spinOscFactor d ς ζ * Real.sqrt (max 0 η'))) *
            (rhoStarConst d * vol d R (K.large z ∩ E))) ≤ (1 / 8 : ℝ) * E_target := by
        have hsq : Real.sqrt (max 0 η') ≤ (1 / 8 : ℝ) * E_target / (M₁ * M₂ * S) :=
          hsqrt_le.trans hη_M2
        have hρvol : (8 / 3 : ℝ) * (rhoStarConst d * vol d R (K.large z ∩ E)) ≤ M₂ := by
          dsimp only [M₂]
          have hrv : rhoStarConst d * vol d R (K.large z ∩ E) ≤ 1 * (40 * w + 3) ^ d.toNat :=
            mul_le_mul hρ1 hvolBE hvolBE_nn zero_le_one
          linarith only [hrv]
        have hosc : spinOscFactor d ς ζ ≤ S := by dsimp only [S]; linarith only
        calc M₁ * (((8 / 3 : ℝ) * (spinOscFactor d ς ζ * Real.sqrt (max 0 η'))) *
              (rhoStarConst d * vol d R (K.large z ∩ E)))
            = M₁ * ((8 / 3 : ℝ) * (rhoStarConst d * vol d R (K.large z ∩ E))) *
                spinOscFactor d ς ζ * Real.sqrt (max 0 η') := by ring
          _ ≤ M₁ * M₂ * S * ((1 / 8 : ℝ) * E_target / (M₁ * M₂ * S)) := by
              have ha : M₁ * ((8 / 3 : ℝ) * (rhoStarConst d * vol d R (K.large z ∩ E))) ≤
                  M₁ * M₂ := mul_le_mul_of_nonneg_left hρvol hM₁_pos.le
              have hb : M₁ * ((8 / 3 : ℝ) * (rhoStarConst d * vol d R (K.large z ∩ E))) *
                  spinOscFactor d ς ζ ≤ M₁ * M₂ * S :=
                mul_le_mul ha hosc (spinOscFactor_nonneg d ς ζ) (by positivity)
              exact mul_le_mul hb hsq (Real.sqrt_nonneg _) (by positivity)
          _ = (1 / 8 : ℝ) * E_target := mul_div_cancel₀ _ (by positivity)
      by_cases htr_nn : 0 ≤ η' +
          ((8 / 3 : ℝ) * (spinOscFactor d ς ζ * Real.sqrt (max 0 η'))) *
            (rhoStarConst d * vol d R (K.large z ∩ E))
      · calc ((d.toNat : ℝ) * (Cφ + 1 + cK) ^ 2 + |μ|) *
              (η' + ((8 / 3 : ℝ) * (spinOscFactor d ς ζ * Real.sqrt (max 0 η'))) *
                (rhoStarConst d * vol d R (K.large z ∩ E)))
            ≤ M₁ * (η' + ((8 / 3 : ℝ) * (spinOscFactor d ς ζ * Real.sqrt (max 0 η'))) *
                (rhoStarConst d * vol d R (K.large z ∩ E))) :=
              mul_le_mul_of_nonneg_right hM₁_bd htr_nn
          _ = M₁ * η' + M₁ * (((8 / 3 : ℝ) * (spinOscFactor d ς ζ * Real.sqrt (max 0 η'))) *
                (rhoStarConst d * vol d R (K.large z ∩ E))) := by ring
          _ ≤ (1 / 4 : ℝ) * E_target := by linarith only [hη_part1, hη_part2]
      · push Not at htr_nn
        have hcoeff_nn : 0 ≤ (d.toNat : ℝ) * (Cφ + 1 + cK) ^ 2 + |μ| := by positivity
        have hneg : ((d.toNat : ℝ) * (Cφ + 1 + cK) ^ 2 + |μ|) *
            (η' + ((8 / 3 : ℝ) * (spinOscFactor d ς ζ * Real.sqrt (max 0 η'))) *
              (rhoStarConst d * vol d R (K.large z ∩ E))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hcoeff_nn htr_nn.le
        linarith only [hneg, hE_pos]
    have herr_expand :
        (kappaConst d ^ 2 * rhoStarConst d * (((2 ^ kc : ℕ) : ℝ) / R) ^ 2 +
          |μ - kappaConst d| * rhoStarConst d +
          Cφ * kappaConst d * rhoStarConst d / R) * vol d R Y =
        kappaConst d ^ 2 * rhoStarConst d * (((2 ^ kc : ℕ) : ℝ) / R) ^ 2 * vol d R Y +
          |μ - kappaConst d| * rhoStarConst d * vol d R Y +
          (Cφ * kappaConst d * rhoStarConst d / R) * vol d R Y := by ring
    rw [herr_expand] at hen
    dsimp only [E_target] at hQ1 hQ2 hQ3 hQ4
    linarith only [hen, hQ1, hQ2, hQ3, hQ4]

/-- **Lemma 12.3 in three dimensions (`d = .d3`, `g:lem:full`)** with literal `+ w` on the
right-hand side of the modulated energy inequality and `w⁻³` on the right-hand side of the
mean spin + spin-gradient estimate. -/
theorem lemma_12_3_d3 {w ς c₀ Cφ : ℝ}
    (hw : 2 ≤ w) (hς₀ : 0 < ς) (hς₁ : ς ≤ 1)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 100) (hCφ : 0 ≤ Cφ) :
    let ζ := c₀ / w
    ∃ (η'₀ δμ R₀ : ℝ), 0 < η'₀ ∧ 0 < δμ ∧ 1 ≤ R₀ ∧
      ∀ {L : ℕ} [NeZero L] {α : Type*} [Fintype α] {R η' μ : ℝ},
        R₀ ≤ R → 80 * w * R ≤ (L : ℝ) → η' ≤ η'₀ → |μ - kappaConst .d3| ≤ δμ →
        ∀ {kc : ℕ}, 2 ^ kc ∣ L →
          ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ) → ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R →
          ∀ (K : Cells .d3 L R w) (z : Sites .d3 L) (E : Region .d3 L)
            {n : Sites .d3 L → Fin 3 → ℝ} {F : Matrix (Orb .d3 L) α ℂ} {χ₀ : Spinor},
            IsEFull .d3 R η' (K.large z) E n (F * Fᴴ) χ₀ →
            ∀ {M : Sites .d3 L → Matrix (Fin 2) (Fin 2) ℂ},
              (∀ x ∈ away .d3 R (K.large z)ᶜ ∩ away .d3 (3 * ζ * R) Eᶜ,
                (3 / 4 : ℝ) ≤ euclidNorm3 (Whitney.whitneyS .d3 L ς kc E n x) →
                M x = blochProj (unitVec3 (Whitney.whitneyS .d3 L ς kc E n x))) →
              let N := Whitney.whitneyS .d3 L ς kc E n
              let G := smoothedFactor .d3 ς kc E M F
              (∀ x ∈ away .d3 R (K.large z)ᶜ ∩ away .d3 (3 * ζ * R) Eᶜ,
                euclidNorm3 (N x - blochVec χ₀) +
                  ∑ a : Fin 3, euclidNorm3 (scaledGrad (d := .d3) a R N x) ≤ (w ^ 3)⁻¹ ∧
                (3 / 4 : ℝ) ≤ euclidNorm3 (N x)) ∧
              (∀ Y : Region .d3 L, Y ⊆ K.box z ∩ away .d3 (4 * ζ * R) Eᶜ →
                ∀ φ : Sites .d3 L → ℝ,
                  (∀ x : Sites .d3 L, 0 ≤ φ x ∧ φ x ≤ 1) →
                  (∀ a : Fin 3, ∀ x ∈ Y,
                    |R * (φ (x + (Pi.single a (1 : ZMod L) : Sites .d3 L)) - φ x)| ≤ Cφ) →
                  smoothedGradEnergy .d3 R Y (scalarSiteDiag .d3 L φ * G) -
                    μ * smoothedMass .d3 Y (scalarSiteDiag .d3 L φ * G) ≤
                  targetBulkEnergy .d3 R φ Y + w) := by
  obtain ⟨η'₀, δμ, R₀, hη'₀, hδμ, hR₀, hmain⟩ :=
    lemma_12_3 .d3 hw hς₀ hς₁ hc₀_pos hc₀_le hCφ
  refine ⟨η'₀, δμ, R₀, hη'₀, hδμ, hR₀, ?_⟩
  intro L _ α _ R η' μ hR hL_large hη' hμ kc hL_dvd hac_lo hac_hi K z E n F χ₀ hefull M hM_eq
  obtain ⟨hspin, hen⟩ := hmain hR hL_large hη' hμ hL_dvd hac_lo hac_hi K z E hefull hM_eq
  refine ⟨hspin, fun Y hY φ hφ hφ_lip => ?_⟩
  have h := hen Y hY φ hφ hφ_lip
  rwa [show Dim.d3.toNat - 2 = 1 by rfl, pow_one] at h

/-- **Equation (12.2) (`g:eq:simple`) specialized to a cell `K` of `Cells d L R w`**:
on any cell `K.box z` (whether `E`-full, `E`-empty, or `E`-bad) with `w ≥ 2`, `R ≥ 2 / ζ`,
`0 < ζ ≤ 1 / 200`, and `M(x) = textureMatrix ϑ (𝒮 n x)`:
1. `∫_{K ∩ E} ‖G‖_*² dx ≤ Tr(1_{B_K ∩ E} Γ 1_{B_K ∩ E})`;
2. `∫_{K ∩ {u ≥ 4 ζ}} ‖∇ G‖_*² dx ≤ d ((L_ϑ + 5) 2^{d+1} / (ς ζ))² Tr(1_{B_K ∩ E} Γ 1_{B_K ∩ E})`. -/
theorem cells_arbitrary_simple_bounds {d : Dim} {L : ℕ} [NeZero L] {α : Type*} [Fintype α]
    {w ς ζ R Lϑ : ℝ} (hw : 2 ≤ w) (hς₀ : 0 < ς) (hς₁ : ς ≤ 1)
    (hζ_pos : 0 < ζ) (hζ_le : ζ ≤ 1 / 200) (hR : 2 / ζ ≤ R) (hLϑ : 0 ≤ Lϑ)
    {ϑ : ℝ → ℝ}
    (hϑ_range : ∀ u : ℝ, ϑ u ∈ Set.Icc (0 : ℝ) 1)
    (hϑ₀ : ∀ u : ℝ, u ≤ 1 / 2 → ϑ u = 0)
    (hϑ_lip : ∀ u₁ u₂ : ℝ, |ϑ u₁ - ϑ u₂| ≤ Lϑ * |u₁ - u₂|)
    {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (hac_lo : ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ))
    (hac_hi : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (K : Cells d L R w) (z : Sites d L) (E : Region d L)
    {n : Sites d L → Fin 3 → ℝ} (hn : ∀ y ∈ K.large z ∩ E, euclidNorm3 (n y) ≤ 1)
    (F : Matrix (Orb d L) α ℂ) :
    let M := fun x => textureMatrix ϑ (Whitney.whitneyS d L ς kc E n x)
    let G := smoothedFactor d ς kc E M F
    let cK := (2 : ℝ) ^ (d.toNat + 1) / (ς * ζ)
    smoothedMass d (K.box z ∩ E) G ≤
      (Pair.block (d := d) (K.large z ∩ E) (F * Fᴴ)).trace.re ∧
    smoothedGradEnergy d R (K.box z ∩ away d (4 * ζ * R) Eᶜ) G ≤
      (d.toNat : ℝ) * ((Lϑ + 5) * cK) ^ 2 *
        (Pair.block (d := d) (K.large z ∩ E) (F * Fᴴ)).trace.re := by
  intro M G cK
  have hR_pos : 0 < R := lt_of_lt_of_le (div_pos two_pos hζ_pos) hR
  have hζR : 2 ≤ ζ * R := by
    have h2 : 2 ≤ R * ζ := (div_le_iff₀ hζ_pos).mp hR
    linarith only [h2]
  have hR_ge : 400 ≤ R := by
    have h1 : ζ * R ≤ (1 / 200 : ℝ) * R := mul_le_mul_of_nonneg_right hζ_le hR_pos.le
    linarith only [hζR, h1]
  have hςζ_le : ς * ζ ≤ 1 / 2 := by
    calc ς * ζ ≤ 1 * (1 / 200) := mul_le_mul hς₁ hζ_le hζ_pos.le zero_le_one
      _ ≤ 1 / 2 := by norm_num
  have hac_R : ((2 ^ kc : ℕ) : ℝ) + 1 ≤ R := by
    have h1 : ((2 ^ kc : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * R :=
      hac_hi.trans (mul_le_mul_of_nonneg_right hςζ_le hR_pos.le)
    linarith only [h1, hR_ge]
  have hwR : 2 * R ≤ w * R := mul_le_mul_of_nonneg_right hw hR_pos.le
  have h19wR : 38 * R ≤ 19 * w * R := by
    have h := mul_le_mul_of_nonneg_left hwR (by norm_num : (0 : ℝ) ≤ 19)
    linarith only [h]
  refine ⟨?_, ?_⟩
  · have hYB : K.box z ∩ E ⊆ away d ((2 ^ kc : ℕ) : ℝ) (K.large z)ᶜ := by
      refine Finset.inter_subset_left.trans ((K.box_subset_away_large_compl z).trans ?_)
      exact away_mono_dist (by linarith only [hac_R, h19wR, hR_ge]) _
    exact arbitrary_cell_mass_le hL hYB
      (fun x _ ψ => textureMatrix_contracts hϑ_range hϑ₀ _ ψ) F
  · have hYB : K.box z ∩ away d (4 * ζ * R) Eᶜ ⊆ away d (R + 1) (K.large z)ᶜ := by
      refine Finset.inter_subset_left.trans ((K.box_subset_away_large_compl z).trans ?_)
      exact away_mono_dist (by linarith only [h19wR, hR_ge]) _
    have hYE : K.box z ∩ away d (4 * ζ * R) Eᶜ ⊆ away d (3 * ζ * R + 1) Eᶜ :=
      Finset.inter_subset_right.trans (away_mono_dist (by linarith only [hζR]) Eᶜ)
    exact arbitrary_cell_grad_le hς₀ hς₁ hζ_pos hR_pos (by linarith only [hζR]) hLϑ
      hϑ_range hϑ₀ hϑ_lip hL hac_lo hac_hi hac_R hYB hYE hn F

/-- **Section 15 `Pair.full` corollary of Lemma 12.3**: if `p : Pair d L` satisfies
`p.full R η (K.large z)` with `η ≤ η'₀` and `M(x) = textureMatrix ϑ (𝒮 (blochVec ∘ p.χ) x)`
(where `ϑ u = 1` for `u ≥ 3/4`), then `K` is `E`-full for every `E` and satisfies both conclusions
of Lemma 12.3 (with `R² μ_lat` when `μ_lat` is in lattice units as in `Pair.excess`). -/
theorem Pair.full_lemma_12_3 (d : Dim) {w ς c₀ Cφ : ℝ}
    (hw : 2 ≤ w) (hς₀ : 0 < ς) (hς₁ : ς ≤ 1)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 100) (hCφ : 0 ≤ Cφ)
    {ϑ : ℝ → ℝ} (hϑ₁ : ∀ u : ℝ, (3 / 4 : ℝ) ≤ u → ϑ u = 1) :
    let ζ := c₀ / w
    ∃ (η₀ δμ R₀ : ℝ), 0 < η₀ ∧ 0 < δμ ∧ 1 ≤ R₀ ∧
      ∀ {L : ℕ} [NeZero L] {R η μ_lat : ℝ},
        R₀ ≤ R → 80 * w * R ≤ (L : ℝ) → η ≤ η₀ → |R ^ 2 * μ_lat - kappaConst d| ≤ δμ →
        ∀ {kc : ℕ}, 2 ^ kc ∣ L →
          ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ) → ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R →
          ∀ (p : Pair d L) (K : Cells d L R w) (z : Sites d L) (E : Region d L),
            p.full R η (K.large z) →
            let N := Whitney.whitneyS d L ς kc E (fun x => blochVec (p.χ x))
            let M := fun x => textureMatrix ϑ (N x)
            let G := smoothedFactor d ς kc E M p.F
            ∃ χ₀ : Spinor, (∑ i : Fin 2, ‖χ₀ i‖ ^ 2 = 1) ∧
              (∀ x ∈ away d R (K.large z)ᶜ ∩ away d (3 * ζ * R) Eᶜ,
                euclidNorm3 (N x - blochVec χ₀) +
                  ∑ a : Fin d.toNat, euclidNorm3 (scaledGrad a R N x) ≤ (w ^ 3)⁻¹ ∧
                (3 / 4 : ℝ) ≤ euclidNorm3 (N x)) ∧
              (∀ Y : Region d L, Y ⊆ K.box z ∩ away d (4 * ζ * R) Eᶜ →
                ∀ φ : Sites d L → ℝ,
                  (∀ x : Sites d L, 0 ≤ φ x ∧ φ x ≤ 1) →
                  (∀ a : Fin d.toNat, ∀ x ∈ Y, |R * (φ (x + Pi.single a 1) - φ x)| ≤ Cφ) →
                  smoothedGradEnergy d R Y (scalarSiteDiag d L φ * G) -
                    (R ^ 2 * μ_lat) * smoothedMass d Y (scalarSiteDiag d L φ * G) ≤
                  targetBulkEnergy d R φ Y + w ^ (d.toNat - 2)) := by
  obtain ⟨η₀, δμ, R₀, hη₀, hδμ, hR₀, hmain⟩ :=
    lemma_12_3 d hw hς₀ hς₁ hc₀_pos hc₀_le hCφ
  refine ⟨η₀, δμ, R₀, hη₀, hδμ, hR₀, ?_⟩
  intro L _ R η μ_lat hR hL_large hη hμ kc hL_dvd hac_lo hac_hi p K z E hfull
  have hR_nn : 0 ≤ R := by linarith
  obtain ⟨χ₀, hefull⟩ := hfull.efull hR_nn E
  have hM_eq : ∀ x ∈ away d R (K.large z)ᶜ ∩ away d (3 * (c₀ / w) * R) Eᶜ,
      (3 / 4 : ℝ) ≤ euclidNorm3 (Whitney.whitneyS d L ς kc E (fun y => blochVec (p.χ y)) x) →
      textureMatrix ϑ (Whitney.whitneyS d L ς kc E (fun y => blochVec (p.χ y)) x) =
        blochProj (unitVec3 (Whitney.whitneyS d L ς kc E (fun y => blochVec (p.χ y)) x)) :=
    fun _ _ hge => textureMatrix_eq_blochProj_of_ge hϑ₁ hge
  have hres := hmain hR hL_large hη hμ hL_dvd hac_lo hac_hi K z E hefull hM_eq
  exact ⟨χ₀, hefull.1, hres.1, hres.2⟩

end Lemma12_3

end WeakExchange
