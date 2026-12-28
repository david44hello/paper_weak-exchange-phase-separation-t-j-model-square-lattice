-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SpectralColumns
public import WeakExchange.KernelRows
import Mathlib

/-! # Local kinetic control on the lattice, Lemma 4.3(b)

All finite targets are allowed. The low momentum estimate uses the Pauli cap
on the spin blocks. The high momentum estimate uses the actual positive
spectral defect at each lattice point. -/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails
open HubbardCoexistence HubbardFerro HubbardSurface
open scoped Matrix

variable {d : Dim} {R μ C : ℝ} {n s : ℕ} {Ω : Finset (Lattice d)}
  {χ : Lattice d → Fin 2 → ℂ} {ι : Type*} [Fintype ι]

/-- Internal bonds only. Each displacement has the dyadic weight of the paper. -/
def internalQ (R : ℝ) (n s : ℕ) (A : Finset (Lattice d)) (F : LatticeL2 d) : ℝ :=
  ∑ x ∈ A, R ^ 2 * ∑ a : Fin d.toNat, scaleAvg n s fun t =>
    if x + Pi.single a (t:ℤ) ∈ A then
      ‖F (x + Pi.single a (t:ℤ)) - F x‖ ^ 2 / (t:ℝ) ^ 2 else 0

def localQ (R : ℝ) (n s : ℕ) (A : Finset (Lattice d))
    (B : Matrix (↥Ω × Fin 2) ι ℂ) : ℝ :=
  ∑ i, internalQ R n s A (column B i)

lemma internalQ_le (R : ℝ) (n s : ℕ) (A : Finset (Lattice d)) (F : LatticeL2 d) :
    internalQ R n s A F ≤ ∑ x ∈ A, ‖multiscaleDiffOp d R n s F x‖ ^ 2 := by
  refine Finset.sum_le_sum fun x _ => ?_
  rw [norm_sq_multiscaleDiffOp_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (sq_nonneg _)
  refine scaleAvg_mono fun z _ => ?_
  dsimp only
  split
  · exact le_rfl
  · positivity

lemma low_columns {κ : Type*} [Fintype κ]
    {T : LatticeL2 d →L[ℂ] VectorLatticeL2 d (EuclideanSpace ℂ κ)}
    (ht : KernelDecay R C T) (hR : 1 ≤ R) (hC : 0 ≤ C)
    (B : Matrix (↥Ω × Fin 2) ι ℂ)
    (hΓ : IsAdmissibleGamma Ω χ (B * Bᴴ)) (hχ : ∀ x ∈ Ω, ∑ i, ‖χ x i‖ ^ 2 = 1)
    (A : Finset (Lattice d)) :
    ∑ i, ∑ x ∈ A, ‖T (column B i) x‖ ^ 2 ≤
      (4 * 3 ^ d.toNat * C ^ 2) * ((A.card:ℝ) / R ^ d.toNat) := by
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun x _ => (column_le_free_vector B hΓ hχ T x).trans
    (mul_le_mul_of_nonneg_left (ht.row hR hC x Ω) (by norm_num))).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

lemma kinetic_split (A : Finset (Lattice d)) (F : LatticeL2 d)
    (hκ : R ^ 2 * μ ≤ kappaConst d + 1 / 2) (n s : ℕ) :
    let D := multiscaleDiffOp d R n s
    let H := D.comp (paperThetaPosInvSqrtOp d R μ n s)
    let U := D.comp (ContinuousLinearMap.id ℂ (LatticeL2 d) - paperThetaOp d R n s)
    internalQ R n s A F ≤ 2 * (∑ x ∈ A, ‖U F x‖ ^ 2) +
      2 * ∑ x ∈ A, ‖H (posPartSqrtOp d R μ n s F) x‖ ^ 2 := by
  intro D H U
  have he : D F = U F + H (posPartSqrtOp d R μ n s F) := by
    have hh : H.comp (posPartSqrtOp d R μ n s) = D.comp (paperThetaOp d R n s) :=
      diff_thetaPosInvSqrtOp_comp_posPartSqrtOp d R μ n s
        (isHighEnergyCutoff_paperHighEnergyCutoff d) (by norm_num : (0:ℝ) < 1/2) (by linarith)
    rw [← ContinuousLinearMap.comp_apply H, hh]
    simp [U]
  refine (internalQ_le R n s A F).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  change ‖D F x‖ ^ 2 ≤ _
  rw [he, lp.coeFn_add, Pi.add_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖U F x‖ - ‖H (posPartSqrtOp d R μ n s F) x‖)]

theorem localQ_le (hR : 1 ≤ R) (hC : 0 ≤ C) (hκ : R ^ 2 * μ ≤ kappaConst d + 1 / 2)
    (hh : TailBound R C ((multiscaleDiffOp d R n s).comp (paperThetaPosInvSqrtOp d R μ n s)))
    (hl : KernelDecay R C ((multiscaleDiffOp d R n s).comp
      (ContinuousLinearMap.id ℂ (LatticeL2 d) - paperThetaOp d R n s)))
    (B : Matrix (↥Ω × Fin 2) ι ℂ) (hΓ : IsAdmissibleGamma Ω χ (B * Bᴴ))
    (hχ : ∀ x ∈ Ω, ∑ i, ‖χ x i‖ ^ 2 = 1) (A : Finset (Lattice d)) :
    localQ R n s A B ≤
      (8 * 3 ^ d.toNat * C ^ 2) * ((A.card:ℝ) / R ^ d.toNat) +
      2 * (C * 2 ^ (2*d.toNat+1)) ^ 2 *
        ((∑' x, latWeight R A x * localDefect d R μ n s Ω χ (B * Bᴴ) x) / R ^ d.toNat) := by
  have hR0 : 0 < R := by linarith
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    kinetic_split A (column B i) hκ n s
  dsimp only at h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  refine h.trans ?_
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (low_columns hl hR hC B hΓ hχ A) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (high_columns hR0 hC hh μ n s B hΓ A)
      (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  ring

/-- Lemma 4.3(b) for any finite factor of the one-body state, on the admissible
spectral scales of Lemma 4.2. In particular the constants are independent of
the number of scales and the shape, location and size of the target. -/
theorem lemma_4_3_b (d : Dim) :
    ∃ C₂ c : ℝ, 0 < C₂ ∧ 0 < c ∧
      ∀ n : ℕ, 1 ≤ n → ∃ η₀ : ℝ, 0 < η₀ ∧
        ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ μ₀ : ℝ, 0 < μ₀ ∧
          ∀ (μ R : ℝ) (s : ℕ),
            0 < μ → μ ≤ μ₀ → 1 ≤ R → 1 ≤ s →
            η / 2 ≤ Real.sqrt μ * (2 ^ n * s) →
            Real.sqrt μ * (2 ^ n * s) ≤ η →
            kappaConst d / 2 ≤ R ^ 2 * μ → R ^ 2 * μ ≤ kappaConst d + 1 / 2 →
            ∀ (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
              {ι : Type*} [Fintype ι] (B : Matrix (↥Ω × Fin 2) ι ℂ),
              (∀ x ∈ Ω, ∑ i, ‖χ x i‖ ^ 2 = 1) →
              IsAdmissibleGamma Ω χ (B * Bᴴ) →
              ∀ A : Finset (Lattice d),
                c * max (localQ R n s A B - C₂ * ((A.card:ℝ) / R ^ d.toNat)) 0 ≤
                  (∑' x, latWeight R A x * localDefect d R μ n s Ω χ (B * Bᴴ) x) /
                    R ^ d.toNat := by
  obtain ⟨C,hC,hN⟩ := lemma_4_2_paperCutoff d (2*d.toNat+2)
  let K := 2 * (C * 2 ^ (2*d.toNat+1)) ^ 2
  have hk : 0 < K := by unfold K; positivity
  refine ⟨8 * 3 ^ d.toNat * C ^ 2, K⁻¹, by positivity, by positivity, fun n hn => ?_⟩
  obtain ⟨η₀,hη₀,he⟩ := hN n hn
  refine ⟨η₀,hη₀,fun η hη hη' => ?_⟩
  obtain ⟨μ₀,hμ₀,hm⟩ := he η hη hη'
  refine ⟨μ₀,hμ₀,?_⟩
  intro μ R s hμ hμ' hR hs hlow hhi hκ₀ hκ Ω χ ι _ B hχ hΓ A
  obtain ⟨hh,hl⟩ := hm μ R s hμ hμ' hR hs hlow hhi hκ₀ hκ
  have h := localQ_le (n := n) (s := s) hR hC.le hκ (fun A B => (hh A B).2)
    (fun x y => (hl x y).2) B hΓ hχ A
  rw [inv_mul_le_iff₀ hk]
  refine max_le (sub_le_iff_le_add'.mpr h) ?_
  have hR0 : 0 < R := by linarith
  exact mul_nonneg hk.le (div_nonneg
    (tsum_nonneg fun x => mul_nonneg (latWeight_nonneg hR0 A x)
      (localDefect_nonneg d hR0.le μ n s Ω χ hΓ x)) (by positivity))

end WeakExchange.Tails
