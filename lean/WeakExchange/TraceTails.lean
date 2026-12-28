-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.LocalKinetic
import Mathlib

/-! # Mass on an enlarged cell from the weighted spectral defect -/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails
open HubbardCoexistence HubbardFerro HubbardSurface
open scoped Matrix

variable {d : Dim} {R μ C w : ℝ} {n s : ℕ} {Ω A K : Finset (Lattice d)}
    {χ : Lattice d → Fin 2 → ℂ} {ι : Type*} [Fintype ι]

def latTrace (A : Finset (Lattice d))
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) : ℝ :=
  ∑ y : ↥Ω, if y.val ∈ A then ∑ a : Fin 2, (Γ (y,a) (y,a)).re else 0

lemma latTrace_factor (A : Finset (Lattice d)) (B : Matrix (↥Ω × Fin 2) ι ℂ) :
    latTrace A (B * Bᴴ) = ∑ i, ∑ x ∈ A, ‖column B i x‖ ^ 2 := by
  classical
  have he (i : Fin 2 × ι) (x : Lattice d) :
      ‖column B i x‖ ^ 2 = ∑ y : ↥Ω, if y.val = x then ‖B (y,i.1) i.2‖ ^ 2 else 0 := by
    unfold column
    rw [lp_finset_sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, Pi.single_apply, smul_eq_mul,
      mul_ite,mul_one,mul_zero]
    by_cases hx : x ∈ Ω
    · let z : ↥Ω := ⟨x,hx⟩
      have hz (y : ↥Ω) : x = y.val ↔ y = z := by simp [z,Subtype.ext_iff,eq_comm]
      simp [hz,show ∀ y : ↥Ω, y.val = x ↔ y = z from fun y => eq_comm.trans (hz y)]
    · have hz (y : ↥Ω) : y.val ≠ x := fun h => hx (h ▸ y.property)
      simp [hz,fun y => Ne.symm (hz y)]
  simp_rw [he]
  simp_rw [Finset.sum_comm (s := A) (t := (Finset.univ : Finset ↥Ω))]
  rw [Finset.sum_comm (t := (Finset.univ : Finset ↥Ω))]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.sum_ite_eq, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  split <;> simp_all only [Finset.sum_const_zero]

theorem low_trace {T : LatticeL2 d →L[ℂ] LatticeL2 d}
    (ht : KernelDecay R C T) (hR : 1 ≤ R) (hC : 0 ≤ C)
    (B : Matrix (↥Ω × Fin 2) ι ℂ) (hΓ : IsAdmissibleGamma Ω χ (B * Bᴴ))
    (hχ : ∀ x ∈ Ω, ∑ i, ‖χ x i‖ ^ 2 = 1) (A : Finset (Lattice d)) :
    ∑ i, ∑ x ∈ A, ‖T (column B i) x‖ ^ 2 ≤
      (4 * 3 ^ d.toNat * C ^ 2) * ((A.card:ℝ) / R ^ d.toNat) := by
  have h (a : Fin 2) (x : Lattice d) :
      ∑ k, ‖T (column B (a,k)) x‖ ^ 2 ≤ 2 * 3 ^ d.toNat * C ^ 2 / R ^ d.toNat := by
    simp_rw [op_column,smul_eq_mul]
    exact (column_le_free B hΓ hχ a (fun y => operatorKernel T x y.val)).trans
      (ht.row hR hC x Ω)
  rw [Finset.sum_comm]
  simp_rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  refine (Finset.sum_le_sum fun x _ => add_le_add (h 0 x) (h 1 x)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

lemma latWeight_compare (hR : 0 < R) (hw : 0 ≤ w) (hA : A.Nonempty) (hK : K.Nonempty)
    (ha : ∀ y ∈ A, (latSetDist y K:ℝ) ≤ w * R) (x : Lattice d) :
    latWeight R A x ≤ (1+w) ^ (4*d.toNat) * latWeight R K x := by
  have hd : (latSetDist x K : ℝ) ≤ (latSetDist x A:ℝ) + w * R := by
    let D := fun u v : Lattice d => Finset.univ.sup fun i => (u i - v i).natAbs
    have hm (u : Lattice d) (S : Finset (Lattice d)) (hs : S.Nonempty) :
        ∃ v ∈ S, latSetDist u S = D u v := by
      unfold latSetDist
      rw [dite_eq_left hs]
      exact Finset.exists_mem_eq_inf' hs _
    obtain ⟨y,hy,hey⟩ := hm x A hA
    obtain ⟨z,hz,hez⟩ := hm y K hK
    refine le_trans ?_ (add_le_add_right (ha y hy) _)
    rw [← Nat.cast_add, Nat.cast_le, hey, hez]
    unfold latSetDist
    rw [dite_eq_left hK]
    refine (Finset.inf'_le (D x) hz).trans (Finset.sup_le fun i hi => ?_)
    have h₁ := Finset.le_sup (f := fun j => (x j-y j).natAbs) hi
    have h₂ := Finset.le_sup (f := fun j => (y j-z j).natAbs) hi
    exact le_trans (by omega : (x i-z i).natAbs ≤ (x i-y i).natAbs + (y i-z i).natAbs)
      (Nat.add_le_add h₁ h₂)
  have hu : 1 + (latSetDist x K:ℝ)/R ≤ (1+w)*(1+(latSetDist x A:ℝ)/R) := by
    field_simp
    nlinarith [mul_nonneg hw (Nat.cast_nonneg (α := ℝ) (latSetDist x A))]
  have h₁ : 0 < 1 + (latSetDist x K:ℝ)/R := by positivity
  have h₂ : 0 < 1 + (latSetDist x A:ℝ)/R := by positivity
  unfold latWeight
  simp only [Real.rpow_neg h₁.le,Real.rpow_neg h₂.le,
    show 4 * (d.toNat:ℝ) = ((4*d.toNat:ℕ):ℝ) by push_cast; rfl, Real.rpow_natCast]
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    ← mul_pow]
  exact pow_le_pow_left₀ h₁.le hu _

def weightedDefect (R μ : ℝ) (n s : ℕ) (A Ω : Finset (Lattice d))
    (χ : Lattice d → Fin 2 → ℂ) (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) : ℝ :=
  (∑' x, latWeight R A x * localDefect d R μ n s Ω χ Γ x) / R ^ d.toNat

lemma weightedDefect_compare (hR : 0 < R) (hw : 0 ≤ w) (hA : A.Nonempty) (hK : K.Nonempty)
    (ha : ∀ y ∈ A, (latSetDist y K:ℝ) ≤ w * R)
    {Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ} (hΓ : IsAdmissibleGamma Ω χ Γ) :
    weightedDefect R μ n s A Ω χ Γ ≤
      (1+w) ^ (4*d.toNat) * weightedDefect R μ n s K Ω χ Γ := by
  let D := localDefect d R μ n s Ω χ Γ
  have hn (x : Lattice d) : 0 ≤ D x := localDefect_nonneg d hR.le μ n s Ω χ hΓ x
  have hs : Summable D := (tsum_localDefect_div_eq_integratedDefect d hR μ n s Ω χ Γ).1
  have ht := (summable_latWeight_mul hR K hn hs).mul_left ((1+w)^(4*d.toNat))
  have hi := Summable.tsum_le_tsum (fun x => show latWeight R A x * D x ≤
      (1+w)^(4*d.toNat) * (latWeight R K x * D x) from by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (latWeight_compare hR hw hA hK ha x) (hn x))
    (summable_latWeight_mul hR A hn hs) ht
  rw [tsum_mul_left] at hi
  unfold weightedDefect
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi (by positivity)

lemma mass_split (A : Finset (Lattice d)) (F : LatticeL2 d)
    (hκ : R ^ 2 * μ ≤ kappaConst d + 1 / 2) (n s : ℕ) :
    let H := paperThetaPosInvSqrtOp d R μ n s
    let U := ContinuousLinearMap.id ℂ (LatticeL2 d) - paperThetaOp d R n s
    ∑ x ∈ A, ‖F x‖ ^ 2 ≤ 2 * (∑ x ∈ A, ‖U F x‖ ^ 2) +
      2 * ∑ x ∈ A, ‖H (posPartSqrtOp d R μ n s F) x‖ ^ 2 := by
  intro H U
  have he : U F + H (posPartSqrtOp d R μ n s F) = F := by
    have hh : H.comp (posPartSqrtOp d R μ n s) = paperThetaOp d R n s :=
      thetaPosInvSqrtOp_comp_posPartSqrtOp d R μ n s
        (isHighEnergyCutoff_paperHighEnergyCutoff d) (by norm_num : (0:ℝ) < 1/2) (by linarith)
    rw [← ContinuousLinearMap.comp_apply H,hh]
    simp [U]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  conv_lhs => rw [← he, lp.coeFn_add, Pi.add_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖U F x‖ - ‖H (posPartSqrtOp d R μ n s F) x‖)]

theorem latTrace_le (hR : 1 ≤ R) (hC : 0 ≤ C) (hκ : R ^ 2 * μ ≤ kappaConst d + 1 / 2)
    (hh : TailBound R C (paperThetaPosInvSqrtOp d R μ n s))
    (hl : KernelDecay R C (ContinuousLinearMap.id ℂ (LatticeL2 d) - paperThetaOp d R n s))
    {Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ} (hΓ : IsAdmissibleGamma Ω χ Γ)
    (hχ : ∀ x ∈ Ω, ∑ i, ‖χ x i‖ ^ 2 = 1) (A : Finset (Lattice d)) :
    latTrace A Γ ≤ (8 * 3 ^ d.toNat * C ^ 2) * ((A.card:ℝ) / R ^ d.toNat) +
      2 * (C * 2 ^ (2*d.toNat+1)) ^ 2 * weightedDefect R μ n s A Ω χ Γ := by
  let B := posSemidefFactor hΓ.1
  have he : B * Bᴴ = Γ := posSemidefFactor_mul_conjTranspose _
  have hb : IsAdmissibleGamma Ω χ (B * Bᴴ) := he.symm ▸ hΓ
  have hR0 : 0 < R := by linarith
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mass_split A (column B i) hκ n s
  dsimp only at h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  rw [← he, latTrace_factor]
  refine h.trans ?_
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (low_trace hl hR hC B hb hχ A) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (high_columns hR0 hC hh μ n s B hb A)
      (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  unfold weightedDefect
  ring

/-- Uniform trace bound and the reduction of Lemma 4.3(a) to a strictly
positive defect gap. A is the large box, K the original cell. The scale
constants are common to all the choices of the two finite sets. -/
theorem trace_cell_estimate (d : Dim) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ n : ℕ, 1 ≤ n → ∃ η₀ : ℝ, 0 < η₀ ∧
        ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ μ₀ : ℝ, 0 < μ₀ ∧
          ∀ (μ R : ℝ) (s : ℕ),
            0 < μ → μ ≤ μ₀ → 1 ≤ R → 1 ≤ s →
            η / 2 ≤ Real.sqrt μ * (2 ^ n * s) →
            Real.sqrt μ * (2 ^ n * s) ≤ η →
            kappaConst d / 2 ≤ R ^ 2 * μ → R ^ 2 * μ ≤ kappaConst d + 1 / 2 →
            ∀ (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
              (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
              (∀ x ∈ Ω, ∑ i, ‖χ x i‖ ^ 2 = 1) →
              IsAdmissibleGamma Ω χ Γ →
              ∀ (A K : Finset (Lattice d)) (w V : ℝ),
                A.Nonempty → K.Nonempty → 0 ≤ w → 0 ≤ V → (A.card:ℝ)/R^d.toNat ≤ V →
                (∀ y ∈ A, (latSetDist y K:ℝ) ≤ w * R) →
                let D := weightedDefect R μ n s K Ω χ Γ
                latTrace A Γ ≤ C₁ * V + C₂ * (1+w)^(4*d.toNat) * D ∧
                ∀ g : ℝ, 0 < g → g ≤ D →
                  ((1+C₁*V)/g + C₂ * (1+w)^(4*d.toNat))⁻¹ * (1 + latTrace A Γ) ≤ D := by
  obtain ⟨C,hC,hN⟩ := lemma_4_2_paperCutoff d (2*d.toNat+2)
  let C₁ := 8 * 3 ^ d.toNat * C ^ 2
  let C₂ := 2 * (C * 2 ^ (2*d.toNat+1)) ^ 2
  have hc₁ : 0 < C₁ := by unfold C₁; positivity
  have hc₂ : 0 < C₂ := by unfold C₂; positivity
  refine ⟨C₁,C₂,hc₁,hc₂,fun n hn => ?_⟩
  obtain ⟨η₀,hη₀,he⟩ := hN n hn
  refine ⟨η₀,hη₀,fun η hη hη' => ?_⟩
  obtain ⟨μ₀,hμ₀,hm⟩ := he η hη hη'
  refine ⟨μ₀,hμ₀,?_⟩
  intro μ R s hμ hμ' hR hs hlow hhi hκ₀ hκ Ω χ Γ hχ hΓ A K w V hA hK hw hV hvol ha D
  obtain ⟨hh,hl⟩ := hm μ R s hμ hμ' hR hs hlow hhi hκ₀ hκ
  have h := latTrace_le (n := n) (s := s) hR hC.le hκ
    (fun U W => (hh U W).1) (fun x y => (hl x y).1) hΓ hχ A
  have hd : weightedDefect R μ n s A Ω χ Γ ≤ (1+w)^(4*d.toNat)*D :=
    weightedDefect_compare (by linarith) hw hA hK ha hΓ
  have ht : latTrace A Γ ≤ C₁ * V + C₂ * (1+w)^(4*d.toNat) * D := by
    rw [mul_assoc C₂]
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hvol hc₁.le)
      (mul_le_mul_of_nonneg_left hd hc₂.le))
  refine ⟨ht,fun g hg hgd => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity),add_mul]
  have hmain : 1+C₁*V ≤ (1+C₁*V)/g * D := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hg]
    exact mul_le_mul_of_nonneg_left hgd (by positivity)
  linarith only [ht,hmain]

end WeakExchange.Tails
