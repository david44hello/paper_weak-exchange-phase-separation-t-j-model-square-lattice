-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CollarBox
public import WeakExchange.BalancedLimit
import Mathlib

/-! # Uniform local mass on the balanced mesh -/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails
open HubbardCoexistence HubbardFerro HubbardFerro.Holes HubbardSurface

/-- The dispersion sublevel bound on a sufficiently fine mesh gives
both tail estimates without choosing the scale count in advance. -/
theorem mesh_tails (d : Dim) :
    ∃ C u : ℝ, 0 < C ∧ 0 < u ∧
      ∀ (R μ : ℝ) (n s : ℕ), 1 ≤ R → 1 ≤ n → 1 ≤ s →
        ((2^n*s : ℕ):ℝ) / R ≤ u → 0 ≤ R^2*μ → R^2*μ ≤ kappaConst d + 1/2 →
        TailBound R C (paperThetaPosInvSqrtOp d R μ n s) ∧
        KernelDecay R C (ContinuousLinearMap.id ℂ (LatticeL2 d) - paperThetaOp d R n s) := by
  let N := 2*d.toNat+2
  have hk := Sec1.kappaConst_pos d
  have hϑ := isHighEnergyCutoff_paperHighEnergyCutoff d
  obtain ⟨Ca,hCa,ha⟩ := lemma_4_2_part_a_general d hϑ (by norm_num : (0:ℝ)<1/2) N
  obtain ⟨Cb,hCb,hb⟩ := lemma_4_2_part_b_general d hϑ N
  have hp : 0 < 2*kappaConst d+2 := by positivity
  obtain ⟨u,hu,hsub⟩ := Balanced.multiW_sublevel_subset_ball d hp
  refine ⟨max Ca Cb,min 1 u,lt_max_of_lt_left hCa,lt_min one_pos hu,?_⟩
  intro R μ n s hr hn hs hmesh hμ hk'
  have hR : 0 < R := by linarith
  have hstep := (div_le_iff₀ hR).mp (le_min_iff.mp hmesh).1
  push_cast at hstep
  rw [one_mul] at hstep
  constructor
  · intro A B
    exact (ha n s R μ hn hs hR hstep hμ (by linarith) A B).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left Ca Cb)
        (Real.rpow_nonneg (by linarith [rescaledSetDist_nonneg hR A B]) _))
  · intro x y
    have h := hb n s R hn hs hR hstep (fun p ht => by
      have hq := hsub R n s hR hn hs (le_min_iff.mp hmesh).2 p ht
      rw [← Balanced.rescaledMom_norm_sq d hR]
      refine (pow_le_pow_left₀ (norm_nonneg _) hq.le 2).trans_eq ?_
      rw [mul_pow,Real.sq_sqrt hp.le]
      ring) x y
    exact h.1.trans (mul_le_mul_of_nonneg_right (le_max_right Ca Cb)
      (Real.rpow_nonneg (by linarith [rescaledDist_nonneg hR x y]) _))

/-- The volume term can be restricted to occupied sites even if A
has no occupied points. The defect retains the weight centered on K. -/
theorem uniform_mass (d : Dim) {w : ℝ} (hw : 0 ≤ w) :
    ∃ C₁ C₂ u : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < u ∧
      ∀ (R μ : ℝ) (n s : ℕ), 1 ≤ R → 1 ≤ n → 1 ≤ s →
        ((2^n*s : ℕ):ℝ) / R ≤ u → 0 ≤ R^2*μ → R^2*μ ≤ kappaConst d + 1/2 →
      ∀ (A K Ω : Finset (Lattice d)) (k : Lattice d) (χ : Lattice d → Fin 2 → ℂ)
        (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ), k ∈ K →
        (∀ x ∈ A, closeTo (w*R) x k) → IsAdmissibleGamma Ω χ Γ →
        (∀ x, ∑ i, ‖χ x i‖ ^ 2 = 1) →
        latTrace A Γ ≤ C₁ * (((A ∩ Ω).card:ℝ)/R^d.toNat) +
          C₂ * weightedDefect R μ n s K Ω χ Γ := by
  obtain ⟨C,u,hC,hu,h⟩ := mesh_tails d
  let C₁ := 8 * 3 ^ d.toNat * C ^ 2
  let G := 2 * (C * 2 ^ (2*d.toNat+1)) ^ 2
  let C₂ := G * (1+w)^(4*d.toNat)
  have hc₁ : 0 < C₁ := by unfold C₁; positivity
  have hg : 0 < G := by unfold G; positivity
  have hc₂ : 0 < C₂ := by unfold C₂; positivity
  refine ⟨C₁,C₂,u,hc₁,hc₂,hu,?_⟩
  intro R μ n s hr hn hs hmesh hμ hk' A K Ω k χ Γ hk ha hΓ hχ
  have hR : 0 < R := by linarith
  have hd := weightedDefect_nonneg (μ := μ) (n := n) (s := s) (K := K) hR hΓ
  rw [← latTrace_inter A Ω Γ]
  rcases (A ∩ Ω).eq_empty_or_nonempty with hem|hne
  · rw [hem]
    simp only [latTrace,Finset.notMem_empty,↓reduceIte,Finset.sum_const_zero]
    positivity
  obtain ⟨hh,hl⟩ := h R μ n s hr hn hs hmesh hμ hk'
  refine (latTrace_le hr hC.le hk' hh hl hΓ (fun x _ => hχ x) (A ∩ Ω)).trans ?_
  have hv := weightedDefect_compare (μ := μ) (n := n) (s := s)
    hR hw hne ⟨k,hk⟩ (fun x hx => (ha x (Finset.mem_inter.mp hx).1).dist_le hk) hΓ
  unfold C₂
  rw [mul_assoc G]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hg.le)

end WeakExchange.Tails
