-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SpinRowCost
import Mathlib

/-! # Replacement of the varying spin projection by a constant direction -/

@[expose] public section
noncomputable section
namespace WeakExchange.Tails
open HubbardCoexistence HubbardFerro HubbardFerro.Holes MeasureTheory Filter
open HubbardTexture (TorMom)
open scoped Matrix Topology

variable {d : Dim} {R C : ℝ} {N : ℕ} {m : TorMom d.toNat → ℝ}
  {A B Ω : Finset (Lattice d)} {χ : Lattice d → Fin 2 → ℂ} {ξ : Fin 2 → ℂ}

lemma aligned_field (Ω : Finset (Lattice d))
    (hu : ∀ y, ∑ i, ‖χ y i‖^2 = 1) (hq : ∑ i, ‖ξ i‖^2 = 1) :
    ∃ f : Lattice d → Fin 2 → ℂ,
      (∀ y ∈ Ω, rankOneProj (f y) = rankOneProj (χ y)) ∧
      (∀ y ∉ Ω, f y = 0) ∧
      (∀ y, ∑ i, ‖f y i‖^2 ≤ 1) ∧
      (∀ y, ∑ i, ‖(f y - ξ) i‖^2 ≤ 2) ∧
      ∀ B : Finset (Lattice d), (∑ y ∈ B, ∑ i, ‖(f y - ξ) i‖^2) ≤
        ((B \ Ω).card:ℝ) + ∑ y ∈ B, ∑ j, (blochVec (χ y) j - blochVec ξ j)^2 := by
  choose ψ hp he hb hd using fun y => align_spin (hu y) hq
  let f := fun y => if y ∈ Ω then ψ y else 0
  have hz (y) (hy : y ∉ Ω) : f y = 0 := ite_eq_right hy
  have hf (y) (hy : y ∈ Ω) : f y = ψ y := ite_eq_left hy
  have hout (y) (hy : y ∉ Ω) : (∑ i, ‖(f y - ξ) i‖^2) = 1 := by
    simp [hz y hy,hq]
  refine ⟨f,fun y hy => by rw [hf y hy,he],hz,?_,?_,?_⟩
  · intro y
    by_cases hy : y ∈ Ω
    · exact le_of_eq (by rw [hf y hy,hp])
    · simp [hz y hy]
  · intro y
    by_cases hy : y ∈ Ω
    · rw [hf y hy]
      exact hb y
    · rw [hout y hy]
      norm_num
  · intro B
    rw [← Finset.sum_inter_add_sum_sdiff B Ω,add_comm]
    apply add_le_add
    · have ht := Finset.sum_congr (s₁ := B \ Ω) rfl fun y hy => hout y (Finset.mem_sdiff.mp hy).2
      rw [ht,Finset.sum_const,nsmul_eq_mul,mul_one]
    · refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (show B ∩ Ω ⊆ B from Finset.inter_subset_left)
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
      refine Finset.sum_le_sum fun y hy => ?_
      rw [hf y (Finset.mem_inter.mp hy).2]
      exact hd y

/-- The only losses are the missing volume, the squared Bloch error and
the inverse width of the collar. The comparison is uniform in the support Ω. -/
theorem constant_spin (hm : Continuous m) (ht : KernelDecay R C (realMultiplier d m))
    (hR : 1 ≤ R) (hC : 0 ≤ C) (hc : hasCollar R N A B)
    (hu : ∀ y, ∑ i, ‖χ y i‖^2 = 1) (hq : ∑ i, ‖ξ i‖^2 = 1) :
    let V := (A.card:ℝ) / R^d.toNat
    let E := (((B \ Ω).card:ℝ) + ∑ y ∈ B, ∑ j, (blochVec (χ y) j - blochVec ξ j)^2)
      / R^d.toNat
    matTraceNorm (compress A (realMultiplier d m) (projMat Ω χ) -
        sea A (fun p => m p ^ 2) ξ) ≤
      2 * Real.sqrt (V * (2 * 3 ^ d.toNat * C^2)) * Real.sqrt (fieldLoss d C V N E) := by
  intro V E
  have hr : 0 < R := by linarith
  have hv : 0 ≤ V := by unfold V; positivity
  obtain ⟨f,he,hz,hf,hb,hd⟩ := aligned_field Ω hu hq
  let T := realMultiplier d m
  let g := fun _ : Lattice d => ξ
  let P := compress A T (projMat Ω χ)
  let Y := fun W : Finset (Lattice d) => seaFactor A W T g
  have htend : Tendsto (fun W => matTraceNorm (P - Y W * (Y W)ᴴ)) atTop
      (𝓝 (matTraceNorm (P - sea A (fun p => m p ^ 2) ξ))) :=
    (continuous_matTraceNorm.tendsto _).comp (tendsto_const_nhds.sub (seaFactor_limit A hm ξ))
  apply le_of_tendsto htend
  filter_upwards [eventually_ge_atTop Ω] with W hW
  let X := seaFactor A W T f
  have hx : X * Xᴴ = P := seaFactor_compress A W T f hW he hz
  rw [← hx]
  refine (traceNorm_gram_sub_le X (Y W)).trans ?_
  apply mul_le_mul _ _ (Real.sqrt_nonneg _) (by positivity)
  · rw [two_mul]
    exact add_le_add (seaFactor_bound ht hR hC A W f hf)
      (seaFactor_bound ht hR hC A W g (fun _ => hq.le))
  · unfold X Y
    rw [seaFactor_sub]
    refine (seaFactor_error ht hR hC hc W (f-g) hb).trans (Real.sqrt_le_sqrt ?_)
    unfold fieldLoss
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (div_le_div_of_nonneg_right (hd B) (by positivity)) _) (by positivity)

end WeakExchange.Tails
