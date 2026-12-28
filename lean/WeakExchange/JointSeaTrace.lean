-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointLayerEnergy
import Mathlib

/-! # From the physical sea terms to the periodic lattice sums -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesSeaTrace {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {I J : Region d L}

lemma layerPairs_le_axis (f : Sites d L → Sites d L → ℝ) (hf : ∀ x y, 0 ≤ f x y)
    (hs : ∀ x y, f x y = f y x) :
    layerPairs (I := I) (J := J) (fun x y => f x.val y.val) ≤
      ∑ a : Fin d.toNat, ∑ x, f x (x + Pi.single a 1) := by
  have hle : (∑ e ∈ bonds d L (layer I J), f e.1 e.2) ≤
      ∑ x, ∑ p, f x (Crossover.stepBy p x) := by
    refine le_trans (b := ∑ e ∈ bonds d L Finset.univ, f e.1 e.2)
      (Finset.sum_le_sum_of_subset_of_nonneg (Crude.bonds_mono (Finset.subset_univ _))
        (fun _ _ _ => hf _ _)) ?_
    rw [bonds,Finset.sum_filter,Finset.sum_product]
    exact Finset.sum_le_sum fun x _ => Crossover.sum_adj_le x (hf x)
  unfold layerPairs
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine le_trans (le_of_eq ?_) (hle.trans (le_of_eq ?_))
  · refine Finset.sum_congr rfl fun e he => ?_
    rw [dite_eq_left (Finset.mem_product.mp (Finset.mem_filter.mp he).1)]
  rw [Finset.sum_comm,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool,mul_two]
  refine congrArg₂ (· + ·) rfl ?_
  rw [← Equiv.sum_comp (Equiv.addRight (Pi.single a 1 : Sites d L))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hs]
  refine congrArg (f · (x + Pi.single a 1)) ?_
  funext k
  by_cases hk : k = a
  · subst hk
    simp [Crossover.stepBy]
  · simp [Crossover.stepBy,hk]

theorem layer_sea_le_axis {ι : Type} (K : Finset ι)
    {Γ : Matrix (Sites d L) (Sites d L) ℝ} (hΓ : IsRealProjKernel Γ)
    (ψ : Sites d L → ℝ) (θ : ι → Sites d L → ℝ) (c : ι → Sites d L → ℂ)
    (ξ : Sites d L → Spinor) (hξ : ∀ z ∈ layer I J, sq2 (ξ z) = 1) :
    let χ := fun k z => c k z • star (ξ z)
    layerPairs (seaPairForm ψ (seaGamma0 K Γ θ c (layer I J)) ξ) ≤
      ∑ a : Fin d.toNat, ∑ x, ∑ k ∈ K, ∑ z : Sites d L,
        sq2 ((Γ (x + Pi.single a 1) z:ℂ) • seaModVec ψ θ χ k (x + Pi.single a 1) -
          (Γ x z:ℂ) • seaModVec ψ θ χ k x) := by
  intro χ
  rw [layerPairs_sea K hΓ ψ θ c ξ hξ]
  refine layerPairs_le_axis (fun x y => ∑ k ∈ K, ∑ z,
    sq2 ((Γ y z:ℂ) • seaModVec ψ θ χ k y - (Γ x z:ℂ) • seaModVec ψ θ χ k x)) ?_ ?_
  · exact fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · intro x y
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ =>
      Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply,norm_sub_rev]

theorem layer_sea_count {ι : Type} (K : Finset ι)
    {Γ : Matrix (Sites d L) (Sites d L) ℝ} {ρ : ℝ} (hρ : ∀ z, Γ z z = ρ)
    (ψ : Sites d L → ℝ) (θ : ι → Sites d L → ℝ) (c : ι → Sites d L → ℂ)
    (hθ : ∀ z, ∑ k ∈ K, (θ k z)^2 = 1) (hc : ∀ k z, ‖c k z‖ = 1)
    (hsupp : ∀ z ∉ layer I J, ψ z = 0) :
    (∑ z : ↥(layer I J), (ψ z.val)^2 * (seaGamma0 K Γ θ c (layer I J) z z).re) =
      ρ * ∑ z, (ψ z)^2 := by
  rw [Finset.mul_sum,← Finset.sum_subset (Finset.subset_univ (layer I J))
    (show ∀ z ∈ Finset.univ, z ∉ layer I J → ρ * (ψ z)^2 = 0 from
      fun z _ hz => by simp [hsupp _ hz]),← Finset.sum_coe_sort (layer I J) (fun z => ρ * (ψ z)^2)]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h := congrArg Complex.re (sea_site_diag_eq K Γ ψ θ c (layer I J) z
    (fun _ => hθ _) (fun k _ _ => hc k _))
  simp only [hρ, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,
    sub_zero] at h
  rw [mul_comm ρ]
  exact (by linear_combination h)

end WeakExchange.JointState
