-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FixedFamily
import Mathlib

/-! # The exact ordered hopping identity for a spatial cutoff -/

@[expose] public section
noncomputable section
namespace WeakExchange.FixedShift
open Outside TruncatedPair HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open HubbardTexture (sq2 formA T3 torQ torQbar cbar Flipped bracket)
open scoped Matrix ComplexOrder BigOperators ComplexConjugate

variable {L l : ℕ} [NeZero L]

section Bonds
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Weighted version of the ordered bond identity in HubbardDoping.Main.Bridge. -/
lemma order_cost (s : SignRule V) (ϕ : V → ℝ) (ψ : TJConf V → ℂ) {p q : V} (hpq : p ≠ q) :
    weightedOrdCost s ϕ p q ψ = ∑ Y : Finset V, if p ∈ Y then 0 else
      (if q ∈ Y then ϕ p ^ 2 * sqn (holeVec ψ (insert p Y)) else
        (1 / 2) * ∑ σ, ‖(ϕ q:ℂ) * amp s.sgn (holeVec ψ) Y q (swapCfg p q σ) - (ϕ p:ℂ) * amp s.sgn (holeVec ψ) Y p σ‖ ^ 2) := by
  have h1 : weightedOrdCost s ϕ p q ψ = ∑ X : Finset V, if p ∈ X then
      (if q ∈ X then ϕ p ^ 2 * sqn (holeVec ψ X) else
        (1 / 2) * ∑ σ, ‖(ϕ q:ℂ) * amp s.sgn (holeVec ψ) (X.erase p) q (swapCfg p q σ) -
          (ϕ p:ℂ) * amp s.sgn (holeVec ψ) (X.erase p) p σ‖ ^ 2) else 0 := by
    unfold weightedOrdCost
    rw [sum_conf]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [mkConf_eq_none]
    by_cases hp : p ∈ X
    · by_cases hq : q ∈ X
      · simp only [hp, hq, ite_true, sqn,Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [holeVec_eq]
        split_ifs <;> simp
      · simp only [hp, hq, ite_true, ite_false]
        obtain ⟨Y, hY, rfl⟩ : ∃ Y : Finset V, p ∉ Y ∧ insert p Y = X :=
          ⟨X.erase p, Finset.notMem_erase p X, Finset.insert_erase hp⟩
        have hqY : q ∉ Y := fun h => hq (Finset.mem_insert_of_mem h)
        rw [Finset.erase_insert hY, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [amp_apply _ _ hY, amp_apply _ _ hqY, holeVec_swap ψ (swap_mem_insert hY hqY), holeVec_eq]
        split_ifs with h
        · have e1 : holeSign s p q (mkConf (insert p Y) σ) =
              (∏ z ∈ Y, s.sgn z p) * ∏ z ∈ Y, s.sgn z q := by
            unfold holeSign
            rw [holes_mkConf, Finset.erase_insert hY, Finset.prod_mul_distrib]
          have hq2 := signProd_sq s Y q
          rw [e1, ← norm_sign_mul hq2]
          set u := ∏ z ∈ Y, s.sgn z p
          set v := ∏ z ∈ Y, s.sgn z q
          have hv : (v : ℂ) * v = 1 := by exact_mod_cast hq2
          congr 3
          simp only [Complex.real_smul]
          push_cast
          linear_combination (-(ϕ p:ℂ) * (u : ℂ) * ψ (mkConf (insert p Y) σ)) * hv
        · simp
    · simp [hp]
  rw [h1, ← sum_insert_flip p]
  refine Finset.sum_congr rfl fun Y _ => ?_
  by_cases hp : p ∈ Y
  · simp [hp]
  · simp [hp, hpq.symm]

lemma bond_cost (s : SignRule V) (ϕ : V → ℝ) (ψ : TJConf V → ℂ) {p q : V} (hpq : p ≠ q) :
    ∑ Y : Finset V, sqn (fun σ => (ϕ q:ℂ) * amp s.sgn (holeVec ψ) Y q σ - (ϕ p:ℂ) * amp s.sgn (holeVec ψ) Y p (swapCfg p q σ)) =
      weightedOrdCost s ϕ p q ψ + weightedOrdCost s ϕ q p ψ := by
  rw [order_cost s ϕ ψ hpq, order_cost s ϕ ψ hpq.symm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_
  have hT : ∑ σ, ‖(ϕ q:ℂ) * amp s.sgn (holeVec ψ) Y q (swapCfg p q σ) - (ϕ p:ℂ) * amp s.sgn (holeVec ψ) Y p σ‖ ^ 2 =
      sqn (fun σ => (ϕ q:ℂ) * amp s.sgn (holeVec ψ) Y q σ - (ϕ p:ℂ) * amp s.sgn (holeVec ψ) Y p (swapCfg p q σ)) := by
    unfold sqn
    rw [← sum_swapCfg p q fun σ => ‖(ϕ q:ℂ) * amp s.sgn (holeVec ψ) Y q σ - (ϕ p:ℂ) * amp s.sgn (holeVec ψ) Y p (swapCfg p q σ)‖ ^ 2]
    simp only [swapCfg_swapCfg]
  have hT' : ∑ σ, ‖(ϕ p:ℂ) * amp s.sgn (holeVec ψ) Y p (swapCfg q p σ) - (ϕ q:ℂ) * amp s.sgn (holeVec ψ) Y q σ‖ ^ 2 =
      sqn (fun σ => (ϕ q:ℂ) * amp s.sgn (holeVec ψ) Y q σ - (ϕ p:ℂ) * amp s.sgn (holeVec ψ) Y p (swapCfg p q σ)) := by
    unfold sqn
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [norm_sub_rev, swapCfg_comm]
  rw [hT, hT']
  have hmass (x) :
      (∑ σ, ‖(ϕ x:ℂ) * amp s.sgn (holeVec ψ) Y x σ‖ ^ 2) =
      ϕ x ^ 2 * (if x ∈ Y then 0 else sqn (holeVec ψ (insert x Y))) := by
    rw [← sqn_amp s, sqn, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by simp [mul_pow]
  by_cases hp : p ∈ Y <;> by_cases hq : q ∈ Y
  · simp [hp,hq,amp_mem,sqn]
  · simpa [hp,hq,amp_mem,sqn] using hmass q
  · simp only [hp,hq,ite_true,ite_false,amp_mem,Pi.zero_apply,mul_zero,zero_sub,add_zero,sqn,norm_neg]
    rw [sum_swapCfg p q (fun σ => ‖(ϕ p:ℂ) * amp s.sgn (holeVec ψ) Y p σ‖ ^ 2)]
    simpa only [hp,ite_false,sqn] using hmass p
  · simp only [hp, hq, ite_false]
    ring

end Bonds


lemma sum_steps (hL : 3 ≤ L) (F : Sites .d3 L → Sites .d3 L → ℝ)
    (hF : ∀ x y, 0 ≤ F x y) :
    (∑ e ∈ bonds .d3 L Finset.univ, F e.1 e.2) =
    ∑ a : Fin Dim.d3.toNat, ∑ x, (F x (x + Pi.single a 1) + F (x + Pi.single a 1) x) := by
  classical
  have he : (∑ e ∈ bonds .d3 L Finset.univ, F e.1 e.2) =
      ∑ x, ∑ p : Fin Dim.d3.toNat × Bool, F x (Crossover.stepBy p x) := by
    rw [bonds,Finset.sum_filter,Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact le_antisymm (Crossover.sum_adj_le x (hF x)) (Crossover.sum_stepBy_le hL x (hF x))
  rw [he, Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool, Finset.sum_add_distrib]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (Pi.single a 1 : Sites .d3 L))]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  funext k
  by_cases hk : k = a
  · subst hk
    simp [Crossover.stepBy]
  · simp [Crossover.stepBy,hk]

lemma hop_cost (hL : 3 ≤ L) (g : TJConf (Sites .d3 L) → ℂ)
    (ϕ : Sites .d3 L → ℝ) (a : Fin Dim.d3.toNat) (x : Sites .d3 L) :
    ∑ Y : Region .d3 L, sqn (hopVec (family g ϕ Y) a x) =
      weightedOrdCost (stdSign _) ϕ x (x + Pi.single a 1) g +
      weightedOrdCost (stdSign _) ϕ (x + Pi.single a 1) x g := by
  have hn : x ≠ x + Pi.single a 1 := by
    intro h
    have he := congrFun h a
    simp only [Pi.add_apply, Pi.single_eq_same, left_eq_add] at he
    exact Crossover.one_ne_zero_zmod (by omega) he
  exact bond_cost (stdSign _) ϕ g hn

theorem kinetic_sum (hL : 3 ≤ L) (R : ℝ) (g : TJConf (Sites .d3 L) → ℂ)
    (ϕ : Sites .d3 L → ℝ) :
    weightedKinetic .d3 R ϕ g =
      R^2 * ∑ Y : Region .d3 L, ∑ a : Fin Dim.d3.toNat, ∑ x : Sites .d3 L, sqn (hopVec (family g ϕ Y) a x) := by
  rw [weightedKinetic, sum_steps hL (fun x y => weightedOrdCost (stdSign _) ϕ x y g)
    (fun x y => weightedOrdCost_nonneg _ _ _ _ _)]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Region .d3 L)))]
  refine congrArg (R^2 * ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Region .d3 L)))]
  exact Finset.sum_congr rfl fun x _ => (hop_cost hL g ϕ a x).symm

end WeakExchange.FixedShift
