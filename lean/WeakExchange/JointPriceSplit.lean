-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointCellPrice
public import WeakExchange.JointSpinScale
public import WeakExchange.JointCollarPrice
import Mathlib

/-! # Separating the boundary strip from the interior full-cell charges -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory Whitney Reading
local instance instDecidableEqSitesJSplit {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

open Crude

lemma bonds_le_axis (D : Region d L) (f : Sites d L → Sites d L → ℝ)
    (hf : ∀ x y, 0 ≤ f x y) (hs : ∀ x y, f x y = f y x) :
    (∑ e ∈ bonds d L D, f e.1 e.2)/2 ≤
      ∑ a : Fin d.toNat, ∑ x, f x (x + Pi.single a 1) := by
  have hle : (∑ e ∈ bonds d L D, f e.1 e.2) ≤
      ∑ x, ∑ p, f x (Crossover.stepBy p x) := by
    refine le_trans (b := ∑ e ∈ bonds d L Finset.univ, f e.1 e.2)
      (Finset.sum_le_sum_of_subset_of_nonneg (Crude.bonds_mono (Finset.subset_univ _))
        (fun _ _ _ => hf _ _)) ?_
    rw [bonds,Finset.sum_filter,Finset.sum_product]
    exact Finset.sum_le_sum fun x _ => Crossover.sum_adj_le x (hf x)
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine hle.trans (le_of_eq ?_)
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


lemma split_outer (W D S : Region d L) (f : Sites d L → Sites d L → ℝ)
    (hf : ∀ x y, 0 ≤ f x y) (hs : ∀ x y, f x y = f y x)
    (h : ∀ e ∈ bonds d L Wᶜ, e.1 ∉ S → e.2 ∉ S →
      (e.1 ∈ D ∧ e.2 ∈ D) ∨ f e.1 e.2 = 0) :
    (∑ e ∈ bonds d L Wᶜ, f e.1 e.2)/2 ≤
    (∑ e ∈ (bonds d L Wᶜ).filter (fun e => e.1 ∈ S), f e.1 e.2) +
    ∑ a : Fin d.toNat, ∑ x ∈ D, f x (x + Pi.single a 1) := by
  let g := fun x y => if x ∈ S then f x y else 0
  let k := fun x y => if x ∈ D ∧ y ∈ D then f x y else 0
  have hg (x y) : 0 ≤ g x y := by unfold g; split <;> first | exact hf x y | exact le_rfl
  have hk (x y) : 0 ≤ k x y := by unfold k; split <;> first | exact hf x y | exact le_rfl
  have hb : (∑ e ∈ bonds d L Wᶜ, f e.1 e.2) ≤
      ∑ e ∈ bonds d L Wᶜ, (g e.1 e.2 + g e.2 e.1 + k e.1 e.2) := by
    refine Finset.sum_le_sum fun e he => ?_
    by_cases hx : e.1 ∈ S
    · rw [show g e.1 e.2 = f e.1 e.2 from ite_eq_left hx]
      exact (le_add_of_nonneg_right (hg _ _)).trans (le_add_of_nonneg_right (hk _ _))
    by_cases hy : e.2 ∈ S
    · rw [show g e.2 e.1 = f e.2 e.1 from ite_eq_left hy, hs e.2 e.1]
      exact (le_add_of_nonneg_left (hg _ _)).trans (le_add_of_nonneg_right (hk _ _))
    rcases h e he hx hy with hd|hz
    · rw [show k e.1 e.2 = f e.1 e.2 from ite_eq_left hd]
      exact le_add_of_nonneg_left (add_nonneg (hg _ _) (hg _ _))
    rw [hz]
    exact add_nonneg (add_nonneg (hg _ _) (hg _ _)) (hk _ _)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sum_bonds_swap Wᶜ g] at hb
  have hc := bonds_le_axis Wᶜ k hk (fun x y => if_congr and_comm (hs x y) rfl)
  have hd : (∑ a : Fin d.toNat, ∑ x, k x (x + Pi.single a 1)) ≤
      ∑ a : Fin d.toNat, ∑ x ∈ D, f x (x + Pi.single a 1) := by
    refine Finset.sum_le_sum fun a _ => ?_
    refine le_trans (le_of_eq (Finset.sum_subset (Finset.subset_univ D)
      (f := fun x => k x (x + Pi.single a 1)) (fun x _ hx => by simp [k,hx])).symm) ?_
    exact Finset.sum_le_sum fun x _ => by unfold k; split; exact le_rfl; exact hf _ _
  rw [Finset.sum_filter]
  change _ ≤ (∑ e ∈ bonds d L Wᶜ, g e.1 e.2) + _
  linarith only [hb,hc,hd]

end WeakExchange.JointState
