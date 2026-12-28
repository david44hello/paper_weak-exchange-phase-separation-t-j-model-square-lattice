-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointSeaSplit
import Mathlib

/-! # Separating sea bulk energy, free exchange and gradients -/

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
local instance instDecidableEqSitesJSvol {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

open GluePrice

def missing (W : Region d L) (ψ : Sites d L → ℝ) : ℝ :=
  ∑ x ∈ Wᶜ, (1-(ψ x)^2)

lemma missing_split {ψ ψ' : Sites d L → ℝ} (hd : Disjoint I J)
    (hi : ∀ x ∈ I, ψ x = 0) (hj : ∀ x ∈ J, ψ' x = 0)
    (h : ∀ x, ψ x = 1 ∨ ψ' x = 1) :
    ((layer I J).card:ℝ) - (∑ x, (ψ x * ψ' x)^2) = missing I ψ + missing J ψ' := by
  have hsum (A : Region d L) (g : Sites d L → ℝ) :
      ∑ x ∈ A, g x = ∑ x, if x ∈ A then g x else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hc : ((layer I J).card:ℝ) = ∑ x ∈ layer I J, (1:ℝ) := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_one]
  unfold missing
  rw [hc,hsum (layer I J),hsum Iᶜ,hsum Jᶜ,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx := h x
  by_cases hxI : x ∈ I
  · have hxJ := Finset.disjoint_left.mp hd hxI
    have hv := hx.resolve_left (by rw [hi _ hxI]; exact zero_ne_one)
    simp [mem_layer,hxI,hxJ,hi _ hxI,hv]
  by_cases hxJ : x ∈ J
  · have hv := hx.resolve_right (by rw [hj _ hxJ]; exact zero_ne_one)
    simp [mem_layer,hxI,hxJ,hj _ hxJ,hv]
  rcases hx with hv|hv <;> simp [mem_layer,hxI,hxJ,hv]

variable {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}
namespace CollarData
variable (C : CollarData R w ς kc s r)

omit [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

lemma mask_split (h : Separated R w I J) (ω : ReadPair I J τ P P' ι ι') :
    (layer I J).card - (∑ x, (C.profile.mask ω x)^2) =
    missing I (seaWeightOne R w (blochVec C.u) I (C.N ω.1) (s.dir ς kc ω.1)) +
    missing J (seaWeightOne R w (blochVec C.u) J (C.N' ω.2) (r.dir ς kc ω.2)) := by
  have hw : 0 < w := by linarith [C.hw]
  simp only [C.mask_eq,seaWeightTwo]
  refine missing_split ((C.gap).disjoint (by positivity)) ?_ ?_ ?_
  · intro x hx
    exact seaWeightOne_of_le_w hw _ _ _ (by rw [rescaledDist_eq_zero_of_mem R hx]; exact hw.le)
  · intro x hx
    exact seaWeightOne_of_le_w hw _ _ _ (by rw [rescaledDist_eq_zero_of_mem R hx]; exact hw.le)
  · intro x
    by_cases hx : 4*w+1 ≤ rescaledDist R I x
    · exact .inl (seaWeightOne_of_four_w_add_one_le _ _ _ hx)
    · exact .inr (seaWeightOne_of_four_w_add_one_le _ _ _ (by linarith [h x]))

lemma price_gradient_split (h : Separated R w I J) (ω : ReadPair I J τ P P' ι ι') :
    (∑ a : Fin d.toNat, ∑ x : Sites d L,
        jointBond R w I J (C.profile.mask ω) (C.profile.direction ω) x (x + Pi.single a 1)) =
    (∑ a : Fin d.toNat, ∑ x : Sites d L,
        sideBond R w C.u I (C.N ω.1) (s.dir ς kc ω.1) x (x + Pi.single a 1)) +
    (∑ a : Fin d.toNat, ∑ x : Sites d L,
        sideBond R w C.u J (C.N' ω.2) (r.dir ς kc ω.2) x (x + Pi.single a 1)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [funext (C.mask_eq ω),funext (C.direction_eq ω)]
  exact split_sea_bond h C.hR (by linarith [C.hw]) C.hu (s.dir_unit C.hς kc ω.1)
    (r.dir_unit C.hς kc ω.2) _ _ (torusMaxDist_add_single_le_one x a)

end CollarData
end WeakExchange.JointState
