-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TreeCost
import Mathlib

/-! # The chain inequality for the finite torus -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

/-- Error per lattice site in original energy units. -/
def readError (d : Dim) (J b : ℝ) (q k : ℕ) : ℝ :=
  Scale.rate (blockFactor d) (width d J q) (b/8) k /
    (2 * polaronR d (4/J)^2 * polaronR d (4/J)^d.toNat)

/-- Coefficient per unit payment in original energy units. -/
def readPayment (d : Dim) (J c : ℝ) (q : ℕ) : ℝ :=
  c * width d J q ^ (d.toNat-1) / polaronR d (4/J)^2

variable {d : Dim} {L q M k : ℕ} [NeZero L] {J b c : ℝ}

lemma leaf_charge (hL : q ∣ L) (h2q : 2*q ≤ L) (hk : blockSide q k ∣ L)
    (hJ : 0 < J) (hR : 1 ≤ polaronR d (4/J)) (hb : 0 < b) (hb' : b ≤ 1/8)
    (hc : smallCharges d b c (width d J q) M) (hm : 1 ≤ M)
    {e : PathEntry d L}
    (he : e ∈ (symGrid d L q hL h2q).entries J b M k) (f : Wave d L) :
    let D := symGrid d L q hL h2q
    let g := labelState f e.1
    Grid.leafCost f e ≤ readPayment d J c q * D.payment J e.2.1.u g +
      (readError d J b q k * torusSites d L) * nsq g := by
  intro D g
  let R := polaronR d (4/J)
  have hr : 0 < R := zero_lt_one.trans_le hR
  rw [Grid.payment, nsq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun η _ => ?_
  by_cases hz : e.1 (holes η) = 0
  · simp [g, labelState, weigh, hz]
  have hp := path_charge hL h2q hk hJ hR hb hb' hc hm he hz
  have hp' : pathHops e (holes η) / 2 ≤ readPayment d J c q * D.pay J e.2.1.u (holes η) +
      readError d J b q k * torusSites d L := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * R^2 by positivity)
    calc
      _ = R^2 * pathHops e (holes η) := by ring
      _ ≤ _ := hp.trans (le_of_eq (by
        unfold readPayment readError R
        have hr' : 0 < polaronR d (4/J) := hr
        field_simp
        ring))
  refine (mul_le_mul_of_nonneg_left hp' (sq_nonneg ‖g η‖)).trans ?_
  exact le_of_eq (by ring)

/-- Proposition 3.4 on the four-adic chain. This estimate holds for
every input wave, with no support, normalization or density restriction.
The summation uses the actual angular tree leaves. -/
theorem chain_finite (hL : q ∣ L) (h2q : 2*q ≤ L) (hk : blockSide q k ∣ L)
    (hJ : 0 < J) (hR : 1 ≤ polaronR d (4/J)) (hb : 0 < b) (hb' : b ≤ 1/8)
    (hc : smallCharges d b c (width d J q) M) (hm : 1 ≤ M)
    (m : ℝ) (h : ℕ) (f : Wave d L) :
    let D := symGrid d L q hL h2q
    let e := (D.entries J b M k).get
    (∑ i, (torusGrand d L J m h (labelState f (e i).1) -
      readPayment d J c q * D.payment J (e i).2.1.u (labelState f (e i).1))) ≤
      torusGrand d L J m h f + readError d J b q k * torusSites d L * nsq f := by
  intro D e
  have ht := D.tree_charge J b m M k h f
  have hp : (∑ i, Grid.leafCost f (e i)) ≤
      ∑ i, (readPayment d J c q * D.payment J (e i).2.1.u (labelState f (e i).1) +
        (readError d J b q k * torusSites d L) * nsq (labelState f (e i).1)) :=
    Finset.sum_le_sum fun i _ =>
      leaf_charge hL h2q hk hJ hR hb hb' hc hm (List.get_mem _ i) f
  have hmass := label_mass (fun i => (e i).1) (D.entries_partition J b M k) f
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hp
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  dsimp only at ht hmass
  rw [hmass] at hp
  change (∑ i, torusGrand d L J m h (labelState f (e i).1)) -
    (∑ i, Grid.leafCost f (e i)) ≤ _ at ht
  linarith only [ht,hp]

end WeakExchange
