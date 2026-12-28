-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.AllOrigins
public import WeakExchange.ChainLaw
import Mathlib

/-! # Averaging the translated count over the actual read tree -/

@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

variable {d : Dim} {L q k r M h : ℕ} [NeZero L] {J b ε m c η : ℝ}

def waveCount (d : Dim) (J b ε : ℝ) (N : ℕ) (f : Wave d L) : ℝ :=
  ∑ ξ, ‖f ξ‖ ^ 2 * ((middleSites d J b ε N (holes ξ)).card:ℝ)

lemma waveCount_split (d : Dim) (J b ε : ℝ) (N : ℕ) (f : Wave d L)
    {n : ℕ} (θ : Fin n → Finset (Sites d L) → ℝ) (hθ : ∀ X, ∑ i, θ i X ^ 2 = 1) :
    ∑ i, waveCount d J b ε N (labelState f (θ i)) = waveCount d J b ε N f := by
  unfold waveCount
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  simp only [labelState, weigh, Function.comp_apply, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, ← Finset.sum_mul, hθ, one_mul]

def countPrice (d : Dim) (J b ε : ℝ) (q k r : ℕ) :=
  allFactor d J q r * Scale.length (width d J q) k / (ε * levelGap b k)

lemma countPrice_pos (d : Dim) (hJ : 0 < J) (hb : 0 < b) (hε : 0 < ε)
    (hq : 0 < q) (k r : ℕ) : 0 < countPrice d J b ε q k r :=
  div_pos (mul_pos (allFactor_pos d hJ hq r)
    (Scale.length_pos (div_pos (Nat.cast_pos.mpr hq) (polaronR_pos d (by positivity))) _))
    (mul_pos hε (levelGap_pos hb k))

theorem Grid.entry_count (D : Grid d L q) (hj : blockSide q (k+r) ∣ L)
    (hJ : 0 < J) (hb : 0 < b) (hb' : b ≤ 1/8) (hm : enoughInside d b q k r)
    (hε : 0 < ε) {e : PathEntry d L} (he : e ∈ D.entries J b M k) (f : Wave d L) :
    waveCount d J b ε (blockSide q (k+r)) (labelState f e.1) ≤
      countPrice d J b ε q k r * D.payment J e.2.1.u (labelState f e.1) := by
  obtain ⟨_,hcl,_,_,hfit⟩ := D.planTree_invariant hb M k e he
  rw [payment, Finset.mul_sum]
  refine Finset.sum_le_sum fun ξ _ => ?_
  by_cases hz : e.1 (holes ξ) = 0
  · simp [labelState, weigh, hz]
  rw [mul_left_comm (countPrice ..)]
  exact mul_le_mul_of_nonneg_left (D.all_origins hj hJ hb hb' hm hε hcl (hfit _ hz))
    (sq_nonneg _)

/-- Combine the chain with the energy floors of all leaves at p = 0.
The hole count h is arbitrary. This permits a padded state to have
additional holes outside the original torus. -/
theorem wave_count_bound (hL : q ∣ L) (h2q : 2*q ≤ L) (hj : blockSide q (k+r) ∣ L)
    (hJ : 0 < J) (hR : 1 ≤ polaronR d (4/J)) (hb : 0 < b) (hb' : b ≤ 1/8)
    (hc : smallCharges d b c (width d J q) M) (hm : 1 ≤ M)
    (hr : enoughInside d b q k r) (hε : 0 < ε)
    (hp : pressure (energy d J) (cutoff d J (8*b)) m = 0)
    (hpay : 0 < readPayment d J c q) {f : Wave d L}
    (hf : sector d L h f) (h1 : nsq f = 1)
    (hl : ∀ D : Grid d L q, ∀ u : Sites d L → Kind, ∀ g : Wave d L,
      sector d L h g → D.allowed J (8*b/8) M u g →
        LeafFloor d L h q J (8*b) m (readPayment d J c q) η D u g) :
    waveCount d J b ε (blockSide q (k+r)) f ≤ countPrice d J b ε q k r / readPayment d J c q *
      (torusGrand d L J m h f + (readError d J b q k + η) * torusSites d L) := by
  let D := symGrid d L q hL h2q
  let E := D.entries J b M k
  let g := fun i => labelState f (E.get i).1
  let P := fun i => D.payment J (E.get i).2.1.u (g i)
  let C := readPayment d J c q
  let N := (torusSites d L:ℝ)
  have hk : blockSide q k ∣ L := (blockSide_dvd_of_le q (Nat.le_add_right k r)).trans hj
  have ht := chain_finite hL h2q hk hJ hR hb hb' hc hm m h f
  change (∑ i, (torusGrand d L J m h (g i) - C * P i)) ≤
    torusGrand d L J m h f + readError d J b q k * N * nsq f at ht
  rw [h1,mul_one] at ht
  have mass : ∑ i, nsq (g i) = 1 :=
    (label_mass (fun i => (E.get i).1) (D.entries_partition J b M k) f).trans h1
  have hstep : ∀ i, -η*N * nsq (g i) + C * P i ≤ torusGrand d L J m h (g i) - C * P i := by
    intro i
    have ha := D.planTree_allowed (J := J) hb M k f (List.get_mem E i)
    have hh := hl D (E.get i).2.1.u (g i) (label_sector hf _) (by
      rw [show 8*b/8 = b by ring]
      exact ha)
    unfold LeafFloor at hh
    simp only [hp,neg_zero,zero_mul,zero_sub] at hh
    change -(η * N) * nsq (g i) + 2 * C * P i ≤ torusGrand d L J m h (g i) at hh
    linarith only [hh]
  have hs := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hstep i)).trans ht
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mass, mul_one] at hs
  have hs' : C * (∑ i, P i) ≤ torusGrand d L J m h f + (readError d J b q k + η) * N := by
    linarith only [hs]
  rw [← waveCount_split d J b ε (blockSide q (k+r)) f (fun i => (E.get i).1)
    (D.entries_partition J b M k)]
  refine (Finset.sum_le_sum (fun i _ =>
    D.entry_count hj hJ hb hb' hr hε (List.get_mem E i) f)).trans ?_
  rw [← Finset.mul_sum]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hs'
    (div_nonneg (countPrice_pos d hJ hb hε D.positive k r).le hpay.le))
  rw [← mul_assoc, div_mul_cancel₀ _ hpay.ne']

end WeakExchange
