-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.StepCover
import Mathlib

/-! # Sum of the active block charges at each scale -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

def blockFactor (d : Dim) : ℝ := 4 * slopeFactor d

def parentFactor (d : Dim) : ℝ :=
  (24 * (3 : ℝ) ^ (2 * d.toNat + 1) + 8) * 3 ^ d.toNat

lemma blockFactor_pos (d : Dim) : 0 < blockFactor d :=
  mul_pos (by norm_num) (slopeFactor_pos d)

lemma parentFactor_pos (d : Dim) : 0 < parentFactor d := by
  unfold parentFactor; positivity

variable {d : Dim} {L q M k j : ℕ} [NeZero L] {J b : ℝ}

/-- A read family is charged only for its active members. -/
lemma block_family (hL : q ∣ L) (h2q : 2*q ≤ L) (hj : blockSide q j ∣ L)
    (hs : 1 ≤ width d J q) (hR : 1 ≤ polaronR d (4 / J))
    (hb : 0 < b) (hb' : b ≤ 1/8) (hsize : 8 * 24 ≤ rhoStarConst d * width d J q)
    (X : Finset (Sites d L)) {T : Finset (Sites d L)} (hT : T ⊆ corners d L (blockSide q j)) :
    let D := symGrid d L q hL h2q
    let s := width d J q
    ∑ t ∈ T.image (ReadStep.block j), D.stepCost J b X t ≤
      Scale.rate (blockFactor d) s (b/8) j *
        (((T.filter fun c => (1:ℝ)/2 ≤ D.blockOcc J j c X).card:ℝ) *
          Scale.length s j ^ d.toNat) := by
  intro D s
  refine (Finset.sum_image_le_of_nonneg (fun t _ => D.stepCost_nonneg J b X t)).trans ?_
  refine (Finset.sum_le_sum (fun a ha =>
    symGrid_block_cost hL h2q hj (hT ha) hs hR hb hb' hsize X)).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold D s blockFactor
  exact le_of_eq (by ring)

theorem top_charge (hL : q ∣ L) (h2q : 2*q ≤ L) (hk : blockSide q k ∣ L)
    (hs : 1 ≤ width d J q) (hR : 1 ≤ polaronR d (4 / J))
    (hb : 0 < b) (hb' : b ≤ 1/8) (hsize : 8 * 24 ≤ rhoStarConst d * width d J q)
    (X : Finset (Sites d L)) :
    let D := symGrid d L q hL h2q
    let s := width d J q
    ∑ t ∈ topSteps d L q k, D.stepCost J b X t ≤
      Scale.rate (blockFactor d) s (b/8) k *
        ((torusSites d L:ℝ) / polaronR d (4/J) ^ d.toNat) := by
  intro D s
  have hR' := zero_lt_one.trans_le hR
  have hs' := zero_lt_one.trans_le hs
  refine (block_family hL h2q hk hs hR hb hb' hsize X (Finset.Subset.refl _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Scale.rate_pos (blockFactor_pos d) hs' (by positivity) k).le
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _))
    (pow_pos (Scale.length_pos hs' k) d.toNat).le).trans ?_
  rw [card_block_corners hk, ← width_blockSide, width, Nat.cast_pow, div_pow,
    ← mul_div_assoc, ← mul_pow, ← Nat.cast_mul, Nat.div_mul_cancel hk]
  simp [torusSites]

theorem lower_charge (hL : q ∣ L) (h2q : 2*q ≤ L) (hk : blockSide q k ∣ L)
    (hJ : 0 < J) (hs : 1 ≤ width d J q) (hR : 1 ≤ polaronR d (4 / J))
    (hb : 0 < b) (hb' : b ≤ 1/8) (hsize : 8 * 24 ≤ rhoStarConst d * width d J q)
    {st : PlanState d L} {X : Finset (Sites d L)}
    (hcl : st.IsClosed q M k b) (hfit : (symGrid d L q hL h2q).stateFits J b k st X) :
    let D := symGrid d L q hL h2q
    let s := width d J q
    ∑ t ∈ st.lowerSteps q k b, D.stepCost J b X t ≤
      16 * blockFactor d / (s ^ 5 * (b/8) ^ 3) *
        (parentFactor d * s ^ (d.toNat-1) * D.pay J st.u X) := by
  classical
  intro D s
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hg : 0 < b/8 := by positivity
  have hpay := D.paid_nonneg hJ st.u X
  have hpar := parentFactor_pos d
  have hn := D.stepCost_nonneg J b X
  let A := blockFactor d
  let B := 24 * (3:ℝ) ^ (2 * d.toNat + 1) + 8
  let P := D.pay J st.u X
  have hbudget := Scale.parent_budget (blockFactor_pos d).le hs' hg k
  refine (charge_cover hn (Finset.range k) (fun j =>
    (st.opening q j b).biUnion fun p =>
      (childBlocks d L q j p).image (ReadStep.block j))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hbudget (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjk := Finset.mem_range.mp hj
  have hnext := blockSide_dvd_of_top (q := q) (show j+1 ≤ k from hjk) hk
  have hcur := blockSide_dvd_of_top (q := q) hjk.le hk
  let rateJ := Scale.rate A s (b/8) j
  let ℓ := Scale.length s (j+1)
  let γ := levelGap b (j+1)
  let Q := cubes3 d L q (j+1)
  let Z := rateJ * (B * γ⁻¹ * ℓ * s ^ (d.toNat-1))
  have hrate : 0 < rateJ := Scale.rate_pos (blockFactor_pos d) hs' hg _
  have hγ : 0 < γ := levelGap_pos hb _
  have hℓ : 0 < ℓ := Scale.length_pos hs' _
  have hZ : 0 ≤ Z := by unfold Z B; positivity
  refine (charge_cover hn (st.opening q j b) (fun p =>
    (childBlocks d L q j p).image (ReadStep.block j))).trans ?_
  calc
    _ ≤ ∑ p ∈ st.opening q j b, Z * D.payOn J st.u X (Q p) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hp',hr,hd⟩ := Finset.mem_filter.mp hp
      have hvol := D.lemma_3_3_b hJ hb (by linarith) hcl hfit hjk hnext hp' hr hd
      refine (block_family hL h2q hcur hs hR hb hb' hsize X (childBlocks_subset p)).trans ?_
      refine (mul_le_mul_of_nonneg_left hvol hrate.le).trans ?_
      exact le_of_eq (mul_assoc rateJ _ _).symm
    _ ≤ ∑ p ∈ corners d L (blockSide q (j+1)), Z * D.payOn J st.u X (Q p) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun a _ _ => mul_nonneg hZ (D.payOn_nonneg hJ _ _ _))
    _ ≤ Z * ((3:ℝ) ^ d.toNat * P) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (D.sum_payOn_cubes3 hJ hnext st.u X) hZ
    _ = _ := by
      change Z * _ = rateJ * ℓ / γ * (parentFactor d * s ^ (d.toNat-1) * P)
      unfold Z B parentFactor
      ring

end WeakExchange
