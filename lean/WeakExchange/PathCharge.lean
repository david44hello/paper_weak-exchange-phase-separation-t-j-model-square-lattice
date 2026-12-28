-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CollarCost
public import WeakExchange.LevelCost
import Mathlib

/-! # Charging a whole path with constants independent of the exchange -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

def parentPrice (d : Dim) (b s : ℝ) : ℝ :=
  16 * blockFactor d / (s ^ 5 * (b/8) ^ 3) * parentFactor d

def smallCharges (d : Dim) (b c s : ℝ) (M : ℕ) : Prop :=
  96 ≤ s ∧ 8 * 24 ≤ rhoStarConst d * s ∧
    parentPrice d b s + collarFactor d b M / s ≤ 2 * c

/-- The price per unit area can be made as small as desired, for every
chain length simultaneously. The chosen side threshold does not use J. -/
theorem smallCharges_threshold (d : Dim) (b : ℝ) (hb : 0 < b) (M : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ s₀ : ℝ, 1 ≤ s₀ ∧ ∀ s ≥ s₀, smallCharges d b c s M := by
  let A := 16 * blockFactor d / (b/8)^3 * parentFactor d
  let B := collarFactor d b M
  let T := max 96 (8 * 24 / rhoStarConst d)
  have hρ := Sec1.rhoStarConst_pos d
  refine ⟨max T ((A+B)/(2*c)), ?_, ?_⟩
  · unfold T
    exact le_trans (by norm_num : (1:ℝ) ≤ 96) ((le_max_left _ _).trans (le_max_left _ _))
  intro s hs
  obtain ⟨hT,hAB⟩ := max_le_iff.mp hs
  obtain ⟨h96,hsize⟩ := max_le_iff.mp hT
  have hs1 : 1 ≤ s := by linarith
  have hs' : 0 < s := by linarith
  refine ⟨h96, by rw [mul_comm (rhoStarConst d)]; exact (div_le_iff₀ hρ).mp hsize, ?_⟩
  have hA : 0 ≤ A := by
    have := blockFactor_pos d
    have hp := parentFactor_pos d
    unfold A
    positivity
  calc
    _ = A / s^5 + B / s := by unfold A B parentPrice; ring
    _ ≤ A / s + B / s := by gcongr; exact le_self_pow₀ hs1 (by decide)
    _ ≤ 2 * c := by
      rw [← add_div, div_le_iff₀ hs', mul_comm]
      exact (div_le_iff₀ (by positivity)).mp hAB

abbrev PathEntry (d : Dim) (L : ℕ) :=
  (Finset (Sites d L) → ℝ) × PlanState d L × List (ReadStep d L × (Finset (Sites d L) → ℝ))

variable {d : Dim} {L q M k : ℕ} [NeZero L] {J b c : ℝ}

lemma cover_charge (hL : q ∣ L) (h2q : 2*q ≤ L) (hk : blockSide q k ∣ L)
    (hJ : 0 < J) (hR : 1 ≤ polaronR d (4/J)) (hb : 0 < b) (hb' : b ≤ 1/8)
    (hc : smallCharges d b c (width d J q) M)
    {st : PlanState d L} {X : Finset (Sites d L)}
    (hcl : st.IsClosed q M k b) (hfit : (symGrid d L q hL h2q).stateFits J b k st X) :
    let D := symGrid d L q hL h2q
    let s := width d J q
    ∑ t ∈ st.cover q M k b, D.stepCost J b X t ≤
      Scale.rate (blockFactor d) s (b/8) k * ((torusSites d L:ℝ) / polaronR d (4/J)^d.toNat) +
      2 * c * (s ^ (d.toNat-1) * D.pay J st.u X) := by
  intro D s
  obtain ⟨h96,hsize,hsmall⟩ := hc
  have hs : 1 ≤ width d J q := by linarith
  have hq : 96 ≤ q := by
    have hp : 0 < polaronR d (4/J) := zero_lt_one.trans_le hR
    have h1 := (le_div_iff₀ hp).mp h96
    exact_mod_cast (show (96:ℝ) ≤ q by linarith)
  have ht := top_charge hL h2q hk hs hR hb hb' hsize X
  have hl := lower_charge hL h2q hk hJ hs hR hb hb' hsize hcl hfit
  have hf := collar_charge (M := M) hL h2q hq hJ hs hR hb hb' hsize X st.u
  have hn := D.stepCost_nonneg J b X
  refine (charge_union hn _ _).trans ((add_le_add ((charge_union hn _ _).trans
    (add_le_add ht hl)) hf).trans ?_)
  rw [add_assoc]
  apply add_le_add_right
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hsmall
    (mul_nonneg (pow_nonneg (zero_le_one.trans hs) _) (D.paid_nonneg hJ st.u X)))
  unfold parentPrice
  ring

def pathHops (e : PathEntry d L) (X : Finset (Sites d L)) : ℝ :=
  (e.2.2.map fun p => hopPrice (torusGraph d.toNat L) p.2 X).sum

/-- Exact node prices on a nonzero branch. A zero branch need not
satisfy any occupation inequality. -/
theorem path_charge (hL : q ∣ L) (h2q : 2*q ≤ L) (hk : blockSide q k ∣ L)
    (hJ : 0 < J) (hR : 1 ≤ polaronR d (4/J)) (hb : 0 < b) (hb' : b ≤ 1/8)
    (hc : smallCharges d b c (width d J q) M) (hm : 1 ≤ M)
    {e : PathEntry d L} {X : Finset (Sites d L)}
    (he : e ∈ ((symGrid d L q hL h2q).planTree J b M k).leavesOf (fun _ => 1))
    (hne : e.1 X ≠ 0) :
    let D := symGrid d L q hL h2q
    let s := width d J q
    polaronR d (4/J)^2 * pathHops e X ≤
      Scale.rate (blockFactor d) s (b/8) k * ((torusSites d L:ℝ) / polaronR d (4/J)^d.toNat) +
      2 * c * (s ^ (d.toNat-1) * D.pay J e.2.1.u X) := by
  intro D s
  obtain ⟨_,hcl,hnd,hval,hfit⟩ := D.planTree_invariant hb M k e he
  have hq : 4 ≤ q := by
    have hp : 0 < polaronR d (4/J) := zero_lt_one.trans_le hR
    have h1 := (le_div_iff₀ hp).mp hc.1
    exact_mod_cast (show (4:ℝ) ≤ q by linarith)
  have hsum : polaronR d (4/J)^2 * pathHops e X =
      ∑ t ∈ (e.2.2.map Prod.fst).toFinset, D.stepCost J b X t := by
    rw [List.sum_toFinset _ hnd, List.map_map, pathHops, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    simp only [Function.comp_apply, Grid.stepCost, (hval p hp).1]
  rw [hsum]
  refine le_trans ?_ (cover_charge hL h2q hk hJ hR hb hb' hc hcl (hfit X hne))
  apply charge_support (D.stepCost_nonneg J b X)
  intro t ht hcost
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  exact PlanState.cover_step hL h2q hq (hfit X hne) hm _ (hval p hp).2.2 hcost

end WeakExchange
