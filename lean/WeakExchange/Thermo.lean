-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Bulk
public import WeakExchange.Continuity
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

/-! # The canonical thermodynamic limit of the projected model -/

lemma packingCost_pos (d : Dim) {J : ℝ} (hj : 0 < J) : 0 < packingCost d J := by
  have := Sec1.dim_toReal_pos d
  unfold packingCost surfaceCost backgroundCost changeCost
  positivity

private lemma packing_error {F e D a b z x y C T : ℝ} (hd : 0 ≤ D) (ha : 0 ≤ a)
    (hc : D + a ≤ C)
    (hf : F ≤ e + D * (|1 - x - z| + b))
    (hT : e + D * (|1 - y - z| + b) ≤ T) :
    F + a * x ≤ T + a * y + C * |x - y| := by
  have htri : |1 - x - z| ≤ |1 - y - z| + |x - y| := by
    rw [show 1 - x - z = 1 - y - z - (x - y) by ring]
    exact abs_sub _ _
  linarith only [hf, hT, mul_le_mul_of_nonneg_left htri hd,
    mul_le_mul_of_nonneg_left (le_abs_self (x-y)) ha, mul_le_mul_of_nonneg_right hc (abs_nonneg (x-y))]

lemma mixture_value_bound (d : Dim) {J : ℝ} (hj : 0 < J)
    {L : ℕ} [NeZero L] (hl : IsEvenTorusSize L) (h k : ℕ) (t : ℝ) :
    mixtureValue d J t L h k + J * exchangeDensity d.toNat + 2 * d.toReal * mixDensity d L h k t ≤
      t * finiteEnergy d J L h + (1-t) * finiteEnergy d J L k + packingCost d J / L := by
  have hraw := (abs_le.mp (raw_zero_bound d hj hl)).2
  have hed := edge_bound d hj (show 0 < L by have := hl.1; omega)
  have hd := Sec1.dim_toReal_pos d
  have hc : (surfaceCost d J + backgroundCost d J) / L ≤ packingCost d J / L := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold packingCost changeCost
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  rw [normalized_energy, normalized_energy]
  unfold mixtureValue mixDensity
  simp only [div_eq_mul_inv] at hraw hed hc ⊢
  linarith only [hraw, hed, hc]

theorem packing_physical (d : Dim) {J : ℝ} (hj : 0 < J) :
    PackingBound d J (packingCost d J) := by
  intro L h k hl hh hk t ht ε hε
  have hL : 0 < L := by have := hl.1; omega
  let _ : NeZero L := ⟨hL.ne'⟩
  have hd := Sec1.dim_toReal_pos d
  have hcost : changeCost d J + 2 * d.toReal ≤ packingCost d J := by
    unfold packingCost
    have hs : 0 ≤ surfaceCost d J := by unfold surfaceCost; positivity
    have hb : 0 ≤ backgroundCost d J := by unfold backgroundCost; positivity
    linarith
  have lim := mixture_limit d hL hh hk J ht
  filter_upwards [eventually_ge_atTop (L + 2), lim.eventually
    (gt_mem_nhds (lt_add_of_pos_right (mixtureValue d J t L h k) hε))] with M hbig hu
  intro hm m hM
  let _ : NeZero M := ⟨even_size_ne_zero hm⟩
  have hmix := mixed_finite d hl hm hbig hh hk hM hj ht
  have he := mixture_value_bound d hj hl h k t
  have hbase := (abs_le.mp (raw_zero_bound d hj hm)).1
  have hcontrol : rawF d J M m / (M:ℝ)^d.toNat + 2 * d.toReal * holeDensity d M m ≤
      (mixtureValue d J t L h k + ε - backgroundCost d J / M) +
      2 * d.toReal * mixDensity d L h k t +
      packingCost d J * |holeDensity d M m - mixDensity d L h k t| := by
    refine packing_error (by unfold changeCost; positivity) (by positivity) hcost hmix ?_
    exact le_sub_iff_add_le.mpr (le_of_lt hu)
  rw [normalized_energy d J M m]
  unfold mixDensity at he hcontrol
  linarith only [he, hbase, hcontrol]

/-- The limit of the excess energy exists for every J > 0 at all densities
from zero to one, in either dimension. It is nonnegative, convex and
continuous, and vanishes at zero hole density. -/
theorem thermodynamic (d : Dim) {J : ℝ} (hj : 0 < J) :
    HasEnergyLimit d J ∧ ConvexOn ℝ (Set.Icc 0 1) (energy d J) ∧
      ContinuousOn (energy d J) (Set.Icc 0 1) ∧ energy d J 0 = 0 ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ energy d J x := by
  have hc := packingCost_pos d hj
  have hp := packing_physical d hj
  have ht := canonical_of_packing hj hc hp
  exact ⟨ht, convex_of_packing hj hc hp, continuous_energy ht, energy_zero _ _,
    fun _ hx => energy_nonneg hj ht hx⟩

end WeakExchange
