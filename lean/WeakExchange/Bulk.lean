-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Mixture
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

/-! # Bulk and boundary terms in the packing inequality -/

def surfaceCost (d : Dim) (J : ℝ) := (1 + J/2) * (2 * d.toNat : ℝ)
def backgroundCost (d : Dim) (J : ℝ) := J * (4 * d.toNat : ℝ)
def packingCost (d : Dim) (J : ℝ) :=
  surfaceCost d J + backgroundCost d J + changeCost d J + 2 * d.toReal

lemma raw_zero_bound (d : Dim) {J : ℝ} (hj : 0 < J) {L : ℕ} (hl : IsEvenTorusSize L) :
    |rawF d J L 0 / (L:ℝ)^d.toNat + J * exchangeDensity d.toNat| ≤
      backgroundCost d J / L := by
  let _ : NeZero L := ⟨even_size_ne_zero hl⟩
  have h := mul_le_mul_of_nonneg_left (ExDensity.torus_density_bound d.toNat L) hj.le
  rw [rawF, dite_eq_right (NeZero.ne L),
    CellMeas.torusF_zero_eq_neg_mul_undopedMax d L (4 / J) (by positivity),
    exchange_of_inverse, undopedMax_eq _ (torus_bipartite _ _ hl.2), exchangeDensity_eq]
  have habs (x : ℝ) : J * |x| = |J*x| := by rw [abs_mul, abs_of_pos hj]
  rw [habs] at h
  unfold backgroundCost
  have heq : -(J * exMax (torusGraph d.toNat L)) / (L:ℝ)^d.toNat +
      J * ExDensity.boxDensity d.toNat =
      -(J * (exMax (torusGraph d.toNat L) / (L:ℝ)^d.toNat -
        ExDensity.boxDensity d.toNat)) := by ring
  rw [heq, abs_neg, mul_div_assoc]
  exact h

lemma edge_bound (d : Dim) {J : ℝ} (hj : 0 < J) {L : ℕ} (hl : 0 < L) :
    edgeAllowance d J L / (L:ℝ)^d.toNat ≤ surfaceCost d J / L := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold edgeAllowance surfaceCost
  linarith only [mul_le_mul_of_nonneg_left (blockSurface_bound d.toNat L)
    (show 0 ≤ 1 + J / 2 by positivity)]

def mixDensity (d : Dim) (L h k : ℕ) (t : ℝ) :=
  t * holeDensity d L h + (1-t) * holeDensity d L k

lemma count_fraction (d : Dim) {L h : ℕ} (hl : 0 < L) (hh : h ≤ torusSites d L) :
    ecount d L h / (L:ℝ)^d.toNat = 1 - holeDensity d L h := by
  unfold ecount holeDensity torusSites
  rw [Nat.cast_sub (show h ≤ L ^ d.toNat from hh), Nat.cast_pow, sub_div, div_self (by positivity)]

lemma mix_electrons (d : Dim) {L h k : ℕ} (hl : 0 < L)
    (hh : h ≤ torusSites d L) (hk : k ≤ torusSites d L)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun M => mixBoxes d L M t (ecount d L h) (ecount d L k))
      atTop (𝓝 (1 - mixDensity d L h k t)) := by
  have he := mixed_limit d hl ht (ecount d L h) (ecount d L k)
  rw [add_div, mul_div_assoc, mul_div_assoc (1-t),
    count_fraction d hl hh, count_fraction d hl hk] at he
  unfold mixDensity
  convert he using 2
  ring

/-- The part of the raw energy upper bound independent of the final
hole count. The remaining term costs at most changeCost times the density
mismatch, and the background error is already accounted for here. -/
def mixtureUpper (d : Dim) (J t : ℝ) (L h k M : ℕ) : ℝ :=
  mixBoxes d L M t (rawF d J L h + edgeAllowance d J L)
      (rawF d J L k + edgeAllowance d J L) +
    changeCost d J * (|1 - mixDensity d L h k t -
      mixBoxes d L M t (ecount d L h) (ecount d L k)| +
        2 * (L:ℝ)^d.toNat / (M:ℝ)^d.toNat) + backgroundCost d J / M

def mixtureValue (d : Dim) (J t : ℝ) (L h k : ℕ) : ℝ :=
  (t * (rawF d J L h + edgeAllowance d J L) +
    (1-t) * (rawF d J L k + edgeAllowance d J L)) / (L:ℝ)^d.toNat

lemma mixture_limit (d : Dim) {L h k : ℕ} (hl : 0 < L)
    (hh : h ≤ torusSites d L) (hk : k ≤ torusSites d L)
    (J : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (mixtureUpper d J t L h k) atTop (𝓝 (mixtureValue d J t L h k)) := by
  have hv := mixed_limit d hl ht (rawF d J L h + edgeAllowance d J L)
    (rawF d J L k + edgeAllowance d J L)
  have he := ((mix_electrons d hl hh hk ht).const_sub (1 - mixDensity d L h k t)).abs
  have hm : Tendsto (fun M : ℕ => (M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hvol : Tendsto (fun M : ℕ => (M:ℝ)^d.toNat) atTop atTop :=
    (tendsto_pow_atTop (by cases d <;> decide : d.toNat ≠ 0)).comp hm
  have hp := hvol.inv_tendsto_atTop.const_mul (2 * (L:ℝ)^d.toNat)
  have hb := hm.inv_tendsto_atTop.const_mul (backgroundCost d J)
  have hu := (hv.add ((he.add hp).const_mul (changeCost d J))).add hb
  simp only [sub_self, abs_zero, mul_zero, add_zero] at hu
  refine hu.congr' (Eventually.of_forall fun M => ?_)
  simp only [mixtureUpper, div_eq_mul_inv, Pi.inv_apply]

end WeakExchange
