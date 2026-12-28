-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Model
import Mathlib

/-! # Approximating a prescribed density by finite systems -/

@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence

lemma side_size (n : ℕ) : IsEvenTorusSize (side n) := by
  unfold IsEvenTorusSize side
  exact ⟨by omega, n + 2, by omega⟩

instance side_neZero (n : ℕ) : NeZero (side n) :=
  ⟨by have := (side_size n).1; omega⟩

lemma side_top : Tendsto side atTop atTop :=
  tendsto_atTop_mono (fun n => by change n ≤ 2 * n + 4; omega) tendsto_id

lemma volume_top (d : Dim) : Tendsto (fun n => (torusSites d (side n) : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  exact tendsto_atTop_mono (fun n => Nat.le_self_pow (by cases d <;> decide : d.toNat ≠ 0)
    (side n)) side_top

def rounded (d : Dim) (δ : ℝ) (n : ℕ) := ⌊δ * (torusSites d (side n) : ℝ)⌋₊

lemma rounded_le (d : Dim) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    rounded d δ n ≤ torusSites d (side n) := by
  have hh := (Nat.floor_le (mul_nonneg hδ.1 (Nat.cast_nonneg (torusSites d (side n))))).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) hδ.2)
  exact_mod_cast hh

lemma density_rounded (d : Dim) {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (fun n => holeDensity d (side n) (rounded d δ n)) atTop (𝓝 δ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(volume_top d).eventually_gt_atTop (1/ε)] with n hn
  have hN : (0:ℝ) < torusSites d (side n) := lt_trans (by positivity) hn
  have hsmall := (div_lt_iff₀ hε).mp hn
  have lo : δ * (torusSites d (side n) : ℝ) < (rounded d δ n : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hi : (rounded d δ n : ℝ) ≤ δ * (torusSites d (side n) : ℝ) :=
    Nat.floor_le (mul_nonneg hδ hN.le)
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, holeDensity,
    lt_div_iff₀ hN, div_lt_iff₀ hN]
  constructor <;> nlinarith

lemma limit_rounded {d : Dim} {J δ : ℝ} (h : HasEnergyLimit d J)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => finiteEnergy d J (side n) (rounded d δ n)) atTop (𝓝 (energy d J δ)) :=
  h δ hδ side (rounded d δ) (fun n => ⟨side_size n, rounded_le d hδ n⟩)
    side_top (density_rounded d hδ.1)

end WeakExchange
