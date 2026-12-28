-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExteriorRadius
public import WeakExchange.SlowScale
import Mathlib

/-! # One choice of measurement lengths for both exterior estimates -/

@[expose] public section
noncomputable section
namespace WeakExchange.Exterior
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w A C₂ : ℝ}
  {u : Sites d L → Kind} {f : Wave d L}

open Filter Topology HubbardCoexistence.Phys.Plaquette

def root (R : ℝ) := R ^ (1 / 20 : ℝ)
def side (R : ℝ) := ⌈root R ^ 9⌉₊
def readings (R : ℝ) := ⌈root R ^ 4⌉₊

lemma root_grows : Tendsto root atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 20)

lemma root_pow {R : ℝ} (hR : 0 ≤ R) : root R ^ 20 = R := by
  unfold root
  rw [← Real.rpow_mul_natCast hR]
  norm_num

lemma ceil_bounds {t : ℝ} (ht : 1 ≤ t) (n : ℕ) :
    t^n ≤ (⌈t^n⌉₊:ℝ) ∧ (⌈t^n⌉₊:ℝ) ≤ 2*t^n := by
  have h := one_le_pow₀ (n := n) ht
  exact ⟨Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ t^n)]⟩

/-- R = t²⁰, l ≈ t⁹ and N ≈ t⁴. The lower bound on s follows from SlowScale. -/
structure LengthBounds (t R s q l N : ℝ) : Prop where
  side_inv : 1/l ≤ 1/t
  read_inv : 1/N ≤ 1/t
  side_ratio : l/R ≤ 2/t
  grid_ratio : l/q ≤ 2/t
  spectral : (l/s)^2 ≤ 4/t
  resolution : R^2*N^2/l^6 ≤ 4/t
  read_error : (R/s)^2 / N ≤ 1/t
  cut_error : (R/s)^2 * l^4 / q^2 ≤ 16/t

lemma power_drop {t : ℝ} (ht : 1 ≤ t) {i j : ℕ} (h : i ≤ j) :
    t^i ≤ t^j := pow_le_pow_right₀ ht h

theorem length_bounds {R s q : ℝ} (hR : 0 < R) (ht : 1 ≤ root R)
    (hs : root R ^ 19 ≤ s) (hq : R ≤ q) :
    LengthBounds (root R) R s q (side R) (readings R) := by
  let t := root R
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hq0 := hR.trans_le hq
  have hs0 : 0 < s := (pow_pos ht0 _).trans_le hs
  have hl : t^9 ≤ (side R:ℝ) ∧ (side R:ℝ) ≤ 2*t^9 := ceil_bounds ht 9
  have hn : t^4 ≤ (readings R:ℝ) ∧ (readings R:ℝ) ≤ 2*t^4 := ceil_bounds ht 4
  have hl0 := (pow_pos ht0 9).trans_le hl.1
  have hn0 := (pow_pos ht0 4).trans_le hn.1
  have hr : R = t^20 := (root_pow hR.le).symm
  have h1 : t ≤ t^4 := by simpa using power_drop ht (by decide : 1 ≤ 4)
  have h2 : t ≤ t^9 := by simpa using power_drop ht (by decide : 1 ≤ 9)
  have hside : (side R:ℝ)/R ≤ 2/t := by
    apply (div_le_div_of_nonneg_right hl.2 hR.le).trans
    rw [hr,div_le_div_iff₀ (by positivity) ht0]
    linarith only [show t^10 ≤ t^20 from power_drop ht (by decide)]
  refine ⟨one_div_le_one_div_of_le ht0 (h2.trans hl.1),one_div_le_one_div_of_le ht0
    (h1.trans hn.1),hside,(div_le_div_of_nonneg_left (by positivity) hR hq).trans hside,
    ?_,?_,?_,?_⟩
  · have h : ((side R:ℝ)/s)^2 ≤ (2*t^9/t^19)^2 := by gcongr; exact hl.2
    refine h.trans ?_
    change (2 * t^9 / t^19)^2 ≤ 4/t
    rw [div_pow,div_le_div_iff₀ (by positivity) ht0]
    linarith only [show t^19 ≤ t^38 from power_drop ht (by decide)]
  · calc
      _ ≤ R^2 * (2*t^4)^2 / (t^9)^6 := by gcongr; exact hn.2; exact hl.1
      _ ≤ 4 / t := by
        rw [hr,div_le_div_iff₀ (by positivity) ht0]
        linarith only [show t^49 ≤ t^54 from power_drop ht (by decide)]
  · calc
      _ ≤ (R/t^19)^2 / t^4 := by gcongr; exact hn.1
      _ ≤ 1/t := by
        rw [hr ]
        field_simp
        nlinarith only [show 1 ≤ t from ht]
  · calc
      _ ≤ (R/t^19)^2 * (2*t^9)^4 / R^2 := by gcongr; exact hl.2
      _ ≤ 16/t := by
        rw [hr]
        field_simp
        nlinarith only [show 1 ≤ t from ht]

lemma slow_window {n : ℕ} {s : ℝ → ℕ} (hs : Balanced.SlowScale n s) :
    ∀ᶠ R : ℝ in atTop, root R ^ 19 ≤ (s R:ℝ) ∧ (s R:ℝ) ≤ R := by
  filter_upwards [hs.2 (1/10) (by norm_num), eventually_ge_atTop (0:ℝ)] with R h hr
  unfold root
  rw [← Real.rpow_mul_natCast hr,show (1/20:ℝ)*(19:ℕ) = 1 - 1/10/2 by norm_num]
  exact h

end WeakExchange.Exterior
