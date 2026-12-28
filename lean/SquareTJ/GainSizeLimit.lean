-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainSmall
public import SquareTJ.GainNoiseCover
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (alpha0)

variable {L : ℕ} [NeZero L]


open Filter Topology

lemma three_cells [Mesh] {l L : ℕ} (hl : 1 ≤ l) (hL : 5*l ≤ L) : 3 ≤ num l L := by
  have ht := Mesh.two l L hl (by omega)
  by_contra! h
  have h2 : num l L = 2 := by omega
  have hs := Mesh.step l L 0 0 (by omega)
  norm_num at hs
  have he := Mesh.last l L 0 1 (by omega)
  have hz := Mesh.zero l L 0
  have h0 := (Mesh.bound l L 0 0 hl (by omega)).2
  have h1 := (Mesh.bound l L 0 1 hl (by omega)).2
  omega

/-- The uncertainty of order 1/l² at the walls also has a factor 1/(s*l).
This suffices uniformly down to the smallest allowed cells. -/
lemma noise_scales {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (N : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ l s : ℝ, R^((1:ℝ)/3+c) ≤ l → R^(1-c/2) ≤ s →
      N * R^2 ≤ d^3*s*l^3 := by
  have ht := tendsto_rpow_atTop (show (0:ℝ) < 5*c/2 by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (eventually_ge_atTop (N/d^3))]
    with R hR h
  intro l s hl hs
  have hr : 0 < R := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hh : N ≤ d^3 * R^(5*c/2) := by
    rw [mul_comm,← div_le_iff₀ (by positivity)]
    exact h
  calc _ ≤ d^3 * R^(5*c/2) * R^2 := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
    _ = d^3 * R^(1-c/2) * (R^((1:ℝ)/3+c))^3 := by
      rw [mul_assoc,mul_assoc,← Real.rpow_mul_natCast hr.le,
        ← Real.rpow_natCast R 2,← Real.rpow_add hr,← Real.rpow_add hr]
      push_cast
      ring_nf
    _ ≤ _ := by gcongr

lemma noise_small {l s R d N q : ℝ} (hr : 0 < R) (hl : 0 < l) (hd : 0 < d) (hs : 0 ≤ s)
    (h : N * R^2 ≤ d^3*s*l^3) (χ : Sites .d2 L → ℝ) (φ : Wave .d2 L) :
    N/l^2 * holeG (cutSector χ φ) ≤ d^3*s*l * totalCost R q χ φ := by
  have hh := holeG_nonneg (cutSector χ φ)
  have hm : holeG (cutSector χ φ) / R^2 ≤ totalCost R q χ φ :=
    le_trans (le_add_of_nonneg_left (kinG_nonneg _))
      (le_add_of_nonneg_right (div_nonneg (Crude.occupation_nonneg ..) (sq_nonneg _)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h hh]

lemma wall_small_unscaled {s l V W d T : ℝ} (hs : 0 < s) (hl : 0 < l)
    (h : 1/s * (24/l * W) ≤ V * (24*d*T)) : W ≤ V * (d*s*l*T) := by
  field_simp at h
  linarith only [h]

lemma k_small {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∀ᶠ R : ℝ in atTop, ∀ l : ℝ, R^((1:ℝ)/3+c) ≤ l → wallK l ≤ d^2 := by
  have ht : Tendsto wallK atTop (𝓝 0) := by
    have h := (Real.tendsto_log_atTop.inv_tendsto_atTop).pow 3
    rw [zero_pow (by decide : 3 ≠ 0)] at h
    exact h
  obtain ⟨l₀,h0⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (show 0 < d^2 by positivity)))
  filter_upwards [(tendsto_rpow_atTop (show (0:ℝ) < 1/3+c by positivity)).eventually
    (eventually_ge_atTop l₀)] with R hR
  exact fun l hl => le_of_lt (h0 l (le_trans hR hl))

end SquareTJ.Large31
