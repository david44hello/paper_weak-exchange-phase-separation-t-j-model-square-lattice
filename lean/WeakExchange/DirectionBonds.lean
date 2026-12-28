-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.DirectionDifference
public import WeakExchange.WhitneyDirection
import Mathlib

/-! # Label integrals with separate direction and amplitude kernels -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardFerro HubbardSurface HubbardDoping.Spin HubbardDoping.Body
open HubbardTexture MeasureTheory Whitney

variable {d : Dim} {L : ℕ} [NeZero L] {E : Finset (Sites d L)}
    {S Q : Sites d L → Sites d L → ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

def angleDensity (E : Finset (Sites d L)) (S Q : Sites d L → Sites d L → ℝ)
    (cell : Sites d L → ι) (X : Finset (Sites d L))
    (Ψ : Sites d L → Cfg (Sites d L) → ℂ) (ω : ι → Label (Sites d L))
    (e : Sites d L × Sites d L) : ℝ :=
  ‖avgOp E Q (labelField cell ω) e.1 - avgOp E Q (labelField cell ω) e.2‖ ^ 2 *
    avgOp E S (fun u => ‖ampl cell (insert u X) ω (Ψ u)‖ ^ 2) e.1

theorem integrated_direction_bonds (B : Finset (Sites d L × Sites d L))
    (hS : ∀ x u, 0 ≤ S x u)
    (hQ : ∀ e ∈ B, ∑ z ∈ E, Q e.1 z = ∑ z ∈ E, Q e.2 z)
    (Z W : Sites d L × Sites d L → Finset (Sites d L))
    (C : Sites d L × Sites d L → ℝ) (hC : ∀ e ∈ B, 0 ≤ C e)
    (hdir : ∀ e ∈ B, ∀ v : Sites d L → BlochDir,
      ‖avgOp E Q v e.1 - avgOp E Q v e.2‖ ^ 2 ≤
        C e * ∑ z ∈ Z e, ∑ w ∈ W e, ‖v z - v w‖ ^ 2)
    (cell : Sites d L → ι) (X : Finset (Sites d L))
    (Ψ : Sites d L → Cfg (Sites d L) → ℂ) (hΨ : ∀ u ∈ E, Dummy (insert u X) (Ψ u))
    {m : ℕ} (hm : 1 ≤ m) :
    (∫ ω, ∑ e ∈ B, angleDensity E S Q cell X Ψ ω e ∂allMeasure (Sites d L) ι) ≤
      ∑ e ∈ B, ∑ u ∈ E, S e.1 u *
        (C e * ∑ z ∈ Z e, ∑ w ∈ W e, anglePrice m cell (insert u X) (Ψ u) z w) := by
  let g := fun (e : Sites d L × Sites d L) (u : Sites d L) (ω : ι → Label (Sites d L)) =>
    ‖avgOp E Q (labelField cell ω) e.1 - avgOp E Q (labelField cell ω) e.2‖ ^ 2 *
      ‖ampl cell (insert u X) ω (Ψ u)‖ ^ 2
  have heq (ω : ι → Label (Sites d L)) (e : Sites d L × Sites d L) :
      angleDensity E S Q cell X Ψ ω e = ∑ u ∈ E, S e.1 u * g e u ω := by
    unfold angleDensity avgOp
    simp only [smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => mul_left_comm _ _ _
  have hi : ∀ e ∈ B, ∀ u ∈ E, Integrable (fun ω => S e.1 u * g e u ω)
      (allMeasure (Sites d L) ι) := by
    intro e he u hu
    exact (direction_cost (hQ e he) (hC e he) (hdir e he) cell (insert u X)
      (Ψ u) (hΨ u hu) hm).1.const_mul _
  simp_rw [heq]
  rw [integral_finsetSum B (fun e he => integrable_finsetSum E (hi e he))]
  refine Finset.sum_le_sum fun e he => ?_
  rw [integral_finsetSum E (hi e he)]
  refine Finset.sum_le_sum fun u hu => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (direction_cost (hQ e he) (hC e he) (hdir e he)
    cell (insert u X) (Ψ u) (hΨ u hu) hm).2 (hS e.1 u)

/-- Whitney directions with the strict radii on both ends of each bond.
At unit radii only the endpoints themselves occur. -/
theorem integrated_whitney_bonds {ς : ℝ} {kc : ℕ} (hς₀ : 0 < ς) (hς₂ : ς ≤ 1/2)
    (hL : 2 ^ kc ∣ L) (hI : Eᶜ.Nonempty)
    (B : Finset (Sites d L × Sites d L)) (hB : B ⊆ bonds d L E)
    (cell : Sites d L → ι) (X : Finset (Sites d L))
    (Ψ : Sites d L → Cfg (Sites d L) → ℂ) (hΨ : ∀ u ∈ E, Dummy (insert u X) (Ψ u))
    {m : ℕ} (hm : 1 ≤ m) :
    let b := whitneyScale ς kc Eᶜ
    let K := whitneyKernel d L ς kc E
    let Z := fun x => E.filter fun z => (torusMaxDist x z : ℝ) < b x
    (∫ ω, ∑ e ∈ B, angleDensity E K K cell X Ψ ω e ∂allMeasure (Sites d L) ι) ≤
      ∑ e ∈ B, ∑ u ∈ Z e.1, K e.1 u * ((16 * 32 ^ d.toNat / b e.1 ^ (2 + 2*d.toNat)) *
        ∑ z ∈ Z e.1, ∑ w ∈ Z e.2, anglePrice m cell (insert u X) (Ψ u) z w) := by
  intro b K Z
  have hW := whitney_texture_input hς₀ hς₂ hL hI
  have hb : ∀ e ∈ B, e.1 ∈ E ∧ e.2 ∈ E := fun e he =>
    Finset.mem_product.mp (Finset.mem_filter.mp (hB he)).1
  have heq : ∀ e ∈ B, ∑ z ∈ E, K e.1 z = ∑ z ∈ E, K e.2 z := by
    intro e he
    rw [show K = whitneyKernel d L ς kc E from rfl,
      sum_whitneyKernel_eq_one hL (hb e he).1, sum_whitneyKernel_eq_one hL (hb e he).2]
  refine (integrated_direction_bonds B hW.nonneg heq (fun e => Z e.1) (fun e => Z e.2)
    (fun e => 16 * 32 ^ d.toNat / b e.1 ^ (2 + 2*d.toNat)) (fun e _ => ?_)
    (fun e he => hW.bond_diff_sq (hb e he).1 (hb e he).2 (Finset.mem_filter.mp (hB he)).2)
    cell X Ψ hΨ hm).trans_eq ?_
  · have : 0 < b e.1 := whitneyScale_pos _ _ _ _
    positivity
  · refine Finset.sum_congr rfl fun e _ => Eq.symm
      (Finset.sum_subset (Finset.filter_subset _ _) ?_)
    intro u hu h
    have hge : b e.1 ≤ (torusMaxDist e.1 u : ℝ) :=
      le_of_not_gt fun hlt => h (Finset.mem_filter.mpr ⟨hu,hlt⟩)
    exact mul_eq_zero_of_left (hW.kernel_range e.1 u hge) _

end WeakExchange
