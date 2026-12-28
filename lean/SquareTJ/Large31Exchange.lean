-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31Hops
public import SquareTJ.Large31OneHole
import all SquareTJ.Large31Hops
import Mathlib

/-!
# A flipped spin at two places (`SquareTJ.Large31Exchange`)

If the flipped spin is moved from `y` to `y'` in one cell, with the hole at a fixed place `x`, the amplitude changes by the amplitude of
`g x - T g x`, where `T` exchanges the spins at `y` and `y'`. So the integral over the labels of the squared difference is at most four
times the singlet energy of the two sites. This is the counterpart of `label_long_hop` for the flipped spin. With the sums over closed
walks (`loopG`) it bounds the jumps of the amplitudes `m^a_B(y)` over the gaps of a line.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open MeasureTheory

variable [Mesh] {L : ℕ} [NeZero L]

/-- For a label without flipped sites at `y` and `y'` the difference is the amplitude of `g x - T g x`. -/
lemma exchange_ampl (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (x y y' : T2 L)
    (hc : cellIdx l v y = cellIdx l v y') (hy : y ∉ insert x Y) (hy' : y' ∉ insert x Y) (ω : T2 L → Label (T2 L))
    (h1 : ¬Flipped l v ω y) (h2 : ¬Flipped l v ω y') :
    ampl (cellIdx l v) (insert x Y) (addFlip l v ω y) (fun σ => g x σ - g x (swapCfg y y' σ)) =
      amplAt l v Y g (addFlip l v ω y) x - amplAt l v Y g (addFlip l v ω y') x := by
  rw [hh_ampl_sub]
  have e1 := hh_ampl_swap (cellIdx l v) y y' (hh_cell_swap hc) (insert x Y) (addFlip l v ω y) (g x)
  have h2' : y' ∉ (ω (cellIdx l v y)).2 := by unfold Flipped at h2; rwa [← hc] at h2
  rw [hh_map_fix hy hy'] at e1
  have e2 := hh_ren (cellIdx l v) (insert x Y) hc (addFlip l v ω y) (addFlip l v ω y')
    (fun i hi => by rw [hh_add_other l v ω y hi, hh_add_other l v ω y' (by rwa [← hc])])
    (by rw [hh_add_same]; rw [hc, hh_add_same])
    (by
      have a1 : addFlip l v ω y' (cellIdx l v y) = ((ω (cellIdx l v y)).1, insert y' (ω (cellIdx l v y)).2) := by
        rw [hc]; exact hh_add_same l v ω y'
      rw [a1, hh_add_same]
      exact (hh_map_insert (show y ∉ (ω (cellIdx l v y)).2 from h1) h2').symm) (g x)
  rw [e2] at e1
  exact congrArg (amplAt l v Y g (addFlip l v ω y) x - ·) e1

open Classical in
/-- **The exchange inequality for one label**, integrated over all labels. -/
theorem label_exchange (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (hg : IsHoleFamily Y g)
    (x y y' : T2 L) (hc : cellIdx l v y = cellIdx l v y') (hy : y ∉ insert x Y) (hy' : y' ∉ insert x Y) :
    Integrable (fun ω => if ¬Flipped l v ω y ∧ ¬Flipped l v ω y' then
      ‖amplAt l v Y g (addFlip l v ω y) x - amplAt l v Y g (addFlip l v ω y') x‖ ^ 2 else 0) (allMeasure _ _) ∧
    ∫ ω, (if ¬Flipped l v ω y ∧ ¬Flipped l v ω y' then
      ‖amplAt l v Y g (addFlip l v ω y) x - amplAt l v Y g (addFlip l v ω y') x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
      sqn (fun σ => g x σ - g x (swapCfg y y' σ)) := by
  set Φ : Cfg (T2 L) → ℂ := fun σ => g x σ - g x (swapCfg y y' σ) with hΦ
  have hD : Dummy (insert x Y) Φ := by
    intro σ hσ
    have h1 : g x σ = 0 := hg.2 x σ hσ
    have h2 : g x (swapCfg y y' σ) = 0 := by
      apply hg.2 x
      obtain ⟨z, hz, hz0⟩ := hσ
      refine ⟨z, hz, ?_⟩
      have e : swapCfg y y' σ z = σ z := by
        show σ (Equiv.swap y y' z) = σ z
        rw [Equiv.swap_apply_of_ne_of_ne (fun h : z = y => hy (by rw [← h]; exact hz)) (fun h : z = y' => hy' (by rw [← h]; exact hz))]
      rwa [e]
    simp only [hΦ, h1, h2, sub_zero]
  obtain ⟨i1, e1⟩ := integral_ampl (cellIdx l v) (insert x Y) Φ hD
  have i2 : Integrable (fun ω : T2 L → Label (T2 L) => if Flipped l v ω y then ‖ampl (cellIdx l v) (insert x Y) ω Φ‖ ^ 2 else 0)
      (allMeasure (T2 L) (T2 L)) := hh_ite (hh_measB fun B => y ∈ B (cellIdx l v y)) i1
  obtain ⟨i3, e3⟩ := hh_shift l v y (fun ω => ‖ampl (cellIdx l v) (insert x Y) ω Φ‖ ^ 2) i2
  have i4 : Integrable (fun ω : T2 L → Label (T2 L) => if ¬Flipped l v ω y' then (if ¬Flipped l v ω y then
      ‖ampl (cellIdx l v) (insert x Y) (addFlip l v ω y) Φ‖ ^ 2 else 0) else 0) (allMeasure (T2 L) (T2 L)) :=
    hh_ite (hh_measB fun B => ¬y' ∈ B (cellIdx l v y')) i3
  have e4 : (fun ω : T2 L → Label (T2 L) => if ¬Flipped l v ω y ∧ ¬Flipped l v ω y' then
      ‖amplAt l v Y g (addFlip l v ω y) x - amplAt l v Y g (addFlip l v ω y') x‖ ^ 2 else 0) =
      fun ω => if ¬Flipped l v ω y' then (if ¬Flipped l v ω y then
        ‖ampl (cellIdx l v) (insert x Y) (addFlip l v ω y) Φ‖ ^ 2 else 0) else 0 := by
    funext ω
    by_cases c1 : ¬Flipped l v ω y
    · by_cases c2 : ¬Flipped l v ω y'
      · rw [ite_eq_left ⟨c1, c2⟩, ite_eq_left c2, ite_eq_left c1, hΦ, exchange_ampl l v Y g x y y' hc hy hy' ω c1 c2]
      · rw [ite_eq_right fun h => c2 h.2, ite_eq_right c2]
    · rw [ite_eq_right fun h => c1 h.1, ite_eq_right c1, ite_self]
  rw [e4]
  refine ⟨i4, ?_⟩
  calc _ ≤ ∫ ω, (if ¬Flipped l v ω y then ‖ampl (cellIdx l v) (insert x Y) (addFlip l v ω y) Φ‖ ^ 2 else 0)
        ∂allMeasure (T2 L) (T2 L) := by
        refine integral_mono i4 i3 fun ω => ?_
        beta_reduce
        split_ifs <;> first | exact le_rfl | positivity
    _ = ∫ ω, (if Flipped l v ω y then ‖ampl (cellIdx l v) (insert x Y) ω Φ‖ ^ 2 else 0) ∂allMeasure (T2 L) (T2 L) := e3
    _ ≤ ∫ ω, ‖ampl (cellIdx l v) (insert x Y) ω Φ‖ ^ 2 ∂allMeasure (T2 L) (T2 L) := by
        refine integral_mono i2 i1 fun ω => ?_
        beta_reduce
        split_ifs
        · exact le_rfl
        · positivity
    _ = sqn Φ := e1

end SquareTJ.Large31
