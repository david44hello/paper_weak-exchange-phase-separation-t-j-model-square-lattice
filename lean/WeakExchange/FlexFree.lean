-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted to translated rectangular partitions of variable side lengths.
module

public import WeakExchange.FlexBonds
import all HubbardDoping.Body.Bonds
import all WeakExchange.FlexBonds
import Mathlib

/-! # Bonds within a rectangular cell -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open HubbardDoping.Spin HubbardDoping.Body MeasureTheory Classical
open scoped BigOperators ComplexConjugate Matrix

variable [Mesh]

variable {d L : ℕ} [NeZero L]

theorem free_bond (l : ℕ) (hl : 1 ≤ l) (hL : 4 ≤ L) (v : Tor d L) (Y : Finset (Tor d L))
    (g : Tor d L → Cfg (Tor d L) → ℂ) (hg : IsHoleFamily Y g) (a : Fin d) (x : Tor d L) :
    Integrable (fun ω => if freeBond l v ω a x then
      ‖amplAt l v Y g ω (x + Pi.single a 1) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0) (allMeasure _ _) ∧
    ∫ ω, (if freeBond l v ω a x then
      ‖amplAt l v Y g ω (x + Pi.single a 1) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
      if cellIdx l v x = cellIdx l v (x + Pi.single a 1) then sqn (hopVec g a x) else 0 := by
  by_cases hc : cellIdx l v x = cellIdx l v (x + Pi.single a 1)
  · simp only [bondPhase, ite_eq_left hc, one_mul]
    have hm := measurable_freeBond l v a x
    by_cases hx : x ∈ Y
    · have hz : g x = 0 := hg.1 x hx
      have hampx (ω : Tor d L → Label (Tor d L)) :
          amplAt l v Y g ω x = 0 := by
        simp [amplAt, ampl, hz]
      have hhop : hopVec g a x = g (x + Pi.single a 1) := by
        funext σ
        simp [hopVec, hz]
      simp only [hampx, sub_zero, hhop]
      exact restricted_ampl_integral (cellIdx l v)
        (insert (x + Pi.single a 1) Y) (g (x + Pi.single a 1))
        (hg.2 (x + Pi.single a 1)) (fun ω => freeBond l v ω a x) hm
    · by_cases hy : x + Pi.single a 1 ∈ Y
      · have hz : g (x + Pi.single a 1) = 0 := hg.1 _ hy
        have hampy (ω : Tor d L → Label (Tor d L)) :
            amplAt l v Y g ω (x + Pi.single a 1) = 0 := by
          simp [amplAt, ampl, hz]
        have hsq : sqn (hopVec g a x) = sqn (g x) := by
          simpa only [sqn, hopVec, hz, Pi.zero_apply, zero_sub, norm_neg] using
            (sqn_swap (g x) x (x + Pi.single a 1))
        simp only [hampy, zero_sub, norm_neg, hsq]
        exact restricted_ampl_integral (cellIdx l v) (insert x Y)
          (g x) (hg.2 x) (fun ω => freeBond l v ω a x) hm
      · have hswap :
            Dummy (insert (x + Pi.single a 1) Y)
              (fun σ => g x (swapCfg x (x + Pi.single a 1) σ)) :=
          dummy_swap_insert Y x (x + Pi.single a 1) hx (g x) (hg.2 x)
        have hdummy : Dummy (insert (x + Pi.single a 1) Y) (hopVec g a x) := by
          intro σ hσ
          have hs : g x (swapCfg x (x + Pi.single a 1) σ) = 0 := hswap σ hσ
          unfold hopVec
          rw [hg.2 (x + Pi.single a 1) σ hσ, hs, sub_self]
        have hamp (ω : Tor d L → Label (Tor d L)) (hω : freeBond l v ω a x) :
            ampl (cellIdx l v) (insert (x + Pi.single a 1) Y) ω (hopVec g a x) =
              amplAt l v Y g ω (x + Pi.single a 1) - amplAt l v Y g ω x := by
          change ampl (cellIdx l v) (insert (x + Pi.single a 1) Y) ω
            (fun σ => g (x + Pi.single a 1) σ -
              g x (swapCfg x (x + Pi.single a 1) σ)) = _
          rw [ampl_sub_aux]
          rw [ampl_swap_same_cell (cellIdx l v) Y x (x + Pi.single a 1)
            hc hx hy ω hω.2.1 hω.2.2 (g x)]
          rfl
        have heq :
            (fun ω => if freeBond l v ω a x then
              ‖amplAt l v Y g ω (x + Pi.single a 1) - amplAt l v Y g ω x‖ ^ 2
              else 0) =
            (fun ω => if freeBond l v ω a x then
              ‖ampl (cellIdx l v) (insert (x + Pi.single a 1) Y) ω
                (hopVec g a x)‖ ^ 2 else 0) := by
          funext ω
          by_cases hω : freeBond l v ω a x
          · simp only [ite_eq_left hω]
            rw [hamp ω hω]
          · simp only [ite_eq_right hω]
        rw [heq]
        exact restricted_ampl_integral (cellIdx l v)
          (insert (x + Pi.single a 1) Y) (hopVec g a x) hdummy
          (fun ω => freeBond l v ω a x) hm
  · simp [freeBond, hc]

/-! ### Sites near `x` -/

end WeakExchange.Flex
