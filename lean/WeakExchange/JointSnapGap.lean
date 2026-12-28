-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointSeaSplit
import Mathlib

/-! # Separation at the actual pair of snapped surfaces -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory Whitney Reading
local instance instDecidableEqSitesJGap {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

theorem snapped_separated {m l T : ℕ} (hp : Geometry.ValidCellParams L m l)
    (O : Region d L) (v : Sites d L)
    (ω ω' : Geometry.PartSample d.toNat L m l)
    (hI : (Geometry.snappedSurface m l O v ω).Nonempty)
    (hJ : (Geometry.secondSurface m l T O v ω').Nonempty)
    (hR : 0 < R) (hg : 8*w*R + 4*R + 4*l ≤ T + (3:ℝ)) :
    Separated R w (Geometry.snappedSurface m l O v ω) (Geometry.secondSurface m l T O v ω') := by
  intro x
  rw [← depth_eq hI,← depth_eq hJ]
  have hw := snapped_wide (w := 2*w+1) hp O v ω ω' hI hJ hR (by linarith)
  linarith [hw x]

end WeakExchange.JointState
