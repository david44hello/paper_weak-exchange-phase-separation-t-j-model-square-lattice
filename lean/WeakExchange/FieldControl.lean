-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointStep

/-! # Direction control on a single active bond -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice

def FieldControl {d : Dim} {L : ℕ} [NeZero L] (R w : ℝ) (W N : Region d L)
    (n : Sites d L → Fin 3 → ℝ) (x : Sites d L) (a : Fin d.toNat) : Prop :=
  let y := x + Pi.single a 1
  (w < rescaledDist R W x ∨ w < rescaledDist R W y) →
  (gWeight R N x ≠ 0 ∨ gWeight R N y ≠ 0) →
  R * vecNorm (n x - n y) ≤ 3 / w^3

end WeakExchange.JointState
