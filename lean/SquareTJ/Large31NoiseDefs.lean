-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from HubbardPlane to rectangular partitions with arbitrary interval lengths.
module

public import SquareTJ.Large31Defs
public import HubbardPlane.Noise.Defs
import Mathlib

/-! # The uncertainty of the direction of a cell, on a rectangular mesh (`SquareTJ.Large31NoiseDefs`) -/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open MeasureTheory
open scoped ComplexConjugate Matrix

variable [Mesh] {L : ℕ} [NeZero L]

/-- `N_D(x)` for the cell `D` with the name `I`: the amplitude with `(2j)⁻¹ S^- b` in place of `b` in this cell. -/
def nAmp (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (I x : T2 L) : ℂ :=
  ∑ σ : Cfg (T2 L), conj (lowVec (cellSites (cellIdx l v) (insert x Y) I) (ω I) σ *
    ∏ k ∈ Finset.univ.erase I, cellVec (cellSites (cellIdx l v) (insert x Y) k) (ω k) σ) * g x σ

/-- `J_{DD'}(x)` for the cells with the names `I` and `I'`. -/
def jumpAmp (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (I I' x : T2 L) : ℂ :=
  det2 (dirVec (ω I).1) (dirVec (ω I').1) * amplAt l v Y g ω x +
  det2 (perp (dirVec (ω I).1)) (dirVec (ω I').1) * nAmp l v Y g ω I x +
  det2 (dirVec (ω I).1) (perp (dirVec (ω I').1)) * nAmp l v Y g ω I' x

open Classical in
/-- The energy of the jumps for one label. -/
def jumpE (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (a : Fin 2)
    (x : T2 L) : ℝ :=
  if WeakWall κ l v Y ω (wallL l v a x) (nxtCell l (wallL l v a x) a) then
    ‖jumpAmp l v Y g ω (wallL l v a x) (nxtCell l (wallL l v a x) a) x‖ ^ 2 / (gapLen l (wallL l v a x) a : ℝ) ^ 2 else 0

open Classical in
/-- The energy on a weak bond, for the amplitudes. -/
def weakE (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (a : Fin 2)
    (x : T2 L) : ℝ :=
  if WeakB κ l v Y ω a x then ‖amplAt l v Y g ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0

end SquareTJ.Large31
