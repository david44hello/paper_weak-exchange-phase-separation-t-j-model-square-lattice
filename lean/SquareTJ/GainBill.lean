-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainRowPrice
public import SquareTJ.MeshCover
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


/-- Numerical contributions in the two directional estimates. -/
structure Bill where
  free : ℝ
  jump : ℝ
  change : ℝ
  weak : ℝ
  mark : ℝ
  noise : ℝ
  error : ℝ

def Bill.cost (B : Bill) (C δ w β κ l s : ℝ) :=
  (1+δ)*(
    (1+C*δ) * (B.free + alpha0 * ((1+δ)*B.jump + (1+δ⁻¹)*κ^2/l^2 * B.change)) +
    C*δ * (w * B.weak + β * B.mark) +
    C/δ^2 * (1/(s*l) * B.noise)) +
  (1+1/δ) * (4/s^2) * B.error

def Bill.both (f : Fin 2 → Bill) : Bill :=
  ⟨∑ a, (f a).free, ∑ a, (f a).jump, ∑ a, (f a).change, ∑ a, (f a).weak,
    ∑ a, (f a).mark, ∑ a, (f a).noise, ∑ a, (f a).error⟩

lemma Bill.cost_both (f : Fin 2 → Bill) (C δ w β κ l s : ℝ) :
    (both f).cost C δ w β κ l s = ∑ a, (f a).cost C δ w β κ l s := by
  simp only [cost,both,Finset.sum_add_distrib,← Finset.mul_sum]

abbrev Bills (L : ℕ) := T2 L → Finset (T2 L) → Labels L → Bill

def amount (f : Bills L) (p : Bill → ℝ) : RowFn L := fun v Y ω => p (f v Y ω)

structure Paid (f : Bills L) (B : Bill) : Prop where
  free : Covers (amount f Bill.free) B.free
  jump : Covers (amount f Bill.jump) B.jump
  change : Covers (amount f Bill.change) B.change
  weak : Covers (amount f Bill.weak) B.weak
  mark : Covers (amount f Bill.mark) B.mark
  noise : Covers (amount f Bill.noise) B.noise
  error : Covers (amount f Bill.error) B.error

theorem Paid.cost {f : Bills L} {B : Bill} (h : Paid f B) {C δ w β : ℝ}
    (hC : 0 ≤ C) (hd : 0 < δ) (hw : 0 ≤ w) (hb : 0 ≤ β) (κ l s : ℝ)
    (hl : 0 ≤ l) (hs : 0 ≤ s) :
    Covers (fun v Y ω => (f v Y ω).cost C δ w β κ l s) (B.cost C δ w β κ l s) := by
  have hj := (h.jump.scale (show 0 ≤ 1+δ by positivity)).add
    (h.change.scale (show 0 ≤ (1+δ⁻¹)*κ^2/l^2 by positivity))
  have he := (h.free.add (hj.scale (show 0 ≤ alpha0 by unfold alpha0; norm_num))).scale
    (show 0 ≤ 1+C*δ by positivity)
  have ht := ((h.weak.scale hw).add (h.mark.scale hb)).scale (show 0 ≤ C*δ by positivity)
  have hn := (h.noise.scale (show 0 ≤ 1/(s*l) by positivity)).scale (show 0 ≤ C/δ^2 by positivity)
  exact (((he.add ht).add hn).scale (show 0 ≤ 1+δ by positivity)).add
    (h.error.scale (show 0 ≤ (1+1/δ)*(4/s^2) by positivity))

variable [Mesh] (b l K : ℕ) (θ κ : ℝ) (F : Fam L)
  (v : T2 L) (Y : Finset (T2 L)) (ω : Labels L)

def billAt (a : Fin 2) : Bill :=
  let gl := gl31 b l K θ κ v Y (F Y) ω a
  let gr := gr31 b l K θ κ v Y (F Y) ω a
  let n := n31 b l κ v Y (F Y) ω
  let r := 8*b+4
  ⟨endEnergy l v a gl gr, endJump l v Y ω κ r a gl gr n, endChange l v gl gr,
    endWeak l v Y ω κ r a gl gr, lineMark l v Y ω κ r a gl gr,
    endNoise l v a n, lineError l v a gl gr (amplAt l v Y (F Y) ω)⟩

def bothAt : Bill := Bill.both (billAt b l K θ κ F v Y ω)

end SquareTJ.Large31
