-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainFluxConstants
public import SquareTJ.GainApproxCover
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


/-- Contributions entering the directional inequality, before the final weights. -/
structure FluxTerms (V : Type) where
  ampL : V
  ampR : V
  pairL : V
  pairR : V
  broad : V
  gaps : V
  full : V
  mean : V
  self : V
  weight : V
  dip : V
  flipL : V
  flipR : V
  meanL : V
  meanR : V
  sing : V
  shift : V
  free : V
  prev : V
  noiseP : V
  noiseL : V
  bond : V
  step : V

def FluxTerms.price (B : FluxTerms ℝ) (b l K d k t θ ε : ℝ) : ℝ :=
  let η := d/32
  2*(1+d⁻¹)*k^2 * (
    12/l * (B.ampL + B.ampR) + 60/l^3 * (B.pairL + B.pairR) + 18/l * B.broad) +
  (1+6*d) * (
    16*(t*l+72)/(η*l) * B.gaps +
    16/η * (144*(t+72/l)*K/l^2 * B.full + 64/l^4 * B.mean + 64/l^6 * B.self +
      64*ε/l^4 * B.weight + 2/l^2 * B.dip) +
    2*θ/(η*l) * (B.flipL + B.flipR + B.meanL + B.meanR) +
    1/(η*l) * (
      4 * (B.flipR + B.flipL) +
      20 * (B.sing + 2 * B.dip + 2 * B.shift + 2*b * B.free) +
      24*k^2 * (8 * B.ampR + 16/l^2 * B.pairR + 2/l^2 * B.prev) +
      24/l^2 * B.noiseP +
      36 * (2/l^2 * B.noiseL + B.bond + B.step)))

def FluxTerms.atRow (U : FluxTerms (RowFn L)) (v : T2 L) (Y : Finset (T2 L))
    (ω : Labels L) : FluxTerms ℝ where
  ampL := U.ampL v Y ω
  ampR := U.ampR v Y ω
  pairL := U.pairL v Y ω
  pairR := U.pairR v Y ω
  broad := U.broad v Y ω
  gaps := U.gaps v Y ω
  full := U.full v Y ω
  mean := U.mean v Y ω
  self := U.self v Y ω
  weight := U.weight v Y ω
  dip := U.dip v Y ω
  flipL := U.flipL v Y ω
  flipR := U.flipR v Y ω
  meanL := U.meanL v Y ω
  meanR := U.meanR v Y ω
  sing := U.sing v Y ω
  shift := U.shift v Y ω
  free := U.free v Y ω
  prev := U.prev v Y ω
  noiseP := U.noiseP v Y ω
  noiseL := U.noiseL v Y ω
  bond := U.bond v Y ω
  step := U.step v Y ω

def FluxConstants.caps (C : FluxConstants) (b l K k t X n : ℝ) : FluxTerms ℝ where
  ampL := C.ampl*((t*l)^2/l)*X
  ampR := C.ampl*((t*l)^2/l)*X
  pairL := C.pair*l^3*X
  pairR := C.pair*l^3*X
  broad := C.broad*((k^2*l + 1/l)*X + n/l^5)
  gaps := C.gap*K^2*X
  full := C.full*l^2*X
  mean := C.mean*k*l^4*X
  self := n
  weight := C.weight*l^4*X
  dip := C.dip*X
  flipL := C.flip*((t*l+72)^2/l)*X
  flipR := C.flip*((t*l+72)^2/l)*X
  meanL := C.point*l*X
  meanR := C.point*l*X
  sing := C.sing*((k^2*l+1/l)*X+n/l^5)
  shift := C.shift*((k^2*l+1/l)*X+n/l^5)
  free := b*(1/l*X)
  prev := C.pair*l^3*X
  noiseP := C.noise*l*X
  noiseL := C.noise*l*X
  bond := C.bond*(1/l*X+n/l^5)
  step := C.step/l^3*X

structure FluxCovered (U : FluxTerms (RowFn L)) (B : FluxTerms ℝ) : Prop where
  ampL : Covers U.ampL B.ampL
  ampR : Covers U.ampR B.ampR
  pairL : Covers U.pairL B.pairL
  pairR : Covers U.pairR B.pairR
  broad : Covers U.broad B.broad
  gaps : Covers U.gaps B.gaps
  full : Covers U.full B.full
  mean : Covers U.mean B.mean
  self : Covers U.self B.self
  weight : Covers U.weight B.weight
  dip : Covers U.dip B.dip
  flipL : Covers U.flipL B.flipL
  flipR : Covers U.flipR B.flipR
  meanL : Covers U.meanL B.meanL
  meanR : Covers U.meanR B.meanR
  sing : Covers U.sing B.sing
  shift : Covers U.shift B.shift
  free : Covers U.free B.free
  prev : Covers U.prev B.prev
  noiseP : Covers U.noiseP B.noiseP
  noiseL : Covers U.noiseL B.noiseL
  bond : Covers U.bond B.bond
  step : Covers U.step B.step

theorem FluxCovered.price {U : FluxTerms (RowFn L)} {B : FluxTerms ℝ} (h : FluxCovered U B)
    {b l K d k t θ ε : ℝ} (hb : 0 ≤ b) (hl : 0 ≤ l) (hK : 0 ≤ K) (hd : 0 < d)
    (ht : 0 ≤ t) (hθ : 0 ≤ θ) (he : 0 ≤ ε) :
    Covers (fun v Y ω => (U.atRow v Y ω).price b l K d k t θ ε)
      (B.price b l K d k t θ ε) := by
  let η := d/32
  have hη : 0 < η := by unfold η; positivity
  have p1 := (h.ampL.add h.ampR).scale (show 0 ≤ 12/l by positivity)
  have p2 := (h.pairL.add h.pairR).scale (show 0 ≤ 60/l^3 by positivity)
  have out := ((p1.add p2).add (h.broad.scale (show 0 ≤ 18/l by positivity))).scale
    (show 0 ≤ 2*(1+d⁻¹)*k^2 by positivity)
  have gap := h.gaps.scale (show 0 ≤ 16*(t*l+72)/(η*l) by positivity)
  have m1 := h.full.scale (show 0 ≤ 144*(t+72/l)*K/l^2 by positivity)
  have m2 := m1.add (h.mean.scale (show 0 ≤ 64/l^4 by positivity))
  have m3 := m2.add (h.self.scale (show 0 ≤ 64/l^6 by positivity))
  have m4 := m3.add (h.weight.scale (show 0 ≤ 64*ε/l^4 by positivity))
  have mean := (m4.add (h.dip.scale (show 0 ≤ 2/l^2 by positivity))).scale
    (show 0 ≤ 16/η by positivity)
  have edge := (((h.flipL.add h.flipR).add h.meanL).add h.meanR).scale
    (show 0 ≤ 2*θ/(η*l) by positivity)
  have d1 := (h.flipR.add h.flipL).scale (show (0:ℝ) ≤ 4 by norm_num)
  have d2 := (h.sing.add (h.dip.scale (show (0:ℝ) ≤ 2 by norm_num))).add
    (h.shift.scale (show (0:ℝ) ≤ 2 by norm_num))
  have d3 := (d2.add (h.free.scale (show 0 ≤ 2*b by positivity))).scale
    (show (0:ℝ) ≤ 20 by norm_num)
  have d4 := (h.ampR.scale (show (0:ℝ) ≤ 8 by norm_num)).add
    (h.pairR.scale (show 0 ≤ 16/l^2 by positivity))
  have d5 := (d4.add (h.prev.scale (show 0 ≤ 2/l^2 by positivity))).scale
    (show 0 ≤ 24*k^2 by positivity)
  have d6 := ((d1.add d3).add d5).add (h.noiseP.scale (show 0 ≤ 24/l^2 by positivity))
  have d7 := (((h.noiseL.scale (show 0 ≤ 2/l^2 by positivity)).add h.bond).add h.step).scale
    (show (0:ℝ) ≤ 36 by norm_num)
  have wall := (d6.add d7).scale (show 0 ≤ 1/(η*l) by positivity)
  exact out.add ((((gap.add mean).add edge).add wall).scale (show 0 ≤ 1+6*d by positivity))

end SquareTJ.Large31
