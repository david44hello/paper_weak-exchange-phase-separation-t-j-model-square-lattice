-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainCapPrice
public import SquareTJ.GainPointwise
public import SquareTJ.GainLast
public import SquareTJ.GainFluxRate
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
open FluxConstants (fraction loss)

/-- The integrated errors of the directional estimate become negligible for
each fixed width and each positive gap between the length scales. -/
theorem jump_of_directional {c : ℝ} (hc : 0 < c) (hp : DirectionalFlux) : JumpEstimate c := by
  intro δ hd hd1
  refine ⟨2,fun b hb => ?_⟩
  obtain ⟨M,hM,C,h⟩ := flux_covered b hb
  have hM0 : 0 < M := by linarith
  filter_upwards [uniform_cells hc (flux_parameters b (cLine b) hd hd),
    large_sizes hc (M+17) (by positivity) (64*(4*b+290):ℕ),
    C.cap_small hc (show 0 < δ/2 by positivity) b δ]
    with R hu hs he
  intro l hlo hhi m L _ hL F hf
  obtain ⟨_,hK,hK',hk,hk1,ht,_,hdens,hmass,hcut,_⟩ := hu l hlo
  obtain ⟨hlb,_,_,_,hu',_,_⟩ := hs l L hlo hhi hL
  have hbl : 64*(4*b+290) ≤ l := by exact_mod_cast hlb
  have hL' : 17*l ≤ L := by
    exact_mod_cast (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM0.le)
      (Nat.cast_nonneg l)).trans hu'
  have hML : M*l ≤ L := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num))
    (Nat.cast_nonneg l)).trans hu'
  refine point_to_cover hp hf hb hd hd1 (by omega) hbl hL' hK hK' hk hk1 ht hdens hcut ?_
  intro a
  have h1 := h L l (levels l) (wallK l) (lineTol l) F a (by omega) (by omega) hML
    hK hK' hk hk1 ht hdens hmass hf
  have hf0 : 0 ≤ fraction b l := by have := cLine_pos b; unfold fraction; positivity
  have hs0 : 0 ≤ loss b l := by unfold loss; positivity
  have h2 := h1.price (k := wallK l) (show 0 ≤ 4*(b:ℝ)+3 by positivity)
    (Nat.cast_nonneg l) (Nat.cast_nonneg (levels l)) hd ht.le hf0 hs0
  refine h2.weaken ?_ (he l hlo _ _ (kinG_nonneg F) (holeG_nonneg F))
  intro v Y ω
  exact (flux_price b l (levels l) (wallK l) (lineTol l) δ F a v Y ω).le

theorem endpoints_of_directional (hp : DirectionalFlux) : EndpointBound :=
  endpoints_of_jump (fun _ hc => jump_of_directional hc hp)

end SquareTJ.Large31
