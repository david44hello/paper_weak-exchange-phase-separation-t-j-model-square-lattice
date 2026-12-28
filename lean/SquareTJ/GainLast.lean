-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainJumpGoal
public import SquareTJ.Large31EndGrad
public import SquareTJ.Large31EndWeak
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

/-- Once the jump estimate is known, the other three terms satisfy their
bounds simultaneously with the same line cutoff and the same mesh. -/
theorem endpoints_of_jump (h : ∀ c : ℝ, 0 < c → JumpEstimate c) : EndpointBound := by
  refine ⟨64,by norm_num,fun c hc B hB δ hd hd1 => ?_⟩
  obtain ⟨b₀,hb₀,hgrad⟩ := end_grad_bound δ hd hd1
  obtain ⟨b₁,hj⟩ := h c hc δ hd hd1
  refine ⟨max b₀ b₁,by omega,fun b hb => ?_⟩
  obtain ⟨P,hp,hp'⟩ := hgrad b (by omega)
  obtain ⟨Q,hq,hq'⟩ := end_weak_bound b (by omega)
  have hd' : 0 < δ/4 := by positivity
  filter_upwards [hj b (by omega),approximation_small hc hd' hB b,
    large_sizes hc (P+Q) (by positivity) (8*b+4:ℕ), uniform_rates hc hd b P Q,
    hole_scales hc (show 0 < (δ/4)^3 by positivity) Q,
    eventually_ge_atTop (1:ℝ)] with R hj' ha hs hu hn hR
  intro s l q hlo hhi hstep hsr hrq M L _ hL hsL χ hχ hLip φ
  let F := cutSector χ φ
  let T := totalCost R q χ φ
  have hf : ∀ Y, IsHoleFamily Y (F Y) := CrudeGrad.cutSector_valid χ φ
  obtain ⟨hP,hQ,hgeom⟩ := hu l hlo
  obtain ⟨hm,hθ,hhalf,hmass⟩ := hgeom L (by omega)
  obtain ⟨hlb,hl,_,_,hls,_,_⟩ := hs l s hlo hhi hstep
  have hbl : 8*b+4 ≤ l := by exact_mod_cast hlb
  have hsl : (s:ℝ) ≤ L := by exact_mod_cast hsL
  have hPL : P*l ≤ L := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hq.le)
    (Nat.cast_nonneg _)).trans (hls.trans hsl)
  have hQL : Q*l ≤ L := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp.le)
    (Nat.cast_nonneg _)).trans (hls.trans hsl)
  have hkt : kinG F + holeG F/R^2 ≤ T :=
    le_add_of_nonneg_right (div_nonneg (Crude.occupation_nonneg ..) (sq_nonneg _))
  have he := hp' L l (levels l) (wallK l) (lineTol l) F hm.big hPL (by omega)
    hm.dyadic hm.top hm.pos hm.small hm.good hhalf hmass hm.fraction hf
  have hw := hq' L l (levels l) (wallK l) (lineTol l) F hm.big hQL
    hm.dyadic hm.top hm.pos hm.small hm.good hhalf hm.fraction hf
  have j := @hj' l hlo hhi M L _ (hstep.trans hsl) F hf
  refine ⟨levels l,lineTol l,residual_intro hd hd1 (by omega) (by omega) (by omega)
    (kinetic_le_cost R q χ φ) hf ?_ ?_ ?_ ?_⟩
  · exact free_cap hd hf (kinetic_le_cost R q χ φ) hP he
  · exact j.weaken (fun _ _ _ => le_rfl) (add_le_add le_rfl (mul_le_mul_of_nonneg_left hkt hd.le))
  · exact weak_cap (by linarith) (by linarith) hd hf hkt hQ (hn l hlo) hw
  · exact @ha s l q hlo hhi hstep hsr hrq M L _ hsL (levels l) (lineTol l) (wallK l)
      hm (by linarith) rfl χ hχ hLip φ

end SquareTJ.Large31
