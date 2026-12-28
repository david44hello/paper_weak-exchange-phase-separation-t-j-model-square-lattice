-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainFluxCaps
public import SquareTJ.GainJumpGoal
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


local notation "μ" => allMeasure (T2 L) (T2 L)
variable [Mesh] {b l K : ℕ} {θ κ : ℝ} {F : Fam L}


/-- The remaining pointwise comparison. It contains no limit, integration
or choice of constants. -/
def DirectionalFlux : Prop :=
  ∀ [Mesh] (L : ℕ) [NeZero L] (b l K : ℕ) (κ θ δ : ℝ) (v : T2 L) (Y : Finset (T2 L))
    (F : Fam L) (ω : Labels L) (a : Fin 2), 2 ≤ b → 0 < δ → δ ≤ 1/4 →
    576 ≤ l → 64*(4*b+290) ≤ l → 17*l ≤ L →
    4*l ≤ 2^K → 2^K ≤ 16*l → 0 < κ → κ ≤ 1/8 → 0 < θ → 1 ≤ 3*κ^2*(l:ℝ)^2 →
    cLine b*(κ^2/θ+κ+1/(l:ℝ)) ≤ δ/16 →
    (billAt b l K θ κ F v Y ω a).jump ≤
      (1+6*δ) * (∑ x, gradSite l v Y F κ ω b a x) +
      fluxDirErr b l K κ θ δ v Y (F Y) a ω

theorem gradient_cover (hl : 1 ≤ l) (hb : 1 ≤ b) (hL : 8*b+4 ≤ L)
    (hf : ∀ Y, IsHoleFamily Y (F Y)) (κ : ℝ) :
    Covers (fun v Y ω => gradP b l v Y (useCell l v Y κ) (F Y) ω) (gradMean b l κ F) := by
  refine covers_of_mean (fun v Y => ?_) (le_of_eq ?_)
  · exact (energy_split b l v Y (useCell l v Y κ) (F Y) hb hl hL (hf Y)
      0 le_rfl zero_le_one).2.2.1
  · unfold gradMean
    rw [volume_cancel]
    rfl

theorem point_to_cover {δ T : ℝ} (hp : DirectionalFlux)
    (hf : ∀ Y, IsHoleFamily Y (F Y)) (hb : 2 ≤ b) (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hl : 576 ≤ l) (hbl : 64*(4*b+290) ≤ l) (hL : 17*l ≤ L)
    (hK : 4*l ≤ 2^K) (hK' : 2^K ≤ 16*l) (hk : 0 < κ) (hk' : κ ≤ 1/8)
    (ht : 0 < θ) (hm : 1 ≤ 3*κ^2*(l:ℝ)^2) (hc : cLine b*(κ^2/θ+κ+1/(l:ℝ)) ≤ δ/16)
    (he : ∀ a, Covers (fun v Y => fluxDirErr b l K κ θ δ v Y (F Y) a) (δ/2*T)) :
    Covers (amount (bothAt b l K θ κ F) Bill.jump)
      ((1+6*δ)*gradMean b l κ F + δ*T) := by
  have hg := gradient_cover (l := l) (b := b) (by omega) (by omega) (by omega) hf κ
  refine ((hg.scale (show 0 ≤ 1+6*δ by positivity)).add ((he 0).add (he 1))).weaken
    ?_ (le_of_eq (by ring))
  intro v Y ω
  have h (a) := hp L b l K κ θ δ v Y F ω a hb hd hd' hl hbl hL hK hK' hk hk' ht hm hc
  have hs := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h a
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Fin.sum_univ_two (f := fun a =>
    fluxDirErr b l K κ θ δ v Y (F Y) a ω)] at hs
  exact hs

end SquareTJ.Large31
