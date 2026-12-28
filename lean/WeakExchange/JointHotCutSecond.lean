-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutNear
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open HubbardTexture (sq2)
open MeasureTheory
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesSecond {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {w ς : ℝ} {kc : ℕ} {P' : Finset (Region d L)} {ι' κ' : Type}
    [Fintype ι'] [DecidableEq ι'] [Fintype κ'] {K H : Type} [Fintype H]
    {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}
    (G : Gluing R w ς kc s r K H) (S : Region d L) (σ : Fin 2)

variable (ω : ReadPair I J τ P P' ι ι')

set_option maxHeartbeats 600000 in
theorem second_trial :
    hops (boundary d L J) (trial G S σ ω) =
      s.mass ω.1 * boundarySum (r.f ω.2) (G.spin ω) := by
  rw [← mass_eq s R S σ ω.1]
  exact boundary_sum_second G.hd ((removed s R S σ).f ω.1) (r.f ω.2)
    (s.contraction (X := layer I J) Finset.inter_subset_left G.hς G.divides ω.1)
    (r.contraction (X := layer I J) Finset.inter_subset_right G.hς G.divides ω.2)
    (keep s R w S ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => budget G S ω z)
    (G.positive ω) (G.bounded ω) (G.subset ω) (vanish G S ω) (G.unit ω)
    (fun x hx _ => G.norm ω x hx) G.separated (r.pin I J G.hς G.small G.hw G.hR kc ω.2)

theorem second_reference :
    hops (boundary d L J) (G.wave ω) =
      s.mass ω.1 * boundarySum (r.f ω.2) (G.spin ω) :=
  boundary_sum_second G.hd (s.f ω.1) (r.f ω.2)
    (s.contraction (X := layer I J) Finset.inter_subset_left G.hς G.divides ω.1)
    (r.contraction (X := layer I J) Finset.inter_subset_right G.hς G.divides ω.2)
    (s.keep R w ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => G.budget ω z)
    (G.positive ω) (G.bounded ω) (G.subset ω) (G.vanish ω) (G.unit ω)
    (fun x hx _ => G.norm ω x hx) G.separated (r.pin I J G.hς G.small G.hw G.hR kc ω.2)

/-- The opposite interface has precisely its original hopping cost. -/
theorem second_eq {C : CollarData R w ς kc s r} {K : Cells d L R w} {q : ℕ}
    {H : Region d L} {μ : ℝ} {σ : Fin 2} {old new : Output d L}
    (ho : Resolves (Gluing.productMeasure I J τ P P' ι ι') (C.glue μ).wave old)
    (hm : Modification C K q H μ σ old new) :
    hops (boundary d L J) new = hops (boundary d L J) old := by
  rw [← (hops_int hm.resolves _).2,← (hops_int ho _).2]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only [hotTrial]
  rw [second_trial,second_reference]
  rfl

end WeakExchange.JointHotCut
