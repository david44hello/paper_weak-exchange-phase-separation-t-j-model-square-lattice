-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutExterior
public import WeakExchange.JointMixture
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open HubbardTexture (sq2)
open MeasureTheory
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesWave {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {w ς : ℝ} {kc : ℕ} {P' : Finset (Region d L)} {ι' κ' : Type}
    [Fintype ι'] [DecidableEq ι'] [Fintype κ'] {K H : Type} [Fintype H]
    {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}
    (G : Gluing R w ς kc s r K H) (S : Region d L) (σ : Fin 2)

def keep (s : Side I τ P ι κ) (R w : ℝ) (S : Region d L)
    (ω : ReadSpace I τ P ι) (x : Sites d L) : ℝ :=
  s.keep R w ω x * globalChiS R S x

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
lemma budget (ω : ReadPair I J τ P P' ι ι') (z : Sites d L) :
    (keep s R w S ω.1 z)^2 + (G.weight ω z)^2 + (r.keep R w ω.2 z)^2 ≤ 1 := by
  refine le_trans (add_le_add (add_le_add ?_ le_rfl) le_rfl) (G.budget ω z)
  rw [keep,mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (globalChiS_mem_Icc R S z).1 (globalChiS_mem_Icc R S z).2)

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
lemma vanish (ω : ReadPair I J τ P P' ι ι') (z : Sites d L) (hz : z ∈ G.free ω) :
    keep s R w S ω.1 z = 0 ∧ r.keep R w ω.2 z = 0 ∧ G.weight ω z = 0 := by
  obtain ⟨ha,hb⟩ := G.vanish ω z hz
  exact ⟨by rw [keep,ha,zero_mul],hb⟩

/-- The actual fixed-label wave. The free cells and sea use the chosen gluing data,
which may already include the forced non-full cells. -/
def trial (ω : ReadPair I J τ P P' ι ι') :=
  jointWaveFixed G.hd ((removed s R S σ).f ω.1) (r.f ω.2)
    (s.contraction (X := layer I J) Finset.inter_subset_left G.hς G.divides ω.1)
    (r.contraction (X := layer I J) Finset.inter_subset_right G.hς G.divides ω.2)
    (keep s R w S ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => budget G S ω z)
    (G.positive ω) (G.bounded ω) (G.free ω) (G.state ω) (G.spin ω)

abbrev Output (d : Dim) (L : ℕ) [NeZero L] :=
  TJConf (Sites d L) → EuclideanSpace ℂ (Fin (Fintype.card (Sites d L) + 1) × TJConf (Sites d L))

end WeakExchange.JointHotCut
