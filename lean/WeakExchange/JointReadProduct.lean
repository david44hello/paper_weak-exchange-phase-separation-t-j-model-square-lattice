-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointReadLabels
import Mathlib

/-! # Marginal identities for two independent exterior readings -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory Reading
open HubbardDoping.Spin (Label)

local instance instDecidableEqSitesJointReadLabels {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]

abbrev ReadPair (I I' : Region d L) (τ : ℝ) (P P' : Finset (Region d L)) (ι ι' : Type) :=
  ReadSpace I τ P ι × ReadSpace I' τ P' ι'

lemma sector_sideTurn {B E K : Type} [Fintype B] [DecidableEq B] [Fintype E]
    {u : K → TJConf B → Fock E} (hu : HasFixedHoleSector u)
    (t : TJConf B → ℂ) : HasFixedHoleSector (sideTurn t u) := by
  intro i
  obtain ⟨n,hn⟩ := hu i
  refine ⟨n,fun a X h => hn a X (fun he => h ?_)⟩
  simp [sideTurn,he]

lemma turn_one {V K : Type} [Fintype K] (Y : Finset V)
    (f : TJConf V → EuclideanSpace ℂ K) : turn Y (fun _ => 1) f = f := by
  funext a
  rw [turn,one_smul]

lemma sideTurn_one {B E K : Type} [Fintype E] (u : K → TJConf B → Fock E) :
    sideTurn (fun _ => 1) u = u := by
  funext i a
  rw [sideTurn,one_smul]

theorem readFock_pair (I I' : Region d L)
    {τ : ℝ} (hτ : 0 < τ) {P P' : Finset (Region d L)}
    (hP : (P : Set (Region d L)).PairwiseDisjoint id)
    (hP' : (P' : Set (Region d L)).PairwiseDisjoint id)
    (hI : ∀ D ∈ P, D ⊆ Iᶜ) (hI' : ∀ D ∈ P', D ⊆ I'ᶜ)
    {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    [Fintype κ] [Fintype κ'] (c : ↥Iᶜ → ι) (c' : ↥I'ᶜ → ι')
    (f : TJConf (Sites d L) → EuclideanSpace ℂ κ)
    (g : TJConf (Sites d L) → EuclideanSpace ℂ κ') (hf : nsq f = 1) (hg : nsq g = 1) :
    let μ := (readMeasure I τ P ι).prod (readMeasure I' τ P' ι')
    let F := fun z : ReadPair I I' τ P P' ι ι' => readFock I c f z.1
    let G := fun z : ReadPair I I' τ P P' ι ι' => readFock I' c' g z.2
    Integrable (fun z => nsqSide (F z) * nsqSide (G z)) μ ∧
    (∀ t x y, (∫ z, nsqSide (G z) * sideReducedDensity (sideTurn t (F z)) x y ∂μ) =
      reducedDensity I (turn I t f) x y) ∧
    (∀ t x y, (∫ z, nsqSide (F z) * sideReducedDensity (sideTurn t (G z)) x y ∂μ) =
      reducedDensity I' (turn I' t g) x y) := by
  have := readMeasure_sigma I τ P ι
  have := readMeasure_sigma I' τ P' ι'
  intro μ F G
  obtain ⟨hi,he⟩ := readFock_norm I hτ hP c f
  obtain ⟨hj,he'⟩ := readFock_norm I' hτ hP' c' g
  rw [hf] at he
  rw [hg] at he'
  refine ⟨hi.mul_prod hj,?_,?_⟩
  · intro t x y
    obtain ⟨ha,heq⟩ := readFock_turn I hτ hP hI c f t x y
    exact (independent_marginals hi hj he he' ha hj).2.2.1.trans heq
  · intro t x y
    obtain ⟨ha,heq⟩ := readFock_turn I' hτ hP' hI' c' g t x y
    exact (independent_marginals hi hj he he' hi ha).2.2.2.trans heq

end WeakExchange.JointState
