-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointLabelData
import Mathlib

/-! # Independent exterior measurements and both retained marginals -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface MeasureTheory
open HubbardDoping.Body (allMeasure)
open HubbardDoping.Spin (Label labelMeasure)

variable {d : Dim} {L : ℕ} [NeZero L]

lemma partialLabelMeasure_sigma (I : Region d L) (ι : Type) [Fintype ι] :
    SigmaFinite (partialLabelMeasure I ι) := by
  have : SigmaFinite (labelMeasure ↥Iᶜ) := by unfold labelMeasure; infer_instance
  unfold partialLabelMeasure allMeasure
  infer_instance

/-- Real parts of both marginal identities for the product of the actual coherent
exterior measurements. No independence hypothesis on the configurations
or particle numbers of a single input state is needed. -/
theorem partial_product (I J : Region d L)
    {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    [Fintype κ] [Fintype κ'] (c : ↥Iᶜ → ι) (c' : ↥Jᶜ → ι')
    (f : TJConf (Sites d L) → EuclideanSpace ℂ κ)
    (g : TJConf (Sites d L) → EuclideanSpace ℂ κ') (hf : nsq f = 1) (hg : nsq g = 1) :
    let μ := (partialLabelMeasure I ι).prod (partialLabelMeasure J ι')
    let F := fun z : (ι → Label ↥Iᶜ) × (ι' → Label ↥Jᶜ) => partialLabelFock I c z.1 f
    let G := fun z : (ι → Label ↥Iᶜ) × (ι' → Label ↥Jᶜ) => partialLabelFock J c' z.2 g
    Integrable (fun z => nsqSide (F z) * nsqSide (G z)) μ ∧
    (∫ z, nsqSide (F z) * nsqSide (G z) ∂μ) = 1 ∧
    (∀ x y, (∫ z, nsqSide (G z) * sideReducedDensity (F z) x y ∂μ) = reducedDensity I f x y) ∧
    (∀ x y, (∫ z, nsqSide (F z) * sideReducedDensity (G z) x y ∂μ) = reducedDensity J g x y) := by
  have hI := partialLabelMeasure_sigma I ι
  have hJ := partialLabelMeasure_sigma J ι'
  intro μ F G
  obtain ⟨hi,he⟩ := integral_nsqSide_partialLabelFock I c f
  obtain ⟨hj,he'⟩ := integral_nsqSide_partialLabelFock J c' g
  rw [hf] at he
  rw [hg] at he'
  refine ⟨hi.mul_prod hj,?_,?_,?_⟩
  · exact (independent_marginals hi hj he he' hi hj).2.2.2.trans he'
  · intro x y
    obtain ⟨ha,heq⟩ := integral_sideReducedDensity I c f x y
    exact (independent_marginals hi hj he he' ha hj).2.2.1.trans heq
  · intro x y
    obtain ⟨ha,heq⟩ := integral_sideReducedDensity J c' g x y
    exact (independent_marginals hi hj he he' hi ha).2.2.2.trans heq

end WeakExchange.JointState
