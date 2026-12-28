-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExteriorSupport
import Mathlib

/-! # Exact finite expectations for every reduction cost -/

@[expose] public section
noncomputable section
namespace WeakExchange.Exterior
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w A C₂ : ℝ}
  {u : Sites d L → Kind} {f : Wave d L}

open HubbardDoping.Spin HubbardDoping.Body MeasureTheory

lemma weight_eq (D : Grid d L q) (J : ℝ) (f : Wave d L) (S : Region d L) :
    Outside.cubeWeight D J f S = cubeWeight D J f S := by
  unfold Outside.cubeWeight cubeWeight
  exact Finset.sum_congr rfl fun a _ => congrArg (nsq f + ·)
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

lemma weight_union (D : Grid d L q) {J : ℝ} (hJ : 0 < J) (f : Wave d L) (S T : Region d L) :
    cubeWeight D J f (S ∪ T) ≤ cubeWeight D J f S + cubeWeight D J f T := by
  refine (le_add_of_nonneg_right (cubeWeight_nonneg D hJ f (S ∩ T))).trans ?_
  unfold cubeWeight
  exact Finset.sum_union_inter.le

lemma scale_eq (p : Pair d L) (ψ : Sites d L → ℝ) (hψ : ∀ x, ψ x ∈ Set.Icc (0:ℝ) 1) :
    Outside.scalePair p ψ hψ = scalePair p ψ hψ := rfl

lemma grand_eq (R m : ℝ) (E : Region d L) (f : Wave d L) :
    Outside.exteriorGrand d R m E f = exteriorGrand d R m E f := rfl

lemma kinetic_eq (R : ℝ) (ψ : Sites d L → ℝ) (f : Wave d L) :
    Outside.weightedKinetic d R ψ f = weightedKinetic d R ψ f := rfl

lemma occupation_eq (ψ : Sites d L → ℝ) (f : Wave d L) :
    Outside.weightedOccupation ψ f = weightedOccupation ψ f := rfl

variable {N : ℕ} [NeZero N] {Z : Region .d3 L} {g : Wave .d3 L}

def cost (W : Window) (q : ℕ) (R μ δ : ℝ) (p : Pair .d3 L) (U I : Region .d3 L) : ℝ :=
  let t := scalePair p (psiHot q U) (psiHot_mem_Icc q U)
  (1 - δ) * t.excess W R μ Iᶜ + (δ / 4) * t.q W R Iᶜ

def costObs (W : Window) (q l N : ℕ) [NeZero N] (R μ δ τ : ℝ) (Z : Region .d3 L)
    (g : Wave .d3 L) (Y : Region .d3 L × Region .d3 L) : Outside.Observable .d3 L N :=
  fun v s ω => cost W q R μ δ
    (Outside.truncPair .d3 L l v (Outside.lowExchangeRegion .d3 L l N τ v Z s)
      (Outside.readWave .d3 L l N v Z s g) ω) Y.1 Y.2

theorem costObs_integrable (W : Window) (q l N : ℕ) [NeZero N] (R μ δ τ : ℝ)
    (Z : Region .d3 L) (g : Wave .d3 L) (Y : Region .d3 L × Region .d3 L) :
    Outside.SummableLabel l Z g (costObs W q l N R μ δ τ Z g Y) := by
  intro v s
  have ht := Outside.integrable_spinLabelWeight_scalePair_truncPair (l := l) v
    (Outside.lowExchangeRegion .d3 L l N τ v Z s) (Outside.readWave .d3 L l N v Z s g)
    (psiHot q Y.1) (psiHot_mem_Icc q Y.1) W R μ Y.2ᶜ
  refine ((ht.2.2.2.const_mul (1-δ)).add (ht.2.1.const_mul (δ/4))).congr
    (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.add_apply,costObs,cost,scale_eq]
  ring

def ExactCosts (X : Outside.Sample l N Z g) (W : Window) (q : ℕ) (R μ δ τ : ℝ) : Prop :=
  ∀ Y, X.Exact (Outside.unifSiteLaw .d3 L) (costObs W q l N R μ δ τ Z g Y)

/-- Exactly the reduction field of the random collar, with the two charging sets
chosen as the whole geometric boundary and the whole hot zone. -/
def Reduction (D : Grid .d3 L q) (W : Window) (J R m μ C₂ C₁' C₂' δ ξ τ : ℝ) (M r : ℕ)
    (u : Sites .d3 L → Kind) (g : Wave .d3 L) (π : Law (Region .d3 L))
    (X : Outside.Sample l N (Outside.nonVoidZone .d3 L q u) g) : Prop :=
  let U := hotCore .d3 L q M R C₂ u g r
  let S := collarBoundary .d3 q (outerRegion .d3 L q u r)
  let T := hotZone .d3 L q M R C₂ u g r
  let s := (q:ℝ)/R
  π.mean (fun I => X.ν.mean fun i => cost W q R μ δ (X.cut τ i) U I) +
    weightedKinetic .d3 R (psiTildeHot q U) g -
    (R^2*m) * weightedOccupation (psiTildeHot q U) g -
    C₁' * δ * s^3 * cubeWeight D J g (active .d3 L q M u) -
    C₂' * s * cubeWeight D J g S -
    C₂' * s * cubeWeight D J g T -
    ξ * vol .d3 R (Finset.univ : Region .d3 L) ≤
  π.mean (fun I => exteriorGrand .d3 R (R^2*m) Iᶜ g)

end WeakExchange.Exterior
