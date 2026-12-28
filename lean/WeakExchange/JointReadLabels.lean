-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointExteriorRead
import Mathlib

/-! # Exchange outcomes and coherent exterior amplitudes under one measure -/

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

local instance instDecidableEqSitesJointExteriorRead {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]

lemma integrable_read_prod {S X : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace X] {ν : Measure X} {f : S × X → ℝ}
    (h : ∀ s, Integrable (fun x => f (s,x)) ν) : Integrable f (Measure.count.prod ν) := by
  classical
  have hδ (a : S) : Integrable (fun s => if s = a then (1:ℝ) else 0) Measure.count :=
    Integrable.of_finite
  have hs : Integrable (fun p : S × X => ∑ a, (if p.1 = a then (1:ℝ) else 0) * f (a,p.2))
      (Measure.count.prod ν) :=
    integrable_finsetSum _ fun a _ => (hδ a).mul_prod (h a)
  refine hs.congr (Filter.Eventually.of_forall fun p => ?_)
  simp

abbrev ReadSpace (Y : Region d L) (τ : ℝ) (P : Finset (Region d L)) (ι : Type) :=
  ReadOutcome d L τ P × (ι → Label ↥Yᶜ)

def readMeasure (Y : Region d L) (τ : ℝ) (P : Finset (Region d L)) (ι : Type) [Fintype ι] :
    Measure (ReadSpace Y τ P ι) :=
  Measure.count.prod (partialLabelMeasure Y ι)

theorem readMeasure_sigma (Y : Region d L) (τ : ℝ) (P : Finset (Region d L)) (ι : Type)
    [Fintype ι] : SigmaFinite (readMeasure Y τ P ι) := by
  have := partialLabelMeasure_sigma Y ι
  unfold readMeasure
  infer_instance

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Y : Region d L) {τ : ℝ} {P : Finset (Region d L)}
    (hτ : 0 < τ) (hP : (P : Set (Region d L)).PairwiseDisjoint id)
    (hY : ∀ D ∈ P, D ⊆ Yᶜ) (c : ↥Yᶜ → ι)
    (f : TJConf (Sites d L) → EuclideanSpace ℂ κ)

def readFock (ω : ReadSpace Y τ P ι) (i : κ) (x : TJConf ↥Y) : Fock ↥Yᶜ :=
  partialLabelFock Y c ω.2 (readWave d τ P ω.1 f) i x

lemma readFock_measurable (i : κ) (x : TJConf ↥Y) (X : Finset ↥Yᶜ) :
    Measurable fun ω : ReadSpace Y τ P ι => readFock Y c f ω i x X :=
  measurable_from_prod_countable_right fun s => measurable_partialLabelFock Y c
    (readWave d τ P s f) i x X

lemma readWave_mixture (hf : SectorMixture f) (s : ReadOutcome d L τ P) :
    SectorMixture (readWave d τ P s f) := by
  intro i
  obtain ⟨h,hi⟩ := hf i
  refine ⟨h,fun η hn => ?_⟩
  simp only [readWave,realMatAct,WithLp.ofLp_sum,Finset.sum_apply,
    WithLp.ofLp_smul,Pi.smul_apply]
  refine Finset.sum_eq_zero fun ζ _ => ?_
  by_cases he : holes η = holes ζ
  · rw [hi ζ (by rwa [← he]),smul_zero]
  · rw [readConfMat_eq_zero_of_holes_ne d L τ P s he,zero_smul]

theorem readFock_mixture (hf : SectorMixture f) (ω : ReadSpace Y τ P ι) :
    HasFixedHoleSector (readFock Y c f ω) :=
  partialLabelFock_mixture Y c ω.2 (readWave_mixture f hf ω.1)

theorem readFock_sector {h : ℕ} (hf : SuppOn (fun η => (holes η).card = h) f)
    (ω : ReadSpace Y τ P ι) : HasFixedHoleSector (readFock Y c f ω) :=
  partialLabelFock_hasFixedHoleSector Y c ω.2
    (readWave_suppOn_holes d τ P ω.1 (fun X => X.card = h) hf)

include hτ hP in
theorem readFock_norm :
    Integrable (fun ω => nsqSide (readFock Y c f ω)) (readMeasure Y τ P ι) ∧
    (∫ ω, nsqSide (readFock Y c f ω) ∂readMeasure Y τ P ι) = nsq f := by
  have := partialLabelMeasure_sigma Y ι
  have hh (s : ReadOutcome d L τ P) :=
    integral_nsqSide_partialLabelFock Y c (readWave d τ P s f)
  have hi : Integrable (fun ω => nsqSide (readFock Y c f ω)) (readMeasure Y τ P ι) :=
    integrable_read_prod fun s => (hh s).1
  refine ⟨hi,?_⟩
  unfold readMeasure at hi ⊢
  rw [integral_prod _ hi,integral_count,← lemma_8_2_wave_nsq_eq d hτ hP f]
  exact Finset.sum_congr rfl fun s _ => (hh s).2

def sideTurn {B E : Type} [Fintype E] {K : Type}
    (t : TJConf B → ℂ) (u : K → TJConf B → Fock E) (i : K) (a : TJConf B) :=
  t a • u i a

include hτ hP hY in
theorem readFock_turn (t : TJConf ↥Y → ℂ) (x y : TJConf ↥Y) :
    Integrable (fun ω => sideReducedDensity (sideTurn t (readFock Y c f ω)) x y)
      (readMeasure Y τ P ι) ∧
    (∫ ω, sideReducedDensity (sideTurn t (readFock Y c f ω)) x y ∂readMeasure Y τ P ι) =
      reducedDensity Y (turn Y t f) x y := by
  have := partialLabelMeasure_sigma Y ι
  have hh (s : ReadOutcome d L τ P) :=
    integral_sideReducedDensity Y c (turn Y t (readWave d τ P s f)) x y
  simp_rw [turn_partial] at hh
  have hi : Integrable (fun ω => sideReducedDensity (sideTurn t (readFock Y c f ω)) x y)
      (readMeasure Y τ P ι) := integrable_read_prod fun s => (hh s).1
  refine ⟨hi,?_⟩
  unfold readMeasure at hi ⊢
  rw [integral_prod _ hi,integral_count]
  refine Eq.trans (Finset.sum_congr rfl fun s _ => (hh s).2) ?_
  simp_rw [reducedDensity_turn]
  rw [← Complex.re_sum,← Finset.mul_sum,sum_readWave_complexReduced Y hτ hP hY]

end WeakExchange.JointState
