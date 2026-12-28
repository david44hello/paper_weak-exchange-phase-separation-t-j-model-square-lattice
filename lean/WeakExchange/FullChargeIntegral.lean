-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullChargeBounds
public import WeakExchange.FullChargeIntegrable
import Mathlib

/-! # The full-cell estimate after reading integration -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullCharge
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ς ζ η μ τ : ℝ}
  {K : Cells d L R w} {I : Region d L} {P : Finset (Region d L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {x z : Sites d L} {p : Pair d L} {u : Spinor}

open MeasureTheory

/-- The same direction can be used across all readings. -/
lemma mean_integral_le {X J : Type} [MeasurableSpace X] [Fintype J] {ν : Measure X}
    (π : Law J) (f : J → X → ℝ) (g : X → ℝ)
    (hf : ∀ i, Integrable (f i) ν) (hg : Integrable g ν)
    (h : ∀ x, π.mean (fun i => f i x) ≤ g x) :
    π.mean (fun i => ∫ x, f i x ∂ν) ≤ ∫ x, g x ∂ν := by
  have hi (i : J) (_ : i ∈ Finset.univ) : Integrable (fun x => π.weight i * f i x) ν :=
    (hf i).const_mul _
  have hm := integral_mono (integrable_finsetSum Finset.univ hi) hg h
  rw [integral_finsetSum _ hi] at hm
  simpa only [integral_const_mul,Law.mean] using hm

variable (s : Side I τ P ι κ)

/-- An arbitrary linear combination of the two charges integrates to
the exterior bad statistic and a constant, since the reading mass is one. -/
theorem integral_budget (K : Cells d L R w) (hτ : 0 < τ) (η : ℝ) (q : ℕ) (Q : Region d L)
    (B C : ℝ) :
    let ν := readMeasure I τ P ι
    let g := fun ω => s.mass ω * ∑ t ∈ Q, (B * badSample K η q I (s.pair ω) t + C)
    Integrable g ν ∧ (∫ ω, g ω ∂ν) =
      ∑ t ∈ Q, (B * cubeB ν s.mass K η q I s.pair t + C) := by
  intro ν g
  let h (t : Sites d L) (ω) := s.mass ω * badSample K η q I (s.pair ω) t
  have hh (t) : Integrable (h t) ν := bad_integrable s K hτ η q t
  have hm : Integrable s.mass ν := (s.normal hτ).1
  have he : (∫ ω, s.mass ω ∂ν) = 1 := (s.normal hτ).2
  have hsplit : g = fun ω => ∑ t ∈ Q, (B * h t ω + C * s.mass ω) := by
    funext ω
    unfold g h
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hi (t) (_ : t ∈ Q) : Integrable (fun ω => B * h t ω + C * s.mass ω) ν :=
    ((hh t).const_mul B).add (hm.const_mul C)
  rw [hsplit]
  refine ⟨integrable_finsetSum Q hi,?_⟩
  rw [integral_finsetSum Q hi]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_add ((hh t).const_mul B) (hm.const_mul C),integral_const_mul,
    integral_const_mul,he,mul_one]
  rfl

/-- Actual signed sum after integrating the exterior spectral and spin labels. -/
def readingCost (K : Cells d L R w) (ς ζ η μ : ℝ) (kc l : ℕ) (i : SpinGrid.Index w) :=
  ∫ ω, (∑ z ∈ (activeBoxes K I).filter (fun z => (s.pair ω).eFull R η Iᶜ (K.large z)),
    s.localCost ς ζ μ η (freeRate d l) kc (SpinGrid.spin w i) K ω z) ∂readMeasure I τ P ι

def surfaceBudget (K : Cells d L R w) (η A : ℝ) (q : ℕ) (O : Region d L) :=
  ∑ t ∈ surfaceCubes d q O,
    (badFactor d w * cubeB (readMeasure I τ P ι) s.mass K η q I s.pair t +
      areaFactor d A / w * ((q:ℝ)/R)^(d.toNat-1))

theorem mean_readingCost_le (K : Cells d L R w) (H : SpinScales d L R w ς ζ η kc)
    (hτ : 0 < τ) (hζw : ζ*w ≤ 1/100) (hRζ : 2/ζ ≤ R)
    (hr : 2 ≤ R) (hq : 40*w*R ≤ (q:ℝ)) (h2q : 2*q < L)
    (ht : ThickBoxes d q Iᶜ) (he : 2*η < rhoStarConst d)
    (hb : CellBounds d L R w ς ζ η μ q kc)
    (hp : ∀ t : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q t) j).card:ℝ) ≤ A)
    {O : Region d L} (hloc : ExceptionMap.Localized R w q O I) (l : ℕ) :
    (SpinGrid.law w).mean (readingCost s K ς ζ η μ kc l) ≤ surfaceBudget s K η A q O := by
  obtain ⟨hi,hi'⟩ := integral_budget s K hτ η q (surfaceCubes d q O) (badFactor d w)
    (areaFactor d A / w * ((q:ℝ)/R)^(d.toNat-1))
  let f (i : SpinGrid.Index w) (ω) := ∑ z ∈ fullBoxes K η I (s.pair ω),
    s.localCost ς ζ μ η (freeRate d l) kc (SpinGrid.spin w i) K ω z
  exact (mean_integral_le (SpinGrid.law w) f _
    (fun i => full_integrable s K H hτ hζw hRζ (SpinGrid.spin_unit w i) μ (freeRate d l))
    hi (fun ω => mean_full_le_surface s K hr H.hw hq h2q ht he hb hp hloc ω l)).trans_eq hi'

end WeakExchange.FullCharge
