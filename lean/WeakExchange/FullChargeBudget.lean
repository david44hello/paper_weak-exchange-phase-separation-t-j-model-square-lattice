-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullChargeIntegral
public import WeakExchange.FullChargeStrip
public import WeakExchange.FullKeepMany
import Mathlib

/-! # Combined coefficients and their exact exterior integrals -/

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

/-- The area coefficient is independent of w and the spin scales. -/
def totalAreaFactor (d : Dim) (A : ℝ) :=
  areaFactor d A + activeCellsConst d * A * FullKeepMany.rateFactor d

/-- The bad coefficient includes the bounded multiplicity of adjacent
full cells and the nonfull cell charge. -/
def totalBadFactor (d : Dim) (w ς ζ A : ℝ) :=
  badFactor d w + FullKeepMany.badFactor d w ς ζ A

lemma totalAreaFactor_nonneg (d : Dim) (hA : 0 ≤ A) : 0 ≤ totalAreaFactor d A :=
  add_nonneg (areaFactor_nonneg d hA) (mul_nonneg
    (mul_nonneg (activeCellsConst_pos d).le hA) (FullKeepMany.rateFactor_pos d).le)

lemma totalBadFactor_pos (d : Dim) (hw : 0 < w) (hA : 0 ≤ A) (ς ζ : ℝ) :
    0 < totalBadFactor d w ς ζ A :=
  add_pos_of_nonneg_of_pos (badFactor_nonneg d hw.le)
    (FullKeepMany.badFactor_pos hA hw d ς ζ)

def sampleBudget (K : Cells d L R w) (q : ℕ) (I : Region d L) (η ς ζ A : ℝ)
    (p : Pair d L) (t : Sites d L) :=
  totalAreaFactor d A / w * ((q:ℝ)/R)^(d.toNat-1) +
    FullKeepMany.shellFactor d A * emptySample K η q I p t +
    totalBadFactor d w ς ζ A * badSample K η q I p t

lemma budget_eq (K : Cells d L R w) (q : ℕ) (I : Region d L) (η ς ζ A : ℝ)
    (p : Pair d L) (t : Sites d L) :
    (badFactor d w * badSample K η q I p t + areaFactor d A / w * ((q:ℝ)/R)^(d.toNat-1)) +
      FullKeepMany.cubeBudget K q I η ς ζ A p ∅ t = sampleBudget K q I η ς ζ A p t := by
  simp only [FullKeepMany.cubeBudget,Finset.notMem_empty,ite_false,FullKeepMany.cubeRate,
    sampleBudget,totalAreaFactor,totalBadFactor]
  ring

variable (s : Side I τ P ι κ)

theorem empty_integrable (K : Cells d L R w) (hτ : 0 < τ) (η : ℝ) (q : ℕ) (t : Sites d L) :
    Integrable (fun ω => s.mass ω * emptySample K η q I (s.pair ω) t)
      (readMeasure I τ P ι) := by
  simp only [emptySample,← Finset.sum_boole,Finset.mul_sum]
  refine integrable_finsetSum _ fun z _ => ?_
  have hi := ((s.normal hτ).1.mul_const (w^(d.toNat-1))).indicator
    (s.mPair.measurableSet_eEmpty η Iᶜ (K.large z))
  refine hi.congr (ae_of_all _ fun ω => ?_)
  by_cases he : (s.pair ω).eEmpty η Iᶜ (K.large z)
  · simp [Set.indicator,he]
  · simp [Set.indicator,he]

/-- The per-cube surface price after integration over both exterior readings. -/
def cubePrice (K : Cells d L R w) (q : ℕ) (η ς ζ A : ℝ) (t : Sites d L) :=
  totalAreaFactor d A / w * ((q:ℝ)/R)^(d.toNat-1) +
    FullKeepMany.shellFactor d A * cubeV (readMeasure I τ P ι) s.mass K η q I s.pair t +
    totalBadFactor d w ς ζ A * cubeB (readMeasure I τ P ι) s.mass K η q I s.pair t

theorem integral_sampleBudget (K : Cells d L R w) (hτ : 0 < τ) (η ς ζ A : ℝ) (q : ℕ)
    (t : Sites d L) :
    let g := fun ω => s.mass ω * sampleBudget K q I η ς ζ A (s.pair ω) t
    Integrable g (readMeasure I τ P ι) ∧
      (∫ ω, g ω ∂readMeasure I τ P ι) = cubePrice s K q η ς ζ A t := by
  intro g
  let U := totalAreaFactor d A / w * ((q:ℝ)/R)^(d.toNat-1)
  let V := FullKeepMany.shellFactor d A
  let B := totalBadFactor d w ς ζ A
  let e (ω) := s.mass ω * emptySample K η q I (s.pair ω) t
  let b (ω) := s.mass ω * badSample K η q I (s.pair ω) t
  have h₁ := (s.normal hτ).1.const_mul U
  have h₂ : Integrable (fun ω => V * e ω) (readMeasure I τ P ι) :=
    (empty_integrable s K hτ η q t).const_mul V
  have h₃ : Integrable (fun ω => B * b ω) (readMeasure I τ P ι) :=
    (bad_integrable s K hτ η q t).const_mul B
  have hg : g = fun ω => U * s.mass ω + V * e ω + B * b ω := by
    funext ω
    unfold g sampleBudget U V B e b
    ring
  have h₁₂ : Integrable (fun ω => U * s.mass ω + V * e ω) (readMeasure I τ P ι) := h₁.add h₂
  rw [hg]
  refine ⟨h₁₂.add h₃,?_⟩
  rw [integral_add h₁₂ h₃,integral_add h₁ h₂,
    integral_const_mul,integral_const_mul,integral_const_mul,(s.normal hτ).2,mul_one]
  rfl

/-- The strip stays outside the sum and is counted once on this side. -/
theorem integral_strip_budget (K : Cells d L R w) (hτ : 0 < τ)
    (hς : 0 < ς) (hd : 2^kc ∣ L) (η ζ A : ℝ) (q : ℕ) (Q : Region d L) :
    let g := fun ω => R^2 * s.strip R ζ ς kc ω +
      s.mass ω * ∑ t ∈ Q, sampleBudget K q I η ς ζ A (s.pair ω) t
    Integrable g (readMeasure I τ P ι) ∧ (∫ ω, g ω ∂readMeasure I τ P ι) =
      R^2 * (∫ ω, s.strip R ζ ς kc ω ∂readMeasure I τ P ι) +
        ∑ t ∈ Q, cubePrice s K q η ς ζ A t := by
  intro g
  have hs := (strip_integrable s hτ hς hd R ζ).const_mul (R^2)
  have ht (t) (_ : t ∈ Q) :
      Integrable (fun ω => s.mass ω * sampleBudget K q I η ς ζ A (s.pair ω) t)
        (readMeasure I τ P ι) := (integral_sampleBudget s K hτ η ς ζ A q t).1
  simp only [g,Finset.mul_sum]
  refine ⟨hs.add (integrable_finsetSum Q ht),?_⟩
  rw [integral_add hs (integrable_finsetSum Q ht),integral_const_mul,integral_finsetSum Q ht]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun t _ =>
    (integral_sampleBudget s K hτ η ς ζ A q t).2)

end WeakExchange.FullCharge
