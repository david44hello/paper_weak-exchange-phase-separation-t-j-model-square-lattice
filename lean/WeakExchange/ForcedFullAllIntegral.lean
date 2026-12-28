-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ForcedFullAllMean
import Mathlib

/-! # Reading integral of the all-box spin average -/

@[expose] public section
noncomputable section
namespace WeakExchange.ForcedFull
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes FullKeepMany
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ τ : ℝ}
  {K : Cells d L R w} {I N H : Region d L} {P : Finset (Region d L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {n : Sites d L → Fin 3 → ℝ} {u : Spinor} {x y z : Sites d L} {p : Pair d L}

open MeasureTheory
variable (s : Side I τ P ι κ) {O : Region d L}

def hotCubePrice (K : Cells d L R w) (q : ℕ) (η A : ℝ) (t : Sites d L) :=
  totalHotFactor d A * ((q:ℝ)/R)^(d.toNat-1) +
    shellFactor d A * cubeV (readMeasure I τ P ι) s.mass K η q I s.pair t

lemma integral_hotSample (K : Cells d L R w) (hτ : 0 < τ) (η A : ℝ) (q : ℕ) (t : Sites d L) :
    let g := fun ω => s.mass ω * hotSample K q I η A (s.pair ω) t
    Integrable g (readMeasure I τ P ι) ∧
      (∫ ω, g ω ∂readMeasure I τ P ι) = hotCubePrice s K q η A t := by
  intro g
  let C := totalHotFactor d A * ((q:ℝ)/R)^(d.toNat-1)
  let V := shellFactor d A
  let e (ω) := s.mass ω * emptySample K η q I (s.pair ω) t
  have h₁ := (s.normal hτ).1.const_mul C
  have h₂ : Integrable (fun ω => V * e ω) (readMeasure I τ P ι) :=
    (FullCharge.empty_integrable s K hτ η q t).const_mul V
  have hg : g = fun ω => C * s.mass ω + V * e ω := by
    funext ω
    unfold g hotSample C V e
    ring
  rw [hg]
  refine ⟨h₁.add h₂,?_⟩
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,(s.normal hτ).2,mul_one]
  rfl

/-- Exact integration of the two allocations. Hot and cold are fixed
before the labels are sampled. -/
theorem integral_all_budget (K : Cells d L R w) (hτ : 0 < τ) (η ς ζ A : ℝ)
    (q : ℕ) (H Q : Region d L) :
    let g := fun ω => s.mass ω * ((∑ t ∈ H, hotSample K q I η A (s.pair ω) t) +
      ∑ t ∈ Q, FullCharge.sampleBudget K q I η ς ζ A (s.pair ω) t)
    Integrable g (readMeasure I τ P ι) ∧
      (∫ ω, g ω ∂readMeasure I τ P ι) =
        (∑ t ∈ H, hotCubePrice s K q η A t) + ∑ t ∈ Q, FullCharge.cubePrice s K q η ς ζ A t := by
  intro g
  have hh (t) (_ : t ∈ H) :
      Integrable (fun ω => s.mass ω * hotSample K q I η A (s.pair ω) t) (readMeasure I τ P ι) :=
    (integral_hotSample s K hτ η A q t).1
  have hc (t) (_ : t ∈ Q) :
      Integrable (fun ω => s.mass ω * FullCharge.sampleBudget K q I η ς ζ A (s.pair ω) t)
        (readMeasure I τ P ι) := (FullCharge.integral_sampleBudget s K hτ η ς ζ A q t).1
  simp only [g,mul_add,Finset.mul_sum]
  have h₁ := integrable_finsetSum H hh
  have h₂ := integrable_finsetSum Q hc
  refine ⟨h₁.add h₂,?_⟩
  rw [integral_add h₁ h₂,integral_finsetSum H hh,integral_finsetSum Q hc]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun t _ => (integral_hotSample s K hτ η A q t).2)
    (Finset.sum_congr rfl fun t _ => (FullCharge.integral_sampleBudget s K hτ η ς ζ A q t).2)

/-- One spin is shared by all cells and all exterior readings. The signed
integral includes the mass exactly once, including at zero-mass readings. -/
theorem mean_all_integral_le (g : FullKeepMany.Geometry K I P q l A)
    (hq : 40*w*R ≤ (q:ℝ)) (hsmall : (2*(l:ℝ)+6)*w ≤ R)
    (S : SpinScales d L R w ς ζ η kc) (sc : Scales d L R ς ζ μ kc)
    (ht : ThickBoxes d q Iᶜ) (hη : η ≤ tolerance d ς ζ)
    (hb : HoleBound d L R w ς ζ η μ kc) (hc : FullCharge.CellBounds d L R w ς ζ η μ q kc)
    (loc : ExceptionMap.Localized R w q O I) (hH : H ⊆ surfaceCubes d q O)
    (hτ : 0 < τ) :
    let ν := readMeasure I τ P ι
    (SpinGrid.law w).mean (fun i =>
      ∫ ω, s.mass ω * (∑ z ∈ activeBoxes K I,
        hotPrice K l q kc ς ζ η μ (seaCap d μ) (SpinGrid.spin w i)
          I H (s.pair ω) (s.dir ς kc ω) P z) ∂ν) ≤
      (∑ t ∈ H, (totalHotFactor d A * ((q:ℝ)/R)^(d.toNat-1) +
        shellFactor d A * cubeV ν s.mass K η q I s.pair t)) +
      ∑ t ∈ surfaceCubes d q O \ H, (FullCharge.totalAreaFactor d A / w * ((q:ℝ)/R)^(d.toNat-1) +
        shellFactor d A * cubeV ν s.mass K η q I s.pair t +
        FullCharge.totalBadFactor d w ς ζ A * cubeB ν s.mass K η q I s.pair t) := by
  obtain ⟨hi,he⟩ := integral_all_budget s K hτ η ς ζ A q H (surfaceCubes d q O \ H)
  exact (FullCharge.mean_integral_le (SpinGrid.law w) (allCost s K l q kc ς ζ η μ H) _
    (all_integrable s K l q H S sc hτ) hi
    (mean_all_le s g hq hsmall S sc ht hη hb hc loc hH)).trans_eq he

end WeakExchange.ForcedFull
