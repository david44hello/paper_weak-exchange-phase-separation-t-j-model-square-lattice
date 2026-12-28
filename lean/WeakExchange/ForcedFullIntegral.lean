-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ForcedFullIntegrable
public import WeakExchange.TruncatedPair
import Mathlib

/-! # Full-cell price after integration over exterior labels -/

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

def nearReadingCost (K : Cells d L R w) (l q kc : ℕ) (ς ζ η μ : ℝ)
    (H : Region d L) (i : SpinGrid.Index w) :=
  ∫ ω, (∑ z ∈ nearFull K η q I H (s.pair ω),
    cost s K l q kc ς ζ η μ H ω z i) ∂readMeasure I τ P ι

def readingCost (K : Cells d L R w) (l q kc : ℕ) (ς ζ η μ : ℝ)
    (H : Region d L) (i : SpinGrid.Index w) :=
  ∫ ω, fullCost s K l q kc ς ζ η μ H i ω ∂readMeasure I τ P ι

def badMean (K : Cells d L R w) (η : ℝ) (q : ℕ) :=
  cubeB (readMeasure I τ P ι) s.mass K η q I s.pair

def budget (K : Cells d L R w) (η A : ℝ) (q : ℕ) (O H : Region d L) :=
  hotAreaFactor d A * ((q:ℝ)/R)^(d.toNat-1) * H.card +
    ∑ t ∈ surfaceCubes d q O \ H, (FullCharge.badFactor d w * badMean s K η q t +
      FullCharge.areaFactor d A / w * ((q:ℝ)/R)^(d.toNat-1))

/-- The area estimate on near cells needs no separation of empty and full
cells and no surface localization. -/
theorem mean_nearReadingCost_le (g : FullKeepMany.Geometry K I P q l A)
    (hq : 21*w*R ≤ (q:ℝ)) (S : SpinScales d L R w ς ζ η kc)
    (sc : Scales d L R ς ζ μ kc) (hb : HoleBound d L R w ς ζ η μ kc)
    (hτ : 0 < τ) (H : Region d L) :
    (SpinGrid.law w).mean (nearReadingCost s K l q kc ς ζ η μ H) ≤
      hotAreaFactor d A * ((q:ℝ)/R)^(d.toNat-1) * H.card := by
  let f (i : SpinGrid.Index w) (ω) := ∑ z ∈ nearFull K η q I H (s.pair ω),
    cost s K l q kc ς ζ η μ H ω z i
  let B := hotAreaFactor d A * ((q:ℝ)/R)^(d.toNat-1) * H.card
  have hi : Integrable (fun ω => s.mass ω * B) (readMeasure I τ P ι) :=
    (s.normal hτ).1.mul_const B
  refine (FullCharge.mean_integral_le (SpinGrid.law w) f _
    (fun i => filtered_integrable s K l q H S sc hτ i (nearHotCells K q I H))
    hi (fun ω => mean_near_le s g hq S sc hb ω H)).trans_eq ?_
  rw [integral_mul_const,(s.normal hτ).2,one_mul]

theorem mean_readingCost_le (g : FullKeepMany.Geometry K I P q l A)
    (hq : 40*w*R ≤ (q:ℝ)) (S : SpinScales d L R w ς ζ η kc)
    (sc : Scales d L R ς ζ μ kc) (ht : ThickBoxes d q Iᶜ) (he : 2*η < rhoStarConst d)
    (hb : HoleBound d L R w ς ζ η μ kc) (hc : FullCharge.CellBounds d L R w ς ζ η μ q kc)
    (loc : ExceptionMap.Localized R w q O I) (hτ : 0 < τ) (H : Region d L) :
    (SpinGrid.law w).mean (readingCost s K l q kc ς ζ η μ H) ≤ budget s K η A q O H := by
  let Q := surfaceCubes d q O \ H
  let B := hotAreaFactor d A * ((q:ℝ)/R)^(d.toNat-1) * H.card
  let C := FullCharge.areaFactor d A / w * ((q:ℝ)/R)^(d.toNat-1)
  let F (ω) := s.mass ω * ∑ t ∈ Q,
    (FullCharge.badFactor d w * badSample K η q I (s.pair ω) t + C)
  obtain ⟨hi,heq⟩ := FullCharge.integral_budget s K hτ η q Q (FullCharge.badFactor d w) C
  have hhot : Integrable (fun ω => s.mass ω * B) (readMeasure I τ P ι) :=
    (s.normal hτ).1.mul_const B
  have hcold : Integrable F (readMeasure I τ P ι) := hi
  refine (FullCharge.mean_integral_le (SpinGrid.law w) (fullCost s K l q kc ς ζ η μ H)
    (fun ω => s.mass ω * B + F ω) (full_integrable s K l q H S sc hτ)
    (hhot.add hcold) (fun ω => ?_)).trans_eq ?_
  · have h := mean_full_le s g hq S sc ht he hb hc loc ω H
    rw [mul_add] at h
    exact h
  · rw [integral_add hhot hcold,integral_mul_const,(s.normal hτ).2,one_mul]
    exact congrArg (B + ·) heq

lemma cold_eq (q : ℕ) (R : ℝ) (O : Region d L) (qCube BCube : Sites d L → ℝ) :
    surfaceCubes d q O \ hotCubes d q R O qCube BCube = coldCubes d q R O qCube BCube := by
  ext t
  simp only [hotCubes,coldCubes,Finset.mem_sdiff,Finset.mem_filter]
  tauto

/-- At the actual hot set, only the cold cubes retain a bad reading charge.
The spin is selected after averaging over labels. -/
theorem hot_cold (g : FullKeepMany.Geometry K I P q l A)
    (hq : 40*w*R ≤ (q:ℝ)) (S : SpinScales d L R w ς ζ η kc)
    (sc : Scales d L R ς ζ μ kc) (ht : ThickBoxes d q Iᶜ) (he : 2*η < rhoStarConst d)
    (hb : HoleBound d L R w ς ζ η μ kc) (hc : FullCharge.CellBounds d L R w ς ζ η μ q kc)
    (loc : ExceptionMap.Localized R w q O I) (hτ : 0 < τ) (qCube : Sites d L → ℝ) :
    let B := badMean s K η q
    let H := hotCubes d q R O qCube B
    let Q := coldCubes d q R O qCube B
    let f := readingCost s K l q kc ς ζ η μ H
    let bound := (∑ _ ∈ H, hotAreaFactor d A * ((q:ℝ)/R)^(d.toNat-1)) +
      ∑ t ∈ Q, (FullCharge.badFactor d w * B t +
        FullCharge.areaFactor d A / w * ((q:ℝ)/R)^(d.toNat-1))
    (SpinGrid.law w).mean f ≤ bound ∧
      ∃ i, 0 < (SpinGrid.law w).weight i ∧ f i ≤ bound := by
  intro B H Q f bound
  have h : (SpinGrid.law w).mean f ≤ bound := by
    refine (mean_readingCost_le s g hq S sc ht he hb hc loc hτ H).trans_eq ?_
    have heq : surfaceCubes d q O \ H = Q := cold_eq q R O qCube B
    unfold budget bound
    rw [heq,Finset.sum_const,nsmul_eq_mul,mul_comm (H.card:ℝ)]
  obtain ⟨i,hi,hle⟩ := TruncatedPair.Law.exists_le_mean (SpinGrid.law w) f
  exact ⟨h,i,hi,hle.trans h⟩

end WeakExchange.ForcedFull
