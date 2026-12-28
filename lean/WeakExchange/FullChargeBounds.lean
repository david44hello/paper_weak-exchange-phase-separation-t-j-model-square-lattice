-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullChargeSurface
public import WeakExchange.JointSpinScale
import Mathlib

/-! # Uniform thresholds for the full part of the measured sum -/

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

/-- Both forms of the Section 13.2 full-cell estimate. The first counts
full and bad cells directly. The second charges only surface cubes.
Thresholds precede the torus, the exterior, the partition and the reading. -/
theorem full_localCost_sum_le (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 2 ≤ R₀ ∧
      ∀ {L q kc : ℕ} [NeZero L] {R η μ : ℝ},
        R₀ ≤ R → 40*w*R ≤ (q:ℝ) → 2*q < L → η ≤ η₀ → |μ - kappaConst d| ≤ δ →
        SpinScales d L R w ς ζ η kc →
        ∀ {I : Region d L} {P : Finset (Region d L)} {τ A : ℝ} {ι κ : Type}
          [Fintype ι] [DecidableEq ι] [Fintype κ] (s : Side I τ P ι κ)
          (K : Cells d L R w) (l : ℕ),
          ThickBoxes d q Iᶜ →
          (∀ t : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q t) j).card:ℝ) ≤ A) →
          ∀ ω : ReadSpace I τ P ι,
            let cost := (SpinGrid.law w).mean (fun i =>
              ∑ z ∈ (activeBoxes K I).filter (fun z => (s.pair ω).eFull R η Iᶜ (K.large z)),
                s.localCost ς ζ μ η (freeRate d l) kc (SpinGrid.spin w i) K ω z)
            cost ≤ s.mass ω *
              (priceFactor d A * w^(d.toNat-2) * (fullBoxes K η I (s.pair ω)).card +
                badFactor d w * (badBoxes K η I (s.pair ω)).card) ∧
            ∀ O : Region d L, ExceptionMap.Localized R w q O I →
              cost ≤ s.mass ω * ∑ t ∈ surfaceCubes d q O,
                (badFactor d w * badSample K η q I (s.pair ω) t +
                  areaFactor d A / w * ((q:ℝ)/R)^(d.toNat-1)) := by
  obtain ⟨η₀,δ,R₀,he,hδ,hr,hρ,_,_,hb⟩ := cell_thresholds d hw hς hs hζ hζw
  refine ⟨η₀,δ,R₀,he,hδ,hr,?_⟩
  intro L q kc _ R η μ hR hq h2q hη hμ H I P τ A ι κ _ _ _ s K l ht hp ω cost
  have hc : CellBounds d L R w ς ζ η μ q kc := hb hR hq h2q hη hμ H
  have he' : 2*η < rhoStarConst d := by linarith only [hρ,hη]
  exact ⟨mean_full_le s K (by linarith only [hr,hR]) hw hq ht he' hc hp ω l,
    fun _ hloc => mean_full_le_surface s K (hr.trans hR) hw hq h2q ht he' hc hp hloc ω l⟩

/-- The dyadic cutoff of the measured construction simultaneously supplies
the spin hypotheses and the full-box bounds, with explicit divisibility. -/
theorem dyadic_thresholds (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 2 ≤ R₀ ∧ δ ≤ 1 ∧ 2/ζ ≤ R₀ ∧
      ∀ {L q : ℕ} [NeZero L] {R η μ : ℝ},
        R₀ ≤ R → 40*w*R ≤ (q:ℝ) → 2*q < L → η ≤ η₀ → |μ - kappaConst d| ≤ δ →
        2^Crude.dyadicCutoff ς ζ R ∣ L →
        2*η < rhoStarConst d ∧ 64 ≤ w*R ∧
        SpinScales d L R w ς ζ η (Crude.dyadicCutoff ς ζ R) ∧
        CellBounds d L R w ς ζ η μ q (Crude.dyadicCutoff ς ζ R) := by
  have hz : ζ ≤ 1/2 := by nlinarith
  obtain ⟨e₀,r₀,he₀,_,hspin⟩ := spinScales_large d hw hς hs hζ hz
  obtain ⟨e,δ,r,he,hδ,hr,hρ,hδ',hr',hb⟩ := cell_thresholds d hw hς hs hζ hζw
  refine ⟨min e e₀,δ,max r r₀,lt_min he he₀,hδ,hr.trans (le_max_left _ _),hδ',
    hr'.trans (le_max_left _ _),?_⟩
  intro L q _ R η μ hR hq h2q hη hμ hd
  obtain ⟨hr₁,hr₂⟩ := max_le_iff.mp hR
  obtain ⟨he₁,he₂⟩ := le_min_iff.mp hη
  obtain ⟨h64,hsc⟩ := hspin hr₂ he₂
  exact ⟨by linarith only [hρ,he₁],h64,hsc hd,hb hr₁ hq h2q he₁ hμ (hsc hd)⟩

end WeakExchange.FullCharge
