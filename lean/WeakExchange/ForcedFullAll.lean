-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ForcedFullAllIntegral
import Mathlib

/-! # Section 14.2 price of the entire active family

`mean_all_le` and `mean_all_integral_le` apply at a given set of scales.
`all_estimate` supplies uniform thresholds for any fixed hot subset of
the surface. `all_estimate_d3` displays the prices for the actual hot rule
and selects a common spin after integrating the readings.
-/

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

/-- The finite shared-spin mean commutes with reading integration even
for signed prices on a label space of possibly infinite measure. -/
theorem integral_mean_all (s : Side I τ P ι κ) (K : Cells d L R w)
    (l q : ℕ) (H : Region d L) (S : SpinScales d L R w ς ζ η kc)
    (sc : Scales d L R ς ζ μ kc) (hτ : 0 < τ) :
    let f := allCost s K l q kc ς ζ η μ H
    let ν := readMeasure I τ P ι
    Integrable (fun ω => (SpinGrid.law w).mean fun i => f i ω) ν ∧
      (∫ ω, (SpinGrid.law w).mean (fun i => f i ω) ∂ν) =
        (SpinGrid.law w).mean (fun i => ∫ ω, f i ω ∂ν) := by
  intro f ν
  have hi (i : SpinGrid.Index w) (_ : i ∈ Finset.univ) :
      Integrable (fun ω => (SpinGrid.law w).weight i * f i ω) ν :=
    (all_integrable s K l q H S sc hτ i).const_mul _
  unfold Law.mean
  refine ⟨integrable_finsetSum Finset.univ hi,?_⟩
  rw [integral_finsetSum _ hi]
  simp only [integral_const_mul]

/-- Uniform thresholds for the entire active-box sum. The hot set can be
any fixed subset of the surface cubes, independently of the exterior labels. -/
theorem all_estimate (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 2 ≤ R₀ ∧
      ∀ {L q l : ℕ} [NeZero L] {R η μ τ A : ℝ},
        R₀ ≤ R → η ≤ η₀ → |μ-kappaConst d| ≤ δ →
        2*q < L → 40*w*R ≤ (q:ℝ) → w^2 ≤ (l:ℝ) → (2*(l:ℝ)+6)*w ≤ R →
        2^Crude.dyadicCutoff ς ζ R ∣ L →
        ∀ {I : Region d L} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
          (B : ExteriorBoxes l I) (s : Side I τ B.family ι κ)
          (K : Cells d L R w) (O H : Region d L),
          ThickBoxes d q Iᶜ →
          (∀ t : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q t) j).card:ℝ) ≤ A) →
          ExceptionMap.Localized R w q O I → H ⊆ surfaceCubes d q O →
          let kc := Crude.dyadicCutoff ς ζ R
          let ν := readMeasure I τ B.family ι
          let f := allCost s K l q kc ς ζ η μ H
          let Q := surfaceCubes d q O \ H
          (∀ ω, (SpinGrid.law w).mean (fun i => f i ω) ≤
            s.mass ω * ((∑ t ∈ H, hotSample K q I η A (s.pair ω) t) +
              ∑ t ∈ Q, FullCharge.sampleBudget K q I η ς ζ A (s.pair ω) t)) ∧
          (0 < τ → (∀ i, Integrable (f i) ν) ∧
            Integrable (fun ω => (SpinGrid.law w).mean fun i => f i ω) ν ∧
            (∫ ω, (SpinGrid.law w).mean (fun i => f i ω) ∂ν) =
              (SpinGrid.law w).mean (fun i => ∫ ω, f i ω ∂ν) ∧
            (SpinGrid.law w).mean (fun i => ∫ ω, f i ω ∂ν) ≤
              (∑ t ∈ H, hotCubePrice s K q η A t) +
                ∑ t ∈ Q, FullCharge.cubePrice s K q η ς ζ A t) := by
  obtain ⟨e,b,r,he,hb,hr,_,_,scales⟩ := dyadic_thresholds d hw hς hs hζ hζw
  refine ⟨min e (tolerance d ς ζ),b,r,lt_min he (tolerance_pos ..),hb,hr,?_⟩
  intro L q l _ R η μ τ A hR hη hm h2q hq hl hsmall hd I ι κ _ _ _ B s K O H ht hp loc hH
  obtain ⟨he₁,he₂⟩ := le_min_iff.mp hη
  obtain ⟨_,_,S,sc,hh,hc⟩ := scales hR hq h2q he₁ hm hd
  have h6 : 6*w*R ≤ (q:ℝ) := by linarith only [hq,Nat.cast_nonneg (α := ℝ) q]
  have g := geometry_of_exteriorBoxes K B (hr.trans hR) (by linarith only [hw])
    h2q h6 hl hsmall hp
  refine ⟨mean_all_le s g hq hsmall S sc ht he₂ hh hc loc hH,fun hτ => ?_⟩
  obtain ⟨hi,heq⟩ := integral_mean_all s K l q H S sc hτ
  exact ⟨all_integrable s K l q H S sc hτ,hi,heq,
    mean_all_integral_le s g hq hsmall S sc ht he₂ hh hc loc hH hτ⟩

/-- Three-dimensional form for the hot criterion using the expected bad
statistic. The empty shell price occurs on every cube. Only a cold cube
pays the bad statistic and the area divided by w. -/
theorem all_estimate_d3 (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 2 ≤ R₀ ∧
      ∀ {L q l : ℕ} [NeZero L] {R η μ τ A : ℝ},
        R₀ ≤ R → η ≤ η₀ → |μ-kappaConst .d3| ≤ δ → 0 < τ →
        2*q < L → 40*w*R ≤ (q:ℝ) → w^2 ≤ (l:ℝ) → (2*(l:ℝ)+6)*w ≤ R →
        2^Crude.dyadicCutoff ς ζ R ∣ L →
        ∀ {I : Region .d3 L} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
          (B : ExteriorBoxes l I) (s : Side I τ B.family ι κ)
          (K : Cells .d3 L R w) (O : Region .d3 L) (qCube : Sites .d3 L → ℝ),
          ThickBoxes .d3 q Iᶜ →
          (∀ t : Sites .d3 L, ∀ j : Fin Dim.d3.toNat, ((planes .d3 I (cube q t) j).card:ℝ) ≤ A) →
          ExceptionMap.Localized R w q O I →
          let ν := readMeasure I τ B.family ι
          let kc := Crude.dyadicCutoff ς ζ R
          let b := cubeB ν s.mass K η q I s.pair
          let v := cubeV ν s.mass K η q I s.pair
          let H := hotCubes .d3 q R O qCube b
          let Q := coldCubes .d3 q R O qCube b
          let f := fun (i : SpinGrid.Index w) (ω : ReadSpace I τ B.family ι) =>
            s.mass ω * ∑ z ∈ activeBoxes K I,
              hotPrice K l q kc ς ζ η μ (seaCap .d3 μ) (SpinGrid.spin w i)
                I H (s.pair ω) (s.dir ς kc ω) B.family z
          let bound := (∑ t ∈ H, (totalHotFactor .d3 A * ((q:ℝ)/R)^2 +
              shellFactor .d3 A * v t)) +
            ∑ t ∈ Q, (FullCharge.totalAreaFactor .d3 A / w * ((q:ℝ)/R)^2 +
              shellFactor .d3 A * v t + FullCharge.totalBadFactor .d3 w ς ζ A * b t)
          (∀ ω, (SpinGrid.law w).mean (fun i => f i ω) ≤
            s.mass ω * ((∑ t ∈ H, (totalHotFactor .d3 A * ((q:ℝ)/R)^2 +
                shellFactor .d3 A * emptySample K η q I (s.pair ω) t)) +
              ∑ t ∈ Q, (FullCharge.totalAreaFactor .d3 A / w * ((q:ℝ)/R)^2 +
                shellFactor .d3 A * emptySample K η q I (s.pair ω) t +
                FullCharge.totalBadFactor .d3 w ς ζ A * badSample K η q I (s.pair ω) t))) ∧
          (∫ ω, (SpinGrid.law w).mean (fun i => f i ω) ∂ν) =
            (SpinGrid.law w).mean (fun i => ∫ ω, f i ω ∂ν) ∧
          (SpinGrid.law w).mean (fun i => ∫ ω, f i ω ∂ν) ≤ bound ∧
          ∃ i, 0 < (SpinGrid.law w).weight i ∧ (∫ ω, f i ω ∂ν) ≤ bound := by
  obtain ⟨e,b,r,he,hb,hr,hall⟩ := all_estimate .d3 hw hς hs hζ hζw
  refine ⟨e,b,r,he,hb,hr,?_⟩
  intro L q l _ R η μ τ A hR hη hm hτ h2q hq hl hsmall hd I ι κ _ _ _ B s K O qCube ht hp loc
    ν kc b' v H Q f bound
  have hH : H ⊆ surfaceCubes .d3 q O := hotCubes_subset_surfaceCubes q R O qCube b'
  have h := hall hR hη hm h2q hq hl hsmall hd B s K O H ht hp loc hH
  have hQ : surfaceCubes .d3 q O \ H = Q := cold_eq q R O qCube b'
  dsimp only at h
  rw [hQ] at h
  obtain ⟨_,_,heq,hmean⟩ := h.2 hτ
  obtain ⟨i,hi,hsel⟩ := TruncatedPair.Law.exists_le_mean (SpinGrid.law w)
    (fun i => ∫ ω, f i ω ∂ν)
  exact ⟨h.1,heq,hmean,i,hi,hsel.trans hmean⟩

end WeakExchange.ForcedFull
