-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ForcedFullIntegral
import Mathlib

/-! # Section 14.2 full cells at the exterior partition and dyadic Whitney scales

The filter uses the original measured pair even when the hot rule changes the
weights. `far_cost_eq` identifies the ordinary price and `cost_eq_deep` gives the
hot formula on the deep band. `cell_estimate_d3` records the cap and the two
pointwise rates. Its scale bounds follow from `dyadic_thresholds`.

`full_estimate` gives the near sum for any hot set. `full_estimate_d3` includes
all originally full cells and selects a single direction after integration.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.ForcedFull
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes FullKeepMany
open HubbardTexture (sq2)
open scoped Classical

variable {L q l kc : ℕ} [NeZero L] {R w A ζ ς η μ τ : ℝ}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The same thresholds give the ordinary signed bounds and the estimate
for the larger hot Lipschitz constant. They precede the torus and partition. -/
theorem dyadic_thresholds (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 2 ≤ R₀ ∧ δ ≤ 1 ∧ 2/ζ ≤ R₀ ∧
      ∀ {L q : ℕ} [NeZero L] {R η μ : ℝ},
        R₀ ≤ R → 40*w*R ≤ (q:ℝ) → 2*q < L → η ≤ η₀ → |μ - kappaConst d| ≤ δ →
        2^Crude.dyadicCutoff ς ζ R ∣ L →
        let kc := Crude.dyadicCutoff ς ζ R
        2*η < rhoStarConst d ∧ 64 ≤ w*R ∧
        SpinScales d L R w ς ζ η kc ∧ Scales d L R ς ζ μ kc ∧
        HoleBound d L R w ς ζ η μ kc ∧ FullCharge.CellBounds d L R w ς ζ η μ q kc := by
  obtain ⟨e,b,r,he,hb,hr,h1,h2,ordinary⟩ := FullCharge.dyadic_thresholds d hw hς hs hζ hζw
  obtain ⟨e',b',r',he',hb',_,attenuated⟩ := hole_thresholds d hw hς hs hζ hζw
  refine ⟨min e e',min b b',max r r',lt_min he he',lt_min hb hb',hr.trans (le_max_left _ _),
    (min_le_left _ _).trans h1,h2.trans (le_max_left _ _),?_⟩
  intro L q _ R η μ hR hq h2q hη hμ hd kc
  obtain ⟨hr₁,hr₂⟩ := max_le_iff.mp hR
  obtain ⟨he₁,he₂⟩ := le_min_iff.mp hη
  obtain ⟨hm₁,hm₂⟩ := le_min_iff.mp hμ
  obtain ⟨hsep,h64,S,hc⟩ := ordinary hr₁ hq h2q he₁ hm₁ hd
  have hL : 80*w*R ≤ (L:ℝ) := by
    have ht : 2*(q:ℝ) < L := by exact_mod_cast h2q
    linarith only [ht,hq]
  exact ⟨hsep,h64,S,scales_of_spin S hζw (h2.trans hr₁) (hm₁.trans h1),
    attenuated hr₂ hL he₂ hm₂ S,hc⟩

/-- The whole originally E-full part, using one common spin grid. The near
estimate holds at each reading as well as after integration. The full estimate
retains the ordinary charges on the complement of the chosen hot cubes. -/
theorem full_estimate (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 2 ≤ R₀ ∧
      ∀ {L q l : ℕ} [NeZero L] {R η μ : ℝ},
        R₀ ≤ R → 40*w*R ≤ (q:ℝ) → 2*q < L → η ≤ η₀ → |μ - kappaConst d| ≤ δ →
        2^Crude.dyadicCutoff ς ζ R ∣ L → w^2 ≤ (l:ℝ) → (2*(l:ℝ)+6)*w ≤ R →
        ∀ {I : Region d L} {τ A : ℝ} {ι κ : Type}
          [Fintype ι] [DecidableEq ι] [Fintype κ] (B : ExteriorBoxes l I)
          (s : Side I τ B.family ι κ) (K : Cells d L R w),
          (∀ t : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q t) j).card:ℝ) ≤ A) →
          ∀ H : Region d L,
            let kc := Crude.dyadicCutoff ς ζ R
            let area := hotAreaFactor d A * ((q:ℝ)/R)^(d.toNat-1) * H.card
            (∀ ω : ReadSpace I τ B.family ι,
              (SpinGrid.law w).mean (fun i => ∑ z ∈ nearFull K η q I H (s.pair ω),
                cost s K l q kc ς ζ η μ H ω z i) ≤ s.mass ω * area) ∧
            (0 < τ → (SpinGrid.law w).mean (nearReadingCost s K l q kc ς ζ η μ H) ≤ area) ∧
            (∀ O : Region d L, ThickBoxes d q Iᶜ → ExceptionMap.Localized R w q O I → 0 < τ →
              (SpinGrid.law w).mean (readingCost s K l q kc ς ζ η μ H) ≤ budget s K η A q O H) := by
  obtain ⟨e,b,r,he,hb,hr,_,_,scales⟩ := dyadic_thresholds d hw hς hs hζ hζw
  refine ⟨e,b,r,he,hb,hr,?_⟩
  intro L q l _ R η μ hR hq h2q hη hμ hd hl hsmall I τ A ι κ _ _ _ B s K hp H kc area
  obtain ⟨hsep,_,S,sc,hh,hc⟩ := scales hR hq h2q hη hμ hd
  have h6 : 6*w*R ≤ (q:ℝ) := by linarith only [hq,Nat.cast_nonneg (α := ℝ) q]
  have h21 : 21*w*R ≤ (q:ℝ) := by linarith only [hq,Nat.cast_nonneg (α := ℝ) q]
  have g := geometry_of_exteriorBoxes K B (hr.trans hR) (by linarith only [hw])
    h2q h6 hl hsmall hp
  exact ⟨fun ω => mean_near_le s g h21 S sc hh ω H,
    fun hτ => mean_nearReadingCost_le s g h21 S sc hh hτ H,
    fun _ ht loc hτ => mean_readingCost_le s g hq S sc ht hsep hh hc loc hτ H⟩

open MeasureTheory

/-- Three-dimensional hot and cold charges for the original full boxes.
The hot set uses the expected bad statistic and is fixed before the reading.
No integrability or price bound is assumed. -/
theorem full_estimate_d3 (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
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
          let H := hotCubes .d3 q R O qCube b
          let Q := coldCubes .d3 q R O qCube b
          let f := fun i : SpinGrid.Index w =>
            ∫ ω, (∑ z ∈ (activeBoxes K I).filter (fun z => (s.pair ω).eFull R η Iᶜ (K.large z)),
              s.mass ω * hotPrice K l q kc ς ζ η μ (seaCap .d3 μ) (SpinGrid.spin w i)
                I H (s.pair ω) (s.dir ς kc ω) B.family z) ∂ν
          let bound := (∑ _ ∈ H, hotAreaFactor .d3 A * ((q:ℝ)/R)^2) +
            ∑ t ∈ Q, (FullCharge.badFactor .d3 w * b t +
              FullCharge.areaFactor .d3 A / w * ((q:ℝ)/R)^2)
          (SpinGrid.law w).mean f ≤ bound ∧
            ∃ i, 0 < (SpinGrid.law w).weight i ∧ f i ≤ bound := by
  obtain ⟨e,b,r,he,hb,hr,_,_,scales⟩ := dyadic_thresholds .d3 hw hς hs hζ hζw
  refine ⟨e,b,r,he,hb,hr,?_⟩
  intro L q l _ R η μ τ A hR hη hm hτ h2q hq hl hsmall hd I ι κ _ _ _ B s K O qCube ht hp loc
  obtain ⟨hsep,_,S,sc,hh,hc⟩ := scales hR hq h2q hη hm hd
  have h6 : 6*w*R ≤ (q:ℝ) := by linarith only [hq,Nat.cast_nonneg (α := ℝ) q]
  have g := geometry_of_exteriorBoxes K B (hr.trans hR) (by linarith only [hw])
    h2q h6 hl hsmall hp
  exact hot_cold s g hq S sc ht hsep hh hc loc hτ qCube

/-- A single direction cap for each original full box in three dimensions.
These are unweighted bounds, including at readings of mass zero. Forcing
the box improves its bound to area even on the cap. -/
theorem cell_estimate_d3 {I : Region .d3 L} {P : Finset (Region .d3 L)}
    {K : Cells .d3 L R w} {z : Sites .d3 L}
    (s : Side I τ P ι κ) (g : FullKeepMany.Geometry K I P q l A)
    (S : SpinScales .d3 L R w ς ζ η kc) (sc : Scales .d3 L R ς ζ μ kc)
    (hb : HoleBound .d3 L R w ς ζ η μ kc) (ω : ReadSpace I τ P ι)
    (ha : z ∈ activeCells K I) (hf : (s.pair ω).eFull R η Iᶜ (K.large z)) :
    ∃ v : Fin 3 → ℝ,
      (SpinGrid.law w).mean (fun i => if vecNorm (v + SpinGrid.dir w i) ≤ 3/w
        then 1 else 0) ≤ 256/w^2 ∧
      ∀ H : Region .d3 L,
        let f := fun i : SpinGrid.Index w => hotPrice K l q kc ς ζ η μ (seaCap .d3 μ)
          (SpinGrid.spin w i) I H (s.pair ω) (s.dir ς kc ω) P z
        (∀ i, f i ≤ volumeCost .d3 * w^3) ∧
        (∀ i, z ∈ hotForcedCells K q I H ∨ 3/w < vecNorm (v + SpinGrid.dir w i) →
          f i ≤ areaCost .d3 A * w^2) ∧
        (SpinGrid.law w).mean f ≤ areaCost .d3 A * w^2 + 256 * volumeCost .d3 * w := by
  have hw : 0 < w := by linarith only [S.hw]
  obtain ⟨v,hv⟩ := aligned_off_cap s S sc.narrow K ω hf
  refine ⟨v,SpinGrid.cap_mean hw v,?_⟩
  intro H f
  have hs : s.nonfull K η ω ⊆ hotNonFullRegion K q I (origNonFullRegion K η I (s.pair ω)) H := by
    rw [HotRegular.nonfull_eq_origNonFullRegion]
    exact Finset.subset_union_left
  have b := fun i => bonds_of_subset s S sc.narrow K ω hs (SpinGrid.spin_unit w i)
  have hρ := seaCap_nonneg .d3 μ
  have h64 := HotRegular.seaCap_le_sixty_four .d3 sc.close
  have vol (i) : f i ≤ volumeCost .d3 * w^3 := hot_volume_le g hb S.hζ hρ h64 hf (b i)
  have area (i) (hi : z ∈ hotForcedCells K q I H ∨ 3/w < vecNorm (v + SpinGrid.dir w i)) :
      f i ≤ areaCost .d3 A * w^2 := by
    rcases hi with h|h
    · exact forced_le g hb S.hζ (SpinGrid.spin_unit w i) (s.dir_unit S.hς kc ω) hρ h64 hf h
    exact hot_aligned_le g hb S.hζ sc.narrow (SpinGrid.spin_unit w i)
      (s.dir_unit S.hς kc ω) hρ h64 hf ha (b i) (hv i h)
  refine ⟨vol,area,?_⟩
  refine (FullCharge.mean_cap_le .d3 hw zero_le_one
    (mul_nonneg (areaCost_nonneg .d3 g.A_nonneg) hw.le) (volumeCost_nonneg .d3) f v
    (fun i => by rw [one_mul]; exact vol i) (fun i hi => ?_)).trans_eq ?_
  · change f i ≤ 1 * (areaCost .d3 A * w * w^1)
    exact (area i (Or.inr hi)).trans_eq (by ring)
  · change 1 * ((areaCost .d3 A * w + 256 * volumeCost .d3) * w^1) = _
    ring

end WeakExchange.ForcedFull
