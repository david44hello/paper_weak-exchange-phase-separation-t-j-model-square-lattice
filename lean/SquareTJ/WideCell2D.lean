-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideCellSide2D
public import SquareTJ.WideCellHotRead2D
import Mathlib

/-!
# Prices of the active cells for the wide window (`SquareTJ.WideCell2D`)

`wide_mean_integral_cost_le` is the total price of one side without hot cubes, averaged over the grid of
directions and integrated over the exterior labels. `wide_mean_all_integral_le` is the price of the
active cells of the first side near an arbitrary set of hot surface cubes. `wide_cell_prices` puts both
under one choice of thresholds.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Cell

open MeasureTheory Filter WeakExchange WeakExchange.JointState WeakExchange.Whitney WeakExchange.Reading
open WeakExchange.GluePrice WeakExchange.HotCubes
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.WideJoin2D SquareTJ.WideCells2D
open SquareTJ.WideFull2D
open HubbardCoexistence HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped BigOperators Matrix InnerProductSpace ComplexConjugate ComplexOrder
open scoped Classical

local instance instDecidableEqSitesWideCell2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L q l kc : ℕ} [NeZero L] {R w A ζ ς η μ τ : ℝ}
  {I J J' O H : Region .d2 L} {P : Finset (Region .d2 L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Modified excess of one box near the hot cubes `H`, with the one-body factor of the wide window. -/
abbrev hotPrice (K : Cells .d2 L R w) (l q kc : ℕ) (ς ζ η μ ρ : ℝ) (u : Spinor)
    (I H : Region .d2 L) (p : Pair .d2 L) (n : Sites .d2 L → Fin 3 → ℝ)
    (P : Finset (Region .d2 L)) (z : Sites .d2 L) : ℝ :=
  FullKeepMany.hotPrice K l q kc ς ζ η μ ρ u I H p n P z

/-- Signed price of all active boxes at one reading, with one direction for all boxes. -/
def allCost (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (l q kc : ℕ) (ς η μ : ℝ)
    (H : Region .d2 L) (i : SpinGrid.Index w) (ω : ReadSpace I τ P ι) : ℝ :=
  s.mass ω * ∑ z ∈ activeBoxes K I,
    hotPrice K l q kc ς ζ η μ (seaCap .d2 μ) (SpinGrid.spin w i) I H (s.pair ω) (s.dir ς kc ω) P z

/-- Coefficient of the bad cells. It depends only on `w`, `ς`, `ζ` and the bound `A` on the planes. -/
def badRate (w ς ζ A : ℝ) : ℝ := FullCharge.totalBadFactor .d2 w (ς / 16) ζ A

lemma badRate_pos (hw : 0 < w) (hA : 0 ≤ A) (ς ζ : ℝ) : 0 < badRate w ς ζ A :=
  FullCharge.totalBadFactor_pos .d2 hw hA (ς / 16) ζ

/-- Cold price of one surface cube. -/
def cubePrice (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (q : ℕ) (η ς A : ℝ)
    (t : Sites .d2 L) : ℝ :=
  FullCharge.totalAreaFactor .d2 A / w * ((q:ℝ)/R)^(Dim.d2.toNat-1) +
    FullKeepMany.shellFactor .d2 A * cubeV (readMeasure I τ P ι) s.mass K η q I s.pair t +
    badRate w ς ζ A * cubeB (readMeasure I τ P ι) s.mass K η q I s.pair t

/-- Hot price of one surface cube. -/
def hotCubePrice (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (q : ℕ) (η A : ℝ)
    (t : Sites .d2 L) : ℝ :=
  ForcedFull.totalHotFactor .d2 A * ((q:ℝ)/R)^(Dim.d2.toNat-1) +
    FullKeepMany.shellFactor .d2 A * cubeV (readMeasure I τ P ι) s.mass K η q I s.pair t

/-- Total price of one side without hot cubes. -/
theorem wide_mean_integral_cost_le (B : ExteriorBoxes l I) (s : WSide R ζ I τ B.family ι κ)
    (K : Cells .d2 L R w) (S : SpinScales L R w ς ζ η kc)
    (hb : FullCharge.CellBounds L R w ς ζ η μ q kc)
    (hτ : 0 < τ) (hμ : 0 ≤ μ) (hm : |μ - kappaConst .d2| ≤ 1)
    (hζw : ζ*w ≤ 1/100) (hRζ : 2/ζ ≤ R) (hη : η ≤ FullKeepMany.tolerance .d2 (ς/16) ζ)
    (h2q : 2*q < L) (hd : q ∣ L) (hq : 40*w*R ≤ (q:ℝ))
    (hl : w^2 ≤ (l:ℝ)) (hsmall : (2*(l:ℝ)+6)*w ≤ R) (ht : ThickBoxes .d2 q Iᶜ)
    (hp : ∀ t : Sites .d2 L, ∀ j : Fin Dim.d2.toNat, ((planes .d2 I (cube q t) j).card:ℝ) ≤ A)
    (hloc : ExceptionMap.Localized R w q O I)
    (hD : deepSites R w ζ I ⊆ layer J J') (he : layer J J' ⊆ Iᶜ) :
    (SpinGrid.law w).mean (fun i => ∫ ω, s.cost J J' w ς μ (freeRate .d2 l) kc
        (SpinGrid.spin w i) (s.nonfull K η) (s.mNonfull K η) ω ∂readMeasure I τ B.family ι) ≤
      R^2 * (∫ ω, s.strip ς kc ω ∂readMeasure I τ B.family ι) +
        ∑ t ∈ surfaceCubes .d2 q O, cubePrice s K q η ς A t :=
  FullCharge.mean_integral_cost_le B s K S hb hτ hμ hm hζw hRζ hη h2q hd hq hl hsmall ht hp hloc hD he

/-- Price of all active boxes of the first side, for any set of hot surface cubes. -/
theorem wide_mean_all_integral_le (s : WSide R ζ I τ P ι κ) {K : Cells .d2 L R w}
    (g : WeakExchange.FullKeepMany.Geometry K I P q l A)
    (hq : 40*w*R ≤ (q:ℝ)) (hsmall : (2*(l:ℝ)+6)*w ≤ R)
    (S : SpinScales L R w ς ζ η kc) (sc : Scales I R ς ζ μ kc)
    (ht : ThickBoxes .d2 q Iᶜ) (hη : η ≤ FullKeepMany.tolerance .d2 (ς/16) ζ)
    (hb : ForcedFull.HoleBound I R w ς ζ η μ kc) (hc : FullCharge.CellBounds L R w ς ζ η μ q kc)
    (loc : ExceptionMap.Localized R w q O I) (hH : H ⊆ surfaceCubes .d2 q O) (hτ : 0 < τ) :
    (SpinGrid.law w).mean (fun i => ∫ ω, allCost s K l q kc ς η μ H i ω ∂readMeasure I τ P ι) ≤
      (∑ t ∈ H, hotCubePrice s K q η A t) +
        ∑ t ∈ surfaceCubes .d2 q O \ H, cubePrice s K q η ς A t :=
  ForcedFull.mean_all_integral_le s g hq hsmall S sc ht hη hb hc loc hH hτ

theorem wide_all_integrable (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (l q : ℕ)
    (H : Region .d2 L) (S : SpinScales L R w ς ζ η kc) (sc : Scales I R ς ζ μ kc)
    (hτ : 0 < τ) (i : SpinGrid.Index w) :
    Integrable (allCost s K l q kc ς η μ H i) (readMeasure I τ P ι) :=
  ForcedFull.all_integrable s K l q H S sc hτ i

/-- The scale conditions of the wide window hold for every large radius. -/
theorem wide_spin_scales (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1) (hζ : 0 < ζ)
    (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ R₀ : ℝ, 0 < η₀ ∧ 1 ≤ R₀ ∧ ∀ {L kc : ℕ} {R η : ℝ},
      R₀ ≤ R → R ≤ (L:ℝ) → η ≤ η₀ → 2^kc ∣ L →
      ς*ζ*R/2 ≤ ((2^kc:ℕ):ℝ) → ((2^kc:ℕ):ℝ) ≤ ς*ζ*R → SpinScales L R w ς ζ η kc := by
  have hw0 : 0 < w := by linarith
  have hζ' : ζ ≤ 1/200 := by nlinarith only [hζw, hw, hζ]
  have hςζ : ς*ζ ≤ 1/200 := by nlinarith only [hς, hs, hζ, hζ']
  let F := wideSpinOscFactor ς ζ + 1
  have hF : 0 < F := by
    have := wideSpinOscFactor_nonneg hς.le hζ.le
    linarith
  refine ⟨(1/(w^3*F))^2, max (max (4/(ς*ζ)) (2/ζ)) (4/(ς^2*ζ^3) + 2), by positivity,
    le_trans (by linarith [show 0 < 4/(ς^2*ζ^3) by positivity]) (le_max_right _ _), ?_⟩
  intro L kc R η hR hL hη hd hlo hhi
  have h1 : 4/(ς*ζ) ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have h2 : 2/ζ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have h3 : 4/(ς^2*ζ^3) + 2 ≤ R := (le_max_right _ _).trans hR
  have hpos : 0 < 4/(ς^2*ζ^3) := by positivity
  have hR2 : 2 ≤ R := by linarith
  have hr4 : 4 ≤ ς*ζ*R := by
    have := (div_le_iff₀ (mul_pos hς hζ)).mp h1; linarith
  have hthick : 2 ≤ ζ*R := by have := (div_le_iff₀ hζ).mp h2; linarith
  have hrR : ς*ζ*R + 1 ≤ R := by nlinarith only [hςζ, hR2]
  refine ⟨by linarith, hw, hς, hs, hζ, by linarith, by linarith, hr4, hrR, by linarith, ?_, hd, hlo,
    hhi, by linarith, ?_⟩
  · have hsq : R/ζ ≤ (ς*ζ*R/2)^2 := by
      have h : 4 ≤ (ς^2*ζ^3)*R := by
        have := (div_le_iff₀ (show 0 < ς^2*ζ^3 by positivity)).mp (show 4/(ς^2*ζ^3) ≤ R by linarith)
        linarith only [this]
      rw [div_le_iff₀ hζ, show (ς*ζ*R/2)^2*ζ = ((ς^2*ζ^3)*R)*(R/4) by ring]
      nlinarith only [h, hR2]
    have hrt : (R/ζ)^((1:ℝ)/2) ≤ ς*ζ*R/2 := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hcl := Nat.ceil_lt_add_one (show 0 ≤ (R/ζ)^((1:ℝ)/2) by positivity)
    linarith only [hrt, hcl, hr4]
  · have hsq : Real.sqrt (max 0 η) ≤ 1/(w^3*F) :=
      (Real.sqrt_le_sqrt (max_le (by positivity) hη)).trans_eq (Real.sqrt_sq (by positivity))
    calc wideSpinOscFactor ς ζ * Real.sqrt (max 0 η) ≤ F * (1/(w^3*F)) :=
          mul_le_mul (by simp [F]) hsq (Real.sqrt_nonneg _) hF.le
      _ = (w^3)⁻¹ := by field_simp

/-- **Prices of the active cells**, both forms under one choice of thresholds. -/
theorem wide_cell_prices (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1) (hζ : 0 < ζ)
    (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 2 ≤ R₀ ∧ 2*η₀ < rhoStarConst .d2 ∧
      ∀ {L q l kc : ℕ} [NeZero L] {R η μ τ A : ℝ},
        R₀ ≤ R → η ≤ η₀ → |μ - kappaConst .d2| ≤ δ → 0 < τ →
        2*q < L → q ∣ L → 40*w*R ≤ (q:ℝ) → w^2 ≤ (l:ℝ) → (2*(l:ℝ)+6)*w ≤ R →
        2^kc ∣ L → ς*ζ*R/2 ≤ ((2^kc:ℕ):ℝ) → ((2^kc:ℕ):ℝ) ≤ ς*ζ*R →
        SpinScales L R w ς ζ η kc ∧ 0 ≤ μ ∧
        ∀ {I : Region .d2 L} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
          (B : ExteriorBoxes l I) (s : WSide R ζ I τ B.family ι κ) (K : Cells .d2 L R w)
          (O : Region .d2 L), ThickBoxes .d2 q Iᶜ →
          (∀ t : Sites .d2 L, ∀ j : Fin Dim.d2.toNat, ((planes .d2 I (cube q t) j).card:ℝ) ≤ A) →
          ExceptionMap.Localized R w q O I →
          (∀ J J' : Region .d2 L, deepSites R w ζ I ⊆ layer J J' → layer J J' ⊆ Iᶜ →
            (SpinGrid.law w).mean (fun i => ∫ ω, s.cost J J' w ς μ (freeRate .d2 l) kc
                (SpinGrid.spin w i) (s.nonfull K η) (s.mNonfull K η) ω ∂readMeasure I τ B.family ι) ≤
              R^2 * (∫ ω, s.strip ς kc ω ∂readMeasure I τ B.family ι) +
                ∑ t ∈ surfaceCubes .d2 q O, cubePrice s K q η ς A t) ∧
          (∀ H : Region .d2 L, H ⊆ surfaceCubes .d2 q O →
            (∀ i, Integrable (allCost s K l q kc ς η μ H i) (readMeasure I τ B.family ι)) ∧
            (SpinGrid.law w).mean (fun i =>
                ∫ ω, allCost s K l q kc ς η μ H i ω ∂readMeasure I τ B.family ι) ≤
              (∑ t ∈ H, hotCubePrice s K q η A t) +
                ∑ t ∈ surfaceCubes .d2 q O \ H, cubePrice s K q η ς A t) := by
  obtain ⟨e₀,r₀,he₀,hr₀,hspin⟩ := wide_spin_scales hw hς hs hζ hζw
  obtain ⟨e₁,d₁,r₁,he₁,hd₁,hr₁,hρ,hd₁',hr₁',hcell⟩ := FullCharge.cell_thresholds hw hς hs hζ hζw
  obtain ⟨e₂,d₂,r₂,he₂,hd₂,_,hhole⟩ := ForcedFull.hole_thresholds hw hς hs hζ hζw
  have hκ := Sec1.kappaConst_pos .d2
  have ht := FullKeepMany.tolerance_pos .d2 (ς/16) ζ
  refine ⟨min (min e₀ e₁) (min e₂ (FullKeepMany.tolerance .d2 (ς/16) ζ)),
    min (kappaConst .d2) (min d₁ d₂), max r₀ (max r₁ r₂), by positivity, by positivity,
    hr₁.trans ((le_max_left _ _).trans (le_max_right _ _)), ?_, ?_⟩
  · have := (min_le_left (min e₀ e₁) (min e₂ (FullKeepMany.tolerance .d2 (ς/16) ζ))).trans
      (min_le_right e₀ e₁)
    linarith
  intro L q l kc _ R η μ τ A hR hη hμ hτ h2q hqL hq hl hsmall hdvd hlo hhi
  obtain ⟨hR₀,hR₁,hR₂⟩ := (show r₀ ≤ R ∧ r₁ ≤ R ∧ r₂ ≤ R by simpa only [max_le_iff] using hR)
  obtain ⟨⟨hη₀,hη₁⟩,hη₂,hη₃⟩ := (show (η ≤ e₀ ∧ η ≤ e₁) ∧ η ≤ e₂ ∧
    η ≤ FullKeepMany.tolerance .d2 (ς/16) ζ by simpa only [le_min_iff] using hη)
  obtain ⟨hμκ,hμ₁,hμ₂⟩ := (show |μ - kappaConst .d2| ≤ kappaConst .d2 ∧ |μ - kappaConst .d2| ≤ d₁ ∧
    |μ - kappaConst .d2| ≤ d₂ by simpa only [le_min_iff] using hμ)
  have hR2 : 2 ≤ R := hr₁.trans hR₁
  have hq2L : 2*(q:ℝ) < L := by exact_mod_cast h2q
  have hwR : w*R ≤ q := by nlinarith only [hq, hw, hR2, Nat.cast_nonneg (α := ℝ) q]
  have hRL : R ≤ (L:ℝ) := by nlinarith only [hwR, hw, hR2, hq2L]
  have hL80 : 80*w*R ≤ (L:ℝ) := by linarith only [hq, hq2L]
  have S := hspin hR₀ hRL hη₀ hdvd hlo hhi
  have hμ0 : 0 ≤ μ := by linarith only [(abs_le.mp hμκ).1]
  have hm : |μ - kappaConst .d2| ≤ 1 := hμ₁.trans hd₁'
  have hRζ : 2/ζ ≤ R := hr₁'.trans hR₁
  have hc : FullCharge.CellBounds L R w ς ζ η μ q kc := hcell hR₁ hq h2q hη₁ hμ₁ S
  refine ⟨S,hμ0,?_⟩
  intro I ι κ _ _ _ B s K O hthick hp hloc
  have sc := scales_of_spin S B.nonempty hζw hRζ hm
  have g := WeakExchange.FullKeepMany.geometry_of_exteriorBoxes K B hR2 (by linarith only [hw]) h2q
    (by linarith only [hq, Nat.cast_nonneg (α := ℝ) q]) hl hsmall hp
  refine ⟨fun J J' hD he => wide_mean_integral_cost_le B s K S hc hτ hμ0 hm hζw hRζ hη₃ h2q hqL hq hl
    hsmall hthick hp hloc hD he, fun H hH => ⟨wide_all_integrable s K l q H S sc hτ, ?_⟩⟩
  exact wide_mean_all_integral_le s g hq hsmall S sc hthick hη₃ (hhole hR₂ hL80 hη₂ hμ₂ S I B.nonempty)
    hc hloc hH hτ

end SquareTJ.Wide.Cell
