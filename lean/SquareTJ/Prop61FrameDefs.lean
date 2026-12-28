-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideStrip2D
public import SquareTJ.GlueCov2D
public import SquareTJ.GlueRef2D
public import WeakExchange.GlueAverageFinite
public import WeakExchange.GlueAverageSupport
public import WeakExchange.HotCubesGeometry
import Mathlib

/-!
# The local joining statement and the dyadic Proposition 6.1 (`SquareTJ.Prop61FrameDefs`)

* `LocalJoin2D c₀`: for every draw of the two snapped surfaces a joined trial state whose cost is a
  sum of capped charges on the first surface and of uncapped charges on the second one.
* `Prop_6_1_Dyadic α c₀`: Proposition 6.1 for base lengths `q` with the dyadic period which the
  Whitney averages need (`CorrectPeriod R ρ q`, as in `Gluing2DEstimate2D`).
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.WideStrip2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open Filter Topology
open scoped BigOperators

local instance instDecidableEqSitesFrameDefs {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L]

/-- The conditions under which the exterior labels of a draw are defined. -/
def DrawOK (p l : ℕ) (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L) : Prop :=
  CellParams L p l ∧ 2 * l ≤ L ∧ I.Nonempty ∧
    (∀ J : CellIndex .d2 p, partCell P J ⊆ I ∨ partCell P J ⊆ Iᶜ) ∧ nsq f = 1

/-- The side without readings of the sector lift of a real wave. -/
def drawSide {p l : ℕ} (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Wave .d2 L)
    (h : DrawOK p l P I f) :=
  (exteriorBoxesOfPartDraw h.1 h.2.1 P h.2.2.1 h.2.2.2.1).noRead 1
    ((realWaveSectorLift_nsq f).trans h.2.2.2.2)

/-- Expected charge `B(Q)` of the active cells that are bad for the exterior labels. -/
def drawBad {R w : ℝ} (p l q : ℕ) (K : Cells .d2 L R w) (θ : ℝ) (P : PartDraw .d2 L p l)
    (I : Region .d2 L) (f : Wave .d2 L) (Q : Sites .d2 L) : ℝ :=
  open Classical in
  if h : DrawOK p l P I f then
    HotCubes.cubeB (readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw h.1 h.2.1 P h.2.2.1 h.2.2.2.1).family)
      (drawSide P I f h).mass K θ q I (drawSide P I f h).pair Q
  else 0

/-- Expected price `V(Q)` of the empty cells next to the two shells of the collar. -/
def drawEmpty {R w : ℝ} (p l q : ℕ) (K : Cells .d2 L R w) (θ : ℝ) (P : PartDraw .d2 L p l)
    (I : Region .d2 L) (f : Wave .d2 L) (Q : Sites .d2 L) : ℝ :=
  open Classical in
  if h : DrawOK p l P I f then
    HotCubes.cubeV (readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw h.1 h.2.1 P h.2.2.1 h.2.2.2.1).family)
      (drawSide P I f h).mass K θ q I (drawSide P I f h).pair Q
  else 0

/-- Uncapped charge of one surface cube in the plane. -/
def coldCharge (s w c b Q B V : ℝ) : ℝ := c * Q + b * B + c * V + c / w * s

/-- Capped charge of one surface cube in the plane: `a s` replaces the strip and the bad cells if
the cube is hot. -/
def hotCharge (s w a c b Q B V : ℝ) : ℝ :=
  (if s < Q + B then a * s else c * Q + b * B) + c * V + c / w * s

/-- Total capped charge of a draw on the surface cubes. -/
def firstCharge {R w : ℝ} (p l q kc : ℕ) [NeZero p] (K : Cells .d2 L R w) (ς ζ θ a c b : ℝ)
    (P : PartDraw .d2 L p l) (O I : Region .d2 L) (f : Wave .d2 L) : ℝ :=
  ∑ Q ∈ surfaceCubes .d2 q O, hotCharge ((q : ℝ) / R) w a c b
    (R ^ 2 * crudeQ2D ς ζ R kc P I (cube q Q) f) (drawBad p l q K θ P I f Q)
    (drawEmpty p l q K θ P I f Q)

/-- Total uncapped charge of a draw on the surface cubes. -/
def secondCharge {R w : ℝ} (p l q kc : ℕ) [NeZero p] (K : Cells .d2 L R w) (ς ζ θ c b : ℝ)
    (P : PartDraw .d2 L p l) (O J : Region .d2 L) (g : Wave .d2 L) : ℝ :=
  ∑ Q ∈ surfaceCubes .d2 q O, coldCharge ((q : ℝ) / R) w c b
    (R ^ 2 * crudeQ2D ς ζ R kc P J (cube q Q) g) (drawBad p l q K θ P J g Q)
    (drawEmpty p l q K θ P J g Q)

/-- **The local joining statement.** The width of the gap `T` is free between `10 w R` and `11 w R`.
The dyadic length `2 ^ kc` divides `q`. Only shifts of positive weight are asked for. No assumption on the energies of `f` and `g` is made. -/
def LocalJoin2D (c₀ : ℝ) : Prop :=
  ∀ ς : ℝ, 0 < ς → ς ≤ 1 / 4 →
  ∃ a c w₀ : ℝ, 0 ≤ a ∧ 1 ≤ c ∧ 24 ≤ w₀ ∧
  ∀ w : ℝ, w₀ ≤ w →
  ∃ θ b δμ : ℝ, 0 < θ ∧ 2 * θ < rhoStarConst .d2 ∧ 0 ≤ b ∧ 0 < δμ ∧
  ∀ S : ℝ, 0 < S →
  ∀ᶠ R : ℝ in atTop,
    let l := smallCellSide2D R
    let ζ := c₀ / w
    ∀ (q kc : ℕ) (hq : 2 ≤ q), 1000 * w ≤ (q : ℝ) / R → (q : ℝ) / R ≤ S →
      ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ) → ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R → 2 ^ kc ∣ q →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
    ∀ (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
    ∀ (p : ℕ) [NeZero p], CellParams L p l →
    ∀ T : ℕ, 10 * w * R ≤ (T : ℝ) → (T : ℝ) ≤ 11 * w * R →
    ∀ S_O : Region .d2 L, S_O ⊆ corners .d2 L q →
    ∀ μ : ℝ, |μ - kappaConst .d2| ≤ δμ →
    ∀ f g : Wave .d2 L, nsq f = 1 → nsq g = 1 →
    ∀ (t : ShiftDraw .d2 q) (P P' : PartDraw .d2 L p l),
      0 < (shiftProdLaw (quarticShiftWeights_valid 2 hq)).weight t →
      let O := S_O.biUnion (cube q)
      let I := snappedBoundary p l O (shiftSite t) P
      let J := snappedBoundary p l (Geometry.outerSet T O) (shiftSite t) P'
      I.Nonempty → J.Nonempty →
      ∃ (κ : Type) (_ : Fintype κ) (Ξ : TJConf (Sites .d2 L) → EuclideanSpace ℂ κ),
        nsq Ξ = 1 ∧
        surfaceEnergy .d2 R μ Finset.univ Ξ ≤
          GlueAverage.jointPrice R μ I J f g
            (firstCharge p l q kc K ς ζ θ a c b P O I f)
            (secondCharge p l q kc K ς ζ θ c b P' O J g)

/-- **Proposition 6.1 with the dyadic period.** Word for word `Prop_6_1_General`, except that the
base length `q` satisfies `CorrectPeriod R ρ q` for a number `ρ` chosen with `η₀`. -/
def Prop_6_1_Dyadic (α c₀ : ℝ) : Prop :=
  ∃ C₂_floor : ℝ, 1 ≤ C₂_floor ∧
    ∀ (C₂ : ℝ), C₂_floor ≤ C₂ →
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
    ∀ (w : ℝ), C₁ ≤ w →
    ∃ ρ η₀ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 < η₀ ∧
    ∀ (η : ℝ), 0 < η → η ≤ η₀ →
    ∃ Cw δμ : ℝ, 1000 * w ≤ Cw ∧ 0 < δμ ∧
    ∀ (n₀ : ℕ), Cw ≤ (n₀ : ℝ) →
    ∀ (τ : ℝ), 0 < τ →
    ∀ (S : ℝ), Cw ≤ S →
    ∀ᶠ R : ℝ in atTop,
      let l := smallCellSide2D R;
      let l₁ := largeCellSide2D R c₀ w;
      ∀ (s₀ q : ℕ) (hq : 2 ≤ q), CorrectPeriod R ρ q → (q : ℝ) / R ∈ Set.Icc Cw S →
      ∀ (W : Window), W.n = n₀ → W.s = s₀ → W.α = α → W.δ = 1 / 16 →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
        Eq31Pointwise (1 / 10) R n₀ s₀ L →
      ∀ (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
      ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
      ∀ (O : Region .d2 L),
        (∃ S_O ⊆ corners .d2 L q, O = S_O.biUnion (cube q)) →
        let π_I := Exterior.law hq p l O;
        SurfaceLaw .d2 R w 10 q O π_I →
      ∀ (m p_L ε : ℝ), |R ^ 2 * m - kappaConst .d2| ≤ δμ → p_L ≤ 1 / w ^ 2 → 0 ≤ ε → ε ≤ 1 →
      IsLeast
        (Set.image (fun Ψ' : Wave .d2 L => surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ Ψ')
          {Ψ' : Wave .d2 L | nsq Ψ' = 1})
        ((-p_L) * vol .d2 R (Finset.univ : Region .d2 L)) →
      ∀ (Ψ Φ : Wave .d2 L), nsq Ψ = 1 → nsq Φ = 1 →
        surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ Φ ≤
          (-p_L + ε) * vol .d2 R (Finset.univ : Region .d2 L) →
        let QO := surfaceCubes .d2 q O;
        let s₁ := (q : ℝ) / R;
        let γ₂ := gamma2D_phys p p₁ l l₁ q W K τ η C₂ Finset.univ Ψ;
        (-p_L) * π_I.mean (fun I => vol .d2 R I) -
          ε * vol .d2 R (Finset.univ : Region .d2 L) -
          (C₁ / w + C₁ * nuEmpty2D p l q K τ η Φ + Cw * nuBad2D p l q K τ η Φ +
            Cw * nuD2D p₁ l₁ q W R Φ) * s₁ * (QO.card : ℝ) -
          (C₁ / s₁) * (∑ Q ∈ QO, vEmptyNoRead2D p l q K τ η Finset.univ Ψ Q) -
          (Cw / s₁) * (∑ Q ∈ QO, min (γ₂ Q) (s₁ ^ 2)) ≤
        π_I.mean (fun I => surfaceEnergy .d2 R (R ^ 2 * m) I Ψ)

/-- The cleared general statement contains the dyadic one. -/
theorem prop_6_1_dyadic_of_general {α c₀ : ℝ} (h : Prop_6_1_General α c₀) :
    Prop_6_1_Dyadic α c₀ := by
  obtain ⟨F, hF, h⟩ := h
  refine ⟨F, hF, fun C₂ h₂ => ?_⟩
  obtain ⟨C₁, hC₁, h⟩ := h C₂ h₂
  refine ⟨C₁, hC₁, fun w hw => ?_⟩
  obtain ⟨η₀, hη₀, h⟩ := h w hw
  refine ⟨1 / 2, η₀, by norm_num, le_rfl, hη₀, fun η he he' => ?_⟩
  obtain ⟨Cw, δμ, hCw, hδ, h⟩ := h η he he'
  refine ⟨Cw, δμ, hCw, hδ, fun n₀ hn τ hτ S hS => ?_⟩
  filter_upwards [h n₀ hn τ hτ S hS] with R hR
  intro l l₁ s₀ q hq _
  exact hR s₀ q hq

end SquareTJ.Prop61Frame
