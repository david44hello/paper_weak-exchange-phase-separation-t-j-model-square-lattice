-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Statements2D
import Mathlib

/-!
# The concrete lemmas behind Proposition 5.5 (`SquareTJ.Crude55Defs`)

Exact statements, for the objects of `crudeQ2D`, of the four estimates of the paper from which
Proposition 5.5 follows (together with Theorem 3.1):
* `AngleBound` is Lemma 5.1 (`h:lem:texture2`),
* `GradBound` is Lemma 5.3 (`h:lem:gradS`),
* `HopBound` is Lemma 5.4 (`h:lem:hop`), one surface bond at a time,
* `SingletBound` is Proposition 4.1 (`h:prop:singlets`).
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Crude55

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (holeVec)
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

variable {L : ℕ} [NeZero L]

/-- The side `ϱ = ⌈(R / ζ)^{1/2}⌉` of the window next to the surface. -/
def windowSide (ζ R : ℝ) : ℕ := Nat.ceil ((R / ζ) ^ ((1 : ℝ) / 2))

/-- Every cell of the partition lies on one side of the surface. -/
def CellAdapted {p l : ℕ} (P : PartDraw .d2 L p l) (I : Region .d2 L) : Prop :=
  ∀ J : CellIndex .d2 p, partCell P J ⊆ I ∨ partCell P J ⊆ Iᶜ

/-- One summand of term (ii): a surface bond `x ∈ I`, `y ∉ I` with all background holes. -/
def hopBond {p l : ℕ} [NeZero p] (ς ζ R : ℝ) (kc : ℕ) (P : PartDraw .d2 L p l)
    (I : Region .d2 L) (f : Wave .d2 L) (x y : Sites .d2 L) : ℝ :=
  let E := Iᶜ
  let ext := partExtCells P I
  let b' := wideRadius2D ς ζ R I
  ∑ Yhat : Finset (Sites .d2 L),
    if x ∉ Yhat ∧ y ∉ Yhat then
      ∫ ω,
        (let χ := extCellSpinor P I ω
         let N := SurfaceTexture.wideBlochDir E b' χ
         let ξ : Sites .d2 L → Spinor := fun z => WeakExchange.canonicalDirSpinor (N z)
         ∑ τ : Cfg (Sites .d2 L),
           ‖SurfaceTexture.wideTextureT WeakExchange.textureCutoff E ς kc b' χ ξ
               (fun z => partExtHoleAmp P I f ω Yhat z τ) y -
             Wall.tensorSpinAt x (ξ y) (partExtHoleAmp P I f ω Yhat x) τ‖ ^ 2)
        ∂(Wall.extLabelMeasure (Sites .d2 L) ext)
    else if y ∈ Yhat ∧ x ∉ Yhat then
      sqn (holeVec (waveToComplex f) (insert x Yhat))
    else if x ∈ Yhat ∧ y ∉ Yhat then
      sqn (holeVec (waveToComplex f) (insert y Yhat))
    else 0

/-- Weight of a hole at `x` together with a hole at `z` that has a further hole within `b`. -/
def pairCloseWt (b : ℕ) (x z : Sites .d2 L) (f : Wave .d2 L) : ℝ :=
  ∑ η, if η x = none ∧ η z = none ∧ ∃ u ∈ holes η, u ≠ z ∧ torusMaxDist z u ≤ b
    then ‖f η‖ ^ 2 else 0

/-- Singlets between `y` and the sites of a box of radius `4 m`, with the hole at `x`, divided
by `m²`. -/
def windowSinglet (m : ℕ) (x y : Sites .d2 L) (f : Wave .d2 L) : ℝ :=
  1 / (m : ℝ) ^ 2 * ∑ p ∈ thicken .d2 (4 * (m : ℝ)) {y}, singletIn y p (fun η => η x = none) f

/-- The right side of Lemma 5.4 for one bond, without its constant. It does not depend on the
surface or on the partition. The last term replaces `l² ϱ⁻² m(x)`: every hole of a cell which is
at least half full of holes has another hole in the same cell. -/
def hopPrice (l ϱ : ℕ) (x y : Sites .d2 L) (f : Wave .d2 L) : ℝ :=
  (ordCost (stdSign _) x y f + ordCost (stdSign _) y x f) +
    (1 / (l : ℝ) ^ 4 + 1 / (ϱ : ℝ) ^ 2) * Exclusion.siteWt f x +
    Crude.sigmaAt .d2 l x f + windowSinglet ϱ x y f +
    1 / (ϱ : ℝ) ^ 2 * ∑ z ∈ thicken .d2 (4 * (ϱ : ℝ)) {x}, pairCloseWt (4 * l) x z f

/-- **Lemma 5.4 (`h:lem:hop`)** for one surface bond of one draw. -/
def HopBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ l₀ : ℕ, ∀ (ς ζ R : ℝ), 0 < ς → ς ≤ 1 / 4 → 0 < ζ → ζ ≤ 1 / 100 → 1 ≤ R →
    ∀ (l kc p q L : ℕ) [NeZero p] [NeZero L], l₀ ≤ l → l ≤ windowSide ζ R →
      100 * windowSide ζ R ≤ q → 8 * (ς * ζ * R) ≤ (q : ℝ) → q ≤ L → 2 ^ kc ∣ L →
      CellParams L p l →
    ∀ (P : PartDraw .d2 L p l) (I : Region .d2 L), CellAdapted P I → ThickBoxes .d2 q Iᶜ →
    ∀ (f : Wave .d2 L) (x y : Sites .d2 L), x ∈ I → y ∉ I → (torusGraph 2 L).Adj x y →
      hopBond ς ζ R kc P I f x y ≤ C * hopPrice l (windowSide ζ R) x y f

/-- The left side of Proposition 4.1 with cells of side `20 m`, a weight `χ`, and the two sites
of the singlet at a distance of at most `4 m`. -/
def singletSum (m : ℕ) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) : ℝ :=
  ∑ e ∈ bonds .d2 L Finset.univ, χ e.1 ^ 2 * windowSinglet m e.1 e.2 f

/-- **Proposition 4.1 (`h:prop:singlets`)** with cells of side `20 m`, for `g = χ f`, in lattice
units. -/
def SingletBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ b₀ : ℕ, ∀ b_iso : ℕ, b₀ ≤ b_iso →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∀ (p₁ L : ℕ) [NeZero p₁] [NeZero L], 2000 * m ≤ L → CellParams L p₁ (20 * m) →
    ∀ (χ : Sites .d2 L → ℝ), (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (K : ℝ), 0 ≤ K → (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ K) →
    ∀ (f : Wave .d2 L),
      singletSum m χ f ≤ C * (m : ℝ) ^ 2 *
        (partRemainderXMean2D p₁ (20 * m) b_iso χ f +
          δ * (∑ e ∈ bonds .d2 L Finset.univ,
            Absorb.weightedOrdCost (stdSign _) χ e.1 e.2 f) +
          K ^ 2 * occupation .d2
            (thicken .d2 (100 * (m : ℝ)) (Finset.univ.filter fun x => χ x ≠ 0)) f)

/-- The part of term (i) with the differences of `𝒮 F` (Lemma 5.3). -/
def gradSum {p l : ℕ} [NeZero p] (ς ζ R : ℝ) (kc : ℕ)
    (P : PartDraw .d2 L p l) (I Y : Region .d2 L) (f : Wave .d2 L) : ℝ :=
  ∑ Yhat : Finset (Sites .d2 L),
    ∫ ω,
      (let χ := extCellSpinor P I ω
       ∑ τ : Cfg (Sites .d2 L),
         let F := WeakExchange.embedConjSpinor χ (fun x => partExtHoleAmp P I f ω Yhat x τ)
         ∑ e ∈ Crude.nearSurfaceBonds .d2 L I Y (4 * ζ * R),
           ‖avgOp Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ) F e.1 -
             avgOp Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ) F e.2‖ ^ 2)
      ∂(Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I))

/-- The part of term (i) with the differences of the direction (Lemma 5.1). -/
def angleSum {p l : ℕ} [NeZero p] (ς ζ R : ℝ) (kc : ℕ)
    (P : PartDraw .d2 L p l) (I Y : Region .d2 L) (f : Wave .d2 L) : ℝ :=
  ∑ Yhat : Finset (Sites .d2 L),
    ∫ ω,
      (let χ := extCellSpinor P I ω
       let N := SurfaceTexture.wideBlochDir Iᶜ (wideRadius2D ς ζ R I) χ
       ∑ τ : Cfg (Sites .d2 L),
         let F := WeakExchange.embedConjSpinor χ (fun x => partExtHoleAmp P I f ω Yhat x τ)
         ∑ e ∈ Crude.nearSurfaceBonds .d2 L I Y (4 * ζ * R), ‖N e.1 - N e.2‖ ^ 2 *
           avgOp Iᶜ (Whitney.whitneyKernel .d2 L ς kc Iᶜ) (fun z => ‖F z‖ ^ 2) e.1)
      ∂(Wall.extLabelMeasure (Sites .d2 L) (partExtCells P I))

/-- A bound `C s₁⁻¹ (ζ + ε_R) (k + R⁻² n)` on `5Q` for the mean of a quantity near the surface,
with the quantifiers of Proposition 5.5. -/
def NearMean (T : ∀ {L p l : ℕ} [NeZero L] [NeZero p], ℝ → ℝ → ℝ → ℕ → PartDraw .d2 L p l →
    Region .d2 L → Region .d2 L → Wave .d2 L → ℝ) : Prop :=
  ∃ ς₀ : ℝ, 0 < ς₀ ∧ ς₀ ≤ 1 / 4 ∧ ∀ ς : ℝ, 0 < ς → ς ≤ ς₀ → ∃ C : ℝ, 0 < C ∧
    ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 / 100 →
    ∃ ε : ℝ → ℝ, (∀ R, 0 ≤ ε R) ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ R : ℝ in atTop,
      ∀ (q kc : ℕ) (hq : 2 ≤ q), ζ⁻¹ ≤ (q : ℝ) / R →
        ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ) → ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R →
      ∀ (L p : ℕ) [NeZero L] [NeZero p], q ∣ L → 2 ^ kc ∣ L →
        CellParams L p (smallCellSide2D R) →
      ∀ (S_O : Finset (Sites .d2 L)), S_O ⊆ corners .d2 L q →
      ∀ (Q : Sites .d2 L), Q ∈ corners .d2 L q → ∀ (f : Wave .d2 L),
        (section8JointLaw2D hq p (smallCellSide2D R)).mean (fun s =>
          T ς ζ R kc s.2 (snappedBoundary p (smallCellSide2D R) (S_O.biUnion (cube q))
            (shiftSite s.1) s.2) (cube q Q) f) ≤
          C / ((q : ℝ) / R) * (ζ + ε R) *
            (kinetic .d2 (Absorb.fiveCube .d2 L q Q) f +
              occupation .d2 (Absorb.fiveCube .d2 L q Q) f / R ^ 2)

/-- **Lemma 5.3 (`h:lem:gradS`)** in the mean over the surface and the partition. -/
def GradBound : Prop := NearMean fun ς ζ R kc P I Y f => gradSum ς ζ R kc P I Y f

/-- **Lemma 5.1 (`h:lem:texture2`)** in the mean over the surface and the partition. -/
def AngleBound : Prop := NearMean fun ς ζ R kc P I Y f => angleSum ς ζ R kc P I Y f

end SquareTJ.Crude55
