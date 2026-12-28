-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideFull2D
public import SquareTJ.WideStrip2D
import Mathlib

/-!
# Common interface of the 2D wide-window side (`SquareTJ.WideBase2D`)

`WSide R ζ W τ P ι κ` is the type of sides of `WeakExchange.JointState` with the two lengths of the
wide window recorded in the type. Its spin, transfer rows, direction, costs and collar data have the
names and the argument order of the general library, so that the estimates of Sections 13 and 14 of
the three-dimensional case can be stated for the wide window without change.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.Whitney WeakExchange.Reading
open WeakExchange.GluePrice
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.WideJoin2D SquareTJ.WideCells2D
open SquareTJ.WideFull2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesWideBase2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L]

/-- A side of the joining construction with the lengths `R` and `ζ` of its wide window. -/
abbrev WSide (_R _ζ : ℝ) (W : Region .d2 L) (τ : ℝ) (P : Finset (Region .d2 L)) (ι κ : Type)
    [Fintype κ] := JointState.Side W τ P ι κ

variable {R w ς ζ τ η μ b : ℝ} {kc : ℕ} {I J W : Region .d2 L}
    {P P' : Finset (Region .d2 L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

/-- Scale conditions of the wide window. -/
abbrev SpinScales (L : ℕ) (R w ς ζ η : ℝ) (kc : ℕ) : Prop := WideSpinScales L R w ς ζ η kc

/-- Joining data of the wide window. -/
abbrev Gluing (R w ς : ℝ) (kc : ℕ) (s : WSide R ζ I τ P ι κ) (r : WSide R ζ J τ P' ι' κ')
    (K H : Type) [Fintype H] := WideGluing R w ς ζ kc s r K H

/-- Collar data of the wide window. -/
abbrev CollarData (R w ς : ℝ) (kc : ℕ) (s : WSide R ζ I τ P ι κ) (r : WSide R ζ J τ P' ι' κ') :=
  WideCollarData R w ς ζ kc s r

/-- Sea data of the wide window. -/
abbrev SeaProfile (R w ς : ℝ) (kc : ℕ) (s : WSide R ζ I τ P ι κ) (r : WSide R ζ J τ P' ι' κ')
    (H : Type) [Fintype H] := WideSeaProfile R w ς ζ kc s r H

namespace WSide

variable (s : WSide R ζ W τ P ι κ)

abbrev spin (ς : ℝ) (_kc : ℕ) (ω : ReadSpace W τ P ι) : Sites .d2 L → Spinor :=
  sideWideSpin s ς ζ R ω

abbrev dir (ς : ℝ) (_kc : ℕ) (ω : ReadSpace W τ P ι) : Sites .d2 L → Fin 3 → ℝ :=
  sideWideDir s ς ζ R ω

abbrev T (X : Region .d2 L) (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) : Matrix ↥X ↥Wᶜ ℂ :=
  sideWideT s X ς ζ R kc ω

/-- Attenuated weight of a surface bond. -/
abbrev mult (ς : ℝ) (ω : ReadSpace W τ P ι) : Sites .d2 L → ℂ := sideWideMult s ς ζ R ω

abbrev turned (w ς : ℝ) (u : Spinor) (ω : ReadSpace W τ P ι) (x : Sites .d2 L) : Spinor :=
  sideWideTurned s R w ς ζ u ω x

abbrev withCutoffs (w ς : ℝ) (_kc : ℕ) (u : Spinor) (N : ReadSpace W τ P ι → Region .d2 L)
    (hN : ∀ z, MeasurableSet {ω | z ∈ N ω}) : WSide R ζ W τ P ι κ :=
  sideWideWithCutoffs s R w ς ζ u N hN

abbrev measuredMass (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (Y : Region .d2 L)
    (φ : Sites .d2 L → ℝ) : ℝ := sideWideMeasuredMass s ς ζ R kc ω Y φ

abbrev measuredGrad (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (Y : Region .d2 L)
    (φ : Sites .d2 L → ℝ) : ℝ := sideWideMeasuredGrad s ς ζ R kc ω Y φ

abbrev measuredPrice (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (Y : Region .d2 L)
    (φ : Sites .d2 L → ℝ) (μ : ℝ) : ℝ := sideWideMeasuredPrice s ς ζ R μ kc ω Y φ

abbrev strip (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) : ℝ := sideWideStrip s R ζ ς kc ω

abbrev extra (w ς μ b : ℝ) (_kc : ℕ) (u : Spinor) (N : ReadSpace W τ P ι → Region .d2 L)
    (ω : ReadSpace W τ P ι) : ℝ := sideWideExtra s R w ς ζ μ b u N P ω

abbrev cost (I J : Region .d2 L) (w ς μ b : ℝ) (kc : ℕ) (u : Spinor)
    (N : ReadSpace W τ P ι → Region .d2 L) (hN : ∀ z, MeasurableSet {ω | z ∈ N ω})
    (ω : ReadSpace W τ P ι) : ℝ := sideWideCost s I J R w ς ζ μ b kc u N hN P ω

abbrev localCost (ς μ η b : ℝ) (kc : ℕ) (u : Spinor) (K : Cells .d2 L R w)
    (ω : ReadSpace W τ P ι) (z : Sites .d2 L) : ℝ :=
  sideWideLocalCost s R w ς ζ μ b kc u K P η ω z

section Facts
omit [Fintype ι] [DecidableEq ι]

lemma spin_unit (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (x : Sites .d2 L) :
    sq2 (s.spin ς kc ω x) = 1 := sideWideSpin_unit s ς ζ R ω x

lemma dir_unit (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (x : Sites .d2 L) :
    vecNormSq (s.dir ς kc ω x) = 1 := sideWideDir_unit s ς ζ R ω x

lemma mSpin (ς : ℝ) (kc : ℕ) (z : Sites .d2 L) (i : Fin 2) :
    Measurable fun ω => s.spin ς kc ω z i := measurable_sideWideSpin s ς ζ R z i

lemma mDir (ς : ℝ) (kc : ℕ) (x : Sites .d2 L) : Measurable fun ω => s.dir ς kc ω x :=
  measurable_sideWideDir s ς ζ R x

lemma mMult (ς : ℝ) (x : Sites .d2 L) : Measurable fun ω => s.mult ς ω x :=
  measurable_sideWideMult s ς ζ R x

lemma mT (X : Region .d2 L) (ς : ℝ) (kc : ℕ) (x : ↥X) (y : ↥Wᶜ) :
    Measurable fun ω => s.T X ς kc ω x y := measurable_sideWideT s X ς ζ R kc x y

lemma contraction {X : Region .d2 L} (hX : X ⊆ Wᶜ) (ς : ℝ) (hL : 2 ^ kc ∣ L)
    (ω : ReadSpace W τ P ι) : (1 - s.T X ς kc ω * (s.T X ς kc ω)ᴴ).PosSemidef :=
  sideWideT_contraction s hX ς ζ R hL ω

end Facts

lemma cost_le {u : Spinor} (hμ : 0 ≤ μ) (hR : 1 ≤ R) (hw : 2 ≤ w) (hζ : 4 * ζ + 1 / R ≤ 1)
    (hς : 0 < ς) (hu : sq2 u = 1) (kc : ℕ) (hD : deepSites R w ζ W ⊆ layer I J)
    (he : layer I J ⊆ Wᶜ) (K : Cells .d2 L R w) (η b : ℝ) (ω : ReadSpace W τ P ι) :
    s.cost I J w ς μ b kc u (s.nonfull K η) (s.mNonfull K η) ω ≤
      R ^ 2 * s.strip ς kc ω + ∑ z ∈ activeBoxes K W, s.localCost ς μ η b kc u K ω z :=
  sideWideCost_le s hμ hR hw hζ hς hu kc hD he K P η b ω

omit [Fintype ι] [DecidableEq ι] in
lemma near_direction (H : SpinScales L R w ς ζ η kc) {ω : ReadSpace W τ P ι} {B : Region .d2 L}
    {p : Fin 3 → ℝ} (hp : euclidNorm3 p = 1)
    (h : (∑ z ∈ B ∩ Wᶜ, ∑ j, (s.original ω z j - p j) ^ 2) / R ^ 2 ≤ η)
    {x : Sites .d2 L} (hx : x ∈ away .d2 R Bᶜ) (hd : 3 * ζ ≤ rescaledDist R W x) :
    euclidNorm3 (s.dir ς kc ω x - p) ≤ 3 / w ^ 3 := sideWide_near_direction s H hp h hx hd

theorem slow (H : SpinScales L R w ς ζ η kc) (K : Cells .d2 L R w) (ω : ReadSpace W τ P ι) :
    SlowOn R w W (s.nonfull K η ω) (s.dir ς kc ω) := wide_slow_on_2d s H K ω

theorem box_cap (H : SpinScales L R w ς ζ η kc) (K : Cells .d2 L R w) (ω : ReadSpace W τ P ι)
    {u : Spinor} (hζ : 3 * ζ + 1 / R ≤ w) (hu : sq2 u = 1) (hb : 0 ≤ b) (μ : ℝ)
    (z : Sites .d2 L) :
    boxSpatial K μ b u W (s.nonfull K η ω) P (s.dir ς kc ω) z ≤ highPrice .d2 μ * w ^ 2 :=
  wide_box_cap_2d s H K ω hζ hu hb μ P z

end WSide

section NameTest
variable (s : WSide R ζ W τ P ι κ) (ω : ReadSpace W τ P ι)

example : s.mass ω = JointState.Side.mass s ω := rfl
example (kc : ℕ) : s.dir ς kc ω = sideWideDir s ς ζ R ω := rfl
example (K : Cells .d2 L R w) : s.nonfull K η ω = JointState.Side.nonfull s K η ω := rfl

end NameTest

end SquareTJ.Wide
