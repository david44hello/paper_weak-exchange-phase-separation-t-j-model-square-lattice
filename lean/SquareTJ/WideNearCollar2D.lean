-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideNear2D
public import WeakExchange.GlueAverageDraw
import Mathlib

/-!
# The near estimate for the hot collar at a snapped surface (`SquareTJ.WideNearCollar2D`)

This is `wide_near_le_crude` for the trial `Hot.hotTrial` of a collar whose first side is a real
wave and whose first region is `snappedBoundary p l O v P₁`. The localization of the surface to the
surface cubes is proved here.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Near

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.HotCubes WeakExchange.Crude
open WeakExchange.JointHotCut (Output hops nearHops)
open WeakExchange.CrudeApply.Strip (nearConst)
open WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.WideJoin2D SquareTJ.WideCells2D SquareTJ.WideFull2D
open SquareTJ.WideStrip2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

local instance instDecidableEqSitesWideNearCollar2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L] {R w ς ζ : ℝ} {kc q p l : ℕ} [NeZero p] {J O : Region .d2 L}
    {P' : Finset (Region .d2 L)} {ι' κ' : Type} [Fintype ι'] [DecidableEq ι'] [Fintype κ']

omit [NeZero p] in
/-- The collar of a snapped surface meets only surface cubes. -/
theorem snapped_localization (hp : CellParams L p l) (hq : 0 < q) (hL : 2 * q < L)
    (hs : 10 * w * R + 6 * l ≤ (q : ℝ)) (O : Region .d2 L) (v : Sites .d2 L)
    (hv : ∀ i, (v i).val < q) (P₁ : PartDraw .d2 L p l) :
    ∀ z ∈ corners .d2 L q, ((cube q z) ∩ thicken .d2 (10 * w * R)
      (rim .d2 (snappedBoundary p l O v P₁) ∪ rim .d2 (snappedBoundary p l O v P₁)ᶜ)).Nonempty →
      z ∈ surfaceCubes .d2 q O := by
  have h := JointHotCut.localization (d := .d2) (validCellParams_iff_cellParams.mpr hp) hq hL hs O v
    hv P₁
  rwa [GlueAverage.snapped_eq] at h

variable (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P₁ : PartDraw .d2 L p l) (v : Sites .d2 L)
  (hI_ne : (snappedBoundary p l O v P₁).Nonempty) {f : Wave .d2 L} (hf : nsq f = 1)

/-- **Strip and surface bonds of the hot collar** at one draw of the surface: both energies of the
modified state are at most `2 * nearConst .d2` times the crude prices of the cold cubes. -/
theorem collar_near_le {r : Side J 1 P' ι' κ'}
    (C : WideCollarData R w ς ζ kc
      (realSide hp h2l P₁ hI_ne (snappedBoundary_cells hp h2l O v P₁) hf) r)
    (F F' : Finset (Region .d2 L)) (K : Cells .d2 L R w) (μ : ℝ) (σ : Fin 2)
    (hs : SectorMixture r.wave) (hq : 0 < q) (hd : q ∣ L) (hL : 2 * q < L)
    (hql : 10 * w * R + 6 * l ≤ (q : ℝ)) (hv : ∀ i, (v i).val < q)
    (hR : 2 ≤ R) (hz : 0 < ζ) (hz' : ζ ≤ 1 / 100) (hzR : 4 * ζ + 1 / R ≤ 1)
    (hzL : 1 ≤ 5 * ζ * R) (hac : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (B : Sites .d2 L → ℝ) {new : Output .d2 L} :
    let I := snappedBoundary p l O v P₁
    let Q := fun z => crudeQ2D ς ζ R kc P₁ I (cube q z) f
    Hot.Modification C F F' K q (hotCubes .d2 q R O Q B) μ σ new →
    nearHops R ζ I new + hops (boundary .d2 L I) new ≤
      2 * nearConst .d2 * ∑ z ∈ coldCubes .d2 q R O Q B, Q z := by
  intro I Q hm
  exact wide_near_le_crude hp h2l P₁ hI_ne (snappedBoundary_cells hp h2l O v P₁) hf w ς ζ C.u
    (Hot.forced C K q (hotCubes .d2 q R O Q B)).N (Hot.forced C K q (hotCubes .d2 q R O Q B)).hN
    (Hot.glue (Hot.forced C K q (hotCubes .d2 q R O Q B)) F F' μ) σ hs hq hd hR hz hz' hzR hzL hac
    (snapped_localization hp hq hL hql O v hv P₁) K B hm.resolves

end SquareTJ.Wide.Near
