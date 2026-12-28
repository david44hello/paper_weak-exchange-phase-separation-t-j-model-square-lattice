-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideJoinLocalDefs2D
public import SquareTJ.WideJoinLocalGeo2D
public import SquareTJ.WideNearCollar2D
import Mathlib

/-!
# The joined state of one draw (`SquareTJ.WideJoinLocalDraw2D`)

For one draw of both surfaces, one direction of the grid is chosen which serves both sides. The hot
trial state with that direction has the energy bound `draw_join`, stated with the prices of the
surface cubes.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Local

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.HotCubes
open WeakExchange.CellSurface WeakExchange.Geometry
open WeakExchange.JointHotCut (Output areaCost wallCost)
open WeakExchange.CrudeApply.Strip (nearConst)
open SquareTJ SquareTJ.Statements2D SquareTJ.WideJoin2D SquareTJ.WideCells2D SquareTJ.WideFull2D
open SquareTJ.WideStrip2D SquareTJ.Wide.Hot SquareTJ.Wide.Near
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

local instance instDecidableEqSitesWideJoinLocalDraw2D {d : Dim} {L : ℕ} :
    DecidableEq (Sites d L) := inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

lemma shiftSite_val_lt {L q : ℕ} [NeZero L] (hqL : q ≤ L) (t : ShiftDraw .d2 q) (i : Fin Dim.d2.toNat) :
    (shiftSite (L := L) t i).val < q := by
  dsimp [shiftSite]
  rw [ZMod.val_natCast_of_lt ((t i).isLt.trans_le hqL)]
  exact (t i).isLt

set_option maxHeartbeats 1600000 in
/-- **Energy of the joined state of one draw**, with one direction for both sides. -/
theorem draw_join (M : ℝ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧
    ∀ {L q p l kc T : ℕ} [NeZero L] [NeZero p] {R w ς ζ θ b μ : ℝ},
      R₀ ≤ R → μ ≤ M → 0 ≤ μ → WideSpinScales L R w ς ζ θ kc → ζ ≤ 1 / 100 → 2 ≤ R →
      4 * ζ + 1 / R ≤ 1 → 1 ≤ 5 * ζ * R →
      ∀ (hp : CellParams L p l) (h2l : 2 * l ≤ L), 14 * R ≤ (q : ℝ) → 8 * l ≤ q → q ∣ L → 2 * q < L →
      10 * w * R + 6 * (l : ℝ) ≤ q → R ≤ L → 64 ≤ w * R → w * R ≤ 32 * L →
      8 * w * R + 4 * R + 4 * l ≤ T + (3 : ℝ) →
      ∀ (S : Region .d2 L), S ⊆ corners .d2 L q → ∀ (K : Cells .d2 L R w)
        (f g : Wave .d2 L) (hf : nsq f = 1) (hg : nsq g = 1)
        (t : ShiftDraw .d2 q) (P P' : PartDraw .d2 L p l),
      let O := S.biUnion (cube q)
      let I := snappedBoundary p l O (shiftSite t) P
      let J := snappedBoundary p l (outerSet T O) (shiftSite t) P'
      ∀ (hI : I.Nonempty) (hJ : J.Nonempty), ExceptionMap.Localized R w q O J →
      let E := exteriorBoxesOfPartDraw hp h2l P hI (snappedBoundary_cells hp h2l O (shiftSite t) P)
      let E' := exteriorBoxesOfPartDraw hp h2l P' hJ
        (snappedBoundary_cells hp h2l (outerSet T O) (shiftSite t) P')
      let s := E.noRead 1 ((realWaveSectorLift_nsq f).trans hf)
      let r := E'.noRead 1 ((realWaveSectorLift_nsq g).trans hg)
      let Q := fun z => crudeQ2D ς ζ R kc P I (cube q z) f
      let B := cubeB (readMeasure I 1 ∅ ↥E.family) s.mass K θ q I s.pair
      let H := hotCubes .d2 q R O Q B
      (∀ i, Integrable (hotCost s K l q kc ς ζ θ μ (SpinGrid.spin w i) H E.family)
        (readMeasure I 1 ∅ ↥E.family)) →
      (SpinGrid.law w).mean (fun i => ∫ ω, hotCost s K l q kc ς ζ θ μ (SpinGrid.spin w i) H
          E.family ω ∂readMeasure I 1 ∅ ↥E.family) ≤
        (∑ z ∈ H, hotAreaPrice s K q θ z) + ∑ z ∈ surfaceCubes .d2 q O \ H, coldPrice s K q θ b z →
      (SpinGrid.law w).mean (fun i => ∫ ω, sideWideCost r I J R w ς ζ μ (freeRate .d2 l) kc
          (SpinGrid.spin w i) (r.nonfull K θ) (r.mNonfull K θ) E'.family ω
          ∂readMeasure J 1 ∅ ↥E'.family) ≤
        R ^ 2 * (∫ ω, sideWideStrip r R ζ ς kc ω ∂readMeasure J 1 ∅ ↥E'.family) +
          ∑ z ∈ surfaceCubes .d2 q O, coldPrice r K q θ b z →
      ∃ Ξ : Output .d2 L, nsq Ξ = 1 ∧
        surfaceEnergy .d2 R μ Finset.univ Ξ ≤
          surfaceEnergy .d2 R μ I f + surfaceEnergy .d2 R μ J g +
          (areaCost .d2 M * ((q : ℝ) / R) * (H.card : ℝ) +
            R ^ 2 * (2 * nearConst .d2 * ∑ z ∈ coldCubes .d2 q R O Q B, Q z) +
            ((∑ z ∈ H, hotAreaPrice s K q θ z) +
              ∑ z ∈ surfaceCubes .d2 q O \ H, coldPrice s K q θ b z)) +
          (∑ z ∈ surfaceCubes .d2 q O, (R ^ 2 * crudeQ2D ς ζ R kc P' J (cube q z) g +
            coldPrice r K q θ b z)) +
          bulkError R μ I J + wallCost R I J := by
  obtain ⟨R₀, hR₀, hmain⟩ := wide_modified_energy M
  refine ⟨R₀, hR₀, ?_⟩
  intro L q p l kc T _ _ R w ς ζ θ b μ hR hμM hμ A hζ hR2 hz hz5 hp h2l h14 h8 hd h2q hcol hRL
    hwR hwL hgap S hS K f g hf hg t P P' O I J hI hJ hloc E E' s r Q B H hint hFm hGm
  have hr : 0 < R := by linarith
  have hw : 24 ≤ w := A.hw
  have hqL : q ≤ L := by omega
  have hq : 0 < q := by exact_mod_cast (show (0 : ℝ) < q by linarith)
  have hl1 : 1 ≤ l := (validCellParams_iff_cellParams.mpr hp).l_pos
  have hsep : Separated R w I J := draw_separated hp O (shiftSite t) P P' hI hJ hr hgap
  have hwide : Wide R (2 * w) I J :=
    draw_wide hp O (shiftSite t) P P' hI hJ hr (by linarith)
  let F := fun i => ∫ ω, hotCost s K l q kc ς ζ θ μ (SpinGrid.spin w i) H E.family ω
    ∂readMeasure I 1 ∅ ↥E.family
  let G := fun i => ∫ ω, sideWideCost r I J R w ς ζ μ (freeRate .d2 l) kc (SpinGrid.spin w i)
    (r.nonfull K θ) (r.mNonfull K θ) E'.family ω ∂readMeasure J 1 ∅ ↥E'.family
  obtain ⟨i, _, hi⟩ := TruncatedPair.Law.exists_le_mean (SpinGrid.law w) (fun i => F i + G i)
  rw [Law.mean_add] at hi
  have hu := SpinGrid.spin_unit w i
  have hnear : ∀ new : Output .d2 L,
      Modification (collar A K K s r hu hwide) E.family E'.family K q H μ 0 new →
      JointHotCut.nearHops R ζ I new + JointHotCut.hops (boundary .d2 L I) new ≤
        2 * nearConst .d2 * ∑ z ∈ coldCubes .d2 q R O Q B, Q z := fun new hm =>
    collar_near_le (O := O) hp h2l P (shiftSite t) hI hf (collar A K K s r hu hwide) E.family
      E'.family K μ 0 (realWaveSectorLift_sectorMixture g) hq hd h2q hcol (shiftSite_val_lt hqL t)
      hR2 A.hζ hζ hz hz5 A.upper B hm
  obtain ⟨Ξ, _, hn, _, hE⟩ := hmain hR hμM h14 h8 hd h2q hp S hS (shiftSite t) P rfl s r A K K hu
    hwide 0 Q B _ E.family E'.family hsep zero_lt_one (realWaveSectorLift_sectorMixture f)
    (realWaveSectorLift_sectorMixture g) hz hμ hRL hwR hwL E.boxes E'.boxes E.disjoint E'.disjoint
    hnear (hint i)
  refine ⟨Ξ, hn, ?_⟩
  have hstrip : R ^ 2 * (∫ ω, sideWideStrip r R ζ ς kc ω ∂readMeasure J 1 ∅ ↥E'.family) ≤
      ∑ z ∈ surfaceCubes .d2 q O, R ^ 2 * crudeQ2D ς ζ R kc P' J (cube q z) g :=
    strip_le_surfaceCubes hp h2l P' hJ (snappedBoundary_cells hp h2l (outerSet T O) (shiftSite t) P')
      A.hς A.small hq hd hr (by nlinarith) (by linarith) hloc hg
  have hsf : surfaceEnergy .d2 R μ I s.wave = surfaceEnergy .d2 R μ I f :=
    realWaveSectorLift_surfaceEnergy R μ I f
  have hsg : surfaceEnergy .d2 R μ J r.wave = surfaceEnergy .d2 R μ J g :=
    realWaveSectorLift_surfaceEnergy R μ J g
  rw [hsf, hsg] at hE
  have hsum : F i + G i ≤ ((∑ z ∈ H, hotAreaPrice s K q θ z) +
        ∑ z ∈ surfaceCubes .d2 q O \ H, coldPrice s K q θ b z) +
      (∑ z ∈ surfaceCubes .d2 q O, R ^ 2 * crudeQ2D ς ζ R kc P' J (cube q z) g +
        ∑ z ∈ surfaceCubes .d2 q O, coldPrice r K q θ b z) :=
    hi.trans (add_le_add hFm (hGm.trans (add_le_add hstrip le_rfl)))
  rw [Finset.sum_add_distrib]
  change surfaceEnergy .d2 R μ Finset.univ Ξ ≤ surfaceEnergy .d2 R μ I f +
    surfaceEnergy .d2 R μ J g + areaCost .d2 M * ((q : ℝ) / R) * (H.card : ℝ) +
    R ^ 2 * (2 * nearConst .d2 * ∑ z ∈ coldCubes .d2 q R O Q B, Q z) + F i + G i +
    bulkError R μ I J + wallCost R I J at hE
  linarith only [hE, hsum]

end SquareTJ.Wide.Local
