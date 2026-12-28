-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyReturn
public import WeakExchange.AngleMeanSurfaceProb
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.SecondCrude

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open Crude Whitney Reading WeakExchange.Geometry CrudeApply

variable {d : Dim} {L m q l h T : ℕ} [NeZero L] {M R : ℝ}

/-- The second grid has two offsets of each original plane. -/
def geometryConstant (d : Dim) (M : ℝ) := 2048 * (d.toNat : ℝ) * M / 11

/-- The Section 8 law on the second surface, now with walls between the
actual sets used as exchange boxes. This also retains the near-wall bound. -/
theorem second_law (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d.toNat L} (hgap : G.HasMinGap h)
    (hqh : q ≤ 2*h) (hlT : l ≤ T) (hTq : 16*T ≤ q)
    {O : Region d L} (hO : G.IsBoxUnion O)
    {p : Fin d.toNat → Fin q → ℝ} (hw : IsBoundedShiftLaw d.toNat q M p)
    (hR : 0 < R) :
    WeakExchange.AngleMean.AngleSurfaceCellLaw d (draw L m l hw)
      (fun a => secondSurface m l T O (shiftToSite a.1) a.2)
      (fun a => cross (boxAt hp a.2)) (geometryConstant d M) ((q:ℝ)/R) R l := by
  have law := WeakExchange.AngleMean.secondSurface_angleSurfaceCellLaw
    hp hq hqL hgap hqh hlT hTq hO hw (div_pos (Nat.cast_pos.mpr hq) hR) hR
    (div_mul_cancel₀ (q:ℝ) hR.ne').le
  refine ⟨⟨law.C_geo_nonneg,fun _ _ _ _ he => Ne.symm he,law.layer_prob,?_⟩,?_⟩
  · intro x y ha r hr
    simpa only [cross_iff hp _ ha, WeakExchange.AngleMean.partCellMap_ne_iff_isWallBond hp _ ha]
      using! law.wall_prob x y ha r hr
  · intro x y z ha r hr hy hz
    simpa only [cross_iff hp _ ha, WeakExchange.AngleMean.partCellMap_ne_iff_isWallBond hp _ ha]
      using! law.near_wall_prob x y z ha r hr hy hz

/-- The coefficient of the Section 11 bound is independent of the exchange
reading parameter. That parameter enters only in the error term below. -/
def coefficient (M Cang ς : ℝ) : ℝ :=
  crudeConst .d3 (constants .d3 (geometryConstant .d3 M) Cang 0) ς

def errorTerm (ζ R τ : ℝ) (l : ℕ) : ℝ :=
  ζ + (1 + readBondConst .d3 1 τ) * crudeErr .d3 R l

variable {G : PlaneGrid Dim.d3.toNat L} {O : Region .d3 L}
    {p : Fin Dim.d3.toNat → Fin q → ℝ} {z : Sites .d3 L} {ς ζ τ Cang : ℝ}
    {κ : Type} [Fintype κ] {ψ : CrudeApply.State .d3 L κ}

/-- Proposition 11.1 at a fixed input state on the second side. Both the
coherent labels and the exchange readings use the exterior of the snapped
outer set. The shift and cell partition are the same in all three terms. -/
theorem grid_cube (hp : ValidCellParams L m l)
    (hgap : G.HasMinGap h) (hqh : q ≤ 2*h) (hlT : l ≤ T) (hTq : 16*T ≤ q)
    (hO : G.IsBoxUnion O) (hw : IsBoundedShiftLaw Dim.d3.toNat q M p)
    (ha : 0 ≤ Cang) (hτ : 0 < τ)
    (hq : 0 < q) (hqL : q ∣ L) (hz : z ∈ corners .d3 L q)
    (hς : 0 < ς) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1) (hzq : ζ * R ≤ (q:ℝ))
    (hR : 3 ≤ R) (hl : 5 ≤ l) (hcut : 1 ≤ ς * ζ * R)
    (hd : 2 ^ dyadicCutoff ς ζ R ∣ L)
    (hlR : sigmaRadius .d3 * (l:ℝ) + 2 ≤ 1/2 * ζ * R)
    (hL : 96 * (3*l) + 8*l + 6 < L)
    (hang : CrudeApply.AngleMean (draw L m l hw) (inside (outerSet T O))
      (fun a => boxAt hp a.2) (boxes (outerSet T O)) (boxes (outerSet T O))
      (cube q z) Cang ς ζ ((q:ℝ)/R) R (dyadicCutoff ς ζ R) l τ ψ) :
    (draw L m l hw).mean (price hp (outerSet T O) z ς ζ R τ ψ) ≤
      coefficient M Cang ς / ((q:ℝ)/R) * errorTerm ζ R τ l *
        (R^2 * kinetic .d3 (enlarged .d3 L q z) ψ +
          occupation .d3 (enlarged .d3 L q z) ψ) := by
  have hgeo := second_law hp hq (Nat.le_of_dvd (NeZero.pos L) hqL) hgap hqh hlT hTq
    hO hw (by linarith : 0 < R)
  exact gridCube ha hτ hq hqL hz hς hpath hζ hζ' hzq hR hl hcut hd hlR hL
    (fun a _ => exterior hp (outerSet T O) a)
    (fun a _ => partition hp a.2 (by omega) _) (fun a _ => spacing hp a.2 (by omega))
    (fun a _ => boxes_disjoint (outerSet T O) a hp)
    (fun a _ => boxes_size (outerSet T O) a hp) hgeo.toSurfaceCellLaw hang

end WeakExchange.SecondCrude
