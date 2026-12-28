-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideStrip2D
public import WeakExchange.GlueAverageDraw
public import WeakExchange.CellSurfacePlacement
public import WeakExchange.ExceptionMapGeometry
public import WeakExchange.CrudeApplyStripCover
public import WeakExchange.JointSnapGap
import Mathlib

/-!
# Geometry and near-surface strip of one draw (`SquareTJ.WideJoinLocalGeo2D`)

For every draw of the shift and of the two partitions, both snapped surfaces have thick exteriors, a
bounded number of planes in each cube, and collars covered by the surface cubes. The strip of a real
wave at such a surface is at most the sum of the crude prices of the surface cubes.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Local

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.CellSurface
open WeakExchange.Geometry WeakExchange.Crude
open SquareTJ SquareTJ.Statements2D SquareTJ.WideCells2D SquareTJ.WideStrip2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

local instance instDecidableEqSitesWideJoinLocalGeo2D {d : Dim} {L : ℕ} :
    DecidableEq (Sites d L) := inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L q p l : ℕ} [NeZero L] {R w : ℝ}

/-- The uniform law of the shift. Every shift has positive weight. -/
lemma uniform_shift (hq : 0 < q) :
    IsBoundedShiftLaw Dim.d2.toNat q 1 (fun _ _ => 1 / (q : ℝ)) where
  nonneg := fun _ _ => by positivity
  sum_one := fun _ => by
    have : (q : ℝ) ≠ 0 := by positivity
    simp [this]
  le_bound := fun _ _ => le_rfl

/-- What the estimates of the cells use of a region near its surface. -/
def GoodSurface (R w : ℝ) (q : ℕ) (O I : Region .d2 L) : Prop :=
  ThickBoxes .d2 q Iᶜ ∧
    (∀ t : Sites .d2 L, ∀ j : Fin Dim.d2.toNat, ((planes .d2 I (cube q t) j).card : ℝ) ≤ 24) ∧
    ExceptionMap.Localized R w q O I

lemma image_eq_map {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    (π : Law ι) (f : ι → α) :
    π.image f = π.map f := rfl

lemma placement_pos (hq : 0 < q) (O : Region .d2 L) (t : ShiftDraw .d2 q) (P : PartDraw .d2 L p l) :
    0 < (Geometry.placement p l (uniform_shift hq) O).weight
      (snappedSurface p l O (shiftToSite t) P) := by
  unfold Geometry.placement
  rw [image_eq_map]
  refine (Law.weight_map_pos_iff _ _ _).mpr ⟨(t, P), ?_, rfl⟩
  have hs : 0 < (Geometry.shiftLaw (uniform_shift hq)).weight t := by
    change 0 < shiftWeight (fun _ _ => 1 / (q : ℝ)) t
    exact Finset.prod_pos fun _ _ => by positivity
  have hc : (0 : ℝ) < Fintype.card (PartSample Dim.d2.toNat L p l) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨P⟩
  exact div_pos hs hc

/-- The first surface, for every shift and partition. -/
theorem first_surface (hp : CellParams L p l) (hq : 0 < q) (hd : q ∣ L) (hl : 8 * l ≤ q)
    (hcol : 10 * w * R + 6 * (l : ℝ) ≤ q) {S : Region .d2 L} (hS : S ⊆ corners .d2 L q)
    (t : ShiftDraw .d2 q) (P : PartDraw .d2 L p l) :
    GoodSurface R w q (S.biUnion (cube q))
      (snappedBoundary p l (S.biUnion (cube q)) (shiftSite t) P) := by
  have hv := validCellParams_iff_cellParams.mpr hp
  have h := (placement_surfaceLaw (A := 24) hv hq (Nat.le_of_dvd (NeZero.pos L) hd)
    (cornerPlaneGrid_hasMinGap (d := Dim.d2.toNat) hq hd) (by omega) hl hcol
    (cornerPlaneGrid_isBoxUnion .d2 hq hd hS) (uniform_shift hq)
    (by norm_num [Dim.toNat]) (by norm_num)).1 _ (placement_pos hq (S.biUnion (cube q)) t P)
  rw [GlueAverage.snapped_eq] at h
  exact h.2

/-- The second surface, for every gap `T`, shift and partition. -/
theorem second_surface (hp : CellParams L p l) (hq : 0 < q) (hd : q ∣ L) {T : ℕ} (hT : l ≤ T)
    (hTq : 16 * T ≤ q) (hcol : 10 * w * R + 3 * ((T + 2 * l : ℕ) : ℝ) ≤ q)
    {S : Region .d2 L} (hS : S ⊆ corners .d2 L q)
    (t : ShiftDraw .d2 q) (P : PartDraw .d2 L p l) :
    GoodSurface R w q (S.biUnion (cube q))
      (snappedBoundary p l (outerSet T (S.biUnion (cube q))) (shiftSite t) P) := by
  have hv := validCellParams_iff_cellParams.mpr hp
  have h := (secondPlacement_surfaceLaw (A := 24) hv hq (Nat.le_of_dvd (NeZero.pos L) hd)
    (cornerPlaneGrid_hasMinGap (d := Dim.d2.toNat) hq hd) (by omega) hT hTq hcol
    (cornerPlaneGrid_isBoxUnion .d2 hq hd hS) (uniform_shift hq)
    (by norm_num [Dim.toNat]) (by norm_num)).1.1 _
    (by
      rw [secondPlacement_eq_placement_outerSet]
      exact placement_pos hq (outerSet T (S.biUnion (cube q))) t P)
  rw [GlueAverage.snapped_eq] at h
  exact h.2

/-- Both surfaces are separated by the gap. -/
theorem draw_separated (hp : CellParams L p l) (O : Region .d2 L) (v : Sites .d2 L)
    (P P' : PartDraw .d2 L p l) {T : ℕ}
    (hI : (snappedBoundary p l O v P).Nonempty)
    (hJ : (snappedBoundary p l (outerSet T O) v P').Nonempty)
    (hR : 0 < R) (hg : 8 * w * R + 4 * R + 4 * l ≤ T + (3 : ℝ)) :
    Separated R w (snappedBoundary p l O v P) (snappedBoundary p l (outerSet T O) v P') := by
  have hv := validCellParams_iff_cellParams.mpr hp
  have h := snapped_separated (w := w) hv O v P P'
    (by rwa [GlueAverage.snapped_eq]) (by rwa [secondSurface, GlueAverage.snapped_eq]) hR hg
  rwa [secondSurface, GlueAverage.snapped_eq, GlueAverage.snapped_eq] at h

theorem draw_wide (hp : CellParams L p l) (O : Region .d2 L) (v : Sites .d2 L)
    (P P' : PartDraw .d2 L p l) {T : ℕ}
    (hI : (snappedBoundary p l O v P).Nonempty)
    (hJ : (snappedBoundary p l (outerSet T O) v P').Nonempty)
    (hR : 0 < R) (hg : 8 * w * R + 4 * l ≤ T + (3 : ℝ)) :
    Wide R (2 * w) (snappedBoundary p l O v P) (snappedBoundary p l (outerSet T O) v P') := by
  have hv := validCellParams_iff_cellParams.mpr hp
  have h := snapped_wide (w := 2 * w) hv O v P P'
    (by rwa [GlueAverage.snapped_eq]) (by rwa [secondSurface, GlueAverage.snapped_eq]) hR
    (by linarith)
  rwa [secondSurface, GlueAverage.snapped_eq, GlueAverage.snapped_eq] at h

section Strip

variable [NeZero p] {ς ζ : ℝ} {kc : ℕ} {O J : Region .d2 L}

/-- Outside the surface cubes there is neither a strip bond nor a surface bond. -/
lemma strip_bonds_empty (hq : 0 < q) (hd : q ∣ L) (hR : 0 < R) (hwR : 1 ≤ 10 * w * R)
    (hz : 4 * ζ ≤ 10 * w) (hloc : ExceptionMap.Localized R w q O J) (hJ : J.Nonempty)
    {z : Sites .d2 L} (hzc : z ∈ corners .d2 L q) (hn : z ∉ surfaceCubes .d2 q O) :
    nearSurfaceBonds .d2 L J (cube q z) (4 * ζ * R) = ∅ ∧
      boundaryBondsIn .d2 L J (cube q z) = ∅ := by
  have hsub : surfaceCubes .d2 q O ⊆ corners .d2 L q := Finset.filter_subset _ _
  have hsame : ∀ a ∈ surfaceCubes .d2 q O, ∀ x, x ∈ cube q a → x ∈ cube q z → False := by
    intro a ha x hxa hxz
    by_cases h : a = z
    · exact hn (h ▸ ha)
    · exact Finset.disjoint_left.mp
        (GluePrice.corners_cube_pairwiseDisjoint hq hd (hsub ha) hzc h) hxa hxz
  constructor
  · refine Finset.eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨hb, hx⟩ := Finset.mem_filter.mp he
    obtain ⟨hxz, h1, h2⟩ := mem_crudeLayer_iff.mp hx
    obtain ⟨a, ha, hea, _⟩ := CrudeApply.Strip.covered_start (W := J) (w := w) (ζ := ζ) hq hd hR hz
      hloc e (Finset.mem_filter.mpr ⟨hb, mem_crudeLayer_iff.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩) hJ
    exact hsame a ha _ hea hxz
  · refine Finset.eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨hb, hxz⟩ := Finset.mem_filter.mp he
    obtain ⟨a, ha, hea, _⟩ := CrudeApply.Strip.covered_edge (W := J) (w := w) hq hd hR hwR hloc e hb
    exact hsame a ha _ hea hxz

/-- The strip of a real wave is at most the sum of the crude prices of the surface cubes. -/
theorem strip_le_surfaceCubes (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l)
    (hJ_ne : J.Nonempty) (hJ_cells : ∀ C : CellIndex .d2 p, partCell P C ⊆ J ∨ partCell P C ⊆ Jᶜ)
    (hς : 0 < ς) (hς1 : ς < 1) (hq : 0 < q) (hd : q ∣ L) (hR : 0 < R) (hwR : 1 ≤ 10 * w * R)
    (hz : 4 * ζ ≤ 10 * w) (hloc : ExceptionMap.Localized R w q O J)
    {f : Wave .d2 L} (hf : nsq f = 1) :
    R ^ 2 * (∫ ω, sideWideStrip ((exteriorBoxesOfPartDraw hp h2l P hJ_ne hJ_cells).noRead 1
          ((realWaveSectorLift_nsq f).trans hf)) R ζ ς kc ω
        ∂(readMeasure J 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hJ_ne hJ_cells).family)) ≤
      ∑ Q ∈ surfaceCubes .d2 q O, R ^ 2 * crudeQ2D ς ζ R kc P J (cube q Q) f := by
  have h0 := wide_strip_le_crudeQ2D (R := R) (ζ := ζ) hp h2l P hJ_ne hJ_cells hς hς1 kc hf
  rw [crudeQ2D_i_univ_eq_sum_corners hq hd, crudeQ2D_ii_univ_eq_sum_corners hq hd,
    ← Finset.sum_add_distrib] at h0
  have hsub : surfaceCubes .d2 q O ⊆ corners .d2 L q := Finset.filter_subset _ _
  have hz0 : ∑ Q ∈ corners .d2 L q, (crudeQ2D_i ς ζ R kc P J (cube q Q) f +
        crudeQ2D_ii ς ζ R kc P J (cube q Q) f) =
      ∑ Q ∈ surfaceCubes .d2 q O, (crudeQ2D_i ς ζ R kc P J (cube q Q) f +
        crudeQ2D_ii ς ζ R kc P J (cube q Q) f) := by
    refine (Finset.sum_subset hsub fun Q hQ hn => ?_).symm
    obtain ⟨h1, h2⟩ := strip_bonds_empty hq hd hR hwR hz hloc hJ_ne hQ hn
    simp [crudeQ2D_i, crudeQ2D_ii, h1, h2]
  rw [hz0] at h0
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (h0.trans (Finset.sum_le_sum fun Q _ => ?_)) (sq_nonneg R)
  unfold crudeQ2D
  have h3 : 0 ≤ crudeQ2D_iii ζ R J (cube q Q) f :=
    div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (sq_nonneg _)
  linarith

end Strip

end SquareTJ.Wide.Local
