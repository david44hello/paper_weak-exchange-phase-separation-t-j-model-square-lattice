-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Prop61FrameSum
public import WeakExchange.CellSurfacePlacement
public import WeakExchange.GlueAverageSupport
import Mathlib

/-!
# Geometry of the two snapped surfaces and the strip statement for the second one
(`SquareTJ.Prop61FrameHits`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.CellSurface
open WeakExchange.GlueAverage WeakExchange.Geometry
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

local instance instDecidableEqSitesFrameHits {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L] {R w : ℝ} {p l q : ℕ}

/-- A cell is active at the first surface with probability at most `160 w / s₁`. -/
lemma hit_first (hq : 2 ≤ q) (hp : CellParams L p l) (D : Grid .d2 L q) (hR : 0 < R)
    (hw : 1 ≤ w) (hl : (l : ℝ) ≤ R) (K : Cells .d2 L R w) {S : Region .d2 L}
    (hS : S ⊆ corners .d2 L q) (P : PartDraw .d2 L p l) (Q z : Sites .d2 L) :
    (shifts hq).mean (fun t =>
      if (snappedBoundary p l (S.biUnion (cube q)) (shiftSite t) P).Nonempty ∧
        z ∈ HotCubes.cubeActiveCells K q
          (snappedBoundary p l (S.biUnion (cube q)) (shiftSite t) P) Q then (1 : ℝ) else 0) ≤
      160 * w / ((q : ℝ) / R) := by
  have h := ReadingMatch.shiftLaw_prob_mem_cubeActiveCells_le
    (validCellParams_iff_cellParams.mpr hp) D hR (by linarith : 0 ≤ w) K hS
    (quarticIsBoundedShiftLaw Dim.d2.toNat hq) P Q z
  dsimp only at h
  simp only [snapped_eq] at h
  refine le_trans h (div_le_div_of_nonneg_right ?_ (by positivity))
  have h1 : 4 * (l : ℝ) / R ≤ 4 := (div_le_iff₀ hR).mpr (by linarith)
  simp only [Dim.toNat, Nat.cast_ofNat]
  linarith

/-- The same bound for the second surface. -/
lemma hit_second {T : ℕ} (hq : 2 ≤ q) (hp : CellParams L p l) (D : Grid .d2 L q) (hR : 0 < R)
    (hw : 1 ≤ w) (hl : (l : ℝ) ≤ R) (hT : (T : ℝ) ≤ 11 * w * R) (K : Cells .d2 L R w)
    {S : Region .d2 L} (hS : S ⊆ corners .d2 L q) (P : PartDraw .d2 L p l) (Q z : Sites .d2 L) :
    (shifts hq).mean (fun t =>
      if (snappedBoundary p l (Geometry.outerSet T (S.biUnion (cube q))) (shiftSite t) P).Nonempty ∧
        z ∈ HotCubes.cubeActiveCells K q
          (snappedBoundary p l (Geometry.outerSet T (S.biUnion (cube q))) (shiftSite t) P) Q
        then (1 : ℝ) else 0) ≤ 160 * w / ((q : ℝ) / R) := by
  have h := SecondCrude.BV.prob_active (validCellParams_iff_cellParams.mpr hp) D hR hw hl hT K hS
    (quarticIsBoundedShiftLaw Dim.d2.toNat hq) P Q z
  dsimp only [secondSurface] at h
  simp only [snapped_eq] at h
  refine le_trans h (div_le_div_of_nonneg_right ?_ (by positivity))
  simp only [Dim.toNat, Nat.cast_ofNat]
  linarith

/-- Thickness and plane count of the first surface on the support of the shifts. -/
lemma first_shape [NeZero p] {A : ℝ} (hq : 2 ≤ q) {O : Region .d2 L}
    (hsurf : SurfaceLaw .d2 R w A q O (Exterior.law hq p l O)) (t : ShiftDraw .d2 q)
    (P : PartDraw .d2 L p l) (ht : 0 < (shifts hq).weight t) :
    ThickBoxes .d2 q (snappedBoundary p l O (shiftSite t) P)ᶜ ∧
      ∀ z : Sites .d2 L, ∀ j, ((planes .d2 (snappedBoundary p l O (shiftSite t) P)
        (cube q z) j).card : ℝ) ≤ A := by
  have hpos : 0 < (Exterior.law hq p l O).weight (snappedBoundary p l O (shiftSite t) P) := by
    unfold Exterior.law section8Law
    refine (Law.weight_map_pos_iff _ _ _).mpr ⟨(t, P), ?_, rfl⟩
    exact div_pos ht (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨_, h2, h3, _⟩ := hsurf.1 _ hpos
  exact ⟨h2, h3⟩

/-- Thickness of the complement of the second surface on the support of the shifts. -/
lemma second_shape [NeZero p] {T : ℕ} (hq : 2 ≤ q) (hp : CellParams L p l) (hd : q ∣ L)
    (hlT : l ≤ T) (hTq : 16 * T ≤ q)
    (hcol : 10 * w * R + 3 * ((T + 2 * l : ℕ) : ℝ) ≤ (q : ℝ)) {S : Region .d2 L}
    (hS : S ⊆ corners .d2 L q) (t : ShiftDraw .d2 q) (P : PartDraw .d2 L p l)
    (ht : 0 < (shifts hq).weight t) :
    ThickBoxes .d2 q
      (snappedBoundary p l (Geometry.outerSet T (S.biUnion (cube q))) (shiftSite t) P)ᶜ := by
  have hq0 : 0 < q := by omega
  have h := (secondPlacement_surfaceLaw (validCellParams_iff_cellParams.mpr hp) hq0
    (Nat.le_of_dvd (NeZero.pos L) hd) (cornerPlaneGrid_hasMinGap (d := Dim.d2.toNat) hq0 hd)
    (by omega) hlT hTq hcol (cornerPlaneGrid_isBoxUnion .d2 hq0 hd hS)
    (quarticIsBoundedShiftLaw Dim.d2.toNat hq)
    (by simp only [Dim.toNat]; norm_num : 8 * (Dim.d2.toNat : ℝ) ≤ 24) (by norm_num)).1
  have hpos : 0 < (secondPlacement p l T (quarticIsBoundedShiftLaw Dim.d2.toNat hq)
      (S.biUnion (cube q))).weight
        (snappedBoundary p l (Geometry.outerSet T (S.biUnion (cube q))) (shiftSite t) P) := by
    unfold secondPlacement
    refine (Law.weight_map_pos_iff ((shiftLaw (quarticIsBoundedShiftLaw Dim.d2.toNat hq)).withUniform
      (PartSample Dim.d2.toNat L p l)) _ _).mpr ⟨(t, P), ?_, (snapped_eq _ _ _)⟩
    exact div_pos ht (Nat.cast_pos.mpr Fintype.card_pos)
  exact (h.1 _ hpos).2.1

/-- **Strip mean on the second surface.** If the translation mean of the strip price is at most `M`
for the snapped surfaces of all unions of `q`-cubes and all cubes, then it is at most `G M` for the
snapped surfaces of the outer sets `outerSet T O`, for an absolute number `G`. Here `T` is a
multiple of the dyadic length `2 ^ kc`. This is a statement about local shapes and translations:
near a cube the outer set is a translate of a union of cubes, and the far labels integrate out. -/
def SecondStrip2D : Prop :=
  ∃ G : ℝ, 0 < G ∧
    ∀ (ς ζ R : ℝ) (L : ℕ) [NeZero L] (q p l kc T : ℕ) [NeZero p] (hq : 2 ≤ q),
      0 < ς → ς ≤ 1 / 4 → 0 < ζ → ζ ≤ 1 / 100 → 2 ≤ R → CellParams L p l → (l : ℝ) ≤ R →
      q ∣ L → 2 * q < L → 1000 * R ≤ (q : ℝ) → 10 * R ≤ (T : ℝ) → 16 * T ≤ q → 2 ^ kc ∣ T → 2 ^ kc ∣ q →
      ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ) → ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R →
      1 ≤ ζ * R → (Nat.ceil ((R / ζ) ^ ((1 : ℝ) / 2)) : ℝ) ≤ ς * ζ * R →
      ∀ (Φ : Wave .d2 L), nsq Φ = 1 → ∀ M : ℝ, 0 ≤ M →
      (∀ S' ⊆ corners .d2 L q, ∀ Q' ∈ corners .d2 L q,
        (Outside.unifSiteLaw .d2 L).mean (fun a => (section8JointLaw2D hq p l).mean fun s =>
          R ^ 2 * crudeQ2D ς ζ R kc s.2 (snappedBoundary p l (S'.biUnion (cube q)) (shiftSite s.1) s.2)
            (cube q Q') (translateWave a Φ)) ≤ M) →
      ∀ S ⊆ corners .d2 L q, ∀ Q ∈ corners .d2 L q,
        (Outside.unifSiteLaw .d2 L).mean (fun a => (section8JointLaw2D hq p l).mean fun s =>
          R ^ 2 * crudeQ2D ς ζ R kc s.2 (snappedBoundary p l
            (Geometry.outerSet T (S.biUnion (cube q))) (shiftSite s.1) s.2)
            (cube q Q) (translateWave a Φ)) ≤ G * M

end SquareTJ.Prop61Frame
