-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SurfaceGeometryCoord
import Mathlib

/-!
# Random cells, wall bonds, and snapped surfaces on `Fin d → ZMod L`

This module lifts the one-coordinate jittered periodic intervals on `ZMod L`
to `Site d L = Fin d → ZMod L`:
* explicit finite uniform product sample spaces `PartSample d L m l`,
  `ShiftSample d q`, and `SurfaceSample d L q m l`;
* random `d`-dimensional cells `cell L m l ω J` partitioning `Site d L` with
  sides in `[l, 2 l]`, and translation invariance of the cell partition law;
* wall bonds `IsWallBond` and bond-cutting hyperplanes `CutsBond`;
* coordinate plane grids `PlaneGrid d L` (including the `q`-grid `cornerPlaneGrid`
  matching `WeakExchange.corners` and `WeakExchange.cube`), the snapped random
  surface `snappedSurface` (`I`), and the second surface `secondSurface` (`I'`);
* Lemma 8.1(a) and Lemma 8.1(b) for both `I` and `I'`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Geometry

open HubbardCoexistence HubbardFerro HubbardSurface

/-! ## Periodic boxes on `Site d L` and 1D torus distance -/

/-- One-coordinate periodic distance on `ZMod L`. -/
def circleDist {L : ℕ} (x y : ZMod L) : ℕ :=
  min (x - y).val (L - (x - y).val)

lemma circleDist_comm {L : ℕ} [NeZero L] (x y : ZMod L) :
    circleDist x y = circleDist y x := by
  unfold circleDist
  by_cases hxy : x = y
  · simp [hxy]
  · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    let _ : NeZero (x - y) := ⟨hne⟩
    have hneg : (y - x).val = L - (x - y).val := by
      have : y - x = -(x - y) := by abel
      rw [this, ZMod.val_neg_of_ne_zero]
    have hlt : (x - y).val < L := ZMod.val_lt _
    have hsub : L - (L - (x - y).val) = (x - y).val := by omega
    rw [hneg, hsub, min_comm]

lemma circleDist_self {L : ℕ} (x : ZMod L) : circleDist x x = 0 := by
  simp [circleDist]

lemma circleDist_shift {L : ℕ} (x y t : ZMod L) :
    circleDist (x + t) (y + t) = circleDist x y := by
  unfold circleDist
  have : (x + t) - (y + t) = x - y := by abel
  rw [this]

lemma torusMaxDist_le_iff {d L : ℕ} (x y : Site d L) (r : ℕ) :
    torusMaxDist x y ≤ r ↔ ∀ i : Fin d, circleDist (x i) (y i) ≤ r := by
  unfold torusMaxDist circleDist
  simp [Finset.sup_le_iff]

lemma torusMaxDist_self {d L : ℕ} (x : Site d L) : torusMaxDist x x = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [torusMaxDist_le_iff]
  intro i
  simp [circleDist_self]

lemma torusMaxDist_comm {d L : ℕ} [NeZero L] (x y : Site d L) :
    torusMaxDist x y = torusMaxDist y x := by
  unfold torusMaxDist
  refine Finset.sup_congr rfl fun i _ => ?_
  exact circleDist_comm (x i) (y i)

lemma torusMaxDist_shift {d L : ℕ} (x y v : Site d L) :
    torusMaxDist (x + v) (y + v) = torusMaxDist x y := by
  unfold torusMaxDist
  refine Finset.sup_congr rfl fun i _ => ?_
  exact circleDist_shift (x i) (y i) (v i)

/-- A half-open periodic rectangular box `∏_i [corner i, corner i + side i)` on `Site d L`. -/
structure TorusBox (d L : ℕ) where
  corner : Site d L
  side : Fin d → ℕ
  deriving DecidableEq

/-- Sites belonging to `B : TorusBox d L`. -/
def TorusBox.sites {d L : ℕ} [NeZero L] (B : TorusBox d L) : Finset (Site d L) :=
  Finset.univ.filter fun x => ∀ i : Fin d, (x i - B.corner i).val < B.side i

lemma TorusBox.mem_sites_iff {d L : ℕ} [NeZero L] (B : TorusBox d L) (x : Site d L) :
    x ∈ B.sites ↔ ∀ i : Fin d, x i ∈ torusIco (B.corner i) (B.side i) := by
  simp [TorusBox.sites]

lemma TorusBox.sites_eq_piFinset {d L : ℕ} [NeZero L] (B : TorusBox d L) :
    B.sites = Fintype.piFinset (fun i : Fin d => torusIco (B.corner i) (B.side i)) := by
  ext x
  simp [TorusBox.mem_sites_iff, Fintype.mem_piFinset]

lemma TorusBox.card_sites {d L : ℕ} [NeZero L] (B : TorusBox d L)
    (hside : ∀ i : Fin d, B.side i ≤ L) :
    B.sites.card = ∏ i : Fin d, B.side i := by
  rw [B.sites_eq_piFinset, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact card_torusIco (B.corner i) (hside i)

/-- `WeakExchange.cube q z` is a `TorusBox` with all sides equal to `q`. -/
lemma cube_eq_torusBox_sites {d L : ℕ} [NeZero L] (q : ℕ) (z : Site d L) :
    cube q z = (TorusBox.mk z (fun _ => q)).sites := rfl

/-! ## Product sample spaces and induced random cells on `Site d L` -/

/-- Explicit finite uniform sample space for the `d`-dimensional random partition `𝒫`. -/
abbrev PartSample (d L m l : ℕ) : Type :=
  Fin d → CoordSample L m l

/-- Explicit finite uniform sample space for lattice shifts `τ ∈ [0, q)^d`. -/
abbrev ShiftSample (d q : ℕ) : Type :=
  Fin d → Fin q

/-- Explicit finite uniform joint sample space for `(τ, 𝒫)`. -/
abbrev SurfaceSample (d L q m l : ℕ) : Type :=
  ShiftSample d q × PartSample d L m l

/-- Index of a random cell `D` of `𝒫` on `Site d L`. -/
abbrev CellIdx (d m : ℕ) : Type :=
  Fin d → Fin m

/-- Lattice site corresponding to a shift `τ : ShiftSample d q`. -/
def shiftToSite {d L q : ℕ} (τ : ShiftSample d q) : Site d L :=
  fun i => ((τ i).val : ZMod L)

/-- Base corner of the `J`-th random cell of `ω`. -/
def cellCorner {d : ℕ} (L m l : ℕ) (ω : PartSample d L m l) (J : CellIdx d m) : Site d L :=
  fun i => coordEnd L m l (ω i) (J i)

/-- Side lengths of the `J`-th random cell of `ω`. -/
def cellSide {d : ℕ} (L m l : ℕ) (ω : PartSample d L m l) (J : CellIdx d m) : Fin d → ℕ :=
  fun i => coordLen L m l (ω i).1 (J i)

/-- The `J`-th random cell of `ω` as a `TorusBox`. -/
def cellBox {d : ℕ} (L m l : ℕ) (ω : PartSample d L m l) (J : CellIdx d m) : TorusBox d L :=
  ⟨cellCorner L m l ω J, cellSide L m l ω J⟩

/-- The `J`-th random cell `D` of `ω` as a `Finset (Site d L)`. -/
def cell {d : ℕ} (L m l : ℕ) [NeZero L] (ω : PartSample d L m l) (J : CellIdx d m) :
    Finset (Site d L) :=
  (cellBox L m l ω J).sites

lemma mem_cell_iff {d L m l : ℕ} [NeZero L] (ω : PartSample d L m l)
    (J : CellIdx d m) (x : Site d L) :
    x ∈ cell L m l ω J ↔ ∀ i : Fin d, x i ∈ coordCell L m l (ω i) (J i) := by
  simp [cell, cellBox, cellCorner, cellSide, TorusBox.mem_sites_iff, coordCell]

lemma cellSide_bounds {d L m l : ℕ} (hp : ValidCellParams L m l)
    (ω : PartSample d L m l) (J : CellIdx d m) (i : Fin d) :
    l ≤ cellSide L m l ω J i ∧ cellSide L m l ω J i ≤ 2 * l :=
  coordLen_bounds hp (ω i).1 (J i)

lemma card_cell {d L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (ω : PartSample d L m l) (J : CellIdx d m) :
    (cell L m l ω J).card = ∏ i : Fin d, coordLen L m l (ω i).1 (J i) := by
  unfold cell cellBox
  refine TorusBox.card_sites _ fun i => ?_
  dsimp [cellSide]
  rw [← planeGap_coordEnds hp (ω i) (J i)]
  exact planeGap_le_L _ _ _

lemma card_cell_bounds {d L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (ω : PartSample d L m l) (J : CellIdx d m) :
    l ^ d ≤ (cell L m l ω J).card ∧ (cell L m l ω J).card ≤ (2 * l) ^ d := by
  rw [card_cell hp ω J]
  constructor
  · calc
      l ^ d = ∏ _i : Fin d, l := by simp
      _ ≤ ∏ i : Fin d, coordLen L m l (ω i).1 (J i) := by
        gcongr with i _
        exact (coordLen_bounds hp (ω i).1 (J i)).1
  · calc
      ∏ i : Fin d, coordLen L m l (ω i).1 (J i) ≤ ∏ _i : Fin d, (2 * l) := by
        gcongr with i _
        exact (coordLen_bounds hp (ω i).1 (J i)).2
      _ = (2 * l) ^ d := by simp

lemma cellCorner_mem_cell {d L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (ω : PartSample d L m l) (J : CellIdx d m) :
    cellCorner L m l ω J ∈ cell L m l ω J := by
  rw [mem_cell_iff]
  intro i
  exact self_mem_torusIco _ (hp.l_pos.trans (coordLen_bounds hp (ω i).1 (J i)).1)

lemma cell_pairwiseDisjoint {d L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (ω : PartSample d L m l) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (CellIdx d m))) (cell L m l ω) := by
  intro J₁ _ J₂ _ hne
  change Disjoint (cell L m l ω J₁) (cell L m l ω J₂)
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  funext i
  by_contra hi
  exact Finset.disjoint_left.mp
    (coordCell_pairwiseDisjoint hp (ω i) (Finset.mem_univ _) (Finset.mem_univ _) hi)
    ((mem_cell_iff ω J₁ x).mp hx₁ i) ((mem_cell_iff ω J₂ x).mp hx₂ i)

lemma biUnion_cell {d L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (ω : PartSample d L m l) :
    Finset.univ.biUnion (cell L m l ω) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  have h (i : Fin d) : ∃ j : Fin m, x i ∈ coordCell L m l (ω i) j := by
    have hx : x i ∈ Finset.univ.biUnion (coordCell L m l (ω i)) := by
      rw [biUnion_coordCell hp (ω i)]; exact Finset.mem_univ _
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    exact ⟨j, hj⟩
  choose J hJ using h
  exact ⟨J, (mem_cell_iff ω J x).mpr hJ⟩

/-- Translation of `PartSample` by a torus vector `v : Site d L`. -/
def shiftPartSample {d L m l : ℕ} (v : Site d L) :
    PartSample d L m l ≃ PartSample d L m l :=
  Equiv.piCongrRight fun i => shiftCoordSample (v i)

lemma cell_shiftPartSample {d L m l : ℕ} [NeZero L] (v : Site d L)
    (ω : PartSample d L m l) (J : CellIdx d m) :
    cell L m l (shiftPartSample v ω) J = (cell L m l ω J).image (· + v) := by
  ext x
  have hshift_apply : ∀ i : Fin d, (shiftPartSample v ω) i = shiftCoordSample (v i) (ω i) :=
    fun _ => rfl
  simp only [mem_cell_iff, hshift_apply, coordCell_shiftCoordSample, Finset.mem_image]
  constructor
  · intro hx
    refine ⟨x - v, fun i => ?_, by abel⟩
    obtain ⟨y, hy, hyx⟩ := hx i
    have : x i - v i = y := by
      have h' : y + v i - v i = x i - v i := congrArg (· - v i) hyx
      simpa using h'.symm
    simp only [Pi.sub_apply]
    rwa [this]
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨y i, hy i, rfl⟩

lemma uniformProb_shiftPartSample {d L m l : ℕ} [NeZero L] (v : Site d L)
    (P : PartSample d L m l → Prop) [DecidablePred P] :
    uniformProb (PartSample d L m l) (fun ω => P (shiftPartSample v ω)) =
      uniformProb (PartSample d L m l) P := by
  unfold uniformProb
  congr 2
  have heq : (Finset.univ.filter fun ω => P (shiftPartSample v ω)).image (shiftPartSample v) =
      Finset.univ.filter P := by
    ext ω
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ω', hP, rfl⟩; exact hP
    · intro hP; exact ⟨(shiftPartSample v).symm ω, by simpa using hP, by simp⟩
  rw [← heq, Finset.card_image_of_injective _ (shiftPartSample v).injective]

/-! ## Wall bonds and bond-cutting hyperplanes -/

/-- The hyperplane in coordinate `i` between `p - 1` and `p` cuts the bond `(z, z')`. -/
def CutsBond {d L : ℕ} (i : Fin d) (p : ZMod L) (z z' : Site d L) : Prop :=
  (z' = z + Pi.single i 1 ∧ z' i = p) ∨ (z = z' + Pi.single i 1 ∧ z i = p)

instance instDecidableCutsBond {d L : ℕ} (i : Fin d) (p : ZMod L) (z z' : Site d L) :
    Decidable (CutsBond i p z z') := by
  unfold CutsBond; infer_instance

/-- A nearest-neighbor bond `(z, z')` connecting two different cells of `ω`. -/
def IsWallBond {d L m l : ℕ} [NeZero L] (ω : PartSample d L m l) (z z' : Site d L) : Prop :=
  (torusGraph d L).Adj z z' ∧ ¬∃ J : CellIdx d m, z ∈ cell L m l ω J ∧ z' ∈ cell L m l ω J

instance instDecidableIsWallBond {d L m l : ℕ} [NeZero L]
    (ω : PartSample d L m l) (z z' : Site d L) : Decidable (IsWallBond ω z z') := by
  unfold IsWallBond; infer_instance

lemma ValidCellParams.three_le_L {L m l : ℕ} (hp : ValidCellParams L m l) (h2l : 2 * l ≤ L) :
    3 ≤ L := by
  have hm2 : 2 ≤ m := hp.two_le_m h2l
  have hl : 1 ≤ l := hp.l_pos
  have hlo := hp.lower
  nlinarith

/-- For `3 ≤ L`, every bond `(z, z')` of `torusGraph d L` is cut by a unique hyperplane `(i₀, e₀)`. -/
lemma adj_unique_cut {d L : ℕ} [NeZero L] (hL3 : 3 ≤ L) {z z' : Site d L}
    (hadj : (torusGraph d L).Adj z z') :
    ∃ i₀ : Fin d, ∃ e₀ : ZMod L, CutsBond i₀ e₀ z z' ∧
      ∀ i p, CutsBond i p z z' ↔ (i = i₀ ∧ p = e₀) := by
  have _ : Fact (1 < L) := ⟨by omega⟩
  have h1_ne : (1 : ZMod L) ≠ 0 := one_ne_zero
  have h2_ne : (2 : ZMod L) ≠ 0 := by
    intro h2
    have hv := congrArg ZMod.val h2
    rw [ZMod.val_zero, ZMod.val_ofNat_of_lt (by omega : 2 < L)] at hv
    norm_num at hv
  obtain ⟨_, i₀, hstep | hstep⟩ := hadj
  · refine ⟨i₀, z' i₀, Or.inl ⟨hstep, rfl⟩, fun i p => ⟨?_, ?_⟩⟩
    · rintro (⟨h1, rfl⟩ | ⟨h2, rfl⟩)
      · have heq : (Pi.single i (1 : ZMod L) : Site d L) = Pi.single i₀ 1 :=
          add_left_cancel (h1.symm.trans hstep)
        have hi : i = i₀ := by
          by_contra hne
          have hv := congrFun heq i
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hne, h1_ne] at hv
        exact ⟨hi, by rw [hi]⟩
      · exfalso
        have hsum : (Pi.single i₀ (1 : ZMod L) : Site d L) + Pi.single i 1 = 0 := by
          have h3 : z + (Pi.single i₀ 1 + Pi.single i 1) = z + 0 := by
            rw [← add_assoc, ← hstep, ← h2, add_zero]
          exact add_left_cancel h3
        by_cases hi : i = i₀
        · subst hi
          have hv := congrFun hsum i
          simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at hv
          exact h2_ne (by simpa [one_add_one_eq_two] using hv)
        · have hv := congrFun hsum i
          simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hi,
            zero_add, Pi.zero_apply] at hv
          exact h1_ne hv
    · rintro ⟨rfl, rfl⟩
      exact Or.inl ⟨hstep, rfl⟩
  · refine ⟨i₀, z i₀, Or.inr ⟨hstep, rfl⟩, fun i p => ⟨?_, ?_⟩⟩
    · rintro (⟨h1, rfl⟩ | ⟨h2, rfl⟩)
      · exfalso
        have hsum : (Pi.single i₀ (1 : ZMod L) : Site d L) + Pi.single i 1 = 0 := by
          have h3 : z' + (Pi.single i₀ 1 + Pi.single i 1) = z' + 0 := by
            rw [← add_assoc, ← hstep, ← h1, add_zero]
          exact add_left_cancel h3
        by_cases hi : i = i₀
        · subst hi
          have hv := congrFun hsum i
          simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at hv
          exact h2_ne (by simpa [one_add_one_eq_two] using hv)
        · have hv := congrFun hsum i
          simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hi,
            zero_add, Pi.zero_apply] at hv
          exact h1_ne hv
      · have heq : (Pi.single i (1 : ZMod L) : Site d L) = Pi.single i₀ 1 :=
          add_left_cancel (h2.symm.trans hstep)
        have hi : i = i₀ := by
          by_contra hne
          have hv := congrFun heq i
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hne, h1_ne] at hv
        exact ⟨hi, by rw [hi]⟩
    · rintro ⟨rfl, rfl⟩
      exact Or.inr ⟨hstep, rfl⟩

/-- When `(i₀, e₀)` cuts the bond `(z, z')`, `(z, z')` is a wall bond of `ω`
if and only if `e₀ ∈ coordEnds L m l (ω i₀)`. -/
lemma isWallBond_iff_mem_coordEnds {d L m l : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (h2l : 2 * l ≤ L)
    {z z' : Site d L} (hadj : (torusGraph d L).Adj z z')
    {i₀ : Fin d} {e₀ : ZMod L} (hcut : CutsBond i₀ e₀ z z')
    (ω : PartSample d L m l) :
    IsWallBond ω z z' ↔ e₀ ∈ coordEnds L m l (ω i₀) := by
  unfold IsWallBond
  simp only [hadj, true_and]
  have hcov (i : Fin d) (x : ZMod L) : ∃ j : Fin m, x ∈ coordCell L m l (ω i) j := by
    have hx : x ∈ Finset.univ.biUnion (coordCell L m l (ω i)) := by
      rw [biUnion_coordCell hp (ω i)]; exact Finset.mem_univ _
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    exact ⟨j, hj⟩
  rcases hcut with ⟨hstep, rfl⟩ | ⟨hstep, rfl⟩
  · have hz' : z' i₀ = z i₀ + 1 := by rw [hstep]; simp
    rw [hz', ← not_same_coordCell_iff_mem_coordEnds hp h2l (ω i₀) (z i₀)]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨J, hzJ, hz'J⟩
      exact ⟨J i₀, (mem_cell_iff ω J z).mp hzJ i₀,
        by simpa [hz'] using (mem_cell_iff ω J z').mp hz'J i₀⟩
    · rintro ⟨j₀, hzj₀, hz1j₀⟩
      choose J hJ using fun i => hcov i (z i)
      let J' : CellIdx d m := Function.update J i₀ j₀
      refine ⟨J', (mem_cell_iff ω J' z).mpr fun i => ?_, (mem_cell_iff ω J' z').mpr fun i => ?_⟩
      · by_cases hi : i = i₀
        · subst hi; simpa [J'] using hzj₀
        · simpa [J', hi] using hJ i
      · by_cases hi : i = i₀
        · subst hi; simpa [J', hz'] using hz1j₀
        · have hzi : z' i = z i := by rw [hstep]; simp [Pi.single_eq_of_ne hi]
          rw [hzi]; simpa [J', hi] using hJ i
  · have hz : z i₀ = z' i₀ + 1 := by rw [hstep]; simp
    rw [hz, ← not_same_coordCell_iff_mem_coordEnds hp h2l (ω i₀) (z' i₀)]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨J, hzJ, hz'J⟩
      exact ⟨J i₀, (mem_cell_iff ω J z').mp hz'J i₀,
        by simpa [hz] using (mem_cell_iff ω J z).mp hzJ i₀⟩
    · rintro ⟨j₀, hz'j₀, hz1j₀⟩
      choose J hJ using fun i => hcov i (z' i)
      let J' : CellIdx d m := Function.update J i₀ j₀
      refine ⟨J', (mem_cell_iff ω J' z).mpr fun i => ?_, (mem_cell_iff ω J' z').mpr fun i => ?_⟩
      · by_cases hi : i = i₀
        · subst hi; simpa [J', hz] using hz1j₀
        · have hzi : z i = z' i := by rw [hstep]; simp [Pi.single_eq_of_ne hi]
          rw [hzi]; simpa [J', hi] using hJ i
      · by_cases hi : i = i₀
        · subst hi; simpa [J'] using hz'j₀
        · simpa [J', hi] using hJ i

/-- Any given pair `(z, z')` is a wall bond with probability at most `8 / (11 l)`. -/
theorem prob_isWallBond_le {d L m l : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (h2l : 2 * l ≤ L) (z z' : Site d L) :
    uniformProb (PartSample d L m l) (fun ω => IsWallBond ω z z') ≤
      8 / (11 * (l : ℝ)) := by
  by_cases hadj : (torusGraph d L).Adj z z'
  · obtain ⟨i₀, e₀, hcut, _⟩ := adj_unique_cut (hp.three_le_L h2l) hadj
    have heq : uniformProb (PartSample d L m l) (fun ω => IsWallBond ω z z') =
        uniformProb (PartSample d L m l) (fun ω => e₀ ∈ coordEnds L m l (ω i₀)) := by
      have hf : Finset.univ.filter (fun ω : PartSample d L m l => IsWallBond ω z z') =
          Finset.univ.filter (fun ω => e₀ ∈ coordEnds L m l (ω i₀)) := by
        ext ω
        simp [isWallBond_iff_mem_coordEnds hp h2l hadj hcut ω]
      unfold uniformProb
      rw [hf]
    rw [heq]
    have hpi : uniformProb (PartSample d L m l) (fun ω => e₀ ∈ coordEnds L m l (ω i₀)) =
        uniformProb (CoordSample L m l) (fun c => e₀ ∈ coordEnds L m l c) :=
      uniformProb_pi_coord i₀ (fun c => e₀ ∈ coordEnds L m l c)
    rw [hpi]
    exact prob_mem_coordEnds_le hp e₀
  · have hzero : uniformProb (PartSample d L m l) (fun ω => IsWallBond ω z z') = 0 := by
      unfold uniformProb
      have hf : (Finset.univ : Finset (PartSample d L m l)).filter
          (fun ω => IsWallBond ω z z') = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ω _ hw
        exact hadj hw.1
      simp [hf]
    rw [hzero]
    have := hp.l_pos
    positivity

/-! ## Plane grids, snapped surface `I`, and `WeakExchange.corners` bridge -/

/-- Translation of a site set `O` by `v : Site d L`. -/
def shiftSet {d L : ℕ} (O : Finset (Site d L)) (v : Site d L) : Finset (Site d L) :=
  O.image (· + v)

@[simp]
lemma mem_shiftSet {d L : ℕ} {O : Finset (Site d L)} {v x : Site d L} :
    x ∈ shiftSet O v ↔ x - v ∈ O := by
  simp only [shiftSet, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro hx; exact ⟨x - v, hx, by abel⟩

lemma shiftSet_compl {d L : ℕ} [NeZero L] (O : Finset (Site d L)) (v : Site d L) :
    shiftSet Oᶜ v = (shiftSet O v)ᶜ := by
  ext x
  simp

/-- A coordinatewise nonempty family of planes on `Site d L`. -/
structure PlaneGrid (d L : ℕ) where
  planes : Fin d → Finset (ZMod L)
  nonempty : ∀ i : Fin d, (planes i).Nonempty

/-- All cyclic gaps between consecutive planes of `G` in every coordinate are at least `h`. -/
def PlaneGrid.HasMinGap {d L : ℕ} [NeZero L] (G : PlaneGrid d L) (h : ℕ) : Prop :=
  ∀ i : Fin d, ∀ p ∈ G.planes i, h ≤ planeGap (G.planes i) (G.nonempty i) p

/-- Corners of the grid boxes formed by `G`. -/
def PlaneGrid.corners {d L : ℕ} (G : PlaneGrid d L) : Finset (Site d L) :=
  Fintype.piFinset G.planes

/-- The grid box of `G` with base corner `a`. -/
def PlaneGrid.box {d L : ℕ} [NeZero L] (G : PlaneGrid d L) (a : Site d L) : TorusBox d L :=
  ⟨a, fun i => planeGap (G.planes i) (G.nonempty i) (a i)⟩

lemma PlaneGrid.mem_box_sites_iff {d L : ℕ} [NeZero L] (G : PlaneGrid d L) (a x : Site d L) :
    x ∈ (G.box a).sites ↔ ∀ i : Fin d, x i ∈ planeInterval (G.planes i) (G.nonempty i) (a i) := by
  simp [PlaneGrid.box, TorusBox.mem_sites_iff, planeInterval]

lemma PlaneGrid.box_pairwiseDisjoint {d L : ℕ} [NeZero L] (G : PlaneGrid d L) :
    Set.PairwiseDisjoint (G.corners : Set (Site d L)) (fun a => (G.box a).sites) := by
  intro a₁ ha₁ a₂ ha₂ hne
  change Disjoint (G.box a₁).sites (G.box a₂).sites
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  funext i
  by_contra hi
  exact Finset.disjoint_left.mp
    (planeInterval_pairwiseDisjoint (G.planes i) (G.nonempty i)
      (Fintype.mem_piFinset.mp ha₁ i) (Fintype.mem_piFinset.mp ha₂ i) hi)
    ((G.mem_box_sites_iff a₁ x).mp hx₁ i) ((G.mem_box_sites_iff a₂ x).mp hx₂ i)

lemma PlaneGrid.biUnion_box {d L : ℕ} [NeZero L] (G : PlaneGrid d L) :
    G.corners.biUnion (fun a => (G.box a).sites) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  have h (i : Fin d) : ∃ p ∈ G.planes i, x i ∈ planeInterval (G.planes i) (G.nonempty i) p := by
    have hx : x i ∈ (G.planes i).biUnion (planeInterval (G.planes i) (G.nonempty i)) := by
      rw [biUnion_planeInterval]; exact Finset.mem_univ _
    exact Finset.mem_biUnion.mp hx
  choose a ha_mem ha_int using h
  exact ⟨a, Fintype.mem_piFinset.mpr ha_mem, (G.mem_box_sites_iff a x).mpr ha_int⟩

/-- `O` is a union of some of the boxes formed by the planes of `G`. -/
def PlaneGrid.IsBoxUnion {d L : ℕ} [NeZero L] (G : PlaneGrid d L)
    (O : Finset (Site d L)) : Prop :=
  ∃ S ⊆ G.corners, O = S.biUnion fun a => (G.box a).sites

lemma PlaneGrid.IsBoxUnion.compl {d L : ℕ} [NeZero L] {G : PlaneGrid d L}
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O) :
    G.IsBoxUnion Oᶜ := by
  obtain ⟨S, hS, rfl⟩ := hO
  refine ⟨G.corners \ S, Finset.sdiff_subset, ?_⟩
  ext x
  have hcov : x ∈ G.corners.biUnion (fun a => (G.box a).sites) := by
    rw [G.biUnion_box]; exact Finset.mem_univ x
  obtain ⟨a₀, ha₀, hxa₀⟩ := Finset.mem_biUnion.mp hcov
  have huniq : ∀ b ∈ G.corners, x ∈ (G.box b).sites → b = a₀ := by
    intro b hb hxb
    by_contra hne
    exact Finset.disjoint_left.mp (G.box_pairwiseDisjoint hb ha₀ hne) hxb hxa₀
  simp only [Finset.mem_compl, Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · intro hnot
    exact ⟨a₀, ⟨ha₀, fun haS => hnot ⟨a₀, haS, hxa₀⟩⟩, hxa₀⟩
  · rintro ⟨b, ⟨hbC, hbS⟩, hxb⟩ ⟨c, hcS, hxc⟩
    have hb_eq := huniq b hbC hxb
    have hc_eq := huniq c (hS hcS) hxc
    exact hbS (hb_eq.trans hc_eq.symm ▸ hcS)

/-- Translate all planes of `G` by `v : Site d L`. -/
def PlaneGrid.shift {d L : ℕ} (G : PlaneGrid d L) (v : Site d L) : PlaneGrid d L where
  planes i := (G.planes i).image (· + v i)
  nonempty i := (G.nonempty i).image _

lemma PlaneGrid.shift_hasMinGap {d L : ℕ} [NeZero L] {G : PlaneGrid d L} {h : ℕ}
    (hgap : G.HasMinGap h) (v : Site d L) :
    (G.shift v).HasMinGap h := by
  intro i p' hp'
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
  change h ≤ planeGap ((G.planes i).image (· + v i)) ((G.nonempty i).image _) (p + v i)
  rw [planeGap_shift]
  exact hgap i p hp

lemma PlaneGrid.box_shift {d L : ℕ} [NeZero L] (G : PlaneGrid d L) (v a : Site d L) :
    ((G.shift v).box (a + v)).sites = shiftSet (G.box a).sites v := by
  ext x
  rw [mem_shiftSet, PlaneGrid.mem_box_sites_iff, PlaneGrid.mem_box_sites_iff]
  refine forall_congr' fun i => ?_
  have hg : planeGap ((G.shift v).planes i) ((G.shift v).nonempty i) ((a + v) i) =
      planeGap (G.planes i) (G.nonempty i) (a i) :=
    planeGap_shift (G.planes i) (G.nonempty i) (v i) (a i)
  rw [planeInterval, planeInterval, hg, mem_torusIco, mem_torusIco]
  have : x i - (a + v) i = (x - v) i - a i := by
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  rw [this]

lemma PlaneGrid.shift_isBoxUnion {d L : ℕ} [NeZero L] {G : PlaneGrid d L}
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O) (v : Site d L) :
    (G.shift v).IsBoxUnion (shiftSet O v) := by
  obtain ⟨S, hS, rfl⟩ := hO
  refine ⟨S.image (· + v), ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    rw [PlaneGrid.corners, Fintype.mem_piFinset]
    intro i
    exact Finset.mem_image_of_mem _ (Fintype.mem_piFinset.mp (hS ha) i)
  · ext x
    simp only [mem_shiftSet, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, hxa⟩
      refine ⟨a + v, ⟨a, ha, rfl⟩, ?_⟩
      rw [G.box_shift v a, mem_shiftSet]
      exact hxa
    · rintro ⟨b, ⟨a, ha, rfl⟩, hxb⟩
      rw [G.box_shift v a, mem_shiftSet] at hxb
      exact ⟨a, ha, hxb⟩

/-- Snap every plane of `G` in positive direction to the next end of `ω`. -/
def PlaneGrid.snap {d L : ℕ} [NeZero L] (m l : ℕ) (ω : PartSample d L m l)
    (G : PlaneGrid d L) : PlaneGrid d L where
  planes i := (G.planes i).image (snapNext L m l (ω i))
  nonempty i := (G.nonempty i).image _

lemma PlaneGrid.snap_hasMinGap {d L m l h : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (ω : PartSample d L m l)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (h2l : 2 * l ≤ h) :
    (G.snap m l ω).HasMinGap (h - (2 * l - 1)) := by
  intro i p' hp'
  obtain ⟨p, hpG, rfl⟩ := Finset.mem_image.mp hp'
  have h2l_gap : ∀ q ∈ G.planes i, 2 * l ≤ planeGap (G.planes i) (G.nonempty i) q :=
    fun q hq => h2l.trans (hgap i q hq)
  have hge := planeGap_snapped_ge hp (ω i) (G.nonempty i) h2l_gap hpG
  have hgp := hgap i p hpG
  exact (Nat.sub_le_sub_right hgp (2 * l - 1)).trans hge

/-- Union of all random cells `D` of `ω` whose base corner lies in `U`. -/
def snapCells {d L : ℕ} [NeZero L] (m l : ℕ) (ω : PartSample d L m l)
    (U : Finset (Site d L)) : Finset (Site d L) :=
  (Finset.univ.filter fun J : CellIdx d m => cellCorner L m l ω J ∈ U).biUnion
    (cell L m l ω)

lemma snapCells_mono {d L m l : ℕ} [NeZero L] (ω : PartSample d L m l)
    {U₁ U₂ : Finset (Site d L)} (h : U₁ ⊆ U₂) :
    snapCells m l ω U₁ ⊆ snapCells m l ω U₂ := by
  intro x hx
  obtain ⟨J, hJ, hxJ⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr
    ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ J, h (Finset.mem_filter.mp hJ).2⟩, hxJ⟩

lemma snapCells_biUnion {d L m l : ℕ} [NeZero L] {ι : Type*} [DecidableEq ι]
    (ω : PartSample d L m l) (s : Finset ι) (f : ι → Finset (Site d L)) :
    snapCells m l ω (s.biUnion f) = s.biUnion (fun a => snapCells m l ω (f a)) := by
  ext x
  simp only [snapCells, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨J, ⟨a, ha, hJa⟩, hxJ⟩
    exact ⟨a, ha, J, hJa, hxJ⟩
  · rintro ⟨a, ha, J, hJa, hxJ⟩
    exact ⟨J, ⟨a, ha, hJa⟩, hxJ⟩

lemma snapCells_compl {d L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (ω : PartSample d L m l) (U : Finset (Site d L)) :
    snapCells m l ω Uᶜ = (snapCells m l ω U)ᶜ := by
  ext x
  have hcov : x ∈ Finset.univ.biUnion (cell L m l ω) := by
    rw [biUnion_cell hp ω]; exact Finset.mem_univ x
  obtain ⟨J₀, _, hxJ₀⟩ := Finset.mem_biUnion.mp hcov
  have huniq : ∀ J : CellIdx d m, x ∈ cell L m l ω J → J = J₀ := by
    intro J hxJ
    by_contra hne
    exact Finset.disjoint_left.mp
      (cell_pairwiseDisjoint hp ω (Finset.mem_univ J) (Finset.mem_univ J₀) hne)
      hxJ hxJ₀
  simp only [snapCells, Finset.mem_compl, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨J, hJU, hxJ⟩ ⟨J', hJ'U, hxJ'⟩
    rw [huniq J hxJ] at hJU
    rw [huniq J' hxJ'] at hJ'U
    exact hJU hJ'U
  · intro hnot
    exact ⟨J₀, fun hJ₀ => hnot ⟨J₀, hJ₀, hxJ₀⟩, hxJ₀⟩

/-- Snapping a grid box of `G` (with gaps `≥ 2 l`) produces the union of cells whose corners
lie in that grid box. -/
lemma PlaneGrid.box_snap_eq_snapCells {d L m l : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (ω : PartSample d L m l)
    {G : PlaneGrid d L} (hgap : G.HasMinGap (2 * l))
    {a : Site d L} (ha : a ∈ G.corners) :
    ((G.snap m l ω).box (fun i => snapNext L m l (ω i) (a i))).sites =
      snapCells m l ω (G.box a).sites := by
  ext x
  rw [PlaneGrid.mem_box_sites_iff]
  have hcoord : ∀ i : Fin d,
      x i ∈ planeInterval ((G.snap m l ω).planes i) ((G.snap m l ω).nonempty i)
        (snapNext L m l (ω i) (a i)) ↔
      ∃ j : Fin m, coordEnd L m l (ω i) j ∈ planeInterval (G.planes i) (G.nonempty i) (a i) ∧
        x i ∈ coordCell L m l (ω i) j := by
    intro i
    dsimp [PlaneGrid.snap]
    rw [planeInterval_snapped_eq_biUnion_coordCell hp (ω i) (G.nonempty i)
        (hgap i) (Fintype.mem_piFinset.mp ha i)]
    simp
  simp_rw [hcoord]
  simp only [snapCells, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    PlaneGrid.mem_box_sites_iff, mem_cell_iff, cellCorner]
  constructor
  · intro hx
    choose J hJ_end hJ_x using hx
    exact ⟨J, hJ_end, hJ_x⟩
  · rintro ⟨J, hJ_end, hJ_x⟩ i
    exact ⟨J i, hJ_end i, hJ_x i⟩

/-- The snapped random surface `I` obtained from `O + v` by moving each plane of `O + v`
in positive direction to the next end of `ω`. -/
def snappedSurface {d L : ℕ} [NeZero L] (m l : ℕ)
    (O : Finset (Site d L)) (v : Site d L) (ω : PartSample d L m l) :
    Finset (Site d L) :=
  snapCells m l ω (shiftSet O v)

/-- `snappedSurface` equals the union of the snapped boxes of `O + v`. -/
theorem snappedSurface_eq_biUnion_snapped_boxes {d L m l : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (ω : PartSample d L m l)
    {G : PlaneGrid d L} (hgap : G.HasMinGap (2 * l))
    {S : Finset (Site d L)} (hS : S ⊆ G.corners) (v : Site d L) :
    snappedSurface m l (S.biUnion fun a => (G.box a).sites) v ω =
      S.biUnion fun a =>
        (((G.shift v).snap m l ω).box (fun i => snapNext L m l (ω i) (a i + v i))).sites := by
  unfold snappedSurface
  have hshift : shiftSet (S.biUnion fun a => (G.box a).sites) v =
      S.biUnion fun a => ((G.shift v).box (a + v)).sites := by
    ext x
    simp only [mem_shiftSet, Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hxa⟩
      refine ⟨a, ha, ?_⟩
      rw [G.box_shift v a, mem_shiftSet]
      exact hxa
    · rintro ⟨a, ha, hxa⟩
      rw [G.box_shift v a, mem_shiftSet] at hxa
      exact ⟨a, ha, hxa⟩
  rw [hshift, snapCells_biUnion]
  refine Finset.biUnion_congr rfl fun a ha => ?_
  have hav : a + v ∈ (G.shift v).corners := by
    rw [PlaneGrid.corners, Fintype.mem_piFinset]
    intro i
    exact Finset.mem_image_of_mem _ (Fintype.mem_piFinset.mp (hS ha) i)
  exact (PlaneGrid.box_snap_eq_snapCells hp ω (G.shift_hasMinGap hgap v) hav).symm

lemma snappedSurface_isBoxUnion {d L m l : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (ω : PartSample d L m l)
    {G : PlaneGrid d L} (hgap : G.HasMinGap (2 * l))
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O) (v : Site d L) :
    ((G.shift v).snap m l ω).IsBoxUnion (snappedSurface m l O v ω) := by
  obtain ⟨S, hS, rfl⟩ := hO
  refine ⟨S.image (fun a i => snapNext L m l (ω i) (a i + v i)), ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    rw [PlaneGrid.corners, Fintype.mem_piFinset]
    intro i
    exact Finset.mem_image_of_mem _
      (Finset.mem_image_of_mem _ (Fintype.mem_piFinset.mp (hS ha) i))
  · rw [snappedSurface_eq_biUnion_snapped_boxes hp ω hgap hS v]
    ext x
    simp

lemma compl_snappedSurface {d L m l : ℕ} [NeZero L] (hp : ValidCellParams L m l)
    (O : Finset (Site d L)) (v : Site d L) (ω : PartSample d L m l) :
    (snappedSurface m l O v ω)ᶜ = snappedSurface m l Oᶜ v ω := by
  unfold snappedSurface
  rw [shiftSet_compl, snapCells_compl hp ω]

/-- The `q`-periodic plane grid corresponding to `WeakExchange.corners`. -/
def cornerPlaneGrid (d L q : ℕ) [NeZero L] : PlaneGrid d L where
  planes _ := Finset.univ.filter fun z : ZMod L => q ∣ z.val
  nonempty _ := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp⟩⟩

lemma cornerPlaneGrid_planeGap {d L q : ℕ} [NeZero L] (hq : 0 < q) (hdvd : q ∣ L)
    (i : Fin d) {z : ZMod L} (hz : z ∈ (cornerPlaneGrid d L q).planes i) :
    planeGap ((cornerPlaneGrid d L q).planes i) ((cornerPlaneGrid d L q).nonempty i) z = q := by
  have hzq : q ∣ z.val := (Finset.mem_filter.mp hz).2
  have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hdvd
  let P := (cornerPlaneGrid d L q).planes i
  have hP := (cornerPlaneGrid d L q).nonempty i
  rcases hqL.eq_or_lt with rfl | hq_lt
  · apply le_antisymm (planeGap_le_L P hP z)
    let img := P.image fun w => if w = z then q else (w - z).val
    obtain ⟨w, hw, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem img (hP.image _))
    change (if w = z then q else (w - z).val) = planeGap P hP z at hmin
    have hw0 : w.val = 0 :=
      Nat.eq_zero_of_dvd_of_lt (Finset.mem_filter.mp hw).2 (ZMod.val_lt w)
    have hz0 : z.val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hzq (ZMod.val_lt z)
    have hwz : w = z := ZMod.val_injective q (hw0.trans hz0.symm)
    simp [hwz] at hmin
    omega
  · let w₀ := z + (q : ZMod L)
    have hw₀_mem : w₀ ∈ P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, ?_⟩
      dsimp [w₀]
      rw [ZMod.val_add, ZMod.val_natCast_of_lt hq_lt]
      obtain ⟨k, hk⟩ := hdvd
      obtain ⟨a, ha⟩ := hzq
      rw [ha, hk]
      have hrew : q * a + q = q * (a + 1) := by ring
      rw [hrew, Nat.mul_mod_mul_left]
      exact ⟨(a + 1) % k, rfl⟩
    have hw₀_val : (w₀ - z).val = q := by
      dsimp [w₀]; rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hq_lt]
    have hw₀_ne : w₀ ≠ z := by
      intro he; rw [he, sub_self, ZMod.val_zero] at hw₀_val; omega
    apply le_antisymm
    · have := planeGap_le_sub hP hw₀_mem hw₀_ne
      omega
    · let img := P.image fun w => if w = z then L else (w - z).val
      obtain ⟨w, hw, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem img (hP.image _))
      change (if w = z then L else (w - z).val) = planeGap P hP z at hmin
      rw [← hmin]
      split_ifs with hwz
      · exact hq_lt.le
      · have hd : q ∣ (w - z).val :=
          divides_difference hdvd (Finset.mem_filter.mp hw).2 hzq
        have hpos : 0 < (w - z).val := ZMod.val_pos.mpr (sub_ne_zero.mpr hwz)
        exact Nat.le_of_dvd hpos hd

lemma cornerPlaneGrid_hasMinGap {d L q : ℕ} [NeZero L] (hq : 0 < q) (hdvd : q ∣ L) :
    (cornerPlaneGrid d L q).HasMinGap q := by
  intro i z hz
  rw [cornerPlaneGrid_planeGap hq hdvd i hz]

lemma cornerPlaneGrid_corners_eq (dim : Dim) (L q : ℕ) [NeZero L] :
    (cornerPlaneGrid dim.toNat L q).corners = corners dim L q := by
  ext z
  simp [PlaneGrid.corners, cornerPlaneGrid, corners, Fintype.mem_piFinset]

lemma cornerPlaneGrid_box_eq_cube (dim : Dim) {L q : ℕ} [NeZero L]
    (hq : 0 < q) (hdvd : q ∣ L) {a : Sites dim L} (ha : a ∈ corners dim L q) :
    ((cornerPlaneGrid dim.toNat L q).box a).sites = cube q a := by
  rw [← cornerPlaneGrid_corners_eq] at ha
  ext x
  unfold PlaneGrid.box TorusBox.sites cube
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall_congr' fun i => ?_
  rw [cornerPlaneGrid_planeGap hq hdvd i (Fintype.mem_piFinset.mp ha i)]

lemma cornerPlaneGrid_isBoxUnion (dim : Dim) {L q : ℕ} [NeZero L]
    (hq : 0 < q) (hdvd : q ∣ L) {S : Finset (Sites dim L)} (hS : S ⊆ corners dim L q) :
    (cornerPlaneGrid dim.toNat L q).IsBoxUnion (S.biUnion (cube q)) := by
  refine ⟨S, ?_, ?_⟩
  · rwa [cornerPlaneGrid_corners_eq]
  · refine Finset.biUnion_congr rfl fun a ha => ?_
    exact (cornerPlaneGrid_box_eq_cube dim hq hdvd (hS ha)).symm

/-! ## The second surface `I'` and `±T` shifted planes -/

/-- `T`-neighborhood `U^(T)` of a set `U` in `torusMaxDist`. -/
def thickenedSet {d L : ℕ} [NeZero L] (T : ℕ) (U : Finset (Site d L)) : Finset (Site d L) :=
  Finset.univ.filter fun x => ∃ y ∈ U, torusMaxDist x y ≤ T

/-- Set of points at `torusMaxDist` strictly greater than `T` from `U` (`= (U^(T))ᶜ`). -/
def outerSet {d L : ℕ} [NeZero L] (T : ℕ) (U : Finset (Site d L)) : Finset (Site d L) :=
  Finset.univ.filter fun x => ∀ y ∈ U, T < torusMaxDist x y

lemma outerSet_eq_compl_thickenedSet {d L : ℕ} [NeZero L] (T : ℕ) (U : Finset (Site d L)) :
    outerSet T U = (thickenedSet T U)ᶜ := by
  ext x
  simp [outerSet, thickenedSet]

lemma thickenedSet_shiftSet {d L : ℕ} [NeZero L] (T : ℕ) (U : Finset (Site d L)) (v : Site d L) :
    thickenedSet T (shiftSet U v) = shiftSet (thickenedSet T U) v := by
  ext x
  simp only [thickenedSet, Finset.mem_filter, Finset.mem_univ, true_and, mem_shiftSet]
  constructor
  · rintro ⟨y, hy, hxy⟩
    refine ⟨y - v, hy, ?_⟩
    have hsh := torusMaxDist_shift (x - v) (y - v) v
    simp only [sub_add_cancel] at hsh
    exact hsh.symm.trans_le hxy
  · rintro ⟨y₀, hy₀, hxy₀⟩
    refine ⟨y₀ + v, by simpa using hy₀, ?_⟩
    have hsh := torusMaxDist_shift (x - v) y₀ v
    simp only [sub_add_cancel] at hsh
    exact hsh.trans_le hxy₀

lemma outerSet_shiftSet {d L : ℕ} [NeZero L] (T : ℕ) (U : Finset (Site d L)) (v : Site d L) :
    outerSet T (shiftSet U v) = shiftSet (outerSet T U) v := by
  rw [outerSet_eq_compl_thickenedSet, outerSet_eq_compl_thickenedSet,
      thickenedSet_shiftSet, shiftSet_compl]

/-- Shifted plane grid `(P_i - T) ∪ (P_i + T)` for the second surface `I'`. -/
def PlaneGrid.secondGrid {d L : ℕ} (T : ℕ) (G : PlaneGrid d L) : PlaneGrid d L where
  planes i := (G.planes i).image (· - (T : ZMod L)) ∪ (G.planes i).image (· + (T : ZMod L))
  nonempty i := ((G.nonempty i).image _).mono Finset.subset_union_left

/-- The second random surface `I'` obtained by snapping the planes of `{dist(·, O + v) > T}`
to the next ends of `ω'` in positive direction. -/
def secondSurface {d L : ℕ} [NeZero L] (m l T : ℕ)
    (O : Finset (Site d L)) (v : Site d L) (ω' : PartSample d L m l) :
    Finset (Site d L) :=
  snappedSurface m l (outerSet T O) v ω'

lemma PlaneGrid.secondGrid_shift {d L : ℕ} (T : ℕ) (G : PlaneGrid d L) (v : Site d L) :
    (G.secondGrid T).shift v = (G.shift v).secondGrid T := by
  cases G with
  | mk planes nonempty =>
    simp only [PlaneGrid.secondGrid, PlaneGrid.shift, PlaneGrid.mk.injEq]
    funext i
    ext x
    simp only [Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨y, (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩), rfl⟩
      · exact Or.inl ⟨p + v i, ⟨p, hp, rfl⟩, by abel⟩
      · exact Or.inr ⟨p + v i, ⟨p, hp, rfl⟩, by abel⟩
    · rintro (⟨y, ⟨p, hp, rfl⟩, rfl⟩ | ⟨y, ⟨p, hp, rfl⟩, rfl⟩)
      · exact ⟨p - (T : ZMod L), Or.inl ⟨p, hp, rfl⟩, by abel⟩
      · exact ⟨p + (T : ZMod L), Or.inr ⟨p, hp, rfl⟩, by abel⟩

/-- Parallel planes of `G.secondGrid T` have cyclic gaps at least `2 T` when `G` has gaps `≥ 4 T`. -/
lemma PlaneGrid.secondGrid_hasMinGap {d L h T : ℕ} [NeZero L]
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hT : 1 ≤ T) (h4T : 4 * T ≤ h) :
    (G.secondGrid T).HasMinGap (2 * T) := by
  intro i u₁ hu₁
  let S := G.planes i
  have hS := G.nonempty i
  let S' := (G.secondGrid T).planes i
  have hS' := (G.secondGrid T).nonempty i
  have hL4T : 4 * T ≤ L := by
    obtain ⟨p₀, hp₀⟩ := G.nonempty i
    exact h4T.trans ((hgap i p₀ hp₀).trans (planeGap_le_L S hS p₀))
  let img := S'.image fun u₂ => if u₂ = u₁ then L else (u₂ - u₁).val
  obtain ⟨u₂, hu₂, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem img (hS'.image _))
  change (if u₂ = u₁ then L else (u₂ - u₁).val) = planeGap S' hS' u₁ at hmin
  rw [← hmin]
  split_ifs with heq
  · omega
  · have hdecomp : ∀ u ∈ S', ∃ p ∈ S, u = p - (T : ZMod L) ∨ u = p + (T : ZMod L) := by
      intro u hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1; exact ⟨p, hp, Or.inl rfl⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h2; exact ⟨p, hp, Or.inr rfl⟩
    obtain ⟨p₁, hp₁, hs₁⟩ := hdecomp u₁ hu₁
    obtain ⟨p₂, hp₂, hs₂⟩ := hdecomp u₂ hu₂
    have h2T_lt : 2 * T < L := by omega
    have h2T_ne : ((2 * T : ℕ) : ZMod L) ≠ 0 := by
      intro hz
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt h2T_lt] at hv
      omega
    by_cases hp12 : p₂ = p₁
    · subst hp12
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · exact (heq rfl).elim
      · have hsub : p₂ + (T : ZMod L) - (p₂ - (T : ZMod L)) = ((2 * T : ℕ) : ZMod L) := by
          push_cast; ring
        rw [hsub, ZMod.val_natCast_of_lt h2T_lt]
      · let _ : NeZero ((2 * T : ℕ) : ZMod L) := ⟨h2T_ne⟩
        have hsub : p₂ - (T : ZMod L) - (p₂ + (T : ZMod L)) = -((2 * T : ℕ) : ZMod L) := by
          push_cast; ring
        rw [hsub, ZMod.val_neg_of_ne_zero, ZMod.val_natCast_of_lt h2T_lt]
        omega
      · exact (heq rfl).elim
    · have hd_lo : 4 * T ≤ (p₂ - p₁).val :=
        h4T.trans ((hgap i p₁ hp₁).trans (planeGap_le_sub hS hp₂ hp12))
      have hd_hi : (p₂ - p₁).val ≤ L - 4 * T := by
        have hrev : 4 * T ≤ (p₁ - p₂).val :=
          h4T.trans ((hgap i p₂ hp₂).trans (planeGap_le_sub hS hp₁ (Ne.symm hp12)))
        let _ : NeZero (p₂ - p₁) := ⟨sub_ne_zero.mpr hp12⟩
        have hneg : (p₁ - p₂).val = L - (p₂ - p₁).val := by
          have : p₁ - p₂ = -(p₂ - p₁) := by abel
          rw [this, ZMod.val_neg_of_ne_zero]
        omega
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · have : p₂ - (T : ZMod L) - (p₁ - (T : ZMod L)) = p₂ - p₁ := by abel
        rw [this]; omega
      · have hsum_lt : (p₂ - p₁).val + 2 * T < L := by omega
        have hsub : p₂ + (T : ZMod L) - (p₁ - (T : ZMod L)) =
            (((p₂ - p₁).val + 2 * T : ℕ) : ZMod L) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val]; push_cast; ring
        rw [hsub, ZMod.val_natCast_of_lt hsum_lt]; omega
      · have hsub_le : 2 * T ≤ (p₂ - p₁).val := by omega
        have hsub_lt : (p₂ - p₁).val - 2 * T < L := by omega
        have hsub : p₂ - (T : ZMod L) - (p₁ + (T : ZMod L)) =
            (((p₂ - p₁).val - 2 * T : ℕ) : ZMod L) := by
          rw [Nat.cast_sub hsub_le, ZMod.natCast_zmod_val]; push_cast; ring
        rw [hsub, ZMod.val_natCast_of_lt hsub_lt]; omega
      · have : p₂ + (T : ZMod L) - (p₁ + (T : ZMod L)) = p₂ - p₁ := by abel
        rw [this]; omega

/-- Any `torusIco c len` (`0 < len < L`) whose endpoints `c` and `c + len` both belong to `Q`
is a union of `planeInterval Q hQ` over `{ r ∈ Q | r ∈ torusIco c len }`. -/
lemma torusIco_eq_biUnion_planeInterval {L : ℕ} [NeZero L]
    {Q : Finset (ZMod L)} (hQ : Q.Nonempty)
    {c : ZMod L} {len : ℕ} (hlen0 : 0 < len) (hlenL : len < L)
    (hc : c ∈ Q) (hd : c + (len : ZMod L) ∈ Q) :
    torusIco c len = (Q.filter fun r => r ∈ torusIco c len).biUnion (planeInterval Q hQ) := by
  let d := c + (len : ZMod L)
  have hdc_val : (d - c).val = len := by
    dsimp [d]; rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hlenL]
  ext x
  have hcov : x ∈ Q.biUnion (planeInterval Q hQ) := by
    rw [biUnion_planeInterval Q hQ]; exact Finset.mem_univ x
  obtain ⟨r, hrQ, hxr⟩ := Finset.mem_biUnion.mp hcov
  have hxr_lt : (x - r).val < planeGap Q hQ r := by
    rwa [planeInterval, mem_torusIco] at hxr
  simp only [Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · intro hxc
    refine ⟨r, ⟨hrQ, ?_⟩, hxr⟩
    rw [mem_torusIco]
    by_contra! hge
    have hcr_ne : c ≠ r := by
      intro he; subst he; simp only [sub_self, ZMod.val_zero] at hge; omega
    let _ : NeZero (r - c) := ⟨sub_ne_zero.mpr hcr_ne.symm⟩
    have hcr_val : (c - r).val = L - (r - c).val := by
      have : c - r = -(r - c) := by abel
      rw [this, ZMod.val_neg_of_ne_zero]
    have hgap_le : planeGap Q hQ r ≤ L - (r - c).val := by
      rw [← hcr_val]; exact planeGap_le_sub hQ hc hcr_ne
    have hsum_lt : (r - c).val + (x - r).val < L := by omega
    have hxc_val : (x - c).val = (r - c).val + (x - r).val := by
      have : x - c = (r - c) + (x - r) := by abel
      rw [this, ZMod.val_add_of_lt hsum_lt]
    rw [mem_torusIco, hxc_val] at hxc
    omega
  · rintro ⟨r', ⟨hr'Q, hr'c⟩, hxr'⟩
    have hrr' : r' = r := by
      by_contra hne
      exact Finset.disjoint_left.mp (planeInterval_pairwiseDisjoint Q hQ hr'Q hrQ hne) hxr' hxr
    subst r'
    rw [mem_torusIco] at hr'c ⊢
    have hdr_ne : d ≠ r := by
      intro he; rw [he] at hdc_val; omega
    have hdr_val : (d - r).val = len - (r - c).val := by
      have := zmod_val_sub_rel (a := c) (b := r) (c := d) (by rw [hdc_val]; exact hr'c.le)
      rwa [hdc_val] at this
    have hgap_le : planeGap Q hQ r ≤ len - (r - c).val := by
      rw [← hdr_val]; exact planeGap_le_sub hQ hd hdr_ne
    have hsum_lt : (r - c).val + (x - r).val < L := by omega
    have hxc_val : (x - c).val = (r - c).val + (x - r).val := by
      have : x - c = (r - c) + (x - r) := by abel
      rw [this, ZMod.val_add_of_lt hsum_lt]
    rw [hxc_val]
    omega

/-- 1D `T`-neighborhood of a cyclic interval `torusIco p g` (`1 ≤ g`, `g + 2 T ≤ L`). -/
lemma circleThickening_torusIco {L : ℕ} [NeZero L] (p : ZMod L) {g T : ℕ}
    (hg : 1 ≤ g) (hgL : g + 2 * T ≤ L) :
    (Finset.univ.filter fun x : ZMod L => ∃ y ∈ torusIco p g, circleDist x y ≤ T) =
      torusIco (p - (T : ZMod L)) (g + 2 * T) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_torusIco, circleDist]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hyp_lt : (y - p).val < g := hy
    rcases min_le_iff.mp hxy with h1 | h2
    · have hsum_lt : T + (y - p).val + (x - y).val < L := by omega
      have heq : x - (p - (T : ZMod L)) =
          (((T + (y - p).val + (x - y).val : ℕ) : ZMod L)) := by
        push_cast
        simp only [ZMod.natCast_zmod_val]
        abel
      rw [heq, ZMod.val_natCast_of_lt hsum_lt]
      omega
    · by_cases hxy0 : x = y
      · subst hxy0
        have hsum_lt : T + (x - p).val < L := by omega
        have heq : x - (p - (T : ZMod L)) = (((T + (x - p).val : ℕ) : ZMod L)) := by
          push_cast; simp only [ZMod.natCast_zmod_val]; abel
        rw [heq, ZMod.val_natCast_of_lt hsum_lt]
        omega
      · let _ : NeZero (x - y) := ⟨sub_ne_zero.mpr hxy0⟩
        have hyx_val : (y - x).val = L - (x - y).val := by
          have : y - x = -(x - y) := by abel
          rw [this, ZMod.val_neg_of_ne_zero]
        have hyx_le : (y - x).val ≤ T := by omega
        have hsub_le : (y - x).val ≤ T + (y - p).val := by omega
        have hrem_lt : T + (y - p).val - (y - x).val < L := by omega
        have heq : x - (p - (T : ZMod L)) =
            (((T + (y - p).val - (y - x).val : ℕ) : ZMod L)) := by
          rw [Nat.cast_sub hsub_le, Nat.cast_add]
          simp only [ZMod.natCast_zmod_val]
          abel
        rw [heq, ZMod.val_natCast_of_lt hrem_lt]
        omega
  · intro hx
    let u := (x - (p - (T : ZMod L))).val
    have hu_lt : u < g + 2 * T := hx
    have hx_eq : x = p - (T : ZMod L) + (u : ZMod L) := by
      dsimp [u]; rw [ZMod.natCast_zmod_val]; abel
    by_cases hu1 : u < T
    · refine ⟨p, by rw [sub_self, ZMod.val_zero]; omega, ?_⟩
      apply le_trans (min_le_right _ _)
      have hne : x - p ≠ 0 := by
        intro hz
        have hxp : x = p := sub_eq_zero.mp hz
        subst hxp
        have hT_lt : T < L := by omega
        have hu_val : u = T := by
          dsimp [u]
          have : x - (x - (T : ZMod L)) = (T : ZMod L) := by abel
          rw [this, ZMod.val_natCast_of_lt hT_lt]
        omega
      let _ : NeZero (x - p) := ⟨hne⟩
      have hpx : (p - x).val = L - (x - p).val := by
        have : p - x = -(x - p) := by abel
        rw [this, ZMod.val_neg_of_ne_zero]
      have hpx_val : (p - x).val = T - u := by
        have heq : p - x = (((T - u : ℕ) : ZMod L)) := by
          rw [hx_eq, Nat.cast_sub hu1.le]; abel
        rw [heq, ZMod.val_natCast_of_lt (by omega)]
      omega
    · by_cases hu2 : u < T + g
      · refine ⟨x, ?_, ?_⟩
        · have heq : x - p = (((u - T : ℕ) : ZMod L)) := by
            rw [hx_eq, Nat.cast_sub (Nat.le_of_not_lt hu1)]; abel
          rw [heq, ZMod.val_natCast_of_lt (by omega)]
          omega
        · simp
      · refine ⟨p + (((g - 1 : ℕ) : ZMod L)), ?_, ?_⟩
        · rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
          omega
        · apply le_trans (min_le_left _ _)
          have hle_u : T + (g - 1) ≤ u := by omega
          have heq : x - (p + (((g - 1 : ℕ) : ZMod L))) =
              (((u - (T + (g - 1)) : ℕ) : ZMod L)) := by
            rw [hx_eq, Nat.cast_sub hle_u, Nat.cast_add]; abel
          rw [heq, ZMod.val_natCast_of_lt (by omega)]
          omega

/-- `T`-neighborhood of a grid box `G.box a` (`a ∈ G.corners`) when `G` has gaps `≥ 4 T`. -/
def PlaneGrid.thickenedBox {d L : ℕ} [NeZero L] (T : ℕ) (G : PlaneGrid d L) (a : Site d L) :
    TorusBox d L where
  corner i := a i - (T : ZMod L)
  side i :=
    let g := planeGap (G.planes i) (G.nonempty i) (a i)
    if g = L then L else g + 2 * T

lemma PlaneGrid.thickenedBox_sites {d L h T : ℕ} [NeZero L]
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hT : 1 ≤ T) (h4T : 4 * T ≤ h)
    {a : Site d L} (ha : a ∈ G.corners) :
    (G.thickenedBox T a).sites = thickenedSet T (G.box a).sites := by
  ext x
  rw [TorusBox.mem_sites_iff]
  simp only [thickenedSet, Finset.mem_filter, Finset.mem_univ, true_and,
    PlaneGrid.mem_box_sites_iff, torusMaxDist_le_iff]
  have h1D : ∀ i : Fin d,
      x i ∈ torusIco ((G.thickenedBox T a).corner i) ((G.thickenedBox T a).side i) ↔
      ∃ y_i ∈ planeInterval (G.planes i) (G.nonempty i) (a i), circleDist (x i) y_i ≤ T := by
    intro i
    let S := G.planes i
    have hS := G.nonempty i
    have hai : a i ∈ S := Fintype.mem_piFinset.mp ha i
    let g := planeGap S hS (a i)
    have hg_ge : 4 * T ≤ g := h4T.trans (hgap i (a i) hai)
    dsimp [PlaneGrid.thickenedBox]
    change x i ∈ torusIco (a i - (T : ZMod L))
        (if g = L then L else g + 2 * T) ↔
      ∃ y_i ∈ torusIco (a i) g, circleDist (x i) y_i ≤ T
    split_ifs with hgL
    · rw [torusIco_univ _ le_rfl, torusIco_univ (a i) hgL.ge]
      simp only [Finset.mem_univ, true_iff, true_and]
      exact ⟨x i, by simp [circleDist_self]⟩
    · have hg_lt : g < L := lt_of_le_of_ne (planeGap_le_L S hS (a i)) hgL
      let b := a i + (g : ZMod L)
      have hbS : b ∈ S := add_planeGap_mem hS hai
      have hba_ne : b ≠ a i := by
        intro he
        have hv : (b - a i).val = g := by
          dsimp [b]; rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hg_lt]
        rw [he, sub_self, ZMod.val_zero] at hv
        omega
      have hrem : 4 * T ≤ L - g := by
        have h1 : 4 * T ≤ (a i - b).val :=
          h4T.trans ((hgap i b hbS).trans (planeGap_le_sub hS hai hba_ne.symm))
        let _ : NeZero (b - a i) := ⟨sub_ne_zero.mpr hba_ne⟩
        have h2 : (a i - b).val = L - (b - a i).val := by
          have : a i - b = -(b - a i) := by abel
          rw [this, ZMod.val_neg_of_ne_zero]
        have h3 : (b - a i).val = g := by
          dsimp [b]; rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hg_lt]
        omega
      have hth := circleThickening_torusIco (a i) (T := T) (by omega : 1 ≤ g) (by omega : g + 2 * T ≤ L)
      rw [← hth]
      simp
  simp_rw [h1D]
  constructor
  · intro hx
    choose y hy_mem hy_dist using hx
    exact ⟨y, hy_mem, hy_dist⟩
  · rintro ⟨y, hy_mem, hy_dist⟩ i
    exact ⟨y i, hy_mem i, hy_dist i⟩

/-- Any box `B` whose coordinate intervals either have length `L` or have both endpoints
in `Q.planes i` (`0 < B.side i < L`) is a union of grid boxes of `Q`. -/
lemma PlaneGrid.isBoxUnion_of_endpoints {d L : ℕ} [NeZero L]
    (Q : PlaneGrid d L) (B : TorusBox d L)
    (hB : ∀ i : Fin d, B.side i = L ∨
      (0 < B.side i ∧ B.side i < L ∧
        B.corner i ∈ Q.planes i ∧ B.corner i + (B.side i : ZMod L) ∈ Q.planes i)) :
    Q.IsBoxUnion B.sites := by
  let S_i (i : Fin d) : Finset (ZMod L) :=
    if B.side i = L then Q.planes i
    else (Q.planes i).filter fun r => r ∈ torusIco (B.corner i) (B.side i)
  have hsub_i : ∀ i : Fin d, S_i i ⊆ Q.planes i := by
    intro i
    dsimp [S_i]
    split_ifs
    · exact Finset.Subset.refl _
    · exact Finset.filter_subset _ _
  have h1D : ∀ i : Fin d,
      torusIco (B.corner i) (B.side i) =
        (S_i i).biUnion (planeInterval (Q.planes i) (Q.nonempty i)) := by
    intro i
    dsimp [S_i]
    rcases hB i with hL | ⟨h0, hlt, hc, hd⟩
    · simp only [hL, ↓reduceIte]
      rw [torusIco_univ _ le_rfl, biUnion_planeInterval]
    · simp only [hlt.ne, ↓reduceIte]
      exact torusIco_eq_biUnion_planeInterval (Q.nonempty i) h0 hlt hc hd
  refine ⟨Fintype.piFinset S_i, ?_, ?_⟩
  · intro a ha
    rw [PlaneGrid.corners, Fintype.mem_piFinset]
    exact fun i => hsub_i i (Fintype.mem_piFinset.mp ha i)
  · ext x
    rw [TorusBox.mem_sites_iff]
    simp_rw [h1D]
    simp only [Finset.mem_biUnion, Fintype.mem_piFinset, PlaneGrid.mem_box_sites_iff]
    constructor
    · intro hx
      choose a ha_mem ha_int using hx
      exact ⟨a, ha_mem, ha_int⟩
    · rintro ⟨a, ha_mem, ha_int⟩ i
      exact ⟨a i, ha_mem i, ha_int i⟩

lemma PlaneGrid.isBoxUnion_biUnion {d L : ℕ} [NeZero L] {ι : Type*} [DecidableEq ι]
    (Q : PlaneGrid d L) (t : Finset ι) (f : ι → Finset (Site d L))
    (hf : ∀ k ∈ t, Q.IsBoxUnion (f k)) :
    Q.IsBoxUnion (t.biUnion f) := by
  classical
  have h (k : ι) : ∃ S ⊆ Q.corners, (k ∈ t → f k = S.biUnion fun a => (Q.box a).sites) := by
    by_cases hk : k ∈ t
    · obtain ⟨S, hS, heq⟩ := hf k hk
      exact ⟨S, hS, fun _ => heq⟩
    · exact ⟨∅, Finset.empty_subset _, fun hkt => (hk hkt).elim⟩
  choose S hS_sub hS_eq using h
  refine ⟨t.biUnion S, ?_, ?_⟩
  · intro a ha
    obtain ⟨k, _, hak⟩ := Finset.mem_biUnion.mp ha
    exact hS_sub k hak
  · rw [Finset.biUnion_biUnion]
    exact Finset.biUnion_congr rfl fun k hk => hS_eq k hk

/-- Both `thickenedSet T O` and `outerSet T O` are unions of boxes of `G.secondGrid T`. -/
lemma PlaneGrid.secondGrid_isBoxUnion_thickenedSet {d L h T : ℕ} [NeZero L]
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hT : 1 ≤ T) (h4T : 4 * T ≤ h)
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O) :
    (G.secondGrid T).IsBoxUnion (thickenedSet T O) := by
  obtain ⟨S, hS, rfl⟩ := hO
  have hth_union : thickenedSet T (S.biUnion fun a => (G.box a).sites) =
      S.biUnion fun a => (G.thickenedBox T a).sites := by
    ext x
    simp only [thickenedSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨y, ⟨a, ha, hya⟩, hxy⟩
      refine ⟨a, ha, ?_⟩
      rw [G.thickenedBox_sites hgap hT h4T (hS ha)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, y, hya, hxy⟩
    · rintro ⟨a, ha, hxa⟩
      rw [G.thickenedBox_sites hgap hT h4T (hS ha)] at hxa
      obtain ⟨_, y, hya, hxy⟩ := Finset.mem_filter.mp hxa
      exact ⟨y, ⟨a, ha, hya⟩, hxy⟩
  rw [hth_union]
  refine PlaneGrid.isBoxUnion_biUnion (G.secondGrid T) S _ fun a ha => ?_
  refine PlaneGrid.isBoxUnion_of_endpoints (G.secondGrid T) (G.thickenedBox T a) fun i => ?_
  have hai : a i ∈ G.planes i := Fintype.mem_piFinset.mp (hS ha) i
  have hg_ge : 4 * T ≤ planeGap (G.planes i) (G.nonempty i) (a i) := h4T.trans (hgap i (a i) hai)
  dsimp [PlaneGrid.thickenedBox]
  split_ifs with hgL
  · exact Or.inl rfl
  · right
    let g := planeGap (G.planes i) (G.nonempty i) (a i)
    change 0 < g + 2 * T ∧ g + 2 * T < L ∧
      a i - (T : ZMod L) ∈ (G.secondGrid T).planes i ∧
      a i - (T : ZMod L) + ((g + 2 * T : ℕ) : ZMod L) ∈ (G.secondGrid T).planes i
    have hg_lt : g < L := lt_of_le_of_ne (planeGap_le_L (G.planes i) (G.nonempty i) (a i)) hgL
    let b := a i + (g : ZMod L)
    have hbP : b ∈ G.planes i := add_planeGap_mem (G.nonempty i) hai
    have hba_ne : b ≠ a i := by
      intro he
      have hv : (b - a i).val = g := by
        dsimp [b]; rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hg_lt]
      rw [he, sub_self, ZMod.val_zero] at hv; omega
    have hrem : 4 * T ≤ L - g := by
      have h1 : 4 * T ≤ (a i - b).val :=
        h4T.trans ((hgap i b hbP).trans (planeGap_le_sub (G.nonempty i) hai hba_ne.symm))
      let _ : NeZero (b - a i) := ⟨sub_ne_zero.mpr hba_ne⟩
      have h2 : (a i - b).val = L - (b - a i).val := by
        have : a i - b = -(b - a i) := by abel
        rw [this, ZMod.val_neg_of_ne_zero]
      have h3 : (b - a i).val = g := by
        dsimp [b]; rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hg_lt]
      omega
    refine ⟨by omega, by omega, ?_, ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hai)
    · have hend : a i - (T : ZMod L) + ((g + 2 * T : ℕ) : ZMod L) = b + (T : ZMod L) := by
        dsimp [b]; push_cast; ring
      rw [hend]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hbP)

lemma PlaneGrid.secondGrid_isBoxUnion_outerSet {d L h T : ℕ} [NeZero L]
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hT : 1 ≤ T) (h4T : 4 * T ≤ h)
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O) :
    (G.secondGrid T).IsBoxUnion (outerSet T O) := by
  rw [outerSet_eq_compl_thickenedSet]
  exact (G.secondGrid_isBoxUnion_thickenedSet hgap hT h4T hO).compl

lemma secondSurface_isBoxUnion {d L m l h T : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (ω' : PartSample d L m l)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hlT : l ≤ T) (h4T : 4 * T ≤ h)
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O) (v : Site d L) :
    (((G.shift v).secondGrid T).snap m l ω').IsBoxUnion (secondSurface m l T O v ω') := by
  have hT : 1 ≤ T := hp.l_pos.trans hlT
  have hQgap : (G.secondGrid T).HasMinGap (2 * l) := fun i p hp' =>
    (Nat.mul_le_mul_left 2 hlT).trans (G.secondGrid_hasMinGap hgap hT h4T i p hp')
  rw [← G.secondGrid_shift T v]
  exact snappedSurface_isBoxUnion hp ω' hQgap
    (G.secondGrid_isBoxUnion_outerSet hgap hT h4T hO) v

/-! ## Snapping large boxes and Lemma 8.1(a), (b) for `I` and `I'` -/

/-- Snapped version of a `TorusBox` whose coordinate endpoints lie in `Q.planes i`. -/
def snapEndpointBox {d L : ℕ} [NeZero L] (m l : ℕ) (ω : PartSample d L m l)
    (B : TorusBox d L) : TorusBox d L where
  corner i := snapNext L m l (ω i) (B.corner i)
  side i :=
    if B.side i = L then L
    else B.side i + snapOffset L m l (ω i) (B.corner i + (B.side i : ZMod L))
                  - snapOffset L m l (ω i) (B.corner i)

lemma snapCells_torusBox_eq_snapEndpointBox {d L m l : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (ω : PartSample d L m l)
    {Q : PlaneGrid d L} (hQgap : Q.HasMinGap (2 * l))
    (B : TorusBox d L)
    (hB : ∀ i : Fin d, B.side i = L ∨
      (2 * l ≤ B.side i ∧ B.side i < L ∧
        B.corner i ∈ Q.planes i ∧ B.corner i + (B.side i : ZMod L) ∈ Q.planes i)) :
    snapCells m l ω B.sites = (snapEndpointBox m l ω B).sites := by
  have h1D : ∀ i : Fin d,
      torusIco ((snapEndpointBox m l ω B).corner i) ((snapEndpointBox m l ω B).side i) =
      (Finset.univ.filter fun j : Fin m =>
        coordEnd L m l (ω i) j ∈ torusIco (B.corner i) (B.side i)).biUnion
          (coordCell L m l (ω i)) := by
    intro i
    dsimp [snapEndpointBox]
    rcases hB i with hL | ⟨hlo, hlt, hc, hd⟩
    · simp only [hL, ↓reduceIte]
      rw [torusIco_univ _ le_rfl, torusIco_univ (B.corner i) le_rfl]
      have hfilt : (Finset.univ.filter fun j : Fin m =>
          coordEnd L m l (ω i) j ∈ (Finset.univ : Finset (ZMod L))) = Finset.univ :=
        Finset.filter_true_of_mem fun _ _ => Finset.mem_univ _
      rw [hfilt, biUnion_coordCell hp (ω i)]
    · simp only [hlt.ne, ↓reduceIte]
      let c := B.corner i
      let len := B.side i
      let d_pt := c + (len : ZMod L)
      have hdc_val : (d_pt - c).val = len := by
        dsimp [d_pt]; rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hlt]
      have hdc_ne : d_pt ≠ c := by
        intro he; rw [he, sub_self, ZMod.val_zero] at hdc_val; have := hp.l_pos; omega
      have hcd_ge : 2 * l ≤ (c - d_pt).val :=
        (hQgap i d_pt hd).trans (planeGap_le_sub (Q.nonempty i) hc hdc_ne.symm)
      let Pair : Finset (ZMod L) := {c, d_pt}
      have hPair : Pair.Nonempty := ⟨c, by simp [Pair]⟩
      have hPair_gap_c : planeGap Pair hPair c = len := by
        apply le_antisymm
        · have := planeGap_le_sub hPair (by simp [Pair] : d_pt ∈ Pair) hdc_ne
          rwa [hdc_val] at this
        · let img := Pair.image fun q => if q = c then L else (q - c).val
          obtain ⟨q, hq, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem img (hPair.image _))
          change (if q = c then L else (q - c).val) = planeGap Pair hPair c at hmin
          rw [← hmin]
          rcases Finset.mem_insert.mp hq with rfl | hqd
          · simp only [↓reduceIte]; exact hlt.le
          · rw [Finset.mem_singleton.mp hqd]; simp [hdc_ne, hdc_val]
      have hPair_gap : ∀ p ∈ Pair, 2 * l ≤ planeGap Pair hPair p := by
        intro p hpP
        rcases Finset.mem_insert.mp hpP with rfl | hpd
        · rw [hPair_gap_c]; exact hlo
        · rw [Finset.mem_singleton.mp hpd]
          let img := Pair.image fun q => if q = d_pt then L else (q - d_pt).val
          obtain ⟨q, hq, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem img (hPair.image _))
          change (if q = d_pt then L else (q - d_pt).val) = planeGap Pair hPair d_pt at hmin
          rw [← hmin]
          rcases Finset.mem_insert.mp hq with rfl | hqd
          · simp [hdc_ne.symm, hcd_ge]
          · rw [Finset.mem_singleton.mp hqd]
            simp only [↓reduceIte]
            exact hcd_ge.trans (ZMod.val_lt _).le
      have hsnap := planeInterval_snapped_eq_biUnion_coordCell hp (ω i) hPair hPair_gap
        (by simp [Pair] : c ∈ Pair)
      have hgap_snap := planeGap_snapped hp (ω i) hPair hPair_gap (by simp [Pair] : c ∈ Pair)
      dsimp only at hgap_snap
      rw [hPair_gap_c] at hgap_snap
      have hlen_ne : len ≠ L := hlt.ne
      simp only [hlen_ne, ↓reduceIte] at hgap_snap
      rw [planeInterval, hgap_snap] at hsnap
      rw [planeInterval, hPair_gap_c] at hsnap
      exact hsnap
  ext x
  rw [TorusBox.mem_sites_iff]
  simp_rw [h1D]
  simp only [snapCells, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    TorusBox.mem_sites_iff, mem_cell_iff, cellCorner]
  constructor
  · rintro ⟨J, hJ_end, hJ_x⟩ i
    exact ⟨J i, hJ_end i, hJ_x i⟩
  · intro hx
    choose J hJ_end hJ_x using hx
    exact ⟨J, hJ_end, hJ_x⟩

/-- 1D large-interval witness around `x : ZMod L` inside `outerSet` before snapping. -/
private lemma exists_outer_coord_interval {L h T : ℕ} [NeZero L]
    {S : Finset (ZMod L)} (hS : S.Nonempty)
    (hgap : ∀ p ∈ S, h ≤ planeGap S hS p) (hT : 1 ≤ T) (h4T : 4 * T ≤ h)
    (x : ZMod L) :
    let S' := S.image (· - (T : ZMod L)) ∪ S.image (· + (T : ZMod L))
    ∃ c : ZMod L, ∃ len : ℕ,
      x ∈ torusIco c len ∧ h - 2 * T ≤ len ∧
      (len = L ∨ (2 * T ≤ len ∧ len < L ∧ c ∈ S' ∧ c + (len : ZMod L) ∈ S')) ∧
      ∀ z ∈ torusIco c len, ∀ p ∈ S,
        (∃ y ∈ planeInterval S hS p, circleDist z y ≤ T) →
        (∃ y' ∈ planeInterval S hS p, circleDist x y' ≤ T) := by
  intro S'
  have hx_cov : x ∈ S.biUnion (planeInterval S hS) := by
    rw [biUnion_planeInterval S hS]; exact Finset.mem_univ x
  obtain ⟨a, haS, hxa⟩ := Finset.mem_biUnion.mp hx_cov
  let g := planeGap S hS a
  have hg_ge : h ≤ g := hgap a haS
  have h4T_g : 4 * T ≤ g := h4T.trans hg_ge
  have hxa_lt : (x - a).val < g := by rwa [planeInterval, mem_torusIco] at hxa
  by_cases hgL : g = L
  · refine ⟨a - (T : ZMod L), L, ?_, ?_, Or.inl rfl, ?_⟩
    · rw [torusIco_univ _ le_rfl]; exact Finset.mem_univ x
    · have : h ≤ L := hg_ge.trans (hgL.le)
      omega
    · intro z _ p hpS ⟨y, hy, _⟩
      have hpa : p = a := by
        by_contra hne
        exact Finset.disjoint_left.mp (planeInterval_pairwiseDisjoint S hS hpS haS hne)
          hy (by rw [planeInterval, torusIco_univ a hgL.ge]; exact Finset.mem_univ y)
      subst hpa
      exact ⟨x, hxa, by simp [circleDist_self]⟩
  · have hg_lt : g < L := lt_of_le_of_ne (planeGap_le_L S hS a) hgL
    let b := a + (g : ZMod L)
    have hbS : b ∈ S := add_planeGap_mem hS haS
    have hba_val : (b - a).val = g := by
      dsimp [b]; rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hg_lt]
    have hba_ne : b ≠ a := by
      intro he; rw [he, sub_self, ZMod.val_zero] at hba_val; omega
    have hrem : 4 * T ≤ L - g := by
      have h1 : 4 * T ≤ (a - b).val :=
        h4T.trans ((hgap b hbS).trans (planeGap_le_sub hS haS hba_ne.symm))
      let _ : NeZero (b - a) := ⟨sub_ne_zero.mpr hba_ne⟩
      have h2 : (a - b).val = L - (b - a).val := by
        have : a - b = -(b - a) := by abel
        rw [this, ZMod.val_neg_of_ne_zero]
      omega
    -- Two-interval helper: when `p₁ ∈ S`, `g₁ = planeGap S hS p₁ < L`, `p₂ = p₁ + g₁ ∈ S`,
    -- `g₂ = planeGap S hS p₂ < L`, any `z ∈ torusIco (p₁ + T) (g₁ + g₂ - 2 T)` only reaches `p₁` or `p₂`.
    have htwo : ∀ p₁ ∈ S,
        let g₁ := planeGap S hS p₁
        g₁ < L →
        let p₂ := p₁ + (g₁ : ZMod L)
        let g₂ := planeGap S hS p₂
        g₂ < L →
        ∀ z ∈ torusIco (p₁ + (T : ZMod L)) (g₁ + g₂ - 2 * T),
        ∀ p ∈ S, (∃ y ∈ planeInterval S hS p, circleDist z y ≤ T) → (p = p₁ ∨ p = p₂) := by
      intro p₁ hp₁ g₁ hg₁_lt p₂ g₂ hg₂_lt z hz p hpS ⟨y, hyp, hzy⟩
      have hp₂S : p₂ ∈ S := add_planeGap_mem hS hp₁
      have hg₁_ge : 4 * T ≤ g₁ := h4T.trans (hgap p₁ hp₁)
      have hg₂_ge : 4 * T ≤ g₂ := h4T.trans (hgap p₂ hp₂S)
      have hg₁₂_le : g₁ + g₂ ≤ L := by
        have hp₂_ne : p₂ ≠ p₁ := by
          intro he
          have hv : (p₂ - p₁).val = g₁ := by
            dsimp [p₂]; rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hg₁_lt]
          rw [he, sub_self, ZMod.val_zero] at hv; omega
        have hsum : g₁ + g₂ = ∑ q ∈ ({p₁, p₂} : Finset (ZMod L)), planeGap S hS q := by
          rw [Finset.sum_pair hp₂_ne.symm]
        calc
          g₁ + g₂ = ∑ q ∈ ({p₁, p₂} : Finset (ZMod L)), planeGap S hS q := hsum
          _ ≤ ∑ q ∈ S, planeGap S hS q := Finset.sum_le_sum_of_subset_of_nonneg
            (by intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq'; exact hp₁; rw [Finset.mem_singleton.mp hq']; exact hp₂S)
            (fun _ _ _ => Nat.zero_le _)
          _ = L := sum_planeGap S hS
      rw [mem_torusIco] at hz
      have hzp₁ : (z - p₁).val = T + (z - (p₁ + (T : ZMod L))).val := by
        have hsum_lt : T + (z - (p₁ + (T : ZMod L))).val < L := by omega
        have heq : z - p₁ = (((T + (z - (p₁ + (T : ZMod L))).val : ℕ) : ZMod L)) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val]; abel
        rw [heq, ZMod.val_natCast_of_lt hsum_lt]
      have hyp₁_lt : (y - p₁).val < g₁ + g₂ := by
        rcases min_le_iff.mp hzy with h1 | h2
        · have hle : (z - y).val ≤ (z - p₁).val := by omega
          have heq : y - p₁ = (z - p₁) - (z - y) := by abel
          rw [heq, ZMod.val_sub hle]
          omega
        · by_cases hzy0 : z = y
          · subst hzy0; omega
          · let _ : NeZero (z - y) := ⟨sub_ne_zero.mpr hzy0⟩
            have hyz : (y - z).val = L - (z - y).val := by
              have : y - z = -(z - y) := by abel
              rw [this, ZMod.val_neg_of_ne_zero]
            have hsum_lt : (z - p₁).val + (y - z).val < L := by omega
            have heq : y - p₁ = (z - p₁) + (y - z) := by abel
            rw [heq, ZMod.val_add_of_lt hsum_lt]
            omega
      have hy_in : y ∈ planeInterval S hS p₁ ∪ planeInterval S hS p₂ := by
        rw [Finset.mem_union, planeInterval, planeInterval, mem_torusIco, mem_torusIco]
        by_cases hlt1 : (y - p₁).val < g₁
        · exact Or.inl hlt1
        · right
          have hge1 : g₁ ≤ (y - p₁).val := Nat.le_of_not_lt hlt1
          have hp₂p₁ : (p₂ - p₁).val = g₁ := by
            dsimp [p₂]; rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hg₁_lt]
          have hyp₂ : (y - p₂).val = (y - p₁).val - g₁ := by
            have := zmod_val_sub_rel (a := p₁) (b := p₂) (c := y) (by rw [hp₂p₁]; exact hge1)
            rwa [hp₂p₁] at this
          rw [hyp₂]; omega
      rcases Finset.mem_union.mp hy_in with hy1 | hy2
      · left
        by_contra hne
        exact Finset.disjoint_left.mp (planeInterval_pairwiseDisjoint S hS hpS hp₁ hne) hyp hy1
      · right
        by_contra hne
        exact Finset.disjoint_left.mp (planeInterval_pairwiseDisjoint S hS hpS hp₂S hne) hyp hy2
    by_cases hlo_x : (x - a).val < T
    · -- Subcase 1b: `x` is within `< T` of `a`, use `[p_prev + T, b - T)`
      have ham1_cov : a - 1 ∈ S.biUnion (planeInterval S hS) := by
        rw [biUnion_planeInterval S hS]; exact Finset.mem_univ _
      obtain ⟨p₀, hp₀S, ham1⟩ := Finset.mem_biUnion.mp ham1_cov
      let g₀ := planeGap S hS p₀
      have hg₀_ge : 4 * T ≤ g₀ := h4T.trans (hgap p₀ hp₀S)
      have hp₀_ne : p₀ ≠ a := by
        intro he; subst p₀
        rw [planeInterval, mem_torusIco] at ham1
        have hsub : a - 1 - a = (-1 : ZMod L) := by abel
        rw [hsub] at ham1
        have _ : Fact (1 < L) := ⟨by omega⟩
        let _ : NeZero (1 : ZMod L) := ⟨one_ne_zero⟩
        rw [ZMod.val_neg_of_ne_zero, ZMod.val_one] at ham1
        omega
      have hg₀_lt : g₀ < L := by
        have := planeGap_le_sub hS haS hp₀_ne.symm
        exact this.trans_lt (ZMod.val_lt _)
      have hp₀_next : p₀ + (g₀ : ZMod L) = a := by
        have h1 : ((a - 1) - p₀).val < g₀ := by rwa [planeInterval, mem_torusIco] at ham1
        have h2 : g₀ ≤ (a - p₀).val := planeGap_le_sub hS haS hp₀_ne.symm
        have _ : Fact (1 < L) := ⟨by omega⟩
        have hadd1 : (((a - 1 - p₀).val + 1 : ℕ) : ZMod L) = a - p₀ := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]; abel
        have hltL : (a - 1 - p₀).val + 1 < L := by
          by_contra! hgeL
          have hvalL : (a - 1 - p₀).val + 1 = L := by
            have := ZMod.val_lt (a - 1 - p₀); omega
          rw [hvalL, CharP.cast_eq_zero] at hadd1
          exact hp₀_ne (sub_eq_zero.mp hadd1.symm).symm
        have hap₀ : (a - p₀).val = (a - 1 - p₀).val + 1 := by
          rw [← hadd1, ZMod.val_natCast_of_lt hltL]
        have heq_g₀ : g₀ = (a - p₀).val := by omega
        rw [heq_g₀, ZMod.natCast_zmod_val]; abel
      have hg₀g_le : g₀ + g ≤ L := by
        calc
          g₀ + g = ∑ q ∈ ({p₀, a} : Finset (ZMod L)), planeGap S hS q := by
            rw [Finset.sum_pair hp₀_ne]
          _ ≤ ∑ q ∈ S, planeGap S hS q := Finset.sum_le_sum_of_subset_of_nonneg
            (by intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq'; exact hp₀S; rw [Finset.mem_singleton.mp hq']; exact haS)
            (fun _ _ _ => Nat.zero_le _)
          _ = L := sum_planeGap S hS
      let c := p₀ + (T : ZMod L)
      let len := g₀ + g - 2 * T
      refine ⟨c, len, ?_, by omega, Or.inr ⟨by omega, by omega, ?_, ?_⟩, ?_⟩
      · rw [mem_torusIco]
        have hsum_lt : (g₀ - T) + (x - a).val < L := by omega
        have heq : x - c = ((((g₀ - T) + (x - a).val : ℕ) : ZMod L)) := by
          dsimp [c]
          rw [← hp₀_next] at hxa_lt ⊢
          rw [Nat.cast_add, Nat.cast_sub (by omega : T ≤ g₀), ZMod.natCast_zmod_val]
          abel
        rw [heq, ZMod.val_natCast_of_lt hsum_lt]
        omega
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp₀S)
      · have hend : c + (len : ZMod L) = b - (T : ZMod L) := by
          dsimp [c, len, b]
          rw [← hp₀_next, Nat.cast_sub (by omega : 2 * T ≤ g₀ + g), Nat.cast_add]
          push_cast; ring
        rw [hend]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hbS)
      · intro z hz p hpS hreach
        have hg_lt' : planeGap S hS (p₀ + (planeGap S hS p₀ : ZMod L)) < L := by
          change planeGap S hS (p₀ + (g₀ : ZMod L)) < L
          rw [hp₀_next]; exact hg_lt
        have hz' : z ∈ torusIco (p₀ + (T : ZMod L))
            (planeGap S hS p₀ + planeGap S hS (p₀ + (planeGap S hS p₀ : ZMod L)) - 2 * T) := by
          change z ∈ torusIco c (g₀ + planeGap S hS (p₀ + (g₀ : ZMod L)) - 2 * T)
          rw [hp₀_next]; exact hz
        have hp_or := htwo p₀ hp₀S hg₀_lt hg_lt' z hz' p hpS hreach
        rcases hp_or with rfl | hpa
        · refine ⟨a - 1, ham1, ?_⟩
          unfold circleDist
          apply le_trans (min_le_left _ _)
          have _ : Fact (1 < L) := ⟨by omega⟩
          have hsum_lt : (x - a).val + 1 < L := by omega
          have heq : x - (a - 1) = ((((x - a).val + 1 : ℕ) : ZMod L)) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]; abel
          rw [heq, ZMod.val_natCast_of_lt hsum_lt]
          omega
        · rw [hp₀_next] at hpa
          subst hpa
          exact ⟨x, hxa, by simp [circleDist_self]⟩
    · by_cases hhi_x : g - T ≤ (x - a).val
      · -- Subcase 1c: `x` is within `≤ T` of `b`, use `[a + T, next(b) - T)`
        let g₂ := planeGap S hS b
        have hg₂_ge : 4 * T ≤ g₂ := h4T.trans (hgap b hbS)
        have hg₂_lt : g₂ < L := by
          have := planeGap_le_sub hS haS hba_ne.symm
          exact this.trans_lt (ZMod.val_lt _)
        have hgg₂_le : g + g₂ ≤ L := by
          calc
            g + g₂ = ∑ q ∈ ({a, b} : Finset (ZMod L)), planeGap S hS q := by
              rw [Finset.sum_pair hba_ne.symm]
            _ ≤ ∑ q ∈ S, planeGap S hS q := Finset.sum_le_sum_of_subset_of_nonneg
              (by intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq'; exact haS; rw [Finset.mem_singleton.mp hq']; exact hbS)
              (fun _ _ _ => Nat.zero_le _)
            _ = L := sum_planeGap S hS
        let c := a + (T : ZMod L)
        let len := g + g₂ - 2 * T
        let b₂ := b + (g₂ : ZMod L)
        have hb₂S : b₂ ∈ S := add_planeGap_mem hS hbS
        refine ⟨c, len, ?_, by omega, Or.inr ⟨by omega, by omega, ?_, ?_⟩, ?_⟩
        · rw [mem_torusIco]
          have hle_T : T ≤ (x - a).val := Nat.le_of_not_lt hlo_x
          have heq : x - c = ((((x - a).val - T : ℕ) : ZMod L)) := by
            dsimp [c]; rw [Nat.cast_sub hle_T, ZMod.natCast_zmod_val]; abel
          rw [heq, ZMod.val_natCast_of_lt (by omega)]
          omega
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ haS)
        · have hend : c + (len : ZMod L) = b₂ - (T : ZMod L) := by
            dsimp [c, len, b₂, b]
            rw [Nat.cast_sub (by omega : 2 * T ≤ g + g₂), Nat.cast_add]
            push_cast; ring
          rw [hend]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb₂S)
        · intro z hz p hpS hreach
          rcases htwo a haS hg_lt hg₂_lt z hz p hpS hreach with rfl | rfl
          · exact ⟨x, hxa, by simp [circleDist_self]⟩
          · refine ⟨b, self_mem_torusIco b (by omega : 0 < g₂), ?_⟩
            rw [circleDist_comm]
            unfold circleDist
            apply le_trans (min_le_left _ _)
            have hbx : (b - x).val = g - (x - a).val := by
              have := zmod_val_sub_rel (a := a) (b := x) (c := b) (by rw [hba_val]; exact hxa_lt.le)
              rwa [hba_val] at this
            rw [hbx]; omega
      · -- Subcase 1a: `T ≤ (x - a).val < g - T`, use `[a + T, b - T)`
        let c := a + (T : ZMod L)
        let len := g - 2 * T
        have hle_T : T ≤ (x - a).val := Nat.le_of_not_lt hlo_x
        have hlt_gT : (x - a).val < g - T := Nat.lt_of_not_le hhi_x
        refine ⟨c, len, ?_, by omega, Or.inr ⟨by omega, by omega, ?_, ?_⟩, ?_⟩
        · rw [mem_torusIco]
          have heq : x - c = ((((x - a).val - T : ℕ) : ZMod L)) := by
            dsimp [c]; rw [Nat.cast_sub hle_T, ZMod.natCast_zmod_val]; abel
          rw [heq, ZMod.val_natCast_of_lt (by omega)]
          omega
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ haS)
        · have hend : c + (len : ZMod L) = b - (T : ZMod L) := by
            dsimp [c, len, b]
            rw [Nat.cast_sub (by omega : 2 * T ≤ g)]
            push_cast; ring
          rw [hend]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hbS)
        · intro z hz p hpS ⟨y, hyp, hzy⟩
          rw [mem_torusIco] at hz
          have hza : (z - a).val = T + (z - c).val := by
            have heq : z - a = (((T + (z - c).val : ℕ) : ZMod L)) := by
              dsimp [c]; rw [Nat.cast_add, ZMod.natCast_zmod_val]; abel
            rw [heq, ZMod.val_natCast_of_lt (by omega)]
          have hya_in : y ∈ planeInterval S hS a := by
            rw [planeInterval, mem_torusIco]
            rcases min_le_iff.mp hzy with h1 | h2
            · have hle : (z - y).val ≤ (z - a).val := by omega
              have heq : y - a = (z - a) - (z - y) := by abel
              rw [heq, ZMod.val_sub hle]
              omega
            · by_cases hzy0 : z = y
              · subst hzy0; omega
              · let _ : NeZero (z - y) := ⟨sub_ne_zero.mpr hzy0⟩
                have hyz : (y - z).val = L - (z - y).val := by
                  have : y - z = -(z - y) := by abel
                  rw [this, ZMod.val_neg_of_ne_zero]
                have hsum_lt : (z - a).val + (y - z).val < L := by omega
                have heq : y - a = (z - a) + (y - z) := by abel
                rw [heq, ZMod.val_add_of_lt hsum_lt]
                omega
          have hpa : p = a := by
            by_contra hne
            exact Finset.disjoint_left.mp (planeInterval_pairwiseDisjoint S hS hpS haS hne) hyp hya_in
          subst hpa
          exact ⟨x, hxa, by simp [circleDist_self]⟩

/-- Lemma 8.1(a) for `I` and `E = Iᶜ`: both sets are unions of periodic boxes
with all sides `s` satisfying `q ≤ 4 * s`. -/
theorem snappedSurface_box_union_sides {d L q m l h : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (ω : PartSample d L m l)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O) (v : Site d L) :
    (∃ Bs : Finset (TorusBox d L),
      snappedSurface m l O v ω = Bs.biUnion TorusBox.sites ∧
      ∀ B ∈ Bs, ∀ i : Fin d, q ≤ 4 * B.side i) ∧
    (∃ Bs : Finset (TorusBox d L),
      (snappedSurface m l O v ω)ᶜ = Bs.biUnion TorusBox.sites ∧
      ∀ B ∈ Bs, ∀ i : Fin d, q ≤ 4 * B.side i) := by
  have h2l_h : 2 * l ≤ h := by omega
  have hsub : ∀ {U : Finset (Site d L)}, G.IsBoxUnion U →
      ∃ Bs : Finset (TorusBox d L),
        snappedSurface m l U v ω = Bs.biUnion TorusBox.sites ∧
        ∀ B ∈ Bs, ∀ i : Fin d, q ≤ 4 * B.side i := by
    intro U hU
    let Q := (G.shift v).snap m l ω
    obtain ⟨S, hS, heq⟩ := snappedSurface_isBoxUnion hp ω
      (fun i p hp' => h2l_h.trans (hgap i p hp')) hU v
    have hQgap : Q.HasMinGap (h - (2 * l - 1)) :=
      PlaneGrid.snap_hasMinGap hp ω (G.shift_hasMinGap hgap v) h2l_h
    refine ⟨S.image Q.box, ?_, ?_⟩
    · rw [heq]
      ext x
      dsimp only [Q]
      simp
    · intro B hB i
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
      have hbi : b i ∈ Q.planes i := Fintype.mem_piFinset.mp (hS hb) i
      have hgi : h - (2 * l - 1) ≤ (Q.box b).side i := hQgap i (b i) hbi
      omega
  refine ⟨hsub hO, ?_⟩
  rw [compl_snappedSurface hp O v ω]
  exact hsub hO.compl

/-- Lemma 8.1(a) for the second surface `I'` and `E' = I'ᶜ`: both sets are unions of
periodic boxes with all sides `s` satisfying `q ≤ 4 * s`. -/
theorem secondSurface_box_union_sides {d L q m l h T : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (ω' : PartSample d L m l)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h)
    (hlT : l ≤ T) (hTq : 16 * T ≤ q)
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O) (v : Site d L) :
    (∃ Bs : Finset (TorusBox d L),
      secondSurface m l T O v ω' = Bs.biUnion TorusBox.sites ∧
      ∀ B ∈ Bs, ∀ i : Fin d, q ≤ 4 * B.side i) ∧
    (∃ Bs : Finset (TorusBox d L),
      (secondSurface m l T O v ω')ᶜ = Bs.biUnion TorusBox.sites ∧
      ∀ B ∈ Bs, ∀ i : Fin d, q ≤ 4 * B.side i) := by
  have hT : 1 ≤ T := hp.l_pos.trans hlT
  have h4T : 4 * T ≤ h := by omega
  let Gv := G.shift v
  have hGv_gap : Gv.HasMinGap h := G.shift_hasMinGap hgap v
  have hOv : Gv.IsBoxUnion (shiftSet O v) := G.shift_isBoxUnion hO v
  let Q := Gv.secondGrid T
  have hQ_gap : Q.HasMinGap (2 * l) := fun i p hp' =>
    (Nat.mul_le_mul_left 2 hlT).trans (Gv.secondGrid_hasMinGap hGv_gap hT h4T i p hp')
  constructor
  · -- First part: `I'`
    unfold secondSurface snappedSurface
    rw [← outerSet_shiftSet]
    let U := outerSet T (shiftSet O v)
    obtain ⟨S_sel, hS_sel, hOv_eq⟩ := hOv
    have hex : ∀ x ∈ U, ∃ B : TorusBox d L,
        x ∈ B.sites ∧ B.sites ⊆ U ∧
        (∀ i : Fin d, h - 2 * T ≤ B.side i) ∧
        (∀ i : Fin d, B.side i = L ∨
          (2 * l ≤ B.side i ∧ B.side i < L ∧
            B.corner i ∈ Q.planes i ∧ B.corner i + (B.side i : ZMod L) ∈ Q.planes i)) := by
      intro x hxU
      have hcoord (i : Fin d) :=
        exists_outer_coord_interval (Gv.nonempty i) (hGv_gap i) hT h4T (x i)
      choose c len hxc hlen_ge h_end h_reach using hcoord
      refine ⟨⟨c, len⟩, (TorusBox.mem_sites_iff _ _).mpr hxc, ?_, hlen_ge, fun i => ?_⟩
      · intro z hz
        rw [TorusBox.mem_sites_iff] at hz
        dsimp only [U] at hxU ⊢
        rw [outerSet_eq_compl_thickenedSet, Finset.mem_compl] at hxU ⊢
        intro hz_th
        apply hxU
        obtain ⟨_, y, hyOv, hzy⟩ := Finset.mem_filter.mp hz_th
        rw [hOv_eq, Finset.mem_biUnion] at hyOv
        obtain ⟨a, haS, hya⟩ := hyOv
        rw [PlaneGrid.mem_box_sites_iff] at hya
        rw [torusMaxDist_le_iff] at hzy
        have hy' (i : Fin d) :
            ∃ y'_i ∈ planeInterval (Gv.planes i) (Gv.nonempty i) (a i),
              circleDist (x i) y'_i ≤ T :=
          h_reach i (z i) (hz i) (a i) (Fintype.mem_piFinset.mp (hS_sel haS) i) ⟨y i, hya i, hzy i⟩
        choose y' hy'_int hy'_dist using hy'
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, y', ?_, (torusMaxDist_le_iff x y' T).mpr hy'_dist⟩
        rw [hOv_eq, Finset.mem_biUnion]
        exact ⟨a, haS, (Gv.mem_box_sites_iff a y').mpr hy'_int⟩
      · rcases h_end i with hL | ⟨h2T_le, hltL, hcQ, hdQ⟩
        · exact Or.inl hL
        · exact Or.inr ⟨(Nat.mul_le_mul_left 2 hlT).trans h2T_le, hltL, hcQ, hdQ⟩
    choose B hBx hBsub hBside hBend using fun x : ↥U => hex x.1 x.2
    have hU_eq : U = U.attach.biUnion (fun x => (B x).sites) := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hy; exact ⟨y, hy, hBx ⟨y, hy⟩⟩
      · rintro ⟨x, hx, hyB⟩; exact hBsub ⟨x, hx⟩ hyB
    refine ⟨U.attach.image (fun x => snapEndpointBox m l ω' (B x)), ?_, ?_⟩
    · change snapCells m l ω' U = _
      conv_lhs => rw [hU_eq]
      rw [snapCells_biUnion]
      calc
        U.attach.biUnion (fun x => snapCells m l ω' (B x).sites)
          = U.attach.biUnion (fun x => (snapEndpointBox m l ω' (B x)).sites) := by
            refine Finset.biUnion_congr rfl fun x _ => ?_
            exact snapCells_torusBox_eq_snapEndpointBox hp ω' hQ_gap (B x) (hBend x)
        _ = (U.attach.image (fun x => snapEndpointBox m l ω' (B x))).biUnion TorusBox.sites := by
            ext y; simp
    · intro W hW i
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hW
      have hs := hBside x i
      have hδ := snapOffset_lt_two_l hp (ω' i) ((B x).corner i)
      have hL_ge : h - 2 * T ≤ L := hs.trans (by
        rcases hBend x i with hL | ⟨_, hlt, _, _⟩ <;> omega)
      dsimp [snapEndpointBox]
      split_ifs with hL
      · omega
      · omega
  · -- Second part: `E' = I'ᶜ`
    unfold secondSurface
    rw [compl_snappedSurface hp, outerSet_eq_compl_thickenedSet, compl_compl]
    unfold snappedSurface
    rw [← thickenedSet_shiftSet]
    obtain ⟨S_sel, hS_sel, hOv_eq⟩ := hOv
    have hth_eq : thickenedSet T (shiftSet O v) =
        S_sel.biUnion (fun a => (Gv.thickenedBox T a).sites) := by
      rw [hOv_eq]
      ext x
      simp only [thickenedSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨y, ⟨a, ha, hya⟩, hxy⟩
        refine ⟨a, ha, ?_⟩
        rw [Gv.thickenedBox_sites hGv_gap hT h4T (hS_sel ha)]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, y, hya, hxy⟩
      · rintro ⟨a, ha, hxa⟩
        rw [Gv.thickenedBox_sites hGv_gap hT h4T (hS_sel ha)] at hxa
        obtain ⟨_, y, hya, hxy⟩ := Finset.mem_filter.mp hxa
        exact ⟨y, ⟨a, ha, hya⟩, hxy⟩
    have hBend : ∀ a ∈ S_sel, ∀ i : Fin d,
        (Gv.thickenedBox T a).side i = L ∨
        (2 * l ≤ (Gv.thickenedBox T a).side i ∧ (Gv.thickenedBox T a).side i < L ∧
          (Gv.thickenedBox T a).corner i ∈ Q.planes i ∧
          (Gv.thickenedBox T a).corner i + ((Gv.thickenedBox T a).side i : ZMod L) ∈ Q.planes i) := by
      intro a ha i
      have hai : a i ∈ Gv.planes i := Fintype.mem_piFinset.mp (hS_sel ha) i
      have hg_ge : h ≤ planeGap (Gv.planes i) (Gv.nonempty i) (a i) := hGv_gap i (a i) hai
      dsimp [PlaneGrid.thickenedBox]
      split_ifs with hgL
      · exact Or.inl rfl
      · right
        let g := planeGap (Gv.planes i) (Gv.nonempty i) (a i)
        change 2 * l ≤ g + 2 * T ∧ g + 2 * T < L ∧
          a i - (T : ZMod L) ∈ Q.planes i ∧
          a i - (T : ZMod L) + ((g + 2 * T : ℕ) : ZMod L) ∈ Q.planes i
        have hg_lt : g < L := lt_of_le_of_ne (planeGap_le_L (Gv.planes i) (Gv.nonempty i) (a i)) hgL
        let b := a i + (g : ZMod L)
        have hbP : b ∈ Gv.planes i := add_planeGap_mem (Gv.nonempty i) hai
        have hba_ne : b ≠ a i := by
          intro he
          have hv : (b - a i).val = g := by
            dsimp [b]; rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hg_lt]
          rw [he, sub_self, ZMod.val_zero] at hv; omega
        have hrem : 4 * T ≤ L - g := by
          have h1 : 4 * T ≤ (a i - b).val :=
            h4T.trans ((hGv_gap i b hbP).trans (planeGap_le_sub (Gv.nonempty i) hai hba_ne.symm))
          let _ : NeZero (b - a i) := ⟨sub_ne_zero.mpr hba_ne⟩
          have h2 : (a i - b).val = L - (b - a i).val := by
            have : a i - b = -(b - a i) := by abel
            rw [this, ZMod.val_neg_of_ne_zero]
          have h3 : (b - a i).val = g := by
            dsimp [b]; rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hg_lt]
          omega
        refine ⟨by omega, by omega,
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hai), ?_⟩
        have hend : a i - (T : ZMod L) + ((g + 2 * T : ℕ) : ZMod L) = b + (T : ZMod L) := by
          dsimp [b]; push_cast; ring
        rw [hend]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hbP)
    refine ⟨S_sel.image (fun a => snapEndpointBox m l ω' (Gv.thickenedBox T a)), ?_, ?_⟩
    · rw [hth_eq, snapCells_biUnion]
      calc
        S_sel.biUnion (fun a => snapCells m l ω' (Gv.thickenedBox T a).sites)
          = S_sel.biUnion (fun a => (snapEndpointBox m l ω' (Gv.thickenedBox T a)).sites) := by
            refine Finset.biUnion_congr rfl fun a ha => ?_
            exact snapCells_torusBox_eq_snapEndpointBox hp ω' hQ_gap (Gv.thickenedBox T a) (hBend a ha)
        _ = (S_sel.image (fun a => snapEndpointBox m l ω' (Gv.thickenedBox T a))).biUnion
              TorusBox.sites := by
            ext y; simp
    · intro W hW i
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hW
      have hai : a i ∈ Gv.planes i := Fintype.mem_piFinset.mp (hS_sel ha) i
      have hg_ge : h ≤ planeGap (Gv.planes i) (Gv.nonempty i) (a i) := hGv_gap i (a i) hai
      have hL_ge : h ≤ L := hg_ge.trans (planeGap_le_L _ _ _)
      have hδ := snapOffset_lt_two_l hp (ω' i) (a i - (T : ZMod L))
      dsimp [snapEndpointBox, PlaneGrid.thickenedBox]
      split_ifs with hgL h2 <;> omega

/-- The set of planes `(i, p)` of a `PlaneGrid` that meet `cube q z`
(either as a site coordinate `p ∈ [z i, z i + q)` or cutting an internal/boundary bond
`p ∈ [z i, z i + q + 1)`). -/
def planesMeetingCube {d L : ℕ} [NeZero L] (Q : PlaneGrid d L) (q : ℕ) (z : Site d L) :
    Finset (Fin d × ZMod L) :=
  (Finset.univ : Finset (Fin d)).biUnion fun i =>
    ((Q.planes i) ∩ torusIco (z i) (q + 1)).image (fun p => (i, p))

/-- Lemma 8.1(b) for `I`: any cube of side `q` meets at most `4 * d` planes of `I`. -/
theorem card_planesMeetingCube_snapped_le {d L q m l h : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (ω : PartSample d L m l)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h)
    (hq : 0 < q) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    (v z : Site d L) :
    (planesMeetingCube ((G.shift v).snap m l ω) q z).card ≤ 4 * d := by
  have hh : 0 < h := by omega
  unfold planesMeetingCube
  refine Finset.card_biUnion_le.trans ?_
  calc
    ∑ i : Fin d, ((((G.shift v).snap m l ω).planes i ∩ torusIco (z i) (q + 1)).image
        (fun p => (i, p))).card
      ≤ ∑ i : Fin d, (((G.shift v).snap m l ω).planes i ∩ torusIco (z i) (q + 1)).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ ≤ ∑ _i : Fin d, 4 := by
        refine Finset.sum_le_sum fun i _ => ?_
        let S := (G.shift v).planes i
        have hS := (G.shift v).nonempty i
        have hSgap : ∀ p ∈ S, h ≤ planeGap S hS p := G.shift_hasMinGap hgap v i
        let W := q + 2 * l
        let a := z i - (((2 * l - 1 : ℕ) : ZMod L))
        have hsub_pre : (((G.shift v).snap m l ω).planes i ∩ torusIco (z i) (q + 1)) ⊆
            (S ∩ torusIco a W).image (snapNext L m l (ω i)) := by
          intro p' hp'
          obtain ⟨hp'S, hp'I⟩ := Finset.mem_inter.mp hp'
          obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hp'S
          refine Finset.mem_image.mpr ⟨p, Finset.mem_inter.mpr ⟨hpS, ?_⟩, rfl⟩
          by_cases hLW : L ≤ W
          · rw [torusIco_univ a hLW]; exact Finset.mem_univ p
          · have hWL : W < L := Nat.lt_of_not_le hLW
            rw [mem_torusIco] at hp'I ⊢
            let r := (snapNext L m l (ω i) p - z i).val
            have hr : r < q + 1 := hp'I
            let δ := snapOffset L m l (ω i) p
            have hδ : δ < 2 * l := snapOffset_lt_two_l hp (ω i) p
            have hl1 : 1 ≤ l := hp.l_pos
            have hle_sum : δ ≤ r + (2 * l - 1) := by omega
            have hval_lt : r + (2 * l - 1) - δ < W := by dsimp [W]; omega
            have heq : p - a = ((((r + (2 * l - 1) - δ : ℕ) : ZMod L))) := by
              dsimp [a, r, δ]
              have hs : snapNext L m l (ω i) p = p + (δ : ZMod L) := rfl
              rw [Nat.cast_sub hle_sum, Nat.cast_add, ZMod.natCast_zmod_val]
              rw [hs]; abel
            rw [heq, ZMod.val_natCast_of_lt (hval_lt.trans hWL)]
            exact hval_lt
        calc
          (((G.shift v).snap m l ω).planes i ∩ torusIco (z i) (q + 1)).card
            ≤ ((S ∩ torusIco a W).image (snapNext L m l (ω i))).card :=
              Finset.card_le_card hsub_pre
          _ ≤ (S ∩ torusIco a W).card := Finset.card_image_le
          _ ≤ 4 := card_inter_torusIco_le_four hS hh hSgap (by dsimp [W]; omega) a
    _ = 4 * d := by simp [mul_comm]

/-- Lemma 8.1(b) for `I'`: any cube of side `q` meets at most `8 * d` planes of `I'`. -/
theorem card_planesMeetingCube_second_le {d L q m l h T : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (ω' : PartSample d L m l)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h)
    (hq : 0 < q) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    (v z : Site d L) :
    (planesMeetingCube (((G.shift v).secondGrid T).snap m l ω') q z).card ≤ 8 * d := by
  let G₁ : PlaneGrid d L := ⟨fun i => (G.planes i).image (· - (T : ZMod L)),
    fun i => (G.nonempty i).image _⟩
  let G₂ : PlaneGrid d L := ⟨fun i => (G.planes i).image (· + (T : ZMod L)),
    fun i => (G.nonempty i).image _⟩
  have hgap₁ : G₁.HasMinGap h := G.shift_hasMinGap hgap (fun _ => -(T : ZMod L)) |> fun h' => by
    intro i p hp'
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp'
    have heq : G₁.planes i = (G.planes i).image (· + -(T : ZMod L)) := by
      ext x; simp [G₁, sub_eq_add_neg]
    have := h' i (p₀ + -(T : ZMod L)) (Finset.mem_image_of_mem _ hp₀)
    simpa [G₁, PlaneGrid.shift, sub_eq_add_neg] using this
  have hgap₂ : G₂.HasMinGap h := G.shift_hasMinGap hgap (fun _ => (T : ZMod L))
  have hsub : planesMeetingCube (((G.shift v).secondGrid T).snap m l ω') q z ⊆
      planesMeetingCube ((G₁.shift v).snap m l ω') q z ∪
      planesMeetingCube ((G₂.shift v).snap m l ω') q z := by
    intro ⟨i, p'⟩ hmem
    simp only [planesMeetingCube, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_inter, Prod.mk.injEq] at hmem
    obtain ⟨i', p'', ⟨hp''S, hp''I⟩, hi_eq, rfl⟩ := hmem
    subst i'
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hp''S
    rcases Finset.mem_union.mp hp₁ with hL | hR
    · obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hL
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp₀
      apply Finset.mem_union_left
      simp only [planesMeetingCube, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_inter]
      refine ⟨i, snapNext L m l (ω' i) (a + v i - (T : ZMod L)), ⟨?_, hp''I⟩, rfl⟩
      refine Finset.mem_image.mpr ⟨a - (T : ZMod L) + v i, ?_, by congr 1; abel⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha)
    · obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hR
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp₀
      apply Finset.mem_union_right
      simp only [planesMeetingCube, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_inter]
      refine ⟨i, snapNext L m l (ω' i) (a + v i + (T : ZMod L)), ⟨?_, hp''I⟩, rfl⟩
      refine Finset.mem_image.mpr ⟨a + (T : ZMod L) + v i, ?_, by congr 1; abel⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha)
  calc
    (planesMeetingCube (((G.shift v).secondGrid T).snap m l ω') q z).card
      ≤ (planesMeetingCube ((G₁.shift v).snap m l ω') q z ∪
          planesMeetingCube ((G₂.shift v).snap m l ω') q z).card :=
        Finset.card_le_card hsub
    _ ≤ (planesMeetingCube ((G₁.shift v).snap m l ω') q z).card +
        (planesMeetingCube ((G₂.shift v).snap m l ω') q z).card :=
        Finset.card_union_le _ _
    _ ≤ 4 * d + 4 * d := add_le_add
        (card_planesMeetingCube_snapped_le hp ω' hgap₁ hq hqh hlq v z)
        (card_planesMeetingCube_snapped_le hp ω' hgap₂ hq hqh hlq v z)
    _ = 8 * d := by omega

end WeakExchange.Geometry
