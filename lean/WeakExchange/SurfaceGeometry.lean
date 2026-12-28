-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SurfaceGeometryGrid
public import WeakExchange.Local
import Mathlib

/-!
# Section 8.1: Jittered partitions, random surfaces, and Lemma 8.1 (Geometry)

This module proves the geometric and probabilistic statements of Section 8.1
(in particular Lemma 8.1(a), (b), and (c)) on `Site d L = Fin d → ZMod L` for both
the primary snapped surface `I = snappedSurface` and the shifted second surface
`I' = secondSurface`, using explicit finite uniform sample spaces (`uniformProb`
on `SurfaceSample d L q m l`) as well as arbitrary independent bounded-density
lattice shift laws (`surfaceProb` under `IsBoundedShiftLaw d q M w`), plus
specializations to `q`-grid cube unions on `WeakExchange.corners`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Geometry

open HubbardCoexistence HubbardFerro HubbardSurface

/-! ## Distance `r(x) = dist(x, I)` and realizing planes -/

/-- Periodic maximum-norm distance `r(x) = dist_∞(x, Y)` from `x` to a finite set `Y`
(`0` if `Y` is empty). -/
def distToSet {d L : ℕ} (x : Site d L) (Y : Finset (Site d L)) : ℕ :=
  if h : Y.Nonempty then (Y.image (torusMaxDist x)).min' (h.image _) else 0

lemma distToSet_le_of_mem {d L : ℕ} (x : Site d L) {Y : Finset (Site d L)}
    {y : Site d L} (hy : y ∈ Y) :
    distToSet x Y ≤ torusMaxDist x y := by
  have hY : Y.Nonempty := ⟨y, hy⟩
  unfold distToSet
  simp only [hY, ↓reduceDIte]
  exact Finset.min'_le _ (torusMaxDist x y) (Finset.mem_image_of_mem _ hy)

lemma distToSet_eq_zero_of_mem {d L : ℕ} {x : Site d L} {Y : Finset (Site d L)} (hx : x ∈ Y) :
    distToSet x Y = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa [torusMaxDist_self] using distToSet_le_of_mem x hx

lemma not_mem_of_distToSet_pos {d L : ℕ} {x : Site d L} {Y : Finset (Site d L)}
    (hpos : 0 < distToSet x Y) :
    x ∉ Y := by
  intro hx
  rw [distToSet_eq_zero_of_mem hx] at hpos
  omega

lemma exists_mem_torusMaxDist_eq {d L : ℕ} (x : Site d L) {Y : Finset (Site d L)}
    (hY : Y.Nonempty) :
    ∃ y ∈ Y, torusMaxDist x y = distToSet x Y := by
  unfold distToSet
  simp only [hY, ↓reduceDIte]
  exact Finset.mem_image.mp (Finset.min'_mem (Y.image (torusMaxDist x)) (hY.image _))

lemma distToSet_eq_pos_iff {d L : ℕ} {x : Site d L} {Y : Finset (Site d L)}
    {r : ℕ} (hr : 1 ≤ r) :
    distToSet x Y = r ↔
      x ∉ Y ∧ (∃ y ∈ Y, torusMaxDist x y = r) ∧ (∀ y ∈ Y, r ≤ torusMaxDist x y) := by
  constructor
  · intro hd
    have hY : Y.Nonempty := by
      by_contra hempty
      have : distToSet x Y = 0 := by simp [distToSet, hempty]
      omega
    refine ⟨not_mem_of_distToSet_pos (by omega), ?_, ?_⟩
    · obtain ⟨y, hy, heq⟩ := exists_mem_torusMaxDist_eq x hY
      exact ⟨y, hy, heq.trans hd⟩
    · intro y hy
      rw [← hd]
      exact distToSet_le_of_mem x hy
  · rintro ⟨_, ⟨y₀, hy₀, hxy₀⟩, hmin⟩
    have hY : Y.Nonempty := ⟨y₀, hy₀⟩
    apply le_antisymm
    · rw [← hxy₀]; exact distToSet_le_of_mem x hy₀
    · obtain ⟨y₁, hy₁, heq⟩ := exists_mem_torusMaxDist_eq x hY
      rw [← heq]; exact hmin y₁ hy₁

lemma circleDist_two_mul_le_L {L : ℕ} [NeZero L] (a b : ZMod L) :
    2 * circleDist a b ≤ L := by
  unfold circleDist
  have := ZMod.val_lt (a - b)
  omega

lemma torusMaxDist_two_mul_le_L {d L : ℕ} [NeZero L] (x y : Site d L) :
    2 * torusMaxDist x y ≤ L := by
  have hle : torusMaxDist x y ≤ L / 2 := by
    rw [torusMaxDist_le_iff]
    intro i
    have := circleDist_two_mul_le_L (x i) (y i)
    omega
  omega

lemma circleDist_eq_zero_iff {L : ℕ} [NeZero L] (a b : ZMod L) :
    circleDist a b = 0 ↔ a = b := by
  unfold circleDist
  have hlt : (a - b).val < L := ZMod.val_lt _
  constructor
  · intro h0
    have hv : (a - b).val = 0 := by omega
    exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hv)
  · rintro rfl
    simp

lemma torusMaxDist_eq_zero_iff {d L : ℕ} [NeZero L] (x y : Site d L) :
    torusMaxDist x y = 0 ↔ x = y := by
  constructor
  · intro h0
    funext i
    exact (circleDist_eq_zero_iff _ _).mp
      (Nat.eq_zero_of_le_zero ((torusMaxDist_le_iff x y 0).mp h0.le i))
  · rintro rfl
    exact torusMaxDist_self x

lemma distToSet_pos_iff_not_mem {d L : ℕ} [NeZero L] {x : Site d L}
    {Y : Finset (Site d L)} (hY : Y.Nonempty) :
    1 ≤ distToSet x Y ↔ x ∉ Y := by
  constructor
  · exact fun h => not_mem_of_distToSet_pos (by omega)
  · intro hx
    by_contra! hlt
    have h0 : distToSet x Y = 0 := by omega
    obtain ⟨y, hy, heq⟩ := exists_mem_torusMaxDist_eq x hY
    have hxy : x = y := (torusMaxDist_eq_zero_iff x y).mp (heq.trans h0)
    exact hx (hxy ▸ hy)

lemma torusMaxDist_cellCorner_lt_two_l {d L m l : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (ω : PartSample d L m l) (J : CellIdx d m)
    {x : Site d L} (hx : x ∈ cell L m l ω J) :
    torusMaxDist x (cellCorner L m l ω J) < 2 * l := by
  have hl := hp.l_pos
  have hle : torusMaxDist x (cellCorner L m l ω J) ≤ 2 * l - 1 := by
    rw [torusMaxDist_le_iff]
    intro i
    have hxi := (mem_cell_iff ω J x).mp hx i
    rw [coordCell, mem_torusIco] at hxi
    have hlen := (coordLen_bounds hp (ω i).1 (J i)).2
    unfold circleDist cellCorner
    have hmin : min (x i - coordEnd L m l (ω i) (J i)).val
        (L - (x i - coordEnd L m l (ω i) (J i)).val) ≤
        (x i - coordEnd L m l (ω i) (J i)).val := min_le_left _ _
    omega
  omega

/-- Every site of `I = snappedSurface m l O v ω` lies within `< 2 l` of `O + v`. -/
lemma exists_mem_shiftSet_lt_two_l_of_mem_snappedSurface {d L m l : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) {O : Finset (Site d L)} {v : Site d L}
    {ω : PartSample d L m l} {x : Site d L} (hx : x ∈ snappedSurface m l O v ω) :
    ∃ y ∈ shiftSet O v, torusMaxDist x y < 2 * l := by
  obtain ⟨J, hJ, hxJ⟩ := Finset.mem_biUnion.mp hx
  exact ⟨cellCorner L m l ω J, (Finset.mem_filter.mp hJ).2,
    torusMaxDist_cellCorner_lt_two_l hp ω J hxJ⟩

/-- Every site of `E = Iᶜ` lies within `< 2 l` of `(O + v)ᶜ`. -/
lemma exists_not_mem_shiftSet_lt_two_l_of_not_mem_snappedSurface {d L m l : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) {O : Finset (Site d L)} {v : Site d L}
    {ω : PartSample d L m l} {x : Site d L} (hx : x ∉ snappedSurface m l O v ω) :
    ∃ y ∉ shiftSet O v, torusMaxDist x y < 2 * l := by
  have hxc : x ∈ (snappedSurface m l O v ω)ᶜ := Finset.mem_compl.mpr hx
  rw [compl_snappedSurface hp] at hxc
  obtain ⟨y, hy, hdist⟩ := exists_mem_shiftSet_lt_two_l_of_mem_snappedSurface hp hxc
  rw [shiftSet_compl, Finset.mem_compl] at hy
  exact ⟨y, hy, hdist⟩

/-- Whenever `2 * l ≤ T + 1`, the primary snapped surface `I` and the second surface `I'`
are disjoint for all partitions `ω, ω'`. -/
theorem disjoint_snappedSurface_secondSurface {d L m l T : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (h2lT : 2 * l ≤ T + 1)
    (O : Finset (Site d L)) (v : Site d L) (ω ω' : PartSample d L m l) :
    Disjoint (snappedSurface m l O v ω) (secondSurface m l T O v ω') := by
  rw [Finset.disjoint_left]
  intro x hxI hxI'
  obtain ⟨J, hJ, hxJ⟩ := Finset.mem_biUnion.mp hxI
  obtain ⟨J', hJ', hxJ'⟩ := Finset.mem_biUnion.mp hxI'
  have hc : cellCorner L m l ω J ∈ shiftSet O v := (Finset.mem_filter.mp hJ).2
  have hc' : cellCorner L m l ω' J' ∈ outerSet T (shiftSet O v) := by
    have h1 := (Finset.mem_filter.mp hJ').2
    rwa [← outerSet_shiftSet] at h1
  have hgt : T < torusMaxDist (cellCorner L m l ω' J') (cellCorner L m l ω J) :=
    (Finset.mem_filter.mp hc').2 _ hc
  have hle : torusMaxDist (cellCorner L m l ω' J') (cellCorner L m l ω J) ≤ T := by
    rw [torusMaxDist_le_iff]
    intro i
    have h1 : (x i - cellCorner L m l ω J i).val < 2 * l := by
      have hxi := (mem_cell_iff ω J x).mp hxJ i
      rw [coordCell, mem_torusIco] at hxi
      exact lt_of_lt_of_le hxi (coordLen_bounds hp (ω i).1 (J i)).2
    have h2 : (x i - cellCorner L m l ω' J' i).val < 2 * l := by
      have hxi := (mem_cell_iff ω' J' x).mp hxJ' i
      rw [coordCell, mem_torusIco] at hxi
      exact lt_of_lt_of_le hxi (coordLen_bounds hp (ω' i).1 (J' i)).2
    by_cases hcmp :
        (x i - cellCorner L m l ω J i).val ≤ (x i - cellCorner L m l ω' J' i).val
    · rw [circleDist_comm]
      unfold circleDist
      apply le_trans (min_le_left _ _)
      have heq : cellCorner L m l ω J i - cellCorner L m l ω' J' i =
          (x i - cellCorner L m l ω' J' i) - (x i - cellCorner L m l ω J i) := by abel
      rw [heq, ZMod.val_sub hcmp]
      omega
    · unfold circleDist
      apply le_trans (min_le_left _ _)
      have hlt := Nat.lt_of_not_le hcmp
      have heq : cellCorner L m l ω' J' i - cellCorner L m l ω J i =
          (x i - cellCorner L m l ω J i) - (x i - cellCorner L m l ω' J' i) := by abel
      rw [heq, ZMod.val_sub hlt.le]
      omega
  omega

/-- Plane `(i, p)` of `Q` realizes `r(x) = r` for `I`: `distToSet x I = r`, `p ∈ Q.planes i`,
and there exists `y ∈ I` with `torusMaxDist x y = r` separated from `x` in coordinate `i`
by the wall between `p - 1` and `p` at distance `r` from `x`. -/
def RealizesDist {d L : ℕ} (I : Finset (Site d L)) (Q : PlaneGrid d L)
    (x : Site d L) (r : ℕ) (i : Fin d) (p : ZMod L) : Prop :=
  distToSet x I = r ∧ p ∈ Q.planes i ∧
  ∃ y ∈ I, torusMaxDist x y = r ∧
    ((y i = x i + (r : ZMod L) ∧ p = x i + (r : ZMod L)) ∨
     (y i = x i - (r : ZMod L) ∧ p = x i - ((r - 1 : ℕ) : ZMod L)))

instance instDecidableRealizesDist {d L : ℕ} (I : Finset (Site d L)) (Q : PlaneGrid d L)
    (x : Site d L) (r : ℕ) (i : Fin d) (p : ZMod L) :
    Decidable (RealizesDist I Q x r i p) := by
  unfold RealizesDist; infer_instance

lemma RealizesDist.target_cases {d L : ℕ} {I : Finset (Site d L)} {Q : PlaneGrid d L}
    {x : Site d L} {r : ℕ} {i : Fin d} {p : ZMod L}
    (h : RealizesDist I Q x r i p) :
    p ∈ Q.planes i ∧ (p = x i + (r : ZMod L) ∨ p = x i - ((r - 1 : ℕ) : ZMod L)) := by
  refine ⟨h.2.1, ?_⟩
  obtain ⟨_, _, _, (⟨_, hp⟩ | ⟨_, hp⟩)⟩ := h.2.2
  · exact Or.inl hp
  · exact Or.inr hp

/-- Whenever `I` is a union of boxes of `Q` and `r(x) = r ≥ 1`, at least one plane `(i, p)`
of `Q` realizes `r(x) = r`. -/
theorem exists_plane_realizesDist {d L : ℕ} [NeZero L]
    {Q : PlaneGrid d L} {I : Finset (Site d L)} (hI : Q.IsBoxUnion I)
    {x : Site d L} {r : ℕ} (hr : 1 ≤ r) (hd : distToSet x I = r) :
    ∃ i : Fin d, ∃ p ∈ Q.planes i, RealizesDist I Q x r i p := by
  obtain ⟨hxI, ⟨y, hyI, hxy⟩, hmin⟩ := (distToSet_eq_pos_iff hr).mp hd
  have h2r : 2 * r ≤ L := by rw [← hxy]; exact torusMaxDist_two_mul_le_L x y
  have hr_lt_L : r < L := by omega
  have _ : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨S, hS, hI_eq⟩ := hI
  have hy_box : y ∈ S.biUnion (fun a => (Q.box a).sites) := by rwa [← hI_eq]
  obtain ⟨a, haS, hya⟩ := Finset.mem_biUnion.mp hy_box
  let y' : Site d L := fun i =>
    if circleDist (x i) (y i) < r then y i
    else if (y i - x i).val = r then y i - 1
    else y i + 1
  have hy'_dist : torusMaxDist x y' ≤ r - 1 := by
    rw [torusMaxDist_le_iff]
    intro i
    have hci : circleDist (x i) (y i) ≤ r :=
      (torusMaxDist_le_iff x y r).mp hxy.le i
    dsimp only [y']
    split_ifs with hlt hpos
    · omega
    · rw [circleDist_comm]
      unfold circleDist
      apply le_trans (min_le_left _ _)
      have hyx : y i - x i = (r : ZMod L) := by
        rw [← hpos, ZMod.natCast_zmod_val]
      have hsub : y i - 1 - x i = (((r - 1 : ℕ) : ZMod L)) := by
        have h1 : (r : ZMod L) - 1 = (((r - 1 : ℕ) : ZMod L)) := by
          rw [Nat.cast_sub hr, Nat.cast_one]
        calc
          y i - 1 - x i = (y i - x i) - 1 := by abel
          _ = (((r - 1 : ℕ) : ZMod L)) := by rw [hyx, h1]
      rw [hsub, ZMod.val_natCast_of_lt (by omega)]
    · have hce : circleDist (y i) (x i) = r := by
        rw [← circleDist_comm (x i) (y i)]
        omega
      unfold circleDist at hce
      have hL_sub : L - (y i - x i).val = r := by omega
      have hyx_ne : y i - x i ≠ 0 := by
        intro hz
        have : (y i - x i).val = 0 := by simp [hz]
        omega
      let _ : NeZero (y i - x i) := ⟨hyx_ne⟩
      have hxy_val : (x i - y i).val = r := by
        have : x i - y i = -(y i - x i) := by abel
        rw [this, ZMod.val_neg_of_ne_zero]
        omega
      have hxy_cast : x i - y i = (r : ZMod L) := by
        rw [← hxy_val, ZMod.natCast_zmod_val]
      unfold circleDist
      apply le_trans (min_le_left _ _)
      have hsub : x i - (y i + 1) = (((r - 1 : ℕ) : ZMod L)) := by
        have h1 : (r : ZMod L) - 1 = (((r - 1 : ℕ) : ZMod L)) := by
          rw [Nat.cast_sub hr, Nat.cast_one]
        calc
          x i - (y i + 1) = (x i - y i) - 1 := by abel
          _ = (((r - 1 : ℕ) : ZMod L)) := by rw [hxy_cast, h1]
      rw [hsub, ZMod.val_natCast_of_lt (by omega)]
  have hy'_not_I : y' ∉ I := by
    intro hy'I
    have := hmin y' hy'I
    omega
  have hy'_not_box : y' ∉ (Q.box a).sites := by
    intro hy'a
    apply hy'_not_I
    rw [hI_eq]
    exact Finset.mem_biUnion.mpr ⟨a, haS, hy'a⟩
  rw [PlaneGrid.mem_box_sites_iff] at hya hy'_not_box
  have hex_i : ∃ i : Fin d, y' i ∉ planeInterval (Q.planes i) (Q.nonempty i) (a i) := by
    by_contra! hall
    exact hy'_not_box hall
  obtain ⟨i, hy'i⟩ := hex_i
  have hyi := hya i
  have hai_mem : a i ∈ Q.planes i := Fintype.mem_piFinset.mp (hS haS) i
  let g := planeGap (Q.planes i) (Q.nonempty i) (a i)
  have hg_lt_L : g < L := by
    by_contra! hgL
    apply hy'i
    rw [planeInterval, torusIco_univ _ hgL]
    exact Finset.mem_univ _
  have hnot_lt : ¬(circleDist (x i) (y i) < r) := by
    intro hlt
    have : y' i = y i := by dsimp [y']; simp [hlt]
    rw [this] at hy'i
    exact hy'i hyi
  have hci_eq : circleDist (x i) (y i) = r := by
    have := (torusMaxDist_le_iff x y r).mp hxy.le i
    omega
  rw [planeInterval, mem_torusIco] at hyi hy'i
  change (y i - a i).val < g at hyi
  change ¬((y' i - a i).val < g) at hy'i
  by_cases hpos : (y i - x i).val = r
  · have hy'i_eq : y' i = y i - 1 := by
      dsimp [y']; simp [hnot_lt, hpos]
    rw [hy'i_eq] at hy'i
    have hyai_zero : (y i - a i).val = 0 := by
      by_contra hnz
      have hge1 : 1 ≤ (y i - a i).val := Nat.pos_of_ne_zero hnz
      have hsub : (y i - 1 - a i).val = (y i - a i).val - 1 := by
        have heq : y i - 1 - a i = (y i - a i) - 1 := by abel
        rw [heq, ZMod.val_sub (by rw [ZMod.val_one]; exact hge1), ZMod.val_one]
      rw [hsub] at hy'i
      omega
    have hya_eq : y i = a i := sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hyai_zero)
    have hy_plus : y i = x i + (r : ZMod L) := by
      rw [← hpos, ZMod.natCast_zmod_val]; abel
    refine ⟨i, a i, hai_mem, hd, hai_mem, y, hyI, hxy,
      Or.inl ⟨hy_plus, hya_eq.symm.trans hy_plus⟩⟩
  · have hy'i_eq : y' i = y i + 1 := by
      dsimp [y']; simp [hnot_lt, hpos]
    rw [hy'i_eq] at hy'i
    have hce : circleDist (y i) (x i) = r := by
      rwa [circleDist_comm]
    unfold circleDist at hce
    have hL_sub : L - (y i - x i).val = r := by omega
    have hyx_ne : y i - x i ≠ 0 := by
      intro hz
      have : (y i - x i).val = 0 := by simp [hz]
      omega
    let _ : NeZero (y i - x i) := ⟨hyx_ne⟩
    have hxy_val : (x i - y i).val = r := by
      have : x i - y i = -(y i - x i) := by abel
      rw [this, ZMod.val_neg_of_ne_zero]
      omega
    have hy_minus : y i = x i - (r : ZMod L) := by
      rw [← hxy_val, ZMod.natCast_zmod_val]; abel
    have hlast : (y i - a i).val + 1 = g := by
      by_contra hne_g
      have hlt_g : (y i - a i).val + 1 < g := by omega
      have hadd : (y i + 1 - a i).val = (y i - a i).val + 1 := by
        have heq : y i + 1 - a i = (y i - a i) + 1 := by abel
        rw [heq, ZMod.val_add_of_lt (by rw [ZMod.val_one]; omega), ZMod.val_one]
      rw [hadd] at hy'i
      exact hy'i hlt_g
    let p := a i + (g : ZMod L)
    have hp_mem : p ∈ Q.planes i := add_planeGap_mem (Q.nonempty i) hai_mem
    have hp_eq_y1 : p = y i + 1 := by
      dsimp [p]
      rw [← hlast, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      abel
    have hp_target : p = x i - ((r - 1 : ℕ) : ZMod L) := by
      rw [hp_eq_y1, hy_minus, Nat.cast_sub hr, Nat.cast_one]
      abel
    exact ⟨i, p, hp_mem, hd, hp_mem, y, hyI, hxy, Or.inr ⟨hy_minus, hp_target⟩⟩

/-- Walk argument in the proof of Lemma 8.1(c): if `(x, z')` is a bond in `E = Iᶜ` and
the plane `(i₀, e₀)` cutting `(x, z')` realizes `r(x) = r`, then `r = 1` and some plane
of `Q` in a different coordinate `i₂ ≠ i₀` lies at `x i₂` or `x i₂ + 1`. -/
lemma cutting_realizesDist_other_coord {d L : ℕ} [NeZero L] (hL3 : 3 ≤ L)
    {Q : PlaneGrid d L} {I : Finset (Site d L)} (hI : Q.IsBoxUnion I)
    {x z' : Site d L} (hz'E : z' ∉ I)
    {i₀ : Fin d} {e₀ : ZMod L} (hcut : CutsBond i₀ e₀ x z')
    {r : ℕ} (hr : 1 ≤ r) (hreal : RealizesDist I Q x r i₀ e₀) :
    ∃ i₂ : Fin d, i₂ ≠ i₀ ∧ (x i₂ ∈ Q.planes i₂ ∨ x i₂ + 1 ∈ Q.planes i₂) := by
  have _ : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨_, _, y, hyI, hxy, hbranch⟩ := hreal
  have h2r : 2 * r ≤ L := by rw [← hxy]; exact torusMaxDist_two_mul_le_L x y
  have hr_lt_L : r < L := by omega
  have hr1_and_yi₀ : r = 1 ∧ y i₀ = z' i₀ ∧ (∀ j : Fin d, j ≠ i₀ → z' j = x j) := by
    rcases hcut with ⟨hstep, rfl⟩ | ⟨hstep, rfl⟩
    · have hz'i₀ : z' i₀ = x i₀ + 1 := by rw [hstep]; simp
      have hz'j : ∀ j : Fin d, j ≠ i₀ → z' j = x j := fun j hj => by
        rw [hstep]; simp [Pi.single_eq_of_ne hj]
      rcases hbranch with ⟨hy_p, he_p⟩ | ⟨_, he_m⟩
      · have hr_cast : (r : ZMod L) = 1 := add_left_cancel (he_p.symm.trans hz'i₀)
        have hr_eq : r = 1 := by
          have hv := congrArg ZMod.val hr_cast
          rwa [ZMod.val_natCast_of_lt hr_lt_L, ZMod.val_one] at hv
        refine ⟨hr_eq, ?_, hz'j⟩
        rw [hy_p, hr_eq, Nat.cast_one, hz'i₀]
      · exfalso
        have hz0 : (r : ZMod L) = 0 := by
          have h1 : x i₀ + 1 = x i₀ - ((r - 1 : ℕ) : ZMod L) := hz'i₀.symm.trans he_m
          have h2 : ((r - 1 : ℕ) : ZMod L) + 1 = 0 := by
            have := congrArg (fun u => u - x i₀ + ((r - 1 : ℕ) : ZMod L)) h1
            simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
          rw [Nat.cast_sub hr, Nat.cast_one, sub_add_cancel] at h2
          exact h2
        have hv := congrArg ZMod.val hz0
        rw [ZMod.val_natCast_of_lt hr_lt_L, ZMod.val_zero] at hv
        omega
    · have hxi₀ : x i₀ = z' i₀ + 1 := by rw [hstep]; simp
      have hz'j : ∀ j : Fin d, j ≠ i₀ → z' j = x j := fun j hj => by
        have := congrFun hstep j
        simpa [Pi.single_eq_of_ne hj] using this.symm
      rcases hbranch with ⟨_, he_p⟩ | ⟨hy_m, he_m⟩
      · exfalso
        have hz0 : (r : ZMod L) = 0 :=
          add_left_cancel (he_p.symm.trans (add_zero (x i₀)).symm)
        have hv := congrArg ZMod.val hz0
        rw [ZMod.val_natCast_of_lt hr_lt_L, ZMod.val_zero] at hv
        omega
      · have hr1_cast : ((r - 1 : ℕ) : ZMod L) = 0 := by
          have := congrArg (fun u => x i₀ - u) he_m
          simpa using this.symm
        have hr1_val : r - 1 = 0 := by
          have hv := congrArg ZMod.val hr1_cast
          rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
        have hr_eq : r = 1 := by omega
        refine ⟨hr_eq, ?_, hz'j⟩
        rw [hy_m, hr_eq, Nat.cast_one, hxi₀]
        abel
  obtain ⟨hr1, hyz'_i₀, hz'_other⟩ := hr1_and_yi₀
  obtain ⟨S, hS, hI_eq⟩ := hI
  have hy_box : y ∈ S.biUnion (fun a => (Q.box a).sites) := by rwa [← hI_eq]
  obtain ⟨a₂, ha₂S, hya₂⟩ := Finset.mem_biUnion.mp hy_box
  have hz'_cov : z' ∈ Q.corners.biUnion (fun a => (Q.box a).sites) := by
    rw [Q.biUnion_box]; exact Finset.mem_univ z'
  obtain ⟨a₁, ha₁C, hz'a₁⟩ := Finset.mem_biUnion.mp hz'_cov
  have ha_ne : a₁ ≠ a₂ := by
    intro he
    apply hz'E
    rw [hI_eq]
    exact Finset.mem_biUnion.mpr ⟨a₂, ha₂S, he ▸ hz'a₁⟩
  have hex_i₂ : ∃ i₂ : Fin d, a₁ i₂ ≠ a₂ i₂ := by
    by_contra! hall
    exact ha_ne (funext hall)
  obtain ⟨i₂, hai₂_ne⟩ := hex_i₂
  have ha₂C : a₂ ∈ Q.corners := hS ha₂S
  rw [PlaneGrid.mem_box_sites_iff] at hz'a₁ hya₂
  have hi₂_ne_i₀ : i₂ ≠ i₀ := by
    intro he
    subst he
    have h1 := hz'a₁ i₂
    have h2 := hya₂ i₂
    rw [hyz'_i₀] at h2
    exact Finset.disjoint_left.mp
      (planeInterval_pairwiseDisjoint (Q.planes i₂) (Q.nonempty i₂)
        (Fintype.mem_piFinset.mp ha₁C i₂) (Fintype.mem_piFinset.mp ha₂C i₂) hai₂_ne)
      h1 h2
  refine ⟨i₂, hi₂_ne_i₀, ?_⟩
  have hz'i₂ : z' i₂ = x i₂ := hz'_other i₂ hi₂_ne_i₀
  have hx_int : x i₂ ∈ planeInterval (Q.planes i₂) (Q.nonempty i₂) (a₁ i₂) := by
    rw [← hz'i₂]; exact hz'a₁ i₂
  have hy_int : y i₂ ∈ planeInterval (Q.planes i₂) (Q.nonempty i₂) (a₂ i₂) := hya₂ i₂
  have hxy_le1 : circleDist (x i₂) (y i₂) ≤ 1 := by
    have := (torusMaxDist_le_iff x y r).mp hxy.le i₂
    omega
  have hxy_ne : x i₂ ≠ y i₂ := by
    intro he
    rw [← he] at hy_int
    exact Finset.disjoint_left.mp
      (planeInterval_pairwiseDisjoint (Q.planes i₂) (Q.nonempty i₂)
        (Fintype.mem_piFinset.mp ha₁C i₂) (Fintype.mem_piFinset.mp ha₂C i₂) hai₂_ne)
      hx_int hy_int
  unfold circleDist at hxy_le1
  rcases min_le_iff.mp hxy_le1 with hleft | hright
  · have hval1 : (x i₂ - y i₂).val = 1 := by
      have hpos : 0 < (x i₂ - y i₂).val := ZMod.val_pos.mpr (sub_ne_zero.mpr hxy_ne)
      omega
    have hx_eq_y1 : x i₂ = y i₂ + 1 := by
      have : x i₂ - y i₂ = 1 := by
        rw [← ZMod.natCast_zmod_val (x i₂ - y i₂), hval1, Nat.cast_one]
      rw [← this]; abel
    left
    rw [hx_eq_y1]
    exact mem_planes_of_step (Q.nonempty i₂)
      (Fintype.mem_piFinset.mp ha₂C i₂) (Fintype.mem_piFinset.mp ha₁C i₂) hai₂_ne.symm
      hy_int (hx_eq_y1 ▸ hx_int)
  · let _ : NeZero (x i₂ - y i₂) := ⟨sub_ne_zero.mpr hxy_ne⟩
    have hyx_val : (y i₂ - x i₂).val = 1 := by
      have hneg : (y i₂ - x i₂).val = L - (x i₂ - y i₂).val := by
        have : y i₂ - x i₂ = -(x i₂ - y i₂) := by abel
        rw [this, ZMod.val_neg_of_ne_zero]
      have hpos : 0 < (y i₂ - x i₂).val := ZMod.val_pos.mpr (sub_ne_zero.mpr hxy_ne.symm)
      omega
    have hy_eq_x1 : y i₂ = x i₂ + 1 := by
      have : y i₂ - x i₂ = 1 := by
        rw [← ZMod.natCast_zmod_val (y i₂ - x i₂), hyx_val, Nat.cast_one]
      rw [← this]; abel
    right
    exact mem_planes_of_step (Q.nonempty i₂)
      (Fintype.mem_piFinset.mp ha₁C i₂) (Fintype.mem_piFinset.mp ha₂C i₂) hai₂_ne
      hx_int (hy_eq_x1 ▸ hy_int)

/-- If a nearest-neighbor bond `(z, z')` connects `I` and `E = Iᶜ`, where `I` is a union of
boxes of `Q`, then the unique hyperplane `(i₀, e₀)` cutting `(z, z')` belongs to `Q.planes i₀`. -/
lemma cut_mem_planes_of_boundary_bond {d L : ℕ} [NeZero L]
    {Q : PlaneGrid d L} {I : Finset (Site d L)} (hI : Q.IsBoxUnion I)
    {z z' : Site d L} {i₀ : Fin d} {e₀ : ZMod L} (hcut : CutsBond i₀ e₀ z z')
    (hbdy : (z ∈ I ∧ z' ∉ I) ∨ (z ∉ I ∧ z' ∈ I)) :
    e₀ ∈ Q.planes i₀ := by
  obtain ⟨S, hS, hI_eq⟩ := hI
  have hz_cov : z ∈ Q.corners.biUnion (fun a => (Q.box a).sites) := by
    rw [Q.biUnion_box]; exact Finset.mem_univ z
  have hz'_cov : z' ∈ Q.corners.biUnion (fun a => (Q.box a).sites) := by
    rw [Q.biUnion_box]; exact Finset.mem_univ z'
  obtain ⟨a₁, ha₁C, hza₁⟩ := Finset.mem_biUnion.mp hz_cov
  obtain ⟨a₂, ha₂C, hz'a₂⟩ := Finset.mem_biUnion.mp hz'_cov
  have huniq : ∀ {w : Site d L} {b : Site d L},
      b ∈ Q.corners → w ∈ (Q.box b).sites → w ∈ I → b ∈ S := by
    intro w b hbC hwb hwI
    rw [hI_eq] at hwI
    obtain ⟨c, hcS, hwc⟩ := Finset.mem_biUnion.mp hwI
    have hbc : b = c := by
      by_contra hne
      exact Finset.disjoint_left.mp (Q.box_pairwiseDisjoint hbC (hS hcS) hne) hwb hwc
    exact hbc ▸ hcS
  have ha_ne : a₁ ≠ a₂ := by
    intro he
    subst he
    rcases hbdy with ⟨hzI, hz'E⟩ | ⟨hzE, hz'I⟩
    · apply hz'E
      rw [hI_eq]
      exact Finset.mem_biUnion.mpr ⟨a₁, huniq ha₁C hza₁ hzI, hz'a₂⟩
    · apply hzE
      rw [hI_eq]
      exact Finset.mem_biUnion.mpr ⟨a₁, huniq ha₁C hz'a₂ hz'I, hza₁⟩
  rw [PlaneGrid.mem_box_sites_iff] at hza₁ hz'a₂
  rcases hcut with ⟨hstep, rfl⟩ | ⟨hstep, rfl⟩
  · have hai₀_ne : a₁ i₀ ≠ a₂ i₀ := by
      intro heq_i₀
      apply ha_ne
      funext j
      by_cases hj : j = i₀
      · subst hj; exact heq_i₀
      · have hzj : z' j = z j := by rw [hstep]; simp [Pi.single_eq_of_ne hj]
        have h1 := hza₁ j
        have h2 := hz'a₂ j
        rw [hzj] at h2
        by_contra hne_j
        exact Finset.disjoint_left.mp
          (planeInterval_pairwiseDisjoint (Q.planes j) (Q.nonempty j)
            (Fintype.mem_piFinset.mp ha₁C j) (Fintype.mem_piFinset.mp ha₂C j) hne_j)
          h1 h2
    have hz'i₀ : z' i₀ = z i₀ + 1 := by rw [hstep]; simp
    rw [hz'i₀]
    exact mem_planes_of_step (Q.nonempty i₀)
      (Fintype.mem_piFinset.mp ha₁C i₀) (Fintype.mem_piFinset.mp ha₂C i₀) hai₀_ne
      (hza₁ i₀) (hz'i₀ ▸ hz'a₂ i₀)
  · have hai₀_ne : a₂ i₀ ≠ a₁ i₀ := by
      intro heq_i₀
      apply ha_ne
      funext j
      by_cases hj : j = i₀
      · subst hj; exact heq_i₀.symm
      · have hzj : z j = z' j := by rw [hstep]; simp [Pi.single_eq_of_ne hj]
        have h1 := hza₁ j
        have h2 := hz'a₂ j
        rw [hzj] at h1
        by_contra hne_j
        exact Finset.disjoint_left.mp
          (planeInterval_pairwiseDisjoint (Q.planes j) (Q.nonempty j)
            (Fintype.mem_piFinset.mp ha₁C j) (Fintype.mem_piFinset.mp ha₂C j) hne_j)
          h1 h2
    have hzi₀ : z i₀ = z' i₀ + 1 := by rw [hstep]; simp
    rw [hzi₀]
    exact mem_planes_of_step (Q.nonempty i₀)
      (Fintype.mem_piFinset.mp ha₂C i₀) (Fintype.mem_piFinset.mp ha₁C i₀) hai₀_ne
      (hz'a₂ i₀) (hzi₀ ▸ hza₁ i₀)

/-! ## Unified product probability engine for Lemma 8.1(c) -/

section ProductEngine

variable {d L q m l : ℕ} [NeZero L]

private lemma surfaceProb_le_coord {Ω₁ : Type*} [Fintype Ω₁] [Nonempty Ω₁]
    {M : ℝ} {w : Fin d → Fin q → ℝ} (hw : IsBoundedShiftLaw d q M w)
    (i₀ : Fin d) (Q : (Fin d → Fin q) × (Fin d → Ω₁) → Prop) [DecidablePred Q]
    (P : Fin q → Ω₁ → Prop) [∀ k, DecidablePred (P k)]
    (himp : ∀ s, Q s → P (s.1 i₀) (s.2 i₀)) :
    surfaceProb w Q ≤ ∑ k : Fin q, w i₀ k * uniformProb Ω₁ (P k) :=
  (surfaceProb_mono hw himp).trans (surfaceProb_coord hw i₀ P).le

private lemma surfaceProb_le_diff_coord {Ω₁ : Type*} [Fintype Ω₁] [Nonempty Ω₁]
    {M : ℝ} {w : Fin d → Fin q → ℝ} (hw : IsBoundedShiftLaw d q M w)
    {i₁ i₂ : Fin d} (hne : i₁ ≠ i₂)
    (Q : (Fin d → Fin q) × (Fin d → Ω₁) → Prop) [DecidablePred Q]
    (P₁ : Fin q → Ω₁ → Prop) (P₂ : Ω₁ → Prop)
    [∀ k, DecidablePred (P₁ k)] [DecidablePred P₂]
    (himp : ∀ s, Q s → P₁ (s.1 i₁) (s.2 i₁) ∧ P₂ (s.2 i₂)) :
    surfaceProb w Q ≤ (∑ k : Fin q, w i₁ k * uniformProb Ω₁ (P₁ k)) * uniformProb Ω₁ P₂ :=
  (surfaceProb_mono hw himp).trans (surfaceProb_diff_coord hw hne P₁ P₂).le

private lemma surfaceProb_le_of_or {Ω : Type*} [Fintype Ω]
    {M B₁ B₂ : ℝ} {w : Fin d → Fin q → ℝ} (hw : IsBoundedShiftLaw d q M w)
    (R P₁ P₂ : (Fin d → Fin q) × Ω → Prop)
    [DecidablePred R] [DecidablePred P₁] [DecidablePred P₂]
    (himp : ∀ x, R x → P₁ x ∨ P₂ x)
    (h₁ : surfaceProb w P₁ ≤ B₁) (h₂ : surfaceProb w P₂ ≤ B₂) :
    surfaceProb w R ≤ B₁ + B₂ :=
  (surfaceProb_mono hw himp).trans ((surfaceProb_or_le hw P₁ P₂).trans (add_le_add h₁ h₂))

private lemma surfaceProb_le_card_mul {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    {M B : ℝ} {w : Fin d → Fin q → ℝ} (hw : IsBoundedShiftLaw d q M w)
    (R : (Fin d → Fin q) × Ω → Prop) [DecidablePred R]
    (s : Finset ι) (P : ι → (Fin d → Fin q) × Ω → Prop) [∀ a, DecidablePred (P a)]
    (himp : ∀ x, R x → ∃ a ∈ s, P a x)
    (hB : ∀ a ∈ s, surfaceProb w (P a) ≤ B) :
    surfaceProb w R ≤ (s.card : ℝ) * B := by
  refine (surfaceProb_mono hw himp).trans ((surfaceProb_exists_finset_le hw s P).trans ?_)
  calc
    ∑ a ∈ s, surfaceProb w (P a) ≤ ∑ _a ∈ s, B := Finset.sum_le_sum hB
    _ = (s.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Common product-probability deductions of Lemma 8.1(c) for any snapped plane grid
`Q(τ, ω) = (B_grid.shift (shiftToSite τ)).snap m l ω` and box-union surface `surf τ ω`. -/
private lemma engine_prob_distToSet_le
    (_hp : ValidCellParams L m l)
    {M C₁ : ℝ} {w : Fin d → Fin q → ℝ} (hw : IsBoundedShiftLaw d q M w)
    (B_grid : PlaneGrid d L)
    (surf : ShiftSample d q → PartSample d L m l → Finset (Site d L))
    (hsurf : ∀ τ ω, ((B_grid.shift (shiftToSite τ)).snap m l ω).IsBoxUnion (surf τ ω))
    (hC₁ : ∀ i : Fin d, ∀ t : ZMod L,
      (∑ k : Fin q, w i k * uniformProb (CoordSample L m l)
        (fun c => t ∈ ((B_grid.planes i).image (· + (k.val : ZMod L))).image
          (snapNext L m l c))) ≤ C₁)
    (x : Site d L) {r : ℕ} (hr : 1 ≤ r) :
    surfaceProb (Ω := PartSample d L m l) w
      (fun s => distToSet x (surf s.1 s.2) = r) ≤ (2 * (d : ℝ)) * C₁ := by
  have h := surfaceProb_le_card_mul (B := C₁ + C₁) hw
    (fun s => distToSet x (surf s.1 s.2) = r)
    (Finset.univ : Finset (Fin d))
    (fun i s =>
      let Q := (B_grid.shift (shiftToSite s.1)).snap m l s.2
      x i + (r : ZMod L) ∈ Q.planes i ∨
        x i - ((r - 1 : ℕ) : ZMod L) ∈ Q.planes i)
    (fun s hd => by
      obtain ⟨i, p, _, hreal⟩ := exists_plane_realizesDist (hsurf s.1 s.2) hr hd
      rcases hreal.target_cases.2 with rfl | rfl
      · exact ⟨i, Finset.mem_univ i, Or.inl hreal.2.1⟩
      · exact ⟨i, Finset.mem_univ i, Or.inr hreal.2.1⟩)
    (fun i _ =>
      surfaceProb_le_of_or hw _
        (fun s => x i + (r : ZMod L) ∈
          (((B_grid.shift (shiftToSite s.1)).snap m l s.2).planes i))
        (fun s => x i - ((r - 1 : ℕ) : ZMod L) ∈
          (((B_grid.shift (shiftToSite s.1)).snap m l s.2).planes i))
        (fun _ hor => hor)
        ((surfaceProb_le_coord hw i _
          (fun k c => x i + (r : ZMod L) ∈
            ((B_grid.planes i).image (· + (k.val : ZMod L))).image (snapNext L m l c))
          (fun _ h => h)).trans (hC₁ i (x i + (r : ZMod L))))
        ((surfaceProb_le_coord hw i _
          (fun k c => x i - ((r - 1 : ℕ) : ZMod L) ∈
            ((B_grid.planes i).image (· + (k.val : ZMod L))).image (snapNext L m l c))
          (fun _ h => h)).trans (hC₁ i (x i - ((r - 1 : ℕ) : ZMod L)))))
  refine h.trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fin]
  ring

private lemma engine_prob_noncutting_and_wallBond_le
    (hp : ValidCellParams L m l) (h2l : 2 * l ≤ L)
    {M C₁ C₂ : ℝ} {w : Fin d → Fin q → ℝ} (hw : IsBoundedShiftLaw d q M w)
    (B_grid : PlaneGrid d L)
    (surf : ShiftSample d q → PartSample d L m l → Finset (Site d L))
    (hC₁_nn : 0 ≤ C₁)
    (hC₁₂ : C₁ * (8 / (11 * (l : ℝ))) ≤ C₂)
    (hC₁ : ∀ i : Fin d, ∀ t : ZMod L,
      (∑ k : Fin q, w i k * uniformProb (CoordSample L m l)
        (fun c => t ∈ ((B_grid.planes i).image (· + (k.val : ZMod L))).image
          (snapNext L m l c))) ≤ C₁)
    (hC₂ : ∀ i : Fin d, ∀ {t e₀ : ZMod L}, t ≠ e₀ →
      (∑ k : Fin q, w i k * uniformProb (CoordSample L m l)
        (fun c => t ∈ ((B_grid.planes i).image (· + (k.val : ZMod L))).image
          (snapNext L m l c) ∧ e₀ ∈ coordEnds L m l c)) ≤ C₂)
    (x : Site d L) (r : ℕ) {z z' : Site d L} (hadj : (torusGraph d L).Adj z z') :
    surfaceProb (Ω := PartSample d L m l) w (fun s =>
      let Q := (B_grid.shift (shiftToSite s.1)).snap m l s.2
      (∃ i : Fin d, ∃ p : ZMod L,
        RealizesDist (surf s.1 s.2) Q x r i p ∧ ¬CutsBond i p z z') ∧
      IsWallBond s.2 z z') ≤ (2 * (d : ℝ)) * C₂ := by
  obtain ⟨i₀, e₀, hcut, huniq_cut⟩ := adj_unique_cut (hp.three_le_L h2l) hadj
  have htarget_bound : ∀ i : Fin d, ∀ t : ZMod L, (i = i₀ → t ≠ e₀) →
      surfaceProb (Ω := PartSample d L m l) w (fun s =>
        t ∈ (((B_grid.shift (shiftToSite s.1)).snap m l s.2).planes i) ∧
          e₀ ∈ coordEnds L m l (s.2 i₀)) ≤ C₂ := by
    intro i t hne_t
    by_cases hi : i = i₀
    · subst i
      exact (surfaceProb_le_coord hw i₀ _
        (fun k c => t ∈ ((B_grid.planes i₀).image (· + (k.val : ZMod L))).image
          (snapNext L m l c) ∧ e₀ ∈ coordEnds L m l c)
        (fun _ h => h)).trans (hC₂ i₀ (hne_t rfl))
    · refine (surfaceProb_le_diff_coord hw hi _
        (fun k c => t ∈ ((B_grid.planes i).image (· + (k.val : ZMod L))).image
          (snapNext L m l c))
        (fun c => e₀ ∈ coordEnds L m l c)
        (fun _ h => h)).trans ?_
      exact (mul_le_mul (hC₁ i t) (prob_mem_coordEnds_le hp e₀)
        (uniformProb_nonneg _ _) hC₁_nn).trans hC₁₂
  have hcoord_bound : ∀ i : Fin d, ∀ t : ZMod L,
      surfaceProb (Ω := PartSample d L m l) w (fun s =>
        (¬CutsBond i t z z' ∧
          t ∈ (((B_grid.shift (shiftToSite s.1)).snap m l s.2).planes i)) ∧
          e₀ ∈ coordEnds L m l (s.2 i₀)) ≤ C₂ := by
    intro i t
    by_cases hct : CutsBond i t z z'
    · have hzero : surfaceProb (Ω := PartSample d L m l) w (fun s =>
          (¬CutsBond i t z z' ∧
            t ∈ (((B_grid.shift (shiftToSite s.1)).snap m l s.2).planes i)) ∧
            e₀ ∈ coordEnds L m l (s.2 i₀)) = 0 := by
        unfold surfaceProb
        refine Finset.sum_eq_zero fun τ _ => ?_
        have hu0 : uniformProb (PartSample d L m l) (fun ω =>
            (¬CutsBond i t z z' ∧
              t ∈ (((B_grid.shift (shiftToSite τ)).snap m l ω).planes i)) ∧
              e₀ ∈ coordEnds L m l (ω i₀)) = 0 := by
          unfold uniformProb
          have hf : (Finset.univ : Finset (PartSample d L m l)).filter (fun ω =>
              (¬CutsBond i t z z' ∧
                t ∈ (((B_grid.shift (shiftToSite τ)).snap m l ω).planes i)) ∧
                e₀ ∈ coordEnds L m l (ω i₀)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro _ _ h; exact h.1.1 hct
          simp [hf]
        simp [hu0]
      rw [hzero]
      have : 0 ≤ C₁ * (8 / (11 * (l : ℝ))) := by have := hp.l_pos; positivity
      exact this.trans hC₁₂
    · refine (surfaceProb_mono hw ?_).trans
        (htarget_bound i t fun hi he => hct ((huniq_cut i t).mpr ⟨hi, he⟩))
      intro _ h
      exact ⟨h.1.2, h.2⟩
  have h := surfaceProb_le_card_mul (B := C₂ + C₂) hw
    (fun s =>
      let Q := (B_grid.shift (shiftToSite s.1)).snap m l s.2
      (∃ i : Fin d, ∃ p : ZMod L,
        RealizesDist (surf s.1 s.2) Q x r i p ∧ ¬CutsBond i p z z') ∧
      IsWallBond s.2 z z')
    (Finset.univ : Finset (Fin d))
    (fun i s =>
      let Q := (B_grid.shift (shiftToSite s.1)).snap m l s.2
      ((¬CutsBond i (x i + (r : ZMod L)) z z' ∧ x i + (r : ZMod L) ∈ Q.planes i) ∧
        e₀ ∈ coordEnds L m l (s.2 i₀)) ∨
      ((¬CutsBond i (x i - ((r - 1 : ℕ) : ZMod L)) z z' ∧
        x i - ((r - 1 : ℕ) : ZMod L) ∈ Q.planes i) ∧
        e₀ ∈ coordEnds L m l (s.2 i₀)))
    (fun s ⟨⟨i, p, hreal, hncut⟩, hwall⟩ => by
      have he₀ : e₀ ∈ coordEnds L m l (s.2 i₀) :=
        (isWallBond_iff_mem_coordEnds hp h2l hadj hcut s.2).mp hwall
      rcases hreal.target_cases.2 with rfl | rfl
      · exact ⟨i, Finset.mem_univ i, Or.inl ⟨⟨hncut, hreal.2.1⟩, he₀⟩⟩
      · exact ⟨i, Finset.mem_univ i, Or.inr ⟨⟨hncut, hreal.2.1⟩, he₀⟩⟩)
    (fun i _ =>
      surfaceProb_le_of_or hw _
        (fun s =>
          (¬CutsBond i (x i + (r : ZMod L)) z z' ∧
            x i + (r : ZMod L) ∈ (((B_grid.shift (shiftToSite s.1)).snap m l s.2).planes i)) ∧
            e₀ ∈ coordEnds L m l (s.2 i₀))
        (fun s =>
          (¬CutsBond i (x i - ((r - 1 : ℕ) : ZMod L)) z z' ∧
            x i - ((r - 1 : ℕ) : ZMod L) ∈
              (((B_grid.shift (shiftToSite s.1)).snap m l s.2).planes i)) ∧
            e₀ ∈ coordEnds L m l (s.2 i₀))
        (fun _ hor => hor)
        (hcoord_bound i (x i + (r : ZMod L)))
        (hcoord_bound i (x i - ((r - 1 : ℕ) : ZMod L))))
  refine h.trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fin]
  ring

private lemma engine_prob_sameSite_and_wallBond_le
    (hp : ValidCellParams L m l) (h2l : 2 * l ≤ L)
    {M C₁ C₂ : ℝ} {w : Fin d → Fin q → ℝ} (hw : IsBoundedShiftLaw d q M w)
    (B_grid : PlaneGrid d L)
    (surf : ShiftSample d q → PartSample d L m l → Finset (Site d L))
    (hsurf : ∀ τ ω, ((B_grid.shift (shiftToSite τ)).snap m l ω).IsBoxUnion (surf τ ω))
    (hC₁_nn : 0 ≤ C₁)
    (hC₁₂ : C₁ * (8 / (11 * (l : ℝ))) ≤ C₂)
    (hC₁ : ∀ i : Fin d, ∀ t : ZMod L,
      (∑ k : Fin q, w i k * uniformProb (CoordSample L m l)
        (fun c => t ∈ ((B_grid.planes i).image (· + (k.val : ZMod L))).image
          (snapNext L m l c))) ≤ C₁)
    (hC₂ : ∀ i : Fin d, ∀ {t e₀ : ZMod L}, t ≠ e₀ →
      (∑ k : Fin q, w i k * uniformProb (CoordSample L m l)
        (fun c => t ∈ ((B_grid.planes i).image (· + (k.val : ZMod L))).image
          (snapNext L m l c) ∧ e₀ ∈ coordEnds L m l c)) ≤ C₂)
    {x z' : Site d L} (hadj : (torusGraph d L).Adj x z') {r : ℕ} (hr : 1 ≤ r) :
    surfaceProb (Ω := PartSample d L m l) w (fun s =>
      x ∉ surf s.1 s.2 ∧ z' ∉ surf s.1 s.2 ∧
        distToSet x (surf s.1 s.2) = r ∧ IsWallBond s.2 x z') ≤
      (4 * (d : ℝ)) * C₂ := by
  have hL3 : 3 ≤ L := hp.three_le_L h2l
  obtain ⟨i₀, e₀, hcut, huniq_cut⟩ := adj_unique_cut hL3 hadj
  have hC₂_nn : 0 ≤ C₂ := by
    have : 0 ≤ C₁ * (8 / (11 * (l : ℝ))) := by have := hp.l_pos; positivity
    exact this.trans hC₁₂
  have h1 : surfaceProb (Ω := PartSample d L m l) w (fun s =>
      let Q := (B_grid.shift (shiftToSite s.1)).snap m l s.2
      (∃ i : Fin d, ∃ p : ZMod L,
        RealizesDist (surf s.1 s.2) Q x r i p ∧ ¬CutsBond i p x z') ∧
      IsWallBond s.2 x z') ≤ (2 * (d : ℝ)) * C₂ :=
    engine_prob_noncutting_and_wallBond_le hp h2l hw B_grid surf
      hC₁_nn hC₁₂ hC₁ hC₂ x r hadj
  have h2 : surfaceProb (Ω := PartSample d L m l) w (fun s =>
      ∃ i₂ ∈ (Finset.univ.erase i₀ : Finset (Fin d)),
        let Q := (B_grid.shift (shiftToSite s.1)).snap m l s.2
        (x i₂ ∈ Q.planes i₂ ∧ e₀ ∈ coordEnds L m l (s.2 i₀)) ∨
        (x i₂ + 1 ∈ Q.planes i₂ ∧ e₀ ∈ coordEnds L m l (s.2 i₀))) ≤
      (2 * (d : ℝ)) * C₂ := by
    have hsum := surfaceProb_le_card_mul (B := C₂ + C₂) hw
      (fun s =>
        ∃ i₂ ∈ (Finset.univ.erase i₀ : Finset (Fin d)),
          let Q := (B_grid.shift (shiftToSite s.1)).snap m l s.2
          (x i₂ ∈ Q.planes i₂ ∧ e₀ ∈ coordEnds L m l (s.2 i₀)) ∨
          (x i₂ + 1 ∈ Q.planes i₂ ∧ e₀ ∈ coordEnds L m l (s.2 i₀)))
      (Finset.univ.erase i₀)
      (fun i₂ s =>
        let Q := (B_grid.shift (shiftToSite s.1)).snap m l s.2
        (x i₂ ∈ Q.planes i₂ ∧ e₀ ∈ coordEnds L m l (s.2 i₀)) ∨
        (x i₂ + 1 ∈ Q.planes i₂ ∧ e₀ ∈ coordEnds L m l (s.2 i₀)))
      (fun _ h => h)
      (fun i₂ hi₂ => by
        have hne : i₂ ≠ i₀ := (Finset.mem_erase.mp hi₂).1
        refine surfaceProb_le_of_or hw _
          (fun s =>
            x i₂ ∈ (((B_grid.shift (shiftToSite s.1)).snap m l s.2).planes i₂) ∧
              e₀ ∈ coordEnds L m l (s.2 i₀))
          (fun s =>
            x i₂ + 1 ∈ (((B_grid.shift (shiftToSite s.1)).snap m l s.2).planes i₂) ∧
              e₀ ∈ coordEnds L m l (s.2 i₀))
          (fun _ hor => hor) ?_ ?_
        · refine (surfaceProb_le_diff_coord hw hne _
            (fun k c => x i₂ ∈ ((B_grid.planes i₂).image (· + (k.val : ZMod L))).image
              (snapNext L m l c))
            (fun c => e₀ ∈ coordEnds L m l c)
            (fun _ h => h)).trans ?_
          exact (mul_le_mul (hC₁ i₂ (x i₂)) (prob_mem_coordEnds_le hp e₀)
            (uniformProb_nonneg _ _) hC₁_nn).trans hC₁₂
        · refine (surfaceProb_le_diff_coord hw hne _
            (fun k c => x i₂ + 1 ∈ ((B_grid.planes i₂).image (· + (k.val : ZMod L))).image
              (snapNext L m l c))
            (fun c => e₀ ∈ coordEnds L m l c)
            (fun _ h => h)).trans ?_
          exact (mul_le_mul (hC₁ i₂ (x i₂ + 1)) (prob_mem_coordEnds_le hp e₀)
            (uniformProb_nonneg _ _) hC₁_nn).trans hC₁₂)
    refine hsum.trans ?_
    have hcard : ((Finset.univ.erase i₀).card : ℝ) ≤ (d : ℝ) := by
      have := Finset.card_le_univ (Finset.univ.erase i₀)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    calc
      ((Finset.univ.erase i₀).card : ℝ) * (C₂ + C₂)
        ≤ (d : ℝ) * (C₂ + C₂) := mul_le_mul_of_nonneg_right hcard (by linarith)
      _ = (2 * (d : ℝ)) * C₂ := by ring
  have hsplit := surfaceProb_le_of_or hw
    (fun s =>
      x ∉ surf s.1 s.2 ∧ z' ∉ surf s.1 s.2 ∧
        distToSet x (surf s.1 s.2) = r ∧ IsWallBond s.2 x z')
    (fun s =>
      let Q := (B_grid.shift (shiftToSite s.1)).snap m l s.2
      (∃ i : Fin d, ∃ p : ZMod L,
        RealizesDist (surf s.1 s.2) Q x r i p ∧ ¬CutsBond i p x z') ∧
      IsWallBond s.2 x z')
    (fun s =>
      ∃ i₂ ∈ (Finset.univ.erase i₀ : Finset (Fin d)),
        let Q := (B_grid.shift (shiftToSite s.1)).snap m l s.2
        (x i₂ ∈ Q.planes i₂ ∧ e₀ ∈ coordEnds L m l (s.2 i₀)) ∨
        (x i₂ + 1 ∈ Q.planes i₂ ∧ e₀ ∈ coordEnds L m l (s.2 i₀)))
    (fun s ⟨_, hz'E, hd, hwall⟩ => by
      obtain ⟨i, p, _, hreal⟩ := exists_plane_realizesDist (hsurf s.1 s.2) hr hd
      by_cases hcp : CutsBond i p x z'
      · right
        obtain ⟨hi_eq, hp_eq⟩ := (huniq_cut i p).mp hcp
        subst i
        subst p
        obtain ⟨i₂, hi₂_ne, hmem₂⟩ :=
          cutting_realizesDist_other_coord hL3 (hsurf s.1 s.2) hz'E hcut hr hreal
        have he₀ : e₀ ∈ coordEnds L m l (s.2 i₀) :=
          (isWallBond_iff_mem_coordEnds hp h2l hadj hcut s.2).mp hwall
        refine ⟨i₂, Finset.mem_erase.mpr ⟨hi₂_ne, Finset.mem_univ i₂⟩, ?_⟩
        exact hmem₂.imp (fun h => ⟨h, he₀⟩) (fun h => ⟨h, he₀⟩)
      · exact Or.inl ⟨⟨i, p, hreal, hcp⟩, hwall⟩)
    h1 h2
  linarith

private lemma engine_prob_boundary_bond_le
    (hp : ValidCellParams L m l) (h2l : 2 * l ≤ L)
    {M C₁ : ℝ} {w : Fin d → Fin q → ℝ} (hw : IsBoundedShiftLaw d q M w)
    (B_grid : PlaneGrid d L)
    (surf : ShiftSample d q → PartSample d L m l → Finset (Site d L))
    (hsurf : ∀ τ ω, ((B_grid.shift (shiftToSite τ)).snap m l ω).IsBoxUnion (surf τ ω))
    (hC₁ : ∀ i : Fin d, ∀ t : ZMod L,
      (∑ k : Fin q, w i k * uniformProb (CoordSample L m l)
        (fun c => t ∈ ((B_grid.planes i).image (· + (k.val : ZMod L))).image
          (snapNext L m l c))) ≤ C₁)
    {z z' : Site d L} (hadj : (torusGraph d L).Adj z z') :
    surfaceProb (Ω := PartSample d L m l) w (fun s =>
      (z ∈ surf s.1 s.2 ∧ z' ∉ surf s.1 s.2) ∨
      (z ∉ surf s.1 s.2 ∧ z' ∈ surf s.1 s.2)) ≤ C₁ := by
  obtain ⟨i₀, e₀, hcut, _⟩ := adj_unique_cut (hp.three_le_L h2l) hadj
  exact (surfaceProb_le_coord hw i₀ _
    (fun k c => e₀ ∈ ((B_grid.planes i₀).image (· + (k.val : ZMod L))).image
      (snapNext L m l c))
    (fun s hbdy => cut_mem_planes_of_boundary_bond (hsurf s.1 s.2) hcut hbdy)).trans
    (hC₁ i₀ e₀)

end ProductEngine

/-! ## Main Theorems: Lemma 8.1(c) for the primary surface `I` -/

/-- Lemma 8.1(c), first bound, for `I` under any bounded-density shift law `w`:
`Prob(r(x) = r) ≤ 128 d M / (11 q)` for all `x` and `r ≥ 1`. -/
theorem prob_distToSet_snappedSurface_le_weighted {d L q m l h : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O)
    {M : ℝ} {w : Fin d → Fin q → ℝ} (hw : IsBoundedShiftLaw d q M w)
    (x : Site d L) {r : ℕ} (hr : 1 ≤ r) :
    surfaceProb (Ω := PartSample d L m l) w
      (fun s => distToSet x (snappedSurface m l O (shiftToSite s.1) s.2) = r) ≤
      128 * (d : ℝ) * M / (11 * (q : ℝ)) := by
  have hh : 0 < h := by omega
  have h2l_h : 2 * l ≤ h := by omega
  have h2l_q : 2 * l ≤ q := by omega
  have h := engine_prob_distToSet_le hp hw G
    (fun τ ω => snappedSurface m l O (shiftToSite τ) ω)
    (fun τ ω => snappedSurface_isBoxUnion hp ω (fun i p hp' => h2l_h.trans (hgap i p hp')) hO _)
    (fun i t => prob_mem_snapped_planes_le hp hq hqL (G.nonempty i) hh (hgap i) hqh h2l_q
      (hw.nonneg i) (hw.le_bound i) t)
    x hr
  exact h.trans_eq (by ring)

/-- Lemma 8.1(c), first bound, for `I` on the explicit finite uniform sample space
`SurfaceSample d L q m l`: `Prob(r(x) = r) ≤ 128 d / (11 q)`. -/
theorem prob_distToSet_snappedSurface_le {d L q m l h : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O)
    (x : Site d L) {r : ℕ} (hr : 1 ≤ r) :
    uniformProb (SurfaceSample d L q m l)
      (fun s => distToSet x (snappedSurface m l O (shiftToSite s.1) s.2) = r) ≤
      128 * (d : ℝ) / (11 * (q : ℝ)) := by
  rw [← surfaceProb_uniform_eq q]
  simpa using prob_distToSet_snappedSurface_le_weighted hp hq hqL hgap hqh hlq hO
    (uniformShiftLaw_isBounded d hq) x hr

/-- Lemma 8.1(c), second bound (non-cutting plane realizing `r(x)`), for `I` under any
bounded-density shift law `w`. -/
theorem prob_noncutting_realizesDist_and_wallBond_le_weighted {d L q m l h : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    (O : Finset (Site d L))
    {M : ℝ} {w : Fin d → Fin q → ℝ} (hw : IsBoundedShiftLaw d q M w)
    (x : Site d L) (r : ℕ) {z z' : Site d L} (hadj : (torusGraph d L).Adj z z') :
    surfaceProb (Ω := PartSample d L m l) w (fun s =>
      let I := snappedSurface m l O (shiftToSite s.1) s.2
      let Q := (G.shift (shiftToSite s.1)).snap m l s.2
      (∃ i : Fin d, ∃ p : ZMod L, RealizesDist I Q x r i p ∧ ¬CutsBond i p z z') ∧
      IsWallBond s.2 z z') ≤
      512 * (d : ℝ) * M / (11 * (q : ℝ) * (l : ℝ)) := by
  have hh : 0 < h := by omega
  have h2l_q : 2 * l ≤ q := by omega
  have h2l_L : 2 * l ≤ L := h2l_q.trans hqL
  have hM_nn : 0 ≤ M := by
    by_cases hd0 : d = 0
    · subst hd0
      have hfin0 : IsEmpty (Fin 0) := inferInstance
      exfalso
      obtain ⟨_, i₀, _⟩ := hadj
      exact hfin0.false i₀
    · let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩
      have h0 : 0 ≤ M / (q : ℝ) := (hw.nonneg i₀ ⟨0, hq⟩).trans (hw.le_bound i₀ ⟨0, hq⟩)
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      have := mul_nonneg h0 hq_pos.le
      rwa [div_mul_cancel₀ _ hq_pos.ne'] at this
  have hC₁_nn : 0 ≤ 64 * M / (11 * (q : ℝ)) := by positivity
  have hC₁₂ : (64 * M / (11 * (q : ℝ))) * (8 / (11 * (l : ℝ))) ≤
      256 * M / (11 * (q : ℝ) * (l : ℝ)) := by
    have hql_pos : (0 : ℝ) < (q : ℝ) * (l : ℝ) := by have := hp.l_pos; positivity
    have hrew1 : (64 * M / (11 * (q : ℝ))) * (8 / (11 * (l : ℝ))) =
        (512 / 121) * (M / ((q : ℝ) * (l : ℝ))) := by ring
    have hrew2 : 256 * M / (11 * (q : ℝ) * (l : ℝ)) =
        (256 / 11) * (M / ((q : ℝ) * (l : ℝ))) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h := engine_prob_noncutting_and_wallBond_le hp h2l_L hw G
    (fun τ ω => snappedSurface m l O (shiftToSite τ) ω)
    hC₁_nn hC₁₂
    (fun i t => prob_mem_snapped_planes_le hp hq hqL (G.nonempty i) hh (hgap i) hqh h2l_q
      (hw.nonneg i) (hw.le_bound i) t)
    (fun i _ _ hte => prob_mem_snapped_planes_and_end_le hp hq hqL (G.nonempty i) hh (hgap i)
      hqh h2l_q (hw.nonneg i) (hw.le_bound i) hte)
    x r hadj
  exact h.trans_eq (by ring)

/-- Lemma 8.1(c), second bound (non-cutting plane realizing `r(x)`), for `I` on the explicit
finite uniform sample space `SurfaceSample d L q m l`. -/
theorem prob_noncutting_realizesDist_and_wallBond_le {d L q m l h : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    (O : Finset (Site d L))
    (x : Site d L) (r : ℕ) {z z' : Site d L} (hadj : (torusGraph d L).Adj z z') :
    uniformProb (SurfaceSample d L q m l) (fun s =>
      let I := snappedSurface m l O (shiftToSite s.1) s.2
      let Q := (G.shift (shiftToSite s.1)).snap m l s.2
      (∃ i : Fin d, ∃ p : ZMod L, RealizesDist I Q x r i p ∧ ¬CutsBond i p z z') ∧
      IsWallBond s.2 z z') ≤
      512 * (d : ℝ) / (11 * (q : ℝ) * (l : ℝ)) := by
  rw [← surfaceProb_uniform_eq q]
  simpa using prob_noncutting_realizesDist_and_wallBond_le_weighted hp hq hqL hgap hqh hlq O
    (uniformShiftLaw_isBounded d hq) x r hadj

/-- Lemma 8.1(c), second bound (`z = x` full event, including cutting planes), for `I` under any
bounded-density shift law `w`. -/
theorem prob_distToSet_and_wallBond_at_x_le_weighted {d L q m l h : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O)
    {M : ℝ} {w : Fin d → Fin q → ℝ} (hw : IsBoundedShiftLaw d q M w)
    {x z' : Site d L} (hadj : (torusGraph d L).Adj x z') {r : ℕ} (hr : 1 ≤ r) :
    surfaceProb (Ω := PartSample d L m l) w (fun s =>
      let I := snappedSurface m l O (shiftToSite s.1) s.2
      x ∉ I ∧ z' ∉ I ∧ distToSet x I = r ∧ IsWallBond s.2 x z') ≤
      1024 * (d : ℝ) * M / (11 * (q : ℝ) * (l : ℝ)) := by
  have hh : 0 < h := by omega
  have h2l_h : 2 * l ≤ h := by omega
  have h2l_q : 2 * l ≤ q := by omega
  have h2l_L : 2 * l ≤ L := h2l_q.trans hqL
  have hM_nn : 0 ≤ M := by
    obtain ⟨_, i₀, _⟩ := hadj
    have h0 : 0 ≤ M / (q : ℝ) := (hw.nonneg i₀ ⟨0, hq⟩).trans (hw.le_bound i₀ ⟨0, hq⟩)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have := mul_nonneg h0 hq_pos.le
    rwa [div_mul_cancel₀ _ hq_pos.ne'] at this
  have hC₁_nn : 0 ≤ 64 * M / (11 * (q : ℝ)) := by positivity
  have hC₁₂ : (64 * M / (11 * (q : ℝ))) * (8 / (11 * (l : ℝ))) ≤
      256 * M / (11 * (q : ℝ) * (l : ℝ)) := by
    have hql_pos : (0 : ℝ) < (q : ℝ) * (l : ℝ) := by have := hp.l_pos; positivity
    have hrew1 : (64 * M / (11 * (q : ℝ))) * (8 / (11 * (l : ℝ))) =
        (512 / 121) * (M / ((q : ℝ) * (l : ℝ))) := by ring
    have hrew2 : 256 * M / (11 * (q : ℝ) * (l : ℝ)) =
        (256 / 11) * (M / ((q : ℝ) * (l : ℝ))) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h := engine_prob_sameSite_and_wallBond_le hp h2l_L hw G
    (fun τ ω => snappedSurface m l O (shiftToSite τ) ω)
    (fun τ ω => snappedSurface_isBoxUnion hp ω (fun i p hp' => h2l_h.trans (hgap i p hp')) hO _)
    hC₁_nn hC₁₂
    (fun i t => prob_mem_snapped_planes_le hp hq hqL (G.nonempty i) hh (hgap i) hqh h2l_q
      (hw.nonneg i) (hw.le_bound i) t)
    (fun i _ _ hte => prob_mem_snapped_planes_and_end_le hp hq hqL (G.nonempty i) hh (hgap i)
      hqh h2l_q (hw.nonneg i) (hw.le_bound i) hte)
    hadj hr
  exact h.trans_eq (by ring)

/-- Lemma 8.1(c), second bound (`z = x` full event, including cutting planes), for `I` on the
explicit finite uniform sample space `SurfaceSample d L q m l`. -/
theorem prob_distToSet_and_wallBond_at_x_le {d L q m l h : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O)
    {x z' : Site d L} (hadj : (torusGraph d L).Adj x z') {r : ℕ} (hr : 1 ≤ r) :
    uniformProb (SurfaceSample d L q m l) (fun s =>
      let I := snappedSurface m l O (shiftToSite s.1) s.2
      x ∉ I ∧ z' ∉ I ∧ distToSet x I = r ∧ IsWallBond s.2 x z') ≤
      1024 * (d : ℝ) / (11 * (q : ℝ) * (l : ℝ)) := by
  rw [← surfaceProb_uniform_eq q]
  simpa using prob_distToSet_and_wallBond_at_x_le_weighted hp hq hqL hgap hqh hlq hO
    (uniformShiftLaw_isBounded d hq) hadj hr

/-- Combined second bound of Lemma 8.1(c) for `I` under any bounded-density shift law `w`,
covering both `z = x` (unrestricted realizing plane) and `z ≠ x` (non-cutting realizing plane). -/
theorem lemma_8_1_c_wallBond_snappedSurface_weighted {d L q m l h : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O)
    {M : ℝ} {w : Fin d → Fin q → ℝ} (hw : IsBoundedShiftLaw d q M w)
    (x : Site d L) {r : ℕ} (hr : 1 ≤ r)
    {z z' : Site d L} (hadj : (torusGraph d L).Adj z z') :
    surfaceProb (Ω := PartSample d L m l) w (fun s =>
      let I := snappedSurface m l O (shiftToSite s.1) s.2
      let Q := (G.shift (shiftToSite s.1)).snap m l s.2
      z ∉ I ∧ z' ∉ I ∧ IsWallBond s.2 z z' ∧
        (if z = x then distToSet x I = r
         else ∃ i : Fin d, ∃ p : ZMod L, RealizesDist I Q x r i p ∧ ¬CutsBond i p z z')) ≤
      1024 * (d : ℝ) * M / (11 * (q : ℝ) * (l : ℝ)) := by
  by_cases hzx : z = x
  · subst hzx
    refine (surfaceProb_mono hw fun s hs => ?_).trans
      (prob_distToSet_and_wallBond_at_x_le_weighted hp hq hqL hgap hqh hlq hO hw hadj hr)
    have hd : distToSet z (snappedSurface m l O (shiftToSite s.1) s.2) = r := by
      simpa using hs.2.2.2
    exact ⟨hs.1, hs.2.1, hd, hs.2.2.1⟩
  · refine (surfaceProb_mono hw fun s hs => ?_).trans
      ((prob_noncutting_realizesDist_and_wallBond_le_weighted
        hp hq hqL hgap hqh hlq O hw x r hadj).trans ?_)
    · simp only [hzx, ↓reduceIte] at hs
      exact ⟨hs.2.2.2, hs.2.2.1⟩
    · have hM_nn : 0 ≤ M := by
        obtain ⟨_, i₀, _⟩ := hadj
        have h0 : 0 ≤ M / (q : ℝ) := (hw.nonneg i₀ ⟨0, hq⟩).trans (hw.le_bound i₀ ⟨0, hq⟩)
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
        have := mul_nonneg h0 hq_pos.le
        rwa [div_mul_cancel₀ _ hq_pos.ne'] at this
      have := hp.l_pos
      have hpos : (0 : ℝ) ≤ (d : ℝ) * M / ((q : ℝ) * (l : ℝ)) := by positivity
      have hrew1 : 512 * (d : ℝ) * M / (11 * (q : ℝ) * (l : ℝ)) =
          (512 / 11) * ((d : ℝ) * M / ((q : ℝ) * (l : ℝ))) := by ring
      have hrew2 : 1024 * (d : ℝ) * M / (11 * (q : ℝ) * (l : ℝ)) =
          (1024 / 11) * ((d : ℝ) * M / ((q : ℝ) * (l : ℝ))) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_right (by norm_num) hpos

/-- Combined second bound of Lemma 8.1(c) for `I` on `SurfaceSample d L q m l`, covering both
`z = x` (unrestricted realizing plane) and `z ≠ x` (realizing plane not cutting `(z, z')`). -/
theorem lemma_8_1_c_wallBond_snappedSurface {d L q m l h : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O)
    (x : Site d L) {r : ℕ} (hr : 1 ≤ r)
    {z z' : Site d L} (hadj : (torusGraph d L).Adj z z') :
    uniformProb (SurfaceSample d L q m l) (fun s =>
      let I := snappedSurface m l O (shiftToSite s.1) s.2
      let Q := (G.shift (shiftToSite s.1)).snap m l s.2
      z ∉ I ∧ z' ∉ I ∧ IsWallBond s.2 z z' ∧
        (if z = x then distToSet x I = r
         else ∃ i : Fin d, ∃ p : ZMod L, RealizesDist I Q x r i p ∧ ¬CutsBond i p z z')) ≤
      1024 * (d : ℝ) / (11 * (q : ℝ) * (l : ℝ)) := by
  rw [← surfaceProb_uniform_eq q]
  simpa using lemma_8_1_c_wallBond_snappedSurface_weighted hp hq hqL hgap hqh hlq hO
    (uniformShiftLaw_isBounded d hq) x hr hadj

/-- Tubular shell corollary of Lemma 8.1(c) for `I`:
`Prob(1 ≤ distToSet x I ≤ k) ≤ 128 d k M / (11 q)` under any bounded-density shift law `w`. -/
theorem prob_distToSet_le_snappedSurface_le_weighted {d L q m l h : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O)
    {M : ℝ} {w : Fin d → Fin q → ℝ} (hw : IsBoundedShiftLaw d q M w)
    (x : Site d L) (k : ℕ) :
    surfaceProb (Ω := PartSample d L m l) w (fun s =>
      let r := distToSet x (snappedSurface m l O (shiftToSite s.1) s.2)
      1 ≤ r ∧ r ≤ k) ≤
      128 * (d : ℝ) * (k : ℝ) * M / (11 * (q : ℝ)) := by
  have h := surfaceProb_le_card_mul (B := 128 * (d : ℝ) * M / (11 * (q : ℝ))) hw
    (fun s =>
      let r := distToSet x (snappedSurface m l O (shiftToSite s.1) s.2)
      1 ≤ r ∧ r ≤ k)
    (Finset.Icc 1 k)
    (fun r s => distToSet x (snappedSurface m l O (shiftToSite s.1) s.2) = r)
    (fun s hs => ⟨_, Finset.mem_Icc.mpr hs, rfl⟩)
    (fun r hr => prob_distToSet_snappedSurface_le_weighted hp hq hqL hgap hqh hlq hO hw
      x (Finset.mem_Icc.mp hr).1)
  have hcard : (Finset.Icc 1 k).card = k := by simp
  refine h.trans_eq ?_
  rw [hcard]
  ring

/-- Tubular shell corollary of Lemma 8.1(c) for `I` on `SurfaceSample d L q m l`:
`Prob(1 ≤ distToSet x I ≤ k) ≤ 128 d k / (11 q)`. -/
theorem prob_distToSet_le_snappedSurface_le {d L q m l h : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O)
    (x : Site d L) (k : ℕ) :
    uniformProb (SurfaceSample d L q m l) (fun s =>
      let r := distToSet x (snappedSurface m l O (shiftToSite s.1) s.2)
      1 ≤ r ∧ r ≤ k) ≤
      128 * (d : ℝ) * (k : ℝ) / (11 * (q : ℝ)) := by
  rw [← surfaceProb_uniform_eq q]
  simpa using prob_distToSet_le_snappedSurface_le_weighted hp hq hqL hgap hqh hlq hO
    (uniformShiftLaw_isBounded d hq) x k

/-- Lemma 8.1(c), last claim, for `I` under any bounded-density shift law `w`:
any given bond `(z, z')` connects `I` and `E = Iᶜ` with probability at most `64 M / (11 q)`. -/
theorem prob_bond_connects_snappedSurface_le_weighted {d L q m l h : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O)
    {M : ℝ} {w : Fin d → Fin q → ℝ} (hw : IsBoundedShiftLaw d q M w)
    {z z' : Site d L} (hadj : (torusGraph d L).Adj z z') :
    surfaceProb (Ω := PartSample d L m l) w (fun s =>
      let I := snappedSurface m l O (shiftToSite s.1) s.2
      (z ∈ I ∧ z' ∉ I) ∨ (z ∉ I ∧ z' ∈ I)) ≤
      64 * M / (11 * (q : ℝ)) := by
  have hh : 0 < h := by omega
  have h2l_h : 2 * l ≤ h := by omega
  have h2l_q : 2 * l ≤ q := by omega
  have h2l_L : 2 * l ≤ L := h2l_q.trans hqL
  exact engine_prob_boundary_bond_le hp h2l_L hw G
    (fun τ ω => snappedSurface m l O (shiftToSite τ) ω)
    (fun τ ω => snappedSurface_isBoxUnion hp ω (fun i p hp' => h2l_h.trans (hgap i p hp')) hO _)
    (fun i t => prob_mem_snapped_planes_le hp hq hqL (G.nonempty i) hh (hgap i) hqh h2l_q
      (hw.nonneg i) (hw.le_bound i) t)
    hadj

/-- Lemma 8.1(c), last claim, for `I` on `SurfaceSample d L q m l`:
any given bond `(z, z')` connects `I` and `E = Iᶜ` with probability at most `64 / (11 q)`. -/
theorem prob_bond_connects_snappedSurface_le {d L q m l h : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O)
    {z z' : Site d L} (hadj : (torusGraph d L).Adj z z') :
    uniformProb (SurfaceSample d L q m l) (fun s =>
      let I := snappedSurface m l O (shiftToSite s.1) s.2
      (z ∈ I ∧ z' ∉ I) ∨ (z ∉ I ∧ z' ∈ I)) ≤
      64 / (11 * (q : ℝ)) := by
  rw [← surfaceProb_uniform_eq q]
  simpa using prob_bond_connects_snappedSurface_le_weighted hp hq hqL hgap hqh hlq hO
    (uniformShiftLaw_isBounded d hq) hadj

/-- Oriented boundary version of Lemma 8.1(c)'s last claim in `WeakExchange.boundary`:
for any `(z, z')`, `Prob((z, z') ∈ boundary dim L I) ≤ 64 / (11 q)`. -/
theorem prob_mem_boundary_snappedSurface_le (dim : Dim) {L q m l h : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid dim.toNat L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    {O : Finset (Sites dim L)} (hO : G.IsBoxUnion O)
    (z z' : Sites dim L) :
    uniformProb (SurfaceSample dim.toNat L q m l) (fun s =>
      (z, z') ∈ boundary dim L (snappedSurface m l O (shiftToSite s.1) s.2)) ≤
      64 / (11 * (q : ℝ)) := by
  by_cases hadj : (torusGraph dim.toNat L).Adj z z'
  · refine (uniformProb_mono fun s hs => ?_).trans
      (prob_bond_connects_snappedSurface_le hp hq hqL hgap hqh hlq hO hadj)
    have hp_mem := (Finset.mem_filter.mp hs).1
    obtain ⟨hzI, hz'E⟩ := Finset.mem_product.mp hp_mem
    exact Or.inl ⟨hzI, Finset.mem_compl.mp hz'E⟩
  · have hzero : uniformProb (SurfaceSample dim.toNat L q m l) (fun s =>
        (z, z') ∈ boundary dim L (snappedSurface m l O (shiftToSite s.1) s.2)) = 0 := by
      unfold uniformProb
      have hf : (Finset.univ : Finset (SurfaceSample dim.toNat L q m l)).filter (fun s =>
          (z, z') ∈ boundary dim L (snappedSurface m l O (shiftToSite s.1) s.2)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro _ _ hs
        exact hadj (Finset.mem_filter.mp hs).2
      simp [hf]
    rw [hzero]
    positivity

/-! ## Main Theorems: Lemma 8.1(c) for the second surface `I'` -/

section SecondSurfaceBounds

private lemma secondGrid_prob_mem_snapped_le {d L q m l h T : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h) (hlq : 2 * l ≤ q)
    {M : ℝ} {v : Fin q → ℝ} (hv_nn : ∀ k, 0 ≤ v k) (hv_le : ∀ k, v k ≤ M / (q : ℝ))
    (i : Fin d) (t : ZMod L) :
    (∑ k : Fin q, v k * uniformProb (CoordSample L m l)
      (fun c => t ∈ (((G.secondGrid T).planes i).image (· + (k.val : ZMod L))).image
        (snapNext L m l c))) ≤
      128 * M / (11 * (q : ℝ)) := by
  have hh : 0 < h := by omega
  let S₁ := (G.planes i).image (· + -(T : ZMod L))
  let S₂ := (G.planes i).image (· + (T : ZMod L))
  have hS₁ : S₁.Nonempty := (G.nonempty i).image _
  have hS₂ : S₂.Nonempty := (G.nonempty i).image _
  have hgap₁ : ∀ p ∈ S₁, h ≤ planeGap S₁ hS₁ p :=
    G.shift_hasMinGap hgap (fun _ => -(T : ZMod L)) i
  have hgap₂ : ∀ p ∈ S₂, h ≤ planeGap S₂ hS₂ p :=
    G.shift_hasMinGap hgap (fun _ => (T : ZMod L)) i
  have hunion : ∀ k : Fin q, ∀ c : CoordSample L m l,
      t ∈ (((G.secondGrid T).planes i).image (· + (k.val : ZMod L))).image (snapNext L m l c) →
      t ∈ (S₁.image (· + (k.val : ZMod L))).image (snapNext L m l c) ∨
      t ∈ (S₂.image (· + (k.val : ZMod L))).image (snapNext L m l c) := by
    intro k c ht
    obtain ⟨p₁, hp₁, hsnap⟩ := Finset.mem_image.mp ht
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp₁
    rcases Finset.mem_union.mp hp₀ with h1 | h2
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      left
      refine Finset.mem_image.mpr ⟨(a + -(T : ZMod L)) + (k.val : ZMod L), ?_, ?_⟩
      · exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha)
      · rw [← sub_eq_add_neg]; exact hsnap
    · right
      exact Finset.mem_image.mpr ⟨p₀ + (k.val : ZMod L), Finset.mem_image_of_mem _ h2, hsnap⟩
  calc
    (∑ k : Fin q, v k * uniformProb (CoordSample L m l)
        (fun c => t ∈ (((G.secondGrid T).planes i).image (· + (k.val : ZMod L))).image
          (snapNext L m l c)))
      ≤ ∑ k : Fin q, v k *
          (uniformProb (CoordSample L m l)
            (fun c => t ∈ (S₁.image (· + (k.val : ZMod L))).image (snapNext L m l c)) +
           uniformProb (CoordSample L m l)
            (fun c => t ∈ (S₂.image (· + (k.val : ZMod L))).image (snapNext L m l c))) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hv_nn k)
        exact (uniformProb_mono (hunion k)).trans (uniformProb_or_le _ _)
    _ = (∑ k : Fin q, v k * uniformProb (CoordSample L m l)
          (fun c => t ∈ (S₁.image (· + (k.val : ZMod L))).image (snapNext L m l c))) +
        (∑ k : Fin q, v k * uniformProb (CoordSample L m l)
          (fun c => t ∈ (S₂.image (· + (k.val : ZMod L))).image (snapNext L m l c))) := by
        simp_rw [mul_add]
        exact Finset.sum_add_distrib
    _ ≤ (64 * M / (11 * (q : ℝ))) + (64 * M / (11 * (q : ℝ))) :=
        add_le_add
          (prob_mem_snapped_planes_le hp hq hqL hS₁ hh hgap₁ hqh hlq hv_nn hv_le t)
          (prob_mem_snapped_planes_le hp hq hqL hS₂ hh hgap₂ hqh hlq hv_nn hv_le t)
    _ = 128 * M / (11 * (q : ℝ)) := by ring

private lemma secondGrid_prob_mem_snapped_and_end_le {d L q m l h T : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h) (hlq : 2 * l ≤ q)
    {M : ℝ} {v : Fin q → ℝ} (hv_nn : ∀ k, 0 ≤ v k) (hv_le : ∀ k, v k ≤ M / (q : ℝ))
    (i : Fin d) {t e₀ : ZMod L} (hte : t ≠ e₀) :
    (∑ k : Fin q, v k * uniformProb (CoordSample L m l)
      (fun c => t ∈ (((G.secondGrid T).planes i).image (· + (k.val : ZMod L))).image
        (snapNext L m l c) ∧ e₀ ∈ coordEnds L m l c)) ≤
      512 * M / (11 * (q : ℝ) * (l : ℝ)) := by
  have hh : 0 < h := by omega
  let S₁ := (G.planes i).image (· + -(T : ZMod L))
  let S₂ := (G.planes i).image (· + (T : ZMod L))
  have hS₁ : S₁.Nonempty := (G.nonempty i).image _
  have hS₂ : S₂.Nonempty := (G.nonempty i).image _
  have hgap₁ : ∀ p ∈ S₁, h ≤ planeGap S₁ hS₁ p :=
    G.shift_hasMinGap hgap (fun _ => -(T : ZMod L)) i
  have hgap₂ : ∀ p ∈ S₂, h ≤ planeGap S₂ hS₂ p :=
    G.shift_hasMinGap hgap (fun _ => (T : ZMod L)) i
  have hunion : ∀ k : Fin q, ∀ c : CoordSample L m l,
      (t ∈ (((G.secondGrid T).planes i).image (· + (k.val : ZMod L))).image (snapNext L m l c) ∧
        e₀ ∈ coordEnds L m l c) →
      (t ∈ (S₁.image (· + (k.val : ZMod L))).image (snapNext L m l c) ∧ e₀ ∈ coordEnds L m l c) ∨
      (t ∈ (S₂.image (· + (k.val : ZMod L))).image (snapNext L m l c) ∧ e₀ ∈ coordEnds L m l c) := by
    rintro k c ⟨ht, he₀⟩
    obtain ⟨p₁, hp₁, hsnap⟩ := Finset.mem_image.mp ht
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp₁
    rcases Finset.mem_union.mp hp₀ with h1 | h2
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      refine Or.inl ⟨Finset.mem_image.mpr ⟨(a + -(T : ZMod L)) + (k.val : ZMod L), ?_, ?_⟩, he₀⟩
      · exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha)
      · rw [← sub_eq_add_neg]; exact hsnap
    · exact Or.inr ⟨Finset.mem_image.mpr
        ⟨p₀ + (k.val : ZMod L), Finset.mem_image_of_mem _ h2, hsnap⟩, he₀⟩
  calc
    (∑ k : Fin q, v k * uniformProb (CoordSample L m l)
        (fun c => t ∈ (((G.secondGrid T).planes i).image (· + (k.val : ZMod L))).image
          (snapNext L m l c) ∧ e₀ ∈ coordEnds L m l c))
      ≤ ∑ k : Fin q, v k *
          (uniformProb (CoordSample L m l)
            (fun c => t ∈ (S₁.image (· + (k.val : ZMod L))).image (snapNext L m l c) ∧
              e₀ ∈ coordEnds L m l c) +
           uniformProb (CoordSample L m l)
            (fun c => t ∈ (S₂.image (· + (k.val : ZMod L))).image (snapNext L m l c) ∧
              e₀ ∈ coordEnds L m l c)) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hv_nn k)
        exact (uniformProb_mono (hunion k)).trans (uniformProb_or_le _ _)
    _ = (∑ k : Fin q, v k * uniformProb (CoordSample L m l)
          (fun c => t ∈ (S₁.image (· + (k.val : ZMod L))).image (snapNext L m l c) ∧
            e₀ ∈ coordEnds L m l c)) +
        (∑ k : Fin q, v k * uniformProb (CoordSample L m l)
          (fun c => t ∈ (S₂.image (· + (k.val : ZMod L))).image (snapNext L m l c) ∧
            e₀ ∈ coordEnds L m l c)) := by
        simp_rw [mul_add]
        exact Finset.sum_add_distrib
    _ ≤ (256 * M / (11 * (q : ℝ) * (l : ℝ))) + (256 * M / (11 * (q : ℝ) * (l : ℝ))) :=
        add_le_add
          (prob_mem_snapped_planes_and_end_le hp hq hqL hS₁ hh hgap₁ hqh hlq hv_nn hv_le hte)
          (prob_mem_snapped_planes_and_end_le hp hq hqL hS₂ hh hgap₂ hqh hlq hv_nn hv_le hte)
    _ = 512 * M / (11 * (q : ℝ) * (l : ℝ)) := by ring

/-- Lemma 8.1(c), first bound, for the second surface `I'` under any bounded-density shift law `w`:
`Prob(r'(x) = r) ≤ 256 d M / (11 q)`. -/
theorem prob_distToSet_secondSurface_le_weighted {d L q m l h T : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h)
    (hlT : l ≤ T) (hTq : 16 * T ≤ q)
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O)
    {M : ℝ} {w : Fin d → Fin q → ℝ} (hw : IsBoundedShiftLaw d q M w)
    (x : Site d L) {r : ℕ} (hr : 1 ≤ r) :
    surfaceProb (Ω := PartSample d L m l) w
      (fun s => distToSet x (secondSurface m l T O (shiftToSite s.1) s.2) = r) ≤
      256 * (d : ℝ) * M / (11 * (q : ℝ)) := by
  have h4T : 4 * T ≤ h := by omega
  have h2l_q : 2 * l ≤ q := by omega
  have h := engine_prob_distToSet_le hp hw (G.secondGrid T)
    (fun τ ω' => secondSurface m l T O (shiftToSite τ) ω')
    (fun τ ω' => by
      rw [G.secondGrid_shift T (shiftToSite τ)]
      exact secondSurface_isBoxUnion hp ω' hgap hlT h4T hO (shiftToSite τ))
    (fun i t => secondGrid_prob_mem_snapped_le hp hq hqL hgap hqh h2l_q
      (hw.nonneg i) (hw.le_bound i) i t)
    x hr
  exact h.trans_eq (by ring)

/-- Lemma 8.1(c), first bound, for the second surface `I'` on `SurfaceSample d L q m l`:
`Prob(r'(x) = r) ≤ 256 d / (11 q)`. -/
theorem prob_distToSet_secondSurface_le {d L q m l h T : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h)
    (hlT : l ≤ T) (hTq : 16 * T ≤ q)
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O)
    (x : Site d L) {r : ℕ} (hr : 1 ≤ r) :
    uniformProb (SurfaceSample d L q m l)
      (fun s => distToSet x (secondSurface m l T O (shiftToSite s.1) s.2) = r) ≤
      256 * (d : ℝ) / (11 * (q : ℝ)) := by
  rw [← surfaceProb_uniform_eq q]
  simpa using prob_distToSet_secondSurface_le_weighted hp hq hqL hgap hqh hlT hTq hO
    (uniformShiftLaw_isBounded d hq) x hr

/-- Combined second bound of Lemma 8.1(c) for the second surface `I'` under any
bounded-density shift law `w`, covering both `z = x` and `z ≠ x` (non-cutting realizing plane). -/
theorem lemma_8_1_c_wallBond_secondSurface_weighted {d L q m l h T : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h)
    (hlT : l ≤ T) (hTq : 16 * T ≤ q)
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O)
    {M : ℝ} {w : Fin d → Fin q → ℝ} (hw : IsBoundedShiftLaw d q M w)
    (x : Site d L) {r : ℕ} (hr : 1 ≤ r)
    {z z' : Site d L} (hadj : (torusGraph d L).Adj z z') :
    surfaceProb (Ω := PartSample d L m l) w (fun s =>
      let I' := secondSurface m l T O (shiftToSite s.1) s.2
      let Q' := ((G.shift (shiftToSite s.1)).secondGrid T).snap m l s.2
      z ∉ I' ∧ z' ∉ I' ∧ IsWallBond s.2 z z' ∧
        (if z = x then distToSet x I' = r
         else ∃ i : Fin d, ∃ p : ZMod L, RealizesDist I' Q' x r i p ∧ ¬CutsBond i p z z')) ≤
      2048 * (d : ℝ) * M / (11 * (q : ℝ) * (l : ℝ)) := by
  have h4T : 4 * T ≤ h := by omega
  have h2l_q : 2 * l ≤ q := by omega
  have h2l_L : 2 * l ≤ L := h2l_q.trans hqL
  have hM_nn : 0 ≤ M := by
    obtain ⟨_, i₀, _⟩ := hadj
    have h0 : 0 ≤ M / (q : ℝ) := (hw.nonneg i₀ ⟨0, hq⟩).trans (hw.le_bound i₀ ⟨0, hq⟩)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have := mul_nonneg h0 hq_pos.le
    rwa [div_mul_cancel₀ _ hq_pos.ne'] at this
  have hC₁_nn : (0 : ℝ) ≤ 128 * M / (11 * (q : ℝ)) := by positivity
  have hC₁₂ : (128 * M / (11 * (q : ℝ))) * (8 / (11 * (l : ℝ))) ≤
      512 * M / (11 * (q : ℝ) * (l : ℝ)) := by
    have hql_pos : (0 : ℝ) < (q : ℝ) * (l : ℝ) := by have := hp.l_pos; positivity
    have hrew1 : (128 * M / (11 * (q : ℝ))) * (8 / (11 * (l : ℝ))) =
        (1024 / 121) * (M / ((q : ℝ) * (l : ℝ))) := by ring
    have hrew2 : 512 * M / (11 * (q : ℝ) * (l : ℝ)) =
        (512 / 11) * (M / ((q : ℝ) * (l : ℝ))) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  by_cases hzx : z = x
  · subst hzx
    refine (surfaceProb_mono hw (Q := fun s =>
        let I' := secondSurface m l T O (shiftToSite s.1) s.2
        z ∉ I' ∧ z' ∉ I' ∧ distToSet z I' = r ∧ IsWallBond s.2 z z') ?_).trans ?_
    · intro s hs
      have hd : distToSet z (secondSurface m l T O (shiftToSite s.1) s.2) = r := by
        simpa using hs.2.2.2
      exact ⟨hs.1, hs.2.1, hd, hs.2.2.1⟩
    · have h := engine_prob_sameSite_and_wallBond_le hp h2l_L hw (G.secondGrid T)
        (fun τ ω' => secondSurface m l T O (shiftToSite τ) ω')
        (fun τ ω' => by
          rw [G.secondGrid_shift T (shiftToSite τ)]
          exact secondSurface_isBoxUnion hp ω' hgap hlT h4T hO (shiftToSite τ))
        hC₁_nn hC₁₂
        (fun i t => secondGrid_prob_mem_snapped_le hp hq hqL hgap hqh h2l_q
          (hw.nonneg i) (hw.le_bound i) i t)
        (fun i _ _ hte => secondGrid_prob_mem_snapped_and_end_le hp hq hqL hgap hqh h2l_q
          (hw.nonneg i) (hw.le_bound i) i hte)
        hadj hr
      exact h.trans_eq (by ring)
  · refine (surfaceProb_mono hw (Q := fun s =>
        let I' := secondSurface m l T O (shiftToSite s.1) s.2
        let Q' := (((G.secondGrid T).shift (shiftToSite s.1)).snap m l s.2)
        (∃ i : Fin d, ∃ p : ZMod L, RealizesDist I' Q' x r i p ∧ ¬CutsBond i p z z') ∧
        IsWallBond s.2 z z') ?_).trans ?_
    · intro s hs
      simp only [hzx, ↓reduceIte] at hs
      rw [G.secondGrid_shift T (shiftToSite s.1)]
      exact ⟨hs.2.2.2, hs.2.2.1⟩
    · have h := engine_prob_noncutting_and_wallBond_le hp h2l_L hw (G.secondGrid T)
        (fun τ ω' => secondSurface m l T O (shiftToSite τ) ω')
        hC₁_nn hC₁₂
        (fun i t => secondGrid_prob_mem_snapped_le hp hq hqL hgap hqh h2l_q
          (hw.nonneg i) (hw.le_bound i) i t)
        (fun i _ _ hte => secondGrid_prob_mem_snapped_and_end_le hp hq hqL hgap hqh h2l_q
          (hw.nonneg i) (hw.le_bound i) i hte)
        x r hadj
      refine h.trans ?_
      have := hp.l_pos
      have hpos : (0 : ℝ) ≤ (d : ℝ) * M / ((q : ℝ) * (l : ℝ)) := by positivity
      have hrew1 : 2 * (d : ℝ) * (512 * M / (11 * (q : ℝ) * (l : ℝ))) =
          (1024 / 11) * ((d : ℝ) * M / ((q : ℝ) * (l : ℝ))) := by ring
      have hrew2 : 2048 * (d : ℝ) * M / (11 * (q : ℝ) * (l : ℝ)) =
          (2048 / 11) * ((d : ℝ) * M / ((q : ℝ) * (l : ℝ))) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_right (by norm_num) hpos

/-- Combined second bound of Lemma 8.1(c) for the second surface `I'` on
`SurfaceSample d L q m l`, covering both `z = x` and `z ≠ x` (non-cutting realizing plane). -/
theorem lemma_8_1_c_wallBond_secondSurface {d L q m l h T : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h)
    (hlT : l ≤ T) (hTq : 16 * T ≤ q)
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O)
    (x : Site d L) {r : ℕ} (hr : 1 ≤ r)
    {z z' : Site d L} (hadj : (torusGraph d L).Adj z z') :
    uniformProb (SurfaceSample d L q m l) (fun s =>
      let I' := secondSurface m l T O (shiftToSite s.1) s.2
      let Q' := ((G.shift (shiftToSite s.1)).secondGrid T).snap m l s.2
      z ∉ I' ∧ z' ∉ I' ∧ IsWallBond s.2 z z' ∧
        (if z = x then distToSet x I' = r
         else ∃ i : Fin d, ∃ p : ZMod L, RealizesDist I' Q' x r i p ∧ ¬CutsBond i p z z')) ≤
      2048 * (d : ℝ) / (11 * (q : ℝ) * (l : ℝ)) := by
  rw [← surfaceProb_uniform_eq q]
  simpa using lemma_8_1_c_wallBond_secondSurface_weighted hp hq hqL hgap hqh hlT hTq hO
    (uniformShiftLaw_isBounded d hq) x hr hadj

/-- Lemma 8.1(c), last claim, for the second surface `I'` under any bounded-density shift law `w`:
any given bond `(z, z')` connects `I'` and `E' = I'ᶜ` with probability at most `128 M / (11 q)`. -/
theorem prob_bond_connects_secondSurface_le_weighted {d L q m l h T : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h)
    (hlT : l ≤ T) (hTq : 16 * T ≤ q)
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O)
    {M : ℝ} {w : Fin d → Fin q → ℝ} (hw : IsBoundedShiftLaw d q M w)
    {z z' : Site d L} (hadj : (torusGraph d L).Adj z z') :
    surfaceProb (Ω := PartSample d L m l) w (fun s =>
      let I' := secondSurface m l T O (shiftToSite s.1) s.2
      (z ∈ I' ∧ z' ∉ I') ∨ (z ∉ I' ∧ z' ∈ I')) ≤
      128 * M / (11 * (q : ℝ)) := by
  have h4T : 4 * T ≤ h := by omega
  have h2l_q : 2 * l ≤ q := by omega
  have h2l_L : 2 * l ≤ L := h2l_q.trans hqL
  exact engine_prob_boundary_bond_le hp h2l_L hw (G.secondGrid T)
    (fun τ ω' => secondSurface m l T O (shiftToSite τ) ω')
    (fun τ ω' => by
      rw [G.secondGrid_shift T (shiftToSite τ)]
      exact secondSurface_isBoxUnion hp ω' hgap hlT h4T hO (shiftToSite τ))
    (fun i t => secondGrid_prob_mem_snapped_le hp hq hqL hgap hqh h2l_q
      (hw.nonneg i) (hw.le_bound i) i t)
    hadj

/-- Lemma 8.1(c), last claim, for the second surface `I'` on `SurfaceSample d L q m l`:
any given bond `(z, z')` connects `I'` and `E' = I'ᶜ` with probability at most `128 / (11 q)`. -/
theorem prob_bond_connects_secondSurface_le {d L q m l h T : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d L} (hgap : G.HasMinGap h) (hqh : q ≤ 2 * h)
    (hlT : l ≤ T) (hTq : 16 * T ≤ q)
    {O : Finset (Site d L)} (hO : G.IsBoxUnion O)
    {z z' : Site d L} (hadj : (torusGraph d L).Adj z z') :
    uniformProb (SurfaceSample d L q m l) (fun s =>
      let I' := secondSurface m l T O (shiftToSite s.1) s.2
      (z ∈ I' ∧ z' ∉ I') ∨ (z ∉ I' ∧ z' ∈ I')) ≤
      128 / (11 * (q : ℝ)) := by
  rw [← surfaceProb_uniform_eq q]
  simpa using prob_bond_connects_secondSurface_le_weighted hp hq hqL hgap hqh hlT hTq hO
    (uniformShiftLaw_isBounded d hq) hadj

end SecondSurfaceBounds

/-! ## Explicit joint sample space `(τ, 𝒫, 𝒫')` for the two surfaces `I` and `I'` -/

/-- Explicit finite uniform joint sample space `(τ, 𝒫, 𝒫')` for the primary surface `I`
and the second surface `I'`, with shared shift `τ` and independent partitions `𝒫, 𝒫'`. -/
abbrev TwoSurfaceSample (d L q m l : ℕ) : Type :=
  ShiftSample d q × PartSample d L m l × PartSample d L m l

lemma uniformProb_equiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (e : Ω₁ ≃ Ω₂) (P : Ω₂ → Prop) [DecidablePred P] :
    uniformProb Ω₁ (fun ω => P (e ω)) = uniformProb Ω₂ P := by
  classical
  unfold uniformProb
  rw [Fintype.card_congr e]
  congr 2
  have heq : (Finset.univ.filter fun ω => P (e ω)).image e = Finset.univ.filter P := by
    ext ω
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ω', hP, rfl⟩; exact hP
    · intro hP; exact ⟨e.symm ω, by simpa using hP, by simp⟩
  rw [← heq, Finset.card_image_of_injective _ e.injective]

lemma uniformProb_twoSurfaceSample_first {d L q m l : ℕ} [NeZero L]
    (P : SurfaceSample d L q m l → Prop) [DecidablePred P] :
    uniformProb (TwoSurfaceSample d L q m l) (fun s => P (s.1, s.2.1)) =
      uniformProb (SurfaceSample d L q m l) P := by
  let e : TwoSurfaceSample d L q m l ≃ SurfaceSample d L q m l × PartSample d L m l :=
    (Equiv.prodAssoc _ _ _).symm
  change uniformProb (TwoSurfaceSample d L q m l) (fun s => P (e s).1) = _
  rw [uniformProb_equiv (P := fun p => P p.1) e]
  exact uniformProb_fst P

lemma uniformProb_twoSurfaceSample_second {d L q m l : ℕ} [NeZero L]
    (P : SurfaceSample d L q m l → Prop) [DecidablePred P] :
    uniformProb (TwoSurfaceSample d L q m l) (fun s => P (s.1, s.2.2)) =
      uniformProb (SurfaceSample d L q m l) P := by
  let swap : TwoSurfaceSample d L q m l ≃ TwoSurfaceSample d L q m l :=
    Equiv.prodCongrRight fun _ => Equiv.prodComm _ _
  change uniformProb (TwoSurfaceSample d L q m l) (fun s => P ((swap s).1, (swap s).2.1)) = _
  rw [uniformProb_equiv (P := fun s : TwoSurfaceSample d L q m l => P (s.1, s.2.1)) swap]
  exact uniformProb_twoSurfaceSample_first P

/-! ## Direct specializations to `q`-grid cube unions (`WeakExchange.corners`) -/

/-- Full Lemma 8.1(a), (b), (c) specialized to any union `O = S.biUnion (cube q)` of `q`-grid
cubes (`S ⊆ corners dim L q`) with `q ∣ L` and `8 * l ≤ q`. -/
theorem cornerCubeUnion_lemma_8_1 (dim : Dim) {L q m l : ℕ} [NeZero L]
    (hp : ValidCellParams L m l) (hq : 0 < q) (hdvd : q ∣ L) (hlq : 8 * l ≤ q)
    {S : Finset (Sites dim L)} (hS : S ⊆ corners dim L q) :
    let O := S.biUnion (cube q)
    let G := cornerPlaneGrid dim.toNat L q
    -- (a) Box decomposition of `I` and `E = Iᶜ` with sides `≥ q / 4`
    (∀ τ : ShiftSample dim.toNat q, ∀ ω : PartSample dim.toNat L m l,
      (∃ Bs : Finset (TorusBox dim.toNat L),
        snappedSurface m l O (shiftToSite τ) ω = Bs.biUnion TorusBox.sites ∧
        ∀ B ∈ Bs, ∀ i : Fin dim.toNat, q ≤ 4 * B.side i) ∧
      (∃ Bs : Finset (TorusBox dim.toNat L),
        (snappedSurface m l O (shiftToSite τ) ω)ᶜ = Bs.biUnion TorusBox.sites ∧
        ∀ B ∈ Bs, ∀ i : Fin dim.toNat, q ≤ 4 * B.side i)) ∧
    -- (b) At most `4 * d` planes of `I` meet any cube of side `q`
    (∀ τ : ShiftSample dim.toNat q, ∀ ω : PartSample dim.toNat L m l, ∀ z : Sites dim L,
      (planesMeetingCube ((G.shift (shiftToSite τ)).snap m l ω) q z).card ≤ 4 * dim.toNat) ∧
    -- (c.1) `Prob(r(x) = r) ≤ 128 d / (11 q)`
    (∀ x : Sites dim L, ∀ r : ℕ, 1 ≤ r →
      uniformProb (SurfaceSample dim.toNat L q m l)
        (fun s => distToSet x (snappedSurface m l O (shiftToSite s.1) s.2) = r) ≤
        128 * (dim.toNat : ℝ) / (11 * (q : ℝ))) ∧
    -- (c.2) `Prob(r(x) = r, ⟨z, z'⟩ wall bond) ≤ 1024 d / (11 q l)`
    (∀ x : Sites dim L, ∀ r : ℕ, 1 ≤ r → ∀ z z' : Sites dim L,
      (torusGraph dim.toNat L).Adj z z' →
      uniformProb (SurfaceSample dim.toNat L q m l) (fun s =>
        let I := snappedSurface m l O (shiftToSite s.1) s.2
        let Q := (G.shift (shiftToSite s.1)).snap m l s.2
        z ∉ I ∧ z' ∉ I ∧ IsWallBond s.2 z z' ∧
          (if z = x then distToSet x I = r
           else ∃ i : Fin dim.toNat, ∃ p : ZMod L,
             RealizesDist I Q x r i p ∧ ¬CutsBond i p z z')) ≤
        1024 * (dim.toNat : ℝ) / (11 * (q : ℝ) * (l : ℝ))) ∧
    -- (c.3) Boundary bond probability `≤ 64 / (11 q)`
    (∀ z z' : Sites dim L,
      uniformProb (SurfaceSample dim.toNat L q m l) (fun s =>
        (z, z') ∈ boundary dim L (snappedSurface m l O (shiftToSite s.1) s.2)) ≤
        64 / (11 * (q : ℝ))) := by
  have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hdvd
  have hgap : (cornerPlaneGrid dim.toNat L q).HasMinGap q := cornerPlaneGrid_hasMinGap hq hdvd
  have hqh : q ≤ 2 * q := by omega
  have hO : (cornerPlaneGrid dim.toNat L q).IsBoxUnion (S.biUnion (cube q)) :=
    cornerPlaneGrid_isBoxUnion dim hq hdvd hS
  refine ⟨fun τ ω => snappedSurface_box_union_sides hp ω hgap hqh hlq hO (shiftToSite τ),
          fun τ ω z => card_planesMeetingCube_snapped_le hp ω hgap hq hqh hlq (shiftToSite τ) z,
          fun x r hr => prob_distToSet_snappedSurface_le hp hq hqL hgap hqh hlq hO x hr,
          fun x r hr z z' hadj =>
            lemma_8_1_c_wallBond_snappedSurface hp hq hqL hgap hqh hlq hO x hr hadj,
          fun z z' => prob_mem_boundary_snappedSurface_le dim hp hq hqL hgap hqh hlq hO z z'⟩

end WeakExchange.Geometry
