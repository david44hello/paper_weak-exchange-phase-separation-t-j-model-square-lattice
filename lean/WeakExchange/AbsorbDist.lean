-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.LeafLaw
public import WeakExchange.Weighted
public import WeakExchange.Crowding
public import WeakExchange.PlanBlocks
public import WeakExchange.Grid
public import WeakExchange.Surface
public import WeakExchange.Interior
public import WeakExchange.WhitneyGrid
import Mathlib

/-!
# Cube distances, outer collar regions, and boundary localization for Section 6

Develops the periodic grid distance `withinDist` / `cubeDist` to the non-rich cube set,
the outer collar regions `outerRegion` (`𝒪_r`), their thickened surface-cube boundaries
`collarBoundary` (`∂𝒪_r`), the sharp corner-distance transfer across lattice cubes,
and the homogeneous collar and active-cube payment bounds of Equation (6.1).
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace Absorb

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

section CornerGeometry

variable {d : Dim} {L q : ℕ} [NeZero L]

/-- Sharp corner distance transfer: if `x ∈ cube q a` and `y ∈ cube q b` for aligned
grid corners `a, b ∈ corners d L q` (`0 < q`, `q ∣ L`), then `torusMaxDist x y ≤ m * q`
implies `torusMaxDist a b ≤ m * q`. -/
theorem torusMaxDist_corners_le_of_mem_cube (hq : 0 < q) (hL : q ∣ L) {m : ℕ}
    {a b x y : Sites d L} (ha : a ∈ corners d L q) (hb : b ∈ corners d L q)
    (hx : x ∈ cube q a) (hy : y ∈ cube q b) (hxy : torusMaxDist x y ≤ m * q) :
    torusMaxDist a b ≤ m * q := by
  have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hL
  rw [Whitney.torusMaxDist_eq_sup_coordDist]
  refine Finset.sup_le fun j _ => ?_
  set u := (x j - a j).val
  set v := (y j - b j).val
  have hu : u < q := (Finset.mem_filter.mp hx).2 j
  have hv : v < q := (Finset.mem_filter.mp hy).2 j
  have hxa : x j = a j + (u : ZMod L) := by
    dsimp only [u]; rw [ZMod.natCast_zmod_val, add_sub_cancel]
  have hyb : y j = b j + (v : ZMod L) := by
    dsimp only [v]; rw [ZMod.natCast_zmod_val, add_sub_cancel]
  set z : ZMod L := a j + ((u : ZMod L) - (v : ZMod L))
  have hzb : Whitney.coordDist z (b j) = Whitney.coordDist (x j) (y j) := by
    unfold Whitney.coordDist
    have hdiff : z - b j = x j - y j := by
      dsimp only [z]; rw [hxa, hyb]; ring
    rw [hdiff]
  have haz : Whitney.coordDist (a j) z ≤ q - 1 := by
    rcases le_total v u with hvu | huv
    · rw [Whitney.coordDist_comm]
      unfold Whitney.coordDist
      have hdiff : z - a j = ((u - v : ℕ) : ZMod L) := by
        dsimp only [z]; rw [Nat.cast_sub hvu]; ring
      rw [hdiff, ZMod.val_natCast_of_lt (by omega)]
      exact (min_le_left _ _).trans (by omega)
    · unfold Whitney.coordDist
      have hdiff : a j - z = ((v - u : ℕ) : ZMod L) := by
        dsimp only [z]; rw [Nat.cast_sub huv]; ring
      rw [hdiff, ZMod.val_natCast_of_lt (by omega)]
      exact (min_le_left _ _).trans (by omega)
  have hlt : Whitney.coordDist (a j) (b j) < (m + 1) * q := by
    have h1 := Whitney.coordDist_triangle (a j) z (b j)
    have h2 : Whitney.coordDist (x j) (y j) ≤ m * q :=
      (Whitney.coordDist_le_torusMaxDist x y j).trans hxy
    rw [hzb] at h1
    rw [add_mul, one_mul]
    omega
  have hdvd_val : q ∣ (a j - b j).val :=
    divides_difference hL ((Finset.mem_filter.mp ha).2 j) ((Finset.mem_filter.mp hb).2 j)
  have hdvd_cd : q ∣ Whitney.coordDist (a j) (b j) := by
    unfold Whitney.coordDist
    by_cases hle : (a j - b j).val ≤ L - (a j - b j).val
    · rw [Nat.min_eq_left hle]; exact hdvd_val
    · rw [Nat.min_eq_right (le_of_not_ge hle)]; exact Nat.dvd_sub hL hdvd_val
  obtain ⟨t, ht⟩ := hdvd_cd
  have htm : t < m + 1 := by
    have hmul : q * t < q * (m + 1) := by rw [← ht, mul_comm q (m + 1)]; exact hlt
    exact (Nat.mul_lt_mul_left hq).mp hmul
  rw [ht, mul_comm]
  exact Nat.mul_le_mul_right q (Nat.lt_succ_iff.mp htm)

lemma neighborhood_subset_corners (hL : q ∣ L) {r : ℕ} {a : Sites d L}
    (ha : a ∈ corners d L q) :
    neighborhood d q r a ⊆ corners d L q := by
  intro b hb
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
  exact step_corner hL ha k

omit [NeZero L] in
lemma mem_neighborhood_self (q r : ℕ) (a : Sites d L) :
    a ∈ neighborhood d q r a := by
  refine Finset.mem_image.mpr ⟨0, ?_, ?_⟩
  · simp [Fintype.mem_piFinset]
  · funext i; simp [stepBy]

lemma mem_neighborhood_iff (hq : 0 < q) (hL : q ∣ L) {r : ℕ} {a b : Sites d L}
    (ha : a ∈ corners d L q) (hb : b ∈ corners d L q) :
    b ∈ neighborhood d q r a ↔ torusMaxDist b a ≤ r * q := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    exact step_distance a fun i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk i)
  · intro h
    obtain ⟨k, hk, rfl⟩ := near_offset (r := r) hq hL hb ha h
    exact Finset.mem_image.mpr
      ⟨k, Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (hk i), rfl⟩

lemma mem_neighborhood_comm (hq : 0 < q) (hL : q ∣ L) {r : ℕ} {a b : Sites d L}
    (ha : a ∈ corners d L q) (hb : b ∈ corners d L q) :
    b ∈ neighborhood d q r a ↔ a ∈ neighborhood d q r b := by
  rw [mem_neighborhood_iff hq hL ha hb, mem_neighborhood_iff hq hL hb ha,
    Whitney.torusMaxDist_comm]

/-- Union of all base `q`-cubes within `r` cube steps of corner `a`. -/
def nearCube (d : Dim) (L q r : ℕ) [NeZero L] (a : Sites d L) : Region d L :=
  (neighborhood d q r a).biUnion (cube q)

/-- `5Q`, the union of base `q`-cubes at distance at most `2` from `Q`. -/
def fiveCube (d : Dim) (L q : ℕ) [NeZero L] (a : Sites d L) : Region d L :=
  nearCube d L q 2 a

lemma nearCube_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (a : Sites d L) :
    nearCube d L q r₁ a ⊆ nearCube d L q r₂ a := by
  refine Finset.biUnion_subset_biUnion_of_subset_left (cube q) ?_
  intro b hb
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
  refine Finset.mem_image.mpr ⟨k, Fintype.mem_piFinset.mpr fun i => ?_, rfl⟩
  have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk i)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

lemma cube_subset_nearCube (r : ℕ) (a : Sites d L) :
    cube q a ⊆ nearCube d L q r a :=
  Finset.subset_biUnion_of_mem (cube q) (mem_neighborhood_self q r a)

lemma enlarged_eq_nearCube_one (hq : 0 < q) (hL : q ∣ L) {a : Sites d L}
    (ha : a ∈ corners d L q) :
    enlarged d L q a = nearCube d L q 1 a := by
  unfold enlarged nearCube
  congr 1
  ext b
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hb, hdist⟩
    exact (mem_neighborhood_iff hq hL ha hb).mpr (by simpa using hdist)
  · intro hb
    have hbc : b ∈ corners d L q := neighborhood_subset_corners hL ha hb
    exact ⟨hbc, by simpa using (mem_neighborhood_iff hq hL ha hbc).mp hb⟩

lemma enlarged_subset_fiveCube (hq : 0 < q) (hL : q ∣ L) {a : Sites d L}
    (ha : a ∈ corners d L q) :
    enlarged d L q a ⊆ fiveCube d L q a := by
  rw [enlarged_eq_nearCube_one hq hL ha]
  exact nearCube_mono (by decide : 1 ≤ 2) a

lemma biUnion_corners_cube (hq : 0 < q) :
    (corners d L q).biUnion (cube q) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  exact ⟨Whitney.cornerOf q x, Whitney.cornerOf_mem_corners x, Whitney.mem_cube_cornerOf hq x⟩

end CornerGeometry

section CubeDistance

variable {d : Dim} {L q : ℕ} [NeZero L]

/-- Predicate that corner `a` lies within `r` cube steps of a non-rich corner in `corners d L q`. -/
def withinDist (d : Dim) (L q : ℕ) [NeZero L] (u : Sites d L → Kind)
    (r : ℕ) (a : Sites d L) : Prop :=
  ∃ y ∈ corners d L q, ¬ (u y).rich ∧ torusMaxDist a y ≤ r * q

instance (u : Sites d L → Kind) (r : ℕ) (a : Sites d L) :
    Decidable (withinDist d L q u r a) := by
  unfold withinDist; infer_instance

lemma withinDist_mono {u : Sites d L → Kind} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {a : Sites d L} (h : withinDist d L q u r₁ a) :
    withinDist d L q u r₂ a := by
  obtain ⟨y, hy, hny, hdist⟩ := h
  exact ⟨y, hy, hny, hdist.trans (Nat.mul_le_mul_right q hr)⟩

lemma withinDist_zero_iff {u : Sites d L → Kind} {a : Sites d L}
    (ha : a ∈ corners d L q) :
    withinDist d L q u 0 a ↔ ¬ (u a).rich := by
  constructor
  · rintro ⟨y, _, hny, hdist⟩
    rw [zero_mul, Nat.le_zero, Whitney.torusMaxDist_eq_zero] at hdist
    rwa [hdist]
  · intro hna
    exact ⟨a, ha, hna, by simp [Whitney.torusMaxDist_self]⟩

lemma withinDist_step {u : Sites d L → Kind} {r k : ℕ} {a b : Sites d L}
    (hab : torusMaxDist a b ≤ k * q) (ha : withinDist d L q u r a) :
    withinDist d L q u (r + k) b := by
  obtain ⟨y, hy, hny, hay⟩ := ha
  refine ⟨y, hy, hny, ?_⟩
  calc
    torusMaxDist b y ≤ torusMaxDist b a + torusMaxDist a y :=
      Whitney.torusMaxDist_triangle b a y
    _ = torusMaxDist a b + torusMaxDist a y := by rw [Whitney.torusMaxDist_comm]
    _ ≤ k * q + r * q := Nat.add_le_add hab hay
    _ = (r + k) * q := by ring

lemma not_withinDist_step {u : Sites d L → Kind} {r k : ℕ} {a b : Sites d L}
    (hab : torusMaxDist a b ≤ k * q) (hb : ¬ withinDist d L q u (r + k) b) :
    ¬ withinDist d L q u r a :=
  fun ha => hb (withinDist_step hab ha)

lemma mem_collar_iff {u : Sites d L → Kind} {r : ℕ} {a : Sites d L} :
    a ∈ collar d L q r u ↔
      a ∈ corners d L q ∧ (u a).rich ∧ withinDist d L q u r a := by
  simp [collar, withinDist]

lemma mem_active_iff {u : Sites d L → Kind} {M : ℕ} {a : Sites d L} :
    a ∈ active d L q M u ↔
      a ∈ corners d L q ∧ u a ≠ .void ∧ withinDist d L q u M a := by
  simp [active, withinDist]

/-- Exact cube-step distance to the non-rich set (capped at `M + 100` when larger than `M`
or when no non-rich cube exists). -/
def cubeDist (d : Dim) (L q : ℕ) [NeZero L] (u : Sites d L → Kind)
    (M : ℕ) (a : Sites d L) : ℕ :=
  open Classical in
  if h : withinDist d L q u M a then
    Nat.find (⟨M, h⟩ : ∃ r, withinDist d L q u r a)
  else
    M + 100

lemma cubeDist_le_M {u : Sites d L → Kind} {M : ℕ} {a : Sites d L}
    (h : withinDist d L q u M a) :
    cubeDist d L q u M a ≤ M := by
  classical
  simp only [cubeDist, dite_eq_left h]
  exact Nat.find_min' (⟨M, h⟩ : ∃ r, withinDist d L q u r a) h

lemma withinDist_cubeDist {u : Sites d L → Kind} {M : ℕ} {a : Sites d L}
    (h : withinDist d L q u M a) :
    withinDist d L q u (cubeDist d L q u M a) a := by
  classical
  simp only [cubeDist, dite_eq_left h]
  exact Nat.find_spec (⟨M, h⟩ : ∃ r, withinDist d L q u r a)

lemma withinDist_iff_cubeDist_le {u : Sites d L → Kind} {M r : ℕ} (hr : r ≤ M)
    (a : Sites d L) :
    withinDist d L q u r a ↔ cubeDist d L q u M a ≤ r := by
  classical
  by_cases hM : withinDist d L q u M a
  · simp only [cubeDist, dite_eq_left hM]
    constructor
    · intro hra
      exact Nat.find_min' (⟨M, hM⟩ : ∃ s, withinDist d L q u s a) hra
    · intro hle
      exact withinDist_mono hle (Nat.find_spec (⟨M, hM⟩ : ∃ s, withinDist d L q u s a))
  · simp only [cubeDist, dite_eq_right hM]
    constructor
    · intro hra
      exact (hM (withinDist_mono hr hra)).elim
    · intro hle
      omega

lemma cubeDist_pos_iff_rich {u : Sites d L → Kind} {M : ℕ} {a : Sites d L}
    (ha : a ∈ corners d L q) :
    1 ≤ cubeDist d L q u M a ↔ (u a).rich := by
  have h0 := withinDist_iff_cubeDist_le (d := d) (L := L) (q := q) (u := u)
    (Nat.zero_le M) a
  rw [withinDist_zero_iff ha] at h0
  constructor
  · intro hpos
    by_contra hnr
    have := h0.mp hnr
    omega
  · intro hrich
    by_contra hle
    have hz : cubeDist d L q u M a ≤ 0 := by omega
    exact h0.mpr hz hrich

/-- Under `D.allowed J b M u f`, every corner with `1 ≤ dist ≤ M` has been read and is `.full`. -/
lemma full_of_withinDist (D : Grid d L q) {J b : ℝ} {M : ℕ}
    {u : Sites d L → Kind} {f : Wave d L} (hf : D.allowed J b M u f)
    {a : Sites d L} (ha : a ∈ corners d L q)
    (hM : withinDist d L q u M a) (hrich : (u a).rich) :
    u a = .full := by
  obtain ⟨y, hy, hny, hdist⟩ := hM
  have hnear : near (d := d) q M y a := by
    unfold near
    rwa [Whitney.torusMaxDist_comm]
  have hread : u a ≠ .unread := hf.2 y hy hny a ha hnear
  exact hrich.resolve_right hread

end CubeDistance

section OuterCollar

variable {d : Dim} {L q : ℕ} [NeZero L]

/-- Corners at cube-step distance strictly greater than `r` from the non-rich set. -/
def outerCorners (d : Dim) (L q : ℕ) [NeZero L] (u : Sites d L → Kind)
    (r : ℕ) : Finset (Sites d L) :=
  (corners d L q).filter fun a => ¬ withinDist d L q u r a

/-- The outer region `𝒪_r = ⋃_{dist(Q) > r} Q` of Section 6, Step 1. -/
def outerRegion (d : Dim) (L q : ℕ) [NeZero L] (u : Sites d L → Kind)
    (r : ℕ) : Region d L :=
  (outerCorners d L q u r).biUnion (cube q)

/-- Enlarged boundary cube set `∂𝒪 = neighborCover(surfaceCubes O)` of Sections 5 and 6. -/
def collarBoundary (d : Dim) (q : ℕ) (O : Region d L) : Finset (Sites d L) :=
  (surfaceCubes d q O).biUnion (neighborhood d q 1)

lemma surfaceCubes_subset_collarBoundary (O : Region d L) :
    surfaceCubes d q O ⊆ collarBoundary d q O :=
  fun z hz => Finset.mem_biUnion.mpr ⟨z, hz, mem_neighborhood_self q 1 z⟩

lemma collarBoundary_subset_corners (hL : q ∣ L) (O : Region d L) :
    collarBoundary d q O ⊆ corners d L q := by
  intro w hw
  obtain ⟨z, hz, hwz⟩ := Finset.mem_biUnion.mp hw
  exact neighborhood_subset_corners hL (Finset.mem_filter.mp hz).1 hwz

lemma mem_outerRegion_iff (hq : 0 < q) (hL : q ∣ L) (u : Sites d L → Kind)
    (r : ℕ) (x : Sites d L) :
    x ∈ outerRegion d L q u r ↔
      ¬ withinDist d L q u r (Whitney.cornerOf q x) := by
  unfold outerRegion outerCorners
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨a, ha, hxa⟩
    obtain ⟨hac, hna⟩ := Finset.mem_filter.mp ha
    have heq := Whitney.eq_cornerOf_of_mem_cube hL hac hxa
    rwa [← heq]
  · intro hn
    exact ⟨Whitney.cornerOf q x,
      Finset.mem_filter.mpr ⟨Whitney.cornerOf_mem_corners x, hn⟩,
      Whitney.mem_cube_cornerOf hq x⟩

/-- Exact site-count bound `|𝒪_r| + nonfull(u) ≤ L^d`, i.e. `v(𝒪_r) ≤ V - s₁^d #𝒩`. -/
theorem outerRegion_card_add_nonfull_le (_hq : 0 < q) (hL : q ∣ L)
    (u : Sites d L → Kind) (r : ℕ) :
    ((outerRegion d L q u r).card : ℝ) + Grid.nonfull d L q u ≤
      (torusSites d L : ℝ) := by
  have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hL
  set Nset := (corners d L q).filter fun a => ¬ (u a).rich
  set Oset := outerCorners d L q u r
  have hdisj_sets : Disjoint Oset Nset := by
    rw [Finset.disjoint_left]
    intro a haO haN
    obtain ⟨hac, hna⟩ := Finset.mem_filter.mp haO
    have h0 : withinDist d L q u 0 a :=
      (withinDist_zero_iff hac).mpr (Finset.mem_filter.mp haN).2
    exact hna (withinDist_mono (Nat.zero_le r) h0)
  have hsub : Oset ∪ Nset ⊆ corners d L q :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hpdisj : ((Oset ∪ Nset : Finset (Sites d L)) : Set (Sites d L)).PairwiseDisjoint (cube q) := by
    intro a ha b hb hne
    exact Whitney.disjoint_cube_of_ne_corners hL (hsub ha) (hsub hb) hne
  have hbiU_sub : (Oset ∪ Nset).biUnion (cube q) ⊆ Finset.univ := Finset.subset_univ _
  have hcard_le : ((Oset ∪ Nset).biUnion (cube q)).card ≤ torusSites d L := by
    have h1 := Finset.card_le_card hbiU_sub
    rwa [Finset.card_univ, card_site] at h1
  rw [Finset.card_biUnion hpdisj] at hcard_le
  have heach : ∀ a ∈ Oset ∪ Nset, (cube q a).card = q ^ d.toNat :=
    fun a _ => Whitney.cube_card hqL a
  rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul,
    Finset.card_union_of_disjoint hdisj_sets, add_mul] at hcard_le
  have hO_card : (outerRegion d L q u r).card = Oset.card * q ^ d.toNat := by
    unfold outerRegion
    have hpO : (Oset : Set (Sites d L)).PairwiseDisjoint (cube q) :=
      hpdisj.subset Finset.subset_union_left
    rw [Finset.card_biUnion hpO]
    simp [Whitney.cube_card hqL]
  have hcast : ((outerRegion d L q u r).card : ℝ) + (Nset.card : ℝ) * (q : ℝ) ^ d.toNat ≤
      (torusSites d L : ℝ) := by
    rw [hO_card]
    exact_mod_cast hcard_le
  unfold Grid.nonfull
  linarith [show (q : ℝ) ^ d.toNat * (Nset.card : ℝ) = (Nset.card : ℝ) * (q : ℝ) ^ d.toNat by ring]

lemma outerRegion_vol_le (hq : 0 < q) (hL : q ∣ L) {R : ℝ} (hR : 0 < R)
    (u : Sites d L → Kind) (r : ℕ) :
    vol d R (outerRegion d L q u r) ≤
      ((torusSites d L : ℝ) - Grid.nonfull d L q u) / R ^ d.toNat := by
  unfold vol
  refine div_le_div_of_nonneg_right ?_ (pow_pos hR d.toNat).le
  linarith [outerRegion_card_add_nonfull_le hq hL u r]

/-- Every site on `rim(𝒪_r) ∪ rim(𝒪_rᶜ)` belongs to a base cube `Q_x` with
`withinDist (r + 1) Q_x` and `¬ withinDist (r - 1) Q_x` (when `1 ≤ r`). -/
lemma rim_outerRegion_dist (hq : 0 < q) (hL : q ∣ L) (u : Sites d L → Kind)
    {r : ℕ} (hr : 1 ≤ r) {x : Sites d L}
    (hx : x ∈ rim d (outerRegion d L q u r) ∪ rim d (outerRegion d L q u r)ᶜ) :
    withinDist d L q u (r + 1) (Whitney.cornerOf q x) ∧
      ¬ withinDist d L q u (r - 1) (Whitney.cornerOf q x) := by
  set O := outerRegion d L q u r
  set Qx := Whitney.cornerOf q x
  have hQx : Qx ∈ corners d L q := Whitney.cornerOf_mem_corners x
  have hx_mem : x ∈ cube q Qx := Whitney.mem_cube_cornerOf hq x
  rcases Finset.mem_union.mp hx with h1 | h2
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨he_prod, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨he1, he2⟩ := Finset.mem_product.mp he_prod
    have hnot1 : ¬ withinDist d L q u r Qx := (mem_outerRegion_iff hq hL u r e.1).mp he1
    have h2_in : withinDist d L q u r (Whitney.cornerOf q e.2) := by
      have hn : e.2 ∉ O := Finset.mem_compl.mp he2
      by_contra hno
      exact hn ((mem_outerRegion_iff hq hL u r e.2).mpr hno)
    have hxy_le : torusMaxDist e.1 e.2 ≤ 1 * q := by
      rw [Whitney.torusMaxDist_of_adj hadj, one_mul]; exact hq
    have hQ_dist : torusMaxDist (Whitney.cornerOf q e.2) Qx ≤ 1 * q :=
      torusMaxDist_corners_le_of_mem_cube hq hL (Whitney.cornerOf_mem_corners e.2) hQx
        (Whitney.mem_cube_cornerOf hq e.2) hx_mem
        (by rwa [Whitney.torusMaxDist_comm])
    refine ⟨withinDist_step hQ_dist h2_in, ?_⟩
    intro hsmall
    exact hnot1 (withinDist_mono (by omega : r - 1 ≤ r) hsmall)
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
    obtain ⟨he_prod, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨he1, he2⟩ := Finset.mem_product.mp he_prod
    have h1_in : withinDist d L q u r Qx := by
      have hn : e.1 ∉ O := Finset.mem_compl.mp he1
      by_contra hno
      exact hn ((mem_outerRegion_iff hq hL u r e.1).mpr hno)
    have h2_out : ¬ withinDist d L q u r (Whitney.cornerOf q e.2) := by
      have hyO : e.2 ∈ O := by simpa using he2
      exact (mem_outerRegion_iff hq hL u r e.2).mp hyO
    have hxy_le : torusMaxDist e.1 e.2 ≤ 1 * q := by
      rw [Whitney.torusMaxDist_of_adj hadj, one_mul]; exact hq
    have hQ_dist : torusMaxDist Qx (Whitney.cornerOf q e.2) ≤ 1 * q :=
      torusMaxDist_corners_le_of_mem_cube hq hL hQx (Whitney.cornerOf_mem_corners e.2)
        hx_mem (Whitney.mem_cube_cornerOf hq e.2) hxy_le
    refine ⟨withinDist_mono (Nat.le_succ r) h1_in, ?_⟩
    have hsub : r - 1 + 1 = r := by omega
    intro hsmall
    have hstep := withinDist_step hQ_dist hsmall
    rw [hsub] at hstep
    exact h2_out hstep

/-- Every `z ∈ surfaceCubes d q 𝒪_r` satisfies `dist(z) ∈ [r - 2, r + 3]`
(`withinDist (r + 3) z` and `¬ withinDist (r - 3) z` when `3 ≤ r`). -/
theorem surfaceCubes_outerRegion_dist (hq : 0 < q) (hL : q ∣ L) (u : Sites d L → Kind)
    {r : ℕ} (hr : 3 ≤ r) {z : Sites d L}
    (hz : z ∈ surfaceCubes d q (outerRegion d L q u r)) :
    withinDist d L q u (r + 3) z ∧ ¬ withinDist d L q u (r - 3) z := by
  obtain ⟨hzc, w, hw⟩ := Finset.mem_filter.mp hz
  obtain ⟨hw_cube, hw_th⟩ := Finset.mem_inter.mp hw
  obtain ⟨_, x, hx_rim, hwx⟩ := Finset.mem_filter.mp hw_th
  have hwx_nat : torusMaxDist w x ≤ 2 * q := by exact_mod_cast hwx
  have hQz : torusMaxDist z (Whitney.cornerOf q x) ≤ 2 * q :=
    torusMaxDist_corners_le_of_mem_cube hq hL hzc (Whitney.cornerOf_mem_corners x)
      hw_cube (Whitney.mem_cube_cornerOf hq x) hwx_nat
  obtain ⟨hin, hout⟩ := rim_outerRegion_dist hq hL u (by omega : 1 ≤ r) hx_rim
  have hin' : withinDist d L q u ((r + 1) + 2) z :=
    withinDist_step (by rwa [Whitney.torusMaxDist_comm]) hin
  have hout' : ¬ withinDist d L q u (r - 3) z := by
    intro hsmall
    have hstep := withinDist_step hQz hsmall
    rw [show r - 3 + 2 = r - 1 by omega] at hstep
    exact hout hstep
  exact ⟨by simpa [Nat.add_assoc] using hin', hout'⟩

/-- Every `w ∈ collarBoundary d q 𝒪_r` (`∂𝒪_r`) satisfies `withinDist (r + 4) w` and
`¬ withinDist (r - 4) w` (when `4 ≤ r`), i.e. `|dist(w) - r| ≤ 4`. -/
theorem collarBoundary_outerRegion_dist (hq : 0 < q) (hL : q ∣ L) (u : Sites d L → Kind)
    {r : ℕ} (hr : 4 ≤ r) {w : Sites d L}
    (hw : w ∈ collarBoundary d q (outerRegion d L q u r)) :
    withinDist d L q u (r + 4) w ∧ ¬ withinDist d L q u (r - 4) w := by
  obtain ⟨z, hz, hwz⟩ := Finset.mem_biUnion.mp hw
  have hzc : z ∈ corners d L q := (Finset.mem_filter.mp hz).1
  have hwc : w ∈ corners d L q := neighborhood_subset_corners hL hzc hwz
  have hdist : torusMaxDist w z ≤ 1 * q :=
    (mem_neighborhood_iff hq hL hzc hwc).mp hwz
  obtain ⟨hin, hout⟩ := surfaceCubes_outerRegion_dist hq hL u (by omega : 3 ≤ r) hz
  have hin' : withinDist d L q u ((r + 3) + 1) w :=
    withinDist_step (by rwa [Whitney.torusMaxDist_comm]) hin
  have hout' : ¬ withinDist d L q u (r - 4) w := by
    intro hsmall
    have hstep := withinDist_step hdist hsmall
    rw [show r - 4 + 1 = r - 3 by omega] at hstep
    exact hout hstep
  exact ⟨by simpa [Nat.add_assoc] using hin', hout'⟩

/-- Integer distance bounds `r - 3 ≤ cubeDist M w ≤ r + 4` (hence `|cubeDist M w - r| ≤ 4`)
for every `w ∈ collarBoundary d q 𝒪_r` when `10 ≤ r` and `r + 4 ≤ M`. -/
theorem collarBoundary_cubeDist_bounds (hq : 0 < q) (hL : q ∣ L) (u : Sites d L → Kind)
    {M r : ℕ} (hr : 10 ≤ r) (hrM : r + 4 ≤ M) {w : Sites d L}
    (hw : w ∈ collarBoundary d q (outerRegion d L q u r)) :
    r - 3 ≤ cubeDist d L q u M w ∧ cubeDist d L q u M w ≤ r + 4 := by
  obtain ⟨hin, hout⟩ := collarBoundary_outerRegion_dist hq hL u (by omega : 4 ≤ r) hw
  have hhi : cubeDist d L q u M w ≤ r + 4 :=
    (withinDist_iff_cubeDist_le hrM w).mp hin
  have hlo : ¬ cubeDist d L q u M w ≤ r - 4 :=
    fun hle => hout ((withinDist_iff_cubeDist_le (by omega : r - 4 ≤ M) w).mpr hle)
  exact ⟨by omega, hhi⟩

/-- When `4 ≤ r`, every `w ∈ collarBoundary d q 𝒪_r` belongs to `collar d L q (r + 4) u`. -/
lemma collarBoundary_subset_collar (hq : 0 < q) (hL : q ∣ L) (u : Sites d L → Kind)
    {r : ℕ} (hr : 4 ≤ r) :
    collarBoundary d q (outerRegion d L q u r) ⊆ collar d L q (r + 4) u := by
  intro w hw
  have hwc : w ∈ corners d L q := collarBoundary_subset_corners hL _ hw
  obtain ⟨hin, hout⟩ := collarBoundary_outerRegion_dist hq hL u hr hw
  have hrich : (u w).rich := by
    by_contra hnr
    exact hout (withinDist_mono (Nat.zero_le (r - 4)) ((withinDist_zero_iff hwc).mpr hnr))
  exact mem_collar_iff.mpr ⟨hwc, hrich, hin⟩

/-- Under `D.allowed J b M u f` with `10 ≤ r` and `r + 10 ≤ M`, every cube within `2` steps
of `collarBoundary d q 𝒪_r` has `u = .full`. -/
lemma full_near_collarBoundary (D : Grid d L q) {J b : ℝ} {M r : ℕ}
    (hr : 10 ≤ r) (hrM : r + 10 ≤ M)
    {u : Sites d L → Kind} {f : Wave d L} (hf : D.allowed J b M u f)
    {w a : Sites d L} (hw : w ∈ collarBoundary d q (outerRegion d L q u r))
    (ha : a ∈ neighborhood d q 2 w) :
    u a = .full := by
  have hwc : w ∈ corners d L q := collarBoundary_subset_corners D.divides _ hw
  have hac : a ∈ corners d L q := neighborhood_subset_corners D.divides hwc ha
  have hdist : torusMaxDist a w ≤ 2 * q :=
    (mem_neighborhood_iff D.positive D.divides hwc hac).mp ha
  obtain ⟨hin, hout⟩ := collarBoundary_outerRegion_dist D.positive D.divides u (by omega) hw
  have ha_in : withinDist d L q u ((r + 4) + 2) a :=
    withinDist_step (by rwa [Whitney.torusMaxDist_comm]) hin
  have ha_M : withinDist d L q u M a :=
    withinDist_mono (by omega : (r + 4) + 2 ≤ M) ha_in
  have ha_rich : (u a).rich := by
    by_contra hnr
    have h0 : withinDist d L q u 0 a := (withinDist_zero_iff hac).mpr hnr
    have hw2 : withinDist d L q u 2 w := by
      simpa using withinDist_step hdist h0
    exact hout (withinDist_mono (by omega : 2 ≤ r - 4) hw2)
  exact full_of_withinDist D hf hac ha_M ha_rich

end OuterCollar

section PaymentCounts

variable {d : Dim} {L q M : ℕ} [NeZero L] {J b : ℝ}

/-- Homogeneous weighted cube count `#𝒮 = ∑_{a ∈ S} (‖f‖² + ⟨u_a⟩_f)` of Section 4.4 / Section 6. -/
def cubeWeight (D : Grid d L q) (J : ℝ) (f : Wave d L) (S : Finset (Sites d L)) : ℝ :=
  ∑ a ∈ S, (nsq f + ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ))

lemma cubeWeight_nonneg (D : Grid d L q) (hJ : 0 < J) (f : Wave d L)
    (S : Finset (Sites d L)) :
    0 ≤ cubeWeight D J f S := by
  refine Finset.sum_nonneg fun a _ => add_nonneg (nsq_nonneg f) ?_
  exact Finset.sum_nonneg fun ξ _ => mul_nonneg (sq_nonneg _) (D.occ_nonneg hJ a (holes ξ))

lemma card_mul_nsq_le_cubeWeight (D : Grid d L q) (hJ : 0 < J) (f : Wave d L)
    (S : Finset (Sites d L)) :
    (S.card : ℝ) * nsq f ≤ cubeWeight D J f S := by
  calc
    (S.card : ℝ) * nsq f = ∑ _a ∈ S, nsq f := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ cubeWeight D J f S := Finset.sum_le_sum fun a _ =>
        le_add_of_nonneg_right (Finset.sum_nonneg fun ξ _ =>
          mul_nonneg (sq_nonneg _) (D.occ_nonneg hJ a (holes ξ)))

lemma cubeWeight_mono (D : Grid d L q) (hJ : 0 < J) (f : Wave d L)
    {S T : Finset (Sites d L)} (hST : S ⊆ T) :
    cubeWeight D J f S ≤ cubeWeight D J f T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun a _ _ =>
    add_nonneg (nsq_nonneg f) (Finset.sum_nonneg fun ξ _ =>
      mul_nonneg (sq_nonneg _) (D.occ_nonneg hJ a (holes ξ)))

/-- Homogeneous form of Lemma 3.3(c) (`Crowding.lemma_3_3_c`), valid for arbitrary `nsq f`
without dividing by `‖f‖²`. -/
theorem collar_card_mul_nsq_le (D : Grid d L q) (hJ : 0 < J)
    (u : Sites d L → Kind) (f : Wave d L) (r : ℕ) :
    ((collar d L q r u).card : ℝ) * nsq f ≤
      ((2 : ℝ) * r + 1) ^ d.toNat * D.payment J u f := by
  unfold nsq Grid.payment
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun ξ _ => ?_
  have hc := lemma_3_3_c D hJ u (holes ξ) r
  have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖f ξ‖)
  linarith [show ((2 : ℝ) * r + 1) ^ d.toNat * D.pay J u (holes ξ) * ‖f ξ‖ ^ 2 =
    ((2 : ℝ) * r + 1) ^ d.toNat * (‖f ξ‖ ^ 2 * D.pay J u (holes ξ)) by ring]

/-- Homogeneous boundary count `#∂𝒪_r · ‖f‖² ≤ (2r + 9)^d · Pay` for `4 ≤ r`. -/
theorem collarBoundary_card_mul_nsq_le (D : Grid d L q) (hJ : 0 < J)
    (u : Sites d L → Kind) (f : Wave d L) {r : ℕ} (hr : 4 ≤ r) :
    ((collarBoundary d q (outerRegion d L q u r)).card : ℝ) * nsq f ≤
      ((2 : ℝ) * r + 9) ^ d.toNat * D.payment J u f := by
  have hsub := collarBoundary_subset_collar D.positive D.divides u hr
  have hcard : ((collarBoundary d q (outerRegion d L q u r)).card : ℝ) ≤
      ((collar d L q (r + 4) u).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  calc
    ((collarBoundary d q (outerRegion d L q u r)).card : ℝ) * nsq f
      ≤ ((collar d L q (r + 4) u).card : ℝ) * nsq f :=
        mul_le_mul_of_nonneg_right hcard (nsq_nonneg f)
    _ ≤ ((2 : ℝ) * ((r + 4 : ℕ) : ℝ) + 1) ^ d.toNat * D.payment J u f :=
        collar_card_mul_nsq_le D hJ u f (r + 4)
    _ = ((2 : ℝ) * r + 9) ^ d.toNat * D.payment J u f := by
        push_cast; ring

/-- Homogeneous form of Equation (6.1) second inequality (`Weighted.weighted_collar`),
valid for any state `f` (arbitrary `nsq f`) satisfying `D.allowed J b M u f`. -/
theorem active_cubeWeight_le (D : Grid d L q) (hJ : 0 < J) (hb : b ≤ 1)
    {u : Sites d L → Kind} {f : Wave d L} (hf : D.allowed J b M u f) :
    cubeWeight D J f (active d L q M u) ≤
      (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * width d J q ^ d.toNat) *
        D.payment J u f := by
  let C := 4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * width d J q ^ d.toNat
  have hrew : cubeWeight D J f (active d L q M u) =
      ∑ ξ, ‖f ξ‖ ^ 2 * ∑ a ∈ active d L q M u, (1 + D.occ J a (holes ξ)) := by
    unfold cubeWeight nsq
    symm
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mul_add, mul_one, Finset.sum_add_distrib]
  rw [hrew, Grid.payment, Finset.mul_sum]
  refine Finset.sum_le_sum fun ξ _ => ?_
  by_cases h0 : f ξ = 0
  · simp [h0]
  · have hw := D.weighted_configuration hJ hb hf h0
    have hm := mul_le_mul_of_nonneg_left hw (sq_nonneg ‖f ξ‖)
    linarith [show ‖f ξ‖ ^ 2 * (C * D.pay J u (holes ξ)) =
      C * (‖f ξ‖ ^ 2 * D.pay J u (holes ξ)) by ring]

end PaymentCounts

end Absorb
end WeakExchange
