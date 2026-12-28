-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.WhitneyGrid
import Mathlib

/-!
# Averages over Whitney cubes on the periodic lattice (Section 9.1, Lemma 9.1)

For a region `E ⊆ Sites d L` with complement `I = Eᶜ` on the periodic torus `(ℤ / Lℤ)^d`
(`d ∈ {2, 3}`), we construct:
* the local Whitney length scale `b(x) = max(1, min(ς r(x), 2^kc))` (`whitneyScale`) with
  `r(x) = dist(x, Eᶜ)` (`torusDist`),
* the partition `𝒲_u` (`whitneyCubes`) of `E` into maximal admissible `u`-shifted dyadic
  cubes for integer shifts `u ∈ ℤ^d`,
* the orthogonal projection `Π_u` (`whitneyProj`) onto functions supported on `E` and
  constant on each cube of `𝒲_u`,
* the Whitney averaging operator `𝒮 = 𝔼_u Π_u` (`whitneyS`) over `u ∈ [0, 2^kc)^d` and its
  symmetric kernel (`whitneyKernel`).

We prove all parts of Lemma 9.1 (`lemma_9_1_a` components, `lemma_9_1_b`, `lemma_9_1_c`,
`lemma_9_1_d`), together with the kernel upper bound, axis-shift separation bound, and
Cauchy--Schwarz difference inequalities required in Sections 9.2, 10, and 15.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Whitney

open HubbardCoexistence HubbardFerro HubbardSurface
open scoped BigOperators InnerProductSpace ComplexConjugate

/-! ### The Whitney scale `b(x)` -/

section Scale
variable {d : Dim} {L : ℕ}

/-- The Whitney scale `b(x) = max(1, min(ς r(x), 2^kc))` at site `x`, where
`r(x) = torusDist I x = dist(x, I)` in the periodic maximum norm. -/
def whitneyScale (ς : ℝ) (kc : ℕ) (I : Finset (Sites d L)) (x : Sites d L) : ℝ :=
  max 1 (min (ς * (torusDist I x : ℝ)) ((2 ^ kc : ℕ) : ℝ))

lemma one_le_whitneyScale (ς : ℝ) (kc : ℕ) (I : Finset (Sites d L)) (x : Sites d L) :
    (1 : ℝ) ≤ whitneyScale ς kc I x :=
  le_max_left _ _

lemma whitneyScale_pos (ς : ℝ) (kc : ℕ) (I : Finset (Sites d L)) (x : Sites d L) :
    (0 : ℝ) < whitneyScale ς kc I x :=
  zero_lt_one.trans_le (one_le_whitneyScale ς kc I x)

lemma whitneyScale_le_maxScale (ς : ℝ) (kc : ℕ) (I : Finset (Sites d L)) (x : Sites d L) :
    whitneyScale ς kc I x ≤ ((2 ^ kc : ℕ) : ℝ) := by
  unfold whitneyScale
  have h1 : (1 : ℝ) ≤ ((2 ^ kc : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  exact max_le h1 (min_le_right _ _)

lemma whitneyScale_eq_one_of_le {ς : ℝ} {kc : ℕ} {I : Finset (Sites d L)} {x : Sites d L}
    (h : ς * (torusDist I x : ℝ) ≤ 1) :
    whitneyScale ς kc I x = 1 :=
  max_eq_left ((min_le_left _ _).trans h)

lemma abs_whitneyScale_sub_le [NeZero L] {ς : ℝ} (hς : 0 ≤ ς) (kc : ℕ)
    (I : Finset (Sites d L)) (x y : Sites d L) :
    |whitneyScale ς kc I x - whitneyScale ς kc I y| ≤ ς * (torusMaxDist x y : ℝ) := by
  have hmax : ∀ a b : ℝ, |max (1 : ℝ) a - max (1 : ℝ) b| ≤ |a - b| := by
    intro a b
    rw [abs_le]
    constructor <;>
      rcases le_total (1 : ℝ) a with ha | ha <;> rcases le_total (1 : ℝ) b with hb | hb
    all_goals
      try rw [max_eq_right ha]
      try rw [max_eq_left ha]
      try rw [max_eq_right hb]
      try rw [max_eq_left hb]
      linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have hmin : ∀ a b c : ℝ, |min a c - min b c| ≤ |a - b| := by
    intro a b c
    rw [abs_le]
    constructor <;>
      rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb
    all_goals
      try rw [min_eq_left ha]
      try rw [min_eq_right ha]
      try rw [min_eq_left hb]
      try rw [min_eq_right hb]
      linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  calc
    |whitneyScale ς kc I x - whitneyScale ς kc I y|
      ≤ |min (ς * (torusDist I x : ℝ)) ((2 ^ kc : ℕ) : ℝ) -
          min (ς * (torusDist I y : ℝ)) ((2 ^ kc : ℕ) : ℝ)| := hmax _ _
    _ ≤ |ς * (torusDist I x : ℝ) - ς * (torusDist I y : ℝ)| := hmin _ _ _
    _ = ς * |(torusDist I x : ℝ) - (torusDist I y : ℝ)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hς]
    _ ≤ ς * (torusMaxDist x y : ℝ) :=
        mul_le_mul_of_nonneg_left (abs_torusDist_sub_le I x y) hς

lemma whitneyScale_le_two_mul_of_adj [NeZero L] {ς : ℝ} (hς₀ : 0 ≤ ς) (hς₁ : ς ≤ 1)
    (kc : ℕ) (I : Finset (Sites d L)) {x y : Sites d L}
    (hadj : (torusGraph d.toNat L).Adj x y) :
    whitneyScale ς kc I x ≤ 2 * whitneyScale ς kc I y := by
  have hlip := abs_whitneyScale_sub_le hς₀ kc I x y
  rw [torusMaxDist_of_adj hadj, Nat.cast_one, mul_one] at hlip
  have h1 := one_le_whitneyScale ς kc I y
  linarith [(abs_le.mp hlip).2]

lemma whitneyScale_comparable_of_le [NeZero L] {ς : ℝ} (hς₀ : 0 ≤ ς) (hς₂ : ς ≤ 1 / 2)
    (kc : ℕ) (I : Finset (Sites d L)) {x y : Sites d L}
    (hxy : (torusMaxDist x y : ℝ) ≤ whitneyScale ς kc I x) :
    (1 / 2 : ℝ) * whitneyScale ς kc I x ≤ whitneyScale ς kc I y ∧
      whitneyScale ς kc I y ≤ (3 / 2 : ℝ) * whitneyScale ς kc I x := by
  have hlip := (abs_whitneyScale_sub_le hς₀ kc I x y).trans
    ((mul_le_mul_of_nonneg_left hxy hς₀).trans
      (mul_le_mul_of_nonneg_right hς₂ (whitneyScale_pos ς kc I x).le))
  rw [abs_le] at hlip
  constructor <;> linarith

end Scale

/-! ### Cube side recovery and maximal Whitney partition `𝒲_u` -/

section Partition
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Dyadic level `k` recovered from the cardinality `(2^k)^d` of a torus cube. -/
def cubeLevel (d : Dim) {L : ℕ} (W : Finset (Sites d L)) : ℕ :=
  Nat.log 2 W.card / d.toNat

/-- Side length `2^k` of a dyadic cube on `Sites d L`. -/
def cubeSide (d : Dim) {L : ℕ} (W : Finset (Sites d L)) : ℕ :=
  2 ^ cubeLevel d W

lemma cubeLevel_of_dyadicGrid {k : ℕ} (hL : 2 ^ k ∣ L) {u : Fin d.toNat → ℤ}
    {W : Finset (Sites d L)} (hW : W ∈ dyadicGrid d L k u) :
    cubeLevel d W = k := by
  rw [cubeLevel, dyadicCube_card hL hW, ← pow_mul, Nat.log_pow (by norm_num : 1 < 2),
    Nat.mul_div_cancel _ (dim_toNat_pos d)]

lemma cubeSide_of_dyadicGrid {k : ℕ} (hL : 2 ^ k ∣ L) {u : Fin d.toNat → ℤ}
    {W : Finset (Sites d L)} (hW : W ∈ dyadicGrid d L k u) :
    cubeSide d W = 2 ^ k := by
  rw [cubeSide, cubeLevel_of_dyadicGrid hL hW]

lemma card_eq_cubeSide_pow {k : ℕ} (hL : 2 ^ k ∣ L) {u : Fin d.toNat → ℤ}
    {W : Finset (Sites d L)} (hW : W ∈ dyadicGrid d L k u) :
    W.card = (cubeSide d W) ^ d.toNat := by
  rw [cubeSide_of_dyadicGrid hL hW, dyadicCube_card hL hW]

/-- A `u`-shifted dyadic cube `W` at scale `k` is admissible in `E` if `W ⊆ E` and
either `2^k = 1` (`k = 0`) or `2^k ≤ ς dist(W, Eᶜ)`. -/
def whitneyAdmissible (ς : ℝ) (E : Finset (Sites d L))
    (k : ℕ) (W : Finset (Sites d L)) : Prop :=
  W ⊆ E ∧ (k = 0 ∨ ∀ w ∈ W, ∀ z ∈ Eᶜ, ((2 ^ k : ℕ) : ℝ) ≤ ς * (torusMaxDist w z : ℝ))

instance (ς : ℝ) (E : Finset (Sites d L)) (k : ℕ)
    (W : Finset (Sites d L)) : Decidable (whitneyAdmissible ς E k W) := by
  unfold whitneyAdmissible; infer_instance

lemma whitneyAdmissible_iff_setDist {ς : ℝ} (hς : 0 ≤ ς) {E : Finset (Sites d L)}
    (hI : Eᶜ.Nonempty) {k : ℕ} {W : Finset (Sites d L)} (hW : W.Nonempty) :
    whitneyAdmissible ς E k W ↔
      W ⊆ E ∧ (k = 0 ∨ ((2 ^ k : ℕ) : ℝ) ≤ ς * (setDist W Eᶜ : ℝ)) := by
  unfold whitneyAdmissible
  refine and_congr_right fun _ => or_congr_right ⟨fun h => ?_, fun h w hw z hz => ?_⟩
  · obtain ⟨w₀, hw₀, hset⟩ := Finset.exists_mem_eq_inf' hW (torusDist Eᶜ)
    obtain ⟨z₀, hz₀, htor⟩ := exists_mem_torusDist hI w₀
    have heq : setDist W Eᶜ = torusMaxDist w₀ z₀ := by
      rw [setDist_eq_inf' hW, hset, htor]
    rw [heq]
    exact h w₀ hw₀ z₀ hz₀
  · refine h.trans (mul_le_mul_of_nonneg_left ?_ hς)
    exact_mod_cast setDist_le_of_mem hw hz

/-- All admissible `u`-shifted dyadic cubes in `E` across scales `0 ≤ k ≤ kc`. -/
def admissibleCubes (d : Dim) (L : ℕ) [NeZero L] (ς : ℝ) (kc : ℕ)
    (E : Finset (Sites d L)) (u : Fin d.toNat → ℤ) : Finset (Finset (Sites d L)) :=
  (Finset.range (kc + 1)).biUnion fun k =>
    (dyadicGrid d L k u).filter (whitneyAdmissible ς E k)

/-- The Whitney decomposition `𝒲_u`: maximal cubes among `admissibleCubes d L ς kc E u`. -/
def whitneyCubes (d : Dim) (L : ℕ) [NeZero L] (ς : ℝ) (kc : ℕ)
    (E : Finset (Sites d L)) (u : Fin d.toNat → ℤ) : Finset (Finset (Sites d L)) :=
  let A := admissibleCubes d L ς kc E u
  A.filter fun W => ∀ W' ∈ A, W ⊆ W' → W = W'

lemma mem_admissibleCubes_iff {ς : ℝ} {kc : ℕ} {E : Finset (Sites d L)}
    {u : Fin d.toNat → ℤ} {W : Finset (Sites d L)} :
    W ∈ admissibleCubes d L ς kc E u ↔
      ∃ k ≤ kc, W ∈ dyadicGrid d L k u ∧ whitneyAdmissible ς E k W := by
  simp only [admissibleCubes, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
    Nat.lt_succ_iff]

lemma whitneyCubes_mem_admissible {ς : ℝ} {kc : ℕ} {E : Finset (Sites d L)}
    {u : Fin d.toNat → ℤ} {W : Finset (Sites d L)}
    (hW : W ∈ whitneyCubes d L ς kc E u) :
    W ∈ admissibleCubes d L ς kc E u :=
  (Finset.mem_filter.mp hW).1

lemma whitneyCubes_maximal {ς : ℝ} {kc : ℕ} {E : Finset (Sites d L)}
    {u : Fin d.toNat → ℤ} {W W' : Finset (Sites d L)}
    (hW : W ∈ whitneyCubes d L ς kc E u) (hW' : W' ∈ admissibleCubes d L ς kc E u)
    (hsub : W ⊆ W') : W = W' :=
  (Finset.mem_filter.mp hW).2 W' hW' hsub

lemma whitneyCubes_mem_dyadicGrid {ς : ℝ} {kc : ℕ} {E : Finset (Sites d L)}
    {u : Fin d.toNat → ℤ} {W : Finset (Sites d L)}
    (hW : W ∈ whitneyCubes d L ς kc E u) :
    ∃ k ≤ kc, W ∈ dyadicGrid d L k u ∧ whitneyAdmissible ς E k W :=
  mem_admissibleCubes_iff.mp (whitneyCubes_mem_admissible hW)

lemma whitneyCubes_subset {ς : ℝ} {kc : ℕ} {E : Finset (Sites d L)}
    {u : Fin d.toNat → ℤ} {W : Finset (Sites d L)}
    (hW : W ∈ whitneyCubes d L ς kc E u) : W ⊆ E := by
  obtain ⟨_, _, _, hadm⟩ := whitneyCubes_mem_dyadicGrid hW
  exact hadm.1

lemma whitneyCubes_nonempty {ς : ℝ} {kc : ℕ} {E : Finset (Sites d L)}
    {u : Fin d.toNat → ℤ} {W : Finset (Sites d L)}
    (hW : W ∈ whitneyCubes d L ς kc E u) : W.Nonempty := by
  obtain ⟨_, _, hgrid, _⟩ := whitneyCubes_mem_dyadicGrid hW
  exact dyadicCube_nonempty hgrid

lemma whitneyCubes_card_pos {ς : ℝ} {kc : ℕ} {E : Finset (Sites d L)}
    {u : Fin d.toNat → ℤ} {W : Finset (Sites d L)}
    (hW : W ∈ whitneyCubes d L ς kc E u) : 0 < W.card :=
  (whitneyCubes_nonempty hW).card_pos

lemma singleton_mem_admissibleCubes {ς : ℝ} {kc : ℕ} {E : Finset (Sites d L)}
    {u : Fin d.toNat → ℤ} {x : Sites d L} (hx : x ∈ E) :
    ({x} : Finset (Sites d L)) ∈ admissibleCubes d L ς kc E u := by
  rw [mem_admissibleCubes_iff]
  refine ⟨0, Nat.zero_le kc, ?_, Finset.singleton_subset_iff.mpr hx, Or.inl rfl⟩
  rw [← gridCubeOf_zero (d := d) (L := L) u x]
  exact gridCubeOf_mem_dyadicGrid 0 u x

lemma exists_whitneyCube_of_mem {ς : ℝ} {kc : ℕ} {E : Finset (Sites d L)}
    {u : Fin d.toNat → ℤ} {x : Sites d L} (hx : x ∈ E) :
    ∃ W ∈ whitneyCubes d L ς kc E u, x ∈ W := by
  let S := (admissibleCubes d L ς kc E u).filter (x ∈ ·)
  have hS : S.Nonempty :=
    ⟨{x}, Finset.mem_filter.mpr ⟨singleton_mem_admissibleCubes hx, Finset.mem_singleton_self x⟩⟩
  obtain ⟨W, hWS, hmax⟩ := S.exists_max_image Finset.card hS
  rcases Finset.mem_filter.mp hWS with ⟨hWA, hxW⟩
  refine ⟨W, Finset.mem_filter.mpr ⟨hWA, fun W' hW'A hsub => ?_⟩, hxW⟩
  have hW'S : W' ∈ S := Finset.mem_filter.mpr ⟨hW'A, hsub hxW⟩
  exact Finset.eq_of_subset_of_card_le hsub (hmax W' hW'S)

lemma whitneyCubes_pairwiseDisjoint {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (E : Finset (Sites d L)) (u : Fin d.toNat → ℤ) :
    (whitneyCubes d L ς kc E u : Set (Finset (Sites d L))).PairwiseDisjoint id := by
  intro W₁ hW₁ W₂ hW₂ hne
  by_contra hnd
  obtain ⟨k₁, hk₁, hg₁, _⟩ := whitneyCubes_mem_dyadicGrid (Finset.mem_coe.mp hW₁)
  obtain ⟨k₂, hk₂, hg₂, _⟩ := whitneyCubes_mem_dyadicGrid (Finset.mem_coe.mp hW₂)
  have hL₁ : 2 ^ k₁ ∣ L := (Nat.pow_dvd_pow 2 hk₁).trans hL
  have hL₂ : 2 ^ k₂ ∣ L := (Nat.pow_dvd_pow 2 hk₂).trans hL
  rcases dyadicGrid_laminar hL₁ hL₂ hg₁ hg₂ hnd with hsub | hsub
  · exact hne (whitneyCubes_maximal (Finset.mem_coe.mp hW₁)
      (whitneyCubes_mem_admissible (Finset.mem_coe.mp hW₂)) hsub)
  · exact hne (whitneyCubes_maximal (Finset.mem_coe.mp hW₂)
      (whitneyCubes_mem_admissible (Finset.mem_coe.mp hW₁)) hsub).symm

lemma whitneyCubes_biUnion (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L)) (u : Fin d.toNat → ℤ) :
    (whitneyCubes d L ς kc E u).biUnion id = E := by
  ext x
  rw [Finset.mem_biUnion]
  refine ⟨fun ⟨W, hW, hxW⟩ => whitneyCubes_subset hW hxW,
    fun hx => exists_whitneyCube_of_mem hx⟩

lemma existsUnique_whitneyCube {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} {u : Fin d.toNat → ℤ} {x : Sites d L} (hx : x ∈ E) :
    ∃! W, W ∈ whitneyCubes d L ς kc E u ∧ x ∈ W := by
  obtain ⟨W, hW, hxW⟩ := exists_whitneyCube_of_mem (ς := ς) (kc := kc) (u := u) hx
  refine ⟨W, ⟨hW, hxW⟩, fun W' ⟨hW', hxW'⟩ => ?_⟩
  by_contra hne
  have hdisj := whitneyCubes_pairwiseDisjoint hL E u hW' hW hne
  exact Finset.disjoint_left.mp hdisj hxW' hxW

/-- Concrete selector for the unique cube of `𝒲_u` containing `x` (`∅` if `x ∉ E`). -/
def whitneyCubeOf (d : Dim) (L : ℕ) [NeZero L] (ς : ℝ) (kc : ℕ)
    (E : Finset (Sites d L)) (u : Fin d.toNat → ℤ) (x : Sites d L) :
    Finset (Sites d L) :=
  ((whitneyCubes d L ς kc E u).filter (x ∈ ·)).biUnion id

lemma whitneyCubeOf_eq_of_mem {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} {u : Fin d.toNat → ℤ} {W : Finset (Sites d L)}
    (hW : W ∈ whitneyCubes d L ς kc E u) {x : Sites d L} (hx : x ∈ W) :
    whitneyCubeOf d L ς kc E u x = W := by
  have hfilt : (whitneyCubes d L ς kc E u).filter (x ∈ ·) = {W} := by
    ext W'
    rw [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hW', hxW'⟩ => ?_, fun h => h ▸ ⟨hW, hx⟩⟩
    by_contra hne
    exact Finset.disjoint_left.mp (whitneyCubes_pairwiseDisjoint hL E u hW' hW hne) hxW' hx
  simp [whitneyCubeOf, hfilt]

lemma whitneyCubeOf_mem {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} {u : Fin d.toNat → ℤ} {x : Sites d L} (hx : x ∈ E) :
    whitneyCubeOf d L ς kc E u x ∈ whitneyCubes d L ς kc E u := by
  obtain ⟨W, hW, hxW⟩ := exists_whitneyCube_of_mem (ς := ς) (kc := kc) (u := u) hx
  rwa [whitneyCubeOf_eq_of_mem hL hW hxW]

lemma self_mem_whitneyCubeOf {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} {u : Fin d.toNat → ℤ} {x : Sites d L} (hx : x ∈ E) :
    x ∈ whitneyCubeOf d L ς kc E u x := by
  obtain ⟨W, hW, hxW⟩ := exists_whitneyCube_of_mem (ς := ς) (kc := kc) (u := u) hx
  rwa [whitneyCubeOf_eq_of_mem hL hW hxW]

lemma whitneyCubeOf_eq_empty_of_notMem {ς : ℝ} {kc : ℕ}
    {E : Finset (Sites d L)} {u : Fin d.toNat → ℤ} {x : Sites d L} (hx : x ∉ E) :
    whitneyCubeOf d L ς kc E u x = ∅ := by
  have hfilt : (whitneyCubes d L ς kc E u).filter (x ∈ ·) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro W hW hxW
    exact hx (whitneyCubes_subset hW hxW)
  simp [whitneyCubeOf, hfilt]

lemma whitneyCubes_periodic {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (E : Finset (Sites d L)) {u v : Fin d.toNat → ℤ}
    (huv : ∀ i, ((2 ^ kc : ℕ) : ℤ) ∣ (u i - v i)) :
    whitneyCubes d L ς kc E u = whitneyCubes d L ς kc E v := by
  have hadm : admissibleCubes d L ς kc E u = admissibleCubes d L ς kc E v := by
    unfold admissibleCubes
    refine Finset.biUnion_congr rfl fun k hk => ?_
    have hkle : k ≤ kc := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hLk : 2 ^ k ∣ L := (Nat.pow_dvd_pow 2 hkle).trans hL
    have huv_k : ∀ i, ((2 ^ k : ℕ) : ℤ) ∣ (u i - v i) := fun i =>
      (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 hkle)).trans (huv i)
    rw [dyadicGrid_periodic hLk huv_k]
  simp only [whitneyCubes, hadm]

/-! ### Lemma 9.1(b): Cube-size bounds and small-distance singletons -/

lemma whitney_level_le_scale {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} (hI : Eᶜ.Nonempty)
    {u : Fin d.toNat → ℤ} {W : Finset (Sites d L)}
    (hW : W ∈ whitneyCubes d L ς kc E u) {k : ℕ} (hkle : k ≤ kc)
    (hk : W ∈ dyadicGrid d L k u) {x : Sites d L} (hx : x ∈ W) :
    ((2 ^ k : ℕ) : ℝ) ≤ whitneyScale ς kc Eᶜ x := by
  obtain ⟨k', hk'le, hk'grid, hadm⟩ := whitneyCubes_mem_dyadicGrid hW
  have hLk : 2 ^ k ∣ L := (Nat.pow_dvd_pow 2 hkle).trans hL
  have hLk' : 2 ^ k' ∣ L := (Nat.pow_dvd_pow 2 hk'le).trans hL
  have hkk' : k = k' := level_eq_of_dyadicGrid hLk hLk' hk hk'grid
  subst hkk'
  by_cases hk0 : k = 0
  · subst hk0
    simpa using one_le_whitneyScale ς kc Eᶜ x
  · have hineq := hadm.2.resolve_left hk0
    obtain ⟨z, hz, hdist⟩ := exists_mem_torusDist hI x
    have h1 : ((2 ^ k : ℕ) : ℝ) ≤ ς * (torusDist Eᶜ x : ℝ) := by
      rw [hdist]
      exact hineq x hx z hz
    have h2 : ((2 ^ k : ℕ) : ℝ) ≤ ((2 ^ kc : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hkle
    exact (le_min h1 h2).trans (le_max_right _ _)

lemma whitney_level_bounds {ς : ℝ} (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) {kc : ℕ}
    (hL : 2 ^ kc ∣ L) {E : Finset (Sites d L)} (hI : Eᶜ.Nonempty)
    {u : Fin d.toNat → ℤ} {W : Finset (Sites d L)}
    (hW : W ∈ whitneyCubes d L ς kc E u) {k : ℕ} (hkle : k ≤ kc)
    (hk : W ∈ dyadicGrid d L k u) {x : Sites d L} (hx : x ∈ W) :
    (1 / 4 : ℝ) * whitneyScale ς kc Eᶜ x ≤ ((2 ^ k : ℕ) : ℝ) ∧
      ((2 ^ k : ℕ) : ℝ) ≤ whitneyScale ς kc Eᶜ x := by
  refine ⟨?_, whitney_level_le_scale hL hI hW hkle hk hx⟩
  by_cases hkc : k = kc
  · subst hkc
    have hb := whitneyScale_le_maxScale ς k Eᶜ x
    have hpos := whitneyScale_pos ς k Eᶜ x
    linarith
  · have hklt : k < kc := Nat.lt_of_le_of_ne hkle hkc
    have hk1 : k + 1 ≤ kc := hklt
    have hLk : 2 ^ k ∣ L := (Nat.pow_dvd_pow 2 hkle).trans hL
    have hLk1 : 2 ^ (k + 1) ∣ L := (Nat.pow_dvd_pow 2 hk1).trans hL
    have hLk1_le : 2 ^ (k + 1) ≤ L := Nat.le_of_dvd (NeZero.pos L) hLk1
    let W' := gridCubeOf d L (k + 1) u x
    have hW_eq : W = gridCubeOf d L k u x := eq_gridCubeOf_of_mem hLk hk hx
    have hsub : W ⊆ W' := hW_eq ▸ gridCubeOf_subset_of_le (Nat.le_succ k) hLk1 u x
    have hne : W ≠ W' := by
      intro heq
      have hl := level_eq_of_dyadicGrid hLk hLk1 hk (heq ▸ gridCubeOf_mem_dyadicGrid (k + 1) u x)
      omega
    have hnotA : W' ∉ admissibleCubes d L ς kc E u :=
      fun hA => hne (whitneyCubes_maximal hW hA hsub)
    have hnotAdm : ¬ whitneyAdmissible ς E (k + 1) W' := fun hadm' =>
      hnotA (mem_admissibleCubes_iff.mpr ⟨k + 1, hk1, gridCubeOf_mem_dyadicGrid _ _ _, hadm'⟩)
    have hpow1 : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
      rw [pow_succ']
      push_cast
      ring
    have hr_bound : ς * (torusDist Eᶜ x : ℝ) ≤ 4 * ((2 ^ k : ℕ) : ℝ) := by
      by_cases hW'E : W' ⊆ E
      · have hbad : ¬ ∀ w ∈ W', ∀ z ∈ Eᶜ, ((2 ^ (k + 1) : ℕ) : ℝ) ≤ ς * (torusMaxDist w z : ℝ) :=
          fun hall => hnotAdm ⟨hW'E, Or.inr hall⟩
        simp only [not_forall, not_le] at hbad
        rcases hbad with ⟨w, hwW', z, hzI, hlt⟩
        have hxw : torusMaxDist x w < 2 ^ (k + 1) :=
          torusMaxDist_lt_of_mem_cube (by positivity) hLk1_le (self_mem_gridCubeOf _ _ _) hwW'
        have hrx : torusDist Eᶜ x ≤ torusMaxDist x w + torusMaxDist w z :=
          (torusDist_le_of_mem hzI).trans (torusMaxDist_triangle x w z)
        have hrx_real : (torusDist Eᶜ x : ℝ) ≤
            ((2 ^ (k + 1) : ℕ) : ℝ) + (torusMaxDist w z : ℝ) := by
          have h1 : (torusDist Eᶜ x : ℝ) ≤ (torusMaxDist x w : ℝ) + (torusMaxDist w z : ℝ) := by
            exact_mod_cast hrx
          have h2 : (torusMaxDist x w : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
            exact_mod_cast hxw.le
          linarith
        calc
          ς * (torusDist Eᶜ x : ℝ)
            ≤ ς * (((2 ^ (k + 1) : ℕ) : ℝ) + (torusMaxDist w z : ℝ)) :=
              mul_le_mul_of_nonneg_left hrx_real hς₀.le
          _ = ς * ((2 ^ (k + 1) : ℕ) : ℝ) + ς * (torusMaxDist w z : ℝ) := mul_add _ _ _
          _ ≤ 1 * ((2 ^ (k + 1) : ℕ) : ℝ) + ((2 ^ (k + 1) : ℕ) : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_right hς₁ (by positivity)) hlt.le
          _ = 4 * ((2 ^ k : ℕ) : ℝ) := by rw [hpow1]; ring
      · rw [Finset.not_subset] at hW'E
        rcases hW'E with ⟨z, hzW', hzE⟩
        have hzI : z ∈ Eᶜ := Finset.mem_compl.mpr hzE
        have hrx : torusDist Eᶜ x ≤ 2 ^ (k + 1) :=
          (torusDist_le_of_mem hzI).trans
            (torusMaxDist_lt_of_mem_cube (by positivity) hLk1_le (self_mem_gridCubeOf _ _ _) hzW').le
        have hrx_real : (torusDist Eᶜ x : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
          exact_mod_cast hrx
        calc
          ς * (torusDist Eᶜ x : ℝ) ≤ ς * ((2 ^ (k + 1) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hrx_real hς₀.le
          _ ≤ 1 * ((2 ^ (k + 1) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hς₁ (by positivity)
          _ ≤ 4 * ((2 ^ k : ℕ) : ℝ) := by
            rw [hpow1]
            have : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by positivity
            linarith
    have h1_le : (1 : ℝ) ≤ 4 * ((2 ^ k : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      linarith
    have hb_le : whitneyScale ς kc Eᶜ x ≤ 4 * ((2 ^ k : ℕ) : ℝ) :=
      max_le h1_le ((min_le_left _ _).trans hr_bound)
    linarith

/-- **Lemma 9.1(b)**: Every cube `W ∈ 𝒲_u` containing `x` has side length between
`(1/4) b(x)` and `b(x)`. -/
theorem lemma_9_1_b {ς : ℝ} (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) {kc : ℕ}
    (hL : 2 ^ kc ∣ L) {E : Finset (Sites d L)} (hI : Eᶜ.Nonempty)
    {u : Fin d.toNat → ℤ} {W : Finset (Sites d L)}
    (hW : W ∈ whitneyCubes d L ς kc E u) {x : Sites d L} (hx : x ∈ W) :
    (1 / 4 : ℝ) * whitneyScale ς kc Eᶜ x ≤ (cubeSide d W : ℝ) ∧
      (cubeSide d W : ℝ) ≤ whitneyScale ς kc Eᶜ x := by
  obtain ⟨k, hkle, hkgrid, _⟩ := whitneyCubes_mem_dyadicGrid hW
  rw [cubeSide_of_dyadicGrid ((Nat.pow_dvd_pow 2 hkle).trans hL) hkgrid]
  exact whitney_level_bounds hς₀ hς₁ hL hI hW hkle hkgrid hx

lemma whitney_card_bounds {ς : ℝ} (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) {kc : ℕ}
    (hL : 2 ^ kc ∣ L) {E : Finset (Sites d L)} (hI : Eᶜ.Nonempty)
    {u : Fin d.toNat → ℤ} {W : Finset (Sites d L)}
    (hW : W ∈ whitneyCubes d L ς kc E u) {x : Sites d L} (hx : x ∈ W) :
    ((1 / 4 : ℝ) * whitneyScale ς kc Eᶜ x) ^ d.toNat ≤ (W.card : ℝ) ∧
      (W.card : ℝ) ≤ (whitneyScale ς kc Eᶜ x) ^ d.toNat := by
  obtain ⟨k, hkle, hkgrid, _⟩ := whitneyCubes_mem_dyadicGrid hW
  have hside := lemma_9_1_b hς₀ hς₁ hL hI hW hx
  rw [card_eq_cubeSide_pow ((Nat.pow_dvd_pow 2 hkle).trans hL) hkgrid, Nat.cast_pow]
  have hpos : 0 ≤ (1 / 4 : ℝ) * whitneyScale ς kc Eᶜ x := by
    have := whitneyScale_pos ς kc Eᶜ x; positivity
  exact ⟨pow_le_pow_left₀ hpos hside.1 _, pow_le_pow_left₀ (Nat.cast_nonneg _) hside.2 _⟩

lemma whitney_setDist_ge_of_side_gt_one {ς : ℝ} (hς : 0 ≤ ς) {kc : ℕ}
    (hL : 2 ^ kc ∣ L) {E : Finset (Sites d L)} (hI : Eᶜ.Nonempty)
    {u : Fin d.toNat → ℤ} {W : Finset (Sites d L)}
    (hW : W ∈ whitneyCubes d L ς kc E u) (hgt : 1 < cubeSide d W) :
    (cubeSide d W : ℝ) ≤ ς * (setDist W Eᶜ : ℝ) := by
  obtain ⟨k, hkle, hkgrid, hadm⟩ := whitneyCubes_mem_dyadicGrid hW
  have hside := cubeSide_of_dyadicGrid ((Nat.pow_dvd_pow 2 hkle).trans hL) hkgrid
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hside
    omega
  rw [whitneyAdmissible_iff_setDist hς hI (whitneyCubes_nonempty hW)] at hadm
  have h2k := hadm.2.resolve_left hk0
  rwa [← hside] at h2k

lemma whitneyCube_eq_singleton_of_mul_dist_lt {ς : ℝ} {kc : ℕ}
    {E : Finset (Sites d L)} (hI : Eᶜ.Nonempty)
    {u : Fin d.toNat → ℤ} {W : Finset (Sites d L)}
    (hW : W ∈ whitneyCubes d L ς kc E u) {x : Sites d L} (hx : x ∈ W)
    (hr : ς * (torusDist Eᶜ x : ℝ) < 2) :
    W = {x} := by
  obtain ⟨k, _, hkgrid, hadm⟩ := whitneyCubes_mem_dyadicGrid hW
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : 1 ≤ k := Nat.pos_of_ne_zero hne
    have h2k : (2 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ^ 1 ≤ 2 ^ k from Nat.pow_le_pow_right (by norm_num) h1)
    obtain ⟨z, hz, hdist⟩ := exists_mem_torusDist hI x
    have hineq : ((2 ^ k : ℕ) : ℝ) ≤ ς * (torusDist Eᶜ x : ℝ) := by
      rw [hdist]
      exact (hadm.2.resolve_left hne) x hx z hz
    linarith
  subst hk0
  rw [eq_gridCubeOf_of_mem (one_dvd L) hkgrid hx, gridCubeOf_zero]

end Partition

/-! ### Lemma 9.1(c): Separation probability of neighbors and axis shifts -/

section Separation
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Two sites `x, y` are separated by `𝒲_u` if no single cube of `𝒲_u` contains both. -/
def whitneySeparated (d : Dim) (L : ℕ) [NeZero L] (ς : ℝ) (kc : ℕ)
    (E : Finset (Sites d L)) (u : Fin d.toNat → ℤ) (x y : Sites d L) : Prop :=
  ∀ W ∈ whitneyCubes d L ς kc E u, ¬ (x ∈ W ∧ y ∈ W)

instance (d : Dim) (L : ℕ) [NeZero L] (ς : ℝ) (kc : ℕ)
    (E : Finset (Sites d L)) (u : Fin d.toNat → ℤ) (x y : Sites d L) :
    Decidable (whitneySeparated d L ς kc E u x y) := by
  unfold whitneySeparated; infer_instance

lemma whitneySeparated_comm {ς : ℝ} {kc : ℕ} {E : Finset (Sites d L)}
    {u : Fin d.toNat → ℤ} (x y : Sites d L) :
    whitneySeparated d L ς kc E u x y ↔ whitneySeparated d L ς kc E u y x := by
  simp only [whitneySeparated, and_comm]

lemma whitneySeparated_iff_cubeOf_ne {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} {u : Fin d.toNat → ℤ} {x y : Sites d L}
    (hx : x ∈ E) (hy : y ∈ E) :
    whitneySeparated d L ς kc E u x y ↔
      whitneyCubeOf d L ς kc E u x ≠ whitneyCubeOf d L ς kc E u y := by
  constructor
  · intro hsep heq
    have hW := whitneyCubeOf_mem (ς := ς) (u := u) hL hx
    have hxW := self_mem_whitneyCubeOf (ς := ς) (u := u) hL hx
    have hyW : y ∈ whitneyCubeOf d L ς kc E u x :=
      heq ▸ self_mem_whitneyCubeOf (ς := ς) (u := u) hL hy
    exact hsep _ hW ⟨hxW, hyW⟩
  · intro hne W hW ⟨hxW, hyW⟩
    exact hne ((whitneyCubeOf_eq_of_mem hL hW hxW).trans (whitneyCubeOf_eq_of_mem hL hW hyW).symm)

/-- The set of shifts `u ∈ [0, 2^kc)^d` for which `x` and `y` lie in different cubes of `𝒲_u`. -/
def sepShifts (d : Dim) (L : ℕ) [NeZero L] (ς : ℝ) (kc : ℕ)
    (E : Finset (Sites d L)) (x y : Sites d L) : Finset (Fin d.toNat → ℤ) :=
  (dyadicShifts d kc).filter fun u => whitneySeparated d L ς kc E u x y

/-- Probability under uniform `u ∈ [0, 2^kc)^d` that `x` and `y` lie in different
cubes of `𝒲_u`. -/
def sepProb (d : Dim) (L : ℕ) [NeZero L] (ς : ℝ) (kc : ℕ)
    (E : Finset (Sites d L)) (x y : Sites d L) : ℝ :=
  ((sepShifts d L ς kc E x y).card : ℝ) / ((dyadicShifts d kc).card : ℝ)

lemma sepProb_nonneg (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L)) (x y : Sites d L) :
    0 ≤ sepProb d L ς kc E x y := by
  unfold sepProb
  positivity

lemma sepProb_le_one (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L)) (x y : Sites d L) :
    sepProb d L ς kc E x y ≤ 1 := by
  unfold sepProb
  have hpos : (0 : ℝ) < ((dyadicShifts d kc).card : ℝ) := by
    exact_mod_cast dyadicShifts_card_pos d kc
  rw [div_le_one hpos]
  exact_mod_cast Finset.card_filter_le _ _

lemma sepProb_comm (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L)) (x y : Sites d L) :
    sepProb d L ς kc E x y = sepProb d L ς kc E y x := by
  have h : sepShifts d L ς kc E x y = sepShifts d L ς kc E y x := by
    ext u
    simp [sepShifts, whitneySeparated_comm]
  rw [sepProb, sepProb, h]

private lemma exists_min_whitney_scale_level {ς : ℝ} (hς₀ : 0 < ς) (hς₁ : ς ≤ 1)
    {kc : ℕ} (hL : 2 ^ kc ∣ L) {E : Finset (Sites d L)} (hI : Eᶜ.Nonempty)
    {x : Sites d L} (hx : x ∈ E) (y : Sites d L) :
    ∃ kmin ≤ kc, (1 / 4 : ℝ) * whitneyScale ς kc Eᶜ x ≤ ((2 ^ kmin : ℕ) : ℝ) ∧
      sepShifts d L ς kc E x y ⊆
        (dyadicShifts d kc).filter fun u => y ∉ gridCubeOf d L kmin u x := by
  obtain ⟨W₀, hW₀, hx₀⟩ := exists_whitneyCube_of_mem (ς := ς) (kc := kc) (u := 0) hx
  obtain ⟨k₀, hk₀le, hk₀grid, _⟩ := whitneyCubes_mem_dyadicGrid hW₀
  have hlo₀ := (whitney_level_bounds hς₀ hς₁ hL hI hW₀ hk₀le hk₀grid hx₀).1
  let K := (Finset.range (kc + 1)).filter
    fun k => (1 / 4 : ℝ) * whitneyScale ς kc Eᶜ x ≤ ((2 ^ k : ℕ) : ℝ)
  have hK : K.Nonempty :=
    ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀le), hlo₀⟩⟩
  let kmin := K.min' hK
  have hkmin_mem : kmin ∈ K := Finset.min'_mem K hK
  rcases Finset.mem_filter.mp hkmin_mem with ⟨hkmin_range, hkmin_lo⟩
  have hkmin_le : kmin ≤ kc := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkmin_range)
  refine ⟨kmin, hkmin_le, hkmin_lo, fun u hu => ?_⟩
  rcases Finset.mem_filter.mp hu with ⟨huS, hsep⟩
  refine Finset.mem_filter.mpr ⟨huS, ?_⟩
  obtain ⟨W, hW, hxW⟩ := exists_whitneyCube_of_mem (ς := ς) (kc := kc) (u := u) hx
  obtain ⟨k, hkle, hkgrid, _⟩ := whitneyCubes_mem_dyadicGrid hW
  have hyW : y ∉ W := fun hyW => hsep W hW ⟨hxW, hyW⟩
  have hlo := (whitney_level_bounds hς₀ hς₁ hL hI hW hkle hkgrid hxW).1
  have hk_mem : k ∈ K :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkle), hlo⟩
  have hkmin_k : kmin ≤ k := Finset.min'_le K k hk_mem
  have hLk : 2 ^ k ∣ L := (Nat.pow_dvd_pow 2 hkle).trans hL
  have hW_eq : W = gridCubeOf d L k u x := eq_gridCubeOf_of_mem hLk hkgrid hxW
  have hsub : gridCubeOf d L kmin u x ⊆ W :=
    hW_eq ▸ gridCubeOf_subset_of_le hkmin_k hLk u x
  exact fun hy_min => hyW (hsub hy_min)

/-- Separation probability bound along any coordinate-axis displacement of step `s`
(used in Section 15 as well as for `s = 1` in Lemma 9.1(c)). -/
theorem sepProb_axis_le {ς : ℝ} (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) {kc : ℕ}
    (hL : 2 ^ kc ∣ L) {E : Finset (Sites d L)} (hI : Eᶜ.Nonempty)
    {x : Sites d L} (hx : x ∈ E) (a : Fin d.toNat) (s : ℕ) :
    sepProb d L ς kc E x (x + Pi.single a (s : ZMod L)) ≤
      4 * (s : ℝ) / whitneyScale ς kc Eᶜ x := by
  obtain ⟨kmin, hkmin_le, hkmin_lo, hsub⟩ :=
    exists_min_whitney_scale_level hς₀ hς₁ hL hI hx (x + Pi.single a (s : ZMod L))
  have hcount : (sepShifts d L ς kc E x (x + Pi.single a (s : ZMod L))).card * 2 ^ kmin ≤
      s * (dyadicShifts d kc).card :=
    (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans
      (card_sep_axis_mul_le hkmin_le hL a s x)
  have hcount_real :
      ((sepShifts d L ς kc E x (x + Pi.single a (s : ZMod L))).card : ℝ) * ((2 ^ kmin : ℕ) : ℝ) ≤
        (s : ℝ) * ((dyadicShifts d kc).card : ℝ) := by
    exact_mod_cast hcount
  have hU_pos : (0 : ℝ) < ((dyadicShifts d kc).card : ℝ) := by
    exact_mod_cast dyadicShifts_card_pos d kc
  have hb_pos : (0 : ℝ) < whitneyScale ς kc Eᶜ x := whitneyScale_pos ς kc Eᶜ x
  have hk_pos : (0 : ℝ) < ((2 ^ kmin : ℕ) : ℝ) := by positivity
  unfold sepProb
  rw [div_le_div_iff₀ hU_pos hb_pos]
  calc
    ((sepShifts d L ς kc E x (x + Pi.single a (s : ZMod L))).card : ℝ) * whitneyScale ς kc Eᶜ x
      ≤ ((sepShifts d L ς kc E x (x + Pi.single a (s : ZMod L))).card : ℝ) *
          (4 * ((2 ^ kmin : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        linarith
    _ = 4 * (((sepShifts d L ς kc E x (x + Pi.single a (s : ZMod L))).card : ℝ) *
          ((2 ^ kmin : ℕ) : ℝ)) := by ring
    _ ≤ 4 * ((s : ℝ) * ((dyadicShifts d kc).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hcount_real (by norm_num)
    _ = 4 * (s : ℝ) * ((dyadicShifts d kc).card : ℝ) := by ring

/-- **Lemma 9.1(c)**: For every nearest-neighbor bond `⟨x, y⟩` with `x ∈ E` (in particular
for every bond in `E`), the probability that `x` and `y` lie in different cubes of `𝒲_u`
is at most `4 / b(x)`. -/
theorem lemma_9_1_c {ς : ℝ} (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) {kc : ℕ}
    (hL : 2 ^ kc ∣ L) {E : Finset (Sites d L)} (hI : Eᶜ.Nonempty)
    {x y : Sites d L} (hx : x ∈ E) (hadj : (torusGraph d.toNat L).Adj x y) :
    sepProb d L ς kc E x y ≤ 4 / whitneyScale ς kc Eᶜ x := by
  obtain ⟨kmin, hkmin_le, hkmin_lo, hsub⟩ :=
    exists_min_whitney_scale_level hς₀ hς₁ hL hI hx y
  have hcount : (sepShifts d L ς kc E x y).card * 2 ^ kmin ≤ (dyadicShifts d kc).card :=
    (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans
      (card_sep_adj_mul_le hkmin_le hL hadj)
  have hcount_real :
      ((sepShifts d L ς kc E x y).card : ℝ) * ((2 ^ kmin : ℕ) : ℝ) ≤
        ((dyadicShifts d kc).card : ℝ) := by
    exact_mod_cast hcount
  have hU_pos : (0 : ℝ) < ((dyadicShifts d kc).card : ℝ) := by
    exact_mod_cast dyadicShifts_card_pos d kc
  have hb_pos : (0 : ℝ) < whitneyScale ς kc Eᶜ x := whitneyScale_pos ς kc Eᶜ x
  unfold sepProb
  rw [div_le_div_iff₀ hU_pos hb_pos]
  calc
    ((sepShifts d L ς kc E x y).card : ℝ) * whitneyScale ς kc Eᶜ x
      ≤ ((sepShifts d L ς kc E x y).card : ℝ) * (4 * ((2 ^ kmin : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        linarith
    _ = 4 * (((sepShifts d L ς kc E x y).card : ℝ) * ((2 ^ kmin : ℕ) : ℝ)) := by ring
    _ ≤ 4 * ((dyadicShifts d kc).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcount_real (by norm_num)

end Separation

/-! ### The projections `Π_u`, the Whitney averaging operator `𝒮`, and Lemma 9.1(a) -/

section Operator
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Mean value `|W|⁻¹ ∑_{z ∈ W} f(z)` of a vector-valued function over `W`. -/
def cubeMean {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (W : Finset (Sites d L)) (f : Sites d L → H) : H :=
  (W.card : ℝ)⁻¹ • ∑ z ∈ W, f z

/-- Symmetric kernel of the single-shift orthogonal projection `Π_u` on `ℓ²(E)`. -/
def projKernel (d : Dim) (L : ℕ) [NeZero L] (ς : ℝ) (kc : ℕ)
    (E : Finset (Sites d L)) (u : Fin d.toNat → ℤ) (x y : Sites d L) : ℝ :=
  ∑ W ∈ whitneyCubes d L ς kc E u, if x ∈ W ∧ y ∈ W then (W.card : ℝ)⁻¹ else 0

/-- The orthogonal projection `Π_u` onto functions supported on `E` and constant on
each cube of `𝒲_u`. -/
def whitneyProj {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (d : Dim) (L : ℕ) [NeZero L] (ς : ℝ) (kc : ℕ)
    (E : Finset (Sites d L)) (u : Fin d.toNat → ℤ)
    (f : Sites d L → H) (x : Sites d L) : H :=
  ∑ y ∈ E, projKernel d L ς kc E u x y • f y

/-- Symmetric kernel of the Whitney averaging operator `𝒮 = 𝔼_u Π_u` on `ℓ²(E)`. -/
def whitneyKernel (d : Dim) (L : ℕ) [NeZero L] (ς : ℝ) (kc : ℕ)
    (E : Finset (Sites d L)) (x y : Sites d L) : ℝ :=
  ((dyadicShifts d kc).card : ℝ)⁻¹ *
    ∑ u ∈ dyadicShifts d kc, projKernel d L ς kc E u x y

/-- The Whitney averaging operator `𝒮 = 𝔼_u Π_u` on vector-valued functions. -/
def whitneyS {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (d : Dim) (L : ℕ) [NeZero L] (ς : ℝ) (kc : ℕ)
    (E : Finset (Sites d L)) (f : Sites d L → H) (x : Sites d L) : H :=
  ((dyadicShifts d kc).card : ℝ)⁻¹ •
    ∑ u ∈ dyadicShifts d kc, whitneyProj d L ς kc E u f x

/-! #### Kernel nonnegativity, symmetry, and support properties -/

lemma projKernel_nonneg (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L))
    (u : Fin d.toNat → ℤ) (x y : Sites d L) :
    0 ≤ projKernel d L ς kc E u x y := by
  refine Finset.sum_nonneg fun W _ => ?_
  split <;> positivity

lemma projKernel_comm (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L))
    (u : Fin d.toNat → ℤ) (x y : Sites d L) :
    projKernel d L ς kc E u x y = projKernel d L ς kc E u y x := by
  unfold projKernel
  refine Finset.sum_congr rfl fun W _ => ?_
  simp only [and_comm]

lemma projKernel_eq_zero_of_notMem_left {ς : ℝ} {kc : ℕ} {E : Finset (Sites d L)}
    {u : Fin d.toNat → ℤ} {x : Sites d L} (hx : x ∉ E) (y : Sites d L) :
    projKernel d L ς kc E u x y = 0 := by
  unfold projKernel
  refine Finset.sum_eq_zero fun W hW => ?_
  have hxW : x ∉ W := fun h => hx (whitneyCubes_subset hW h)
  simp [hxW]

lemma projKernel_eq_zero_of_notMem_right {ς : ℝ} {kc : ℕ} {E : Finset (Sites d L)}
    {u : Fin d.toNat → ℤ} (x : Sites d L) {y : Sites d L} (hy : y ∉ E) :
    projKernel d L ς kc E u x y = 0 := by
  rw [projKernel_comm]
  exact projKernel_eq_zero_of_notMem_left hy x

/-- **Lemma 9.1(a), nonnegativity of the kernel**: `0 ≤ whitneyKernel`. -/
theorem whitneyKernel_nonneg (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L)) (x y : Sites d L) :
    0 ≤ whitneyKernel d L ς kc E x y := by
  unfold whitneyKernel
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => projKernel_nonneg _ _ _ u x y)

lemma whitneyKernel_comm (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L)) (x y : Sites d L) :
    whitneyKernel d L ς kc E x y = whitneyKernel d L ς kc E y x := by
  unfold whitneyKernel
  congr 1
  exact Finset.sum_congr rfl fun u _ => projKernel_comm _ _ _ u x y

lemma whitneyKernel_eq_zero_of_notMem_left {ς : ℝ} {kc : ℕ} {E : Finset (Sites d L)}
    {x : Sites d L} (hx : x ∉ E) (y : Sites d L) :
    whitneyKernel d L ς kc E x y = 0 := by
  unfold whitneyKernel
  simp [projKernel_eq_zero_of_notMem_left hx]

lemma whitneyKernel_eq_zero_of_notMem_right {ς : ℝ} {kc : ℕ} {E : Finset (Sites d L)}
    (x : Sites d L) {y : Sites d L} (hy : y ∉ E) :
    whitneyKernel d L ς kc E x y = 0 := by
  rw [whitneyKernel_comm]
  exact whitneyKernel_eq_zero_of_notMem_left hy x

lemma whitneyS_eq_sum_kernel {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L)) (f : Sites d L → H) (x : Sites d L) :
    whitneyS d L ς kc E f x = ∑ y ∈ E, whitneyKernel d L ς kc E x y • f y := by
  unfold whitneyS whitneyProj whitneyKernel
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_smul, smul_smul]

lemma whitneyS_eq_sum_univ_kernel {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L)) (f : Sites d L → H) (x : Sites d L) :
    whitneyS d L ς kc E f x = ∑ y : Sites d L, whitneyKernel d L ς kc E x y • f y := by
  rw [whitneyS_eq_sum_kernel]
  refine Finset.sum_subset (Finset.subset_univ E) fun y _ hy => ?_
  rw [whitneyKernel_eq_zero_of_notMem_right x hy, zero_smul]

lemma whitneyProj_eq_zero_of_notMem {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {ς : ℝ} {kc : ℕ} {E : Finset (Sites d L)} {u : Fin d.toNat → ℤ}
    (f : Sites d L → H) {x : Sites d L} (hx : x ∉ E) :
    whitneyProj d L ς kc E u f x = 0 := by
  unfold whitneyProj
  simp [projKernel_eq_zero_of_notMem_left hx]

lemma whitneyS_eq_zero_of_notMem {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {ς : ℝ} {kc : ℕ} {E : Finset (Sites d L)}
    (f : Sites d L → H) {x : Sites d L} (hx : x ∉ E) :
    whitneyS d L ς kc E f x = 0 := by
  rw [whitneyS_eq_sum_kernel]
  simp [whitneyKernel_eq_zero_of_notMem_left hx]

lemma whitneyProj_congr {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {ς : ℝ} {kc : ℕ} {E : Finset (Sites d L)} {u : Fin d.toNat → ℤ}
    {f₁ f₂ : Sites d L → H} (h : ∀ y ∈ E, f₁ y = f₂ y) (x : Sites d L) :
    whitneyProj d L ς kc E u f₁ x = whitneyProj d L ς kc E u f₂ x :=
  Finset.sum_congr rfl fun y hy => by rw [h y hy]

lemma whitneyS_congr {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {ς : ℝ} {kc : ℕ} {E : Finset (Sites d L)}
    {f₁ f₂ : Sites d L → H} (h : ∀ y ∈ E, f₁ y = f₂ y) (x : Sites d L) :
    whitneyS d L ς kc E f₁ x = whitneyS d L ς kc E f₂ x := by
  simp only [whitneyS_eq_sum_kernel]
  exact Finset.sum_congr rfl fun y hy => by rw [h y hy]

/-! #### Linearity and bundled linear maps -/

@[simp]
lemma whitneyProj_zero {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L)) (u : Fin d.toNat → ℤ) (x : Sites d L) :
    whitneyProj d L ς kc E u (0 : Sites d L → H) x = 0 := by
  simp [whitneyProj]

lemma whitneyProj_add {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L)) (u : Fin d.toNat → ℤ)
    (f g : Sites d L → H) (x : Sites d L) :
    whitneyProj d L ς kc E u (f + g) x =
      whitneyProj d L ς kc E u f x + whitneyProj d L ς kc E u g x := by
  simp only [whitneyProj, Pi.add_apply, smul_add, Finset.sum_add_distrib]

lemma whitneyProj_smul {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L)) (u : Fin d.toNat → ℤ)
    (c : ℝ) (f : Sites d L → H) (x : Sites d L) :
    whitneyProj d L ς kc E u (c • f) x = c • whitneyProj d L ς kc E u f x := by
  simp only [whitneyProj, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_smul, mul_comm, ← smul_smul]

lemma whitneyProj_sub {H : Type*} [AddCommGroup H] [Module ℝ H]
    (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L)) (u : Fin d.toNat → ℤ)
    (f g : Sites d L → H) (x : Sites d L) :
    whitneyProj d L ς kc E u (f - g) x =
      whitneyProj d L ς kc E u f x - whitneyProj d L ς kc E u g x := by
  simp only [whitneyProj, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

@[simp]
lemma whitneyS_zero {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L)) (x : Sites d L) :
    whitneyS d L ς kc E (0 : Sites d L → H) x = 0 := by
  simp [whitneyS]

lemma whitneyS_add {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L))
    (f g : Sites d L → H) (x : Sites d L) :
    whitneyS d L ς kc E (f + g) x = whitneyS d L ς kc E f x + whitneyS d L ς kc E g x := by
  simp only [whitneyS_eq_sum_kernel, Pi.add_apply, smul_add, Finset.sum_add_distrib]

lemma whitneyS_smul {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L))
    (c : ℝ) (f : Sites d L → H) (x : Sites d L) :
    whitneyS d L ς kc E (c • f) x = c • whitneyS d L ς kc E f x := by
  simp only [whitneyS_eq_sum_kernel, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_smul, mul_comm, ← smul_smul]

lemma whitneyS_sub {H : Type*} [AddCommGroup H] [Module ℝ H]
    (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L))
    (f g : Sites d L → H) (x : Sites d L) :
    whitneyS d L ς kc E (f - g) x = whitneyS d L ς kc E f x - whitneyS d L ς kc E g x := by
  simp only [whitneyS_eq_sum_kernel, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

/-- Bundled `ℝ`-linear map for `Π_u`. -/
def whitneyProjLM {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (d : Dim) (L : ℕ) [NeZero L] (ς : ℝ) (kc : ℕ)
    (E : Finset (Sites d L)) (u : Fin d.toNat → ℤ) :
    (Sites d L → H) →ₗ[ℝ] (Sites d L → H) where
  toFun := whitneyProj d L ς kc E u
  map_add' f g := funext (whitneyProj_add ς kc E u f g)
  map_smul' c f := funext (whitneyProj_smul ς kc E u c f)

/-- Bundled `ℝ`-linear map for `𝒮`. -/
def whitneySLM {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (d : Dim) (L : ℕ) [NeZero L] (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L)) :
    (Sites d L → H) →ₗ[ℝ] (Sites d L → H) where
  toFun := whitneyS d L ς kc E
  map_add' f g := funext (whitneyS_add ς kc E f g)
  map_smul' c f := funext (whitneyS_smul ς kc E c f)

/-! #### Action on cubes, constant preservation `𝒮 1 = 1`, and idempotence -/

lemma projKernel_of_mem {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} {u : Fin d.toNat → ℤ} {W : Finset (Sites d L)}
    (hW : W ∈ whitneyCubes d L ς kc E u) {x : Sites d L} (hx : x ∈ W) (y : Sites d L) :
    projKernel d L ς kc E u x y = if y ∈ W then (W.card : ℝ)⁻¹ else 0 := by
  unfold projKernel
  rw [Finset.sum_eq_single W]
  · simp [hx]
  · intro W' hW' hne
    have hxW' : x ∉ W' :=
      Finset.disjoint_left.mp (whitneyCubes_pairwiseDisjoint hL E u hW hW' hne.symm) hx
    simp [hxW']
  · intro hnot
    exact (hnot hW).elim

lemma whitneyProj_of_mem {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} {u : Fin d.toNat → ℤ} {W : Finset (Sites d L)}
    (hW : W ∈ whitneyCubes d L ς kc E u) (f : Sites d L → H)
    {x : Sites d L} (hx : x ∈ W) :
    whitneyProj d L ς kc E u f x = cubeMean W f := by
  unfold whitneyProj cubeMean
  simp_rw [projKernel_of_mem hL hW hx]
  have hWE : W ⊆ E := whitneyCubes_subset hW
  have hsum : ∑ y ∈ E, (if y ∈ W then (W.card : ℝ)⁻¹ else 0) • f y =
      ∑ y ∈ W, (W.card : ℝ)⁻¹ • f y := by
    rw [← Finset.sum_subset hWE]
    · refine Finset.sum_congr rfl fun y hy => by simp [hy]
    · intro y _ hy
      simp [hy]
  rw [hsum, ← Finset.smul_sum]

lemma whitneyProj_eq_cubeMean_cubeOf {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} {u : Fin d.toNat → ℤ}
    (f : Sites d L → H) {x : Sites d L} (hx : x ∈ E) :
    whitneyProj d L ς kc E u f x = cubeMean (whitneyCubeOf d L ς kc E u x) f :=
  whitneyProj_of_mem hL (whitneyCubeOf_mem hL hx) f (self_mem_whitneyCubeOf hL hx)

lemma whitneyProj_eq_of_not_separated {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} {u : Fin d.toNat → ℤ}
    (f : Sites d L → H) {x y : Sites d L}
    (hns : ¬ whitneySeparated d L ς kc E u x y) :
    whitneyProj d L ς kc E u f x = whitneyProj d L ς kc E u f y := by
  unfold whitneySeparated at hns
  simp only [not_forall, Classical.not_not] at hns
  rcases hns with ⟨W, hW, hxW, hyW⟩
  rw [whitneyProj_of_mem hL hW f hxW, whitneyProj_of_mem hL hW f hyW]

lemma whitneyProj_idem {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (E : Finset (Sites d L)) (u : Fin d.toNat → ℤ)
    (f : Sites d L → H) (x : Sites d L) :
    whitneyProj d L ς kc E u (whitneyProj d L ς kc E u f) x =
      whitneyProj d L ς kc E u f x := by
  by_cases hx : x ∈ E
  · obtain ⟨W, hW, hxW⟩ := exists_whitneyCube_of_mem (ς := ς) (kc := kc) (u := u) hx
    rw [whitneyProj_of_mem hL hW _ hxW, whitneyProj_of_mem hL hW f hxW]
    unfold cubeMean
    have hconst : ∑ z ∈ W, whitneyProj d L ς kc E u f z =
        W.card • ((W.card : ℝ)⁻¹ • ∑ z ∈ W, f z) := by
      rw [← Finset.sum_const]
      exact Finset.sum_congr rfl fun z hz => whitneyProj_of_mem hL hW f hz
    rw [hconst, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    have hpos : (W.card : ℝ) ≠ 0 := by
      exact_mod_cast (whitneyCubes_card_pos hW).ne'
    rw [inv_mul_cancel₀ hpos, one_mul]
  · rw [whitneyProj_eq_zero_of_notMem _ hx, whitneyProj_eq_zero_of_notMem _ hx]

lemma sum_projKernel_eq_one {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} {u : Fin d.toNat → ℤ} {x : Sites d L} (hx : x ∈ E) :
    ∑ y ∈ E, projKernel d L ς kc E u x y = 1 := by
  obtain ⟨W, hW, hxW⟩ := exists_whitneyCube_of_mem (ς := ς) (kc := kc) (u := u) hx
  simp_rw [projKernel_of_mem hL hW hxW]
  rw [← Finset.sum_subset (whitneyCubes_subset hW)]
  · have hcongr : ∑ y ∈ W, (if y ∈ W then (W.card : ℝ)⁻¹ else 0) =
        ∑ _y ∈ W, (W.card : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun y hy => by simp [hy]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hpos : (W.card : ℝ) ≠ 0 := by exact_mod_cast (whitneyCubes_card_pos hW).ne'
    exact mul_inv_cancel₀ hpos
  · intro y _ hy
    simp [hy]

lemma sum_whitneyKernel_eq_one {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} {x : Sites d L} (hx : x ∈ E) :
    ∑ y ∈ E, whitneyKernel d L ς kc E x y = 1 := by
  unfold whitneyKernel
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h1 : ∑ u ∈ dyadicShifts d kc, ∑ y ∈ E, projKernel d L ς kc E u x y =
      ∑ _u ∈ dyadicShifts d kc, (1 : ℝ) :=
    Finset.sum_congr rfl fun u _ => sum_projKernel_eq_one hL hx
  rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpos : ((dyadicShifts d kc).card : ℝ) ≠ 0 := by
    exact_mod_cast (dyadicShifts_card_pos d kc).ne'
  exact inv_mul_cancel₀ hpos

lemma whitneyProj_const {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} (u : Fin d.toNat → ℤ) (c : H)
    {x : Sites d L} (hx : x ∈ E) :
    whitneyProj d L ς kc E u (fun _ => c) x = c := by
  unfold whitneyProj
  rw [← Finset.sum_smul, sum_projKernel_eq_one hL hx, one_smul]

lemma whitneyS_const {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} (c : H) {x : Sites d L} (hx : x ∈ E) :
    whitneyS d L ς kc E (fun _ => c) x = c := by
  rw [whitneyS_eq_sum_kernel, ← Finset.sum_smul, sum_whitneyKernel_eq_one hL hx, one_smul]

/-- **Lemma 9.1(a), `𝒮 1 = 1` on `E`**: the Whitney operator preserves unit constants on `E`. -/
theorem whitneyS_one {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} {x : Sites d L} (hx : x ∈ E) :
    whitneyS d L ς kc E (fun _ => (1 : ℝ)) x = 1 :=
  whitneyS_const hL (1 : ℝ) hx

/-! #### Lemma 9.1(a): Kernel range, upper bound, boundary identity, and `0 ≤ 𝒮 ≤ 1` -/

/-- **Lemma 9.1(a), kernel range**: the kernel vanishes whenever `|x - y| ≥ b(x)`
(note `b(x) ≥ 1`, so `|x - y| ≥ b(x)` automatically excludes `x = y`). -/
theorem whitneyKernel_eq_zero_of_dist_ge {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} (hI : Eᶜ.Nonempty) {x y : Sites d L}
    (hdist : whitneyScale ς kc Eᶜ x ≤ (torusMaxDist x y : ℝ)) :
    whitneyKernel d L ς kc E x y = 0 := by
  by_cases hx : x ∈ E
  · unfold whitneyKernel
    suffices hsum : ∑ u ∈ dyadicShifts d kc, projKernel d L ς kc E u x y = 0 by
      rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun u _ => ?_
    obtain ⟨W, hW, hxW⟩ := exists_whitneyCube_of_mem (ς := ς) (kc := kc) (u := u) hx
    rw [projKernel_of_mem hL hW hxW]
    have hyW : y ∉ W := by
      intro hyW
      obtain ⟨k, hkle, hkgrid, _⟩ := whitneyCubes_mem_dyadicGrid hW
      have hLk : 2 ^ k ∣ L := (Nat.pow_dvd_pow 2 hkle).trans hL
      have hqL : 2 ^ k ≤ L := Nat.le_of_dvd (NeZero.pos L) hLk
      rcases Finset.mem_image.mp hkgrid with ⟨a, _, hWcube⟩
      have hx_cube : x ∈ cube (2 ^ k) (a + shiftSite u) := hWcube ▸ hxW
      have hy_cube : y ∈ cube (2 ^ k) (a + shiftSite u) := hWcube ▸ hyW
      have hlt_nat : torusMaxDist x y < 2 ^ k :=
        torusMaxDist_lt_of_mem_cube (by positivity) hqL hx_cube hy_cube
      have hlt_real : (torusMaxDist x y : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hlt_nat
      have hhi := whitney_level_le_scale hL hI hW hkle hkgrid hxW
      linarith
    simp [hyW]
  · exact whitneyKernel_eq_zero_of_notMem_left hx y

lemma whitneyKernel_eq_zero_of_dist_ge_right {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} (hI : Eᶜ.Nonempty) {x y : Sites d L}
    (hdist : whitneyScale ς kc Eᶜ y ≤ (torusMaxDist x y : ℝ)) :
    whitneyKernel d L ς kc E x y = 0 := by
  rw [whitneyKernel_comm]
  rw [torusMaxDist_comm] at hdist
  exact whitneyKernel_eq_zero_of_dist_ge hL hI hdist

lemma whitneyS_congr_local {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} (hI : Eᶜ.Nonempty) {x : Sites d L}
    {f₁ f₂ : Sites d L → H}
    (h : ∀ y ∈ E, (torusMaxDist x y : ℝ) < whitneyScale ς kc Eᶜ x → f₁ y = f₂ y) :
    whitneyS d L ς kc E f₁ x = whitneyS d L ς kc E f₂ x := by
  simp only [whitneyS_eq_sum_kernel]
  refine Finset.sum_congr rfl fun y hy => ?_
  by_cases hlt : (torusMaxDist x y : ℝ) < whitneyScale ς kc Eᶜ x
  · rw [h y hy hlt]
  · rw [whitneyKernel_eq_zero_of_dist_ge hL hI (le_of_not_gt hlt), zero_smul, zero_smul]

/-- Pointwise kernel upper bound `𝒮(x, y) ≤ 4^d / b(x)^d` (used in Section 15). -/
theorem whitneyKernel_le {ς : ℝ} (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) {kc : ℕ}
    (hL : 2 ^ kc ∣ L) {E : Finset (Sites d L)} (hI : Eᶜ.Nonempty) (x y : Sites d L) :
    whitneyKernel d L ς kc E x y ≤
      (4 : ℝ) ^ d.toNat / (whitneyScale ς kc Eᶜ x) ^ d.toNat := by
  have hb_pos : 0 < whitneyScale ς kc Eᶜ x := whitneyScale_pos ς kc Eᶜ x
  by_cases hx : x ∈ E
  · have hproj_le : ∀ u ∈ dyadicShifts d kc,
        projKernel d L ς kc E u x y ≤
          (4 : ℝ) ^ d.toNat / (whitneyScale ς kc Eᶜ x) ^ d.toNat := by
      intro u _
      obtain ⟨W, hW, hxW⟩ := exists_whitneyCube_of_mem (ς := ς) (kc := kc) (u := u) hx
      rw [projKernel_of_mem hL hW hxW]
      by_cases hyW : y ∈ W
      · simp only [hyW, ↓reduceIte]
        have hcard := (whitney_card_bounds hς₀ hς₁ hL hI hW hxW).1
        have hW_pos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast whitneyCubes_card_pos hW
        have hlo_pos : (0 : ℝ) < ((1 / 4 : ℝ) * whitneyScale ς kc Eᶜ x) ^ d.toNat := by
          positivity
        have hinv : (W.card : ℝ)⁻¹ ≤ (((1 / 4 : ℝ) * whitneyScale ς kc Eᶜ x) ^ d.toNat)⁻¹ :=
          inv_anti₀ hlo_pos hcard
        refine hinv.trans (le_of_eq ?_)
        field_simp
        rw [← mul_pow]
        ring
      · simp only [hyW, ↓reduceIte]
        positivity
    unfold whitneyKernel
    have hU_pos : (0 : ℝ) < ((dyadicShifts d kc).card : ℝ) := by
      exact_mod_cast dyadicShifts_card_pos d kc
    rw [inv_mul_le_iff₀ hU_pos]
    calc
      ∑ u ∈ dyadicShifts d kc, projKernel d L ς kc E u x y
        ≤ ∑ _u ∈ dyadicShifts d kc,
            (4 : ℝ) ^ d.toNat / (whitneyScale ς kc Eᶜ x) ^ d.toNat :=
          Finset.sum_le_sum hproj_le
      _ = ((dyadicShifts d kc).card : ℝ) *
            ((4 : ℝ) ^ d.toNat / (whitneyScale ς kc Eᶜ x) ^ d.toNat) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  · rw [whitneyKernel_eq_zero_of_notMem_left hx y]
    positivity

/-- **Lemma 9.1(a), boundary identity**: if `r(x) < ς⁻¹` and `x ∈ E`, then `(𝒮 g)(x) = g(x)`. -/
theorem whitneyS_eq_self_of_dist_lt_inv {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {ς : ℝ} (hς₀ : 0 < ς) {kc : ℕ}
    {E : Finset (Sites d L)} (hI : Eᶜ.Nonempty) {x : Sites d L} (hx : x ∈ E)
    (hr : (torusDist Eᶜ x : ℝ) < ς⁻¹) (g : Sites d L → H) :
    whitneyS d L ς kc E g x = g x := by
  have hmul : ς * (torusDist Eᶜ x : ℝ) < 2 := by
    have h1 : ς * (torusDist Eᶜ x : ℝ) < ς * ς⁻¹ := mul_lt_mul_of_pos_left hr hς₀
    rw [mul_inv_cancel₀ hς₀.ne'] at h1
    linarith
  have hproj : ∀ u ∈ dyadicShifts d kc, whitneyProj d L ς kc E u g x = g x := by
    intro u _
    obtain ⟨W, hW, hxW⟩ := exists_whitneyCube_of_mem (ς := ς) (kc := kc) (u := u) hx
    have hsingle : W = {x} := whitneyCube_eq_singleton_of_mul_dist_lt hI hW hxW hmul
    unfold whitneyProj projKernel
    have hsumW : ∀ y ∈ E,
        (∑ W' ∈ whitneyCubes d L ς kc E u, if x ∈ W' ∧ y ∈ W' then (W'.card : ℝ)⁻¹ else 0) =
          if y = x then 1 else 0 := by
      intro y _
      rw [Finset.sum_eq_single W]
      · rw [hsingle]
        simp
      · intro W' hW' hne
        have hsingle' : x ∈ W' → W' = {x} :=
          fun hxW' => whitneyCube_eq_singleton_of_mul_dist_lt hI hW' hxW' hmul
        have hxW' : x ∉ W' := fun hxW' => hne ((hsingle' hxW').trans hsingle.symm)
        simp [hxW']
      · intro hnot
        exact (hnot hW).elim
    have hcongr : ∑ y ∈ E,
        (∑ W' ∈ whitneyCubes d L ς kc E u, if x ∈ W' ∧ y ∈ W' then (W'.card : ℝ)⁻¹ else 0) •
          g y = ∑ y ∈ E, (if y = x then (1 : ℝ) else 0) • g y :=
      Finset.sum_congr rfl fun y hy => by rw [hsumW y hy]
    rw [hcongr]
    simp [hx]
  unfold whitneyS
  have hcongr : ∑ u ∈ dyadicShifts d kc, whitneyProj d L ς kc E u g x =
      ∑ _u ∈ dyadicShifts d kc, g x :=
    Finset.sum_congr rfl hproj
  rw [hcongr, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hpos : ((dyadicShifts d kc).card : ℝ) ≠ 0 := by
    exact_mod_cast (dyadicShifts_card_pos d kc).ne'
  rw [inv_mul_cancel₀ hpos, one_smul]

/-! #### Pointwise Jensen bounds and `ℓ²(E)` operator inequalities `0 ≤ 𝒮 ≤ 1` -/

lemma norm_whitneyS_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L)) (f : Sites d L → H) (x : Sites d L) :
    ‖whitneyS d L ς kc E f x‖ ≤ whitneyS d L ς kc E (fun y => ‖f y‖) x := by
  rw [whitneyS_eq_sum_kernel, whitneyS_eq_sum_kernel]
  refine (norm_sum_le E _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (whitneyKernel_nonneg ς kc E x y), smul_eq_mul]

/-- Pointwise quadratic Jensen bound `‖(𝒮 f)(x)‖² ≤ (𝒮 ‖f‖²)(x)` (used in Lemma 10.1). -/
theorem norm_whitneyS_sq_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (E : Finset (Sites d L)) (f : Sites d L → H) (x : Sites d L) :
    ‖whitneyS d L ς kc E f x‖ ^ 2 ≤ whitneyS d L ς kc E (fun y => ‖f y‖ ^ 2) x := by
  by_cases hx : x ∈ E
  · have h1 := norm_whitneyS_le ς kc E f x
    have hnonneg : 0 ≤ ‖whitneyS d L ς kc E f x‖ := norm_nonneg _
    have hsq : ‖whitneyS d L ς kc E f x‖ ^ 2 ≤
        (whitneyS d L ς kc E (fun y => ‖f y‖) x) ^ 2 :=
      pow_le_pow_left₀ hnonneg h1 2
    refine hsq.trans ?_
    simp only [whitneyS_eq_sum_kernel, smul_eq_mul]
    have hvar_aux : ∀ (w a : Sites d L → ℝ) (μ : ℝ),
        (∀ y ∈ E, 0 ≤ w y) → ∑ y ∈ E, w y = 1 → μ = ∑ y ∈ E, w y * a y →
          μ ^ 2 ≤ ∑ y ∈ E, w y * (a y) ^ 2 := by
      intro w a μ hw0 hw1 hμ
      have h0 : 0 ≤ ∑ y ∈ E, w y * (a y - μ) ^ 2 :=
        Finset.sum_nonneg fun y hy => mul_nonneg (hw0 y hy) (sq_nonneg _)
      have hexp : ∑ y ∈ E, w y * (a y - μ) ^ 2 =
          (∑ y ∈ E, w y * (a y) ^ 2) - 2 * μ * (∑ y ∈ E, w y * a y) +
            μ ^ 2 * (∑ y ∈ E, w y) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hexp, hw1, ← hμ] at h0
      linarith
    exact hvar_aux (whitneyKernel d L ς kc E x) (fun y => ‖f y‖) _
      (fun y _ => whitneyKernel_nonneg ς kc E x y) (sum_whitneyKernel_eq_one hL hx) rfl
  · simp [whitneyS_eq_zero_of_notMem _ hx]

/-- `ℓ²(E)` contraction bound `‖𝒮 f‖_{ℓ²(E)}² ≤ ‖f‖_{ℓ²(E)}²` on any normed space. -/
theorem whitneyS_l2_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (E : Finset (Sites d L)) (f : Sites d L → H) :
    ∑ x ∈ E, ‖whitneyS d L ς kc E f x‖ ^ 2 ≤ ∑ x ∈ E, ‖f x‖ ^ 2 := by
  calc
    ∑ x ∈ E, ‖whitneyS d L ς kc E f x‖ ^ 2
      ≤ ∑ x ∈ E, whitneyS d L ς kc E (fun y => ‖f y‖ ^ 2) x :=
        Finset.sum_le_sum fun x _ => norm_whitneyS_sq_le hL E f x
    _ = ∑ x ∈ E, ∑ y ∈ E, whitneyKernel d L ς kc E x y * ‖f y‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [whitneyS_eq_sum_kernel, smul_eq_mul]
    _ = ∑ y ∈ E, (∑ x ∈ E, whitneyKernel d L ς kc E y x) * ‖f y‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by rw [whitneyKernel_comm]
    _ = ∑ y ∈ E, ‖f y‖ ^ 2 := by
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [sum_whitneyKernel_eq_one hL hy, one_mul]

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma whitneyProj_inner_symm (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L))
    (u : Fin d.toNat → ℤ) (f g : Sites d L → H) :
    ∑ x ∈ E, ⟪whitneyProj d L ς kc E u f x, g x⟫_ℝ =
      ∑ x ∈ E, ⟪f x, whitneyProj d L ς kc E u g x⟫_ℝ := by
  unfold whitneyProj
  simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [projKernel_comm]

lemma whitneyProj_inner_self {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (E : Finset (Sites d L)) (u : Fin d.toNat → ℤ) (f : Sites d L → H) :
    ∑ x ∈ E, ⟪f x, whitneyProj d L ς kc E u f x⟫_ℝ =
      ∑ x ∈ E, ‖whitneyProj d L ς kc E u f x‖ ^ 2 := by
  have h1 : ∑ x ∈ E, ⟪f x, whitneyProj d L ς kc E u f x⟫_ℝ =
      ∑ x ∈ E, ⟪f x, whitneyProj d L ς kc E u (whitneyProj d L ς kc E u f) x⟫_ℝ :=
    Finset.sum_congr rfl fun x _ => by rw [whitneyProj_idem hL E u f x]
  rw [h1, ← whitneyProj_inner_symm]
  refine Finset.sum_congr rfl fun x _ => real_inner_self_eq_norm_sq _

lemma whitneyProj_pythagorean {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (E : Finset (Sites d L)) (u : Fin d.toNat → ℤ) (f : Sites d L → H) :
    ∑ x ∈ E, ‖whitneyProj d L ς kc E u f x‖ ^ 2 +
      ∑ x ∈ E, ‖f x - whitneyProj d L ς kc E u f x‖ ^ 2 = ∑ x ∈ E, ‖f x‖ ^ 2 := by
  have hexp : ∀ x ∈ E, ‖f x - whitneyProj d L ς kc E u f x‖ ^ 2 =
      ‖f x‖ ^ 2 - 2 * ⟪f x, whitneyProj d L ς kc E u f x⟫_ℝ +
        ‖whitneyProj d L ς kc E u f x‖ ^ 2 :=
    fun x _ => norm_sub_sq_real (f x) (whitneyProj d L ς kc E u f x)
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, whitneyProj_inner_self hL E u f]
  ring

lemma whitneyProj_norm_sq_le {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (E : Finset (Sites d L)) (u : Fin d.toNat → ℤ) (f : Sites d L → H) :
    ∑ x ∈ E, ‖whitneyProj d L ς kc E u f x‖ ^ 2 ≤ ∑ x ∈ E, ‖f x‖ ^ 2 := by
  have hpyth := whitneyProj_pythagorean (ς := ς) hL E u f
  have hrem : 0 ≤ ∑ x ∈ E, ‖f x - whitneyProj d L ς kc E u f x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Self-adjointness of `𝒮` on `ℓ²(E; H)`. -/
theorem whitneyS_inner_symm (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L))
    (f g : Sites d L → H) :
    ∑ x ∈ E, ⟪whitneyS d L ς kc E f x, g x⟫_ℝ =
      ∑ x ∈ E, ⟪f x, whitneyS d L ς kc E g x⟫_ℝ := by
  simp_rw [whitneyS_eq_sum_kernel, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [whitneyKernel_comm]

lemma whitneyS_inner_eq_mean_proj_sq {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (E : Finset (Sites d L)) (f : Sites d L → H) :
    ∑ x ∈ E, ⟪f x, whitneyS d L ς kc E f x⟫_ℝ =
      ((dyadicShifts d kc).card : ℝ)⁻¹ *
        ∑ u ∈ dyadicShifts d kc, ∑ x ∈ E, ‖whitneyProj d L ς kc E u f x‖ ^ 2 := by
  unfold whitneyS
  simp_rw [real_inner_smul_right, inner_sum]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun u _ => whitneyProj_inner_self hL E u f

/-- **Lemma 9.1(a), `0 ≤ 𝒮 ≤ 1` on `ℓ²(E; H)`**: `𝒮` is positive semidefinite and bounded
above by the identity in the quadratic-form order on `ℓ²(E; H)`. -/
theorem lemma_9_1_a_bounds {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (E : Finset (Sites d L)) (f : Sites d L → H) :
    0 ≤ ∑ x ∈ E, ⟪f x, whitneyS d L ς kc E f x⟫_ℝ ∧
      ∑ x ∈ E, ⟪f x, whitneyS d L ς kc E f x⟫_ℝ ≤ ∑ x ∈ E, ‖f x‖ ^ 2 := by
  rw [whitneyS_inner_eq_mean_proj_sq hL E f]
  constructor
  · exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have hU_pos : (0 : ℝ) < ((dyadicShifts d kc).card : ℝ) := by
      exact_mod_cast dyadicShifts_card_pos d kc
    rw [inv_mul_le_iff₀ hU_pos]
    calc
      ∑ u ∈ dyadicShifts d kc, ∑ x ∈ E, ‖whitneyProj d L ς kc E u f x‖ ^ 2
        ≤ ∑ _u ∈ dyadicShifts d kc, ∑ x ∈ E, ‖f x‖ ^ 2 :=
          Finset.sum_le_sum fun u _ => whitneyProj_norm_sq_le hL E u f
      _ = ((dyadicShifts d kc).card : ℝ) * ∑ x ∈ E, ‖f x‖ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]

end Hilbert

section ComplexHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem whitneyS_inner_complex_symm (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L))
    (f g : Sites d L → H) :
    ∑ x ∈ E, ⟪whitneyS d L ς kc E f x, g x⟫_ℂ =
      ∑ x ∈ E, ⟪f x, whitneyS d L ς kc E g x⟫_ℂ := by
  have hsmul : ∀ (r : ℝ) (v : H), r • v = (r : ℂ) • v := fun r v =>
    ( Complex.coe_smul r v ).symm
  simp_rw [whitneyS_eq_sum_kernel, hsmul, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [whitneyKernel_comm]

end ComplexHilbert

/-! ### Cauchy--Schwarz difference bounds for Sections 9.2, 10, and 15 -/

private lemma sq_finset_sum_le_card_mul_sum_sq {α : Type*} (S : Finset α) (g : α → ℝ) :
    (∑ u ∈ S, g u) ^ 2 ≤ (S.card : ℝ) * ∑ u ∈ S, (g u) ^ 2 := by
  have hnonneg : 0 ≤ ∑ u ∈ S, ∑ v ∈ S, (g u - g v) ^ 2 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
  have hid : ∑ u ∈ S, ∑ v ∈ S, (g u - g v) ^ 2 =
      2 * ((S.card : ℝ) * (∑ u ∈ S, (g u) ^ 2) - (∑ u ∈ S, g u) ^ 2) := by
    have hinner : ∀ u ∈ S, ∑ v ∈ S, (g u - g v) ^ 2 =
        (S.card : ℝ) * (g u) ^ 2 - 2 * g u * (∑ v ∈ S, g v) + ∑ v ∈ S, (g v) ^ 2 := by
      intro u _
      have hc : ∑ v ∈ S, (g u - g v) ^ 2 =
          ∑ v ∈ S, ((g u) ^ 2 - 2 * g u * g v + (g v) ^ 2) :=
        Finset.sum_congr rfl fun v _ => by ring
      rw [hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : ∑ x ∈ S, 2 * g x = 2 * ∑ x ∈ S, g x := (Finset.mul_sum S g 2).symm
    rw [h2]
    ring
  linarith

/-- Pointwise Cauchy--Schwarz separation inequality for `(𝒮 f)(x) - (𝒮 f)(y)` across shifts. -/
theorem norm_whitneyS_sub_sq_le_sepProb {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (E : Finset (Sites d L)) (f : Sites d L → H) (x y : Sites d L) :
    ‖whitneyS d L ς kc E f x - whitneyS d L ς kc E f y‖ ^ 2 ≤
      sepProb d L ς kc E x y *
        (((dyadicShifts d kc).card : ℝ)⁻¹ *
          ∑ u ∈ sepShifts d L ς kc E x y,
            ‖whitneyProj d L ς kc E u f x - whitneyProj d L ς kc E u f y‖ ^ 2) := by
  have hdiff : whitneyS d L ς kc E f x - whitneyS d L ς kc E f y =
      ((dyadicShifts d kc).card : ℝ)⁻¹ •
        ∑ u ∈ sepShifts d L ς kc E x y,
          (whitneyProj d L ς kc E u f x - whitneyProj d L ς kc E u f y) := by
    unfold whitneyS
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot => ?_
    have hns : ¬ whitneySeparated d L ς kc E u x y := by
      intro hs
      exact hnot (Finset.mem_filter.mpr ⟨hu, hs⟩)
    rw [whitneyProj_eq_of_not_separated hL f hns, sub_self]
  have hU_pos : (0 : ℝ) < ((dyadicShifts d kc).card : ℝ) := by
    exact_mod_cast dyadicShifts_card_pos d kc
  have hnorm : ‖whitneyS d L ς kc E f x - whitneyS d L ς kc E f y‖ ≤
      ((dyadicShifts d kc).card : ℝ)⁻¹ *
        ∑ u ∈ sepShifts d L ς kc E x y,
          ‖whitneyProj d L ς kc E u f x - whitneyProj d L ς kc E u f y‖ := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  refine hsq.trans ?_
  rw [mul_pow]
  have hcs := sq_finset_sum_le_card_mul_sum_sq (sepShifts d L ς kc E x y)
    (fun u => ‖whitneyProj d L ς kc E u f x - whitneyProj d L ς kc E u f y‖)
  calc
    (((dyadicShifts d kc).card : ℝ)⁻¹) ^ 2 *
        (∑ u ∈ sepShifts d L ς kc E x y,
          ‖whitneyProj d L ς kc E u f x - whitneyProj d L ς kc E u f y‖) ^ 2
      ≤ (((dyadicShifts d kc).card : ℝ)⁻¹) ^ 2 *
          (((sepShifts d L ς kc E x y).card : ℝ) *
            ∑ u ∈ sepShifts d L ς kc E x y,
              ‖whitneyProj d L ς kc E u f x - whitneyProj d L ς kc E u f y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = sepProb d L ς kc E x y *
          (((dyadicShifts d kc).card : ℝ)⁻¹ *
            ∑ u ∈ sepShifts d L ς kc E x y,
              ‖whitneyProj d L ς kc E u f x - whitneyProj d L ς kc E u f y‖ ^ 2) := by
        unfold sepProb
        rw [div_eq_mul_inv]
        ring

omit [NeZero L] in
/-- Double-average inequality `‖f_W - f_{W'}‖² ≤ (|W| |W'|)⁻¹ ∑_{z ∈ W, z' ∈ W'} ‖f(z) - f(z')‖²`
used in Lemmas 9.2, 10.2, and 15.3. -/
theorem norm_cubeMean_sub_sq_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {W W' : Finset (Sites d L)} (hW : W.Nonempty) (hW' : W'.Nonempty)
    (f : Sites d L → H) :
    ‖cubeMean W f - cubeMean W' f‖ ^ 2 ≤
      ((W.card : ℝ) * (W'.card : ℝ))⁻¹ *
        ∑ z ∈ W, ∑ z' ∈ W', ‖f z - f z'‖ ^ 2 := by
  have hW_pos : (W.card : ℝ) ≠ 0 := by exact_mod_cast hW.card_pos.ne'
  have hW'_pos : (W'.card : ℝ) ≠ 0 := by exact_mod_cast hW'.card_pos.ne'
  have hid : cubeMean W f - cubeMean W' f =
      ((W.card : ℝ) * (W'.card : ℝ))⁻¹ • ∑ p ∈ W ×ˢ W', (f p.1 - f p.2) := by
    rw [Finset.sum_product]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [← Finset.smul_sum, smul_sub, smul_smul, smul_smul, mul_inv_rev]
    have h1 : (W'.card : ℝ)⁻¹ * (W.card : ℝ)⁻¹ * (W'.card : ℝ) = (W.card : ℝ)⁻¹ := by
      field_simp
    have h2 : (W'.card : ℝ)⁻¹ * (W.card : ℝ)⁻¹ * (W.card : ℝ) = (W'.card : ℝ)⁻¹ := by
      field_simp
    rw [h1, h2]
    rfl
  have hnorm : ‖cubeMean W f - cubeMean W' f‖ ≤
      ((W.card : ℝ) * (W'.card : ℝ))⁻¹ * ∑ p ∈ W ×ˢ W', ‖f p.1 - f p.2‖ := by
    rw [hid, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  refine hsq.trans ?_
  have hcs := sq_finset_sum_le_card_mul_sum_sq (W ×ˢ W') (fun p => ‖f p.1 - f p.2‖)
  rw [Finset.card_product, Nat.cast_mul] at hcs
  rw [mul_pow]
  calc
    (((W.card : ℝ) * (W'.card : ℝ))⁻¹) ^ 2 * (∑ p ∈ W ×ˢ W', ‖f p.1 - f p.2‖) ^ 2
      ≤ (((W.card : ℝ) * (W'.card : ℝ))⁻¹) ^ 2 *
          (((W.card : ℝ) * (W'.card : ℝ)) * ∑ p ∈ W ×ˢ W', ‖f p.1 - f p.2‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = ((W.card : ℝ) * (W'.card : ℝ))⁻¹ * ∑ z ∈ W, ∑ z' ∈ W', ‖f z - f z'‖ ^ 2 := by
        rw [Finset.sum_product]
        field_simp

/-- Nearest-neighbor bond difference bound for `𝒮 f` in terms of cube averages `f_W - f_{W'}`
(first step of Lemmas 9.2 and 10.2). -/
theorem norm_whitneyS_sub_sq_le_of_adj {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ς : ℝ} (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} (hI : Eᶜ.Nonempty)
    {x y : Sites d L} (hx : x ∈ E) (hy : y ∈ E)
    (hadj : (torusGraph d.toNat L).Adj x y) (f : Sites d L → H) :
    ‖whitneyS d L ς kc E f x - whitneyS d L ς kc E f y‖ ^ 2 ≤
      (4 / whitneyScale ς kc Eᶜ x) *
        (((dyadicShifts d kc).card : ℝ)⁻¹ *
          ∑ u ∈ sepShifts d L ς kc E x y,
            ‖cubeMean (whitneyCubeOf d L ς kc E u x) f -
              cubeMean (whitneyCubeOf d L ς kc E u y) f‖ ^ 2) := by
  refine (norm_whitneyS_sub_sq_le_sepProb hL E f x y).trans ?_
  have hprob := lemma_9_1_c hς₀ hς₁ hL hI hx hadj
  have hmean_nonneg : 0 ≤ ((dyadicShifts d kc).card : ℝ)⁻¹ *
      ∑ u ∈ sepShifts d L ς kc E x y,
        ‖whitneyProj d L ς kc E u f x - whitneyProj d L ς kc E u f y‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right hprob hmean_nonneg).trans (le_of_eq ?_)
  have hsum : ∑ u ∈ sepShifts d L ς kc E x y,
      ‖whitneyProj d L ς kc E u f x - whitneyProj d L ς kc E u f y‖ ^ 2 =
      ∑ u ∈ sepShifts d L ς kc E x y,
        ‖cubeMean (whitneyCubeOf d L ς kc E u x) f -
          cubeMean (whitneyCubeOf d L ς kc E u y) f‖ ^ 2 :=
    Finset.sum_congr rfl fun u _ => by
      rw [whitneyProj_eq_cubeMean_cubeOf hL f hx, whitneyProj_eq_cubeMean_cubeOf hL f hy]
  rw [hsum]

/-- Axis-displacement difference bound for `𝒮 f` in terms of cube averages `f_W - f_{W'}`
(first step of Lemma 15.3, Case 2). -/
theorem norm_whitneyS_sub_sq_le_of_axis {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ς : ℝ} (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} (hI : Eᶜ.Nonempty)
    {x : Sites d L} (hx : x ∈ E) (a : Fin d.toNat) (s : ℕ)
    (hy : x + Pi.single a (s : ZMod L) ∈ E) (f : Sites d L → H) :
    ‖whitneyS d L ς kc E f x - whitneyS d L ς kc E f (x + Pi.single a (s : ZMod L))‖ ^ 2 ≤
      (4 * (s : ℝ) / whitneyScale ς kc Eᶜ x) *
        (((dyadicShifts d kc).card : ℝ)⁻¹ *
          ∑ u ∈ sepShifts d L ς kc E x (x + Pi.single a (s : ZMod L)),
            ‖cubeMean (whitneyCubeOf d L ς kc E u x) f -
              cubeMean (whitneyCubeOf d L ς kc E u (x + Pi.single a (s : ZMod L))) f‖ ^ 2) := by
  have hprob := sepProb_axis_le hς₀ hς₁ hL hI hx a s
  set y : Sites d L := x + Pi.single a (s : ZMod L)
  have hyE : y ∈ E := hy
  refine (norm_whitneyS_sub_sq_le_sepProb hL E f x y).trans ?_
  have hmean_nonneg : 0 ≤ ((dyadicShifts d kc).card : ℝ)⁻¹ *
      ∑ u ∈ sepShifts d L ς kc E x y,
        ‖whitneyProj d L ς kc E u f x - whitneyProj d L ς kc E u f y‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right hprob hmean_nonneg).trans (le_of_eq ?_)
  have hsum : ∑ u ∈ sepShifts d L ς kc E x y,
      ‖whitneyProj d L ς kc E u f x - whitneyProj d L ς kc E u f y‖ ^ 2 =
      ∑ u ∈ sepShifts d L ς kc E x y,
        ‖cubeMean (whitneyCubeOf d L ς kc E u x) f -
          cubeMean (whitneyCubeOf d L ς kc E u y) f‖ ^ 2 :=
    Finset.sum_congr rfl fun u _ => by
      rw [whitneyProj_eq_cubeMean_cubeOf hL f hx, whitneyProj_eq_cubeMean_cubeOf hL f hyE]
  rw [hsum]

/-- Pointwise deviation `(𝒮 f)(x) - f(x)` expressed against the kernel of `𝒮`
(used in Lemma 15.3, Case 1). -/
theorem whitneyS_sub_self_eq {H : Type*} [AddCommGroup H] [Module ℝ H]
    {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} {x : Sites d L} (hx : x ∈ E) (f : Sites d L → H) :
    whitneyS d L ς kc E f x - f x =
      ∑ y ∈ E, whitneyKernel d L ς kc E x y • (f y - f x) := by
  have hfx : f x = ∑ y ∈ E, whitneyKernel d L ς kc E x y • f x := by
    rw [← Finset.sum_smul, sum_whitneyKernel_eq_one hL hx, one_smul]
  calc
    whitneyS d L ς kc E f x - f x
      = (∑ y ∈ E, whitneyKernel d L ς kc E x y • f y) -
          (∑ y ∈ E, whitneyKernel d L ς kc E x y • f x) := by
        rw [whitneyS_eq_sum_kernel, ← hfx]
    _ = ∑ y ∈ E, whitneyKernel d L ς kc E x y • (f y - f x) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ => (smul_sub _ _ _).symm

/-- Quadratic local-ball deviation bound `‖(𝒮 f)(x) - f(x)‖² ≤ 4^d b(x)^{-d} ∑_{|x-y| < b(x)} ‖f(y) - f(x)‖²`
(used in Lemma 15.3, Case 1). -/
theorem norm_whitneyS_sub_self_sq_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ς : ℝ} (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} (hI : Eᶜ.Nonempty) {x : Sites d L} (hx : x ∈ E)
    (f : Sites d L → H) :
    ‖whitneyS d L ς kc E f x - f x‖ ^ 2 ≤
      ((4 : ℝ) ^ d.toNat / (whitneyScale ς kc Eᶜ x) ^ d.toNat) *
        ∑ y ∈ E.filter (fun y => (torusMaxDist x y : ℝ) < whitneyScale ς kc Eᶜ x),
          ‖f y - f x‖ ^ 2 := by
  have hshift : whitneyS d L ς kc E f x - f x =
      whitneyS d L ς kc E (fun y => f y - f x) x := by
    rw [whitneyS_sub_self_eq hL hx f, whitneyS_eq_sum_kernel]
  rw [hshift]
  refine (norm_whitneyS_sq_le hL E (fun y => f y - f x) x).trans ?_
  rw [whitneyS_eq_sum_kernel, Finset.mul_sum]
  have hsupp : ∑ y ∈ E, whitneyKernel d L ς kc E x y • ‖f y - f x‖ ^ 2 =
      ∑ y ∈ E.filter (fun y => (torusMaxDist x y : ℝ) < whitneyScale ς kc Eᶜ x),
        whitneyKernel d L ς kc E x y * ‖f y - f x‖ ^ 2 := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun y => (torusMaxDist x y : ℝ) < whitneyScale ς kc Eᶜ x) E)]
    · exact Finset.sum_congr rfl fun _ _ => rfl
    · intro y hyE hnot
      have hge : whitneyScale ς kc Eᶜ x ≤ (torusMaxDist x y : ℝ) := by
        by_contra hlt
        exact hnot (Finset.mem_filter.mpr ⟨hyE, lt_of_not_ge hlt⟩)
      rw [whitneyKernel_eq_zero_of_dist_ge hL hI hge, zero_smul]
  rw [hsupp]
  exact Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_right (whitneyKernel_le hς₀ hς₁ hL hI x y) (sq_nonneg _)

end Operator

/-! ### Lemma 9.1(d): Deep-interior maximum cubes and exact convolution formula -/

section DeepInterior
variable {d : Dim} {L : ℕ} [NeZero L]

/-- The half-open integer box `[0, a)^d ∩ ℤ^d`. -/
def boxNonneg (d : Dim) (a : ℕ) : Finset (Fin d.toNat → ℤ) :=
  Fintype.piFinset fun _ : Fin d.toNat => Finset.Ico (0 : ℤ) (a : ℤ)

/-- The half-open integer box `(-a, 0]^d ∩ ℤ^d`. -/
def boxNonpos (d : Dim) (a : ℕ) : Finset (Fin d.toNat → ℤ) :=
  Fintype.piFinset fun _ : Fin d.toNat => Finset.Ioc (-(a : ℤ)) 0

/-- The discrete convolution kernel `a_c^{-2d} (1_{[0, a_c)^d} * 1_{(-a_c, 0]^d})`
with `a_c = 2^kc`, projected onto `Sites d L`. For `d = .d3`, `2 * d.toNat = 6`. -/
def whitneyConvKernel (d : Dim) (L kc : ℕ) (z : Sites d L) : ℝ :=
  (((2 ^ kc : ℕ) : ℝ) ^ (2 * d.toNat))⁻¹ *
    (((boxNonneg d (2 ^ kc) ×ˢ boxNonpos d (2 ^ kc)).filter
      fun p => shiftSite (L := L) (p.1 + p.2) = z).card : ℝ)

lemma gridCubeOf_kc_mem_whitneyCubes_of_admissible {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} {u : Fin d.toNat → ℤ} {x : Sites d L}
    (hadm : whitneyAdmissible ς E kc (gridCubeOf d L kc u x)) :
    gridCubeOf d L kc u x ∈ whitneyCubes d L ς kc E u := by
  have hA : gridCubeOf d L kc u x ∈ admissibleCubes d L ς kc E u :=
    mem_admissibleCubes_iff.mpr ⟨kc, le_rfl, gridCubeOf_mem_dyadicGrid kc u x, hadm⟩
  refine Finset.mem_filter.mpr ⟨hA, fun W' hW' hsub => ?_⟩
  obtain ⟨k', hk'le, hk'grid, _⟩ := mem_admissibleCubes_iff.mp hW'
  have hLk' : 2 ^ k' ∣ L := (Nat.pow_dvd_pow 2 hk'le).trans hL
  have hcard_le : W'.card ≤ (gridCubeOf d L kc u x).card := by
    rw [dyadicCube_card hLk' hk'grid,
      dyadicCube_card hL (gridCubeOf_mem_dyadicGrid kc u x)]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hk'le) _
  exact Finset.eq_of_subset_of_card_le hsub hcard_le

/-- **Lemma 9.1(d), Part 1**: If `a_c = 2^kc ≤ ς ζ R` and `r(x) ≥ 2 ζ R` (with `0 < ς ≤ 1`),
then at every site `y` within distance `(1 - ς) ζ R` of `x` (in particular at `y = x`),
the level-`kc` cube `gridCubeOf d L kc u y` belongs to `𝒲_u`, and every cube of `𝒲_u`
containing `y` has side `a_c = 2^kc`. -/
theorem gridCubeOf_kc_mem_whitneyCubes_of_dist {ς ζ R : ℝ}
    (hς₀ : 0 < ς) (_hς₁ : ς ≤ 1) {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (hac : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    {E : Finset (Sites d L)} {x y : Sites d L}
    (hr : 2 * ζ * R ≤ (torusDist Eᶜ x : ℝ))
    (hxy : (torusMaxDist x y : ℝ) ≤ (1 - ς) * ζ * R)
    (u : Fin d.toNat → ℤ) :
    gridCubeOf d L kc u y ∈ whitneyCubes d L ς kc E u := by
  apply gridCubeOf_kc_mem_whitneyCubes_of_admissible hL
  have hac1 : (1 : ℝ) ≤ ((2 ^ kc : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hςζR_pos : (1 : ℝ) ≤ ς * ζ * R := hac1.trans hac
  have hζR_pos : (1 : ℝ) ≤ ζ * R := by
    nlinarith
  have hqL : 2 ^ kc ≤ L := Nat.le_of_dvd (NeZero.pos L) hL
  have hdist_wz : ∀ w ∈ gridCubeOf d L kc u y, ∀ z ∈ Eᶜ,
      ζ * R ≤ (torusMaxDist w z : ℝ) := by
    intro w hw z hz
    have hyw_nat : torusMaxDist y w < 2 ^ kc :=
      torusMaxDist_lt_of_mem_cube (by positivity) hqL (self_mem_gridCubeOf kc u y) hw
    have hyw : (torusMaxDist y w : ℝ) ≤ ((2 ^ kc : ℕ) : ℝ) := by exact_mod_cast hyw_nat.le
    have htri : torusDist Eᶜ x ≤ torusMaxDist x y + torusMaxDist y w + torusMaxDist w z := by
      have h1 := torusDist_le_of_mem (x := x) hz
      have h2 := torusMaxDist_triangle x y z
      have h3 := torusMaxDist_triangle y w z
      omega
    have htri_real : (torusDist Eᶜ x : ℝ) ≤
        (torusMaxDist x y : ℝ) + (torusMaxDist y w : ℝ) + (torusMaxDist w z : ℝ) := by
      exact_mod_cast htri
    linarith
  refine ⟨fun w hw => ?_, Or.inr fun w hw z hz => ?_⟩
  · by_contra hwE
    have hwI : w ∈ Eᶜ := Finset.mem_compl.mpr hwE
    have h0 := hdist_wz w hw w hwI
    rw [torusMaxDist_self, Nat.cast_zero] at h0
    linarith
  · calc
      ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R := hac
      _ = ς * (ζ * R) := mul_assoc _ _ _
      _ ≤ ς * (torusMaxDist w z : ℝ) := mul_le_mul_of_nonneg_left (hdist_wz w hw z hz) hς₀.le

theorem whitney_cubeSide_eq_max_of_dist {ς ζ R : ℝ}
    (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (hac : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    {E : Finset (Sites d L)} {x y : Sites d L}
    (hr : 2 * ζ * R ≤ (torusDist Eᶜ x : ℝ))
    (hxy : (torusMaxDist x y : ℝ) ≤ (1 - ς) * ζ * R)
    {u : Fin d.toNat → ℤ} {W : Finset (Sites d L)}
    (hW : W ∈ whitneyCubes d L ς kc E u) (hyW : y ∈ W) :
    cubeSide d W = 2 ^ kc := by
  have hgrid_mem := gridCubeOf_kc_mem_whitneyCubes_of_dist hς₀ hς₁ hL hac hr hxy u
  have heq : W = gridCubeOf d L kc u y := by
    rw [← whitneyCubeOf_eq_of_mem hL hW hyW,
      whitneyCubeOf_eq_of_mem hL hgrid_mem (self_mem_gridCubeOf kc u y)]
  rw [heq]
  exact cubeSide_of_dyadicGrid hL (gridCubeOf_mem_dyadicGrid kc u y)

private lemma card_shifts_eq_conv_count {kc : ℕ} (hL : 2 ^ kc ∣ L) (x y : Sites d L) :
    ((dyadicShifts d kc).filter fun u => y ∈ gridCubeOf d L kc u x).card =
      ((boxNonneg d (2 ^ kc) ×ˢ boxNonpos d (2 ^ kc)).filter
        fun p => shiftSite (L := L) (p.1 + p.2) = x - y).card := by
  set ac : ℕ := 2 ^ kc
  have hac_pos : 0 < ac := by positivity
  have hac_le : ac ≤ L := Nat.le_of_dvd (NeZero.pos L) hL
  let cOf (u : Fin d.toNat → ℤ) : Sites d L :=
    cornerOf ac (x - shiftSite u) + shiftSite u
  let Φ (u : Fin d.toNat → ℤ) : (Fin d.toNat → ℤ) × (Fin d.toNat → ℤ) :=
    (fun i => ((x i - cOf u i).val : ℤ), fun i => -(((y i - cOf u i).val : ℤ)))
  let Ψ (p : (Fin d.toNat → ℤ) × (Fin d.toNat → ℤ)) : Fin d.toNat → ℤ :=
    fun i => (((x - shiftSite (L := L) p.1) i -
      cornerOf ac (x - shiftSite (L := L) p.1) i).val : ℤ)
  refine Finset.card_bij' (fun u _ => Φ u) (fun p _ => Ψ p) ?_ ?_ ?_ ?_
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huS, hy_mem⟩
    have hx_mem : x ∈ cube ac (cOf u) := self_mem_gridCubeOf kc u x
    have hy_cube : y ∈ cube ac (cOf u) := hy_mem
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Ico.mpr ⟨Nat.cast_nonneg _, ?_⟩
      dsimp only [Φ]
      exact_mod_cast (Finset.mem_filter.mp hx_mem).2 i
    · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Ioc.mpr ⟨?_, ?_⟩
      · have hlt : (((y i - cOf u i).val : ℤ)) < (ac : ℤ) := by
          exact_mod_cast (Finset.mem_filter.mp hy_cube).2 i
        dsimp only [Φ]
        linarith
      · have h0 : (0 : ℤ) ≤ (((y i - cOf u i).val : ℤ)) := Nat.cast_nonneg _
        dsimp only [Φ]
        linarith
    · funext i
      simp only [shiftSite, Φ, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_neg,
        Int.cast_natCast, ZMod.natCast_zmod_val]
      ring
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpP, hsum⟩
    rcases Finset.mem_product.mp hpP with ⟨hv₁, hv₂⟩
    set z : Sites d L := x - shiftSite p.1
    set a : Sites d L := cornerOf ac z
    have hz_mem : z ∈ cube ac a := mem_cube_cornerOf hac_pos z
    have huS : Ψ p ∈ dyadicShifts d kc := by
      refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Ico.mpr ⟨Nat.cast_nonneg _, ?_⟩
      dsimp only [Ψ]
      have hlt_ac : ((z i - a i).val : ℤ) < (ac : ℤ) := by
        exact_mod_cast (Finset.mem_filter.mp hz_mem).2 i
      exact hlt_ac
    have haz : a + shiftSite (L := L) (Ψ p) = z := by
      funext i
      simp only [Ψ, shiftSite, Pi.add_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
      change a i + (z i - a i) = z i
      abel
    have hx_sub_u : x - shiftSite (L := L) (Ψ p) = a + shiftSite (L := L) p.1 := by
      have hz_def : x = z + shiftSite (L := L) p.1 := by unfold z; abel
      rw [hz_def, ← haz]
      abel
    have hx_in_a : a + shiftSite (L := L) p.1 ∈ cube ac a := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      rcases Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hv₁ i) with ⟨h0, hlt⟩
      have hnat : (p.1 i).toNat < ac := (Int.toNat_lt h0).mpr hlt
      have hcast : (p.1 i : ZMod L) = (((p.1 i).toNat : ℕ) : ZMod L) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
      simp only [Pi.add_apply, add_sub_cancel_left, shiftSite, hcast]
      rw [ZMod.val_natCast_of_lt (hnat.trans_le hac_le)]
      exact hnat
    have hcorner_eq : cornerOf ac (x - shiftSite (L := L) (Ψ p)) = a := by
      rw [hx_sub_u]
      exact (eq_cornerOf_of_mem_cube hL (cornerOf_mem_corners z) hx_in_a).symm
    have hc_eq : cOf (Ψ p) = z := by
      dsimp only [cOf]
      rw [hcorner_eq, haz]
    refine Finset.mem_filter.mpr ⟨huS, ?_⟩
    change y ∈ cube ac (cOf (Ψ p))
    rw [hc_eq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
    have hy_sub_z : y i - z i = ((-p.2 i : ℤ) : ZMod L) := by
      have hxy_i : (p.1 i : ZMod L) + (p.2 i : ZMod L) = x i - y i := by
        simpa [shiftSite] using congrFun hsum i
      have hzi : z i = x i - (p.1 i : ZMod L) := rfl
      rw [hzi, Int.cast_neg]
      linear_combination hxy_i
    rcases Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hv₂ i) with ⟨hlo, hhi⟩
    have hneg0 : 0 ≤ -p.2 i := by linarith
    have hneglt : -p.2 i < (ac : ℤ) := by linarith
    have hnat : (-p.2 i).toNat < ac := (Int.toNat_lt hneg0).mpr hneglt
    have hcast : ((-p.2 i : ℤ) : ZMod L) = (((-p.2 i).toNat : ℕ) : ZMod L) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hneg0]
    rw [hy_sub_z, hcast, ZMod.val_natCast_of_lt (hnat.trans_le hac_le)]
    exact hnat
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huS, _⟩
    have hz_eq : x - shiftSite (L := L) (Φ u).1 = cOf u := by
      funext i
      simp only [Φ, shiftSite, Pi.sub_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
      ring
    set a := cornerOf ac (x - shiftSite u)
    have hc_in_a : cOf u ∈ cube ac a := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      rcases Finset.mem_Ico.mp (Fintype.mem_piFinset.mp huS i) with ⟨h0, hlt⟩
      have hnat : (u i).toNat < ac := (Int.toNat_lt h0).mpr hlt
      have hcast : (u i : ZMod L) = (((u i).toNat : ℕ) : ZMod L) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
      dsimp only [cOf, a]
      simp only [Pi.add_apply, add_sub_cancel_left, shiftSite, hcast]
      rw [ZMod.val_natCast_of_lt (hnat.trans_le hac_le)]
      exact hnat
    have hcorner_c : cornerOf ac (cOf u) = a :=
      (eq_cornerOf_of_mem_cube hL (cornerOf_mem_corners _) hc_in_a).symm
    funext i
    dsimp only [Ψ]
    rw [hz_eq, hcorner_c]
    rcases Finset.mem_Ico.mp (Fintype.mem_piFinset.mp huS i) with ⟨h0, hlt⟩
    have hnat : (u i).toNat < ac := (Int.toNat_lt h0).mpr hlt
    have hcast : (u i : ZMod L) = (((u i).toNat : ℕ) : ZMod L) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    dsimp only [cOf, a]
    simp only [Pi.add_apply, add_sub_cancel_left, shiftSite, hcast]
    rw [ZMod.val_natCast_of_lt (hnat.trans_le hac_le), Int.toNat_of_nonneg h0]
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpP, hsum⟩
    rcases Finset.mem_product.mp hpP with ⟨hv₁, hv₂⟩
    set z : Sites d L := x - shiftSite p.1
    set a : Sites d L := cornerOf ac z
    have haz : a + shiftSite (L := L) (Ψ p) = z := by
      funext i
      simp only [Ψ, shiftSite, Pi.add_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
      change a i + (z i - a i) = z i
      abel
    have hx_sub_u : x - shiftSite (L := L) (Ψ p) = a + shiftSite (L := L) p.1 := by
      have hz_def : x = z + shiftSite (L := L) p.1 := by unfold z; abel
      rw [hz_def, ← haz]
      abel
    have hx_in_a : a + shiftSite (L := L) p.1 ∈ cube ac a := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      rcases Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hv₁ i) with ⟨h0, hlt⟩
      have hnat : (p.1 i).toNat < ac := (Int.toNat_lt h0).mpr hlt
      have hcast : (p.1 i : ZMod L) = (((p.1 i).toNat : ℕ) : ZMod L) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
      simp only [Pi.add_apply, add_sub_cancel_left, shiftSite, hcast]
      rw [ZMod.val_natCast_of_lt (hnat.trans_le hac_le)]
      exact hnat
    have hcorner_eq : cornerOf ac (x - shiftSite (L := L) (Ψ p)) = a := by
      rw [hx_sub_u]
      exact (eq_cornerOf_of_mem_cube hL (cornerOf_mem_corners z) hx_in_a).symm
    have hc_eq : cOf (Ψ p) = z := by
      dsimp only [cOf]
      rw [hcorner_eq, haz]
    ext i
    · dsimp only [Φ]
      rw [hc_eq]
      rcases Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hv₁ i) with ⟨h0, hlt⟩
      have hnat : (p.1 i).toNat < ac := (Int.toNat_lt h0).mpr hlt
      have hcast : (p.1 i : ZMod L) = (((p.1 i).toNat : ℕ) : ZMod L) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
      have hxz : x i - z i = (p.1 i : ZMod L) := by
        change x i - (x i - (p.1 i : ZMod L)) = _
        ring
      rw [hxz, hcast, ZMod.val_natCast_of_lt (hnat.trans_le hac_le), Int.toNat_of_nonneg h0]
    · dsimp only [Φ]
      rw [hc_eq]
      rcases Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hv₂ i) with ⟨hlo, hhi⟩
      have hneg0 : 0 ≤ -p.2 i := by linarith
      have hneglt : -p.2 i < (ac : ℤ) := by linarith
      have hnat : (-p.2 i).toNat < ac := (Int.toNat_lt hneg0).mpr hneglt
      have hcast : ((-p.2 i : ℤ) : ZMod L) = (((-p.2 i).toNat : ℕ) : ZMod L) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hneg0]
      have hyz : y i - z i = ((-p.2 i : ℤ) : ZMod L) := by
        have hxy_i : (p.1 i : ZMod L) + (p.2 i : ZMod L) = x i - y i := by
          simpa [shiftSite] using congrFun hsum i
        have hzi : z i = x i - (p.1 i : ZMod L) := rfl
        rw [hzi, Int.cast_neg]
        linear_combination hxy_i
      rw [hyz, hcast, ZMod.val_natCast_of_lt (hnat.trans_le hac_le), Int.toNat_of_nonneg hneg0,
        neg_neg]

lemma whitneyKernel_eq_convKernel_of_all_kc {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {E : Finset (Sites d L)} {x : Sites d L}
    (hall : ∀ u ∈ dyadicShifts d kc, gridCubeOf d L kc u x ∈ whitneyCubes d L ς kc E u)
    (y : Sites d L) :
    whitneyKernel d L ς kc E x y = whitneyConvKernel d L kc (x - y) := by
  unfold whitneyKernel whitneyConvKernel
  have hproj : ∀ u ∈ dyadicShifts d kc, projKernel d L ς kc E u x y =
      if y ∈ gridCubeOf d L kc u x then (((2 ^ kc : ℕ) : ℝ) ^ d.toNat)⁻¹ else 0 := by
    intro u hu
    rw [projKernel_of_mem hL (hall u hu) (self_mem_gridCubeOf kc u x),
      dyadicCube_card hL (gridCubeOf_mem_dyadicGrid kc u x), Nat.cast_pow]
  rw [Finset.sum_congr rfl hproj, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    dyadicShifts_card, Nat.cast_pow, card_shifts_eq_conv_count hL x y]
  rw [two_mul, pow_add, mul_inv]
  ring

/-- **Lemma 9.1(d), kernel form**: for `a_c = 2^kc ≤ ς ζ R` and `r(x) ≥ 2 ζ R`,
`𝒮(x, y) = (a_c^{-2d} 1_{[0, a_c)^d} * 1_{(-a_c, 0]^d})(x - y)` (`2d = 6` in `d = 3`). -/
theorem lemma_9_1_d_kernel {ς ζ R : ℝ}
    (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (hac : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    {E : Finset (Sites d L)} {x : Sites d L}
    (hr : 2 * ζ * R ≤ (torusDist Eᶜ x : ℝ)) (y : Sites d L) :
    whitneyKernel d L ς kc E x y = whitneyConvKernel d L kc (x - y) := by
  apply whitneyKernel_eq_convKernel_of_all_kc hL
  intro u _
  have h0 : (torusMaxDist x x : ℝ) ≤ (1 - ς) * ζ * R := by
    rw [torusMaxDist_self, Nat.cast_zero, mul_assoc]
    have hac1 : (1 : ℝ) ≤ ((2 ^ kc : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have hζR : (0 : ℝ) ≤ ζ * R := by nlinarith
    exact mul_nonneg (by linarith) hζR
  exact gridCubeOf_kc_mem_whitneyCubes_of_dist hς₀ hς₁ hL hac hr h0 u

/-- **Lemma 9.1(d), operator convolution form**: for `a_c = 2^kc ≤ ς ζ R` and `r(x) ≥ 2 ζ R`,
`(𝒮 f)(x)` is the convolution of `f` with `whitneyConvKernel d L kc`. -/
theorem lemma_9_1_d {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {ς ζ R : ℝ} (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (hac : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    {E : Finset (Sites d L)} {x : Sites d L}
    (hr : 2 * ζ * R ≤ (torusDist Eᶜ x : ℝ)) (f : Sites d L → H) :
    whitneyS d L ς kc E f x =
      ∑ y : Sites d L, whitneyConvKernel d L kc (x - y) • f y := by
  rw [whitneyS_eq_sum_univ_kernel]
  exact Finset.sum_congr rfl fun y _ => by rw [lemma_9_1_d_kernel hς₀ hς₁ hL hac hr y]

/-- **Lemma 9.1(d), explicit double-box average form**: `(𝒮 f)(x)` equals
`a_c^{-2d} ∑_{v₁ ∈ [0, a_c)^d} ∑_{v₂ ∈ (-a_c, 0]^d} f(x - (v₁ + v₂))`. -/
theorem lemma_9_1_d_double_sum {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {ς ζ R : ℝ} (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (hac : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    {E : Finset (Sites d L)} {x : Sites d L}
    (hr : 2 * ζ * R ≤ (torusDist Eᶜ x : ℝ)) (f : Sites d L → H) :
    whitneyS d L ς kc E f x =
      (((2 ^ kc : ℕ) : ℝ) ^ (2 * d.toNat))⁻¹ •
        ∑ v₁ ∈ boxNonneg d (2 ^ kc), ∑ v₂ ∈ boxNonpos d (2 ^ kc),
          f (x - shiftSite (L := L) (v₁ + v₂)) := by
  rw [lemma_9_1_d hς₀ hς₁ hL hac hr f]
  unfold whitneyConvKernel
  let P := boxNonneg d (2 ^ kc) ×ˢ boxNonpos d (2 ^ kc)
  have hfiber : ∑ y : Sites d L,
      ((((2 ^ kc : ℕ) : ℝ) ^ (2 * d.toNat))⁻¹ *
        ((P.filter fun p => shiftSite (L := L) (p.1 + p.2) = x - y).card : ℝ)) • f y =
      (((2 ^ kc : ℕ) : ℝ) ^ (2 * d.toNat))⁻¹ •
        ∑ y : Sites d L, ∑ p ∈ P.filter (fun p => x - shiftSite (L := L) (p.1 + p.2) = y),
          f (x - shiftSite (L := L) (p.1 + p.2)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hfeq : P.filter (fun p => shiftSite (L := L) (p.1 + p.2) = x - y) =
        P.filter (fun p => x - shiftSite (L := L) (p.1 + p.2) = y) := by
      ext p
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      constructor <;> intro h <;> linear_combination -h
    rw [hfeq]
    have hinner : ∑ p ∈ P.filter (fun p => x - shiftSite (L := L) (p.1 + p.2) = y),
        f (x - shiftSite (L := L) (p.1 + p.2)) =
        ∑ _p ∈ P.filter (fun p => x - shiftSite (L := L) (p.1 + p.2) = y), f y :=
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [hinner, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [hfiber, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _),
    Finset.sum_product]

/-- Under aligned double divisibility `2 ^ (kc + 1) ∣ L` (`2 a_c ≤ L`), the integer
convolution offsets `p.1 + p.2 ∈ (-a_c, a_c)^d` do not wrap around the torus, so
`whitneyConvKernel d L kc (shiftSite w)` coincides with the unaliased `ℤ^d` convolution
`a_c^{-2d} (1_{[0, a_c)^d} * 1_{(-a_c, 0]^d})(w)` for every `w ∈ (-a_c, a_c)^d`. -/
theorem whitneyConvKernel_no_wrap {kc : ℕ} (hL : 2 ^ (kc + 1) ∣ L)
    {w : Fin d.toNat → ℤ} (hw : ∀ i, -(((2 ^ kc : ℕ) : ℤ)) < w i ∧ w i < ((2 ^ kc : ℕ) : ℤ)) :
    whitneyConvKernel d L kc (shiftSite (L := L) w) =
      (((2 ^ kc : ℕ) : ℝ) ^ (2 * d.toNat))⁻¹ *
        (((boxNonneg d (2 ^ kc) ×ˢ boxNonpos d (2 ^ kc)).filter
          fun p => p.1 + p.2 = w).card : ℝ) := by
  unfold whitneyConvKernel
  congr 2
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, and_congr_right_iff]
  rintro ⟨hv₁, hv₂⟩
  constructor
  · intro hshift
    funext i
    have h2L : 2 ^ (kc + 1) ≤ L := Nat.le_of_dvd (NeZero.pos L) hL
    have h2L_int : (2 : ℤ) * ((2 ^ kc : ℕ) : ℤ) ≤ (L : ℤ) := by
      have : 2 * 2 ^ kc ≤ L := by rw [← pow_succ']; exact h2L
      exact_mod_cast this
    rcases Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hv₁ i) with ⟨h1lo, h1hi⟩
    rcases Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hv₂ i) with ⟨h2lo, h2hi⟩
    have hwi := hw i
    have hcast_eq : (((p.1 i + p.2 i : ℤ)) : ZMod L) = ((w i : ℤ) : ZMod L) := by
      simpa [shiftSite] using congrFun hshift i
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hcast_eq
    obtain ⟨m, hm⟩ := hcast_eq
    have hlo_diff : -(L : ℤ) < w i - (p.1 i + p.2 i) := by linarith
    have hhi_diff : w i - (p.1 i + p.2 i) < (L : ℤ) := by linarith
    have hL_pos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast NeZero.pos L
    have hm0 : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm1 : m ≤ -1 := by omega
        nlinarith
      · have hm1 : 1 ≤ m := by omega
        nlinarith
    rw [hm0, mul_zero] at hm
    simp only [Pi.add_apply]
    linarith
  · intro heq
    rw [heq]

omit [NeZero L] in
lemma whitneyConvKernel_nonneg (kc : ℕ) (z : Sites d L) :
    0 ≤ whitneyConvKernel d L kc z := by
  unfold whitneyConvKernel
  positivity

lemma boxNonneg_card (d : Dim) (a : ℕ) : (boxNonneg d a).card = a ^ d.toNat := by
  unfold boxNonneg
  rw [Fintype.card_piFinset_const, Int.card_Ico, sub_zero, Int.toNat_natCast]

lemma boxNonpos_card (d : Dim) (a : ℕ) : (boxNonpos d a).card = a ^ d.toNat := by
  unfold boxNonpos
  rw [Fintype.card_piFinset_const, Int.card_Ioc, zero_sub, neg_neg, Int.toNat_natCast]

lemma sum_whitneyConvKernel_eq_one (kc : ℕ) :
    ∑ z : Sites d L, whitneyConvKernel d L kc z = 1 := by
  have aux : ∀ {α : Type} (S : Finset α) (g : α → Sites d L),
      (∑ z : Sites d L, ((S.filter fun p => g p = z).card : ℝ)) = (S.card : ℝ) := by
    intro α S g
    rw [← Nat.cast_sum]
    congr 1
    exact (Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.univ) (f := g)
      (fun _ _ => Finset.mem_univ _)).symm
  unfold whitneyConvKernel
  rw [← Finset.mul_sum]
  have hsum : (∑ i : Sites d L,
      (((boxNonneg d (2 ^ kc) ×ˢ boxNonpos d (2 ^ kc)).filter
        fun p => shiftSite (L := L) (p.1 + p.2) = i).card : ℝ)) =
      ((boxNonneg d (2 ^ kc) ×ˢ boxNonpos d (2 ^ kc)).card : ℝ) := by
    refine Eq.trans ?_ (aux (boxNonneg d (2 ^ kc) ×ˢ boxNonpos d (2 ^ kc))
      (fun p => shiftSite (L := L) (p.1 + p.2)))
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg Nat.cast (congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl))
  have hcard : (boxNonneg d (2 ^ kc) ×ˢ boxNonpos d (2 ^ kc)).card =
      (2 ^ kc) ^ (2 * d.toNat) := by
    rw [Finset.card_product, boxNonneg_card, boxNonpos_card, two_mul, pow_add]
  rw [hsum, hcard]
  push_cast
  field_simp

private lemma shiftSite_injOn_boxNonpos {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {v w : Fin d.toNat → ℤ} (hv : v ∈ boxNonpos d (2 ^ kc)) (hw : w ∈ boxNonpos d (2 ^ kc))
    (heq : shiftSite (L := L) v = shiftSite (L := L) w) : v = w := by
  have hac_le : 2 ^ kc ≤ L := Nat.le_of_dvd (NeZero.pos L) hL
  funext i
  rcases Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hv i) with ⟨hvlo, hvhi⟩
  rcases Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hw i) with ⟨hwlo, hwhi⟩
  have hv0 : 0 ≤ -v i := by linarith
  have hw0 : 0 ≤ -w i := by linarith
  have hvlt : (-v i).toNat < 2 ^ kc := (Int.toNat_lt hv0).mpr (by linarith)
  have hwlt : (-w i).toNat < 2 ^ kc := (Int.toNat_lt hw0).mpr (by linarith)
  have hneg_eq : ((-v i : ℤ) : ZMod L) = ((-w i : ℤ) : ZMod L) := by
    have hi : (v i : ZMod L) = (w i : ZMod L) := congrFun heq i
    simp [hi]
  have hv_cast : ((-v i : ℤ) : ZMod L) = (((-v i).toNat : ℕ) : ZMod L) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hv0]
  have hw_cast : ((-w i : ℤ) : ZMod L) = (((-w i).toNat : ℕ) : ZMod L) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hw0]
  rw [hv_cast, hw_cast] at hneg_eq
  have hval := congrArg ZMod.val hneg_eq
  rw [ZMod.val_natCast_of_lt (hvlt.trans_le hac_le),
    ZMod.val_natCast_of_lt (hwlt.trans_le hac_le)] at hval
  have hint : -v i = -w i := by
    rw [← Int.toNat_of_nonneg hv0, ← Int.toNat_of_nonneg hw0, hval]
  linarith

/-- Uniform amplitude bound `whitneyConvKernel d L kc z ≤ (2^kc)^{-d}` (used in Lemma 12.2). -/
theorem whitneyConvKernel_le {kc : ℕ} (hL : 2 ^ kc ∣ L) (z : Sites d L) :
    whitneyConvKernel d L kc z ≤ (((2 ^ kc : ℕ) : ℝ) ^ d.toNat)⁻¹ := by
  unfold whitneyConvKernel
  let P := boxNonneg d (2 ^ kc) ×ˢ boxNonpos d (2 ^ kc)
  have hcard : (P.filter fun p => shiftSite (L := L) (p.1 + p.2) = z).card ≤
      (2 ^ kc) ^ d.toNat := by
    rw [← boxNonneg_card d (2 ^ kc)]
    refine Finset.card_le_card_of_injOn Prod.fst
      (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1) ?_
    intro p₁ hp₁ p₂ hp₂ hfst
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁P, hs₁⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂P, hs₂⟩
    have hsnd_shift : shiftSite (L := L) p₁.2 = shiftSite (L := L) p₂.2 := by
      rw [shiftSite_add] at hs₁ hs₂
      rw [hfst] at hs₁
      exact add_left_cancel (hs₁.trans hs₂.symm)
    exact Prod.ext hfst (shiftSite_injOn_boxNonpos hL
      (Finset.mem_product.mp hp₁P).2 (Finset.mem_product.mp hp₂P).2 hsnd_shift)
  have hcard_real : (((P.filter fun p => shiftSite (L := L) (p.1 + p.2) = z).card : ℝ)) ≤
      ((2 ^ kc : ℕ) : ℝ) ^ d.toNat := by
    exact_mod_cast hcard
  calc
    (((2 ^ kc : ℕ) : ℝ) ^ (2 * d.toNat))⁻¹ *
        (((P.filter fun p => shiftSite (L := L) (p.1 + p.2) = z).card : ℝ))
      ≤ (((2 ^ kc : ℕ) : ℝ) ^ (2 * d.toNat))⁻¹ * (((2 ^ kc : ℕ) : ℝ) ^ d.toNat) :=
        mul_le_mul_of_nonneg_left hcard_real (by positivity)
    _ = (((2 ^ kc : ℕ) : ℝ) ^ d.toNat)⁻¹ := by
        have hpos : (((2 ^ kc : ℕ) : ℝ) ^ d.toNat) ≠ 0 := by positivity
        rw [two_mul, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ hpos, mul_one]

/-- Discrete gradient bound `|K(z + e_a) - K(z)| ≤ (2^kc)^{-(d + 1)}` for the deep-interior
convolution kernel `K = whitneyConvKernel d L kc` (used in Lemma 12.2). -/
theorem abs_whitneyConvKernel_sub_single_le {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (a : Fin d.toNat) (z : Sites d L) :
    |whitneyConvKernel d L kc (z + Pi.single a 1) - whitneyConvKernel d L kc z| ≤
      (((2 ^ kc : ℕ) : ℝ) ^ (d.toNat + 1))⁻¹ := by
  let ac : ℕ := 2 ^ kc
  let P := boxNonneg d ac ×ˢ boxNonpos d ac
  let A := P.filter fun p => shiftSite (L := L) (p.1 + p.2) = z
  let B := P.filter fun p => shiftSite (L := L) (p.1 + p.2) = z + Pi.single a 1
  let e_a : Fin d.toNat → ℤ := Pi.single a 1
  have hea_shift : shiftSite (L := L) e_a = Pi.single a (1 : ZMod L) := by
    funext i
    by_cases hia : i = a
    · subst hia; simp [shiftSite, e_a]
    · simp [shiftSite, e_a, Pi.single_eq_of_ne hia]
  have hslice : ∀ c : ℤ,
      ((boxNonneg d ac).filter fun v => v a = c).card ≤ ac ^ (d.toNat - 1) := by
    intro c
    let I0 : Finset ℤ := Finset.Ico (0 : ℤ) (ac : ℤ)
    have hsub : ((boxNonneg d ac).filter fun v => v a = c) ⊆
        Fintype.piFinset fun i : Fin d.toNat => if i = a then ({c} : Finset ℤ) else I0 := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvB, hva⟩
      refine Fintype.mem_piFinset.mpr fun i => ?_
      by_cases hia : i = a
      · subst hia; simp [hva]
      · simp [hia, Fintype.mem_piFinset.mp hvB i, I0]
    refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    simp only [↓reduceIte, Finset.card_singleton, one_mul]
    have hI0 : I0.card = ac := by
      unfold I0; rw [Int.card_Ico, sub_zero, Int.toNat_natCast]
    have hcongr : ∏ i ∈ Finset.univ.erase a, (if i = a then ({c} : Finset ℤ) else I0).card =
        ∏ _i ∈ Finset.univ.erase a, ac := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ a := Finset.ne_of_mem_erase hi
      simp [hne, hI0]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
  have hAB : A.card ≤ B.card + ac ^ (d.toNat - 1) := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := A) (p := fun p => p.1 a = (ac : ℤ) - 1)
    have h1 : (A.filter fun p => p.1 a = (ac : ℤ) - 1).card ≤ ac ^ (d.toNat - 1) := by
      refine (Finset.card_le_card_of_injOn Prod.fst
        (s := A.filter fun p => p.1 a = (ac : ℤ) - 1)
        (t := (boxNonneg d ac).filter fun v => v a = (ac : ℤ) - 1) ?_ ?_).trans
        (hslice ((ac : ℤ) - 1))
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpA, hpa⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hpA).1).1, hpa⟩
      · intro p₁ hp₁ p₂ hp₂ hfst
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1 with ⟨hp₁P, hs₁⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1 with ⟨hp₂P, hs₂⟩
        have hsnd : shiftSite (L := L) p₁.2 = shiftSite (L := L) p₂.2 := by
          rw [shiftSite_add] at hs₁ hs₂
          rw [hfst] at hs₁
          exact add_left_cancel (hs₁.trans hs₂.symm)
        exact Prod.ext hfst (shiftSite_injOn_boxNonpos hL
          (Finset.mem_product.mp hp₁P).2 (Finset.mem_product.mp hp₂P).2 hsnd)
    have h2 : (A.filter fun p => ¬ p.1 a = (ac : ℤ) - 1).card ≤ B.card := by
      refine Finset.card_le_card_of_injOn (fun p => (p.1 + e_a, p.2)) ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpA, hne⟩
        rcases Finset.mem_filter.mp hpA with ⟨hpP, hs⟩
        rcases Finset.mem_product.mp hpP with ⟨hv₁, hv₂⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, hv₂⟩, ?_⟩
        · refine Fintype.mem_piFinset.mpr fun i => ?_
          rcases Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hv₁ i) with ⟨h0, hlt⟩
          by_cases hia : i = a
          · subst hia
            simp only [Pi.add_apply, e_a, Pi.single_eq_same, Finset.mem_Ico]
            omega
          · simp [Pi.add_apply, e_a, Pi.single_eq_of_ne hia, h0, hlt]
        · dsimp only
          rw [add_right_comm, shiftSite_add, hs, hea_shift]
      · intro p₁ _ p₂ _ heq
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact Prod.ext (add_right_cancel h1) h2
    omega
  have hBA : B.card ≤ A.card + ac ^ (d.toNat - 1) := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := B) (p := fun p => p.1 a = 0)
    have h1 : (B.filter fun p => p.1 a = 0).card ≤ ac ^ (d.toNat - 1) := by
      refine (Finset.card_le_card_of_injOn Prod.fst
        (s := B.filter fun p => p.1 a = 0)
        (t := (boxNonneg d ac).filter fun v => v a = 0) ?_ ?_).trans (hslice 0)
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpB, hpa⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hpB).1).1, hpa⟩
      · intro p₁ hp₁ p₂ hp₂ hfst
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1 with ⟨hp₁P, hs₁⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1 with ⟨hp₂P, hs₂⟩
        have hsnd : shiftSite (L := L) p₁.2 = shiftSite (L := L) p₂.2 := by
          rw [shiftSite_add] at hs₁ hs₂
          rw [hfst] at hs₁
          exact add_left_cancel (hs₁.trans hs₂.symm)
        exact Prod.ext hfst (shiftSite_injOn_boxNonpos hL
          (Finset.mem_product.mp hp₁P).2 (Finset.mem_product.mp hp₂P).2 hsnd)
    have h2 : (B.filter fun p => ¬ p.1 a = 0).card ≤ A.card := by
      refine Finset.card_le_card_of_injOn (fun p => (p.1 - e_a, p.2)) ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpB, hne⟩
        rcases Finset.mem_filter.mp hpB with ⟨hpP, hs⟩
        rcases Finset.mem_product.mp hpP with ⟨hv₁, hv₂⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, hv₂⟩, ?_⟩
        · refine Fintype.mem_piFinset.mpr fun i => ?_
          rcases Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hv₁ i) with ⟨h0, hlt⟩
          by_cases hia : i = a
          · subst hia
            simp only [Pi.sub_apply, e_a, Pi.single_eq_same, Finset.mem_Ico]
            omega
          · simp [Pi.sub_apply, e_a, Pi.single_eq_of_ne hia, h0, hlt]
        · dsimp only
          have hsub_add : p.1 - e_a + p.2 = p.1 + p.2 - e_a := by abel
          rw [hsub_add, shiftSite_sub, hs, hea_shift, add_sub_cancel_right]
      · intro p₁ _ p₂ _ heq
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact Prod.ext (sub_left_injective h1) h2
    omega
  have habs_card : |(B.card : ℝ) - (A.card : ℝ)| ≤ ((ac : ℝ) ^ (d.toNat - 1)) := by
    have h1 : (A.card : ℝ) ≤ (B.card : ℝ) + ((ac : ℝ) ^ (d.toNat - 1)) := by exact_mod_cast hAB
    have h2 : (B.card : ℝ) ≤ (A.card : ℝ) + ((ac : ℝ) ^ (d.toNat - 1)) := by exact_mod_cast hBA
    rw [abs_le]
    constructor <;> linarith
  change |(((ac : ℝ) ^ (2 * d.toNat))⁻¹ * (B.card : ℝ)) -
      (((ac : ℝ) ^ (2 * d.toNat))⁻¹ * (A.card : ℝ))| ≤ (((ac : ℝ) ^ (d.toNat + 1))⁻¹)
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  calc
    (((ac : ℝ) ^ (2 * d.toNat))⁻¹) * |(B.card : ℝ) - (A.card : ℝ)|
      ≤ (((ac : ℝ) ^ (2 * d.toNat))⁻¹) * ((ac : ℝ) ^ (d.toNat - 1)) :=
        mul_le_mul_of_nonneg_left habs_card (by positivity)
    _ = (((ac : ℝ) ^ (d.toNat + 1))⁻¹) := by
        have hd1 : 1 ≤ d.toNat := dim_toNat_pos d
        have hexp : 2 * d.toNat = (d.toNat + 1) + (d.toNat - 1) := by omega
        have hpos : ((ac : ℝ) ^ (d.toNat - 1)) ≠ 0 := by
          have : (0 : ℝ) < (ac : ℝ) := by unfold ac; positivity
          positivity
        rw [hexp, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ hpos, mul_one]

end DeepInterior
end WeakExchange.Whitney
