-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.DyadicPathsCubes
import Mathlib

/-!
# Maximal aligned dyadic Whitney cubes on the periodic torus

This module defines the Whitney distance scale `whitneyScale`, the shifted aligned
dyadic admissible and maximal cube families `admissibleDyadicCubes` and
`maximalDyadicCubes` on `Sites d L` (Section 9.1), and the `WhitneyCubeFamily`
interface connecting Lemma 9.1 to Lemma 9.2. It also proves directly that on any
periodic torus with `2 ^ (kc + 1) ∣ L` and `0 ≤ ς ≤ 1 / 6`, the concrete maximal
cubes `maximalDyadicCubes d L kc ς E` averaged over `u ∈ cube (2 ^ kc) 0` satisfy
`WhitneyCubeFamily` with separation constant `C_sep = 8`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Paths

open HubbardCoexistence HubbardFerro HubbardSurface

/-! ## Whitney distance scale and `WhitneyCubeFamily` interface -/

section WhitneyInterface

/-- Periodic maximum-norm distance `r(x) = dist(x, I)` from `x` to a nonempty set `I`. -/
def torusDistToSet {d : Dim} {L : ℕ} [NeZero L] (I : Finset (Sites d L))
    (hI : I.Nonempty) (x : Sites d L) : ℕ :=
  I.inf' hI (torusMaxDist x)

lemma torusDistToSet_triangle {d : Dim} {L : ℕ} [NeZero L] (I : Finset (Sites d L))
    (hI : I.Nonempty) (x y : Sites d L) :
    torusDistToSet I hI y ≤ torusMaxDist x y + torusDistToSet I hI x := by
  obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' hI (torusMaxDist x)
  calc
    torusDistToSet I hI y ≤ torusMaxDist y p := Finset.inf'_le (torusMaxDist y) hp
    _ ≤ torusMaxDist y x + torusMaxDist x p := torusMaxDist_triangle y x p
    _ = torusMaxDist x y + torusDistToSet I hI x := by
        rw [torusMaxDist_comm y x, ← hpeq]
        rfl

/-- The Whitney scale `b(x) = max(1, min(ς r(x), 2^{k_c}))` of Section 9.1 on the torus
(equal to `2^{k_c}` when `I = Eᶜ` is empty). -/
def whitneyScale {d : Dim} {L : ℕ} [NeZero L] (kc : ℕ) (ς : ℝ)
    (E : Finset (Sites d L)) (x : Sites d L) : ℝ :=
  if hI : Eᶜ.Nonempty then
    max 1 (min (ς * (torusDistToSet Eᶜ hI x : ℝ)) ((2 ^ kc : ℕ) : ℝ))
  else
    ((2 ^ kc : ℕ) : ℝ)

lemma whitneyScale_ge_one {d : Dim} {L : ℕ} [NeZero L] (kc : ℕ) (ς : ℝ)
    (E : Finset (Sites d L)) (x : Sites d L) :
    1 ≤ whitneyScale kc ς E x := by
  unfold whitneyScale
  split
  · exact le_max_left _ _
  · exact_mod_cast Nat.one_le_two_pow

lemma whitneyScale_le_top {d : Dim} {L : ℕ} [NeZero L] (kc : ℕ) (ς : ℝ)
    (E : Finset (Sites d L)) (x : Sites d L) :
    whitneyScale kc ς E x ≤ ((2 ^ kc : ℕ) : ℝ) := by
  unfold whitneyScale
  split
  · have h1 : (1 : ℝ) ≤ ((2 ^ kc : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    exact max_le h1 (min_le_right _ _)
  · exact le_rfl

/-- `whitneyScale kc ς E` is `ς`-Lipschitz with respect to `torusMaxDist` whenever `0 ≤ ς`. -/
lemma whitneyScale_lipschitz {d : Dim} {L : ℕ} [NeZero L] (kc : ℕ) {ς : ℝ} (hς : 0 ≤ ς)
    (E : Finset (Sites d L)) (x y : Sites d L) :
    whitneyScale kc ς E y ≤ whitneyScale kc ς E x + ς * (torusMaxDist x y : ℝ) := by
  have hΔ : 0 ≤ ς * (torusMaxDist x y : ℝ) := mul_nonneg hς (Nat.cast_nonneg _)
  unfold whitneyScale
  by_cases hI : Eᶜ.Nonempty
  · simp only [hI, ↓reduceDIte]
    have htri : (torusDistToSet Eᶜ hI y : ℝ) ≤
        (torusMaxDist x y : ℝ) + (torusDistToSet Eᶜ hI x : ℝ) := by
      exact_mod_cast torusDistToSet_triangle Eᶜ hI x y
    have hmul := mul_le_mul_of_nonneg_left htri hς
    let M := max (1 : ℝ) (min (ς * (torusDistToSet Eᶜ hI x : ℝ)) ((2 ^ kc : ℕ) : ℝ))
    have hm_left : (1 : ℝ) ≤ M := le_max_left _ _
    have hm_right : min (ς * (torusDistToSet Eᶜ hI x : ℝ)) ((2 ^ kc : ℕ) : ℝ) ≤ M :=
      le_max_right _ _
    refine max_le (by linarith) ?_
    rcases le_total (ς * (torusDistToSet Eᶜ hI x : ℝ)) ((2 ^ kc : ℕ) : ℝ) with hle | hge
    · rw [min_eq_left hle] at hm_right
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right hge] at hm_right
      exact (min_le_right _ _).trans (by linarith)
  · simp only [hI, ↓reduceDIte]
    linarith

/-- Shifted aligned dyadic cubes `cube (2^k) (u + a)` for `0 ≤ k ≤ kc` and
`a ∈ corners d L (2^k)` that satisfy the Section 9.1 Whitney admissibility condition in `E`. -/
def admissibleDyadicCubes (d : Dim) (L kc : ℕ) [NeZero L] (ς : ℝ)
    (E : Finset (Sites d L)) (u : Sites d L) : Finset (Finset (Sites d L)) :=
  (Finset.range (kc + 1)).biUnion fun k =>
    ((corners d L (2 ^ k)).image fun a => cube (2 ^ k) (u + a)).filter fun W =>
      W ⊆ E ∧ (k = 0 ∨ ∀ x ∈ W, ∀ p ∉ E, ((2 ^ k : ℕ) : ℝ) ≤ ς * (torusMaxDist x p : ℝ))

/-- Maximal admissible shifted aligned dyadic cubes `𝒲_u` on `Sites d L` (Section 9.1). -/
def maximalDyadicCubes (d : Dim) (L kc : ℕ) [NeZero L] (ς : ℝ)
    (E : Finset (Sites d L)) (u : Sites d L) : Finset (Finset (Sites d L)) :=
  let adm := admissibleDyadicCubes d L kc ς E u
  adm.filter fun W => ∀ W' ∈ adm, W ⊆ W' → W = W'

/-- Exact geometric properties from Section 9.1 and Lemma 9.1 required by the path
estimate of Lemma 9.2 for a family `(𝒲 u)_{u ∈ U}` of cube partitions of `E ⊆ Sites d L`:
* each `𝒲 u` is a pairwise-disjoint cover of `E` by torus cubes `cube q w` (`1 ≤ q ≤ L`);
* cubes of side `q > 1` satisfy the Whitney distance condition `q ≤ ς dist(W, Eᶜ)` with
  `0 ≤ ς ≤ 1 / 6`;
* Lemma 9.1(b): every `W ∈ 𝒲 u` containing `x` has side in `[b(x) / 4, b(x)]`;
* `b` is `ς`-Lipschitz on `E` (satisfied automatically by `whitneyScale kc ς E`);
* Lemma 9.1(c): adjacent sites `(x, y)` in `E` lie in distinct cubes of `𝒲 u` for at most
  a fraction `C_sep / b(x)` of shifts `u ∈ U`. -/
structure WhitneyCubeFamily (d : Dim) (L : ℕ) [NeZero L]
    (E : Finset (Sites d L)) (b : Sites d L → ℝ) (ς C_sep : ℝ)
    {ι : Type*} (U : Finset ι) (𝒲 : ι → Finset (Finset (Sites d L))) : Prop where
  shifts_nonempty : U.Nonempty
  ς_nonneg : 0 ≤ ς
  ς_le : ς ≤ 1 / 6
  sep_nonneg : 0 ≤ C_sep
  subset_E : ∀ u ∈ U, ∀ W ∈ 𝒲 u, W ⊆ E
  pairwiseDisjoint : ∀ u ∈ U, (𝒲 u : Set (Finset (Sites d L))).PairwiseDisjoint id
  cover_E : ∀ u ∈ U, ∀ x ∈ E, ∃ W ∈ 𝒲 u, x ∈ W
  cube_data : ∀ u ∈ U, ∀ W ∈ 𝒲 u, ∃ q : ℕ, ∃ w : Sites d L,
    1 ≤ q ∧ q ≤ L ∧ W = cube q w ∧
    (1 < q → ∀ x ∈ W, ∀ p ∉ E, (q : ℝ) ≤ ς * (torusMaxDist x p : ℝ)) ∧
    (∀ x ∈ W, (1 / 4 : ℝ) * b x ≤ (q : ℝ) ∧ (q : ℝ) ≤ b x)
  scale_lipschitz : ∀ x ∈ E, ∀ y ∈ E, b y ≤ b x + ς * (torusMaxDist x y : ℝ)
  bond_sep_prob : ∀ e ∈ bonds d L E,
    ((U.filter fun u => ¬ ∃ W ∈ 𝒲 u, e.1 ∈ W ∧ e.2 ∈ W).card : ℝ) / (U.card : ℝ) ≤
      C_sep / b e.1

/-- Constructor for `WhitneyCubeFamily` specialized to aligned dyadic cubes `cube (2^k) (u + a)`
(`0 ≤ k ≤ kc`, `2 ^ kc ≤ L`) and the concrete Whitney scale `whitneyScale kc ς E`,
filling in `1 ≤ 2^k ≤ L` and `scale_lipschitz` automatically. -/
lemma WhitneyCubeFamily.of_alignedDyadic {d : Dim} {L kc : ℕ} [NeZero L]
    (hkcL : 2 ^ kc ≤ L) {E : Finset (Sites d L)} {ς C_sep : ℝ}
    (hς0 : 0 ≤ ς) (hς : ς ≤ 1 / 6) (hC : 0 ≤ C_sep)
    {U : Finset (Sites d L)} (hU : U.Nonempty)
    {𝒲 : Sites d L → Finset (Finset (Sites d L))}
    (hsub : ∀ u ∈ U, ∀ W ∈ 𝒲 u, W ⊆ E)
    (hdisj : ∀ u ∈ U, (𝒲 u : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (hcov : ∀ u ∈ U, ∀ x ∈ E, ∃ W ∈ 𝒲 u, x ∈ W)
    (hdyadic : ∀ u ∈ U, ∀ W ∈ 𝒲 u, ∃ k ≤ kc, ∃ a ∈ corners d L (2 ^ k),
      W = cube (2 ^ k) (u + a) ∧
      (0 < k → ∀ x ∈ W, ∀ p ∉ E, ((2 ^ k : ℕ) : ℝ) ≤ ς * (torusMaxDist x p : ℝ)) ∧
      (∀ x ∈ W, (1 / 4 : ℝ) * whitneyScale kc ς E x ≤ ((2 ^ k : ℕ) : ℝ) ∧
        ((2 ^ k : ℕ) : ℝ) ≤ whitneyScale kc ς E x))
    (hsep : ∀ e ∈ bonds d L E,
      ((U.filter fun u => ¬ ∃ W ∈ 𝒲 u, e.1 ∈ W ∧ e.2 ∈ W).card : ℝ) / (U.card : ℝ) ≤
        C_sep / whitneyScale kc ς E e.1) :
    WhitneyCubeFamily d L E (whitneyScale kc ς E) ς C_sep U 𝒲 where
  shifts_nonempty := hU
  ς_nonneg := hς0
  ς_le := hς
  sep_nonneg := hC
  subset_E := hsub
  pairwiseDisjoint := hdisj
  cover_E := hcov
  cube_data := by
    intro u hu W hW
    obtain ⟨k, hkle, a, _, rfl, hadm, hsc⟩ := hdyadic u hu W hW
    refine ⟨2 ^ k, u + a, Nat.one_le_two_pow,
      (Nat.pow_le_pow_right (by norm_num) hkle).trans hkcL, rfl, ?_, hsc⟩
    intro h1q
    have hkpos : 0 < k := by
      by_contra hk0
      simp [Nat.eq_zero_of_not_pos hk0] at h1q
    exact hadm hkpos
  scale_lipschitz := fun x _ y _ => whitneyScale_lipschitz kc hς0 E x y
  bond_sep_prob := hsep

end WhitneyInterface

/-! ## Verification of `WhitneyCubeFamily` for `maximalDyadicCubes` on the periodic torus -/

section MaximalVerification

private lemma dim_pos (d : Dim) : 1 ≤ d.toNat := by
  cases d <;> decide

/-- For any `q ∣ L` (`1 ≤ q`), every site `x` belongs to some shifted aligned cube
`cube q (u + a)` with `a ∈ corners d L q`. -/
lemma exists_aligned_corner {d : Dim} {L q : ℕ} [NeZero L] (hq1 : 1 ≤ q) (hqL : q ∣ L)
    (u x : Sites d L) :
    ∃ a ∈ corners d L q, x ∈ cube q (u + a) := by
  let a : Sites d L := fun j => ((((x j - u j).val / q) * q : ℕ) : ZMod L)
  have hq_le_L : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hqL
  refine ⟨a, ?_, ?_⟩
  · rw [corners, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    have hvL : (x j - u j).val < L := ZMod.val_lt _
    have hmL : ((x j - u j).val / q) * q < L :=
      (Nat.div_mul_le_self _ _).trans_lt hvL
    dsimp [a]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmL]
    exact dvd_mul_left q _
  · rw [cube, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    set v := (x j - u j).val
    set m := (v / q) * q
    have hm_le : m ≤ v := Nat.div_mul_le_self v q
    have hrem : v - m = v % q := by
      have hdiv := Nat.div_add_mod v q
      rw [mul_comm] at hdiv
      dsimp [m]
      omega
    have hrem_lt : v % q < q := Nat.mod_lt v hq1
    have hdiff : x j - (u + a) j = ((v - m : ℕ) : ZMod L) := by
      change x j - (u j + (m : ZMod L)) = ((v - m : ℕ) : ZMod L)
      rw [Nat.cast_sub hm_le, show (v : ZMod L) = x j - u j from ZMod.natCast_zmod_val _]
      ring
    rw [hdiff, ZMod.val_natCast, hrem, Nat.mod_eq_of_lt (hrem_lt.trans_le hq_le_L)]
    exact hrem_lt

/-- Two aligned torus cubes `cube q₁ (u + a₁)` and `cube q₂ (u + a₂)` with `q₁ ∣ q₂ ∣ L`
that share a site satisfy `cube q₁ (u + a₁) ⊆ cube q₂ (u + a₂)`. -/
lemma aligned_cube_subset_of_inter {d : Dim} {L q₁ q₂ : ℕ} [NeZero L]
    (_hq₁ : 1 ≤ q₁) (hdvd : q₁ ∣ q₂) (hq₂L : q₂ ∣ L)
    {u a₁ a₂ : Sites d L} (ha₁ : a₁ ∈ corners d L q₁) (ha₂ : a₂ ∈ corners d L q₂)
    {x : Sites d L} (hx₁ : x ∈ cube q₁ (u + a₁)) (hx₂ : x ∈ cube q₂ (u + a₂)) :
    cube q₁ (u + a₁) ⊆ cube q₂ (u + a₂) := by
  have hq₁L : q₁ ∣ L := hdvd.trans hq₂L
  have hq₂_le_L : q₂ ≤ L := Nat.le_of_dvd (NeZero.pos L) hq₂L
  intro y hy
  rw [cube, Finset.mem_filter] at hx₁ hx₂ hy ⊢
  refine ⟨Finset.mem_univ _, fun j => ?_⟩
  have hd1 : q₁ ∣ (a₁ j).val := (Finset.mem_filter.mp ha₁).2 j
  have hd2 : q₁ ∣ (a₂ j).val := hdvd.trans ((Finset.mem_filter.mp ha₂).2 j)
  have hdiff_dvd : q₁ ∣ (a₁ j - a₂ j).val := divides_difference hq₁L hd1 hd2
  set v := (a₁ j - a₂ j).val
  have hvL : v < L := ZMod.val_lt _
  obtain ⟨m, hm⟩ := hdiff_dvd
  obtain ⟨M, hM⟩ := hq₁L
  obtain ⟨N, hN⟩ := hdvd
  have hmM : m < M := by
    by_contra hge
    have : q₁ * M ≤ q₁ * m := Nat.mul_le_mul_left q₁ (not_lt.mp hge)
    omega
  have hvq₁_L : v + q₁ ≤ L := by
    calc v + q₁ = q₁ * (m + 1) := by rw [hm, Nat.mul_add, mul_one]
      _ ≤ q₁ * M := Nat.mul_le_mul_left q₁ hmM
      _ = L := hM.symm
  set r₁ := (x j - (u + a₁) j).val
  set r₂ := (x j - (u + a₂) j).val
  have hr₁ : r₁ < q₁ := hx₁.2 j
  have hr₂ : r₂ < q₂ := hx₂.2 j
  have hx_eq : x j - (u + a₂) j = (a₁ j - a₂ j) + (x j - (u + a₁) j) := by
    simp only [Pi.add_apply]; ring
  have hr₂_eq : r₂ = v + r₁ := by
    change (x j - (u + a₂) j).val = v + r₁
    rw [hx_eq, ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
  have hmN : m < N := by
    by_contra hge
    have : q₁ * N ≤ q₁ * m := Nat.mul_le_mul_left q₁ (not_lt.mp hge)
    omega
  have hvq₁_q₂ : v + q₁ ≤ q₂ := by
    calc v + q₁ = q₁ * (m + 1) := by rw [hm, Nat.mul_add, mul_one]
      _ ≤ q₁ * N := Nat.mul_le_mul_left q₁ hmN
      _ = q₂ := hN.symm
  set s₁ := (y j - (u + a₁) j).val
  have hs₁ : s₁ < q₁ := hy.2 j
  have hy_eq : y j - (u + a₂) j = (a₁ j - a₂ j) + (y j - (u + a₁) j) := by
    simp only [Pi.add_apply]; ring
  rw [hy_eq, ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
  omega

private lemma mem_admissibleDyadicCubes_iff {d : Dim} {L kc : ℕ} [NeZero L]
    {ς : ℝ} {E : Finset (Sites d L)} {u : Sites d L} {W : Finset (Sites d L)} :
    W ∈ admissibleDyadicCubes d L kc ς E u ↔
      ∃ k ≤ kc, ∃ a ∈ corners d L (2 ^ k),
        W = cube (2 ^ k) (u + a) ∧
        W ⊆ E ∧
        (k = 0 ∨ ∀ x ∈ W, ∀ p ∉ E, ((2 ^ k : ℕ) : ℝ) ≤ ς * (torusMaxDist x p : ℝ)) := by
  unfold admissibleDyadicCubes
  simp only [Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_filter,
    Finset.mem_image]
  constructor
  · rintro ⟨k, hk, ⟨a, ha, rfl⟩, hWE, hadm⟩
    exact ⟨k, hk, a, ha, rfl, hWE, hadm⟩
  · rintro ⟨k, hk, a, ha, rfl, hWE, hadm⟩
    exact ⟨k, hk, ⟨a, ha, rfl⟩, hWE, hadm⟩

private lemma dyadic_scale_eq_of_cube_eq {d : Dim} {L k₁ k₂ : ℕ} [NeZero L]
    (hk₁ : 2 ^ k₁ ≤ L) (hk₂ : 2 ^ k₂ ≤ L) {z₁ z₂ : Sites d L}
    (heq : cube (2 ^ k₁) z₁ = cube (2 ^ k₂) z₂) : k₁ = k₂ := by
  have hc := congrArg Finset.card heq
  rw [card_cube_eq hk₁, card_cube_eq hk₂] at hc
  have hD : 1 ≤ d.toNat := dim_pos d
  have hpow : 2 ^ k₁ = 2 ^ k₂ := by
    rcases lt_trichotomy (2 ^ k₁) (2 ^ k₂) with hlt | h | hgt
    · exact absurd hc (Nat.pow_lt_pow_left hlt (by omega)).ne
    · exact h
    · exact absurd hc.symm (Nat.pow_lt_pow_left hgt (by omega)).ne
  rcases lt_trichotomy k₁ k₂ with hlt | h | hgt
  · exact absurd hpow (Nat.pow_lt_pow_right (by norm_num) hlt).ne
  · exact h
  · exact absurd hpow.symm (Nat.pow_lt_pow_right (by norm_num) hgt).ne

/-- Every maximal admissible dyadic cube is contained in `E`, has dyadic form `cube (2^k) (u + a)`,
satisfies Whitney admissibility, and satisfies Lemma 9.1(b) with `whitneyScale kc ς E`. -/
lemma maximalDyadicCubes_data {d : Dim} {L kc : ℕ} [NeZero L]
    (hL_dvd : 2 ^ (kc + 1) ∣ L) {ς : ℝ} (hς0 : 0 ≤ ς) (hς6 : ς ≤ 1 / 6)
    (E : Finset (Sites d L)) (u : Sites d L) {W : Finset (Sites d L)}
    (hW : W ∈ maximalDyadicCubes d L kc ς E u) :
    ∃ k ≤ kc, ∃ a ∈ corners d L (2 ^ k),
      W = cube (2 ^ k) (u + a) ∧
      W ⊆ E ∧
      (0 < k → ∀ x ∈ W, ∀ p ∉ E, ((2 ^ k : ℕ) : ℝ) ≤ ς * (torusMaxDist x p : ℝ)) ∧
      (∀ x ∈ W, (1 / 4 : ℝ) * whitneyScale kc ς E x ≤ ((2 ^ k : ℕ) : ℝ) ∧
        ((2 ^ k : ℕ) : ℝ) ≤ whitneyScale kc ς E x) := by
  have h2kc1_le : 2 ^ (kc + 1) ≤ L := Nat.le_of_dvd (NeZero.pos L) hL_dvd
  have hkcL : 2 ^ kc ≤ L := (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ kc)).trans h2kc1_le
  obtain ⟨hW_adm, hW_max⟩ := Finset.mem_filter.mp hW
  obtain ⟨k, hkle, a, ha, hWeq, hWE, hadm⟩ := mem_admissibleDyadicCubes_iff.mp hW_adm
  have hadm_pos : 0 < k → ∀ x ∈ W, ∀ p ∉ E, ((2 ^ k : ℕ) : ℝ) ≤ ς * (torusMaxDist x p : ℝ) :=
    fun hkpos => hadm.resolve_left hkpos.ne'
  refine ⟨k, hkle, a, ha, hWeq, hWE, hadm_pos, ?_⟩
  intro x hxW
  constructor
  · -- Lower bound `(1 / 4) * whitneyScale ≤ 2^k` (maximality of `W`)
    by_cases hkkc : k = kc
    · subst hkkc
      have htop := whitneyScale_le_top k ς E x
      have hpos : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · have hk_lt : k < kc := lt_of_le_of_ne hkle hkkc
      have hk1_le : k + 1 ≤ kc := Nat.succ_le_of_lt hk_lt
      have hdvd_k1 : 2 ^ (k + 1) ∣ L :=
        (Nat.pow_dvd_pow 2 (hk1_le.trans (Nat.le_succ kc))).trans hL_dvd
      obtain ⟨a', ha', hxW'⟩ := exists_aligned_corner (q := 2 ^ (k + 1))
        Nat.one_le_two_pow hdvd_k1 u x
      let W' := cube (2 ^ (k + 1)) (u + a')
      have hsub_WW' : W ⊆ W' := by
        rw [hWeq]
        exact aligned_cube_subset_of_inter Nat.one_le_two_pow
          (Nat.pow_dvd_pow 2 (Nat.le_succ k)) hdvd_k1 ha ha' (hWeq ▸ hxW) hxW'
      have hne_WW' : W ≠ W' := by
        intro heq
        have hkL : 2 ^ k ≤ L := (Nat.pow_le_pow_right (by norm_num) hkle).trans hkcL
        have hk1L : 2 ^ (k + 1) ≤ L := (Nat.pow_le_pow_right (by norm_num) hk1_le).trans hkcL
        have hk_eq := dyadic_scale_eq_of_cube_eq hkL hk1L (hWeq.symm.trans heq)
        omega
      have hnot_adm : W' ∉ admissibleDyadicCubes d L kc ς E u :=
        fun h' => hne_WW' (hW_max W' h' hsub_WW')
      have hI : Eᶜ.Nonempty := by
        by_contra hI_empty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hI_empty
        apply hnot_adm
        refine mem_admissibleDyadicCubes_iff.mpr ⟨k + 1, hk1_le, a', ha', rfl, ?_, Or.inr ?_⟩
        · rw [hI_empty]; exact Finset.subset_univ _
        · intro _ _ p hp; rw [hI_empty] at hp; exact absurd (Finset.mem_univ p) hp
      have h1_le_2k : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      suffices hrx : (1 / 4 : ℝ) * (ς * (torusDistToSet Eᶜ hI x : ℝ)) ≤ ((2 ^ k : ℕ) : ℝ) by
        unfold whitneyScale
        simp only [hI, ↓reduceDIte]
        have hmin := min_le_left (ς * (torusDistToSet Eᶜ hI x : ℝ)) ((2 ^ kc : ℕ) : ℝ)
        have hmax : max (1 : ℝ) (min (ς * (torusDistToSet Eᶜ hI x : ℝ)) ((2 ^ kc : ℕ) : ℝ)) ≤
            4 * ((2 ^ k : ℕ) : ℝ) := max_le (by linarith) (by linarith)
        linarith
      by_cases hW'E : W' ⊆ E
      · have hfail : ¬ ∀ y ∈ W', ∀ p ∉ E, ((2 ^ (k + 1) : ℕ) : ℝ) ≤ ς * (torusMaxDist y p : ℝ) :=
          fun hok => hnot_adm (mem_admissibleDyadicCubes_iff.mpr
            ⟨k + 1, hk1_le, a', ha', rfl, hW'E, Or.inr hok⟩)
        have hex : ∃ y ∈ W', ∃ p, p ∉ E ∧ ς * (torusMaxDist y p : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by
          by_contra hall
          apply hfail
          intro y hy p hp
          by_contra hlt
          exact hall ⟨y, hy, p, hp, not_le.mp hlt⟩
        obtain ⟨y, hyW', p, hpnotE, hlt_yp⟩ := hex
        have hpI : p ∈ Eᶜ := Finset.mem_compl.mpr hpnotE
        have hrx_le : torusDistToSet Eᶜ hI x ≤ 2 ^ (k + 1) + torusMaxDist y p := by
          have h1 : torusDistToSet Eᶜ hI x ≤ torusMaxDist x p :=
            Finset.inf'_le (torusMaxDist x) hpI
          have h2 : torusMaxDist x y ≤ 2 ^ (k + 1) - 1 :=
            torusMaxDist_le_of_mem_cube Nat.one_le_two_pow hxW' hyW'
          have h3 := torusMaxDist_triangle x y p
          omega
        have hrx_real : (torusDistToSet Eᶜ hI x : ℝ) ≤
            ((2 ^ (k + 1) : ℕ) : ℝ) + (torusMaxDist y p : ℝ) := by exact_mod_cast hrx_le
        have h2k1 : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
          rw [pow_succ]; push_cast; ring
        have hmul := mul_le_mul_of_nonneg_left hrx_real hς0
        nlinarith
      · obtain ⟨p, hpW', hpnotE⟩ := Finset.not_subset.mp hW'E
        have hpI : p ∈ Eᶜ := Finset.mem_compl.mpr hpnotE
        have hrx_le : torusDistToSet Eᶜ hI x ≤ 2 ^ (k + 1) := by
          have h1 : torusDistToSet Eᶜ hI x ≤ torusMaxDist x p :=
            Finset.inf'_le (torusMaxDist x) hpI
          have h2 : torusMaxDist x p ≤ 2 ^ (k + 1) - 1 :=
            torusMaxDist_le_of_mem_cube Nat.one_le_two_pow hxW' hpW'
          omega
        have hrx_real : (torusDistToSet Eᶜ hI x : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
          have hc : (torusDistToSet Eᶜ hI x : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
            exact_mod_cast hrx_le
          rwa [pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_comm] at hc
        nlinarith
  · -- Upper bound `2^k ≤ whitneyScale`
    unfold whitneyScale
    by_cases hI : Eᶜ.Nonempty
    · simp only [hI, ↓reduceDIte]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        obtain ⟨p, hpI, hpeq⟩ := Finset.exists_mem_eq_inf' hI (torusMaxDist x)
        have hpnotE : p ∉ E := Finset.mem_compl.mp hpI
        have hadm_p := hadm_pos hkpos x hxW p hpnotE
        have hpeq_r : (torusMaxDist x p : ℝ) = (torusDistToSet Eᶜ hI x : ℝ) := by
          unfold torusDistToSet; exact_mod_cast hpeq.symm
        rw [hpeq_r] at hadm_p
        have hkle_r : ((2 ^ k : ℕ) : ℝ) ≤ ((2 ^ kc : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) hkle
        exact (le_min hadm_p hkle_r).trans (le_max_right _ _)
    · simp only [hI, ↓reduceDIte]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hkle

lemma maximalDyadicCubes_pairwiseDisjoint {d : Dim} {L kc : ℕ} [NeZero L]
    (hL_dvd : 2 ^ (kc + 1) ∣ L) (ς : ℝ) (E : Finset (Sites d L)) (u : Sites d L) :
    (maximalDyadicCubes d L kc ς E u : Set (Finset (Sites d L))).PairwiseDisjoint id := by
  intro W₁ hW₁ W₂ hW₂ hne
  obtain ⟨h1_adm, h1_max⟩ := Finset.mem_filter.mp hW₁
  obtain ⟨h2_adm, h2_max⟩ := Finset.mem_filter.mp hW₂
  obtain ⟨k₁, hk₁, a₁, ha₁, hW₁_eq, _, _⟩ := mem_admissibleDyadicCubes_iff.mp h1_adm
  obtain ⟨k₂, hk₂, a₂, ha₂, hW₂_eq, _, _⟩ := mem_admissibleDyadicCubes_iff.mp h2_adm
  by_contra hnot_disj
  obtain ⟨x, hx₁, hx₂⟩ := Finset.not_disjoint_iff.mp hnot_disj
  rcases le_total k₁ k₂ with h12 | h21
  · have hdvd2 : 2 ^ k₂ ∣ L :=
      (Nat.pow_dvd_pow 2 (hk₂.trans (Nat.le_succ kc))).trans hL_dvd
    have hsub : W₁ ⊆ W₂ := by
      rw [hW₁_eq, hW₂_eq]
      exact aligned_cube_subset_of_inter Nat.one_le_two_pow (Nat.pow_dvd_pow 2 h12) hdvd2
        ha₁ ha₂ (hW₁_eq ▸ hx₁) (hW₂_eq ▸ hx₂)
    exact hne (h1_max W₂ h2_adm hsub)
  · have hdvd1 : 2 ^ k₁ ∣ L :=
      (Nat.pow_dvd_pow 2 (hk₁.trans (Nat.le_succ kc))).trans hL_dvd
    have hsub : W₂ ⊆ W₁ := by
      rw [hW₁_eq, hW₂_eq]
      exact aligned_cube_subset_of_inter Nat.one_le_two_pow (Nat.pow_dvd_pow 2 h21) hdvd1
        ha₂ ha₁ (hW₂_eq ▸ hx₂) (hW₁_eq ▸ hx₁)
    exact hne (h2_max W₁ h1_adm hsub).symm

lemma maximalDyadicCubes_cover {d : Dim} {L kc : ℕ} [NeZero L]
    (ς : ℝ) (E : Finset (Sites d L)) (u : Sites d L) {x : Sites d L} (hx : x ∈ E) :
    ∃ W ∈ maximalDyadicCubes d L kc ς E u, x ∈ W := by
  obtain ⟨a₀, ha₀, hx₀⟩ := exists_aligned_corner (d := d) (L := L) (q := 1) le_rfl (one_dvd L) u x
  let W₀ := cube (2 ^ 0) (u + a₀)
  have hxW₀ : x ∈ W₀ := by simpa [W₀] using hx₀
  have hW₀_sing : W₀ = {x} := by
    have h1 : W₀ = {u + a₀} := by simp [W₀, cube_one]
    rw [h1] at hxW₀ ⊢
    rw [Finset.mem_singleton.mp hxW₀]
  have hW₀_adm : W₀ ∈ admissibleDyadicCubes d L kc ς E u :=
    mem_admissibleDyadicCubes_iff.mpr
      ⟨0, Nat.zero_le kc, a₀, by simpa using ha₀, rfl,
        hW₀_sing ▸ Finset.singleton_subset_iff.mpr hx, Or.inl rfl⟩
  obtain ⟨W, hW₀W, hWmax⟩ :=
    Finset.exists_le_maximal (admissibleDyadicCubes d L kc ς E u) hW₀_adm
  refine ⟨W, Finset.mem_filter.mpr ⟨hWmax.1, fun W' hW' hWW' =>
    Finset.Subset.antisymm hWW' (hWmax.2 hW' hWW')⟩, hW₀W hxW₀⟩

/-- Number of shifts `u_j ∈ interval1D Q 0` satisfying `q ∣ (c - u_j).val` is at most `Q / q`
when `1 ≤ q`, `q ∣ Q`, and `Q ≤ L`. -/
private lemma card_interval1D_dvd_sub_le {L Q q : ℕ} [NeZero L]
    (hq1 : 1 ≤ q) (hqQ : q ∣ Q) (hQL : Q ≤ L) (hqL : q ∣ L) (c : ZMod L) :
    ((interval1D Q (0 : ZMod L)).filter fun u_j => q ∣ (c - u_j).val).card ≤ Q / q := by
  let r := c.val % q
  have hr_lt : r < q := Nat.mod_lt c.val hq1
  have hsub : ((interval1D Q (0 : ZMod L)).filter fun u_j => q ∣ (c - u_j).val) ⊆
      (Finset.range (Q / q)).image fun m : ℕ => ((q * m + r : ℕ) : ZMod L) := by
    intro u_j hu
    obtain ⟨huQ, hdvd⟩ := Finset.mem_filter.mp hu
    have hu_lt_Q : u_j.val < Q := by simpa using (mem_interval1D_iff hQL).mp huQ
    have hsum : (c - u_j) + u_j = c := sub_add_cancel c u_j
    have hval_sum : c.val = ((c - u_j).val + u_j.val) % L := by
      conv_lhs => rw [← hsum]
      rw [ZMod.val_add]
    have hmod_eq : u_j.val % q = r := by
      dsimp [r]
      rw [hval_sum, Nat.mod_mod_of_dvd _ hqL, Nat.add_mod,
        Nat.dvd_iff_mod_eq_zero.mp hdvd, zero_add, Nat.mod_mod]
    let m := u_j.val / q
    have hdecomp : q * m + r = u_j.val := by
      rw [← hmod_eq]; exact Nat.div_add_mod u_j.val q
    have hm_lt : m < Q / q := by
      obtain ⟨N, hQN⟩ := hqQ
      have hQN_div : Q / q = N := by
        rw [hQN, Nat.mul_div_right N hq1]
      rw [hQN_div]
      by_contra hge
      have : q * N ≤ q * m := Nat.mul_le_mul_left q (not_lt.mp hge)
      omega
    refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm_lt, ?_⟩
    rw [hdecomp, ZMod.natCast_zmod_val]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Lemma 9.1(c) for `maximalDyadicCubes d L kc ς E` over `U = cube (2 ^ kc) 0` with explicit
constant `C_sep = 8`. -/
lemma maximalDyadicCubes_bond_sep_prob {d : Dim} {L kc : ℕ} [NeZero L]
    (hL_dvd : 2 ^ (kc + 1) ∣ L) {ς : ℝ} (hς0 : 0 ≤ ς) (hς6 : ς ≤ 1 / 6)
    (E : Finset (Sites d L)) {e : Sites d L × Sites d L} (he : e ∈ bonds d L E) :
    let U := cube (2 ^ kc) (0 : Sites d L)
    let 𝒲 := maximalDyadicCubes d L kc ς E
    ((U.filter fun u => ¬ ∃ W ∈ 𝒲 u, e.1 ∈ W ∧ e.2 ∈ W).card : ℝ) / (U.card : ℝ) ≤
      8 / whitneyScale kc ς E e.1 := by
  intro U 𝒲
  rcases e with ⟨x, y⟩
  obtain ⟨hxyE, hadj⟩ := Finset.mem_filter.mp he
  obtain ⟨hxE, _⟩ := Finset.mem_product.mp hxyE
  dsimp only at hxE hadj ⊢
  let Q := 2 ^ kc
  have h2kc1_le : 2 ^ (kc + 1) ≤ L := Nat.le_of_dvd (NeZero.pos L) hL_dvd
  have hQL : Q ≤ L := (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ kc)).trans h2kc1_le
  have hU_card : U.card = Q ^ d.toNat := card_cube_eq hQL 0
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
    rw [hU_card]; exact_mod_cast Nat.pow_pos (Nat.two_pow_pos kc)
  have hbx_pos : 0 < whitneyScale kc ς E x :=
    lt_of_lt_of_le zero_lt_one (whitneyScale_ge_one kc ς E x)
  obtain ⟨_, j₀, hstep⟩ := hadj
  let c (k : ℕ) : ZMod L :=
    if y = x + Pi.single j₀ 1 then x j₀ - ((2 ^ k - 1 : ℕ) : ZMod L) else x j₀
  let K_set : Finset ℕ :=
    (Finset.range (kc + 1)).filter fun k =>
      (1 / 4 : ℝ) * whitneyScale kc ς E x ≤ ((2 ^ k : ℕ) : ℝ)
  let badShifts (k : ℕ) : Finset (Sites d L) :=
    U.filter fun u => (2 ^ k) ∣ (c k - u j₀).val
  have hsub_sep : (U.filter fun u => ¬ ∃ W ∈ 𝒲 u, x ∈ W ∧ y ∈ W) ⊆
      K_set.biUnion badShifts := by
    intro u hu
    obtain ⟨huU, hnot_same⟩ := Finset.mem_filter.mp hu
    obtain ⟨W, hWu, hxW⟩ := maximalDyadicCubes_cover ς E u hxE
    have hy_notW : y ∉ W := fun hyW => hnot_same ⟨W, hWu, hxW, hyW⟩
    obtain ⟨k, hkle, a, ha, hWeq, _, _, hsc⟩ :=
      maximalDyadicCubes_data hL_dvd hς0 hς6 E u hWu
    have hk_K : k ∈ K_set := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkle), (hsc x hxW).1⟩
    refine Finset.mem_biUnion.mpr ⟨k, hk_K, Finset.mem_filter.mpr ⟨huU, ?_⟩⟩
    have h2k_lt_L : 2 ^ k < L := by
      have h1 : 2 ^ k ≤ 2 ^ kc := Nat.pow_le_pow_right (by norm_num) hkle
      have h2 : 2 ^ (kc + 1) = 2 ^ kc * 2 := pow_succ _ _
      have h3 : 1 ≤ 2 ^ kc := Nat.one_le_two_pow
      omega
    have hx_cube : ∀ i, (x i - (u + a) i).val < 2 ^ k :=
      (Finset.mem_filter.mp (hWeq ▸ hxW)).2
    have ha_dvd : (2 ^ k) ∣ (a j₀).val := (Finset.mem_filter.mp ha).2 j₀
    by_cases hplus : y = x + Pi.single j₀ 1
    · have hval_eq : (x j₀ - (u + a) j₀).val = 2 ^ k - 1 := by
        by_contra hne
        have hlt1 := hx_cube j₀
        have hlt2 : (x j₀ - (u + a) j₀).val + 1 < 2 ^ k := by omega
        apply hy_notW
        rw [hWeq, cube, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i => ?_⟩
        by_cases hij : i = j₀
        · subst hij
          have h1 : y i - (u + a) i = (((x i - (u + a) i).val + 1 : ℕ) : ZMod L) := by
            rw [hplus, Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one,
              ZMod.natCast_zmod_val]
            ring
          rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt2.trans h2k_lt_L)]
          exact hlt2
        · rw [hplus, Pi.add_apply, Pi.single_eq_of_ne hij, add_zero]
          exact hx_cube i
      have hck_eq : c k - u j₀ = a j₀ := by
        simp only [c, hplus, ↓reduceIte, ← hval_eq, ZMod.natCast_zmod_val, Pi.add_apply]
        ring
      rwa [hck_eq]
    · have hminus : x = y + Pi.single j₀ 1 := hstep.resolve_left hplus
      have hy_eq : y = x - Pi.single j₀ 1 := by rw [hminus]; abel
      have hval_eq : (x j₀ - (u + a) j₀).val = 0 := by
        by_contra hne
        have hpos : 1 ≤ (x j₀ - (u + a) j₀).val := Nat.one_le_iff_ne_zero.mpr hne
        have hlt1 := hx_cube j₀
        apply hy_notW
        rw [hWeq, cube, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i => ?_⟩
        by_cases hij : i = j₀
        · subst hij
          have h1 : y i - (u + a) i = ((((x i - (u + a) i).val - 1 : ℕ)) : ZMod L) := by
            rw [hy_eq, Pi.sub_apply, Pi.single_eq_same, Nat.cast_sub hpos, Nat.cast_one,
              ZMod.natCast_zmod_val]
            ring
          rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [hy_eq, Pi.sub_apply, Pi.single_eq_of_ne hij, sub_zero]
          exact hx_cube i
      have hzero_zmod : x j₀ - (u + a) j₀ = 0 := (ZMod.val_eq_zero _).mp hval_eq
      have hck_eq : c k - u j₀ = a j₀ := by
        simp only [c, hplus, ↓reduceIte]
        simp only [Pi.add_apply] at hzero_zmod
        linear_combination hzero_zmod
      rwa [hck_eq]
  -- Bound `(badShifts k).card` for each `k ∈ K_set`
  have hbad_card : ∀ k ∈ K_set, ((badShifts k).card : ℝ) ≤ (U.card : ℝ) * (1 / 2 : ℝ) ^ k := by
    intro k hk
    have hkle : k ≤ kc := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    let q := 2 ^ k
    have hqQ : q ∣ Q := Nat.pow_dvd_pow 2 hkle
    have hqL : q ∣ L := (Nat.pow_dvd_pow 2 (hkle.trans (Nat.le_succ kc))).trans hL_dvd
    let bad1D := (interval1D Q (0 : ZMod L)).filter fun u_j => q ∣ (c k - u_j).val
    let s : Fin d.toNat → Finset (ZMod L) :=
      fun i => if i = j₀ then bad1D else interval1D Q (0 : ZMod L)
    have hsub_pi : badShifts k ⊆ Fintype.piFinset s := by
      intro u hu
      obtain ⟨huU, hdvd⟩ := Finset.mem_filter.mp hu
      have hu0 : ∀ i, u i ∈ interval1D Q (0 : ZMod L) := fun i => by
        rw [mem_interval1D_iff hQL, sub_zero]
        simpa [Q] using (Finset.mem_filter.mp huU).2 i
      refine Fintype.mem_piFinset.mpr fun i => ?_
      unfold s
      by_cases hij : i = j₀
      · subst hij
        simp only [↓reduceIte]
        exact Finset.mem_filter.mpr ⟨hu0 i, hdvd⟩
      · simp [hij, hu0 i]
    have hcard_nat : (badShifts k).card ≤ (Q / q) * Q ^ (d.toNat - 1) := by
      refine (Finset.card_le_card hsub_pi).trans ?_
      rw [Fintype.card_piFinset]
      calc
        ∏ i : Fin d.toNat, (s i).card
          ≤ ∏ i : Fin d.toNat, (if i = j₀ then Q / q else Q) := by
            refine Finset.prod_le_prod fun i _ => ?_
            unfold s
            by_cases hij : i = j₀
            · simp only [hij, ↓reduceIte]
              exact card_interval1D_dvd_sub_le Nat.one_le_two_pow hqQ hQL hqL (c k)
            · simp only [hij, ↓reduceIte, card_interval1D_eq hQL, le_rfl]
        _ = (Q / q) * ∏ _i ∈ Finset.univ.erase j₀, Q := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
            simp only [↓reduceIte]
            congr 1
            refine Finset.prod_congr rfl fun i hi => ?_
            have hne : i ≠ j₀ := Finset.ne_of_mem_erase hi
            simp [hne]
        _ = (Q / q) * Q ^ (d.toNat - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
              Finset.card_univ, Fintype.card_fin]
    have hmul_q : (badShifts k).card * q ≤ U.card := by
      rw [hU_card]
      have hQq : (Q / q) * q = Q := Nat.div_mul_cancel hqQ
      have hD1 : 1 ≤ d.toNat := dim_pos d
      calc
        (badShifts k).card * q ≤ ((Q / q) * Q ^ (d.toNat - 1)) * q :=
          Nat.mul_le_mul_right q hcard_nat
        _ = ((Q / q) * q) * Q ^ (d.toNat - 1) := by ring
        _ = Q ^ d.toNat := by
          rw [hQq, ← pow_succ', Nat.sub_add_cancel hD1]
    have hreal : ((badShifts k).card : ℝ) * (2 : ℝ) ^ k ≤ (U.card : ℝ) := by
      have hc : (((badShifts k).card * q : ℕ) : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hmul_q
      dsimp [q] at hc
      push_cast at hc
      exact hc
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [one_div_pow, mul_one_div, le_div_iff₀ h2k_pos]
    exact hreal
  -- Sum over `K_set` via geometric series
  by_cases hKne : K_set.Nonempty
  · let k₀ := K_set.min' hKne
    have hk₀_mem : k₀ ∈ K_set := Finset.min'_mem K_set hKne
    have hk₀_lb : (1 / 4 : ℝ) * whitneyScale kc ς E x ≤ (2 : ℝ) ^ k₀ := by
      have := (Finset.mem_filter.mp hk₀_mem).2
      push_cast at this
      exact this
    have h2k₀_inv : (1 / 2 : ℝ) ^ k₀ ≤ 4 / whitneyScale kc ς E x := by
      have h2k₀_pos : (0 : ℝ) < (2 : ℝ) ^ k₀ := by positivity
      rw [one_div_pow, div_le_div_iff₀ h2k₀_pos hbx_pos]
      linarith
    have hgeom : ∑ m ∈ Finset.range (kc + 1), (1 / 2 : ℝ) ^ m ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      rw [div_le_iff_of_neg (by norm_num)]
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (kc + 1) by positivity]
    have hsum_K : ∑ k ∈ K_set, (1 / 2 : ℝ) ^ k ≤ 8 / whitneyScale kc ς E x := by
      have hshift_sub : K_set ⊆ (Finset.range (kc + 1)).image (fun m => k₀ + m) := by
        intro k hk
        have hk₀_le : k₀ ≤ k := Finset.min'_le K_set k hk
        have hk_le : k ≤ kc :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
        refine Finset.mem_image.mpr ⟨k - k₀, Finset.mem_range.mpr (by omega), by omega⟩
      have hinj : Set.InjOn (fun m : ℕ => k₀ + m) (Finset.range (kc + 1) : Set ℕ) :=
        fun _ _ _ _ h => Nat.add_left_cancel h
      calc
        ∑ k ∈ K_set, (1 / 2 : ℝ) ^ k
          ≤ ∑ k ∈ (Finset.range (kc + 1)).image (fun m => k₀ + m), (1 / 2 : ℝ) ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hshift_sub (fun _ _ _ => by positivity)
        _ = ∑ m ∈ Finset.range (kc + 1), (1 / 2 : ℝ) ^ (k₀ + m) :=
            Finset.sum_image hinj
        _ = (1 / 2 : ℝ) ^ k₀ * ∑ m ∈ Finset.range (kc + 1), (1 / 2 : ℝ) ^ m := by
            simp_rw [pow_add, ← Finset.mul_sum]
        _ ≤ (4 / whitneyScale kc ς E x) * 2 :=
            mul_le_mul h2k₀_inv hgeom (Finset.sum_nonneg fun _ _ => by positivity)
              (by positivity)
        _ = 8 / whitneyScale kc ς E x := by ring
    have htot_card : ((U.filter fun u => ¬ ∃ W ∈ 𝒲 u, x ∈ W ∧ y ∈ W).card : ℝ) ≤
        (U.card : ℝ) * ∑ k ∈ K_set, (1 / 2 : ℝ) ^ k := by
      have hnat := (Finset.card_le_card hsub_sep).trans Finset.card_biUnion_le
      calc
        ((U.filter fun u => ¬ ∃ W ∈ 𝒲 u, x ∈ W ∧ y ∈ W).card : ℝ)
          ≤ ∑ k ∈ K_set, ((badShifts k).card : ℝ) := by exact_mod_cast hnat
        _ ≤ ∑ k ∈ K_set, (U.card : ℝ) * (1 / 2 : ℝ) ^ k := Finset.sum_le_sum hbad_card
        _ = (U.card : ℝ) * ∑ k ∈ K_set, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
    rw [div_le_iff₀ hU_pos]
    calc
      ((U.filter fun u => ¬ ∃ W ∈ 𝒲 u, x ∈ W ∧ y ∈ W).card : ℝ)
        ≤ (U.card : ℝ) * ∑ k ∈ K_set, (1 / 2 : ℝ) ^ k := htot_card
      _ ≤ (U.card : ℝ) * (8 / whitneyScale kc ς E x) :=
          mul_le_mul_of_nonneg_left hsum_K hU_pos.le
      _ = (8 / whitneyScale kc ς E x) * (U.card : ℝ) := mul_comm _ _
  · rw [Finset.not_nonempty_iff_eq_empty] at hKne
    have hsep_empty : (U.filter fun u => ¬ ∃ W ∈ 𝒲 u, x ∈ W ∧ y ∈ W) = ∅ := by
      rw [← Finset.subset_empty]
      refine hsub_sep.trans ?_
      simp [hKne]
    rw [hsep_empty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

/-- On any periodic torus `Sites d L` with `2 ^ (kc + 1) ∣ L` and `0 ≤ ς ≤ 1 / 6`,
the concrete maximal aligned dyadic cubes `maximalDyadicCubes d L kc ς E` over the
shift grid `cube (2 ^ kc) 0` satisfy `WhitneyCubeFamily` with `b = whitneyScale kc ς E`
and `C_sep = 8`. -/
theorem maximalDyadic_whitneyCubeFamily {d : Dim} {L kc : ℕ} [NeZero L]
    (hL_dvd : 2 ^ (kc + 1) ∣ L) {ς : ℝ} (hς0 : 0 ≤ ς) (hς6 : ς ≤ 1 / 6)
    (E : Finset (Sites d L)) :
    WhitneyCubeFamily d L E (whitneyScale kc ς E) ς 8
      (cube (2 ^ kc) (0 : Sites d L)) (maximalDyadicCubes d L kc ς E) := by
  have h2kc1_le : 2 ^ (kc + 1) ≤ L := Nat.le_of_dvd (NeZero.pos L) hL_dvd
  have hkcL : 2 ^ kc ≤ L := (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ kc)).trans h2kc1_le
  refine WhitneyCubeFamily.of_alignedDyadic hkcL hς0 hς6 (by norm_num)
    (cube_nonempty Nat.one_le_two_pow 0)
    (fun u _ W hW => (maximalDyadicCubes_data hL_dvd hς0 hς6 E u hW).choose_spec.2.choose_spec.2.2.1)
    (fun u _ => maximalDyadicCubes_pairwiseDisjoint hL_dvd ς E u)
    (fun u _ _ hx => maximalDyadicCubes_cover ς E u hx)
    (fun u _ W hW => ?_)
    (fun _ he => maximalDyadicCubes_bond_sep_prob hL_dvd hς0 hς6 E he)
  obtain ⟨k, hkle, a, ha, hWeq, _, hadm, hsc⟩ := maximalDyadicCubes_data hL_dvd hς0 hς6 E u hW
  exact ⟨k, hkle, a, ha, hWeq, hadm, hsc⟩

end MaximalVerification

end WeakExchange.Paths
