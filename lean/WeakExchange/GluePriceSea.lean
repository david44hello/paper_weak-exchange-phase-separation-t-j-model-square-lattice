-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GluePriceWeights
public import WeakExchange.BalancedLimit
import Mathlib

/-!
# Section 13.2--13.3 sea partition of unity, mode density, and Fermi-sea energy bound

Constructs an explicit translation-invariant square partition of unity with a deep-layer constant
patch `θ₀` on `(ℤ / Lℤ)^d` (`d ∈ {2, 3}`), proves an unconditional finite-torus mode-density
bound for `nnFermiModes`, combines them with `SingleSpin.nn_sea_price_torus` to obtain the
Section 13.3 sea energy inequality (`g:eq:seaprice`), and proves large-`R`, large-`L` vanishing of
the finite-torus sea bulk pressure defect as `μ → κ_d`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace GluePrice

open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped BigOperators

/-! ## Section 1: Torus ball and cube cardinalities -/

lemma card_cube_eq' {d : Dim} {L m : ℕ} [NeZero L] (hm : m ≤ L) (c : Sites d L) :
    (cube m c).card = m ^ d.toNat := by
  have h1d : ∀ a : ZMod L,
      ((Finset.univ : Finset (ZMod L)).filter fun y => (y - a).val < m).card = m := by
    intro a
    refine (Finset.card_bij (fun y _ => (y - a).val)
      (fun y hy => Finset.mem_range.mpr (Finset.mem_filter.mp hy).2)
      (fun y₁ _ y₂ _ h => sub_left_injective (ZMod.val_injective L h)) ?_).trans
        (Finset.card_range m)
    intro k hk
    have hk_lt : k < L := lt_of_lt_of_le (Finset.mem_range.mp hk) hm
    refine ⟨a + (k : ZMod L), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hk_lt]
      exact Finset.mem_range.mp hk
    · rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hk_lt]
  have hpi : cube m c =
      Fintype.piFinset (fun j => Finset.univ.filter fun y : ZMod L => (y - c j).val < m) := by
    ext y
    simp [cube, Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset]
  simp [h1d]

/-- Every maximum-norm ball `{a : Sites d L | torusMaxDist x a ≤ r}` has at most
`(2 * r + 1) ^ d` sites, without any non-wrapping restriction on `r` or `L`. -/
lemma card_torusBall_le {d : Dim} {L : ℕ} [NeZero L] (x : Sites d L) (r : ℕ) :
    ((Finset.univ : Finset (Sites d L)).filter fun a => torusMaxDist x a ≤ r).card ≤
      (2 * r + 1) ^ d.toNat := by
  let F : (Fin d.toNat → Fin (2 * r + 1)) → Sites d L :=
    fun m j => x j + ((((m j).val : ℤ) - (r : ℤ) : ℤ) : ZMod L)
  have hsub : ((Finset.univ : Finset (Sites d L)).filter fun a => torusMaxDist x a ≤ r) ⊆
      Finset.univ.image F := by
    intro a ha
    have hdist : torusMaxDist a x ≤ r := by
      rw [torusMaxDist_comm']
      exact (Finset.mem_filter.mp ha).2
    have hcoord : ∀ j : Fin d.toNat,
        ∃ k : Fin (2 * r + 1), x j + ((((k.val : ℤ) - (r : ℤ) : ℤ) : ZMod L)) = a j := by
      intro j
      have hj : min (a j - x j).val (L - (a j - x j).val) ≤ r :=
        (Finset.le_sup (f := fun i : Fin d.toNat =>
          min (a i - x i).val (L - (a i - x i).val)) (Finset.mem_univ j)).trans hdist
      have hlt : (a j - x j).val < L := ZMod.val_lt _
      by_cases h1 : (a j - x j).val ≤ r
      · refine ⟨⟨r + (a j - x j).val, by omega⟩, ?_⟩
        have hz : (((r + (a j - x j).val : ℕ) : ℤ) - (r : ℤ)) = ((a j - x j).val : ℤ) := by
          omega
        rw [hz, Int.cast_natCast, ZMod.natCast_zmod_val]
        abel
      · have h2 : L - (a j - x j).val ≤ r := by omega
        let t : ℕ := L - (a j - x j).val
        refine ⟨⟨r - t, by omega⟩, ?_⟩
        have hz : (((r - t : ℕ) : ℤ) - (r : ℤ)) = -(t : ℤ) := by omega
        have ht_cast : ((t : ℤ) : ZMod L) = -(a j - x j) := by
          dsimp [t]
          rw [Int.cast_natCast, Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub,
            ZMod.natCast_zmod_val]
        rw [hz, Int.cast_neg, ht_cast, neg_neg]
        abel
    choose m hm using hcoord
    exact Finset.mem_image.mpr ⟨m, Finset.mem_univ m, funext hm⟩
  calc ((Finset.univ : Finset (Sites d L)).filter fun a => torusMaxDist x a ≤ r).card
      ≤ (Finset.univ.image F).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin d.toNat → Fin (2 * r + 1))).card := Finset.card_image_le
    _ = (2 * r + 1) ^ d.toNat := by simp

/-! ## Section 2: Translation-invariant torus bump partition and deep-layer cutoff `θ₀` -/

/-- Tent bump `max(0, 1 - |z|_∞ / r)` around the origin on `Sites d L`. -/
def bump {d : Dim} {L : ℕ} (r : ℕ) (z : Sites d L) : ℝ :=
  max 0 (1 - (torusMaxDist z 0 : ℝ) / (r : ℝ))

/-- Constant squared mass `S = ∑_z bump(r, z)²` across all torus shifts. -/
def bumpMass (d : Dim) (L r : ℕ) [NeZero L] : ℝ :=
  ∑ z : Sites d L, (bump r z) ^ 2

/-- Normalized translation-invariant square partition `θ_base(a, x) = bump(r, x - a) / √S`. -/
def baseTheta {d : Dim} {L : ℕ} [NeZero L] (r : ℕ) (a x : Sites d L) : ℝ :=
  bump r (x - a) / Real.sqrt (bumpMass d L r)

lemma torusMaxDist_sub_zero {d : Dim} {L : ℕ} [NeZero L] (x a : Sites d L) :
    torusMaxDist (x - a) 0 = torusMaxDist x a := by
  unfold torusMaxDist
  simp

lemma bump_mem_Icc {d : Dim} {L : ℕ} (r : ℕ) (z : Sites d L) :
    bump r z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold bump
  have hnn : 0 ≤ (torusMaxDist z 0 : ℝ) / (r : ℝ) := by positivity
  exact ⟨le_max_left 0 _, max_le zero_le_one (by linarith)⟩

lemma bump_zero {d : Dim} {L : ℕ} (r : ℕ) :
    bump r (0 : Sites d L) = 1 := by
  unfold bump
  simp [torusMaxDist_self']

lemma bump_support {d : Dim} {L : ℕ} {r : ℕ} (hr : 1 ≤ r) {z : Sites d L}
    (hz : bump r z ≠ 0) : torusMaxDist z 0 < r := by
  by_contra hge
  push Not at hge
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have h1 : 1 ≤ (torusMaxDist z 0 : ℝ) / (r : ℝ) :=
    (one_le_div hr_pos).mpr (by exact_mod_cast hge)
  apply hz
  unfold bump
  exact max_eq_left (by linarith)

lemma abs_bump_sub_le {d : Dim} {L : ℕ} [NeZero L] {r : ℕ} (hr : 1 ≤ r)
    (z₁ z₂ : Sites d L) :
    |bump r z₁ - bump r z₂| ≤ (torusMaxDist z₁ z₂ : ℝ) / (r : ℝ) := by
  unfold bump
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  refine (abs_max_sub_max_le 0 0 _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  have hsub : (1 - (torusMaxDist z₁ 0 : ℝ) / (r : ℝ)) -
      (1 - (torusMaxDist z₂ 0 : ℝ) / (r : ℝ)) =
      -((torusMaxDist z₁ 0 : ℝ) - (torusMaxDist z₂ 0 : ℝ)) / (r : ℝ) := by ring
  rw [hsub, abs_div, abs_neg, abs_of_pos hr_pos]
  refine div_le_div_of_nonneg_right ?_ hr_pos.le
  have h1 : torusMaxDist z₁ 0 ≤ torusMaxDist z₁ z₂ + torusMaxDist z₂ 0 :=
    torusMaxDist_triangle z₁ z₂ 0
  have h2 : torusMaxDist z₂ 0 ≤ torusMaxDist z₁ z₂ + torusMaxDist z₁ 0 := by
    rw [torusMaxDist_comm' z₁ z₂]
    exact torusMaxDist_triangle z₂ z₁ 0
  have h1R : (torusMaxDist z₁ 0 : ℝ) ≤ (torusMaxDist z₁ z₂ : ℝ) + (torusMaxDist z₂ 0 : ℝ) := by
    exact_mod_cast h1
  have h2R : (torusMaxDist z₂ 0 : ℝ) ≤ (torusMaxDist z₁ z₂ : ℝ) + (torusMaxDist z₁ 0 : ℝ) := by
    exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

lemma bumpMass_ge {d : Dim} {L r : ℕ} [NeZero L] (hr : 1 ≤ r) (hrL : r ≤ L) :
    (1 / 4 : ℝ) * ((r : ℝ) / 2) ^ d.toNat ≤ bumpMass d L r := by
  let m : ℕ := (r + 1) / 2
  have hm_pos : 1 ≤ m := by omega
  have hm_le : m ≤ L := by omega
  have hrm : (r : ℝ) / 2 ≤ (m : ℝ) := by
    have : r ≤ 2 * m := by omega
    have hR : (r : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast this
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hpt : ∀ z ∈ cube m (0 : Sites d L), (1 / 4 : ℝ) ≤ (bump r z) ^ 2 := by
    intro z hz
    have hzc := (Finset.mem_filter.mp hz).2
    have hdist : torusMaxDist z 0 ≤ m - 1 := by
      unfold torusMaxDist
      refine Finset.sup_le fun j _ => ?_
      have h0j : (0 : Sites d L) j = 0 := rfl
      rw [h0j]
      have hj : (z j - 0).val < m := by simpa only [Pi.zero_apply] using hzc j
      exact (min_le_left _ _).trans (by omega)
    have h2 : 2 * (m - 1) ≤ r := by omega
    have h2R : 2 * (torusMaxDist z 0 : ℝ) ≤ (r : ℝ) := by
      have : 2 * torusMaxDist z 0 ≤ r := by omega
      exact_mod_cast this
    have hdiv : (torusMaxDist z 0 : ℝ) / (r : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hr_pos zero_lt_two]
      linarith
    have hbump : (1 / 2 : ℝ) ≤ bump r z := by
      unfold bump
      exact (show (1 / 2 : ℝ) ≤ 1 - (torusMaxDist z 0 : ℝ) / (r : ℝ) by linarith).trans
        (le_max_right 0 _)
    nlinarith
  calc (1 / 4 : ℝ) * ((r : ℝ) / 2) ^ d.toNat
      ≤ (1 / 4 : ℝ) * (m : ℝ) ^ d.toNat :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrm _) (by norm_num)
    _ = ∑ _z ∈ cube m (0 : Sites d L), (1 / 4 : ℝ) := by
        rw [Finset.sum_const, card_cube_eq' hm_le, nsmul_eq_mul, Nat.cast_pow, mul_comm]
    _ ≤ ∑ z ∈ cube m (0 : Sites d L), (bump r z) ^ 2 := Finset.sum_le_sum hpt
    _ ≤ bumpMass d L r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

lemma bumpMass_pos (d : Dim) (L : ℕ) [NeZero L] (r : ℕ) :
    0 < bumpMass d L r := by
  have h0 : (bump r (0 : Sites d L)) ^ 2 ≤ bumpMass d L r :=
    Finset.single_le_sum (f := fun z : Sites d L => (bump r z) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
  rw [bump_zero r, one_pow] at h0
  linarith

lemma sum_baseTheta_sq {d : Dim} {L : ℕ} [NeZero L] (r : ℕ)
    (x : Sites d L) :
    ∑ a : Sites d L, (baseTheta r a x) ^ 2 = 1 := by
  have hpos := bumpMass_pos d L r
  unfold baseTheta
  simp_rw [div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]
  have hshift : (∑ a : Sites d L, (bump r (x - a)) ^ 2) = bumpMass d L r :=
    Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)
  rw [hshift, div_self hpos.ne']

lemma baseTheta_support {d : Dim} {L : ℕ} [NeZero L] {r : ℕ} (hr : 1 ≤ r)
    {a x : Sites d L} (h : baseTheta r a x ≠ 0) : torusMaxDist x a < r := by
  have hb : bump r (x - a) ≠ 0 := fun h0 => h (by simp [baseTheta, h0])
  rw [← torusMaxDist_sub_zero]
  exact bump_support hr hb

lemma sum_baseTheta_diff_sq_le {d : Dim} {L : ℕ} [NeZero L] {r : ℕ}
    (hr : 1 ≤ r) (hrL : r ≤ L) {x y : Sites d L} (hadj : torusMaxDist x y ≤ 1) :
    ∑ a : Sites d L, (baseTheta r a y - baseTheta r a x) ^ 2 ≤
      4 * (6 : ℝ) ^ d.toNat / (r : ℝ) ^ 2 := by
  have hpos := bumpMass_pos d L r
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  unfold baseTheta
  simp_rw [← sub_div, div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]
  let B : Finset (Sites d L) := Finset.univ.filter fun a => torusMaxDist x a ≤ r
  have hsupp : (∑ a : Sites d L, (bump r (y - a) - bump r (x - a)) ^ 2) =
      ∑ a ∈ B, (bump r (y - a) - bump r (x - a)) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ B) fun a _ ha => ?_
    have hgt : r < torusMaxDist x a := by
      by_contra hle; push Not at hle
      exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hle⟩)
    have hxa : r ≤ torusMaxDist (x - a) 0 := by
      rw [torusMaxDist_sub_zero]; omega
    have hya : r ≤ torusMaxDist (y - a) 0 := by
      rw [torusMaxDist_sub_zero]
      have htri := torusMaxDist_triangle x y a
      omega
    have hbx : bump r (x - a) = 0 := by
      unfold bump
      exact max_eq_left (by
        have : 1 ≤ (torusMaxDist (x - a) 0 : ℝ) / (r : ℝ) :=
          (one_le_div hr_pos).mpr (by exact_mod_cast hxa)
        linarith)
    have hby : bump r (y - a) = 0 := by
      unfold bump
      exact max_eq_left (by
        have : 1 ≤ (torusMaxDist (y - a) 0 : ℝ) / (r : ℝ) :=
          (one_le_div hr_pos).mpr (by exact_mod_cast hya)
        linarith)
    simp [hbx, hby]
  rw [hsupp]
  have hpt : ∀ a ∈ B, (bump r (y - a) - bump r (x - a)) ^ 2 ≤ 1 / (r : ℝ) ^ 2 := by
    intro a _
    have hd : torusMaxDist (y - a) (x - a) = torusMaxDist y x := by
      unfold torusMaxDist
      refine Finset.sup_congr rfl fun j _ => ?_
      have hsub_j : (y - a) j - (x - a) j = y j - x j := by
        simp only [Pi.sub_apply]; abel
      rw [hsub_j]
    have hb := abs_bump_sub_le hr (y - a) (x - a)
    rw [hd, torusMaxDist_comm' y x] at hb
    have hb1 : |bump r (y - a) - bump r (x - a)| ≤ 1 / (r : ℝ) :=
      hb.trans (div_le_div_of_nonneg_right (by exact_mod_cast hadj) hr_pos.le)
    rw [← sq_abs (bump r (y - a) - bump r (x - a)), ← one_pow 2, ← div_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hb1 2
  have hB_card : (B.card : ℝ) ≤ (3 * (r : ℝ)) ^ d.toNat := by
    have h1 : (B.card : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) ^ d.toNat := by
      exact_mod_cast card_torusBall_le x r
    refine h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _)
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    push_cast; linarith
  have hnum : (∑ a ∈ B, (bump r (y - a) - bump r (x - a)) ^ 2) ≤
      (3 * (r : ℝ)) ^ d.toNat / (r : ℝ) ^ 2 := by
    calc (∑ a ∈ B, (bump r (y - a) - bump r (x - a)) ^ 2)
        ≤ ∑ _a ∈ B, (1 / (r : ℝ) ^ 2) := Finset.sum_le_sum hpt
      _ = (B.card : ℝ) * (1 / (r : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (r : ℝ)) ^ d.toNat * (1 / (r : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hB_card (by positivity)
      _ = (3 * (r : ℝ)) ^ d.toNat / (r : ℝ) ^ 2 := by ring
  have hden := bumpMass_ge (d := d) hr hrL
  have hden_pos : (0 : ℝ) < (1 / 4 : ℝ) * ((r : ℝ) / 2) ^ d.toNat := by positivity
  calc (∑ a ∈ B, (bump r (y - a) - bump r (x - a)) ^ 2) / bumpMass d L r
      ≤ ((3 * (r : ℝ)) ^ d.toNat / (r : ℝ) ^ 2) /
          ((1 / 4 : ℝ) * ((r : ℝ) / 2) ^ d.toNat) :=
        (div_le_div_of_nonneg_right hnum hpos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hden_pos hden)
    _ = 4 * (6 : ℝ) ^ d.toNat / (r : ℝ) ^ 2 := by
        rw [mul_pow, div_pow]
        have hrd_ne : ((r : ℝ) ^ d.toNat) ≠ 0 := pow_ne_zero _ hr_pos.ne'
        have hr2_ne : ((r : ℝ) ^ 2) ≠ 0 := pow_ne_zero _ hr_pos.ne'
        have h6 : (3 : ℝ) ^ d.toNat * (2 : ℝ) ^ d.toNat = (6 : ℝ) ^ d.toNat := by
          rw [← mul_pow]; norm_num
        field_simp [hrd_ne, hr2_ne]
        nlinarith [h6]

/-- Deep-layer angle `(π / 2) min(1, ((min(u, u') - 3w) / w)_+)` for `θ₀`. -/
def deepAngle {d : Dim} {L : ℕ} (R w : ℝ) (I I' : Region d L) (x : Sites d L) : ℝ :=
  (Real.pi / 2) * ramp01 ((min (rescaledDist R I x) (rescaledDist R I' x) - 3 * w) / w)

/-- Deep-layer patch `θ₀`, equal to `1` for `u, u' ≥ 4w` and `0` for `u ≤ 3w` or `u' ≤ 3w`. -/
def theta0 {d : Dim} {L : ℕ} (R w : ℝ) (I I' : Region d L) (x : Sites d L) : ℝ :=
  Real.sin (deepAngle R w I I' x)

/-- Complementary envelope `κ₀ = (1 - θ₀²)^{1/2}`. -/
def kappa0 {d : Dim} {L : ℕ} (R w : ℝ) (I I' : Region d L) (x : Sites d L) : ℝ :=
  Real.cos (deepAngle R w I I' x)

/-- Complete Section 13.2 square partition of unity `θ_k` indexed by `Option (Sites d L)`. -/
def seaTheta {d : Dim} {L : ℕ} [NeZero L] (r : ℕ) (R w : ℝ) (I I' : Region d L) :
    Option (Sites d L) → Sites d L → ℝ
  | none => theta0 R w I I'
  | some a => fun x => kappa0 R w I I' x * baseTheta r a x

lemma theta0_sq_add_kappa0_sq {d : Dim} {L : ℕ} (R w : ℝ) (I I' : Region d L) (x : Sites d L) :
    (theta0 R w I I' x) ^ 2 + (kappa0 R w I I' x) ^ 2 = 1 :=
  Real.sin_sq_add_cos_sq _

lemma kappa0_mem_Icc {d : Dim} {L : ℕ} (R w : ℝ) (I I' : Region d L) (x : Sites d L) :
    kappa0 R w I I' x ∈ Set.Icc (0 : ℝ) 1 := by
  have hr := ramp01_mem_Icc ((min (rescaledDist R I x) (rescaledDist R I' x) - 3 * w) / w)
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  have ha : deepAngle R w I I' x ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨by unfold deepAngle; exact mul_nonneg hpi hr.1,
      by unfold deepAngle; nlinarith [Real.pi_pos, hr.2]⟩
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ha.1], ha.2⟩, Real.cos_le_one _⟩

theorem sum_seaTheta_sq {d : Dim} {L : ℕ} [NeZero L] (r : ℕ)
    (R w : ℝ) (I I' : Region d L) (x : Sites d L) :
    ∑ k : Option (Sites d L), (seaTheta r R w I I' k x) ^ 2 = 1 := by
  rw [Fintype.sum_option]
  dsimp [seaTheta]
  simp_rw [mul_pow, ← Finset.mul_sum, sum_baseTheta_sq r x, mul_one]
  exact theta0_sq_add_kappa0_sq R w I I' x

lemma theta0_of_four_w_le {d : Dim} {L : ℕ} {R w : ℝ} (hw : 0 < w)
    {I I' : Region d L} {x : Sites d L}
    (hu : 4 * w ≤ rescaledDist R I x) (hu' : 4 * w ≤ rescaledDist R I' x) :
    theta0 R w I I' x = 1 ∧ kappa0 R w I I' x = 0 := by
  have hm : 4 * w ≤ min (rescaledDist R I x) (rescaledDist R I' x) := le_min hu hu'
  have hge1 : 1 ≤ (min (rescaledDist R I x) (rescaledDist R I' x) - 3 * w) / w := by
    rw [le_div_iff₀ hw]; linarith
  have ha : deepAngle R w I I' x = Real.pi / 2 := by
    unfold deepAngle; rw [ramp01_of_one_le hge1, mul_one]
  exact ⟨by unfold theta0; rw [ha, Real.sin_pi_div_two],
    by unfold kappa0; rw [ha, Real.cos_pi_div_two]⟩

lemma seaTheta_none_support {d : Dim} {L : ℕ} [NeZero L] (r : ℕ) {R w : ℝ} (hw : 0 < w)
    {I I' : Region d L} {x : Sites d L}
    (h : seaTheta r R w I I' none x ≠ 0) :
    3 * w < rescaledDist R I x ∧ 3 * w < rescaledDist R I' x := by
  have hgt : 3 * w < min (rescaledDist R I x) (rescaledDist R I' x) := by
    by_contra hle; push Not at hle
    have hdiv : (min (rescaledDist R I x) (rescaledDist R I' x) - 3 * w) / w ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
    apply h
    dsimp [seaTheta]
    unfold theta0 deepAngle
    rw [ramp01_of_nonpos hdiv, mul_zero, Real.sin_zero]
  exact ⟨hgt.trans_le (min_le_left _ _), hgt.trans_le (min_le_right _ _)⟩

lemma seaTheta_some_support {d : Dim} {L : ℕ} [NeZero L] {r : ℕ} (hr : 1 ≤ r)
    (R w : ℝ) (I I' : Region d L) {a x : Sites d L}
    (h : seaTheta r R w I I' (some a) x ≠ 0) :
    torusMaxDist x a < r := by
  have hb : baseTheta r a x ≠ 0 := fun h0 => h (by simp [seaTheta, h0])
  exact baseTheta_support hr hb

theorem sum_seaTheta_diff_sq_zero_of_deep {d : Dim} {L : ℕ} [NeZero L] (r : ℕ)
    {R w : ℝ} (hw : 0 < w) {I I' : Region d L} {x y : Sites d L}
    (hux : 4 * w ≤ rescaledDist R I x) (hu'x : 4 * w ≤ rescaledDist R I' x)
    (huy : 4 * w ≤ rescaledDist R I y) (hu'y : 4 * w ≤ rescaledDist R I' y) :
    ∑ k : Option (Sites d L),
      (seaTheta r R w I I' k y - seaTheta r R w I I' k x) ^ 2 = 0 := by
  obtain ⟨htx, hkx⟩ := theta0_of_four_w_le hw hux hu'x
  obtain ⟨hty, hky⟩ := theta0_of_four_w_le hw huy hu'y
  rw [Fintype.sum_option]
  dsimp [seaTheta]
  simp [htx, hty, hkx, hky]

lemma abs_min_sub_min_le (a₁ a₂ b₁ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  have h := abs_max_sub_max_le (-a₁) (-a₂) (-b₁) (-b₂)
  have hm1 : max (-a₁) (-b₁) = -min a₁ b₁ := max_neg_neg a₁ b₁
  have hm2 : max (-a₂) (-b₂) = -min a₂ b₂ := max_neg_neg a₂ b₂
  rw [hm1, hm2] at h
  have hsub : -min a₁ b₁ - -min a₂ b₂ = -(min a₁ b₁ - min a₂ b₂) := by ring
  have ha : |-a₁ - -a₂| = |a₁ - a₂| := by
    have : -a₁ - -a₂ = -(a₁ - a₂) := by ring
    rw [this, abs_neg]
  have hb : |-b₁ - -b₂| = |b₁ - b₂| := by
    have : -b₁ - -b₂ = -(b₁ - b₂) := by ring
    rw [this, abs_neg]
  rwa [hsub, abs_neg, ha, hb] at h

theorem sum_seaTheta_diff_sq_le {d : Dim} {L : ℕ} [NeZero L] {r : ℕ}
    (hr : 1 ≤ r) (hrL : r ≤ L) {R w : ℝ} (hR : 0 < R) (hw : 0 < w)
    (I I' : Region d L) {x y : Sites d L} (hadj : torusMaxDist x y ≤ 1) :
    ∑ k : Option (Sites d L),
      (seaTheta r R w I I' k y - seaTheta r R w I I' k x) ^ 2 ≤
      12 / (w * R) ^ 2 + 8 * (6 : ℝ) ^ d.toNat / (r : ℝ) ^ 2 := by
  have hmin_diff : |min (rescaledDist R I y) (rescaledDist R I' y) -
      min (rescaledDist R I x) (rescaledDist R I' x)| ≤ 1 / R := by
    refine (abs_min_sub_min_le _ _ _ _).trans (max_le ?_ ?_)
    · exact (abs_rescaledDist_sub_le hR I y x).trans
        (div_le_div_of_nonneg_right (by rw [torusMaxDist_comm']; exact_mod_cast hadj) hR.le)
    · exact (abs_rescaledDist_sub_le hR I' y x).trans
        (div_le_div_of_nonneg_right (by rw [torusMaxDist_comm']; exact_mod_cast hadj) hR.le)
  have hang_diff : |deepAngle R w I I' y - deepAngle R w I I' x| ≤
      (Real.pi / 2) / (w * R) := by
    unfold deepAngle
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
    have hr_diff := abs_ramp01_sub_le
      ((min (rescaledDist R I y) (rescaledDist R I' y) - 3 * w) / w)
      ((min (rescaledDist R I x) (rescaledDist R I' x) - 3 * w) / w)
    have hsub : ((min (rescaledDist R I y) (rescaledDist R I' y) - 3 * w) / w) -
        ((min (rescaledDist R I x) (rescaledDist R I' x) - 3 * w) / w) =
        (min (rescaledDist R I y) (rescaledDist R I' y) -
          min (rescaledDist R I x) (rescaledDist R I' x)) / w := by ring
    rw [hsub, abs_div, abs_of_pos hw] at hr_diff
    have h1 := hr_diff.trans (div_le_div_of_nonneg_right hmin_diff hw.le)
    calc (Real.pi / 2) *
          |ramp01 ((min (rescaledDist R I y) (rescaledDist R I' y) - 3 * w) / w) -
            ramp01 ((min (rescaledDist R I x) (rescaledDist R I' x) - 3 * w) / w)|
        ≤ (Real.pi / 2) * ((1 / R) / w) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Real.pi / 2) / (w * R) := by ring
  have hpi2 : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  have h2wR : (Real.pi / 2) / (w * R) ≤ 2 / (w * R) :=
    div_le_div_of_nonneg_right hpi2 (by positivity)
  have hth0 : (theta0 R w I I' y - theta0 R w I I' x) ^ 2 ≤ 4 / (w * R) ^ 2 := by
    have h1 : |theta0 R w I I' y - theta0 R w I I' x| ≤ 2 / (w * R) :=
      ((Real.abs_sin_sub_sin_le _ _).trans hang_diff).trans h2wR
    rw [← sq_abs (theta0 R w I I' y - theta0 R w I I' x)]
    calc |theta0 R w I I' y - theta0 R w I I' x| ^ 2
        ≤ (2 / (w * R)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 4 / (w * R) ^ 2 := by ring
  have hkap0 : (kappa0 R w I I' y - kappa0 R w I I' x) ^ 2 ≤ 4 / (w * R) ^ 2 := by
    have h1 : |kappa0 R w I I' y - kappa0 R w I I' x| ≤ 2 / (w * R) :=
      ((Real.abs_cos_sub_cos_le _ _).trans hang_diff).trans h2wR
    rw [← sq_abs (kappa0 R w I I' y - kappa0 R w I I' x)]
    calc |kappa0 R w I I' y - kappa0 R w I I' x| ^ 2
        ≤ (2 / (w * R)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 4 / (w * R) ^ 2 := by ring
  rw [Fintype.sum_option]
  dsimp [seaTheta]
  have hpt : ∀ a : Sites d L,
      (kappa0 R w I I' y * baseTheta r a y - kappa0 R w I I' x * baseTheta r a x) ^ 2 ≤
        2 * (kappa0 R w I I' y - kappa0 R w I I' x) ^ 2 * (baseTheta r a y) ^ 2 +
        2 * (baseTheta r a y - baseTheta r a x) ^ 2 := by
    intro a
    have hkx := kappa0_mem_Icc R w I I' x
    have hk_sq : (kappa0 R w I I' x) ^ 2 ≤ 1 := by nlinarith [hkx.1, hkx.2]
    have hcs : (kappa0 R w I I' y * baseTheta r a y -
          kappa0 R w I I' x * baseTheta r a x) ^ 2 ≤
        2 * ((kappa0 R w I I' y - kappa0 R w I I' x) * baseTheta r a y) ^ 2 +
          2 * (kappa0 R w I I' x * (baseTheta r a y - baseTheta r a x)) ^ 2 := by
      have : kappa0 R w I I' y * baseTheta r a y - kappa0 R w I I' x * baseTheta r a x =
          (kappa0 R w I I' y - kappa0 R w I I' x) * baseTheta r a y +
          kappa0 R w I I' x * (baseTheta r a y - baseTheta r a x) := by ring
      rw [this]
      nlinarith [sq_nonneg ((kappa0 R w I I' y - kappa0 R w I I' x) * baseTheta r a y -
        kappa0 R w I I' x * (baseTheta r a y - baseTheta r a x))]
    refine hcs.trans ?_
    rw [mul_pow, mul_pow, ← mul_assoc]
    have h2 : 2 * ((kappa0 R w I I' x) ^ 2 * (baseTheta r a y - baseTheta r a x) ^ 2) ≤
        2 * (1 * (baseTheta r a y - baseTheta r a x) ^ 2) := by
      gcongr
    linarith
  have hsum_some : (∑ a : Sites d L,
      (kappa0 R w I I' y * baseTheta r a y - kappa0 R w I I' x * baseTheta r a x) ^ 2) ≤
      8 / (w * R) ^ 2 + 8 * (6 : ℝ) ^ d.toNat / (r : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum fun a _ => hpt a).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_baseTheta_sq r y, mul_one]
    have hb_diff := sum_baseTheta_diff_sq_le hr hrL hadj
    have h1 : 2 * (kappa0 R w I I' y - kappa0 R w I I' x) ^ 2 ≤ 8 / (w * R) ^ 2 := by
      calc 2 * (kappa0 R w I I' y - kappa0 R w I I' x) ^ 2
          ≤ 2 * (4 / (w * R) ^ 2) := mul_le_mul_of_nonneg_left hkap0 zero_le_two
        _ = 8 / (w * R) ^ 2 := by ring
    have h2 : 2 * (∑ a : Sites d L, (baseTheta r a y - baseTheta r a x) ^ 2) ≤
        8 * (6 : ℝ) ^ d.toNat / (r : ℝ) ^ 2 := by
      calc 2 * (∑ a : Sites d L, (baseTheta r a y - baseTheta r a x) ^ 2)
          ≤ 2 * (4 * (6 : ℝ) ^ d.toNat / (r : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hb_diff zero_le_two
        _ = 8 * (6 : ℝ) ^ d.toNat / (r : ℝ) ^ 2 := by ring
    exact add_le_add h1 h2
  calc (theta0 R w I I' y - theta0 R w I I' x) ^ 2 +
        ∑ a : Sites d L,
          (kappa0 R w I I' y * baseTheta r a y - kappa0 R w I I' x * baseTheta r a x) ^ 2
      ≤ 4 / (w * R) ^ 2 + (8 / (w * R) ^ 2 + 8 * (6 : ℝ) ^ d.toNat / (r : ℝ) ^ 2) :=
        add_le_add hth0 hsum_some
    _ = 12 / (w * R) ^ 2 + 8 * (6 : ℝ) ^ d.toNat / (r : ℝ) ^ 2 := by ring

/-- Explicit dimension-only constant for `R² ∑_k (θ_k(y) - θ_k(x))² ≤ seaPartGradConst d / w²`
at patch radius `r = ⌊w R / 32⌋₊`. -/
def seaPartGradConst (d : Dim) : ℝ :=
  12 + 8 * (6 : ℝ) ^ d.toNat * (64 : ℝ) ^ 2

lemma seaPartGradConst_pos (d : Dim) : 0 < seaPartGradConst d := by
  unfold seaPartGradConst; positivity

theorem rescaled_sum_seaTheta_diff_sq_le {d : Dim} {L : ℕ} [NeZero L]
    {R w : ℝ} (hR : 0 < R) (hw : 0 < w)
    (hwR : 64 ≤ w * R) (hwL : w * R ≤ 32 * (L : ℝ))
    (I I' : Region d L) {x y : Sites d L} (hadj : torusMaxDist x y ≤ 1) :
    let r := ⌊w * R / 32⌋₊
    R ^ 2 * ∑ k : Option (Sites d L),
      (seaTheta r R w I I' k y - seaTheta r R w I I' k x) ^ 2 ≤
      seaPartGradConst d / w ^ 2 := by
  intro r
  have hr_ge2 : 2 ≤ r := Nat.le_floor (by linarith)
  have hr1 : 1 ≤ r := by omega
  have hrL : r ≤ L := by
    have h1 : (r : ℝ) ≤ w * R / 32 := Nat.floor_le (by positivity)
    have h2 : (r : ℝ) ≤ (L : ℝ) := h1.trans (by linarith)
    exact_mod_cast h2
  have hr_lo : w * R / 64 ≤ (r : ℝ) := by
    have hlt : w * R / 32 - 1 < (r : ℝ) := by
      have := Nat.lt_floor_add_one (w * R / 32)
      linarith
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hwR_pos : 0 < w * R / 64 := by positivity
  have hinv_r : 1 / (r : ℝ) ^ 2 ≤ (64 : ℝ) ^ 2 / (w * R) ^ 2 := by
    have hsq : (w * R / 64) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ hwR_pos.le hr_lo 2
    have hdiv := one_div_le_one_div_of_le (pow_pos hwR_pos 2) hsq
    refine hdiv.trans (le_of_eq ?_)
    field_simp [hw.ne', hR.ne']
  have hsum := sum_seaTheta_diff_sq_le hr1 hrL hR hw I I' hadj
  have hstep : 12 / (w * R) ^ 2 + 8 * (6 : ℝ) ^ d.toNat / (r : ℝ) ^ 2 ≤
      seaPartGradConst d / (w * R) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hinv_r (by positivity : (0 : ℝ) ≤ 8 * (6 : ℝ) ^ d.toNat)
    unfold seaPartGradConst
    rw [div_eq_mul_inv (8 * (6 : ℝ) ^ d.toNat), ← one_div]
    calc 12 / (w * R) ^ 2 + 8 * (6 : ℝ) ^ d.toNat * (1 / (r : ℝ) ^ 2)
        ≤ 12 / (w * R) ^ 2 + 8 * (6 : ℝ) ^ d.toNat * ((64 : ℝ) ^ 2 / (w * R) ^ 2) :=
          add_le_add le_rfl hm
      _ = (12 + 8 * (6 : ℝ) ^ d.toNat * (64 : ℝ) ^ 2) / (w * R) ^ 2 := by ring
  calc R ^ 2 * ∑ k : Option (Sites d L),
          (seaTheta r R w I I' k y - seaTheta r R w I I' k x) ^ 2
      ≤ R ^ 2 * (seaPartGradConst d / (w * R) ^ 2) :=
        mul_le_mul_of_nonneg_left (hsum.trans hstep) (sq_nonneg R)
    _ = seaPartGradConst d / w ^ 2 := by
        field_simp [hR.ne', hw.ne']

/-! ## Section 3: Unconditional finite-torus mode density bound for `nnFermiModes` -/

/-- Lattice site density `ρ_R = |nnFermiModes d L R μ| / L^d` of the torus Fermi sea. -/
def seaModeDensity (d : Dim) (L : ℕ) [NeZero L] (R μ : ℝ) : ℝ :=
  ((nnFermiModes d L R μ).card : ℝ) / (torusSites d L : ℝ)

lemma seaModeDensity_nonneg (d : Dim) (L : ℕ) [NeZero L] (R μ : ℝ) :
    0 ≤ seaModeDensity d L R μ := by
  unfold seaModeDensity; positivity

lemma four_zmodDist_div_L_sq_le_multiW (d : Dim) (L : ℕ) [NeZero L]
    (k : Sites d L) (a : Fin d.toNat) :
    (4 * (zmodDist (k a) 0 : ℝ) / (L : ℝ)) ^ 2 ≤
      multiW d 1 1 (Pair.frequency d L k) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have havg1 : ∀ φ : ℕ → ℝ, scaleAvg 1 1 φ = φ 1 := fun φ => by
    unfold scaleAvg; norm_num
  have hsingle : ‖(UnitAddTorus.mFourier (Pi.single a (1 : ℤ))
      (Pair.frequency d L k) : ℂ) - 1‖ ^ 2 ≤
      multiW d 1 1 (Pair.frequency d L k) := by
    unfold multiW
    have hle := Finset.single_le_sum
      (f := fun b : Fin d.toNat => scaleAvg 1 1 fun s =>
        ‖(UnitAddTorus.mFourier (Pi.single b (s : ℤ)) (Pair.frequency d L k) : ℂ) - 1‖ ^ 2 /
          (s : ℝ) ^ 2)
      (fun b _ => by rw [havg1]; positivity) (Finset.mem_univ a)
    simpa [havg1] using hle
  have hchar : (UnitAddTorus.mFourier (Pi.single a (1 : ℤ)) (Pair.frequency d L k) : ℂ) =
      Complex.exp (Complex.I * (((2 * Real.pi * ((k a).val : ℝ) / (L : ℝ)) : ℝ) : ℂ)) := by
    rw [mFourier_frequency_eq_torusChar]
    unfold torusChar
    rw [Finset.prod_eq_single a]
    · simp only [Pi.single_eq_same, Int.cast_one]
      have hk : k a = (((k a).val : ℤ) : ZMod L) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      conv_lhs => rw [hk]
      rw [show (1 : ZMod L) = ((1 : ℤ) : ZMod L) from Int.cast_one.symm,
        AddChar.zmod_intCast, Circle.coe_exp]
      congr 1
      push_cast
      ring
    · intro b _ hba
      simp [Pi.single_eq_of_ne hba]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have hnorm_exp : ‖(UnitAddTorus.mFourier (Pi.single a (1 : ℤ))
      (Pair.frequency d L k) : ℂ) - 1‖ =
      2 * |Real.sin (Real.pi * ((k a).val : ℝ) / (L : ℝ))| := by
    rw [hchar, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos zero_lt_two]
    congr 2
    ring
  let m : ℕ := zmodDist (k a) 0
  have hm_def : m = min (k a).val (L - (k a).val) := by simp [m, zmodDist]
  have h2m : 2 * m ≤ L := by omega
  have hang_mem : Real.pi * (m : ℝ) / (L : ℝ) ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ hL_pos zero_lt_two]
    have h2mR : 2 * (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast h2m
    nlinarith [Real.pi_pos]
  have hsin_eq : |Real.sin (Real.pi * ((k a).val : ℝ) / (L : ℝ))| =
      Real.sin (Real.pi * (m : ℝ) / (L : ℝ)) := by
    have hsin_nn : 0 ≤ Real.sin (Real.pi * (m : ℝ) / (L : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hang_mem.1 (by linarith [Real.pi_pos, hang_mem.2])
    by_cases hcmp : (k a).val ≤ L - (k a).val
    · have hmv : m = (k a).val := by rw [hm_def, min_eq_left hcmp]
      rw [← hmv, abs_of_nonneg hsin_nn]
    · have hmv : m = L - (k a).val := by rw [hm_def, min_eq_right (by omega)]
      have hv_lt : (k a).val < L := ZMod.val_lt _
      have harg : Real.pi * ((k a).val : ℝ) / (L : ℝ) =
          Real.pi - Real.pi * (m : ℝ) / (L : ℝ) := by
        have hmR : (m : ℝ) = (L : ℝ) - ((k a).val : ℝ) := by
          rw [hmv, Nat.cast_sub hv_lt.le]
        rw [hmR]
        field_simp [hL_pos.ne']
        ring
      rw [harg, Real.sin_pi_sub, abs_of_nonneg hsin_nn]
  have hsin_lo : 2 * (m : ℝ) / (L : ℝ) ≤ Real.sin (Real.pi * (m : ℝ) / (L : ℝ)) := by
    have h := Real.mul_le_sin hang_mem.1 hang_mem.2
    have hpi_ne := Real.pi_pos.ne'
    calc 2 * (m : ℝ) / (L : ℝ)
        = 2 / Real.pi * (Real.pi * (m : ℝ) / (L : ℝ)) := by field_simp [hpi_ne]
      _ ≤ Real.sin (Real.pi * (m : ℝ) / (L : ℝ)) := h
  have hnorm_lo : 4 * (m : ℝ) / (L : ℝ) ≤
      ‖(UnitAddTorus.mFourier (Pi.single a (1 : ℤ)) (Pair.frequency d L k) : ℂ) - 1‖ := by
    rw [hnorm_exp, hsin_eq]
    calc 4 * (m : ℝ) / (L : ℝ)
        = 2 * (2 * (m : ℝ) / (L : ℝ)) := by ring
      _ ≤ 2 * Real.sin (Real.pi * (m : ℝ) / (L : ℝ)) :=
          mul_le_mul_of_nonneg_left hsin_lo zero_le_two
  exact (pow_le_pow_left₀ (by positivity) hnorm_lo 2).trans hsingle

/-- Unconditional finite-torus mode density upper bound for `nnFermiModes`:
for every `L ≥ R > 0` and `μ ≥ 0`, `seaModeDensity d L R μ ≤ ((√μ + 2) / 2)^d R^{-d}`. -/
theorem seaModeDensity_le (d : Dim) (L : ℕ) [NeZero L] {R μ : ℝ}
    (hR : 0 < R) (hRL : R ≤ (L : ℝ)) (_hμ : 0 ≤ μ) :
    seaModeDensity d L R μ ≤ ((Real.sqrt μ + 2) / 2) ^ d.toNat / R ^ d.toNat := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := hR.trans_le hRL
  let M : ℕ := ⌊Real.sqrt μ * (L : ℝ) / (4 * R)⌋₊
  have hsub : nnFermiModes d L R μ ⊆
      Finset.univ.filter (fun k : Sites d L => torusMaxDist 0 k ≤ M) := by
    intro k hk
    have hlt : R ^ 2 * multiW d 1 1 (Pair.frequency d L k) < μ := (Finset.mem_filter.mp hk).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
    rw [torusMaxDist_comm']
    unfold torusMaxDist
    refine Finset.sup_le fun a _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (four_zmodDist_div_L_sq_le_multiW d L k a) (sq_nonneg R)
    have h2 : (4 * R * (zmodDist (k a) 0 : ℝ) / (L : ℝ)) ^ 2 ≤ μ := by
      calc (4 * R * (zmodDist (k a) 0 : ℝ) / (L : ℝ)) ^ 2
          = R ^ 2 * (4 * (zmodDist (k a) 0 : ℝ) / (L : ℝ)) ^ 2 := by ring
        _ ≤ R ^ 2 * multiW d 1 1 (Pair.frequency d L k) := h1
        _ ≤ μ := hlt.le
    have h3 : 4 * R * (zmodDist (k a) 0 : ℝ) / (L : ℝ) ≤ Real.sqrt μ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * R * (zmodDist (k a) 0 : ℝ) / (L : ℝ))]
      exact Real.sqrt_le_sqrt h2
    have h4 : (zmodDist (k a) 0 : ℝ) ≤ Real.sqrt μ * (L : ℝ) / (4 * R) := by
      rw [le_div_iff₀ (by positivity)]
      have := (div_le_iff₀ hL_pos).mp h3
      linarith
    have h5 : zmodDist (k a) 0 ≤ M := Nat.le_floor h4
    simpa [zmodDist] using h5
  have hcard : ((nnFermiModes d L R μ).card : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) ^ d.toNat := by
    have hc := (Finset.card_le_card hsub).trans (card_torusBall_le 0 M)
    exact_mod_cast hc
  have hM_le : (M : ℝ) ≤ Real.sqrt μ * (L : ℝ) / (4 * R) := Nat.floor_le (by positivity)
  have hbase : ((2 * M + 1 : ℕ) : ℝ) / (L : ℝ) ≤ ((Real.sqrt μ + 2) / 2) / R := by
    have h1 : ((2 * M + 1 : ℕ) : ℝ) ≤ Real.sqrt μ * (L : ℝ) / (2 * R) + 1 := by
      push_cast
      have h2M : 2 * (M : ℝ) ≤ Real.sqrt μ * (L : ℝ) / (2 * R) := by
        calc 2 * (M : ℝ) ≤ 2 * (Real.sqrt μ * (L : ℝ) / (4 * R)) :=
              mul_le_mul_of_nonneg_left hM_le zero_le_two
          _ = Real.sqrt μ * (L : ℝ) / (2 * R) := by ring
      linarith
    have h2 : ((2 * M + 1 : ℕ) : ℝ) / (L : ℝ) ≤ Real.sqrt μ / (2 * R) + 1 / (L : ℝ) := by
      refine (div_le_div_of_nonneg_right h1 hL_pos.le).trans (le_of_eq ?_)
      rw [add_div]
      congr 1
      field_simp [hL_pos.ne', hR.ne']
    have h3 : 1 / (L : ℝ) ≤ 1 / R := one_div_le_one_div_of_le hR hRL
    calc ((2 * M + 1 : ℕ) : ℝ) / (L : ℝ)
        ≤ Real.sqrt μ / (2 * R) + 1 / R := h2.trans (add_le_add le_rfl h3)
      _ = ((Real.sqrt μ + 2) / 2) / R := by field_simp [hR.ne']
  unfold seaModeDensity torusSites
  rw [Nat.cast_pow]
  calc ((nnFermiModes d L R μ).card : ℝ) / (L : ℝ) ^ d.toNat
      ≤ ((2 * M + 1 : ℕ) : ℝ) ^ d.toNat / (L : ℝ) ^ d.toNat :=
        div_le_div_of_nonneg_right hcard (by positivity)
    _ = (((2 * M + 1 : ℕ) : ℝ) / (L : ℝ)) ^ d.toNat := (div_pow _ _ _).symm
    _ ≤ (((Real.sqrt μ + 2) / 2) / R) ^ d.toNat :=
        pow_le_pow_left₀ (by positivity) hbase _
    _ = ((Real.sqrt μ + 2) / 2) ^ d.toNat / R ^ d.toNat := div_pow _ _ _

/-! ## Section 4: Finite-torus sea bulk defect and large-`(R, L)` convergence -/

/-- Rescaled negative-part bulk pressure `R^d L^{-d} ∑_k (μ - R² w(k / L))_+` of the torus sea. -/
def seaBulkDensity (d : Dim) (L : ℕ) [NeZero L] (R μ : ℝ) : ℝ :=
  R ^ d.toNat *
    ((∑ k : Sites d L, max 0 (μ - R ^ 2 * multiW d 1 1 (Pair.frequency d L k))) /
      (torusSites d L : ℝ))

/-- Nonnegative finite-size and finite-`R` sea bulk defect `(a - seaBulkDensity)_+`. -/
def seaBulkDefect (d : Dim) (L : ℕ) [NeZero L] (R μ : ℝ) : ℝ :=
  max 0 (exchangeDensity d.toNat - seaBulkDensity d L R μ)

lemma seaBulkDefect_nonneg (d : Dim) (L : ℕ) [NeZero L] (R μ : ℝ) :
    0 ≤ seaBulkDefect d L R μ := le_max_left 0 _

lemma neg_seaBulkDensity_le (d : Dim) (L : ℕ) [NeZero L] (R μ : ℝ) :
    -seaBulkDensity d L R μ ≤ -exchangeDensity d.toNat + seaBulkDefect d L R μ := by
  have h : exchangeDensity d.toNat - seaBulkDensity d L R μ ≤ seaBulkDefect d L R μ :=
    le_max_right 0 _
  linarith

/-- As `R → ∞` and `μ → κ_d`, for every tolerance `ε > 0`, `seaBulkDefect d L R μ ≤ ε` holds for
all `R ≥ R₀`, `|μ - κ_d| ≤ δ_μ`, and all sufficiently large torus sides `L ≥ L₀(R, μ)`. -/
theorem seaBulkDefect_eventually_le (d : Dim) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ δ_μ : ℝ, 1 ≤ R₀ ∧ 0 < δ_μ ∧
      ∀ R μ : ℝ, R₀ ≤ R → |μ - kappaConst d| ≤ δ_μ →
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, [NeZero L] → L₀ ≤ L →
          seaBulkDefect d L R μ ≤ ε := by
  have hκ := Sec1.kappaConst_pos d
  have hL1 := Sec1.fermiL1_pos d
  have hd := Sec1.dim_toReal_pos d
  have ha_eq := Sec1.L_one_mul_kappa_rpow_eq_a d
  let e : ℝ := 1 + d.toReal / 2
  have he : 0 < e := by unfold e; positivity
  -- Choose `κ_lo < κ_d` close enough that `a - fermiL1 d * κ_lo^e < ε / 3`:
  have hcont_pow : ContinuousAt (fun t : ℝ => fermiL1 d * t ^ e) (kappaConst d) :=
    continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hκ.ne'))
  rw [Metric.continuousAt_iff] at hcont_pow
  obtain ⟨δ₁, hδ₁, hpow_close⟩ := hcont_pow (ε / 3) (by positivity)
  let δ_μ : ℝ := min (δ₁ / 2) (kappaConst d / 2)
  have hδ_μ : 0 < δ_μ := lt_min (half_pos hδ₁) (half_pos hκ)
  let κ_lo : ℝ := kappaConst d - δ_μ
  have hκ_lo_pos : 0 < κ_lo := by
    have : δ_μ ≤ kappaConst d / 2 := min_le_right _ _
    dsimp [κ_lo]; linarith
  have hκ_lo_dist : dist κ_lo (kappaConst d) < δ₁ := by
    rw [Real.dist_eq]
    have : δ_μ ≤ δ₁ / 2 := min_le_left _ _
    dsimp [κ_lo]; rw [abs_of_nonpos (by linarith)]; linarith
  have ha_close : |fermiL1 d * κ_lo ^ e - exchangeDensity d.toNat| < ε / 3 := by
    rw [← ha_eq]; exact hpow_close hκ_lo_dist
  obtain ⟨R₁, ε₁, hR₁, hε₁, happr⟩ :=
    Balanced.trial_negPart_approx d hκ_lo_pos.le (by positivity : 0 < ε / 3)
  let R₀ : ℝ := max R₁ (2 / ε₁ + 1)
  have hR₀_ge1 : 1 ≤ R₀ := hR₁.trans (le_max_left _ _)
  refine ⟨R₀, δ_μ, hR₀_ge1, hδ_μ, fun R μ hR hμ_close => ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (hR₀_ge1.trans hR)
  have hR_ge_R₁ : R₁ ≤ R := (le_max_left _ _).trans hR
  have hstop : ((2 ^ 1 * 1 : ℕ) : ℝ) / R ≤ ε₁ := by
    have h2 : 2 / ε₁ < R := lt_of_lt_of_le (by linarith) ((le_max_right R₁ _).trans hR)
    rw [div_le_iff₀ hR_pos]
    have := (div_lt_iff₀ hε₁).mp h2
    push_cast; linarith
  have htrial_close := happr R 1 1 hR_ge_R₁ le_rfl le_rfl hstop
  have hμ_ge : κ_lo ≤ μ := by
    dsimp [κ_lo]; linarith [(abs_le.mp hμ_close).1]
  have hmono := Balanced.trialNegPartIntegral_mono d hR_pos.le 1 1 hμ_ge
  have htrial_ge : exchangeDensity d.toNat - 2 * (ε / 3) ≤
      Balanced.trialNegPartIntegral d R 1 1 μ := by
    have h1 := (abs_lt.mp ha_close).1
    have h2 := (abs_lt.mp htrial_close).1
    linarith
  -- Now use Riemann-sum convergence as `L → ∞` at fixed `(R, μ)`:
  let f : HubbardTexture.TorMom d.toNat → ℝ :=
    fun p => max 0 (μ - R ^ 2 * multiW d 1 1 p)
  have hf_cont : Continuous f :=
    continuous_const.max (continuous_const.sub (continuous_const.mul (multiW_continuous d 1 1)))
  have hL_top : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun _ hn => Nat.le_add_right_of_le hn⟩
  have hriem := (@tendsto_torus_riemann_sum d f hf_cont (fun n => n + 1)
    (fun n => ⟨Nat.succ_ne_zero n⟩) hL_top).const_mul (R ^ d.toNat)
  rw [Metric.tendsto_atTop] at hriem
  obtain ⟨N, hN⟩ := hriem (ε / 3) (by positivity)
  refine ⟨N + 1, by omega, fun L _ hL => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, L = m + 1 := ⟨L - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hmN : N ≤ m := by omega
  have hdist := hN m hmN
  rw [Real.dist_eq] at hdist
  have hval : R ^ d.toNat *
      ((∑ k : Sites d (m + 1), f (Pair.frequency d (m + 1) k)) /
        (torusSites d (m + 1) : ℝ)) = seaBulkDensity d (m + 1) R μ := rfl
  have hint : R ^ d.toNat * (∫ p : HubbardTexture.TorMom d.toNat, f p) =
      Balanced.trialNegPartIntegral d R 1 1 μ := rfl
  rw [hval, hint] at hdist
  have hlo := (abs_lt.mp hdist).1
  unfold seaBulkDefect
  exact max_le hε.le (by linarith)

/-! ## Section 5: End-to-end Section 13.3 sea energy bound (`g:eq:seaprice`) -/

/-- The price of the actual lifts in the wave, provided their patchwise
spin differences satisfy the stated bound. -/
theorem section13_sea_energy_for_lift {d : Dim} {L : ℕ} [NeZero L]
    {R w μ : ℝ} (hR : 0 < R) (hw : 0 < w) (hRL : R ≤ (L : ℝ)) (hμ : 0 ≤ μ)
    (hwR : 64 ≤ w * R) (hwL : w * R ≤ 32 * (L : ℝ))
    (I I' : Region d L)
    (n : Sites d L → Fin 3 → ℝ) (ψ : Sites d L → ℝ)
    (χ : Option (Sites d L) → Sites d L → Spinor)
    (hu : ∀ k x, ψ x * seaTheta ⌊w * R / 32⌋₊ R w I I' k x ≠ 0 → sq2 (χ k x) = 1)
    (hlip : ∀ k x y, ψ x * seaTheta ⌊w * R / 32⌋₊ R w I I' k x ≠ 0 →
      ψ y * seaTheta ⌊w * R / 32⌋₊ R w I I' k y ≠ 0 →
      sq2 (χ k y - χ k x) ≤ (1 / 3 : ℝ) * ∑ b : Fin 3, (n y b - n x b) ^ 2) :
    let r := ⌊w * R / 32⌋₊
    let θ := seaTheta r R w I I'
    let M := nnFermiModes d L R μ
    let G := torusSeaR d L M
    let ρ := seaModeDensity d L R μ
    let ρ_cap := ((Real.sqrt μ + 2) / 2) ^ d.toNat
    (R ^ 2 * ∑ a : Fin d.toNat, ∑ x : Sites d L, ∑ k : Option (Sites d L), ∑ z : Sites d L,
        sq2 ((G (x + Pi.single a 1) z : ℂ) • seaModVec ψ θ χ k (x + Pi.single a 1) -
          (G x z : ℂ) • seaModVec ψ θ χ k x)) -
      μ * (ρ * ∑ x : Sites d L, (ψ x) ^ 2) ≤
      ((-exchangeDensity d.toNat + seaBulkDefect d L R μ) *
          ∑ x : Sites d L, (ψ x) ^ 2) / R ^ d.toNat +
        ρ_cap * (∑ a : Fin d.toNat, ∑ x : Sites d L,
          let y := x + Pi.single a 1;
          (R ^ 2 * (ψ y - ψ x) ^ 2 +
            (1 / 6 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (R ^ 2 * vecNormSq (n y - n x)) +
            (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) *
              (if 4 * w ≤ rescaledDist R I x ∧ 4 * w ≤ rescaledDist R I' x ∧
                  4 * w ≤ rescaledDist R I y ∧ 4 * w ≤ rescaledDist R I' y
                then 0 else seaPartGradConst d / w ^ 2))) / R ^ d.toNat := by
  intro r θ M G ρ ρ_cap
  have hprice := nn_sea_price_for_lift (κ := μ) hR (Finset.univ : Finset (Option (Sites d L)))
    n ψ θ (fun x _ => sum_seaTheta_sq r R w I I' x) χ (fun k _ => hu k) (fun k _ => hlip k)
  have hbulk_le :
      -((∑ k : Sites d L, max 0 (μ - R ^ 2 * multiW d 1 1 (Pair.frequency d L k))) /
          (torusSites d L : ℝ)) * (∑ x : Sites d L, (ψ x) ^ 2) ≤
      ((-exchangeDensity d.toNat + seaBulkDefect d L R μ) *
        ∑ x : Sites d L, (ψ x) ^ 2) / R ^ d.toNat := by
    have hRd : 0 < R ^ d.toNat := pow_pos hR _
    have hsum_nn : 0 ≤ ∑ x : Sites d L, (ψ x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_right (neg_seaBulkDensity_le d L R μ) hsum_nn
    have h2 := div_le_div_of_nonneg_right h1 hRd.le
    refine le_trans (le_of_eq ?_) h2
    unfold seaBulkDensity
    field_simp [hRd.ne']
  have hρ_le : ρ ≤ ρ_cap / R ^ d.toNat := seaModeDensity_le d L hR hRL hμ
  have hgrad_pt : ∀ a : Fin d.toNat, ∀ x : Sites d L,
      let y := x + Pi.single a 1;
      R ^ 2 * ((ψ y - ψ x) ^ 2 +
        (1 / 6 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (∑ b : Fin 3, (n y b - n x b) ^ 2) +
        (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (∑ k : Option (Sites d L), (θ k y - θ k x) ^ 2)) ≤
      (let y := x + Pi.single a 1;
        R ^ 2 * (ψ y - ψ x) ^ 2 +
          (1 / 6 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (R ^ 2 * vecNormSq (n y - n x)) +
          (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) *
            (if 4 * w ≤ rescaledDist R I x ∧ 4 * w ≤ rescaledDist R I' x ∧
                4 * w ≤ rescaledDist R I y ∧ 4 * w ≤ rescaledDist R I' y
              then 0 else seaPartGradConst d / w ^ 2)) := by
    intro a x
    dsimp only
    have hadj : torusMaxDist x (x + Pi.single a 1) ≤ 1 := torusMaxDist_add_single_le_one x a
    have hθ_bd : R ^ 2 * (∑ k : Option (Sites d L), (θ k (x + Pi.single a 1) - θ k x) ^ 2) ≤
        if 4 * w ≤ rescaledDist R I x ∧ 4 * w ≤ rescaledDist R I' x ∧
            4 * w ≤ rescaledDist R I (x + Pi.single a 1) ∧
            4 * w ≤ rescaledDist R I' (x + Pi.single a 1)
        then 0 else seaPartGradConst d / w ^ 2 := by
      split_ifs with hdeep
      · rw [sum_seaTheta_diff_sq_zero_of_deep r hw hdeep.1 hdeep.2.1 hdeep.2.2.1 hdeep.2.2.2,
          mul_zero]
      · exact rescaled_sum_seaTheta_diff_sq_le hR hw hwR hwL I I' hadj
    have hψ_nn : 0 ≤ (1 / 2 : ℝ) * (ψ x ^ 2 + ψ (x + Pi.single a 1) ^ 2) := by positivity
    have hm := mul_le_mul_of_nonneg_left hθ_bd hψ_nn
    have hn_eq : ∑ b : Fin 3, (n (x + Pi.single a 1) b - n x b) ^ 2 =
        vecNormSq (n (x + Pi.single a 1) - n x) := rfl
    rw [hn_eq]
    linarith
  have hgrad_sum :
      ρ * R ^ 2 * (∑ a : Fin d.toNat, ∑ x : Sites d L,
        let y := x + Pi.single a 1;
        ((ψ y - ψ x) ^ 2 +
          (1 / 6 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (∑ b : Fin 3, (n y b - n x b) ^ 2) +
          (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (∑ k : Option (Sites d L), (θ k y - θ k x) ^ 2))) ≤
      ρ_cap * (∑ a : Fin d.toNat, ∑ x : Sites d L,
        let y := x + Pi.single a 1;
        (R ^ 2 * (ψ y - ψ x) ^ 2 +
          (1 / 6 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (R ^ 2 * vecNormSq (n y - n x)) +
          (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) *
            (if 4 * w ≤ rescaledDist R I x ∧ 4 * w ≤ rescaledDist R I' x ∧
                4 * w ≤ rescaledDist R I y ∧ 4 * w ≤ rescaledDist R I' y
              then 0 else seaPartGradConst d / w ^ 2))) / R ^ d.toNat := by
    have hρ_nn : 0 ≤ ρ := seaModeDensity_nonneg d L R μ
    have hR2_in : R ^ 2 * (∑ a : Fin d.toNat, ∑ x : Sites d L,
        let y := x + Pi.single a 1;
        ((ψ y - ψ x) ^ 2 +
          (1 / 6 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (∑ b : Fin 3, (n y b - n x b) ^ 2) +
          (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (∑ k : Option (Sites d L), (θ k y - θ k x) ^ 2))) ≤
        ∑ a : Fin d.toNat, ∑ x : Sites d L,
          let y := x + Pi.single a 1;
          (R ^ 2 * (ψ y - ψ x) ^ 2 +
            (1 / 6 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (R ^ 2 * vecNormSq (n y - n x)) +
            (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) *
              (if 4 * w ≤ rescaledDist R I x ∧ 4 * w ≤ rescaledDist R I' x ∧
                  4 * w ≤ rescaledDist R I y ∧ 4 * w ≤ rescaledDist R I' y
                then 0 else seaPartGradConst d / w ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => hgrad_pt a x
    have hRHS_nn : 0 ≤ ∑ a : Fin d.toNat, ∑ x : Sites d L,
        let y := x + Pi.single a 1;
        (R ^ 2 * (ψ y - ψ x) ^ 2 +
          (1 / 6 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (R ^ 2 * vecNormSq (n y - n x)) +
          (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) *
            (if 4 * w ≤ rescaledDist R I x ∧ 4 * w ≤ rescaledDist R I' x ∧
                4 * w ≤ rescaledDist R I y ∧ 4 * w ≤ rescaledDist R I' y
              then 0 else seaPartGradConst d / w ^ 2)) := by
      refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => ?_
      dsimp only
      have hif_nn : 0 ≤ (if 4 * w ≤ rescaledDist R I x ∧ 4 * w ≤ rescaledDist R I' x ∧
          4 * w ≤ rescaledDist R I (x + Pi.single a 1) ∧
          4 * w ≤ rescaledDist R I' (x + Pi.single a 1)
          then (0 : ℝ) else seaPartGradConst d / w ^ 2) := by
        split_ifs
        · exact le_rfl
        · have := seaPartGradConst_pos d; positivity
      have := vecNormSq_nonneg (n (x + Pi.single a 1) - n x)
      positivity
    rw [mul_assoc ρ (R ^ 2)]
    calc ρ * (R ^ 2 * _)
        ≤ ρ * _ := mul_le_mul_of_nonneg_left hR2_in hρ_nn
      _ ≤ (ρ_cap / R ^ d.toNat) * _ := mul_le_mul_of_nonneg_right hρ_le hRHS_nn
      _ = _ := by ring
  exact hprice.trans (add_le_add hbulk_le hgrad_sum)

/-- Complete Section 13.3 Fermi-sea energy bound (`g:eq:seaprice`) on `(ℤ / Lℤ)^d`:
given any unit spin direction field `ñ` on `Sites d L` that varies by `|ñ(x) - ñ(y)| ≤ 1` across
each active patch of `seaTheta r R w I I'` (where `r = ⌊w R / 32⌋₊`), the spectral-projector lift
constructs spinors `χ_k` such that the rescaled sea kinetic-minus-chemical-potential energy is
bounded by `(-a + seaBulkDefect) ∫ ψ² + C_ρ ∫ (|∇ψ|² + ψ² |∇ñ|² + (C_θ / w²) ψ²)` with `θ_k`
gradient vanishing wherever `u, u' ≥ 4w`. -/
theorem section13_sea_energy_le {d : Dim} {L : ℕ} [NeZero L]
    {R w μ : ℝ} (hR : 0 < R) (hw : 0 < w) (hRL : R ≤ (L : ℝ)) (hμ : 0 ≤ μ)
    (hwR : 64 ≤ w * R) (hwL : w * R ≤ 32 * (L : ℝ))
    (I I' : Region d L)
    (n : Sites d L → Fin 3 → ℝ) (hn : ∀ x, vecNormSq (n x) = 1)
    (ψ : Sites d L → ℝ)
    (hvar : ∀ k : Option (Sites d L), ∀ x y : Sites d L,
      ψ x * seaTheta ⌊w * R / 32⌋₊ R w I I' k x ≠ 0 →
      ψ y * seaTheta ⌊w * R / 32⌋₊ R w I I' k y ≠ 0 →
      vecNormSq (n x - n y) ≤ 1) :
    let r := ⌊w * R / 32⌋₊
    let θ := seaTheta r R w I I'
    let M := nnFermiModes d L R μ
    let G := torusSeaR d L M
    let ρ := seaModeDensity d L R μ
    let ρ_cap := ((Real.sqrt μ + 2) / 2) ^ d.toNat
    ∃ χ : Option (Sites d L) → Sites d L → Spinor,
      (∀ k : Option (Sites d L), ∀ x : Sites d L,
        ψ x * θ k x ≠ 0 → ∑ i : Fin 2, ‖χ k x i‖ ^ 2 = 1) ∧
      (∀ k : Option (Sites d L), ∀ x : Sites d L,
        ψ x * θ k x ≠ 0 → blochVec (χ k x) = n x) ∧
      (R ^ 2 * ∑ a : Fin d.toNat, ∑ x : Sites d L, ∑ k : Option (Sites d L), ∑ z : Sites d L,
          sq2 ((G (x + Pi.single a 1) z : ℂ) • seaModVec ψ θ χ k (x + Pi.single a 1) -
            (G x z : ℂ) • seaModVec ψ θ χ k x)) -
        μ * (ρ * ∑ x : Sites d L, (ψ x) ^ 2) ≤
        ((-exchangeDensity d.toNat + seaBulkDefect d L R μ) *
            ∑ x : Sites d L, (ψ x) ^ 2) / R ^ d.toNat +
          ρ_cap * (∑ a : Fin d.toNat, ∑ x : Sites d L,
            let y := x + Pi.single a 1;
            (R ^ 2 * (ψ y - ψ x) ^ 2 +
              (1 / 6 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) * (R ^ 2 * vecNormSq (n y - n x)) +
              (1 / 2 : ℝ) * (ψ x ^ 2 + ψ y ^ 2) *
                (if 4 * w ≤ rescaledDist R I x ∧ 4 * w ≤ rescaledDist R I' x ∧
                    4 * w ≤ rescaledDist R I y ∧ 4 * w ≤ rescaledDist R I' y
                  then 0 else seaPartGradConst d / w ^ 2))) / R ^ d.toNat := by
  intro r θ M G ρ ρ_cap
  classical
  have hlift (k : Option (Sites d L)) : ∃ χk : Sites d L → Spinor,
      (∀ x, ψ x * θ k x ≠ 0 → sq2 (χk x) = 1) ∧
      (∀ x, ψ x * θ k x ≠ 0 → blochVec (χk x) = n x) ∧
      (∀ x y, ψ x * θ k x ≠ 0 → ψ y * θ k y ≠ 0 →
        sq2 (χk y - χk x) ≤ (1 / 3 : ℝ) * ∑ b : Fin 3, (n y b - n x b) ^ 2) := by
    let S := Finset.univ.filter fun x => ψ x * θ k x ≠ 0
    obtain ⟨χk, hunit, hbloch, _, hlip, _⟩ :=
      local_spinor_lift S n (fun x _ => hn x)
        (fun x hx y hy => hvar k x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
    have hm (x) (h : ψ x * θ k x ≠ 0) : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    exact ⟨χk,fun x hx => hunit x (hm x hx),fun x hx => hbloch x (hm x hx),
      fun x y hx hy => hlip y (hm y hy) x (hm x hx)⟩
  choose χ hχ using hlift
  exact ⟨χ,fun k => (hχ k).1,fun k => (hχ k).2.1,
    section13_sea_energy_for_lift hR hw hRL hμ hwR hwL I I' n ψ χ
      (fun k => (hχ k).1) (fun k => (hχ k).2.2)⟩

end GluePrice
end WeakExchange
