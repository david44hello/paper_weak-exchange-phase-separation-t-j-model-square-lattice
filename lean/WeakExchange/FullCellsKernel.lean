-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Ellipticity
public import WeakExchange.Surface
public import WeakExchange.Whitney
public import WeakExchange.SingleSpin
import Mathlib

/-!
# Spatial kernel, mean spin gradient, and texture matrix bounds on E-full cells

Establishes the geometric margin properties of cells `K` and enlarged cells `B_K`,
the `E`-full cell criterion on `B' = B_K ∩ E` (Section 12.2), the deep-interior
Whitney convolution kernel support, `L¹`, and `L²` gradient bounds (from Lemma 9.1(d)),
the uniform-in-`R` mean spin and spin-gradient bounds for `N = 𝒮 n` (first part of
Lemma 12.3), and the resulting operator bounds for `M - P_p` and `∇ M`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped BigOperators Matrix ComplexConjugate

/-! ### Common integer lift and cell margin lemmas -/

section CellGeometry
variable {d : Dim} {L : ℕ} [NeZero L]

/-- A subset `B ⊆ Sites d L` admits a common integer lift if all pairwise coordinate
differences on `B` agree with `windowCoord` (no periodic wraparound on `B × B`). -/
def CommonLift (B : Region d L) : Prop :=
  ∃ lift : Sites d L → (Fin d.toNat → ℤ),
    ∀ x ∈ B, ∀ y ∈ B, ∀ j : Fin d.toNat,
      windowCoord (x j - y j) = lift x j - lift y j

omit [NeZero L] in
lemma CommonLift.mono {B B' : Region d L} (h : CommonLift B) (hsub : B' ⊆ B) :
    CommonLift B' := by
  rcases h with ⟨lift, hlift⟩
  exact ⟨lift, fun x hx y hy j => hlift x (hsub hx) y (hsub hy) j⟩

lemma windowCoord_coe_zmod (a : ZMod L) : (windowCoord a : ZMod L) = a := by
  unfold windowCoord
  split_ifs
  · rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val a
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_self, sub_zero]

lemma windowCoord_two_mul_bounds (a : ZMod L) :
    -(L : ℤ) ≤ 2 * windowCoord a ∧ 2 * windowCoord a < (L : ℤ) := by
  have hlt : a.val < L := ZMod.val_lt a
  unfold windowCoord
  split_ifs with h
  · omega
  · omega

/-- Uniqueness of `windowCoord`: any integer `m` with `(m : ZMod L) = a` and
`-L ≤ 2 m < L` equals `windowCoord a`. -/
lemma windowCoord_eq_of_cast {a : ZMod L} {m : ℤ}
    (hcast : (m : ZMod L) = a) (hlo : -(L : ℤ) ≤ 2 * m) (hhi : 2 * m < (L : ℤ)) :
    windowCoord a = m := by
  have hwc_cast : (windowCoord a : ZMod L) = (m : ZMod L) :=
    (windowCoord_coe_zmod a).trans hcast.symm
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hwc_cast
  rcases hwc_cast with ⟨q, hq⟩
  have hwb := windowCoord_two_mul_bounds a
  have hLpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast NeZero.pos L
  have hq0 : q = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hq1 : q ≤ -1 := by omega
      nlinarith
    · have hq1 : 1 ≤ q := by omega
      nlinarith
  rw [hq0, mul_zero] at hq
  linarith

lemma coordDist_intCast_zero_le (m : ℤ) :
    Whitney.coordDist (m : ZMod L) 0 ≤ m.natAbs := by
  have hnat : ∀ n : ℕ, Whitney.coordDist (n : ZMod L) 0 ≤ n := by
    intro n
    unfold Whitney.coordDist
    rw [sub_zero]
    refine (min_le_left _ _).trans ?_
    rw [ZMod.val_natCast]
    exact Nat.mod_le n L
  let k : ℕ := m.natAbs
  change Whitney.coordDist (m : ZMod L) 0 ≤ k
  rcases Int.natAbs_eq m with hm | hm
  · rw [hm, Int.cast_natCast]
    exact hnat k
  · rw [hm, Int.cast_neg, Int.cast_natCast]
    have hneg : Whitney.coordDist (-(k : ZMod L)) 0 =
        Whitney.coordDist 0 (k : ZMod L) := by
      unfold Whitney.coordDist
      simp
    rw [hneg, Whitney.coordDist_comm]
    exact hnat k

lemma exists_int_offset_of_coordDist (a b : ZMod L) :
    ∃ m : ℤ, (m : ZMod L) = a - b ∧ m.natAbs = Whitney.coordDist a b := by
  unfold Whitney.coordDist
  set u := a - b
  by_cases h : u.val ≤ L - u.val
  · refine ⟨(u.val : ℤ), ?_, ?_⟩
    · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    · rw [Nat.min_eq_left h, Int.natAbs_natCast]
  · refine ⟨-((L - u.val : ℕ) : ℤ), ?_, ?_⟩
    · have hle : u.val ≤ L := (ZMod.val_lt u).le
      rw [Int.cast_neg, Int.cast_natCast, Nat.cast_sub hle,
        ZMod.natCast_self, ZMod.natCast_zmod_val]
      ring
    · rw [Nat.min_eq_right (le_of_not_ge h), Int.natAbs_neg, Int.natAbs_natCast]

namespace Cells
variable {R w : ℝ} (K : Cells d L R w)

lemma box_card_eq (z : Sites d L) : (K.box z).card = K.k ^ d.toNat := by
  have hkL : K.k ≤ L := Nat.le_of_dvd (NeZero.pos L) K.divides
  exact Whitney.cube_card hkL z

lemma box_card_le (z : Sites d L) : (K.box z).card ≤ K.k ^ d.toNat :=
  (K.box_card_eq z).le

lemma vol_box_le (hR : 0 < R) (z : Sites d L) :
    vol d R (K.box z) ≤ (w / 4) ^ d.toNat := by
  unfold vol
  have hcard : ((K.box z).card : ℝ) ≤ (K.k : ℝ) ^ d.toNat := by
    exact_mod_cast K.box_card_le z
  have hk : (K.k : ℝ) ≤ (w / 4) * R := by linarith [K.size.2]
  have hpow : (K.k : ℝ) ^ d.toNat ≤ ((w / 4) * R) ^ d.toNat :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hk _
  rw [div_le_iff₀ (pow_pos hR _), ← mul_pow]
  exact hcard.trans hpow

lemma box_subset_large_full (z : Sites d L) :
    K.box z ⊆ K.large z := by
  classical
  intro x hx
  have hx_lt : ∀ j, (x j - z j).val < K.k := (Finset.mem_filter.mp hx).2
  change x ∈ Finset.univ.filter _
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
  refine ⟨((x j - z j).val : ℤ), by rw [Int.cast_natCast, ZMod.natCast_zmod_val], ?_, ?_⟩
  · rw [Int.cast_natCast]
    have h0 : (0 : ℝ) ≤ ((x j - z j).val : ℝ) := Nat.cast_nonneg _
    have hk : (K.k : ℝ) ≤ w * R / 4 := K.size.2
    nlinarith
  · rw [Int.cast_natCast]
    have hj_nat : (x j - z j).val + 1 ≤ K.k := hx_lt j
    have hj : ((x j - z j).val : ℝ) + 1 ≤ (K.k : ℝ) := by exact_mod_cast hj_nat
    have hk : (K.k : ℝ) ≤ w * R / 4 := K.size.2
    nlinarith

/-- Every site of `K.box z` lies at torus maximum-norm distance at least `19 w R`
from `(K.large z)ᶜ` (in particular at distance at least `R` when `w ≥ 1`). -/
lemma box_subset_away_large_compl (z : Sites d L) :
    K.box z ⊆ away d (19 * w * R) (K.large z)ᶜ := by
  classical
  intro x hx
  have hx_lt : ∀ j, (x j - z j).val < K.k := (Finset.mem_filter.mp hx).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy => ?_⟩
  by_contra hlt
  push Not at hlt
  have hy_large : y ∈ K.large z := by
    change y ∈ Finset.univ.filter _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    obtain ⟨m, hm_cast, hm_abs⟩ := exists_int_offset_of_coordDist (y j) (x j)
    have hm_le : |(m : ℝ)| < 19 * w * R := by
      have h1 : (Whitney.coordDist (y j) (x j) : ℝ) ≤ (torusMaxDist x y : ℝ) := by
        rw [Whitney.coordDist_comm]
        exact_mod_cast Whitney.coordDist_le_torusMaxDist x y j
      have h2 : |(m : ℝ)| = (m.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [h2, hm_abs]
      exact h1.trans_lt hlt
    let mx : ℤ := ((x j - z j).val : ℤ)
    have hmx_real : (mx : ℝ) = ((x j - z j).val : ℝ) := Int.cast_natCast _
    refine ⟨mx + m, ?_, ?_, ?_⟩
    · rw [Int.cast_add, show (mx : ZMod L) = x j - z j by
        dsimp [mx]; rw [Int.cast_natCast, ZMod.natCast_zmod_val], hm_cast]
      ring
    · rw [Int.cast_add, hmx_real]
      have hmx0 : (0 : ℝ) ≤ ((x j - z j).val : ℝ) := Nat.cast_nonneg _
      have hk : (K.k : ℝ) ≤ w * R / 4 := K.size.2
      have hmlo := (abs_lt.mp hm_le).1
      nlinarith
    · rw [Int.cast_add, hmx_real]
      have hj_nat : (x j - z j).val + 1 ≤ K.k := hx_lt j
      have hj : ((x j - z j).val : ℝ) + 1 ≤ (K.k : ℝ) := by exact_mod_cast hj_nat
      have hk : (K.k : ℝ) ≤ w * R / 4 := K.size.2
      have hmhi := (abs_lt.mp hm_le).2
      nlinarith
  exact (Finset.mem_compl.mp hy) hy_large

/-- When `80 w R ≤ L`, the enlarged cell `K.large z` of side `40 w R` has diameter `< L / 2`
and therefore admits a `CommonLift`. -/
lemma large_commonLift (hL : 80 * w * R ≤ (L : ℝ)) (z : Sites d L) :
    CommonLift (K.large z) := by
  classical
  let pick (x : Sites d L) (j : Fin d.toNat) : ℤ :=
    if hx : x ∈ K.large z then Classical.choose ((Finset.mem_filter.mp hx).2 j) else 0
  refine ⟨pick, fun x hx y hy j => ?_⟩
  have hpx := Classical.choose_spec ((Finset.mem_filter.mp hx).2 j)
  have hpy := Classical.choose_spec ((Finset.mem_filter.mp hy).2 j)
  simp only [pick, hx, hy, ↓reduceDIte]
  set mx := Classical.choose ((Finset.mem_filter.mp hx).2 j)
  set my := Classical.choose ((Finset.mem_filter.mp hy).2 j)
  apply windowCoord_eq_of_cast
  · push_cast
    rw [hpx.1, hpy.1]
    ring
  · have : -(40 * w * R) < ((mx - my : ℤ) : ℝ) := by push_cast; linarith [hpx.2.1, hpy.2.2]
    have hreal : -(L : ℝ) < (2 * (mx - my) : ℝ) := by linarith
    have hint : -(L : ℤ) < 2 * (mx - my) := by exact_mod_cast hreal
    exact hint.le
  · have : ((mx - my : ℤ) : ℝ) < 40 * w * R := by push_cast; linarith [hpx.2.2, hpy.2.1]
    have hreal : ((2 * (mx - my) : ℤ) : ℝ) < (L : ℝ) := by push_cast; linarith
    exact_mod_cast hreal

/-- Upper bound on the rescaled volume of the enlarged box `K.large z` when `1 ≤ R` and `0 ≤ w`. -/
lemma vol_large_le_full (hR : 1 ≤ R) (hw : 0 ≤ w) (z : Sites d L) :
    vol d R (K.large z) ≤ (40 * w + 3) ^ d.toNat := by
  classical
  have hRpos : 0 < R := by linarith
  have hwR : 0 ≤ w * R := mul_nonneg hw hRpos.le
  let lo : ℤ := ⌊(K.k - (1 : ℝ)) / 2 - 20 * w * R⌋
  let hi : ℤ := ⌈(K.k - (1 : ℝ)) / 2 + 20 * w * R⌉
  let I : Finset ℤ := Finset.Icc lo hi
  let BoxZ : Finset (Fin d.toNat → ℤ) := Fintype.piFinset fun _ : Fin d.toNat => I
  have hsub : K.large z ⊆ BoxZ.image (fun v => z + Whitney.shiftSite (L := L) v) := by
    intro x hx
    have hmem := (Finset.mem_filter.mp hx).2
    choose m hm_cast hm_lo hm_hi using hmem
    refine Finset.mem_image.mpr ⟨m, Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Int.floor_le_iff.mpr (by linarith [hm_lo j])
    · exact Int.le_ceil_iff.mpr (by linarith [hm_hi j])
    · funext j
      simp only [Pi.add_apply, Whitney.shiftSite, hm_cast j, add_sub_cancel]
  have hcard_le : (K.large z).card ≤ BoxZ.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hlo_le : (lo : ℝ) ≤ (K.k - (1 : ℝ)) / 2 - 20 * w * R := Int.floor_le _
  have hhi_ge : (K.k - (1 : ℝ)) / 2 + 20 * w * R ≤ (hi : ℝ) := Int.le_ceil _
  have hlo_gt : (K.k - (1 : ℝ)) / 2 - 20 * w * R - 1 < (lo : ℝ) := Int.sub_one_lt_floor _
  have hhi_lt : (hi : ℝ) < (K.k - (1 : ℝ)) / 2 + 20 * w * R + 1 := Int.ceil_lt_add_one _
  have hI_card : (I.card : ℝ) ≤ (40 * w + 3) * R := by
    dsimp only [I]
    rw [Int.card_Icc]
    have hnn : 0 ≤ hi + 1 - lo := by
      have hpos_r : (0 : ℝ) < ((hi + 1 - lo : ℤ) : ℝ) := by push_cast; linarith
      have hpos_z : (0 : ℤ) < hi + 1 - lo := by exact_mod_cast hpos_r
      omega
    have hnat_cast : (((hi + 1 - lo).toNat : ℕ) : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
    rw [hnat_cast]
    push_cast
    linarith
  have hBox_card : (BoxZ.card : ℝ) ≤ ((40 * w + 3) * R) ^ d.toNat := by
    dsimp only [BoxZ]
    rw [Fintype.card_piFinset_const, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hI_card _
  unfold vol
  rw [div_le_iff₀ (pow_pos hRpos _), ← mul_pow]
  exact (Nat.cast_le.mpr hcard_le).trans hBox_card

end Cells
end CellGeometry

/-! ### The `E`-full cell criterion (Section 12.2) -/

section EFull
variable {d : Dim} {L : ℕ} [NeZero L]

/-- A box `B` is `E`-full with reference unit spinor `χ₀` (direction `p = blochVec χ₀`) for a
spin-direction field `n` and one-particle density matrix `Γ` if on `B' = B ∩ E` both the
rescaled `L²` spin oscillation and the compressed trace-norm discrepancy from `ballKernel`
are at most `η'`. Unlike `Pair.full`, no `Ω` occupancy condition enters. -/
def IsEFull (d : Dim) {L : ℕ} [NeZero L] (R η' : ℝ) (B E : Region d L)
    (n : Sites d L → Fin 3 → ℝ) (Γ : Kernel d L) (χ₀ : Spinor) : Prop :=
  (∑ i : Fin 2, ‖χ₀ i‖ ^ 2) = 1 ∧
    (∑ x ∈ B ∩ E, ∑ j : Fin 3, (n x j - blochVec χ₀ j) ^ 2) / R ^ d.toNat ≤ η' ∧
    Holes.matTraceNorm (Pair.block (d := d) (B ∩ E) (Γ - Pair.ballKernel d L R χ₀)) ≤ η'

/-- Existential `E`-full predicate on `B' = B ∩ E` (Section 12.2). -/
def EFull (d : Dim) {L : ℕ} [NeZero L] (R η' : ℝ) (B E : Region d L)
    (n : Sites d L → Fin 3 → ℝ) (Γ : Kernel d L) : Prop :=
  ∃ χ₀ : Spinor, IsEFull d R η' B E n Γ χ₀

namespace Pair
variable (p : Pair d L)

/-- `E`-full criterion for a `Pair` with specified unit spinor `χ₀`. -/
def efullWith (R η' : ℝ) (B E : Region d L) (χ₀ : Spinor) : Prop :=
  IsEFull d R η' B E (fun x => blochVec (p.χ x)) p.Γ χ₀

/-- `E`-full criterion for a `Pair` (Section 12.2). -/
def efull (R η' : ℝ) (B E : Region d L) : Prop :=
  EFull d R η' B E (fun x => blochVec (p.χ x)) p.Γ

/-- `E`-empty criterion for a `Pair` (Section 12.2). -/
def eempty (η' : ℝ) (B E : Region d L) : Prop :=
  p.localTrace (B ∩ E) ≤ η'

/-- `E`-bad criterion for a `Pair` (Section 12.2). -/
def ebad (R η' : ℝ) (B E : Region d L) : Prop :=
  ¬p.efull R η' B E ∧ ¬p.eempty η' B E

end Pair
end EFull

/-! ### Deep-interior Whitney convolution kernel bounds -/

section SpatialKernel
variable {d : Dim} {L : ℕ} [NeZero L]

private lemma sum_subLeft_sites {M : Type*} [AddCommMonoid M]
    (x : Sites d L) (g : Sites d L → M) :
    (∑ y : Sites d L, g (x - y)) = ∑ z : Sites d L, g z := by
  refine Finset.sum_bij (fun (y : Sites d L) _ => x - y)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro y₁ _ y₂ _ h
    exact sub_right_injective h
  · intro z _
    exact ⟨x - z, Finset.mem_univ _, sub_sub_self x z⟩

lemma away_mono_dist {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (Y : Region d L) :
    away d r₂ Y ⊆ away d r₁ Y := by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun z hz => hr.trans ((Finset.mem_filter.mp hx).2 z hz)⟩

lemma mem_of_away_compl {r : ℝ} (hr : 0 < r) {Y : Region d L} {x : Sites d L}
    (hx : x ∈ away d r Yᶜ) : x ∈ Y := by
  by_contra hxY
  have h := (Finset.mem_filter.mp hx).2 x (Finset.mem_compl.mpr hxY)
  rw [Whitney.torusMaxDist_self, Nat.cast_zero] at h
  linarith

lemma mem_of_away_compl_of_dist_lt {r : ℝ} {Y : Region d L} {x y : Sites d L}
    (hx : x ∈ away d r Yᶜ) (hxy : (torusMaxDist x y : ℝ) < r) : y ∈ Y := by
  by_contra hyY
  have h := (Finset.mem_filter.mp hx).2 y (Finset.mem_compl.mpr hyY)
  linarith

lemma step_mem_away_of_away {r : ℝ} {Y : Region d L} {x : Sites d L}
    (hx : x ∈ away d r Y) (a : Fin d.toNat) :
    x + Pi.single a 1 ∈ away d (r - 1) Y := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => ?_⟩
  have hxz : r ≤ (torusMaxDist x z : ℝ) := (Finset.mem_filter.mp hx).2 z hz
  have hstep : torusMaxDist x (x + Pi.single a 1) ≤ 1 := by
    rw [Whitney.torusMaxDist_eq_sup_coordDist]
    refine Finset.sup_le fun j _ => ?_
    by_cases hja : j = a
    · subst hja
      simp only [Pi.add_apply, Pi.single_eq_same]
      have h1 : Whitney.coordDist (x j) (x j + 1) = Whitney.coordDist (1 : ZMod L) 0 := by
        rw [Whitney.coordDist_comm]
        unfold Whitney.coordDist
        have hsub : x j + 1 - x j = (1 : ZMod L) - 0 := by ring
        rw [hsub]
      rw [h1]
      simpa using coordDist_intCast_zero_le (L := L) (1 : ℤ)
    · simp [Pi.add_apply, Pi.single_eq_of_ne hja, Whitney.coordDist_self]
  have htri : (torusMaxDist x z : ℝ) ≤
      (torusMaxDist x (x + Pi.single a 1) : ℝ) + (torusMaxDist (x + Pi.single a 1) z : ℝ) := by
    exact_mod_cast Whitney.torusMaxDist_triangle x (x + Pi.single a 1) z
  have hstep_r : (torusMaxDist x (x + Pi.single a 1) : ℝ) ≤ 1 := by exact_mod_cast hstep
  linarith

/-- Lemma 9.1(d) expressed with `away d (2 * ζ * R) Eᶜ`, covering both `Eᶜ.Nonempty`
and `E = Finset.univ` (`Eᶜ = ∅`). -/
theorem whitneyKernel_eq_convKernel_of_away {ς ζ R : ℝ}
    (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (hac : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    {E : Region d L} {x : Sites d L}
    (hx : x ∈ away d (2 * ζ * R) Eᶜ) (y : Sites d L) :
    Whitney.whitneyKernel d L ς kc E x y = Whitney.whitneyConvKernel d L kc (x - y) := by
  by_cases hI : Eᶜ.Nonempty
  · obtain ⟨z, hz, hdist⟩ := Whitney.exists_mem_torusDist hI x
    have hr : 2 * ζ * R ≤ (Whitney.torusDist Eᶜ x : ℝ) := by
      rw [hdist]
      exact (Finset.mem_filter.mp hx).2 z hz
    exact Whitney.lemma_9_1_d_kernel hς₀ hς₁ hL hac hr y
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    apply Whitney.whitneyKernel_eq_convKernel_of_all_kc hL
    intro u _
    apply Whitney.gridCubeOf_kc_mem_whitneyCubes_of_admissible hL
    refine ⟨fun w _ => ?_, Or.inr fun _ _ z hz => ?_⟩
    · by_contra hw
      have : w ∈ (∅ : Region d L) := hI ▸ Finset.mem_compl.mpr hw
      exact Finset.notMem_empty w this
    · rw [hI] at hz
      exact False.elim (Finset.notMem_empty z hz)

theorem whitneyS_eq_conv_of_away {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {ς ζ R : ℝ} (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (hac : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    {E : Region d L} {x : Sites d L}
    (hx : x ∈ away d (2 * ζ * R) Eᶜ) (f : Sites d L → H) :
    Whitney.whitneyS d L ς kc E f x =
      ∑ y : Sites d L, Whitney.whitneyConvKernel d L kc (x - y) • f y := by
  rw [Whitney.whitneyS_eq_sum_univ_kernel]
  exact Finset.sum_congr rfl fun y _ => by
    rw [whitneyKernel_eq_convKernel_of_away hς₀ hς₁ hL hac hx y]

theorem whitneyS_eq_double_sum_of_away {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {ς ζ R : ℝ} (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (hac : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    {E : Region d L} {x : Sites d L}
    (hx : x ∈ away d (2 * ζ * R) Eᶜ) (f : Sites d L → H) :
    Whitney.whitneyS d L ς kc E f x =
      (((2 ^ kc : ℕ) : ℝ) ^ (2 * d.toNat))⁻¹ •
        ∑ v₁ ∈ Whitney.boxNonneg d (2 ^ kc), ∑ v₂ ∈ Whitney.boxNonpos d (2 ^ kc),
          f (x - Whitney.shiftSite (L := L) (v₁ + v₂)) := by
  rw [whitneyS_eq_conv_of_away hς₀ hς₁ hL hac hx f]
  unfold Whitney.whitneyConvKernel
  let P := Whitney.boxNonneg d (2 ^ kc) ×ˢ Whitney.boxNonpos d (2 ^ kc)
  have hfiber : ∑ y : Sites d L,
      ((((2 ^ kc : ℕ) : ℝ) ^ (2 * d.toNat))⁻¹ *
        ((P.filter fun p => Whitney.shiftSite (L := L) (p.1 + p.2) = x - y).card : ℝ)) • f y =
      (((2 ^ kc : ℕ) : ℝ) ^ (2 * d.toNat))⁻¹ •
        ∑ y : Sites d L, ∑ p ∈ P.filter (fun p => x - Whitney.shiftSite (L := L) (p.1 + p.2) = y),
          f (x - Whitney.shiftSite (L := L) (p.1 + p.2)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hfeq : P.filter (fun p => Whitney.shiftSite (L := L) (p.1 + p.2) = x - y) =
        P.filter (fun p => x - Whitney.shiftSite (L := L) (p.1 + p.2) = y) := by
      ext p
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      constructor <;> intro h <;> linear_combination -h
    rw [hfeq]
    have hinner : ∑ p ∈ P.filter (fun p => x - Whitney.shiftSite (L := L) (p.1 + p.2) = y),
        f (x - Whitney.shiftSite (L := L) (p.1 + p.2)) =
        ∑ _p ∈ P.filter (fun p => x - Whitney.shiftSite (L := L) (p.1 + p.2) = y), f y :=
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [hinner, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [hfiber, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _),
    Finset.sum_product]

/-- Support radius of `whitneyConvKernel`: if `K(x - y) ≠ 0`, then `torusMaxDist x y < 2^kc`. -/
lemma torusMaxDist_lt_of_whitneyConvKernel_ne_zero {kc : ℕ} {x y : Sites d L}
    (hne : Whitney.whitneyConvKernel d L kc (x - y) ≠ 0) :
    torusMaxDist x y < 2 ^ kc := by
  unfold Whitney.whitneyConvKernel at hne
  have hcard_ne : ((Whitney.boxNonneg d (2 ^ kc) ×ˢ Whitney.boxNonpos d (2 ^ kc)).filter
      fun p => Whitney.shiftSite (L := L) (p.1 + p.2) = x - y).card ≠ 0 := by
    intro h0
    simp [h0] at hne
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard_ne)
  rcases Finset.mem_filter.mp hp with ⟨hpP, hshift⟩
  rcases Finset.mem_product.mp hpP with ⟨hv₁, hv₂⟩
  rw [Whitney.torusMaxDist_eq_sup_coordDist]
  have hac_pos : 0 < 2 ^ kc := by positivity
  refine (Finset.sup_lt_iff hac_pos).mpr fun j _ => ?_
  rcases Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hv₁ j) with ⟨h1lo, h1hi⟩
  rcases Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hv₂ j) with ⟨h2lo, h2hi⟩
  have hcj : Whitney.coordDist (x j) (y j) =
      Whitney.coordDist (((p.1 j + p.2 j : ℤ)) : ZMod L) 0 := by
    have hj : ((p.1 j + p.2 j : ℤ) : ZMod L) = x j - y j := by
      simpa [Whitney.shiftSite] using congrFun hshift j
    unfold Whitney.coordDist
    rw [sub_zero, hj]
  rw [hcj]
  refine (coordDist_intCast_zero_le (p.1 j + p.2 j)).trans_lt ?_
  omega

/-- Every nonzero point of `whitneyConvKernel` or its shifted difference lies in the image
of `[-2^kc, 2^kc)^d` under `shiftSite`, which has cardinality at most `(2 * 2^kc)^d`. -/
lemma whitneyConvKernel_grad_support_card_le (kc : ℕ) (a : Fin d.toNat) :
    ((Finset.univ : Finset (Sites d L)).filter fun z =>
      Whitney.whitneyConvKernel d L kc (z + Pi.single a 1) -
        Whitney.whitneyConvKernel d L kc z ≠ 0).card ≤ (2 * 2 ^ kc) ^ d.toNat := by
  let ac : ℕ := 2 ^ kc
  let B : Finset (Fin d.toNat → ℤ) :=
    Fintype.piFinset fun _ : Fin d.toNat => Finset.Ico (-(ac : ℤ)) (ac : ℤ)
  have hB_card : B.card = (2 * ac) ^ d.toNat := by
    dsimp only [B]
    rw [Fintype.card_piFinset_const, Int.card_Ico]
    congr 1
    omega
  have hsub : ((Finset.univ : Finset (Sites d L)).filter fun z =>
      Whitney.whitneyConvKernel d L kc (z + Pi.single a 1) -
        Whitney.whitneyConvKernel d L kc z ≠ 0) ⊆
      B.image (Whitney.shiftSite (L := L)) := by
    intro z hz
    have hne := (Finset.mem_filter.mp hz).2
    have hor : Whitney.whitneyConvKernel d L kc (z + Pi.single a 1) ≠ 0 ∨
        Whitney.whitneyConvKernel d L kc z ≠ 0 := by
      by_contra hboth
      push Not at hboth
      rw [hboth.1, hboth.2, sub_self] at hne
      exact hne rfl
    rcases hor with h1 | h2
    · unfold Whitney.whitneyConvKernel at h1
      have hc : ((Whitney.boxNonneg d ac ×ˢ Whitney.boxNonpos d ac).filter
          fun p => Whitney.shiftSite (L := L) (p.1 + p.2) = z + Pi.single a 1).card ≠ 0 := by
        intro h0; simp [ac, h0] at h1
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
      rcases Finset.mem_filter.mp hp with ⟨hpP, hshift⟩
      rcases Finset.mem_product.mp hpP with ⟨hv₁, hv₂⟩
      let ea : Fin d.toNat → ℤ := Pi.single a 1
      refine Finset.mem_image.mpr ⟨p.1 + p.2 - ea, Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
      · rcases Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hv₁ j) with ⟨h1lo, h1hi⟩
        rcases Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hv₂ j) with ⟨h2lo, h2hi⟩
        rw [Finset.mem_Ico]
        by_cases hja : j = a
        · subst hja; simp only [Pi.sub_apply, Pi.add_apply, ea, Pi.single_eq_same]; omega
        · simp only [Pi.sub_apply, Pi.add_apply, ea, Pi.single_eq_of_ne hja]; omega
      · funext j
        have hj := congrFun hshift j
        by_cases hja : j = a
        · subst hja
          simp only [Whitney.shiftSite, Pi.sub_apply, Pi.add_apply, ea, Pi.single_eq_same,
            Int.cast_sub, Int.cast_one] at hj ⊢
          linear_combination hj
        · simp only [Whitney.shiftSite, Pi.sub_apply, Pi.add_apply, ea,
            Pi.single_eq_of_ne hja, sub_zero, add_zero] at hj ⊢
          exact hj
    · unfold Whitney.whitneyConvKernel at h2
      have hc : ((Whitney.boxNonneg d ac ×ˢ Whitney.boxNonpos d ac).filter
          fun p => Whitney.shiftSite (L := L) (p.1 + p.2) = z).card ≠ 0 := by
        intro h0; simp [ac, h0] at h2
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
      rcases Finset.mem_filter.mp hp with ⟨hpP, hshift⟩
      rcases Finset.mem_product.mp hpP with ⟨hv₁, hv₂⟩
      refine Finset.mem_image.mpr ⟨p.1 + p.2, Fintype.mem_piFinset.mpr fun j => ?_, hshift⟩
      rcases Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hv₁ j) with ⟨h1lo, h1hi⟩
      rcases Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hv₂ j) with ⟨h2lo, h2hi⟩
      rw [Finset.mem_Ico]
      simp only [Pi.add_apply]
      omega
  calc ((Finset.univ : Finset (Sites d L)).filter _).card
      ≤ (B.image (Whitney.shiftSite (L := L))).card := Finset.card_le_card hsub
    _ ≤ B.card := Finset.card_image_le
    _ = (2 * 2 ^ kc) ^ d.toNat := hB_card

/-- `L²` bound `∑_z K(z)² ≤ (2^kc)^{-d}` for `K = whitneyConvKernel d L kc`. -/
theorem sum_sq_whitneyConvKernel_le {kc : ℕ} (hL : 2 ^ kc ∣ L) :
    ∑ z : Sites d L, (Whitney.whitneyConvKernel d L kc z) ^ 2 ≤
      (((2 ^ kc : ℕ) : ℝ) ^ d.toNat)⁻¹ := by
  calc ∑ z : Sites d L, (Whitney.whitneyConvKernel d L kc z) ^ 2
      ≤ ∑ z : Sites d L, (((2 ^ kc : ℕ) : ℝ) ^ d.toNat)⁻¹ *
          Whitney.whitneyConvKernel d L kc z := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (Whitney.whitneyConvKernel_le hL z)
          (Whitney.whitneyConvKernel_nonneg kc z)
    _ = (((2 ^ kc : ℕ) : ℝ) ^ d.toNat)⁻¹ *
          ∑ z : Sites d L, Whitney.whitneyConvKernel d L kc z := by
        rw [← Finset.mul_sum]
    _ = (((2 ^ kc : ℕ) : ℝ) ^ d.toNat)⁻¹ := by
        rw [Whitney.sum_whitneyConvKernel_eq_one, mul_one]

/-- `L¹` bound `∑_z R |K(z + e_a) - K(z)| ≤ 2^d R / 2^kc` on the scaled lattice gradient
of `whitneyConvKernel`. -/
theorem sum_abs_whitneyConvKernel_grad_le {kc : ℕ} (hL : 2 ^ kc ∣ L)
    {R : ℝ} (hR : 0 ≤ R) (a : Fin d.toNat) :
    ∑ z : Sites d L,
      R * |Whitney.whitneyConvKernel d L kc (z + Pi.single a 1) -
        Whitney.whitneyConvKernel d L kc z| ≤
      (2 : ℝ) ^ d.toNat * R / ((2 ^ kc : ℕ) : ℝ) := by
  let ac : ℝ := ((2 ^ kc : ℕ) : ℝ)
  have hac_pos : 0 < ac := by dsimp [ac]; positivity
  let S := (Finset.univ : Finset (Sites d L)).filter fun z =>
    Whitney.whitneyConvKernel d L kc (z + Pi.single a 1) -
      Whitney.whitneyConvKernel d L kc z ≠ 0
  have hsum_eq : (∑ z : Sites d L,
      R * |Whitney.whitneyConvKernel d L kc (z + Pi.single a 1) -
        Whitney.whitneyConvKernel d L kc z|) =
      ∑ z ∈ S, R * |Whitney.whitneyConvKernel d L kc (z + Pi.single a 1) -
        Whitney.whitneyConvKernel d L kc z| := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hzS => ?_
    have h0 : Whitney.whitneyConvKernel d L kc (z + Pi.single a 1) -
        Whitney.whitneyConvKernel d L kc z = 0 := by
      by_contra hne
      exact hzS (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hne⟩)
    simp [h0]
  have hcard : (S.card : ℝ) ≤ (2 : ℝ) ^ d.toNat * ac ^ d.toNat := by
    have h1 : (S.card : ℝ) ≤ (((2 * 2 ^ kc) ^ d.toNat : ℕ) : ℝ) := by
      exact_mod_cast whitneyConvKernel_grad_support_card_le (d := d) (L := L) kc a
    refine h1.trans (le_of_eq ?_)
    dsimp [ac]
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
  rw [hsum_eq]
  calc ∑ z ∈ S, R * |Whitney.whitneyConvKernel d L kc (z + Pi.single a 1) -
          Whitney.whitneyConvKernel d L kc z|
      ≤ ∑ _z ∈ S, R * (ac ^ (d.toNat + 1))⁻¹ :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          (Whitney.abs_whitneyConvKernel_sub_single_le hL a z) hR
    _ = (S.card : ℝ) * (R * (ac ^ (d.toNat + 1))⁻¹) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 : ℝ) ^ d.toNat * ac ^ d.toNat) * (R * (ac ^ (d.toNat + 1))⁻¹) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (2 : ℝ) ^ d.toNat * R / ac := by
        have h1 : ac ≠ 0 := hac_pos.ne'
        have h2 : ac ^ d.toNat ≠ 0 := pow_ne_zero _ h1
        rw [pow_succ]
        field_simp

/-- `L²` bound `∑_z (R (K(z + e_a) - K(z)))² ≤ 2^d R² / (2^kc)^{d+2}` on the scaled lattice
gradient of `whitneyConvKernel`. -/
theorem sum_sq_whitneyConvKernel_grad_le {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (R : ℝ) (a : Fin d.toNat) :
    ∑ z : Sites d L,
      (R * (Whitney.whitneyConvKernel d L kc (z + Pi.single a 1) -
        Whitney.whitneyConvKernel d L kc z)) ^ 2 ≤
      (2 : ℝ) ^ d.toNat * R ^ 2 / (((2 ^ kc : ℕ) : ℝ) ^ (d.toNat + 2)) := by
  let ac : ℝ := ((2 ^ kc : ℕ) : ℝ)
  have hac_pos : 0 < ac := by dsimp [ac]; positivity
  let S := (Finset.univ : Finset (Sites d L)).filter fun z =>
    Whitney.whitneyConvKernel d L kc (z + Pi.single a 1) -
      Whitney.whitneyConvKernel d L kc z ≠ 0
  have hsum_eq : (∑ z : Sites d L,
      (R * (Whitney.whitneyConvKernel d L kc (z + Pi.single a 1) -
        Whitney.whitneyConvKernel d L kc z)) ^ 2) =
      ∑ z ∈ S, (R * (Whitney.whitneyConvKernel d L kc (z + Pi.single a 1) -
        Whitney.whitneyConvKernel d L kc z)) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hzS => ?_
    have h0 : Whitney.whitneyConvKernel d L kc (z + Pi.single a 1) -
        Whitney.whitneyConvKernel d L kc z = 0 := by
      by_contra hne
      exact hzS (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hne⟩)
    simp [h0]
  have hcard : (S.card : ℝ) ≤ (2 : ℝ) ^ d.toNat * ac ^ d.toNat := by
    have h1 : (S.card : ℝ) ≤ (((2 * 2 ^ kc) ^ d.toNat : ℕ) : ℝ) := by
      exact_mod_cast whitneyConvKernel_grad_support_card_le (d := d) (L := L) kc a
    refine h1.trans (le_of_eq ?_)
    dsimp [ac]
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
  rw [hsum_eq]
  calc ∑ z ∈ S, (R * (Whitney.whitneyConvKernel d L kc (z + Pi.single a 1) -
          Whitney.whitneyConvKernel d L kc z)) ^ 2
      ≤ ∑ _z ∈ S, R ^ 2 * ((ac ^ (d.toNat + 1))⁻¹) ^ 2 := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [mul_pow, ← sq_abs (Whitney.whitneyConvKernel d L kc _ - _)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _)
            (Whitney.abs_whitneyConvKernel_sub_single_le hL a z) 2) (sq_nonneg R)
    _ = (S.card : ℝ) * (R ^ 2 * ((ac ^ (d.toNat + 1))⁻¹) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 : ℝ) ^ d.toNat * ac ^ d.toNat) * (R ^ 2 * ((ac ^ (d.toNat + 1))⁻¹) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (2 : ℝ) ^ d.toNat * R ^ 2 / (ac ^ (d.toNat + 2)) := by
        have h1 : ac ≠ 0 := hac_pos.ne'
        have h2 : ac ^ d.toNat ≠ 0 := pow_ne_zero _ h1
        have h3 : ac ^ (d.toNat + 2) ≠ 0 := pow_ne_zero _ h1
        rw [inv_pow, ← pow_mul, show (d.toNat + 1) * 2 = d.toNat + (d.toNat + 2) by omega,
          pow_add]
        field_simp

end SpatialKernel

/-! ### Mean spin and mean spin gradient bounds (Lemma 12.3, Part 1) -/

section MeanSpin
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Euclidean norm on `ℝ³`. -/
def euclidNorm3 (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin 3, (v j) ^ 2)

/-- Scaled lattice directional derivative `(∇_a N)(x) = R (N(x + e_a) - N(x))`. -/
def scaledGrad (a : Fin d.toNat) (R : ℝ) (N : Sites d L → Fin 3 → ℝ) (x : Sites d L) :
    Fin 3 → ℝ :=
  fun j => R * (N (x + Pi.single a 1) j - N x j)

lemma euclidNorm3_nonneg (v : Fin 3 → ℝ) : 0 ≤ euclidNorm3 v :=
  Real.sqrt_nonneg _

lemma euclidNorm3_sq (v : Fin 3 → ℝ) :
    euclidNorm3 v ^ 2 = ∑ j : Fin 3, (v j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma euclidNorm3_zero : euclidNorm3 0 = 0 := by
  simp [euclidNorm3]

lemma euclidNorm3_neg (v : Fin 3 → ℝ) : euclidNorm3 (-v) = euclidNorm3 v := by
  simp [euclidNorm3]

lemma euclidNorm3_smul (c : ℝ) (v : Fin 3 → ℝ) :
    euclidNorm3 (fun j => c * v j) = |c| * euclidNorm3 v := by
  unfold euclidNorm3
  have h : (∑ j : Fin 3, (c * v j) ^ 2) = c ^ 2 * ∑ j : Fin 3, (v j) ^ 2 := by
    simp only [mul_pow, Finset.mul_sum]
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma euclidNorm3_add_le (u v : Fin 3 → ℝ) :
    euclidNorm3 (u + v) ≤ euclidNorm3 u + euclidNorm3 v := by
  have hcs : (∑ j : Fin 3, u j * v j) ^ 2 ≤
      (∑ j : Fin 3, u j ^ 2) * (∑ j : Fin 3, v j ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hprod : |∑ j : Fin 3, u j * v j| ≤ euclidNorm3 u * euclidNorm3 v := by
    unfold euclidNorm3
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcs
  have hsum_le : ∑ j : Fin 3, u j * v j ≤ euclidNorm3 u * euclidNorm3 v :=
    (le_abs_self _).trans hprod
  rw [← Real.sqrt_sq (add_nonneg (euclidNorm3_nonneg u) (euclidNorm3_nonneg v))]
  unfold euclidNorm3
  refine Real.sqrt_le_sqrt ?_
  have hexp : ∑ j : Fin 3, (u + v) j ^ 2 =
      euclidNorm3 u ^ 2 + euclidNorm3 v ^ 2 + 2 * ∑ j : Fin 3, u j * v j := by
    rw [euclidNorm3_sq, euclidNorm3_sq]
    simp only [Fin.sum_univ_three, Pi.add_apply]
    ring
  change ∑ j : Fin 3, (u + v) j ^ 2 ≤ (euclidNorm3 u + euclidNorm3 v) ^ 2
  nlinarith

lemma euclidNorm3_sub_le (u v : Fin 3 → ℝ) :
    euclidNorm3 (u - v) ≤ euclidNorm3 u + euclidNorm3 v := by
  simpa [sub_eq_add_neg, euclidNorm3_neg] using euclidNorm3_add_le u (-v)

lemma abs_euclidNorm3_sub_le (u v : Fin 3 → ℝ) :
    |euclidNorm3 u - euclidNorm3 v| ≤ euclidNorm3 (u - v) := by
  rw [abs_le]
  have h1 : euclidNorm3 u ≤ euclidNorm3 (u - v) + euclidNorm3 v := by
    simpa using euclidNorm3_add_le (u - v) v
  have h2 : euclidNorm3 v ≤ euclidNorm3 (u - v) + euclidNorm3 u := by
    have := euclidNorm3_add_le (v - u) u
    have hneg : v - u = -(u - v) := by abel
    rw [hneg, euclidNorm3_neg] at this
    simpa using this
  constructor <;> linarith

lemma euclidNorm3_blochVec_unit {χ₀ : Spinor} (hχ₀ : ∑ i : Fin 2, ‖χ₀ i‖ ^ 2 = 1) :
    euclidNorm3 (blochVec χ₀) = 1 := by
  unfold euclidNorm3
  have hsq : sq2 χ₀ = 1 := hχ₀
  rw [blochVec_norm_sq, hsq, one_pow, Real.sqrt_one]

/-- Pointwise bound on `(𝒮 n)(x) - p` at any deep-interior site `x` whose convolution
support lies inside `B ∩ E`. -/
theorem mean_spin_diff_sq_le {ς ζ R η' : ℝ}
    (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) (hR : 0 < R) {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (hac : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hac_R : ((2 ^ kc : ℕ) : ℝ) ≤ R)
    {B E : Region d L} {n : Sites d L → Fin 3 → ℝ} {p : Fin 3 → ℝ}
    (hspin : (∑ y ∈ B ∩ E, ∑ j : Fin 3, (n y j - p j) ^ 2) / R ^ d.toNat ≤ η')
    {x : Sites d L} (hxB : x ∈ away d R Bᶜ) (hxE : x ∈ away d (3 * ζ * R) Eᶜ) :
    euclidNorm3 (Whitney.whitneyS d L ς kc E n x - p) ^ 2 ≤
      (R / ((2 ^ kc : ℕ) : ℝ)) ^ d.toNat * max 0 η' := by
  have hac_pos : (0 : ℝ) < ((2 ^ kc : ℕ) : ℝ) := by positivity
  have hζR_pos : 0 < ζ * R := by
    have : (1 : ℝ) ≤ ς * (ζ * R) := by
      have h1 : (1 : ℝ) ≤ ((2 ^ kc : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      linarith
    nlinarith
  have hxE2 : x ∈ away d (2 * ζ * R) Eᶜ :=
    away_mono_dist (by linarith) Eᶜ hxE
  have hconv := whitneyS_eq_conv_of_away hς₀ hς₁ hL hac hxE2 n
  let K := Whitney.whitneyConvKernel d L kc
  have hsupp : ∀ y : Sites d L, K (x - y) ≠ 0 → y ∈ B ∩ E := by
    intro y hne
    have hdist_nat : torusMaxDist x y < 2 ^ kc :=
      torusMaxDist_lt_of_whitneyConvKernel_ne_zero hne
    have hdist : (torusMaxDist x y : ℝ) < ((2 ^ kc : ℕ) : ℝ) := by exact_mod_cast hdist_nat
    have hyB : y ∈ B := mem_of_away_compl_of_dist_lt hxB (hdist.trans_le hac_R)
    have hyE : y ∈ E := mem_of_away_compl_of_dist_lt hxE (by nlinarith)
    exact Finset.mem_inter.mpr ⟨hyB, hyE⟩
  have hsumK : ∑ y : Sites d L, K (x - y) = 1 :=
    (sum_subLeft_sites x K).trans (Whitney.sum_whitneyConvKernel_eq_one kc)
  have hdiff : ∀ j : Fin 3, (Whitney.whitneyS d L ς kc E n x - p) j =
      ∑ y ∈ B ∩ E, K (x - y) * (n y j - p j) := by
    intro j
    simp only [Pi.sub_apply]
    rw [hconv]
    have hval : (∑ y : Sites d L, K (x - y) • n y) j = ∑ y : Sites d L, K (x - y) * n y j := by
      rw [Finset.sum_apply]
      rfl
    have hpj : p j = ∑ y : Sites d L, K (x - y) * p j := by
      rw [← Finset.sum_mul, hsumK, one_mul]
    conv_lhs => rw [hval, hpj, ← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    symm
    apply Finset.sum_subset (Finset.subset_univ (B ∩ E))
    intro y _ hyBE
    have hK0 : K (x - y) = 0 := by
      by_contra hne
      exact hyBE (hsupp y hne)
    simp [hK0]
  rw [euclidNorm3_sq]
  have hcs_j : ∀ j : Fin 3, ((Whitney.whitneyS d L ς kc E n x - p) j) ^ 2 ≤
      (∑ y ∈ B ∩ E, K (x - y) ^ 2) * (∑ y ∈ B ∩ E, (n y j - p j) ^ 2) := by
    intro j
    rw [hdiff j]
    exact Finset.sum_mul_sq_le_sq_mul_sq (B ∩ E) (fun y => K (x - y)) (fun y => n y j - p j)
  have hK2 : ∑ y ∈ B ∩ E, K (x - y) ^ 2 ≤ (((2 ^ kc : ℕ) : ℝ) ^ d.toNat)⁻¹ := by
    calc ∑ y ∈ B ∩ E, K (x - y) ^ 2
        ≤ ∑ y : Sites d L, K (x - y) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = ∑ z : Sites d L, K z ^ 2 :=
          sum_subLeft_sites x (fun z => K z ^ 2)
      _ ≤ (((2 ^ kc : ℕ) : ℝ) ^ d.toNat)⁻¹ := sum_sq_whitneyConvKernel_le hL
  have hspin_mul : ∑ y ∈ B ∩ E, ∑ j : Fin 3, (n y j - p j) ^ 2 ≤ R ^ d.toNat * max 0 η' := by
    have h1 := (div_le_iff₀ (pow_pos hR _)).mp (hspin.trans (le_max_right 0 η'))
    linarith
  calc ∑ j : Fin 3, ((Whitney.whitneyS d L ς kc E n x - p) j) ^ 2
      ≤ ∑ j : Fin 3, (∑ y ∈ B ∩ E, K (x - y) ^ 2) * (∑ y ∈ B ∩ E, (n y j - p j) ^ 2) :=
        Finset.sum_le_sum fun j _ => hcs_j j
    _ = (∑ y ∈ B ∩ E, K (x - y) ^ 2) * (∑ y ∈ B ∩ E, ∑ j : Fin 3, (n y j - p j) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (((2 ^ kc : ℕ) : ℝ) ^ d.toNat)⁻¹ * (R ^ d.toNat * max 0 η') :=
        mul_le_mul hK2 hspin_mul
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = (R / ((2 ^ kc : ℕ) : ℝ)) ^ d.toNat * max 0 η' := by
        rw [div_pow, inv_mul_eq_div, mul_div_right_comm]

/-- Pointwise bound on `(∇_a 𝒮 n)(x) = R ((𝒮 n)(x + e_a) - (𝒮 n)(x))` at any deep-interior
site `x` with `1 ≤ ζ R` and `2^kc + 1 ≤ R`. -/
theorem mean_spin_grad_sq_le {ς ζ R η' : ℝ}
    (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) (hR : 0 < R)
    (hζR : 1 ≤ ζ * R) {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (hac : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hac_R : ((2 ^ kc : ℕ) : ℝ) + 1 ≤ R)
    {B E : Region d L} {n : Sites d L → Fin 3 → ℝ} {p : Fin 3 → ℝ}
    (hspin : (∑ y ∈ B ∩ E, ∑ j : Fin 3, (n y j - p j) ^ 2) / R ^ d.toNat ≤ η')
    {x : Sites d L} (hxB : x ∈ away d R Bᶜ) (hxE : x ∈ away d (3 * ζ * R) Eᶜ)
    (a : Fin d.toNat) :
    euclidNorm3 (scaledGrad a R (Whitney.whitneyS d L ς kc E n) x) ^ 2 ≤
      (2 : ℝ) ^ d.toNat * (R / ((2 ^ kc : ℕ) : ℝ)) ^ (d.toNat + 2) * max 0 η' := by
  let x' := x + Pi.single a 1
  have hxE2 : x ∈ away d (2 * ζ * R) Eᶜ := away_mono_dist (by linarith) Eᶜ hxE
  have hx'E2 : x' ∈ away d (2 * ζ * R) Eᶜ :=
    away_mono_dist (by linarith) Eᶜ (step_mem_away_of_away hxE a)
  have hx'B : x' ∈ away d (R - 1) Bᶜ := step_mem_away_of_away hxB a
  have hx'E_step : x' ∈ away d (3 * ζ * R - 1) Eᶜ := step_mem_away_of_away hxE a
  have hconv_x := whitneyS_eq_conv_of_away hς₀ hς₁ hL hac hxE2 n
  have hconv_x' := whitneyS_eq_conv_of_away hς₀ hς₁ hL hac hx'E2 n
  let K := Whitney.whitneyConvKernel d L kc
  let ΔK (y : Sites d L) : ℝ := R * (K (x' - y) - K (x - y))
  have hsupp : ∀ y : Sites d L, ΔK y ≠ 0 → y ∈ B ∩ E := by
    intro y hne
    have hor : K (x' - y) ≠ 0 ∨ K (x - y) ≠ 0 := by
      by_contra hboth
      push Not at hboth
      dsimp [ΔK] at hne
      rw [hboth.1, hboth.2, sub_self, mul_zero] at hne
      exact hne rfl
    rcases hor with h1 | h2
    · have hdist : (torusMaxDist x' y : ℝ) < ((2 ^ kc : ℕ) : ℝ) := by
        exact_mod_cast torusMaxDist_lt_of_whitneyConvKernel_ne_zero h1
      have hyB : y ∈ B := mem_of_away_compl_of_dist_lt hx'B (by linarith)
      have hyE : y ∈ E := mem_of_away_compl_of_dist_lt hx'E_step (by nlinarith)
      exact Finset.mem_inter.mpr ⟨hyB, hyE⟩
    · have hdist : (torusMaxDist x y : ℝ) < ((2 ^ kc : ℕ) : ℝ) := by
        exact_mod_cast torusMaxDist_lt_of_whitneyConvKernel_ne_zero h2
      have hyB : y ∈ B := mem_of_away_compl_of_dist_lt hxB (by linarith)
      have hyE : y ∈ E := mem_of_away_compl_of_dist_lt hxE (by nlinarith)
      exact Finset.mem_inter.mpr ⟨hyB, hyE⟩
  have hsumΔK : ∑ y : Sites d L, ΔK y = 0 := by
    dsimp only [ΔK]
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
    have h1 : ∑ y : Sites d L, K (x' - y) = 1 :=
      (sum_subLeft_sites x' K).trans (Whitney.sum_whitneyConvKernel_eq_one kc)
    have h2 : ∑ y : Sites d L, K (x - y) = 1 :=
      (sum_subLeft_sites x K).trans (Whitney.sum_whitneyConvKernel_eq_one kc)
    rw [h1, h2, sub_self, mul_zero]
  have hdiff : ∀ j : Fin 3,
      scaledGrad a R (Whitney.whitneyS d L ς kc E n) x j =
        ∑ y ∈ B ∩ E, ΔK y * (n y j - p j) := by
    intro j
    unfold scaledGrad
    change R * (Whitney.whitneyS d L ς kc E n x' j - Whitney.whitneyS d L ς kc E n x j) = _
    rw [hconv_x', hconv_x]
    have hv1 : (∑ y : Sites d L, K (x' - y) • n y) j = ∑ y : Sites d L, K (x' - y) * n y j := by
      rw [Finset.sum_apply]
      rfl
    have hv2 : (∑ y : Sites d L, K (x - y) • n y) j = ∑ y : Sites d L, K (x - y) * n y j := by
      rw [Finset.sum_apply]
      rfl
    rw [hv1, hv2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    have hzero : 0 = ∑ y : Sites d L, ΔK y * p j := by
      rw [← Finset.sum_mul, hsumΔK, zero_mul]
    conv_lhs => rw [← sub_zero (∑ y : Sites d L, _), hzero, ← Finset.sum_sub_distrib]
    have hterm : (∑ y : Sites d L, (R * (K (x' - y) * n y j - K (x - y) * n y j) - ΔK y * p j)) =
        ∑ y : Sites d L, ΔK y * (n y j - p j) :=
      Finset.sum_congr rfl fun y _ => by dsimp [ΔK]; ring
    rw [hterm]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hyBE => ?_
    have h0 : ΔK y = 0 := by
      by_contra hne
      exact hyBE (hsupp y hne)
    simp [h0]
  rw [euclidNorm3_sq]
  have hcs_j : ∀ j : Fin 3,
      (scaledGrad a R (Whitney.whitneyS d L ς kc E n) x j) ^ 2 ≤
        (∑ y ∈ B ∩ E, (ΔK y) ^ 2) * (∑ y ∈ B ∩ E, (n y j - p j) ^ 2) := by
    intro j
    rw [hdiff j]
    exact Finset.sum_mul_sq_le_sq_mul_sq (B ∩ E) ΔK (fun y => n y j - p j)
  have hΔK2 : ∑ y ∈ B ∩ E, (ΔK y) ^ 2 ≤
      (2 : ℝ) ^ d.toNat * R ^ 2 / (((2 ^ kc : ℕ) : ℝ) ^ (d.toNat + 2)) := by
    have hshift_sum : (∑ y : Sites d L, (ΔK y) ^ 2) =
        ∑ z : Sites d L, (R * (K (z + Pi.single a 1) - K z)) ^ 2 := by
      calc (∑ y : Sites d L, (ΔK y) ^ 2)
          = ∑ y : Sites d L, (R * (K ((x - y) + Pi.single a 1) - K (x - y))) ^ 2 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            dsimp only [ΔK, x']
            have hsub_add : x + Pi.single a 1 - y = x - y + Pi.single a 1 := by abel
            rw [hsub_add]
        _ = ∑ z : Sites d L, (R * (K (z + Pi.single a 1) - K z)) ^ 2 :=
            sum_subLeft_sites x (fun z => (R * (K (z + Pi.single a 1) - K z)) ^ 2)
    calc ∑ y ∈ B ∩ E, (ΔK y) ^ 2
        ≤ ∑ y : Sites d L, (ΔK y) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = ∑ z : Sites d L, (R * (K (z + Pi.single a 1) - K z)) ^ 2 := hshift_sum
      _ ≤ (2 : ℝ) ^ d.toNat * R ^ 2 / (((2 ^ kc : ℕ) : ℝ) ^ (d.toNat + 2)) :=
          sum_sq_whitneyConvKernel_grad_le hL R a
  have hspin_mul : ∑ y ∈ B ∩ E, ∑ j : Fin 3, (n y j - p j) ^ 2 ≤ R ^ d.toNat * max 0 η' := by
    have h1 := (div_le_iff₀ (pow_pos hR _)).mp (hspin.trans (le_max_right 0 η'))
    linarith
  let ac : ℝ := ((2 ^ kc : ℕ) : ℝ)
  have hac_ne : ac ≠ 0 := by dsimp [ac]; positivity
  calc ∑ j : Fin 3, (scaledGrad a R (Whitney.whitneyS d L ς kc E n) x j) ^ 2
      ≤ ∑ j : Fin 3, (∑ y ∈ B ∩ E, (ΔK y) ^ 2) * (∑ y ∈ B ∩ E, (n y j - p j) ^ 2) :=
        Finset.sum_le_sum fun j _ => hcs_j j
    _ = (∑ y ∈ B ∩ E, (ΔK y) ^ 2) * (∑ y ∈ B ∩ E, ∑ j : Fin 3, (n y j - p j) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ((2 : ℝ) ^ d.toNat * R ^ 2 / (ac ^ (d.toNat + 2))) *
          (R ^ d.toNat * max 0 η') :=
        mul_le_mul hΔK2 hspin_mul
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ d.toNat * (R / ac) ^ (d.toNat + 2) * max 0 η' := by
        rw [div_pow, pow_add]
        field_simp
        ring

/-- Uniform-in-`R` combined bound on `|N(x) - p| + ∑_a |∇_a N(x)|` under the dyadic bracket
`ς ζ R / 2 ≤ 2^kc ≤ ς ζ R`. -/
def spinOscFactor (d : Dim) (ς ζ : ℝ) : ℝ :=
  Real.sqrt ((2 / (ς * ζ)) ^ d.toNat) +
    (d.toNat : ℝ) * Real.sqrt ((2 : ℝ) ^ d.toNat * (2 / (ς * ζ)) ^ (d.toNat + 2))

theorem mean_spin_and_grad_le_uniform {ς ζ R η' : ℝ}
    (hς₀ : 0 < ς) (hς₁ : ς ≤ 1) (hζ : 0 < ζ) (hR : 0 < R)
    (hζR : 1 ≤ ζ * R) {kc : ℕ} (hL : 2 ^ kc ∣ L)
    (hac_lo : ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ))
    (hac_hi : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hac_R : ((2 ^ kc : ℕ) : ℝ) + 1 ≤ R)
    {B E : Region d L} {n : Sites d L → Fin 3 → ℝ} {p : Fin 3 → ℝ}
    (hspin : (∑ y ∈ B ∩ E, ∑ j : Fin 3, (n y j - p j) ^ 2) / R ^ d.toNat ≤ η')
    {x : Sites d L} (hxB : x ∈ away d R Bᶜ) (hxE : x ∈ away d (3 * ζ * R) Eᶜ) :
    euclidNorm3 (Whitney.whitneyS d L ς kc E n x - p) +
        ∑ a : Fin d.toNat, euclidNorm3 (scaledGrad a R (Whitney.whitneyS d L ς kc E n) x) ≤
      spinOscFactor d ς ζ * Real.sqrt (max 0 η') := by
  have hac_pos : (0 : ℝ) < ((2 ^ kc : ℕ) : ℝ) := by positivity
  have hςζ_pos : 0 < ς * ζ := mul_pos hς₀ hζ
  have hratio : R / ((2 ^ kc : ℕ) : ℝ) ≤ 2 / (ς * ζ) := by
    rw [div_le_div_iff₀ hac_pos hςζ_pos]
    linarith
  have hd0 := mean_spin_diff_sq_le hς₀ hς₁ hR hL hac_hi (by linarith) hspin hxB hxE
  have hd0' : euclidNorm3 (Whitney.whitneyS d L ς kc E n x - p) ≤
      Real.sqrt ((2 / (ς * ζ)) ^ d.toNat) * Real.sqrt (max 0 η') := by
    rw [← Real.sqrt_sq (euclidNorm3_nonneg _), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt (hd0.trans ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio _) (le_max_left _ _)
  have hda : ∀ a : Fin d.toNat,
      euclidNorm3 (scaledGrad a R (Whitney.whitneyS d L ς kc E n) x) ≤
        Real.sqrt ((2 : ℝ) ^ d.toNat * (2 / (ς * ζ)) ^ (d.toNat + 2)) * Real.sqrt (max 0 η') := by
    intro a
    have hg := mean_spin_grad_sq_le hς₀ hς₁ hR hζR hL hac_hi hac_R hspin hxB hxE a
    rw [← Real.sqrt_sq (euclidNorm3_nonneg _), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt (hg.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)
  calc euclidNorm3 (Whitney.whitneyS d L ς kc E n x - p) +
        ∑ a : Fin d.toNat, euclidNorm3 (scaledGrad a R (Whitney.whitneyS d L ς kc E n) x)
      ≤ Real.sqrt ((2 / (ς * ζ)) ^ d.toNat) * Real.sqrt (max 0 η') +
        ∑ _a : Fin d.toNat,
          Real.sqrt ((2 : ℝ) ^ d.toNat * (2 / (ς * ζ)) ^ (d.toNat + 2)) *
            Real.sqrt (max 0 η') :=
        add_le_add hd0' (Finset.sum_le_sum fun a _ => hda a)
    _ = spinOscFactor d ς ζ * Real.sqrt (max 0 η') := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold spinOscFactor
        ring

end MeanSpin

/-! ### Normalized Bloch direction and texture matrix perturbation bounds -/

section TextureMatrix

private lemma sq2_zero_spinor : sq2 (0 : Spinor) = 0 := by
  simp [sq2]

private lemma spinor_eq_zero_of_sq2_le_zero {v : Spinor} (h : sq2 v ≤ 0) : v = 0 := by
  funext i
  have hi : ‖v i‖ ^ 2 ≤ sq2 v :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h0 : ‖v i‖ = 0 := by nlinarith [norm_nonneg (v i)]
  exact norm_eq_zero.mp h0

/-- Normalized unit vector `v / |v|` in `ℝ³` (`0` if `v = 0`). -/
def unitVec3 (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => v j / euclidNorm3 v

lemma unitVec3_norm_sq {v : Fin 3 → ℝ} (hv : 0 < euclidNorm3 v) :
    ∑ j : Fin 3, (unitVec3 v j) ^ 2 = 1 := by
  unfold unitVec3
  simp only [div_pow, ← Finset.sum_div, ← euclidNorm3_sq]
  exact div_self (pow_ne_zero 2 hv.ne')

lemma euclidNorm3_unitVec3_sub_unit_le {v p : Fin 3 → ℝ}
    (hv : 0 < euclidNorm3 v) (hp : euclidNorm3 p = 1) :
    euclidNorm3 (unitVec3 v - p) ≤ (2 / euclidNorm3 v) * euclidNorm3 (v - p) := by
  have hid : unitVec3 v - p =
      (fun j => (euclidNorm3 v)⁻¹ * (v j - p j)) +
      (fun j => ((1 - euclidNorm3 v) / euclidNorm3 v) * p j) := by
    funext j
    simp only [Pi.sub_apply, Pi.add_apply, unitVec3]
    have hne : euclidNorm3 v ≠ 0 := hv.ne'
    field_simp
    ring
  rw [hid]
  calc euclidNorm3 _
      ≤ euclidNorm3 (fun j => (euclidNorm3 v)⁻¹ * (v j - p j)) +
          euclidNorm3 (fun j => ((1 - euclidNorm3 v) / euclidNorm3 v) * p j) :=
        euclidNorm3_add_le _ _
    _ = |(euclidNorm3 v)⁻¹| * euclidNorm3 (v - p) +
          |(1 - euclidNorm3 v) / euclidNorm3 v| * euclidNorm3 p := by
        rw [euclidNorm3_smul, euclidNorm3_smul]; rfl
    _ ≤ (euclidNorm3 v)⁻¹ * euclidNorm3 (v - p) +
          (euclidNorm3 (v - p) / euclidNorm3 v) * 1 := by
        rw [abs_of_pos (inv_pos.mpr hv), hp, abs_div, abs_of_pos hv]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ zero_le_one)
        refine div_le_div_of_nonneg_right ?_ hv.le
        rw [abs_sub_comm, ← hp]
        exact abs_euclidNorm3_sub_le v p
    _ = (2 / euclidNorm3 v) * euclidNorm3 (v - p) := by ring

lemma euclidNorm3_unitVec3_sub_le {v w : Fin 3 → ℝ}
    (hv : 0 < euclidNorm3 v) (hw : 0 < euclidNorm3 w) :
    euclidNorm3 (unitVec3 v - unitVec3 w) ≤ (2 / euclidNorm3 v) * euclidNorm3 (v - w) := by
  have hid : unitVec3 v - unitVec3 w =
      (fun j => (euclidNorm3 v)⁻¹ * (v j - w j)) +
      (fun j => ((euclidNorm3 w - euclidNorm3 v) / (euclidNorm3 v * euclidNorm3 w)) * w j) := by
    funext j
    simp only [Pi.sub_apply, Pi.add_apply, unitVec3]
    have hv0 : euclidNorm3 v ≠ 0 := hv.ne'
    have hw0 : euclidNorm3 w ≠ 0 := hw.ne'
    field_simp
    ring
  rw [hid]
  calc euclidNorm3 _
      ≤ euclidNorm3 (fun j => (euclidNorm3 v)⁻¹ * (v j - w j)) +
          euclidNorm3 (fun j =>
            ((euclidNorm3 w - euclidNorm3 v) / (euclidNorm3 v * euclidNorm3 w)) * w j) :=
        euclidNorm3_add_le _ _
    _ = |(euclidNorm3 v)⁻¹| * euclidNorm3 (v - w) +
          |(euclidNorm3 w - euclidNorm3 v) / (euclidNorm3 v * euclidNorm3 w)| * euclidNorm3 w := by
        rw [euclidNorm3_smul, euclidNorm3_smul]; rfl
    _ = (euclidNorm3 v)⁻¹ * euclidNorm3 (v - w) +
          |euclidNorm3 w - euclidNorm3 v| / euclidNorm3 v := by
        rw [abs_of_pos (inv_pos.mpr hv), abs_div, abs_of_pos (mul_pos hv hw)]
        have hw0 : euclidNorm3 w ≠ 0 := hw.ne'
        field_simp
    _ ≤ (euclidNorm3 v)⁻¹ * euclidNorm3 (v - w) + euclidNorm3 (v - w) / euclidNorm3 v := by
        refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hv.le)
        rw [abs_sub_comm]
        exact abs_euclidNorm3_sub_le v w
    _ = (2 / euclidNorm3 v) * euclidNorm3 (v - w) := by ring

/-- Concrete texture matrix `M(v) = ϑ(|v|) P(v / |v|)` on `ℂ²` (Section 10). -/
def textureMatrix (ϑ : ℝ → ℝ) (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (ϑ (euclidNorm3 v) : ℂ) • blochProj (unitVec3 v)

lemma textureMatrix_eq_blochProj_of_ge {ϑ : ℝ → ℝ}
    (hϑ₁ : ∀ u : ℝ, (3 / 4 : ℝ) ≤ u → ϑ u = 1) {v : Fin 3 → ℝ}
    (hv : (3 / 4 : ℝ) ≤ euclidNorm3 v) :
    textureMatrix ϑ v = blochProj (unitVec3 v) := by
  unfold textureMatrix
  rw [hϑ₁ _ hv, Complex.ofReal_one, one_smul]

lemma blochProj_contracts_unit {n : Fin 3 → ℝ} (hn : ∑ j : Fin 3, (n j) ^ 2 = 1)
    (ψ : Spinor) : sq2 (blochProj n *ᵥ ψ) ≤ sq2 ψ := by
  have h := HubbardPlane.sq2_sub_proj (blochProj_isProj hn) ψ
  apply sub_nonneg.mp
  change 0 ≤ HubbardPlane.sq2 ψ - HubbardPlane.sq2 (blochProj n *ᵥ ψ)
  rw [← h]
  exact HubbardTexture.sq2_nonneg _

lemma textureMatrix_contracts {ϑ : ℝ → ℝ}
    (hϑ_range : ∀ u : ℝ, ϑ u ∈ Set.Icc (0 : ℝ) 1)
    (hϑ₀ : ∀ u : ℝ, u ≤ 1 / 2 → ϑ u = 0)
    (v : Fin 3 → ℝ) (ψ : Spinor) :
    sq2 (textureMatrix ϑ v *ᵥ ψ) ≤ sq2 ψ := by
  unfold textureMatrix
  by_cases hv : euclidNorm3 v ≤ 1 / 2
  · rw [hϑ₀ _ hv, Complex.ofReal_zero, zero_smul, Matrix.zero_mulVec, sq2_zero_spinor]
    exact HubbardTexture.sq2_nonneg ψ
  · push Not at hv
    have hv_pos : 0 < euclidNorm3 v := by linarith
    rw [Matrix.smul_mulVec, sq2_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |ϑ (euclidNorm3 v)| ^ 2 ≤ 1 := by
      rw [sq_abs]
      have hr := hϑ_range (euclidNorm3 v)
      nlinarith [hr.1, hr.2]
    calc |ϑ (euclidNorm3 v)| ^ 2 * sq2 (blochProj (unitVec3 v) *ᵥ ψ)
        ≤ 1 * sq2 ψ :=
          mul_le_mul h1 (blochProj_contracts_unit (unitVec3_norm_sq hv_pos) ψ)
            (HubbardTexture.sq2_nonneg _) zero_le_one
      _ = sq2 ψ := one_mul _

/-- Global Lipschitz bound `‖(M(v) - M(w)) ψ‖ ≤ (L_ϑ + 4) |v - w| ‖ψ‖` for all `v, w ∈ ℝ³`
(Lemma 10.1, used on arbitrary cells in equation (12.2)). -/
theorem sq2_textureMatrix_sub_mulVec_le {ϑ : ℝ → ℝ} {Lϑ : ℝ}
    (hLϑ : 0 ≤ Lϑ)
    (hϑ_range : ∀ u : ℝ, ϑ u ∈ Set.Icc (0 : ℝ) 1)
    (hϑ₀ : ∀ u : ℝ, u ≤ 1 / 2 → ϑ u = 0)
    (hϑ_lip : ∀ u₁ u₂ : ℝ, |ϑ u₁ - ϑ u₂| ≤ Lϑ * |u₁ - u₂|)
    (v w : Fin 3 → ℝ) (ψ : Spinor) :
    sq2 ((textureMatrix ϑ v - textureMatrix ϑ w) *ᵥ ψ) ≤
      ((Lϑ + 4) * euclidNorm3 (v - w)) ^ 2 * sq2 ψ := by
  have core : ∀ a b : Fin 3 → ℝ, (1 / 2 : ℝ) < euclidNorm3 a →
      sq2 ((textureMatrix ϑ a - textureMatrix ϑ b) *ᵥ ψ) ≤
        ((Lϑ + 4) * euclidNorm3 (a - b)) ^ 2 * sq2 ψ := by
    intro a b ha
    have ha_pos : 0 < euclidNorm3 a := by linarith
    by_cases hb : euclidNorm3 b ≤ 1 / 4
    · have h0b : textureMatrix ϑ b = 0 := by
        unfold textureMatrix
        rw [hϑ₀ _ (by linarith), Complex.ofReal_zero, zero_smul]
      rw [h0b, sub_zero]
      have hdiff_ge : (1 / 4 : ℝ) ≤ euclidNorm3 (a - b) := by
        have habs := abs_euclidNorm3_sub_le a b
        have : 1 / 4 ≤ euclidNorm3 a - euclidNorm3 b := by linarith
        exact this.trans ((le_abs_self _).trans habs)
      have h1 : (1 : ℝ) ≤ (Lϑ + 4) * euclidNorm3 (a - b) := by nlinarith
      calc sq2 (textureMatrix ϑ a *ᵥ ψ)
          ≤ 1 * sq2 ψ := by simpa using textureMatrix_contracts hϑ_range hϑ₀ a ψ
        _ ≤ ((Lϑ + 4) * euclidNorm3 (a - b)) ^ 2 * sq2 ψ :=
            mul_le_mul_of_nonneg_right (one_le_pow₀ h1) (HubbardTexture.sq2_nonneg ψ)
    · push Not at hb
      have hb_pos : 0 < euclidNorm3 b := by linarith
      let u₁ : Spinor := ((ϑ (euclidNorm3 a) - ϑ (euclidNorm3 b) : ℝ) : ℂ) •
        (blochProj (unitVec3 a) *ᵥ ψ)
      let u₂ : Spinor := (ϑ (euclidNorm3 b) : ℂ) •
        ((blochProj (unitVec3 a) - blochProj (unitVec3 b)) *ᵥ ψ)
      have hsplit : (textureMatrix ϑ a - textureMatrix ϑ b) *ᵥ ψ = u₁ + u₂ := by
        dsimp only [u₁, u₂, textureMatrix]
        ext i
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub]
        ring
      have hu₁ : sq2 u₁ ≤ (Lϑ * euclidNorm3 (a - b)) ^ 2 * sq2 ψ := by
        dsimp only [u₁]
        rw [sq2_smul, Complex.norm_real, Real.norm_eq_abs]
        have hlip := (hϑ_lip (euclidNorm3 a) (euclidNorm3 b)).trans
          (mul_le_mul_of_nonneg_left (abs_euclidNorm3_sub_le a b) hLϑ)
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hlip 2)
          (blochProj_contracts_unit (unitVec3_norm_sq ha_pos) ψ)
          (HubbardTexture.sq2_nonneg _) (sq_nonneg _)
      have hu₂ : sq2 u₂ ≤ (4 * euclidNorm3 (a - b)) ^ 2 * sq2 ψ := by
        dsimp only [u₂]
        rw [sq2_smul, Complex.norm_real, Real.norm_eq_abs, Matrix.sub_mulVec,
          sq2_blochProj_sub_mulVec]
        have hsum_eq : (∑ j : Fin 3, (unitVec3 a j - unitVec3 b j) ^ 2) =
            euclidNorm3 (unitVec3 a - unitVec3 b) ^ 2 := (euclidNorm3_sq _).symm
        rw [hsum_eq]
        have hr := hϑ_range (euclidNorm3 b)
        have hϑ1 : |ϑ (euclidNorm3 b)| ^ 2 ≤ 1 := by rw [sq_abs]; nlinarith [hr.1, hr.2]
        have huv : euclidNorm3 (unitVec3 a - unitVec3 b) ≤ 8 * euclidNorm3 (a - b) := by
          have h1 := euclidNorm3_unitVec3_sub_le hb_pos ha_pos
          have hneg : b - a = -(a - b) := by abel
          have hsymm : unitVec3 a - unitVec3 b = -(unitVec3 b - unitVec3 a) := by abel
          rw [hsymm, euclidNorm3_neg]
          rw [hneg, euclidNorm3_neg] at h1
          have h2 : 2 / euclidNorm3 b ≤ 8 := by
            rw [div_le_iff₀ hb_pos]; linarith
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (euclidNorm3_nonneg _))
        calc |ϑ (euclidNorm3 b)| ^ 2 *
              ((1 / 4 : ℝ) * euclidNorm3 (unitVec3 a - unitVec3 b) ^ 2 * sq2 ψ)
            ≤ 1 * ((1 / 4 : ℝ) * (8 * euclidNorm3 (a - b)) ^ 2 * sq2 ψ) := by
              refine mul_le_mul hϑ1 ?_
                (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
                  (HubbardTexture.sq2_nonneg ψ)) zero_le_one
              refine mul_le_mul_of_nonneg_right ?_ (HubbardTexture.sq2_nonneg ψ)
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (euclidNorm3_nonneg _) huv 2) (by norm_num)
          _ = (4 * euclidNorm3 (a - b)) ^ 2 * sq2 ψ := by ring
      have htri_sq2 : ∀ x y : Spinor, ∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ →
          sq2 x ≤ c₁ ^ 2 * sq2 ψ → sq2 y ≤ c₂ ^ 2 * sq2 ψ →
          sq2 (x + y) ≤ (c₁ + c₂) ^ 2 * sq2 ψ := by
        intro x y c₁ c₂ hc₁ hc₂ hx hy
        by_cases hc10 : c₁ = 0
        · subst hc10
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hx
          have hx0 : x = 0 := spinor_eq_zero_of_sq2_le_zero hx
          simpa [hx0] using hy
        · by_cases hc20 : c₂ = 0
          · subst hc20
            simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hy
            have hy0 : y = 0 := spinor_eq_zero_of_sq2_le_zero hy
            simpa [hy0] using hx
          · have hc₁p : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm hc10)
            have hc₂p : 0 < c₂ := lt_of_le_of_ne hc₂ (Ne.symm hc20)
            have hpt : sq2 (x + y) ≤ ((c₁ + c₂) / c₁) * sq2 x + ((c₁ + c₂) / c₂) * sq2 y := by
              simp only [sq2, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun i _ => ?_
              have hni := norm_add_le (x i) (y i)
              have hsq_le : ‖x i + y i‖ ^ 2 ≤ (‖x i‖ + ‖y i‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hni 2
              have hamgm : (‖x i‖ + ‖y i‖) ^ 2 ≤
                  ((c₁ + c₂) / c₁) * ‖x i‖ ^ 2 + ((c₁ + c₂) / c₂) * ‖y i‖ ^ 2 := by
                have hdiff : ((c₁ + c₂) / c₁) * ‖x i‖ ^ 2 + ((c₁ + c₂) / c₂) * ‖y i‖ ^ 2 -
                    (‖x i‖ + ‖y i‖) ^ 2 =
                    (c₂ / c₁) * (‖x i‖ - (c₁ / c₂) * ‖y i‖) ^ 2 := by
                  field_simp
                  ring
                have hnn : 0 ≤ (c₂ / c₁) * (‖x i‖ - (c₁ / c₂) * ‖y i‖) ^ 2 := by positivity
                linarith
              exact hsq_le.trans hamgm
            calc sq2 (x + y)
                ≤ ((c₁ + c₂) / c₁) * (c₁ ^ 2 * sq2 ψ) +
                    ((c₁ + c₂) / c₂) * (c₂ ^ 2 * sq2 ψ) :=
                  hpt.trans (add_le_add
                    (mul_le_mul_of_nonneg_left hx (by positivity))
                    (mul_le_mul_of_nonneg_left hy (by positivity)))
              _ = (c₁ + c₂) ^ 2 * sq2 ψ := by field_simp
      rw [hsplit]
      have hres := htri_sq2 u₁ u₂ (Lϑ * euclidNorm3 (a - b)) (4 * euclidNorm3 (a - b))
        (mul_nonneg hLϑ (euclidNorm3_nonneg _)) (mul_nonneg (by norm_num) (euclidNorm3_nonneg _))
        hu₁ hu₂
      refine hres.trans (le_of_eq ?_)
      ring
  by_cases hv : (1 / 2 : ℝ) < euclidNorm3 v
  · exact core v w hv
  · by_cases hw : (1 / 2 : ℝ) < euclidNorm3 w
    · have hsymm : sq2 ((textureMatrix ϑ v - textureMatrix ϑ w) *ᵥ ψ) =
          sq2 ((textureMatrix ϑ w - textureMatrix ϑ v) *ᵥ ψ) := by
        have : (textureMatrix ϑ v - textureMatrix ϑ w) *ᵥ ψ =
            (-1 : ℂ) • ((textureMatrix ϑ w - textureMatrix ϑ v) *ᵥ ψ) := by
          rw [Matrix.sub_mulVec, Matrix.sub_mulVec]
          funext i
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [this, sq2_smul]
        simp
      have hneg : v - w = -(w - v) := by abel
      rw [hsymm, hneg, euclidNorm3_neg]
      exact core w v hw
    · push Not at hv hw
      have h0v : textureMatrix ϑ v = 0 := by
        unfold textureMatrix; rw [hϑ₀ _ hv, Complex.ofReal_zero, zero_smul]
      have h0w : textureMatrix ϑ w = 0 := by
        unfold textureMatrix; rw [hϑ₀ _ hw, Complex.ofReal_zero, zero_smul]
      rw [h0v, h0w, sub_self, Matrix.zero_mulVec, sq2_zero_spinor]
      exact mul_nonneg (sq_nonneg _) (HubbardTexture.sq2_nonneg ψ)

/-- On the region where `|N(x) - p| ≤ 1/4` (with `p = blochVec χ₀`, `sq2 χ₀ = 1`), we have
`|N(x)| ≥ 3/4`, and any matrix `M` equal to `blochProj (unitVec3 N)` for `|N| ≥ 3/4`
satisfies `‖(M - P_p) ψ‖ ≤ (4/3) |N - p| ‖ψ‖`. -/
theorem euclidNorm3_ge_three_quarters_of_sub_le {v p : Fin 3 → ℝ}
    (hp : euclidNorm3 p = 1) (hvp : euclidNorm3 (v - p) ≤ 1 / 4) :
    (3 / 4 : ℝ) ≤ euclidNorm3 v := by
  have h := abs_euclidNorm3_sub_le v p
  rw [hp] at h
  have := (abs_le.mp (h.trans hvp)).1
  linarith

theorem sq2_blochProj_unitVec3_sub_rankOneProj_le {v : Fin 3 → ℝ} {χ₀ : Spinor}
    (hχ₀ : ∑ i : Fin 2, ‖χ₀ i‖ ^ 2 = 1)
    (hv : (3 / 4 : ℝ) ≤ euclidNorm3 v) (ψ : Spinor) :
    sq2 ((blochProj (unitVec3 v) - rankOneProj χ₀) *ᵥ ψ) ≤
      ((4 / 3 : ℝ) * euclidNorm3 (v - blochVec χ₀)) ^ 2 * sq2 ψ := by
  have hv_pos : 0 < euclidNorm3 v := by linarith
  have hp : euclidNorm3 (blochVec χ₀) = 1 := euclidNorm3_blochVec_unit hχ₀
  have hproj : rankOneProj χ₀ = blochProj (blochVec χ₀) := rankOneProj_eq_blochProj hχ₀
  rw [hproj, Matrix.sub_mulVec, sq2_blochProj_sub_mulVec]
  have hsum_eq : (∑ j : Fin 3, (unitVec3 v j - blochVec χ₀ j) ^ 2) =
      euclidNorm3 (unitVec3 v - blochVec χ₀) ^ 2 := (euclidNorm3_sq _).symm
  rw [hsum_eq]
  have huv : euclidNorm3 (unitVec3 v - blochVec χ₀) ≤
      (8 / 3 : ℝ) * euclidNorm3 (v - blochVec χ₀) := by
    refine (euclidNorm3_unitVec3_sub_unit_le hv_pos hp).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (euclidNorm3_nonneg _)
    rw [div_le_iff₀ hv_pos]
    linarith
  calc (1 / 4 : ℝ) * euclidNorm3 (unitVec3 v - blochVec χ₀) ^ 2 * sq2 ψ
      ≤ (1 / 4 : ℝ) * ((8 / 3 : ℝ) * euclidNorm3 (v - blochVec χ₀)) ^ 2 * sq2 ψ := by
        refine mul_le_mul_of_nonneg_right ?_ (HubbardTexture.sq2_nonneg ψ)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (euclidNorm3_nonneg _) huv 2) (by norm_num)
    _ = ((4 / 3 : ℝ) * euclidNorm3 (v - blochVec χ₀)) ^ 2 * sq2 ψ := by ring

theorem sq2_blochProj_unitVec3_grad_le {v w : Fin 3 → ℝ} (R : ℝ)
    (hv : (3 / 4 : ℝ) ≤ euclidNorm3 v) (hw : (3 / 4 : ℝ) ≤ euclidNorm3 w) (ψ : Spinor) :
    sq2 (((R : ℂ) • (blochProj (unitVec3 w) - blochProj (unitVec3 v))) *ᵥ ψ) ≤
      ((4 / 3 : ℝ) * euclidNorm3 (fun j => R * (w j - v j))) ^ 2 * sq2 ψ := by
  have hv_pos : 0 < euclidNorm3 v := by linarith
  have hw_pos : 0 < euclidNorm3 w := by linarith
  rw [Matrix.smul_mulVec, sq2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Matrix.sub_mulVec, sq2_blochProj_sub_mulVec]
  have hsum_eq : (∑ j : Fin 3, (unitVec3 w j - unitVec3 v j) ^ 2) =
      euclidNorm3 (unitVec3 w - unitVec3 v) ^ 2 := (euclidNorm3_sq _).symm
  rw [hsum_eq]
  have huv : euclidNorm3 (unitVec3 w - unitVec3 v) ≤ (8 / 3 : ℝ) * euclidNorm3 (w - v) := by
    refine (euclidNorm3_unitVec3_sub_le hw_pos hv_pos).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (euclidNorm3_nonneg _)
    rw [div_le_iff₀ hw_pos]
    linarith
  have hR_norm : euclidNorm3 (fun j => R * (w j - v j)) = |R| * euclidNorm3 (w - v) :=
    euclidNorm3_smul R (w - v)
  rw [hR_norm]
  calc R ^ 2 * ((1 / 4 : ℝ) * euclidNorm3 (unitVec3 w - unitVec3 v) ^ 2 * sq2 ψ)
      ≤ R ^ 2 * ((1 / 4 : ℝ) * ((8 / 3 : ℝ) * euclidNorm3 (w - v)) ^ 2 * sq2 ψ) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg R)
        refine mul_le_mul_of_nonneg_right ?_ (HubbardTexture.sq2_nonneg ψ)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (euclidNorm3_nonneg _) huv 2) (by norm_num)
    _ = ((4 / 3 : ℝ) * (|R| * euclidNorm3 (w - v))) ^ 2 * sq2 ψ := by
        rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring

end TextureMatrix

end WeakExchange
