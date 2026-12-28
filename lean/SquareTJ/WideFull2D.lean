-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideCells2D
public import WeakExchange.FullCells
public import WeakExchange.JointSimple
import Mathlib

/-!
# 2D Wide-Window Deep-Interior Spin, Sea-Bond & Full/Empty/Arbitrary Cell Estimates (`SquareTJ.WideFull2D`)

Implements the paper, Section 6 item (2) for the wide-window Bloch direction
`N_ω(x) = wideBloch E b' n x` (`b'(x) = wideRadius2D ς ζ R W x`):
1. **Deep-interior convolution reduction (`wideConvKernel`)**: for `x ∈ away .d2 (3 * ζ * R) W`
   with `ϱ ≤ ς * ζ * R`, `wideRadius2D ς ζ R W x = ς * ζ * R` is constant and the entire support
   of `wideWeight Wᶜ b' x` lies in `Wᶜ`, reducing `wideWeight Wᶜ b' x z` to a pure torus
   convolution kernel `wideConvKernel (ς * ζ * R) (x - z)` with explicit `L¹`, `L²`, `∇L¹`, `∇L²`
   bounds (requiring zero `ThickBoxes` hypothesis).
2. **Uniform spin & gradient bounds (`wideBloch_mean_and_grad_le_uniform`)**: on any `E`-full cell
   `B`, `|N(x) - p| + ∑_a |∇_a N(x)| ≤ wideSpinOscFactor ς ζ * √(max 0 η')`.
3. **Slow variation & sea-bond bounds (`WideSpinScales`)**: proves `wide_slow_on_2d` (`SlowOn`),
   `wide_dir_step_2d`, `wide_weight_step_2d`, `wide_arc_step_2d`, `wide_bond_cap_2d`, and
   `wide_box_cap_2d` (matching `JointSlow`..`JointBoxCost` for `sideWideDir`).
4. **Measured cell prices (`wide_arbitrary_measured_price_2d`, `wide_empty_measured_price_2d`,
   `wide_full_measured_price_2d`)**: proves the exact measured-amplitude Gram scaling and
   arbitrary/empty/full cell energy bounds (`targetBulkEnergy .d2 R φ Y + 1`) for `sideWideMeasuredPrice`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.WideFull2D

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.Whitney WeakExchange.Reading
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.WideJoin2D SquareTJ.WideCells2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Spin (Label ip Cfg)
open HubbardTexture (sq2)
open scoped BigOperators Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesWideFull2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L]

/-! ### Part 1: Deep-interior wide-window convolution kernel `wideConvKernel` -/

section DeepWideKernel

/-- Unnormalized radial bump weight around `0` on `Sites .d2 L`. -/
def wideRawKernel (r : ℝ) (u : Sites .d2 L) : ℝ :=
  radialProfile ((torusMaxDist u 0 : ℝ) / r)

/-- Total mass `Z₀(r) = ∑_u wideRawKernel r u`. -/
def wideKernelZ (L : ℕ) [NeZero L] (r : ℝ) : ℝ :=
  ∑ u : Sites .d2 L, wideRawKernel r u

/-- Pure torus convolution kernel `K_r(u) = wideRawKernel r u / Z₀(r)` on `Sites .d2 L`. -/
def wideConvKernel (r : ℝ) (u : Sites .d2 L) : ℝ :=
  wideRawKernel r u / wideKernelZ L r

private lemma coordDist_natCast_zero_le (k : ℕ) :
    Whitney.coordDist (k : ZMod L) 0 ≤ k := by
  simpa using coordDist_intCast_zero_le (L := L) (k : ℤ)

private lemma coordDist_neg_natCast_zero_le (k : ℕ) :
    Whitney.coordDist (-(k : ZMod L)) 0 ≤ k := by
  simpa using coordDist_intCast_zero_le (L := L) (-(k : ℤ))

private lemma torusMaxDist_sub_zero_eq (x z : Sites .d2 L) :
    torusMaxDist (x - z) 0 = torusMaxDist z x := by
  rw [Whitney.torusMaxDist_comm]
  unfold torusMaxDist
  refine Finset.sup_congr rfl fun j _ => ?_
  simp [Pi.sub_apply]

private lemma torusMaxDist_ball_card_le_zero (r : ℕ) :
    ((Finset.univ : Finset (Sites .d2 L)).filter fun u => torusMaxDist u 0 ≤ r).card ≤
      (2 * r + 1) ^ 2 := by
  let S : Fin Dim.d2.toNat → Finset (ZMod L) := fun _ =>
    ((Finset.range (r + 1)).image fun k : ℕ => (k : ZMod L)) ∪
    ((Finset.range r).image fun k : ℕ => -((k + 1 : ℕ) : ZMod L))
  have hS_card : ∀ j : Fin Dim.d2.toNat, (S j).card ≤ 2 * r + 1 := fun j => by
    calc (S j).card
        ≤ ((Finset.range (r + 1)).image fun k : ℕ => (k : ZMod L)).card +
          ((Finset.range r).image fun k : ℕ => -((k + 1 : ℕ) : ZMod L)).card :=
            Finset.card_union_le _ _
      _ ≤ (Finset.range (r + 1)).card + (Finset.range r).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * r + 1 := by simp; omega
  have hsub : ((Finset.univ : Finset (Sites .d2 L)).filter fun u => torusMaxDist u 0 ≤ r) ⊆
      Fintype.piFinset S := by
    intro u hu
    have hle := (Finset.mem_filter.mp hu).2
    refine Fintype.mem_piFinset.mpr fun j => ?_
    have hj : Whitney.coordDist (u j) 0 ≤ r := by
      simpa [torusMaxDist, Whitney.coordDist] using
        (Finset.sup_le_iff.mp hle) j (Finset.mem_univ j)
    unfold Whitney.coordDist at hj
    simp only [sub_zero] at hj
    rcases min_le_iff.mp hj with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(u j).val, Finset.mem_range.mpr (by omega), ZMod.natCast_zmod_val _⟩)
    · by_cases h0 : (u j).val = 0
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨0, Finset.mem_range.mpr (by omega), by
            rw [Nat.cast_zero, ← ZMod.natCast_zmod_val (u j), h0, Nat.cast_zero]⟩)
      · have hlt : (u j).val < L := ZMod.val_lt (u j)
        have hpos : 1 ≤ L - (u j).val := by omega
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨L - (u j).val - 1, Finset.mem_range.mpr (by omega), by
            have hsub' : L - (u j).val - 1 + 1 = L - (u j).val := by omega
            rw [hsub', Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val]
            ring⟩)
  calc ((Finset.univ : Finset (Sites .d2 L)).filter fun u => torusMaxDist u 0 ≤ r).card
      ≤ (Fintype.piFinset S).card := Finset.card_le_card hsub
    _ = ∏ j : Fin Dim.d2.toNat, (S j).card := Fintype.card_piFinset S
    _ ≤ ∏ _j : Fin Dim.d2.toNat, (2 * r + 1) := Finset.prod_le_prod fun j _ => hS_card j
    _ = (2 * r + 1) ^ 2 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl

private lemma wideKernelZ_lower {r : ℝ} (hr : 4 ≤ r) (hL : (r : ℝ) ≤ (L : ℝ)) :
    r ^ 2 / 4 ≤ wideKernelZ L r := by
  let m : ℕ := Nat.floor (r / 2)
  have hm_le : (m : ℝ) ≤ r / 2 := Nat.floor_le (by linarith)
  have hm_gt : r / 2 - 1 < (m : ℝ) := Nat.sub_one_lt_floor (r / 2)
  have hm1_le_L : m + 1 ≤ L := by
    have h1 : ((m + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by push_cast; linarith
    exact_mod_cast h1
  let box : Finset (Sites .d2 L) :=
    (Fintype.piFinset fun _ : Fin Dim.d2.toNat => Finset.range (m + 1)).image
      (fun v j => (v j : ZMod L))
  have hinj : Set.InjOn (fun (v : Fin Dim.d2.toNat → ℕ) (j : Fin Dim.d2.toNat) => (v j : ZMod L))
      ↑(Fintype.piFinset fun _ : Fin Dim.d2.toNat => Finset.range (m + 1)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    funext j
    have h1 : v₁ j < m + 1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hv₁ j)
    have h2 : v₂ j < m + 1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hv₂ j)
    have hval := congrArg ZMod.val (congrFun heq j)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hval
    exact hval
  have hcard : box.card = (m + 1) ^ 2 := by
    rw [Finset.card_image_of_injOn hinj, Fintype.card_piFinset_const, Finset.card_range]
    rfl
  have h1_on_box : ∀ u ∈ box, wideRawKernel r u = 1 := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    apply radialProfile_eq_one
    rw [div_le_iff₀ (by linarith : 0 < r)]
    have hdist : torusMaxDist (fun j => (v j : ZMod L)) 0 ≤ m := by
      rw [Whitney.torusMaxDist_eq_sup_coordDist]
      refine Finset.sup_le fun j _ => ?_
      have hj : v j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hv j))
      exact (coordDist_natCast_zero_le (v j)).trans hj
    have hdist_r : (torusMaxDist (fun j => (v j : ZMod L)) 0 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hdist
    linarith
  have hsum_le : (box.card : ℝ) ≤ wideKernelZ L r := by
    calc (box.card : ℝ) = ∑ _u ∈ box, (1 : ℝ) := by simp
      _ = ∑ u ∈ box, wideRawKernel r u := Finset.sum_congr rfl fun u hu => (h1_on_box u hu).symm
      _ ≤ ∑ u : Sites .d2 L, wideRawKernel r u :=
          Finset.sum_le_univ_sum_of_nonneg fun u => (radialProfile_bounds _).1
  rw [hcard, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hsum_le
  have hsq : r ^ 2 / 4 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
  exact hsq.trans hsum_le

lemma wideKernelZ_pos {r : ℝ} (hr : 4 ≤ r) (hL : r ≤ (L : ℝ)) : 0 < wideKernelZ L r := by
  have := wideKernelZ_lower (L := L) hr hL; nlinarith

lemma wideConvKernel_nonneg {r : ℝ} (hr : 4 ≤ r) (hL : r ≤ (L : ℝ)) (u : Sites .d2 L) :
    0 ≤ wideConvKernel r u :=
  div_nonneg (radialProfile_bounds _).1 (wideKernelZ_pos hr hL).le

lemma wideConvKernel_sum_eq_one {r : ℝ} (hr : 4 ≤ r) (hL : r ≤ (L : ℝ)) :
    ∑ u : Sites .d2 L, wideConvKernel r u = 1 := by
  unfold wideConvKernel
  rw [← Finset.sum_div]
  exact div_self (wideKernelZ_pos hr hL).ne'

lemma wideConvKernel_eq_zero_of_ge {r : ℝ} (hr : 0 < r) {u : Sites .d2 L}
    (h : r ≤ (torusMaxDist u 0 : ℝ)) : wideConvKernel r u = 0 := by
  unfold wideConvKernel wideRawKernel
  rw [radialProfile_eq_zero ((one_le_div hr).mpr h), zero_div]

lemma wideConvKernel_le {r : ℝ} (hr : 4 ≤ r) (hL : r ≤ (L : ℝ)) (u : Sites .d2 L) :
    wideConvKernel r u ≤ 4 / r ^ 2 := by
  have hZ := wideKernelZ_lower (L := L) hr hL
  have hZp := wideKernelZ_pos (L := L) hr hL
  unfold wideConvKernel
  rw [div_le_div_iff₀ hZp (by positivity)]
  have h1 : wideRawKernel r u ≤ 1 := (radialProfile_bounds _).2
  nlinarith [sq_nonneg r]

lemma wideConvKernel_l2_sq_le {r : ℝ} (hr : 4 ≤ r) (hL : r ≤ (L : ℝ)) :
    ∑ u : Sites .d2 L, (wideConvKernel r u) ^ 2 ≤ 4 / r ^ 2 := by
  calc ∑ u : Sites .d2 L, (wideConvKernel r u) ^ 2
      ≤ ∑ u : Sites .d2 L, (4 / r ^ 2) * wideConvKernel r u := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (wideConvKernel_le hr hL u) (wideConvKernel_nonneg hr hL u)
    _ = (4 / r ^ 2) * ∑ u : Sites .d2 L, wideConvKernel r u := by rw [← Finset.mul_sum]
    _ = 4 / r ^ 2 := by rw [wideConvKernel_sum_eq_one hr hL, mul_one]

lemma wideConvKernel_step_abs_le {r : ℝ} (hr : 4 ≤ r) (hL : r ≤ (L : ℝ))
    (a : Fin Dim.d2.toNat) (u : Sites .d2 L) :
    |wideConvKernel r (u + Pi.single a 1) - wideConvKernel r u| ≤ 8 / r ^ 3 := by
  have hZ := wideKernelZ_lower (L := L) hr hL
  have hZp := wideKernelZ_pos (L := L) hr hL
  have hrp : 0 < r := by linarith
  have hstep : torusMaxDist u (u + Pi.single a 1) ≤ 1 := GluePrice.torusMaxDist_add_single_le_one u a
  have hdist1 : |(torusMaxDist (u + Pi.single a 1) 0 : ℝ) - (torusMaxDist u 0 : ℝ)| ≤ 1 := by
    have h1 : torusMaxDist (u + Pi.single a 1) 0 ≤ torusMaxDist u 0 + 1 := by
      calc torusMaxDist (u + Pi.single a 1) 0
          ≤ torusMaxDist (u + Pi.single a 1) u + torusMaxDist u 0 :=
            Whitney.torusMaxDist_triangle _ u 0
        _ = torusMaxDist u (u + Pi.single a 1) + torusMaxDist u 0 := by
            rw [Whitney.torusMaxDist_comm]
        _ ≤ 1 + torusMaxDist u 0 := Nat.add_le_add_right hstep _
        _ = torusMaxDist u 0 + 1 := Nat.add_comm _ _
    have h2 : torusMaxDist u 0 ≤ torusMaxDist (u + Pi.single a 1) 0 + 1 := by
      calc torusMaxDist u 0
          ≤ torusMaxDist u (u + Pi.single a 1) + torusMaxDist (u + Pi.single a 1) 0 :=
            Whitney.torusMaxDist_triangle u _ 0
        _ ≤ 1 + torusMaxDist (u + Pi.single a 1) 0 := Nat.add_le_add_right hstep _
        _ = torusMaxDist (u + Pi.single a 1) 0 + 1 := Nat.add_comm _ _
    have h1' : (torusMaxDist (u + Pi.single a 1) 0 : ℝ) ≤ (torusMaxDist u 0 : ℝ) + 1 := by
      exact_mod_cast h1
    have h2' : (torusMaxDist u 0 : ℝ) ≤ (torusMaxDist (u + Pi.single a 1) 0 : ℝ) + 1 := by
      exact_mod_cast h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hraw : |wideRawKernel r (u + Pi.single a 1) - wideRawKernel r u| ≤ 2 / r := by
    calc |wideRawKernel r (u + Pi.single a 1) - wideRawKernel r u|
        ≤ 2 * |(torusMaxDist (u + Pi.single a 1) 0 : ℝ) / r - (torusMaxDist u 0 : ℝ) / r| :=
          radialProfile_lip _ _
      _ = 2 * (|(torusMaxDist (u + Pi.single a 1) 0 : ℝ) - (torusMaxDist u 0 : ℝ)| / r) := by
          rw [← sub_div, abs_div, abs_of_pos hrp]
      _ ≤ 2 * (1 / r) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hdist1 hrp.le) zero_le_two
      _ = 2 / r := by ring
  unfold wideConvKernel
  rw [← sub_div, abs_div, abs_of_pos hZp, div_le_div_iff₀ hZp (by positivity)]
  have hraw_mul : |wideRawKernel r (u + Pi.single a 1) - wideRawKernel r u| * r ^ 3 ≤ 2 * r ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hraw (show 0 ≤ r ^ 3 by positivity)
    have h2 : (2 / r) * r ^ 3 = 2 * r ^ 2 := by field_simp [hrp.ne']
    linarith only [h1, h2]
  nlinarith only [hraw_mul, hZ]

private lemma wideConvKernel_grad_support_card {r : ℝ} (hr : 4 ≤ r) :
    let S := (Finset.univ : Finset (Sites .d2 L)).filter fun u =>
      torusMaxDist u 0 ≤ Nat.ceil r + 1
    (S.card : ℝ) ≤ 16 * r ^ 2 := by
  intro S
  have hcard := torusMaxDist_ball_card_le_zero (L := L) (Nat.ceil r + 1)
  have hceil : (Nat.ceil r : ℝ) < r + 1 := Nat.ceil_lt_add_one (by linarith)
  have h2 : (2 * ((Nat.ceil r + 1 : ℕ) : ℝ) + 1) ≤ 4 * r := by push_cast; linarith
  have hcard_r : (S.card : ℝ) ≤ (2 * ((Nat.ceil r + 1 : ℕ) : ℝ) + 1) ^ 2 := by
    exact_mod_cast hcard
  have hsq : (2 * ((Nat.ceil r + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ (4 * r) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  nlinarith only [hcard_r, hsq]

lemma wideConvKernel_grad_l1_le {r : ℝ} (hr : 4 ≤ r) (hL : r ≤ (L : ℝ))
    (a : Fin Dim.d2.toNat) :
    ∑ u : Sites .d2 L, |wideConvKernel r (u + Pi.single a 1) - wideConvKernel r u| ≤ 128 / r := by
  have hrp : 0 < r := by linarith
  let S := (Finset.univ : Finset (Sites .d2 L)).filter fun u =>
    torusMaxDist u 0 ≤ Nat.ceil r + 1
  have hsub : ∑ u : Sites .d2 L, |wideConvKernel r (u + Pi.single a 1) - wideConvKernel r u| =
      ∑ u ∈ S, |wideConvKernel r (u + Pi.single a 1) - wideConvKernel r u| := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun u _ hu => ?_
    have hgt : Nat.ceil r + 1 < torusMaxDist u 0 := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hu
      exact hu
    have hu_ge : r ≤ (torusMaxDist u 0 : ℝ) :=
      (Nat.le_ceil r).trans (by exact_mod_cast (show Nat.ceil r ≤ torusMaxDist u 0 by omega))
    have hstep := GluePrice.torusMaxDist_add_single_le_one u a
    have htri : torusMaxDist u 0 ≤ torusMaxDist (u + Pi.single a 1) 0 + 1 := by
      calc torusMaxDist u 0
          ≤ torusMaxDist u (u + Pi.single a 1) + torusMaxDist (u + Pi.single a 1) 0 :=
            Whitney.torusMaxDist_triangle u _ 0
        _ ≤ 1 + torusMaxDist (u + Pi.single a 1) 0 := Nat.add_le_add_right hstep _
        _ = torusMaxDist (u + Pi.single a 1) 0 + 1 := Nat.add_comm _ _
    have hu1_ge : r ≤ (torusMaxDist (u + Pi.single a 1) 0 : ℝ) :=
      (Nat.le_ceil r).trans (by exact_mod_cast (show Nat.ceil r ≤ torusMaxDist (u + Pi.single a 1) 0 by omega))
    rw [wideConvKernel_eq_zero_of_ge hrp hu1_ge, wideConvKernel_eq_zero_of_ge hrp hu_ge,
      sub_self, abs_zero]
  rw [hsub]
  calc ∑ u ∈ S, |wideConvKernel r (u + Pi.single a 1) - wideConvKernel r u|
      ≤ ∑ _u ∈ S, (8 / r ^ 3) := Finset.sum_le_sum fun u _ => wideConvKernel_step_abs_le hr hL a u
    _ = (S.card : ℝ) * (8 / r ^ 3) := by simp
    _ ≤ (16 * r ^ 2) * (8 / r ^ 3) :=
        mul_le_mul_of_nonneg_right (wideConvKernel_grad_support_card hr) (by positivity)
    _ = 128 / r := by field_simp [hrp.ne']; ring

lemma wideConvKernel_grad_l2_sq_le {r : ℝ} (hr : 4 ≤ r) (hL : r ≤ (L : ℝ))
    (a : Fin Dim.d2.toNat) :
    ∑ u : Sites .d2 L, (wideConvKernel r (u + Pi.single a 1) - wideConvKernel r u) ^ 2 ≤
      1024 / r ^ 4 := by
  have hrp : 0 < r := by linarith
  calc ∑ u : Sites .d2 L, (wideConvKernel r (u + Pi.single a 1) - wideConvKernel r u) ^ 2
      ≤ ∑ u : Sites .d2 L, (8 / r ^ 3) *
          |wideConvKernel r (u + Pi.single a 1) - wideConvKernel r u| := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_right (wideConvKernel_step_abs_le hr hL a u) (abs_nonneg _)
    _ = (8 / r ^ 3) * ∑ u : Sites .d2 L,
          |wideConvKernel r (u + Pi.single a 1) - wideConvKernel r u| := by rw [← Finset.mul_sum]
    _ ≤ (8 / r ^ 3) * (128 / r) :=
        mul_le_mul_of_nonneg_left (wideConvKernel_grad_l1_le hr hL a) (by positivity)
    _ = 1024 / r ^ 4 := by field_simp [hrp.ne']; ring

omit [NeZero L] in
/-- When `ϱ = ⌈(R / ζ)^{1/2}⌉₊ ≤ ς * ζ * R` and `ζ * R ≤ torusDist W x`,
`wideRadius2D ς ζ R W x = ς * ζ * R`. -/
lemma wideRadius2D_eq_const_of_ge {ς ζ R : ℝ} (hς : 0 < ς)
    (hϱ : (Nat.ceil ((R / ζ) ^ ((1 : ℝ) / 2)) : ℝ) ≤ ς * ζ * R)
    {W : Region .d2 L} {x : Sites .d2 L} (hdist : ζ * R ≤ (Whitney.torusDist W x : ℝ)) :
    wideRadius2D ς ζ R W x = ς * ζ * R := by
  unfold wideRadius2D
  have hmin : min (ς * (Whitney.torusDist W x : ℝ)) (ς * ζ * R) = ς * ζ * R :=
    min_eq_right (by nlinarith [mul_le_mul_of_nonneg_left hdist hς.le])
  rw [hmin, max_eq_right hϱ]

lemma wideRadius2D_eq_const_of_away {ς ζ R : ℝ} (hς : 0 < ς) (_hζ : 0 < ζ) (_hR : 0 < R)
    (hϱ : (Nat.ceil ((R / ζ) ^ ((1 : ℝ) / 2)) : ℝ) ≤ ς * ζ * R)
    {W : Region .d2 L} (hW : W.Nonempty) {x : Sites .d2 L}
    (hx : x ∈ away .d2 (2 * ζ * R) W) :
    wideRadius2D ς ζ R W x = ς * ζ * R := by
  apply wideRadius2D_eq_const_of_ge hς hϱ
  obtain ⟨z, hz, hdist⟩ := Whitney.exists_mem_torusDist hW x
  rw [hdist]
  have h2 := (Finset.mem_filter.mp hx).2 z hz
  nlinarith

/-- On `away .d2 (2 * ζ * R) W`, the wide-window kernel `wideWeight Wᶜ (wideRadius2D ς ζ R W) x z`
equals the pure torus convolution kernel `wideConvKernel (ς * ζ * R) (x - z)`. -/
lemma wideWeight_eq_conv_of_away {ς ζ R : ℝ} (hς : 0 < ς) (hς1 : ς ≤ 1)
    (hζ : 0 < ζ) (hR : 0 < R) (hr4 : 4 ≤ ς * ζ * R) (hL : ς * ζ * R ≤ (L : ℝ))
    (hϱ : (Nat.ceil ((R / ζ) ^ ((1 : ℝ) / 2)) : ℝ) ≤ ς * ζ * R)
    {W : Region .d2 L} (hW : W.Nonempty) {x : Sites .d2 L}
    (hx : x ∈ away .d2 (2 * ζ * R) W) {z : Sites .d2 L} (hz : z ∈ Wᶜ) :
    wideWeight Wᶜ (wideRadius2D ς ζ R W) x z = wideConvKernel (ς * ζ * R) (x - z) := by
  have hb' : wideRadius2D ς ζ R W x = ς * ζ * R :=
    wideRadius2D_eq_const_of_away hς hζ hR hϱ hW hx
  have hrp : 0 < ς * ζ * R := by linarith
  have hZ_eq : (∑ w ∈ Wᶜ, radialProfile ((torusMaxDist w x : ℝ) / (ς * ζ * R))) =
      wideKernelZ L (ς * ζ * R) := by
    have hsub : (∑ w ∈ Wᶜ, radialProfile ((torusMaxDist w x : ℝ) / (ς * ζ * R))) =
        ∑ w : Sites .d2 L, radialProfile ((torusMaxDist w x : ℝ) / (ς * ζ * R)) := by
      refine Finset.sum_subset (Finset.subset_univ Wᶜ) fun w _ hw => ?_
      have hwW : w ∈ W := by simpa using hw
      have hdist : 2 * ζ * R ≤ (torusMaxDist x w : ℝ) := (Finset.mem_filter.mp hx).2 w hwW
      rw [Whitney.torusMaxDist_comm] at hdist
      have hge : ς * ζ * R ≤ (torusMaxDist w x : ℝ) := by nlinarith
      exact radialProfile_eq_zero ((one_le_div hrp).mpr hge)
    rw [hsub]
    unfold wideKernelZ wideRawKernel
    refine Finset.sum_bij (fun (w : Sites .d2 L) _ => x - w)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => sub_right_injective h)
      (fun u _ => ⟨x - u, Finset.mem_univ _, sub_sub_self x u⟩) fun w _ => ?_
    rw [torusMaxDist_sub_zero_eq]
  unfold wideWeight wideConvKernel wideRawKernel
  dsimp only
  rw [hb', hZ_eq, ite_eq_left ⟨hz, wideKernelZ_pos hr4 hL⟩, torusMaxDist_sub_zero_eq]

/-- On `away .d2 (2 * ζ * R) W`, `wideBloch Wᶜ (wideRadius2D ς ζ R W) n x` equals the full-torus
convolution `∑ y, wideConvKernel (ς * ζ * R) (x - y) • n y`. -/
lemma wideBloch_eq_conv_of_away {ς ζ R : ℝ} (hς : 0 < ς) (hς1 : ς ≤ 1)
    (hζ : 0 < ζ) (hR : 0 < R) (hr4 : 4 ≤ ς * ζ * R) (hL : ς * ζ * R ≤ (L : ℝ))
    (hϱ : (Nat.ceil ((R / ζ) ^ ((1 : ℝ) / 2)) : ℝ) ≤ ς * ζ * R)
    {W : Region .d2 L} (hW : W.Nonempty) {x : Sites .d2 L}
    (hx : x ∈ away .d2 (2 * ζ * R) W) (n : Sites .d2 L → Fin 3 → ℝ) (j : Fin 3) :
    wideBloch Wᶜ (wideRadius2D ς ζ R W) n x j =
      ∑ z : Sites .d2 L, wideConvKernel (ς * ζ * R) (x - z) * n z j := by
  have hrp : 0 < ς * ζ * R := by linarith
  unfold wideBloch
  rw [Finset.sum_congr rfl fun z hz => by
    rw [wideWeight_eq_conv_of_away hς hς1 hζ hR hr4 hL hϱ hW hx hz]]
  refine Finset.sum_subset (Finset.subset_univ Wᶜ) fun z _ hz => ?_
  have hzW : z ∈ W := by simpa using hz
  have hdist : 2 * ζ * R ≤ (torusMaxDist x z : ℝ) := (Finset.mem_filter.mp hx).2 z hzW
  rw [Whitney.torusMaxDist_comm, ← torusMaxDist_sub_zero_eq] at hdist
  have hge : ς * ζ * R ≤ (torusMaxDist (x - z) 0 : ℝ) := by nlinarith
  rw [wideConvKernel_eq_zero_of_ge hrp hge, zero_mul]

/-! ### Part 2: Uniform-in-`R` wide-window mean spin and spin-gradient oscillation bound -/

/-- Explicit oscillation prefactor for `wideBloch` (`d = 2`). -/
def wideSpinOscFactor (ς ζ : ℝ) : ℝ :=
  2 / (ς * ζ) + 64 / (ς * ζ) ^ 2

lemma wideSpinOscFactor_nonneg {ς ζ : ℝ} (hς : 0 ≤ ς) (hζ : 0 ≤ ζ) :
    0 ≤ wideSpinOscFactor ς ζ := by
  unfold wideSpinOscFactor; positivity

omit [NeZero L] in
private lemma euclidNorm3_weighted_sum_le {S : Finset (Sites .d2 L)}
    (c : Sites .d2 L → ℝ) (v : Sites .d2 L → Fin 3 → ℝ) :
    euclidNorm3 (fun j => ∑ y ∈ S, c y * v y j) ≤
      Real.sqrt (∑ y ∈ S, (c y) ^ 2) * Real.sqrt (∑ y ∈ S, ∑ j : Fin 3, (v y j) ^ 2) := by
  unfold euclidNorm3
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ j : Fin 3, (∑ y ∈ S, c y * v y j) ^ 2
      ≤ ∑ j : Fin 3, (∑ y ∈ S, (c y) ^ 2) * (∑ y ∈ S, (v y j) ^ 2) :=
        Finset.sum_le_sum fun j _ => Finset.sum_mul_sq_le_sq_mul_sq S c (fun y => v y j)
    _ = (∑ y ∈ S, (c y) ^ 2) * ∑ j : Fin 3, ∑ y ∈ S, (v y j) ^ 2 := by rw [← Finset.mul_sum]
    _ = (∑ y ∈ S, (c y) ^ 2) * ∑ y ∈ S, ∑ j : Fin 3, (v y j) ^ 2 := by rw [Finset.sum_comm]

/-- **Uniform-in-`R` wide-window spin & gradient bound (`wideBloch_mean_and_grad_le_uniform`)**:
exact 2D wide-window analogue of `FullCellsKernel.mean_spin_and_grad_le_uniform`. -/
theorem wideBloch_mean_and_grad_le_uniform
    {ς ζ R η' : ℝ} (hς : 0 < ς) (hς1 : ς ≤ 1) (hζ : 0 < ζ) (hR : 0 < R)
    (hr4 : 4 ≤ ς * ζ * R) (hrR : ς * ζ * R + 1 ≤ R) (hζR : 1 ≤ ζ * R)
    (hL : ς * ζ * R ≤ (L : ℝ))
    (hϱ : (Nat.ceil ((R / ζ) ^ ((1 : ℝ) / 2)) : ℝ) ≤ ς * ζ * R)
    {B W : Region .d2 L} (hW : W.Nonempty)
    {n : Sites .d2 L → Fin 3 → ℝ} {p : Fin 3 → ℝ}
    (hspin : (∑ z ∈ B ∩ Wᶜ, ∑ j : Fin 3, (n z j - p j) ^ 2) / R ^ 2 ≤ η')
    {x : Sites .d2 L} (hxB : x ∈ away .d2 R Bᶜ) (hxW : x ∈ away .d2 (3 * ζ * R) W) :
    let N := wideBloch Wᶜ (wideRadius2D ς ζ R W) n
    euclidNorm3 (N x - p) + ∑ a : Fin Dim.d2.toNat, euclidNorm3 (scaledGrad a R N x) ≤
      wideSpinOscFactor ς ζ * Real.sqrt (max 0 η') := by
  intro N
  have hrp : 0 < ς * ζ * R := by linarith
  have hςζ : 0 < ς * ζ := mul_pos hς hζ
  have hsum_spin : ∑ z ∈ B ∩ Wᶜ, ∑ j : Fin 3, (n z j - p j) ^ 2 ≤ R ^ 2 * max 0 η' := by
    have h1 := (div_le_iff₀ (sq_pos_of_pos hR)).mp hspin
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right 0 η') (sq_nonneg R)) |>.trans_eq (mul_comm _ _)
  have hsqrt_spin : Real.sqrt (∑ z ∈ B ∩ Wᶜ, ∑ j : Fin 3, (n z j - p j) ^ 2) ≤
      R * Real.sqrt (max 0 η') := by
    calc Real.sqrt (∑ z ∈ B ∩ Wᶜ, ∑ j : Fin 3, (n z j - p j) ^ 2)
        ≤ Real.sqrt (R ^ 2 * max 0 η') := Real.sqrt_le_sqrt hsum_spin
      _ = R * Real.sqrt (max 0 η') := by rw [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
  let K := wideConvKernel (L := L) (ς * ζ * R)
  have hKsum : ∑ y : Sites .d2 L, K (x - y) = 1 := by
    refine Eq.trans ?_ (wideConvKernel_sum_eq_one (L := L) hr4 hL)
    exact Finset.sum_bij (fun (y : Sites .d2 L) _ => x - y)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => sub_right_injective h)
      (fun u _ => ⟨x - u, Finset.mem_univ _, sub_sub_self x u⟩) (fun _ _ => rfl)
  -- Value bound `euclidNorm3 (N x - p) ≤ (2 / (ς * ζ)) * sqrt (max 0 η')`:
  have hval : euclidNorm3 (N x - p) ≤ (2 / (ς * ζ)) * Real.sqrt (max 0 η') := by
    have hxW2 : x ∈ away .d2 (2 * ζ * R) W := away_mono_dist (by linarith) W hxW
    have hdiff : N x - p = fun j => ∑ y ∈ B ∩ Wᶜ, K (x - y) * (n y j - p j) := by
      funext j
      change N x j - p j = _
      dsimp only [N]
      rw [wideBloch_eq_conv_of_away hς hς1 hζ hR hr4 hL hϱ hW hxW2 n j]
      have hp_eq : p j = ∑ y : Sites .d2 L, K (x - y) * p j := by
        rw [← Finset.sum_mul, hKsum, one_mul]
      conv_lhs => rhs; rw [hp_eq]
      rw [← Finset.sum_sub_distrib]
      have hterm : (∑ y : Sites .d2 L, (wideConvKernel (ς * ζ * R) (x - y) * n y j - K (x - y) * p j)) =
          ∑ y : Sites .d2 L, K (x - y) * (n y j - p j) :=
        Finset.sum_congr rfl fun y _ => by dsimp only [K]; ring
      rw [hterm]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      have h0 : K (x - y) = 0 := by
        by_contra hne
        have hlt : (torusMaxDist (x - y) 0 : ℝ) < ς * ζ * R :=
          lt_of_not_ge fun hge => hne (wideConvKernel_eq_zero_of_ge hrp hge)
        rw [torusMaxDist_sub_zero_eq, Whitney.torusMaxDist_comm] at hlt
        exact hy (Finset.mem_inter.mpr
          ⟨mem_of_away_compl_of_dist_lt hxB (by linarith),
           mem_of_away_compl_of_dist_lt (by simpa only [compl_compl] using hxW) (by nlinarith)⟩)
      rw [h0, zero_mul]
    rw [hdiff]
    have hcs := euclidNorm3_weighted_sum_le (S := B ∩ Wᶜ) (fun y => K (x - y)) (fun y j => n y j - p j)
    have hK2 : Real.sqrt (∑ y ∈ B ∩ Wᶜ, (K (x - y)) ^ 2) ≤ 2 / (ς * ζ * R) := by
      have h1 : ∑ y ∈ B ∩ Wᶜ, (K (x - y)) ^ 2 ≤ ∑ u : Sites .d2 L, (K u) ^ 2 := by
        refine (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans_eq ?_
        exact Finset.sum_bij (fun (y : Sites .d2 L) _ => x - y)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => sub_right_injective h)
          (fun u _ => ⟨x - u, Finset.mem_univ _, sub_sub_self x u⟩) (fun _ _ => rfl)
      have h2 := h1.trans (wideConvKernel_l2_sq_le (L := L) hr4 hL)
      calc Real.sqrt (∑ y ∈ B ∩ Wᶜ, (K (x - y)) ^ 2)
          ≤ Real.sqrt (4 / (ς * ζ * R) ^ 2) := Real.sqrt_le_sqrt h2
        _ = 2 / (ς * ζ * R) := by
            rw [show 4 / (ς * ζ * R) ^ 2 = (2 / (ς * ζ * R)) ^ 2 by ring,
              Real.sqrt_sq (by positivity)]
    calc euclidNorm3 (fun j => ∑ y ∈ B ∩ Wᶜ, K (x - y) * (n y j - p j))
        ≤ Real.sqrt (∑ y ∈ B ∩ Wᶜ, (K (x - y)) ^ 2) *
            Real.sqrt (∑ y ∈ B ∩ Wᶜ, ∑ j : Fin 3, (n y j - p j) ^ 2) := hcs
      _ ≤ (2 / (ς * ζ * R)) * (R * Real.sqrt (max 0 η')) :=
          mul_le_mul hK2 hsqrt_spin (Real.sqrt_nonneg _) (by positivity)
      _ = (2 / (ς * ζ)) * Real.sqrt (max 0 η') := by field_simp [hR.ne', hςζ.ne']
  -- Gradient bound per axis `euclidNorm3 (scaledGrad a R N x) ≤ (32 / (ς * ζ)^2) * sqrt (max 0 η')`:
  have hgrad : ∀ a : Fin Dim.d2.toNat,
      euclidNorm3 (scaledGrad a R N x) ≤ (32 / (ς * ζ) ^ 2) * Real.sqrt (max 0 η') := by
    intro a
    let x' := x + Pi.single a 1
    have hxW2 : x ∈ away .d2 (2 * ζ * R) W := away_mono_dist (by linarith) W hxW
    have hx'W2 : x' ∈ away .d2 (2 * ζ * R) W :=
      away_mono_dist (by linarith) W (step_mem_away_of_away hxW a)
    have hx'B : x' ∈ away .d2 (R - 1) Bᶜ := step_mem_away_of_away hxB a
    let ΔK (y : Sites .d2 L) : ℝ := R * (K (x' - y) - K (x - y))
    have hΔsum : ∑ y : Sites .d2 L, ΔK y = 0 := by
      have hKsum' : ∑ y : Sites .d2 L, K (x' - y) = 1 := by
        refine Eq.trans ?_ (wideConvKernel_sum_eq_one (L := L) hr4 hL)
        exact Finset.sum_bij (fun (y : Sites .d2 L) _ => x' - y)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => sub_right_injective h)
          (fun u _ => ⟨x' - u, Finset.mem_univ _, sub_sub_self x' u⟩) (fun _ _ => rfl)
      simp only [ΔK, ← Finset.mul_sum, Finset.sum_sub_distrib, hKsum', hKsum, sub_self, mul_zero]
    have hvec : scaledGrad a R N x = fun j => ∑ y ∈ B ∩ Wᶜ, ΔK y * (n y j - p j) := by
      funext j
      unfold scaledGrad
      change R * (N x' j - N x j) = _
      dsimp only [N]
      rw [wideBloch_eq_conv_of_away hς hς1 hζ hR hr4 hL hϱ hW hx'W2 n j,
        wideBloch_eq_conv_of_away hς hς1 hζ hR hr4 hL hϱ hW hxW2 n j,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      have hsubp : (∑ y : Sites .d2 L, R * (K (x' - y) * n y j - K (x - y) * n y j)) =
          ∑ y : Sites .d2 L, ΔK y * (n y j - p j) := by
        have hzero : ∑ y : Sites .d2 L, ΔK y * p j = 0 := by
          rw [← Finset.sum_mul, hΔsum, zero_mul]
        calc ∑ y : Sites .d2 L, R * (K (x' - y) * n y j - K (x - y) * n y j)
            = (∑ y : Sites .d2 L, ΔK y * n y j) - ∑ y : Sites .d2 L, ΔK y * p j := by
              rw [hzero, sub_zero]
              refine Finset.sum_congr rfl fun y _ => by dsimp only [ΔK]; ring
          _ = ∑ y : Sites .d2 L, ΔK y * (n y j - p j) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun y _ => by ring
      rw [hsubp]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      have h0 : ΔK y = 0 := by
        by_contra hne
        have hor : K (x' - y) ≠ 0 ∨ K (x - y) ≠ 0 := by
          by_contra hb; push Not at hb
          exact hne (by simp [ΔK, hb.1, hb.2])
        rcases hor with h1 | h2
        · have hlt : (torusMaxDist (x' - y) 0 : ℝ) < ς * ζ * R :=
            lt_of_not_ge fun hge => h1 (wideConvKernel_eq_zero_of_ge hrp hge)
          rw [torusMaxDist_sub_zero_eq, Whitney.torusMaxDist_comm] at hlt
          exact hy (Finset.mem_inter.mpr
            ⟨mem_of_away_compl_of_dist_lt hx'B (by linarith),
             mem_of_away_compl_of_dist_lt (by simpa only [compl_compl] using hx'W2) (by nlinarith)⟩)
        · have hlt : (torusMaxDist (x - y) 0 : ℝ) < ς * ζ * R :=
            lt_of_not_ge fun hge => h2 (wideConvKernel_eq_zero_of_ge hrp hge)
          rw [torusMaxDist_sub_zero_eq, Whitney.torusMaxDist_comm] at hlt
          exact hy (Finset.mem_inter.mpr
            ⟨mem_of_away_compl_of_dist_lt hxB (by linarith),
             mem_of_away_compl_of_dist_lt (by simpa only [compl_compl] using hxW2) (by nlinarith)⟩)
      rw [h0, zero_mul]
    rw [hvec]
    have hcs := euclidNorm3_weighted_sum_le (S := B ∩ Wᶜ) ΔK (fun y j => n y j - p j)
    have hΔ2 : Real.sqrt (∑ y ∈ B ∩ Wᶜ, (ΔK y) ^ 2) ≤ 32 / ((ς * ζ) ^ 2 * R) := by
      have h1 : ∑ y ∈ B ∩ Wᶜ, (ΔK y) ^ 2 ≤
          R ^ 2 * ∑ u : Sites .d2 L, (K (u + Pi.single a 1) - K u) ^ 2 := by
        refine (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans_eq ?_
        have hrew : ∀ y : Sites .d2 L, (ΔK y) ^ 2 = R ^ 2 * (K (x' - y) - K (x - y)) ^ 2 :=
          fun y => by dsimp only [ΔK]; ring
        simp_rw [hrew, ← Finset.mul_sum]
        congr 1
        refine Finset.sum_bij (fun (y : Sites .d2 L) _ => x - y)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => sub_right_injective h)
          (fun u _ => ⟨x - u, Finset.mem_univ _, sub_sub_self x u⟩) fun y _ => ?_
        have hsh : x' - y = x - y + Pi.single a 1 := by dsimp only [x']; abel
        rw [hsh]
      have h2 := h1.trans (mul_le_mul_of_nonneg_left
        (wideConvKernel_grad_l2_sq_le (L := L) hr4 hL a) (sq_nonneg R))
      have h3 : R ^ 2 * (1024 / (ς * ζ * R) ^ 4) = (32 / ((ς * ζ) ^ 2 * R)) ^ 2 := by
        field_simp [hR.ne', hςζ.ne']; ring
      calc Real.sqrt (∑ y ∈ B ∩ Wᶜ, (ΔK y) ^ 2)
          ≤ Real.sqrt ((32 / ((ς * ζ) ^ 2 * R)) ^ 2) := Real.sqrt_le_sqrt (h2.trans_eq h3)
        _ = 32 / ((ς * ζ) ^ 2 * R) := Real.sqrt_sq (by positivity)
    calc euclidNorm3 (fun j => ∑ y ∈ B ∩ Wᶜ, ΔK y * (n y j - p j))
        ≤ Real.sqrt (∑ y ∈ B ∩ Wᶜ, (ΔK y) ^ 2) *
            Real.sqrt (∑ y ∈ B ∩ Wᶜ, ∑ j : Fin 3, (n y j - p j) ^ 2) := hcs
      _ ≤ (32 / ((ς * ζ) ^ 2 * R)) * (R * Real.sqrt (max 0 η')) :=
          mul_le_mul hΔ2 hsqrt_spin (Real.sqrt_nonneg _) (by positivity)
      _ = (32 / (ς * ζ) ^ 2) * Real.sqrt (max 0 η') := by field_simp [hR.ne', hςζ.ne']
  have hgrad_sum : ∑ a : Fin Dim.d2.toNat, euclidNorm3 (scaledGrad a R N x) ≤
      (64 / (ς * ζ) ^ 2) * Real.sqrt (max 0 η') := by
    calc ∑ a : Fin Dim.d2.toNat, euclidNorm3 (scaledGrad a R N x)
        ≤ ∑ _a : Fin Dim.d2.toNat, (32 / (ς * ζ) ^ 2) * Real.sqrt (max 0 η') :=
          Finset.sum_le_sum fun a _ => hgrad a
      _ = (64 / (ς * ζ) ^ 2) * Real.sqrt (max 0 η') := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp only [Dim.toNat]; norm_num; ring
  unfold wideSpinOscFactor
  linarith only [hval, hgrad_sum]

end DeepWideKernel

/-! ### Part 3: `WideSpinScales`, `wide_slow_on_2d`, `wide_bond_cap_2d`, `wide_box_cap_2d` -/

section WideSpinBounds

open GluePrice

/-- Scale conditions for wide-window spin/sea-bond bounds in `d = 2`. -/
structure WideSpinScales (L : ℕ) (R w ς ζ η : ℝ) (kc : ℕ) : Prop where
  hR : 1 ≤ R
  hw : 24 ≤ w
  hς : 0 < ς
  small : ς < 1
  hζ : 0 < ζ
  narrow : 3 * ζ ≤ w
  thick : 1 ≤ ζ * R
  hr4 : 4 ≤ ς * ζ * R
  hrR : ς * ζ * R + 1 ≤ R
  hL_r : ς * ζ * R ≤ (L : ℝ)
  hϱ : (Nat.ceil ((R / ζ) ^ ((1 : ℝ) / 2)) : ℝ) ≤ ς * ζ * R
  divides : 2 ^ kc ∣ L
  lower : ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ)
  upper : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R
  reach : ((2 ^ kc : ℕ) : ℝ) + 1 ≤ R
  osc : wideSpinOscFactor ς ζ * Real.sqrt (max 0 η) ≤ (w ^ 3)⁻¹

variable {R w ς ζ η τ : ℝ} {kc : ℕ} {W : Region .d2 L}
    {P : Finset (Region .d2 L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Wide-window smoothed Bloch mean vector of `s.original ω`. -/
def sideWideMean (s : Side W τ P ι κ) (ς ζ R : ℝ) (ω : ReadSpace W τ P ι) :
    Sites .d2 L → Fin 3 → ℝ :=
  wideBloch Wᶜ (wideRadius2D ς ζ R W) (s.original ω)

omit [Fintype ι] [DecidableEq ι] in
lemma sideWideDir_normalized (s : Side W τ P ι κ) (ς ζ R : ℝ) (ω : ReadSpace W τ P ι)
    {x : Sites .d2 L} (h : 3 / 4 ≤ euclidNorm3 (sideWideMean s ς ζ R ω x)) :
    sideWideDir s ς ζ R ω x = unitVec3 (sideWideMean s ς ζ R ω x) := by
  have hofLp : (wideBlochDir Wᶜ (wideRadius2D ς ζ R W) (labelSpinor Wᶜ s.cell ω.2) x).ofLp =
      sideWideMean s ς ζ R ω x := by
    funext i
    simp [wideBlochDir, sideWideMean, Side.original, wideBloch, blochDir_apply]
  have hne : wideBlochDir Wᶜ (wideRadius2D ς ζ R W) (labelSpinor Wᶜ s.cell ω.2) x ≠ 0 := by
    intro h0
    have hn : euclidNorm3 (sideWideMean s ς ζ R ω x) = 0 := by
      rw [← hofLp, euclidNorm3_ofLp, h0, norm_zero]
    linarith
  unfold sideWideDir sideWideSpin wideSpin
  rw [← unitVec3_canonical hne, hofLp]

omit [Fintype ι] [DecidableEq ι] in
lemma sideWide_near_mean (s : Side W τ P ι κ) (H : WideSpinScales L R w ς ζ η kc)
    {ω : ReadSpace W τ P ι} {B : Region .d2 L} {p : Fin 3 → ℝ}
    (hp : euclidNorm3 p = 1)
    (h : (∑ z ∈ B ∩ Wᶜ, ∑ j, (s.original ω z j - p j) ^ 2) / R ^ 2 ≤ η)
    {x : Sites .d2 L} (hx : x ∈ away .d2 R Bᶜ) (hd : 3 * ζ ≤ rescaledDist R W x) :
    euclidNorm3 (sideWideMean s ς ζ R ω x - p) +
      ∑ a : Fin Dim.d2.toNat, euclidNorm3 (scaledGrad a R (sideWideMean s ς ζ R ω) x) ≤
        (w ^ 3)⁻¹ ∧
    3 / 4 ≤ euclidNorm3 (sideWideMean s ς ζ R ω x) := by
  have hR : 0 < R := by linarith [H.hR]
  have hxW : x ∈ away .d2 (3 * ζ * R) W := by
    have := away_of_depth (d := .d2) (W := W) hR hd
    rwa [compl_compl] at this
  have ht := (wideBloch_mean_and_grad_le_uniform H.hς H.small.le H.hζ hR H.hr4 H.hrR H.thick
    H.hL_r H.hϱ s.nonempty h hx hxW).trans H.osc
  refine ⟨ht, euclidNorm3_ge_three_quarters_of_sub_le hp ?_⟩
  have hw3 : (24 : ℝ) ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ (by norm_num) H.hw _
  exact le_trans ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    euclidNorm3_nonneg _)).trans ht) (by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith : 0 < w ^ 3) (by norm_num : (0 : ℝ) < 4)]
      linarith)

omit [Fintype ι] [DecidableEq ι] in
lemma sideWide_near_direction (s : Side W τ P ι κ) (H : WideSpinScales L R w ς ζ η kc)
    {ω : ReadSpace W τ P ι} {B : Region .d2 L} {p : Fin 3 → ℝ}
    (hp : euclidNorm3 p = 1)
    (h : (∑ z ∈ B ∩ Wᶜ, ∑ j, (s.original ω z j - p j) ^ 2) / R ^ 2 ≤ η)
    {x : Sites .d2 L} (hx : x ∈ away .d2 R Bᶜ) (hd : 3 * ζ ≤ rescaledDist R W x) :
    euclidNorm3 (sideWideDir s ς ζ R ω x - p) ≤ 3 / w ^ 3 := by
  obtain ⟨ht, h₁⟩ := sideWide_near_mean s H hp h hx hd
  have hv : 0 < euclidNorm3 (sideWideMean s ς ζ R ω x) := by linarith
  rw [sideWideDir_normalized s ς ζ R ω h₁]
  refine (euclidNorm3_unitVec3_sub_unit_le hv hp).trans ?_
  rw [div_eq_mul_one_div (3 : ℝ), one_div]
  exact mul_le_mul ((div_le_iff₀ hv).mpr (by linarith))
    ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => euclidNorm3_nonneg _)).trans ht)
    (euclidNorm3_nonneg _) (by norm_num)

/-- **Wide-window slow-variation theorem (`wide_slow_on_2d`)**:
discharges the `SlowOn` hypothesis of `WideCollarData.wide_marginal_comparison_2d`! -/
theorem wide_slow_on_2d (s : Side W τ P ι κ) (H : WideSpinScales L R w ς ζ η kc)
    (K : Cells .d2 L R w) (ω : ReadSpace W τ P ι) :
    SlowOn R w W (s.nonfull K η ω) (sideWideDir s ς ζ R ω) := by
  intro x y hx hx₁ hx₂ hy₁ _ hxy
  have hw : 1 ≤ w := by linarith [H.hw]
  have hR : 0 < R := by linarith [H.hR]
  have hxW : x ∉ W := fun ha => by rw [rescaledDist_eq_zero_of_mem R ha] at hx₁; linarith
  obtain ⟨z, _, hxz, hfull⟩ := s.full_at hx hxW (by linarith)
  obtain ⟨p, hp, h⟩ := s.full_spin hfull
  have hxx : (torusMaxDist x x : ℝ) / R ≤ w / 16 := by
    rw [torusMaxDist_self', Nat.cast_zero, zero_div]; linarith
  have hi := sideWide_near_direction s H hp h (near_box hR hw hxz hxx) (H.narrow.trans hx₁.le)
  have hj := sideWide_near_direction s H hp h (near_box hR hw hxz hxy) (H.narrow.trans hy₁.le)
  have he : sideWideDir s ς ζ R ω x - sideWideDir s ς ζ R ω y =
      (sideWideDir s ς ζ R ω x - p) + -(sideWideDir s ς ζ R ω y - p) := by abel
  rw [he]
  refine (euclidNorm3_add_le _ _).trans ?_
  rw [euclidNorm3_neg]
  exact (add_le_add hi hj).trans_eq (by ring)

theorem wide_dir_step_2d (s : Side W τ P ι κ) (H : WideSpinScales L R w ς ζ η kc)
    (K : Cells .d2 L R w) (ω : ReadSpace W τ P ι) {x : Sites .d2 L}
    (hζ : 3 * ζ + 1 / R ≤ w) (hx : x ∈ outerBand R w W) (a : Fin Dim.d2.toNat)
    (hu : w < rescaledDist R W x ∨ w < rescaledDist R W (x + Pi.single a 1))
    (hg : gWeight R (s.nonfull K η ω) x ≠ 0 ∨
      gWeight R (s.nonfull K η ω) (x + Pi.single a 1) ≠ 0) :
    R * vecNorm (sideWideDir s ς ζ R ω x - sideWideDir s ς ζ R ω (x + Pi.single a 1)) ≤
      3 / w ^ 3 := by
  let y := x + Pi.single a 1
  have hr : 0 < R := by linarith [H.hR]
  have ha : torusMaxDist x y ≤ 1 := torusMaxDist_add_single_le_one x a
  have hd : (torusMaxDist x y : ℝ) / R ≤ 1 / R :=
    div_le_div_of_nonneg_right (by exact_mod_cast ha) hr.le
  have hxN : x ∉ s.nonfull K η ω := by
    intro hb
    rcases hg with hxg | hyg
    · exact hxg (gWeight_eq_zero_of_mem hr hb)
    · refine hyg (gWeight_eq_zero_of_near hr hb ?_)
      rw [torusMaxDist_comm']
      exact le_trans (by exact_mod_cast ha) H.hR
  obtain ⟨hxW, hx5⟩ := Finset.mem_filter.mp hx
  obtain ⟨z, _, hxz, hf⟩ := s.full_at hxN (Finset.mem_compl.mp hxW) hx5
  obtain ⟨p, hp₀, hs⟩ := s.full_spin hf
  obtain ⟨h₁, h₂⟩ := abs_le.mp ((abs_rescaledDist_sub_le hr W x y).trans hd)
  change w < rescaledDist R W x ∨ w < rescaledDist R W y at hu
  have ht : 3 * ζ ≤ rescaledDist R W x ∧ 3 * ζ ≤ rescaledDist R W y := by
    rcases hu with h | h <;> constructor <;> linarith
  have hxx : (torusMaxDist x x : ℝ) / R ≤ w / 16 := by
    rw [torusMaxDist_self', Nat.cast_zero, zero_div]; linarith [H.hw]
  have hxy : (torusMaxDist x y : ℝ) / R ≤ w / 16 := by linarith [(div_le_one hr).mpr H.hR, H.hw]
  obtain ⟨hm, hx₀⟩ := sideWide_near_mean s H hp₀ hs (near_box hr (by linarith [H.hw]) hxz hxx) ht.1
  have hy₀ := (sideWide_near_mean s H hp₀ hs (near_box hr (by linarith [H.hw]) hxz hxy) ht.2).2
  let M := sideWideMean s ς ζ R ω
  have hd₀ : euclidNorm3 (scaledGrad a R M x) ≤ (w ^ 3)⁻¹ :=
    (Finset.single_le_sum (f := fun i => euclidNorm3 (scaledGrad i R M x))
      (fun _ _ => euclidNorm3_nonneg _) (Finset.mem_univ a)).trans
      ((le_add_of_nonneg_left (euclidNorm3_nonneg _)).trans hm)
  have hd₁ : R * euclidNorm3 (M y - M x) ≤ (w ^ 3)⁻¹ := by
    rw [← abs_of_pos hr, ← euclidNorm3_smul]; exact hd₀
  change R * euclidNorm3 (sideWideDir s ς ζ R ω x - sideWideDir s ς ζ R ω y) ≤ _
  rw [sideWideDir_normalized s ς ζ R ω hx₀, sideWideDir_normalized s ς ζ R ω hy₀,
    show unitVec3 (M x) - unitVec3 (M y) = -(unitVec3 (M y) - unitVec3 (M x)) by abel,
    euclidNorm3_neg]
  have hv : 0 < euclidNorm3 (M y) := by change 3 / 4 ≤ euclidNorm3 (M y) at hy₀; linarith
  refine le_trans (mul_le_mul_of_nonneg_left
    (euclidNorm3_unitVec3_sub_le hv (show 0 < euclidNorm3 (M x) by dsimp [M]; linarith)) hr.le) ?_
  rw [mul_left_comm, div_eq_mul_one_div (3 : ℝ), one_div]
  exact mul_le_mul ((div_le_iff₀ hv).mpr (by change 3 / 4 ≤ euclidNorm3 (M y) at hy₀; linarith))
    hd₁ (mul_nonneg hr.le (euclidNorm3_nonneg _)) (by norm_num)

theorem wide_weight_step_2d (s : Side W τ P ι κ) (H : WideSpinScales L R w ς ζ η kc)
    (K : Cells .d2 L R w) (ω : ReadSpace W τ P ι) {x : Sites .d2 L}
    (hζ : 3 * ζ + 1 / R ≤ w) (hx : x ∈ outerBand R w W) (a : Fin Dim.d2.toNat) (p : Fin 3 → ℝ) :
    let N := s.nonfull K η ω
    let n := sideWideDir s ς ζ R ω
    let ψ := seaWeightOne R w p W N n
    let y := x + Pi.single a 1
    R * |ψ x - ψ y| ≤ 4 ∧ (Side.regularBond R w N p n x y → R * |ψ x - ψ y| ≤ 4 / w) := by
  intro N n ψ y
  have hr : 0 < R := by linarith [H.hR]
  have hw : 0 < w := by linarith [H.hw]
  have hw₂ : 2 ≤ w := by linarith [H.hw]
  have ha : torusMaxDist x y ≤ 1 := torusMaxDist_add_single_le_one x a
  by_cases h : w < rescaledDist R W x ∨ w < rescaledDist R W y
  swap
  · push Not at h
    dsimp only [ψ]
    rw [seaWeightOne_of_le_w hw p N n h.1, seaWeightOne_of_le_w hw p N n h.2,
      sub_zero, abs_zero, mul_zero]
    exact ⟨by norm_num, fun _ => by positivity⟩
  by_cases hg : gWeight R N x ≠ 0 ∨ gWeight R N y ≠ 0
  swap
  · push Not at hg
    have he (z : Sites .d2 L) (hz : gWeight R N z = 0) :
        ψ z = ramp01 (rescaledDist R W z - 4 * w) := by
      unfold ψ
      rw [seaWeightOne_eq_max hw, hz, mul_zero, zero_mul, max_eq_right (ramp01_mem_Icc _).1]
    constructor
    · rw [he x hg.1, he y hg.2]
      have hb := abs_ramp01_sub_le (rescaledDist R W x - 4 * w) (rescaledDist R W y - 4 * w)
      rw [sub_sub_sub_cancel_right] at hb
      have h₁ := hb.trans (abs_rescaledDist_sub_le hr W x y)
      have h₂ := mul_le_mul_of_nonneg_left h₁ hr.le
      rw [mul_div_cancel₀ _ hr.ne'] at h₂
      exact h₂.trans (le_trans (by exact_mod_cast ha) (by norm_num : (1 : ℝ) ≤ 4))
    · intro hb; exact (zero_ne_one (hg.1.symm.trans hb.1)).elim
  have hs := wide_dir_step_2d s H K ω hζ hx a h hg
  have he : R * w * vecNorm (n x - n y) ≤ 1 / w := by
    rw [mul_comm R, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hs hw.le).trans ?_
    field_simp; linarith [H.hw]
  constructor
  · refine (seaWeightOne_lipschitz_global hr hw₂ p W N n ha).trans ?_
    linarith [(div_le_one hw).mpr (by linarith : 1 ≤ w)]
  · intro hb
    refine (seaWeightOne_lipschitz_good hr hw p W N n ha hb.1 hb.2.1 hb.2.2).trans ?_
    refine (add_le_add le_rfl he).trans ?_
    field_simp; linarith [Real.pi_lt_four]

theorem wide_arc_step_2d (s : Side W τ P ι κ) (H : WideSpinScales L R w ς ζ η kc)
    (K : Cells .d2 L R w) (ω : ReadSpace W τ P ι) {x : Sites .d2 L} {u : Spinor}
    (hu : sq2 u = 1) (hζ : 3 * ζ + 1 / R ≤ w) (hx : x ∈ outerBand R w W) (a : Fin Dim.d2.toNat)
    (hpos : seaWeightOne R w (blochVec u) W (s.nonfull K η ω) (sideWideDir s ς ζ R ω) x ≠ 0 ∨
      seaWeightOne R w (blochVec u) W (s.nonfull K η ω) (sideWideDir s ς ζ R ω) (x + Pi.single a 1) ≠ 0) :
    let t := turnedDirOne R w u W (sideWideDir s ς ζ R ω)
    R * vecNorm (t (x + Pi.single a 1) - t x) ≤ 24 / w := by
  intro t
  let y := x + Pi.single a 1
  have hw : 0 < w := by linarith [H.hw]
  have hr : 0 < R := by linarith [H.hR]
  have ha : torusMaxDist x y ≤ 1 := torusMaxDist_add_single_le_one x a
  have hn := sideWideDir_unit s ς ζ R ω
  by_cases hx₁ : 3 * w ≤ rescaledDist R W x
  · exact step_arc_far H.hR H.hw hu hn hx₁ (by rwa [torusMaxDist_comm'])
  rw [vecNorm_sub_comm]
  by_cases hy₁ : 3 * w ≤ rescaledDist R W y
  · exact step_arc_far H.hR H.hw hu hn hy₁ ha
  have he (z) (hz : rescaledDist R W z < 3 * w)
      (hp : seaWeightOne R w (blochVec u) W (s.nonfull K η ω) (sideWideDir s ς ζ R ω) z ≠ 0) :
      w < rescaledDist R W z ∧ gWeight R (s.nonfull K η ω) z ≠ 0 ∧
      1 / w < vecNorm (sideWideDir s ς ζ R ω z + blochVec u) := by
    have ht := active_near hr hw hp hz
    rw [seaWeightOne, ite_eq_left (by linarith)] at hp
    exact ⟨ht.2.1, right_ne_zero_of_mul (left_ne_zero_of_mul hp), ht.2.2⟩
  rcases hpos with h | h
  · obtain ⟨hu₁, hg, hv⟩ := he x (lt_of_not_ge hx₁) h
    exact step_arc_gap H.hR H.hw hu hn ha W (.inl hv)
      (wide_dir_step_2d s H K ω hζ hx a (.inl hu₁) (.inl hg))
  · obtain ⟨hu₁, hg, hv⟩ := he y (lt_of_not_ge hy₁) h
    exact step_arc_gap H.hR H.hw hu hn ha W (.inr hv)
      (wide_dir_step_2d s H K ω hζ hx a (.inr hu₁) (.inr hg))

theorem wide_bond_cap_2d (s : Side W τ P ι κ) (H : WideSpinScales L R w ς ζ η kc)
    (K : Cells .d2 L R w) (ω : ReadSpace W τ P ι) {x : Sites .d2 L} {u : Spinor}
    (hζ : 3 * ζ + 1 / R ≤ w) (hu : sq2 u = 1) (hx : x ∈ outerBand R w W) (a : Fin Dim.d2.toNat) :
    let N := s.nonfull K η ω
    let n := sideWideDir s ς ζ R ω
    let y := x + Pi.single a 1
    sideBond R w u W N n x y ≤ edgeCap .d2 ∧
      (Side.regularBond R w N (blochVec u) n x y → sideBond R w u W N n x y ≤ edgeCap .d2 / w ^ 2) := by
  intro N n y
  have hw : 0 < w := by linarith [H.hw]
  have hr : 0 < R := by linarith [H.hR]
  have hxy := wide_weight_step_2d s H K ω hζ hx a (blochVec u)
  have hbound (c : ℝ) (hc : R * |seaWeightOne R w (blochVec u) W N n x -
      seaWeightOne R w (blochVec u) W N n y| ≤ c) :
      sideBond R w u W N n x y ≤ c ^ 2 + (192 + seaPartGradConst .d2) / w ^ 2 :=
    edge_bound .d2 _ hr hw (seaWeightOne_mem_Icc ..) (seaWeightOne_mem_Icc ..) hc
      (wide_arc_step_2d s H K ω hu hζ hx a)
  constructor
  · refine (hbound 4 hxy.1).trans ?_
    have he : (192 + seaPartGradConst .d2) / w ^ 2 ≤ 192 + seaPartGradConst .d2 :=
      div_le_self (by linarith [seaPartGradConst_pos .d2]) (one_le_pow₀ (by linarith [H.hw]))
    unfold edgeCap; linarith
  · intro hg
    refine (hbound (4 / w) (hxy.2 hg)).trans_eq ?_
    unfold edgeCap; ring

/-- Uniform upper bound on `boxSpatial` for any active cell (bad, empty, or antipodal) using
`sideWideDir`: `boxSpatial ≤ highPrice .d2 μ * w ^ 2`. -/
theorem wide_box_cap_2d (s : Side W τ P ι κ) (H : WideSpinScales L R w ς ζ η kc)
    (K : Cells .d2 L R w) (ω : ReadSpace W τ P ι) {u : Spinor}
    (hζ : 3 * ζ + 1 / R ≤ w) (hu : sq2 u = 1) {b : ℝ} (hb : 0 ≤ b) (μ : ℝ)
    (F : Finset (Region .d2 L)) (z : Sites .d2 L) :
    boxSpatial K μ b u W (s.nonfull K η ω) F (sideWideDir s ς ζ R ω) z ≤
      highPrice .d2 μ * w ^ 2 := by
  let ψ := seaWeightOne R w (blochVec u) W (s.nonfull K η ω) (sideWideDir s ς ζ R ω)
  let f (a : Fin Dim.d2.toNat) (x : Sites .d2 L) :=
    sideBond R w u W (s.nonfull K η ω) (sideWideDir s ς ζ R ω) x (x + Pi.single a 1)
  let Y := slice W K z
  have hr : 0 < R := by linarith [H.hR]
  have hw : 0 < w := by linarith [H.hw]
  have hvol : vol .d2 R Y ≤ w ^ 2 := by
    refine le_trans (b := vol .d2 R (K.box z)) ?_ ((K.vol_box_le hr z).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _))
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Finset.card_le_card Finset.inter_subset_left)) (by positivity)
  have ha := mul_le_mul_of_nonneg_left (sum_missing_le Y ψ) (Sec1.exchangeDensity_pos .d2).le
  have he := mul_le_mul_of_nonneg_left
    (sum_edges_cap Y f (c := edgeCap .d2) (fun a x hx =>
      (wide_bond_cap_2d s H K ω hζ hu (Finset.mem_inter.mp hx).2 a).1)) (seaCap_nonneg .d2 μ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hvol (highPrice_nonneg .d2 μ))
  unfold boxSpatial highPrice vol
  simp only [Dim.toNat, Nat.cast_ofNat]
  rw [← add_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hj := sub_le_self (exchangeDensity 2 * ∑ x ∈ Y, (1 - (ψ x) ^ 2))
    (mul_nonneg hb (Nat.cast_nonneg (K.box z ∩ freeBand R w W (s.nonfull K η ω) F).card))
  have ha' : exchangeDensity 2 * ∑ x ∈ Y, (1 - (ψ x) ^ 2) ≤ exchangeDensity 2 * (Y.card : ℝ) := ha
  have he' : seaCap .d2 μ * ∑ a : Fin Dim.d2.toNat, ∑ x ∈ Y, f a x ≤
      seaCap .d2 μ * (2 * (Y.card : ℝ) * edgeCap .d2) := by
    simpa [Dim.toNat] using he
  dsimp only [Y, ψ, f] at ha' he' hj ⊢
  exact (add_le_add (hj.trans ha') he').trans_eq (by ring)

end WideSpinBounds

/-! ### Part 4: Measured-amplitude Gram scaling and arbitrary / empty / full cell bounds -/

section WideMeasuredCells

private lemma localize_mul_three {n α : Type*} [Fintype n] [Fintype α]
    (PY PBE M S K : Matrix n n ℂ) (F : Matrix n α ℂ)
    (hcomm : PY * M = M * PY) (hloc : PY * S = PY * K * PBE) :
    PY * (M * (S * F)) = ((PY * M) * K) * (PBE * F) := by
  calc PY * (M * (S * F))
      = (PY * M) * S * F := by simp only [Matrix.mul_assoc]
    _ = M * (PY * S) * F := by rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = (M * PY) * K * (PBE * F) := by rw [hloc]; simp only [Matrix.mul_assoc]
    _ = ((PY * M) * K) * (PBE * F) := by rw [← hcomm]

private lemma localize_mul_four {n α : Type*} [Fintype n] [Fintype α]
    (PY PY1 PBE D M S K : Matrix n n ℂ) (F : Matrix n α ℂ)
    (hD : PY * D = PY * D * PY1) (hcomm1 : PY1 * M = M * PY1)
    (hloc1 : PY1 * S = PY1 * K * PBE) :
    PY * (D * (M * (S * F))) = (PY * D * M * K) * (PBE * F) := by
  calc PY * (D * (M * (S * F)))
      = (PY * D) * (M * (S * F)) := (Matrix.mul_assoc _ _ _).symm
    _ = ((PY * D) * PY1) * (M * (S * F)) := by congr 1
    _ = (PY * D) * (PY1 * (M * (S * F))) := Matrix.mul_assoc _ _ _
    _ = (PY * D) * ((PY1 * M) * K * (PBE * F)) := by
        rw [localize_mul_three PY1 PBE M S K F hcomm1 hloc1]
    _ = ((PY * D * PY1) * M * K) * (PBE * F) := by simp only [Matrix.mul_assoc]
    _ = (PY * D * M * K) * (PBE * F) := by rw [← hD]

private lemma block_mixed_eq {n α : Type*} [Fintype n] [Fintype α]
    (PY PBE A B : Matrix n n ℂ) (F G₁ G₂ : Matrix n α ℂ)
    (hPY : PYᴴ = PY) (hPBE : PBEᴴ = PBE)
    (h1 : PY * G₁ = A * (PBE * F)) (h2 : PY * G₂ = B * (PBE * F)) :
    PY * (G₁ * G₂ᴴ) * PY = A * (PBE * (F * Fᴴ) * PBE) * Bᴴ := by
  have lhs_eq : PY * (G₁ * G₂ᴴ) * PY = (PY * G₁) * (PY * G₂)ᴴ := by
    rw [Matrix.conjTranspose_mul, hPY]; simp only [Matrix.mul_assoc]
  rw [lhs_eq, h1, h2, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPBE]
  simp only [Matrix.mul_assoc]

private lemma block_ref_eq {n : Type*} [Fintype n]
    (PY C₁ C₂ K Γ₀ : Matrix n n ℂ) (hPY : PYᴴ = PY) :
    PY * ((C₁ * K) * Γ₀ * (C₂ * K)ᴴ) * PY =
      (PY * C₁ * K) * Γ₀ * (PY * C₂ * K)ᴴ := by
  simp only [Matrix.conjTranspose_mul, hPY, Matrix.mul_assoc]

private lemma block_ref_mul_eq {n : Type*} [Fintype n]
    (PY P K D Γ₀ : Matrix n n ℂ) (hPY : PYᴴ = PY) :
    PY * (D * ((P * K) * Γ₀ * (P * K)ᴴ) * Dᴴ) * PY =
      (PY * D * P * K) * Γ₀ * (PY * D * P * K)ᴴ := by
  simp only [Matrix.conjTranspose_mul, hPY, Matrix.mul_assoc]

open GluePrice

variable {R w ς ζ η τ : ℝ} {kc : ℕ} {W : Region .d2 L}
    {P : Finset (Region .d2 L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Conjugated wide-window texture matrix field `M_ω(x) = textureMatrix ϑ (wideBloch (blochVec (s.χ ω)))`. -/
def sideWideMatrixField (s : Side W τ P ι κ) (ς ζ R : ℝ) (ω : ReadSpace W τ P ι)
    (x : Sites .d2 L) : Matrix (Fin 2) (Fin 2) ℂ :=
  textureMatrix textureCutoff
    (wideBloch Wᶜ (wideRadius2D ς ζ R W) (fun z => blochVec (s.χ ω z)) x)

private lemma spinReflect_wideBloch (E : Region .d2 L) (b' : Sites .d2 L → ℝ)
    (n : Sites .d2 L → Fin 3 → ℝ) (x : Sites .d2 L) :
    wideBloch E b' (fun z => spinReflect (n z)) x = spinReflect (wideBloch E b' n x) := by
  funext i
  by_cases hi : i = 1
  · subst hi; simp [wideBloch, spinReflect, Finset.sum_neg_distrib]
  · simp [wideBloch, spinReflect, hi]

omit [Fintype ι] [DecidableEq ι] in
lemma sideWideMatrixField_eq (s : Side W τ P ι κ) (ς ζ R : ℝ) (ω : ReadSpace W τ P ι)
    (x : Sites .d2 L) :
    sideWideMatrixField s ς ζ R ω x =
      textureMat textureCutoff
        (wideBlochDir Wᶜ (wideRadius2D ς ζ R W) (labelSpinor Wᶜ s.cell ω.2) x) := by
  have h1 : (fun z => blochVec (s.χ ω z)) =
      fun z => spinReflect (blochVec (labelSpinor Wᶜ s.cell ω.2 z)) :=
    funext fun z => blochVec_star (labelSpinor Wᶜ s.cell ω.2 z)
  have h2 : (wideBlochDir Wᶜ (wideRadius2D ς ζ R W) (labelSpinor Wᶜ s.cell ω.2) x).ofLp =
      wideBloch Wᶜ (wideRadius2D ς ζ R W) (fun z => blochVec (labelSpinor Wᶜ s.cell ω.2 z)) x := by
    funext i; simp [wideBlochDir, wideBloch, blochDir_apply]
  unfold sideWideMatrixField
  rw [h1, spinReflect_wideBloch, ← h2]
  exact textureMatrix_eq_conjugate (textureCutoff_eq_zero (by norm_num)) _

def sideWideFiltered (s : Side W τ P ι κ) (ς ζ R : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) :=
  smoothedFactor .d2 ς kc Wᶜ (sideWideMatrixField s ς ζ R ω) (s.raw ω)

def sideWideNormalized (s : Side W τ P ι κ) (ς ζ R : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) :=
  smoothedFactor .d2 ς kc Wᶜ (sideWideMatrixField s ς ζ R ω) (s.pair ω).F

lemma sideWideFiltered_column (s : Side W τ P ι κ) (ς ζ R : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι)
    (φ : Sites .d2 L → ℝ) (x : Sites .d2 L) (i : Fin 2) (t : Side.Column W κ) :
    (scalarSiteDiag .d2 L φ * sideWideFiltered s ς ζ R kc ω) (x, i) t =
      wideWeightedG Wᶜ ς kc (wideRadius2D ς ζ R W) (labelSpinor Wᶜ s.cell ω.2)
        φ (s.f ω t.2.1 t.1) t.2.2 x i := by
  rw [scalarSiteDiag, Matrix.diagonal_mul, sideWideFiltered]
  have he := congrFun (smoothedFactor_spinor_eq ς kc Wᶜ (sideWideMatrixField s ς ζ R ω) (s.raw ω) x t) i
  change smoothedFactor .d2 ς kc Wᶜ (sideWideMatrixField s ς ζ R ω) (s.raw ω) (x, i) t = _ at he
  rw [he, sideWideMatrixField_eq, whitneyS_eq_sum_kernel]
  simp [wideWeightedG, directionG, matActSpinor, avgOp, Matrix.mulVec, dotProduct,
    embedConjSpinor, embedSpinor, Side.raw, Side.χ, Finset.sum_apply, Complex.real_smul, mul_add]

lemma sideWideFiltered_gram (s : Side W τ P ι κ) (ς ζ R : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) :
    let G := sideWideFiltered s ς ζ R kc ω
    let F := sideWideNormalized s ς ζ R kc ω
    G * Gᴴ = (s.mass ω : ℂ) • (F * Fᴴ) :=
  weighted_gram_left (weighted_gram_left (s.raw_gram ω) (whitneyMatrix .d2 L ς kc Wᶜ))
    (spinBlockDiag .d2 L (sideWideMatrixField s ς ζ R ω))

theorem sideWideMeasuredMass_eq (s : Side W τ P ι κ) (ς ζ R : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι)
    (Y : Region .d2 L) (φ : Sites .d2 L → ℝ) :
    sideWideMeasuredMass s ς ζ R kc ω Y φ =
      s.mass ω * smoothedMass .d2 Y (scalarSiteDiag .d2 L φ * sideWideNormalized s ς ζ R kc ω) := by
  have hscale : smoothedMass .d2 Y (scalarSiteDiag .d2 L φ * sideWideFiltered s ς ζ R kc ω) =
      s.mass ω * smoothedMass .d2 Y (scalarSiteDiag .d2 L φ * sideWideNormalized s ς ζ R kc ω) := by
    rw [smoothedMass_modulated_eq, smoothedMass_modulated_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sideWideFiltered_gram, Matrix.smul_apply, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← hscale, sideWideMeasuredMass, smoothedMass]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))]
  simp only [Fintype.sum_prod_type, sideWideFiltered_column, sq2]

theorem sideWideMeasuredGrad_eq (s : Side W τ P ι κ) (ς ζ R : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι)
    (Y : Region .d2 L) (φ : Sites .d2 L → ℝ) (hR : 0 ≤ R) :
    sideWideMeasuredGrad s ς ζ R kc ω Y φ =
      s.mass ω * smoothedGradEnergy .d2 R Y (scalarSiteDiag .d2 L φ * sideWideNormalized s ς ζ R kc ω) := by
  have hscale : smoothedGradEnergy .d2 R Y (scalarSiteDiag .d2 L φ * sideWideFiltered s ς ζ R kc ω) =
      s.mass ω * smoothedGradEnergy .d2 R Y (scalarSiteDiag .d2 L φ * sideWideNormalized s ς ζ R kc ω) := by
    rw [smoothedGradEnergy_modulated_eq hR, smoothedGradEnergy_modulated_eq hR]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun i _ => ?_
    rw [weighted_gram_left (sideWideFiltered_gram s ς ζ R kc ω), Matrix.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← hscale, sideWideMeasuredGrad, smoothedGradEnergy]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_)
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))]
  simp only [Fintype.sum_prod_type, sideWideFiltered_column, wideExteriorPair, sq2, Pi.sub_apply]

/-- `(w, ς, c₀)`-only constant for the wide-window modulated arbitrary-cell simple bound (`|μ| ≤ 26`). -/
def wideSmoothCellConst (w ς c₀ : ℝ) : ℝ :=
  let cK := 128 / (ς * (c₀ / w))
  4 * (21 * cK) ^ 2 + 16 + 26

lemma wideSmoothCellConst_pos {w ς c₀ : ℝ} : 0 < wideSmoothCellConst w ς c₀ := by
  unfold wideSmoothCellConst; positivity

/-- **Wide-window arbitrary-cell measured price bound (`wide_arbitrary_measured_price_2d`)**:
exact wide-window analogue of `Side.arbitrary_measured_price`. -/
theorem wide_arbitrary_measured_price_2d (s : Side W τ P ι κ)
    {c₀ μ : ℝ} (hw : 2 ≤ w) (hς : 0 < ς) (hς1 : ς ≤ 1)
    (hc : 0 < c₀) (hc' : c₀ ≤ 1 / 100)
    (hR : 2 / (c₀ / w) ≤ R) (hr4 : 4 ≤ ς * (c₀ / w) * R)
    (hL_r : ς * (c₀ / w) * R ≤ (L : ℝ))
    (hϱ : (Nat.ceil ((R / (c₀ / w)) ^ ((1 : ℝ) / 2)) : ℝ) ≤ ς * (c₀ / w) * R)
    (hμ : |μ| ≤ 26) (hd : 2 ^ kc ∣ L)
    (hl : ς * (c₀ / w) * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ))
    (hu : ((2 ^ kc : ℕ) : ℝ) ≤ ς * (c₀ / w) * R)
    (K : Cells .d2 L R w) (ω : ReadSpace W τ P ι) (z : Sites .d2 L) {Y : Region .d2 L}
    (hY : Y ⊆ K.box z ∩ away .d2 (4 * (c₀ / w) * R) (Wᶜ)ᶜ) (η : ℝ) :
    sideWideMeasuredPrice s ς (c₀ / w) R μ kc ω Y (s.retention K η ω) ≤
      s.mass ω * (wideSmoothCellConst w ς c₀ * (s.pair ω).localTrace (K.large z ∩ Wᶜ)) := by
  let ζ := c₀ / w
  have hw0 : 0 < w := by linarith
  have hζ0 : 0 < ζ := div_pos hc hw0
  have hζ_le : ζ ≤ 1 / 200 := by dsimp [ζ]; rw [div_le_iff₀ hw0]; linarith
  have hR0 : 0 < R := lt_of_lt_of_le (div_pos two_pos hζ0) hR
  have hζR2 : 2 ≤ ζ * R := by
    have := (div_le_iff₀ hζ0).mp hR; linarith
  have hac_R : ((2 ^ kc : ℕ) : ℝ) + 1 ≤ R := by
    have h1 : ς * ζ ≤ 1 / 200 := by nlinarith only [hς, hς1, hζ0, hζ_le]
    nlinarith only [hu, h1, hR0, hζR2, hζ_le]
  have hY_B : Y ⊆ away .d2 (R + 1) (K.large z)ᶜ := by
    refine (hY.trans Finset.inter_subset_left).trans ((K.box_subset_away_large_compl z).trans ?_)
    exact away_mono_dist (by nlinarith only [hw, hR0, hζR2, hζ_le]) _
  have hY_E : Y ⊆ away .d2 (3 * ζ * R + 1) W := by
    have h1 := (hY.trans Finset.inter_subset_right)
    rw [compl_compl] at h1
    exact h1.trans (away_mono_dist (by linarith) W)
  let Ppair := s.pair ω
  let n := fun y => blochVec (Ppair.χ y)
  let M := sideWideMatrixField s ς ζ R ω
  let G := sideWideNormalized s ς ζ R kc ω
  let cK : ℝ := 128 / (ς * ζ)
  have hcK_nn : 0 ≤ cK := by dsimp [cK]; positivity
  -- Mass bound via `arbitrary_cell_mass_le`:
  have hmass : smoothedMass .d2 Y G ≤ Ppair.localTrace (K.large z ∩ Wᶜ) := by
    rw [← trace_re_pair_block Ppair (K.large z ∩ Wᶜ)]
    exact arbitrary_cell_mass_le hd (hY_B.trans (away_mono_dist (by linarith) _))
      (fun x _ ψ => textureMatrix_contracts textureCutoff_mem_Icc
        (fun _ h0 => textureCutoff_eq_zero h0) _ ψ) Ppair.F
  -- Gradient bound via `wideConvKernel_grad_l1_le`:
  have hgrad : smoothedGradEnergy .d2 R Y G ≤
      2 * (21 * cK) ^ 2 * Ppair.localTrace (K.large z ∩ Wᶜ) := by
    rw [← trace_re_pair_block Ppair (K.large z ∩ Wᶜ)]
    have hn_unit : ∀ y : Sites .d2 L, euclidNorm3 (n y) ≤ 1 := fun y => by
      change vecNorm (blochVec (Ppair.χ y)) ≤ 1
      rw [← Real.sqrt_one]; apply Real.sqrt_le_sqrt
      unfold vecNormSq
      have hu : sq2 (Ppair.χ y) = 1 := Ppair.unit y
      rw [blochVec_norm_sq, hu, one_pow]
    have hgradN_le : ∀ a : Fin Dim.d2.toNat, ∀ x ∈ Y,
        euclidNorm3 (scaledGrad a R (wideBloch Wᶜ (wideRadius2D ς ζ R W) n) x) ≤ cK := by
      intro a x hx
      let x' := x + Pi.single a 1
      have hxW2 : x ∈ away .d2 (2 * ζ * R) W := away_mono_dist (by linarith) W (hY_E hx)
      have hx'W2 : x' ∈ away .d2 (2 * ζ * R) W :=
        away_mono_dist (by linarith) W (step_mem_away_of_away (hY_E hx) a)
      let Kw := wideConvKernel (L := L) (ς * ζ * R)
      let ΔK (y : Sites .d2 L) : ℝ := R * (Kw (x' - y) - Kw (x - y))
      have hvec : scaledGrad a R (wideBloch Wᶜ (wideRadius2D ς ζ R W) n) x =
          ∑ y : Sites .d2 L, fun j => ΔK y * n y j := by
        funext j
        unfold scaledGrad
        change R * (wideBloch Wᶜ (wideRadius2D ς ζ R W) n x' j -
          wideBloch Wᶜ (wideRadius2D ς ζ R W) n x j) = _
        rw [wideBloch_eq_conv_of_away hς hς1 hζ0 hR0 hr4 hL_r hϱ s.nonempty hx'W2 n j,
          wideBloch_eq_conv_of_away hς hς1 hζ0 hR0 hr4 hL_r hϱ s.nonempty hxW2 n j,
          ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun y _ => by dsimp only [ΔK]; ring
      have hnorm_sum : ∀ S : Finset (Sites .d2 L),
          euclidNorm3 (∑ y ∈ S, fun j => ΔK y * n y j) ≤
            ∑ y ∈ S, |ΔK y| * euclidNorm3 (n y) := fun S => by
        classical
        refine Finset.induction_on S (by simp [euclidNorm3_zero]) fun y S hyS ih => ?_
        rw [Finset.sum_insert hyS, Finset.sum_insert hyS, ← euclidNorm3_smul]
        exact (euclidNorm3_add_le _ _).trans (add_le_add le_rfl ih)
      rw [hvec]
      calc euclidNorm3 (∑ y : Sites .d2 L, fun j => ΔK y * n y j)
          ≤ ∑ y : Sites .d2 L, |ΔK y| * euclidNorm3 (n y) := hnorm_sum Finset.univ
        _ ≤ ∑ y : Sites .d2 L, |ΔK y| * 1 :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hn_unit y) (abs_nonneg _)
        _ = R * ∑ u : Sites .d2 L, |Kw (u + Pi.single a 1) - Kw u| := by
            simp only [mul_one, ΔK, abs_mul, abs_of_pos hR0, ← Finset.mul_sum]
            congr 1
            refine Finset.sum_bij (fun (y : Sites .d2 L) _ => x - y)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => sub_right_injective h)
              (fun u _ => ⟨x - u, Finset.mem_univ _, sub_sub_self x u⟩) fun y _ => ?_
            have hsh : x' - y = x - y + Pi.single a 1 := by dsimp only [x']; abel
            rw [hsh]
        _ ≤ R * (128 / (ς * ζ * R)) :=
            mul_le_mul_of_nonneg_left (wideConvKernel_grad_l1_le hr4 hL_r a) hR0.le
        _ = cK := by dsimp only [cK]; field_simp [hR0.ne', hς.ne', hζ0.ne']
    -- Per-axis `OpBound` identical to `arbitrary_cell_grad_le`:
    have hratio_cK : (2 : ℝ) ^ Dim.d2.toNat * R / ((2 ^ kc : ℕ) : ℝ) ≤ cK := by
      dsimp only [cK, Dim.toNat]
      have hac_pos : (0 : ℝ) < ((2 ^ kc : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ hac_pos (mul_pos hς hζ0)]
      nlinarith only [hl, hR0, hς, hζ0]
    let Y₁ : Region .d2 L := away .d2 R (K.large z)ᶜ ∩ away .d2 (3 * ζ * R) W
    have hYY₁ : ∀ a : Fin Dim.d2.toNat, ∀ x ∈ Y, x ∈ Y₁ ∧ x + Pi.single a 1 ∈ Y₁ := by
      intro a x hx
      refine ⟨Finset.mem_inter.mpr ⟨away_mono_dist (by linarith) _ (hY_B hx),
          away_mono_dist (by linarith) W (hY_E hx)⟩,
        Finset.mem_inter.mpr ⟨by simpa using step_mem_away_of_away (hY_B hx) a,
          by simpa using step_mem_away_of_away (hY_E hx) a⟩⟩
    have haxis : ∀ a : Fin Dim.d2.toNat,
        R ^ 2 * ∑ x ∈ Y, ∑ s_i : Fin 2, ∑ k : Orb .d2 L,
            ‖G (x + Pi.single a 1, s_i) k - G (x, s_i) k‖ ^ 2 ≤
          (21 * cK) ^ 2 * (Pair.block (d := .d2) (K.large z ∩ Wᶜ) (Ppair.F * Ppair.Fᴴ)).trace.re := by
      intro a
      let PY := regionProj .d2 L Y
      let PY₁ := regionProj .d2 L Y₁
      let PBE := regionProj .d2 L (K.large z ∩ Wᶜ)
      let Da := scaledDiffMat .d2 L a R
      let M_op := spinBlockDiag .d2 L M
      let M1_op := spinBlockDiag .d2 L (fun x => M (x + Pi.single a 1))
      let ΔM_op := spinBlockDiag .d2 L (fun x => (R : ℂ) • (M (x + Pi.single a 1) - M x))
      let S_op := whitneyMatrix .d2 L ς kc Wᶜ
      let K_op := torusConvMatrix .d2 L (whitneyConvKernel .d2 L kc)
      let ΔK_op := torusConvMatrix .d2 L (fun u =>
        R * (whitneyConvKernel .d2 L kc (u + Pi.single a 1) - whitneyConvKernel .d2 L kc u))
      have hY₁E2 : Y₁ ⊆ away .d2 (2 * ζ * R) (Wᶜ)ᶜ := by
        rw [compl_compl]; exact Finset.inter_subset_right.trans (away_mono_dist (by linarith) W)
      have hPY_DaG : PY * (Da * G) = (PY * Da * M_op * K_op) * (PBE * Ppair.F) :=
        localize_mul_four PY PY₁ PBE Da M_op S_op K_op Ppair.F
          (regionProj_mul_scaledDiffMat_loc a R (hYY₁ a))
          (regionProj_comm_spinBlockDiag Y₁ M)
          (regionProj_mul_whitneyMatrix_eq_conv_loc hς hς1 hd hu (by linarith)
            Finset.inter_subset_left hY₁E2)
      have hA_exp : PY * Da * M_op * K_op =
          (PY * ΔM_op) * K_op + (PY * M1_op) * ΔK_op := by
        calc PY * Da * M_op * K_op = PY * (Da * M_op) * K_op := by simp only [Matrix.mul_assoc]
          _ = PY * (ΔM_op + M1_op * Da) * K_op := by rw [scaledDiffMat_mul_spinBlockDiag a R M]
          _ = (PY * ΔM_op) * K_op + (PY * M1_op) * (Da * K_op) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = (PY * ΔM_op) * K_op + (PY * M1_op) * ΔK_op := by
              rw [scaledDiffMat_mul_torusConvMatrix a R _]
      have hOp_ΔM : OpBound (PY * ΔM_op) (20 * cK) := by
        refine opBound_regionProj_mul_spinBlockDiag Y _ (by positivity) fun x hx ψ => ?_
        rw [Matrix.smul_mulVec, sq2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hlip := sq2_textureMatrix_sub_mulVec_le (Lϑ := 16) (by norm_num)
          textureCutoff_mem_Icc (fun _ h0 => textureCutoff_eq_zero h0) abs_textureCutoff_sub_le
          (wideBloch Wᶜ (wideRadius2D ς ζ R W) n (x + Pi.single a 1))
          (wideBloch Wᶜ (wideRadius2D ς ζ R W) n x) ψ
        have hR_eq : R ^ 2 * (((16 + 4) * euclidNorm3
            (wideBloch Wᶜ (wideRadius2D ς ζ R W) n (x + Pi.single a 1) -
              wideBloch Wᶜ (wideRadius2D ς ζ R W) n x)) ^ 2 * sq2 ψ) =
            (20 * euclidNorm3 (scaledGrad a R (wideBloch Wᶜ (wideRadius2D ς ζ R W) n) x)) ^ 2 * sq2 ψ := by
          have hsm := euclidNorm3_smul R
            (wideBloch Wᶜ (wideRadius2D ς ζ R W) n (x + Pi.single a 1) -
              wideBloch Wᶜ (wideRadius2D ς ζ R W) n x)
          change _ = (20 * euclidNorm3 (fun j => R * (wideBloch Wᶜ (wideRadius2D ς ζ R W) n
            (x + Pi.single a 1) - wideBloch Wᶜ (wideRadius2D ς ζ R W) n x) j)) ^ 2 * sq2 ψ
          rw [hsm, mul_pow, mul_pow, mul_pow, sq_abs]; ring
        calc R ^ 2 * sq2 ((M (x + Pi.single a 1) - M x) *ᵥ ψ)
            ≤ (20 * euclidNorm3 (scaledGrad a R (wideBloch Wᶜ (wideRadius2D ς ζ R W) n) x)) ^ 2 * sq2 ψ := by
              rw [← hR_eq]; exact mul_le_mul_of_nonneg_left hlip (sq_nonneg R)
          _ ≤ (20 * cK) ^ 2 * sq2 ψ := mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (mul_nonneg (by norm_num) (euclidNorm3_nonneg _))
                (mul_le_mul_of_nonneg_left (hgradN_le a x hx) (by norm_num)) 2)
              (HubbardTexture.sq2_nonneg ψ)
      have hOp_M1 : OpBound (PY * M1_op) 1 :=
        opBound_regionProj_mul_spinBlockDiag Y _ zero_le_one fun x _ ψ => by
          rw [one_pow, one_mul]
          exact textureMatrix_contracts textureCutoff_mem_Icc
            (fun _ h0 => textureCutoff_eq_zero h0) _ ψ
      have hOp_A : OpBound (PY * Da * M_op * K_op) (21 * cK) := by
        rw [hA_exp]
        have h1 : OpBound ((PY * ΔM_op) * K_op) (20 * cK) := by
          simpa using hOp_ΔM.mul (opBound_whitneyConvMatrix kc)
        have h2 : OpBound ((PY * M1_op) * ΔK_op) cK := by
          simpa using hOp_M1.mul ((opBound_whitneyConvGradMatrix hd hR0.le a).mono hratio_cK)
        exact (h1.add h2).mono (by linarith)
      have hbd : ∑ x ∈ Y, ∑ s_i : Fin 2, ∑ k : Orb .d2 L, ‖(Da * G) (x, s_i) k‖ ^ 2 ≤
          (21 * cK) ^ 2 * (Pair.block (d := .d2) (K.large z ∩ Wᶜ) (Ppair.F * Ppair.Fᴴ)).trace.re := by
        have hcol : ∀ k : Orb .d2 L,
            ∑ i : Orb .d2 L, ‖(PY * (Da * G)) i k‖ ^ 2 ≤
              (21 * cK) ^ 2 * ∑ i : Orb .d2 L, ‖(PBE * Ppair.F) i k‖ ^ 2 := fun k => by
          have hlhs : ∀ i : Orb .d2 L, (PY * (Da * G)) i k =
              ((PY * Da * M_op * K_op) *ᵥ (fun j => (PBE * Ppair.F) j k)) i := fun i => by
            rw [hPY_DaG]; rfl
          simp_rw [hlhs]; exact hOp_A.2 _
        have hlhs_eq : (∑ k : Orb .d2 L, ∑ i : Orb .d2 L, ‖(PY * (Da * G)) i k‖ ^ 2) =
            ∑ x ∈ Y, ∑ s_i : Fin 2, ∑ k : Orb .d2 L, ‖(Da * G) (x, s_i) k‖ ^ 2 := by
          rw [Finset.sum_comm, Fintype.sum_prod_type]
          have h1 : ∀ x : Sites .d2 L,
              (∑ s_i : Fin 2, ∑ k : Orb .d2 L, ‖(PY * (Da * G)) (x, s_i) k‖ ^ 2) =
                if x ∈ Y then ∑ s_i : Fin 2, ∑ k : Orb .d2 L, ‖(Da * G) (x, s_i) k‖ ^ 2 else 0 := fun x => by
            by_cases hx : x ∈ Y <;> simp [PY, regionProj, Matrix.diagonal_mul, hx]
          simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
        have hrhs_eq : (∑ k : Orb .d2 L, ∑ i : Orb .d2 L, ‖(PBE * Ppair.F) i k‖ ^ 2) =
            (Pair.block (d := .d2) (K.large z ∩ Wᶜ) (Ppair.F * Ppair.Fᴴ)).trace.re := by
          rw [Finset.sum_comm, Matrix.trace, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [PBE, regionProj, Matrix.diagonal_mul]
          by_cases hi : i.1 ∈ K.large z ∩ Wᶜ
          · simp only [Pair.block, Matrix.of_apply, hi, and_self, ↓reduceIte, one_mul,
              Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_comm (Ppair.F i k), RCLike.star_def, Complex.conj_mul',
              ← Complex.ofReal_pow, Complex.ofReal_re]
          · simp only [Pair.block, Matrix.of_apply, hi, and_self, ↓reduceIte, zero_mul, norm_zero,
              ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
              Matrix.diag_apply, Complex.zero_re]
        rw [← hlhs_eq, ← hrhs_eq, Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ => hcol k
      have hlhs : R ^ 2 * (∑ x ∈ Y, ∑ s_i : Fin 2, ∑ k : Orb .d2 L,
            ‖G (x + Pi.single a 1, s_i) k - G (x, s_i) k‖ ^ 2) =
          ∑ x ∈ Y, ∑ s_i : Fin 2, ∑ k : Orb .d2 L, ‖(Da * G) (x, s_i) k‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s_i _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [scaledDiffMat_mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le, mul_pow]
      rwa [← hlhs] at hbd
    unfold smoothedGradEnergy
    rw [Finset.mul_sum]
    calc ∑ a : Fin Dim.d2.toNat, R ^ 2 * ∑ x ∈ Y, ∑ s_i : Fin 2, ∑ k : Orb .d2 L,
            ‖G (x + Pi.single a 1, s_i) k - G (x, s_i) k‖ ^ 2
        ≤ ∑ _a : Fin Dim.d2.toNat,
            (21 * cK) ^ 2 * (Pair.block (d := .d2) (K.large z ∩ Wᶜ) (Ppair.F * Ppair.Fᴴ)).trace.re :=
          Finset.sum_le_sum fun a _ => haxis a
      _ = 2 * (21 * cK) ^ 2 *
            (Pair.block (d := .d2) (K.large z ∩ Wᶜ) (Ppair.F * Ppair.Fᴴ)).trace.re := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; simp [Dim.toNat]; ring
  -- Modulated energy bound (identical to `arbitrary_texture_price`):
  let φ := s.retention K η ω
  have hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1 := keepWeight_mem_Icc R w W _
  have hφ_lip : ∀ a : Fin Dim.d2.toNat, ∀ x ∈ Y, R * |φ (x + Pi.single a 1) - φ x| ≤ 2 :=
    fun a x _ => by rw [abs_sub_comm]; exact keepWeight_lipschitz_global hR0 hw W _ (torusMaxDist_add_single_le_one x a)
  have hmod_grad : smoothedGradEnergy .d2 R Y (scalarSiteDiag .d2 L φ * G) ≤
      2 * smoothedGradEnergy .d2 R Y G + 16 * smoothedMass .d2 Y G := by
    have hpt : ∀ (a : Fin Dim.d2.toNat), ∀ x ∈ Y, ∀ (s_i : Fin 2) (k : Orb .d2 L),
        R ^ 2 * ‖(scalarSiteDiag .d2 L φ * G) (x + Pi.single a 1, s_i) k -
            (scalarSiteDiag .d2 L φ * G) (x, s_i) k‖ ^ 2 ≤
          2 * (R ^ 2 * ‖G (x + Pi.single a 1, s_i) k - G (x, s_i) k‖ ^ 2) +
            8 * ‖G (x, s_i) k‖ ^ 2 := by
      intro a x hx s_i k
      let y := x + Pi.single a 1
      simp only [scalarSiteDiag, Matrix.diagonal_mul]
      have hsplit : (φ y : ℂ) * G (y, s_i) k - (φ x : ℂ) * G (x, s_i) k =
          (φ y : ℂ) * (G (y, s_i) k - G (x, s_i) k) + ((φ y - φ x : ℝ) : ℂ) * G (x, s_i) k := by
        push_cast; ring
      rw [hsplit]
      have htri : ‖(φ y : ℂ) * (G (y, s_i) k - G (x, s_i) k) + ((φ y - φ x : ℝ) : ℂ) * G (x, s_i) k‖ ^ 2 ≤
          2 * ‖(φ y : ℂ) * (G (y, s_i) k - G (x, s_i) k)‖ ^ 2 +
            2 * ‖((φ y - φ x : ℝ) : ℂ) * G (x, s_i) k‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_add_le ((φ y : ℂ) * (G (y, s_i) k - G (x, s_i) k))
            (((φ y - φ x : ℝ) : ℂ) * G (x, s_i) k)) 2
        nlinarith only [h1, sq_nonneg (‖(φ y : ℂ) * (G (y, s_i) k - G (x, s_i) k)‖ -
          ‖((φ y - φ x : ℝ) : ℂ) * G (x, s_i) k‖)]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow] at htri
      have hφy1 : |φ y| ^ 2 ≤ 1 := by rw [sq_abs]; have hy := hφ y; nlinarith only [hy.1, hy.2]
      have hlip2 : (R * |φ y - φ x|) ^ 2 ≤ 4 := by
        have hl := hφ_lip a x hx; nlinarith only [hl, mul_nonneg hR0.le (abs_nonneg (φ y - φ x))]
      calc R ^ 2 * ‖(φ y : ℂ) * (G (y, s_i) k - G (x, s_i) k) + ((φ y - φ x : ℝ) : ℂ) * G (x, s_i) k‖ ^ 2
          ≤ R ^ 2 * (2 * (|φ y| ^ 2 * ‖G (y, s_i) k - G (x, s_i) k‖ ^ 2) +
              2 * (|φ y - φ x| ^ 2 * ‖G (x, s_i) k‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left htri (sq_nonneg R)
        _ = 2 * |φ y| ^ 2 * (R ^ 2 * ‖G (y, s_i) k - G (x, s_i) k‖ ^ 2) +
              2 * (R * |φ y - φ x|) ^ 2 * ‖G (x, s_i) k‖ ^ 2 := by ring
        _ ≤ 2 * 1 * (R ^ 2 * ‖G (y, s_i) k - G (x, s_i) k‖ ^ 2) +
              2 * 4 * ‖G (x, s_i) k‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφy1 zero_le_two) (by positivity))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlip2 zero_le_two) (sq_nonneg _))
        _ = 2 * (R ^ 2 * ‖G (y, s_i) k - G (x, s_i) k‖ ^ 2) + 8 * ‖G (x, s_i) k‖ ^ 2 := by ring
    unfold smoothedGradEnergy smoothedMass
    rw [Finset.mul_sum]
    calc ∑ a : Fin Dim.d2.toNat, R ^ 2 * ∑ x ∈ Y, ∑ s_i : Fin 2, ∑ k : Orb .d2 L,
            ‖(scalarSiteDiag .d2 L φ * G) (x + Pi.single a 1, s_i) k -
              (scalarSiteDiag .d2 L φ * G) (x, s_i) k‖ ^ 2
        = ∑ a : Fin Dim.d2.toNat, ∑ x ∈ Y, ∑ s_i : Fin 2, ∑ k : Orb .d2 L,
            R ^ 2 * ‖(scalarSiteDiag .d2 L φ * G) (x + Pi.single a 1, s_i) k -
              (scalarSiteDiag .d2 L φ * G) (x, s_i) k‖ ^ 2 :=
          Finset.sum_congr rfl fun a _ => by simp_rw [Finset.mul_sum]
      _ ≤ ∑ a : Fin Dim.d2.toNat, ∑ x ∈ Y, ∑ s_i : Fin 2, ∑ k : Orb .d2 L,
            (2 * (R ^ 2 * ‖G (x + Pi.single a 1, s_i) k - G (x, s_i) k‖ ^ 2) + 8 * ‖G (x, s_i) k‖ ^ 2) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x hx =>
            Finset.sum_le_sum fun s_i _ => Finset.sum_le_sum fun k _ => hpt a x hx s_i k
      _ = 2 * (R ^ 2 * ∑ a : Fin Dim.d2.toNat, ∑ x ∈ Y, ∑ s_i : Fin 2, ∑ k : Orb .d2 L,
            ‖G (x + Pi.single a 1, s_i) k - G (x, s_i) k‖ ^ 2) +
          16 * ∑ x ∈ Y, ∑ s_i : Fin 2, ∑ k : Orb .d2 L, ‖G (x, s_i) k‖ ^ 2 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp only [Dim.toNat]; norm_num; ring
  have hmod_mass : -μ * smoothedMass .d2 Y (scalarSiteDiag .d2 L φ * G) ≤ 26 * smoothedMass .d2 Y G := by
    have hle : smoothedMass .d2 Y (scalarSiteDiag .d2 L φ * G) ≤ smoothedMass .d2 Y G := by
      unfold smoothedMass
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun s_i _ => Finset.sum_le_sum fun k _ => ?_
      simp only [scalarSiteDiag, Matrix.diagonal_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
      have hx := hφ x
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [hx.1, hx.2])
    have hnn : 0 ≤ smoothedMass .d2 Y (scalarSiteDiag .d2 L φ * G) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact (mul_le_mul_of_nonneg_right (neg_le_abs μ) hnn).trans
      ((mul_le_mul_of_nonneg_left hle (abs_nonneg μ)).trans
        (mul_le_mul_of_nonneg_right hμ (Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  unfold sideWideMeasuredPrice
  rw [sideWideMeasuredGrad_eq s ς ζ R kc ω Y φ hR0.le,
    sideWideMeasuredMass_eq s ς ζ R kc ω Y φ, mul_left_comm μ, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (nsqSide_nonneg _)
  unfold wideSmoothCellConst
  dsimp only [ζ, cK] at hgrad hmass hmod_grad hmod_mass ⊢
  linarith

theorem wide_empty_measured_price_2d (s : Side W τ P ι κ)
    {c₀ μ η : ℝ} (hw : 2 ≤ w) (hς : 0 < ς) (hς1 : ς ≤ 1)
    (hc : 0 < c₀) (hc' : c₀ ≤ 1 / 100)
    (hR : 2 / (c₀ / w) ≤ R) (hr4 : 4 ≤ ς * (c₀ / w) * R)
    (hL_r : ς * (c₀ / w) * R ≤ (L : ℝ))
    (hϱ : (Nat.ceil ((R / (c₀ / w)) ^ ((1 : ℝ) / 2)) : ℝ) ≤ ς * (c₀ / w) * R)
    (hμ : |μ| ≤ 26) (hd : 2 ^ kc ∣ L)
    (hl : ς * (c₀ / w) * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ))
    (hu : ((2 ^ kc : ℕ) : ℝ) ≤ ς * (c₀ / w) * R)
    (K : Cells .d2 L R w) (ω : ReadSpace W τ P ι) (z : Sites .d2 L) {Y : Region .d2 L}
    (hY : Y ⊆ K.box z ∩ away .d2 (4 * (c₀ / w) * R) (Wᶜ)ᶜ)
    (hE : (s.pair ω).eEmpty η Wᶜ (K.large z))
    (hη : wideSmoothCellConst w ς c₀ * η ≤ 1) :
    sideWideMeasuredPrice s ς (c₀ / w) R μ kc ω Y (s.retention K η ω) ≤ s.mass ω := by
  refine (wide_arbitrary_measured_price_2d s hw hς hς1 hc hc' hR hr4 hL_r hϱ hμ hd hl hu K ω z hY η).trans ?_
  exact mul_le_of_le_one_right (nsqSide_nonneg _)
    ((mul_le_mul_of_nonneg_left hE wideSmoothCellConst_pos.le).trans hη)

set_option maxHeartbeats 1200000 in
/-- **Wide-window full-cell measured price bound (`wide_full_measured_price_2d`)**:
exact 2D wide-window analogue of `JointFullEnergy.full_measured_price .d2`, proving
`sideWideMeasuredPrice s ς ζ R μ kc ω Y φ ≤ s.mass ω * (targetBulkEnergy .d2 R φ Y + 1)`. -/
theorem wide_full_measured_price_2d {w ς c₀ : ℝ}
    (hw : 2 ≤ w) (hς : 0 < ς) (hs : ς ≤ 1) (hc : 0 < c₀) (hc' : c₀ ≤ 1 / 100) :
    let ζ := c₀ / w
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 1 ≤ R₀ ∧
      ∀ {L : ℕ} [NeZero L] {R η μ : ℝ},
      R₀ ≤ R → 80 * w * R ≤ (L : ℝ) → η ≤ η₀ → |μ - kappaConst .d2| ≤ δ →
      ∀ {kc : ℕ}, 2 ^ kc ∣ L →
      ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ) → ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R →
      ∀ {W : Region .d2 L} {P : Finset (Region .d2 L)} {τ : ℝ} {ι κ : Type}
        [Fintype ι] [DecidableEq ι] [Fintype κ] (s : Side W τ P ι κ)
        (K : Cells .d2 L R w) (ω : ReadSpace W τ P ι) (z : Sites .d2 L),
      (s.pair ω).eFull R η Wᶜ (K.large z) →
      ∀ Y : Region .d2 L, Y ⊆ K.box z ∩ away .d2 (4 * ζ * R) (Wᶜ)ᶜ →
      let φ := s.retention K η ω
      sideWideMeasuredPrice s ς ζ R μ kc ω Y φ ≤
        s.mass ω * (targetBulkEnergy .d2 R φ Y + 1) := by
  intro ζ
  have hw0 : 0 < w := by linarith
  have hζ0 : 0 < ζ := div_pos hc hw0
  have hζ_le : ζ ≤ 1 / 200 := by dsimp [ζ]; rw [div_le_iff₀ hw0]; linarith
  let cK : ℝ := 8 / (ς * ζ)
  let S : ℝ := wideSpinOscFactor ς ζ + 1
  have hS0 : 0 < S := add_pos_of_nonneg_of_pos (wideSpinOscFactor_nonneg hς.le hζ0.le) zero_lt_one
  let M₁ : ℝ := 2 * (3 + cK) ^ 2 + 27
  have hM₁0 : 0 < M₁ := by dsimp [M₁]; positivity
  let M₂ : ℝ := (8 / 3 : ℝ) * (40 * w + 3) ^ 2 + 1
  have hM₂0 : 0 < M₂ := by dsimp [M₂]; positivity
  let η₀ : ℝ :=
    min (((1 / 4 : ℝ) / S) ^ 2)
      (min ((1 / 8 : ℝ) / M₁) (((1 / 8 : ℝ) / (M₁ * M₂ * S)) ^ 2))
  let δ : ℝ := min 1 ((1 / 4 : ℝ) / ((w / 4) ^ 2 + 1))
  let R₀ : ℝ := max (max (4 / (ς * ζ)) (2 / ζ))
    (max (4 / (ς ^ 2 * ζ ^ 3) + 2) (300 * (w / 4) ^ 2 + 2))
  have hη₀ : 0 < η₀ := by dsimp [η₀]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hR₀2 : (2 : ℝ) ≤ R₀ :=
    (le_add_of_nonneg_left (by positivity)).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨η₀, δ, R₀, hη₀, hδ, by linarith, ?_⟩
  intro L _ R η μ hR hL_large hη hμ kc hL_dvd hac_lo hac_hi W P τ ι κ _ _ _ s K ω z hf Y hY φ
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hR2 : 2 ≤ R := hR₀2.trans hR
  have hr4 : 4 ≤ ς * ζ * R := by
    have h1 : 4 / (ς * ζ) ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
    have h2 := (div_le_iff₀ (mul_pos hς hζ0)).mp h1
    linarith
  have hζR : 2 ≤ ζ * R := by
    have h1 : 2 / ζ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
    have h2 := (div_le_iff₀ hζ0).mp h1
    linarith
  have hςζ_le : ς * ζ ≤ 1 / 200 := by nlinarith only [hς, hs, hζ0, hζ_le]
  have hrR : ς * ζ * R + 1 ≤ R := by nlinarith only [hςζ_le, hR2]
  have hac_R : ((2 ^ kc : ℕ) : ℝ) + 1 ≤ R := by nlinarith only [hac_hi, hrR]
  have hL_r : ς * ζ * R ≤ (L : ℝ) := by nlinarith only [hL_large, hw, hR0, hςζ_le]
  have hϱ : (Nat.ceil ((R / ζ) ^ ((1 : ℝ) / 2)) : ℝ) ≤ ς * ζ * R := by
    have hR_big : 4 / (ς ^ 2 * ζ ^ 3) ≤ R :=
      ((le_add_of_nonneg_right (by norm_num)).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hR
    have hsq_ge : R / ζ ≤ (ς * ζ * R / 2) ^ 2 := by
      have h1 : 4 ≤ (ς ^ 2 * ζ ^ 3) * R := by
        have := (div_le_iff₀ (show 0 < ς ^ 2 * ζ ^ 3 by positivity)).mp hR_big
        linarith only [this]
      rw [div_le_iff₀ hζ0]
      have : (ς * ζ * R / 2) ^ 2 * ζ = ((ς ^ 2 * ζ ^ 3) * R) * (R / 4) := by ring
      rw [this]
      nlinarith only [h1, hR0]
    have hrt : (R / ζ) ^ ((1 : ℝ) / 2) ≤ ς * ζ * R / 2 := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt hsq_ge).trans_eq (Real.sqrt_sq (by positivity))
    have hcl : (Nat.ceil ((R / ζ) ^ ((1 : ℝ) / 2)) : ℝ) < (R / ζ) ^ ((1 : ℝ) / 2) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith only [hrt, hcl, hr4]
  have hL4 : 4 * (2 ^ kc) ≤ L := by
    have hreal : ((4 * (2 ^ kc) : ℕ) : ℝ) ≤ (L : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      nlinarith only [hac_hi, hςζ_le, hw, hR0, hL_large]
    exact_mod_cast hreal
  have hlift : CommonLift (K.large z ∩ Wᶜ) :=
    (K.large_commonLift hL_large z).mono Finset.inter_subset_left
  obtain ⟨χ₀, hefull⟩ := hf
  have hsqrt_le : Real.sqrt (max 0 η) ≤ Real.sqrt η₀ :=
    Real.sqrt_le_sqrt (max_le hη₀.le hη)
  let δN : ℝ := wideSpinOscFactor ς ζ * Real.sqrt (max 0 η)
  have hδN_nn : 0 ≤ δN := mul_nonneg (wideSpinOscFactor_nonneg hς.le hζ0.le) (Real.sqrt_nonneg _)
  have hδN_le : δN ≤ 1 / 4 := by
    have h1 : Real.sqrt η₀ ≤ (1 / 4 : ℝ) / S :=
      (Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq (Real.sqrt_sq (by positivity))
    calc δN ≤ S * ((1 / 4 : ℝ) / S) :=
          mul_le_mul (by dsimp [S]; linarith) (hsqrt_le.trans h1) (Real.sqrt_nonneg _) hS0.le
      _ = 1 / 4 := mul_div_cancel₀ _ hS0.ne'
  have hYB : Y ⊆ away .d2 (R + 1) (K.large z)ᶜ :=
    (hY.trans Finset.inter_subset_left).trans
      ((K.box_subset_away_large_compl z).trans (away_mono_dist (by nlinarith only [hw, hR2]) _))
  have hYE : Y ⊆ away .d2 (3 * ζ * R + 1) (Wᶜ)ᶜ :=
    (hY.trans Finset.inter_subset_right).trans (away_mono_dist (by linarith) _)
  have hYB0 : Y ⊆ away .d2 R (K.large z)ᶜ := hYB.trans (away_mono_dist (by linarith) _)
  have hYE0 : Y ⊆ away .d2 (3 * ζ * R) (Wᶜ)ᶜ := hYE.trans (away_mono_dist (by linarith) _)
  let Ppair := s.pair ω
  let n := fun y => blochVec (Ppair.χ y)
  let N := wideBloch Wᶜ (wideRadius2D ς ζ R W) n
  let M := sideWideMatrixField s ς ζ R ω
  let G := sideWideNormalized s ς ζ R kc ω
  let Γref := refSmoothedMatrix .d2 L R kc (K.large z) Wᶜ χ₀
  let trErr : ℝ := η + ((8 / 3 : ℝ) * δN) * (rhoStarConst .d2 * vol .d2 R (K.large z ∩ Wᶜ))
  let Y₁ : Region .d2 L := away .d2 R (K.large z)ᶜ ∩ away .d2 (3 * ζ * R) (Wᶜ)ᶜ
  have hN_on_Y₁ : ∀ x ∈ Y₁,
      euclidNorm3 (N x - blochVec χ₀) ≤ δN ∧
        (∀ a : Fin Dim.d2.toNat, euclidNorm3 (scaledGrad a R N x) ≤ δN) ∧
        (3 / 4 : ℝ) ≤ euclidNorm3 (N x) ∧
        M x = blochProj (unitVec3 (N x)) := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxB, hxE⟩
    have hxW : x ∈ away .d2 (3 * ζ * R) W := by rwa [compl_compl] at hxE
    have hbd := wideBloch_mean_and_grad_le_uniform hς hs hζ0 hR0 hr4 hrR (by linarith)
      hL_r hϱ s.nonempty hefull.2.1 hxB hxW
    have hsum_nn : 0 ≤ ∑ a : Fin Dim.d2.toNat, euclidNorm3 (scaledGrad a R N x) :=
      Finset.sum_nonneg fun _ _ => euclidNorm3_nonneg _
    have hdiff : euclidNorm3 (N x - blochVec χ₀) ≤ δN := by linarith
    have hge : 3 / 4 ≤ euclidNorm3 (N x) :=
      euclidNorm3_ge_three_quarters_of_sub_le (euclidNorm3_blochVec_unit hefull.1) (hdiff.trans hδN_le)
    refine ⟨hdiff, fun a => ?_, hge, textureMatrix_eq_blochProj_of_ge (fun _ h => textureCutoff_eq_one h) hge⟩
    exact (Finset.single_le_sum (f := fun i => euclidNorm3 (scaledGrad i R N x))
      (fun _ _ => euclidNorm3_nonneg _) (Finset.mem_univ a)).trans
      ((le_add_of_nonneg_left (euclidNorm3_nonneg _)).trans hbd)
  -- Trace-norm density comparison on `Y`:
  have htr_dens : Holes.matTraceNorm (Pair.block (d := .d2) Y (G * Gᴴ - Γref)) ≤ trErr := by
    let PY := regionProj .d2 L Y
    let PBE := regionProj .d2 L (K.large z ∩ Wᶜ)
    let M_op := spinBlockDiag .d2 L M
    let P_op := spinBlockDiag .d2 L (fun _ => rankOneProj χ₀)
    let S_op := whitneyMatrix .d2 L ς kc Wᶜ
    let K_op := torusConvMatrix .d2 L (whitneyConvKernel .d2 L kc)
    let Γ' := Pair.block (d := .d2) (K.large z ∩ Wᶜ) (Ppair.F * Ppair.Fᴴ)
    let Γ₀ := Pair.block (d := .d2) (K.large z ∩ Wᶜ) (Pair.ballKernel .d2 L R χ₀)
    have hlocS : PY * S_op = PY * K_op * PBE :=
      regionProj_mul_whitneyMatrix_eq_conv_loc hς hs hL_dvd hac_hi (by linarith) hYB0
        (hYE0.trans (away_mono_dist (by linarith) _))
    have hPYG : PY * G = ((PY * M_op) * K_op) * (PBE * Ppair.F) :=
      localize_mul_three PY PBE M_op S_op K_op Ppair.F (regionProj_comm_spinBlockDiag Y M) hlocS
    have hGG : Pair.block (d := .d2) Y (G * Gᴴ) = ((PY * M_op) * K_op) * Γ' * ((PY * M_op) * K_op)ᴴ := by
      dsimp only [Γ']
      rw [← regionProj_mul_mul_eq_block, ← regionProj_mul_mul_eq_block (K.large z ∩ Wᶜ)]
      exact block_mixed_eq PY PBE _ _ Ppair.F G G (regionProj_conjTranspose Y)
        (regionProj_conjTranspose _) hPYG hPYG
    have href : Pair.block (d := .d2) Y Γref = ((PY * P_op) * K_op) * Γ₀ * ((PY * P_op) * K_op)ᴴ := by
      rw [← regionProj_mul_mul_eq_block]
      exact block_ref_eq PY P_op P_op K_op Γ₀ (regionProj_conjTranspose Y)
    have hOpK : OpBound K_op 1 := opBound_whitneyConvMatrix kc
    have hOpM : OpBound (PY * M_op) 1 :=
      opBound_regionProj_mul_spinBlockDiag Y M zero_le_one fun x hx ψ => by
        obtain ⟨_, _, hge, hMx⟩ := hN_on_Y₁ x (Finset.mem_inter.mpr ⟨hYB0 hx, hYE0 hx⟩)
        rw [one_pow, one_mul, hMx]; exact blochProj_contracts_unit (unitVec3_norm_sq (by linarith)) ψ
    have hOpP : OpBound (PY * P_op) 1 :=
      opBound_regionProj_mul_spinBlockDiag Y _ zero_le_one fun _ _ ψ => by
        rw [one_pow, one_mul, rankOneProj_eq_blochProj hefull.1]
        exact blochProj_contracts_unit (by rw [← euclidNorm3_sq, euclidNorm3_blochVec_unit hefull.1, one_pow]) ψ
    have hOpΔM : OpBound (PY * M_op - PY * P_op) ((4 / 3 : ℝ) * δN) := by
      rw [← Matrix.mul_sub, spinBlockDiag_sub]
      refine opBound_regionProj_mul_spinBlockDiag Y _ (by positivity) fun x hx ψ => ?_
      obtain ⟨hd_le, _, hge, hMx⟩ := hN_on_Y₁ x (Finset.mem_inter.mpr ⟨hYB0 hx, hYE0 hx⟩)
      rw [hMx]
      refine (sq2_blochProj_unitVec3_sub_rankOneProj_le hefull.1 hge ψ).trans ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (by norm_num) (euclidNorm3_nonneg _))
          (mul_le_mul_of_nonneg_left hd_le (by norm_num)) 2)
        (HubbardTexture.sq2_nonneg ψ)
    rw [block_sub Y, hGG, href]
    have hmaster := matTraceNorm_sandwich_sub_le (by simpa using hOpM.mul hOpK)
      (by simpa using hOpM.mul hOpK) (by simpa using hOpP.mul hOpK)
      (by rw [← Matrix.sub_mul]; simpa using hOpΔM.mul hOpK)
      (by rw [← Matrix.sub_mul]; simpa using hOpΔM.mul hOpK) Γ' Γ₀
    rw [← block_sub (K.large z ∩ Wᶜ), ballKernel_block_matTraceNorm hR0 hefull.1 hlift] at hmaster
    have hρ_nn : 0 ≤ rhoStarConst .d2 * vol .d2 R (K.large z ∩ Wᶜ) :=
      mul_nonneg (Sec1.rhoStarConst_pos .d2).le (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hR0.le _))
    have htr_le : Holes.matTraceNorm (Pair.block (d := .d2) (K.large z ∩ Wᶜ)
        (Ppair.F * Ppair.Fᴴ - Pair.ballKernel .d2 L R χ₀)) ≤ η := hefull.2.2
    dsimp only [trErr]
    nlinarith only [hmaster, htr_le, hρ_nn, hδN_nn]
  -- Modulated gradient trace-norm comparison per axis:
  have hφ_mem : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := keepWeight_mem_Icc R w W _
  have hφ_abs : ∀ x, |φ x| ≤ 1 := fun x => abs_le.mpr ⟨by linarith [(hφ_mem x).1], (hφ_mem x).2⟩
  have hφ_lip : ∀ a : Fin Dim.d2.toNat, ∀ x ∈ Y, |R * (φ (x + Pi.single a 1) - φ x)| ≤ 2 :=
    fun a x _ => by
      rw [abs_mul, abs_of_pos hR0, abs_sub_comm]
      exact keepWeight_lipschitz_global hR0 hw W _ (torusMaxDist_add_single_le_one x a)
  have hratio_cK : (2 : ℝ) ^ Dim.d2.toNat * R / ((2 ^ kc : ℕ) : ℝ) ≤ cK := by
    dsimp only [cK, Dim.toNat]
    have hac_pos : (0 : ℝ) < ((2 ^ kc : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hac_pos (mul_pos hς hζ0)]
    nlinarith only [hac_lo, hR0, hς, hζ0]
  have htr_grad : ∀ a : Fin Dim.d2.toNat,
      let Dφ := scaledDiffMat .d2 L a R * scalarSiteDiag .d2 L φ
      Holes.matTraceNorm (Pair.block (d := .d2) Y ((Dφ * G) * (Dφ * G)ᴴ - Dφ * Γref * Dφᴴ)) ≤
        (3 + cK) ^ 2 * trErr := by
    intro a Dφ
    let PY := regionProj .d2 L Y
    let PY₁ := regionProj .d2 L Y₁
    let PBE := regionProj .d2 L (K.large z ∩ Wᶜ)
    let Da := scaledDiffMat .d2 L a R
    let Φ_op := scalarSiteDiag .d2 L φ
    let Φ1_op := scalarSiteDiag .d2 L (fun x => φ (x + Pi.single a 1))
    let ΔΦ_op := scalarSiteDiag .d2 L (fun x => R * (φ (x + Pi.single a 1) - φ x))
    let M_op := spinBlockDiag .d2 L M
    let M1_op := spinBlockDiag .d2 L (fun x => M (x + Pi.single a 1))
    let ΔM_op := spinBlockDiag .d2 L (fun x => (R : ℂ) • (M (x + Pi.single a 1) - M x))
    let P_op := spinBlockDiag .d2 L (fun _ => rankOneProj χ₀)
    let S_op := whitneyMatrix .d2 L ς kc Wᶜ
    let K_op := torusConvMatrix .d2 L (whitneyConvKernel .d2 L kc)
    let ΔK_op := torusConvMatrix .d2 L (fun u =>
      R * (whitneyConvKernel .d2 L kc (u + Pi.single a 1) - whitneyConvKernel .d2 L kc u))
    let Γ' := Pair.block (d := .d2) (K.large z ∩ Wᶜ) (Ppair.F * Ppair.Fᴴ)
    let Γ₀ := Pair.block (d := .d2) (K.large z ∩ Wᶜ) (Pair.ballKernel .d2 L R χ₀)
    have hYY₁ : ∀ x ∈ Y, x ∈ Y₁ ∧ x + Pi.single a 1 ∈ Y₁ := fun x hx =>
      ⟨Finset.mem_inter.mpr ⟨hYB0 hx, hYE0 hx⟩,
       Finset.mem_inter.mpr ⟨by simpa using step_mem_away_of_away (hYB hx) a,
         by simpa using step_mem_away_of_away (hYE hx) a⟩⟩
    have hlocDφ : PY * Dφ = PY * Dφ * PY₁ := by
      have hcomm : PY₁ * Φ_op = Φ_op * PY₁ := regionProj_comm_scalarSiteDiag Y₁ φ
      have hDloc : PY * Da = PY * Da * PY₁ := regionProj_mul_scaledDiffMat_loc a R hYY₁
      calc PY * (Da * Φ_op) = (PY * Da) * Φ_op := by simp only [Matrix.mul_assoc]
        _ = (PY * Da * PY₁) * Φ_op := by rw [← hDloc]
        _ = PY * Da * (PY₁ * Φ_op) := by simp only [Matrix.mul_assoc]
        _ = PY * Da * (Φ_op * PY₁) := by rw [hcomm]
        _ = PY * (Da * Φ_op) * PY₁ := by simp only [Matrix.mul_assoc]
    have hlocS : PY₁ * S_op = PY₁ * K_op * PBE :=
      regionProj_mul_whitneyMatrix_eq_conv_loc hς hs hL_dvd hac_hi (by linarith)
        Finset.inter_subset_left (Finset.inter_subset_right.trans (away_mono_dist (by linarith) _))
    have hPY_DφG : PY * (Dφ * G) = (PY * Dφ * M_op * K_op) * (PBE * Ppair.F) :=
      localize_mul_four PY PY₁ PBE Dφ M_op S_op K_op Ppair.F hlocDφ
        (regionProj_comm_spinBlockDiag Y₁ M) hlocS
    have hGG : Pair.block (d := .d2) Y ((Dφ * G) * (Dφ * G)ᴴ) =
        (PY * Dφ * M_op * K_op) * Γ' * (PY * Dφ * M_op * K_op)ᴴ := by
      dsimp only [Γ']
      rw [← regionProj_mul_mul_eq_block, ← regionProj_mul_mul_eq_block (K.large z ∩ Wᶜ)]
      exact block_mixed_eq PY PBE _ _ Ppair.F (Dφ * G) (Dφ * G) (regionProj_conjTranspose Y)
        (regionProj_conjTranspose _) hPY_DφG hPY_DφG
    have href : Pair.block (d := .d2) Y (Dφ * Γref * Dφᴴ) =
        (PY * Dφ * P_op * K_op) * Γ₀ * (PY * Dφ * P_op * K_op)ᴴ := by
      rw [← regionProj_mul_mul_eq_block]
      exact block_ref_mul_eq PY P_op K_op Dφ Γ₀ (regionProj_conjTranspose Y)
    have hA₁_exp : PY * Dφ * M_op * K_op =
        (PY * ΔΦ_op) * M_op * K_op + (PY * Φ1_op) * (ΔM_op * K_op) +
          (PY * Φ1_op) * (M1_op * ΔK_op) := by
      have h1 : Da * Φ_op = ΔΦ_op + Φ1_op * Da := scaledDiffMat_mul_scalarSiteDiag a R φ
      have h2 : Da * M_op = ΔM_op + M1_op * Da := scaledDiffMat_mul_spinBlockDiag a R M
      have h3 : Da * K_op = ΔK_op := scaledDiffMat_mul_torusConvMatrix a R _
      calc PY * (Da * Φ_op) * M_op * K_op
          = PY * ((ΔΦ_op + Φ1_op * Da) * M_op) * K_op := by rw [h1]; simp only [Matrix.mul_assoc]
        _ = (PY * ΔΦ_op) * M_op * K_op + (PY * Φ1_op) * (Da * M_op) * K_op := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        _ = (PY * ΔΦ_op) * M_op * K_op + (PY * Φ1_op) * (ΔM_op + M1_op * Da) * K_op := by rw [h2]
        _ = (PY * ΔΦ_op) * M_op * K_op + (PY * Φ1_op) * (ΔM_op * K_op) +
              (PY * Φ1_op) * (M1_op * (Da * K_op)) := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, add_assoc]
        _ = _ := by rw [h3]
    have hA₀_exp : PY * Dφ * P_op * K_op =
        (PY * ΔΦ_op) * P_op * K_op + (PY * Φ1_op) * (P_op * ΔK_op) := by
      have h1 : Da * Φ_op = ΔΦ_op + Φ1_op * Da := scaledDiffMat_mul_scalarSiteDiag a R φ
      have h3 : Da * K_op = ΔK_op := scaledDiffMat_mul_torusConvMatrix a R _
      have hDaP : Da * P_op = P_op * Da := by
        have h : Da * P_op = spinBlockDiag .d2 L (fun _ : Sites .d2 L =>
            (R : ℂ) • (rankOneProj χ₀ - rankOneProj χ₀)) + P_op * Da :=
          scaledDiffMat_mul_spinBlockDiag a R (fun _ : Sites .d2 L => rankOneProj χ₀)
        have h0 : spinBlockDiag .d2 L (fun _ : Sites .d2 L =>
            (R : ℂ) • (rankOneProj χ₀ - rankOneProj χ₀)) = 0 := by
          ext i j; simp [spinBlockDiag]
        rw [h0, zero_add] at h; exact h
      calc PY * (Da * Φ_op) * P_op * K_op
          = PY * ((ΔΦ_op + Φ1_op * Da) * P_op) * K_op := by rw [h1]; simp only [Matrix.mul_assoc]
        _ = (PY * ΔΦ_op) * P_op * K_op + (PY * Φ1_op) * (Da * P_op) * K_op := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        _ = (PY * ΔΦ_op) * P_op * K_op + (PY * Φ1_op) * (P_op * (Da * K_op)) := by
            rw [hDaP]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [h3]
    have hOpK : OpBound K_op 1 := opBound_whitneyConvMatrix kc
    have hOpΔK : OpBound ΔK_op cK := (opBound_whitneyConvGradMatrix hL_dvd hR0.le a).mono hratio_cK
    have hOpΔΦ : OpBound (PY * ΔΦ_op) 2 :=
      opBound_regionProj_mul_scalarSiteDiag Y _ zero_le_two (hφ_lip a)
    have hOpΦ1 : OpBound (PY * Φ1_op) 1 :=
      opBound_regionProj_mul_scalarSiteDiag Y _ zero_le_one fun x _ => hφ_abs _
    have hOpM : OpBound (PY * M_op) 1 :=
      opBound_regionProj_mul_spinBlockDiag Y M zero_le_one fun x hx ψ => by
        obtain ⟨_, _, hge, hMx⟩ := hN_on_Y₁ x (hYY₁ x hx).1
        rw [one_pow, one_mul, hMx]; exact blochProj_contracts_unit (unitVec3_norm_sq (by linarith)) ψ
    have hOpM1 : OpBound (PY * M1_op) 1 :=
      opBound_regionProj_mul_spinBlockDiag Y _ zero_le_one fun x hx ψ => by
        obtain ⟨_, _, hge, hMx⟩ := hN_on_Y₁ (x + Pi.single a 1) (hYY₁ x hx).2
        rw [one_pow, one_mul, hMx]; exact blochProj_contracts_unit (unitVec3_norm_sq (by linarith)) ψ
    have hOpP : OpBound (PY * P_op) 1 :=
      opBound_regionProj_mul_spinBlockDiag Y _ zero_le_one fun _ _ ψ => by
        rw [one_pow, one_mul, rankOneProj_eq_blochProj hefull.1]
        exact blochProj_contracts_unit (by rw [← euclidNorm3_sq, euclidNorm3_blochVec_unit hefull.1, one_pow]) ψ
    have hOpΔM : OpBound (PY * ΔM_op) ((4 / 3 : ℝ) * δN) :=
      opBound_regionProj_mul_spinBlockDiag Y _ (by positivity) fun x hx ψ => by
        obtain ⟨_, hgr, hge0, hMx0⟩ := hN_on_Y₁ x (hYY₁ x hx).1
        obtain ⟨_, _, hge1, hMx1⟩ := hN_on_Y₁ (x + Pi.single a 1) (hYY₁ x hx).2
        rw [hMx0, hMx1]
        refine (sq2_blochProj_unitVec3_grad_le R hge0 hge1 ψ).trans ?_
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg (by norm_num) (euclidNorm3_nonneg _))
            (mul_le_mul_of_nonneg_left (hgr a) (by norm_num)) 2)
          (HubbardTexture.sq2_nonneg ψ)
    have hOpMP : OpBound (PY * M_op - PY * P_op) ((4 / 3 : ℝ) * δN) := by
      rw [← Matrix.mul_sub, spinBlockDiag_sub]
      refine opBound_regionProj_mul_spinBlockDiag Y _ (by positivity) fun x hx ψ => ?_
      obtain ⟨hd_le, _, hge, hMx⟩ := hN_on_Y₁ x (hYY₁ x hx).1
      rw [hMx]
      refine (sq2_blochProj_unitVec3_sub_rankOneProj_le hefull.1 hge ψ).trans ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (by norm_num) (euclidNorm3_nonneg _))
          (mul_le_mul_of_nonneg_left hd_le (by norm_num)) 2)
        (HubbardTexture.sq2_nonneg ψ)
    have hOpM1P : OpBound (PY * M1_op - PY * P_op) ((4 / 3 : ℝ) * δN) := by
      rw [← Matrix.mul_sub, spinBlockDiag_sub]
      refine opBound_regionProj_mul_spinBlockDiag Y _ (by positivity) fun x hx ψ => ?_
      obtain ⟨hd_le, _, hge, hMx⟩ := hN_on_Y₁ (x + Pi.single a 1) (hYY₁ x hx).2
      rw [hMx]
      refine (sq2_blochProj_unitVec3_sub_rankOneProj_le hefull.1 hge ψ).trans ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (by norm_num) (euclidNorm3_nonneg _))
          (mul_le_mul_of_nonneg_left hd_le (by norm_num)) 2)
        (HubbardTexture.sq2_nonneg ψ)
    have hPY_idem : PY * PY = PY := by
      ext i j
      by_cases h : i = j
      · subst h; simp [PY, regionProj]
      · simp [PY, regionProj, h]
    have hcomm_ΔΦ : PY * ΔΦ_op = ΔΦ_op * PY := regionProj_comm_scalarSiteDiag Y _
    have hcomm_Φ1 : PY * Φ1_op = Φ1_op * PY := regionProj_comm_scalarSiteDiag Y _
    have hdup_ΔΦ : ∀ X : Kernel .d2 L, (PY * ΔΦ_op) * X = (PY * ΔΦ_op) * (PY * X) := fun X => by
      calc (PY * ΔΦ_op) * X = ((PY * PY) * ΔΦ_op) * X := by rw [hPY_idem]
        _ = (PY * (PY * ΔΦ_op)) * X := by simp only [Matrix.mul_assoc]
        _ = (PY * (ΔΦ_op * PY)) * X := by rw [hcomm_ΔΦ]
        _ = (PY * ΔΦ_op) * (PY * X) := by simp only [Matrix.mul_assoc]
    have hdup_Φ1 : ∀ X : Kernel .d2 L, (PY * Φ1_op) * X = (PY * Φ1_op) * (PY * X) := fun X => by
      calc (PY * Φ1_op) * X = ((PY * PY) * Φ1_op) * X := by rw [hPY_idem]
        _ = (PY * (PY * Φ1_op)) * X := by simp only [Matrix.mul_assoc]
        _ = (PY * (Φ1_op * PY)) * X := by rw [hcomm_Φ1]
        _ = (PY * Φ1_op) * (PY * X) := by simp only [Matrix.mul_assoc]
    have hA₁_op : OpBound (PY * Dφ * M_op * K_op) (3 + cK) := by
      rw [hA₁_exp]
      have ht1 : (PY * ΔΦ_op) * M_op * K_op = (PY * ΔΦ_op) * ((PY * M_op) * K_op) := by
        rw [hdup_ΔΦ M_op]; simp only [Matrix.mul_assoc]
      have ht2 : (PY * Φ1_op) * (ΔM_op * K_op) = (PY * Φ1_op) * ((PY * ΔM_op) * K_op) := by
        rw [hdup_Φ1 (ΔM_op * K_op)]; simp only [Matrix.mul_assoc]
      have ht3 : (PY * Φ1_op) * (M1_op * ΔK_op) = (PY * Φ1_op) * ((PY * M1_op) * ΔK_op) := by
        rw [hdup_Φ1 (M1_op * ΔK_op)]; simp only [Matrix.mul_assoc]
      rw [ht1, ht2, ht3]
      have h1 : OpBound ((PY * ΔΦ_op) * ((PY * M_op) * K_op)) 2 := by
        simpa using hOpΔΦ.mul (hOpM.mul hOpK)
      have h2 : OpBound ((PY * Φ1_op) * ((PY * ΔM_op) * K_op)) 1 :=
        (hOpΦ1.mul (hOpΔM.mul hOpK)).mono (by nlinarith only [hδN_le])
      have h3 : OpBound ((PY * Φ1_op) * ((PY * M1_op) * ΔK_op)) cK := by
        simpa using hOpΦ1.mul (hOpM1.mul hOpΔK)
      exact ((h1.add h2).add h3).mono (by linarith)
    have hA₀_op : OpBound (PY * Dφ * P_op * K_op) (3 + cK) := by
      rw [hA₀_exp]
      have ht1 : (PY * ΔΦ_op) * P_op * K_op = (PY * ΔΦ_op) * ((PY * P_op) * K_op) := by
        rw [hdup_ΔΦ P_op]; simp only [Matrix.mul_assoc]
      have ht2 : (PY * Φ1_op) * (P_op * ΔK_op) = (PY * Φ1_op) * ((PY * P_op) * ΔK_op) := by
        rw [hdup_Φ1 (P_op * ΔK_op)]; simp only [Matrix.mul_assoc]
      rw [ht1, ht2]
      exact ((by simpa using hOpΔΦ.mul (hOpP.mul hOpK) : OpBound _ 2).add
        (by simpa using hOpΦ1.mul (hOpP.mul hOpΔK) : OpBound _ cK)).mono (by linarith)
    have hΔA_op : OpBound (PY * Dφ * M_op * K_op - PY * Dφ * P_op * K_op)
        ((4 / 3 : ℝ) * (3 + cK) * δN) := by
      have hsub : PY * Dφ * M_op * K_op - PY * Dφ * P_op * K_op =
          (PY * ΔΦ_op) * ((PY * M_op - PY * P_op) * K_op) +
          (PY * Φ1_op) * ((PY * ΔM_op) * K_op) +
          (PY * Φ1_op) * ((PY * M1_op - PY * P_op) * ΔK_op) := by
        rw [hA₁_exp, hA₀_exp]
        have ht1 : (PY * ΔΦ_op) * M_op * K_op - (PY * ΔΦ_op) * P_op * K_op =
            (PY * ΔΦ_op) * ((PY * M_op - PY * P_op) * K_op) := by
          rw [hdup_ΔΦ M_op, hdup_ΔΦ P_op]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        have ht2 : (PY * Φ1_op) * (ΔM_op * K_op) = (PY * Φ1_op) * ((PY * ΔM_op) * K_op) := by
          rw [hdup_Φ1 (ΔM_op * K_op)]; simp only [Matrix.mul_assoc]
        have ht3 : (PY * Φ1_op) * (M1_op * ΔK_op) - (PY * Φ1_op) * (P_op * ΔK_op) =
            (PY * Φ1_op) * ((PY * M1_op - PY * P_op) * ΔK_op) := by
          rw [hdup_Φ1 (M1_op * ΔK_op), hdup_Φ1 (P_op * ΔK_op)]
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        rw [← ht1, ← ht2, ← ht3]; abel
      rw [hsub]
      have h1 := hOpΔΦ.mul (hOpMP.mul hOpK)
      have h2 := hOpΦ1.mul (hOpΔM.mul hOpK)
      have h3 := hOpΦ1.mul (hOpM1P.mul hOpΔK)
      exact ((h1.add h2).add h3).mono (by linarith)
    rw [block_sub Y, hGG, href]
    have hmaster := matTraceNorm_sandwich_sub_le hA₁_op hA₁_op hA₀_op hΔA_op hΔA_op Γ' Γ₀
    rw [← block_sub (K.large z ∩ Wᶜ), ballKernel_block_matTraceNorm hR0 hefull.1 hlift] at hmaster
    have hρ_nn : 0 ≤ rhoStarConst .d2 * vol .d2 R (K.large z ∩ Wᶜ) :=
      mul_nonneg (Sec1.rhoStarConst_pos .d2).le (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hR0.le _))
    have htr_le : Holes.matTraceNorm (Pair.block (d := .d2) (K.large z ∩ Wᶜ)
        (Ppair.F * Ppair.Fᴴ - Pair.ballKernel .d2 L R χ₀)) ≤ η := hefull.2.2
    have hcK_nn : 0 ≤ cK := by dsimp [cK]; positivity
    dsimp only [trErr]
    nlinarith only [hmaster, htr_le, hρ_nn, hδN_nn, hcK_nn]
  -- Combine reference bulk energy + trace-norm error terms (identical to `lemma_12_3`):
  have href_en := refSmoothedMatrix_modulated_energy_le (d := .d2) (μ := μ) (Cφ := 2)
    hR0 zero_le_two hL4 hlift
    (hYB.trans (away_mono_dist (by linarith only [hac_R]) _))
    (hYE.trans (away_mono_dist (by nlinarith only [hac_hi, hς, hs, hζ0, hR0]) _))
    hefull.1 (fun x _ => hφ_abs x) hφ_lip
  have hgrad_diff :
      smoothedGradEnergy .d2 R Y (scalarSiteDiag .d2 L φ * G) -
        (∑ a : Fin Dim.d2.toNat, ∑ x ∈ Y, ∑ s_i : Fin 2,
          let Dφ := scaledDiffMat .d2 L a R * scalarSiteDiag .d2 L φ
          ((Dφ * Γref * Dφᴴ) (x, s_i) (x, s_i)).re) ≤
      2 * (3 + cK) ^ 2 * trErr := by
    rw [smoothedGradEnergy_modulated_eq hR0.le Y φ G, ← Finset.sum_sub_distrib]
    have hax : ∀ a : Fin Dim.d2.toNat,
        (∑ x ∈ Y, ∑ s_i : Fin 2, let Dφ := scaledDiffMat .d2 L a R * scalarSiteDiag .d2 L φ
          (((Dφ * G) * (Dφ * G)ᴴ) (x, s_i) (x, s_i)).re) -
        (∑ x ∈ Y, ∑ s_i : Fin 2, let Dφ := scaledDiffMat .d2 L a R * scalarSiteDiag .d2 L φ
          ((Dφ * Γref * Dφᴴ) (x, s_i) (x, s_i)).re) ≤ (3 + cK) ^ 2 * trErr := fun a => by
      let Dφ := scaledDiffMat .d2 L a R * scalarSiteDiag .d2 L φ
      have h1 : (∑ x ∈ Y, ∑ s_i : Fin 2, (((Dφ * G) * (Dφ * G)ᴴ) (x, s_i) (x, s_i)).re) -
          (∑ x ∈ Y, ∑ s_i : Fin 2, ((Dφ * Γref * Dφᴴ) (x, s_i) (x, s_i)).re) =
          ∑ x ∈ Y, (1 : ℝ) * ∑ s_i : Fin 2,
            ((((Dφ * G) * (Dφ * G)ᴴ - Dφ * Γref * Dφᴴ) (x, s_i) (x, s_i))).re := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by rw [one_mul, ← Finset.sum_sub_distrib]; rfl
      rw [h1]
      exact (le_abs_self _).trans
        ((abs_weighted_re_diag_sum_le_matTraceNorm Y _ (fun _ => 1) (fun _ _ => by simp)).trans
          (htr_grad a))
    calc ∑ a : Fin Dim.d2.toNat, _
        ≤ ∑ _a : Fin Dim.d2.toNat, (3 + cK) ^ 2 * trErr := Finset.sum_le_sum fun a _ => hax a
      _ = 2 * (3 + cK) ^ 2 * trErr := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; simp [Dim.toNat]; ring
  have hmass_diff :
      |(∑ x ∈ Y, (φ x) ^ 2 * ∑ s_i : Fin 2, (Γref (x, s_i) (x, s_i)).re) -
        smoothedMass .d2 Y (scalarSiteDiag .d2 L φ * G)| ≤ trErr := by
    rw [smoothedMass_modulated_eq, abs_sub_comm]
    have h1 : (∑ x ∈ Y, (φ x) ^ 2 * ∑ s_i : Fin 2, ((G * Gᴴ) (x, s_i) (x, s_i)).re) -
        (∑ x ∈ Y, (φ x) ^ 2 * ∑ s_i : Fin 2, (Γref (x, s_i) (x, s_i)).re) =
        ∑ x ∈ Y, (φ x) ^ 2 * ∑ s_i : Fin 2, ((G * Gᴴ - Γref) (x, s_i) (x, s_i)).re := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [← mul_sub, ← Finset.sum_sub_distrib]; rfl
    rw [h1]
    exact (abs_weighted_re_diag_sum_le_matTraceNorm Y _ (fun x => (φ x) ^ 2) fun x _ => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; nlinarith only [abs_nonneg (φ x), hφ_abs x]).trans htr_dens
  have hμ_diff : μ * ((∑ x ∈ Y, (φ x) ^ 2 * ∑ s_i : Fin 2, (Γref (x, s_i) (x, s_i)).re) -
      smoothedMass .d2 Y (scalarSiteDiag .d2 L φ * G)) ≤ |μ| * trErr := by
    calc μ * ((∑ x ∈ Y, (φ x) ^ 2 * ∑ s_i : Fin 2, (Γref (x, s_i) (x, s_i)).re) -
          smoothedMass .d2 Y (scalarSiteDiag .d2 L φ * G))
        ≤ |μ * ((∑ x ∈ Y, (φ x) ^ 2 * ∑ s_i : Fin 2, (Γref (x, s_i) (x, s_i)).re) -
          smoothedMass .d2 Y (scalarSiteDiag .d2 L φ * G))| := le_abs_self _
      _ = |μ| * |(∑ x ∈ Y, (φ x) ^ 2 * ∑ s_i : Fin 2, (Γref (x, s_i) (x, s_i)).re) -
          smoothedMass .d2 Y (scalarSiteDiag .d2 L φ * G)| := abs_mul _ _
      _ ≤ |μ| * trErr := mul_le_mul_of_nonneg_left hmass_diff (abs_nonneg μ)
  have hvolY : vol .d2 R Y ≤ (w / 4) ^ 2 :=
    (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card (hY.trans Finset.inter_subset_left))
      (pow_nonneg hR0.le _)).trans (K.vol_box_le hR0 z)
  have hvolBE : vol .d2 R (K.large z ∩ Wᶜ) ≤ (40 * w + 3) ^ 2 :=
    (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left)
      (pow_nonneg hR0.le _)).trans (K.vol_large_le_full hR1 hw0.le z)
  have hvolY_nn : 0 ≤ vol .d2 R Y := div_nonneg (Nat.cast_nonneg _) (pow_nonneg hR0.le _)
  have hκ25 : kappaConst .d2 ≤ 25 := kappaConst_le_twenty_five .d2
  have hκ0 : 0 < kappaConst .d2 := Sec1.kappaConst_pos .d2
  have hρ1 : rhoStarConst .d2 ≤ 1 := (Sec1.rhoStar_lt_one .d2).le
  have hρ0 : 0 < rhoStarConst .d2 := Sec1.rhoStarConst_pos .d2
  have hQ1 : kappaConst .d2 ^ 2 * rhoStarConst .d2 * (((2 ^ kc : ℕ) : ℝ) / R) ^ 2 * vol .d2 R Y ≤
      1 / 4 := by
    have hrat : ((2 ^ kc : ℕ) : ℝ) / R ≤ c₀ / w := by
      rw [div_le_iff₀ hR0]
      exact hac_hi.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hς, hs, hζ0]) hR0.le)
    have hκρ : kappaConst .d2 ^ 2 * rhoStarConst .d2 ≤ 625 := by nlinarith only [hκ0, hκ25, hρ0, hρ1]
    have hc0_2 : c₀ ^ 2 ≤ 1 / 10000 := (pow_le_pow_left₀ hc.le hc' 2).trans (by norm_num)
    have hprod : kappaConst .d2 ^ 2 * rhoStarConst .d2 * (((2 ^ kc : ℕ) : ℝ) / R) ^ 2 * vol .d2 R Y ≤
        625 * (c₀ / w) ^ 2 * (w / 4) ^ 2 :=
      mul_le_mul (mul_le_mul hκρ (pow_le_pow_left₀ (by positivity) hrat 2) (sq_nonneg _) (by norm_num))
        hvolY hvolY_nn (by positivity)
    have heq : 625 * (c₀ / w) ^ 2 * (w / 4) ^ 2 = (625 / 16 : ℝ) * c₀ ^ 2 := by
      field_simp [hw0.ne']; ring
    linarith only [hprod, heq, hc0_2]
  have hQ2 : |μ - kappaConst .d2| * rhoStarConst .d2 * vol .d2 R Y ≤ 1 / 4 := by
    have hμ_le : |μ - kappaConst .d2| ≤ (1 / 4 : ℝ) / ((w / 4) ^ 2 + 1) :=
      hμ.trans (min_le_right _ _)
    have h1 : |μ - kappaConst .d2| * rhoStarConst .d2 ≤ |μ - kappaConst .d2| :=
      mul_le_of_le_one_right (abs_nonneg _) hρ1
    calc |μ - kappaConst .d2| * rhoStarConst .d2 * vol .d2 R Y
        ≤ ((1 / 4 : ℝ) / ((w / 4) ^ 2 + 1)) * ((w / 4) ^ 2 + 1) :=
          mul_le_mul (h1.trans hμ_le) (by linarith only [hvolY]) hvolY_nn (by positivity)
      _ = 1 / 4 := div_mul_cancel₀ _ (by positivity)
  have hQ3 : 2 * kappaConst .d2 * rhoStarConst .d2 / R * vol .d2 R Y ≤ 1 / 4 := by
    have hR_big : 300 * (w / 4) ^ 2 ≤ R :=
      ((le_add_of_nonneg_right (by norm_num)).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR
    have h1 : 2 * kappaConst .d2 * rhoStarConst .d2 ≤ 50 := by nlinarith only [hκ0, hκ25, hρ0, hρ1]
    have h2 : 2 * kappaConst .d2 * rhoStarConst .d2 / R * vol .d2 R Y ≤
        (50 / R) * (w / 4) ^ 2 :=
      mul_le_mul (div_le_div_of_nonneg_right h1 hR0.le) hvolY hvolY_nn (by positivity)
    have h3 : (50 / R) * (w / 4) ^ 2 ≤ 1 / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hR0]; linarith
    exact h2.trans h3
  have hQ4 : (2 * (3 + cK) ^ 2 + |μ|) * trErr ≤ 1 / 4 := by
    have hμ_le27 : |μ| ≤ 27 := by
      have h1 : |μ - kappaConst .d2| ≤ 1 := hμ.trans (min_le_left _ _)
      have h2 := abs_sub_abs_le_abs_sub μ (kappaConst .d2)
      rw [abs_of_pos hκ0] at h2; linarith
    have hcoef_le : 2 * (3 + cK) ^ 2 + |μ| ≤ M₁ := by dsimp [M₁]; linarith
    have htr_nn : 0 ≤ trErr := by
      have htr0 : 0 ≤ Holes.matTraceNorm (Pair.block (d := .d2) (K.large z ∩ Wᶜ)
          (Ppair.F * Ppair.Fᴴ - Pair.ballKernel .d2 L R χ₀)) := by
        unfold Holes.matTraceNorm; exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      have hη_nn : 0 ≤ η := htr0.trans hefull.2.2
      dsimp only [trErr]
      exact add_nonneg hη_nn (mul_nonneg (by positivity)
        (mul_nonneg hρ0.le (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hR0.le _))))
    have hM1_η : M₁ * η ≤ 1 / 8 := by
      have h1 : η ≤ (1 / 8 : ℝ) / M₁ := hη.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := (le_div_iff₀ hM₁0).mp h1; linarith
    have hM1_δ : M₁ * (((8 / 3 : ℝ) * δN) * (rhoStarConst .d2 * vol .d2 R (K.large z ∩ Wᶜ))) ≤ 1 / 8 := by
      have h1 : Real.sqrt η₀ ≤ (1 / 8 : ℝ) / (M₁ * M₂ * S) :=
        (Real.sqrt_le_sqrt ((min_le_right _ _).trans (min_le_right _ _))).trans_eq
          (Real.sqrt_sq (by positivity))
      have h2 : δN ≤ (1 / 8 : ℝ) / (M₁ * M₂) := by
        calc δN ≤ S * ((1 / 8 : ℝ) / (M₁ * M₂ * S)) :=
              mul_le_mul (by dsimp [S]; linarith) (hsqrt_le.trans h1) (Real.sqrt_nonneg _) hS0.le
          _ = (1 / 8 : ℝ) / (M₁ * M₂) := by field_simp [hS0.ne', hM₁0.ne', hM₂0.ne']
      have h3 : (8 / 3 : ℝ) * (rhoStarConst .d2 * vol .d2 R (K.large z ∩ Wᶜ)) ≤ M₂ := by
        dsimp [M₂]
        have hvol_nn : 0 ≤ vol .d2 R (K.large z ∩ Wᶜ) :=
          div_nonneg (Nat.cast_nonneg _) (pow_nonneg hR0.le _)
        have : rhoStarConst .d2 * vol .d2 R (K.large z ∩ Wᶜ) ≤ (40 * w + 3) ^ 2 :=
          (mul_le_of_le_one_left hvol_nn hρ1).trans hvolBE
        linarith
      calc M₁ * (((8 / 3 : ℝ) * δN) * (rhoStarConst .d2 * vol .d2 R (K.large z ∩ Wᶜ)))
          = M₁ * (((8 / 3 : ℝ) * (rhoStarConst .d2 * vol .d2 R (K.large z ∩ Wᶜ))) * δN) := by ring
        _ ≤ M₁ * (M₂ * ((1 / 8 : ℝ) / (M₁ * M₂))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h3 h2 hδN_nn hM₂0.le) hM₁0.le
        _ = 1 / 8 := by field_simp [hM₁0.ne', hM₂0.ne']
    have hsplit : M₁ * trErr =
        M₁ * η + M₁ * (((8 / 3 : ℝ) * δN) * (rhoStarConst .d2 * vol .d2 R (K.large z ∩ Wᶜ))) := by
      dsimp only [trErr]; ring
    exact (mul_le_mul_of_nonneg_right hcoef_le htr_nn).trans (by linarith only [hsplit, hM1_η, hM1_δ])
  have hgoal : sideWideMeasuredGrad s ς ζ R kc ω Y φ - μ * sideWideMeasuredMass s ς ζ R kc ω Y φ ≤
      s.mass ω * (targetBulkEnergy .d2 R φ Y + 1) := by
    rw [sideWideMeasuredGrad_eq s ς ζ R kc ω Y φ hR0.le,
      sideWideMeasuredMass_eq s ς ζ R kc ω Y φ, mul_left_comm μ, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (nsqSide_nonneg _)
    dsimp only at href_en
    linarith only [href_en, hgrad_diff, hμ_diff, hQ1, hQ2, hQ3, hQ4]
  exact hgoal

end WideMeasuredCells

end SquareTJ.WideFull2D
