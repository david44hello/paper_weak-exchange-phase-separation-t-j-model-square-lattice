-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeAngleLabel
import Mathlib

/-!
# One draw at its scales (`SquareTJ.CrudeAngleScale`)

The bonds are sorted by the scale `2^j ≤ b'(x) < 2^(j+1)` of the window. At the scale `j` the price
of a hole is `sigmaAt` with cells of side `2^(j+2)`, which does not depend on the draw.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeAngle

open WeakExchange CellSurface AngleMean
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

variable {L : ℕ} [NeZero L]

/-- The dyadic scale of a radius. -/
def scaleOf (b : ℝ) : ℕ := Nat.log 2 ⌊b⌋₊

lemma scaleOf_le {b : ℝ} (hb : 1 ≤ b) : (2 : ℝ) ^ scaleOf b ≤ b := by
  have h1 : ⌊b⌋₊ ≠ 0 := (Nat.floor_pos.mpr hb).ne'
  have h2 : 2 ^ scaleOf b ≤ ⌊b⌋₊ := Nat.pow_log_le_self 2 h1
  have h3 : ((2 ^ scaleOf b : ℕ) : ℝ) ≤ (⌊b⌋₊ : ℝ) := Nat.cast_le.mpr h2
  push_cast at h3
  exact h3.trans (Nat.floor_le (by linarith))

lemma lt_scaleOf (b : ℝ) : b < 2 * (2 : ℝ) ^ scaleOf b := by
  have h2 : ⌊b⌋₊ + 1 ≤ 2 ^ (scaleOf b + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h3 : ((⌊b⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (scaleOf b + 1) : ℕ) : ℝ) := Nat.cast_le.mpr h2
  push_cast at h3
  rw [pow_succ] at h3
  linarith [Nat.lt_floor_add_one b]

/-- The window has at least `b'² / C` sites. -/
lemma win_card {C : ℝ} {E : Region .d2 L} {b' : Sites .d2 L → ℝ} {x : Sites .d2 L}
    (hb : 0 < b' x) (h1 : ∑ z ∈ E, wideWeight E b' x z = 1)
    (h2 : ∀ z ∈ E, wideWeight E b' x z ≤ C / (b' x) ^ 2) :
    (b' x) ^ 2 ≤ C * ((win E b' x).card : ℝ) := by
  have hz : ∀ z ∈ E, z ∉ win E b' x → wideWeight E b' x z = 0 := by
    intro z hzE hzw
    have hd : 2 * b' x < (torusMaxDist z x : ℝ) := by
      by_contra hc
      exact hzw (Finset.mem_filter.mpr ⟨hzE, not_lt.mp hc⟩)
    have hr : radialProfile ((torusMaxDist z x : ℝ) / b' x) = 0 :=
      radialProfile_eq_zero ((le_div_iff₀ hb).mpr (by linarith))
    simp [wideWeight, hr]
  have h3 : ∑ z ∈ win E b' x, wideWeight E b' x z = 1 := by
    rw [← h1]
    exact Finset.sum_subset (Finset.filter_subset _ _) hz
  have h4 : ∑ z ∈ win E b' x, wideWeight E b' x z ≤
      ∑ _z ∈ win E b' x, C / (b' x) ^ 2 :=
    Finset.sum_le_sum fun z hzw => h2 z (Finset.mem_filter.mp hzw).1
  rw [h3, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ (by positivity)] at h4
  linarith

/-- The constant of the price at one scale. -/
def priceConst (C : ℝ) : ℝ := 65536000 * C ^ 2 + 92168

lemma priceConst_pos (C : ℝ) : 0 < priceConst C := by unfold priceConst; positivity

variable {p l : ℕ} [NeZero p]

theorem winPrice_le {C : ℝ} (hC : 0 < C) (hl : 2 ≤ l) (P : PartDraw .d2 L p l)
    {A : Finset (CellIndex .d2 p)} (hp : Wall.IsCellPartition .d2 l (partCellOf P) A)
    {E : Region .d2 L} (hE : ∀ z ∈ E, partCellOf P z ∈ A) {b' : Sites .d2 L → ℝ}
    {x x' : Sites .d2 L} (hlb : (l : ℝ) ≤ b' x) (h2C : 2 * C ≤ (b' x) ^ 2)
    (hcard : (b' x) ^ 2 ≤ C * ((win E b' x).card : ℝ))
    (hx' : (torusMaxDist x x' : ℝ) ≤ b' x) (f : Wave .d2 L) :
    winPrice l P E b' f x x' ≤ 32 * (Exclusion.siteWt f x' / (l : ℝ) ^ 2) +
      priceConst C * Crude.sigmaAt .d2 (2 ^ (scaleOf (b' x) + 2)) x' f := by
  set j := scaleOf (b' x)
  set n : ℝ := ((win E b' x).card : ℝ) with hn
  have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hj1 : (2 : ℝ) ^ j ≤ b' x := scaleOf_le (by linarith)
  have hj2 : b' x < 2 * (2 : ℝ) ^ j := lt_scaleOf _
  have hj0 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hn2 : (2 : ℝ) ≤ n := by
    by_contra hc
    push Not at hc
    nlinarith
  have hc2 : 2 ≤ (win E b' x).card := by
    rw [hn] at hn2
    exact_mod_cast hn2
  have hball : ∀ z ∈ win E b' x, torusMaxDist x' z ≤ 6 * 2 ^ j := by
    intro z hz
    have h1 : (torusMaxDist z x : ℝ) ≤ 2 * b' x := (Finset.mem_filter.mp hz).2
    have h2 : (torusMaxDist x' z : ℝ) ≤ (torusMaxDist x' x : ℝ) + (torusMaxDist x z : ℝ) := by
      exact_mod_cast Wall.torusMaxDist_triangle x' x z
    rw [Wall.torusMaxDist_comm x' x, Wall.torusMaxDist_comm x z] at h2
    have h3 : (torusMaxDist x' z : ℝ) ≤ ((6 * 2 ^ j : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h3
  have hβ : 6 * 2 ^ j + 2 * l ≤ 4 * 2 ^ (j + 2) := by
    have h : (l : ℝ) ≤ ((2 * 2 ^ j : ℕ) : ℝ) := by push_cast; linarith
    have h' : l ≤ 2 * 2 ^ j := by exact_mod_cast h
    have h'' : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
    omega
  have hmain := window_mean_le hl hβ hp (x := x') (B := win E b' x)
    (fun z hz => hE z (Finset.mem_filter.mp hz).1) hball hc2 f
  rw [← hn] at hmain
  set T := ∑ q ∈ thicken .d2 (4 * ((2 ^ (j + 2) : ℕ) : ℝ)) {x'},
    ∑ q' ∈ thicken .d2 (4 * ((2 ^ (j + 2) : ℕ) : ℝ)) {x'}, sing x' q q' f with hT
  set H := Crude.closeHoleWt .d2 (4 * 2 ^ (j + 2)) x' f with hH
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sing_nonneg _ _ _ f
  have hH0 : 0 ≤ H := Crude.closeHoleWt_nonneg _ x' f
  have hsig : 1 / (256 * ((2 : ℝ) ^ j) ^ 4) * T + H ≤ Crude.sigmaAt .d2 (2 ^ (j + 2)) x' f := by
    have h0 : 0 ≤ (1 / ((2 ^ (j + 2) : ℕ) : ℝ) ^ (Dim.d2).toNat) *
        (∑ y ∈ thicken .d2 1 {x'}, ∑ q ∈ thicken .d2 (4 * ((2 ^ (j + 2) : ℕ) : ℝ)) {x'},
          singletIn y q (fun η => η x' = none) f) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Crude.singletIn_nonneg _ _ _ f)
    have h1 : (1 / ((2 ^ (j + 2) : ℕ) : ℝ) ^ (2 * (Dim.d2).toNat)) = 1 / (256 * ((2 : ℝ) ^ j) ^ 4) := by
      have h2 : ((2 ^ (j + 2) : ℕ) : ℝ) = 4 * (2 : ℝ) ^ j := by push_cast; ring
      rw [h2, show 2 * (Dim.d2).toNat = 4 from rfl]
      congr 1
      ring
    unfold Crude.sigmaAt
    rw [h1]
    linarith
  have hTn : T / n ^ 2 ≤ C ^ 2 * (T / ((2 : ℝ) ^ j) ^ 4) := by
    have h1 : ((2 : ℝ) ^ j) ^ 4 ≤ C ^ 2 * n ^ 2 := by
      have h2 : ((2 : ℝ) ^ j) ^ 2 ≤ C * n := (pow_le_pow_left₀ hj0.le hj1 2).trans hcard
      calc ((2 : ℝ) ^ j) ^ 4 = (((2 : ℝ) ^ j) ^ 2) ^ 2 := by ring
        _ ≤ (C * n) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
        _ = _ := by ring
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  unfold winPrice
  rw [← hn, one_div, inv_mul_le_iff₀ (by positivity)]
  refine hmain.trans ?_
  have h1 : 256000 * T ≤ n ^ 2 * (65536000 * C ^ 2 * (1 / (256 * ((2 : ℝ) ^ j) ^ 4) * T)) := by
    rw [div_le_iff₀ (by positivity)] at hTn
    refine (mul_le_mul_of_nonneg_left hTn (by norm_num)).trans (le_of_eq ?_)
    field_simp
    ring
  have h2 : 65536000 * C ^ 2 * (1 / (256 * ((2 : ℝ) ^ j) ^ 4) * T) + 92168 * H ≤
      priceConst C * Crude.sigmaAt .d2 (2 ^ (j + 2)) x' f := by
    have h3 : 0 ≤ 1 / (256 * ((2 : ℝ) ^ j) ^ 4) * T := by positivity
    unfold priceConst
    have h4 := mul_le_mul_of_nonneg_left hsig (show 0 ≤ 65536000 * C ^ 2 + 92168 by positivity)
    nlinarith [mul_nonneg (show 0 ≤ 65536000 * C ^ 2 by positivity) hH0]
  have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg n)
  nlinarith

/-! ## The weights of one draw -/

/-- The weight of a hole at `x'` in the bonds with the scale `j`. -/
def wgt (ς ζ R : ℝ) (kc : ℕ) (I Y : Region .d2 L) (j : ℕ) (x' : Sites .d2 L) : ℝ :=
  1 / (4 : ℝ) ^ j * ∑ e ∈ (Crude.nearSurfaceBonds .d2 L I Y (4 * ζ * R)).filter
    (fun e => scaleOf (wideRadius2D ς ζ R I e.1) = j), Whitney.whitneyKernel .d2 L ς kc Iᶜ e.1 x'

lemma wgt_nonneg (ς ζ R : ℝ) (kc : ℕ) (I Y : Region .d2 L) (j : ℕ) (x' : Sites .d2 L) :
    0 ≤ wgt ς ζ R kc I Y j x' :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Whitney.whitneyKernel_nonneg _ _ _ _ _)

/-- The largest radius of a window. -/
def topRadius (ς ζ R : ℝ) : ℝ := max (windowSide ζ R : ℝ) (ς * ζ * R)

omit [NeZero L] in
lemma radius_le_top (ς ζ R : ℝ) (I : Region .d2 L) (x : Sites .d2 L) :
    wideRadius2D ς ζ R I x ≤ topRadius ς ζ R :=
  max_le_max le_rfl (min_le_right _ _)

omit [NeZero L] in
lemma window_le_radius (ς ζ R : ℝ) (I : Region .d2 L) (x : Sites .d2 L) :
    (windowSide ζ R : ℝ) ≤ wideRadius2D ς ζ R I x := le_max_left _ _

/-- The scales that occur. -/
def scales (ς ζ R : ℝ) : Finset ℕ :=
  (Finset.range (scaleOf (topRadius ς ζ R) + 1)).filter
    fun j => (windowSide ζ R : ℝ) < 2 * (2 : ℝ) ^ j

omit [NeZero L] in
lemma scaleOf_mem {ς ζ R : ℝ} (I : Region .d2 L) (x : Sites .d2 L) :
    scaleOf (wideRadius2D ς ζ R I x) ∈ scales ς ζ R := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
  · exact Nat.log_mono_right (Nat.floor_le_floor (radius_le_top ς ζ R I x))
  · exact (window_le_radius ς ζ R I x).trans_lt (lt_scaleOf _)

/-- The Whitney kernel does not reach further than the window. -/
lemma dist_le_of_kernel {ς ζ R : ℝ} {kc : ℕ} (hkc : 2 ^ kc ∣ L) (hϱ : (1 : ℝ) ≤ windowSide ζ R)
    (hkc2 : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R) {I : Region .d2 L} (hI : I.Nonempty)
    {x x' : Sites .d2 L} (hS : Whitney.whitneyKernel .d2 L ς kc Iᶜ x x' ≠ 0) :
    (torusMaxDist x x' : ℝ) ≤ wideRadius2D ς ζ R I x := by
  by_contra hc
  refine hS (Whitney.whitneyKernel_eq_zero_of_dist_ge hkc (by rwa [compl_compl]) ?_)
  rw [compl_compl]
  refine le_trans ?_ (not_le.mp hc).le
  exact max_le_max hϱ (min_le_min le_rfl hkc2)

theorem angleSum_le_weights {C ς ζ R : ℝ} {kc : ℕ} (hC : 0 < C) (hkc : 2 ^ kc ∣ L) (hl : 2 ≤ l)
    (P : PartDraw .d2 L p l) (I : Region .d2 L)
    (hE : ∀ x ∈ Iᶜ, partCellOf P x ∈ partExtCells P I)
    (hp : Wall.IsCellPartition .d2 l (partCellOf P) (partExtCells P I))
    (hwin : WinGrad C Iᶜ (wideRadius2D ς ζ R I))
    (hcard : ∀ x ∈ Iᶜ, (wideRadius2D ς ζ R I x) ^ 2 ≤
      C * ((win Iᶜ (wideRadius2D ς ζ R I) x).card : ℝ))
    (hkc2 : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R) (hlϱ : l ≤ windowSide ζ R)
    (h2C : 2 * C ≤ (windowSide ζ R : ℝ) ^ 2) (Y : Region .d2 L) (f : Wave .d2 L) :
    angleSum ς ζ R kc P I Y f ≤
      ∑ j ∈ scales ς ζ R, ∑ x' ∈ thicken .d2 (topRadius ς ζ R) Y, wgt ς ζ R kc I Y j x' *
        (C * (32 * (Exclusion.siteWt f x' / (l : ℝ) ^ 2) +
          priceConst C * Crude.sigmaAt .d2 (2 ^ (j + 2)) x' f)) := by
  classical
  refine (angleSum_le_prices P I f hC.le hkc hl hE hp hwin Y).trans ?_
  set S := Whitney.whitneyKernel .d2 L ς kc Iᶜ with hS
  set b' := wideRadius2D ς ζ R I with hb'
  set B := Crude.nearSurfaceBonds .d2 L I Y (4 * ζ * R) with hB
  set Z := thicken .d2 (topRadius ς ζ R) Y
  let V : ℕ → Sites .d2 L → ℝ := fun j x' => C * (32 * (Exclusion.siteWt f x' / (l : ℝ) ^ 2) +
    priceConst C * Crude.sigmaAt .d2 (2 ^ (j + 2)) x' f)
  have hV : ∀ j x', 0 ≤ V j x' := fun j x' => mul_nonneg hC.le (add_nonneg
    (mul_nonneg (by norm_num) (div_nonneg (Crude.siteWt_nonneg f x') (by positivity)))
    (mul_nonneg (priceConst_pos C).le (Crude.sigmaAt_nonneg _ x' f)))
  have hSnn : ∀ x x', 0 ≤ S x x' := fun x x' => Whitney.whitneyKernel_nonneg _ _ _ _ _
  have hϱ1 : (1 : ℝ) ≤ windowSide ζ R := by
    have : 1 ≤ windowSide ζ R := by omega
    exact_mod_cast this
  have hlϱ' : (l : ℝ) ≤ (windowSide ζ R : ℝ) := Nat.cast_le.mpr hlϱ
  have hbond : ∀ e ∈ B, ∑ x' ∈ Iᶜ, S e.1 x' * (C / (b' e.1) ^ 2 * winPrice l P Iᶜ b' f e.1 x') ≤
      ∑ x' ∈ Z, S e.1 x' * (1 / (4 : ℝ) ^ scaleOf (b' e.1) * V (scaleOf (b' e.1)) x') := by
    intro e he
    obtain ⟨heb, hlay⟩ := Finset.mem_filter.mp he
    have h1 : e.1 ∈ Iᶜ := (Finset.mem_product.mp (Finset.mem_filter.mp heb).1).1
    obtain ⟨heY, hr1, -⟩ := Crude.mem_crudeLayer_iff.mp hlay
    have hI : I.Nonempty := (Crude.one_le_torusDist_iff.mp hr1).1
    have hϱb := window_le_radius ς ζ R I e.1
    have hb1 : 1 ≤ b' e.1 := hϱ1.trans hϱb
    have hterm : ∀ x', S e.1 x' ≠ 0 →
        S e.1 x' * (C / (b' e.1) ^ 2 * winPrice l P Iᶜ b' f e.1 x') ≤
          S e.1 x' * (1 / (4 : ℝ) ^ scaleOf (b' e.1) * V (scaleOf (b' e.1)) x') := by
      intro x' hne
      refine mul_le_mul_of_nonneg_left ?_ (hSnn _ _)
      have hd := dist_le_of_kernel hkc hϱ1 hkc2 hI hne
      have hw := winPrice_le hC hl P hp hE (b' := b') (hlϱ'.trans hϱb)
        (h2C.trans (pow_le_pow_left₀ (by linarith) hϱb 2)) (hcard e.1 h1) hd f
      have h4 : (4 : ℝ) ^ scaleOf (b' e.1) ≤ (b' e.1) ^ 2 := by
        have h5 := pow_le_pow_left₀ (by positivity) (scaleOf_le hb1) 2
        calc (4 : ℝ) ^ scaleOf (b' e.1) = ((2 : ℝ) ^ scaleOf (b' e.1)) ^ 2 := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
          _ ≤ _ := h5
      have h6 : C / (b' e.1) ^ 2 ≤ C / (4 : ℝ) ^ scaleOf (b' e.1) :=
        div_le_div_of_nonneg_left hC.le (by positivity) h4
      calc C / (b' e.1) ^ 2 * winPrice l P Iᶜ b' f e.1 x'
          ≤ C / (b' e.1) ^ 2 * _ := mul_le_mul_of_nonneg_left hw (by positivity)
        _ ≤ C / (4 : ℝ) ^ scaleOf (b' e.1) * _ := by
            refine mul_le_mul_of_nonneg_right h6 ?_
            have h7 := hV (scaleOf (b' e.1)) x'
            exact nonneg_of_mul_nonneg_right h7 hC
        _ = _ := by dsimp only [V]; ring
    calc _ ≤ ∑ x' ∈ Iᶜ, S e.1 x' * (1 / (4 : ℝ) ^ scaleOf (b' e.1) * V (scaleOf (b' e.1)) x') := by
          refine Finset.sum_le_sum fun x' _ => ?_
          by_cases h0 : S e.1 x' = 0
          · rw [h0, zero_mul, zero_mul]
          · exact hterm x' h0
      _ ≤ ∑ x' ∈ Finset.univ, S e.1 x' *
            (1 / (4 : ℝ) ^ scaleOf (b' e.1) * V (scaleOf (b' e.1)) x') :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x' _ _ =>
            mul_nonneg (hSnn _ _) (mul_nonneg (by positivity) (hV _ _))
      _ = _ := by
          refine (Finset.sum_subset (Finset.subset_univ Z) fun x' _ hx' => ?_).symm
          by_cases h0 : S e.1 x' = 0
          · rw [h0, zero_mul]
          · refine absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x', e.1, heY, ?_⟩) hx'
            rw [Wall.torusMaxDist_comm]
            exact (dist_le_of_kernel hkc hϱ1 hkc2 hI h0).trans (radius_le_top ς ζ R I e.1)
  refine (Finset.sum_le_sum hbond).trans (le_of_eq ?_)
  rw [← Finset.sum_fiberwise_of_maps_to (s := B) (t := scales ς ζ R)
    (g := fun e => scaleOf (b' e.1)) (fun e _ => scaleOf_mem I e.1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  unfold wgt
  rw [← hS, ← hb', ← hB, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [(Finset.mem_filter.mp he).2]
  dsimp only [V]
  ring

end SquareTJ.CrudeAngle
