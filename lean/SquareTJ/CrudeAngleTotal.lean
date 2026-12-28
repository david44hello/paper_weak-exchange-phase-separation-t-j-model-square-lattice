-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeAngleMean
import Mathlib

/-!
# Lemma 5.1 in the mean for given `R` (`SquareTJ.CrudeAngleTotal`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeAngle

open WeakExchange CellSurface AngleMean
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

variable {L : ℕ} [NeZero L]

/-- The constant of `wideWeight_properties`. -/
def winC : ℝ := Classical.choose wideWeight_properties

lemma winC_pos : 0 < winC := (Classical.choose_spec wideWeight_properties).1

/-- One draw, with all hypotheses about the surface checked. -/
theorem draw_le {q p l kc : ℕ} [NeZero p] (hp : CellParams L p l) (hqL : q ∣ L)
    (hlq : 8 * l ≤ q) {S_O : Finset (Sites .d2 L)} (hS : S_O ⊆ corners .d2 L q) {ς ζ R : ℝ}
    (hς : 0 < ς) (hς1 : ς ≤ 1 / 4) (hkc : 2 ^ kc ∣ L)
    (hkc2 : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R) (hl : 2 ≤ l) (hlϱ : l ≤ windowSide ζ R)
    (h4 : 4 ≤ windowSide ζ R) (h2C : 2 * winC ≤ (windowSide ζ R : ℝ) ^ 2)
    (htop : 1000 * topRadius ς ζ R ≤ ς * q) (Y : Region .d2 L) (f : Wave .d2 L)
    (s : Draw L q p l) :
    angleSum ς ζ R kc s.2 (surf p l (S_O.biUnion (cube q)) s) Y f ≤
      ∑ j ∈ scales ς ζ R, ∑ x' ∈ thicken .d2 (topRadius ς ζ R) Y,
        wgt ς ζ R kc (surf p l (S_O.biUnion (cube q)) s) Y j x' *
        (winC * (32 * (Exclusion.siteWt f x' / (l : ℝ) ^ 2) +
          priceConst winC * Crude.sigmaAt .d2 (2 ^ (j + 2)) x' f)) := by
  have hL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hqL
  have h2l : 2 * l ≤ L := by omega
  set I := surf p l (S_O.biUnion (cube q)) s
  have had : CellAdapted s.2 I := surf_adapted hp h2l _ _ _
  have hth : ThickBoxes .d2 q Iᶜ := surf_thick hp hqL hlq hS _ _
  have h4' : (4 : ℝ) ≤ (windowSide ζ R : ℝ) := by exact_mod_cast h4
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hrad : ∀ x ∈ Iᶜ, 4 ≤ wideRadius2D ς ζ R I x ∧ wideRadius2D ς ζ R I x ≤ (q : ℝ) / 8 := by
    intro x _
    refine ⟨h4'.trans (window_le_radius ς ζ R I x), (radius_le_top ς ζ R I x).trans ?_⟩
    nlinarith
  obtain ⟨p1, p2, -, p4⟩ := (Classical.choose_spec wideWeight_properties).2 hL Iᶜ hth
    (wideRadius2D ς ζ R I) hrad
    (fun x _ y _ hxy => radius_lip hς.le (by linarith) I hxy)
  refine angleSum_le_weights winC_pos hkc hl s.2 I
    (fun x hx => (CrudeGrad.mem_ext_iff hp h2l had x).mp hx)
    (CrudeGrad.partition hp h2l s.2 _) p4
    (fun x hx => win_card (by linarith [(hrad x hx).1]) (p1 x hx) fun z hz => (p2 x hx z hz).2)
    hkc2 hlϱ h2C Y f

/-- The mean of `angleSum` for given parameters. -/
theorem angle_mean_le {q p l kc : ℕ} [NeZero p] (hq : 2 ≤ q) (hp : CellParams L p l)
    (hqL : q ∣ L) {S_O : Finset (Sites .d2 L)} (hS : S_O ⊆ corners .d2 L q)
    {Q : Sites .d2 L} (hQ : Q ∈ corners .d2 L q) {ς ζ R : ℝ}
    (hς : 0 < ς) (hς1 : ς ≤ 1 / 4) (hkc : 2 ^ kc ∣ L)
    (hkc2 : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R) (hl : 2 ≤ l) (hlϱ : l ≤ windowSide ζ R)
    (h4 : 4 ≤ windowSide ζ R) (h2C : 2 * winC ≤ (windowSide ζ R : ℝ) ^ 2)
    (htop : 1000 * topRadius ς ζ R ≤ ς * q) (f : Wave .d2 L) :
    (section8JointLaw2D hq p l).mean (fun s =>
      angleSum ς ζ R kc s.2 (surf p l (S_O.biUnion (cube q)) s) (cube q Q) f) ≤
      18000 * winC / (ς * q) *
        (128 / ((l : ℝ) ^ 2 * (windowSide ζ R : ℝ)) *
            occupation .d2 (Absorb.fiveCube .d2 L q Q) f +
          32 * (priceConst winC * Crude.sigmaConst .d2) * topRadius ς ζ R *
            kinetic .d2 (Absorb.fiveCube .d2 L q Q) f) := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hqL
  have hϱ4 : (4 : ℝ) ≤ (windowSide ζ R : ℝ) := by exact_mod_cast h4
  have hϱt : (windowSide ζ R : ℝ) ≤ topRadius ς ζ R := le_max_left _ _
  have hlϱ' : (l : ℝ) ≤ (windowSide ζ R : ℝ) := Nat.cast_le.mpr hlϱ
  have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have htop4 : 4000 * topRadius ς ζ R ≤ (q : ℝ) := by nlinarith
  have hlq : 8 * l ≤ q := by
    have h : ((8 * l : ℕ) : ℝ) ≤ (q : ℝ) := by push_cast; linarith
    exact_mod_cast h
  set t := topRadius ς ζ R with ht
  set π := section8JointLaw2D (L := L) hq p l
  set Y := cube q Q
  set Z := thicken .d2 t Y with hZ
  set K5 := kinetic .d2 (Absorb.fiveCube .d2 L q Q) f with hK5
  set N5 := occupation .d2 (Absorb.fiveCube .d2 L q Q) f with hN5
  have hK0 : 0 ≤ K5 := Crude.kinetic_nonneg _ _ f
  have hN0 : 0 ≤ N5 := Crude.occupation_nonneg _ _ f
  have hC := winC_pos
  have hPc := priceConst_pos winC
  have hsc := Crude.sigmaConst_pos .d2
  have hfive : ∀ r : ℝ, r ≤ (q : ℝ) → thicken .d2 r Y ⊆ Absorb.fiveCube .d2 L q Q := fun r hr =>
    (Crude.thicken_cube_subset_enlarged hq0 hqL hQ hr).trans
      (Absorb.enlarged_subset_fiveCube hq0 hqL hQ)
  let W : ℕ → Draw L q p l → Sites .d2 L → ℝ := fun j s x' =>
    wgt ς ζ R kc (surf p l (S_O.biUnion (cube q)) s) Y j x'
  have hW0 : ∀ j s x', 0 ≤ W j s x' := fun j s x' => wgt_nonneg _ _ _ _ _ _ _ _
  let M : ℕ → ℝ := fun j => 18000 / (ς * q * (2 : ℝ) ^ j)
  have hM0 : ∀ j, 0 ≤ M j := fun j => by dsimp only [M]; positivity
  have hscale : ∀ j ∈ scales ς ζ R, (2 : ℝ) ^ j ≤ t := by
    intro j hj
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    rw [← ht] at h1
    exact (pow_le_pow_right₀ (by norm_num) (by omega)).trans (scaleOf_le (by linarith))
  have hWM : ∀ j ∈ scales ς ζ R, ∀ x', π.mean (fun s => W j s x') ≤ M j := by
    intro j hj x'
    refine wgt_mean_le hq hp hqL hlq hS hς hς1 hkc (by linarith) hkc2 Y ?_ x'
    have := hscale j hj
    nlinarith
  -- the number of holes
  have hocc : ∀ j ∈ scales ς ζ R, π.mean (fun s => ∑ x' ∈ Z, Exclusion.siteWt f x' * W j s x') ≤
      M j * N5 := by
    intro j hj
    rw [π.mean_sum]
    have h1 : ∑ x' ∈ Z, π.mean (fun s => Exclusion.siteWt f x' * W j s x') ≤
        ∑ x' ∈ Z, M j * Exclusion.siteWt f x' := by
      refine Finset.sum_le_sum fun x' _ => ?_
      rw [π.mean_scale, mul_comm]
      exact mul_le_mul_of_nonneg_right (hWM j hj x') (Crude.siteWt_nonneg f x')
    refine h1.trans ?_
    rw [← Finset.mul_sum, ← Crude.occupation_eq_sum_siteWt]
    exact mul_le_mul_of_nonneg_left (Crude.occupation_mono (hfive t (by linarith)) f) (hM0 j)
  -- the singlets
  have hsig : ∀ j ∈ scales ς ζ R, π.mean (fun s =>
      ∑ x' ∈ Z, W j s x' * Crude.sigmaAt .d2 (2 ^ (j + 2)) x' f) ≤
      M j * (Crude.sigmaConst .d2 * (16 * ((2 : ℝ) ^ j) ^ 2)) * K5 := by
    intro j hj
    have hj2 := hscale j hj
    have hj1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hLj : 96 * ((Dim.d2).toNat * 2 ^ (j + 2)) + 8 * 2 ^ (j + 2) + 6 < L := by
      have h1 : ((96 * (2 * 2 ^ (j + 2)) + 8 * 2 ^ (j + 2) + 6 : ℕ) : ℝ) < (q : ℝ) := by
        push_cast
        rw [pow_add]
        linarith
      have h2 : 96 * (2 * 2 ^ (j + 2)) + 8 * 2 ^ (j + 2) + 6 < q := by exact_mod_cast h1
      exact h2.trans_le hL
    have h := Crude.mean_weighted_sum_readings_sigmaAt_le (d := .d2) (Rd := Unit) π
      (l := 2 ^ (j + 2)) Nat.one_le_two_pow hLj (Z₀ := Z) (W := W j) (M := M j)
      (A_kin := 1) (B_occ := 0) (hM0 j) le_rfl le_rfl (fun s _ x' _ => hW0 j s x')
      (fun x' _ => hWM j hj x') (fRead := fun _ _ => f) (f₀ := f)
      (fun _ _ _ => by simp) (fun _ _ _ _ _ => by simp)
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, zero_mul, add_zero] at h
    refine h.trans ?_
    have h3 : ((2 ^ (j + 2) : ℕ) : ℝ) ^ 2 = 16 * ((2 : ℝ) ^ j) ^ 2 := by push_cast; ring
    rw [h3]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hM0 j) (by positivity))
    refine Crude.kinetic_mono ((Crude.thicken_thicken_subset Y).trans (hfive _ ?_)) f
    have h4 : Crude.sigmaRadius .d2 = 208 := by
      unfold Crude.sigmaRadius
      norm_num [Dim.toNat]
    have h5 : ((2 ^ (j + 2) : ℕ) : ℝ) = 4 * (2 : ℝ) ^ j := by push_cast; ring
    rw [h4, h5]
    linarith
  -- all scales
  have hdraw : ∀ s, 0 < π.weight s →
      angleSum ς ζ R kc s.2 (surf p l (S_O.biUnion (cube q)) s) Y f ≤
      ∑ j ∈ scales ς ζ R, (32 * winC / (l : ℝ) ^ 2 * (∑ x' ∈ Z, Exclusion.siteWt f x' * W j s x') +
        winC * priceConst winC * ∑ x' ∈ Z, W j s x' * Crude.sigmaAt .d2 (2 ^ (j + 2)) x' f) := by
    intro s _
    refine (draw_le hp hqL hlq hS hς hς1 hkc hkc2 hl hlϱ h4 h2C htop Y f s).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x' _ => ?_
    dsimp only [W]
    ring
  refine (π.mean_le hdraw).trans ?_
  rw [π.mean_sum]
  have hj : ∀ j ∈ scales ς ζ R, π.mean (fun s =>
      32 * winC / (l : ℝ) ^ 2 * (∑ x' ∈ Z, Exclusion.siteWt f x' * W j s x') +
        winC * priceConst winC * ∑ x' ∈ Z, W j s x' * Crude.sigmaAt .d2 (2 ^ (j + 2)) x' f) ≤
      18000 * winC / (ς * q) * (32 / (l : ℝ) ^ 2 * N5 * (1 / (2 : ℝ) ^ j) +
        16 * (priceConst winC * Crude.sigmaConst .d2) * K5 * (2 : ℝ) ^ j) := by
    intro j hj
    rw [π.mean_add, π.mean_scale, π.mean_scale]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hocc j hj) (by positivity))
      (mul_le_mul_of_nonneg_left (hsig j hj) (by positivity))).trans (le_of_eq ?_)
    dsimp only [M]
    field_simp
  refine (Finset.sum_le_sum hj).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · refine (mul_le_mul_of_nonneg_left (sum_scales_down (ς := ς) (by linarith))
      (by positivity)).trans (le_of_eq ?_)
    ring
  · refine (mul_le_mul_of_nonneg_left (sum_scales_up (ς := ς) (ζ := ζ) (R := R) (by linarith))
      (by positivity)).trans (le_of_eq ?_)
    rw [← ht]
    ring

end SquareTJ.CrudeAngle
