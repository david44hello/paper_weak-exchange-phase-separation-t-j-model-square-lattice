-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Prop61FrameCore
import Mathlib

/-!
# Averaging over the draws and the translations of the reference (`SquareTJ.Prop61FrameMean`)

`finite_core` turns a joined trial for every draw and every signed translation of the reference
into the lower bound for the mean interior energy, up to the two mean charges and an area term.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.CellSurface
open WeakExchange.GlueAverage WeakExchange.Absorb WeakExchange.GluePrice
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

local instance instDecidableEqSitesFrameMean {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L]

lemma ordCost_translate_eq_shift (a x y : Sites .d2 L) (g : Wave .d2 L) :
    ordCost (stdSign (Sites .d2 L)) x y (translateWave a g) =
      ordCost (stdSign (Sites .d2 L)) x y (shift a g) := by
  refine (ordCost_translateWave a x y g).trans ?_
  refine Eq.trans ?_ (pull_ord (Equiv.addLeft a) g x y).symm
  simp only [Equiv.coe_addLeft, add_comm a]
  rfl

lemma surfaceEnergy_translate_eq_shift (R μ : ℝ) (Y : Region .d2 L) (a : Sites .d2 L)
    (g : Wave .d2 L) :
    surfaceEnergy .d2 R μ Y (translateWave a g) = surfaceEnergy .d2 R μ Y (shift a g) := by
  have hk : kinetic .d2 Y (translateWave a g) = kinetic .d2 Y (shift a g) :=
    Finset.sum_congr rfl fun e _ => ordCost_translate_eq_shift a e.1 e.2 g
  have ho : occupation .d2 Y (translateWave a g) = occupation .d2 Y (shift a g) := by
    rw [← sum_siteOccupation_eq, ← sum_siteOccupation_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine (siteOccupation_translateWave a x g).trans ?_
    refine Eq.trans ?_ (pull_occ (Equiv.addLeft a) g x).symm
    rw [Equiv.coe_addLeft, add_comm]
    rfl
  have hs : singlets .d2 Y (translateWave a g) = singlets .d2 Y (shift a g) := by
    unfold singlets
    refine congrArg (· / 2) (Finset.sum_congr rfl fun e _ => ?_)
    refine (GlueRef2D.qf_singletMat_translateWave a e.1 e.2 g).trans ?_
    refine Eq.trans ?_ (pull_singlet (Equiv.addLeft a) g e.1 e.2).symm
    simp only [Equiv.coe_addLeft, add_comm a]
  have hn : nsq (translateWave a g) = nsq (shift a g) :=
    (nsq_translateWave a g).trans (shift_nsq a g).symm
  unfold surfaceEnergy
  rw [hk, ho, hs, hn]

/-- Coefficient of the area term from the layer and the cut bonds. -/
def errCoeff : ℝ := 4 * shellCoeff .d2 + 1

lemma errCoeff_pos : 0 < errCoeff := by
  have := shellCoeff_pos .d2
  unfold errCoeff; positivity

lemma gap_of_width {R : ℝ} (hR : 0 < R) (T : ℕ) : gap R ((T : ℝ) / (10 * R)) = T := by
  unfold gap
  have h : 10 * ((T : ℝ) / (10 * R)) * R = T := by field_simp
  rw [h, Nat.ceil_natCast]

set_option maxHeartbeats 800000 in
/-- Layer, boundary and cut terms in the mean over the draws. -/
lemma mean_error {q p l T : ℕ} {R w b : ℝ} (hq : 2 ≤ q) (hp : CellParams L p l) (hd : q ∣ L)
    (hL : 2 * q < L) (hR : 1 ≤ R) (hw : 4 ≤ w) (hl : (l : ℝ) ≤ R) (hs : 1100 * w ≤ (q : ℝ) / R)
    (hbig : 2 * bondBudget .d2 * w ≤ R) (hT : 10 * w * R ≤ (T : ℝ)) (hT' : (T : ℝ) ≤ 11 * w * R)
    (hb : b ≤ 2 / w ^ 2) {S : Region .d2 L} (hS : S ⊆ corners .d2 L q) :
    let O := S.biUnion (cube q)
    let ρ := draws .d2 L hq p l
    b * ρ.mean (fun z => vol .d2 R (layer (left O z) (right T O z))) +
        ρ.mean (fun z => boundaryPrice R (left O z)) +
        ρ.mean (fun z => cutPrice R (right T O z)) ≤ errCoeff / w * area q R O := by
  intro O ρ
  have hr : 0 < R := by linarith
  have hw0 : 0 < w := by linarith
  let w' : ℝ := (T : ℝ) / (10 * R)
  have hw1 : w ≤ w' := by rw [le_div_iff₀ (by positivity)]; linarith
  have hw2 : w' ≤ 11 / 10 * w := by rw [div_le_iff₀ (by positivity)]; linarith
  have hgap : gap R w' = T := gap_of_width hr T
  obtain ⟨h₁, h₂, h₃⟩ := mean_bounds hq hp hd hL hR (hw.trans hw1) hl
    (by linarith : 1000 * w' ≤ (q : ℝ) / R) hS
  rw [hgap] at h₁ h₃
  have hA : 0 ≤ area q R O := area_nonneg q hr O
  have hsh := shellCoeff_pos .d2
  have hvol : b * ρ.mean (fun z => vol .d2 R (layer (left O z) (right T O z))) ≤
      3 * shellCoeff .d2 / w * area q R O := by
    refine (mul_le_mul hb h₁ (Finset.sum_nonneg fun i _ =>
      mul_nonneg (ρ.nonnegative i) (by unfold vol; positivity)) (by positivity)).trans ?_
    have h4 : 2 / w ^ 2 * (shellCoeff .d2 * w' * area q R O) ≤
        2 / w ^ 2 * (shellCoeff .d2 * (11 / 10 * w) * area q R O) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw2 hsh.le) hA) (by positivity)
    refine h4.trans ?_
    have h5 : 2 / w ^ 2 * (shellCoeff .d2 * (11 / 10 * w) * area q R O) =
        (11 / 5) * shellCoeff .d2 / w * area q R O := by field_simp; ring
    rw [h5]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hw0.le) hA
  have hχ := Sec1.exchangeDensity_pos .d2
  have hdr := Sec1.dim_toReal_pos .d2
  have hbd : ρ.mean (fun z => boundaryPrice R (left O z)) =
      exchangeDensity Dim.d2.toNat / (2 * Dim.d2.toReal) *
        ρ.mean (fun z => ((boundary .d2 L (left O z)).card : ℝ) / R ^ Dim.d2.toNat) := by
    rw [← Law.mean_scale]
    exact congrArg ρ.mean (funext fun z => mul_div_assoc _ _ _)
  have hct : ρ.mean (fun z => cutPrice R (right T O z)) =
      1 / 2 * ρ.mean (fun z => ((boundary .d2 L (right T O z)).card : ℝ) / R ^ Dim.d2.toNat) := by
    rw [← Law.mean_scale]
    exact congrArg ρ.mean (funext fun z => by unfold cutPrice; ring)
  have hB : ρ.mean (fun z => boundaryPrice R (left O z)) +
      ρ.mean (fun z => cutPrice R (right T O z)) ≤ 1 / w * area q R O := by
    rw [hbd, hct]
    have h6 := mul_le_mul_of_nonneg_left h₂
      (by positivity : 0 ≤ exchangeDensity Dim.d2.toNat / (2 * Dim.d2.toReal))
    have h7 := mul_le_mul_of_nonneg_left h₃ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h8 : exchangeDensity Dim.d2.toNat / (2 * Dim.d2.toReal) *
        (bondCoeff .d2 / R * area q R O) + 1 / 2 * (bondCoeff .d2 / R * area q R O) =
        bondBudget .d2 / R * area q R O := by unfold bondBudget; ring
    have h9 : bondBudget .d2 / R ≤ 1 / w := by
      rw [div_le_div_iff₀ hr hw0]
      have h0 : 0 ≤ bondBudget .d2 := by
        have := bondCoeff (.d2)
        unfold bondBudget bondCoeff; positivity
      nlinarith [mul_nonneg h0 hw0.le]
    linarith [mul_le_mul_of_nonneg_right h9 hA]
  have h10 : errCoeff / w * area q R O =
      3 * shellCoeff .d2 / w * area q R O + 1 / w * area q R O +
        shellCoeff .d2 / w * area q R O := by unfold errCoeff; ring
  have h11 : 0 ≤ shellCoeff .d2 / w * area q R O := by positivity
  rw [h10]
  linarith

set_option maxHeartbeats 800000 in
/-- **The averaged comparison** with a joined trial for every draw and every translation. -/
theorem finite_core {q p l T : ℕ} {R w P ε μ : ℝ} (hq : 2 ≤ q) (hp : CellParams L p l)
    (hd : q ∣ L) (hL : 2 * q < L) (hR : 1 ≤ R) (hw : 4 ≤ w) (hl : (l : ℝ) ≤ R)
    (hs : 1100 * w ≤ (q : ℝ) / R) (hbig : 2 * bondBudget .d2 * w ≤ R)
    (hT : 10 * w * R ≤ (T : ℝ)) (hT' : (T : ℝ) ≤ 11 * w * R) (hTl : 2 * l ≤ T + 1)
    (hε : 0 ≤ ε) (hP : P ≤ 1 / w ^ 2) (hsea : seaBulkDefect .d2 L R μ ≤ 1 / w ^ 2)
    {S : Region .d2 L} (hS : S ⊆ corners .d2 L q) {f g : Wave .d2 L} (hn : nsq g = 1)
    (hg : surfaceEnergy .d2 R μ Finset.univ g ≤ (-P + ε) * vol .d2 R (Finset.univ : Region .d2 L))
    {F : Draw .d2 L q p l → ℝ} {G : Draw .d2 L q p l → Sites .d2 L → ℝ}
    (hj : ∀ z : Draw .d2 L q p l, 0 < (draws .d2 L hq p l).weight z → ∀ a,
      (-P) * vol .d2 R (Finset.univ : Region .d2 L) ≤
        jointPrice R μ (left (S.biUnion (cube q)) z) (right T (S.biUnion (cube q)) z) f
          (translateWave a g) (F z) (G z a)) :
    let O := S.biUnion (cube q)
    let ρ := draws .d2 L hq p l
    (-P) * (Exterior.law hq p l O).mean (vol .d2 R) -
        ε * vol .d2 R (Finset.univ : Region .d2 L) -
        ρ.mean F - ρ.mean (fun z => (Outside.unifSiteLaw .d2 L).mean (G z)) -
        errCoeff / w * area q R O ≤
      (Exterior.law hq p l O).mean (fun I => surfaceEnergy .d2 R μ I f) := by
  intro O ρ
  have hr : 0 < R := by linarith
  have H := ρ.mean_le fun z hz => draw_bound (F := fun _ => F z) (by omega : 4 ≤ L) hr hε
    (disjoint hp hTl O z) hn hg (fun a => by
      have h := hj z hz a
      unfold jointPrice at h ⊢
      rwa [surfaceEnergy_translate_eq_shift] at h)
  simp only [Law.mean_add, Law.mean_scale, Law.mean_const] at H
  have hsum : P + seaBulkDefect .d2 L R μ ≤ 2 / w ^ 2 := by
    have : (2 : ℝ) / w ^ 2 = 1 / w ^ 2 + 1 / w ^ 2 := by ring
    linarith
  have he := mean_error hq hp hd hL hR hw hl hs hbig hT hT' hsum hS
  dsimp only at he
  rw [← mean_left hq p l O (vol .d2 R), ← mean_left hq p l O (fun I => surfaceEnergy .d2 R μ I f)]
  linarith only [H, he]

end SquareTJ.Prop61Frame
