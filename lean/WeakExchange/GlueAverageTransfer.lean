-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageArea
import Mathlib

/-! # From the joint energy to the two one-sided prices -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open JointState GluePrice

variable {d : Dim} {L q : ℕ} [NeZero L] {R w J m p ε : ℝ}

/-- Price of a single sample before taking the translation mean. -/
def jointPrice (R μ : ℝ) (I Y : Region d L) (f g : Wave d L) (F G : ℝ) :=
  surfaceEnergy d R μ I f + surfaceEnergy d R μ Y g + F + G +
    bulkError R μ I Y +
    (exchangeDensity d.toNat / (2*d.toReal) *
      ((boundary d L I).card + ((boundary d L Y).card:ℝ))) / R^d.toNat

/-- Eliminate the assembled state with no restriction on the dimension
of the auxiliary space. -/
lemma of_trial (hL : IsEvenTorusSize L) (hJ : 0 < J) (hR : R = polaronR d (4/J))
    {I Y : Region d L} {f g : Wave d L} {F G : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ξ : TJConf (Sites d L) → H} (hn : nsq Ξ = 1)
    (hc : surfaceEnergy d R (R^2*m) Finset.univ Ξ ≤ jointPrice R (R^2*m) I Y f g F G) :
    -pL d J m L * vol d R (Finset.univ : Region d L) ≤ jointPrice R (R^2*m) I Y f g F G :=
  (pressure_floor hL hJ hR m Ξ hn).trans hc

lemma vol_mono (hR : 0 < R) (Y : Region d L) :
    vol d R Y ≤ vol d R (Finset.univ : Region d L) :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ _)))
    (by positivity)

/-- After translation the only volume missed is the layer. Its density
is the sum of the pressure and the finite-sea defect. -/
theorem draw_bound (hL : 4 ≤ L) (hR : 0 < R) (hε : 0 ≤ ε)
    {I Y : Region d L} (hd : Disjoint I Y) {f g : Wave d L} (hn : nsq g = 1)
    {μ : ℝ} (hg : surfaceEnergy d R μ Finset.univ g ≤
      (-p + ε) * vol d R (Finset.univ : Region d L))
    {F G : Sites d L → ℝ}
    (hj : ∀ t, -p * vol d R (Finset.univ : Region d L) ≤
      jointPrice R μ I Y f (shift t g) (F t) (G t)) :
    let ν := Outside.unifSiteLaw d L
    (-p) * vol d R I ≤ surfaceEnergy d R μ I f + ν.mean F + ν.mean G +
      (p + seaBulkDefect d L R μ) * vol d R (layer I Y) +
      boundaryPrice R I + cutPrice R Y + ε * vol d R (Finset.univ : Region d L) := by
  intro ν
  have h := ν.mean_le (fun t _ => hj t)
  unfold jointPrice at h
  simp only [Law.mean_add,Law.mean_const] at h
  have he := translation_average hL hR hn hg Y
  have hv := congrArg (p * ·) (volume_split R hd)
  have hb : bulkError R μ I Y = seaBulkDefect d L R μ * vol d R (layer I Y) := by
    rw [bulkError, vol, mul_div_assoc]
  have hc : exchangeDensity d.toNat / (2*d.toReal) *
      ((boundary d L I).card + ((boundary d L Y).card:ℝ)) / R^d.toNat =
      boundaryPrice R I + boundaryPrice R Y := by rw [mul_add,add_div]; rfl
  rw [hb,hc] at h
  unfold ν at h ⊢
  linarith only [h,he,hv,mul_le_mul_of_nonneg_left (vol_mono hR Y) hε]

def bondBudget (d : Dim) :=
  (exchangeDensity d.toNat / (2*d.toReal) + 1/2) * bondCoeff d

/-- The tolerance for each of the pressure and the sea defect. -/
def tolerance (d : Dim) (w : ℝ) := 1 / (4 * shellCoeff d * w^2)

lemma tolerance_pos (d : Dim) (hw : 0 < w) : 0 < tolerance d w := by
  have := shellCoeff_pos d
  unfold tolerance
  positivity

lemma errors {A D X Y b : ℝ} (hw : 0 < w) (hR : 0 < R)
    (hbig : 2*bondBudget d*w ≤ R) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hD : D ≤ shellCoeff d * w * A)
    (hX : X ≤ bondCoeff d / R * A) (hY : Y ≤ bondCoeff d / R * A)
    (hb : b ≤ tolerance d w + tolerance d w) :
    b * D + exchangeDensity d.toNat / (2*d.toReal) * X + (1/2) * Y ≤ (1/w) * A := by
  have ht := tolerance_pos d hw
  have hus := Sec1.dim_toReal_pos d
  have hχ := Sec1.exchangeDensity_pos d
  have hsh := shellCoeff_pos d
  have hlu := (mul_le_mul_of_nonneg_right hb hd).trans
    (mul_le_mul_of_nonneg_left hD (add_nonneg ht.le ht.le))
  have hcost : (tolerance d w + tolerance d w) * (shellCoeff d * w * A) =
      (1/(2*w))*A := by
    unfold tolerance
    field_simp
    ring
  have hc : bondBudget d / R ≤ 1 / (2*w) := by
    rw [div_le_div_iff₀ hR (by positivity)]
    linarith only [hbig]
  have htot := mul_le_mul_of_nonneg_right hc ha
  unfold bondBudget at htot
  rw [mul_div_assoc, mul_assoc] at htot
  have hsum : 1/w * A = 1/(2*w)*A + 1/(2*w)*A := by ring
  rw [hsum]
  linarith only [hlu.trans_eq hcost,htot,
    mul_le_mul_of_nonneg_left hX (by positivity :
      0 ≤ exchangeDensity d.toNat / (2*d.toReal)),hY]

/-- Assemble the two average side bounds and the remaining area charge
without increasing the coefficients on the empty or bad fraction. -/
lemma side_sum {a a' C₁ Cw νe νb F G : ℝ} {E γ : Sites d L → ℝ}
    {O : Region d L} (hw : 0 < w) (hR : 0 < R) (hc : a + a' + 1 ≤ C₁)
    (hF : F ≤ ∑ z ∈ surfaceCubes d q O,
      (a/w * ((q:ℝ)/R)^(d.toNat-1) + C₁/((q:ℝ)/R) * E z +
        Cw/((q:ℝ)/R) * min (γ z) (((q:ℝ)/R)^d.toNat)))
    (hG : G ≤ (a'/w + C₁*νe + Cw*νb) * area q R O) :
    F + G + 1/w * area q R O ≤
      ∑ z ∈ surfaceCubes d q O, glueCost d ((q:ℝ)/R) w C₁ Cw νe νb E γ z := by
  have ht := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hw.le)
    (area_nonneg q hR O)
  simp only [glueCost, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, area] at *
  simp only [add_div] at ht
  linarith only [ht,hF,hG]

lemma change_pressure {C₁ Cw νe νb δ p' ξ : ℝ} {E γ : Sites d L → ℝ}
    {O : Region d L} {π : Law (Region d L)} {f : Wave d L}
    (hR : 0 < R) (hξ : 0 ≤ ξ) (hp : p ≤ p' + ξ)
    (he : ε + ξ ≤ δ)
    (h : GlueComparison q R w m p ε C₁ Cw νe νb O π f E γ) :
    GlueComparison q R w m p' δ C₁ Cw νe νb O π f E γ := by
  have h0 : 0 ≤ π.mean (vol d R) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (π.nonnegative i) (by unfold vol; positivity)
  have h1 := (π.mean_le fun I _ => vol_mono hR I).trans_eq (π.mean_const _)
  unfold GlueComparison at *
  dsimp only at h ⊢
  refine le_trans (sub_le_sub ?_ le_rfl) h
  linarith only [mul_le_mul_of_nonneg_right hp h0, mul_le_mul_of_nonneg_left h1 hξ,
    mul_le_mul_of_nonneg_right he (volume_pos d L hR).le]

end WeakExchange.GlueAverage
