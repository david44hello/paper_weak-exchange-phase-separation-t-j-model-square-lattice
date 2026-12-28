-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SecondCrude
public import WeakExchange.GlueAverageLocal
public import WeakExchange.GlueAverageMarginal
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.SecondCrude

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open Crude Whitney Reading WeakExchange.Geometry CrudeApply
open GlueAverage CellSurface

variable {d : Dim} {L m q l h T : ℕ} [NeZero L] {M R w C Cang ς ζ τ : ℝ}

/-- The second marginal keeps the common shift and the second partition.
The unused primary partition integrates to one even for a box-dependent cost. -/
def sample (a : Draw d L q m l) : Sample d L q m l := (a.1.1, a.2)

lemma mean_sample (hq : 2 ≤ q) (F : Sample d L q m l → ℝ) :
    (draws d L hq m l).mean (fun a => F (sample a)) =
      (draw L m l (quarticIsBoundedShiftLaw d.toNat hq)).mean F := by
  rw [draws, draw, Law.mean_withUniform, Law.mean_withUniform, Law.mean_withUniform]
  simp only [sample, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by positivity : (Fintype.card (PartSample d.toNat L m l):ℝ) ≠ 0)]

lemma commute {α β : Type} [Fintype α] [Fintype β]
    (π : Law α) (ν : Law β) (F : α → β → ℝ) :
    π.mean (fun a => ν.mean (F a)) = ν.mean (fun t => π.mean (fun a => F a t)) := by
  simp only [Law.mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma avg_sample (hq : 2 ≤ q) (F : Sample d L q m l → Sites d L → ℝ) :
    avg hq (fun a => F (sample a)) =
      (Outside.unifSiteLaw d L).mean (fun t =>
        (draw L m l (quarticIsBoundedShiftLaw d.toNat hq)).mean (fun a => F a t)) := by
  rw [avg, commute]
  exact congrArg (Outside.unifSiteLaw d L).mean
    (funext fun t => mean_sample hq (fun a => F a t))

/-- The real and one-coordinate complex waves pay the same local price. -/
lemma enlarged_embed (hR : 0 < R) (hq : 0 < q) (hd : q ∣ L) (hC : 0 ≤ C)
    {g : Wave d L}
    (hg : ∀ t, R^2 * kinetic d Finset.univ (shift t g) + occupation d Finset.univ (shift t g) ≤
      C * vol d R (Finset.univ : Region d L))
    {z : Sites d L} (hz : z ∈ corners d L q) :
    (Outside.unifSiteLaw d L).mean (fun t =>
      R^2 * kinetic d (enlarged d L q z) (embed (shift t g)) +
        occupation d (enlarged d L q z) (embed (shift t g))) ≤
      C * 3^d.toNat * ((q:ℝ)/R)^d.toNat := by
  have he (t : Sites d L) := embed_same (enlarged d L q z) (shift t g)
  simp only [fun t => (he t).kinetic_eq (Finset.Subset.refl _),
    fun t => (he t).occupation_eq (Finset.Subset.refl _)]
  exact enlarged_budget hR hq hd hC hg hz

/-- The only volume factor is that of the enlarged cube. -/
def stripConstant (M Cang ς C : ℝ) := coefficient M Cang ς * (C * 3^3)

lemma scalar {s D e : ℝ} (hs : 0 < s) (hD : 0 ≤ D) (hC : 0 ≤ C) (he : e ≤ 1/w) :
    D / s * e * (C * 3^3 * s^3) ≤ D * (C * 3^3) / w * s^2 := by
  calc
    _ = D * (C * 3^3) * s^2 * e := by field_simp
    _ ≤ D * (C * 3^3) * s^2 * (1/w) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

variable {G : PlaneGrid Dim.d3.toNat L} {O : Region .d3 L}
    {p : Fin Dim.d3.toNat → Fin q → ℝ} {z : Sites .d3 L} {g : Wave .d3 L}

/-- The second-side charge for a translated reference. Its exchange reading
and label families are both the actual snapped exterior boxes. -/
def charge (hp : ValidCellParams L m l) (T : ℕ) (O : Region .d3 L) (z : Sites .d3 L)
    (ς ζ R τ : ℝ) (g : Wave .d3 L) (a : Sample .d3 L q m l) (t : Sites .d3 L) :=
  price hp (outerSet T O) z ς ζ R τ (embed (shift t g)) a

/-- Translation pays for the full local kinetic energy and occupation.
No truncation or pointwise estimate for a translated cube is needed. -/
theorem translated (hp : ValidCellParams L m l)
    (hgap : G.HasMinGap h) (hqh : q ≤ 2*h) (hlT : l ≤ T) (hTq : 16*T ≤ q)
    (hO : G.IsBoxUnion O) (hw : IsBoundedShiftLaw Dim.d3.toNat q M p)
    (ha : 0 ≤ Cang) (hτ : 0 < τ)
    (hq : 0 < q) (hqL : q ∣ L) (hz : z ∈ corners .d3 L q)
    (hς : 0 < ς) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1) (hzq : ζ * R ≤ (q:ℝ))
    (hR : 3 ≤ R) (hl : 5 ≤ l) (hcut : 1 ≤ ς * ζ * R)
    (hd : 2 ^ dyadicCutoff ς ζ R ∣ L)
    (hlR : sigmaRadius .d3 * (l:ℝ) + 2 ≤ 1/2 * ζ * R)
    (hL : 96 * (3*l) + 8*l + 6 < L)
    (he : errorTerm ζ R τ l ≤ 1/w) (hC : 0 ≤ C)
    (hg : ∀ t, R^2 * kinetic .d3 Finset.univ (shift t g) +
      occupation .d3 Finset.univ (shift t g) ≤ C * vol .d3 R (Finset.univ : Region .d3 L))
    (hang : ∀ t : Sites .d3 L, CrudeApply.AngleMean (draw L m l hw) (inside (outerSet T O))
      (fun a => boxAt hp a.2) (boxes (outerSet T O)) (boxes (outerSet T O))
      (cube q z) Cang ς ζ ((q:ℝ)/R) R (dyadicCutoff ς ζ R) l τ (embed (shift t g))) :
    (Outside.unifSiteLaw .d3 L).mean (fun t =>
      (draw L m l hw).mean (fun a => charge hp T O z ς ζ R τ g a t)) ≤
        stripConstant M Cang ς C / w * ((q:ℝ)/R)^2 := by
  have hR' : 0 < R := by linarith
  have hs := div_pos (Nat.cast_pos.mpr hq : (0:ℝ) < q) hR'
  have hgeo := (second_law hp hq (Nat.le_of_dvd (NeZero.pos L) hqL) hgap hqh hlT hTq
    hO hw hR').C_geo_nonneg
  have hc : 0 < coefficient M Cang ς :=
    crudeConst_pos .d3 (constants_valid .d3 hgeo ha 0) hς
  have herr : 0 ≤ errorTerm ζ R τ l := by
    have := readBondConst_nonneg .d3 zero_lt_one τ
    have := crudeErr_nonneg .d3 (by linarith : 1 ≤ R) l
    unfold errorTerm
    positivity
  have ht (t : Sites .d3 L) := grid_cube hp hgap hqh hlT hTq hO hw ha hτ hq hqL hz
    hς hpath hζ hζ' hzq hR hl hcut hd hlR hL (hang t)
  refine ((Outside.unifSiteLaw .d3 L).mean_le (fun t _ => ht t)).trans ?_
  rw [Law.mean_scale]
  exact (mul_le_mul_of_nonneg_left (enlarged_embed hR' hq hqL hC hg hz)
    (mul_nonneg (div_nonneg hc.le hs.le) herr)).trans (scalar hs hc.le hC he)

end WeakExchange.SecondCrude
