-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyCap
import Mathlib

/-! # The expected cube price and the Section 13 hot criterion -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney WeakExchange.Geometry Reading
open scoped ComplexConjugate

variable {d : Dim} {L kc l : ℕ} [NeZero L] {ς : ℝ} {I : Region d L}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]


/-- Separate the subthreshold budget from the excess kinetic energy
before paying for the hot event. -/
lemma scalar_cap {s w C ε C₂ D K n : ℝ} (hs : 0 < s) (hw : 1 ≤ w)
    (hc : 0 ≤ C) (he : 0 ≤ ε) (hew : ε ≤ 1/w)
    (h₂ : 0 ≤ C₂) (hd : 0 ≤ D)
    (hn : n ≤ 27 * (K + D * s^3)) :
    (C / s) * ε * (K + n) ≤
      C * (28*C₂ + 27*D) / w * s^2 + 28*C / s * max (K - C₂*s^3) 0 := by
  let E := max (K - C₂*s^3) 0
  have he' : ε ≤ 1 := hew.trans (one_div_le_one_div_of_le zero_lt_one hw |>.trans
    (by norm_num))
  have he₀ : 0 ≤ E := le_max_right _ _
  have hk : K + n ≤ (28*C₂ + 27*D) * s^3 + 28*E := by
    have hk' : K - C₂*s^3 ≤ E := le_max_left _ _
    linarith
  calc
    _ ≤ (C / s) * ε * ((28*C₂ + 27*D) * s^3 + 28*E) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ ≤ (C / s) * (1/w) * ((28*C₂ + 27*D) * s^3) + (C / s) * 1 * (28*E) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hew (by positivity)) (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' (by positivity))
          (by positivity))
    _ = _ := by
      have hw' : 0 < w := by linarith
      change _ = _ + 28*C/s*E
      field_simp

variable {m q h : ℕ} {M w C₂ : ℝ}
variable {w₃ : Fin Dim.d3.toNat → Fin q → ℝ} {R ζ τ Cang : ℝ} {z : Sites .d3 L}
    {G : PlaneGrid Dim.d3.toNat L} {O : Region .d3 L} {ψ : State .d3 L κ}

def price (hp : ValidCellParams L m l) (O : Region .d3 L) (z : Sites .d3 L)
    (ς ζ R τ : ℝ) (ψ : State .d3 L κ) (a : Sample .d3 L q m l) : ℝ :=
  R ^ 2 * qOn (inside O a) (boxAt hp a.2) (boxes O a) (cube q z) ς ζ R
        (dyadicCutoff ς ζ R) τ (boxes O a) ψ

lemma price_nn (hp : ValidCellParams L m l) (a : Sample .d3 L q m l) :
    0 ≤ price hp O z ς ζ R τ ψ a :=
  mul_nonneg (sq_nonneg _) (qOn_nonneg ..)

def budget (M Cang ς R τ C₂ w : ℝ) (q : ℕ) (z : Sites .d3 L) (ψ : State .d3 L κ) : ℝ :=
  let s := (q:ℝ)/R
  let C := crudeConst .d3 (constants .d3 (geoConst .d3 M) Cang τ) ς
  C * (28*C₂ + 27*occC .d3) / w * s^2 +
    28*C / s * max (R^2 * kinetic .d3 (enlarged .d3 L q z) ψ - C₂*s^3) 0

/-- The first exterior contributes a term of order s₁²/w plus the local
positive part in Section 13.3. No occupation bound is a premise. -/
theorem snapped_cap
    (hp : ValidCellParams L m l)
    (hgap : G.HasMinGap h) (hqh : q ≤ 2*h) (hlq : 8*l ≤ q) (hO : G.IsBoxUnion O)
    (hw : IsBoundedShiftLaw Dim.d3.toNat q M w₃)
    (ha : 0 ≤ Cang) (hτ : 0 < τ)
    (hq : 0 < q) (hqL : q ∣ L) (hz : z ∈ corners .d3 L q)
    (hς : 0 < ς) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1) (hzq : ζ * R ≤ (q:ℝ))
    (hR : 3 ≤ R) (hl : 5 ≤ l) (hcut : 1 ≤ ς * ζ * R)
    (hd : 2 ^ dyadicCutoff ς ζ R ∣ L)
    (hlR : sigmaRadius .d3 * (l:ℝ) + 2 ≤ 1/2 * ζ * R)
    (hL : 96 * (3*l) + 8*l + 6 < L)
    (hocc : occR .d3 ≤ R) (hs : 1 ≤ (q:ℝ)/R) (hu : nsq ψ = 1)
    (h₂ : 0 ≤ C₂) (hw' : 1 ≤ w)
    (he : ζ + (1 + readBondConst .d3 1 τ) * crudeErr .d3 R l ≤ 1 / w)
    (hang : AngleMean (draw L m l hw) (inside O) (fun a => boxAt hp a.2)
      (boxes O) (boxes O) (cube q z) Cang ς ζ ((q:ℝ)/R) R (dyadicCutoff ς ζ R) l τ ψ) :
    (draw L m l hw).mean (price hp O z ς ζ R τ ψ) ≤ budget M Cang ς R τ C₂ w q z ψ := by
  have h := snapped_gridCube hp hgap hqh hlq hO hw ha hτ hq hqL hz hς hpath
    hζ hζ' hzq hR hl hcut hd hlR hL hang
  have hg := (cell_law (by linarith : 0 < R) hq (Nat.le_of_dvd (NeZero.pos L) hqL)
    hp hgap hqh hlq hO hw).C_geo_nonneg
  have hc := crudeConst_pos .d3 (constants_valid .d3 hg ha τ) hς
  have hn := occupation_enlarged (by omega : 3 ≤ L) hq hqL hz hocc hs ψ
  rw [hu,mul_one,show Dim.d3.toNat = 3 by rfl,show (3:ℝ)^3 = 27 by norm_num] at hn
  have hr := readBondConst_nonneg .d3 zero_lt_one τ
  have herr := crudeErr_nonneg .d3 (by linarith : 1 ≤ R) l
  exact h.trans (scalar_cap (by linarith : 0 < (q:ℝ)/R) hw' hc.le (by positivity)
    he h₂ (occC_pos .d3).le hn)

/-- Pay the price of flagging a hot cube, retaining the truncation of the
other cost. Neither independence nor a pointwise estimate on q is used. -/
theorem hot_event {Ω : Type} [Fintype Ω] (π : Law Ω) {Q B : Ω → ℝ} {s D : ℝ}
    (hq : ∀ a, 0 ≤ Q a) (hb : ∀ a, 0 ≤ B a) (h : π.mean Q ≤ D) :
    π.mean (fun a => if s^2 < Q a + B a then s^2 else 0) ≤
      D + π.mean (fun a => min (B a) (s^2)) := by
  refine le_trans ?_ (add_le_add h (le_refl _))
  rw [← π.mean_add]
  refine π.mean_le fun a _ => ?_
  split
  · rename_i hhot
    rw [← min_add_add_left]
    exact le_min hhot.le (le_add_of_nonneg_left (hq _))
  · exact add_nonneg (hq _) (le_min (hb _) (sq_nonneg _))

theorem snapped_hot
    (hp : ValidCellParams L m l)
    (hgap : G.HasMinGap h) (hqh : q ≤ 2*h) (hlq : 8*l ≤ q) (hO : G.IsBoxUnion O)
    (hw : IsBoundedShiftLaw Dim.d3.toNat q M w₃)
    (ha : 0 ≤ Cang) (hτ : 0 < τ)
    (hq : 0 < q) (hqL : q ∣ L) (hz : z ∈ corners .d3 L q)
    (hς : 0 < ς) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1) (hzq : ζ * R ≤ (q:ℝ))
    (hR : 3 ≤ R) (hl : 5 ≤ l) (hcut : 1 ≤ ς * ζ * R)
    (hd : 2 ^ dyadicCutoff ς ζ R ∣ L)
    (hlR : sigmaRadius .d3 * (l:ℝ) + 2 ≤ 1/2 * ζ * R)
    (hL : 96 * (3*l) + 8*l + 6 < L)
    (hocc : occR .d3 ≤ R) (hs : 1 ≤ (q:ℝ)/R) (hu : nsq ψ = 1)
    (h₂ : 0 ≤ C₂) (hw' : 1 ≤ w)
    (he : ζ + (1 + readBondConst .d3 1 τ) * crudeErr .d3 R l ≤ 1 / w)
    (hang : AngleMean (draw L m l hw) (inside O) (fun a => boxAt hp a.2)
      (boxes O) (boxes O) (cube q z) Cang ς ζ ((q:ℝ)/R) R (dyadicCutoff ς ζ R) l τ ψ)
    (B : Sample .d3 L q m l → ℝ) (hb : ∀ a, 0 ≤ B a) :
    let s := (q:ℝ)/R
    let Q := price (q := q) hp O z ς ζ R τ ψ
    (draw L m l hw).mean (fun a => if s^2 < Q a + B a then s^2 else 0) ≤
      budget M Cang ς R τ C₂ w q z ψ + (draw L m l hw).mean (fun a => min (B a) (s^2)) :=
  hot_event _ (price_nn hp) hb (snapped_cap hp hgap hqh hlq hO hw ha hτ hq hqL hz hς
    hpath hζ hζ' hzq hR hl hcut hd hlR hL hocc hs hu h₂ hw' he hang)

end WeakExchange.CrudeApply
