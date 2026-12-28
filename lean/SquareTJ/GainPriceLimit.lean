-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainMeshSum
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardPlane (alpha0)

def limitMark (A : ℝ) := 24 * (8*(1+A)+3)

def limitBill (A d l s T e j : ℝ) : Bill :=
  ⟨e, j, 8*l^2*e, d^3*l*T, limitMark A * (d*s*T), d^3*s*l*T, d*s*l*T⟩

def priceConstant (A C : ℝ) := A + (35+36*C)*(1+A) + 2*C*(limitMark A + 2) + 8

variable {A C d l s κ e j I T : ℝ}

lemma price_pos (ha : 0 ≤ A) (hc : 0 ≤ C) : 0 < priceConstant A C := by
  unfold priceConstant limitMark
  positivity

lemma limit_mark_ok (ha : 0 ≤ A) (hl : 0 < l) (hls : l ≤ d*s)
    (ht : 0 ≤ T) (he : e ≤ (1+A)*T) :
    24/l * (8*l^2*e + d*s*l*T + 2*(d*s*l*T)) ≤ limitMark A * (d*s*T) := by
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ 8*l^2 by positivity)) le_rfl)
      le_rfl) (show 0 ≤ 24/l by positivity)) ?_
  unfold limitMark
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hls (show 0 ≤ (1+A)*T by positivity)]

private lemma limit_jump (hd : 0 < d) (hd1 : d ≤ 1) (hl : 0 < l)
    (hk : 0 ≤ κ) (hk1 : κ ≤ d^2) (he : 0 ≤ e) (hj : 0 ≤ j) :
    e + alpha0 * ((1+d)*j + (1+d⁻¹)*κ^2/l^2 * (8*l^2*e)) ≤
      (1+17*d) * (e + alpha0*j) := by
  have hk' : κ ≤ d := hk1.trans (by nlinarith)
  have h1 : (1+d⁻¹)*κ^2/l^2 * (8*l^2*e) ≤ 16*d*e := by
    calc _ ≤ (1+d⁻¹)*d^2/l^2 * (8*l^2*e) := by gcongr
      _ = 8*(1+d)*d*e := by field_simp; ring
      _ ≤ 16*d*e := by nlinarith only [mul_le_mul_of_nonneg_right hd1 (show 0 ≤ d*e by positivity)]
  unfold alpha0
  linarith only [h1,mul_nonneg hd.le he,mul_nonneg hd.le hj]

private lemma limit_remainder (hd : 0 < d) (hd1 : d ≤ 1) (hs : 0 < s)
    (hls : l ≤ d*s) (ht : 0 ≤ T) :
    (1+1/d) * (4/s^2) * (d*s*l*T) ≤ 8*d*T := by
  calc _ ≤ (1+1/d) * (4/s^2) * (d*s*(d*s)*T) := by gcongr
    _ = 4*(1+d)*d*T := by field_simp; ring
    _ ≤ 8*d*T := by linarith only [mul_le_mul_of_nonneg_right hd1 (show 0 ≤ d*T by positivity)]

private lemma price_expand (hd : 0 < d) (hd1 : d ≤ 1) (hc : 0 ≤ C) (ha : 0 ≤ A)
    (ht : 0 ≤ T) {H : ℝ} (hp : 0 ≤ H) (hI : I ≤ T) (hh : H ≤ I + A*d*T) :
    (1+d)*((1+C*d)*((1+17*d)*H) + C*d*(T+limitMark A*T) + C*d*T) + 8*d*T ≤
      I + priceConstant A C*d*T := by
  have hm : 0 ≤ limitMark A := by unfold limitMark; positivity
  have hH : H ≤ (1+A)*T := by
    linarith only [hh,hI,mul_le_mul_of_nonneg_right hd1 (show 0 ≤ A*T by positivity)]
  have ht1 : (1+d)*(1+C*d)*(1+17*d) ≤ 1+(35+36*C)*d := by
    have h2 := pow_le_of_le_one hd.le hd1 (show 2 ≠ 0 by decide)
    have h3 := pow_le_of_le_one hd.le hd1 (show 3 ≠ 0 by decide)
    linarith only [h2,mul_le_mul_of_nonneg_left h2 hc,mul_le_mul_of_nonneg_left h3 hc]
  have ht2 := mul_le_mul_of_nonneg_right ht1 hp
  have ht3 := mul_le_mul_of_nonneg_left hH (show 0 ≤ (35+36*C)*d by positivity)
  have ht4 := mul_le_mul_of_nonneg_right hd1 (show 0 ≤ C*d*(limitMark A+2)*T by positivity)
  unfold priceConstant
  linarith only [hh,ht2,ht3,ht4]

theorem cost_limit (hd : 0 < d) (hd1 : d ≤ 1) (hc : 0 ≤ C) (ha : 0 ≤ A)
    (hl : 0 < l) (hs : 0 < s) (hls : l ≤ d*s) (hk : 0 ≤ κ) (hk1 : κ ≤ d^2)
    (ht : 0 ≤ T) (he : 0 ≤ e) (hj : 0 ≤ j) (hI : I ≤ T) (hh : e + alpha0*j ≤ I + A*d*T) :
    (limitBill A d l s T e j).cost C d (weakWeight d l) (markWeight d s) κ l s ≤
      I + priceConstant A C*d*T := by
  have hp : 0 ≤ e + alpha0*j := by unfold alpha0; positivity
  refine le_trans ?_ (price_expand hd hd1 hc ha ht hp hI hh)
  unfold Bill.cost limitBill
  dsimp only
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (limit_jump hd hd1 hl hk hk1 he hj) (by positivity))
    (le_of_eq ?_)) (le_of_eq ?_)) (by positivity)) (limit_remainder hd hd1 hs hls ht)
  · unfold weakWeight markWeight
    field_simp
  · field_simp

end SquareTJ.Large31
