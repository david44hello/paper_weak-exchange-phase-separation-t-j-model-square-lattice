-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Truncate
public import HubbardTexture.Body.TorQ
import Mathlib

/-!
# Boundary cost of a cutoff at fixed R

Only the limit in L is needed here. The error counts every site where
the multiplier can differ from 1, so the estimate is uniform in its
profile and in translations of the frame.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Pair
open HubbardCoexistence HubbardFerro HubbardTexture
open scoped Matrix ComplexOrder

variable {d : Dim} {L : ℕ} [NeZero L] (p : Pair d L)

def linkCost (W : Window) (x y : Sites d L) :=
  ∑ k, p.bondForm W x y (p.deltaColumn x y k)

lemma link_nonneg (W : Window) (x y : Sites d L) :
    0 ≤ p.linkCost W x y :=
  Finset.sum_nonneg fun k _ => (mul_nonneg W.elliptic.le
    (sq2_nonneg (p.deltaColumn x y k))).trans (p.bond_bounds W x y _).1

lemma link_le (W : Window) (x y : Sites d L) : p.linkCost W x y ≤ 4 := by
  let row (z : Sites d L) (k : Orb d L) := fun i => p.F (z,i) k
  have hrow (z : Sites d L) : ∑ k, sq2 (row z k) ≤ 1 :=
    (p.row_identity z).le.trans (p.row_mass z)
  have hdiff (k : Orb d L) : sq2 (p.deltaColumn x y k) ≤
      2 * sq2 (row y k) + 2 * sq2 (row x k) := by
    unfold sq2
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold deltaColumn row
    nlinarith [norm_sub_le (p.F (y,i) k) (p.F (x,i) k),
      norm_nonneg (p.F (y,i) k - p.F (x,i) k),
      sq_nonneg (‖p.F (y,i) k‖ - ‖p.F (x,i) k‖)]
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun k _ => (p.bond_bounds W x y _).2.trans (hdiff k))).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith [hrow x, hrow y]

variable (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1)
    (S : Finset (Sites d L)) (hs : ∀ x, x ∉ S → u x = 1)

lemma truncate_row {x : Sites d L} (hx : u x = 1) (i : Fin 2) (k : Orb d L) :
    (p.truncate u hu).F (x,i) k = p.F (x,i) k := by
  simp [truncate, multiplier, Matrix.diagonal_mul, hx]

lemma truncate_line {x : Sites d L} (hx : u x = 1) :
    (p.truncate u hu).line x = p.line x := by
  simp [line, siteP, truncate, hx]

lemma truncate_link {x y : Sites d L} (hx : u x = 1) (hy : u y = 1) (W : Window) :
    (p.truncate u hu).linkCost W x y = p.linkCost W x y := by
  have he (k : Orb d L) : (p.truncate u hu).deltaColumn x y k = p.deltaColumn x y k := by
    funext i
    simp only [deltaColumn, truncate_row p u hu hx, truncate_row p u hu hy]
  simp only [linkCost, bondForm, truncate_line p u hu hx, truncate_line p u hu hy, he]

include hs in
lemma shifted_cost_cut (W : Window) {R : ℝ} (hr : 0 < R) (a : Fin d.toNat)
    (t : ℕ) (ht : 1 ≤ t) :
    (p.truncate u hu).shifted Finset.univ R ((p.truncate u hu).bondForm W) a t ≤
      p.shifted Finset.univ R (p.bondForm W) a t + 8 * R ^ 2 * S.card := by
  let v : Sites d L := Pi.single a (t : ZMod L)
  let e := fun x => if x ∈ S then (4:ℝ) else 0
  have he (x) : 0 ≤ e x := by unfold e; split <;> norm_num
  have hpoint (x) : (p.truncate u hu).linkCost W x (x+v) ≤
      p.linkCost W x (x+v) + e x + e (x+v) := by
    have hn := p.link_nonneg W x (x+v)
    have hl := (p.truncate u hu).link_le W x (x+v)
    by_cases hx : x ∈ S
    · have hh : e x = 4 := ite_eq_left hx
      linarith [he (x+v)]
    by_cases hy : x + v ∈ S
    · have hh : e (x+v) = 4 := ite_eq_left hy
      linarith [he x]
    rw [p.truncate_link u hu (hs x hx) (hs _ hy)]
    linarith [he x, he (x+v)]
  have hs' := Finset.sum_le_sum (s := Finset.univ) fun x _ => hpoint x
  have ht' : ∑ x, e (x+v) = ∑ x, e x := Equiv.sum_comp (Equiv.addRight v) e
  have he' : ∑ x, e x = (S.card : ℝ) * 4 := by
    unfold e
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ht', he'] at hs'
  have hsq : (R / t) ^ 2 ≤ R ^ 2 := by
    exact pow_le_pow_left₀ (by positivity)
      (div_le_self hr.le (by exact_mod_cast ht : (1 : ℝ) ≤ t)) _
  simp only [shifted, Finset.mem_univ, ite_true]
  change (R / t)^2 * (∑ x, (p.truncate u hu).linkCost W x (x+v)) ≤
    (R / t)^2 * (∑ x, p.linkCost W x (x+v)) + _
  linarith only [mul_le_mul_of_nonneg_left hs' (sq_nonneg (R / t)),
    mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg S.card)]

include hs in
theorem qbar_cut (W : Window) {R : ℝ} (hr : 0 < R) :
    (p.truncate u hu).qbar W R Finset.univ ≤ p.qbar W R Finset.univ +
      d.toNat * (8 * R ^ 2 * S.card) := by
  let A := 8 * R ^ 2 * S.card
  have he (a : Fin d.toNat) :
      HubbardFerro.scaleAvg W.n W.s ((p.truncate u hu).shifted Finset.univ R
        ((p.truncate u hu).bondForm W) a) ≤
      HubbardFerro.scaleAvg W.n W.s (p.shifted Finset.univ R (p.bondForm W) a) + A := by
    let f := p.shifted Finset.univ R (p.bondForm W) a
    have hb := HubbardTexture.scaleAvg_affine W.n W.s W.blocks W.first f 1 A
    simp only [one_mul] at hb
    refine le_trans ?_ (le_of_eq hb)
    apply HubbardTexture.scaleAvg_mono
    intro t ht _
    exact p.shifted_cost_cut u hu S hs W hr a t (W.first.trans ht)
  have hh := Finset.sum_le_sum (s := Finset.univ) fun a _ => he a
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hh
  exact hh

end WeakExchange.Pair
