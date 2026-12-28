-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PeriodColumns
import Mathlib

/-! # Comparison of lifted bond energies at the two reference coefficients -/

@[expose] public section
noncomputable section
namespace WeakExchange.Period
open HubbardCoexistence HubbardFerro HubbardSurface Tails ShiftBounds
open HubbardTexture (sq2)
open scoped Matrix

variable {d : Dim} {L : ℕ} [NeZero L] {W : Window}

/-- Contribution of a single column to the periodic energy, before the rescaling by R². -/
def columnBond (p : Pair d L) (W : Window) (j : Orb d L) (a : Fin d.toNat) (s : ℕ) : ℝ :=
  1 / (s:ℝ)^2 * ∑ x, p.bondForm W x (x + Pi.single a (s:ZMod L))
    (p.deltaColumn x (x + Pi.single a (s:ZMod L)) j)

lemma columnBond_sum (p : Pair d L) (R : ℝ) (W : Window) (a : Fin d.toNat) (s : ℕ) :
    R^2 * ∑ j, columnBond p W j a s =
      p.shifted Finset.univ R (p.bondForm W) a s := by
  simp only [columnBond,← Finset.mul_sum,Pair.shifted,Finset.mem_univ,↓reduceIte]
  rw [Finset.sum_comm,div_pow,← mul_assoc,mul_one_div]

lemma qbar_columns (p : Pair d L) (R : ℝ) (W : Window) :
    p.qbar W R Finset.univ =
      R^2 * ∑ j, ∑ a, scaleAvg W.n W.s (columnBond p W j a) := by
  rw [Pair.qbar,Finset.sum_comm (s := (Finset.univ : Finset (Orb d L))),Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← avg_sum,← scaleAvg_const_mul]
  exact congrArg (scaleAvg W.n W.s) (funext fun s => (columnBond_sum p R W a s).symm)

lemma raise_alpha (p : Pair d L) (x y : Sites d L) (v : Spinor) {α : ℝ} (h : α ≤ W.α) :
    α * sq2 v + (1-α)/2 * (sq2 (p.line x *ᵥ v) + sq2 (p.line y *ᵥ v)) ≤
    W.α * sq2 v + (1-W.α)/2 * (sq2 (p.line x *ᵥ v) + sq2 (p.line y *ᵥ v)) := by
  have ht := mul_nonneg (sub_nonneg.mpr h)
    (add_nonneg (sub_nonneg.mpr (p.line_contracts x v)) (sub_nonneg.mpr (p.line_contracts y v)))
  linarith

lemma reference_d3 (p : Pair .d3 L) (h : 0.653 ≤ W.α) (x y : Sites .d3 L) (v : Spinor) :
    HubbardTexture.formP (p.siteP x) v + HubbardTexture.formP (p.siteP y) v ≤
      2 * p.bondForm W x y v := by
  have hr := raise_alpha p x y v h
  simp only [Pair.line,reduceCtorEq,↓reduceIte] at hr
  simp only [Pair.bondForm,Pair.line,reduceCtorEq,false_and,↓reduceIte,
    HubbardTexture.formP,HubbardTexture.alpha0,HubbardTexture.theta0]
  linarith only [hr]

lemma reference_d2 (p : Pair .d2 L) (h : 0.466 ≤ W.α) (x y : Sites .d2 L) (v : Spinor) :
    HubbardPlane.formXY W.δ (rankOneProj (p.χ x)) (rankOneProj (p.χ y)) v ≤
      p.bondForm W x y v := by
  have hr := raise_alpha p x y v h
  simp only [Pair.line,↓reduceIte] at hr
  simp only [HubbardPlane.formXY,Pair.bondForm,Pair.line,true_and,↓reduceIte,
    HubbardPlane.alpha0,HubbardPlane.theta0]
  split
  · rename_i he
    rw [ite_eq_right (not_lt.mpr he)]
    change 0.466 * sq2 v + 0.534/2 *
      (sq2 (rankOneProj (p.χ x) *ᵥ v) + sq2 (rankOneProj (p.χ y) *ᵥ v)) ≤ _
    linarith only [hr]
  · rename_i he
    rw [ite_eq_left (lt_of_not_ge he)]
    exact le_rfl

lemma shift_d3 {p : Pair .d3 L} {t : Sites .d3 L} (h : buffered p t W.stop)
    (hα : 0.653 ≤ W.α) (j : Orb .d3 L) (a : Fin Dim.d3.toNat) {s : ℕ} (hs : s < W.stop) :
    HubbardTexture.latQ (fun z : Lattice .d3 => if z ∈ liftSet t p.Ω then rankOneProj (liftSpin p t z) else 0)
      (spinColumn p t j) a s ≤ columnBond p W j a s := by
  have hs' : (s:ℝ) ≤ W.stop := Nat.cast_le.mpr hs.le
  let P := fun z : Lattice .d3 => if z ∈ liftSet t p.Ω then rankOneProj (liftSpin p t z) else 0
  let f := fun z : Lattice .d3 =>
    let y := z + (Pi.single a (s:ℤ) : Lattice .d3)
    let v := spinColumn p t j y - spinColumn p t j z
    HubbardTexture.formP (P z) v + HubbardTexture.formP (P y) v
  change 1 / (2*(s:ℝ)^2) * (∑' z, f z) ≤ _
  unfold columnBond
  rw [bond_sum h a hs' f (by
    intro z hz hy
    simp [f,spinColumn_off _ _ _ _ hy,spinColumn_off _ _ _ _ hz,
      HubbardTexture.formP,HubbardTexture.sq2])]
  dsimp only [f,P]
  have he : 1/(s:ℝ)^2 = 1/(2*(s:ℝ)^2)*2 := by ring
  rw [he,mul_assoc,Finset.mul_sum _ _ (2:ℝ)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
  have ht := proj_shift h x a hs'
  dsimp only at ht
  rw [ht,spinColumn_shift h x a hs',spinColumn_on]
  have hp : (if liftSite t x ∈ liftSet t p.Ω then rankOneProj (liftSpin p t (liftSite t x))
      else 0) = p.siteP x := by simp [Pair.siteP,liftSpin]
  rw [hp]
  exact reference_d3 p hα _ _ _

lemma shift_d2 {p : Pair .d2 L} {t : Sites .d2 L} (h : buffered p t W.stop)
    (hα : 0.466 ≤ W.α) (j : Orb .d2 L) (a : Fin Dim.d2.toNat) {s : ℕ} (hs : s < W.stop) :
    HubbardPlane.latQ W.δ (fun z => rankOneProj (liftSpin p t z))
      (spinColumn p t j) a s ≤ columnBond p W j a s := by
  have hs' : (s:ℝ) ≤ W.stop := Nat.cast_le.mpr hs.le
  let f := fun z : Lattice .d2 =>
    let y := z + (Pi.single a (s:ℤ) : Lattice .d2)
    HubbardPlane.formXY W.δ (rankOneProj (liftSpin p t z)) (rankOneProj (liftSpin p t y))
      (spinColumn p t j y - spinColumn p t j z)
  change 1 / (s:ℝ)^2 * (∑' z, f z) ≤ _
  unfold columnBond
  rw [bond_sum h a hs' f (by
    intro z hz hy
    simp [f,spinColumn_off _ _ _ _ hy,spinColumn_off _ _ _ _ hz,
      HubbardPlane.formXY,HubbardPlane.sq2])]
  dsimp only [f]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
  rw [spinColumn_shift h x a hs',spinColumn_on]
  simp only [liftSpin,fold_step,fold_lift]
  exact reference_d2 p hα _ _ _

end WeakExchange.Period
