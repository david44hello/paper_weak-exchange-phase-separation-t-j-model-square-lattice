-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyCosts
import Mathlib

/-! # The finite reading law and the actual Section 11 energy -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney Reading
open scoped ComplexConjugate

variable {d : Dim} {L : ℕ} [NeZero L]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]


abbrev State (d : Dim) (L : ℕ) (κ : Type) [Fintype κ] :=
  TJConf (Sites d L) → EuclideanSpace ℂ κ

section Energy
variable (I : Region d L) (c : Sites d L → ι) (A : Finset ι)
    (Y : Region d L) (ς ζ R : ℝ) (kc : ℕ)


def singleQ (ψ : State d L κ) : ℝ :=
  (∑ e ∈ nearSurfaceBonds d L I Y (4 * ζ * R),
    total A ψ (fun X g ω => tex c A I ς kc X g ω e.1 e.2)) +
  (∑ e ∈ boundaryBondsIn d L I Y, edge c A ψ e.1 e.2) +
    occupation d (crudeLayer d I Y (5 * ζ * R)) ψ / R ^ 2

/-- Per draw, the sum over exactly the available exchange readings. -/
def qOn (τ : ℝ) (P : Finset (Region d L)) (ψ : State d L κ) : ℝ :=
  ∑ s : ReadOutcome d L τ P, singleQ I c A Y ς ζ R kc (readWave d τ P s ψ)

def singleAngle (ψ : State d L κ) : ℝ :=
  ∑ e ∈ bonds d L (crudeLayer d I (thicken d 1 Y) (4 * ζ * R + 1)),
    total A ψ (fun X g ω => angle c A I ς kc X g ω e.1 e.2)

omit [Fintype ι] in
lemma singleQ_nonneg (ψ : State d L κ) : 0 ≤ singleQ I c A Y ς ζ R kc ψ :=
  add_nonneg (add_nonneg
    (Finset.sum_nonneg fun _ _ => total_nn _ _ _ fun _ _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => edge_nn ..))
    (div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (sq_nonneg _))

omit [Fintype ι] in
lemma qOn_nonneg (τ : ℝ) (P : Finset (Region d L)) (ψ : State d L κ) :
    0 ≤ qOn I c A Y ς ζ R kc τ P ψ :=
  Finset.sum_nonneg fun _ _ => singleQ_nonneg ..

lemma sector_zero (X : Region d L) : sector 0 X = 0 := by
  funext x σ
  by_cases hx : x ∈ X <;> simp [sector, amp, hx, holeVec]

lemma field_zero (X : Region d L) (ω : Labels d L A) : field c A X 0 ω = 0 := by
  funext x
  ext j σ
  simp [field,extSpinorVec,partAmpl_zero]

omit [Fintype ι] [DecidableEq ι] in
lemma total_zero (T : Region d L → Sector d L → Labels d L A → ℝ)
    (ht : ∀ X ω, T X 0 ω = 0) : total A (0 : State d L κ) T = 0 := by
  have hr (r : κ) : (fun η => (0 : State d L κ) η r) = 0 := rfl
  simp only [total, hr, sector_zero, ht, integral_zero, Finset.sum_const_zero]

lemma singleAngle_zero : singleAngle I c A Y ς ζ R kc (0 : State d L κ) = 0 := by
  refine Finset.sum_eq_zero fun e _ => total_zero _ _ fun X ω => ?_
  simp [angle, field_zero, avgOp]

lemma edge_zero (x y : Sites d L) : edge c A (0 : State d L κ) x y = 0 := by
  unfold edge
  split
  · refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun X _ => ?_
    have h : amp (stdSign _).sgn (holeVec (fun η => (0 : State d L κ) η r)) X = 0 :=
      sector_zero X
    dsimp only
    rw [h]
    simp [sqn, partAmpl_zero, tensorSpinAt]
  · rfl

lemma singleQ_zero : singleQ I c A Y ς ζ R kc (0 : State d L κ) = 0 := by
  have ht (x y : Sites d L) :
      total A (0 : State d L κ) (fun X g ω => tex c A I ς kc X g ω x y) = 0 := by
    refine total_zero _ _ fun X ω => ?_
    simp [tex, field_zero, textureGM, textureG, avgOp, matActSpinor]
  simp [singleQ, ht, edge_zero, occupation]

end Energy

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (I : Ω → Region d L)
    (c : Ω → Sites d L → ι) (A : Ω → Finset ι) (P : Ω → Finset (Region d L))
    (Y : Region d L) (ς ζ R : ℝ) (kc : ℕ) (τ : ℝ) (ψ : State d L κ)

/-- The exact partial-label observables in the seven slots used by Proposition 11.1. -/
def fields {Rd : Type} (I : Ω → Region d L) (c : Ω → Sites d L → ι) (A : Ω → Finset ι)
    (ς : ℝ) (kc : ℕ) (f : Ω → Rd → State d L κ) : CrudeFields d L Ω Rd where
  texBond a s x y := total (A a) (f a s) fun X g ω => tex (c a) (A a) (I a) ς kc X g ω x y
  edgeBond a s := edge (c a) (A a) (f a s)
  whitneyBond a s x y := total (A a) (f a s) fun X g ω => whit (c a) (A a) (I a) ς kc X g ω x y
  angleBond a s x y := total (A a) (f a s) fun X g ω => angle (c a) (A a) (I a) ς kc X g ω x y
  freeCost a s x y := total (A a) (f a s) fun X g ω => free (c a) (A a) X g ω x y
  markCost a s x := total (A a) (f a s) fun X g ω => marked (c a) (A a) X g ω x
  wallCost a s x y := total (A a) (f a s) fun X g ω => allowed (c a) (A a) X g ω x y

theorem crudeQ_eq (a : Ω) :
    crudeQ d I Y ζ R (fields I c A ς kc (paddedRead τ P ψ)) (paddedRead τ P ψ) a =
      qOn (I a) (c a) (A a) Y ς ζ R kc τ (P a) ψ := by
  unfold crudeQ
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact paddedRead_sum τ P ψ a (singleQ (I a) (c a) (A a) Y ς ζ R kc)
    (singleQ_zero ..)

/-- The remaining Lemma 10.2 estimate, using ordinary (unpadded) exchange
readings and the enlarged bond set including outgoing bonds. -/
def AngleMean (π : Law Ω) (I : Ω → Region d L) (c : Ω → Sites d L → ι)
    (A : Ω → Finset ι) (P : Ω → Finset (Region d L))
    (Y : Region d L) (Cang ς ζ s R : ℝ) (kc l : ℕ) (τ : ℝ) (ψ : State d L κ) : Prop :=
  let Ystar := thicken d (ζ * R) Y
  let k := kinetic d Ystar ψ +
    (1 + readBondConst d 1 τ) * (occupation d Ystar ψ / (l:ℝ) ^ (2*d.toNat))
  π.mean (fun a => ∑ t : ReadOutcome d L τ (P a),
    singleAngle (I a) (c a) (A a) Y ς ζ R kc (readWave d τ (P a) t ψ)) ≤
      Cang / s * (ζ * k + Real.log R / (R * (l:ℝ)) *
        (occupation d Ystar ψ / (l:ℝ) ^ d.toNat + (l:ℝ)^2 * k))

end WeakExchange.CrudeApply
