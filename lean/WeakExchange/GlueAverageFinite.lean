-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageTransfer
import Mathlib

/-! # The finite-volume conclusion of Section 14 -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open CellSurface JointState GluePrice

variable {d : Dim} {L q p l : ℕ} [NeZero L] {R w J m ε : ℝ}

def firstPrice (q : ℕ) (R w a C₁ Cw : ℝ) (O : Region d L) (E γ : Sites d L → ℝ) :=
  let s := (q:ℝ)/R
  ∑ z ∈ surfaceCubes d q O,
    (a/w * s^(d.toNat-1) + C₁/s * E z + Cw/s * min (γ z) (s^d.toNat))

def secondPrice (q : ℕ) (R w a' C₁ Cw νe νb : ℝ) (O : Region d L) :=
  (a'/w + C₁*νe + Cw*νb) * area q R O

def avg (hq : 2 ≤ q) (F : Draw d L q p l → Sites d L → ℝ) :=
  (draws d L hq p l).mean fun z => (Outside.unifSiteLaw d L).mean (F z)

lemma mean_errors (hq : 2 ≤ q) (hp : CellParams L p l) (hd : q ∣ L) (hL : 2*q < L)
    (hR : 1 ≤ R) (hw : 4 ≤ w) (hl : (l:ℝ) ≤ R) (hs : 1000*w ≤ (q:ℝ)/R)
    (hbig : 2*bondBudget d*w ≤ R) {b : ℝ} (hb : b ≤ tolerance d w + tolerance d w)
    {S : Region d L} (hS : S ⊆ corners d L q) :
    let O := S.biUnion (cube q)
    let ρ := draws d L hq p l
    let T := gap R w
    b * ρ.mean (fun z => vol d R (layer (left O z) (right T O z))) +
    ρ.mean (fun z => boundaryPrice R (left O z)) +
    ρ.mean (fun z => cutPrice R (right T O z)) ≤ 1/w * area q R O := by
  intro O ρ T
  obtain ⟨h₁,h₂,h₃⟩ := mean_bounds hq hp hd hL hR hw hl hs hS
  have hr : 0 < R := by linarith
  have he := errors (by linarith : 0 < w) hr hbig (area_nonneg q hr O)
    (Finset.sum_nonneg fun i _ => mul_nonneg (ρ.nonnegative i) (by unfold vol; positivity))
    h₁ h₂ h₃ hb
  rw [← Law.mean_scale, ← Law.mean_scale (a := 1/2)] at he
  have hboundary (I : Region d L) : boundaryPrice R I =
      exchangeDensity d.toNat / (2*d.toReal) * ((boundary d L I).card / R^d.toNat) :=
    mul_div_assoc _ _ _
  have hcut (Y : Region d L) : cutPrice R Y = 1/2 * ((boundary d L Y).card / R^d.toNat) :=
    by unfold cutPrice; ring
  simp only [hboundary,hcut]
  exact he

set_option maxHeartbeats 700000 in
/-- Section 14 after estimating the two side charges. The comparison may
use a different trial for every partition pair and reference translation. -/
theorem finite_glue (hq : 2 ≤ q) (hp : CellParams L p l) (hd : q ∣ L) (hL : 2*q < L)
    (hR : 1 ≤ R) (hw : 4 ≤ w) (hl : (l:ℝ) ≤ R) (hs : 1000*w ≤ (q:ℝ)/R)
    (hbig : 2*bondBudget d*w ≤ R) (hε : 0 ≤ ε) {P μ : ℝ}
    (hP : P ≤ tolerance d w) (hsea : seaBulkDefect d L R μ ≤ tolerance d w)
    {S : Region d L} (hS : S ⊆ corners d L q) {f g : Wave d L}
    (hn : nsq g = 1) (hg : surfaceEnergy d R μ Finset.univ g ≤
      (-P + ε) * vol d R (Finset.univ : Region d L))
    {a a' C₁ Cw νe νb : ℝ} {E γ : Sites d L → ℝ} (hc : a + a' + 1 ≤ C₁)
    {F G : Draw d L q p l → Sites d L → ℝ}
    (hF : avg hq F ≤ firstPrice q R w a C₁ Cw (S.biUnion (cube q)) E γ)
    (hG : avg hq G ≤ secondPrice q R w a' C₁ Cw νe νb (S.biUnion (cube q)))
    (hj : ∀ z : Draw d L q p l, 0 < (draws d L hq p l).weight z → ∀ t,
      let O := S.biUnion (cube q)
      (-P) * vol d R (Finset.univ : Region d L) ≤
        jointPrice R μ (left O z) (right (gap R w) O z) f (shift t g) (F z t) (G z t)) :
    let O := S.biUnion (cube q)
    GlueComparison q R w μ P ε C₁ Cw νe νb O (Exterior.law hq p l O) f E γ := by
  intro O
  let ρ := draws d L hq p l
  have hr : 0 < R := by linarith
  have hw' : 0 < w := by linarith
  have ht := (gap_bounds hR hw hl hs).1
  have H := ρ.mean_le fun z hz => draw_bound (by omega : 4 ≤ L) hr hε
    (disjoint hp (by omega : 2*l ≤ gap R w + 1) O z) hn hg (hj z hz)
  simp only [Law.mean_add,Law.mean_scale,Law.mean_const] at H
  have he := mean_errors hq hp hd hL hR hw hl hs hbig (add_le_add hP hsea) hS
  have hu := side_sum (q := q) (O := O) (E := E) (γ := γ) (νe := νe) (νb := νb)
    (Cw := Cw) hw' hr hc hF hG
  unfold GlueComparison
  dsimp only
  rw [← mean_left hq p l O (vol d R), ← mean_left hq p l O (fun I => surfaceEnergy d R μ I f)]
  unfold avg at hu
  unfold ρ at H
  linarith only [H,he,hu]

end WeakExchange.GlueAverage
