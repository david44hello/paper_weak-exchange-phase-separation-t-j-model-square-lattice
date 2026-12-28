-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Grid
public import HubbardCoexistence.Phys.CubeTrial.Exterior
public import HubbardCoexistence.Phys.Exclusion
import Mathlib

/-! # Local kinetic, occupation and singlet energies on the torus -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface

variable {d : Dim} {L : ℕ} [NeZero L]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Oriented nearest-neighbor pairs whose two sites belong to Y. -/
def bonds (d : Dim) (L : ℕ) [NeZero L] (Y : Finset (Sites d L)) :
    Finset (Sites d L × Sites d L) :=
  (Y ×ˢ Y).filter fun e => (torusGraph d.toNat L).Adj e.1 e.2

/-- Edge boundary, counted once with initial site in Y. -/
def boundary (d : Dim) (L : ℕ) [NeZero L] (Y : Finset (Sites d L)) :
    Finset (Sites d L × Sites d L) :=
  (Y ×ˢ Yᶜ).filter fun e => (torusGraph d.toNat L).Adj e.1 e.2

def kinetic (d : Dim) {L : ℕ} [NeZero L] (Y : Finset (Sites d L))
    (f : TJConf (Sites d L) → H) : ℝ :=
  ∑ e ∈ bonds d L Y, ordCost (stdSign _) e.1 e.2 f

def singlets (d : Dim) {L : ℕ} [NeZero L] (Y : Finset (Sites d L))
    (f : TJConf (Sites d L) → H) : ℝ :=
  (∑ e ∈ bonds d L Y, qf (singletMat e.1 e.2) f) / 2

def occupation (d : Dim) {L : ℕ} [NeZero L] (Y : Finset (Sites d L))
    (f : TJConf (Sites d L) → H) : ℝ :=
  ∑ ξ, ((holes ξ ∩ Y).card : ℝ) * ‖f ξ‖ ^ 2

/-- Section 2 energy in rescaled units, including the local volume term. -/
def localGrand (d : Dim) {L : ℕ} [NeZero L] (R m : ℝ) (Y : Finset (Sites d L))
    (f : TJConf (Sites d L) → H) : ℝ :=
  R ^ 2 * kinetic d Y f + exchangeDensity d.toNat * Y.card / R ^ d.toNat * nsq f -
    singlets d Y f / R ^ d.toNat - m * occupation d Y f

/-- Section 7 counts the undoped background by internal bonds. -/
def surfaceEnergy (d : Dim) {L : ℕ} [NeZero L] (R m : ℝ) (Y : Finset (Sites d L))
    (f : TJConf (Sites d L) → H) : ℝ :=
  R ^ 2 * kinetic d Y f - m * occupation d Y f +
    (exchangeDensity d.toNat / d.toReal * ((bonds d L Y).card / (2:ℝ)) * nsq f -
      singlets d Y f) / R ^ d.toNat

lemma kinetic_univ (d : Dim) (f : TJConf (Sites d L) → H) :
    kinetic d Finset.univ f = kin (stdSign _) (torusGraph d.toNat L) f := by
  rw [kinetic, bonds, Finset.sum_filter, Finset.sum_product]
  rfl

lemma singlets_univ (d : Dim) (f : TJConf (Sites d L) → H) :
    singlets d Finset.univ f = qf (exchangeMat (torusGraph d.toNat L)) f := by
  rw [singlets, bonds, Finset.sum_filter, Finset.sum_product, Compare.qf_exchangeMat]
  rw [one_div, div_eq_inv_mul]

omit [InnerProductSpace ℝ H] in
lemma occupation_univ {h : ℕ} {f : TJConf (Sites d L) → H}
    (hf : SuppOn (fun ξ => (holes ξ).card = h) f) :
    occupation d Finset.univ f = h * nsq f := by
  rw [occupation, nsq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  by_cases he : (holes ξ).card = h
  · simp [he]
  · simp [hf ξ he]

end WeakExchange
