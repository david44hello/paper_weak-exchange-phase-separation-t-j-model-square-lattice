-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAveragePressure
public import WeakExchange.Outside
public import HubbardCoexistence.Phys.TorusBox
public import HubbardCoexistence.Phys.Tensor.JoinTJ
public import HubbardCoexistence.Phys.Plaquette
import Mathlib

/-! # Gauge-correct translations of the reference wave -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open TorusBox Absorb
variable {d : Dim} {L : ℕ} [NeZero L]

section Relabel
variable {V : Type} [Fintype V] [DecidableEq V] (e : V ≃ V)

def sign (e : V ≃ V) : TJConf V → ℝ :=
  (holeSign_gauge (stdSign V) (comapSign e (stdSign V))).choose

lemma sign_sq (η : TJConf V) : (sign e η)^2 = 1 := by
  rw [sq]
  exact (holeSign_gauge (stdSign V) (comapSign e (stdSign V))).choose_spec.1 η

def pull (e : V ≃ V) (g : TJConf V → ℝ) (η : TJConf V) :=
  sign e η * g (pushConf e η)

lemma pull_sq (g : TJConf V → ℝ) (η : TJConf V) :
    ‖pull e g η‖^2 = ‖g (pushConf e η)‖^2 := by
  simp only [pull, Real.norm_eq_abs, sq_abs, mul_pow, sign_sq, one_mul]

lemma pull_ord (g : TJConf V → ℝ) (x y : V) :
    ordCost (stdSign _) x y (pull e g) = ordCost (stdSign _) (e x) (e y) g := by
  unfold ordCost
  conv_rhs => rw [← (pushConf e).sum_comp]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [pushConf_apply, pushConf_swapAt, holeSign_pushConf, pull_sq]
  split_ifs with hx hy
  · rfl
  · have he : holeSign (comapSign e (stdSign V)) x y η =
        sign e (swapAt x y η) * sign e η * holeSign (stdSign V) x y η :=
      (holeSign_gauge (stdSign V) (comapSign e (stdSign V))).choose_spec.2.2 _ _ _ hx hy
    have hc : pull e g (swapAt x y η) - holeSign (stdSign V) x y η • pull e g η =
        sign e (swapAt x y η) * (g (pushConf e (swapAt x y η)) -
          holeSign (comapSign e (stdSign V)) x y η • g (pushConf e η)) := by
      rw [he,smul_eq_mul,smul_eq_mul,pull,pull]
      linear_combination sign e η * holeSign (stdSign V) x y η *
        g (pushConf e η) * sign_sq e (swapAt x y η)
    rw [hc, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs, sign_sq, one_mul]
  · rfl

lemma pull_singlet (g : TJConf V → ℝ) (x y : V) :
    qf (singletMat x y) (pull e g) = qf (singletMat (e x) (e y)) g := by
  rw [Tensor.qf_singletMat, Tensor.qf_singletMat]
  conv_rhs => rw [← (pushConf e).sum_comp]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [pushConf_apply, pushConf_swapAt]
  split_ifs with h
  · have hs : sign e (swapAt x y η) = sign e η :=
      (holeSign_gauge (stdSign V) (comapSign e (stdSign V))).choose_spec.2.1 _ _
        (Compare.holes_swapAt_occ h.1 h.2)
    rw [pull, pull, hs, ← mul_sub, mul_pow, sign_sq, one_mul]
  · rfl

lemma pull_occ (g : TJConf V → ℝ) (x : V) :
    siteOccupation x (pull e g) = siteOccupation (e x) g := by
  unfold siteOccupation
  conv_rhs => rw [← (pushConf e).sum_comp]
  simp only [pushConf_apply, pull_sq]

end Relabel

/-- The wave at sites x reads the old wave at t+x. The gauge is constant
on each fixed hole set, so it preserves the exchange observables. -/
def shift (t : Sites d L) (g : Wave d L) : Wave d L := pull (Equiv.addLeft t) g

lemma shift_nsq (t : Sites d L) (g : Wave d L) : nsq (shift t g) = nsq g := by
  simp only [nsq,shift,pull_sq]
  exact (pushConf (Equiv.addLeft t)).sum_comp (fun η => ‖g η‖^2)

lemma shift_sector {h : ℕ} {g : Wave d L} (hg : sector d L h g) (t : Sites d L) :
    sector d L h (shift t g) := by
  intro η hη
  unfold shift pull
  rw [hg _ (by simpa only [holes_pushConf, Finset.card_map] using hη), mul_zero]

def outgoing (d : Dim) {L : ℕ} [NeZero L] (x : Sites d L) (f : Sites d L → Sites d L → ℝ) :=
  ∑ y, if (torusGraph d.toNat L).Adj x y then f x y else 0

lemma outgoing_shift (t x : Sites d L) (f : Sites d L → Sites d L → ℝ) :
    outgoing d x (fun a b => f (t+a) (t+b)) = outgoing d (t+x) f := by
  unfold outgoing
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft t)]
  simp only [Equiv.coe_addLeft, Plaquette.adj_add_iff]

/-- All outgoing bonds at one site, including those across a cut. -/
def site (R μ : ℝ) (g : Wave d L) (x : Sites d L) :=
  R^2 * outgoing d x (fun a b => ordCost (stdSign _) a b g) - μ * siteOccupation x g +
  (exchangeDensity d.toNat * nsq g -
    outgoing d x (fun a b => qf (singletMat a b) g) / 2) / R^d.toNat

lemma site_shift (R μ : ℝ) (g : Wave d L) (x t : Sites d L) :
    site R μ (shift t g) x = site R μ g (t+x) := by
  simp only [site, shift_nsq]
  simp only [shift, pull_ord, pull_singlet, pull_occ, Equiv.coe_addLeft]
  rw [outgoing_shift t x (fun a b => ordCost (stdSign _) a b g),
    outgoing_shift t x (fun a b => qf (singletMat a b) g)]

lemma mean_translate (x : Sites d L) (f : Sites d L → ℝ) :
    (Outside.unifSiteLaw d L).mean (fun t => f (t+x)) = (∑ t, f t) / torusSites d L := by
  simp only [Law.mean, Outside.unifSiteLaw, ← Finset.mul_sum]
  rw [show (∑ t, f (t+x)) = ∑ t, f t from Equiv.sum_comp (Equiv.addRight x) f]
  ring

end WeakExchange.GlueAverage
