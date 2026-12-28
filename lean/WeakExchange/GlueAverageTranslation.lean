-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageShift
import Mathlib

/-! # Averaging the second energy, including the cut bonds -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open Absorb
variable {d : Dim} {L : ℕ} [NeZero L] {R μ : ℝ}

def boundaryPrice (R : ℝ) (Y : Region d L) :=
  exchangeDensity d.toNat / (2*d.toReal) * (boundary d L Y).card / R^d.toNat

def cutPrice (R : ℝ) (Y : Region d L) :=
  ((boundary d L Y).card : ℝ) / 2 / R^d.toNat

lemma site_sum (R μ : ℝ) (g : Wave d L) (Y : Region d L) :
    ∑ x ∈ Y, site R μ g x =
      localGrand d R μ Y g +
        R^2 * (∑ e ∈ boundary d L Y, ordCost (stdSign _) e.1 e.2 g) -
        (∑ e ∈ boundary d L Y, qf (singletMat e.1 e.2) g) / 2 / R^d.toNat := by
  have hk := bond_sum d Y (fun e => ordCost (stdSign _) e.1 e.2 g)
  have hs := bond_sum d Y (fun e => qf (singletMat e.1 e.2) g)
  simp only [site, outgoing, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_div, sum_siteOccupation_eq, ← hk, ← hs,
    Finset.sum_const, nsmul_eq_mul, localGrand, kinetic, singlets]
  ring

lemma site_univ (hL : 4 ≤ L) (R μ : ℝ) (g : Wave d L) :
    ∑ x, site R μ g x = surfaceEnergy d R μ Finset.univ g := by
  have hb : boundary d L Finset.univ = ∅ := by simp [boundary]
  rw [site_sum, surface_local_eq d hL, hb]
  simp

/-- Only the exchange part of the missing outgoing bonds can cost energy.
The internal-bond correction on this side cancels exactly. -/
lemma site_upper (hL : 4 ≤ L) (hR : 0 < R) (μ : ℝ) {g : Wave d L}
    (hn : nsq g = 1) (Y : Region d L) :
    surfaceEnergy d R μ Y g + boundaryPrice R Y ≤
      (∑ x ∈ Y, site R μ g x) + cutPrice R Y := by
  have hk : 0 ≤ ∑ e ∈ boundary d L Y, ordCost (stdSign _) e.1 e.2 g :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Exclusion.ordTerm_nonneg _ _ _ _ _
  have hs : (∑ e ∈ boundary d L Y, qf (singletMat e.1 e.2) g) ≤
      ((boundary d L Y).card : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, hn, mul_one] using
      (Finset.sum_le_sum (s := boundary d L Y) fun e _ =>
        CubeTrial.qf_singletMat_le e.1 e.2 g)
  rw [surface_local_eq d hL, hn, mul_one, boundaryPrice, sub_add_cancel, site_sum, cutPrice]
  linarith only [mul_nonneg (sq_nonneg R) hk,
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 2))
      (pow_nonneg hR.le d.toNat)]

lemma site_mean (hL : 4 ≤ L) (hR : 0 < R) (μ : ℝ) (g : Wave d L) (Y : Region d L) :
    (Outside.unifSiteLaw d L).mean (fun t => ∑ x ∈ Y, site R μ (shift t g) x) =
      vol d R Y * (surfaceEnergy d R μ Finset.univ g /
        vol d R (Finset.univ : Region d L)) := by
  rw [Law.mean_sum _ Y (fun x t => site R μ (shift t g) x)]
  simp only [site_shift, mean_translate, site_univ hL, Finset.sum_const, nsmul_eq_mul]
  rw [vol_univ,vol]
  have hN : (0:ℝ) < torusSites d L := by
    have := NeZero.pos L
    unfold torusSites
    positivity
  field_simp

theorem translation_average (hL : 4 ≤ L) (hR : 0 < R) {g : Wave d L}
    (hn : nsq g = 1) {c : ℝ}
    (hg : surfaceEnergy d R μ Finset.univ g ≤ c * vol d R (Finset.univ : Region d L))
    (Y : Region d L) :
    (Outside.unifSiteLaw d L).mean (fun t => surfaceEnergy d R μ Y (shift t g)) +
      boundaryPrice R Y ≤ c * vol d R Y + cutPrice R Y := by
  let ν := Outside.unifSiteLaw d L
  have h := ν.mean_le (fun t _ => site_upper hL hR μ ((shift_nsq t g).trans hn) Y)
  unfold ν at h
  rw [Law.mean_add, Law.mean_const, Law.mean_add, Law.mean_const, site_mean hL hR] at h
  refine h.trans (add_le_add_left ?_ _)
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (volume_pos d L hR)).mpr hg)
    (by unfold vol; positivity)

/-- An uncut translated reference remains at the same total energy. -/
lemma shift_energy (hL : 4 ≤ L) (R μ : ℝ) (g : Wave d L) (t : Sites d L) :
    surfaceEnergy d R μ Finset.univ (shift t g) = surfaceEnergy d R μ Finset.univ g := by
  rw [← site_univ hL, ← site_univ hL]
  simp only [site_shift]
  exact Equiv.sum_comp (Equiv.addLeft t) (site R μ g)

end WeakExchange.GlueAverage
