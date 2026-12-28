-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageReference
public import WeakExchange.GlueAverageArea
import Mathlib

/-! # Local translation averages for the reference-side kinetic and number charges -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open Absorb GluePrice
variable {d : Dim} {L q : ℕ} [NeZero L] {R C : ℝ} {g : Wave d L}

/-- The full outgoing kinetic charge and hole count at a site. -/
def loadAt (R : ℝ) (g : Wave d L) (x : Sites d L) :=
  R^2 * outgoing d x (fun a b => ordCost (stdSign _) a b g) + siteOccupation x g

lemma load_shift (R : ℝ) (g : Wave d L) (x t : Sites d L) :
    loadAt R (shift t g) x = loadAt R g (t+x) := by
  simp only [loadAt,shift,pull_ord,pull_occ,Equiv.coe_addLeft]
  rw [outgoing_shift t x (fun a b => ordCost (stdSign _) a b g)]

lemma load_sum (R : ℝ) (g : Wave d L) (Y : Region d L) :
    (∑ x ∈ Y, loadAt R g x) = R^2 * kinetic d Y g + occupation d Y g +
      R^2 * (∑ e ∈ boundary d L Y, ordCost (stdSign _) e.1 e.2 g) := by
  have he := bond_sum d Y (fun e => ordCost (stdSign _) e.1 e.2 g)
  simp only [loadAt,outgoing,Finset.sum_add_distrib,← Finset.mul_sum,
    sum_siteOccupation_eq,← he,kinetic]
  ring

lemma load_univ (R : ℝ) (g : Wave d L) :
    (∑ x, loadAt R g x) = R^2 * kinetic d Finset.univ g + occupation d Finset.univ g := by
  rw [load_sum,show boundary d L Finset.univ = ∅ by simp [boundary]]
  simp

lemma mean_sites (hR : 0 < R) (Y : Region d L) (f : Sites d L → ℝ) :
    (Outside.unifSiteLaw d L).mean (fun t => ∑ x ∈ Y, f (t+x)) =
      vol d R Y * ((∑ x, f x) / vol d R (Finset.univ : Region d L)) := by
  rw [Law.mean_sum _ Y (fun x t => f (t+x))]
  simp only [mean_translate,Finset.sum_const,nsmul_eq_mul]
  rw [vol_univ,vol]
  have hN : (0:ℝ) < torusSites d L := by
    have := NeZero.pos L
    unfold torusSites
    positivity
  field_simp

lemma occupation_mean (hR : 0 < R) (g : Wave d L) (Y : Region d L) :
    (Outside.unifSiteLaw d L).mean (fun t => occupation d Y (shift t g)) =
      vol d R Y * (occupation d Finset.univ g / vol d R (Finset.univ : Region d L)) := by
  simp only [← sum_siteOccupation_eq,shift,pull_occ,Equiv.coe_addLeft]
  exact mean_sites hR Y (fun x => siteOccupation x g)

/-- The kinetic boundary has the favorable sign. This holds for every
region, so the region may depend on the draw preceding the translation. -/
theorem local_budget (hR : 0 < R)
    (h : ∀ t, R^2 * kinetic d Finset.univ (shift t g) + occupation d Finset.univ (shift t g) ≤
      C * vol d R (Finset.univ : Region d L)) (Y : Region d L) :
    (Outside.unifSiteLaw d L).mean (fun t => R^2 * kinetic d Y (shift t g) +
      occupation d Y (shift t g)) ≤ C * vol d R Y := by
  have h0 := h 0
  rw [← load_univ] at h0
  simp only [load_shift,zero_add] at h0
  have hlocal (t : Sites d L) : R^2 * kinetic d Y (shift t g) + occupation d Y (shift t g) ≤
      ∑ x ∈ Y, loadAt R g (t+x) := by
    simp only [← load_shift,load_sum]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Exclusion.ordTerm_nonneg _ _ _ _ _))
  refine ((Outside.unifSiteLaw d L).mean_le (fun t _ => hlocal t)).trans ?_
  rw [mean_sites hR Y (loadAt R g), mul_comm C]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (volume_pos d L hR)).mpr h0)
    (by unfold vol; positivity)

lemma vol_nearCube (hR : 0 < R) (hqL : q ≤ L) (r : ℕ) (z : Sites d L) :
    vol d R (Absorb.nearCube d L q r z) ≤ ((2*r+1:ℕ):ℝ)^d.toNat * ((q:ℝ)/R)^d.toNat := by
  have hcard : (Absorb.nearCube d L q r z).card ≤ (2*r+1)^d.toNat * q^d.toNat := by
    refine Finset.card_biUnion_le.trans ?_
    simp only [card_cube_eq' (d := d) hqL,Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (neighborhood_card z)
  rw [vol,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

theorem enlarged_budget (hR : 0 < R) (hq : 0 < q) (hd : q ∣ L)
    (hC : 0 ≤ C)
    (h : ∀ t, R^2 * kinetic d Finset.univ (shift t g) + occupation d Finset.univ (shift t g) ≤
      C * vol d R (Finset.univ : Region d L)) {z : Sites d L} (hz : z ∈ corners d L q) :
    (Outside.unifSiteLaw d L).mean (fun t => R^2 * kinetic d (enlarged d L q z) (shift t g) +
      occupation d (enlarged d L q z) (shift t g)) ≤ C * 3^d.toNat * ((q:ℝ)/R)^d.toNat := by
  refine (local_budget hR h _).trans ?_
  rw [enlarged_eq_nearCube_one hq hd hz,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  simpa only [show (2*1+1:ℕ) = 3 from rfl,Nat.cast_ofNat] using
    vol_nearCube hR (Nat.le_of_dvd (NeZero.pos L) hd) 1 z

theorem fiveCube_budget (hR : 0 < R) (hd : q ∣ L)
    (hC : 0 ≤ C)
    (h : ∀ t, R^2 * kinetic d Finset.univ (shift t g) + occupation d Finset.univ (shift t g) ≤
      C * vol d R (Finset.univ : Region d L)) (z : Sites d L) :
    (Outside.unifSiteLaw d L).mean (fun t => cubeKinetic d R q (shift t g) z +
      occupation d (Absorb.fiveCube d L q z) (shift t g)) ≤ C * 5^d.toNat * ((q:ℝ)/R)^d.toNat := by
  refine (local_budget hR h (Absorb.fiveCube d L q z)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  simpa only [Absorb.fiveCube,show (2*2+1:ℕ) = 5 from rfl,Nat.cast_ofNat] using
    vol_nearCube hR (Nat.le_of_dvd (NeZero.pos L) hd) 2 z

end WeakExchange.GlueAverage
