-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Local
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

variable {d : Dim} {L : ℕ} [NeZero L]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma bond_sum (d : Dim) (Y : Finset (Sites d L)) (g : Sites d L × Sites d L → ℝ) :
    (∑ e ∈ bonds d L Y, g e) + (∑ e ∈ boundary d L Y, g e) =
    ∑ x ∈ Y, ∑ y, if (torusGraph d.toNat L).Adj x y then g (x,y) else 0 := by
  simp only [bonds, boundary, Finset.sum_filter, Finset.sum_product]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_add_sum_compl Y _

lemma partition_bonds (d : Dim) (Y : Finset (Sites d L)) (g : Sites d L × Sites d L → ℝ) :
    (∑ e ∈ bonds d L Y, g e) + (∑ e ∈ boundary d L Y, g e) +
    ((∑ e ∈ bonds d L Yᶜ, g e) + (∑ e ∈ boundary d L Yᶜ, g e)) =
    ∑ e ∈ bonds d L Finset.univ, g e := by
  rw [bond_sum, bond_sum, Finset.sum_add_sum_compl, bonds, Finset.sum_filter, Finset.sum_product]

lemma boundary_compl (d : Dim) (Y : Finset (Sites d L)) :
    (boundary d L Yᶜ).card = (boundary d L Y).card := by
  have he : (boundary d L Yᶜ).image Prod.swap = boundary d L Y := by
    ext e
    rcases e with ⟨x,y⟩
    have hs : (torusGraph d.toNat L).Adj y x ↔ (torusGraph d.toNat L).Adj x y :=
      (torusGraph d.toNat L).adj_comm y x
    simp [boundary, hs, and_comm]
  rw [← he]
  exact (Finset.card_image_of_injective _ (show Function.Injective
    (Prod.swap : Sites d L × Sites d L → Sites d L × Sites d L) from
      (Equiv.prodComm _ _).injective)).symm

lemma kinetic_superadd (d : Dim) (Y : Finset (Sites d L)) (f : TJConf (Sites d L) → H) :
    kinetic d Y f + kinetic d Yᶜ f ≤ kinetic d Finset.univ f := by
  let g := fun e : Sites d L × Sites d L => ordCost (stdSign _) e.1 e.2 f
  have hn (e : Sites d L × Sites d L) : 0 ≤ g e :=
    Finset.sum_nonneg fun ξ _ => Exclusion.ordTerm_nonneg _ _ _ _ _
  rw [kinetic, kinetic, kinetic, ← partition_bonds d Y g]
  exact add_le_add (le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => hn e))
    (le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => hn e))

lemma singlets_cut (d : Dim) (Y : Finset (Sites d L)) (f : TJConf (Sites d L) → H) :
    singlets d Finset.univ f ≤ singlets d Y f + singlets d Yᶜ f +
      (boundary d L Y).card * nsq f := by
  let g := fun e : Sites d L × Sites d L => qf (singletMat e.1 e.2) f
  have hh (Z : Finset (Sites d L)) : ∑ e ∈ boundary d L Z, g e ≤
      (boundary d L Z).card * nsq f := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := boundary d L Z)
        (show ∀ e ∈ boundary d L Z, g e ≤ nsq f from fun e _ => CubeTrial.qf_singletMat_le _ _ f))
  have h := hh Yᶜ
  rw [boundary_compl] at h
  unfold singlets
  rw [← partition_bonds d Y g]
  linarith only [hh Y, h]

omit [InnerProductSpace ℝ H] in
lemma occupation_cut (d : Dim) (Y : Finset (Sites d L)) (f : TJConf (Sites d L) → H) :
    occupation d Y f + occupation d Yᶜ f = occupation d Finset.univ f := by
  unfold occupation
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [← add_mul, ← Nat.cast_add, Finset.inter_univ]
  have he : (holes ξ ∩ Y) ∪ (holes ξ ∩ Yᶜ) = holes ξ := by
    rw [← Finset.inter_union_distrib_left]; simp
  have hd : Disjoint (holes ξ ∩ Y) (holes ξ ∩ Yᶜ) := by
    simp [Finset.disjoint_left]; tauto
  rw [← Finset.card_union_of_disjoint hd, he]

/-- Equation (2.3), for states of any norm. -/
theorem grand_cut (d : Dim) (R m : ℝ) (hr : 0 < R) (Y : Finset (Sites d L))
    (f : TJConf (Sites d L) → H) :
    localGrand d R m Y f + localGrand d R m Yᶜ f -
      (boundary d L Y).card * nsq f / R ^ d.toNat ≤ localGrand d R m Finset.univ f := by
  have hvol : (Y.card:ℝ) + Yᶜ.card = (Finset.univ : Finset (Sites d L)).card := by
    exact_mod_cast (by simp : Y.card + Yᶜ.card = (Finset.univ : Finset (Sites d L)).card)
  have hs := div_le_div_of_nonneg_right (singlets_cut d Y f)
    (pow_nonneg hr.le d.toNat)
  have hk := mul_le_mul_of_nonneg_left (kinetic_superadd d Y f) (sq_nonneg R)
  unfold localGrand
  rw [← occupation_cut d Y, ← hvol]
  simp only [div_eq_mul_inv] at hs ⊢
  linarith only [hs, hk]

lemma internal_count (d : Dim) (hL : 4 ≤ L) (Y : Finset (Sites d L)) :
    ((bonds d L Y).card : ℝ) + (boundary d L Y).card = 2 * d.toReal * Y.card := by
  have h := bond_sum d Y (fun _ => 1)
  have local_count (x : Sites d L) :
      (∑ y, if (torusGraph d.toNat L).Adj x y then (1:ℝ) else 0) = 2 * d.toReal := by
    rw [← Finset.sum_filter, Finset.sum_const, torus_degree _ _ (by omega), nsmul_eq_mul]
    cases d <;> norm_num [Dim.toNat, Dim.toReal]
  simp only [Finset.sum_const, local_count, nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_comm _ _)

/-- The two backgrounds differ by half the missing boundary bonds times
the mean singlet weight per bond. -/
theorem surface_local_eq (d : Dim) (hL : 4 ≤ L) (R m : ℝ) (Y : Finset (Sites d L))
    (f : TJConf (Sites d L) → H) :
    surfaceEnergy d R m Y f = localGrand d R m Y f -
      exchangeDensity d.toNat / (2 * d.toReal) * (boundary d L Y).card * nsq f /
        R ^ d.toNat := by
  have hd := Sec1.dim_toReal_pos d
  have hh := internal_count d hL Y
  have hbg : exchangeDensity d.toNat / d.toReal * ((bonds d L Y).card / (2:ℝ)) =
      exchangeDensity d.toNat * Y.card -
      exchangeDensity d.toNat / (2 * d.toReal) * (boundary d L Y).card := by
    field_simp
    linarith only [congrArg (exchangeDensity d.toNat * ·) hh]
  unfold surfaceEnergy localGrand
  rw [hbg]; ring

end WeakExchange
