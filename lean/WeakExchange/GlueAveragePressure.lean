-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Absorb
public import WeakExchange.ManyCollar
public import HubbardCoexistence.Phys.Compare.Density
import Mathlib

/-! # Section 14. The actual pressure for the internal-bond background -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

variable {d : Dim} {L h : ℕ} [NeZero L] {J m R : ℝ}

lemma vol_univ (d : Dim) (L : ℕ) [NeZero L] (R : ℝ) :
    vol d R (Finset.univ : Region d L) = torusSites d L / R^d.toNat := by
  rw [vol, Finset.card_univ, card_site]
  rfl

lemma volume_pos (d : Dim) (L : ℕ) [NeZero L] (hR : 0 < R) :
    0 < vol d R (Finset.univ : Region d L) := by
  rw [vol_univ, torusSites]
  have := NeZero.pos L
  positivity

/-- The sector energy per scaled volume with the infinite-lattice background. -/
def rate (d : Dim) (J m : ℝ) (L h : ℕ) :=
  let R := polaronR d (4/J)
  R^2 * R^d.toNat * (rawF d J L h / (torusSites d L : ℝ) +
    (2 * d.toReal - m) * holeDensity d L h) + exchangeDensity d.toNat

lemma rate_vol (hJ : 0 < J) (hR : R = polaronR d (4/J)) (m : ℝ) (h : ℕ) :
    rate d J m L h * vol d R (Finset.univ : Region d L) =
      R^2 * (rawF d J L h + (2 * d.toReal - m) * h) +
        exchangeDensity d.toNat * vol d R (Finset.univ : Region d L) := by
  have hRp : 0 < R := hR.symm ▸ polaronR_pos d (by positivity)
  have hN : (0:ℝ) < torusSites d L := by
    have := NeZero.pos L
    unfold torusSites
    positivity
  simp only [rate, ← hR, vol_univ, holeDensity]
  field_simp

lemma minimum_exists (d : Dim) (J m : ℝ) (L : ℕ) :
    ∃ k ≤ torusSites d L, ∀ h ≤ torusSites d L, rate d J m L k ≤ rate d J m L h := by
  obtain ⟨k,hk,hle⟩ := Finset.exists_min_image (Finset.range (torusSites d L + 1))
    (rate d J m L) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hk hle
  exact ⟨k,hk,hle⟩

def pL (d : Dim) (J m : ℝ) (L : ℕ) :=
  -rate d J m L (minimum_exists d J m L).choose

lemma pL_spec (d : Dim) (J m : ℝ) (L : ℕ) :
    (∃ k ≤ torusSites d L, rate d J m L k = -pL d J m L) ∧
    ∀ h ≤ torusSites d L, -pL d J m L ≤ rate d J m L h := by
  have t := (minimum_exists d J m L).choose_spec
  simp only [pL, neg_neg]
  exact ⟨⟨_, t.1, rfl⟩, t.2⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The degree contribution in the hopping identity is the occupation, even
when the auxiliary space contains several different hole sectors. -/
lemma energy_eq (hL : IsEvenTorusSize L) (hJ : 0 < J) (hR : R = polaronR d (4/J))
    (m : ℝ) (f : TJConf (Sites d L) → H) (hn : nsq f = 1) :
    surfaceEnergy d R (R^2*m) Finset.univ f =
      R^2 * (qf (tjMat (stdSign _) (torusGraph d.toNat L) J) f +
        (2*d.toReal - m) * occupation d Finset.univ f) +
        exchangeDensity d.toNat * vol d R (Finset.univ : Region d L) := by
  have hdegree : ∑ η, (∑ x ∈ holes η, ((Finset.univ.filter fun y =>
      (torusGraph d.toNat L).Adj x y).card : ℝ)) * ‖f η‖^2 =
      2*d.toReal * occupation d Finset.univ f := by
    rw [occupation, Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    have hd : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat,Dim.toReal]
    simp only [torus_degree d.toNat L (by have := hL.1; omega), Finset.sum_const,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, hd, Finset.inter_univ]
    ring
  have hq : qf (tjMat (stdSign (Sites d L)) (torusGraph d.toNat L) J) f =
      qf (tjHopMat (stdSign _) (torusGraph d.toNat L)) f -
      J * qf (exchangeMat (torusGraph d.toNat L)) f := by
    rw [← qf_mul_mat, ← qf_sub_mat]
    rfl
  have he : R^2 * J = (R^d.toNat)⁻¹ := hR.symm ▸ Absorb.polaronR_sq_mul_exchange d hJ
  have hb : boundary d L Finset.univ = ∅ := by simp [boundary]
  rw [surface_local_eq d hL.1, hb, localGrand, hn, kinetic_univ, ← kinetic_sos,
    hdegree, singlets_univ, hq, vol]
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, sub_zero,
    div_eq_mul_inv, ← he]
  ring

/-- Lower bound against every joined wave, including arbitrary purification spaces.
Conservation enters through the Hamiltonian itself. -/
theorem pressure_floor (hL : IsEvenTorusSize L) (hJ : 0 < J)
    (hR : R = polaronR d (4/J)) (m : ℝ) (f : TJConf (Sites d L) → H) (hn : nsq f = 1) :
    -pL d J m L * vol d R (Finset.univ : Region d L) ≤
      surfaceEnergy d R (R^2*m) Finset.univ f := by
  have hRp : 0 < R := hR.symm ▸ polaronR_pos d (by positivity)
  have hV := volume_pos d L hRp
  have hq := Compare.sum_bot_le_qf (tjMat (stdSign _) (torusGraph d.toNat L) J)
    (fun η => (holes η).card) (Compare.tjMat_eq_zero _ _ _) f
  rw [energy_eq hL hJ hR m f hn]
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add_left hq _) (sq_nonneg R)) _)
  let V := vol d R (Finset.univ : Region d L)
  calc
    _ = ∑ η, (-pL d J m L * V) * ‖f η‖^2 := by rw [← Finset.mul_sum, ← nsq, hn, mul_one]
    _ ≤ ∑ η, (rate d J m L (holes η).card * V) * ‖f η‖^2 := by
      refine Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((pL_spec d J m L).2 _ ?_) hV.le) (sq_nonneg _)
      simpa only [card_site, torusSites] using (holes η).card_le_univ
    _ = _ := by
      have hsum : (∑ η, ‖f η‖^2) = 1 := hn
      have he (η : TJConf (Sites d L)) :
          rawF d J L (holes η).card = eTJ (torusGraph d.toNat L) J (holes η).card :=
        rawF_eq _ _ _ _ hL (by simpa only [card_site, torusSites] using (holes η).card_le_univ)
      simp only [V, rate_vol hJ hR, he, eTJ, occupation, Finset.inter_univ,
        add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hsum, mul_one]

/-- A canonical ground state realizes the indicated internal-bond energy. -/
theorem ground (hL : IsEvenTorusSize L) (hJ : 0 < J) (hR : R = polaronR d (4/J))
    (m : ℝ) (hh : h ≤ torusSites d L) :
    ∃ f : Wave d L, sector d L h f ∧ nsq f = 1 ∧
      surfaceEnergy d R (R^2*m) Finset.univ f =
        rate d J m L h * vol d R (Finset.univ : Region d L) := by
  have hcard : h ≤ Fintype.card (Sites d L) := by rw [card_site]; exact hh
  obtain ⟨f,hf,hn,hq⟩ := exists_minimizer
    (tjMat (stdSign _) (torusGraph d.toNat L) J) (Compare.exists_holes hcard)
  refine ⟨f,hf,hn,?_⟩
  rw [energy_eq hL hJ hR m f hn, occupation_univ hf, hn, mul_one, hq,
    rate_vol hJ hR, rawF_eq _ _ _ _ hL hh]
  rfl

theorem pressure_attained (hL : IsEvenTorusSize L) (hJ : 0 < J)
    (hR : R = polaronR d (4/J)) (m : ℝ) :
    ∃ k ≤ torusSites d L, ∃ f : Wave d L, sector d L k f ∧ nsq f = 1 ∧
      surfaceEnergy d R (R^2*m) Finset.univ f =
        -pL d J m L * vol d R (Finset.univ : Region d L) := by
  obtain ⟨k,hk,he⟩ := (pL_spec d J m L).1
  obtain ⟨f,hf,hn,hf'⟩ := ground hL hJ hR m hk
  exact ⟨k,hk,f,hf,hn,by rw [hf',he]⟩

end WeakExchange.GlueAverage
