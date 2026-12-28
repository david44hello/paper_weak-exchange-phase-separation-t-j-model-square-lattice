-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ForcedFullBonds
import Mathlib

/-! # Pointwise price and the interior cancellation -/

@[expose] public section
noncomputable section
namespace WeakExchange.ForcedFull
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes FullKeepMany
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ τ : ℝ}
  {K : Cells d L R w} {I N H : Region d L} {P : Finset (Region d L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {n : Sites d L → Fin 3 → ℝ} {u : Spinor} {x y z : Sites d L} {p : Pair d L}

open HubbardCoexistence.Phys

variable {φ : Sites d L → ℝ}

/-- Extend the target bulk density by zero on the omitted strip. -/
def bulkOn (R ζ : ℝ) (I : Region d L) (φ : Sites d L → ℝ) (x : Sites d L) :=
  if x ∈ away d (4*ζ*R) I then
    -exchangeDensity d.toNat * φ x ^ 2 +
      rhoStarConst d * ∑ a : Fin d.toNat, (R*(φ (x + Pi.single a 1) - φ x))^2
  else 0

lemma bulk_eq (hr : 0 < R) (hz : 0 < ζ) (K : Cells d L R w) (I : Region d L)
    (φ : Sites d L → ℝ) (z : Sites d L) :
    targetBulkEnergy d R φ (K.box z ∩ away d (4*ζ*R) I) =
      (∑ x ∈ K.box z ∩ Iᶜ, bulkOn R ζ I φ x) / R^d.toNat := by
  have hsub : K.box z ∩ away d (4*ζ*R) I ⊆ K.box z ∩ Iᶜ := by
    refine Finset.inter_subset_inter_left fun x hx => Finset.mem_compl.mpr fun h => ?_
    have ht := (Finset.mem_filter.mp hx).2 x h
    rw [torusMaxDist_self',Nat.cast_zero] at ht
    exact (not_le_of_gt (by positivity : 0 < 4*ζ*R)) ht
  rw [← Finset.sum_subset hsub (f := bulkOn R ζ I φ) (by
    intro x hx hn
    exact ite_eq_right fun ha => hn (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,ha⟩))]
  unfold targetBulkEnergy
  congr 1
  exact Finset.sum_congr rfl fun x hx => (ite_eq_left (Finset.mem_inter.mp hx).2).symm

def gradFactor (d : Dim) := rhoStarConst d * ((d.toNat:ℝ) * hotKeepLipConst^2)

def pointFactor (d : Dim) := gradFactor d + FullCharge.spatialFactor d

def regularFactor (d : Dim) := FullCharge.gradientFactor d + 64 * d.toNat * edgeCap d

lemma gradFactor_nonneg (d : Dim) : 0 ≤ gradFactor d := by
  have := Sec1.rhoStarConst_pos d
  unfold gradFactor
  positivity

lemma pointFactor_nonneg (d : Dim) : 0 ≤ pointFactor d := by
  have := gradFactor_nonneg d
  have := Sec1.exchangeDensity_pos d
  have := edgeCap_pos d
  have := Sec1.dim_toReal_pos d
  unfold pointFactor FullCharge.spatialFactor
  positivity

lemma regularFactor_nonneg (d : Dim) : 0 ≤ regularFactor d := by
  have := Sec1.rhoStarConst_pos d
  have := edgeCap_pos d
  unfold regularFactor FullCharge.gradientFactor
  positivity

lemma axis_sum_le (f : Fin d.toNat → ℝ) {b : ℝ} (h : ∀ a, f a ≤ b) :
    ∑ a, f a ≤ (d.toNat:ℝ) * b := by
  simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
    using (Finset.sum_le_sum (s := Finset.univ) (fun a _ => h a))

lemma bulk_le (c : Cutoff R w I N φ) (ζ : ℝ) (x : Sites d L) :
    bulkOn R ζ I φ x ≤ gradFactor d := by
  unfold bulkOn
  split
  · refine le_trans (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Sec1.exchangeDensity_pos d).le) (sq_nonneg _))) ?_
    exact mul_le_mul_of_nonneg_left (axis_sum_le _ fun a => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (c.step a x) 2) (Sec1.rhoStarConst_pos d).le
  exact gradFactor_nonneg d

lemma spatial_point_le (g : FullKeepMany.Geometry K I P q l A)
    (b : Bonds R w u I N n) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64) (he : x ∈ Iᶜ) :
    point R w l ρ u I N n P x ≤ FullCharge.spatialFactor d := by
  have hd := Sec1.dim_toReal_pos d
  have hD := Sec1.exchangeDensity_pos d
  have hl : 4*d.toReal/(l:ℝ) ≤ 4*d.toReal :=
    div_le_self (by positivity) (by exact_mod_cast g.hl)
  have hs : ρ * (∑ a : Fin d.toNat, sideBond R w u I N n x (x + Pi.single a 1)) ≤
      64 * d.toNat * edgeCap d := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (axis_sum_le _ fun a => (b x he a).1) hρ |>.trans
      (mul_le_mul_of_nonneg_right h64 (mul_nonneg (Nat.cast_nonneg _) (edgeCap_pos d).le))
  have ht := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD.le)
    (sq_nonneg (seaWeightOne R w (blochVec u) I N n x))
  unfold point FullCharge.spatialFactor
  split <;> linarith only [hs,ht,hl,hD,hd]

lemma spatial_regular (b : Bonds R w u I N n) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (he : x ∈ Iᶜ) (hreg : ∀ a : Fin d.toNat,
      Side.regularBond R w N (blochVec u) n x (x + Pi.single a 1)) :
    ρ * (∑ a : Fin d.toNat, sideBond R w u I N n x (x + Pi.single a 1)) ≤
      64 * d.toNat * edgeCap d / w^2 := by
  rw [mul_div_assoc,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (axis_sum_le _ fun a => (b x he a).2 (hreg a)) hρ).trans ?_
  exact mul_le_mul_of_nonneg_right h64
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (edgeCap_pos d).le (sq_nonneg _)))

lemma keep_regular (hr : 0 < R) (hw : 0 < w) (I : Region d L)
    (hg : ∀ y, torusMaxDist x y ≤ 1 → gWeight R N y = 1) :
    rhoStarConst d * (∑ a : Fin d.toNat,
      (R*(keepWeight R w I N (x + Pi.single a 1) - keepWeight R w I N x))^2) ≤
        FullCharge.gradientFactor d / w^2 := by
  unfold FullCharge.gradientFactor
  rw [mul_div_assoc,mul_div_assoc,← div_pow]
  refine mul_le_mul_of_nonneg_left (axis_sum_le _ fun a => ?_) (Sec1.rhoStarConst_pos d).le
  have ha := torusMaxDist_add_single_le_one x a
  rw [← sq_abs,abs_mul,abs_of_pos hr,abs_sub_comm]
  refine pow_le_pow_left₀ (by positivity) ((keepWeight_lipschitz_good hr hw I N ha
    (hg x (by simp)) (hg _ ha)).trans ?_) 2
  field_simp
  linarith only [Real.pi_lt_four]

lemma not_selected (hx : x ∉ N) (R w : ℝ) (I : Region d L) (P : Finset (Region d L)) :
    x ∉ (antiferroCells R w I N P).biUnion id := by
  intro h
  obtain ⟨D,hD,hxD⟩ := Finset.mem_biUnion.mp h
  have ht : x ∈ thicken d 2 D := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,x,hxD,by simp⟩
  exact hx (Finset.mem_inter.mp ((Finset.mem_filter.mp hD).2.2 ht)).1

/-- Off both layers the negative hole and sea bulk terms exactly pay for exchange. -/
lemma interior_le (g : FullKeepMany.Geometry K I P q l A) (hz : ζ ≤ 1/200)
    (hd : Disjoint (K.box z) N) (b : Bonds R w u I N n) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (al : Aligned K I z u n) (hx : x ∈ K.box z ∩ Iᶜ) (ho : x ∉ layer K I z) :
    bulkOn R ζ I (keepWeight R w I N) x + point R w l ρ u I N n P x ≤
      regularFactor d / w^2 := by
  have hR : 1 ≤ R := by linarith only [g.hR]
  have hr := zero_lt_one.trans_le hR
  have hw : 0 < w := by linarith only [g.hw]
  obtain ⟨hk,he⟩ := Finset.mem_inter.mp hx
  have hnx : x ∉ N := fun h => Finset.disjoint_left.mp hd hk h
  have hdepth := depth_off hr hx ho
  have hg := fun y h => g_off (y := y) hR hd hk ho h
  have hgx := hg x (by simp)
  have hgp := al x hx hdepth
  have ht := keepWeight_sq_add_seaWeightOne_sq_eq_one (I := I) hw hgx hgp
  have hb := spatial_regular b hρ h64 he fun a =>
    ⟨hgx,hg _ (torusMaxDist_add_single_le_one x a),hgp⟩
  have hφ := keep_regular hr hw I hg
  rw [bulkOn,ite_eq_left (away_of_depth hr hz hdepth),point,ite_eq_right (not_selected hnx R w I P),
    regularFactor,add_div]
  linarith only [hb,hφ,congrArg (fun t : ℝ => exchangeDensity d.toNat * t) ht]

end WeakExchange.ForcedFull
