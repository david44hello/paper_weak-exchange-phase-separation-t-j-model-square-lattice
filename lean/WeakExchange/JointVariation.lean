-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointBands
import Mathlib

/-! # Turning on a patch with a nonzero sea weight -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory Whitney Reading
local instance instDecidableEqSitesJVar {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

open GluePrice
variable {u : Spinor} {x y : Sites d L} {N : Region d L} {n : Sites d L → Fin 3 → ℝ}

/-- Only the direction on the support of the sea below 3w has to
vary slowly. The pole and the phase of the spinors do not enter. -/
def SlowOn (R w : ℝ) (I N : Region d L) (n : Sites d L → Fin 3 → ℝ) : Prop :=
  ∀ x y, x ∉ N → w < rescaledDist R I x → rescaledDist R I x < 3*w →
    w < rescaledDist R I y → rescaledDist R I y < 3*w →
    (torusMaxDist x y : ℝ) / R ≤ w/16 → vecNorm (n x - n y) ≤ 6 / w^3

omit [NeZero L] in
lemma active_near (hR : 0 < R) (hw : 0 < w)
    (hx : seaWeightOne R w (blochVec u) I N n x ≠ 0)
    (hx' : rescaledDist R I x < 3*w) :
    x ∉ N ∧ w < rescaledDist R I x ∧ 1/w < vecNorm (n x + blochVec u) := by
  have hd : w < rescaledDist R I x :=
    lt_of_not_ge fun h => hx (seaWeightOne_of_le_w hw _ _ _ h)
  rw [seaWeightOne,ite_eq_left (by linarith)] at hx
  refine ⟨fun h => hx (by rw [gWeight_eq_zero_of_mem hR h,mul_zero,zero_mul]),hd,?_⟩
  rw [div_lt_iff₀ hw,mul_comm]
  exact one_lt_mul_vecNorm_of_gpWeight_pos (right_ne_zero_of_mul hx)

lemma one_variation (hR : 0 < R) (hw : 24 ≤ w) (hu : sq2 u = 1)
    (hn : ∀ z, vecNormSq (n z) = 1) (hs : SlowOn R w I N n)
    (hx : seaWeightOne R w (blochVec u) I N n x ≠ 0)
    (hy : seaWeightOne R w (blochVec u) I N n y ≠ 0)
    (hd : (torusMaxDist x y : ℝ) / R ≤ w/16) :
    vecNorm (turnedDirOne R w u I n x - turnedDirOne R w u I n y) ≤ 1 := by
  have hw' : 0 < w := by linarith
  have hπ : (Real.pi/w) * ((torusMaxDist x y:ℝ)/R) ≤ Real.pi/16 := by
    refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ Real.pi/w)).trans_eq ?_
    field_simp
  by_cases h₁ : 3*w ≤ rescaledDist R I y
  · exact (turnedDirOne_diff_le_of_three_w hR hw' hu I hn h₁
      (by linarith : (torusMaxDist x y:ℝ)/R < w)).trans (by linarith [Real.pi_lt_four])
  by_cases h₂ : 3*w ≤ rescaledDist R I x
  · rw [vecNorm_sub_comm]
    rw [torusMaxDist_comm' x y] at hd hπ
    exact (turnedDirOne_diff_le_of_three_w hR hw' hu I hn h₂
      (by linarith : (torusMaxDist y x:ℝ)/R < w)).trans (by linarith [Real.pi_lt_four])
  obtain ⟨hx₀,hx₁,hx₂⟩ := active_near hR hw' hx (lt_of_not_ge h₂)
  obtain ⟨_,hy₁,hy₂⟩ := active_near hR hw' hy (lt_of_not_ge h₁)
  have hdiff := hs x y hx₀ hx₁ (lt_of_not_ge h₂) hy₁ (lt_of_not_ge h₁) hd
  have hterm : (68/(1/w))*vecNorm (n x - n y) ≤ 408/(24:ℝ)^2 := by
    calc
      _ ≤ (68/(1/w)) * (6/w^3) := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = 408/w^2 := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) hw _)
  exact (turnedDirOne_diff_le_of_antipodal_gap hR hw' hu I hn (by positivity : 0 < 1/w)
    hx₂.le hy₂.le).trans (by linarith [Real.pi_lt_four])

lemma patch_diameter {a : Sites d L} (hR : 0 < R) (hwR : 64 ≤ w*R)
    (hx : SeaProfile.patch R w I J (some a) x ≠ 0)
    (hy : SeaProfile.patch R w I J (some a) y ≠ 0) :
    (torusMaxDist x y : ℝ) / R ≤ w / 16 := by
  have hr : 1 ≤ ⌊w*R/32⌋₊ := Nat.le_floor (by push_cast; linarith)
  have h₁ := seaTheta_some_support hr R w I J hx
  have h₂ := seaTheta_some_support hr R w I J hy
  have h₃ := GluePrice.torusMaxDist_triangle x a y
  rw [torusMaxDist_comm' a y] at h₃
  have hh : torusMaxDist x y ≤ 2*⌊w*R/32⌋₊ := by omega
  have ht := Nat.cast_le (α := ℝ) |>.mpr hh
  push_cast at ht
  rw [div_le_iff₀ hR]
  linarith [Nat.floor_le (show 0 ≤ w*R/32 by linarith)]


variable {N' : Region d L} {n' : Sites d L → Fin 3 → ℝ}

lemma two_variation (hR : 0 < R) (hw : 24 ≤ w) (hu : sq2 u = 1)
    (hn : ∀ z, vecNormSq (n z) = 1) (hs : SlowOn R w I N n)
    (hn' : ∀ z, vecNormSq (n' z) = 1) (hs' : SlowOn R w J N' n')
    (hgap : ∀ z, 8*w ≤ rescaledDist R I z + rescaledDist R J z)
    (hx : seaWeightTwo R w (blochVec u) I N n J N' n' x ≠ 0)
    (hy : seaWeightTwo R w (blochVec u) I N n J N' n' y ≠ 0)
    (hd : (torusMaxDist x y : ℝ) / R ≤ w/16) :
    vecNorm (turnedDirTwo R w u I n J n' x - turnedDirTwo R w u I n J n' y) ≤ 1 := by
  have hw' : 0 < w := by linarith
  by_cases hb : rescaledDist R I x ≤ 4*w+2 ∧ rescaledDist R I y ≤ 4*w+2
  · simp only [turnedDirTwo,ite_eq_left hb.1,ite_eq_left hb.2]
    exact one_variation hR hw hu hn hs (left_ne_zero_of_mul hx) (left_ne_zero_of_mul hy) hd
  have he (z : Sites d L) (hz : 3*w ≤ rescaledDist R I z) :
      turnedDirTwo R w u I n J n' z = turnedDirOne R w u J n' z := by
    unfold turnedDirTwo
    split
    · rw [turnedDirOne_of_three_w_le hw' hu hn hz,
        turnedDirOne_of_three_w_le hw' hu hn' (by linarith [hgap z])]
    · rfl
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((abs_rescaledDist_sub_le hR I x y).trans hd)
  have hxy : 3*w ≤ rescaledDist R I x ∧ 3*w ≤ rescaledDist R I y := by
    by_cases h : rescaledDist R I x ≤ 4*w+2
    · have hh : ¬rescaledDist R I y ≤ 4*w+2 := fun hy => hb ⟨h,hy⟩
      constructor <;> linarith
    · constructor <;> linarith
  rw [he x hxy.1,he y hxy.2]
  exact one_variation hR hw hu hn' hs' (right_ne_zero_of_mul hx) (right_ne_zero_of_mul hy) hd

variable {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}
namespace CollarData
variable (C : CollarData R w ς kc s r)

omit [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

lemma deep_pole (ω : ReadPair I J τ P P' ι ι') {x : Sites d L}
    (hx : x ∈ C.profile.active ω none) :
    C.profile.direction ω x = blochVec C.u := by
  have hw : 0 < w := by linarith [C.hw]
  obtain ⟨hi,hj⟩ := seaTheta_none_support ⌊w*R/32⌋₊ hw (I := I) (I' := J) (x := x)
    (right_ne_zero_of_mul (Finset.mem_filter.mp hx).2)
  rw [C.direction_eq,turnedDirTwo]
  split
  · exact turnedDirOne_of_three_w_le hw C.hu (s.dir_unit C.hς kc ω.1) hi.le
  · exact turnedDirOne_of_three_w_le hw C.hu (r.dir_unit C.hς kc ω.2) hj.le

theorem patch_variation (hw : 24 ≤ w) (hwR : 64 ≤ w*R)
    (ω : ReadPair I J τ P P' ι ι')
    (hs : SlowOn R w I (C.N ω.1) (s.dir ς kc ω.1))
    (hr : SlowOn R w J (C.N' ω.2) (r.dir ς kc ω.2)) :
    C.profile.smallVariation ω := by
  intro k x hx y hy
  cases k with
  | none => simp [C.deep_pole ω hx,C.deep_pole ω hy]
  | some a =>
    have hR : 0 < R := by linarith [C.hR]
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have hd := patch_diameter hR hwR (I := I) (J := J) (a := a) (x := x) (y := y)
      (right_ne_zero_of_mul hx') (right_ne_zero_of_mul hy')
    rw [C.mask_eq] at hx' hy'
    have hg (z) : 8*w ≤ rescaledDist R I z + rescaledDist R J z := by
      rw [← depth_eq s.nonempty,← depth_eq r.nonempty]
      linarith [C.gap z]
    have he := two_variation hR hw C.hu (s.dir_unit C.hς kc ω.1) hs (r.dir_unit C.hς kc ω.2) hr
      hg (left_ne_zero_of_mul hx') (left_ne_zero_of_mul hy') hd
    rw [← C.direction_eq ω,← C.direction_eq ω] at he
    have ht := pow_le_pow_left₀ (vecNorm_nonneg _) he 2
    rw [sq_vecNorm,one_pow] at ht
    exact ht

end CollarData

end WeakExchange.JointState
