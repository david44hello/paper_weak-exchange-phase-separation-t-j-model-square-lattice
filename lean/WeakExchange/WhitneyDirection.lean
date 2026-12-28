-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.WhitneyTexture
import Mathlib

/-! # Direction increments for the actual shifted Whitney projections -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardFerro HubbardSurface Whitney

variable {d : Dim} {L kc : ℕ} [NeZero L] {ς : ℝ} {E : Finset (Sites d L)}
    {x y : Sites d L}

theorem whitney_identity_at (hς : 0 < ς) (hI : Eᶜ.Nonempty) (hx : x ∈ E)
    (hr : (torusDist Eᶜ x : ℝ) < ς⁻¹) :
    IsIdentityAt E (whitneyKernel d L ς kc E) x := by
  refine ⟨hx, fun y hy => ?_⟩
  have h := whitneyS_eq_self_of_dist_lt_inv (kc := kc) hς hI hx hr
    (fun z => if z = y then (1:ℝ) else 0)
  rw [whitneyS_eq_sum_kernel] at h
  simpa [mul_ite, hy, eq_comm] using h

private def nearBall (E : Finset (Sites d L)) (b : Sites d L → ℝ) (x : Sites d L) :=
  E.filter fun z => (torusMaxDist x z : ℝ) < b x

private lemma cube_subset_ball (hL : 2 ^ kc ∣ L) (hI : Eᶜ.Nonempty)
    {u : Fin d.toNat → ℤ} {W : Finset (Sites d L)}
    (hW : W ∈ whitneyCubes d L ς kc E u) (hx : x ∈ W) :
    W ⊆ nearBall E (whitneyScale ς kc Eᶜ) x := by
  intro z hz
  refine Finset.mem_filter.mpr ⟨whitneyCubes_subset hW hz, ?_⟩
  obtain ⟨k,hk,hg,_⟩ := whitneyCubes_mem_dyadicGrid hW
  refine lt_of_lt_of_le ?_ (whitney_level_le_scale hL hI hW hk hg hx)
  have hq : 2 ^ k ≤ L := Nat.le_of_dvd (NeZero.pos L) ((Nat.pow_dvd_pow 2 hk).trans hL)
  rcases Finset.mem_image.mp hg with ⟨a,_,he⟩
  subst W
  exact_mod_cast torusMaxDist_lt_of_mem_cube (by positivity) hq hx hz

private lemma cube_direction_le (hς₀ : 0 < ς) (hς₁ : ς ≤ 1)
    (hL : 2 ^ kc ∣ L) (hI : Eᶜ.Nonempty) (hx : x ∈ E) (hy : y ∈ E)
    (hadj : (torusGraph d.toNat L).Adj x y) (f : Sites d L → BlochDir)
    (u : Fin d.toNat → ℤ) :
    let b := whitneyScale ς kc Eᶜ
    ‖cubeMean (whitneyCubeOf d L ς kc E u x) f -
      cubeMean (whitneyCubeOf d L ς kc E u y) f‖ ^ 2 ≤
        ((b x ^ 2 / 32) ^ d.toNat)⁻¹ *
          ∑ z ∈ nearBall E b x, ∑ z' ∈ nearBall E b y, ‖f z - f z'‖ ^ 2 := by
  intro b
  have hxW := self_mem_whitneyCubeOf (ς := ς) (u := u) hL hx
  have hyW := self_mem_whitneyCubeOf (ς := ς) (u := u) hL hy
  have hW := whitneyCubeOf_mem (ς := ς) (u := u) hL hx
  have hV := whitneyCubeOf_mem (ς := ς) (u := u) hL hy
  have hxb : 0 < b x := whitneyScale_pos _ _ _ _
  have hyb : 0 < b y := whitneyScale_pos _ _ _ _
  have hcomp : b x ≤ 2 * b y := whitneyScale_le_two_mul_of_adj hς₀.le hς₁ kc _ hadj
  refine (norm_cubeMean_sub_sq_le ⟨x,hxW⟩ ⟨y,hyW⟩ f).trans ?_
  refine mul_le_mul ?_ ?_
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  · rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have h₁ := (whitney_card_bounds hς₀ hς₁ hL hI hW hxW).1
    have h₂ := (whitney_card_bounds hς₀ hς₁ hL hI hV hyW).1
    refine le_trans ?_ (mul_le_mul h₁ h₂ (pow_nonneg (mul_nonneg (by norm_num) hyb.le) _)
      (Nat.cast_nonneg _))
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    change (b x) ^ 2 / 32 ≤ (1/4 * b x) * (1/4 * b y)
    nlinarith [mul_le_mul_of_nonneg_left hcomp hxb.le]
  · refine (Finset.sum_le_sum fun z _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (cube_subset_ball hL hI hV hyW)
        fun _ _ _ => sq_nonneg _).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (cube_subset_ball hL hI hW hxW)
      fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The sharp-support bond estimate in the first paragraph of Lemma 10.2. -/
theorem whitney_direction (hς₀ : 0 < ς) (hς₁ : ς ≤ 1)
    (hL : 2 ^ kc ∣ L) (hI : Eᶜ.Nonempty) (hx : x ∈ E) (hy : y ∈ E)
    (hadj : (torusGraph d.toNat L).Adj x y) (f : Sites d L → BlochDir) :
    let b := whitneyScale ς kc Eᶜ
    ‖whitneyS d L ς kc E f x - whitneyS d L ς kc E f y‖ ^ 2 ≤
      (16 * 32 ^ d.toNat / b x ^ (2 + 2*d.toNat)) *
        ∑ z ∈ E.filter (fun z => (torusMaxDist x z : ℝ) < b x),
          ∑ z' ∈ E.filter (fun z' => (torusMaxDist y z' : ℝ) < b y),
            ‖f z - f z'‖ ^ 2 := by
  intro b
  let D := ∑ z ∈ nearBall E b x, ∑ z' ∈ nearBall E b y, ‖f z - f z'‖ ^ 2
  let A := ((b x ^ 2 / 32) ^ d.toNat)⁻¹ * D
  have hbx : 0 < b x := whitneyScale_pos _ _ _ _
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA : 0 ≤ A := by unfold A; positivity
  refine (norm_whitneyS_sub_sq_le_of_adj hς₀ hς₁ hL hI hx hy hadj f).trans ?_
  have hsum := Finset.sum_le_sum (s := sepShifts d L ς kc E x y)
    (fun u _ => cube_direction_le hς₀ hς₁ hL hI hx hy hadj f u)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ ((dyadicShifts d kc).card:ℝ)⁻¹))
      (by positivity : 0 ≤ 4 / b x)).trans ?_
  change 4 / b x * (_ * (_ * A)) ≤ 16 * 32 ^ d.toNat / b x ^ (2 + 2*d.toNat) * D
  have hp : sepProb d L ς kc E x y ≤ 4 / b x := lemma_9_1_c hς₀ hς₁ hL hI hx hadj
  rw [← mul_assoc ((dyadicShifts d kc).card:ℝ)⁻¹, mul_comm ((dyadicShifts d kc).card:ℝ)⁻¹,
    ← div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hA)
    (by positivity : 0 ≤ 4 / b x)).trans_eq ?_
  unfold A
  rw [pow_add, pow_mul, div_pow]
  field_simp
  ring

theorem whitney_texture_input (hς₀ : 0 < ς) (hς₂ : ς ≤ 1/2)
    (hL : 2 ^ kc ∣ L) (hI : Eᶜ.Nonempty) :
    IsWhitneyTextureInput E (whitneyKernel d L ς kc E)
      (whitneyScale ς kc Eᶜ) (16 * 32 ^ d.toNat) where
  toIsAveragingKernel := (whitney_markov hL ς E).toIsAveragingKernel
  c_nonneg := by positivity
  one_le_scale := one_le_whitneyScale ς kc Eᶜ
  scale_adj := fun _ _ h =>
    whitneyScale_le_two_mul_of_adj hς₀.le (by linarith) kc Eᶜ h.symm
  scale_local := by
    intro u v huv
    obtain ⟨h₁,h₂⟩ := whitneyScale_comparable_of_le hς₀.le hς₂ kc Eᶜ huv.le
    constructor <;> linarith [whitneyScale_pos ς kc Eᶜ u]
  kernel_range := fun _ _ h => whitneyKernel_eq_zero_of_dist_ge hL hI h
  bond_diff_sq := by
    intro u v hu hv h f
    rw [whitney_application, whitney_application]
    exact whitney_direction hς₀ (by linarith) hL hI hu hv h f

end WeakExchange
