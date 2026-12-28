-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Sec7VolumeConclusion

/-!
# Flipped sites inside the retained region

Apply the vanishing-set estimate box by box, then average the square-root
term using the total retained volume and boundary estimates.
-/

@[expose] public section
noncomputable section

namespace HubbardSurface.Sec7

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface.Sec1
open HubbardTexture (TorMom)
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ComplexConjugate ENNReal

namespace Retained

variable {d : Dim} {L : ℕ} [NeZero L] {R : ℝ} {h : ℕ} (A : Retained d L R h)


def flips (a : A.Label) := A.B_flip a.1 a.2 ∩ A.Ωs a.1
def flipCount (k : A.BoxIndex) : ℝ := (A.flips k.1 ∩ A.Q k.1.1 k.2).card
def flipVolume := (R ^ d.toNat)⁻¹ * A.avg A.flipCount

lemma flips_le (k : A.BoxIndex) :
    fermiRho d A.n₀ A.s₀ (kappaConst d * R ^ (-2 : ℤ)) * A.flipCount k ≤
      A.error k + A.C₃ * fermiRho d A.n₀ A.s₀ (kappaConst d * R ^ (-2 : ℤ)) *
        (A.V k ^ (1 / 2 : ℝ) * A.boundary k ^ (1 / 2 : ℝ)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hvan, _⟩ := A.cells k.1.1
  let F := A.flips k.1 ∩ A.Q k.1.1 k.2
  have hsub : F ⊆ A.Ωs k.1.1 ∩ A.Q k.1.1 k.2 := by
    intro x hx
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).2, hb⟩
  let S := liftTorusBox d L (A.center k.1.1 k.2) F
  have hs : S ⊆ A.Ω k.1.1 k.2 := Finset.image_subset_image hsub
  have hc : (S.card : ℝ) = A.flipCount k := congrArg Nat.cast
    (liftTorusBox_card_and_inv d L (A.side_lt k.1.1 k.2) (A.center k.1.1 k.2)
      (show F ⊆ A.Q k.1.1 k.2 from Finset.inter_subset_right)).1
  have ha := A.control _ _ _ (A.unit k.1 k.2) (A.admissible k.1 k.2)
  have hv := ha.2.2.2.2.2.2.2 S hs (hvan k.1.2 k.2)
  rw [← hc, ← Real.mul_rpow (A.V_nonneg k) (A.boundary_nonneg k)]
  exact hv.trans (add_le_add ha.2.1 le_rfl)

lemma flip_volume_bound :
    A.scaledDensity * A.flipVolume ≤ A.avg A.error +
      A.C₃ * A.scaledDensity * Real.sqrt (A.scaledVolume * A.scaledBoundary) := by
  let r := (R ^ d.toNat)⁻¹
  let F := fermiRho d A.n₀ A.s₀ (kappaConst d * R ^ (-2 : ℤ))
  have hr : 0 < r := inv_pos.mpr (pow_pos A.Rpos _)
  have hf : 0 ≤ F := integral_nonneg fun _ => by unfold fermiInd; split <;> norm_num
  have hscale : A.scaledDensity * r = F := by
    unfold scaledDensity r
    rw [mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ A.Rpos.ne'), one_mul]
  have hsqrt : Real.sqrt (A.scaledVolume * A.scaledBoundary) =
      r * Real.sqrt (A.avg A.V * A.avg A.boundary) := by
    unfold scaledVolume scaledBoundary
    rw [mul_mul_mul_comm, Real.sqrt_mul (mul_nonneg hr.le hr.le), Real.sqrt_mul_self hr.le]
  let g (k : A.BoxIndex) := A.V k ^ (1 / 2 : ℝ) * A.boundary k ^ (1 / 2 : ℝ)
  have hcs : A.avg g ≤ Real.sqrt (A.avg A.V * A.avg A.boundary) :=
    step1_weighted_rpow_half_cs A.wBox A.V A.boundary A.wBox_nonneg A.V_nonneg A.boundary_nonneg
  have he : A.scaledDensity * A.flipVolume = F * A.avg A.flipCount := by
    unfold flipVolume
    rw [← mul_assoc, hscale]
  rw [he, hsqrt, ← mul_assoc, mul_assoc A.C₃, hscale]
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hcs (mul_nonneg A.hC₃.le hf)))
  unfold avg
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_left_comm F, mul_left_comm (A.C₃ * F), ← mul_add]
  exact mul_le_mul_of_nonneg_left (A.flips_le k) (A.wBox_nonneg k)

def localFlips (B : ℝ) (k : A.BoxIndex) (x : Site d.toNat L) :=
  (R ^ d.toNat)⁻¹ * (((A.flips k.1 ∩ typicalWindowBox d L R B x).card : ℕ) : ℝ)

lemma localFlips_nonneg (B : ℝ) (k : A.BoxIndex) (x : Site d.toNat L) :
    0 ≤ A.localFlips B k x :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg A.Rpos.le _)) (Nat.cast_nonneg _)

lemma small_in_large {ℓ : ℝ} (hℓ : 0 < ℓ) (hw : 4 * (ℓ + 3) ≤ A.t)
    (x : Site d.toNat L) :
    typicalWindowBox d L R (ℓ + 2) x ⊆ windowBox d L R A.t x :=
  typicalWindowBox_sub_windowBox d L A.Rpos (by positivity) (by linarith)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) A.Rpos.le) A.hL) x

lemma localFlips_bound {ℓ : ℝ} (hℓ : 0 < ℓ) (hw : 4 * (ℓ + 3) ≤ A.t) :
    A.centerAvg (A.localFlips (ℓ + 2)) ≤
      ((R ^ d.toNat)⁻¹ * ((typicalWindowBox d L R (ℓ + 2) 0).card : ℝ)) * A.flipVolume := by
  let B := typicalWindowBox d L R (ℓ + 2)
  let r := (R ^ d.toNat)⁻¹
  have hr : 0 ≤ r := inv_nonneg.mpr (pow_nonneg A.Rpos.le _)
  have hpt (k : A.BoxIndex) :
      ∑ x ∈ A.plateau k.1.1 k.2, A.localFlips (ℓ + 2) k x ≤
        r * ((B 0).card : ℝ) * A.flipCount k := by
    let F := A.flips k.1 ∩ A.Q k.1.1 k.2
    have he (x) (hx : x ∈ A.plateau k.1.1 k.2) : A.flips k.1 ∩ B x = F ∩ B x := by
      have hs := (A.small_in_large hℓ hw x).trans (A.window_in_Q k hx)
      ext y
      simp only [F, Finset.mem_inter]
      exact ⟨fun h => ⟨⟨h.1, hs h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    have hh := typicalWindowBox_mass_transport d L R (ℓ + 2) F (fun _ => 1)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hh
    unfold localFlips
    rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hr
    refine le_trans ?_ (le_of_eq hh)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Nat.cast_nonneg _) |>.trans' (le_of_eq
        (Finset.sum_congr rfl fun x hx => congrArg (fun T => (Finset.card T : ℝ)) (he x hx)))
  unfold centerAvg flipVolume avg
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hle := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hpt k) (A.wBox_nonneg k)) hr
  exact hle.trans (le_of_eq (by unfold B r; ring))

end Retained


namespace RegularSequence
variable {d : Dim} {L : ℕ → ℕ} [∀ n, NeZero (L n)] {R : ℕ → ℝ} {h : ℕ → ℕ}
  {A : ∀ n, Retained d (L n) (R n) (h n)}

variable {ℓ : ℝ} (H : RegularSequence d ℓ A)
include H

lemma flips : Tendsto (fun n => (A n).flipVolume) atTop (𝓝 0) := by
  have hρ := rhoStarConst_pos d
  have he := (H.errors.add (((H.density.const_mul (A 0).C₃).mul
    (H.volume.mul H.boundary).sqrt))).div H.density hρ.ne'
  simp only [mul_zero, Real.sqrt_zero, add_zero, zero_div] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun n => mul_nonneg (inv_nonneg.mpr (pow_nonneg (A n).Rpos.le _))
      ((A n).avg_nonneg (f := (A n).flipCount) (fun k => Nat.cast_nonneg _))) ?_
  filter_upwards [H.density.eventually (lt_mem_nhds hρ)] with n hn
  rw [Pi.div_apply, le_div_iff₀ hn, mul_comm]
  have hb := (A n).flip_volume_bound
  rw [(H.constants n).2.2] at hb
  exact hb

lemma local_flips (hℓ : 0 < ℓ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n) atTop atTop) :
    Tendsto (fun n => (A n).centerAvg ((A n).localFlips (ℓ + 2))) atTop (𝓝 0) := by
  have hc := (typicalWindow_scaled_card_tendsto d (show 0 < ℓ + 2 by positivity)
    L R (fun n => (A n).Rpos) hR hLR).mul H.flips
  rw [mul_zero] at hc
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
    (fun n => (A n).centerAvg_nonneg fun k x _ => (A n).localFlips_nonneg _ k x)
    (fun n => (A n).localFlips_bound hℓ (H.width n))

end RegularSequence
end HubbardSurface.Sec7
