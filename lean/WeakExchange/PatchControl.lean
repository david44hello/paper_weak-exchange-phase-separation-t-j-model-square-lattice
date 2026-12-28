-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.RegularCell
import Mathlib

/-! # Direction changes on active bonds for the one-body construction -/

@[expose] public section
noncomputable section
namespace WeakExchange.PatchSlow
open HubbardCoexistence HubbardFerro HubbardSurface JointState GluePrice

variable {d : Dim} {L : ℕ} [NeZero L] {R w ς ζ η : ℝ} {kc : ℕ}

set_option maxHeartbeats 600000 in
theorem field_control (H : SpinScales d L R w ς ζ η kc) (K : Cells d L R w)
    {W N : Region d L} {p : Pair d L} (u : Spinor)
    (hN : spinNonfullRegion K η W p ⊆ N) (hz : ζ ≤ 1/200)
    {x : Sites d L} (hx : x ∈ outerBand R w W) (a : Fin d.toNat) :
    FieldControl R w W N
      (TruncatedPair.collarTexDir W (Whitney.whitneyKernel d L ς kc Wᶜ) p u) x a := by
  intro hu hg
  have hζ : 3*ζ+1/R ≤ w := by
    linarith [H.hw,(div_le_one (zero_lt_one.trans_le H.hR)).mpr H.hR]
  let y := x + Pi.single a 1
  have hw : 24 ≤ w := H.hw
  have hp : 0 < w := by linarith
  have hr : 0 < R := by linarith [H.hR]
  have ha : torusMaxDist x y ≤ 1 := torusMaxDist_add_single_le_one x a
  have hd : (torusMaxDist x y:ℝ)/R ≤ 1/R :=
    div_le_div_of_nonneg_right (by exact_mod_cast ha) hr.le
  have hxN : x ∉ N := by
    intro hb
    rcases hg with hxg|hyg
    · exact hxg (gWeight_eq_zero_of_mem hr hb)
    · refine hyg (gWeight_eq_zero_of_near hr hb ?_)
      rw [torusMaxDist_comm']
      exact le_trans (by exact_mod_cast ha) H.hR
  obtain ⟨hxW,hx5⟩ := Finset.mem_filter.mp hx
  obtain ⟨z,_,hxz,hf⟩ := exists_spinFullOn_of_notMem K hN hxN (Finset.mem_compl.mp hxW) hx5
  obtain ⟨v,hp₀,hs⟩ := hf
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((abs_rescaledDist_sub_le hr W x y).trans hd)
  change w < rescaledDist R W x ∨ w < rescaledDist R W y at hu
  have ht : 3*ζ ≤ rescaledDist R W x ∧ 3*ζ ≤ rescaledDist R W y := by
    rcases hu with h|h <;> constructor <;> linarith
  have hxx : (torusMaxDist x x:ℝ)/R ≤ w/16 := by
    rw [torusMaxDist_self',Nat.cast_zero,zero_div]
    linarith
  have hxy : (torusMaxDist x y:ℝ)/R ≤ w/16 := by linarith [(div_le_one hr).mpr H.hR]
  obtain ⟨hm,hx₀⟩ := near_mean_oneBody H hp₀ hs (near_box hr (by linarith) hxz hxx) ht.1
  have hy₀ := (near_mean_oneBody H hp₀ hs (near_box hr (by linarith) hxz hxy) ht.2).2
  let M := Whitney.whitneyS d L ς kc Wᶜ (fun z => blochVec (p.χ z))
  have hd₀ : euclidNorm3 (scaledGrad a R M x) ≤ (w^3)⁻¹ :=
    (Finset.single_le_sum (f := fun i => euclidNorm3 (scaledGrad i R M x))
      (fun _ _ => euclidNorm3_nonneg _) (Finset.mem_univ a)).trans
      ((le_add_of_nonneg_left (euclidNorm3_nonneg _)).trans hm)
  have hd₁ : R * euclidNorm3 (M y - M x) ≤ (w^3)⁻¹ := by
    rw [← abs_of_pos hr,← euclidNorm3_smul]
    exact hd₀
  let S := Whitney.whitneyKernel d L ς kc Wᶜ
  have he (z : Sites d L) (hz : 3/4 ≤ euclidNorm3 (M z)) :
      TruncatedPair.collarTexDir W S p u z = unitVec3 (M z) := by
    have hM : TruncatedPair.smoothedBloch Wᶜ S p.χ z = M z :=
      smoothedBloch_whitneyKernel_eq_whitneyS ς kc Wᶜ p.χ z
    have hgt : 1 / 2 < euclidNorm3 (TruncatedPair.smoothedBloch Wᶜ S p.χ z) := by
      rw [hM]; linarith
    rw [collarTexDir_eq_unitVec3 W S p u hgt,hM]
  change R * euclidNorm3 (TruncatedPair.collarTexDir W S p u x -
    TruncatedPair.collarTexDir W S p u y) ≤ _
  rw [he x hx₀,he y hy₀,
    show unitVec3 (M x) - unitVec3 (M y) = -(unitVec3 (M y) - unitVec3 (M x)) by abel,
    euclidNorm3_neg]
  have hv : 0 < euclidNorm3 (M y) := by change 3/4 ≤ euclidNorm3 (M y) at hy₀; linarith
  refine le_trans (mul_le_mul_of_nonneg_left
    (euclidNorm3_unitVec3_sub_le hv (show 0 < euclidNorm3 (M x) by dsimp [M]; linarith)) hr.le) ?_
  rw [mul_left_comm,div_eq_mul_one_div (3:ℝ),one_div]
  exact mul_le_mul ((div_le_iff₀ hv).mpr (by change 3/4 ≤ euclidNorm3 (M y) at hy₀; linarith))
    hd₁ (mul_nonneg hr.le (euclidNorm3_nonneg _)) (by norm_num)

end WeakExchange.PatchSlow
