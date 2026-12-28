-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CollarNonfullPrice2D
public import SquareTJ.CollarFullKeepBox2D
import Mathlib

/-! # Full cells assigned to the non-full region near a hot cube -/

@[expose] public section
noncomputable section
namespace SquareTJ.Collar2D.TruncatedPair
open WeakExchange WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open scoped BigOperators Classical

open HubbardTexture (sq2)
variable {L q kc : ℕ} {μ ς ζ : ℝ} [NeZero L] {R w η : ℝ} {I O H : Region .d2 L}

variable {N : Region .d2 L} {K : Cells .d2 L R w} {z : Sites .d2 L}

lemma forced_zero (hi : I.Nonempty) (hr : 1 ≤ R)
    (hN : K.box z ⊆ N) {x : Sites .d2 L} (hx : x ∈ K.box z)
    (hd : 3 ≤ rescaledDist R I x) (S₀ : Region .d2 L)
    {y : Sites .d2 L} (hy : torusMaxDist x y ≤ 1) :
    FullKeep.weight R w I N S₀ y = 0 := by
  have hr' := zero_lt_one.trans_le hr
  have hle : (torusMaxDist x y:ℝ) ≤ R := (Nat.cast_le_one.mpr hy).trans hr
  have h₂ : 2 ≤ rescaledDist R I y := by
    have h := (abs_le.mp (abs_rescaledDist_sub_le hr' I x y)).2
    linarith [(div_le_one hr').mpr hle]
  have hye : y ∈ Iᶜ := by
    refine Finset.mem_compl.mpr fun h => ?_
    rw [rescaledDist_eq_zero_of_mem R h] at h₂
    linarith
  rw [FullKeep.weight_eq hi hye,keepWeight_eq_zero_of_near_𝔑 hr' (hN hx)
    (by rw [torusMaxDist_comm']; exact hle) h₂,zero_mul]

lemma forced_restrict (hi : I.Nonempty) (hr : 1 ≤ R) (hN : K.box z ⊆ N)
    (ζ : ℝ) (S₀ : Region .d2 L) :
    let Y := farBox K I ζ z
    let φ := FullKeep.weight R w I N S₀
    targetBulkEnergy .d2 R φ Y =
      targetBulkEnergy .d2 R φ (Y ∩ EmptyBand.shell K I z 0 3) := by
  intro Y φ
  unfold targetBulkEnergy
  refine congrArg (· / R^Dim.d2.toNat) (Finset.sum_subset Finset.inter_subset_left ?_).symm
  intro x hx hn
  obtain ⟨hK,ho⟩ := Finset.mem_inter.mp (farBox_subset K I ζ z hx)
  have hd : 3 ≤ rescaledDist R I x := by
    refine le_of_not_ge fun h => hn (Finset.mem_inter.mpr ⟨hx,Finset.mem_filter.mpr ⟨hK,
      Finset.mem_compl.mp (Finset.mem_filter.mp ho).1,
      rescaledDist_nonneg (zero_lt_one.trans_le hr) I x,h⟩⟩)
  have h₀ : φ x = 0 := forced_zero hi hr hN hK hd S₀ (by simp)
  have h₁ (a : Fin Dim.d2.toNat) : φ (x + Pi.single a 1) = 0 :=
    forced_zero hi hr hN hK hd S₀ (torusMaxDist_add_single_le_one x a)
  simp [h₀,h₁]

def forcedFactor :=
  1 + rhoStarConst .d2 * (2*hotKeepLipConst^2) * 8100 + EmptyBand.seaFactor

lemma forcedFactor_pos : 0 < forcedFactor := by
  unfold forcedFactor
  have := Sec1.rhoStarConst_pos .d2
  have := EmptyBand.seaFactor_pos
  positivity

theorem forced_price (hsc : SpinScales .d2 L R w ς ζ η kc)
    (hb : FullKeep.Bound .d2 L R w ς ζ η μ kc) (hi : I.Nonempty)
    (hN : K.box z ⊆ N) (S₀ : Region .d2 L) (p : Pair .d2 L) (hf : p.full R η (K.large z))
    {u : Spinor} (hu : sq2 u = 1)
    (h2q : 2*q < L) (hq : 1000*w*R ≤ q)
    (hp : ∀ x : Sites .d2 L, ∀ j, ((planes .d2 I (cube q x) j).card:ℝ) ≤ 10) :
    cellPrice K μ ς ζ kc I N S₀ p u z ≤ forcedFactor * w^1 := by
  have hr := zero_lt_one.trans_le hsc.hR
  have hw := hsc.hw
  have hsea := EmptyBand.localSea_collar_le K z hsc.hR hw h2q hq hp
    (kernel ς kc I) p hi hN hu
  have hf' := FullKeep.box_le hb hi K z p hf N S₀
  rw [forced_restrict hi hsc.hR hN ζ S₀] at hf'
  let φ := FullKeep.weight R w I N S₀
  let Y := farBox K I ζ z ∩ EmptyBand.shell K I z 0 3
  have hY : Y ⊆ away .d2 ((7/2)*ζ*R) I := Finset.inter_subset_left.trans
    ((farBox_away K I ζ z).trans Finset.inter_subset_right)
  have ht := gradient_cap (Y := Y) (D := hotKeepLipConst) φ hr
    (fun x hx a => FullKeep.weight_lipschitz hi hr (by linarith) hsc.thick hY N S₀ a x hx)
  have hv := EmptyBand.shell_vol K z hsc.hR hw h2q hq hp (le_refl (0:ℝ))
    (by norm_num : (0:ℝ) ≤ 3) (by linarith)
  have hv' : (Y.card:ℝ)/R^2 ≤ 8100*w^1 := by
    have h : (Y.card:ℝ)/R^2 ≤ vol .d2 R (EmptyBand.shell K I z 0 3) :=
      div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)) (by positivity)
    exact h.trans (hv.trans (by rw [pow_one, pow_one]; linarith))
  let D := rhoStarConst .d2 * (2*hotKeepLipConst^2)
  have hD : 0 ≤ D := by unfold D; have := Sec1.rhoStarConst_pos .d2; positivity
  have ht' : targetBulkEnergy .d2 R φ Y ≤ D * (8100*w^1) := by
    refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hv' hD))
    rw [add_div]
    refine le_trans (add_le_of_nonpos_left ?_) (le_of_eq ?_)
    · exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Sec1.exchangeDensity_pos .d2).le)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
    · unfold D; ring
  unfold cellPrice forcedFactor
  unfold D φ Y at ht'
  unfold farBox at hf' ht'
  linarith only [hsea,hf',ht',show 1 ≤ w^1 by rw [pow_one]; linarith]

end SquareTJ.Collar2D.TruncatedPair
