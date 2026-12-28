-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainEndpoints
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (alpha0)

variable {L : ℕ} [NeZero L]


local notation "μ" => allMeasure (T2 L) (T2 L)
variable [Mesh] {b l K : ℕ} {θ κ : ℝ} {F : Fam L}


def freeMean (b l : ℕ) (κ δ : ℝ) (F : Fam L) :=
  volumeMean (fun v => ∑ Y, adjusted l v F b κ δ Y)

def gradMean (b l : ℕ) (κ : ℝ) (F : Fam L) :=
  volumeMean (fun v => ∑ Y, avgG l v F b κ Y)

lemma mean_split (δ : ℝ) :
    volumeMean (fun v => internal l v F b δ) =
      freeMean b l (wallK l) δ F + alpha0 * gradMean b l (wallK l) F := by
  unfold volumeMean internal freeMean gradMean
  simp only [volumeMean,Finset.sum_add_distrib,← Finset.mul_sum,add_div,mul_div_assoc,wallK]

lemma gradMean_nn : 0 ≤ gradMean b l κ F :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => avgG_nn ..) (sq_nonneg _)

omit [Mesh] in
lemma envelope_nonneg {f : RowFn L} {e : ℝ} (h : Covers f e) (hf : ∀ v Y ω, 0 ≤ f v Y ω) :
    0 ≤ e := by
  obtain ⟨H,hh,_,hu⟩ := h
  have hn : 0 ≤ (L:ℝ)^2 * e := le_trans (Finset.sum_nonneg fun v _ =>
    Finset.sum_nonneg fun Y _ => integral_nonneg fun ω => (hf v Y ω).trans (hh v Y ω)) hu
  have := NeZero.pos L
  exact nonneg_of_mul_nonneg_right hn (by positivity)

omit [Mesh] in
private lemma preserve_coeff {e j f g T δ : ℝ}
    (hd : 0 < δ) (hd1 : δ ≤ 1/4) (hp : 0 ≤ e) (hg : 0 ≤ g)
    (hm : f + alpha0*g ≤ T) (ht : 0 ≤ T)
    (he : e ≤ (1+2*δ)*f + δ*T) (hj : j ≤ (1+6*δ)*g + δ*T) :
    e + alpha0*j ≤ f + alpha0*g + 64 * (δ/4) * T := by
  unfold alpha0 at *
  have hlow : -δ*T ≤ f := by
    by_cases hf : f < 0
    · linarith only [he,hp,mul_nonpos_of_nonneg_of_nonpos hd.le hf.le]
    · exact le_trans (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)) (le_of_not_gt hf)
  have hcap : 0.466*g ≤ 2*T := by linarith only [hm,hlow,mul_le_mul_of_nonneg_right hd1 ht,ht]
  have htop : f ≤ T := by linarith only [hm,hg]
  linarith only [he,hj,mul_le_mul_of_nonneg_left htop hd.le,
    mul_le_mul_of_nonneg_left hcap hd.le,mul_nonneg hd.le ht]

theorem residual_intro {δ T : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1/4)
    (hl : 1 ≤ l) (hb : 1 ≤ b) (hL : 8*b+4 ≤ L)
    (ht : kinG F ≤ T) (hf : ∀ Y, IsHoleFamily Y (F Y))
    (he : Covers (amount (bothAt b l K θ (wallK l) F) Bill.free)
      ((1+2*δ)*freeMean b l (wallK l) δ F + δ*T))
    (hj : Covers (amount (bothAt b l K θ (wallK l) F) Bill.jump)
      ((1+6*δ)*gradMean b l (wallK l) F + δ*T))
    {s : ℝ}
    (hw : Covers (amount (bothAt b l K θ (wallK l) F) Bill.weak) ((δ/4)^3*l*T))
    (hr : Covers (amount (bothAt b l K θ (wallK l) F) Bill.error) (δ/4*s*l*T)) :
    Residual (bothAt b l K θ (wallK l) F) 64 (δ/4) l s T
      (volumeMean (fun v => internal l v F b δ)) := by
  have hm := (internal_mean_le hl hb hL hf hd hd1).trans ht
  rw [mean_split] at hm
  have hn := envelope_nonneg he (by
    intro v Y ω
    simp only [amount,bothAt,Bill.both,billAt,endEnergy]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have hn' := envelope_nonneg hj (by
    intro v Y ω
    simp only [amount,bothAt,Bill.both,billAt,endJump]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  refine ⟨⟨_,_,hn,hn',he,hj,?_⟩,hw,hr⟩
  rw [mean_split]
  exact preserve_coeff hd hd1 hn gradMean_nn hm ((kinG_nonneg _).trans ht) le_rfl le_rfl

end SquareTJ.Large31
