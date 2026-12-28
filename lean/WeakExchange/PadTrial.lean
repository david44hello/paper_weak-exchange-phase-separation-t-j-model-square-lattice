-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.BoxLoss
import Mathlib

/-! # Padding a torus and testing a diagonal observable -/

@[expose] public section
noncomputable section
namespace WeakExchange.Pad
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

variable {d : Dim} {L M h : ℕ} [NeZero L] [NeZero M] {J b ε : ℝ}

/-- Put the smaller torus into the larger one after deleting the periodic
seam. Every new site has the same fixed spin and no hole. -/
lemma trial (hLM : L < M) (hJ : 0 < J) {f : Wave d L}
    (hf : sector d L h f) (hn : nsq f = 1) (N : ℕ) (b ε : ℝ) :
    ∃ F : Wave d M, sector d M h F ∧ nsq F = 1 ∧
      qf (tjMat (stdSign _) (torusGraph d.toNat M) J) F ≤
        qf (tjMat (stdSign _) (torusGraph d.toNat L) J) f + surfaceCost d J * loss d L N ∧
      waveCount d J b ε N f ≤ waveCount d J b ε N F + loss d L N := by
  let H := torusGraph d.toNat M
  let G := torusGraph d.toNat L
  let e := place d hLM
  let K := H.comap e
  have hK : ∀ x y, K.Adj x y ↔ H.Adj (e x) (e y) := fun _ _ => Iff.rfl
  let _ : DecidableRel K.Adj := fun x y => decidable_of_iff _ (hK x y).symm
  obtain ⟨F,hF,h1,hkin,hobs⟩ := extend_occupied e H K hK hJ.le hf hn
  refine ⟨F,hF,h1,hkin.trans ?_,?_⟩
  · refine (omit_edges K G (fun x y => induced_sub hLM) hJ.le hn).trans ?_
    apply add_le_add_right
    refine (mul_le_mul_of_nonneg_left (lost_bonds hLM N K hK)
      (by positivity : 0 ≤ 1 + J/2)).trans ?_
    unfold surfaceCost
    exact le_of_eq (by push_cast; ring)
  · unfold waveCount
    rw [hobs (fun Y => ((middleSites d J b ε N Y).card:ℝ))]
    calc
      _ ≤ ∑ ξ, ‖f ξ‖ ^ 2 * (((middleSites d J b ε N ((holes ξ).map e)).card:ℝ) + loss d L N) :=
        Finset.sum_le_sum fun ξ _ =>
          mul_le_mul_of_nonneg_left (middle_loss hLM J b ε N (holes ξ)) (sq_nonneg _)
      _ = _ := by
        simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
        unfold nsq at hn
        rw [hn,one_mul]

lemma mean_eq (ρ : State d L) (J b ε : ℝ) (N : ℕ) :
    meanMiddle d ρ (8*b) ε (width d J N) N =
      (∑ X, holeSetProb ρ X * ((middleSites d J b ε N X).card:ℝ)) / (torusSites d L:ℝ) := by
  classical
  unfold meanMiddle middleProb
  dsimp only
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ z : Sites d L, if hardMiddle d J b ε N z X then (1:ℝ) else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      unfold hardMiddle
      split_ifs <;> rfl
    _ = _ := by rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]; rfl

/-- Right-hand side after extension. The extensive terms cancel in the
limit at fixed N, leaving only the given error per site. -/
def transfer (d : Dim) (J m A a : ℝ) (N L M h : ℕ) :=
  (A * (rawF d J L h + surfaceCost d J * loss d L N +
    (2 * d.toReal * h - rawF d J M 0 - m*h) + a * torusSites d M) + loss d L N) /
      (torusSites d L:ℝ)

theorem mixed_transfer (hLM : L < M) (hL : IsEvenTorusSize L) (hJ : 0 < J)
    (hh : h ≤ torusSites d L) {A : ℝ} (hA : 0 ≤ A) (a m : ℝ) (N : ℕ)
    (hcount : ∀ f : Wave d M, sector d M h f → nsq f = 1 →
      waveCount d J b ε N f ≤ A * (torusGrand d M J m h f + a * torusSites d M))
    (ρ : State d L) (hρ : IsTJGround d L (4/J) h ρ) :
    meanMiddle d ρ (8*b) ε (width d J N) N ≤ transfer d J m A a N L M h := by
  let B := A * (surfaceCost d J * loss d L N +
    (2 * d.toReal * h - torusF d M (4/J) 0 - m*h) + a * torusSites d M) + loss d L N
  rw [mean_eq,transfer,rawF,rawF,dite_eq_right (NeZero.ne L),dite_eq_right (NeZero.ne M)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine le_trans (mixed_observable hL hh
    (fun X => ((middleSites d J b ε N X).card:ℝ)) A B ?_ ρ hρ) (le_of_eq (by unfold B; ring))
  intro f hf hn
  obtain ⟨F,hF,h1,hkin,hobs⟩ := trial hLM hJ hf hn N b ε
  have hbnd := hcount F hF h1
  rw [torusGrand, grand, h1, mul_one, one_pow, one_mul] at hbnd
  change waveCount d J b ε N f ≤ _
  unfold B
  linarith only [hobs,hbnd,mul_le_mul_of_nonneg_left hkin hA]

end WeakExchange.Pad
