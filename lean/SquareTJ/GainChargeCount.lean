-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainStrip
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

variable [Mesh] {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (κ : ℝ)

local notation "CI" => cellIdx l v

/-- Both sides of a wall are charged on at most 6l² sites per cell. -/
lemma count_charges (hl : 2 ≤ l) (hL : 2*l ≤ L) (a : Fin 2) (e : Bool)
    (J : T2 L) :
    ((Finset.univ.filter fun x => wallCell l v a x e = J).card : ℝ) ≤
      6 * (l:ℝ)^2 := by
  let S := Finset.univ.filter fun x => wallCell l v a x e = J
  by_cases hm : S.Nonempty
  case neg =>
    change (S.card:ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hm,Finset.card_empty,Nat.cast_zero]
    positivity
  obtain ⟨y,hy⟩ := hm
  have hy' := (Finset.mem_filter.mp hy).2
  let K := wallL l v a y
  have hv (x : T2 L) := valid_wallL l (by omega) (by omega) v x a
  have hs : S ⊆ Finset.univ.filter fun x => wallL l v a x = K := by
    intro x hx
    have he : wallCell l v a x e = wallCell l v a y e := (Finset.mem_filter.mp hx).2.trans hy'.symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    cases e
    · exact he
    · exact nxt_inj l (by omega) (by omega) _ _ a (hv x) (hv y) he
  have hb := Finset.card_le_card hs
  have hk : ValidCell l K := hv y
  rw [(card_wall l hl hL v K a hk).2] at hb
  have h1 := (card_cross l (by omega) hL v K a hk).2.1
  have h2 : gapLen l K a ≤ 3*l := by
    have h3 := (lenCell_bounds l L a.val (K a).val (by omega) (by omega)).2
    have h4 := (lenCell_bounds l L a.val (nxtCell l K a a).val (by omega) (by omega)).2
    unfold gapLen
    omega
  have h : S.card ≤ 6*l^2 := hb.trans ((Nat.mul_le_mul h2 h1).trans_eq (by ring))
  exact_mod_cast h

lemma charge_count_sum (hl : 2 ≤ l) (hL : 2*l ≤ L) (a : Fin 2) (e : Bool) (n : T2 L → ℂ) :
    ∑ x, ‖n (wallCell l v a x e)‖^2 ≤ 6 * (l:ℝ)^2 * ∑ J, ‖n J‖^2 := by
  let f (x : T2 L) := wallCell l v a x e
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := f)
    (fun _ _ => Finset.mem_univ _),Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (count_charges l v hl hL a e J)
    (sq_nonneg ‖n J‖))
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun x hx => congrArg (fun i => ‖n i‖^2) (Finset.mem_filter.mp hx).2

lemma total_charges (hl : 2 ≤ l) (hL : 2*l ≤ L) (a : Fin 2) (n : T2 L → ℂ) :
    ∑ x, (‖n (wallCell l v a x false)‖ + ‖n (wallCell l v a x true)‖)^2 ≤
      24 * (l:ℝ)^2 * ∑ J, ‖n J‖^2 := by
  have he (r s : ℝ) : (r+s)^2 ≤ 2*(r^2+s^2) := by nlinarith [sq_nonneg (r-s)]
  refine (Finset.sum_le_sum fun x _ => he ‖n (wallCell l v a x false)‖ ‖n (wallCell l v a x true)‖).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  linarith only [charge_count_sum l v hl hL a false n,charge_count_sum l v hl hL a true n]

end SquareTJ.Large31
