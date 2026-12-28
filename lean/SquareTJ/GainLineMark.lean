-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainCount
public import SquareTJ.GainObs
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
variable (a : Fin 2) (gl gr u : T2 L → ℂ)

lemma lineG_osc (hl : 5 ≤ l) (hL : l ≤ L) {x z : T2 L} (he : CI x = CI z) :
    ‖lineG l v a gl gr x - lineG l v a gl gr z‖ ≤ ‖gr (CI z) - gl (CI z)‖ := by
  obtain ⟨hx,hx'⟩ := relPos_mem (v := v) (a := a) hl hL x
  obtain ⟨hz,hz'⟩ := relPos_mem (v := v) (a := a) hl hL z
  have heq : lineG l v a gl gr x - lineG l v a gl gr z =
      ((relPos l v a x - relPos l v a z : ℝ):ℂ) * (gr (CI z) - gl (CI z)) := by
    unfold lineG
    rw [he, Complex.ofReal_sub]; ring
  rw [heq,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)

omit [Mesh] in
private lemma price_three (x y z : ℂ) (r : ℝ) (h : ‖x-y‖ ≤ r) :
    ‖x‖^2 ≤ 3 * (r^2 + ‖y-z‖^2 + ‖z‖^2) := by
  have h1 : ‖x‖ ≤ r + ‖y-z‖ + ‖z‖ := by
    have h2 := norm_add_le (x-y) (y-z)
    rw [sub_add_sub_cancel] at h2
    have h3 := norm_add_le (x-z) z
    rw [sub_add_cancel] at h3
    linarith
  have h4 := pow_le_pow_left₀ (norm_nonneg x) h1 2
  linarith [sq_nonneg (r-‖y-z‖),sq_nonneg (r-‖z‖),sq_nonneg (‖y-z‖-‖z‖)]

def linePrice (z : T2 L) : ℝ :=
  ‖gr (CI z) - gl (CI z)‖^2 + ‖lineG l v a gl gr z - u z‖^2 +
    if badArea l v Y ω κ z then ‖u z‖^2 else 0

def lineCharge (x : T2 L) : ℝ :=
  if Marked 1 κ l v (wildArea l v Y ω κ) (noFlip ω) x then ‖lineG l v a gl gr x‖^2 else 0

lemma charge_cell (hl : 5 ≤ l) (hL : 2*l ≤ L) (J : T2 L) :
    ∑ x ∈ fullCell l v J, lineCharge l v Y ω κ a gl gr x ≤
      24 / l * ∑ z ∈ fullCell l v J, linePrice l v Y ω κ a gl gr u z := by
  by_cases hem : (fullCell l v J).Nonempty
  case neg => simp [Finset.not_nonempty_iff_eq_empty.mp hem]
  obtain ⟨t,ht⟩ := hem
  have het := index_of_mem l v J t ht
  have hj : ValidCell l J := het ▸ valid_cellIdx l (by omega) (by omega) v t
  have hc : l^2 ≤ (fullCell l v J).card := by
    rw [← het]
    exact (Flex.card_fullCell l (by omega) (by omega) v t).1
  let D := fullCell l v J
  let M := fun x => Marked 1 κ l v (wildArea l v Y ω κ) (noFlip ω) x
  let H := linePrice l v Y ω κ a gl gr u
  let F := lineCharge l v Y ω κ a gl gr
  have hn : ∀ z, 0 ≤ H z := fun z => by unfold H linePrice; split_ifs <;> positivity
  have hh : 0 ≤ ∑ z ∈ D, H z := Finset.sum_nonneg fun z _ => hn z
  have h1 : ∀ x ∈ D, ∀ z ∈ D, F x ≤ (if M x then (1:ℝ) else 0) * (3 * H z) := by
    intro x hx z hz
    by_cases hm : M x
    · have he := (index_of_mem l v J x hx).trans (index_of_mem l v J z hz).symm
      have hb := marked_bad l v Y ω κ (by omega) (by omega) hm he.symm
      unfold F H lineCharge linePrice
      rw [ite_eq_left hm, ite_eq_left hm,one_mul,ite_eq_left hb]
      exact price_three _ _ _ _ (lineG_osc l v a gl gr hl (by omega) he)
    · unfold F lineCharge
      rw [ite_eq_right hm,ite_eq_right hm,zero_mul]
  have h2 : ∀ x ∈ D, (D.card:ℝ)*F x ≤ (if M x then (1:ℝ) else 0) * (3 * ∑ z ∈ D, H z) := by
    intro x hx
    have h := Finset.sum_le_sum fun z hz => h1 x hx z hz
    rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,← Finset.mul_sum] at h
    exact h
  have h3 := Finset.sum_le_sum fun x hx => h2 x hx
  rw [← Finset.mul_sum, ← Finset.sum_mul] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_right (marked_count l v ω κ
    (by omega) hL J hj (wildArea l v Y ω κ)) (by positivity))
  have hf : 0 ≤ ∑ x ∈ D, F x := Finset.sum_nonneg fun x _ => by
    unfold F lineCharge; split_ifs <;> positivity
  have hlr : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hh' := (mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (l:ℝ)^2 ≤ D.card) hf).trans h4
  refine (mul_le_mul_iff_right₀ (sq_pos_of_pos hlr)).mp ?_
  exact hh'.trans_eq (by field_simp; norm_num; rfl)

theorem line_charge (hl : 5 ≤ l) (hL : 2*l ≤ L) :
    ∑ x, lineCharge l v Y ω κ a gl gr x ≤
      24 / l * ∑ z, linePrice l v Y ω κ a gl gr u z := by
  have h (f : T2 L → ℝ) : (∑ J, ∑ x ∈ fullCell l v J, f x) = ∑ x, f x :=
    Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := CI)
      (fun _ _ => Finset.mem_univ _) f
  rw [← h (lineCharge l v Y ω κ a gl gr), ← h (linePrice l v Y ω κ a gl gr u),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun J _ => charge_cell l v Y ω κ a gl gr u hl hL J

end SquareTJ.Large31
