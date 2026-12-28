-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainChargeCount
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

omit [Mesh] [NeZero L] in
private lemma average_square (S : Finset (T2 L)) (F : T2 L → ℂ) :
    ‖(∑ x ∈ S, F x)/(S.card : ℂ)‖^2 ≤ (S.card:ℝ)⁻¹ * ∑ x ∈ S, ‖F x‖^2 := by
  by_cases hs : S.card = 0
  · simp [hs]
  have h0 : (0:ℝ) < S.card := by exact_mod_cast (Nat.pos_of_ne_zero hs)
  have h1 : ‖∑ x ∈ S,F x‖^2 ≤ (S.card:ℝ) * ∑ x ∈ S, ‖F x‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
  rw [norm_div,Complex.norm_natCast,div_pow]
  exact (div_le_div_of_nonneg_right h1 (sq_nonneg _)).trans_eq (by field_simp)

variable (N : T2 L → T2 L → ℂ) (n : T2 L → ℂ)

/-- Covers any further mask on the cell averages. -/
def AverageNoise : Prop :=
  ∀ J : T2 L, n J ≠ 0 → Calm l v Y ω J ∧
    n J = (∑ x ∈ fullCell l v J \ (ω J).2, N J x) /
      ((fullCell l v J \ (ω J).2).card : ℂ)

def selfNoise (x : T2 L) : ℝ :=
  if Calm l v Y ω (CI x) then ‖N (CI x) x‖^2 else 0

lemma selfNoise_nn (x : T2 L) : 0 ≤ selfNoise l v Y ω N x := by
  unfold selfNoise; split_ifs <;> positivity

lemma avg_noise_cell (hl : 1 ≤ l) (hL : l ≤ L) (hn : AverageNoise l v Y ω N n) (J : T2 L) :
    (l:ℝ)^2 * ‖n J‖^2 ≤ 2 * ∑ x ∈ fullCell l v J, selfNoise l v Y ω N x := by
  by_cases hj : n J = 0
  · rw [hj,norm_zero,zero_pow two_ne_zero,mul_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => selfNoise_nn ..)
  obtain ⟨hcalm,he⟩ := hn J hj
  let D := fullCell l v J
  let S := D \ (ω J).2
  have hD : D.Nonempty := by
    by_contra h
    have hs : S = ∅ := by unfold S; rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp
    apply hj
    change n J = (∑ x ∈ S,N J x)/(S.card:ℂ) at he
    simpa [hs] using he
  obtain ⟨x,hx⟩ := hD
  have hx' := index_of_mem l v J x hx
  have hsize : l^2 ≤ D.card := by
    unfold D; rw [← hx']; exact (Flex.card_fullCell l hl hL v x).1
  have hcard : D.card ≤ S.card + (ω J).2.card := by
    refine (Finset.card_le_card (show D ⊆ S ∪ (ω J).2 from ?_)).trans (Finset.card_union_le _ _)
    intro z hz
    by_cases hm : z ∈ (ω J).2
    · exact Finset.mem_union.mpr (.inr hm)
    · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨hz,hm⟩))
  have hhalf : l^2 ≤ 2*S.card := by have := hcalm.2; omega
  have hhalf' : (l:ℝ)^2 ≤ 2*(S.card:ℝ) := by exact_mod_cast hhalf
  have hpos : (0:ℝ) < S.card := by
    have : (0:ℝ) < l := by exact_mod_cast (show 0 < l from hl)
    nlinarith
  have h2 : ∑ z ∈ S, ‖N J z‖^2 ≤ ∑ z ∈ D, selfNoise l v Y ω N z := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (show S ⊆ D from Finset.sdiff_subset) fun _ _ _ => selfNoise_nn ..)
    refine Finset.sum_congr rfl fun z hz => ?_
    unfold selfNoise
    rw [index_of_mem l v J z (Finset.mem_sdiff.mp hz).1,ite_eq_left hcalm]
  have ha : ‖n J‖^2 ≤ (S.card:ℝ)⁻¹ * ∑ z ∈ S, ‖N J z‖^2 := by
    rw [he]; exact average_square S _
  calc _ ≤ 2*(S.card:ℝ) * ((S.card:ℝ)⁻¹ * ∑ z ∈ S, ‖N J z‖^2) :=
      mul_le_mul hhalf' ha (sq_nonneg _) (by positivity)
    _ = 2 * ∑ z ∈ S, ‖N J z‖^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by norm_num)

theorem avg_noise_total (hl : 2 ≤ l) (hL : 2*l ≤ L) (hn : AverageNoise l v Y ω N n) (a : Fin 2) :
    ∑ x, (‖n (wallCell l v a x false)‖ + ‖n (wallCell l v a x true)‖)^2 ≤
      48 * ∑ z, selfNoise l v Y ω N z := by
  have h := Finset.sum_le_sum fun J (_ : J ∈ Finset.univ) =>
    avg_noise_cell l v Y ω N n (by omega) (by omega) hn J
  rw [← Finset.mul_sum,← Finset.mul_sum] at h
  have he : (∑ J, ∑ z ∈ fullCell l v J, selfNoise l v Y ω N z) =
      ∑ z, selfNoise l v Y ω N z :=
    Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := CI) (fun _ _ => Finset.mem_univ _) _
  rw [he] at h
  exact (total_charges l v hl hL a n).trans (by linarith only [h])

end SquareTJ.Large31
