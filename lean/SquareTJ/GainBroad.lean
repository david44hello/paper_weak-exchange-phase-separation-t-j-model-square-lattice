-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradLongCellMeanV
public import WeakExchange.FlexBonds
import all HubbardDoping.Body.Bonds
import all HubbardDoping.Body.Reduce
import Mathlib

/-! The small coefficient in the mean over translations of weak bonds
with a threshold proportional to the area of each cell. -/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond

open MeasureTheory

open Classical in
def broadE [Mesh] {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (a : Fin 2) (x : T2 L) : ℝ :=
  if weakBond l v κ ω Y a x then
    ‖amplAt l v Y g ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0

set_option maxHeartbeats 650000 in
/-- The mean bound for all weak bonds allowed by the area threshold.
Only the angular constraint carries κ. -/
theorem broad_mean : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (κ : ℝ) (f : Fam L),
    8 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 → (∀ Y, IsHoleFamily Y (f Y)) →
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a, ∑ x, ∫ ω, broadE κ l v Y (f Y) ω a x ∂allMeasure _ _ ≤
      (L : ℝ) ^ 2 * (C * ((κ ^ 2 * l + 1/l) * kinG f + holeG f / (l : ℝ) ^ 5)) := by
  obtain ⟨Cw, hCw, hweak⟩ := WeakExchange.Flex.weak_bond 2 (by norm_num)
  obtain ⟨D, hD, hred⟩ := loop_pair_sumsG loopG
  refine ⟨2 + 6 * Cw * D + 2 * Cw + D + 16, by positivity, ?_⟩
  intro _ L _ l κ f hl hLl hκ hκ1 hf
  have hlr : (8 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hCD : 0 < Cw * D := mul_pos hCw hD
  have hL16 : 16 * l ≤ L := by
    have : (16 : ℝ) * l ≤ L := by nlinarith
    exact_mod_cast this
  have hLD : D * l ≤ L := by nlinarith
  have hk := kinG_nonneg f
  have hh := holeG_nonneg f
  let r := κ ^ 2 + 1/(l:ℝ)^2
  have hr : 0 ≤ r := by unfold r; positivity
  let T : Finset (T2 L) → Fin 2 → T2 L → ℝ := fun Y a x =>
    2 * sqn (hopVec (f Y) a x) + Cw * (r * (sitePairs l Y x (x + ee a) (f Y x) / (l : ℝ) ^ 2 +
      nearPairs l Y x (f Y x) / (l : ℝ) ^ 4) + sqn (f Y x) / (l : ℝ) ^ 4)
  have hT0 : ∀ Y a x, 0 ≤ T Y a x := fun Y a x => by
    have a1 := sitePairs_nonneg_aux l Y x (x + ee a) (f Y x)
    have a2 := nearPairs_nonneg_aux l Y x (f Y x)
    have a3 := HubbardDoping.Body.sqn_nonneg_aux (f Y x)
    have a4 := HubbardDoping.Body.sqn_nonneg_aux (hopVec (f Y) a x)
    positivity
  obtain ⟨h1, -, h3⟩ := hred L l (fun _ _ => 1) f (by omega) hLD hf
  have hTs : ∑ Y : Finset (T2 L), ∑ a, ∑ x, T Y a x ≤
      2 * kinG f + 3 * Cw * D * r * ((l : ℝ) ^ 2 * kinG f) + 2 * Cw * (holeG f / (l : ℝ) ^ 4) := by
    have e : ∑ Y : Finset (T2 L), ∑ a, ∑ x, T Y a x = 2 * kinG f + Cw * (r *
        ((∑ Y : Finset (T2 L), ∑ a, ∑ x, sitePairs l Y x (x + ee a) (f Y x)) / (l : ℝ) ^ 2 +
          2 * (∑ Y : Finset (T2 L), ∑ x, nearPairs l Y x (f Y x)) / (l : ℝ) ^ 4) +
        2 * holeG f / (l : ℝ) ^ 4) := by
      simp only [T, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, kinG, holeG]
      push_cast
      ring
    rw [e]
    have b1 : (∑ Y : Finset (T2 L), ∑ a, ∑ x, sitePairs l Y x (x + ee a) (f Y x)) / (l : ℝ) ^ 2 ≤
        D * ((l : ℝ) ^ 2 * kinG f) := by
      rw [div_le_iff₀ (by positivity)]
      exact h1.trans (le_of_eq (by ring))
    have b2 : 2 * (∑ Y : Finset (T2 L), ∑ x, nearPairs l Y x (f Y x)) / (l : ℝ) ^ 4 ≤
        2 * D * ((l : ℝ) ^ 2 * kinG f) := by
      rw [div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left h3 (by norm_num)).trans (le_of_eq (by ring))
    have b4 := mul_le_mul_of_nonneg_left (add_le_add b1 b2) (show 0 ≤ r * Cw by positivity)
    have b5 : Cw * (2 * holeG f / (l : ℝ) ^ 4) = 2 * Cw * (holeG f / (l : ℝ) ^ 4) := by ring
    linarith only [b4,b5]
  have hone : ∀ (v : T2 L) Y a x, ∫ ω, broadE κ l v Y (f Y) ω a x ∂allMeasure _ _ ≤
      if cellIdx l v x = cellIdx l v (x + ee a) then 0 else T Y a x := by
    intro v Y a x
    exact (hweak L l v κ Y (f Y) a x (by omega) hL16 hκ hκ1 (hf Y)).2
  refine (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun a _ =>
    Finset.sum_le_sum fun x _ => hone v Y a x).trans ?_
  refine (wall_mean (by omega) (by omega) T hT0).trans ?_
  refine (mul_le_mul_of_nonneg_left hTs (by positivity)).trans ?_
  set K := (κ ^ 2 * l + 1/(l:ℝ)) * kinG f with hK
  set N := holeG f / (l:ℝ)^5 with hN
  have hk0 : 0 ≤ K := by rw [hK]; positivity
  have hn0 : 0 ≤ N := by positivity
  have hkl : kinG f / l ≤ K := by
    rw [hK,add_mul,one_div_mul_eq_div]
    exact le_add_of_nonneg_left (by positivity)
  have he : (L:ℝ)^2/l * (2 * kinG f + 3 * Cw * D * r * ((l:ℝ)^2 * kinG f) +
        2 * Cw * (holeG f / (l:ℝ)^4)) =
      (L:ℝ)^2 * (2 * (kinG f / l) + 3 * Cw * D * K + 2 * Cw * N) := by
    unfold r; rw [hK,hN]; field_simp
  rw [he]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hkl (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
    le_rfl).trans ?_
  exact le_of_sub_nonneg (by ring_nf; positivity)

end SquareTJ.Large31
