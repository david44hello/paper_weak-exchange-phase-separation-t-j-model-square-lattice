-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainRowPrice
public import SquareTJ.GainQuarter
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open Finset
open scoped BigOperators ComplexConjugate

variable [Mesh] {L : ℕ} [NeZero L]

omit [Mesh] in
open Classical in
/-- **Lemma 3.3 for all rectangular cells**, for one direction and one label. -/
theorem coarse_line_quarter : ∃ C : ℝ, 5 ≤ C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (κ : ℝ) (v : T2 L) (W : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (a : Fin 2) (gl gr n : T2 L → ℂ) (δ : ℝ) (n₀ s₀ : ℕ) (w β₁ : ℝ),
    0 < δ → δ ≤ 1 / 16 → 1 / δ ^ 3 ≤ 64 * n₀ → 1 ≤ n₀ → 5 ≤ l → 0 < κ → κ ≤ δ ^ 2 → (l : ℝ) / δ ^ 4 ≤ s₀ →
    2 ^ (n₀ + 3) * s₀ ≤ L → 2 * l ≤ L → 3 ≤ num l L → 1 / δ ^ 3 ≤ w * l → 0 < w → 0 < β₁ → 1 ≤ δ * β₁ * s₀ →
    scaleAvg n₀ s₀ (torQ δ (cbar l v ω) (fun x i => cbar l v ω x i * lineG l v a gl gr x) a) ≤
      (1 + C * δ) * ((∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then
          ‖gr (cellIdx l v x) - gl (cellIdx l v x)‖ ^ 2 / ((lenCell l L a.val (cellIdx l v x a).val : ℝ) - 1) ^ 2 else 0) +
        alpha0 * ((1 + δ) * (∑ x, if WeakWall κ l v W (noFlip ω) (wallCell l v a x false) (wallCell l v a x true) then
            ‖endJ l v ω a gl gr n x‖ ^ 2 / (gapLen l (wallL l v a x) a : ℝ) ^ 2 else 0) +
          (1 + δ⁻¹) * κ ^ 2 / (l : ℝ) ^ 2 * ∑ x : T2 L, ‖gr (cellIdx l v x) - gl (cellIdx l v x)‖ ^ 2)) +
      C * δ * (w * (∑ x, if WeakB κ l v W (noFlip ω) a x then
          ‖gl (cellIdx l v (x + ee a)) - bondPhase l v ω a x * gr (cellIdx l v x)‖ ^ 2 else 0) +
        β₁ * ∑ x, if Marked 1 κ l v W (noFlip ω) x then ‖lineG l v a gl gr x‖ ^ 2 else 0) +
      C / δ ^ 2 * (1 / (s₀ * l) * ∑ x : T2 L, (‖n (wallCell l v a x false)‖ + ‖n (wallCell l v a x true)‖) ^ 2) := by
  obtain ⟨C, hC, H⟩ := Ln.line_dir_quarter
  refine ⟨C, hC, ?_⟩
  intro _ L _ l κ v W ω a gl gr n δ n₀ s₀ w β₁ hδ hδC hn hn1 hl hκ hκδ hls hLL hL h3 hwl hw hβ hβs
  have hC0 : 0 < C := by linarith
  have hf : ∀ z : T2 L, ¬Flipped l v (noFlip ω) z := fun z h => Finset.notMem_empty z h
  have h := H L (coarseD 1 κ l v W ω a gl gr n) δ n₀ s₀ w β₁ hδ hδC hn hn1 hl le_rfl hκ hκδ hls hLL hwl hw hβ hβs (by
    intro x hx
    have hd : DropB κ l v W (noFlip ω) a x := hx.1
    refine ⟨Or.inr ⟨hf x, a, Or.inl ⟨hd, fun h => hf _ h.1⟩⟩, Or.inr ⟨hf _, a, Or.inr ⟨?_, fun h => hf _ h.1⟩⟩⟩
    change DropB κ l v W (noFlip ω) a (x + ee a - ee a)
    rwa [add_sub_cancel_right])
  have e1 := coarseD_EgS (κ := κ) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n) hl hL (le_refl 1)
  have e2 := coarseD_EjW (b := 1) (κ := κ) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n) hl hL hδ
  have e3 := coarseD_EgW (b := 1) (κ := κ) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n) hl hL
  have e4 := coarseD_EnW (b := 1) (κ := κ) (l := l) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n)
  have e5 := coarseD_EnS (b := 1) (κ := κ) (l := l) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n) le_rfl
  have e6 := coarseD_EnK (b := 1) (κ := κ) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n) hl hL h3
  have hα : (0 : ℝ) ≤ alpha0 := by unfold alpha0; norm_num
  rw [e5, e6, mul_zero, add_zero, add_zero] at h
  refine h.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (add_le_add e1 (mul_le_mul_of_nonneg_left e2 hα)) (by positivity)
  · refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left e3 hw.le) ?_) (by positivity)
    exact le_refl _
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e4 (by positivity)) (by positivity)

omit [Mesh] in
theorem row_price_quarter : ∃ C : ℝ, 5 ≤ C ∧ ∀ [Mesh] (L : ℕ) [NeZero L]
    (l r : ℕ) (κ : ℝ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L))
    (a : Fin 2) (gl gr n u : T2 L → ℂ) (δ : ℝ) (n₀ s : ℕ) (w β : ℝ),
    0 < δ → δ ≤ 1/16 → 1/δ^3 ≤ 64 * n₀ → 1 ≤ n₀ → 1 ≤ s →
    5 ≤ l → 0 < κ → κ ≤ δ^2 → (l:ℝ)/δ^4 ≤ s →
    2^(n₀+3)*s ≤ L → 2*l ≤ L → 3 ≤ num l L →
    1/δ^3 ≤ w*l → 0 < w → 0 < β → 1 ≤ δ*β*s →
    layerQ l v ω (1/16) n₀ s a u ≤ rowPrice l v Y ω κ r a gl gr n u C δ w β s := by
  obtain ⟨C,hC,h⟩ := coarse_line_quarter
  refine ⟨C,hC,?_⟩
  intro _ L _ l r κ v Y ω a gl gr n u δ n₀ s w β hd hd1 hn hn1 hs hl hk hk' hls hL hL' h3 hw hw' hb hb'
  have hco := h L l κ v (wildWall r l v Y ω κ) ω a gl gr n δ n₀ s w β
    hd hd1 hn hn1 hl hk hk' hls hL hL' h3 hw hw' hb hb'
  exact (layerQ_line l v ω hd.le hd1 hd hn1 hs a u gl gr).trans
    (add_le_add (mul_le_mul_of_nonneg_left hco (by positivity)) le_rfl)

end SquareTJ.Large31
