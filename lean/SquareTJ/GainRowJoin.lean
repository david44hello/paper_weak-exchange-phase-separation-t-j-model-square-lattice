-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FluxRow
public import SquareTJ.GainFluxInputs
public import SquareTJ.GainRowStep
public import SquareTJ.GainRowFlux
public import SquareTJ.GainRowGrad
public import SquareTJ.GainRowGaps
public import SquareTJ.GainRowTrace
public import SquareTJ.GainRowWall
public import SquareTJ.GainPointwise
public import SquareTJ.GainOpenRows
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
  card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open Finset
open scoped BigOperators Classical ComplexConjugate


set_option maxHeartbeats 900000 in
theorem directional_of_two (zeroMean : RowZeroEstimate) (wall : RowRemEstimate) :
    DirectionalFlux := by
  intro _ L _ b l K κ ϑ₀ δ v Y F ω a hb hδ hδ4 hl hbl hL hK1 hK2 hκ hκ8 hϑ hκl2 hθ_le
  set g := F Y
  set η : ℝ := δ / 32 with hη_def
  set θ : ℝ := cLine b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ)) with hθ_def
  set B_f : ℝ := ϑ₀ * (l : ℝ) + 72 with hBf_def
  set ε : ℝ := θ + 4 * min ϑ₀ (1 / 32) + (4 * (b : ℝ) + 290) / (l : ℝ) with hε_def
  have hη : 0 < η := by dsimp [η]; linarith
  have hθ : 0 < θ := by
    have := cLine_pos b
    have : 0 < κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ) := by positivity
    exact mul_pos (cLine_pos b) this
  have hlr : (576 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hKpos : 1 ≤ K := by
    by_contra hc; have : K = 0 := by omega
    rw [this] at hK1; omega
  have hNpos : 0 < num l L := Mesh.pos l L (by omega) (by omega)
  set s := rowNext (L := L) (l := l) hNpos with hs_def
  have hcov : ∀ I, ValidCell l I → RegCell (8 * b + 4) l v Y ω κ I →
      ((cross l v I a \ fluxLines b l K ϑ₀ v ω a I).card : ℝ) ≤ θ * ((cross l v I a).card : ℝ) :=
    fun I hIv hReg => fluxLines_card_bound (by omega) hl (by omega) (by omega) hK1 hK2 hκ (by linarith) hϑ hIv hReg
  -- Step 1: Split `endJ` into `endJL` and `gl31 - p * gr31`.
  let d_row : Fin (num l L) → Fin (num l L) → ℝ := fun k j => (lenA l (rowCell (L := L) l a k j) a : ℝ)
  let σ_row : Fin (num l L) → ℝ := fun k => ((transSet l v a k).card : ℝ)
  let u_row : Fin (num l L) → Fin (num l L) → ℂ := fun k j =>
    if WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω)
        (rowCell (L := L) l a k j) (rowCell (L := L) l a k (s j)) then
      endJL b l K ϑ₀ κ v Y g ω a (rowCell (L := L) l a k j) /
        (((d_row k j + d_row k (s j)) / 2 : ℝ) : ℂ)
    else 0
  let n_row : Fin (num l L) → Fin (num l L) → ℕ := fun k j => lenA l (rowCell (L := L) l a k j) a - 4 * b - 2
  let S_row : Fin (num l L) → Fin (num l L) → Finset (ZMod L) := fun k j =>
    if RegCell (8 * b + 4) l v Y ω κ (rowCell (L := L) l a k j) then
      (transSet l v a k).filter fun t => FluxGoodLine b l K ϑ₀ v ω a (rowStart l v a k j t)
    else transSet l v a k
  let a₁_row : Fin (num l L) → Fin (num l L) → ℂ := fun k j =>
    det2 (perp (dirVec (ω (rowCell (L := L) l a k j)).1)) (dirVec (ω (rowCell (L := L) l a k (s j))).1)
  let a₂_row : Fin (num l L) → Fin (num l L) → ℂ := fun k j =>
    det2 (dirVec (ω (rowCell (L := L) l a k j)).1) (perp (dirVec (ω (rowCell (L := L) l a k (s j))).1)) *
      star (wallPhase (dirVec (ω (rowCell (L := L) l a k j)).1) (dirVec (ω (rowCell (L := L) l a k (s j))).1))
  let h_row : Fin (num l L) → Fin (num l L) → ℕ → ZMod L → ℂ := fun k j i t =>
    if RegCell (8 * b + 4) l v Y ω κ (rowCell (L := L) l a k j) then
      Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K
        (fun p => meanM l v Y g ω a (onLine l v a (rowStart l v a k j t) p)) (2 * b + 1 + i)
    else 0
  let E_row : Fin (num l L) → Fin (num l L) → ZMod L → Finset ℕ := fun k j t =>
    if RegCell (8 * b + 4) l v Y ω κ (rowCell (L := L) l a k j) then
      (range (n_row k j - 1)).filter fun i =>
        2 * b + 1 + i ∈ Fill.jset (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K
          (fun p => meanM l v Y g ω a (onLine l v a (rowStart l v a k j t) p))
          (lenA l (rowCell (L := L) l a k j) a - 1)
    else ∅
  let ρ_row : Fin (num l L) → Fin (num l L) → ZMod L → ℂ := fun k j t =>
    if WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω)
        (rowCell (L := L) l a k j) (rowCell (L := L) l a k (s j)) then
      endJL b l K ϑ₀ κ v Y g ω a (rowCell (L := L) l a k j) +
        a₁_row k j * h_row k j (n_row k j - 1) t + a₂_row k j * h_row k (s j) 0 t
    else 0
  have hstep1 := rowPartStep (K := K) (ϑ₀ := ϑ₀) v Y F ω a hb hδ hδ4 hl hbl hL hK1 hK2 hκ hκ8 hϑ hκl2 hθ_le
  have hflux_row := rowPartFlux (K := K) (ϑ₀ := ϑ₀) v Y F ω a hb hδ hδ4 hl hbl hL hK1 hK2 hκ hκ8 hϑ hκl2 hθ_le
  have hT1 := rowPartGrad (K := K) (ϑ₀ := ϑ₀) v Y F ω a hb hδ hδ4 hl hbl hL hK1 hK2 hκ hκ8 hϑ hκl2 hθ_le
  have hT2 := rowPartGaps (K := K) (ϑ₀ := ϑ₀) v Y F ω a hb hδ hδ4 hl hbl hL hK1 hK2 hκ hκ8 hϑ hκl2 hθ_le
  have hT3 := zeroMean (K := K) (ϑ₀ := ϑ₀) v Y F ω a hb hδ hδ4 hl hbl hL hK1 hK2 hκ hκ8 hϑ hκl2 hθ_le
  have hT4 := rowPartTrace (K := K) (ϑ₀ := ϑ₀) v Y F ω a hb hδ hδ4 hl hbl hL hK1 hK2 hκ hκ8 hϑ hκl2 hθ_le
  have hT5 := wall (K := K) (ϑ₀ := ϑ₀) v Y F ω a hb hδ hδ4 hl hbl hL hK1 hK2 hκ hκ8 hϑ hκl2 hθ_le
  -- Final arithmetic: `(1 + δ)² / (1 - 4 * θ - 11 * η) ≤ 1 + 6 * δ`
  have hden_ge : 1 - δ ≤ 1 - 4 * θ - 11 * η := by dsimp [η]; linarith
  have hden_pos : 0 < 1 - 4 * θ - 11 * η := by linarith
  have hratio : (1 + δ) ^ 2 / (1 - 4 * θ - 11 * η) ≤ 1 + 6 * δ := by
    rw [div_le_iff₀ hden_pos]
    have h1 : (1 + δ) ^ 2 ≤ (1 + 6 * δ) * (1 - δ) := by nlinarith
    have h2 : (1 + 6 * δ) * (1 - δ) ≤ (1 + 6 * δ) * (1 - 4 * θ - 11 * η) :=
      mul_le_mul_of_nonneg_left hden_ge (by positivity)
    linarith
  have hflux_all := sum_le_sum fun k (_ : k ∈ univ) => hflux_row k
  conv at hflux_all =>
    lhs
    rw [← mul_sum]
  conv at hflux_all =>
    rhs
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
      ← mul_sum (a := 1/(η*(l:ℝ))),← mul_sum (a := 8/η),
      ← mul_sum (a := θ/(η*(l:ℝ))),← mul_sum (a := 1/(η*(l:ℝ)))]
  have hrow_div : (1 + δ) ^ 2 * ∑ k : Fin (num l L), ∑ j : Fin (num l L),
      σ_row k * ((d_row k j + d_row k (s j)) / 2) * ‖u_row k j‖ ^ 2 ≤
      (1 + 6 * δ) * ((∑ k, ∑ j, ∑ t ∈ S_row k j, ∑ i ∈ range (n_row k j - 1) \ E_row k j t,
          ‖h_row k j (i + 1) t - h_row k j i t‖ ^ 2) +
        1 / (η * (l : ℝ)) * (∑ k, ∑ j, ∑ t ∈ S_row k j,
          (∑ i ∈ range (n_row k j - 1) ∩ E_row k j t, ‖h_row k j (i + 1) t - h_row k j i t‖) ^ 2) +
        8 / η * (∑ k, ∑ j, ‖∑ t ∈ S_row k j, ∑ i ∈ range (n_row k j), h_row k j i t‖ ^ 2 / (σ_row k * (l : ℝ) ^ 3)) +
        θ / (η * (l : ℝ)) * (∑ k, ∑ j, ∑ t ∈ S_row k j, (‖h_row k j (n_row k j - 1) t‖ ^ 2 + ‖h_row k j 0 t‖ ^ 2)) +
        1 / (η * (l : ℝ)) * (∑ k, ∑ j, ∑ t ∈ S_row k j ∩ S_row k (s j), ‖ρ_row k j t‖ ^ 2)) := by
    have hnn_S : 0 ≤ ∑ k : Fin (num l L), ∑ j : Fin (num l L),
        σ_row k * ((d_row k j + d_row k (s j)) / 2) * ‖u_row k j‖ ^ 2 :=
      sum_nonneg fun k _ => sum_nonneg fun j _ => by
        dsimp [σ_row, d_row]; positivity
    have h1 := mul_le_mul_of_nonneg_left hflux_all (show 0 ≤ (1 + δ) ^ 2 / (1 - 4 * θ - 11 * η) by positivity)
    have heq : (1 + δ) ^ 2 / (1 - 4 * θ - 11 * η) *
        ((1 - 4 * θ - 11 * η) * ∑ k : Fin (num l L), ∑ j : Fin (num l L),
          σ_row k * ((d_row k j + d_row k (s j)) / 2) * ‖u_row k j‖ ^ 2) =
        (1 + δ) ^ 2 * ∑ k : Fin (num l L), ∑ j : Fin (num l L),
          σ_row k * ((d_row k j + d_row k (s j)) / 2) * ‖u_row k j‖ ^ 2 := by
      field_simp
    rw [heq] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right hratio ?_)
    exact (mul_nonneg hden_pos.le hnn_S).trans hflux_all
  have hbeh := gl31_sub_gr31_wall_sum (g := g) (θ := θ) (by omega) hl (by omega) (by omega) hK1 hK2 hκ hκ8 (by linarith) hcov
  have hbeh_mul := mul_le_mul_of_nonneg_left hbeh (show 0 ≤ 2 * (1 + δ⁻¹) * κ ^ 2 by positivity)
  have hsum5 := add_le_add (add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4) hT5
  have hmul5 := mul_le_mul_of_nonneg_left hsum5 (show (0 : ℝ) ≤ 1 + 6 * δ by linarith)
  refine hstep1.trans ((add_le_add (hrow_div.trans hmul5) hbeh_mul).trans_eq ?_)
  have regroup (u G A B C D E : ℝ) :
      u * (G+A+B+C+D) + E = u*G + (E + u * (A+B+C+D)) := by ring
  exact regroup _ _ _ _ _ _ _

end SquareTJ.Large31
