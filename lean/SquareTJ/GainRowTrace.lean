-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FluxRow
public import SquareTJ.GainRowCore
public import SquareTJ.GainSizeLimit
public import SquareTJ.GainRowEnd
public import SquareTJ.GainRowPos
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
  card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open Finset
open scoped BigOperators Classical ComplexConjugate


variable [Mesh] {L : ℕ} [NeZero L]

set_option maxHeartbeats 500000

theorem rowPartTrace {b l K : ℕ} {κ ϑ₀ δ : ℝ} (v : T2 L) (Y : Finset (T2 L))
    (F : Fam L) (ω : T2 L → Label (T2 L)) (a : Fin 2)
    (hb : 2 ≤ b) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hl : 576 ≤ l) (hbl : 64 * (4 * b + 290) ≤ l) (hL : 17 * l ≤ L)
    (hK1 : 4 * l ≤ 2 ^ K) (hK2 : 2 ^ K ≤ 16 * l)
    (hκ : 0 < κ) (hκ8 : κ ≤ 1 / 8) (hϑ : 0 < ϑ₀)
    (hκl2 : 1 ≤ 3 * κ ^ 2 * (l : ℝ) ^ 2)
    (hθ_le : cLine b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ)) ≤ δ / 16) :
  let g := F Y
  let η : ℝ := δ / 32
  let θ : ℝ := cLine b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ))
  let B_f : ℝ := ϑ₀ * (l : ℝ) + 72
  let ε : ℝ := θ + 4 * min ϑ₀ (1 / 32) + (4 * (b : ℝ) + 290) / (l : ℝ)
  let hNpos : 0 < num l L := Mesh.pos l L (by omega) (by omega)
  let s := rowNext (L := L) (l := l) hNpos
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
  θ / (η * (l : ℝ)) * ∑ k : Fin (num l L), ∑ j : Fin (num l L), ∑ t ∈ S_row k j,
      (‖h_row k j (n_row k j - 1) t‖ ^ 2 + ‖h_row k j 0 t‖ ^ 2) ≤
      2 * θ / (η * (l : ℝ)) * (
        endFlipMaj l K v Y g a B_f (posInL b) ω +
        endFlipMaj l K v Y g a B_f (posInR (L := L) b l a) ω +
        meanMSqPos κ l v Y g a (posInL b) ω +
        meanMSqPos κ l v Y g a (posInR (L := L) b l a) ω) := by
  intro g η θ B_f ε hNpos s d_row σ_row u_row n_row S_row a₁_row a₂_row h_row E_row ρ_row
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
  have hN3 : 3 ≤ num l L := three_cells (by omega) (by omega)
  have hsplit_bdy : ∀ k j : Fin (num l L), ∀ t ∈ S_row k j,
      ‖h_row k j (n_row k j - 1) t‖ ^ 2 + ‖h_row k j 0 t‖ ^ 2 ≤
      2 * (if RegCell (8 * b + 4) l v Y ω κ (rowCell (L := L) l a k j) then
          ‖Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K
              (fun p => meanM l v Y g ω a (onLine l v a (rowStart l v a k j t) p))
              (posInL b (rowCell (L := L) l a k j a).val) -
            meanM l v Y g ω a (sh a (posInL b (rowCell (L := L) l a k j a).val) (rowStart l v a k j t))‖ ^ 2 else 0) +
      2 * (if RegCell (8 * b + 4) l v Y ω κ (rowCell (L := L) l a k j) then
          ‖Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K
              (fun p => meanM l v Y g ω a (onLine l v a (rowStart l v a k j t) p))
              (posInR (L := L) b l a (rowCell (L := L) l a k j a).val) -
            meanM l v Y g ω a (sh a (posInR (L := L) b l a (rowCell (L := L) l a k j a).val) (rowStart l v a k j t))‖ ^ 2 else 0) +
      2 * (if RegCell (8 * b + 4) l v Y ω κ (rowCell (L := L) l a k j) then
          ‖meanM l v Y g ω a (sh a (posInL b (rowCell (L := L) l a k j a).val) (rowStart l v a k j t))‖ ^ 2 else 0) +
      2 * (if RegCell (8 * b + 4) l v Y ω κ (rowCell (L := L) l a k j) then
          ‖meanM l v Y g ω a (sh a (posInR (L := L) b l a (rowCell (L := L) l a k j a).val) (rowStart l v a k j t))‖ ^ 2 else 0) := by
    intro k j t _
    set I := rowCell (L := L) l a k j
    have hIv : ValidCell l I := valid_rowCell (L := L) (l := l) (by omega) a k j
    have hlen := len_bounds l (by omega) (by omega) I a hIv
    by_cases hR : RegCell (8 * b + 4) l v Y ω κ I
    swap
    · unfold I at hR
      simp [h_row,hR,I]
    unfold I at hR
    simp only [h_row,I,ite_eq_left hR]
    have eL : 2 * b + 1 + 0 = posInL b (I a).val := rfl
    have eR : 2 * b + 1 + (n_row k j - 1) = posInR (L := L) b l a (I a).val := by
      change 2*b+1+(lenA l I a-4*b-2-1) = lenA l I a-2*b-2
      omega
    rw [eR]
    have h1 := norm_sq_add2'
      (Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K
        (fun p => meanM l v Y g ω a (onLine l v a (rowStart l v a k j t) p)) (posInL b (I a).val) -
        meanM l v Y g ω a (sh a (posInL b (I a).val) (rowStart l v a k j t)))
      (meanM l v Y g ω a (sh a (posInL b (I a).val) (rowStart l v a k j t)))
    have h2 := norm_sq_add2'
      (Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K
        (fun p => meanM l v Y g ω a (onLine l v a (rowStart l v a k j t) p)) (posInR (L := L) b l a (I a).val) -
        meanM l v Y g ω a (sh a (posInR (L := L) b l a (I a).val) (rowStart l v a k j t)))
      (meanM l v Y g ω a (sh a (posInR (L := L) b l a (I a).val) (rowStart l v a k j t)))
    rw [sub_add_cancel] at h1 h2
    refine (add_le_add h2 h1).trans_eq ?_
    exact (show ∀ a b c d : ℝ, (a+b)+(c+d) = c+a+d+b by intros; ring) _ _ _ _
  have hsum := sum_le_sum fun k (_ : k ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => sum_le_sum (hsplit_bdy k j)
  simp only [sum_add_distrib, ← mul_sum] at hsum
  have hEndFlip := rowPartEnd (K := K) (ϑ₀ := ϑ₀) v Y F ω a hb hδ hδ4 hl hbl hL hK1 hK2 hκ hκ8 hϑ hκl2 hθ_le
  have hEndMeanSq := rowPartPos (K := K) (ϑ₀ := ϑ₀) v Y F ω a hb hδ hδ4 hl hbl hL hK1 hK2 hκ hκ8 hϑ hκl2 hθ_le
  have b1 := hEndFlip (posInL b) (fun _ _ => Or.inl rfl)
  have b2 := hEndFlip (posInR (L := L) b l a) (fun _ _ => Or.inr rfl)
  have b3 := hEndMeanSq (posInL b) (fun _ _ => Or.inl rfl)
  have b4 := hEndMeanSq (posInR (L := L) b l a) (fun _ _ => Or.inr rfl)
  have htot : ∑ k : Fin (num l L), ∑ j : Fin (num l L), ∑ t ∈ S_row k j,
      (‖h_row k j (n_row k j - 1) t‖ ^ 2 + ‖h_row k j 0 t‖ ^ 2) ≤
      2 * (endFlipMaj l K v Y g a B_f (posInL b) ω + endFlipMaj l K v Y g a B_f (posInR (L := L) b l a) ω +
        meanMSqPos κ l v Y g a (posInL b) ω + meanMSqPos κ l v Y g a (posInR (L := L) b l a) ω) := by
    simp only [sum_add_distrib]
    refine hsum.trans ?_
    rw [← mul_add,← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add b1 b2) b3) b4) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left htot (show 0 ≤ θ / (η * (l : ℝ)) by positivity)
  exact hmul.trans (le_of_eq (by ring))

end SquareTJ.Large31
