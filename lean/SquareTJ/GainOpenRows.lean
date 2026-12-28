-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FluxRow
public import SquareTJ.GainFluxInputs
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
  card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open Finset
open scoped BigOperators Classical ComplexConjugate


def RowZeroEstimate : Prop :=
  ∀ [Mesh] {L : ℕ} [NeZero L] {b l K : ℕ} {κ ϑ₀ δ : ℝ} (v : T2 L) (Y : Finset (T2 L))
    (F : Fam L) (ω : T2 L → Label (T2 L)) (a : Fin 2)
    (hb : 2 ≤ b) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hl : 576 ≤ l) (hbl : 64 * (4 * b + 290) ≤ l) (hL : 17 * l ≤ L)
    (hK1 : 4 * l ≤ 2 ^ K) (hK2 : 2 ^ K ≤ 16 * l)
    (hκ : 0 < κ) (hκ8 : κ ≤ 1 / 8) (hϑ : 0 < ϑ₀)
    (hκl2 : 1 ≤ 3 * κ ^ 2 * (l : ℝ) ^ 2)
    (hθ_le : cLine b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ)) ≤ δ / 16),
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
  8 / η * ∑ k : Fin (num l L), ∑ j : Fin (num l L),
      ‖∑ t ∈ S_row k j, ∑ i ∈ range (n_row k j), h_row k j i t‖ ^ 2 / (σ_row k * (l : ℝ) ^ 3) ≤
      16 / η * (
        144 * (ϑ₀ + 72 / (l : ℝ)) * (K : ℝ) / (l : ℝ) ^ 2 * (∑ s : T2 L, meanMSqAt κ l v Y g a s ω) +
        64 / (l : ℝ) ^ 4 * errMeanArea κ l v Y g a ω +
        64 / (l : ℝ) ^ 6 * errSelf l v Y g a ω +
        64 * ε / (l : ℝ) ^ 4 * errWeightArea κ l v Y g ω +
        2 / (l : ℝ) ^ 2 * errDip l v Y g a ω)

def RowRemEstimate : Prop :=
  ∀ [Mesh] {L : ℕ} [NeZero L] {b l K : ℕ} {κ ϑ₀ δ : ℝ} (v : T2 L) (Y : Finset (T2 L))
    (F : Fam L) (ω : T2 L → Label (T2 L)) (a : Fin 2)
    (hb : 2 ≤ b) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hl : 576 ≤ l) (hbl : 64 * (4 * b + 290) ≤ l) (hL : 17 * l ≤ L)
    (hK1 : 4 * l ≤ 2 ^ K) (hK2 : 2 ^ K ≤ 16 * l)
    (hκ : 0 < κ) (hκ8 : κ ≤ 1 / 8) (hϑ : 0 < ϑ₀)
    (hκl2 : 1 ≤ 3 * κ ^ 2 * (l : ℝ) ^ 2)
    (hθ_le : cLine b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ)) ≤ δ / 16),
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
  1 / (η * (l : ℝ)) * ∑ k : Fin (num l L), ∑ j : Fin (num l L),
      ∑ t ∈ S_row k j ∩ S_row k (s j), ‖ρ_row k j t‖ ^ 2 ≤
      1 / (η * (l : ℝ)) * (
        4 * (endFlipMaj l K v Y g a B_f (posInR (L := L) b l a) ω + endFlipMaj l K v Y g a B_f (posInL b) ω) +
        20 * (∑ s : T2 L, singWallAt b κ l v Y g a s ω + 2 * errDip l v Y g a ω +
          2 * broadShift κ l (2 * b + 2) v Y g a ω +
          2 * (4 * (b : ℝ) + 3) * ∑ i ∈ range (4 * b + 3),
            if i = 2 * b + 2 then 0 else freeShiftPos l (4 * b + 4 - i) v Y g a (crossFreePos (L := L) b l a i) ω) +
        24 * κ ^ 2 * (8 * endAmplMaj l K v Y g a (ϑ₀ * (l : ℝ)) (posR (L := L) l a) ω +
          16 / (l : ℝ) ^ 2 * pairPos l v Y g a (posR (L := L) l a) ω +
          2 / (l : ℝ) ^ 2 * pairPos l v Y g a (posPreR (L := L) b l a) ω) +
        24 / (l : ℝ) ^ 2 * noisePos l v Y g a (posPreR (L := L) b l a) ω +
        36 * (2 / (l : ℝ) ^ 2 * noisePos l v Y g a posL ω +
          calmNoiseBondSum l v Y g a ω +
          ∑ z : T2 L, noiseStepAt b l v Y g a ω z))

end SquareTJ.Large31
