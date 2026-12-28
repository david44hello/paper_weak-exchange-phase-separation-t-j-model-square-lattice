-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FluxRow
public import SquareTJ.GainRowCore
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


variable [Mesh] {L : ℕ} [NeZero L]

set_option maxHeartbeats 500000
def dRow (l : ℕ) (a : Fin 2) (k j : Fin (num l L)) : ℝ := (lenA l (rowCell l a k j) a : ℝ)
def σRow (l : ℕ) (v : T2 L) (a : Fin 2) (k : Fin (num l L)) : ℝ := ((transSet l v a k).card : ℝ)
def nRow (b l : ℕ) (a : Fin 2) (k j : Fin (num l L)) : ℕ := lenA l (rowCell l a k j) a - 4 * b - 2

def SRow (b l K : ℕ) (ϑ₀ κ : ℝ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L))
    (a : Fin 2) (k j : Fin (num l L)) : Finset (ZMod L) :=
  if RegCell (8 * b + 4) l v Y ω κ (rowCell l a k j) then
    (transSet l v a k).filter fun t => FluxGoodLine b l K ϑ₀ v ω a (rowStart l v a k j t)
  else transSet l v a k

def uRow (b l K : ℕ) (ϑ₀ κ : ℝ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (ω : T2 L → Label (T2 L)) (a : Fin 2) (hN : 0 < num l L) (k j : Fin (num l L)) : ℂ :=
  let s := rowNext (L := L) (l := l) hN
  if WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω)
      (rowCell l a k j) (rowCell l a k (s j)) then
    endJL b l K ϑ₀ κ v Y g ω a (rowCell l a k j) /
      (((dRow l a k j + dRow l a k (s j)) / 2 : ℝ) : ℂ)
  else 0

def a₁Row (l : ℕ) (ω : T2 L → Label (T2 L)) (a : Fin 2) (hN : 0 < num l L)
    (k j : Fin (num l L)) : ℂ :=
  det2 (perp (dirVec (ω (rowCell l a k j)).1)) (dirVec (ω (rowCell l a k (rowNext hN j))).1)

def a₂Row (l : ℕ) (ω : T2 L → Label (T2 L)) (a : Fin 2) (hN : 0 < num l L)
    (k j : Fin (num l L)) : ℂ :=
  det2 (dirVec (ω (rowCell l a k j)).1) (perp (dirVec (ω (rowCell l a k (rowNext hN j))).1)) *
    star (wallPhase (dirVec (ω (rowCell l a k j)).1) (dirVec (ω (rowCell l a k (rowNext hN j))).1))

def hRow (b l K : ℕ) (κ : ℝ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (ω : T2 L → Label (T2 L)) (a : Fin 2) (k j : Fin (num l L)) (i : ℕ) (t : ZMod L) : ℂ :=
  if RegCell (8 * b + 4) l v Y ω κ (rowCell l a k j) then
    Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K
      (fun p => meanM l v Y g ω a (onLine l v a (rowStart l v a k j t) p)) (2 * b + 1 + i)
  else 0

def ERow (b l K : ℕ) (κ : ℝ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (ω : T2 L → Label (T2 L)) (a : Fin 2) (k j : Fin (num l L)) (t : ZMod L) : Finset ℕ :=
  if RegCell (8 * b + 4) l v Y ω κ (rowCell l a k j) then
    (range (nRow b l a k j - 1)).filter fun i =>
      2 * b + 1 + i ∈ Fill.jset (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K
        (fun p => meanM l v Y g ω a (onLine l v a (rowStart l v a k j t) p))
        (lenA l (rowCell l a k j) a - 1)
  else ∅

def ρRow (b l K : ℕ) (ϑ₀ κ : ℝ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (ω : T2 L → Label (T2 L)) (a : Fin 2) (hN : 0 < num l L) (k j : Fin (num l L)) (t : ZMod L) : ℂ :=
  let s := rowNext (L := L) (l := l) hN
  if WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω)
      (rowCell l a k j) (rowCell l a k (s j)) then
    endJL b l K ϑ₀ κ v Y g ω a (rowCell l a k j) +
      a₁Row l ω a hN k j * hRow b l K κ v Y g ω a k j (nRow b l a k j - 1) t +
      a₂Row l ω a hN k j * hRow b l K κ v Y g ω a k (s j) 0 t
  else 0


end SquareTJ.Large31
