-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FluxRow
public import SquareTJ.GainFluxInputs
public import SquareTJ.GainSizeLimit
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

theorem rowPartStep {b l K : ℕ} {κ ϑ₀ δ : ℝ} (v : T2 L) (Y : Finset (T2 L))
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
  (∑ x : T2 L,
      if WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω)
          (wallCell l v a x false) (wallCell l v a x true) then
        ‖endJ l v ω a (gl31 b l K ϑ₀ κ v Y g ω a) (gr31 b l K ϑ₀ κ v Y g ω a)
          (n31 b l κ v Y g ω) x‖ ^ 2 / (gapLen l (wallL l v a x) a : ℝ) ^ 2
      else 0) ≤
    (1 + δ) ^ 2 * (∑ k : Fin (num l L), ∑ j : Fin (num l L),
      σ_row k * ((d_row k j + d_row k (s j)) / 2) * ‖u_row k j‖ ^ 2) +
    2 * (1 + δ⁻¹) * κ ^ 2 * (∑ k : Fin (num l L), ∑ j : Fin (num l L),
      if WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω)
          (rowCell (L := L) l a k j) (nxtCell l (rowCell (L := L) l a k j) a) then
        ‖gl31 b l K ϑ₀ κ v Y g ω a (nxtCell l (rowCell (L := L) l a k j) a) -
          wallPhase (dirVec (ω (rowCell (L := L) l a k j)).1)
            (dirVec (ω (nxtCell l (rowCell (L := L) l a k j) a)).1) *
            gr31 b l K ϑ₀ κ v Y g ω a (rowCell (L := L) l a k j)‖ ^ 2
      else 0) := by
  intro g η θ B_f ε hNpos s d_row σ_row u_row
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
  rw [sum_wallL_eq_rowCell (l := l) (by omega) (by omega) v a]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  set I := rowCell (L := L) l a k j
  set I' := rowCell (L := L) l a k (s j)
  have hnxt : nxtCell l I a = I' := rowCell_nxt (by omega) (by omega) a k j
  have hIv : ValidCell l I := valid_rowCell (L := L) (l := l) (by omega) a k j
  have hcw := (card_wall l (by omega) (by omega) v I a hIv).2
  have hcc := card_transSet (by omega) (by omega) v a k j
  have hlen := len_bounds l (by omega) (by omega) I a hIv
  have hgap_ge : l ≤ gapLen l I a := gapLen_ge l (by omega) (by omega) I a (hIv a)
  have hgap_pos : (0 : ℝ) < gapLen l I a := by exact_mod_cast (by omega : 0 < gapLen l I a)
  rw [hnxt]
  by_cases hw : WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω) I I'
  swap
  · have hzero : ∑ x ∈ univ.filter (fun x => wallL l v a x = I),
        (if WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω)
            (wallCell l v a x false) (wallCell l v a x true) then
          ‖endJ l v ω a (gl31 b l K ϑ₀ κ v Y g ω a) (gr31 b l K ϑ₀ κ v Y g ω a)
            (n31 b l κ v Y g ω) x‖ ^ 2 / (gapLen l (wallL l v a x) a : ℝ) ^ 2 else 0) = 0 := by
      refine sum_eq_zero fun x hx => ?_
      have hwx : wallL l v a x = I := (mem_filter.mp hx).2
      rw [Ln.wallCell_false, Ln.wallCell_true, hwx, hnxt, ite_eq_right hw]
    rw [hzero, ite_eq_right hw]
    have : 0 ≤ σ_row k := by dsimp [σ_row]; positivity
    have : 0 ≤ (d_row k j + d_row k (s j)) / 2 := by dsimp [d_row]; positivity
    positivity
  rw [ite_eq_left hw]
  have hper_x : ∀ x ∈ univ.filter (fun x => wallL l v a x = I),
      (if WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω)
          (wallCell l v a x false) (wallCell l v a x true) then
        ‖endJ l v ω a (gl31 b l K ϑ₀ κ v Y g ω a) (gr31 b l K ϑ₀ κ v Y g ω a)
          (n31 b l κ v Y g ω) x‖ ^ 2 / (gapLen l (wallL l v a x) a : ℝ) ^ 2 else 0) ≤
      ((1 + δ) * ‖endJL b l K ϑ₀ κ v Y g ω a I‖ ^ 2 +
        (1 + δ⁻¹) * κ ^ 2 * ‖gl31 b l K ϑ₀ κ v Y g ω a I' -
          wallPhase (dirVec (ω I).1) (dirVec (ω I').1) * gr31 b l K ϑ₀ κ v Y g ω a I‖ ^ 2) /
        (gapLen l I a : ℝ) ^ 2 := by
    intro x hx
    have hwx : wallL l v a x = I := (mem_filter.mp hx).2
    have hwx' : WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω)
        (wallCell l v a x false) (wallCell l v a x true) := by
      rwa [Ln.wallCell_false, Ln.wallCell_true, hwx, hnxt]
    rw [ite_eq_left hwx', hwx]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have h1 := endJ_sq_le_endJL (K := K) (ϑ₀ := ϑ₀) (g := g) (by omega) (by omega) hN3 hδ hwx'
    rwa [hwx, hnxt] at h1
  refine (sum_le_sum hper_x).trans ?_
  rw [sum_const, hcw, ← hcc.1, nsmul_eq_mul]
  have hmul_div : ((gapLen l I a * (transSet l v a k).card : ℕ) : ℝ) *
      (((1 + δ) * ‖endJL b l K ϑ₀ κ v Y g ω a I‖ ^ 2 +
        (1 + δ⁻¹) * κ ^ 2 * ‖gl31 b l K ϑ₀ κ v Y g ω a I' -
          wallPhase (dirVec (ω I).1) (dirVec (ω I').1) * gr31 b l K ϑ₀ κ v Y g ω a I‖ ^ 2) /
        (gapLen l I a : ℝ) ^ 2) =
      (1 + δ) * (σ_row k * ‖endJL b l K ϑ₀ κ v Y g ω a I‖ ^ 2 / (gapLen l I a : ℝ)) +
      (σ_row k / (gapLen l I a : ℝ)) * ((1 + δ⁻¹) * κ ^ 2 * ‖gl31 b l K ϑ₀ κ v Y g ω a I' -
          wallPhase (dirVec (ω I).1) (dirVec (ω I').1) * gr31 b l K ϑ₀ κ v Y g ω a I‖ ^ 2) := by
    dsimp [σ_row]; push_cast; field_simp
  rw [hmul_div]
  refine add_le_add ?_ ?_
  · -- Compare `1 / gapLen` to `(1 + δ) / ((d j + d (s j)) / 2)`
    have hlenB_eq : d_row k (s j) = (lenB l I a : ℝ) := by
      dsimp [d_row]; unfold lenA lenB; rw [hnxt]
    have hgap2 : d_row k j + d_row k (s j) - 1 ≤ 2 * (gapLen l I a : ℝ) := by
      rw [hlenB_eq]; dsimp [d_row]
      have hnat : lenA l I a + lenB l I a ≤ 2 * gapLen l I a + 1 := by
        unfold gapLen lenA lenB; omega
      have hr : ((lenA l I a + lenB l I a : ℕ) : ℝ) ≤ ((2 * gapLen l I a + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hr; linarith
    have hel_pos : 0 < (d_row k j + d_row k (s j)) / 2 := by
      dsimp [d_row]; have : (l : ℝ) ≤ lenA l I a := by exact_mod_cast hlen.1
      have : (0 : ℝ) ≤ lenA l I' a := Nat.cast_nonneg _
      linarith
    have hsumpos : 0 < d_row k j + d_row k (s j) := by linarith only [hel_pos]
    have hu_norm : ‖u_row k j‖ ^ 2 = ‖endJL b l K ϑ₀ κ v Y g ω a I‖ ^ 2 /
        ((d_row k j + d_row k (s j)) / 2) ^ 2 := by
      dsimp [u_row]; rw [ite_eq_left hw, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hel_pos.le, div_pow]
    have h1l : 1 / (l : ℝ) ≤ δ := by
      have hcl1 : (1 : ℝ) ≤ cLine b := by unfold cLine; nlinarith
      have hnn : 0 ≤ κ ^ 2 / ϑ₀ + κ := by positivity
      have : 1 / (l : ℝ) ≤ cLine b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ)) := by nlinarith
      linarith
    have hratio : ((d_row k j + d_row k (s j)) / 2) / (gapLen l I a : ℝ) ≤ 1 + δ := by
      rw [div_le_iff₀ hgap_pos]
      have hgl_r : (l : ℝ) ≤ (gapLen l I a : ℝ) := by exact_mod_cast hgap_ge
      have : 1 / 2 ≤ δ * (gapLen l I a : ℝ) := by
        have : 1 ≤ δ * (l : ℝ) := (div_le_iff₀ hl0).mp (by simpa [one_div] using h1l)
        nlinarith
      linarith
    have hrew : σ_row k * ((d_row k j + d_row k (s j)) / 2) * ‖u_row k j‖ ^ 2 =
        σ_row k * ‖endJL b l K ϑ₀ κ v Y g ω a I‖ ^ 2 / ((d_row k j + d_row k (s j)) / 2) := by
      rw [hu_norm]; field_simp
    rw [hrew]
    have hcomp : σ_row k * ‖endJL b l K ϑ₀ κ v Y g ω a I‖ ^ 2 / (gapLen l I a : ℝ) ≤
        (1 + δ) * (σ_row k * ‖endJL b l K ϑ₀ κ v Y g ω a I‖ ^ 2 / ((d_row k j + d_row k (s j)) / 2)) := by
      have hnn : 0 ≤ σ_row k * ‖endJL b l K ϑ₀ κ v Y g ω a I‖ ^ 2 / ((d_row k j + d_row k (s j)) / 2) := by
        dsimp [σ_row]; positivity
      calc _ = (σ_row k * ‖endJL b l K ϑ₀ κ v Y g ω a I‖ ^ 2 / ((d_row k j + d_row k (s j)) / 2)) *
            (((d_row k j + d_row k (s j)) / 2) / (gapLen l I a : ℝ)) := by field_simp
        _ ≤ _ * (1 + δ) := mul_le_mul_of_nonneg_left hratio hnn
        _ = _ := by ring
    calc (1 + δ) * (σ_row k * ‖endJL b l K ϑ₀ κ v Y g ω a I‖ ^ 2 / (gapLen l I a : ℝ))
        ≤ (1 + δ) * ((1 + δ) * (σ_row k * ‖endJL b l K ϑ₀ κ v Y g ω a I‖ ^ 2 /
            ((d_row k j + d_row k (s j)) / 2))) :=
          mul_le_mul_of_nonneg_left hcomp (by linarith)
      _ = _ := by ring
  · -- `σ_row k / gapLen ≤ 2`
    have hσ_le : σ_row k / (gapLen l I a : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hgap_pos]
      have h1 : σ_row k ≤ 2 * (l : ℝ) := by dsimp [σ_row]; exact_mod_cast hcc.2.2
      have h2 : (l : ℝ) ≤ (gapLen l I a : ℝ) := by exact_mod_cast hgap_ge
      linarith
    calc _ ≤ 2 * ((1 + δ⁻¹) * κ ^ 2 * ‖gl31 b l K ϑ₀ κ v Y g ω a I' -
            wallPhase (dirVec (ω I).1) (dirVec (ω I').1) * gr31 b l K ϑ₀ κ v Y g ω a I‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hσ_le (by positivity)
      _ = _ := by ring

end SquareTJ.Large31
