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

theorem rowPartFlux {b l K : ℕ} {κ ϑ₀ δ : ℝ} (v : T2 L) (Y : Finset (T2 L))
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
  ∀ k : Fin (num l L),
      (1 - 4 * θ - 11 * η) * ∑ j : Fin (num l L), σ_row k * ((d_row k j + d_row k (s j)) / 2) * ‖u_row k j‖ ^ 2 ≤
      (∑ j, ∑ t ∈ S_row k j, ∑ i ∈ range (n_row k j - 1) \ E_row k j t, ‖h_row k j (i + 1) t - h_row k j i t‖ ^ 2) +
      1 / (η * (l : ℝ)) * (∑ j, ∑ t ∈ S_row k j,
        (∑ i ∈ range (n_row k j - 1) ∩ E_row k j t, ‖h_row k j (i + 1) t - h_row k j i t‖) ^ 2) +
      8 / η * (∑ j, ‖∑ t ∈ S_row k j, ∑ i ∈ range (n_row k j), h_row k j i t‖ ^ 2 / (σ_row k * (l : ℝ) ^ 3)) +
      θ / (η * (l : ℝ)) * (∑ j, ∑ t ∈ S_row k j, (‖h_row k j (n_row k j - 1) t‖ ^ 2 + ‖h_row k j 0 t‖ ^ 2)) +
      1 / (η * (l : ℝ)) * (∑ j, ∑ t ∈ S_row k j ∩ S_row k (s j), ‖ρ_row k j t‖ ^ 2) := by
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
  have hcov : ∀ I, ValidCell l I → RegCell (8 * b + 4) l v Y ω κ I →
      ((cross l v I a \ fluxLines b l K ϑ₀ v ω a I).card : ℝ) ≤ θ * ((cross l v I a).card : ℝ) :=
    fun I hIv hReg => fluxLines_card_bound (by omega) hl (by omega) (by omega) hK1 hK2 hκ (by linarith) hϑ hIv hReg
  intro k
  have hTk_card := card_transSet (by omega) (by omega) v a k ⟨0, hNpos⟩
  have hmiss : ∀ j, ((transSet l v a k \ S_row k j).card : ℝ) ≤ θ * σ_row k := by
    intro j
    dsimp [S_row, σ_row]
    by_cases hR : RegCell (8 * b + 4) l v Y ω κ (rowCell (L := L) l a k j)
    · rw [ite_eq_left hR]
      have hIv := valid_rowCell (L := L) (l := l) (by omega) a k j
      have himg : (transSet l v a k \ (transSet l v a k).filter fun t =>
          FluxGoodLine b l K ϑ₀ v ω a (rowStart l v a k j t)).image (rowStart l v a k j) =
          cross l v (rowCell (L := L) l a k j) a \ fluxLines b l K ϑ₀ v ω a (rowCell (L := L) l a k j) := by
        ext c
        rw [mem_image, mem_sdiff, ← image_rowStart_eq_cross (by omega) (by omega) v a k j]
        constructor
        · rintro ⟨t, ht, rfl⟩
          obtain ⟨htT, htS⟩ := mem_sdiff.mp ht
          exact ⟨mem_image_of_mem _ htT, fun hf => htS (mem_filter.mpr ⟨htT, (mem_filter.mp hf).2⟩)⟩
        · rintro ⟨hc, hnf⟩
          obtain ⟨t, htT, rfl⟩ := mem_image.mp hc
          exact ⟨t, mem_sdiff.mpr ⟨htT, fun h => hnf (mem_filter.mpr ⟨rowStart_mem_cross (by omega) (by omega) v a k j htT, (mem_filter.mp h).2⟩)⟩, rfl⟩
      have hcc := card_transSet (by omega) (by omega) v a k j
      rw [← card_image_of_injective _ (rowStart_inj l v a k j), himg, hcc.1]
      exact hcov _ hIv hR
    · rw [ite_eq_right hR, sdiff_self]; change (↑(∅ : Finset (ZMod L)).card:ℝ) ≤ _; rw [card_empty,Nat.cast_zero]; positivity
  have hSsub : ∀ j, S_row k j ⊆ transSet l v a k := fun j => by
    dsimp [S_row]; split_ifs; exact filter_subset _ _; exact subset_rfl
  refine flux_bound s (d_row k) (fun _ => σ_row k) (n_row k) (S_row k) (u_row k) (a₁_row k) (a₂_row k)
    (h_row k) (E_row k) (ρ_row k) hl0 hθ hη ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j; dsimp [n_row]; have := (len_bounds l (by omega) (by omega) (rowCell (L := L) l a k j) a (valid_rowCell (L := L) (l := l) (by omega) a k j)).1; omega
  · intro j; dsimp [n_row, d_row]; exact_mod_cast (Nat.sub_le _ _ |>.trans (Nat.sub_le _ _))
  · intro j; dsimp [n_row]
    have h1 := (len_bounds l (by omega) (by omega) (rowCell (L := L) l a k j) a (valid_rowCell (L := L) (l := l) (by omega) a k j)).1
    have : l ≤ 2 * (lenA l (rowCell (L := L) l a k j) a - 4 * b - 2) := by omega
    exact_mod_cast this
  · intro j; dsimp [d_row]
    exact_mod_cast (len_bounds l (by omega) (by omega) (rowCell (L := L) l a k j) a (valid_rowCell (L := L) (l := l) (by omega) a k j)).1
  · intro _; dsimp [σ_row]; exact_mod_cast (show 0 < (transSet l v a k).card by omega)
  · intro _; rfl
  · intro j; dsimp [σ_row]; exact_mod_cast card_le_card (hSsub j)
  · intro j
    have hsub : transSet l v a k ⊆ (S_row k j ∩ S_row k (s j)) ∪
        (transSet l v a k \ S_row k j) ∪ (transSet l v a k \ S_row k (s j)) := fun t ht => by
      by_cases h1 : t ∈ S_row k j
      · by_cases h2 : t ∈ S_row k (s j)
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨h1, h2⟩))
        · exact mem_union_right _ (mem_sdiff.mpr ⟨ht, h2⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨ht, h1⟩))
    have hc1 : (transSet l v a k).card ≤ (S_row k j ∩ S_row k (s j)).card +
        (transSet l v a k \ S_row k j).card + (transSet l v a k \ S_row k (s j)).card :=
      (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have hc2 : σ_row k ≤ ((S_row k j ∩ S_row k (s j)).card : ℝ) +
        ((transSet l v a k \ S_row k j).card : ℝ) + ((transSet l v a k \ S_row k (s j)).card : ℝ) := by
      dsimp [σ_row]; exact_mod_cast hc1
    linarith [hmiss j, hmiss (s j)]
  · intro j
    have hsub : S_row k j \ S_row k (s j) ⊆ transSet l v a k \ S_row k (s j) :=
      sdiff_subset_sdiff (hSsub j) subset_rfl
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hmiss (s j))
  · intro j
    have hsub : S_row k (s j) \ S_row k j ⊆ transSet l v a k \ S_row k j :=
      sdiff_subset_sdiff (hSsub (s j)) subset_rfl
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hmiss j)
  · intro j; exact (HubbardPlane.det2_norm _ _).2.1
  · intro j; dsimp [a₂_row]
    rw [norm_mul, RCLike.norm_conj, Ln.wallPhase_unit, mul_one]
    exact (HubbardPlane.det2_norm _ _).2.2
  · intro j hu t _
    have hw : WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω)
        (rowCell (L := L) l a k j) (rowCell (L := L) l a k (s j)) := by
      by_contra hnw; exact hu (by dsimp [u_row]; exact ite_eq_right hnw)
    dsimp [u_row, ρ_row]
    rw [ite_eq_left hw, ite_eq_left hw]
    have hel_pos : (0 : ℝ) < (d_row k j + d_row k (s j)) / 2 := by
      dsimp [d_row]
      have h1 : (l : ℝ) ≤ lenA l (rowCell (L := L) l a k j) a := by
        exact_mod_cast (len_bounds l (by omega) (by omega) (rowCell (L := L) l a k j) a (valid_rowCell (L := L) (l := l) (by omega) a k j)).1
      have h2 : (0 : ℝ) ≤ lenA l (rowCell (L := L) l a k (s j)) a := Nat.cast_nonneg _
      linarith
    have hel_ne : (((d_row k j + d_row k (s j)) / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hel_pos.ne'
    rw [mul_div_cancel₀ _ hel_ne]; ring

end SquareTJ.Large31
