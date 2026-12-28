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

theorem rowPartGaps {b l K : ℕ} {κ ϑ₀ δ : ℝ} (v : T2 L) (Y : Finset (T2 L))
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
  1 / (η * (l : ℝ)) * ∑ k : Fin (num l L), ∑ j : Fin (num l L), ∑ t ∈ S_row k j,
      (∑ i ∈ range (n_row k j - 1) ∩ E_row k j t, ‖h_row k j (i + 1) t - h_row k j i t‖) ^ 2 ≤
      16 * B_f / (η * (l : ℝ)) * jumpTotal l v a K (badFlip1 b l v Y a ω) (meanM l v Y g ω a) := by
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
  have hsum_le : ∑ k : Fin (num l L), ∑ j : Fin (num l L), ∑ t ∈ S_row k j,
      (∑ i ∈ range (n_row k j - 1) ∩ E_row k j t, ‖h_row k j (i + 1) t - h_row k j i t‖) ^ 2 ≤
      16 * B_f * jumpTotal l v a K (badFlip1 b l v Y a ω) (meanM l v Y g ω a) := by
    unfold jumpTotal
    rw [mul_sum, sum_cellIdx_eq_rowCell (l := l) (by omega) (by omega) v a]
    refine sum_le_sum fun k _ => sum_le_sum fun j _ => ?_
    set I := rowCell (L := L) l a k j
    have hIv : ValidCell l I := valid_rowCell (L := L) (l := l) (by omega) a k j
    by_cases hR : RegCell (8 * b + 4) l v Y ω κ I
    swap
    · have h0 : ∑ t ∈ S_row k j, (∑ i ∈ range (n_row k j - 1) ∩ E_row k j t,
          ‖h_row k j (i + 1) t - h_row k j i t‖) ^ 2 = 0 :=
        sum_eq_zero fun t _ => by dsimp [E_row]; rw [ite_eq_right hR]; simp
      rw [h0]
      exact sum_nonneg fun s _ => mul_nonneg (by positivity) (by split_ifs <;> positivity)
    have hSsub : S_row k j ⊆ transSet l v a k := by dsimp [S_row]; rw [ite_eq_left hR]; exact filter_subset _ _
    have hper_t : ∀ t ∈ S_row k j,
        (∑ i ∈ range (n_row k j - 1) ∩ E_row k j t, ‖h_row k j (i + 1) t - h_row k j i t‖) ^ 2 ≤
        16 * B_f * (if cellPos l v a (rowStart l v a k j t) = 0 ∧
            4 * (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)).card ≤ 2 ^ (K - 1) then
          ∑ p ∈ Fill.jset (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K
              (fun q => meanM l v Y g ω a (onLine l v a (rowStart l v a k j t) q))
              (lenS l v a (rowStart l v a k j t) - 1),
            ‖Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K
                (fun q => meanM l v Y g ω a (onLine l v a (rowStart l v a k j t) q)) (p + 1) -
              Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K
                (fun q => meanM l v Y g ω a (onLine l v a (rowStart l v a k j t) q)) p‖ ^ 2 /
              2 ^ Fill.jlev (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K p
        else 0) := by
      intro t ht
      set c := rowStart l v a k j t
      have hcC : c ∈ cross l v I a := rowStart_mem_cross (by omega) (by omega) v a k j (hSsub ht)
      have hfg : FluxGoodLine b l K ϑ₀ v ω a c := by
        dsimp [S_row] at ht; rw [ite_eq_left hR] at ht; exact (mem_filter.mp ht).2
      obtain ⟨-, hcardB, h4⟩ := badFlip1_card_le (by omega) hl (by omega) hK1 hK2 hR hcC hfg
      have hcardBf : ((lineBad l v a K (badFlip1 b l v Y a ω) c).card : ℝ) ≤ B_f := by
        have : min ϑ₀ (1 / 32) ≤ ϑ₀ := min_le_left _ _
        dsimp [B_f]; nlinarith
      have hc0 : cellPos l v a c = 0 := (mem_filter.mp hcC).2.2
      have hlenS : lenS l v a c = lenA l I a := by unfold lenS lenA; rw [(mem_filter.mp hcC).2.1]
      rw [ite_eq_left ⟨hc0, h4⟩, hlenS]
      set N := lineBad l v a K (badFlip1 b l v Y a ω) c
      set u := fun q => meanM l v Y g ω a (onLine l v a c q)
      have hsub_sum : ∑ i ∈ range (n_row k j - 1) ∩ E_row k j t, ‖h_row k j (i + 1) t - h_row k j i t‖ ≤
          ∑ p ∈ Fill.jset N K u (lenA l I a - 1), ‖Fill.fill N K u (p + 1) - Fill.fill N K u p‖ := by
        have h1 : ∑ i ∈ range (n_row k j - 1) ∩ E_row k j t, ‖h_row k j (i + 1) t - h_row k j i t‖ =
            ∑ p ∈ (range (n_row k j - 1) ∩ E_row k j t).image (fun i => 2 * b + 1 + i),
              ‖Fill.fill N K u (p + 1) - Fill.fill N K u p‖ := by
          rw [sum_image (fun i₁ _ i₂ _ h => by omega)]
          refine sum_congr rfl fun i _ => ?_
          dsimp only [h_row]; rw [ite_eq_left hR,ite_eq_left hR, show 2 * b + 1 + (i + 1) = (2 * b + 1 + i) + 1 by omega]
          <;> rfl
        rw [h1]
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => norm_nonneg _
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
        have hiE := (mem_inter.mp hi).2
        dsimp [E_row] at hiE; rw [ite_eq_left hR] at hiE
        exact (mem_filter.mp hiE).2
      have hsq := pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) hsub_sum 2
      refine hsq.trans ((Fill.fill_jumps u (lenA l I a - 1)).trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun _ _ => by positivity)
    refine (sum_le_sum hper_t).trans ?_
    let f : T2 L → ℝ := fun c => 16 * B_f * (if cellPos l v a c = 0 ∧
            4 * (lineBad l v a K (badFlip1 b l v Y a ω) c).card ≤ 2 ^ (K - 1) then
          ∑ p ∈ Fill.jset (lineBad l v a K (badFlip1 b l v Y a ω) c) K
              (fun q => meanM l v Y g ω a (onLine l v a c q))
              (lenS l v a c - 1),
            ‖Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) c) K
                (fun q => meanM l v Y g ω a (onLine l v a c q)) (p + 1) -
              Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) c) K
                (fun q => meanM l v Y g ω a (onLine l v a c q)) p‖ ^ 2 /
              2 ^ Fill.jlev (lineBad l v a K (badFlip1 b l v Y a ω) c) K p
        else 0)
    change (∑ t ∈ S_row k j, f (rowStart l v a k j t)) ≤ ∑ c ∈ fullCell l v I, f c
    rw [← sum_image (f := f) (g := rowStart l v a k j) (fun t₁ _ t₂ _ h => rowStart_inj l v a k j h)]
    refine sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun c _ _ =>
      mul_nonneg (by positivity) (by split_ifs <;> positivity)
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hc
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (rowStart_mem_cross (by omega) (by omega) v a k j (hSsub ht))).2.1⟩
  calc _ ≤ 1 / (η * (l : ℝ)) * (16 * B_f * jumpTotal l v a K (badFlip1 b l v Y a ω) (meanM l v Y g ω a)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = _ := by ring

end SquareTJ.Large31
