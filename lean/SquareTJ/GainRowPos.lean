-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FluxRow
public import SquareTJ.GainRowCore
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

theorem rowPartPos {b l K : ℕ} {κ ϑ₀ δ : ℝ} (v : T2 L) (Y : Finset (T2 L))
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
  ∀ (T : ℕ → ℕ), (∀ I : T2 L, ValidCell l I → T (I a).val = 2 * b + 1 ∨ T (I a).val = lenA l I a - 2 * b - 2) →
      ∑ k : Fin (num l L), ∑ j : Fin (num l L), ∑ t ∈ S_row k j,
        (if RegCell (8 * b + 4) l v Y ω κ (rowCell (L := L) l a k j) then
          ‖meanM l v Y g ω a (sh a (T (rowCell (L := L) l a k j a).val) (rowStart l v a k j t))‖ ^ 2
        else 0) ≤
      meanMSqPos κ l v Y g a T ω := by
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
  intro T hT
  unfold meanMSqPos
  rw [sum_cellIdx_eq_rowCell (l := l) (by omega) (by omega) v a]
  refine sum_le_sum fun k _ => sum_le_sum fun j _ => ?_
  set I := rowCell (L := L) l a k j
  have hIv : ValidCell l I := valid_rowCell (L := L) (l := l) (by omega) a k j
  have hlen := len_bounds l (by omega) (by omega) I a hIv
  by_cases hR : RegCell (8 * b + 4) l v Y ω κ I
  swap
  · simp only [ite_eq_right hR, sum_const_zero]
    exact sum_nonneg fun z _ => by split_ifs; exact meanMSqAt_nonneg ..; exact le_rfl
  have hSsub : S_row k j ⊆ transSet l v a k := by dsimp [S_row]; rw [ite_eq_left hR]; exact filter_subset _ _
  set p₀ := T (I a).val with hp₀_def
  have hp₀_cases := hT I hIv
  have hp₀_lt : p₀ < lenA l I a := by rcases hp₀_cases with h | h <;> omega
  simp only [ite_eq_left hR]
  have hper_t : ∀ t ∈ S_row k j,
      ‖meanM l v Y g ω a (sh a p₀ (rowStart l v a k j t))‖ ^ 2 =
      meanMSqAt κ l v Y g a (sh a p₀ (rowStart l v a k j t)) ω := by
    intro t ht
    set c := rowStart l v a k j t
    have hcC := rowStart_mem_cross (by omega) (by omega) v a k j (hSsub ht)
    have hfg : FluxGoodLine b l K ϑ₀ v ω a c := by
      dsimp [S_row] at ht; rw [ite_eq_left hR] at ht; exact (mem_filter.mp ht).2
    have hpos := pos_first l (by omega) (by omega) v I a hIv c hcC p₀ hp₀_lt
    have hpos_p : cellIdx l v (sh a p₀ c + ee a) = I := by
      rw [sh_add_ee]; exact (pos_first l (by omega) (by omega) v I a hIv c hcC (p₀ + 1) (by rcases hp₀_cases with h | h <;> omega)).1
    have hpos_m : cellIdx l v (sh a p₀ c - ee a) = I := by
      have : sh a p₀ c - ee a = sh a (p₀ - 1) c := by
        have e : p₀ = (p₀ - 1) + 1 := by rcases hp₀_cases with h | h <;> omega
        conv_lhs => rw [e, sh_sub_ee]
      rw [this]; exact (pos_first l (by omega) (by omega) v I a hIv c hcC (p₀ - 1) (by rcases hp₀_cases with h | h <;> omega)).1
    have hlenS : lenS l v a c = lenA l I a := by unfold lenS lenA; rw [(mem_filter.mp hcC).2.1]
    have hnfl : ¬Flipped l v ω (sh a p₀ c) := fun hf =>
      hfg.1.2.1 p₀ (by omega) (by rcases hp₀_cases with h | h <;> omega)
        (by simpa only [Ln.stp, sh] using flipped_imp_badSite b l v ω _ hf)
    unfold meanMSqAt
    rw [ite_eq_left ⟨hnfl, by rw [hpos.1]; exact regCell_imp_quietArea hR, hpos_p.trans hpos.1.symm, hpos_m.trans hpos.1.symm⟩]
  rw [sum_congr rfl hper_t]
  have hinj : Set.InjOn (fun t => sh a p₀ (rowStart l v a k j t)) (S_row k j : Set (ZMod L)) :=
    fun t₁ _ t₂ _ h => rowStart_inj l v a k j (add_right_cancel h)
  rw [← sum_image (f := fun z => meanMSqAt κ l v Y g a z ω) hinj, ← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => meanMSqAt_nonneg ..
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
  have hcC := rowStart_mem_cross (by omega) (by omega) v a k j (hSsub ht)
  have hp := pos_first l (by omega) (by omega) v I a hIv _ hcC p₀ hp₀_lt
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp.1⟩, by rw [hp.2, hp.1]⟩

end SquareTJ.Large31
