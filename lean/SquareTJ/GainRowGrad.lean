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

theorem rowPartGrad {b l K : ℕ} {κ ϑ₀ δ : ℝ} (v : T2 L) (Y : Finset (T2 L))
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
  ∑ k : Fin (num l L), ∑ j : Fin (num l L), ∑ t ∈ S_row k j,
      ∑ i ∈ range (n_row k j - 1) \ E_row k j t, ‖h_row k j (i + 1) t - h_row k j i t‖ ^ 2 ≤
      ∑ x : T2 L, gradSite l v Y F κ ω b a x := by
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
  rw [sum_cellIdx_eq_rowCell (l := l) (by omega) (by omega) v a]
  refine sum_le_sum fun k _ => sum_le_sum fun j _ => ?_
  set I := rowCell (L := L) l a k j
  have hIv : ValidCell l I := valid_rowCell (L := L) (l := l) (by omega) a k j
  have hnlen : n_row k j = lenA l I a - 4*b-2 := rfl
  by_cases hR : RegCell (8 * b + 4) l v Y ω κ I
  swap
  · have h0 : ∑ t ∈ S_row k j, ∑ i ∈ range (n_row k j - 1) \ E_row k j t,
        ‖h_row k j (i + 1) t - h_row k j i t‖ ^ 2 = 0 :=
      sum_eq_zero fun t _ => sum_eq_zero fun i _ => by dsimp only [h_row]; rw [ite_eq_right hR,ite_eq_right hR]; simp
    rw [h0]; exact sum_nonneg fun x _ => gradSite_nonneg ..
  have hlen := len_bounds l (by omega) (by omega) I a hIv
  -- Rewrite `∑ x ∈ fullCell I` via `sum_first` over `cross I` and `range (lenA I)`
  have hcell_sum : ∑ x ∈ fullCell l v I, gradSite l v Y F κ ω b a x =
      ∑ t ∈ transSet l v a k, ∑ p ∈ range (lenA l I a),
        gradSite l v Y F κ ω b a (sh a p (rowStart l v a k j t)) := by
    have hsf := sum_first l (by omega) (by omega) v I a hIv (gradSite l v Y F κ ω b a)
    have hfc : ∑ x ∈ fullCell l v I, gradSite l v Y F κ ω b a x =
        ∑ x : T2 L, if cellIdx l v x = I then gradSite l v Y F κ ω b a x else 0 := by
      unfold fullCell; rw [sum_filter]
    rw [hfc, hsf, ← image_rowStart_eq_cross (by omega) (by omega) v a k j,
      sum_image (fun t₁ _ t₂ _ h => rowStart_inj l v a k j h)]
  rw [hcell_sum]
  have hSsub : S_row k j ⊆ transSet l v a k := by dsimp [S_row]; rw [ite_eq_left hR]; exact filter_subset _ _
  refine (sum_le_sum fun t ht => ?_).trans (sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ =>
    sum_nonneg fun _ _ => gradSite_nonneg ..)
  have hfg : FluxGoodLine b l K ϑ₀ v ω a (rowStart l v a k j t) := by
    dsimp [S_row] at ht; rw [ite_eq_left hR] at ht; exact (mem_filter.mp ht).2
  have hcC : rowStart l v a k j t ∈ cross l v I a := rowStart_mem_cross (by omega) (by omega) v a k j (hSsub ht)
  have hbf4 := (badFlip1_card_le (by omega) hl (by omega) hK1 hK2 hR hcC hfg).2.2
  have hlenS : lenS l v a (rowStart l v a k j t) = lenA l I a := by
    unfold lenS lenA; rw [(mem_filter.mp hcC).2.1]
  have hper_i : ∀ i ∈ range (n_row k j - 1) \ E_row k j t,
      ‖h_row k j (i + 1) t - h_row k j i t‖ ^ 2 ≤
        gradSite l v Y F κ ω b a (sh a (2 * b + 1 + i) (rowStart l v a k j t)) := by
    intro i hi
    obtain ⟨hi_r, hi_nE⟩ := mem_sdiff.mp hi
    have hi_lt : i < n_row k j - 1 := mem_range.mp hi_r
    dsimp only [h_row]
    rw [ite_eq_left hR,ite_eq_left hR]
    have hp_lt : 2 * b + 1 + i < lenA l I a - 1 := by omega
    have hnotJ : 2 * b + 1 + i ∉ Fill.jset (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K
        (fun p => meanM l v Y g ω a (onLine l v a (rowStart l v a k j t) p)) (lenA l I a - 1) := by
      intro hm; apply hi_nE; dsimp [E_row]; rw [ite_eq_left hR]
      exact mem_filter.mpr ⟨hi_r, hm⟩
    have hoth := Fill.fill_other hKpos hbf4
      (fun p => meanM l v Y g ω a (onLine l v a (rowStart l v a k j t) p))
      (mem_range.mpr hp_lt) hnotJ
    have heq_idx : 2 * b + 1 + (i + 1) = (2 * b + 1 + i) + 1 := by omega
    rw [heq_idx]
    rcases hoth with hconst | ⟨hn1, hn2, hf1, hf2⟩
    · rw [hconst, sub_self, norm_zero, zero_pow two_ne_zero]; exact gradSite_nonneg ..
    · rw [hf1, hf2]
      have hon1 : onLine l v a (rowStart l v a k j t) (2 * b + 1 + i) = sh a (2 * b + 1 + i) (rowStart l v a k j t) := by
        unfold onLine Ln.stp sh; rw [hlenS, fold_of_lt (by omega)]
      have hon2 : onLine l v a (rowStart l v a k j t) (2 * b + 1 + i + 1) =
          sh a (2 * b + 1 + i) (rowStart l v a k j t) + ee a := by
        unfold onLine; rw [hlenS, fold_of_lt (by omega)]
        exact (sh_add_ee a _ _).symm
      rw [hon1, hon2]
      set x := sh a (2 * b + 1 + i) (rowStart l v a k j t)
      have hx_pos := pos_first l (by omega) (by omega) v I a hIv _ hcC (2 * b + 1 + i) (by omega)
      have hx1_pos : cellIdx l v (x + ee a) = I ∧ cellPos l v a (x + ee a) = 2 * b + 1 + i + 1 := by
        rw [show x + ee a = sh a (2 * b + 1 + i + 1) (rowStart l v a k j t) from sh_add_ee a _ _]
        exact pos_first l (by omega) (by omega) v I a hIv _ hcC (2 * b + 1 + i + 1) (by omega)
      have hnb1 : ¬badFlip1 b l v Y a ω x := fun hb' =>
        hn1 (mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [hon1]⟩)
      have hnb2 : ¬badFlip1 b l v Y a ω (x + ee a) := fun hb' =>
        hn2 (mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [hon2]⟩)
      have htr1 : transGood b l v a x := by
        have ht0 := onLine_trans_pos (by omega) (by omega) v a (rowStart l v a k j t) (mem_filter.mp hcC).2.2 (2 * b + 1 + i)
        rw [hon1] at ht0
        unfold transGood; rw [ht0.1, ht0.2]; exact hfg.1.1
      have htr2 : transGood b l v a (x + ee a) := by
        have ht0 := onLine_trans_pos (by omega) (by omega) v a (rowStart l v a k j t) (mem_filter.mp hcC).2.2 (2 * b + 1 + i + 1)
        rw [hon2] at ht0
        unfold transGood; rw [ht0.1, ht0.2]; exact hfg.1.1
      have hlenx1 : lenS l v a x = lenA l I a := by unfold lenS lenA; rw [hx_pos.1]
      have hlenx2 : lenS l v a (x + ee a) = lenA l I a := by unfold lenS lenA; rw [hx1_pos.1]
      have hxv : cellPos l v a x = 2*b+1+i := hx_pos.2
      have hiso1 := not_badFlip1_interior_imp_isolated_b (by omega) (by omega) v Y a ω x hnb1
        (by omega) (by omega) htr1
      have hiso2 := not_badFlip1_interior_imp_isolated_b (by omega) (by omega) v Y a ω (x + ee a) hnb2
        (by omega) (by omega) htr2
      have hsec : Sec1 l v (useCell l v Y κ) ω x := by
        unfold Sec1 useCell
        rw [hx_pos.1]
        refine ⟨?_, ?_⟩
        · rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro z hz
          obtain ⟨hzY, hzD⟩ := mem_inter.mp hz
          exact hR.1 z hzY (mem_filter.mp hzD).2
        · have hfc : l ^ 2 ≤ (fullCell l v I).card := by
            rw [← hx_pos.1]; exact (card_fullCell l (by omega) (by omega) v x).1
          have hfc_r : (l : ℝ) ^ 2 ≤ ((fullCell l v I).card : ℝ) := by exact_mod_cast hfc
          push_cast
          have h1 : ((ω I).2.card : ℝ) + 1 ≤ 4 * κ ^ 2 * (l : ℝ) ^ 2 := by linarith [hR.2.1, hκl2]
          have h2 : 4 * κ ^ 2 * (l : ℝ) ^ 2 ≤ 4 * κ ^ 2 * ((fullCell l v I).card : ℝ) :=
            mul_le_mul_of_nonneg_left hfc_r (by positivity)
          linarith
      unfold gradSite
      rw [ite_eq_left hsec, ite_eq_left ⟨hiso1.2, hiso2.2, hiso1.1, hiso2.1⟩]
      <;> exact le_rfl
  refine (sum_le_sum hper_i).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => gradSite_nonneg ..).trans ?_
  have hshift_rng := sum_shift_le (fun p => gradSite l v Y F κ ω b a (sh a p (rowStart l v a k j t)))
    (fun _ => gradSite_nonneg ..) (q := 2 * b + 1) (m := n_row k j - 1) (n := lenA l I a)
    (by omega)
  exact hshift_rng

end SquareTJ.Large31
