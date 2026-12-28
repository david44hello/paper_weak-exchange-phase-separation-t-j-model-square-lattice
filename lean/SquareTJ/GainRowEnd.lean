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

theorem rowPartEnd {b l K : ℕ} {κ ϑ₀ δ : ℝ} (v : T2 L) (Y : Finset (T2 L))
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
          ‖Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K
              (fun p => meanM l v Y g ω a (onLine l v a (rowStart l v a k j t) p))
              (T (rowCell (L := L) l a k j a).val) -
            meanM l v Y g ω a (sh a (T (rowCell (L := L) l a k j a).val) (rowStart l v a k j t))‖ ^ 2
        else 0) ≤
      endFlipMaj l K v Y g a B_f T ω := by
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
  set S_k := (Icc 1 K).filter (fun m => ((2 ^ m : ℕ) : ℝ) ≤ 8 * B_f)
  have hL_r : ∀ m ∈ S_k, ∀ r ∈ Icc (-((2 ^ m : ℕ) : ℤ)) (2 ^ m : ℕ), (|r| : ℤ) + 3 < L := by
    intro m hm r hr
    have hmK : m ≤ K := (mem_Icc.mp (mem_filter.mp hm).1).2
    have h2m : 2 ^ m ≤ 16 * l := (Nat.pow_le_pow_right (by norm_num) hmK).trans hK2
    have hr' := abs_le.mpr (mem_Icc.mp hr)
    omega
  have hflip_nn : ∀ m ∈ S_k, ∀ z : T2 L,
      0 ≤ ∑ r ∈ Icc (-((2 ^ m : ℕ) : ℤ)) (2 ^ m : ℕ), flipLineT l v Y g a r z ω := fun m _ z =>
    sum_nonneg fun r _ => by unfold flipLineT flipT shiftedHopT dipSite; split_ifs <;> positivity
  have hper_cell : ∀ k j : Fin (num l L),
      ∑ t ∈ S_row k j,
        (if RegCell (8 * b + 4) l v Y ω κ (rowCell (L := L) l a k j) then
          ‖Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K
              (fun p => meanM l v Y g ω a (onLine l v a (rowStart l v a k j t) p))
              (T (rowCell (L := L) l a k j a).val) -
            meanM l v Y g ω a (sh a (T (rowCell (L := L) l a k j a).val) (rowStart l v a k j t))‖ ^ 2
        else 0) ≤
      36 * ∑ m ∈ S_k, ((2 : ℝ) ^ m)⁻¹ * ∑ z ∈ fullCell l v (rowCell (L := L) l a k j),
        if cellPos l v a z = T (cellIdx l v z a).val then
          ∑ r ∈ Icc (-((2 ^ m : ℕ) : ℤ)) (2 ^ m : ℕ), flipLineT l v Y g a r z ω
        else 0 := by
    intro k j
    set I := rowCell (L := L) l a k j
    have hIv : ValidCell l I := valid_rowCell (L := L) (l := l) (by omega) a k j
    have hlen := len_bounds l (by omega) (by omega) I a hIv
    by_cases hR : RegCell (8 * b + 4) l v Y ω κ I
    swap
    · simp only [ite_eq_right hR, sum_const_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg fun m hm => mul_nonneg (by positivity)
        (sum_nonneg fun z _ => by split_ifs; exact hflip_nn m hm z; exact le_rfl))
    have hSsub : S_row k j ⊆ transSet l v a k := by dsimp [S_row]; rw [ite_eq_left hR]; exact filter_subset _ _
    set p₀ := T (I a).val with hp₀_def
    have hp₀_cases := hT I hIv
    have hp₀_lt : p₀ < lenA l I a := by rcases hp₀_cases with h | h <;> omega
    have hper_t : ∀ t ∈ S_row k j,
        ‖Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K
            (fun p => meanM l v Y g ω a (onLine l v a (rowStart l v a k j t) p)) p₀ -
          meanM l v Y g ω a (sh a p₀ (rowStart l v a k j t))‖ ^ 2 ≤
        36 * ∑ m ∈ S_k, ((2 : ℝ) ^ m)⁻¹ *
          ∑ r ∈ Icc (-((2 ^ m : ℕ) : ℤ)) (2 ^ m : ℕ), flipLineT l v Y g a r (sh a p₀ (rowStart l v a k j t)) ω := by
      intro t ht
      set c := rowStart l v a k j t
      have hcC : c ∈ cross l v I a := rowStart_mem_cross (by omega) (by omega) v a k j (hSsub ht)
      have hfg : FluxGoodLine b l K ϑ₀ v ω a c := by
        dsimp [S_row] at ht; rw [ite_eq_left hR] at ht; exact (mem_filter.mp ht).2
      obtain ⟨-, hB1, h4⟩ := badFlip1_card_le (by omega) hl (by omega) hK1 hK2 hR hcC hfg
      have hBf_le : ((lineBad l v a K (badFlip1 b l v Y a ω) c).card : ℝ) ≤ B_f := by
        have : min ϑ₀ (1 / 32) ≤ ϑ₀ := min_le_left _ _
        dsimp [B_f]; nlinarith
      have hc0 : cellPos l v a c = 0 := (mem_filter.mp hcC).2.2
      have hlenS : lenS l v a c = lenA l I a := by unfold lenS lenA; rw [(mem_filter.mp hcC).2.1]
      have hon : onLine l v a c p₀ = sh a p₀ c := by
        unfold onLine Ln.stp sh; rw [hlenS, fold_of_lt hp₀_lt]
      have hpos := pos_first l (by omega) (by omega) v I a hIv c hcC p₀ hp₀_lt
      have hnbad : ¬badFlip1 b l v Y a ω (onLine l v a c p₀) := by
        rw [hon]
        have hwf : ¬badSite b l v ω (sh a p₀ c) := by
          have := hfg.1.2.1 p₀ (by omega) (by rcases hp₀_cases with h | h <;> omega)
          simpa only [Ln.stp, sh] using this
        have htr := onLine_trans_pos (by omega) (by omega) v a c hc0 p₀
        rw [hon] at htr
        have hlen_x : lenS l v a (sh a p₀ c) = lenA l I a := by unfold lenS lenA; rw [hpos.1]
        unfold badFlip1 badFlip1B
        push Not
        refine ⟨hwf, by omega, by rcases hp₀_cases with h | h <;> omega,
          by have := hfg.1.1.1; omega, by have := hfg.1.1.2; omega, fun z hzY => ?_⟩
        rw [hpos.1]; exact hR.1 z hzY
      have h1 := endpoint_fill_diffT_le (by omega) (by omega) hKpos hK2 v a (badFlip1 b l v Y a ω)
        (meanM l v Y g ω a) c hc0 p₀ (by omega) hnbad h4 B_f hBf_le (by omega)
      rw [hon] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun m hm =>
        mul_le_mul_of_nonneg_left (sum_le_sum fun r hr =>
          diffT_meanM_le v Y g a r _ (badFlip1 b l v Y a ω) ω (hL_r m hm r hr)
            (fun x hx => not_badFlip1_imp_isolated1 (by omega) (by omega) (by omega) v Y a ω x hx))
        (by positivity)) (by norm_num))
    simp only [ite_eq_left hR]
    refine (sum_le_sum hper_t).trans ?_
    rw [← mul_sum, sum_comm]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun m hm => ?_) (by norm_num)
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hinj : Set.InjOn (fun t => sh a p₀ (rowStart l v a k j t)) (S_row k j : Set (ZMod L)) :=
      fun t₁ _ t₂ _ h => rowStart_inj l v a k j (add_right_cancel h)
    rw [← sum_image (f := fun z => ∑ r ∈ Icc (-((2^m:ℕ):ℤ)) (2^m:ℕ), flipLineT l v Y g a r z ω) hinj, ← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => hflip_nn m hm z
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
    have hcC := rowStart_mem_cross (by omega) (by omega) v a k j (hSsub ht)
    have hp := pos_first l (by omega) (by omega) v I a hIv _ hcC p₀ hp₀_lt
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp.1⟩, by rw [hp.2, hp.1]⟩
  refine (sum_le_sum fun k _ => sum_le_sum fun j _ => hper_cell k j).trans (le_of_eq ?_)
  unfold endFlipMaj
  simp only [← mul_sum]
  congr 1
  rw [← sum_product', sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [← mul_sum]
  congr 1
  rw [sum_product]
  exact (sum_cellIdx_eq_rowCell (l := l) (by omega) (by omega) v a _).symm

end SquareTJ.Large31
