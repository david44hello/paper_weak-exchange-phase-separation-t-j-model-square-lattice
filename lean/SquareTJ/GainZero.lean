-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FluxRow
public import SquareTJ.GainRowData
import all SquareTJ.Large31Hops
import all SquareTJ.Large31FlipGap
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

set_option maxHeartbeats 900000
/-- Bound on **(T3)** (zero-mean term). -/
lemma flux_T3_bound {b l K : ℕ} {κ ϑ₀ θ η : ℝ} (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (a : Fin 2)
    (hb : 2 ≤ b) (hl : 576 ≤ l) (hbl : 64 * (4 * b + 290) ≤ l) (hL : 4 * l ≤ L)
    (hK1 : 4 * l ≤ 2 ^ K) (hK2 : 2 ^ K ≤ 16 * l)
    (hκ : 0 < κ) (hκ8 : κ ≤ 1 / 8) (hϑ : 0 < ϑ₀) (hη : 0 < η)
    (hθ : 0 < θ) (hθ64 : θ ≤ 1 / 64)
    (hcov : ∀ I, ValidCell l I → RegCell (8 * b + 4) l v Y ω κ I →
      ((cross l v I a \ fluxLines b l K ϑ₀ v ω a I).card : ℝ) ≤ θ * ((cross l v I a).card : ℝ)) :
    let ε : ℝ := θ + 4 * min ϑ₀ (1 / 32) + (4 * (b : ℝ) + 290) / (l : ℝ)
    8 / η * ∑ k : Fin (num l L), ∑ j : Fin (num l L),
      ‖∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, ∑ i ∈ range (nRow b l a k j),
        hRow b l K κ v Y g ω a k j i t‖ ^ 2 / (σRow l v a k * (l : ℝ) ^ 3) ≤
    16 / η * (
      144 * (ϑ₀ + 72 / (l : ℝ)) * (K : ℝ) / (l : ℝ) ^ 2 * (∑ s : T2 L, meanMSqAt κ l v Y g a s ω) +
      64 / (l : ℝ) ^ 4 * errMeanArea κ l v Y g a ω +
      64 / (l : ℝ) ^ 6 * errSelf l v Y g a ω +
      64 * ε / (l : ℝ) ^ 4 * errWeightArea κ l v Y g ω +
      2 / (l : ℝ) ^ 2 * errDip l v Y g a ω) := by
  intro ε
  have hlr : (576 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hKpos : 1 ≤ K := by
    by_contra hc; have : K = 0 := by omega
    rw [this] at hK1; omega
  have hε0 : 0 ≤ ε := by dsimp [ε]; have : 0 ≤ min ϑ₀ (1 / 32) := le_min hϑ.le (by norm_num); positivity
  have hε_le : ε ≤ 1 / 4 := by
    have h2 : 4 * min ϑ₀ (1 / 32) ≤ 1 / 8 := by linarith [min_le_right ϑ₀ (1 / 32 : ℝ)]
    have h3 : (4 * (b : ℝ) + 290) / (l : ℝ) ≤ 1 / 64 := by
      rw [div_le_iff₀ hl0]
      have : (64 : ℝ) * (4 * (b : ℝ) + 290) ≤ (l : ℝ) := by exact_mod_cast hbl
      linarith
    dsimp [ε]; linarith
  have hper_cell : ∀ k j : Fin (num l L),
      ‖∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, ∑ i ∈ range (nRow b l a k j),
          hRow b l K κ v Y g ω a k j i t‖ ^ 2 / (σRow l v a k * (l : ℝ) ^ 3) ≤
      2 * (144 * (ϑ₀ + 72 / (l : ℝ)) * (K : ℝ) / (l : ℝ) ^ 2 *
          (∑ s ∈ fullCell l v (rowCell l a k j), meanMSqAt κ l v Y g a s ω) +
        64 / (l : ℝ) ^ 4 * (∑ s ∈ fullCell l v (rowCell l a k j), meanAtArea κ l v Y g a ω s) +
        64 / (l : ℝ) ^ 6 * (∑ s ∈ fullCell l v (rowCell l a k j), selfAt l v Y g a ω s) +
        64 * ε / (l : ℝ) ^ 4 * (∑ s ∈ fullCell l v (rowCell l a k j), weightAtArea κ l v Y g ω s) +
        2 / (l : ℝ) ^ 2 * (∑ s ∈ fullCell l v (rowCell l a k j), dipAt l v Y g a ω s)) := by
    intro k j
    set I := rowCell l a k j
    have hIv : ValidCell l I := valid_rowCell (by omega) a k j
    have hnn_cell : 0 ≤ 2 * (144 * (ϑ₀ + 72 / (l : ℝ)) * (K : ℝ) / (l : ℝ) ^ 2 *
          (∑ s ∈ fullCell l v I, meanMSqAt κ l v Y g a s ω) +
        64 / (l : ℝ) ^ 4 * (∑ s ∈ fullCell l v I, meanAtArea κ l v Y g a ω s) +
        64 / (l : ℝ) ^ 6 * (∑ s ∈ fullCell l v I, selfAt l v Y g a ω s) +
        64 * ε / (l : ℝ) ^ 4 * (∑ s ∈ fullCell l v I, weightAtArea κ l v Y g ω s) +
        2 / (l : ℝ) ^ 2 * (∑ s ∈ fullCell l v I, dipAt l v Y g a ω s)) := by
      have h1 : 0 ≤ ∑ s ∈ fullCell l v I, meanMSqAt κ l v Y g a s ω := sum_nonneg fun _ _ => meanMSqAt_nonneg ..
      have h2 : 0 ≤ ∑ s ∈ fullCell l v I, meanAtArea κ l v Y g a ω s := sum_nonneg fun _ _ => meanAtArea_nonneg ..
      have h3 : 0 ≤ ∑ s ∈ fullCell l v I, selfAt l v Y g a ω s := sum_nonneg fun _ _ => selfAt_nonneg _
      have h4 : 0 ≤ ∑ s ∈ fullCell l v I, weightAtArea κ l v Y g ω s := sum_nonneg fun _ _ => weightAtArea_nonneg ..
      have h5 : 0 ≤ ∑ s ∈ fullCell l v I, dipAt l v Y g a ω s := sum_nonneg fun _ _ => dipAt_nonneg _
      positivity
    by_cases hR : RegCell (8 * b + 4) l v Y ω κ I
    swap
    · have h0 : ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, ∑ i ∈ range (nRow b l a k j),
          hRow b l K κ v Y g ω a k j i t = 0 :=
        sum_eq_zero fun t _ => sum_eq_zero fun i _ => by unfold hRow; exact ite_eq_right hR
      rw [h0, norm_zero, zero_pow two_ne_zero, zero_div]; exact hnn_cell
    have hSsub : SRow b l K ϑ₀ κ v Y ω a k j ⊆ transSet l v a k := by
      unfold SRow; rw [ite_eq_left hR]; exact filter_subset _ _
    have hnlen : nRow b l a k j = lenA l I a-4*b-2 := rfl
    have hlen := len_bounds l (by omega) (by omega) I a hIv
    have hcc := card_transSet (l := l) (by omega) (by omega) v a k j
    have hσ_pos : (0 : ℝ) < σRow l v a k := by
      unfold σRow; exact_mod_cast (show 0 < (transSet l v a k).card by omega)
    have hσ_ge : (l : ℝ) ≤ σRow l v a k := by unfold σRow; exact_mod_cast hcc.2.1
    let H_of : ZMod L → Finset ℕ := fun t => (range (nRow b l a k j)).filter fun i =>
      1 ≤ Fill.hv (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K (2 * b + 1 + i)
    let G_of : ZMod L → Finset ℕ := fun t => (range (nRow b l a k j)).filter fun i =>
      Fill.hv (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K (2 * b + 1 + i) = 0
    have hsplit_sum : ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, ∑ i ∈ range (nRow b l a k j),
          hRow b l K κ v Y g ω a k j i t =
        (∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, ∑ i ∈ H_of t, hRow b l K κ v Y g ω a k j i t) +
        (∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, ∑ i ∈ G_of t, hRow b l K κ v Y g ω a k j i t) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter_add_sum_filter_not (range (nRow b l a k j)) (fun i =>
        1 ≤ Fill.hv (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K (2 * b + 1 + i))]
      congr 1; refine sum_congr ?_ fun _ _ => rfl
      ext i; simp only [G_of, mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hsplit_sum]
    have h2split : ‖(∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, ∑ i ∈ H_of t, hRow b l K κ v Y g ω a k j i t) +
        (∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, ∑ i ∈ G_of t, hRow b l K κ v Y g ω a k j i t)‖ ^ 2 /
        (σRow l v a k * (l : ℝ) ^ 3) ≤
        2 * (‖∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, ∑ i ∈ H_of t, hRow b l K κ v Y g ω a k j i t‖ ^ 2 /
            (σRow l v a k * (l : ℝ) ^ 3) +
          ‖∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, ∑ i ∈ G_of t, hRow b l K κ v Y g ω a k j i t‖ ^ 2 /
            (σRow l v a k * (l : ℝ) ^ 3)) := by
      refine (div_le_div_of_nonneg_right (norm_sq_add2' _ _) (by positivity)).trans (le_of_eq ?_)
      ring
    refine h2split.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    -- Part A: heavy positions
    have hPartA : ‖∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, ∑ i ∈ H_of t, hRow b l K κ v Y g ω a k j i t‖ ^ 2 /
        (σRow l v a k * (l : ℝ) ^ 3) ≤
        144 * (ϑ₀ + 72 / (l : ℝ)) * (K : ℝ) / (l : ℝ) ^ 2 *
          (∑ s ∈ fullCell l v I, meanMSqAt κ l v Y g a s ω) := by
      have hcs : ‖∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, ∑ i ∈ H_of t, hRow b l K κ v Y g ω a k j i t‖ ^ 2 ≤
          ((∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, (H_of t).card : ℕ) : ℝ) *
            (∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, ∑ i ∈ H_of t, ‖hRow b l K κ v Y g ω a k j i t‖ ^ 2) := by
        have he1 : ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, ∑ i ∈ H_of t, hRow b l K κ v Y g ω a k j i t =
            ∑ p ∈ (SRow b l K ϑ₀ κ v Y ω a k j).sigma H_of, hRow b l K κ v Y g ω a k j p.2 p.1 :=
          by rw [sum_sigma]
        have he2 : ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, ∑ i ∈ H_of t, ‖hRow b l K κ v Y g ω a k j i t‖ ^ 2 =
            ∑ p ∈ (SRow b l K ϑ₀ κ v Y ω a k j).sigma H_of, ‖hRow b l K κ v Y g ω a k j p.2 p.1‖ ^ 2 :=
          by rw [sum_sigma]
        rw [he1, he2, ← card_sigma]
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
      have hH_card : ((∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, (H_of t).card : ℕ) : ℝ) ≤
          4 * σRow l v a k * (ϑ₀ * (l : ℝ) + 72) := by
        have h1 : ∀ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, ((H_of t).card : ℝ) ≤ 4 * (ϑ₀ * (l : ℝ) + 72) := by
          intro t ht
          set c := rowStart l v a k j t
          have hcC := rowStart_mem_cross (by omega) (by omega) v a k j (hSsub ht)
          have hfg : FluxGoodLine b l K ϑ₀ v ω a c := by
            unfold SRow at ht; rw [ite_eq_left hR] at ht; exact (mem_filter.mp ht).2
          obtain ⟨-, hB1, -⟩ := badFlip1_card_le (by omega) hl (by omega) hK1 hK2 hR hcC hfg
          have hinj : (H_of t).card ≤ ((range (2 ^ K)).filter fun p =>
              1 ≤ Fill.hv (lineBad l v a K (badFlip1 b l v Y a ω) c) K p).card := by
            refine card_le_card_of_injOn (fun i => 2 * b + 1 + i) ?_ (fun _ _ _ _ h => Nat.add_left_cancel h)
            intro i hi
            obtain ⟨hir, hhv⟩ := mem_filter.mp (mem_coe.mp hi)
            have := mem_range.mp hir
            exact mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (by change 2*b+1+i < 2^K; omega), hhv⟩)
          have hc := hinj.trans (heavy_count_le _ K)
          have hcr : ((H_of t).card : ℝ) ≤ 4 * ((lineBad l v a K (badFlip1 b l v Y a ω) c).card : ℝ) := by
            exact_mod_cast hc
          have : min ϑ₀ (1 / 32) ≤ ϑ₀ := min_le_left _ _
          nlinarith
        rw [Nat.cast_sum]
        refine (sum_le_sum h1).trans ?_
        rw [sum_const, nsmul_eq_mul]
        have hSc : ((SRow b l K ϑ₀ κ v Y ω a k j).card : ℝ) ≤ σRow l v a k := by
          unfold σRow; exact_mod_cast card_le_card hSsub
        have : 0 ≤ 4 * (ϑ₀ * (l : ℝ) + 72) := by positivity
        nlinarith
      have hH_sq : ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, ∑ i ∈ H_of t, ‖hRow b l K κ v Y g ω a k j i t‖ ^ 2 ≤
          36 * (K : ℝ) * ∑ s ∈ fullCell l v I, meanMSqAt κ l v Y g a s ω := by
        have hline : ∀ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, ∑ i ∈ H_of t, ‖hRow b l K κ v Y g ω a k j i t‖ ^ 2 ≤
            36 * (K : ℝ) * ∑ p ∈ range (lenA l I a),
              meanMSqAt κ l v Y g a (sh a p (rowStart l v a k j t)) ω := by
          intro t ht
          set c := rowStart l v a k j t
          have hcC := rowStart_mem_cross (by omega) (by omega) v a k j (hSsub ht)
          have hfg : FluxGoodLine b l K ϑ₀ v ω a c := by
            unfold SRow at ht; rw [ite_eq_left hR] at ht; exact (mem_filter.mp ht).2
          obtain ⟨-, -, h4⟩ := badFlip1_card_le (by omega) hl (by omega) hK1 hK2 hR hcC hfg
          have hlenS : lenS l v a c = lenA l I a := by unfold lenS lenA; rw [(mem_filter.mp hcC).2.1]
          set N := lineBad l v a K (badFlip1 b l v Y a ω) c
          set u := fun q => meanM l v Y g ω a (onLine l v a c q)
          have h1 : ∑ i ∈ H_of t, ‖hRow b l K κ v Y g ω a k j i t‖ ^ 2 ≤
              ∑ p ∈ (range (2 ^ K)).filter (fun p => 1 ≤ Fill.hv N K p), ‖Fill.fill N K u p‖ ^ 2 := by
            rw [show ∑ i ∈ H_of t, ‖hRow b l K κ v Y g ω a k j i t‖ ^ 2 =
                ∑ p ∈ (H_of t).image (fun i => 2 * b + 1 + i), ‖Fill.fill N K u p‖ ^ 2 by
              rw [sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]
              refine sum_congr rfl fun i _ => by unfold hRow; rw [ite_eq_left hR]]
            refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => sq_nonneg _
            obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
            obtain ⟨hir, hhv⟩ := mem_filter.mp hi
            have := mem_range.mp hir
            exact mem_filter.mpr ⟨mem_range.mpr (by change 2*b+1+i < 2^K; omega), hhv⟩
          refine (h1.trans (heavy_fill_sq_sum_le N K hKpos h4 u)).trans ?_
          have hfold : ∑ q ∈ (range (2 ^ K)).filter (fun q => q ∉ N), ‖u q‖ ^ 2 ≤
              18 * ∑ p ∈ range (lenA l I a), meanMSqAt κ l v Y g a (sh a p c) ω := by
            have hmap : ∀ q ∈ (range (2 ^ K)).filter (fun q => q ∉ N),
                fold (lenA l I a) q ∈ range (lenA l I a) := fun q _ => mem_range.mpr (fold_lt (by omega) q)
            rw [← sum_fiberwise_of_maps_to hmap, mul_sum]
            refine sum_le_sum fun p _ => ?_
            have hterm_q : ∀ q ∈ ((range (2 ^ K)).filter fun q => q ∉ N).filter (fun q => fold (lenA l I a) q = p),
                ‖u q‖ ^ 2 ≤ meanMSqAt κ l v Y g a (sh a p c) ω := by
              intro q hq
              obtain ⟨hqG, hfq⟩ := mem_filter.mp hq
              obtain ⟨hqK, hqN⟩ := mem_filter.mp hqG
              have hon : onLine l v a c q = sh a p c := by
                unfold onLine Ln.stp sh; rw [hlenS, hfq]
              have hnb : ¬badFlip1 b l v Y a ω (sh a p c) := fun hb' =>
                hqN (mem_filter.mpr ⟨hqK, by rwa [hon]⟩)
              have hiso := not_badFlip1_imp_isolated1 (by omega) (by omega) (by omega) v Y a ω _ hnb
              have hpos := pos_first l (by omega) (by omega) v I a hIv c hcC p (by
                have := fold_lt (show 1 ≤ lenA l I a by omega) q; omega)
              have hcp := (hiso.1 (sh a p c + ee a) ⟨Pi.single a 1, fun j => by by_cases hj : j = a <;> simp [hj], by
                funext j; by_cases hj : j = a <;> simp [ee, hj]⟩).1
              have hcm := (hiso.1 (sh a p c - ee a) ⟨Pi.single a (-1), fun j => by by_cases hj : j = a <;> simp [hj], by
                funext j; by_cases hj : j = a <;> simp [ee, hj, sub_eq_add_neg]⟩).1
              dsimp [u]; rw [hon]; unfold meanMSqAt
              rw [ite_eq_left ⟨hiso.2, by rw [hpos.1]; exact regCell_imp_quietArea hR, hcp, hcm⟩]
            refine (sum_le_sum hterm_q).trans ?_
            rw [sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (meanMSqAt_nonneg ..)
            have hcard := fold_fiber (show 1 ≤ lenA l I a by omega) p
              ((range (2 ^ K)).filter fun q => q ∉ N) fun q hq => by
                have := mem_range.mp (mem_filter.mp hq).1; omega
            exact_mod_cast hcard
          have hmul := mul_le_mul_of_nonneg_left hfold (show (0 : ℝ) ≤ 2 * (K : ℝ) by positivity)
          linarith
        have hcell_m : ∑ s ∈ fullCell l v I, meanMSqAt κ l v Y g a s ω =
            ∑ t ∈ transSet l v a k, ∑ p ∈ range (lenA l I a),
              meanMSqAt κ l v Y g a (sh a p (rowStart l v a k j t)) ω := by
          have hsf := sum_first l (by omega) (by omega) v I a hIv (fun s => meanMSqAt κ l v Y g a s ω)
          have hfc : ∑ s ∈ fullCell l v I, meanMSqAt κ l v Y g a s ω =
              ∑ s : T2 L, if cellIdx l v s = I then meanMSqAt κ l v Y g a s ω else 0 := by
            unfold fullCell; rw [sum_filter]
          rw [hfc, hsf, ← image_rowStart_eq_cross (l := l) (by omega) (by omega) v a k j,
            sum_image (fun t₁ _ t₂ _ h => rowStart_inj l v a k j h)]
        rw [hcell_m, mul_sum]
        refine (sum_le_sum hline).trans ?_
        exact sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ =>
          mul_nonneg (by positivity) (sum_nonneg fun _ _ => meanMSqAt_nonneg ..)
      have hnn_sq : 0 ≤ ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, ∑ i ∈ H_of t, ‖hRow b l K κ v Y g ω a k j i t‖ ^ 2 :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
      have hnum := hcs.trans (mul_le_mul hH_card hH_sq hnn_sq (by positivity))
      rw [div_le_iff₀ (by positivity)]
      have heq : 144 * (ϑ₀ + 72 / (l : ℝ)) * (K : ℝ) / (l : ℝ) ^ 2 *
          (∑ s ∈ fullCell l v I, meanMSqAt κ l v Y g a s ω) * (σRow l v a k * (l : ℝ) ^ 3) =
          4 * σRow l v a k * (ϑ₀ * (l : ℝ) + 72) * (36 * (K : ℝ) * ∑ s ∈ fullCell l v I, meanMSqAt κ l v Y g a s ω) := by
        field_simp; ring
      linarith
    -- Part B: regular (`hv = 0`) positions via `cell_mean_area`
    have hPartB : ‖∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, ∑ i ∈ G_of t, hRow b l K κ v Y g ω a k j i t‖ ^ 2 /
        (σRow l v a k * (l : ℝ) ^ 3) ≤
        64 / (l : ℝ) ^ 4 * (∑ s ∈ fullCell l v I, meanAtArea κ l v Y g a ω s) +
        64 / (l : ℝ) ^ 6 * (∑ s ∈ fullCell l v I, selfAt l v Y g a ω s) +
        64 * ε / (l : ℝ) ^ 4 * (∑ s ∈ fullCell l v I, weightAtArea κ l v Y g ω s) +
        2 / (l : ℝ) ^ 2 * (∑ s ∈ fullCell l v I, dipAt l v Y g a ω s) := by
      set T_good : Finset (T2 L) := ((SRow b l K ϑ₀ κ v Y ω a k j).sigma G_of).image
        (fun p => sh a (2 * b + 1 + p.2) (rowStart l v a k j p.1)) with hTg
      have hinj_Tg : Set.InjOn (fun p : Sigma (fun _ : ZMod L => ℕ) =>
          sh a (2 * b + 1 + p.2) (rowStart l v a k j p.1)) (((SRow b l K ϑ₀ κ v Y ω a k j).sigma G_of) : Set _) := by
        rintro ⟨t₁, i₁⟩ h1 ⟨t₂, i₂⟩ h2 heq
        obtain ⟨ht1, hi1⟩ := mem_sigma.mp (mem_coe.mp h1)
        obtain ⟨ht2, hi2⟩ := mem_sigma.mp (mem_coe.mp h2)
        have hi1' : i₁ < nRow b l a k j := mem_range.mp (mem_filter.mp hi1).1
        have hi2' : i₂ < nRow b l a k j := mem_range.mp (mem_filter.mp hi2).1
        have hc1 := rowStart_mem_cross (by omega) (by omega) v a k j (hSsub ht1)
        have hc2 := rowStart_mem_cross (by omega) (by omega) v a k j (hSsub ht2)
        have hp1 := pos_first l (by omega) (by omega) v I a hIv _ hc1 (2 * b + 1 + i₁) (by omega)
        have hp2 := pos_first l (by omega) (by omega) v I a hIv _ hc2 (2 * b + 1 + i₂) (by omega)
        have hi_eq : i₁ = i₂ := by
          have := congrArg (cellPos l v a) heq
          rw [hp1.2, hp2.2] at this; omega
        subst hi_eq
        have ht_eq : t₁ = t₂ := rowStart_inj l v a k j (add_right_cancel heq)
        subst ht_eq; rfl
      have hsum_Tg : ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, ∑ i ∈ G_of t, hRow b l K κ v Y g ω a k j i t =
          ∑ s ∈ T_good, meanM l v Y g ω a s := by
        rw [← sum_sigma (f := fun p : Sigma (fun _ : ZMod L => ℕ) =>
          hRow b l K κ v Y g ω a k j p.2 p.1), hTg, sum_image hinj_Tg]
        refine sum_congr rfl fun p hp => ?_
        rcases p with ⟨t, i⟩
        obtain ⟨ht, hi⟩ := mem_sigma.mp hp
        obtain ⟨hir, hhv0⟩ := mem_filter.mp hi
        have hi_lt : i < nRow b l a k j := mem_range.mp hir
        have hcC := rowStart_mem_cross (by omega) (by omega) v a k j (hSsub ht)
        have hfg : FluxGoodLine b l K ϑ₀ v ω a (rowStart l v a k j t) := by
          unfold SRow at ht; rw [ite_eq_left hR] at ht; exact (mem_filter.mp ht).2
        have h4 := (badFlip1_card_le (by omega) hl (by omega) hK1 hK2 hR hcC hfg).2.2
        have hlenS : lenS l v a (rowStart l v a k j t) = lenA l I a := by
          unfold lenS lenA; rw [(mem_filter.mp hcC).2.1]
        have hon : onLine l v a (rowStart l v a k j t) (2 * b + 1 + i) =
            sh a (2 * b + 1 + i) (rowStart l v a k j t) := by
          unfold onLine Ln.stp sh; rw [hlenS, fold_of_lt (by omega)]
        unfold hRow; rw [ite_eq_left hR, (Fill.fill_regular hKpos h4 _ hhv0).2, hon]
      have hTg_props : ∀ s ∈ T_good, cellIdx l v s = I ∧ ¬Flipped l v ω s ∧
          cellIdx l v (s + ee a) = I ∧ cellIdx l v (s - ee a) = I ∧
          ¬Flipped l v ω (s + ee a) ∧ ¬Flipped l v ω (s - ee a) := by
        intro s hs
        obtain ⟨⟨t, i⟩, hp, rfl⟩ := mem_image.mp hs
        obtain ⟨ht, hi⟩ := mem_sigma.mp hp
        obtain ⟨hir, hhv0⟩ := mem_filter.mp hi
        have hi_lt : i < nRow b l a k j := mem_range.mp hir
        have hcC := rowStart_mem_cross (by omega) (by omega) v a k j (hSsub ht)
        have hfg : FluxGoodLine b l K ϑ₀ v ω a (rowStart l v a k j t) := by
          unfold SRow at ht; rw [ite_eq_left hR] at ht; exact (mem_filter.mp ht).2
        have h4 := (badFlip1_card_le (by omega) hl (by omega) hK1 hK2 hR hcC hfg).2.2
        have hlenS : lenS l v a (rowStart l v a k j t) = lenA l I a := by
          unfold lenS lenA; rw [(mem_filter.mp hcC).2.1]
        have hon : onLine l v a (rowStart l v a k j t) (2 * b + 1 + i) =
            sh a (2 * b + 1 + i) (rowStart l v a k j t) := by
          unfold onLine Ln.stp sh; rw [hlenS, fold_of_lt (by omega)]
        have hnb : ¬badFlip1 b l v Y a ω (sh a (2 * b + 1 + i) (rowStart l v a k j t)) := by
          intro hb'
          exact (Fill.fill_regular hKpos h4 (fun _ => 0) hhv0).1
            (mem_filter.mpr ⟨mem_range.mpr (by change 2*b+1+i < 2^K; omega), by rwa [hon]⟩)
        have hiso := not_badFlip1_imp_isolated1 (by omega) (by omega) (by omega) v Y a ω _ hnb
        have hpos := pos_first l (by omega) (by omega) v I a hIv _ hcC (2 * b + 1 + i) (by omega)
        have hne_p : sh a (2 * b + 1 + i) (rowStart l v a k j t) + ee a ≠ sh a (2 * b + 1 + i) (rowStart l v a k j t) :=
          (hh_step_ne (by omega) _ a).symm
        have hne_m : sh a (2 * b + 1 + i) (rowStart l v a k j t) - ee a ≠ sh a (2 * b + 1 + i) (rowStart l v a k j t) :=
          fun he => hh_step_ne (by omega) _ a (sub_eq_iff_eq_add.mp he)
        let z := sh a (2*b+1+i) (rowStart l v a k j t)
        have hp_n := hiso.1 (z + ee a) (near2_add_ee a z)
        have hm_n := hiso.1 (z - ee a) (near2_sub_ee a z)
        exact ⟨hpos.1, hiso.2, hp_n.1.trans hpos.1, hm_n.1.trans hpos.1, hp_n.2.2 hne_p, hm_n.2.2 hne_m⟩
      have hTg_card : (1 - ε) * ((fullCell l v I).card : ℝ) ≤ (T_good.card : ℝ) := by
        have hfc_eq : (fullCell l v I).card = lenA l I a * (transSet l v a k).card := by
          rw [(card_cross l (by omega) (by omega) v I a hIv).2.2.1, hcc.1]
        have hTg_eq : T_good.card = ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, (G_of t).card := by
          rw [hTg, card_image_of_injOn hinj_Tg, card_sigma]
        have hG_ge : ∀ t ∈ SRow b l K ϑ₀ κ v Y ω a k j,
            (1 - (4 * min ϑ₀ (1 / 32) + (4 * (b : ℝ) + 290) / (l : ℝ))) * (lenA l I a : ℝ) ≤
            ((G_of t).card : ℝ) := by
          intro t ht
          set c := rowStart l v a k j t
          have hcC := rowStart_mem_cross (by omega) (by omega) v a k j (hSsub ht)
          have hfg : FluxGoodLine b l K ϑ₀ v ω a c := by
            unfold SRow at ht; rw [ite_eq_left hR] at ht; exact (mem_filter.mp ht).2
          obtain ⟨-, hB1, -⟩ := badFlip1_card_le (by omega) hl (by omega) hK1 hK2 hR hcC hfg
          have hpart : (G_of t).card + (H_of t).card = nRow b l a k j := by
            have h1 := card_filter_add_card_filter_not (s := range (nRow b l a k j)) (fun i =>
              1 ≤ Fill.hv (lineBad l v a K (badFlip1 b l v Y a ω) c) K (2 * b + 1 + i))
            have h2 : ((range (nRow b l a k j)).filter fun i =>
                ¬1 ≤ Fill.hv (lineBad l v a K (badFlip1 b l v Y a ω) c) K (2 * b + 1 + i)) = G_of t := by
              unfold c; ext i; simp only [G_of, mem_filter]; constructor <;> rintro ⟨a1, a2⟩ <;> exact ⟨a1, by omega⟩
            rw [h2, card_range] at h1
            rw [add_comm]; exact h1
          have hHc : (H_of t).card ≤ 4 * (lineBad l v a K (badFlip1 b l v Y a ω) c).card := by
            refine le_trans (card_le_card_of_injOn (fun i => 2 * b + 1 + i) ?_ (fun _ _ _ _ h => Nat.add_left_cancel h))
              (heavy_count_le _ K)
            intro i hi; obtain ⟨hir, hhv⟩ := mem_filter.mp (mem_coe.mp hi)
            have := mem_range.mp hir
            exact mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (by change 2*b+1+i < 2^K; omega), hhv⟩)
          have hHr : ((H_of t).card : ℝ) ≤ 4 * (min ϑ₀ (1 / 32) * (l : ℝ) + 72) := by
            have : ((H_of t).card : ℝ) ≤ 4 * ((lineBad l v a K (badFlip1 b l v Y a ω) c).card : ℝ) := by
              exact_mod_cast hHc
            linarith
          have hnr : ((nRow b l a k j : ℕ) : ℝ) = (lenA l I a : ℝ) - 4 * (b : ℝ) - 2 := by
            rw [hnlen]
            have : 4 * b + 2 ≤ lenA l I a := by omega
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          have hpr : ((G_of t).card : ℝ) + ((H_of t).card : ℝ) = (lenA l I a : ℝ) - 4 * (b : ℝ) - 2 := by
            have : ((G_of t).card : ℝ) + ((H_of t).card : ℝ) = ((nRow b l a k j : ℕ) : ℝ) := by exact_mod_cast hpart
            linarith
          have hlenA_ge : (l : ℝ) ≤ (lenA l I a : ℝ) := by exact_mod_cast hlen.1
          have hmin0 : 0 ≤ min ϑ₀ (1 / 32) := le_min hϑ.le (by norm_num)
          have hmul1 : 4 * min ϑ₀ (1 / 32) * (l : ℝ) ≤ 4 * min ϑ₀ (1 / 32) * (lenA l I a : ℝ) :=
            mul_le_mul_of_nonneg_left hlenA_ge (by positivity)
          have hmul2 : (4 * (b : ℝ) + 290) ≤ (4 * (b : ℝ) + 290) / (l : ℝ) * (lenA l I a : ℝ) := by
            have : (4 * (b : ℝ) + 290) / (l : ℝ) * (l : ℝ) = 4 * (b : ℝ) + 290 := by field_simp
            have := mul_le_mul_of_nonneg_left hlenA_ge (show 0 ≤ (4 * (b : ℝ) + 290) / (l : ℝ) by positivity)
            linarith
          linarith
        have hS_ge : (1 - θ) * σRow l v a k ≤ ((SRow b l K ϑ₀ κ v Y ω a k j).card : ℝ) := by
          have h1 : (transSet l v a k).card ≤ (SRow b l K ϑ₀ κ v Y ω a k j).card +
              (transSet l v a k \ SRow b l K ϑ₀ κ v Y ω a k j).card :=
            (card_le_card (fun t ht => by
              by_cases h : t ∈ SRow b l K ϑ₀ κ v Y ω a k j
              · exact mem_union_left _ h
              · exact mem_union_right _ (mem_sdiff.mpr ⟨ht, h⟩))).trans (card_union_le _ _)
          have h2 : σRow l v a k ≤ ((SRow b l K ϑ₀ κ v Y ω a k j).card : ℝ) +
              ((transSet l v a k \ SRow b l K ϑ₀ κ v Y ω a k j).card : ℝ) := by
            unfold σRow; exact_mod_cast h1
          have h3 : ((transSet l v a k \ SRow b l K ϑ₀ κ v Y ω a k j).card : ℝ) ≤ θ * σRow l v a k := by
            unfold SRow σRow; rw [ite_eq_left hR]
            have himg : (transSet l v a k \ (transSet l v a k).filter fun t =>
                FluxGoodLine b l K ϑ₀ v ω a (rowStart l v a k j t)).image (rowStart l v a k j) =
                cross l v I a \ fluxLines b l K ϑ₀ v ω a I := by
              ext c; rw [mem_image, mem_sdiff, ← image_rowStart_eq_cross (l := l) (by omega) (by omega) v a k j]
              constructor
              · rintro ⟨t, ht, rfl⟩; obtain ⟨htT, htS⟩ := mem_sdiff.mp ht
                exact ⟨mem_image_of_mem _ htT, fun hf => htS (mem_filter.mpr ⟨htT, (mem_filter.mp hf).2⟩)⟩
              · rintro ⟨hc, hnf⟩; obtain ⟨t, htT, rfl⟩ := mem_image.mp hc
                exact ⟨t, mem_sdiff.mpr ⟨htT, fun h => hnf (mem_filter.mpr ⟨rowStart_mem_cross (by omega) (by omega) v a k j htT, (mem_filter.mp h).2⟩)⟩, rfl⟩
            rw [← card_image_of_injective _ (rowStart_inj l v a k j), himg, hcc.1]
            exact hcov I hIv hR
          linarith
        rw [hTg_eq, hfc_eq, Nat.cast_sum, Nat.cast_mul]
        have hsum_G := (sum_le_sum hG_ge).trans (le_of_eq rfl)
        rw [sum_const, nsmul_eq_mul] at hsum_G
        have hfac_nn : 0 ≤ 1 - (4 * min ϑ₀ (1 / 32) + (4 * (b : ℝ) + 290) / (l : ℝ)) := by
          have : 4 * min ϑ₀ (1 / 32) + (4 * (b : ℝ) + 290) / (l : ℝ) ≤ ε := by dsimp [ε]; linarith
          linarith
        have hprod := mul_le_mul_of_nonneg_right hS_ge (mul_nonneg hfac_nn (Nat.cast_nonneg (lenA l I a)))
        have h1e : 1 - ε ≤ (1 - θ) * (1 - (4 * min ϑ₀ (1 / 32) + (4 * (b : ℝ) + 290) / (l : ℝ))) := by
          dsimp [ε]
          have : 0 ≤ θ * (4 * min ϑ₀ (1 / 32) + (4 * (b : ℝ) + 290) / (l : ℝ)) := by
            have : 0 ≤ min ϑ₀ (1 / 32) := le_min hϑ.le (by norm_num)
            positivity
          nlinarith
        have hmul := mul_le_mul_of_nonneg_right h1e (show 0 ≤ (lenA l I a : ℝ) * σRow l v a k by unfold σRow; positivity)
        unfold σRow at hmul hprod
        linarith
      obtain ⟨x₀, hx₀⟩ := exists_site l (by omega) v I hIv
      have hcm := cell_mean_area κ l (by omega) (by omega) hκ (by linarith) v Y g a ω I x₀ hx₀
        (regCell_imp_quietArea hR) T_good hTg_props ε hε_le hTg_card
      have hD_ge : (l : ℝ) ^ 2 ≤ ((fullCell l v I).card : ℝ) := by
        rw [← hx₀]; exact_mod_cast (card_fullCell l (by omega) (by omega) v x₀).1
      have hD_eq : ((fullCell l v I).card : ℝ) = (lenA l I a : ℝ) * σRow l v a k := by
        unfold σRow; rw [(card_cross l (by omega) (by omega) v I a hIv).2.2.1, hcc.1, Nat.cast_mul]
      have hD_le : ((fullCell l v I).card : ℝ) ≤ 2 * (l : ℝ) * σRow l v a k := by
        rw [hD_eq]; have : (lenA l I a : ℝ) ≤ 2 * (l : ℝ) := by exact_mod_cast hlen.2.1
        nlinarith
      have hTg_le : (T_good.card : ℝ) ≤ ((fullCell l v I).card : ℝ) := by
        exact_mod_cast card_le_card fun s hs => mem_filter.mpr ⟨mem_univ _, (hTg_props s hs).1⟩
      have hTg_pos : (0 : ℝ) < T_good.card := by nlinarith
      have hsum_norm : ‖∑ s ∈ T_good, meanM l v Y g ω a s‖ ^ 2 =
          (T_good.card : ℝ) ^ 2 * ‖(∑ s ∈ T_good, meanM l v Y g ω a s) / (T_good.card : ℂ)‖ ^ 2 := by
        rw [norm_div, Complex.norm_natCast, div_pow]; field_simp
      rw [hsum_Tg, hsum_norm]
      have hmul_cm := mul_le_mul_of_nonneg_left hcm (show 0 ≤ (T_good.card : ℝ) ^ 2 / (σRow l v a k * (l : ℝ) ^ 3) by positivity)
      have hrew_l : (T_good.card : ℝ) ^ 2 * ‖(∑ s ∈ T_good, meanM l v Y g ω a s) / (T_good.card : ℂ)‖ ^ 2 /
          (σRow l v a k * (l : ℝ) ^ 3) =
          (T_good.card : ℝ) ^ 2 / (σRow l v a k * (l : ℝ) ^ 3) *
            ‖(∑ s ∈ T_good, meanM l v Y g ω a s) / (T_good.card : ℂ)‖ ^ 2 := by ring
      rw [hrew_l]
      refine hmul_cm.trans ?_
      have hD_pos : (0 : ℝ) < (fullCell l v I).card := by nlinarith
      have hfac1 : (T_good.card : ℝ) ^ 2 / (σRow l v a k * (l : ℝ) ^ 3) * (64 / ((fullCell l v I).card : ℝ) ^ 2) ≤
          64 / (l : ℝ) ^ 4 := by
        have h1 : (T_good.card : ℝ) ^ 2 / ((fullCell l v I).card : ℝ) ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos hD_pos)]; gcongr
        calc _ = (T_good.card : ℝ) ^ 2 / ((fullCell l v I).card : ℝ) ^ 2 * (64 / (σRow l v a k * (l : ℝ) ^ 3)) := by ring
          _ ≤ 1 * (64 / (σRow l v a k * (l : ℝ) ^ 3)) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ 64 / ((l : ℝ) * (l : ℝ) ^ 3) := by rw [one_mul]; gcongr
          _ = 64 / (l : ℝ) ^ 4 := by ring
      have hfac2 : (T_good.card : ℝ) ^ 2 / (σRow l v a k * (l : ℝ) ^ 3) * (64 / ((fullCell l v I).card : ℝ) ^ 3) ≤
          64 / (l : ℝ) ^ 6 := by
        calc _ = ((T_good.card : ℝ) ^ 2 / (σRow l v a k * (l : ℝ) ^ 3) * (64 / ((fullCell l v I).card : ℝ) ^ 2)) /
              ((fullCell l v I).card : ℝ) := by ring
          _ ≤ (64 / (l : ℝ) ^ 4) / (l : ℝ) ^ 2 := by gcongr
          _ = 64 / (l : ℝ) ^ 6 := by field_simp
      have hfac3 : (T_good.card : ℝ) ^ 2 / (σRow l v a k * (l : ℝ) ^ 3) * (64 * ε / ((fullCell l v I).card : ℝ) ^ 2) ≤
          64 * ε / (l : ℝ) ^ 4 := by
        calc _ = ε * ((T_good.card : ℝ) ^ 2 / (σRow l v a k * (l : ℝ) ^ 3) * (64 / ((fullCell l v I).card : ℝ) ^ 2)) := by ring
          _ ≤ ε * (64 / (l : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hfac1 hε0
          _ = _ := by ring
      have hfac4 : (T_good.card : ℝ) ^ 2 / (σRow l v a k * (l : ℝ) ^ 3) * (1 / (T_good.card : ℝ)) ≤
          2 / (l : ℝ) ^ 2 := by
        have he : (T_good.card : ℝ) ^ 2 / (σRow l v a k * (l : ℝ) ^ 3) * (1 / (T_good.card : ℝ)) =
            (T_good.card : ℝ) / (σRow l v a k * (l : ℝ) ^ 3) := by field_simp
        rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (T_good.card : ℝ) ≤ 2 * (l : ℝ) * σRow l v a k := hTg_le.trans hD_le
        nlinarith [sq_nonneg (l : ℝ)]
      have hnn1 : 0 ≤ ∑ s ∈ fullCell l v I, meanAtArea κ l v Y g a ω s := sum_nonneg fun _ _ => meanAtArea_nonneg ..
      have hnn2 : 0 ≤ ∑ s ∈ fullCell l v I, selfAt l v Y g a ω s := sum_nonneg fun _ _ => selfAt_nonneg _
      have hnn3 : 0 ≤ ∑ s ∈ fullCell l v I, weightAtArea κ l v Y g ω s := sum_nonneg fun _ _ => weightAtArea_nonneg ..
      have hnn4 : 0 ≤ ∑ s ∈ fullCell l v I, dipAt l v Y g a ω s := sum_nonneg fun _ _ => dipAt_nonneg _
      simp only [mul_add, ← mul_assoc]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right hfac1 hnn1)
        (mul_le_mul_of_nonneg_right hfac2 hnn2))
        (mul_le_mul_of_nonneg_right hfac3 hnn3))
        (mul_le_mul_of_nonneg_right hfac4 hnn4)
    linarith
  have hsum_cells := sum_le_sum fun k (_ : k ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => hper_cell k j
  simp only [← mul_sum, sum_add_distrib] at hsum_cells
  rw [← sum_cellIdx_eq_rowCell (l := l) (by omega) (by omega) v a,
    ← sum_cellIdx_eq_rowCell (l := l) (by omega) (by omega) v a,
    ← sum_cellIdx_eq_rowCell (l := l) (by omega) (by omega) v a,
    ← sum_cellIdx_eq_rowCell (l := l) (by omega) (by omega) v a,
    ← sum_cellIdx_eq_rowCell (l := l) (by omega) (by omega) v a] at hsum_cells
  have hmul := mul_le_mul_of_nonneg_left hsum_cells (show (0 : ℝ) ≤ 8 / η by positivity)
  refine hmul.trans (le_of_eq ?_)
  unfold errMeanArea errSelf errWeightArea errDip selfAt dipAt
  ring


omit [Mesh] in
theorem row_zero_verified : RowZeroEstimate := by
  intro _ L _ b l K κ t δ v Y F ω a hb hd hd1 hl hbl hL hK hK' hk hk1 ht hm hs
  let θ := cLine b * (κ^2/t + κ + 1/(l:ℝ))
  have hp : 0 < θ := by have := cLine_pos b; unfold θ; positivity
  have ht' : θ ≤ 1/64 := hs.trans (by linarith)
  exact flux_T3_bound (η := δ/32) v Y (F Y) ω a hb hl hbl (by omega)
    hK hK' hk hk1 ht (by positivity) hp ht'
    (fun I hI hr => fluxLines_card_bound (by omega) hl (by omega) (by omega)
      hK hK' hk (by linarith) ht hI hr)

end SquareTJ.Large31
