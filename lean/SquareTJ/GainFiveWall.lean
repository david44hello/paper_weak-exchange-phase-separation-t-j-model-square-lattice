-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FluxRow
public import SquareTJ.GainFiveSite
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

set_option maxHeartbeats 750000

/-- Per-wall sum of `‖ρRow ... k j t‖²` over `t ∈ SRow k j ∩ SRow k (s j)`. -/
lemma flux_T5_per_wall {b l K : ℕ} {κ ϑ₀ θ : ℝ} (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (a : Fin 2)
    (hb : 2 ≤ b) (hl : 576 ≤ l) (hbl : 64 * (4 * b + 290) ≤ l) (hL : 17 * l ≤ L)
    (hK1 : 4 * l ≤ 2 ^ K) (hK2 : 2 ^ K ≤ 16 * l)
    (hκ : 0 < κ) (hκ8 : κ ≤ 1 / 8) (hθ : θ ≤ 1 / 4) (hN : 0 < num l L)
    (hcov : ∀ I, ValidCell l I → RegCell (8 * b + 4) l v Y ω κ I →
      ((cross l v I a \ fluxLines b l K ϑ₀ v ω a I).card : ℝ) ≤ θ * ((cross l v I a).card : ℝ))
    (k j : Fin (num l L)) :
    let s := rowNext (L := L) (l := l) hN
    ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j ∩ SRow b l K ϑ₀ κ v Y ω a k (s j),
      ‖ρRow b l K ϑ₀ κ v Y g ω a hN k j t‖ ^ 2 ≤
    4 * ((∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, if RegCell (8 * b + 4) l v Y ω κ (rowCell (L := L) l a k j) then
        ‖Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K
            (fun p => meanM l v Y g ω a (onLine l v a (rowStart l v a k j t) p))
            (posInR (L := L) b l a (rowCell (L := L) l a k j a).val) -
          meanM l v Y g ω a (sh a (posInR (L := L) b l a (rowCell (L := L) l a k j a).val) (rowStart l v a k j t))‖ ^ 2 else 0) +
      (∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k (s j), if RegCell (8 * b + 4) l v Y ω κ (rowCell (L := L) l a k (s j)) then
        ‖Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k (s j) t)) K
            (fun p => meanM l v Y g ω a (onLine l v a (rowStart l v a k (s j) t) p))
            (posInL b (rowCell (L := L) l a k (s j) a).val) -
          meanM l v Y g ω a (sh a (posInL b (rowCell (L := L) l a k (s j) a).val) (rowStart l v a k (s j) t))‖ ^ 2 else 0)) +
    20 * ((∑ x ∈ fullCell l v (rowCell (L := L) l a k j), singWallAt b κ l v Y g a x ω) +
      ((∑ x ∈ fullCell l v (rowCell (L := L) l a k j), dipAt l v Y g a ω x) +
       (∑ x ∈ fullCell l v (rowCell (L := L) l a k (s j)), dipAt l v Y g a ω x)) +
      2 * (∑ x ∈ fullCell l v (rowCell (L := L) l a k j),
        if ¬Flipped l v ω (sh a (2 * b + 2) x) then
          broadE κ l v Y g (addFlip l v ω (sh a (2 * b + 2) x)) a x else 0) +
      2 * (4 * (b : ℝ) + 3) * ∑ i ∈ range (4 * b + 3),
        if i = 2 * b + 2 then 0 else
          ∑ x ∈ fullCell l v (if i < 2 * b + 2 then rowCell (L := L) l a k j else rowCell (L := L) l a k (s j)),
            if cellPos l v a x = crossFreePos (L := L) b l a i (cellIdx l v x a).val ∧
                ¬Flipped l v ω (sh a (4 * b + 4 - i) x) ∧
                freeBond l v (addFlip l v ω (sh a (4 * b + 4 - i) x)) a x then
              ‖amplAt l v Y g (addFlip l v ω (sh a (4 * b + 4 - i) x)) (x + ee a) -
                amplAt l v Y g (addFlip l v ω (sh a (4 * b + 4 - i) x)) x‖ ^ 2 else 0) +
    24 * κ ^ 2 * (8 * endAmplCell l K v Y g a (ϑ₀ * (l : ℝ)) (posR (L := L) l a) (rowCell (L := L) l a k j) ω +
      16 / (l : ℝ) ^ 2 * (∑ x ∈ fullCell l v (rowCell (L := L) l a k j),
        if cellPos l v a x = posR (L := L) l a (cellIdx l v x a).val then pairAt l v Y g ω x else 0) +
      2 / (l : ℝ) ^ 2 * (∑ x ∈ fullCell l v (rowCell (L := L) l a k j),
        if cellPos l v a x = posPreR (L := L) b l a (cellIdx l v x a).val then pairAt l v Y g ω x else 0)) +
    24 / (l : ℝ) ^ 2 * (∑ x ∈ fullCell l v (rowCell (L := L) l a k j),
      if cellPos l v a x = posPreR (L := L) b l a (cellIdx l v x a).val then noiseAt l v Y g a ω x else 0) +
    36 * (2 / (l : ℝ) ^ 2 * (∑ x ∈ fullCell l v (rowCell (L := L) l a k (s j)),
        if cellPos l v a x = posL (cellIdx l v x a).val then noiseAt l v Y g a ω x else 0) +
      (∑ x ∈ fullCell l v (rowCell (L := L) l a k j), if CalmBond l v Y ω a x then
        ‖nAmp l v Y g ω (cellIdx l v (x + ee a)) (x + ee a) -
          bondPhase l v ω a x * nAmp l v Y g ω (cellIdx l v (x + ee a)) x‖ ^ 2 else 0) +
      (∑ z ∈ fullCell l v (rowCell (L := L) l a k j), noiseStepAt b l v Y g a ω z)) := by
  dsimp only
  set s := rowNext (L := L) (l := l) hN
  set I := rowCell (L := L) l a k j
  set I' := rowCell (L := L) l a k (s j)
  have hIv : ValidCell l I := valid_rowCell (by omega) a k j
  have hI'v : ValidCell l I' := valid_rowCell (by omega) a k (s j)
  have hlr : (576 : ℝ) ≤ l := by exact_mod_cast hl
  by_cases hw : WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω) I I'
  swap
  · have h0 : ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j ∩ SRow b l K ϑ₀ κ v Y ω a k (s j),
        ‖ρRow b l K ϑ₀ κ v Y g ω a hN k j t‖ ^ 2 = 0 :=
      sum_eq_zero fun t _ => by unfold ρRow; dsimp only; rw [ite_eq_right hw]; simp
    rw [h0]
    have h1 : 0 ≤ ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, if RegCell (8 * b + 4) l v Y ω κ I then
        ‖Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K
            (fun p => meanM l v Y g ω a (onLine l v a (rowStart l v a k j t) p)) (posInR (L := L) b l a (I a).val) -
          meanM l v Y g ω a (sh a (posInR (L := L) b l a (I a).val) (rowStart l v a k j t))‖ ^ 2 else 0 :=
      sum_nonneg fun _ _ => by split_ifs <;> positivity
    have h2 : 0 ≤ ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k (s j), if RegCell (8 * b + 4) l v Y ω κ I' then
        ‖Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k (s j) t)) K
            (fun p => meanM l v Y g ω a (onLine l v a (rowStart l v a k (s j) t) p)) (posInL b (I' a).val) -
          meanM l v Y g ω a (sh a (posInL b (I' a).val) (rowStart l v a k (s j) t))‖ ^ 2 else 0 :=
      sum_nonneg fun _ _ => by split_ifs <;> positivity
    have h3 : 0 ≤ ∑ x ∈ fullCell l v I, singWallAt b κ l v Y g a x ω :=
      sum_nonneg fun _ _ => by unfold singWallAt; split_ifs <;> positivity
    have h4 : 0 ≤ ∑ x ∈ fullCell l v I, dipAt l v Y g a ω x := sum_nonneg fun _ _ => dipAt_nonneg _
    have h5 : 0 ≤ ∑ x ∈ fullCell l v I', dipAt l v Y g a ω x := sum_nonneg fun _ _ => dipAt_nonneg _
    have h6 : 0 ≤ ∑ x ∈ fullCell l v I, if ¬Flipped l v ω (sh a (2 * b + 2) x) then
        broadE κ l v Y g (addFlip l v ω (sh a (2 * b + 2) x)) a x else 0 :=
      sum_nonneg fun _ _ => ite_nonneg' (by unfold broadE; split_ifs <;> positivity)
    have h7 : 0 ≤ ∑ i ∈ range (4 * b + 3), if i = 2 * b + 2 then 0 else
        ∑ x ∈ fullCell l v (if i < 2 * b + 2 then I else I'),
          if cellPos l v a x = crossFreePos (L := L) b l a i (cellIdx l v x a).val ∧
              ¬Flipped l v ω (sh a (4 * b + 4 - i) x) ∧
              freeBond l v (addFlip l v ω (sh a (4 * b + 4 - i) x)) a x then
            ‖amplAt l v Y g (addFlip l v ω (sh a (4 * b + 4 - i) x)) (x + ee a) -
              amplAt l v Y g (addFlip l v ω (sh a (4 * b + 4 - i) x)) x‖ ^ 2 else 0 :=
      sum_nonneg fun _ _ => by split <;> [exact le_rfl; exact sum_nonneg fun _ _ => ite_nonneg' (sq_nonneg _)]
    have h8 : 0 ≤ endAmplCell l K v Y g a (ϑ₀ * (l : ℝ)) (posR (L := L) l a) I ω := by
      unfold endAmplCell
      exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => mul_nonneg (by positivity)
        (sum_nonneg fun _ _ => by split_ifs; exact sum_nonneg fun _ _ => (by unfold lineT; split_ifs <;> positivity); exact le_rfl))
    have h9 : 0 ≤ ∑ x ∈ fullCell l v I, if cellPos l v a x = posR (L := L) l a (cellIdx l v x a).val then pairAt l v Y g ω x else 0 :=
      sum_nonneg fun _ _ => by split_ifs; exact pairAt_nonneg _; exact le_rfl
    have h10 : 0 ≤ ∑ x ∈ fullCell l v I, if cellPos l v a x = posPreR (L := L) b l a (cellIdx l v x a).val then pairAt l v Y g ω x else 0 :=
      sum_nonneg fun _ _ => by split_ifs; exact pairAt_nonneg _; exact le_rfl
    have h11 : 0 ≤ ∑ x ∈ fullCell l v I, if cellPos l v a x = posPreR (L := L) b l a (cellIdx l v x a).val then noiseAt l v Y g a ω x else 0 :=
      sum_nonneg fun _ _ => by split_ifs; exact noiseAt_nonneg _; exact le_rfl
    have h12 : 0 ≤ ∑ x ∈ fullCell l v I', if cellPos l v a x = posL (cellIdx l v x a).val then noiseAt l v Y g a ω x else 0 :=
      sum_nonneg fun _ _ => by split_ifs; exact noiseAt_nonneg _; exact le_rfl
    have h13 : 0 ≤ ∑ x ∈ fullCell l v I, if CalmBond l v Y ω a x then
        ‖nAmp l v Y g ω (cellIdx l v (x + ee a)) (x + ee a) -
          bondPhase l v ω a x * nAmp l v Y g ω (cellIdx l v (x + ee a)) x‖ ^ 2 else 0 :=
      sum_nonneg fun _ _ => by split_ifs <;> positivity
    have h14 : 0 ≤ ∑ z ∈ fullCell l v I, noiseStepAt b l v Y g a ω z :=
      sum_nonneg fun _ _ => by unfold noiseStepAt; split_ifs <;> positivity
    positivity
  obtain ⟨hReg1, hReg2, -⟩ := regCell_of_weakWall_wildWall (by omega) (by omega) hIv hI'v hw
  have hlen := len_bounds l (by omega) (by omega) I a hIv
  have hlen' := len_bounds l (by omega) (by omega) I' a hI'v
  have hcc := card_transSet (l := l) (by omega) (by omega) v a k j
  have hS1sub : SRow b l K ϑ₀ κ v Y ω a k j ⊆ transSet l v a k := by
    unfold SRow; rw [ite_eq_left hReg1]; exact filter_subset _ _
  obtain ⟨hne_g1, hgr_avg⟩ := endAvg_sub_cellAvg31_sq (g := g) (by omega) hl (by omega) (by omega) hK1 hK2 hκ hκ8
    hθ hIv hReg1 (hcov I hIv hReg1) (posR (L := L) l a) (Or.inr rfl)
  have hgr_eq : gr31 b l K ϑ₀ κ v Y g ω a I =
      (∑ c ∈ goodLines b l K ϑ₀ v ω a I, uFill31 b l K v Y g ω a c (posR (L := L) l a (I a).val)) /
        ((goodLines b l K ϑ₀ v ω a I).card : ℂ) := by
    unfold gr31; rw [ite_eq_left ⟨hReg1, hne_g1⟩]
    congr 1; refine sum_congr rfl fun c hc => ?_
    unfold lenS posR; rw [(mem_filter.mp (mem_filter.mp hc).1).2.1]
  rw [← hgr_eq] at hgr_avg
  have hsum_t := sum_le_sum fun t ht => flux_T5_per_t (K := K) (ϑ₀ := ϑ₀) v Y g ω a hb hl hbl hL hκ hκ8 hN k j hw ht
  simp only [sum_add_distrib, ← mul_sum] at hsum_t
  have hsub1 : SRow b l K ϑ₀ κ v Y ω a k j ∩ SRow b l K ϑ₀ κ v Y ω a k (s j) ⊆
      SRow b l K ϑ₀ κ v Y ω a k j := inter_subset_left
  have hsub2 : SRow b l K ϑ₀ κ v Y ω a k j ∩ SRow b l K ϑ₀ κ v Y ω a k (s j) ⊆
      SRow b l K ϑ₀ κ v Y ω a k (s j) := inter_subset_right
  have hsubT : SRow b l K ϑ₀ κ v Y ω a k j ∩ SRow b l K ϑ₀ κ v Y ω a k (s j) ⊆
      transSet l v a k := hsub1.trans hS1sub
  have hpush_I : ∀ (q : ℕ), q < lenA l I a → ∀ (F : T2 L → ℝ), (∀ x, 0 ≤ F x) →
      ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j ∩ SRow b l K ϑ₀ κ v Y ω a k (s j),
        F (sh a q (rowStart l v a k j t)) ≤ ∑ x ∈ fullCell l v I, F x := by
    intro q hq F hF
    have hinj : Set.InjOn (fun t => sh a q (rowStart l v a k j t))
        ↑(SRow b l K ϑ₀ κ v Y ω a k j ∩ SRow b l K ϑ₀ κ v Y ω a k (s j) : Finset (ZMod L)) :=
      fun t₁ _ t₂ _ h => rowStart_inj l v a k j (add_right_cancel h)
    rw [← sum_image hinj]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => hF _
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _, (pos_first l (by omega) (by omega) v I a hIv _
      (rowStart_mem_cross (by omega) (by omega) v a k j (hsubT ht)) q hq).1⟩
  have hpush_I_pos : ∀ (q : ℕ), q < lenA l I a → ∀ (T : ℕ → ℕ), T (I a).val = q →
      ∀ (F : T2 L → ℝ), (∀ x, 0 ≤ F x) →
      ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j ∩ SRow b l K ϑ₀ κ v Y ω a k (s j),
        F (sh a q (rowStart l v a k j t)) ≤
        ∑ x ∈ fullCell l v I, if cellPos l v a x = T (cellIdx l v x a).val then F x else 0 := by
    intro q hq T hTq F hF
    have hinj : Set.InjOn (fun t => sh a q (rowStart l v a k j t))
        ↑(SRow b l K ϑ₀ κ v Y ω a k j ∩ SRow b l K ϑ₀ κ v Y ω a k (s j) : Finset (ZMod L)) :=
      fun t₁ _ t₂ _ h => rowStart_inj l v a k j (add_right_cancel h)
    rw [← sum_image hinj, ← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => hF _
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    have hp := pos_first l (by omega) (by omega) v I a hIv _
      (rowStart_mem_cross (by omega) (by omega) v a k j (hsubT ht)) q hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp.1⟩, by rw [hp.2, hp.1, hTq]⟩
  have hpush_I' : ∀ (q : ℕ), q < lenA l I' a → ∀ (F : T2 L → ℝ), (∀ x, 0 ≤ F x) →
      ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j ∩ SRow b l K ϑ₀ κ v Y ω a k (s j),
        F (sh a q (rowStart l v a k (s j) t)) ≤ ∑ x ∈ fullCell l v I', F x := by
    intro q hq F hF
    have hinj : Set.InjOn (fun t => sh a q (rowStart l v a k (s j) t))
        ↑(SRow b l K ϑ₀ κ v Y ω a k j ∩ SRow b l K ϑ₀ κ v Y ω a k (s j) : Finset (ZMod L)) :=
      fun t₁ _ t₂ _ h => rowStart_inj l v a k (s j) (add_right_cancel h)
    rw [← sum_image hinj]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => hF _
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _, (pos_first l (by omega) (by omega) v I' a hI'v _
      (rowStart_mem_cross (by omega) (by omega) v a k (s j) (hsubT ht)) q hq).1⟩
  have hpush_I'_pos : ∀ (q : ℕ), q < lenA l I' a → ∀ (T : ℕ → ℕ), T (I' a).val = q →
      ∀ (F : T2 L → ℝ), (∀ x, 0 ≤ F x) →
      ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j ∩ SRow b l K ϑ₀ κ v Y ω a k (s j),
        F (sh a q (rowStart l v a k (s j) t)) ≤
        ∑ x ∈ fullCell l v I', if cellPos l v a x = T (cellIdx l v x a).val then F x else 0 := by
    intro q hq T hTq F hF
    have hinj : Set.InjOn (fun t => sh a q (rowStart l v a k (s j) t))
        ↑(SRow b l K ϑ₀ κ v Y ω a k j ∩ SRow b l K ϑ₀ κ v Y ω a k (s j) : Finset (ZMod L)) :=
      fun t₁ _ t₂ _ h => rowStart_inj l v a k (s j) (add_right_cancel h)
    rw [← sum_image hinj, ← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => hF _
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    have hp := pos_first l (by omega) (by omega) v I' a hI'v _
      (rowStart_mem_cross (by omega) (by omega) v a k (s j) (hsubT ht)) q hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp.1⟩, by rw [hp.2, hp.1, hTq]⟩
  have p_ef1 : ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j ∩ SRow b l K ϑ₀ κ v Y ω a k (s j),
      ‖Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K
          (fun q => meanM l v Y g ω a (onLine l v a (rowStart l v a k j t) q)) (posInR (L := L) b l a (I a).val) -
        meanM l v Y g ω a (sh a (lenA l I a - 2 * b - 2) (rowStart l v a k j t))‖ ^ 2 ≤
      ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j, if RegCell (8 * b + 4) l v Y ω κ I then
        ‖Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K
            (fun q => meanM l v Y g ω a (onLine l v a (rowStart l v a k j t) q)) (posInR (L := L) b l a (I a).val) -
          meanM l v Y g ω a (sh a (posInR (L := L) b l a (I a).val) (rowStart l v a k j t))‖ ^ 2 else 0 := by
    simp only [ite_eq_left hReg1]
    exact sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => sq_nonneg _
  have p_ef2 : ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j ∩ SRow b l K ϑ₀ κ v Y ω a k (s j),
      ‖Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k (s j) t)) K
          (fun q => meanM l v Y g ω a (onLine l v a (rowStart l v a k (s j) t) q)) (posInL b (I' a).val) -
        meanM l v Y g ω a (sh a (2 * b + 1) (rowStart l v a k (s j) t))‖ ^ 2 ≤
      ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k (s j), if RegCell (8 * b + 4) l v Y ω κ I' then
        ‖Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k (s j) t)) K
            (fun q => meanM l v Y g ω a (onLine l v a (rowStart l v a k (s j) t) q)) (posInL b (I' a).val) -
          meanM l v Y g ω a (sh a (posInL b (I' a).val) (rowStart l v a k (s j) t))‖ ^ 2 else 0 := by
    simp only [ite_eq_left hReg2]
    exact sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => sq_nonneg _
  have p_sing := hpush_I (lenA l I a - 2 * b - 2) (by omega) (fun x => singWallAt b κ l v Y g a x ω)
    (fun _ => by unfold singWallAt; split_ifs <;> positivity)
  have p_dip1 := hpush_I (lenA l I a - 2 * b - 2) (by omega) (fun x => dipAt l v Y g a ω x) (fun _ => dipAt_nonneg _)
  have p_dip2 := hpush_I' (2 * b + 1) (by omega) (fun x => dipAt l v Y g a ω x) (fun _ => dipAt_nonneg _)
  have p_broad := hpush_I (lenA l I a - 1) (by omega)
    (fun x => if ¬Flipped l v ω (sh a (2 * b + 2) x) then broadE κ l v Y g (addFlip l v ω (sh a (2 * b + 2) x)) a x else 0)
    (fun _ => ite_nonneg' (by unfold broadE; split_ifs <;> positivity))
  have p_free : ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j ∩ SRow b l K ϑ₀ κ v Y ω a k (s j), ∑ i ∈ range (4 * b + 3),
      (if i = 2 * b + 2 then 0 else
        if cellPos l v a (sh a i (sh a (lenA l I a - 2 * b - 3) (rowStart l v a k j t))) =
            crossFreePos (L := L) b l a i (cellIdx l v (sh a i (sh a (lenA l I a - 2 * b - 3) (rowStart l v a k j t))) a).val ∧
            ¬Flipped l v ω (sh a (4 * b + 4 - i) (sh a i (sh a (lenA l I a - 2 * b - 3) (rowStart l v a k j t)))) ∧
            freeBond l v (addFlip l v ω (sh a (4 * b + 4 - i) (sh a i (sh a (lenA l I a - 2 * b - 3) (rowStart l v a k j t))))) a
              (sh a i (sh a (lenA l I a - 2 * b - 3) (rowStart l v a k j t))) then
          ‖amplAt l v Y g (addFlip l v ω (sh a (4 * b + 4 - i) (sh a i (sh a (lenA l I a - 2 * b - 3) (rowStart l v a k j t)))))
              (sh a i (sh a (lenA l I a - 2 * b - 3) (rowStart l v a k j t)) + ee a) -
            amplAt l v Y g (addFlip l v ω (sh a (4 * b + 4 - i) (sh a i (sh a (lenA l I a - 2 * b - 3) (rowStart l v a k j t)))))
              (sh a i (sh a (lenA l I a - 2 * b - 3) (rowStart l v a k j t)))‖ ^ 2 else 0) ≤
      ∑ i ∈ range (4 * b + 3), if i = 2 * b + 2 then 0 else
        ∑ x ∈ fullCell l v (if i < 2 * b + 2 then I else I'),
          if cellPos l v a x = crossFreePos (L := L) b l a i (cellIdx l v x a).val ∧
              ¬Flipped l v ω (sh a (4 * b + 4 - i) x) ∧
              freeBond l v (addFlip l v ω (sh a (4 * b + 4 - i) x)) a x then
            ‖amplAt l v Y g (addFlip l v ω (sh a (4 * b + 4 - i) x)) (x + ee a) -
              amplAt l v Y g (addFlip l v ω (sh a (4 * b + 4 - i) x)) x‖ ^ 2 else 0 := by
    rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    have hi_lt := mem_range.mp hi
    by_cases hik : i = 2 * b + 2
    · simp [hik]
    rw [ite_eq_right hik]
    simp only [ite_eq_right hik]
    let cost : T2 L → ℝ := fun x =>
      if cellPos l v a x = crossFreePos (L := L) b l a i (cellIdx l v x a).val ∧
          ¬Flipped l v ω (sh a (4 * b + 4 - i) x) ∧
          freeBond l v (addFlip l v ω (sh a (4 * b + 4 - i) x)) a x then
        ‖amplAt l v Y g (addFlip l v ω (sh a (4 * b + 4 - i) x)) (x + ee a) -
          amplAt l v Y g (addFlip l v ω (sh a (4 * b + 4 - i) x)) x‖ ^ 2 else 0
    have hcost : ∀ x, 0 ≤ cost x := fun x => ite_nonneg' (sq_nonneg _)
    by_cases hilt : i < 2 * b + 2
    · rw [ite_eq_left hilt]
      have heq : ∀ t, sh a i (sh a (lenA l I a - 2 * b - 3) (rowStart l v a k j t)) =
          sh a (lenA l I a - (2 * b + 3 - i)) (rowStart l v a k j t) := fun t => by
        rw [sh_sh]; congr 1; omega
      simp_rw [heq]
      exact hpush_I (lenA l I a - (2 * b + 3 - i)) (by omega) cost hcost
    · rw [ite_eq_right hilt]
      have heq : ∀ t, sh a i (sh a (lenA l I a - 2 * b - 3) (rowStart l v a k j t)) =
          sh a (i - (2 * b + 3)) (rowStart l v a k (s j) t) := fun t => by
        have he : sh a (lenA l I a) (rowStart l v a k j t) = rowStart l v a k (s j) t :=
          sh_rowStart_lenA (by omega) (by omega) v a k j t
        rw [sh_sh, ← he, sh_sh]; congr 1; omega
      simp_rw [heq]
      exact hpush_I' (i - (2 * b + 3)) (by omega) cost hcost
  have p_gr : ∑ _t ∈ SRow b l K ϑ₀ κ v Y ω a k j ∩ SRow b l K ϑ₀ κ v Y ω a k (s j),
      ‖gr31 b l K ϑ₀ κ v Y g ω a I - cellAvg31 l v Y g ω I‖ ^ 2 ≤
      8 * endAmplCell l K v Y g a (ϑ₀ * (l : ℝ)) (posR (L := L) l a) I ω +
      16 / (l : ℝ) ^ 2 * ∑ x ∈ fullCell l v I,
        if cellPos l v a x = posR (L := L) l a (cellIdx l v x a).val then pairAt l v Y g ω x else 0 := by
    rw [sum_const, nsmul_eq_mul]
    have hcard_le : ((SRow b l K ϑ₀ κ v Y ω a k j ∩ SRow b l K ϑ₀ κ v Y ω a k (s j)).card : ℝ) ≤ 2 * (l : ℝ) := by
      have : (SRow b l K ϑ₀ κ v Y ω a k j ∩ SRow b l K ϑ₀ κ v Y ω a k (s j)).card ≤ (transSet l v a k).card :=
        card_le_card hsubT
      exact_mod_cast (this.trans hcc.2.2)
    have h1 := mul_le_mul hcard_le hgr_avg (sq_nonneg _) (by positivity)
    refine h1.trans (le_of_eq ?_)
    field_simp; ring
  have p_pairZ := hpush_I_pos (lenA l I a - 2 * b - 3) (by omega) (posPreR (L := L) b l a) rfl
    (fun x => pairAt l v Y g ω x) (fun _ => pairAt_nonneg _)
  have p_noiseZ := hpush_I_pos (lenA l I a - 2 * b - 3) (by omega) (posPreR (L := L) b l a) rfl
    (fun x => noiseAt l v Y g a ω x) (fun _ => noiseAt_nonneg _)
  have p_noiseC' : ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j ∩ SRow b l K ϑ₀ κ v Y ω a k (s j),
      noiseAt l v Y g a ω (rowStart l v a k (s j) t) ≤
      ∑ x ∈ fullCell l v I', if cellPos l v a x = posL (cellIdx l v x a).val then noiseAt l v Y g a ω x else 0 := by
    have := hpush_I'_pos 0 (by omega) posL rfl (fun x => noiseAt l v Y g a ω x) (fun _ => noiseAt_nonneg _)
    simpa [sh_zero] using this
  have p_calm := hpush_I (lenA l I a - 1) (by omega)
    (fun x => if CalmBond l v Y ω a x then
      ‖nAmp l v Y g ω (cellIdx l v (x + ee a)) (x + ee a) -
        bondPhase l v ω a x * nAmp l v Y g ω (cellIdx l v (x + ee a)) x‖ ^ 2 else 0)
    (fun _ => by split_ifs <;> positivity)
  have p_step := hpush_I (lenA l I a - 2 * b - 3) (by omega)
    (fun z => noiseStepAt b l v Y g a ω z) (fun _ => by unfold noiseStepAt; split_ifs <;> positivity)
  have m_ef := mul_le_mul_of_nonneg_left (add_le_add p_ef1 p_ef2) (by norm_num : (0 : ℝ) ≤ 4)
  have m_free := mul_le_mul_of_nonneg_left p_free (show (0 : ℝ) ≤ 2 * (4 * (b : ℝ) + 3) by positivity)
  have m_X2 := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add p_sing (add_le_add p_dip1 p_dip2))
      (mul_le_mul_of_nonneg_left p_broad (by norm_num : (0 : ℝ) ≤ 2))) m_free) (by norm_num : (0 : ℝ) ≤ 20)
  have m_gr := mul_le_mul_of_nonneg_left
    (add_le_add p_gr (mul_le_mul_of_nonneg_left p_pairZ (show (0 : ℝ) ≤ 2 / (l : ℝ)^2 by positivity))) (show (0 : ℝ) ≤ 24 * κ ^ 2 by positivity)
  have m_nz := mul_le_mul_of_nonneg_left p_noiseZ (show (0 : ℝ) ≤ 24 / (l : ℝ) ^ 2 by positivity)
  have m_n3 := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left p_noiseC' (show (0 : ℝ) ≤ 2 / (l : ℝ)^2 by positivity)) p_calm) p_step)
    (by norm_num : (0 : ℝ) ≤ 36)
  linarith only [hsum_t, m_ef, m_X2, m_gr, m_nz, m_n3]


end SquareTJ.Large31
