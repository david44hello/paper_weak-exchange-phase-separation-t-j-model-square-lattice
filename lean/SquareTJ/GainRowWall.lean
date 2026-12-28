-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FluxRow
public import SquareTJ.GainRowCore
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
/-- Pointwise bound on `‖gl31 I' - p * gr31 I‖²` summed over all weak walls in direction `a`. -/
lemma gl31_sub_gr31_wall_sum {b l K : ℕ} {ϑ₀ κ θ : ℝ} {v : T2 L} {Y : Finset (T2 L)}
    {g : T2 L → Cfg (T2 L) → ℂ} {ω : T2 L → Label (T2 L)} {a : Fin 2}
    (hb : 1 ≤ b) (hl : 576 ≤ l) (hL : 4 * l ≤ L) (hbl : 8 * b + 4 ≤ l)
    (hK1 : 4 * l ≤ 2 ^ K) (hK2 : 2 ^ K ≤ 16 * l)
    (hκ : 0 < κ) (hκ8 : κ ≤ 1 / 8) (hθ : θ ≤ 1 / 4)
    (hcov : ∀ I, ValidCell l I → RegCell (8 * b + 4) l v Y ω κ I →
      ((cross l v I a \ fluxLines b l K ϑ₀ v ω a I).card : ℝ) ≤ θ * ((cross l v I a).card : ℝ)) :
    ∑ k : Fin (num l L), ∑ j : Fin (num l L),
      (if WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω)
          (rowCell l a k j) (nxtCell l (rowCell l a k j) a) then
        ‖gl31 b l K ϑ₀ κ v Y g ω a (nxtCell l (rowCell l a k j) a) -
          wallPhase (dirVec (ω (rowCell l a k j)).1)
            (dirVec (ω (nxtCell l (rowCell l a k j) a)).1) *
            gr31 b l K ϑ₀ κ v Y g ω a (rowCell l a k j)‖ ^ 2
      else 0) ≤
    12 / (l : ℝ) * (endAmplMaj l K v Y g a (ϑ₀ * (l : ℝ)) posL ω +
        endAmplMaj l K v Y g a (ϑ₀ * (l : ℝ)) (posR (L := L) l a) ω) +
    60 / (l : ℝ) ^ 3 * (pairPos l v Y g a posL ω + pairPos l v Y g a (posR (L := L) l a) ω) +
    18 / (l : ℝ) * ∑ x : T2 L, broadE κ l v Y g ω a x := by
  have hNpos : 0 < num l L := Mesh.pos l L (by omega) (by omega)
  set s := rowNext (L := L) (l := l) hNpos with hs_def
  have hlr : (576 : ℝ) ≤ l := by exact_mod_cast hl
  have hone : ∀ k j : Fin (num l L),
      (if WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω)
          (rowCell l a k j) (nxtCell l (rowCell l a k j) a) then
        ‖gl31 b l K ϑ₀ κ v Y g ω a (nxtCell l (rowCell l a k j) a) -
          wallPhase (dirVec (ω (rowCell l a k j)).1)
            (dirVec (ω (nxtCell l (rowCell l a k j) a)).1) *
            gr31 b l K ϑ₀ κ v Y g ω a (rowCell l a k j)‖ ^ 2
      else 0) ≤
      12 / (l : ℝ) * (endAmplCell l K v Y g a (ϑ₀ * (l : ℝ)) posL (rowCell l a k (s j)) ω +
          endAmplCell l K v Y g a (ϑ₀ * (l : ℝ)) (posR (L := L) l a) (rowCell l a k j) ω) +
      60 / (l : ℝ) ^ 3 * ((∑ x ∈ fullCell l v (rowCell l a k (s j)),
          if cellPos l v a x = posL (cellIdx l v x a).val then pairAt l v Y g ω x else 0) +
        (∑ x ∈ fullCell l v (rowCell l a k j),
          if cellPos l v a x = posR (L := L) l a (cellIdx l v x a).val then pairAt l v Y g ω x else 0)) +
      18 / (l : ℝ) * ∑ x ∈ fullCell l v (rowCell l a k j), broadE κ l v Y g ω a x := by
    intro k j
    set I := rowCell l a k j with hI_def
    set I' := rowCell l a k (s j) with hI'_def
    have hnxt : nxtCell l I a = I' := rowCell_nxt (by omega) (by omega) a k j
    rw [hnxt]
    have hnn_rhs : 0 ≤ 12 / (l : ℝ) * (endAmplCell l K v Y g a (ϑ₀ * (l : ℝ)) posL I' ω +
          endAmplCell l K v Y g a (ϑ₀ * (l : ℝ)) (posR (L := L) l a) I ω) +
        60 / (l : ℝ) ^ 3 * ((∑ x ∈ fullCell l v I',
          if cellPos l v a x = posL (cellIdx l v x a).val then pairAt l v Y g ω x else 0) +
        (∑ x ∈ fullCell l v I,
          if cellPos l v a x = posR (L := L) l a (cellIdx l v x a).val then pairAt l v Y g ω x else 0)) +
        18 / (l : ℝ) * ∑ x ∈ fullCell l v I, broadE κ l v Y g ω a x := by
      have h1 : ∀ T J, 0 ≤ endAmplCell l K v Y g a (ϑ₀ * (l : ℝ)) T J ω := fun T J => by
        unfold endAmplCell
        exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => mul_nonneg (by positivity)
          (sum_nonneg fun _ _ => by split_ifs; exact sum_nonneg fun _ _ => (by unfold lineT; split_ifs <;> positivity); exact le_rfl))
      have h2 : ∀ (T : ℕ → ℕ) J, 0 ≤ ∑ x ∈ fullCell l v J, if cellPos l v a x = T (cellIdx l v x a).val then pairAt l v Y g ω x else 0 :=
        fun T J => sum_nonneg fun _ _ => by split_ifs; exact pairAt_nonneg _; exact le_rfl
      have h3 : 0 ≤ ∑ x ∈ fullCell l v I, broadE κ l v Y g ω a x :=
        sum_nonneg fun _ _ => by unfold broadE; split_ifs <;> positivity
      have := h1 posL I'; have := h1 (posR (L := L) l a) I; have := h2 posL I'; have := h2 (posR (L := L) l a) I
      positivity
    by_cases hw : WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω) I I'
    swap
    · rw [ite_eq_right hw]; exact hnn_rhs
    rw [ite_eq_left hw]
    have hIv : ValidCell l I := valid_rowCell (by omega) a k j
    have hI'v : ValidCell l I' := valid_rowCell (by omega) a k (s j)
    obtain ⟨hReg1, hReg2, hang⟩ := regCell_of_weakWall_wildWall (by omega) (by omega) hIv hI'v hw
    obtain ⟨hne1, hR⟩ := endAvg_sub_cellAvg31_sq hb hl hL hbl hK1 hK2 hκ hκ8 hθ hIv hReg1
      (hcov I hIv hReg1) (posR (L := L) l a) (Or.inr rfl)
    obtain ⟨hne2, hL_bd⟩ := endAvg_sub_cellAvg31_sq hb hl hL hbl hK1 hK2 hκ hκ8 hθ hI'v hReg2
      (hcov I' hI'v hReg2) posL (Or.inl rfl)
    have hgr_eq : gr31 b l K ϑ₀ κ v Y g ω a I =
        (∑ c ∈ goodLines b l K ϑ₀ v ω a I, uFill31 b l K v Y g ω a c (posR (L := L) l a (I a).val)) /
          ((goodLines b l K ϑ₀ v ω a I).card : ℂ) := by
      unfold gr31
      rw [ite_eq_left ⟨hReg1, hne1⟩]
      congr 1; refine sum_congr rfl fun c hc => ?_
      have hcI : cellIdx l v c = I := (mem_filter.mp (mem_filter.mp hc).1).2.1
      unfold lenS posR; rw [hcI]
    have hgl_eq : gl31 b l K ϑ₀ κ v Y g ω a I' =
        (∑ c ∈ goodLines b l K ϑ₀ v ω a I', uFill31 b l K v Y g ω a c (posL (I' a).val)) /
          ((goodLines b l K ϑ₀ v ω a I').card : ℂ) := by
      unfold gl31; rw [ite_eq_left ⟨hReg2, hne2⟩]; rfl
    set p := wallPhase (dirVec (ω I).1) (dirVec (ω I').1) with hp
    have hp_u : ‖p‖ = 1 := Ln.wallPhase_unit _ _
    have htri : ‖gl31 b l K ϑ₀ κ v Y g ω a I' - p * gr31 b l K ϑ₀ κ v Y g ω a I‖ ^ 2 ≤
        3 * (‖gl31 b l K ϑ₀ κ v Y g ω a I' - cellAvg31 l v Y g ω I'‖ ^ 2 +
          ‖cellAvg31 l v Y g ω I' - p * cellAvg31 l v Y g ω I‖ ^ 2 +
          ‖gr31 b l K ϑ₀ κ v Y g ω a I - cellAvg31 l v Y g ω I‖ ^ 2) := by
      have e : gl31 b l K ϑ₀ κ v Y g ω a I' - p * gr31 b l K ϑ₀ κ v Y g ω a I =
          (gl31 b l K ϑ₀ κ v Y g ω a I' - cellAvg31 l v Y g ω I') +
          (cellAvg31 l v Y g ω I' - p * cellAvg31 l v Y g ω I) +
          (-(p * (gr31 b l K ϑ₀ κ v Y g ω a I - cellAvg31 l v Y g ω I))) := by ring
      rw [e]
      refine (norm_sq_add3' _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [norm_neg, norm_mul, hp_u, one_mul]
    -- Bound `‖cellAvg31 I' - p * cellAvg31 I‖²` by averaging over `G_∩` of lines good in BOTH `I` and `I'`.
    set T_k := transSet l v a k with hTk
    set S1 := T_k.filter fun t => FluxGoodLine b l K ϑ₀ v ω a (rowStart l v a k j t)
    set S2 := T_k.filter fun t => FluxGoodLine b l K ϑ₀ v ω a (rowStart l v a k (s j) t)
    set G12 := S1 ∩ S2 with hG12
    have hcard_Tk := card_transSet (by omega) (by omega) v a k j
    have hS1_miss : ((T_k \ S1).card : ℝ) ≤ θ * (T_k.card : ℝ) := by
      have himg : (T_k \ S1).image (rowStart l v a k j) = cross l v I a \ fluxLines b l K ϑ₀ v ω a I := by
        ext c
        rw [mem_image, mem_sdiff, ← image_rowStart_eq_cross (by omega) (by omega) v a k j]
        constructor
        · rintro ⟨t, ht, rfl⟩
          obtain ⟨htT, htS⟩ := mem_sdiff.mp ht
          refine ⟨mem_image_of_mem _ htT, fun hf => htS (mem_filter.mpr ⟨htT, (mem_filter.mp hf).2⟩)⟩
        · rintro ⟨hc, hnf⟩
          obtain ⟨t, htT, rfl⟩ := mem_image.mp hc
          refine ⟨t, mem_sdiff.mpr ⟨htT, fun h => hnf (mem_filter.mpr ⟨by rw [← image_rowStart_eq_cross (by omega) (by omega) v a k j]; exact mem_image_of_mem _ htT, (mem_filter.mp h).2⟩)⟩, rfl⟩
      rw [← card_image_of_injective _ (rowStart_inj l v a k j), himg, hcard_Tk.1]
      exact hcov I hIv hReg1
    have hS2_miss : ((T_k \ S2).card : ℝ) ≤ θ * (T_k.card : ℝ) := by
      have himg : (T_k \ S2).image (rowStart l v a k (s j)) = cross l v I' a \ fluxLines b l K ϑ₀ v ω a I' := by
        ext c
        rw [mem_image, mem_sdiff, ← image_rowStart_eq_cross (by omega) (by omega) v a k (s j)]
        constructor
        · rintro ⟨t, ht, rfl⟩
          obtain ⟨htT, htS⟩ := mem_sdiff.mp ht
          refine ⟨mem_image_of_mem _ htT, fun hf => htS (mem_filter.mpr ⟨htT, (mem_filter.mp hf).2⟩)⟩
        · rintro ⟨hc, hnf⟩
          obtain ⟨t, htT, rfl⟩ := mem_image.mp hc
          refine ⟨t, mem_sdiff.mpr ⟨htT, fun h => hnf (mem_filter.mpr ⟨by rw [← image_rowStart_eq_cross (by omega) (by omega) v a k (s j)]; exact mem_image_of_mem _ htT, (mem_filter.mp h).2⟩)⟩, rfl⟩
      have hcard_Tk' := card_transSet (by omega) (by omega) v a k (s j)
      rw [← card_image_of_injective _ (rowStart_inj l v a k (s j)), himg, hcard_Tk'.1]
      exact hcov I' hI'v hReg2
    have hG12_ge : (l : ℝ) / 2 ≤ (G12.card : ℝ) := by
      have hsub : T_k ⊆ G12 ∪ (T_k \ S1) ∪ (T_k \ S2) := fun t ht => by
        by_cases h1 : t ∈ S1
        · by_cases h2 : t ∈ S2
          · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨h1, h2⟩))
          · exact mem_union_right _ (mem_sdiff.mpr ⟨ht, h2⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨ht, h1⟩))
      have hc1 : T_k.card ≤ G12.card + (T_k \ S1).card + (T_k \ S2).card :=
        (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      have hc2 : (T_k.card : ℝ) ≤ (G12.card : ℝ) + ((T_k \ S1).card : ℝ) + ((T_k \ S2).card : ℝ) := by
        exact_mod_cast hc1
      have hTl : (l : ℝ) ≤ T_k.card := by exact_mod_cast hcard_Tk.2.1
      nlinarith
    have hG12_pos : (0 : ℝ) < G12.card := by linarith
    have hG12_inv : (G12.card : ℝ)⁻¹ ≤ 2 / (l : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ hG12_pos]
      have : (G12.card : ℝ) * (2 / (l : ℝ)) ≥ ((l : ℝ) / 2) * (2 / (l : ℝ)) :=
        mul_le_mul_of_nonneg_right hG12_ge (by positivity)
      have e : ((l : ℝ) / 2) * (2 / (l : ℝ)) = 1 := by field_simp
      linarith
    have hlenA := len_bounds l (by omega) (by omega) I a hIv
    have hcell_avg_diff : ‖cellAvg31 l v Y g ω I' - p * cellAvg31 l v Y g ω I‖ ^ 2 ≤
        6 / (l : ℝ) * (2 / (l : ℝ) ^ 2 * (∑ x ∈ fullCell l v I',
            if cellPos l v a x = posL (cellIdx l v x a).val then pairAt l v Y g ω x else 0) +
          (∑ x ∈ fullCell l v I, broadE κ l v Y g ω a x) +
          2 / (l : ℝ) ^ 2 * (∑ x ∈ fullCell l v I,
            if cellPos l v a x = posR (L := L) l a (cellIdx l v x a).val then pairAt l v Y g ω x else 0)) := by
      have h1 : ∀ t ∈ G12,
          ‖cellAvg31 l v Y g ω I' - p * cellAvg31 l v Y g ω I‖ ^ 2 ≤
          3 * (2 / (l : ℝ) ^ 2 * pairAt l v Y g ω (rowStart l v a k (s j) t) +
            broadE κ l v Y g ω a (sh a (lenA l I a - 1) (rowStart l v a k j t)) +
            2 / (l : ℝ) ^ 2 * pairAt l v Y g ω (sh a (lenA l I a - 1) (rowStart l v a k j t))) := by
        intro t ht
        obtain ⟨ht1, ht2⟩ := mem_inter.mp ht
        obtain ⟨htT, hfg1⟩ := mem_filter.mp ht1
        obtain ⟨-, hfg2⟩ := mem_filter.mp ht2
        set c := rowStart l v a k j t
        set c' := rowStart l v a k (s j) t
        set x := sh a (lenA l I a - 1) c
        have hcC : c ∈ cross l v I a := rowStart_mem_cross (by omega) (by omega) v a k j htT
        have hc'C : c' ∈ cross l v I' a := rowStart_mem_cross (by omega) (by omega) v a k (s j) htT
        have hx_pos := pos_first l (by omega) (by omega) v I a hIv c hcC (lenA l I a - 1) (by omega)
        have hxe : x + ee a = c' := by
          dsimp [x, c, c']
          rw [sh_add_ee, Nat.sub_add_cancel (by omega)]
          exact sh_rowStart_lenA (by omega) (by omega) v a k j t
        have hc'I : cellIdx l v c' = I' := (mem_filter.mp hc'C).2.1
        have hlenS_c : lenS l v a c = lenA l I a := by unfold lenS lenA; rw [(mem_filter.mp hcC).2.1]
        have hlenS_c' : lenS l v a c' = lenA l I' a := by unfold lenS lenA; rw [hc'I]
        have hlenI' := (len_bounds l (by omega) (by omega) I' a hI'v).1
        have hxf : ¬Flipped l v ω x := fun hf =>
          hfg1.1.2.1 (lenA l I a - 1) (by omega) (Or.inr (by omega))
            (by simpa [Ln.stp, x, sh] using flipped_imp_badSite b l v ω x hf)
        have hc'f : ¬Flipped l v ω c' := fun hf =>
          hfg2.1.2.1 0 (by omega) (Or.inl (by omega))
            (by simpa [Ln.stp, sh, Pi.single_zero] using flipped_imp_badSite b l v ω c' hf)
        have hwb : weakBond l v κ ω Y a x := by
          have hne : I ≠ I' := (nxt_ne l (by omega) (by omega) I a hIv).symm.trans_eq hnxt
          have h8 : ∀ J, ValidCell l J → RegCell (8 * b + 4) l v Y ω κ J →
              8 * (ω J).2.card ≤ (fullCell l v J).card := by
            intro J hJv hRJ
            obtain ⟨z, hz⟩ := exists_site l (by omega) v J hJv
            have hfc : l ^ 2 ≤ (fullCell l v J).card := by rw [← hz]; exact (card_fullCell l (by omega) (by omega) v z).1
            have hκ2 : κ ^ 2 ≤ 1 / 64 := by nlinarith
            have h1' : (8 * (ω J).2.card : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith [hRJ.2.1, sq_nonneg (l : ℝ)]
            have h2' : 8 * (ω J).2.card ≤ l ^ 2 := by exact_mod_cast h1'
            omega
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [show x + Pi.single a 1 = x + ee a from rfl, hxe, hx_pos.1, hc'I]; exact hne
          · exact hxf
          · rw [show x + Pi.single a 1 = x + ee a from rfl, hxe]; exact hc'f
          · intro z hz
            rw [show x + Pi.single a 1 = x + ee a from rfl, hxe, hx_pos.1, hc'I]
            exact ⟨hReg1.1 z hz, hReg2.1 z hz⟩
          · rw [hx_pos.1]; exact h8 I hIv hReg1
          · rw [show x + Pi.single a 1 = x + ee a from rfl, hxe, hc'I]; exact h8 I' hI'v hReg2
          · rw [show x + Pi.single a 1 = x + ee a from rfl, hxe, hx_pos.1, hc'I]; exact hang
        have hbp : bondPhase l v ω a x = p := by
          have hne : cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1) := hwb.1
          unfold bondPhase
          rw [ite_eq_right hne, show x + Pi.single a 1 = x + ee a from rfl, hxe, hx_pos.1, hc'I]
        have heq_b : broadE κ l v Y g ω a x = ‖amplAt l v Y g ω c' - p * amplAt l v Y g ω x‖ ^ 2 := by
          unfold broadE; rw [ite_eq_left hwb, hxe, hbp]
        have he : cellAvg31 l v Y g ω I' - p * cellAvg31 l v Y g ω I =
            (cellAvg31 l v Y g ω I' - amplAt l v Y g ω c') +
            (amplAt l v Y g ω c' - p * amplAt l v Y g ω x) +
            p * (amplAt l v Y g ω x - cellAvg31 l v Y g ω I) := by ring
        rw [he]
        refine (norm_sq_add3' _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        rw [heq_b, norm_mul, hp_u, one_mul, norm_sub_rev (amplAt l v Y g ω x) (cellAvg31 l v Y g ω I)]
        exact add_le_add (add_le_add
          (cellAvg31_sub_amplAt_sq (g := g) (by omega) (by omega) hκ hκ8 hI'v (regCell_imp_quietArea hReg2) hc'I hc'f)
          le_rfl)
          (cellAvg31_sub_amplAt_sq (g := g) (by omega) (by omega) hκ hκ8 hIv (regCell_imp_quietArea hReg1) hx_pos.1 hxf)
      have hsum := sum_le_sum h1
      rw [sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
      have hG12_sub : G12 ⊆ T_k := inter_subset_left.trans (filter_subset _ _)
      have hpush1 : ∑ t ∈ G12, pairAt l v Y g ω (rowStart l v a k (s j) t) ≤
          ∑ x ∈ fullCell l v I', if cellPos l v a x = posL (cellIdx l v x a).val then pairAt l v Y g ω x else 0 := by
        rw [← sum_image (f := pairAt l v Y g ω) (g := rowStart l v a k (s j)) (fun t₁ _ t₂ _ h => rowStart_inj l v a k (s j) h), ← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => pairAt_nonneg _
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
        have hc' := rowStart_mem_cross (by omega) (by omega) v a k (s j) (hG12_sub ht)
        obtain ⟨hI'z, hpos0⟩ := (mem_filter.mp hc').2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hI'z⟩, hpos0⟩
      have hpush2 : ∑ t ∈ G12, broadE κ l v Y g ω a (sh a (lenA l I a - 1) (rowStart l v a k j t)) ≤
          ∑ x ∈ fullCell l v I, broadE κ l v Y g ω a x := by
        have hinj : Set.InjOn (fun t => sh a (lenA l I a - 1) (rowStart l v a k j t)) (G12 : Set (ZMod L)) :=
          fun t₁ _ t₂ _ h => rowStart_inj l v a k j (add_right_cancel h)
        rw [← sum_image (f := broadE κ l v Y g ω a) hinj]
        refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => by unfold broadE; split_ifs <;> positivity
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
        have hc := rowStart_mem_cross (by omega) (by omega) v a k j (hG12_sub ht)
        exact mem_filter.mpr ⟨mem_univ _, (pos_first l (by omega) (by omega) v I a hIv _ hc (lenA l I a-1) (by omega)).1⟩
      have hpush3 : ∑ t ∈ G12, pairAt l v Y g ω (sh a (lenA l I a - 1) (rowStart l v a k j t)) ≤
          ∑ x ∈ fullCell l v I, if cellPos l v a x = posR (L := L) l a (cellIdx l v x a).val then pairAt l v Y g ω x else 0 := by
        have hinj : Set.InjOn (fun t => sh a (lenA l I a - 1) (rowStart l v a k j t)) (G12 : Set (ZMod L)) :=
          fun t₁ _ t₂ _ h => rowStart_inj l v a k j (add_right_cancel h)
        rw [← sum_image (f := pairAt l v Y g ω) hinj, ← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => pairAt_nonneg _
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
        have hc := rowStart_mem_cross (by omega) (by omega) v a k j (hG12_sub ht)
        have hp := pos_first l (by omega) (by omega) v I a hIv _ hc (lenA l I a - 1) (by omega)
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp.1⟩, ?_⟩
        rw [hp.2, hp.1]; rfl
      have hdiv : ‖cellAvg31 l v Y g ω I' - p * cellAvg31 l v Y g ω I‖ ^ 2 ≤
          (G12.card : ℝ)⁻¹ * (3 * (2 / (l : ℝ) ^ 2 * (∑ x ∈ fullCell l v I',
              if cellPos l v a x = posL (cellIdx l v x a).val then pairAt l v Y g ω x else 0) +
            (∑ x ∈ fullCell l v I, broadE κ l v Y g ω a x) +
            2 / (l : ℝ) ^ 2 * (∑ x ∈ fullCell l v I,
              if cellPos l v a x = posR (L := L) l a (cellIdx l v x a).val then pairAt l v Y g ω x else 0))) := by
        rw [← div_eq_inv_mul, le_div_iff₀' hG12_pos]
        refine hsum.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hpush1 (by positivity)) hpush2)
          (mul_le_mul_of_nonneg_left hpush3 (by positivity))
      refine hdiv.trans ?_
      have hnn3 : 0 ≤ 3 * (2 / (l : ℝ) ^ 2 * (∑ x ∈ fullCell l v I',
            if cellPos l v a x = posL (cellIdx l v x a).val then pairAt l v Y g ω x else 0) +
          (∑ x ∈ fullCell l v I, broadE κ l v Y g ω a x) +
          2 / (l : ℝ) ^ 2 * (∑ x ∈ fullCell l v I,
            if cellPos l v a x = posR (L := L) l a (cellIdx l v x a).val then pairAt l v Y g ω x else 0)) := by
        have h2 : ∀ (T : ℕ → ℕ) J, 0 ≤ ∑ x ∈ fullCell l v J, if cellPos l v a x = T (cellIdx l v x a).val then pairAt l v Y g ω x else 0 :=
          fun T J => sum_nonneg fun _ _ => by split_ifs; exact pairAt_nonneg _; exact le_rfl
        have h3 : 0 ≤ ∑ x ∈ fullCell l v I, broadE κ l v Y g ω a x :=
          sum_nonneg fun _ _ => by unfold broadE; split_ifs <;> positivity
        have := h2 posL I'; have := h2 (posR (L := L) l a) I; positivity
      exact (mul_le_mul_of_nonneg_right hG12_inv hnn3).trans (le_of_eq (by ring))
    rw [hgl_eq, hgr_eq] at htri
    have hfinal := htri.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hL_bd hcell_avg_diff) hR) (by norm_num))
    rw [hgl_eq,hgr_eq]
    refine hfinal.trans_eq ?_
    ring
  refine (sum_le_sum fun k _ => sum_le_sum fun j _ => hone k j).trans (le_of_eq ?_)
  simp only [sum_add_distrib, ← mul_sum]
  have hshift_end : ∀ k, ∑ j : Fin (num l L), endAmplCell l K v Y g a (ϑ₀ * (l : ℝ)) posL (rowCell l a k (s j)) ω =
      ∑ j : Fin (num l L), endAmplCell l K v Y g a (ϑ₀ * (l : ℝ)) posL (rowCell l a k j) ω := fun k =>
    Equiv.sum_comp s fun j => endAmplCell l K v Y g a (ϑ₀ * (l : ℝ)) posL (rowCell l a k j) ω
  have hshift_pair : ∀ k, ∑ j : Fin (num l L), (∑ x ∈ fullCell l v (rowCell l a k (s j)),
        if cellPos l v a x = posL (cellIdx l v x a).val then pairAt l v Y g ω x else 0) =
      ∑ j : Fin (num l L), (∑ x ∈ fullCell l v (rowCell l a k j),
        if cellPos l v a x = posL (cellIdx l v x a).val then pairAt l v Y g ω x else 0) := fun k =>
    Equiv.sum_comp s fun j => ∑ x ∈ fullCell l v (rowCell l a k j),
      if cellPos l v a x = posL (cellIdx l v x a).val then pairAt l v Y g ω x else 0
  simp_rw [hshift_end, hshift_pair]
  rw [sum_endAmplCell (by omega) (by omega), sum_endAmplCell (by omega) (by omega),
    ← sum_cellIdx_eq_rowCell (l := l) (by omega) (by omega) v a,
    ← sum_cellIdx_eq_rowCell (l := l) (by omega) (by omega) v a,
    ← sum_cellIdx_eq_rowCell (l := l) (by omega) (by omega) v a]
  rfl


end SquareTJ.Large31
