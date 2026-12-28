-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FluxRow
public import SquareTJ.GainFluxInputs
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
/-- Restriction of `endAmplMaj` to sites in cell `I`. -/
def endAmplCell (l K : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (a : Fin 2) (B : ℝ) (T : ℕ → ℕ) (I : T2 L) (ω : T2 L → Label (T2 L)) : ℝ :=
  36 * ∑ k ∈ (Icc 1 K).filter (fun k => ((2 ^ k : ℕ) : ℝ) ≤ 8 * B),
    ((2 : ℝ) ^ k)⁻¹ * ∑ z ∈ fullCell l v I,
      if cellPos l v a z = T (cellIdx l v z a).val then
        ∑ r ∈ Icc (-((2 ^ k : ℕ) : ℤ)) (2 ^ k : ℕ), lineT l v Y g a r z ω
      else 0

lemma sum_endAmplCell {l K : ℕ} (hl : 1 ≤ l) (hL : l ≤ L) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (B : ℝ) (T : ℕ → ℕ) (ω : T2 L → Label (T2 L)) :
    ∑ k : Fin (num l L), ∑ j : Fin (num l L), endAmplCell l K v Y g a B T (rowCell l a k j) ω =
      endAmplMaj l K v Y g a B T ω := by
  unfold endAmplCell endAmplMaj
  simp only [← mul_sum]
  congr 1
  rw [← sum_product', sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [← mul_sum]
  congr 1
  rw [sum_product]
  exact (sum_cellIdx_eq_rowCell hl hL v a _).symm

lemma norm_sq_add2' (u w : ℂ) : ‖u + w‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u w) 2
  nlinarith [sq_nonneg (‖u‖ - ‖w‖)]

lemma norm_sq_add3' (u v w : ℂ) : ‖u + v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have h1 : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖u‖ - ‖w‖)]

lemma norm_sq_add4' (x1 x2 x3 x4 : ℂ) :
    ‖x1 + x2 + x3 + x4‖ ^ 2 ≤ 4 * (‖x1‖ ^ 2 + ‖x2‖ ^ 2 + ‖x3‖ ^ 2 + ‖x4‖ ^ 2) := by
  have h1 : ‖x1 + x2 + x3 + x4‖ ≤ ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ := by
    calc _ ≤ ‖x1 + x2 + x3‖ + ‖x4‖ := norm_add_le _ _
      _ ≤ ‖x1 + x2‖ + ‖x3‖ + ‖x4‖ := by linarith [norm_add_le (x1 + x2) x3]
      _ ≤ _ := by linarith [norm_add_le x1 x2]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖x1‖ - ‖x2‖), sq_nonneg (‖x3‖ - ‖x4‖),
    sq_nonneg ((‖x1‖ + ‖x2‖) - (‖x3‖ + ‖x4‖))]

private lemma diffT_amplAt_le (b l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (ω : T2 L → Label (T2 L)) (z : T2 L) (r : ℤ) :
    diffT l v a (badSite b l v ω) (amplAt l v Y g ω) z r ≤ lineT l v Y g a r z ω := by
  unfold diffT lineT
  by_cases h : cellIdx l v z = cellIdx l v (z + Pi.single a (r : ZMod L)) ∧
      ¬badSite b l v ω z ∧ ¬badSite b l v ω (z + Pi.single a (r : ZMod L))
  · rw [ite_eq_left h, ite_eq_left h.1, ite_eq_left
      ⟨fun hf => h.2.1 (flipped_imp_badSite b l v ω z hf),
       fun hf => h.2.2 (flipped_imp_badSite b l v ω _ hf)⟩]
  · rw [ite_eq_right h]; split_ifs <;> positivity

/-- Helper: map `c ∈ cross I ↦ sh a (T (I a).val) c` is injective into `fullCell I`
with `cellPos = T (CI x a).val`. -/
lemma sh_cross_inj {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v I : T2 L) (a : Fin 2)
    (hI : ValidCell l I) (p : ℕ) (hp : p < lenA l I a) :
    Set.InjOn (sh a p) (cross l v I a : Set (T2 L)) ∧
    ∀ c ∈ cross l v I a, sh a p c ∈ fullCell l v I ∧ cellPos l v a (sh a p c) = p := by
  refine ⟨fun c₁ _ c₂ _ h => add_right_cancel h, fun c hc => ?_⟩
  have hpos := pos_first l hl hL v I a hI c hc p hp
  exact ⟨mem_filter.mpr ⟨mem_univ _, hpos.1⟩, hpos.2⟩

/-- General endpoint average comparison: for `T` equal to `posL` (`0`) or `posR` (`lenA - 1`),
compares the average of `uFill31` over `goodLines I` to `cellAvg31 I`. -/
lemma endAvg_sub_cellAvg31_sq {b l K : ℕ} {ϑ₀ κ θ : ℝ} {v I : T2 L} {Y : Finset (T2 L)}
    {g : T2 L → Cfg (T2 L) → ℂ} {ω : T2 L → Label (T2 L)} {a : Fin 2}
    (hb : 1 ≤ b) (hl : 576 ≤ l) (hL : 4 * l ≤ L) (hbl : 8 * b + 4 ≤ l)
    (hK1 : 4 * l ≤ 2 ^ K) (hK2 : 2 ^ K ≤ 16 * l)
    (hκ : 0 < κ) (hκ8 : κ ≤ 1 / 8) (hθ : θ ≤ 1 / 4)
    (hI : ValidCell l I) (hReg : RegCell (8 * b + 4) l v Y ω κ I)
    (hcov : ((cross l v I a \ fluxLines b l K ϑ₀ v ω a I).card : ℝ) ≤ θ * ((cross l v I a).card : ℝ))
    (T : ℕ → ℕ) (hT : T (I a).val = 0 ∨ T (I a).val = lenA l I a - 1) :
    let G := goodLines b l K ϑ₀ v ω a I
    G.Nonempty ∧
    ‖(∑ s ∈ G, uFill31 b l K v Y g ω a s (T (I a).val)) / (G.card : ℂ) - cellAvg31 l v Y g ω I‖ ^ 2 ≤
      4 / (l : ℝ) * endAmplCell l K v Y g a (ϑ₀ * (l : ℝ)) T I ω +
      8 / (l : ℝ) ^ 3 * ∑ x ∈ fullCell l v I,
        if cellPos l v a x = T (cellIdx l v x a).val then pairAt l v Y g ω x else 0 := by
  intro G
  have hKpos : 1 ≤ K := by
    by_contra hc; have : K = 0 := by omega
    rw [this] at hK1; omega
  have hlenA := len_bounds l (by omega) (by omega) I a hI
  have hcc := card_cross l (by omega) (by omega) v I a hI
  have hGge : (l : ℝ) / 2 ≤ (G.card : ℝ) := by
    have hsub := fluxLines_subset_goodLines b l K ϑ₀ v ω a I
    have h1 : (cross l v I a).card ≤ (fluxLines b l K ϑ₀ v ω a I).card +
        (cross l v I a \ fluxLines b l K ϑ₀ v ω a I).card := by
      have := card_le_card (show cross l v I a ⊆ fluxLines b l K ϑ₀ v ω a I ∪
          (cross l v I a \ fluxLines b l K ϑ₀ v ω a I) from fun s hs => by
        by_cases h : s ∈ fluxLines b l K ϑ₀ v ω a I
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hs, h⟩))
      exact this.trans (card_union_le _ _)
    have h2 : ((cross l v I a).card : ℝ) ≤ ((fluxLines b l K ϑ₀ v ω a I).card : ℝ) +
        ((cross l v I a \ fluxLines b l K ϑ₀ v ω a I).card : ℝ) := by exact_mod_cast h1
    have h3 : ((fluxLines b l K ϑ₀ v ω a I).card : ℝ) ≤ (G.card : ℝ) := by exact_mod_cast card_le_card hsub
    have hσ : (l : ℝ) ≤ (cross l v I a).card := by exact_mod_cast hcc.1
    nlinarith
  have hlr : (576 : ℝ) ≤ l := by exact_mod_cast hl
  have hGpos : (0 : ℝ) < G.card := by linarith
  have hGne : G.Nonempty := card_pos.mp (by exact_mod_cast hGpos)
  refine ⟨hGne, ?_⟩
  have hGc : (G.card : ℂ) ≠ 0 := by exact_mod_cast hGpos.ne'
  set p₀ : ℕ := T (I a).val with hp₀
  have hp₀_lt : p₀ < lenA l I a := by rcases hT with h | h <;> omega
  have hp₀_K : p₀ < 2 ^ K := by omega
  have hinvG : (G.card : ℝ)⁻¹ ≤ 2 / (l : ℝ) := by
    rw [inv_le_iff_one_le_mul₀ hGpos]
    have : (G.card : ℝ) * (2 / (l : ℝ)) ≥ ((l : ℝ) / 2) * (2 / (l : ℝ)) :=
      mul_le_mul_of_nonneg_right hGge (by positivity)
    have e : ((l : ℝ) / 2) * (2 / (l : ℝ)) = 1 := by field_simp
    linarith
  have havg : ‖(∑ s ∈ G, uFill31 b l K v Y g ω a s p₀) / (G.card : ℂ) - cellAvg31 l v Y g ω I‖ ^ 2 ≤
      (G.card : ℝ)⁻¹ * ∑ s ∈ G, ‖uFill31 b l K v Y g ω a s p₀ - cellAvg31 l v Y g ω I‖ ^ 2 := by
    have heq : (∑ s ∈ G, uFill31 b l K v Y g ω a s p₀) / (G.card : ℂ) - cellAvg31 l v Y g ω I =
        (∑ s ∈ G, (uFill31 b l K v Y g ω a s p₀ - cellAvg31 l v Y g ω I)) / (G.card : ℂ) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; field_simp
    rw [heq, norm_div, Complex.norm_natCast, div_pow]
    have hcs : ‖∑ s ∈ G, (uFill31 b l K v Y g ω a s p₀ - cellAvg31 l v Y g ω I)‖ ^ 2 ≤
        (G.card : ℝ) * ∑ s ∈ G, ‖uFill31 b l K v Y g ω a s p₀ - cellAvg31 l v Y g ω I‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
    exact (div_le_div_of_nonneg_right hcs (sq_nonneg _)).trans_eq (by field_simp)
  have hsplit : ∀ s ∈ G, ‖uFill31 b l K v Y g ω a s p₀ - cellAvg31 l v Y g ω I‖ ^ 2 ≤
      2 * ‖uFill31 b l K v Y g ω a s p₀ - amplAt l v Y g ω (sh a p₀ s)‖ ^ 2 +
      2 * ‖cellAvg31 l v Y g ω I - amplAt l v Y g ω (sh a p₀ s)‖ ^ 2 := by
    intro s _
    have e : uFill31 b l K v Y g ω a s p₀ - cellAvg31 l v Y g ω I =
        (uFill31 b l K v Y g ω a s p₀ - amplAt l v Y g ω (sh a p₀ s)) +
        (-(cellAvg31 l v Y g ω I - amplAt l v Y g ω (sh a p₀ s))) := by ring
    rw [e]; simpa only [norm_neg] using norm_sq_add2'
      (uFill31 b l K v Y g ω a s p₀ - amplAt l v Y g ω (sh a p₀ s))
      (-(cellAvg31 l v Y g ω I - amplAt l v Y g ω (sh a p₀ s)))
  have hterm1 : ∀ s ∈ G, ‖uFill31 b l K v Y g ω a s p₀ - amplAt l v Y g ω (sh a p₀ s)‖ ^ 2 ≤
      36 * ∑ k ∈ (Icc 1 K).filter (fun k => ((2 ^ k : ℕ) : ℝ) ≤ 8 * (ϑ₀ * (l : ℝ))),
        ((2 : ℝ) ^ k)⁻¹ * ∑ r ∈ Icc (-((2 ^ k : ℕ) : ℤ)) (2 ^ k : ℕ),
          lineT l v Y g a r (sh a p₀ s) ω := by
    intro s hs
    obtain ⟨hsC, hgl⟩ := mem_filter.mp hs
    obtain ⟨hIs, hs0⟩ := (mem_filter.mp hsC).2
    have hlenS : lenS l v a s = lenA l I a := by unfold lenS lenA; rw [hIs]
    have hon : onLine l v a s p₀ = sh a p₀ s := by
      unfold onLine Ln.stp sh; rw [hlenS, fold_of_lt hp₀_lt]
    have hnbad : ¬badSite b l v ω (onLine l v a s p₀) := by
      rw [hon]
      have hwf := hgl.2.1 p₀ (by omega) (by rcases hT with h | h <;> omega)
      simpa only [Ln.stp, sh] using hwf
    have h1 := endpoint_fill_diffT_le (by omega) (by omega) hKpos hK2 v a (badSite b l v ω)
      (amplAt l v Y g ω) s hs0 p₀ (by omega) hnbad hgl.2.2.2 (ϑ₀ * (l : ℝ)) hgl.2.2.1 hp₀_K
    rw [hon] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => diffT_amplAt_le b l v Y g a ω _ r) (by positivity))
      (by norm_num))
  have hterm2 : ∀ s ∈ G, ‖cellAvg31 l v Y g ω I - amplAt l v Y g ω (sh a p₀ s)‖ ^ 2 ≤
      2 / (l : ℝ) ^ 2 * pairAt l v Y g ω (sh a p₀ s) := by
    intro s hs
    obtain ⟨hsC, hgl⟩ := mem_filter.mp hs
    obtain ⟨hIs, hs0⟩ := (mem_filter.mp hsC).2
    have hlenS : lenS l v a s = lenA l I a := by unfold lenS lenA; rw [hIs]
    have hpos := pos_first l (by omega) (by omega) v I a hI s hsC p₀ hp₀_lt
    have hnbad : ¬badSite b l v ω (sh a p₀ s) := by
      have hwf := hgl.2.1 p₀ (by omega) (by rcases hT with h | h <;> omega)
      simpa only [Ln.stp, sh] using hwf
    have hnfl : ¬Flipped l v ω (sh a p₀ s) := fun hf => hnbad (flipped_imp_badSite b l v ω _ hf)
    exact cellAvg31_sub_amplAt_sq (by omega) (by omega) hκ hκ8 hI (regCell_imp_quietArea hReg) hpos.1 hnfl
  -- Push sums along the injection `s ↦ sh a p₀ s` into `fullCell I`
  obtain ⟨hinj, hmem_sh⟩ := sh_cross_inj (by omega) (by omega) v I a hI p₀ hp₀_lt
  have hGsub : G ⊆ cross l v I a := filter_subset _ _
  have hpush : ∀ F : T2 L → ℝ, (∀ z, 0 ≤ F z) →
      ∑ s ∈ G, F (sh a p₀ s) ≤
        ∑ z ∈ fullCell l v I, if cellPos l v a z = T (cellIdx l v z a).val then F z else 0 := by
    intro F hF
    rw [← sum_image (hinj.mono (by exact_mod_cast hGsub)), ← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => hF z
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
    have hm := hmem_sh s (hGsub hs)
    refine mem_filter.mpr ⟨hm.1, ?_⟩
    have hzI : cellIdx l v (sh a p₀ s) = I := (mem_filter.mp hm.1).2
    rw [hm.2, hzI]
  have hsum1 : ∑ s ∈ G, ‖uFill31 b l K v Y g ω a s p₀ - amplAt l v Y g ω (sh a p₀ s)‖ ^ 2 ≤
      endAmplCell l K v Y g a (ϑ₀ * (l : ℝ)) T I ω := by
    refine (sum_le_sum hterm1).trans ?_
    unfold endAmplCell
    rw [← mul_sum, sum_comm]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (by norm_num)
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact hpush (fun z => ∑ r ∈ Icc (-((2 ^ k : ℕ) : ℤ)) (2 ^ k : ℕ),
      lineT l v Y g a r z ω) fun z => sum_nonneg fun r _ => by unfold lineT; split_ifs <;> positivity
  have hsum2 : ∑ s ∈ G, ‖cellAvg31 l v Y g ω I - amplAt l v Y g ω (sh a p₀ s)‖ ^ 2 ≤
      2 / (l : ℝ) ^ 2 * ∑ z ∈ fullCell l v I,
        if cellPos l v a z = T (cellIdx l v z a).val then pairAt l v Y g ω z else 0 := by
    refine (sum_le_sum hterm2).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hpush _ fun z => pairAt_nonneg z) (by positivity)
  have htot : ∑ s ∈ G, ‖uFill31 b l K v Y g ω a s p₀ - cellAvg31 l v Y g ω I‖ ^ 2 ≤
      2 * endAmplCell l K v Y g a (ϑ₀ * (l : ℝ)) T I ω +
      4 / (l : ℝ) ^ 2 * ∑ z ∈ fullCell l v I,
        if cellPos l v a z = T (cellIdx l v z a).val then pairAt l v Y g ω z else 0 := by
    have h1 := sum_le_sum hsplit
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h1
    refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left hsum1 (by norm_num)) ?_)
    refine (mul_le_mul_of_nonneg_left hsum2 (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    ring

  have hnn_rhs : 0 ≤ 2 * endAmplCell l K v Y g a (ϑ₀ * (l : ℝ)) T I ω +
      4 / (l : ℝ) ^ 2 * ∑ z ∈ fullCell l v I,
        if cellPos l v a z = T (cellIdx l v z a).val then pairAt l v Y g ω z else 0 := by
    have h1 : 0 ≤ endAmplCell l K v Y g a (ϑ₀ * (l : ℝ)) T I ω := by
      unfold endAmplCell
      exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => mul_nonneg (by positivity)
        (sum_nonneg fun _ _ => by split_ifs; exact sum_nonneg fun _ _ => (by unfold lineT; split_ifs <;> positivity); exact le_rfl))
    have h2 : 0 ≤ ∑ z ∈ fullCell l v I, if cellPos l v a z = T (cellIdx l v z a).val then pairAt l v Y g ω z else 0 :=
      sum_nonneg fun _ _ => by split_ifs; exact pairAt_nonneg _; exact le_rfl
    positivity
  calc _ ≤ (G.card : ℝ)⁻¹ * (2 * endAmplCell l K v Y g a (ϑ₀ * (l : ℝ)) T I ω +
          4 / (l : ℝ) ^ 2 * ∑ z ∈ fullCell l v I,
            if cellPos l v a z = T (cellIdx l v z a).val then pairAt l v Y g ω z else 0) :=
        havg.trans (mul_le_mul_of_nonneg_left htot (by positivity))
    _ ≤ (2 / (l : ℝ)) * _ := mul_le_mul_of_nonneg_right hinvG hnn_rhs
    _ = _ := by ring


end SquareTJ.Large31
