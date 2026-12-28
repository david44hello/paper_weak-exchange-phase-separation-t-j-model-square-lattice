-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FluxRow
public import SquareTJ.GainFiveWall
public import SquareTJ.GainRowEnd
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

/-- Bound on **(T5)** (wall relation remainder). -/
lemma flux_T5_bound {b l K : ℕ} {κ ϑ₀ θ η : ℝ} (v : T2 L) (Y : Finset (T2 L))
    (F : Fam L) (ω : T2 L → Label (T2 L)) (a : Fin 2)
    (hb : 2 ≤ b) (hl : 576 ≤ l) (hbl : 64 * (4 * b + 290) ≤ l) (hL : 17 * l ≤ L)
    (hK1 : 4 * l ≤ 2 ^ K) (hK2 : 2 ^ K ≤ 16 * l)
    (hκ : 0 < κ) (hκ8 : κ ≤ 1 / 8) (hη : 0 < η) (hθ : θ ≤ 1 / 4) (hN : 0 < num l L)
    (δ : ℝ) (hd : 0 < δ) (hd1 : δ ≤ 1/4) (ht : 0 < ϑ₀) (hm : 1 ≤ 3*κ^2*(l:ℝ)^2)
    (hs : cLine b * (κ^2 / ϑ₀ + κ + 1 / (l:ℝ)) ≤ δ/16)
    (hcov : ∀ I, ValidCell l I → RegCell (8 * b + 4) l v Y ω κ I →
      ((cross l v I a \ fluxLines b l K ϑ₀ v ω a I).card : ℝ) ≤ θ * ((cross l v I a).card : ℝ)) :
    let g := F Y
    let s := rowNext (L := L) (l := l) hN
    let B_f : ℝ := ϑ₀ * (l : ℝ) + 72
    1 / (η * (l : ℝ)) * ∑ k : Fin (num l L), ∑ j : Fin (num l L),
      ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j ∩ SRow b l K ϑ₀ κ v Y ω a k (s j),
        ‖ρRow b l K ϑ₀ κ v Y g ω a hN k j t‖ ^ 2 ≤
    1 / (η * (l : ℝ)) * (
      4 * (endFlipMaj l K v Y g a B_f (posInR (L := L) b l a) ω + endFlipMaj l K v Y g a B_f (posInL b) ω) +
      20 * (∑ s : T2 L, singWallAt b κ l v Y g a s ω + 2 * errDip l v Y g a ω +
        2 * broadShift κ l (2 * b + 2) v Y g a ω +
        2 * (4 * (b : ℝ) + 3) * ∑ i ∈ range (4 * b + 3),
          if i = 2 * b + 2 then 0 else freeShiftPos l (4 * b + 4 - i) v Y g a (crossFreePos (L := L) b l a i) ω) +
      24 * κ ^ 2 * (8 * endAmplMaj l K v Y g a (ϑ₀ * (l : ℝ)) (posR (L := L) l a) ω +
        16 / (l : ℝ) ^ 2 * pairPos l v Y g a (posR (L := L) l a) ω +
        2 / (l : ℝ) ^ 2 * pairPos l v Y g a (posPreR (L := L) b l a) ω) +
      24 / (l : ℝ) ^ 2 * noisePos l v Y g a (posPreR (L := L) b l a) ω +
      36 * (2 / (l : ℝ) ^ 2 * noisePos l v Y g a posL ω +
        calmNoiseBondSum l v Y g a ω +
        ∑ z : T2 L, noiseStepAt b l v Y g a ω z)) := by
  intro g s B_f
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hall := sum_le_sum fun k (_ : k ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) =>
    flux_T5_per_wall v Y g ω a hb hl hbl hL hK1 hK2 hκ hκ8 hθ hN hcov k j
  simp only [sum_add_distrib, ← mul_sum] at hall
  have hre_ef : ∀ k, ∑ j : Fin (num l L), ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k (s j),
      (if RegCell (8 * b + 4) l v Y ω κ (rowCell (L := L) l a k (s j)) then
        ‖Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k (s j) t)) K
            (fun p => meanM l v Y g ω a (onLine l v a (rowStart l v a k (s j) t) p))
            (posInL b (rowCell (L := L) l a k (s j) a).val) -
          meanM l v Y g ω a (sh a (posInL b (rowCell (L := L) l a k (s j) a).val) (rowStart l v a k (s j) t))‖ ^ 2 else 0) =
      ∑ j : Fin (num l L), ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j,
        (if RegCell (8 * b + 4) l v Y ω κ (rowCell (L := L) l a k j) then
          ‖Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K
              (fun p => meanM l v Y g ω a (onLine l v a (rowStart l v a k j t) p))
              (posInL b (rowCell (L := L) l a k j a).val) -
            meanM l v Y g ω a (sh a (posInL b (rowCell (L := L) l a k j a).val) (rowStart l v a k j t))‖ ^ 2 else 0) :=
    fun k => Equiv.sum_comp s fun j => ∑ t ∈ SRow b l K ϑ₀ κ v Y ω a k j,
        (if RegCell (8 * b + 4) l v Y ω κ (rowCell (L := L) l a k j) then
          ‖Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) (rowStart l v a k j t)) K
              (fun p => meanM l v Y g ω a (onLine l v a (rowStart l v a k j t) p))
              (posInL b (rowCell (L := L) l a k j a).val) -
            meanM l v Y g ω a (sh a (posInL b (rowCell (L := L) l a k j a).val) (rowStart l v a k j t))‖ ^ 2 else 0)
  have hre_cell : ∀ (F : T2 L → ℝ) (k : Fin (num l L)),
      ∑ j : Fin (num l L), ∑ x ∈ fullCell l v (rowCell (L := L) l a k (s j)), F x =
      ∑ j : Fin (num l L), ∑ x ∈ fullCell l v (rowCell (L := L) l a k j), F x :=
    fun F k => Equiv.sum_comp s fun j => ∑ x ∈ fullCell l v (rowCell (L := L) l a k j), F x
  have hre_free : ∑ k : Fin (num l L), ∑ j : Fin (num l L), ∑ i ∈ range (4 * b + 3),
      (if i = 2 * b + 2 then 0 else
        ∑ x ∈ fullCell l v (if i < 2 * b + 2 then rowCell (L := L) l a k j else rowCell (L := L) l a k (s j)),
          if cellPos l v a x = crossFreePos (L := L) b l a i (cellIdx l v x a).val ∧
              ¬Flipped l v ω (sh a (4 * b + 4 - i) x) ∧
              freeBond l v (addFlip l v ω (sh a (4 * b + 4 - i) x)) a x then
            ‖amplAt l v Y g (addFlip l v ω (sh a (4 * b + 4 - i) x)) (x + ee a) -
              amplAt l v Y g (addFlip l v ω (sh a (4 * b + 4 - i) x)) x‖ ^ 2 else 0) =
      ∑ i ∈ range (4 * b + 3), if i = 2 * b + 2 then 0 else
        freeShiftPos l (4 * b + 4 - i) v Y g a (crossFreePos (L := L) b l a i) ω := by
    rw [← sum_product', sum_comm]
    refine sum_congr rfl fun i _ => ?_
    by_cases hik : i = 2 * b + 2
    · simp [hik]
    simp only [ite_eq_right hik, sum_product]
    by_cases hilt : i < 2 * b + 2
    · simp only [ite_eq_left hilt]
      exact (sum_cellIdx_eq_rowCell (l := l) (by omega) (by omega) v a _).symm
    · simp only [ite_eq_right hilt]
      simp_rw [hre_cell]
      exact (sum_cellIdx_eq_rowCell (l := l) (by omega) (by omega) v a _).symm
  dsimp only [s] at hre_ef hre_cell hre_free
  simp only [hre_ef, hre_cell] at hall
  simp only [hre_free, sum_endAmplCell (l := l) (L := L) (by omega) (by omega),
    ← sum_cellIdx_eq_rowCell (l := l) (by omega) (by omega) v a] at hall
  have befR := rowPartEnd (K := K) (ϑ₀ := ϑ₀) v Y F ω a hb hd hd1 hl hbl hL hK1 hK2 hκ hκ8 ht hm hs (posInR (L := L) b l a) (fun _ _ => Or.inr rfl)
  have befL := rowPartEnd (K := K) (ϑ₀ := ϑ₀) v Y F ω a hb hd hd1 hl hbl hL hK1 hK2 hκ hκ8 ht hm hs (posInL b) (fun _ _ => Or.inl rfl)
  have he_dip : (∑ x : T2 L, dipAt l v Y g a ω x) + (∑ x : T2 L, dipAt l v Y g a ω x) =
      2 * errDip l v Y g a ω := by unfold errDip dipAt; ring
  rw [he_dip] at hall
  refine hall.trans ?_
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add befR befL) (by norm_num)) le_rfl)
    le_rfl) le_rfl) le_rfl



omit [Mesh] in
theorem row_rem_verified : RowRemEstimate := by
  intro _ L _ b l K κ t δ v Y F ω a hb hd hd1 hl hbl hL hK hK' hk hk1 ht hm hs
  let θ := cLine b * (κ^2/t + κ + 1/(l:ℝ))
  have ht' : θ ≤ 1/4 := hs.trans (by linarith)
  exact flux_T5_bound (η := δ/32) v Y F ω a hb hl hbl hL hK hK' hk hk1
    (by positivity) ht' (Mesh.pos l L (by omega) (by omega)) δ hd hd1 ht hm hs
    (fun I hI hr => fluxLines_card_bound (by omega) hl (by omega) (by omega)
      hK hK' hk (by linarith) ht hI hr)

end SquareTJ.Large31
