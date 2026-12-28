-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31EndLines
public import SquareTJ.Large31EndJump
public import SquareTJ.GainBroad
import Mathlib

/-!
# Target 3: Weak-bond bound for `gl31`, `gr31` (`SquareTJ.Large31EndWeak`)

Proves `end_weak_bound`: the weak-bond term of `coarse_line_bound` with `W = wildWall (8 * b + 4)`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Flex
open HubbardDoping.Spin HubbardPlane
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
  card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open scoped BigOperators Classical

section Algebra

/-- Shifting the mean from a finite set `A` to a subset `S ⊆ A` with `|A| ≤ 2 * |S|`. -/
lemma avg_sub_subset_sq {α : Type*} [DecidableEq α] {S A : Finset α}
    (hSA : S ⊆ A) (hS : 0 < S.card) (h2S : A.card ≤ 2 * S.card) (f : α → ℂ) (c : ℂ) :
    ‖(∑ s ∈ A, f s) / (A.card : ℂ) - (∑ s ∈ S, f s) / (S.card : ℂ)‖ ^ 2 ≤
      4 * (((A \ S).card : ℝ) / (A.card : ℝ) ^ 2) * ∑ s ∈ A, ‖f s - c‖ ^ 2 := by
  set g : α → ℂ := fun s => f s - c with hg
  have hA : 0 < A.card := lt_of_lt_of_le hS (Finset.card_le_card hSA)
  have hAR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA
  have hSR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  have hAC : (A.card : ℂ) ≠ 0 := by exact_mod_cast hAR.ne'
  have hSC : (S.card : ℂ) ≠ 0 := by exact_mod_cast hSR.ne'
  have hcard : (A \ S).card + S.card = A.card := Finset.card_sdiff_add_card_eq_card hSA
  have hcardC : ((A \ S).card : ℂ) + (S.card : ℂ) = (A.card : ℂ) := by exact_mod_cast hcard
  have hsum : ∑ s ∈ A, g s = (∑ s ∈ A \ S, g s) + ∑ s ∈ S, g s := (Finset.sum_sdiff hSA).symm
  have hshift : (∑ s ∈ A, f s) / (A.card : ℂ) - (∑ s ∈ S, f s) / (S.card : ℂ) =
      (∑ s ∈ A \ S, g s) / (A.card : ℂ) -
        (((A \ S).card : ℂ) / ((A.card : ℂ) * (S.card : ℂ))) * ∑ s ∈ S, g s := by
    have hA_eq : (∑ s ∈ A, g s) / (A.card : ℂ) = (∑ s ∈ A, f s) / (A.card : ℂ) - c := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div]
      rw [mul_div_cancel_left₀ _ hAC]
    have hS_eq : (∑ s ∈ S, g s) / (S.card : ℂ) = (∑ s ∈ S, f s) / (S.card : ℂ) - c := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div]
      rw [mul_div_cancel_left₀ _ hSC]
    have h1 : (∑ s ∈ A, f s) / (A.card : ℂ) - (∑ s ∈ S, f s) / (S.card : ℂ) =
        (∑ s ∈ A, g s) / (A.card : ℂ) - (∑ s ∈ S, g s) / (S.card : ℂ) := by
      rw [hA_eq, hS_eq]; ring
    rw [h1, hsum]
    have hdiff : ((A \ S).card : ℂ) = (A.card : ℂ) - (S.card : ℂ) := eq_sub_of_add_eq hcardC
    rw [hdiff]
    field_simp
    ring
  rw [hshift]
  have h2 : ∀ u v : ℂ, ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    intro u v
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
    linarith [sq_nonneg (‖u‖ - ‖v‖)]
  refine (h2 _ _).trans ?_
  have hterm1 : ‖(∑ s ∈ A \ S, g s) / (A.card : ℂ)‖ ^ 2 ≤
      (((A \ S).card : ℝ) / (A.card : ℝ) ^ 2) * ∑ s ∈ A \ S, ‖g s‖ ^ 2 := by
    rw [norm_div, Complex.norm_natCast, div_pow]
    have hcs : ‖∑ s ∈ A \ S, g s‖ ^ 2 ≤ ((A \ S).card : ℝ) * ∑ s ∈ A \ S, ‖g s‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans _root_.sq_sum_le_card_mul_sum_sq
    calc ‖∑ s ∈ A \ S, g s‖ ^ 2 / (A.card : ℝ) ^ 2
        ≤ (((A \ S).card : ℝ) * ∑ s ∈ A \ S, ‖g s‖ ^ 2) / (A.card : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hcs (by positivity)
      _ = (((A \ S).card : ℝ) / (A.card : ℝ) ^ 2) * ∑ s ∈ A \ S, ‖g s‖ ^ 2 := by ring
  have hterm2 : ‖(((A \ S).card : ℂ) / ((A.card : ℂ) * (S.card : ℂ))) * ∑ s ∈ S, g s‖ ^ 2 ≤
      2 * (((A \ S).card : ℝ) / (A.card : ℝ) ^ 2) * ∑ s ∈ S, ‖g s‖ ^ 2 := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
      Complex.norm_natCast, mul_pow, div_pow, mul_pow]
    have hcs : ‖∑ s ∈ S, g s‖ ^ 2 ≤ (S.card : ℝ) * ∑ s ∈ S, ‖g s‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans _root_.sq_sum_le_card_mul_sum_sq
    have hratio : ((A \ S).card : ℝ) ≤ 2 * (S.card : ℝ) := by
      have : (A \ S).card ≤ A.card := Finset.card_le_card Finset.sdiff_subset
      exact_mod_cast (this.trans h2S)
    have hcoef : ((A \ S).card : ℝ) ^ 2 / ((A.card : ℝ) ^ 2 * (S.card : ℝ) ^ 2) * (S.card : ℝ) ≤
        2 * (((A \ S).card : ℝ) / (A.card : ℝ) ^ 2) := by
      have h1 : ((A \ S).card : ℝ) ^ 2 / ((A.card : ℝ) ^ 2 * (S.card : ℝ) ^ 2) * (S.card : ℝ) =
          (((A \ S).card : ℝ) / (S.card : ℝ)) * (((A \ S).card : ℝ) / (A.card : ℝ) ^ 2) := by
        field_simp
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ hSR]; linarith
    calc ((A \ S).card : ℝ) ^ 2 / ((A.card : ℝ) ^ 2 * (S.card : ℝ) ^ 2) * ‖∑ s ∈ S, g s‖ ^ 2
        ≤ ((A \ S).card : ℝ) ^ 2 / ((A.card : ℝ) ^ 2 * (S.card : ℝ) ^ 2) * ((S.card : ℝ) * ∑ s ∈ S, ‖g s‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (((A \ S).card : ℝ) ^ 2 / ((A.card : ℝ) ^ 2 * (S.card : ℝ) ^ 2) * (S.card : ℝ)) * ∑ s ∈ S, ‖g s‖ ^ 2 := by ring
      _ ≤ 2 * (((A \ S).card : ℝ) / (A.card : ℝ) ^ 2) * ∑ s ∈ S, ‖g s‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsum_sq : (∑ s ∈ A \ S, ‖g s‖ ^ 2) + ∑ s ∈ S, ‖g s‖ ^ 2 = ∑ s ∈ A, ‖g s‖ ^ 2 :=
    Finset.sum_sdiff hSA
  have h1 := mul_le_mul_of_nonneg_left hterm1 (by norm_num : (0 : ℝ) ≤ 2)
  have h2' := mul_le_mul_of_nonneg_left hterm2 (by norm_num : (0 : ℝ) ≤ 2)
  have hnn : 0 ≤ (((A \ S).card : ℝ) / (A.card : ℝ) ^ 2) * ∑ s ∈ A \ S, ‖g s‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h4 : 4 * (((A \ S).card : ℝ) / (A.card : ℝ) ^ 2) * ∑ s ∈ A, ‖g s‖ ^ 2 =
      4 * (((A \ S).card : ℝ) / (A.card : ℝ) ^ 2) * ∑ s ∈ A \ S, ‖g s‖ ^ 2 +
      4 * (((A \ S).card : ℝ) / (A.card : ℝ) ^ 2) * ∑ s ∈ S, ‖g s‖ ^ 2 := by
    rw [← hsum_sq, mul_add]
  linarith [h1, h2', h4, hnn]

private lemma norm_add3_sq_le (u v w : ℂ) :
    ‖u + v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have h1 : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ :=
    (norm_add_le (u + v) w).trans (add_le_add (norm_add_le u v) le_rfl)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  linarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖u‖ - ‖w‖), sq_nonneg (‖v‖ - ‖w‖)]

private lemma norm_add2_sq_le (u v : ℂ) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  linarith [sq_nonneg (‖u‖ - ‖v‖)]

end Algebra

section WallBound

variable [Mesh] {L : ℕ} [NeZero L]

private lemma sh_lenA_mem_cross {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v I : T2 L) (a : Fin 2)
    (hI : ValidCell l I) {s : T2 L} (hs : s ∈ cross l v I a) :
    sh a (lenA l I a) s ∈ cross l v (nxtCell l I a) a := by
  have hlenB : 0 < lenB l I a := by
    have := (len_bounds l hl (by omega) I a hI).2.2.1; omega
  have hpos := pos_second l hl hL v I a hI s hs 0 hlenB
  simp only [add_zero] at hpos
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos.1, hpos.2⟩

private lemma sh_lenA_card_cross {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v I : T2 L) (a : Fin 2)
    (hI : ValidCell l I) :
    (cross l v (nxtCell l I a) a).card = (cross l v I a).card := by
  have hI' : ValidCell l (nxtCell l I a) := valid_nxt l hl (by omega) I a hI
  have hc1 := (card_cross l hl hL v I a hI).2.2.2
  have hc2 := (card_cross l hl hL v (nxtCell l I a) a hI').2.2.1
  have hpos : 0 < lenB l I a := by
    have := (len_bounds l hl (by omega) I a hI).2.2.1; omega
  have heq : lenB l I a * (cross l v (nxtCell l I a) a).card = lenB l I a * (cross l v I a).card :=
    hc2.symm.trans hc1
  exact Nat.mul_left_cancel hpos heq

private lemma sh_lenA_image_cross {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v I : T2 L) (a : Fin 2)
    (hI : ValidCell l I) :
    (cross l v I a).image (sh a (lenA l I a)) = cross l v (nxtCell l I a) a := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    exact sh_lenA_mem_cross hl hL v I a hI hs
  · have hinj : Function.Injective (sh a (lenA l I a)) := fun s₁ s₂ h =>
      add_right_cancel (b := (Pi.single a (lenA l I a : ZMod L) : T2 L)) h
    rw [Finset.card_image_of_injective _ hinj, sh_lenA_card_cross hl hL v I a hI]

/-- Grouping the weak-bond sum by wall `(I, nxtCell l I a)`. -/
private lemma sum_weakB_eq {b l K : ℕ} {ϑ₀ κ : ℝ} {v : T2 L} {Y : Finset (T2 L)}
    {g : T2 L → Cfg (T2 L) → ℂ} {ω : T2 L → Label (T2 L)} {a : Fin 2}
    (hl : 5 ≤ l) (hL : 2 * l ≤ L) :
    ∑ x : T2 L, (if WeakB κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω) a x then
      ‖gl31 b l K ϑ₀ κ v Y g ω a (cellIdx l v (x + ee a)) -
        bondPhase l v ω a x * gr31 b l K ϑ₀ κ v Y g ω a (cellIdx l v x)‖ ^ 2 else 0) =
    ∑ I : T2 L, if ValidCell l I ∧ WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω) I (nxtCell l I a) then
      ((cross l v I a).card : ℝ) *
        ‖gl31 b l K ϑ₀ κ v Y g ω a (nxtCell l I a) -
          wallPhase (dirVec (ω I).1) (dirVec (ω (nxtCell l I a)).1) * gr31 b l K ϑ₀ κ v Y g ω a I‖ ^ 2 else 0 := by
  have hl1 : 1 ≤ l := by omega
  have hfiber : ∀ F : T2 L → ℝ, ∑ x : T2 L, F x = ∑ I : T2 L, ∑ x : T2 L, if cellIdx l v x = I then F x else 0 := by
    intro F
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite_eq]; simp
  rw [hfiber]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : ValidCell l I
  · rw [sum_first l hl1 hL v I a hI]
    have hlen : 5 ≤ lenA l I a := hl.trans (len_bounds l hl1 (by omega) I a hI).1
    have hline : ∀ s ∈ cross l v I a,
        ∑ i ∈ Finset.range (lenA l I a),
          (if WeakB κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω) a (sh a i s) then
            ‖gl31 b l K ϑ₀ κ v Y g ω a (cellIdx l v (sh a i s + ee a)) -
              bondPhase l v ω a (sh a i s) * gr31 b l K ϑ₀ κ v Y g ω a (cellIdx l v (sh a i s))‖ ^ 2 else 0) =
        if WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω) I (nxtCell l I a) then
          ‖gl31 b l K ϑ₀ κ v Y g ω a (nxtCell l I a) -
            wallPhase (dirVec (ω I).1) (dirVec (ω (nxtCell l I a)).1) * gr31 b l K ϑ₀ κ v Y g ω a I‖ ^ 2 else 0 := by
      intro s hs
      rw [Finset.sum_eq_single (lenA l I a - 1)]
      · obtain ⟨hidx, hpos⟩ := pos_first l hl1 hL v I a hI s hs (lenA l I a - 1) (by omega)
        rcases cell_step l hl1 hL v a (sh a (lenA l I a - 1) s) with ⟨hc, hp⟩ | ⟨hc, -, -, hnxt, -⟩
        · have hlt' := cellPos_lt l hl1 (by omega) v (sh a (lenA l I a - 1) s + ee a) a
          rw [← hc, hp, hidx, hpos] at hlt'
          unfold lenA at hlt' ⊢; omega
        · rw [hidx] at hnxt
          have hbp : bondPhase l v ω a (sh a (lenA l I a - 1) s) =
              wallPhase (dirVec (ω I).1) (dirVec (ω (nxtCell l I a)).1) := by
            unfold bondPhase; rw [ite_eq_right hc, hidx, hnxt]
          have hwb : WeakB κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω) a (sh a (lenA l I a - 1) s) ↔
              WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω) I (nxtCell l I a) := by
            unfold WeakB Flipped noFlip
            rw [hidx, hnxt] at hc ⊢
            simp [hc]
          rw [hidx, hnxt, hbp]
          by_cases hw : WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω) I (nxtCell l I a)
          · rw [ite_eq_left (hwb.mpr hw), ite_eq_left hw]
          · rw [ite_eq_right (mt hwb.mp hw), ite_eq_right hw]
      · intro i hi hne
        have hilt : i < lenA l I a := Finset.mem_range.mp hi
        obtain ⟨hidx, hpos⟩ := pos_first l hl1 hL v I a hI s hs i hilt
        rcases cell_step l hl1 hL v a (sh a i s) with ⟨hc, -⟩ | ⟨-, hp, -, -, -⟩
        · exact ite_eq_right fun hw => hw.1 hc
        · rw [hidx, hpos] at hp; unfold lenA at hne hilt; omega
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [Finset.sum_congr rfl hline, Finset.sum_const, nsmul_eq_mul]
    by_cases hw : WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω) I (nxtCell l I a)
    · rw [ite_eq_left hw, ite_eq_left ⟨hI, hw⟩]
    · rw [ite_eq_right hw, ite_eq_right fun h => hw h.2, mul_zero]
  · rw [ite_eq_right fun h => hI h.1]
    refine Finset.sum_eq_zero fun x _ => ?_
    exact ite_eq_right fun (hx : cellIdx l v x = I) => hI (hx ▸ valid_cellIdx l hl1 (by omega) v x)

set_option maxHeartbeats 600000 in
/-- Pointwise bound on one weak wall `(I, nxtCell l I a)`. -/
private lemma one_weakWall_bound {b l K : ℕ} {ϑ₀ κ : ℝ} {v I : T2 L} {Y : Finset (T2 L)}
    {g : T2 L → Cfg (T2 L) → ℂ} {ω : T2 L → Label (T2 L)} {a : Fin 2}
    (hl : 5 ≤ l) (hL : 2 * l ≤ L) (hK1 : 4 * l ≤ 2 ^ K) (hK2 : 2 ^ K ≤ 16 * l)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 4) (hϑ : 0 < ϑ₀)
    (hsmall : C_line b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ)) ≤ 1 / 4)
    (hI : ValidCell l I)
    (hw : WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω) I (nxtCell l I a)) :
    let I' := nxtCell l I a
    let θ' := C_line b * (κ ^ 2 / ϑ₀ + κ)
    ((cross l v I a).card : ℝ) *
      ‖gl31 b l K ϑ₀ κ v Y g ω a I' -
        wallPhase (dirVec (ω I).1) (dirVec (ω I').1) * gr31 b l K ϑ₀ κ v Y g ω a I‖ ^ 2 ≤
    18 * (∑ x ∈ fullCell l v I, broadE κ l v Y g ω a x) +
    30 * (∑ t ∈ goodLines b l K ϑ₀ v ω a I',
      ‖uFill31 b l K v Y g ω a t (endPos l v a false t) -
        amplAt l v Y g ω (Ln.stp a t (endPos l v a false t))‖ ^ 2) +
    30 * (∑ s ∈ goodLines b l K ϑ₀ v ω a I,
      ‖uFill31 b l K v Y g ω a s (endPos l v a true s) -
        amplAt l v Y g ω (Ln.stp a s (endPos l v a true s))‖ ^ 2) +
    48 * θ' * (∑ t ∈ goodLines b l K ϑ₀ v ω a I',
      ‖amplAt l v Y g ω (Ln.stp a t (endPos l v a false t)) - cellAvg31 l v Y g ω I'‖ ^ 2) +
    48 * θ' * (∑ s ∈ goodLines b l K ϑ₀ v ω a I,
      ‖amplAt l v Y g ω (Ln.stp a s (endPos l v a true s)) - cellAvg31 l v Y g ω I‖ ^ 2) := by
  intro I' θ'
  have hl1 : 1 ≤ l := by omega
  have hI' : ValidCell l I' := valid_nxt l hl1 (by omega) I a hI
  obtain ⟨-, hbl⟩ := l_ge_of_small hl hκ hϑ hsmall
  obtain ⟨hregI, hregI', hang⟩ := regCell_of_weakWall_wildWall hl1 (by omega) hI hI' hw
  set θ := C_line b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ)) with hθ
  have hθ'_le : θ' ≤ θ := by
    have := C_line_pos b
    have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
    have : 0 ≤ C_line b * (1 / (l : ℝ)) := by positivity
    dsimp only [θ', θ]; linarith
  have hθ'_nn : 0 ≤ θ' := by have := C_line_pos b; positivity
  set A := goodLines b l K ϑ₀ v ω a I with hA
  set A' := goodLines b l K ϑ₀ v ω a I' with hA'
  set shI : T2 L → T2 L := sh a (lenA l I a) with hshI
  have hshI_inj : Function.Injective shI := fun s₁ s₂ h => add_right_cancel h
  set S := A.filter fun s => shI s ∈ A' with hS
  set S' := S.image shI with hS'
  have hSA : S ⊆ A := Finset.filter_subset _ _
  have hS'A' : S' ⊆ A' := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_filter.mp hs).2
  have hScard : S'.card = S.card := Finset.card_image_of_injective S hshI_inj
  have hcross_eq : (cross l v I' a).card = (cross l v I a).card := sh_lenA_card_cross hl1 hL v I a hI
  have hcross_pos : (5 : ℝ) ≤ ((cross l v I a).card : ℝ) := by
    exact_mod_cast (hl.trans (card_cross l hl1 hL v I a hI).1)
  have hA_low : (3 / 4 : ℝ) * ((cross l v I a).card : ℝ) ≤ (A.card : ℝ) := by
    have := goodLines_card_lower (b := b) (K := K) (ϑ₀ := ϑ₀) a hl hL hK1 hK2 hκ hϑ hI hregI
    nlinarith
  have hA'_low : (3 / 4 : ℝ) * ((cross l v I a).card : ℝ) ≤ (A'.card : ℝ) := by
    have := goodLines_card_lower (b := b) (K := K) (ϑ₀ := ϑ₀) a hl hL hK1 hK2 hκ hϑ hI' hregI'
    rw [hcross_eq] at this
    nlinarith
  have hAne : A.Nonempty := goodLines_nonempty (b := b) (K := K) (ϑ₀ := ϑ₀) a hl hL hK1 hK2 hκ hϑ
    (by linarith) hI hregI
  have hA'ne : A'.Nonempty := goodLines_nonempty (b := b) (K := K) (ϑ₀ := ϑ₀) a hl hL hK1 hK2 hκ hϑ
    (by linarith) hI' hregI'
  -- Bound `|A \ S|` and `|A' \ S'|` by `θ' * |cross I|` (no `1 / l` term!)
  have hAS_le : ((A \ S).card : ℝ) ≤ θ' * ((cross l v I a).card : ℝ) := by
    have hsub : (A \ S).image shI ⊆
        (cross l v I' a).filter fun t => transGood b l v a t ∧ ¬GoodLine31 b l K ϑ₀ v ω a t := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hsA, hsS⟩ := Finset.mem_sdiff.mp hs
      obtain ⟨hscross, hgood⟩ := Finset.mem_filter.mp hsA
      have hsh_cross : shI s ∈ cross l v I' a := sh_lenA_mem_cross hl1 hL v I a hI hscross
      have htr : transGood b l v a (shI s) := (transGood_sh_lenA hl1 hL v I a hI hscross).mpr hgood.1
      have hng : ¬GoodLine31 b l K ϑ₀ v ω a (shI s) := fun hg =>
        hsS (Finset.mem_filter.mpr ⟨hsA, Finset.mem_filter.mpr ⟨hsh_cross, hg⟩⟩)
      exact Finset.mem_filter.mpr ⟨hsh_cross, htr, hng⟩
    have hcard_le : (A \ S).card ≤
        ((cross l v I' a).filter fun t => transGood b l v a t ∧ ¬GoodLine31 b l K ϑ₀ v ω a t).card := by
      rw [← Finset.card_image_of_injective (A \ S) hshI_inj]
      exact Finset.card_le_card hsub
    have hR : ((A \ S).card : ℝ) ≤
        (((cross l v I' a).filter fun t => transGood b l v a t ∧ ¬GoodLine31 b l K ϑ₀ v ω a t).card : ℝ) := by
      exact_mod_cast hcard_le
    refine hR.trans ?_
    have hnt := nonTrans_bad_card_le (b := b) (K := K) (ϑ₀ := ϑ₀) a hl hL hbl hK1 hK2 hκ hϑ hI' hregI'
    rwa [hcross_eq] at hnt
  have hA'S'_le : ((A' \ S').card : ℝ) ≤ θ' * ((cross l v I a).card : ℝ) := by
    have hsub : A' \ S' ⊆
        ((cross l v I a).filter fun s => transGood b l v a s ∧ ¬GoodLine31 b l K ϑ₀ v ω a s).image shI := by
      intro t ht
      obtain ⟨htA', htS'⟩ := Finset.mem_sdiff.mp ht
      obtain ⟨htcross, hgood'⟩ := Finset.mem_filter.mp htA'
      rw [← sh_lenA_image_cross hl1 hL v I a hI] at htcross
      obtain ⟨s, hscross, rfl⟩ := Finset.mem_image.mp htcross
      have htr : transGood b l v a s := (transGood_sh_lenA hl1 hL v I a hI hscross).mp hgood'.1
      have hng : ¬GoodLine31 b l K ϑ₀ v ω a s := fun hg =>
        htS' (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hscross, hg⟩, htA'⟩, rfl⟩)
      exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hscross, htr, hng⟩, rfl⟩
    have hcard_le : (A' \ S').card ≤
        ((cross l v I a).filter fun s => transGood b l v a s ∧ ¬GoodLine31 b l K ϑ₀ v ω a s).card := by
      refine (Finset.card_le_card hsub).trans Finset.card_image_le
    have hR : ((A' \ S').card : ℝ) ≤
        (((cross l v I a).filter fun s => transGood b l v a s ∧ ¬GoodLine31 b l K ϑ₀ v ω a s).card : ℝ) := by
      exact_mod_cast hcard_le
    exact hR.trans (nonTrans_bad_card_le (b := b) (K := K) (ϑ₀ := ϑ₀) a hl hL hbl hK1 hK2 hκ hϑ hI hregI)
  -- `|S| ≥ (1/2) * |cross I|`, so `S.card > 0`, `A.card ≤ 2 * S.card`, `A'.card ≤ 2 * S'.card`
  have hS_low : (1 / 2 : ℝ) * ((cross l v I a).card : ℝ) ≤ (S.card : ℝ) := by
    have hadd : ((A \ S).card : ℝ) + (S.card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hSA
    nlinarith
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by linarith
  have hSpos : 0 < S.card := by exact_mod_cast hSposR
  have hS'pos : 0 < S'.card := by rw [hScard]; exact hSpos
  have hA2S : A.card ≤ 2 * S.card := by
    have hA_le : (A.card : ℝ) ≤ ((cross l v I a).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have : (A.card : ℝ) ≤ 2 * (S.card : ℝ) := by linarith
    exact_mod_cast this
  have hA'2S' : A'.card ≤ 2 * S'.card := by
    have hA'_le : (A'.card : ℝ) ≤ ((cross l v I a).card : ℝ) := by
      rw [← hcross_eq]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have : (A'.card : ℝ) ≤ 2 * (S'.card : ℝ) := by rw [hScard]; linarith
    exact_mod_cast this
  -- Split `gl31 I' - φ * gr31 I = T₁ + T₂ + T₃`
  set φ : ℂ := wallPhase (dirVec (ω I).1) (dirVec (ω I').1) with hφ
  have hφ_unit : ‖φ‖ = 1 := Ln.wallPhase_unit _ _
  let fL (t : T2 L) : ℂ := uFill31 b l K v Y g ω a t 0
  let fR (s : T2 L) : ℂ := uFill31 b l K v Y g ω a s (lenS l v a s - 1)
  have hgl_eq : gl31 b l K ϑ₀ κ v Y g ω a I' = (∑ t ∈ A', fL t) / (A'.card : ℂ) := by
    unfold gl31; rw [ite_eq_left ⟨hregI', hA'ne⟩]
  have hgr_eq : gr31 b l K ϑ₀ κ v Y g ω a I = (∑ s ∈ A, fR s) / (A.card : ℂ) := by
    unfold gr31; rw [ite_eq_left ⟨hregI, hAne⟩]
  set T₁ : ℂ := (∑ t ∈ A', fL t) / (A'.card : ℂ) - (∑ t ∈ S', fL t) / (S'.card : ℂ)
  set T₂ : ℂ := (∑ t ∈ S', fL t) / (S'.card : ℂ) - φ * ((∑ s ∈ S, fR s) / (S.card : ℂ))
  set T₃ : ℂ := φ * ((∑ s ∈ S, fR s) / (S.card : ℂ) - (∑ s ∈ A, fR s) / (A.card : ℂ))
  have hsplit_eq : gl31 b l K ϑ₀ κ v Y g ω a I' - φ * gr31 b l K ϑ₀ κ v Y g ω a I = T₁ + T₂ + T₃ := by
    rw [hgl_eq, hgr_eq]; dsimp only [T₁, T₂, T₃]; ring
  rw [hsplit_eq]
  have h3 := norm_add3_sq_le T₁ T₂ T₃
  -- Bound `|cross I| * ‖T₁‖²`
  have hT1 : ((cross l v I a).card : ℝ) * ‖T₁‖ ^ 2 ≤
      16 * θ' * (∑ t ∈ A', ‖uFill31 b l K v Y g ω a t (endPos l v a false t) -
        amplAt l v Y g ω (Ln.stp a t (endPos l v a false t))‖ ^ 2) +
      16 * θ' * (∑ t ∈ A', ‖amplAt l v Y g ω (Ln.stp a t (endPos l v a false t)) -
        cellAvg31 l v Y g ω I'‖ ^ 2) := by
    have havg := avg_sub_subset_sq hS'A' hS'pos hA'2S' fL (cellAvg31 l v Y g ω I')
    have hcoef : ((cross l v I a).card : ℝ) * (4 * (((A' \ S').card : ℝ) / (A'.card : ℝ) ^ 2)) ≤ 8 * θ' := by
      have hA'pos : (0 : ℝ) < (A'.card : ℝ) := by linarith
      have h1 : ((A' \ S').card : ℝ) / (A'.card : ℝ) ^ 2 ≤
          (θ' * ((cross l v I a).card : ℝ)) / ((3 / 4 : ℝ) * ((cross l v I a).card : ℝ)) ^ 2 := by
        refine div_le_div₀ (by positivity) hA'S'_le (by positivity) ?_
        exact pow_le_pow_left₀ (by positivity) hA'_low 2
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4))
        (Nat.cast_nonneg (cross l v I a).card)
      have hne : ((cross l v I a).card : ℝ) ≠ 0 := by linarith
      have h3' : ((cross l v I a).card : ℝ) * (4 * ((θ' * ((cross l v I a).card : ℝ)) /
          ((3 / 4 : ℝ) * ((cross l v I a).card : ℝ)) ^ 2)) = (64 / 9 : ℝ) * θ' := by
        field_simp; ring
      linarith
    have hsum_split : ∑ t ∈ A', ‖fL t - cellAvg31 l v Y g ω I'‖ ^ 2 ≤
        2 * (∑ t ∈ A', ‖uFill31 b l K v Y g ω a t (endPos l v a false t) -
          amplAt l v Y g ω (Ln.stp a t (endPos l v a false t))‖ ^ 2) +
        2 * (∑ t ∈ A', ‖amplAt l v Y g ω (Ln.stp a t (endPos l v a false t)) -
          cellAvg31 l v Y g ω I'‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ => ?_
      have he : fL t - cellAvg31 l v Y g ω I' =
          (uFill31 b l K v Y g ω a t (endPos l v a false t) -
            amplAt l v Y g ω (Ln.stp a t (endPos l v a false t))) +
          (amplAt l v Y g ω (Ln.stp a t (endPos l v a false t)) - cellAvg31 l v Y g ω I') := by
        simp [fL, endPos]
      rw [he]
      exact norm_add2_sq_le _ _
    have h1 := mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg (cross l v I a).card)
    have h2 : ((cross l v I a).card : ℝ) * ‖T₁‖ ^ 2 ≤
        8 * θ' * ∑ t ∈ A', ‖fL t - cellAvg31 l v Y g ω I'‖ ^ 2 := by
      calc ((cross l v I a).card : ℝ) * ‖T₁‖ ^ 2
          ≤ ((cross l v I a).card : ℝ) * (4 * (((A' \ S').card : ℝ) / (A'.card : ℝ) ^ 2)) *
              ∑ t ∈ A', ‖fL t - cellAvg31 l v Y g ω I'‖ ^ 2 := by
            linarith
        _ ≤ 8 * θ' * ∑ t ∈ A', ‖fL t - cellAvg31 l v Y g ω I'‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h3' := h2.trans (mul_le_mul_of_nonneg_left hsum_split (by positivity))
    linarith
  -- Bound `|cross I| * ‖T₃‖²`
  have hT3 : ((cross l v I a).card : ℝ) * ‖T₃‖ ^ 2 ≤
      16 * θ' * (∑ s ∈ A, ‖uFill31 b l K v Y g ω a s (endPos l v a true s) -
        amplAt l v Y g ω (Ln.stp a s (endPos l v a true s))‖ ^ 2) +
      16 * θ' * (∑ s ∈ A, ‖amplAt l v Y g ω (Ln.stp a s (endPos l v a true s)) -
        cellAvg31 l v Y g ω I‖ ^ 2) := by
    have hT3_norm : ‖T₃‖ = ‖(∑ s ∈ A, fR s) / (A.card : ℂ) - (∑ s ∈ S, fR s) / (S.card : ℂ)‖ := by
      dsimp only [T₃]; rw [norm_mul, hφ_unit, one_mul, norm_sub_rev]
    rw [hT3_norm]
    have havg := avg_sub_subset_sq hSA hSpos hA2S fR (cellAvg31 l v Y g ω I)
    have hcoef : ((cross l v I a).card : ℝ) * (4 * (((A \ S).card : ℝ) / (A.card : ℝ) ^ 2)) ≤ 8 * θ' := by
      have h1 : ((A \ S).card : ℝ) / (A.card : ℝ) ^ 2 ≤
          (θ' * ((cross l v I a).card : ℝ)) / ((3 / 4 : ℝ) * ((cross l v I a).card : ℝ)) ^ 2 := by
        refine div_le_div₀ (by positivity) hAS_le (by positivity) ?_
        exact pow_le_pow_left₀ (by positivity) hA_low 2
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4))
        (Nat.cast_nonneg (cross l v I a).card)
      have hne : ((cross l v I a).card : ℝ) ≠ 0 := by linarith
      have h3' : ((cross l v I a).card : ℝ) * (4 * ((θ' * ((cross l v I a).card : ℝ)) /
          ((3 / 4 : ℝ) * ((cross l v I a).card : ℝ)) ^ 2)) = (64 / 9 : ℝ) * θ' := by
        field_simp; ring
      linarith
    have hsum_split : ∑ s ∈ A, ‖fR s - cellAvg31 l v Y g ω I‖ ^ 2 ≤
        2 * (∑ s ∈ A, ‖uFill31 b l K v Y g ω a s (endPos l v a true s) -
          amplAt l v Y g ω (Ln.stp a s (endPos l v a true s))‖ ^ 2) +
        2 * (∑ s ∈ A, ‖amplAt l v Y g ω (Ln.stp a s (endPos l v a true s)) -
          cellAvg31 l v Y g ω I‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      have he : fR s - cellAvg31 l v Y g ω I =
          (uFill31 b l K v Y g ω a s (endPos l v a true s) -
            amplAt l v Y g ω (Ln.stp a s (endPos l v a true s))) +
          (amplAt l v Y g ω (Ln.stp a s (endPos l v a true s)) - cellAvg31 l v Y g ω I) := by
        simp [fR, endPos]
      rw [he]
      exact norm_add2_sq_le _ _
    have h1 := mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg (cross l v I a).card)
    have h2 : ((cross l v I a).card : ℝ) * ‖(∑ s ∈ A, fR s) / (A.card : ℂ) - (∑ s ∈ S, fR s) / (S.card : ℂ)‖ ^ 2 ≤
        8 * θ' * ∑ s ∈ A, ‖fR s - cellAvg31 l v Y g ω I‖ ^ 2 := by
      calc ((cross l v I a).card : ℝ) * _
          ≤ ((cross l v I a).card : ℝ) * (4 * (((A \ S).card : ℝ) / (A.card : ℝ) ^ 2)) *
              ∑ s ∈ A, ‖fR s - cellAvg31 l v Y g ω I‖ ^ 2 := by linarith
        _ ≤ 8 * θ' * ∑ s ∈ A, ‖fR s - cellAvg31 l v Y g ω I‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h3' := h2.trans (mul_le_mul_of_nonneg_left hsum_split (by positivity))
    linarith
  -- Bound `|cross I| * ‖T₂‖²`
  have hT2 : ((cross l v I a).card : ℝ) * ‖T₂‖ ^ 2 ≤
      6 * (∑ x ∈ fullCell l v I, broadE κ l v Y g ω a x) +
      6 * (∑ t ∈ A', ‖uFill31 b l K v Y g ω a t (endPos l v a false t) -
        amplAt l v Y g ω (Ln.stp a t (endPos l v a false t))‖ ^ 2) +
      6 * (∑ s ∈ A, ‖uFill31 b l K v Y g ω a s (endPos l v a true s) -
        amplAt l v Y g ω (Ln.stp a s (endPos l v a true s))‖ ^ 2) := by
    have hT2_eq : T₂ = (∑ s ∈ S, (fL (shI s) - φ * fR s)) / (S.card : ℂ) := by
      dsimp only [T₂]
      rw [hScard, Finset.sum_image (fun s₁ _ s₂ _ h => hshI_inj h),
        mul_div_assoc', ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hcs2 : ‖T₂‖ ^ 2 ≤ ((S.card : ℝ)⁻¹) * ∑ s ∈ S, ‖fL (shI s) - φ * fR s‖ ^ 2 := by
      rw [hT2_eq, norm_div, Complex.norm_natCast, div_pow]
      have h1 : ‖∑ s ∈ S, (fL (shI s) - φ * fR s)‖ ^ 2 ≤ (S.card : ℝ) * ∑ s ∈ S, ‖fL (shI s) - φ * fR s‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans _root_.sq_sum_le_card_mul_sum_sq
      calc ‖∑ s ∈ S, _‖ ^ 2 / (S.card : ℝ) ^ 2
          ≤ ((S.card : ℝ) * ∑ s ∈ S, _) / (S.card : ℝ) ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
        _ = ((S.card : ℝ)⁻¹) * ∑ s ∈ S, _ := by field_simp
    have hratio : ((cross l v I a).card : ℝ) * ((S.card : ℝ)⁻¹) ≤ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hSposR]; linarith
    have hstep : ((cross l v I a).card : ℝ) * ‖T₂‖ ^ 2 ≤ 2 * ∑ s ∈ S, ‖fL (shI s) - φ * fR s‖ ^ 2 := by
      calc ((cross l v I a).card : ℝ) * ‖T₂‖ ^ 2
          ≤ ((cross l v I a).card : ℝ) * ((S.card : ℝ)⁻¹) * ∑ s ∈ S, ‖fL (shI s) - φ * fR s‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_left hcs2 (Nat.cast_nonneg (cross l v I a).card)
            linarith
        _ ≤ 2 * ∑ s ∈ S, ‖fL (shI s) - φ * fR s‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hratio (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    -- Per-line split on `s ∈ S`
    have hlineS : ∀ s ∈ S, ‖fL (shI s) - φ * fR s‖ ^ 2 ≤
        3 * (broadE κ l v Y g ω a (Ln.stp a s (endPos l v a true s)) +
          ‖uFill31 b l K v Y g ω a (shI s) (endPos l v a false (shI s)) -
            amplAt l v Y g ω (Ln.stp a (shI s) (endPos l v a false (shI s)))‖ ^ 2 +
          ‖uFill31 b l K v Y g ω a s (endPos l v a true s) -
            amplAt l v Y g ω (Ln.stp a s (endPos l v a true s))‖ ^ 2) := by
      intro s hs
      obtain ⟨hsA, hsA'⟩ := Finset.mem_filter.mp hs
      obtain ⟨hscross, hgood⟩ := Finset.mem_filter.mp hsA
      obtain ⟨hsh_cross, hgood'⟩ := Finset.mem_filter.mp hsA'
      obtain ⟨hsI, hs0⟩ := (Finset.mem_filter.mp hscross).2
      have hlenS : lenS l v a s = lenA l I a := by unfold lenS lenA; rw [hsI]
      have hlen_ge : 5 ≤ lenA l I a := hl.trans (len_bounds l hl1 (by omega) I a hI).1
      set s_end := Ln.stp a s (endPos l v a true s) with hs_end
      have hs_end_step : s_end + ee a = shI s := by
        rw [hs_end, endPos, ite_eq_left rfl, hlenS]
        have : Ln.stp a s (lenA l I a - 1) + ee a = Ln.stp a s (lenA l I a - 1 + 1) := (Ln.stp_succ a s _).symm
        rw [this, Nat.sub_add_cancel (by omega : 1 ≤ lenA l I a)]; rfl
      have hsh_stp : Ln.stp a (shI s) (endPos l v a false (shI s)) = shI s := by
        simp [endPos, Ln.stp_zero]
      have hs_end_idx : cellIdx l v s_end = I := by
        have := (endSite_props hl1 hL v a true hs0).2.2.1
        exact this.trans hsI
      have hsh_idx : cellIdx l v (shI s) = I' := (Finset.mem_filter.mp hsh_cross).2.1
      have hne_cell : cellIdx l v s_end ≠ cellIdx l v (s_end + ee a) := by
        rw [hs_end_idx, hs_end_step, hsh_idx]; exact (nxt_ne l hl1 hL I a hI).symm
      have hbp : bondPhase l v ω a s_end = φ := by
        unfold bondPhase; rw [ite_eq_right hne_cell, hs_end_idx, hs_end_step, hsh_idx]
      -- Verify `weakBond l v κ ω Y a s_end`
      have hnf_end : ¬Flipped l v ω s_end := by
        intro hfl
        apply hgood.2.1 (endPos l v a true s) (by unfold endPos; simp; omega)
          (Or.inr (by unfold endPos; simp; omega)) (flipped_imp_badSite b l v ω _ hfl)
      have hnf_sh : ¬Flipped l v ω (shI s) := by
        intro hfl
        have hlenS' : 1 ≤ lenS l v a (shI s) := hl1.trans (lenCell_bounds l L a.val _ hl1 (by omega)).1
        apply hgood'.2.1 0 hlenS' (Or.inl (by omega))
        rw [Ln.stp_zero]; exact flipped_imp_badSite b l v ω _ hfl
      have hwb : weakBond l v κ ω Y a s_end := by
        refine ⟨hne_cell, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact hnf_end
        · rw [hs_end_step]; exact hnf_sh
        · intro z hz
          rw [hs_end_idx, hs_end_step, hsh_idx]
          exact ⟨hregI.1 z hz, hregI'.1 z hz⟩
        · rw [hs_end_idx]
          have hfc : l ^ 2 ≤ (fullCell l v I).card := by
            rw [← hs_end_idx]; exact (Flex.card_fullCell l hl1 (by omega) v s_end).1
          have hfcR : (l : ℝ) ^ 2 ≤ ((fullCell l v I).card : ℝ) := by exact_mod_cast hfc
          have hκ2 : κ ^ 2 ≤ 1 / 16 := by nlinarith only [hκ, hκ1]
          have hmul : κ ^ 2 * (l : ℝ) ^ 2 ≤ (1 / 16) * (l : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hκ2 (sq_nonneg (l : ℝ))
          have hR : 8 * ((ω I).2.card : ℝ) ≤ ((fullCell l v I).card : ℝ) := by
            linarith only [hregI.2.1, hfcR, hmul]
          exact_mod_cast hR
        · rw [hs_end_step, hsh_idx]
          have hfc : l ^ 2 ≤ (fullCell l v I').card := by
            rw [← hsh_idx]; exact (Flex.card_fullCell l hl1 (by omega) v (shI s)).1
          have hfcR : (l : ℝ) ^ 2 ≤ ((fullCell l v I').card : ℝ) := by exact_mod_cast hfc
          have hκ2 : κ ^ 2 ≤ 1 / 16 := by nlinarith only [hκ, hκ1]
          have hmul : κ ^ 2 * (l : ℝ) ^ 2 ≤ (1 / 16) * (l : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hκ2 (sq_nonneg (l : ℝ))
          have hR : 8 * ((ω I').2.card : ℝ) ≤ ((fullCell l v I').card : ℝ) := by
            linarith only [hregI'.2.1, hfcR, hmul]
          exact_mod_cast hR
        · rw [hs_end_idx, hs_end_step, hsh_idx]; exact hang
      have hbroad : broadE κ l v Y g ω a s_end =
          ‖amplAt l v Y g ω (shI s) - φ * amplAt l v Y g ω s_end‖ ^ 2 := by
        unfold broadE; rw [ite_eq_left hwb, hs_end_step, hbp]
      have he : fL (shI s) - φ * fR s =
          (amplAt l v Y g ω (shI s) - φ * amplAt l v Y g ω s_end) +
          (uFill31 b l K v Y g ω a (shI s) (endPos l v a false (shI s)) -
            amplAt l v Y g ω (Ln.stp a (shI s) (endPos l v a false (shI s)))) +
          φ * (amplAt l v Y g ω s_end - uFill31 b l K v Y g ω a s (endPos l v a true s)) := by
        rw [hsh_stp]; simp [fL, fR, endPos]; ring
      rw [he, hbroad]
      have h3' := norm_add3_sq_le
        (amplAt l v Y g ω (shI s) - φ * amplAt l v Y g ω s_end)
        (uFill31 b l K v Y g ω a (shI s) (endPos l v a false (shI s)) -
          amplAt l v Y g ω (Ln.stp a (shI s) (endPos l v a false (shI s))))
        (φ * (amplAt l v Y g ω s_end - uFill31 b l K v Y g ω a s (endPos l v a true s)))
      have hrev : ‖amplAt l v Y g ω s_end - uFill31 b l K v Y g ω a s (endPos l v a true s)‖ =
          ‖uFill31 b l K v Y g ω a s (endPos l v a true s) - amplAt l v Y g ω s_end‖ :=
        norm_sub_rev _ _
      rw [norm_mul, hφ_unit, one_mul, hrev] at h3'
      exact h3'
    refine hstep.trans ?_
    have hsumS := Finset.sum_le_sum hlineS
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsumS
    have hS_broad : ∑ s ∈ S, broadE κ l v Y g ω a (Ln.stp a s (endPos l v a true s)) ≤
        ∑ x ∈ fullCell l v I, broadE κ l v Y g ω a x := by
      have hinj : Set.InjOn (fun s => Ln.stp a s (endPos l v a true s)) (S : Set (T2 L)) := by
        intro s₁ hs₁ s₂ hs₂ hEq
        exact endSite_injOn hl1 hL v a true
          (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hs₁)).1).1).2.2⟩))
          (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hs₂)).1).1).2.2⟩))
          hEq
      rw [← Finset.sum_image (g := fun s => Ln.stp a s (endPos l v a true s)) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by unfold broadE; split_ifs <;> positivity
      intro z hz
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
      have hscross := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
      obtain ⟨hsI, hs0⟩ := (Finset.mem_filter.mp hscross).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (endSite_props hl1 hL v a true hs0).2.2.1.trans hsI⟩
    have hS_L : ∑ s ∈ S, ‖uFill31 b l K v Y g ω a (shI s) (endPos l v a false (shI s)) -
          amplAt l v Y g ω (Ln.stp a (shI s) (endPos l v a false (shI s)))‖ ^ 2 ≤
        ∑ t ∈ A', ‖uFill31 b l K v Y g ω a t (endPos l v a false t) -
          amplAt l v Y g ω (Ln.stp a t (endPos l v a false t))‖ ^ 2 := by
      have himg : ∑ t ∈ S', ‖uFill31 b l K v Y g ω a t (endPos l v a false t) -
            amplAt l v Y g ω (Ln.stp a t (endPos l v a false t))‖ ^ 2 =
          ∑ s ∈ S, ‖uFill31 b l K v Y g ω a (shI s) (endPos l v a false (shI s)) -
            amplAt l v Y g ω (Ln.stp a (shI s) (endPos l v a false (shI s)))‖ ^ 2 := by
        rw [hS']
        exact Finset.sum_image fun s₁ _ s₂ _ h => hshI_inj h
      rw [← himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg hS'A' fun _ _ _ => sq_nonneg _
    have hS_R : ∑ s ∈ S, ‖uFill31 b l K v Y g ω a s (endPos l v a true s) -
          amplAt l v Y g ω (Ln.stp a s (endPos l v a true s))‖ ^ 2 ≤
        ∑ s ∈ A, ‖uFill31 b l K v Y g ω a s (endPos l v a true s) -
          amplAt l v Y g ω (Ln.stp a s (endPos l v a true s))‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hSA fun _ _ _ => sq_nonneg _
    linarith only [hsumS, hS_broad, hS_L, hS_R]
  -- Combine `3 * (|cross| * ‖T₁‖² + |cross| * ‖T₂‖² + |cross| * ‖T₃‖²)`
  have hcomb : ((cross l v I a).card : ℝ) * ‖T₁ + T₂ + T₃‖ ^ 2 ≤
      3 * (((cross l v I a).card : ℝ) * ‖T₁‖ ^ 2 +
        ((cross l v I a).card : ℝ) * ‖T₂‖ ^ 2 + ((cross l v I a).card : ℝ) * ‖T₃‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (cross l v I a).card)
    linarith
  have hθ'_quarter : 48 * θ' + 18 ≤ 30 := by linarith
  have hnnL : 0 ≤ ∑ t ∈ A', ‖uFill31 b l K v Y g ω a t (endPos l v a false t) -
      amplAt l v Y g ω (Ln.stp a t (endPos l v a false t))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnnR : 0 ≤ ∑ s ∈ A, ‖uFill31 b l K v Y g ω a s (endPos l v a true s) -
      amplAt l v Y g ω (Ln.stp a s (endPos l v a true s))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL' := mul_le_mul_of_nonneg_right hθ'_quarter hnnL
  have hR' := mul_le_mul_of_nonneg_right hθ'_quarter hnnR
  linarith only [hcomb, hT1, hT2, hT3, hL', hR']

private lemma integrable_endJump_sum {b l K : ℕ} {ϑ₀ : ℝ} {v : T2 L} {Y : Finset (T2 L)}
    {g : T2 L → Cfg (T2 L) → ℂ} {a : Fin 2} (isRight : Bool)
    (hl : 5 ≤ l) (hL2 : 2 * l ≤ L) (hK1 : 4 * l ≤ 2 ^ K) (hK2 : 2 ^ K ≤ 16 * l)
    (hg : IsHoleFamily Y g) :
    Integrable (fun ω =>
      ∑ I : T2 L, ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
        ‖uFill31 b l K v Y g ω a s (endPos l v a isRight s) -
          amplAt l v Y g ω (Ln.stp a s (endPos l v a isRight s))‖ ^ 2)
      (allMeasure (T2 L) (T2 L)) := by
  have hl1 : 1 ≤ l := by omega
  let H (ω : T2 L → Label (T2 L)) (z : T2 L) : ℝ :=
    ∑ k ∈ endJumpFilt K l ϑ₀, (24 / (2 : ℝ) ^ k) *
      ∑ r ∈ Finset.Icc (-((2 ^ k : ℕ) : ℤ)) ((2 ^ k : ℕ) : ℤ), lineT l v Y g a r z ω
  have hHnn : ∀ ω z, 0 ≤ H ω z := fun ω z =>
    Finset.sum_nonneg fun k _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun r _ => by unfold lineT; split_ifs <;> positivity)
  have hbound : ∀ ω, (∑ I : T2 L, ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
      ‖uFill31 b l K v Y g ω a s (endPos l v a isRight s) -
        amplAt l v Y g ω (Ln.stp a s (endPos l v a isRight s))‖ ^ 2) ≤
      ∑ z : T2 L, H ω z := by
    intro ω
    have h1 : ∑ I : T2 L, ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
        ‖uFill31 b l K v Y g ω a s (endPos l v a isRight s) -
          amplAt l v Y g ω (Ln.stp a s (endPos l v a isRight s))‖ ^ 2 ≤
        ∑ I : T2 L, ∑ s ∈ goodLines b l K ϑ₀ v ω a I, H ω (Ln.stp a s (endPos l v a isRight s)) :=
      Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun s hs =>
        endpoint_jump_le hl hL2 hK1 hK2 isRight (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.2
          (Finset.mem_filter.mp hs).2
    refine h1.trans ((sum_goodLines_endSite_le hl1 hL2 isRight (H ω) (hHnn ω)).trans
      (Finset.sum_le_sum fun z _ => ?_))
    split_ifs
    · exact le_rfl
    · exact hHnn ω z
  have hdom : Integrable (fun ω => ∑ z : T2 L, H ω z) (allMeasure (T2 L) (T2 L)) :=
    integrable_finsetSum _ fun z _ => integrable_finsetSum _ fun k _ =>
      (integrable_finsetSum _ fun r _ => (integral_lineT l v Y g hg a r z).1).const_mul _
  have hmeas : Measurable (fun ω => ∑ I : T2 L, ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
      ‖uFill31 b l K v Y g ω a s (endPos l v a isRight s) -
        amplAt l v Y g ω (Ln.stp a s (endPos l v a isRight s))‖ ^ 2) := by
    let fB (B : T2 L → Finset (T2 L)) (ω : T2 L → Label (T2 L)) : ℝ :=
      ∑ I : T2 L, ∑ s ∈ (cross l v I a).filter (fun s =>
        transGood b l v a s ∧
        (∀ p < lenS l v a s, (p < 6 * b + 4 ∨ lenS l v a s ≤ p + (6 * b + 4)) →
          ¬badSiteB b l v B (Ln.stp a s p)) ∧
        ((lineBad l v a K (badSiteB b l v B) s).card : ℝ) ≤ ϑ₀ * (l : ℝ) ∧
        4 * (lineBad l v a K (badSiteB b l v B) s).card ≤ 2 ^ (K - 1)),
        ‖Fill.fill (lineBad l v a K (badSiteB b l v B) s) K
            (fun q => amplAt l v Y g ω (onLine l v a s q)) (endPos l v a isRight s) -
          amplAt l v Y g ω (Ln.stp a s (endPos l v a isRight s))‖ ^ 2
    have hmB : ∀ B, Measurable (fB B) := fun B =>
      Finset.measurable_sum _ fun I _ => Finset.measurable_sum _ fun s _ => by
        have h1 : Measurable (fun ω => Fill.fill (lineBad l v a K (badSiteB b l v B) s) K
            (fun q => amplAt l v Y g ω (onLine l v a s q)) (endPos l v a isRight s)) := by
          unfold Fill.fill
          exact (Finset.measurable_sum _ fun q _ => measurable_amplAt l v Y g _).const_mul _
        exact (h1.sub (measurable_amplAt l v Y g _)).norm.pow_const 2
    have heq : (fun ω => ∑ I : T2 L, ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
        ‖uFill31 b l K v Y g ω a s (endPos l v a isRight s) -
          amplAt l v Y g ω (Ln.stp a s (endPos l v a isRight s))‖ ^ 2) =
        fun ω => ∑ B : T2 L → Finset (T2 L),
          Set.indicator {ω' : T2 L → Label (T2 L) | (fun J => (ω' J).2) = B} (fB B) ω := by
      funext ω
      rw [Finset.sum_eq_single (fun J => (ω J).2)]
      · rw [Set.indicator_of_mem
          (show ω ∈ {ω' : T2 L → Label (T2 L) | (fun J => (ω' J).2) = fun J => (ω J).2} from rfl)]
        dsimp only [fB]
        refine Finset.sum_congr rfl fun I _ => ?_
        exact Finset.sum_congr (Finset.filter_congr fun _ _ => Iff.rfl) fun _ _ => rfl
      · intro B _ hne
        have hn : ω ∉ {ω' : T2 L → Label (T2 L) | (fun J => (ω' J).2) = B} := fun h => hne h.symm
        exact Set.indicator_of_notMem hn (fB B)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]
    exact Finset.measurable_sum _ fun B _ => (hmB B).indicator (measurable_flips fun B' => B' = B)
  exact hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hbound ω)

private lemma integrable_endVar_sum {b l K : ℕ} {ϑ₀ κ : ℝ} {v : T2 L} {Y : Finset (T2 L)}
    {g : T2 L → Cfg (T2 L) → ℂ} {a : Fin 2} (isRight : Bool)
    (hl : 5 ≤ l) (hL2 : 2 * l ≤ L) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 4)
    (hg : IsHoleFamily Y g) :
    Integrable (fun ω =>
      ∑ I : T2 L, if RegCell (8 * b + 4) l v Y ω κ I then
        ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
          ‖amplAt l v Y g ω (Ln.stp a s (endPos l v a isRight s)) -
            cellAvg31 l v Y g ω I‖ ^ 2 else 0)
      (allMeasure (T2 L) (T2 L)) := by
  have hl1 : 1 ≤ l := by omega
  let H (ω : T2 L → Label (T2 L)) (z : T2 L) : ℝ := (2 / (l : ℝ) ^ 2) * pairAtEnd (2 * l) l v Y g ω z
  have hHnn : ∀ ω z, 0 ≤ H ω z := fun ω z => mul_nonneg (by positivity) (pairAtEnd_nonneg ..)
  have hbound : ∀ ω, (∑ I : T2 L, if RegCell (8 * b + 4) l v Y ω κ I then
      ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
        ‖amplAt l v Y g ω (Ln.stp a s (endPos l v a isRight s)) -
          cellAvg31 l v Y g ω I‖ ^ 2 else 0) ≤
      ∑ z : T2 L, H ω z := by
    intro ω
    have h1 : ∑ I : T2 L, (if RegCell (8 * b + 4) l v Y ω κ I then
        ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
          ‖amplAt l v Y g ω (Ln.stp a s (endPos l v a isRight s)) -
            cellAvg31 l v Y g ω I‖ ^ 2 else 0) ≤
        ∑ I : T2 L, ∑ s ∈ goodLines b l K ϑ₀ v ω a I, H ω (Ln.stp a s (endPos l v a isRight s)) := by
      refine Finset.sum_le_sum fun I _ => ?_
      by_cases hreg : RegCell (8 * b + 4) l v Y ω κ I
      · rw [ite_eq_left hreg]
        refine Finset.sum_le_sum fun s hs => ?_
        obtain ⟨hscross, hgood⟩ := Finset.mem_filter.mp hs
        obtain ⟨hsI, hs0⟩ := (Finset.mem_filter.mp hscross).2
        obtain ⟨hp_lt, -, hidx, -, -⟩ := endSite_props hl1 hL2 v a isRight hs0
        have hIeq : cellIdx l v (Ln.stp a s (endPos l v a isRight s)) = I := hidx.trans hsI
        have hnf : ¬Flipped l v ω (Ln.stp a s (endPos l v a isRight s)) := by
          intro hfl
          apply hgood.2.1 (endPos l v a isRight s) hp_lt _ (flipped_imp_badSite b l v ω _ hfl)
          cases isRight
          · left; unfold endPos; simp
          · right; unfold endPos; simp; omega
        rw [← hIeq] at hreg ⊢
        exact amplAt_sub_cellAvg_le hl (by omega) hκ hκ1 hreg hnf
      · rw [ite_eq_right hreg]
        exact Finset.sum_nonneg fun _ _ => hHnn ω _
    refine h1.trans ((sum_goodLines_endSite_le hl1 hL2 isRight (H ω) (hHnn ω)).trans
      (Finset.sum_le_sum fun z _ => ?_))
    split_ifs
    · exact le_rfl
    · exact hHnn ω z
  have hdom : Integrable (fun ω => ∑ z : T2 L, H ω z) (allMeasure (T2 L) (T2 L)) :=
    integrable_finsetSum _ fun z _ => (integral_pairAtEnd_le (2 * l) l v Y g hg z).1.const_mul _
  have hmeas : Measurable (fun ω => ∑ I : T2 L, if RegCell (8 * b + 4) l v Y ω κ I then
      ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
        ‖amplAt l v Y g ω (Ln.stp a s (endPos l v a isRight s)) -
          cellAvg31 l v Y g ω I‖ ^ 2 else 0) := by
    let fB (B : T2 L → Finset (T2 L)) (ω : T2 L → Label (T2 L)) : ℝ :=
      ∑ I : T2 L, if ((∀ z ∈ Y, cellIdx l v z ≠ I) ∧ ((B I).card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 ∧
          ∀ a' : Fin 2, (((B I).filter fun x => nearWallSite (8 * b + 4) l v a' x).card : ℝ) ≤ κ * (l : ℝ)) then
        ∑ s ∈ (cross l v I a).filter (fun s =>
          transGood b l v a s ∧
          (∀ p < lenS l v a s, (p < 6 * b + 4 ∨ lenS l v a s ≤ p + (6 * b + 4)) →
            ¬badSiteB b l v B (Ln.stp a s p)) ∧
          ((lineBad l v a K (badSiteB b l v B) s).card : ℝ) ≤ ϑ₀ * (l : ℝ) ∧
          4 * (lineBad l v a K (badSiteB b l v B) s).card ≤ 2 ^ (K - 1)),
          ‖amplAt l v Y g ω (Ln.stp a s (endPos l v a isRight s)) -
            (∑ x ∈ fullCell l v I \ B I, amplAt l v Y g ω x) / ((fullCell l v I \ B I).card : ℂ)‖ ^ 2
      else 0
    have hmB : ∀ B, Measurable (fB B) := fun B =>
      Finset.measurable_sum _ fun I _ => by
        by_cases hc : (∀ z ∈ Y, cellIdx l v z ≠ I) ∧ ((B I).card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 ∧
            ∀ a' : Fin 2, (((B I).filter fun x => nearWallSite (8 * b + 4) l v a' x).card : ℝ) ≤ κ * (l : ℝ)
        · simp only [ite_eq_left hc]
          refine Finset.measurable_sum _ fun s _ => ?_
          have havg : Measurable (fun ω => (∑ x ∈ fullCell l v I \ B I, amplAt l v Y g ω x) /
              ((fullCell l v I \ B I).card : ℂ)) :=
            (Finset.measurable_sum _ fun x _ => measurable_amplAt l v Y g x).div_const _
          exact ((measurable_amplAt l v Y g _).sub havg).norm.pow_const 2
        · simp only [ite_eq_right hc]; exact measurable_const
    have heq : (fun ω => ∑ I : T2 L, if RegCell (8 * b + 4) l v Y ω κ I then
        ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
          ‖amplAt l v Y g ω (Ln.stp a s (endPos l v a isRight s)) -
            cellAvg31 l v Y g ω I‖ ^ 2 else 0) =
        fun ω => ∑ B : T2 L → Finset (T2 L),
          Set.indicator {ω' : T2 L → Label (T2 L) | (fun J => (ω' J).2) = B} (fB B) ω := by
      funext ω
      rw [Finset.sum_eq_single (fun J => (ω J).2)]
      · rw [Set.indicator_of_mem
          (show ω ∈ {ω' : T2 L → Label (T2 L) | (fun J => (ω' J).2) = fun J => (ω J).2} from rfl)]
        dsimp only [fB]
        refine Finset.sum_congr rfl fun I _ => ?_
        exact if_congr Iff.rfl
          (Finset.sum_congr (Finset.filter_congr fun _ _ => Iff.rfl) fun _ _ => rfl) rfl
      · intro B _ hne
        have hn : ω ∉ {ω' : T2 L → Label (T2 L) | (fun J => (ω' J).2) = B} := fun h => hne h.symm
        exact Set.indicator_of_notMem hn (fB B)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]
    exact Finset.measurable_sum _ fun B _ => (hmB B).indicator (measurable_flips fun B' => B' = B)
  exact hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      · exact le_rfl)]
    exact hbound ω)

end WallBound

/-- **Target 3**: Weak-bond term of `coarse_line_bound` with `W = wildWall (8 * b + 4)`. -/
theorem end_weak_bound (b : ℕ) (_hb : 1 ≤ b) :
    ∃ C_b : ℝ, 0 < C_b ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l K : ℕ) (κ ϑ₀ : ℝ) (F : Fam L),
      5 ≤ l → C_b * l ≤ L → 4 * l ≤ 2 ^ K → 2 ^ K ≤ 16 * l →
      0 < κ → κ ≤ 1 / 4 → 0 < ϑ₀ → 4 * ϑ₀ * (l : ℝ) ≤ (2 ^ (K - 1) : ℕ) →
      C_line b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ)) ≤ 1 / 4 →
      (∀ Y, IsHoleFamily Y (F Y)) →
      ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a : Fin 2, ∫ ω,
        (∑ x : T2 L, if WeakB κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω) a x then
          ‖gl31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v (x + ee a)) -
            bondPhase l v ω a x * gr31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v x)‖ ^ 2 else 0)
        ∂allMeasure (T2 L) (T2 L) ≤
      (L : ℝ) ^ 2 * (C_b * ((κ ^ 2 * (l : ℝ) + 1 / (l : ℝ) + (κ ^ 2 / ϑ₀ + κ) * (l : ℝ) +
        ϑ₀ ^ 2 * (l : ℝ)) * kinG F + holeG F / (l : ℝ) ^ 5)) := by
  obtain ⟨Cbroad, hCbroad, Hbroad⟩ := broad_mean
  obtain ⟨Cjump, hCjump, Hjump⟩ := endpoint_jump_mean
  obtain ⟨Cvar, hCvar, Hvar⟩ := boundary_var_mean
  obtain ⟨Cw, hCw, hweak⟩ := WeakExchange.Flex.weak_bond 2 (by norm_num)
  set C_b := max (max (max Cbroad Cjump) (max Cvar 16))
    (18 * Cbroad + 120 * Cjump + 192 * Cvar * C_line b + 2) with hCb
  have hCb_pos : 0 < C_b := by have := C_line_pos b; positivity
  refine ⟨C_b, hCb_pos, ?_⟩
  intro _ L _ l K κ ϑ₀ F hl hCL hK1 hK2 hκ hκ1 hϑ _ hsmall hf
  obtain ⟨hl8, -⟩ := l_ge_of_small hl hκ hϑ hsmall
  have hl1 : 1 ≤ l := by omega
  have hCb_broad : Cbroad ≤ C_b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hCb_jump : Cjump ≤ C_b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hCb_var : Cvar ≤ C_b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hCb_16 : (16 : ℝ) ≤ C_b := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hCb_big : 18 * Cbroad + 120 * Cjump + 192 * Cvar * C_line b + 2 ≤ C_b := le_max_right _ _
  have hL16 : 16 * l ≤ L := by
    have : (16 : ℝ) * l ≤ L := by nlinarith
    exact_mod_cast this
  have hL2 : 2 * l ≤ L := by omega
  set θ' := C_line b * (κ ^ 2 / ϑ₀ + κ) with hθ'
  have hθ'_nn : 0 ≤ θ' := by have := C_line_pos b; positivity
  -- Integrability of each piece on the RHS of the pointwise sum
  have iBroad : ∀ v Y a, Integrable (fun ω => ∑ x : T2 L, broadE κ l v Y (F Y) ω a x) (allMeasure (T2 L) (T2 L)) :=
    fun v Y a => integrable_finsetSum _ fun x _ =>
      (hweak L l v κ Y (F Y) a x hl hL16 hκ (by linarith) (hf Y)).1
  have iJump := fun v Y a isRight =>
    integrable_endJump_sum (b := b) (ϑ₀ := ϑ₀) (v := v) (Y := Y) (g := F Y) (a := a) isRight
      hl hL2 hK1 hK2 (hf Y)
  have iVar := fun v Y a isRight =>
    integrable_endVar_sum (b := b) (K := K) (ϑ₀ := ϑ₀) (κ := κ) (v := v) (Y := Y) (g := F Y) (a := a) isRight
      hl hL2 hκ hκ1 (hf Y)
  -- Per `(v, Y, a)` integral bound
  have hone : ∀ v Y a,
      ∫ ω, (∑ x : T2 L, if WeakB κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω) a x then
        ‖gl31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v (x + ee a)) -
          bondPhase l v ω a x * gr31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v x)‖ ^ 2 else 0)
        ∂allMeasure (T2 L) (T2 L) ≤
      18 * (∑ x : T2 L, ∫ ω, broadE κ l v Y (F Y) ω a x ∂allMeasure (T2 L) (T2 L)) +
      30 * ∫ ω, (∑ I : T2 L, ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
        ‖uFill31 b l K v Y (F Y) ω a s (endPos l v a false s) -
          amplAt l v Y (F Y) ω (Ln.stp a s (endPos l v a false s))‖ ^ 2) ∂allMeasure (T2 L) (T2 L) +
      30 * ∫ ω, (∑ I : T2 L, ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
        ‖uFill31 b l K v Y (F Y) ω a s (endPos l v a true s) -
          amplAt l v Y (F Y) ω (Ln.stp a s (endPos l v a true s))‖ ^ 2) ∂allMeasure (T2 L) (T2 L) +
      48 * θ' * ∫ ω, (∑ I : T2 L, if RegCell (8 * b + 4) l v Y ω κ I then
        ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
          ‖amplAt l v Y (F Y) ω (Ln.stp a s (endPos l v a false s)) -
            cellAvg31 l v Y (F Y) ω I‖ ^ 2 else 0) ∂allMeasure (T2 L) (T2 L) +
      48 * θ' * ∫ ω, (∑ I : T2 L, if RegCell (8 * b + 4) l v Y ω κ I then
        ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
          ‖amplAt l v Y (F Y) ω (Ln.stp a s (endPos l v a true s)) -
            cellAvg31 l v Y (F Y) ω I‖ ^ 2 else 0) ∂allMeasure (T2 L) (T2 L) := by
    intro v Y a
    let F1 (ω : T2 L → Label (T2 L)) : ℝ := 18 * ∑ x : T2 L, broadE κ l v Y (F Y) ω a x
    let F2 (ω : T2 L → Label (T2 L)) : ℝ := 30 * ∑ I : T2 L, ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
      ‖uFill31 b l K v Y (F Y) ω a s (endPos l v a false s) -
        amplAt l v Y (F Y) ω (Ln.stp a s (endPos l v a false s))‖ ^ 2
    let F3 (ω : T2 L → Label (T2 L)) : ℝ := 30 * ∑ I : T2 L, ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
      ‖uFill31 b l K v Y (F Y) ω a s (endPos l v a true s) -
        amplAt l v Y (F Y) ω (Ln.stp a s (endPos l v a true s))‖ ^ 2
    let F4 (ω : T2 L → Label (T2 L)) : ℝ := 48 * θ' * ∑ I : T2 L, if RegCell (8 * b + 4) l v Y ω κ I then
      ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
        ‖amplAt l v Y (F Y) ω (Ln.stp a s (endPos l v a false s)) -
          cellAvg31 l v Y (F Y) ω I‖ ^ 2 else 0
    let F5 (ω : T2 L → Label (T2 L)) : ℝ := 48 * θ' * ∑ I : T2 L, if RegCell (8 * b + 4) l v Y ω κ I then
      ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
        ‖amplAt l v Y (F Y) ω (Ln.stp a s (endPos l v a true s)) -
          cellAvg31 l v Y (F Y) ω I‖ ^ 2 else 0
    have i1 : Integrable F1 (allMeasure (T2 L) (T2 L)) := (iBroad v Y a).const_mul 18
    have i2 : Integrable F2 (allMeasure (T2 L) (T2 L)) := (iJump v Y a false).const_mul 30
    have i3 : Integrable F3 (allMeasure (T2 L) (T2 L)) := (iJump v Y a true).const_mul 30
    have i4 : Integrable F4 (allMeasure (T2 L) (T2 L)) := (iVar v Y a false).const_mul (48 * θ')
    have i5 : Integrable F5 (allMeasure (T2 L) (T2 L)) := (iVar v Y a true).const_mul (48 * θ')
    have i12 : Integrable (fun ω => F1 ω + F2 ω) (allMeasure (T2 L) (T2 L)) := i1.add i2
    have i123 : Integrable (fun ω => F1 ω + F2 ω + F3 ω) (allMeasure (T2 L) (T2 L)) := i12.add i3
    have i1234 : Integrable (fun ω => F1 ω + F2 ω + F3 ω + F4 ω) (allMeasure (T2 L) (T2 L)) := i123.add i4
    have iRHS : Integrable (fun ω => F1 ω + F2 ω + F3 ω + F4 ω + F5 ω) (allMeasure (T2 L) (T2 L)) :=
      i1234.add i5
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) iRHS
      (Filter.Eventually.of_forall fun ω => ?_)).trans (le_of_eq ?_)
    · rw [sum_weakB_eq hl hL2]
      have hnxt_sum : ∀ H : T2 L → ℝ, (∀ J, 0 ≤ H J) →
          ∑ I : T2 L, (if ValidCell l I then H (nxtCell l I a) else 0) ≤ ∑ J : T2 L, H J := by
        intro H hH
        rw [← Finset.sum_filter]
        have hinj : Set.InjOn (fun I => nxtCell l I a) (Finset.univ.filter fun I : T2 L => ValidCell l I : Set (T2 L)) := by
          intro I₁ h₁ I₂ h₂ hEq
          exact nxt_inj l hl1 (by omega) I₁ I₂ a
            (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
            (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2 hEq
        rw [← Finset.sum_image (g := fun I => nxtCell l I a) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hH _
      have hcell : ∀ I : T2 L,
          (if ValidCell l I ∧ WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω) I (nxtCell l I a) then
            ((cross l v I a).card : ℝ) *
              ‖gl31 b l K ϑ₀ κ v Y (F Y) ω a (nxtCell l I a) -
                wallPhase (dirVec (ω I).1) (dirVec (ω (nxtCell l I a)).1) * gr31 b l K ϑ₀ κ v Y (F Y) ω a I‖ ^ 2 else 0) ≤
          18 * (∑ x ∈ fullCell l v I, broadE κ l v Y (F Y) ω a x) +
          30 * (if ValidCell l I then ∑ t ∈ goodLines b l K ϑ₀ v ω a (nxtCell l I a),
            ‖uFill31 b l K v Y (F Y) ω a t (endPos l v a false t) -
              amplAt l v Y (F Y) ω (Ln.stp a t (endPos l v a false t))‖ ^ 2 else 0) +
          30 * (∑ s ∈ goodLines b l K ϑ₀ v ω a I,
            ‖uFill31 b l K v Y (F Y) ω a s (endPos l v a true s) -
              amplAt l v Y (F Y) ω (Ln.stp a s (endPos l v a true s))‖ ^ 2) +
          48 * θ' * (if ValidCell l I then
            (if RegCell (8 * b + 4) l v Y ω κ (nxtCell l I a) then
              ∑ t ∈ goodLines b l K ϑ₀ v ω a (nxtCell l I a),
                ‖amplAt l v Y (F Y) ω (Ln.stp a t (endPos l v a false t)) -
                  cellAvg31 l v Y (F Y) ω (nxtCell l I a)‖ ^ 2 else 0) else 0) +
          48 * θ' * (if RegCell (8 * b + 4) l v Y ω κ I then
            ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
              ‖amplAt l v Y (F Y) ω (Ln.stp a s (endPos l v a true s)) -
                cellAvg31 l v Y (F Y) ω I‖ ^ 2 else 0) := by
        intro I
        by_cases hcond : ValidCell l I ∧ WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω) I (nxtCell l I a)
        · obtain ⟨hI, hw⟩ := hcond
          have hI' : ValidCell l (nxtCell l I a) := valid_nxt l hl1 (by omega) I a hI
          obtain ⟨hregI, hregI', -⟩ := regCell_of_weakWall_wildWall hl1 (by omega) hI hI' hw
          rw [ite_eq_left ⟨hI, hw⟩, ite_eq_left hI, ite_eq_left hI, ite_eq_left hregI', ite_eq_left hregI]
          exact one_weakWall_bound hl hL2 hK1 hK2 hκ hκ1 hϑ hsmall hI hw
        · rw [ite_eq_right hcond]
          refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_
          · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by unfold broadE; split_ifs <;> positivity)
          · exact mul_nonneg (by norm_num) (by split_ifs; exact Finset.sum_nonneg fun _ _ => sq_nonneg _; exact le_rfl)
          · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          · exact mul_nonneg (by positivity) (by
              split_ifs; exact Finset.sum_nonneg fun _ _ => sq_nonneg _; exact le_rfl; exact le_rfl)
          · exact mul_nonneg (by positivity) (by split_ifs; exact Finset.sum_nonneg fun _ _ => sq_nonneg _; exact le_rfl)
      refine (Finset.sum_le_sum fun I _ => hcell I).trans ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hfb : ∑ I : T2 L, ∑ x ∈ fullCell l v I, broadE κ l v Y (F Y) ω a x =
          ∑ x : T2 L, broadE κ l v Y (F Y) ω a x :=
        Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := cellIdx l v)
          (fun _ _ => Finset.mem_univ _) _
      have hn1 := hnxt_sum (fun J => ∑ t ∈ goodLines b l K ϑ₀ v ω a J,
        ‖uFill31 b l K v Y (F Y) ω a t (endPos l v a false t) -
          amplAt l v Y (F Y) ω (Ln.stp a t (endPos l v a false t))‖ ^ 2)
        (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hn2 := hnxt_sum (fun J => if RegCell (8 * b + 4) l v Y ω κ J then
        ∑ t ∈ goodLines b l K ϑ₀ v ω a J,
          ‖amplAt l v Y (F Y) ω (Ln.stp a t (endPos l v a false t)) -
            cellAvg31 l v Y (F Y) ω J‖ ^ 2 else 0)
        (fun _ => by split_ifs; exact Finset.sum_nonneg fun _ _ => sq_nonneg _; exact le_rfl)
      rw [hfb]
      exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hn1 (by norm_num))) le_rfl)
        (mul_le_mul_of_nonneg_left hn2 (by positivity))) le_rfl
    · rw [integral_add i1234 i5, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2]
      dsimp only [F1, F2, F3, F4, F5]
      have iBroad1 : ∀ x : T2 L, Integrable (fun ω => broadE κ l v Y (F Y) ω a x) (allMeasure (T2 L) (T2 L)) :=
        fun x => (hweak L l v κ Y (F Y) a x hl hL16 hκ (by linarith only [hκ1]) (hf Y)).1
      rw [integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun x _ => iBroad1 x]
  -- Sum over `v, Y, a` and plug in `broad_mean`, `endpoint_jump_mean`, `boundary_var_mean`
  refine (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun a _ => hone v Y a).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hL_broad : Cbroad * (l : ℝ) ≤ (L : ℝ) :=
    (mul_le_mul_of_nonneg_right hCb_broad (Nat.cast_nonneg l)).trans hCL
  have hL_jump : Cjump * (l : ℝ) ≤ (L : ℝ) :=
    (mul_le_mul_of_nonneg_right hCb_jump (Nat.cast_nonneg l)).trans hCL
  have hL_var : Cvar * (l : ℝ) ≤ (L : ℝ) :=
    (mul_le_mul_of_nonneg_right hCb_var (Nat.cast_nonneg l)).trans hCL
  have hB := Hbroad L l κ F hl8 hL_broad hκ (by linarith only [hκ1]) hf
  have hswap : ∀ G : T2 L → Finset (T2 L) → Fin 2 → ℝ,
      ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a : Fin 2, G v Y a =
        ∑ a : Fin 2, ∑ v : T2 L, ∑ Y : Finset (T2 L), G v Y a := by
    intro G
    rw [← Finset.sum_product', Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_product ..
  have hJL : ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a : Fin 2,
      ∫ ω, (∑ I : T2 L, ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
        ‖uFill31 b l K v Y (F Y) ω a s (endPos l v a false s) -
          amplAt l v Y (F Y) ω (Ln.stp a s (endPos l v a false s))‖ ^ 2) ∂allMeasure (T2 L) (T2 L) ≤
      2 * ((L : ℝ) ^ 2 * (Cjump * ϑ₀ ^ 2 * (l : ℝ) * kinG F)) := by
    rw [hswap, Fin.sum_univ_two]
    linarith only [Hjump L b l K ϑ₀ 0 false F hl hL_jump hK1 hK2 hϑ hf,
      Hjump L b l K ϑ₀ 1 false F hl hL_jump hK1 hK2 hϑ hf]
  have hJR : ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a : Fin 2,
      ∫ ω, (∑ I : T2 L, ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
        ‖uFill31 b l K v Y (F Y) ω a s (endPos l v a true s) -
          amplAt l v Y (F Y) ω (Ln.stp a s (endPos l v a true s))‖ ^ 2) ∂allMeasure (T2 L) (T2 L) ≤
      2 * ((L : ℝ) ^ 2 * (Cjump * ϑ₀ ^ 2 * (l : ℝ) * kinG F)) := by
    rw [hswap, Fin.sum_univ_two]
    linarith only [Hjump L b l K ϑ₀ 0 true F hl hL_jump hK1 hK2 hϑ hf,
      Hjump L b l K ϑ₀ 1 true F hl hL_jump hK1 hK2 hϑ hf]
  have hVL : ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a : Fin 2,
      ∫ ω, (∑ I : T2 L, if RegCell (8 * b + 4) l v Y ω κ I then
        ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
          ‖amplAt l v Y (F Y) ω (Ln.stp a s (endPos l v a false s)) -
            cellAvg31 l v Y (F Y) ω I‖ ^ 2 else 0) ∂allMeasure (T2 L) (T2 L) ≤
      2 * ((L : ℝ) ^ 2 * (Cvar * (l : ℝ) * kinG F)) := by
    rw [hswap, Fin.sum_univ_two]
    linarith only [Hvar L b l K ϑ₀ κ 0 false F hl hL_var hκ hκ1 hf,
      Hvar L b l K ϑ₀ κ 1 false F hl hL_var hκ hκ1 hf]
  have hVR : ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a : Fin 2,
      ∫ ω, (∑ I : T2 L, if RegCell (8 * b + 4) l v Y ω κ I then
        ∑ s ∈ goodLines b l K ϑ₀ v ω a I,
          ‖amplAt l v Y (F Y) ω (Ln.stp a s (endPos l v a true s)) -
            cellAvg31 l v Y (F Y) ω I‖ ^ 2 else 0) ∂allMeasure (T2 L) (T2 L) ≤
      2 * ((L : ℝ) ^ 2 * (Cvar * (l : ℝ) * kinG F)) := by
    rw [hswap, Fin.sum_univ_two]
    linarith only [Hvar L b l K ϑ₀ κ 0 true F hl hL_var hκ hκ1 hf,
      Hvar L b l K ϑ₀ κ 1 true F hl hL_var hκ hκ1 hf]
  have hkin := kinG_nonneg F
  have hhole := holeG_nonneg F
  have h1 := mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 18)
  have h2 := mul_le_mul_of_nonneg_left hJL (by norm_num : (0 : ℝ) ≤ 30)
  have h3 := mul_le_mul_of_nonneg_left hJR (by norm_num : (0 : ℝ) ≤ 30)
  have h4 := mul_le_mul_of_nonneg_left hVL (by positivity : 0 ≤ 48 * θ')
  have h5 := mul_le_mul_of_nonneg_left hVR (by positivity : 0 ≤ 48 * θ')
  refine (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5).trans ?_
  have hL2nn : 0 ≤ (L : ℝ) ^ 2 := sq_nonneg _
  have hCL_pos := C_line_pos b
  have hVC_pos : 0 < Cvar * C_line b := mul_pos hCvar hCL_pos
  have hCb1 : 18 * Cbroad ≤ C_b := by linarith only [hCb_big, hCjump, hVC_pos]
  have hCb2 : 120 * Cjump ≤ C_b := by linarith only [hCb_big, hCbroad, hVC_pos]
  have hCb3 : 192 * Cvar * C_line b ≤ C_b := by linarith only [hCb_big, hCbroad, hCjump]
  have hp1 : 0 ≤ (κ ^ 2 * (l : ℝ) + 1 / (l : ℝ)) * kinG F + holeG F / (l : ℝ) ^ 5 := by positivity
  have hp2 : 0 ≤ ϑ₀ ^ 2 * (l : ℝ) * kinG F := by positivity
  have hp3 : 0 ≤ (κ ^ 2 / ϑ₀ + κ) * (l : ℝ) * kinG F := by positivity
  rw [hθ']
  have hr1 : 18 * ((L : ℝ) ^ 2 * (Cbroad * ((κ ^ 2 * (l : ℝ) + 1 / (l : ℝ)) * kinG F + holeG F / (l : ℝ) ^ 5))) ≤
      (L : ℝ) ^ 2 * (C_b * ((κ ^ 2 * (l : ℝ) + 1 / (l : ℝ)) * kinG F + holeG F / (l : ℝ) ^ 5)) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCb1 hp1) hL2nn
    linarith only [this]
  have hr2 : 30 * (2 * ((L : ℝ) ^ 2 * (Cjump * ϑ₀ ^ 2 * (l : ℝ) * kinG F))) +
      30 * (2 * ((L : ℝ) ^ 2 * (Cjump * ϑ₀ ^ 2 * (l : ℝ) * kinG F))) ≤
      (L : ℝ) ^ 2 * (C_b * (ϑ₀ ^ 2 * (l : ℝ) * kinG F)) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCb2 hp2) hL2nn
    linarith only [this]
  have hr3 : 48 * (C_line b * (κ ^ 2 / ϑ₀ + κ)) * (2 * ((L : ℝ) ^ 2 * (Cvar * (l : ℝ) * kinG F))) +
      48 * (C_line b * (κ ^ 2 / ϑ₀ + κ)) * (2 * ((L : ℝ) ^ 2 * (Cvar * (l : ℝ) * kinG F))) ≤
      (L : ℝ) ^ 2 * (C_b * ((κ ^ 2 / ϑ₀ + κ) * (l : ℝ) * kinG F)) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCb3 hp3) hL2nn
    linarith only [this]
  linarith only [hr1, hr2, hr3]

end SquareTJ.Large31
