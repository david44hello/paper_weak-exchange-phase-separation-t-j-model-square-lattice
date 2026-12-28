-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31EndLines
public import SquareTJ.Large31EndJump
public import SquareTJ.Large31Isolate
public import SquareTJ.GainInner
import Mathlib

/-!
# Target 2: Internal gradient bound for `gl31`, `gr31` (`SquareTJ.Large31EndGrad`)

Proves `end_grad_bound` and its corollary `end_grad_sq_bound` bounding the interior gradient term
of `coarse_line_bound` by `(1 + C * δ) * ∑ v, ∑ Y, adjusted` plus the line-loss and jump-loss errors.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Flex
open HubbardDoping.Spin HubbardPlane
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
  card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open scoped BigOperators Classical

section Pointwise

variable [Mesh] {L : ℕ} [NeZero L]

private lemma sum_inCell_grad_eq {b l K : ℕ} {ϑ₀ κ : ℝ} {v : T2 L} {Y : Finset (T2 L)}
    {g : T2 L → Cfg (T2 L) → ℂ} {ω : T2 L → Label (T2 L)} {a : Fin 2}
    (hl : 5 ≤ l) (hL : 2 * l ≤ L) :
    ∑ x : T2 L, (if cellIdx l v x = cellIdx l v (x + ee a) then
      ‖gr31 b l K ϑ₀ κ v Y g ω a (cellIdx l v x) - gl31 b l K ϑ₀ κ v Y g ω a (cellIdx l v x)‖ ^ 2 /
        ((lenCell l L a.val (cellIdx l v x a).val : ℝ) - 1) ^ 2 else 0) =
    ∑ I : T2 L, if ValidCell l I then
      ((cross l v I a).card : ℝ) / ((lenA l I a : ℝ) - 1) *
        ‖gr31 b l K ϑ₀ κ v Y g ω a I - gl31 b l K ϑ₀ κ v Y g ω a I‖ ^ 2 else 0 := by
  have hl1 : 1 ≤ l := by omega
  have hfiber : ∀ F : T2 L → ℝ, ∑ x : T2 L, F x = ∑ I : T2 L, ∑ x : T2 L, if cellIdx l v x = I then F x else 0 := by
    intro F
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  rw [hfiber]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : ValidCell l I
  · rw [ite_eq_left hI, sum_first l hl1 hL v I a hI]
    have hlen : 5 ≤ lenA l I a := hl.trans (len_bounds l hl1 (by omega) I a hI).1
    have hlenR : (4 : ℝ) ≤ (lenA l I a : ℝ) - 1 := by
      have : (5 : ℝ) ≤ (lenA l I a : ℝ) := by exact_mod_cast hlen
      linarith
    have hinner : ∀ s ∈ cross l v I a,
        ∑ i ∈ Finset.range (lenA l I a),
          (if cellIdx l v (sh a i s) = cellIdx l v (sh a i s + ee a) then
            ‖gr31 b l K ϑ₀ κ v Y g ω a (cellIdx l v (sh a i s)) -
              gl31 b l K ϑ₀ κ v Y g ω a (cellIdx l v (sh a i s))‖ ^ 2 /
              ((lenCell l L a.val (cellIdx l v (sh a i s) a).val : ℝ) - 1) ^ 2 else 0) =
        ‖gr31 b l K ϑ₀ κ v Y g ω a I - gl31 b l K ϑ₀ κ v Y g ω a I‖ ^ 2 / ((lenA l I a : ℝ) - 1) := by
      intro s hs
      have hterm : ∀ i ∈ Finset.range (lenA l I a),
          (if cellIdx l v (sh a i s) = cellIdx l v (sh a i s + ee a) then
            ‖gr31 b l K ϑ₀ κ v Y g ω a (cellIdx l v (sh a i s)) -
              gl31 b l K ϑ₀ κ v Y g ω a (cellIdx l v (sh a i s))‖ ^ 2 /
              ((lenCell l L a.val (cellIdx l v (sh a i s) a).val : ℝ) - 1) ^ 2 else 0) =
          if i < lenA l I a - 1 then
            ‖gr31 b l K ϑ₀ κ v Y g ω a I - gl31 b l K ϑ₀ κ v Y g ω a I‖ ^ 2 / ((lenA l I a : ℝ) - 1) ^ 2 else 0 := by
        intro i hi
        have hilt : i < lenA l I a := Finset.mem_range.mp hi
        obtain ⟨hidx, hpos⟩ := pos_first l hl1 hL v I a hI s hs i hilt
        have hstep_iff : cellIdx l v (sh a i s) = cellIdx l v (sh a i s + ee a) ↔ i < lenA l I a - 1 := by
          rcases cell_step l hl1 hL v a (sh a i s) with ⟨hc, hp⟩ | ⟨hc, hp, -, -, -⟩
          · have hlt' := cellPos_lt l hl1 (by omega) v (sh a i s + ee a) a
            rw [← hc, hp, hidx, hpos] at hlt'
            unfold lenA
            exact ⟨fun _ => by omega, fun _ => hc⟩
          · rw [hidx, hpos] at hp
            unfold lenA
            exact ⟨fun h => absurd h hc, fun h => by omega⟩
        by_cases hlt : i < lenA l I a - 1
        · rw [ite_eq_left (hstep_iff.mpr hlt), ite_eq_left hlt, hidx]; rfl
        · rw [ite_eq_right (mt hstep_iff.mp hlt), ite_eq_right hlt]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hflt : (Finset.range (lenA l I a)).filter (fun i => i < lenA l I a - 1) =
          Finset.range (lenA l I a - 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hflt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hcast : ((lenA l I a - 1 : ℕ) : ℝ) = (lenA l I a : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ lenA l I a), Nat.cast_one]
      rw [hcast]
      have hne : (lenA l I a : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    ring
  · rw [ite_eq_right hI]
    refine Finset.sum_eq_zero fun x _ => ?_
    refine ite_eq_right fun (hx : cellIdx l v x = I) => hI (hx ▸ valid_cellIdx l hl1 (by omega) v x)

/-- Pointwise comparison between `∑ x, ‖gr31 - gl31‖² / l²` and the interior gradient energy. -/
lemma sum_inCell_sq_le_four_grad {b l K : ℕ} {ϑ₀ κ : ℝ} {v : T2 L} {Y : Finset (T2 L)}
    {g : T2 L → Cfg (T2 L) → ℂ} {ω : T2 L → Label (T2 L)} {a : Fin 2}
    (hl : 5 ≤ l) (hL : 2 * l ≤ L) :
    ∑ x : T2 L,
      ‖gr31 b l K ϑ₀ κ v Y g ω a (cellIdx l v x) - gl31 b l K ϑ₀ κ v Y g ω a (cellIdx l v x)‖ ^ 2 / (l : ℝ) ^ 2 ≤
    4 * ∑ x : T2 L, (if cellIdx l v x = cellIdx l v (x + ee a) then
      ‖gr31 b l K ϑ₀ κ v Y g ω a (cellIdx l v x) - gl31 b l K ϑ₀ κ v Y g ω a (cellIdx l v x)‖ ^ 2 /
        ((lenCell l L a.val (cellIdx l v x a).val : ℝ) - 1) ^ 2 else 0) := by
  have hl1 : 1 ≤ l := by omega
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  rw [sum_inCell_grad_eq hl hL, Finset.mul_sum]
  have hfiber : ∑ x : T2 L,
      ‖gr31 b l K ϑ₀ κ v Y g ω a (cellIdx l v x) - gl31 b l K ϑ₀ κ v Y g ω a (cellIdx l v x)‖ ^ 2 / (l : ℝ) ^ 2 =
      ∑ I : T2 L, ∑ x : T2 L, if cellIdx l v x = I then
        ‖gr31 b l K ϑ₀ κ v Y g ω a (cellIdx l v x) - gl31 b l K ϑ₀ κ v Y g ω a (cellIdx l v x)‖ ^ 2 / (l : ℝ) ^ 2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite_eq]; simp
  rw [hfiber]
  refine Finset.sum_le_sum fun I _ => ?_
  by_cases hI : ValidCell l I
  · rw [ite_eq_left hI]
    have hcard := (card_cross l hl1 hL v I a hI).2.2.1
    have hlb := len_bounds l hl1 (by omega) I a hI
    have hsum : ∑ x : T2 L, (if cellIdx l v x = I then
        ‖gr31 b l K ϑ₀ κ v Y g ω a (cellIdx l v x) - gl31 b l K ϑ₀ κ v Y g ω a (cellIdx l v x)‖ ^ 2 / (l : ℝ) ^ 2 else 0) =
        ((cross l v I a).card : ℝ) * (lenA l I a : ℝ) / (l : ℝ) ^ 2 *
          ‖gr31 b l K ϑ₀ κ v Y g ω a I - gl31 b l K ϑ₀ κ v Y g ω a I‖ ^ 2 := by
      have h1 : ∀ x : T2 L, (if cellIdx l v x = I then
          ‖gr31 b l K ϑ₀ κ v Y g ω a (cellIdx l v x) - gl31 b l K ϑ₀ κ v Y g ω a (cellIdx l v x)‖ ^ 2 / (l : ℝ) ^ 2 else 0) =
          if cellIdx l v x = I then
            ‖gr31 b l K ϑ₀ κ v Y g ω a I - gl31 b l K ϑ₀ κ v Y g ω a I‖ ^ 2 / (l : ℝ) ^ 2 else 0 := by
        intro x; split_ifs with hx <;> simp [hx]
      rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.sum_filter]
      change ∑ _x ∈ fullCell l v I, _ = _
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      push_cast; ring
    rw [hsum]
    have hd1 : (4 : ℝ) ≤ (lenA l I a : ℝ) - 1 := by
      have : (5 : ℝ) ≤ (lenA l I a : ℝ) := by exact_mod_cast (hl.trans hlb.1)
      linarith
    have hd2 : (lenA l I a : ℝ) ≤ 2 * (l : ℝ) := by exact_mod_cast hlb.2.1
    have hcoef : (lenA l I a : ℝ) / (l : ℝ) ^ 2 ≤ 4 / ((lenA l I a : ℝ) - 1) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg (cross l v I a).card)
    have hmul2 := mul_le_mul_of_nonneg_right hmul
      (sq_nonneg ‖gr31 b l K ϑ₀ κ v Y g ω a I - gl31 b l K ϑ₀ κ v Y g ω a I‖)
    have hlhs : ((cross l v I a).card : ℝ) * (lenA l I a : ℝ) / (l : ℝ) ^ 2 *
        ‖gr31 b l K ϑ₀ κ v Y g ω a I - gl31 b l K ϑ₀ κ v Y g ω a I‖ ^ 2 =
        ((cross l v I a).card : ℝ) * ((lenA l I a : ℝ) / (l : ℝ) ^ 2) *
        ‖gr31 b l K ϑ₀ κ v Y g ω a I - gl31 b l K ϑ₀ κ v Y g ω a I‖ ^ 2 := by ring
    have hrhs : ((cross l v I a).card : ℝ) * (4 / ((lenA l I a : ℝ) - 1)) *
        ‖gr31 b l K ϑ₀ κ v Y g ω a I - gl31 b l K ϑ₀ κ v Y g ω a I‖ ^ 2 =
        4 * (((cross l v I a).card : ℝ) / ((lenA l I a : ℝ) - 1) *
        ‖gr31 b l K ϑ₀ κ v Y g ω a I - gl31 b l K ϑ₀ κ v Y g ω a I‖ ^ 2) := by ring
    rw [hlhs, ← hrhs]
    exact hmul2
  · rw [ite_eq_right hI, mul_zero]
    refine le_of_eq (Finset.sum_eq_zero fun x _ => ?_)
    exact ite_eq_right fun (hx : cellIdx l v x = I) => hI (hx ▸ valid_cellIdx l hl1 (by omega) v x)

private lemma regCell_imp_sec_useCell {r l : ℕ} {v : T2 L} {Y : Finset (T2 L)}
    {ω : T2 L → Label (T2 L)} {κ : ℝ} {x : T2 L}
    (hl : 1 ≤ l) (hL : l ≤ L) (hreg : RegCell r l v Y ω κ (cellIdx l v x)) :
    Sec l v (useCell l v Y κ) ω x := by
  unfold Sec useCell
  refine ⟨?_, ?_⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨hzY, hzfc⟩ := Finset.mem_inter.mp hz
    exact hreg.1 z hzY (Finset.mem_filter.mp hzfc).2
  · have hfc : l ^ 2 ≤ (fullCell l v (cellIdx l v x)).card := (Flex.card_fullCell l hl hL v x).1
    have hfcR : (l : ℝ) ^ 2 ≤ ((fullCell l v (cellIdx l v x)).card : ℝ) := by exact_mod_cast hfc
    calc ((ω (cellIdx l v x)).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 := hreg.2.1
      _ ≤ 4 * κ ^ 2 * ((fullCell l v (cellIdx l v x)).card : ℝ) := by nlinarith [sq_nonneg κ]

private lemma freeE_betaUse_eq {l : ℕ} {v : T2 L} {Y : Finset (T2 L)}
    {g : T2 L → Cfg (T2 L) → ℂ} {ω : T2 L → Label (T2 L)} {κ : ℝ} :
    freeE l v ω (fun x => if Sec l v (useCell l v Y κ) ω x then amplAt l v Y g ω x else 0) =
      freeP l v (useCell l v Y κ) ω (amplAt l v Y g ω) := by
  unfold freeE freeP
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases hf : freeBond l v ω a x
  · have hsec : Sec l v (useCell l v Y κ) ω (x + ee a) ↔ Sec l v (useCell l v Y κ) ω x := by
      unfold Sec; rw [hf.1]
    by_cases hs : Sec l v (useCell l v Y κ) ω x
    · rw [ite_eq_left hf, ite_eq_left hs, ite_eq_left hf]
      dsimp only
      rw [ite_eq_left (hsec.mpr hs), ite_eq_left hs]
    · rw [ite_eq_left hf, ite_eq_right hs]
      dsimp only
      rw [ite_eq_right (mt hsec.mp hs), ite_eq_right hs, sub_self,
        norm_zero, zero_pow two_ne_zero]
  · rw [ite_eq_right hf]
    by_cases hs : Sec l v (useCell l v Y κ) ω x <;> simp [hs, hf]

private lemma dipE_betaUse_eq {b l : ℕ} (hb : 1 ≤ b) {v : T2 L} {Y : Finset (T2 L)}
    {g : T2 L → Cfg (T2 L) → ℂ} {ω : T2 L → Label (T2 L)} {κ : ℝ} :
    dipE b l v Y ω (fun x => if Sec l v (useCell l v Y κ) ω x then amplAt l v Y g ω x else 0) =
      dipP b l v Y (useCell l v Y κ) ω (amplAt l v Y g ω) := by
  unfold dipE dipP
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hfi : Flipped l v ω y ∧ Isolated b l v Y ω y
  · rw [ite_eq_left hfi]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hnear_p : Near (2 * b) y (y + ee a) := by
      refine ⟨Pi.single a 1, fun j => ?_, by funext j; by_cases hj : j = a <;> simp [hj, ee]⟩
      by_cases hj : j = a
      · subst hj; simp; omega
      · simp [hj]
    have hnear_m : Near (2 * b) y (y - ee a) := by
      refine ⟨Pi.single a (-1), fun j => ?_, by funext j; by_cases hj : j = a <;> simp [hj, ee, sub_eq_add_neg]⟩
      by_cases hj : j = a
      · subst hj; simp; omega
      · simp [hj]
    have hcp : cellIdx l v (y + ee a) = cellIdx l v y := (hfi.2 _ hnear_p).1
    have hcm : cellIdx l v (y - ee a) = cellIdx l v y := (hfi.2 _ hnear_m).1
    have hsp : Sec l v (useCell l v Y κ) ω (y + ee a) ↔ Sec l v (useCell l v Y κ) ω y := by
      unfold Sec; rw [hcp]
    have hsm : Sec l v (useCell l v Y κ) ω (y - ee a) ↔ Sec l v (useCell l v Y κ) ω y := by
      unfold Sec; rw [hcm]
    rw [ite_eq_left hfi.1]
    by_cases hs : Sec l v (useCell l v Y κ) ω y
    · rw [ite_eq_left hs, ite_eq_left hfi.2]
      dsimp only
      rw [ite_eq_left (hsp.mpr hs), ite_eq_left (hsm.mpr hs)]
    · rw [ite_eq_right hs]
      dsimp only
      rw [ite_eq_right (mt hsp.mp hs), ite_eq_right (mt hsm.mp hs),
        sub_self, norm_zero, zero_pow two_ne_zero]
  · rw [ite_eq_right hfi]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hf : Flipped l v ω y
    · have hi : ¬Isolated b l v Y ω y := fun hi => hfi ⟨hf, hi⟩
      rw [ite_eq_left hf]
      split_ifs <;> simp
    · rw [ite_eq_right hf]

omit [Mesh] in
private lemma sq_add_le_eps {δ : ℝ} (hδ : 0 < δ) (p q : ℝ) :
    (p + q) ^ 2 ≤ (1 + δ) * p ^ 2 + (1 + δ⁻¹) * q ^ 2 := by
  have h : (1 + δ) * p ^ 2 + (1 + δ⁻¹) * q ^ 2 - (p + q) ^ 2 = δ⁻¹ * (δ * p - q) ^ 2 := by
    field_simp; ring
  have hnn : 0 ≤ δ⁻¹ * (δ * p - q) ^ 2 := by positivity
  linarith

/-- Pointwise bound on the interior gradient energy for one label `ω`. -/
private lemma end_grad_pointwise {b l K : ℕ} {ϑ₀ κ δ : ℝ} {v : T2 L} {Y : Finset (T2 L)}
    {g : T2 L → Cfg (T2 L) → ℂ} {ω : T2 L → Label (T2 L)}
    (hl : 5 ≤ l) (hL : 2 * l ≤ L) (hK1 : 4 * l ≤ 2 ^ K) (hK2 : 2 ^ K ≤ 16 * l)
    (hκ : 0 < κ) (hϑ : 0 < ϑ₀) (hδ : 0 < δ)
    (hsmall : C_line b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ)) ≤ 1 / 4)
    (M : (T2 L → ℂ) →ₗ[ℂ] (T2 L → ℂ))
    (hM_supp : ∀ β x, M β x ≠ β x → ∃ y, Flipped l v ω y ∧ Isolated b l v Y ω y ∧ Near (b - 1) y x) :
    let θ := C_line b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ))
    let β_use : T2 L → ℂ := fun x => if Sec l v (useCell l v Y κ) ω x then amplAt l v Y g ω x else 0
    ∑ a : Fin 2, ∑ x : T2 L, (if cellIdx l v x = cellIdx l v (x + ee a) then
      ‖gr31 b l K ϑ₀ κ v Y g ω a (cellIdx l v x) - gl31 b l K ϑ₀ κ v Y g ω a (cellIdx l v x)‖ ^ 2 /
        ((lenCell l L a.val (cellIdx l v x a).val : ℝ) - 1) ^ 2 else 0) ≤
    (1 + δ) / (1 - θ) * freeStarE b l v Y ω (M β_use) +
      (1 + δ⁻¹) / (1 - θ) * (20 * ϑ₀) * ∑ a : Fin 2, jumpTotal l v a K (badSite b l v ω) (amplAt l v Y g ω) := by
  intro θ β_use
  have hl1 : 1 ≤ l := by omega
  have hKpos : 1 ≤ K := by
    by_contra h; have : K = 0 := by omega
    rw [this] at hK1; omega
  have hθ1 : 0 < 1 - θ := by linarith
  have hM_eq : ∀ x, ¬badSite b l v ω x → M β_use x = β_use x := by
    intro x hnb
    by_contra hne
    obtain ⟨y, hyf, hyi, hyn⟩ := hM_supp β_use x hne
    have hyn2 : Near (2 * b) y x := by
      rcases hyn with ⟨u, hu, rfl⟩
      exact ⟨u, fun j => (hu j).trans (by exact_mod_cast (show b - 1 ≤ 2 * b by omega)), rfl⟩
    exact hnb ⟨y, (hyi x hyn2).1.symm, hyf, hyn2⟩
  -- For each direction `a`, bound the sum by regular bonds + jumps
  have hdir : ∀ a : Fin 2,
      ∑ x : T2 L, (if cellIdx l v x = cellIdx l v (x + ee a) then
        ‖gr31 b l K ϑ₀ κ v Y g ω a (cellIdx l v x) - gl31 b l K ϑ₀ κ v Y g ω a (cellIdx l v x)‖ ^ 2 /
          ((lenCell l L a.val (cellIdx l v x a).val : ℝ) - 1) ^ 2 else 0) ≤
      (1 + δ) / (1 - θ) * (∑ x : T2 L, if freeBond l v ω a x ∨ (Flipped l v ω x ∧ Isolated b l v Y ω x) ∨
        (Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a)) then
        ‖M β_use (x + ee a) - M β_use x‖ ^ 2 else 0) +
      (1 + δ⁻¹) / (1 - θ) * (20 * ϑ₀) * jumpTotal l v a K (badSite b l v ω) (amplAt l v Y g ω) := by
    intro a
    rw [sum_inCell_grad_eq hl hL]
    -- Per-cell bound via Cauchy-Schwarz over `goodLines` and telescoping
    have hcell : ∀ I : T2 L,
        (if ValidCell l I then ((cross l v I a).card : ℝ) / ((lenA l I a : ℝ) - 1) *
          ‖gr31 b l K ϑ₀ κ v Y g ω a I - gl31 b l K ϑ₀ κ v Y g ω a I‖ ^ 2 else 0) ≤
        (1 + δ) / (1 - θ) * (∑ x : T2 L, if cellIdx l v x = I ∧
          (freeBond l v ω a x ∨ (Flipped l v ω x ∧ Isolated b l v Y ω x) ∨
            (Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a))) then
          ‖M β_use (x + ee a) - M β_use x‖ ^ 2 else 0) +
        (1 + δ⁻¹) / (1 - θ) * (20 * ϑ₀) *
          ∑ s ∈ cross l v I a, (if cellPos l v a s = 0 ∧ 4 * (lineBad l v a K (badSite b l v ω) s).card ≤ 2 ^ (K - 1) then
            ∑ i ∈ Fill.jset (lineBad l v a K (badSite b l v ω) s) K
              (fun p => amplAt l v Y g ω (onLine l v a s p)) (lenS l v a s - 1),
              ‖Fill.fill (lineBad l v a K (badSite b l v ω) s) K
                  (fun p => amplAt l v Y g ω (onLine l v a s p)) (i + 1) -
                Fill.fill (lineBad l v a K (badSite b l v ω) s) K
                  (fun p => amplAt l v Y g ω (onLine l v a s p)) i‖ ^ 2 /
                2 ^ Fill.jlev (lineBad l v a K (badSite b l v ω) s) K i else 0) := by
      intro I
      have hRnn : 0 ≤ (1 + δ) / (1 - θ) * (∑ x : T2 L, if cellIdx l v x = I ∧
          (freeBond l v ω a x ∨ (Flipped l v ω x ∧ Isolated b l v Y ω x) ∨
            (Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a))) then
          ‖M β_use (x + ee a) - M β_use x‖ ^ 2 else 0) +
        (1 + δ⁻¹) / (1 - θ) * (20 * ϑ₀) *
          ∑ s ∈ cross l v I a, (if cellPos l v a s = 0 ∧ 4 * (lineBad l v a K (badSite b l v ω) s).card ≤ 2 ^ (K - 1) then
            ∑ i ∈ Fill.jset (lineBad l v a K (badSite b l v ω) s) K
              (fun p => amplAt l v Y g ω (onLine l v a s p)) (lenS l v a s - 1),
              ‖Fill.fill (lineBad l v a K (badSite b l v ω) s) K
                  (fun p => amplAt l v Y g ω (onLine l v a s p)) (i + 1) -
                Fill.fill (lineBad l v a K (badSite b l v ω) s) K
                  (fun p => amplAt l v Y g ω (onLine l v a s p)) i‖ ^ 2 /
                2 ^ Fill.jlev (lineBad l v a K (badSite b l v ω) s) K i else 0) :=
        add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by
            split_ifs
            · exact Finset.sum_nonneg fun _ _ => by positivity
            · exact le_rfl))
      by_cases hI : ValidCell l I
      swap
      · rw [ite_eq_right hI]; exact hRnn
      rw [ite_eq_left hI]
      by_cases hreg : RegCell (8 * b + 4) l v Y ω κ I
      swap
      · have hg0 : gr31 b l K ϑ₀ κ v Y g ω a I = 0 ∧ gl31 b l K ϑ₀ κ v Y g ω a I = 0 := by
          unfold gr31 gl31; simp [hreg]
        rw [hg0.1, hg0.2, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
        exact hRnn
      have hne := goodLines_nonempty (b := b) (K := K) (ϑ₀ := ϑ₀) a hl hL hK1 hK2 hκ hϑ
        (by linarith) hI hreg
      have hlow := goodLines_card_lower (b := b) (K := K) (ϑ₀ := ϑ₀) a hl hL hK1 hK2 hκ hϑ hI hreg
      set G := goodLines b l K ϑ₀ v ω a I with hG
      have hGpos : (0 : ℝ) < (G.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
      have hlen_ge : 5 ≤ lenA l I a := hl.trans (len_bounds l hl1 (by omega) I a hI).1
      have hlen_le : lenA l I a ≤ 2 * l := (len_bounds l hl1 (by omega) I a hI).2.1
      have hm_pos : (4 : ℝ) ≤ (lenA l I a : ℝ) - 1 := by
        have : (5 : ℝ) ≤ (lenA l I a : ℝ) := by exact_mod_cast hlen_ge
        linarith
      have hdiff_eq : gr31 b l K ϑ₀ κ v Y g ω a I - gl31 b l K ϑ₀ κ v Y g ω a I =
          (∑ s ∈ G, (uFill31 b l K v Y g ω a s (lenA l I a - 1) - uFill31 b l K v Y g ω a s 0)) /
            (G.card : ℂ) := by
        unfold gr31 gl31
        rw [ite_eq_left ⟨hreg, hne⟩, ite_eq_left ⟨hreg, hne⟩, ← sub_div, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsI : cellIdx l v s = I := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
        have hls : lenS l v a s = lenA l I a := by unfold lenS lenA; rw [hsI]
        rw [hls]
      have hcs1 : ‖gr31 b l K ϑ₀ κ v Y g ω a I - gl31 b l K ϑ₀ κ v Y g ω a I‖ ^ 2 ≤
          ((G.card : ℝ)⁻¹) * ∑ s ∈ G,
            ‖uFill31 b l K v Y g ω a s (lenA l I a - 1) - uFill31 b l K v Y g ω a s 0‖ ^ 2 := by
        rw [hdiff_eq, norm_div, Complex.norm_natCast, div_pow]
        have h1 : ‖∑ s ∈ G, (uFill31 b l K v Y g ω a s (lenA l I a - 1) - uFill31 b l K v Y g ω a s 0)‖ ^ 2 ≤
            (G.card : ℝ) * ∑ s ∈ G, ‖uFill31 b l K v Y g ω a s (lenA l I a - 1) - uFill31 b l K v Y g ω a s 0‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans _root_.sq_sum_le_card_mul_sum_sq
        calc ‖∑ s ∈ G, _‖ ^ 2 / (G.card : ℝ) ^ 2
            ≤ ((G.card : ℝ) * ∑ s ∈ G, _) / (G.card : ℝ) ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
          _ = ((G.card : ℝ)⁻¹) * ∑ s ∈ G, _ := by field_simp
      have hratio : ((cross l v I a).card : ℝ) * ((G.card : ℝ)⁻¹) ≤ 1 / (1 - θ) := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ hGpos hθ1, one_mul, mul_comm]
        exact hlow
      have hstep1 : ((cross l v I a).card : ℝ) / ((lenA l I a : ℝ) - 1) *
          ‖gr31 b l K ϑ₀ κ v Y g ω a I - gl31 b l K ϑ₀ κ v Y g ω a I‖ ^ 2 ≤
          (1 / (1 - θ)) * ∑ s ∈ G, (1 / ((lenA l I a : ℝ) - 1)) *
            ‖uFill31 b l K v Y g ω a s (lenA l I a - 1) - uFill31 b l K v Y g ω a s 0‖ ^ 2 := by
        rw [← Finset.mul_sum]
        have h1 := mul_le_mul_of_nonneg_left hcs1 (by positivity : 0 ≤ ((cross l v I a).card : ℝ) / ((lenA l I a : ℝ) - 1))
        refine h1.trans ?_
        have h2 : ((cross l v I a).card : ℝ) / ((lenA l I a : ℝ) - 1) * ((G.card : ℝ)⁻¹) ≤
            (1 / (1 - θ)) * (1 / ((lenA l I a : ℝ) - 1)) := by
          have := mul_le_mul_of_nonneg_right hratio (by positivity : 0 ≤ 1 / ((lenA l I a : ℝ) - 1))
          exact this.trans_eq' (by ring)
        have h3 := mul_le_mul_of_nonneg_right h2
          (Finset.sum_nonneg fun (s : T2 L) (_ : s ∈ G) =>
            sq_nonneg ‖uFill31 b l K v Y g ω a s (lenA l I a - 1) - uFill31 b l K v Y g ω a s 0‖)
        linarith only [h3]
      -- Bound each line `s ∈ G` by telescoping into non-jump + jump bonds
      have hline : ∀ s ∈ G,
          (1 / ((lenA l I a : ℝ) - 1)) *
            ‖uFill31 b l K v Y g ω a s (lenA l I a - 1) - uFill31 b l K v Y g ω a s 0‖ ^ 2 ≤
          (1 + δ) * (∑ i ∈ Finset.range (lenA l I a),
            if freeBond l v ω a (sh a i s) ∨
              (Flipped l v ω (sh a i s) ∧ Isolated b l v Y ω (sh a i s)) ∨
              (Flipped l v ω (sh a i s + ee a) ∧ Isolated b l v Y ω (sh a i s + ee a)) then
              ‖M β_use (sh a i s + ee a) - M β_use (sh a i s)‖ ^ 2 else 0) +
          (1 + δ⁻¹) * (20 * ϑ₀) *
            (if cellPos l v a s = 0 ∧ 4 * (lineBad l v a K (badSite b l v ω) s).card ≤ 2 ^ (K - 1) then
              ∑ i ∈ Fill.jset (lineBad l v a K (badSite b l v ω) s) K
                (fun p => amplAt l v Y g ω (onLine l v a s p)) (lenS l v a s - 1),
                ‖Fill.fill (lineBad l v a K (badSite b l v ω) s) K
                    (fun p => amplAt l v Y g ω (onLine l v a s p)) (i + 1) -
                  Fill.fill (lineBad l v a K (badSite b l v ω) s) K
                    (fun p => amplAt l v Y g ω (onLine l v a s p)) i‖ ^ 2 /
                  2 ^ Fill.jlev (lineBad l v a K (badSite b l v ω) s) K i else 0) := by
        intro s hs
        obtain ⟨hscross, hgood⟩ := Finset.mem_filter.mp hs
        obtain ⟨hsI, hs0⟩ := (Finset.mem_filter.mp hscross).2
        have hls : lenS l v a s = lenA l I a := by unfold lenS lenA; rw [hsI]
        set N := lineBad l v a K (badSite b l v ω) s with hN
        set u : ℕ → ℂ := fun p => amplAt l v Y g ω (onLine l v a s p) with hu
        set U : ℕ → ℂ := Fill.fill N K u with hU
        set m := lenA l I a - 1 with hm
        set J := Fill.jset N K u m with hJ
        set R := Finset.range m \ J with hR
        have hJsub : J ⊆ Finset.range m := Finset.filter_subset _ _
        have htele : U m - U 0 = ∑ i ∈ Finset.range m, (U (i + 1) - U i) :=
          (Finset.sum_range_sub U m).symm
        have hsplit : ‖U m - U 0‖ ≤ (∑ i ∈ R, ‖U (i + 1) - U i‖) + (∑ i ∈ J, ‖U (i + 1) - U i‖) := by
          rw [htele]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          rw [← Finset.sum_sdiff hJsub, add_comm]
        have hsq : ‖U m - U 0‖ ^ 2 ≤
            (1 + δ) * (∑ i ∈ R, ‖U (i + 1) - U i‖) ^ 2 +
            (1 + δ⁻¹) * (∑ i ∈ J, ‖U (i + 1) - U i‖) ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) hsplit 2).trans (sq_add_le_eps hδ _ _)
        -- Part A: regular bonds `i ∈ R`
        have hA : (1 / ((lenA l I a : ℝ) - 1)) * (∑ i ∈ R, ‖U (i + 1) - U i‖) ^ 2 ≤
            ∑ i ∈ Finset.range (lenA l I a),
              if freeBond l v ω a (sh a i s) ∨
                (Flipped l v ω (sh a i s) ∧ Isolated b l v Y ω (sh a i s)) ∨
                (Flipped l v ω (sh a i s + ee a) ∧ Isolated b l v Y ω (sh a i s + ee a)) then
                ‖M β_use (sh a i s + ee a) - M β_use (sh a i s)‖ ^ 2 else 0 := by
          have hRcard : (R.card : ℝ) ≤ (lenA l I a : ℝ) - 1 := by
            have h1 : R.card ≤ m := (Finset.card_le_card Finset.sdiff_subset).trans (by rw [Finset.card_range])
            have h2 : (R.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
            have h3 : (m : ℝ) = (lenA l I a : ℝ) - 1 := by
              rw [hm, Nat.cast_sub (by omega : 1 ≤ lenA l I a), Nat.cast_one]
            linarith
          have hcsR : (∑ i ∈ R, ‖U (i + 1) - U i‖) ^ 2 ≤ ((lenA l I a : ℝ) - 1) * ∑ i ∈ R, ‖U (i + 1) - U i‖ ^ 2 :=
            sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right hRcard
              (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          have hdivR : (1 / ((lenA l I a : ℝ) - 1)) * (∑ i ∈ R, ‖U (i + 1) - U i‖) ^ 2 ≤
              ∑ i ∈ R, ‖U (i + 1) - U i‖ ^ 2 := by
            have hne : (lenA l I a : ℝ) - 1 ≠ 0 := by linarith
            calc (1 / ((lenA l I a : ℝ) - 1)) * (∑ i ∈ R, ‖U (i + 1) - U i‖) ^ 2
                ≤ (1 / ((lenA l I a : ℝ) - 1)) * (((lenA l I a : ℝ) - 1) * ∑ i ∈ R, ‖U (i + 1) - U i‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left hcsR (by positivity)
              _ = ∑ i ∈ R, ‖U (i + 1) - U i‖ ^ 2 := by field_simp
          refine hdivR.trans ?_
          have hRsub : R ⊆ Finset.range (lenA l I a) :=
            Finset.sdiff_subset.trans (Finset.range_subset_range.mpr (Nat.sub_le _ _))
          refine (Finset.sum_le_sum fun i hi => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hRsub fun _ _ _ => by split_ifs <;> positivity)
          obtain ⟨hi_rng, hi_nj⟩ := Finset.mem_sdiff.mp hi
          have hilt : i < m := Finset.mem_range.mp hi_rng
          rcases Fill.fill_other hKpos hgood.2.2.2 u hi_rng hi_nj with heq | ⟨hiN, hi1N, hUi, hUi1⟩
          · dsimp only [U]
            rw [hN, heq, sub_self, norm_zero, zero_pow two_ne_zero]
            split_ifs <;> positivity
          · have hi_lt_d : i < lenS l v a s := by omega
            have hi1_lt_d : i + 1 < lenS l v a s := by omega
            have hi_K : i < 2 ^ K := by omega
            have hi1_K : i + 1 < 2 ^ K := by omega
            have hon_i : onLine l v a s i = sh a i s := by
              unfold onLine; rw [fold_of_lt hi_lt_d]; rfl
            have hon_i1 : onLine l v a s (i + 1) = sh a i s + ee a := by
              unfold onLine; rw [fold_of_lt hi1_lt_d, Ln.stp_succ]; rfl
            have hnb_i : ¬badSite b l v ω (sh a i s) := fun hb =>
              hiN (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_K, by rwa [hon_i]⟩)
            have hnb_i1 : ¬badSite b l v ω (sh a i s + ee a) := fun hb =>
              hi1N (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi1_K, by rwa [hon_i1]⟩)
            have hnf_i : ¬Flipped l v ω (sh a i s) := fun hf => hnb_i (flipped_imp_badSite b l v ω _ hf)
            have hnf_i1 : ¬Flipped l v ω (sh a i s + ee a) := fun hf => hnb_i1 (flipped_imp_badSite b l v ω _ hf)
            have hci : cellIdx l v (sh a i s) = I := (pos_first l hl1 hL v I a hI s hscross i (by omega)).1
            have hci1 : cellIdx l v (sh a i s + ee a) = I := by
              have := (pos_first l hl1 hL v I a hI s hscross (i + 1) (by omega)).1
              have hstep : sh a (i + 1) s = sh a i s + ee a := by
                change Ln.stp a s (i + 1) = Ln.stp a s i + ee a
                exact Ln.stp_succ a s i
              rwa [hstep] at this
            have hfb : freeBond l v ω a (sh a i s) := by
              refine ⟨hci.trans hci1.symm, hnf_i, ?_⟩
              unfold Flipped at hnf_i1
              rwa [hci, ← hci1]
            have hsec_i : Sec l v (useCell l v Y κ) ω (sh a i s) :=
              regCell_imp_sec_useCell hl1 (by omega) (by rwa [hci])
            have hsec_i1 : Sec l v (useCell l v Y κ) ω (sh a i s + ee a) :=
              regCell_imp_sec_useCell hl1 (by omega) (by rwa [hci1])
            rw [ite_eq_left (Or.inl hfb), hM_eq _ hnb_i, hM_eq _ hnb_i1]
            dsimp only [β_use, U]
            rw [ite_eq_left hsec_i, ite_eq_left hsec_i1, hN, hUi, hUi1]
            dsimp only [u]
            rw [hon_i, hon_i1]
        -- Part B: jump bonds `i ∈ J`
        have hB : (1 / ((lenA l I a : ℝ) - 1)) * (∑ i ∈ J, ‖U (i + 1) - U i‖) ^ 2 ≤
            20 * ϑ₀ *
              (if cellPos l v a s = 0 ∧ 4 * (lineBad l v a K (badSite b l v ω) s).card ≤ 2 ^ (K - 1) then
                ∑ i ∈ Fill.jset (lineBad l v a K (badSite b l v ω) s) K
                  (fun p => amplAt l v Y g ω (onLine l v a s p)) (lenS l v a s - 1),
                  ‖Fill.fill (lineBad l v a K (badSite b l v ω) s) K
                      (fun p => amplAt l v Y g ω (onLine l v a s p)) (i + 1) -
                    Fill.fill (lineBad l v a K (badSite b l v ω) s) K
                      (fun p => amplAt l v Y g ω (onLine l v a s p)) i‖ ^ 2 /
                    2 ^ Fill.jlev (lineBad l v a K (badSite b l v ω) s) K i else 0) := by
          rw [ite_eq_left ⟨hs0, hgood.2.2.2⟩, hls]
          have hfj := Fill.fill_jumps (N := N) (K := K) u m
          have hsum_nn : 0 ≤ ∑ i ∈ J, ‖U (i + 1) - U i‖ ^ 2 / 2 ^ Fill.jlev N K i :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hcoef : (1 / ((lenA l I a : ℝ) - 1)) * (16 * (N.card : ℝ)) ≤ 20 * ϑ₀ := by
            have hNle : (N.card : ℝ) ≤ ϑ₀ * (l : ℝ) := hgood.2.2.1
            have hl5 : (5 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
            have hdl : (l : ℝ) ≤ (lenA l I a : ℝ) := by exact_mod_cast (len_bounds l hl1 (by omega) I a hI).1
            rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]
            nlinarith
          calc (1 / ((lenA l I a : ℝ) - 1)) * (∑ i ∈ J, ‖U (i + 1) - U i‖) ^ 2
              ≤ (1 / ((lenA l I a : ℝ) - 1)) * (16 * (N.card : ℝ) *
                  ∑ i ∈ J, ‖U (i + 1) - U i‖ ^ 2 / 2 ^ Fill.jlev N K i) :=
                mul_le_mul_of_nonneg_left hfj (by positivity)
            _ = ((1 / ((lenA l I a : ℝ) - 1)) * (16 * (N.card : ℝ))) *
                  ∑ i ∈ J, ‖U (i + 1) - U i‖ ^ 2 / 2 ^ Fill.jlev N K i := by ring
            _ ≤ 20 * ϑ₀ * ∑ i ∈ J, ‖U (i + 1) - U i‖ ^ 2 / 2 ^ Fill.jlev N K i :=
                mul_le_mul_of_nonneg_right hcoef hsum_nn
        -- Combine A and B
        have hcomb := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / ((lenA l I a : ℝ) - 1))
        have hcombA := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 1 + δ)
        have hcombB := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 1 + δ⁻¹)
        rw [← mul_assoc] at hcombB
        have heA : 1 / ((lenA l I a : ℝ) - 1) * ((1 + δ) * (∑ i ∈ R, ‖U (i + 1) - U i‖) ^ 2) =
            (1 + δ) * (1 / ((lenA l I a : ℝ) - 1) * (∑ i ∈ R, ‖U (i + 1) - U i‖) ^ 2) := by ring
        have heB : 1 / ((lenA l I a : ℝ) - 1) * ((1 + δ⁻¹) * (∑ i ∈ J, ‖U (i + 1) - U i‖) ^ 2) =
            (1 + δ⁻¹) * (1 / ((lenA l I a : ℝ) - 1) * (∑ i ∈ J, ‖U (i + 1) - U i‖) ^ 2) := by ring
        change 1 / ((lenA l I a : ℝ) - 1) * ‖U m - U 0‖ ^ 2 ≤ _
        linarith only [hcomb, hcombA, hcombB, heA, heB]
      -- Sum `hline` over `s ∈ G`, extend `G ⊆ cross`, and reindex via `sum_first`
      refine hstep1.trans ?_
      have hsumG := Finset.sum_le_sum hline
      rw [Finset.sum_add_distrib, ← Finset.mul_sum (s := G) (a := (1 + δ)),
        ← Finset.mul_sum (s := G) (a := (1 + δ⁻¹) * (20 * ϑ₀))] at hsumG
      have hGsub : G ⊆ cross l v I a := Finset.filter_subset _ _
      have hpartA : ∑ s ∈ G, ∑ i ∈ Finset.range (lenA l I a),
          (if freeBond l v ω a (sh a i s) ∨
            (Flipped l v ω (sh a i s) ∧ Isolated b l v Y ω (sh a i s)) ∨
            (Flipped l v ω (sh a i s + ee a) ∧ Isolated b l v Y ω (sh a i s + ee a)) then
            ‖M β_use (sh a i s + ee a) - M β_use (sh a i s)‖ ^ 2 else 0) ≤
          ∑ x : T2 L, if cellIdx l v x = I ∧
            (freeBond l v ω a x ∨ (Flipped l v ω x ∧ Isolated b l v Y ω x) ∨
              (Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a))) then
            ‖M β_use (x + ee a) - M β_use x‖ ^ 2 else 0 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hGsub fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity).trans (le_of_eq ?_)
        rw [← sum_first l hl1 hL v I a hI (fun x =>
          if freeBond l v ω a x ∨ (Flipped l v ω x ∧ Isolated b l v Y ω x) ∨
            (Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a)) then
            ‖M β_use (x + ee a) - M β_use x‖ ^ 2 else 0)]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : cellIdx l v x = I <;> simp [hx]
      have hpartB : ∑ s ∈ G, (if cellPos l v a s = 0 ∧ 4 * (lineBad l v a K (badSite b l v ω) s).card ≤ 2 ^ (K - 1) then
          ∑ i ∈ Fill.jset (lineBad l v a K (badSite b l v ω) s) K
            (fun p => amplAt l v Y g ω (onLine l v a s p)) (lenS l v a s - 1),
            ‖Fill.fill (lineBad l v a K (badSite b l v ω) s) K
                (fun p => amplAt l v Y g ω (onLine l v a s p)) (i + 1) -
              Fill.fill (lineBad l v a K (badSite b l v ω) s) K
                (fun p => amplAt l v Y g ω (onLine l v a s p)) i‖ ^ 2 /
              2 ^ Fill.jlev (lineBad l v a K (badSite b l v ω) s) K i else 0) ≤
          ∑ s ∈ cross l v I a, _ :=
        Finset.sum_le_sum_of_subset_of_nonneg hGsub fun _ _ _ => by
          split_ifs
          · exact Finset.sum_nonneg fun _ _ => by positivity
          · exact le_rfl
      have htot := hsumG.trans (add_le_add (mul_le_mul_of_nonneg_left hpartA (by positivity))
        (mul_le_mul_of_nonneg_left hpartB (by positivity)))
      have hmul := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ 1 / (1 - θ))
      exact hmul.trans_eq (by ring)
    refine (Finset.sum_le_sum fun I _ => hcell I).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity))
      (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (cellIdx l v x)]
      · simp
      · intro I _ hne; exact ite_eq_right fun h => hne h.1.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · unfold jumpTotal
      let fJ (s : T2 L) : ℝ :=
        if cellPos l v a s = 0 ∧ 4 * (lineBad l v a K (badSite b l v ω) s).card ≤ 2 ^ (K - 1) then
          ∑ i ∈ Fill.jset (lineBad l v a K (badSite b l v ω) s) K
            (fun p => amplAt l v Y g ω (onLine l v a s p)) (lenS l v a s - 1),
            ‖Fill.fill (lineBad l v a K (badSite b l v ω) s) K
                (fun p => amplAt l v Y g ω (onLine l v a s p)) (i + 1) -
              Fill.fill (lineBad l v a K (badSite b l v ω) s) K
                (fun p => amplAt l v Y g ω (onLine l v a s p)) i‖ ^ 2 /
              2 ^ Fill.jlev (lineBad l v a K (badSite b l v ω) s) K i else 0
      change ∑ I : T2 L, ∑ s ∈ cross l v I a, fJ s = ∑ s : T2 L, fJ s
      have hS₀ : ∑ I : T2 L, ∑ s ∈ cross l v I a, fJ s =
          ∑ s ∈ Finset.univ.filter (fun s : T2 L => cellPos l v a s = 0), fJ s := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun s : T2 L => cellPos l v a s = 0)
          (t := Finset.univ) (g := cellIdx l v) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr ?_ fun _ _ => rfl
        ext s; simp only [cross, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
      rw [hS₀, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [fJ]
      by_cases hs : cellPos l v a s = 0 <;> simp [hs]
  refine (Finset.sum_le_sum fun a _ => hdir a).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rfl

end Pointwise

/-- **Target 2**: Internal gradient bound for `gl31`, `gr31` summed over `v, Y, a`.
The leading factor `1 + 2 * δ` has explicit universal constant `2` (uniform in `δ`). -/
theorem end_grad_bound (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b → ∃ C_b : ℝ, 0 < C_b ∧
      ∀ [Mesh] (L : ℕ) [NeZero L] (l K : ℕ) (κ ϑ₀ : ℝ) (F : Fam L),
        5 ≤ l → C_b * l ≤ L → 8 * b + 4 ≤ L → 4 * l ≤ 2 ^ K → 2 ^ K ≤ 16 * l →
        0 < κ → κ ≤ 1 / 4 → 0 < ϑ₀ → 4 * ϑ₀ * (l : ℝ) ≤ (2 ^ (K - 1) : ℕ) →
        1 ≤ 3 * κ ^ 2 * (l : ℝ) ^ 2 →
        C_line b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ)) ≤ 1 / 4 →
        (∀ Y, IsHoleFamily Y (F Y)) →
        ∑ v : T2 L, ∑ Y : Finset (T2 L), ∫ ω,
          (∑ a : Fin 2, ∑ x : T2 L,
            if cellIdx l v x = cellIdx l v (x + ee a) then
              ‖gr31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v x) -
                gl31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v x)‖ ^ 2 /
                ((lenCell l L a.val (cellIdx l v x a).val : ℝ) - 1) ^ 2
            else 0) ∂allMeasure (T2 L) (T2 L) ≤
        (1 + 2 * δ) * ∑ v : T2 L, ∑ Y : Finset (T2 L), adjusted l v F b κ δ Y +
          (L : ℝ) ^ 2 * (C_b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ) + ϑ₀ * (K : ℝ) ^ 2 / δ) * kinG F) := by
  obtain ⟨b₁, hb₁⟩ := lemma_4_2 (δ / 1024) (by positivity) (by linarith)
  obtain ⟨Cgap, hCgap, Hgap⟩ := gapSum
  refine ⟨max b₁ 2, le_max_right _ _, ?_⟩
  intro b hb
  obtain ⟨_, _, hL42⟩ := hb₁ b ((le_max_left b₁ 2).trans hb)
  have hb2 : 2 ≤ b := (le_max_right b₁ 2).trans hb
  refine ⟨max (Cgap + 2) (3 * C_line b + 120 * Cgap), by have := C_line_pos b; positivity, ?_⟩
  intro _ L _ l K κ ϑ₀ F hl hCL hL8b hK1 hK2 hκ hκ1 hϑ _ _ hsmall hf
  set C_b := max (Cgap + 2) (3 * C_line b + 120 * Cgap) with hCb
  have hCb_gap : Cgap ≤ C_b := le_trans (by linarith) (le_max_left _ _)
  have hCb_2 : (2 : ℝ) ≤ C_b := le_trans (by linarith) (le_max_left _ _)
  have hCb_big : 3 * C_line b + 120 * Cgap ≤ C_b := le_max_right _ _
  have hL2 : 2 * l ≤ L := by
    have : (2 : ℝ) * l ≤ L := by nlinarith
    exact_mod_cast this
  have hLgap : Cgap * l ≤ L := by nlinarith
  set θ := C_line b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ)) with hθ
  have hθ_pos : 0 < θ := by
    have := C_line_pos b
    have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
    positivity
  have hθ1 : 0 < 1 - θ := by linarith
  have hδ1024 : 0 < 1 - δ / 1024 := by linarith
  -- Algebraic coefficient bounds
  have hcoef_main : (1 + δ) / ((1 - θ) * (1 - δ / 1024)) ≤ 1 + 2 * δ + 3 * θ := by
    rw [div_le_iff₀ (mul_pos hθ1 hδ1024)]
    nlinarith [sq_nonneg δ, sq_nonneg θ, mul_nonneg hδ.le hθ_pos.le]
  have hcoef_jump : (1 + δ⁻¹) / (1 - θ) * (20 * ϑ₀) ≤ 60 * ϑ₀ / δ := by
    have h1 : 1 + δ⁻¹ ≤ 2 / δ := by
      rw [inv_eq_one_div, add_div' _ _ _ hδ.ne', div_le_div_iff_of_pos_right hδ]
      linarith
    have h2 : 1 / (1 - θ) ≤ 4 / 3 := by
      rw [div_le_div_iff₀ hθ1 (by norm_num)]; linarith
    have h3 : (1 + δ⁻¹) / (1 - θ) ≤ 8 / (3 * δ) := by
      calc (1 + δ⁻¹) / (1 - θ) = (1 + δ⁻¹) * (1 / (1 - θ)) := by ring
        _ ≤ (2 / δ) * (4 / 3) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 8 / (3 * δ) := by ring
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 20 * ϑ₀)
    have h5 : 8 / (3 * δ) * (20 * ϑ₀) ≤ 60 * ϑ₀ / δ := by
      rw [show 8 / (3 * δ) * (20 * ϑ₀) = (160 / 3) * (ϑ₀ / δ) by ring,
          show 60 * ϑ₀ / δ = 60 * (ϑ₀ / δ) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact h4.trans h5
  -- Per `(v, Y)` integral bound
  have hone : ∀ v Y,
      ∫ ω, (∑ a : Fin 2, ∑ x : T2 L,
        if cellIdx l v x = cellIdx l v (x + ee a) then
          ‖gr31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v x) -
            gl31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v x)‖ ^ 2 /
            ((lenCell l L a.val (cellIdx l v x a).val : ℝ) - 1) ^ 2
        else 0) ∂allMeasure (T2 L) (T2 L) ≤
      (1 + 2 * δ + 3 * θ) * adjusted l v F b κ δ Y +
        (60 * ϑ₀ / δ) * ∑ a : Fin 2,
          ∫ ω, jumpTotal l v a K (badSite b l v ω) (amplAt l v Y (F Y) ω) ∂allMeasure (T2 L) (T2 L) := by
    intro v Y
    have hsp := energy_split b l v Y (useCell l v Y κ) (F Y) (by omega) (by omega) hL8b (hf Y)
      (δ / 1024) (by positivity) (by linarith)
    have iFree := hsp.1
    have iDip := hsp.2.1
    have iJump : ∀ a : Fin 2, Integrable
        (fun ω => jumpTotal l v a K (badSite b l v ω) (amplAt l v Y (F Y) ω))
        (allMeasure (T2 L) (T2 L)) := fun a =>
      (Hgap L l K a F (fun v _ B x => badSiteB b l v B x) hl hLgap hK1 hK2 hf
        (fun v _ ω x hf' => flipped_imp_badSite b l v ω x hf')).1 v Y
    set α₁ := (1 + δ) / ((1 - θ) * (1 - δ / 1024)) with hα₁
    set α₂ := (1 + δ⁻¹) / (1 - θ) * (20 * ϑ₀) with hα₂
    have iRHS : Integrable (fun ω =>
        α₁ * (freeP l v (useCell l v Y κ) ω (amplAt l v Y (F Y) ω) -
          (1 - δ / 1024) * kap0 * dipP b l v Y (useCell l v Y κ) ω (amplAt l v Y (F Y) ω)) +
        α₂ * ∑ a : Fin 2, jumpTotal l v a K (badSite b l v ω) (amplAt l v Y (F Y) ω))
        (allMeasure (T2 L) (T2 L)) :=
      ((iFree.sub (iDip.const_mul _)).const_mul α₁).add
        ((integrable_finsetSum _ fun a _ => iJump a).const_mul α₂)
    have hpt : ∀ ω,
        (∑ a : Fin 2, ∑ x : T2 L,
          if cellIdx l v x = cellIdx l v (x + ee a) then
            ‖gr31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v x) -
              gl31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v x)‖ ^ 2 /
              ((lenCell l L a.val (cellIdx l v x a).val : ℝ) - 1) ^ 2
          else 0) ≤
        α₁ * (freeP l v (useCell l v Y κ) ω (amplAt l v Y (F Y) ω) -
          (1 - δ / 1024) * kap0 * dipP b l v Y (useCell l v Y κ) ω (amplAt l v Y (F Y) ω)) +
        α₂ * ∑ a : Fin 2, jumpTotal l v a K (badSite b l v ω) (amplAt l v Y (F Y) ω) := by
      intro ω
      obtain ⟨M, hM_supp, hM_est⟩ := hL42 L l v Y ω hL8b
      set β_use : T2 L → ℂ := fun x =>
        if Sec l v (useCell l v Y κ) ω x then amplAt l v Y (F Y) ω x else 0
      have hβ0 : ∀ y, Flipped l v ω y → β_use y = 0 := fun y hy => by
        dsimp only [β_use]
        split_ifs
        · exact amplAt_eq_zero_of_flipped hy
        · rfl
      have h42 := (hM_est β_use hβ0).1
      rw [freeE_betaUse_eq, dipE_betaUse_eq (by omega)] at h42
      have hstar : freeStarE b l v Y ω (M β_use) ≤
          (1 / (1 - δ / 1024)) * (freeP l v (useCell l v Y κ) ω (amplAt l v Y (F Y) ω) -
            (1 - δ / 1024) * kap0 * dipP b l v Y (useCell l v Y κ) ω (amplAt l v Y (F Y) ω)) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hδ1024]
        linarith
      have hpw := end_grad_pointwise (g := F Y) hl hL2 hK1 hK2 hκ hϑ hδ hsmall M hM_supp
      refine hpw.trans (add_le_add ?_ le_rfl)
      have h1 := mul_le_mul_of_nonneg_left hstar (by positivity : 0 ≤ (1 + δ) / (1 - θ))
      refine h1.trans_eq ?_
      rw [hα₁, ← mul_assoc, div_mul_div_comm, mul_one]
    have hint := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun ω => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs <;> positivity)
      iRHS (Filter.Eventually.of_forall hpt)
    erw [integral_add ((iFree.sub (iDip.const_mul _)).const_mul α₁)
        ((integrable_finsetSum _ fun a _ => iJump a).const_mul α₂),
      integral_const_mul, integral_sub iFree (iDip.const_mul _), integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun a _ => iJump a] at hint
    -- Show `0 ≤ adjusted l v F b κ δ Y` from `lemma_4_2`
    have hadj_nn : 0 ≤ adjusted l v F b κ δ Y := by
      unfold adjusted
      rw [← integral_const_mul, ← integral_sub iFree (iDip.const_mul _)]
      refine integral_nonneg fun ω => ?_
      obtain ⟨M, _, hM_est⟩ := hL42 L l v Y ω hL8b
      set β_use : T2 L → ℂ := fun x =>
        if Sec l v (useCell l v Y κ) ω x then amplAt l v Y (F Y) ω x else 0
      have hβ0 : ∀ y, Flipped l v ω y → β_use y = 0 := fun y hy => by
        dsimp only [β_use]; split_ifs; exact amplAt_eq_zero_of_flipped hy; rfl
      have h42 := (hM_est β_use hβ0).1
      rw [freeE_betaUse_eq, dipE_betaUse_eq (by omega)] at h42
      have hsnn : 0 ≤ freeStarE b l v Y ω (M β_use) := by
        unfold freeStarE
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      change 0 ≤ freeP l v (useCell l v Y κ) ω (amplAt l v Y (F Y) ω) -
        (1 - δ / 1024) * kap0 * dipP b l v Y (useCell l v Y κ) ω (amplAt l v Y (F Y) ω)
      nlinarith only [h42, hsnn, hδ1024]
    have hjump_nn : 0 ≤ ∑ a : Fin 2,
        ∫ ω, jumpTotal l v a K (badSite b l v ω) (amplAt l v Y (F Y) ω) ∂allMeasure (T2 L) (T2 L) :=
      Finset.sum_nonneg fun a _ => integral_nonneg fun ω => by
        unfold jumpTotal
        exact Finset.sum_nonneg fun _ _ => by
          split_ifs
          · exact Finset.sum_nonneg fun _ _ => by positivity
          · exact le_rfl
    exact hint.trans (add_le_add (mul_le_mul_of_nonneg_right hcoef_main hadj_nn)
      (mul_le_mul_of_nonneg_right hcoef_jump hjump_nn))
  -- Sum over `v, Y`
  refine (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun Y _ => hone v Y).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Bound `3 * θ * ∑ v, ∑ Y, adjusted ≤ 3 * θ * L² * kinG F`
  have hadj_le : ∑ v : T2 L, ∑ Y : Finset (T2 L), adjusted l v F b κ δ Y ≤ (L : ℝ) ^ 2 * kinG F := by
    have h1 : ∀ v : T2 L, ∑ Y : Finset (T2 L), adjusted l v F b κ δ Y ≤ kinG F := by
      intro v
      unfold kinG
      refine Finset.sum_le_sum fun Y _ => ?_
      have hi := internal_one l v Y F b κ δ (by omega) (by omega) hL8b (hf Y) hδ hδ1
      have hG := avgG_nn l v Y F b κ
      have hR := avgR_nn l v Y F κ
      have hα : (0 : ℝ) ≤ alpha0 := by unfold alpha0; norm_num
      linarith [mul_nonneg hα hG]
    calc ∑ v : T2 L, ∑ Y : Finset (T2 L), adjusted l v F b κ δ Y
        ≤ ∑ _v : T2 L, kinG F := Finset.sum_le_sum fun v _ => h1 v
      _ = (Fintype.card (T2 L) : ℝ) * kinG F := by simp
      _ = (L : ℝ) ^ 2 * kinG F := by simp [ZMod.card]
  -- Bound jump sum via `gapSum`
  have hjump_le : ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a : Fin 2,
      ∫ ω, jumpTotal l v a K (badSite b l v ω) (amplAt l v Y (F Y) ω) ∂allMeasure (T2 L) (T2 L) ≤
      2 * ((L : ℝ) ^ 2 * (Cgap * (K : ℝ) ^ 2 * kinG F)) := by
    have hswap : ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a : Fin 2,
        ∫ ω, jumpTotal l v a K (badSite b l v ω) (amplAt l v Y (F Y) ω) ∂allMeasure (T2 L) (T2 L) =
        ∑ a : Fin 2, ∑ v : T2 L, ∑ Y : Finset (T2 L),
          ∫ ω, jumpTotal l v a K (badSite b l v ω) (amplAt l v Y (F Y) ω) ∂allMeasure (T2 L) (T2 L) := by
      rw [← Finset.sum_product', Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_product ..
    rw [hswap, Fin.sum_univ_two]
    have hga : ∀ a : Fin 2, ∑ v : T2 L, ∑ Y : Finset (T2 L),
        ∫ ω, jumpTotal l v a K (badSite b l v ω) (amplAt l v Y (F Y) ω) ∂allMeasure (T2 L) (T2 L) ≤
        (L : ℝ) ^ 2 * (Cgap * (K : ℝ) ^ 2 * kinG F) := fun a =>
      (Hgap L l K a F (fun v _ B x => badSiteB b l v B x) hl hLgap hK1 hK2 hf
        (fun v _ ω x hf' => flipped_imp_badSite b l v ω x hf')).2
    linarith [hga 0, hga 1]
  have hkin := kinG_nonneg F
  have h1 : (1 + 2 * δ + 3 * θ) * ∑ v : T2 L, ∑ Y : Finset (T2 L), adjusted l v F b κ δ Y ≤
      (1 + 2 * δ) * ∑ v : T2 L, ∑ Y : Finset (T2 L), adjusted l v F b κ δ Y +
        3 * θ * ((L : ℝ) ^ 2 * kinG F) := by
    have := mul_le_mul_of_nonneg_left hadj_le (by positivity : 0 ≤ 3 * θ)
    linarith
  have h2 : 60 * ϑ₀ / δ * ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a : Fin 2,
      ∫ ω, jumpTotal l v a K (badSite b l v ω) (amplAt l v Y (F Y) ω) ∂allMeasure (T2 L) (T2 L) ≤
      (L : ℝ) ^ 2 * (120 * Cgap * (ϑ₀ * (K : ℝ) ^ 2 / δ) * kinG F) := by
    have := mul_le_mul_of_nonneg_left hjump_le (by positivity : 0 ≤ 60 * ϑ₀ / δ)
    exact this.trans_eq (by ring)
  refine (add_le_add h1 h2).trans ?_
  have h3 : 3 * θ * ((L : ℝ) ^ 2 * kinG F) +
      (L : ℝ) ^ 2 * (120 * Cgap * (ϑ₀ * (K : ℝ) ^ 2 / δ) * kinG F) ≤
      (L : ℝ) ^ 2 * (C_b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ) + ϑ₀ * (K : ℝ) ^ 2 / δ) * kinG F) := by
    have hLkin : 0 ≤ (L : ℝ) ^ 2 * kinG F := by positivity
    have hterm1 : 0 ≤ κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ) := by positivity
    have hterm2 : 0 ≤ ϑ₀ * (K : ℝ) ^ 2 / δ := by positivity
    have hc1 : 3 * C_line b ≤ C_b := by linarith
    have hc2 : 120 * Cgap ≤ C_b := by have := C_line_pos b; linarith
    rw [hθ]
    have hpart := add_le_add (mul_le_mul_of_nonneg_right hc1 hterm1)
      (mul_le_mul_of_nonneg_right hc2 hterm2)
    have hpart2 := mul_le_mul_of_nonneg_left hpart hLkin
    linarith
  linarith

/-- Corollary of Target 2: bound on `∑ x, ‖gr31 - gl31‖² / l²` (used in `coarse_line_bound`). -/
theorem end_grad_sq_bound (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b → ∃ C_b : ℝ, 0 < C_b ∧
      ∀ [Mesh] (L : ℕ) [NeZero L] (l K : ℕ) (κ ϑ₀ : ℝ) (F : Fam L),
        5 ≤ l → C_b * l ≤ L → 8 * b + 4 ≤ L → 4 * l ≤ 2 ^ K → 2 ^ K ≤ 16 * l →
        0 < κ → κ ≤ 1 / 4 → 0 < ϑ₀ → 4 * ϑ₀ * (l : ℝ) ≤ (2 ^ (K - 1) : ℕ) →
        1 ≤ 3 * κ ^ 2 * (l : ℝ) ^ 2 →
        C_line b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ)) ≤ 1 / 4 →
        (∀ Y, IsHoleFamily Y (F Y)) →
        ∑ v : T2 L, ∑ Y : Finset (T2 L), ∫ ω,
          (∑ a : Fin 2, ∑ x : T2 L,
            ‖gr31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v x) -
              gl31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v x)‖ ^ 2 / (l : ℝ) ^ 2)
          ∂allMeasure (T2 L) (T2 L) ≤
        4 * ((1 + 2 * δ) * ∑ v : T2 L, ∑ Y : Finset (T2 L), adjusted l v F b κ δ Y +
          (L : ℝ) ^ 2 * (C_b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ) + ϑ₀ * (K : ℝ) ^ 2 / δ) * kinG F)) := by
  obtain ⟨b₀, hb₀, H⟩ := end_grad_bound δ hδ hδ1
  refine ⟨b₀, hb₀, ?_⟩
  intro b hb
  obtain ⟨C_b, hCb, Hb⟩ := H b hb
  refine ⟨max C_b 2, by positivity, ?_⟩
  intro _ L _ l K κ ϑ₀ F hl hCL hL8b hK1 hK2 hκ hκ1 hϑ hϑK hκl hsmall hf
  have hCb_le : C_b ≤ max C_b 2 := le_max_left _ _
  have hL2 : 2 * l ≤ L := by
    have : (2 : ℝ) * l ≤ L := by nlinarith [le_max_right C_b 2]
    exact_mod_cast this
  have hgrad := Hb L l K κ ϑ₀ F hl (by nlinarith) hL8b hK1 hK2 hκ hκ1 hϑ hϑK hκl hsmall hf
  have hle : ∀ v Y,
      ∫ ω, (∑ a : Fin 2, ∑ x : T2 L,
        ‖gr31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v x) -
          gl31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v x)‖ ^ 2 / (l : ℝ) ^ 2)
        ∂allMeasure (T2 L) (T2 L) ≤
      4 * ∫ ω, (∑ a : Fin 2, ∑ x : T2 L,
        if cellIdx l v x = cellIdx l v (x + ee a) then
          ‖gr31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v x) -
            gl31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v x)‖ ^ 2 /
            ((lenCell l L a.val (cellIdx l v x a).val : ℝ) - 1) ^ 2
        else 0) ∂allMeasure (T2 L) (T2 L) := by
    intro v Y
    have hint : Integrable (fun ω => ∑ a : Fin 2, ∑ x : T2 L,
        if cellIdx l v x = cellIdx l v (x + ee a) then
          ‖gr31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v x) -
            gl31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v x)‖ ^ 2 /
            ((lenCell l L a.val (cellIdx l v x a).val : ℝ) - 1) ^ 2
        else 0) (allMeasure (T2 L) (T2 L)) := by
      refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun x _ => ?_
      by_cases hc : cellIdx l v x = cellIdx l v (x + ee a)
      · simp only [ite_eq_left hc]
        refine Integrable.div_const ?_ _
        have hd := (memLp_gr31 b l K ϑ₀ κ v Y (F Y) (hf Y) a (cellIdx l v x)).sub
          (memLp_gl31 b l K ϑ₀ κ v Y (F Y) (hf Y) a (cellIdx l v x))
        exact (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
      · simp only [ite_eq_right hc]; exact integrable_zero _ _ _
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (hint.const_mul 4) (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => sum_inCell_sq_le_four_grad hl hL2
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => Finset.sum_le_sum fun Y (_ : Y ∈ Finset.univ) => hle v Y
  simp only [← Finset.mul_sum] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_left (hgrad.trans ?_) (by norm_num))
  have hkin := kinG_nonneg F
  have hpos : 0 ≤ (L : ℝ) ^ 2 * ((κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ) + ϑ₀ * (K : ℝ) ^ 2 / δ) * kinG F) := by positivity
  nlinarith

end SquareTJ.Large31
