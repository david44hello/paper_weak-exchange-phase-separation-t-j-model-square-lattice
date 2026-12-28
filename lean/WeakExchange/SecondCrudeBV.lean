-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SecondCrudeArea
public import WeakExchange.ReadingMatchSurface
public import WeakExchange.FullKeepMany
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.SecondCrude.BV

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open WeakExchange.Geometry CellSurface ReadingMatch HotCubes GlueAverage

variable {d : Dim} {L : ℕ} [NeZero L]

/- The one-coordinate arguments of the primary surface estimate, used
here for the wider window that contains both offsets of each plane. -/
lemma same_quotient {q r : ℕ} (hq : 0 < q) (hqL_dvd : q ∣ L)
    {z u : ZMod L} {k : Fin q}
    (hnot : ¬ nearBoundaryRem q r z k) (hdist : Geometry.circleDist z u ≤ r) :
    (u - (k.val : ZMod L)).val / q = (z - (k.val : ZMod L)).val / q := by
  unfold nearBoundaryRem at hnot
  push Not at hnot
  obtain ⟨hlo, hhi⟩ := hnot
  let a : ZMod L := z - (k.val : ZMod L)
  let m : ℕ := a.val / q
  let rem : ℕ := a.val % q
  change r ≤ rem at hlo
  change rem + r < q at hhi
  have ha_eq : q * m + rem = a.val := Nat.div_add_mod a.val q
  have hqm1_L : q * (m + 1) ≤ L := by
    obtain ⟨N, hNL⟩ := hqL_dvd
    have ha_lt : a.val < q * N := hNL ▸ ZMod.val_lt a
    have hm_lt : m < N := by
      by_contra hge
      push Not at hge
      have : q * N ≤ q * m := Nat.mul_le_mul_left q hge
      omega
    rw [hNL]
    exact Nat.mul_le_mul_left q hm_lt
  unfold Geometry.circleDist at hdist
  by_cases hzu : (z - u).val ≤ r
  · let δ : ℕ := (z - u).val
    change δ ≤ r at hzu
    have hδ_le : δ ≤ a.val := by omega
    have huk : u - (k.val : ZMod L) = ((a.val - δ : ℕ) : ZMod L) := by
      rw [Nat.cast_sub hδ_le, ZMod.natCast_zmod_val]
      dsimp [a, δ]
      rw [ZMod.natCast_zmod_val]
      abel
    have hval : (u - (k.val : ZMod L)).val = q * m + (rem - δ) := by
      rw [huk, ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt a))]
      omega
    rw [hval, Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega : rem - δ < q), add_zero]
  · have hL_sub : L - (z - u).val ≤ r := by
      rcases min_le_iff.mp hdist with h1 | h2
      · exact (hzu h1).elim
      · exact h2
    let δ : ℕ := L - (z - u).val
    change δ ≤ r at hL_sub
    have hδ_cast : (δ : ZMod L) = u - z := by
      dsimp [δ]
      rw [Nat.cast_sub (ZMod.val_lt (z - u)).le, ZMod.natCast_self, ZMod.natCast_zmod_val]
      abel
    have huk : u - (k.val : ZMod L) = ((a.val + δ : ℕ) : ZMod L) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, hδ_cast]
      dsimp [a]
      abel
    have hqm1_eq : q * (m + 1) = q * m + q := Nat.mul_add_one q m
    have hlt_L : a.val + δ < L := by omega
    have hval : (u - (k.val : ZMod L)).val = q * m + (rem + δ) := by
      rw [huk, ZMod.val_natCast_of_lt hlt_L]
      omega
    rw [hval, Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega : rem + δ < q), add_zero]

lemma window_card {q r : ℕ} (hq : 0 < q) (hqL_dvd : q ∣ L) (z : ZMod L) :
    ((Finset.univ : Finset (Fin q)).filter (nearBoundaryRem q r z)).card ≤ 2 * r := by
  let remMap : Fin q → ℕ := fun k => (z - (k.val : ZMod L)).val % q
  have hinj : Function.Injective remMap := by
    intro k₁ k₂ heq
    let v₁ : ℕ := (z - (k₁.val : ZMod L)).val
    let v₂ : ℕ := (z - (k₂.val : ZMod L)).val
    have hv_mod : v₁ % q = v₂ % q := heq
    have hqdvd_v : (q : ℤ) ∣ ((v₁ : ℤ) - (v₂ : ℤ)) := by
      refine ⟨((v₁ / q : ℕ) : ℤ) - ((v₂ / q : ℕ) : ℤ), ?_⟩
      have h1 : (q : ℤ) * (v₁ / q : ℕ) + (v₁ % q : ℕ) = (v₁ : ℤ) := by
        exact_mod_cast Nat.div_add_mod v₁ q
      have h2 : (q : ℤ) * (v₂ / q : ℕ) + (v₂ % q : ℕ) = (v₂ : ℤ) := by
        exact_mod_cast Nat.div_add_mod v₂ q
      have hm : ((v₁ % q : ℕ) : ℤ) = ((v₂ % q : ℕ) : ℤ) := by exact_mod_cast hv_mod
      rw [mul_sub]
      linarith
    have hzero : (((v₁ : ℤ) - (v₂ : ℤ) + ((k₁.val : ℤ) - (k₂.val : ℤ)) : ℤ) : ZMod L) = 0 := by
      push_cast
      dsimp [v₁, v₂]
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      abel
    have hLdvd : (L : ℤ) ∣ ((v₁ : ℤ) - (v₂ : ℤ)) + ((k₁.val : ℤ) - (k₂.val : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mp hzero
    have hqdvd_L : (q : ℤ) ∣ (L : ℤ) := by exact_mod_cast hqL_dvd
    have hqdvd_k : (q : ℤ) ∣ ((k₁.val : ℤ) - (k₂.val : ℤ)) := by
      have hsum := dvd_trans hqdvd_L hLdvd
      simpa using dvd_sub hsum hqdvd_v
    obtain ⟨t, ht⟩ := hqdvd_k
    have hk1 := k₁.isLt
    have hk2 := k₂.isLt
    have ht0 : t = 0 := by nlinarith
    have hval_eq : k₁.val = k₂.val := by
      rw [ht0, mul_zero] at ht
      omega
    exact Fin.ext hval_eq
  let W : Finset ℕ := Finset.range r ∪ Finset.Ico (q - r) q
  have himg : ((Finset.univ : Finset (Fin q)).filter (nearBoundaryRem q r z)).image remMap ⊆ W := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    have hnb : nearBoundaryRem q r z k := (Finset.mem_filter.mp hk).2
    change remMap k < r ∨ q ≤ remMap k + r at hnb
    have hlt_q : remMap k < q := Nat.mod_lt _ hq
    rcases hnb with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr h1)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hlt_q⟩)
  calc
    ((Finset.univ : Finset (Fin q)).filter (nearBoundaryRem q r z)).card
        = (((Finset.univ : Finset (Fin q)).filter (nearBoundaryRem q r z)).image remMap).card :=
          (Finset.card_image_of_injective _ hinj).symm
    _ ≤ W.card := Finset.card_le_card himg
    _ ≤ (Finset.range r).card + (Finset.Ico (q - r) q).card := Finset.card_union_le _ _
    _ ≤ 2 * r := by
          rw [Finset.card_range, Nat.card_Ico]
          omega

lemma window_probability {q r : ℕ} {M : ℝ} {p : Fin d.toNat → Fin q → ℝ}
    (hq : 0 < q) (hd : q ∣ L) (hw : IsBoundedShiftLaw d.toNat q M p)
    (i : Fin d.toNat) (z : ZMod L) :
    (shiftLaw hw).mean (fun a => if nearBoundaryRem q r z (a i) then (1:ℝ) else 0) ≤
      ((2*r:ℕ):ℝ) * (M / (q:ℝ)) := by
  let P := nearBoundaryRem q r z
  have hn : 0 ≤ M / (q:ℝ) := (hw.nonneg i ⟨0,hq⟩).trans (hw.le_bound i ⟨0,hq⟩)
  refine (shiftProdLaw_mean_coord (isBoundedShiftLaw_iff_shiftWeights.mp hw) i
    (fun k => if P k then 1 else 0)).trans_le ?_
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  refine (Finset.sum_le_sum (fun k _ => hw.le_bound i k)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (window_card hq hd z)) hn

end WeakExchange.SecondCrude.BV
