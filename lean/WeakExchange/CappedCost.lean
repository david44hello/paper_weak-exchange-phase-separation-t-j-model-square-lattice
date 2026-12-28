-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CellBudget
public import WeakExchange.LabelTrace
import Mathlib

/-! # Truncating the surface costs at one cube volume -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardFerro HubbardSurface
open scoped Classical

variable {ι : Type} [Fintype ι]

lemma Law.mean_nonneg (π : Law ι) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ π.mean f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (π.nonnegative i) (hf i)

lemma Law.mean_const_le (π : Law ι) {f : ι → ℝ} {C : ℝ}
    (hf : ∀ i, 0 < π.weight i → f i ≤ C) : π.mean f ≤ C :=
  (π.mean_le (g := fun _ => C) hf).trans_eq (π.mean_const C)

lemma Law.means_commute {α : Type} [Fintype α] (π : Law ι) (ρ : Law α) (f : ι → α → ℝ) :
    π.mean (fun i => ρ.mean (f i)) = ρ.mean (fun a => π.mean fun i => f i a) := by
  simp only [Law.mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- When a charge is already above the volume cap, that one charge
alone suffices to pay for all empty cells in the test box. -/
lemma clip_price {α : Type} {S : Finset α} {H B C E V : ℝ} {f : α → ℝ}
    (hh : 0 ≤ H) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hmax : E ≤ V * H) (hf : ∀ z ∈ S, 0 ≤ f z)
    (h : E ≤ B + C * ∑ z ∈ S, f z) :
    E ≤ B + max C V * ∑ z ∈ S, min (f z) H := by
  by_cases hsmall : ∀ z ∈ S, f z ≤ H
  · have he : (∑ z ∈ S, min (f z) H) = ∑ z ∈ S, f z :=
      Finset.sum_congr rfl fun z hz => min_eq_left (hsmall _ hz)
    rw [he]
    exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left C V)
      (Finset.sum_nonneg hf)) _)
  push Not at hsmall
  obtain ⟨z,hz,hz'⟩ := hsmall
  have hsum : H ≤ ∑ x ∈ S, min (f x) H :=
    (min_eq_right hz'.le).symm.le.trans (Finset.single_le_sum
      (f := fun x => min (f x) H) (fun x hx => le_min (hf x hx) hh) hz)
  exact hmax.trans ((mul_le_mul (le_max_right _ _) hsum hh
    (hc.trans (le_max_left _ _))).trans (le_add_of_nonneg_left hb))

namespace Cells
variable {d : Dim} {L q : ℕ} [NeZero L] {R w : ℝ} (K : Cells d L R w)

lemma rawBad_nonneg (η : ℝ) (p : Pair d L) (Ω Y : Region d L) :
    0 ≤ K.rawBadCharge η p Ω Y := by
  refine Finset.sum_nonneg fun z _ => ?_
  split <;> [exact add_nonneg zero_le_one (p.localTrace_nonneg _);exact le_rfl]

lemma bad_nonneg (η : ℝ) (p : Pair d L) (Y : Region d L) : 0 ≤ K.badCharge η p Y :=
  K.rawBad_nonneg η p p.Ω Y

lemma charge_nonneg (W : Window) (η C₂ : ℝ) (q : ℕ) (p : Pair d L) (a : Sites d L) :
    0 ≤ K.charge W η C₂ q p a :=
  add_nonneg (K.bad_nonneg _ _ _) (le_max_left _ _)

theorem rawEmpty_le (hR : 0 < R) (η : ℝ) (p : Pair d L) (Ω Y : Region d L) :
    K.rawEmptyVolume η p Ω Y ≤ vol d R Y := by
  let S := K.inside Y
  have hdisj : (S : Set (Sites d L)).PairwiseDisjoint K.box :=
    fun _ hx _ hy hne => K.origins_pairwiseDisjoint
      ((Finset.mem_filter.mp hx).1) ((Finset.mem_filter.mp hy).1) hne
  have hsub : S.biUnion K.box ⊆ Y := by
    intro x hx
    obtain ⟨a,ha,hxa⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp ha).2 hxa
  calc
    _ ≤ ∑ z ∈ S, vol d R (K.box z) := by
      refine Finset.sum_le_sum fun _ _ => ?_
      split
      · exact le_rfl
      · unfold vol; positivity
    _ = vol d R (S.biUnion K.box) := by
      simp only [vol, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)

lemma rawEmpty_three (hR : 0 < R) (D : Grid d L q)
    (η : ℝ) (p : Pair d L) (Ω : Region d L) {a : Sites d L} (ha : a ∈ corners d L q) :
    K.rawEmptyVolume η p Ω (enlarged d L q a) ≤ (3:ℝ)^d.toNat * ((q:ℝ)/R)^d.toNat := by
  refine (K.rawEmpty_le hR _ _ _ _).trans ?_
  rw [enlarged_eq_threeCube D.positive D.divides ha]
  have hq := Nat.le_of_dvd (NeZero.pos L) D.divides
  have hcard : (threeCube d L q a).card ≤ 3^d.toNat * q^d.toNat := by
    refine (Finset.card_biUnion_le (s := neighborhood d q 1 a) (t := cube q)).trans ?_
    simp only [cube_card q hq,Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by simpa using neighborhood_card (d := d) (q := q) (r := 1) a)
  unfold vol
  rw [div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end Cells
end WeakExchange
