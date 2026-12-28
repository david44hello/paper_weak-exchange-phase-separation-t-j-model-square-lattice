-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Seam
import Mathlib

/-!
# The period-cutting estimate in Section 4.1

The bound is uniform over the input state and over all scalar cutoffs
equal to one outside S. At fixed R the lost mass and every shifted bond
touching S cost a constant times the cardinality of S.
-/
@[expose] public section
noncomputable section
namespace WeakExchange.Pair
open HubbardCoexistence HubbardFerro
open scoped ComplexOrder Matrix

variable {d : Dim} {L : ℕ} [NeZero L] (p : Pair d L)
  (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1)
  (S : Finset (Sites d L)) (hs : ∀ x, x ∉ S → u x = 1)

include hs in
lemma cutoff_mass :
    p.localTrace Finset.univ ≤ (p.truncate u hu).localTrace Finset.univ + S.card := by
  have he : (S.card : ℝ) = ∑ x, if x ∈ S then (1:ℝ) else 0 := by simp
  rw [he, localTrace, localTrace, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx]
    exact (p.row_mass x).trans (le_add_of_nonneg_left
      (Finset.sum_nonneg fun i _ =>
        (Complex.nonneg_iff.mp ((p.truncate u hu).positive.diag_nonneg (i := (x,i)))).1))
  · simp [hx, truncate_kernel, hs x hx]

def seamCost (d : Dim) (R μ : ℝ) := (d.toNat : ℝ) * (8 * R ^ 2) + R ^ 2 * μ

include hs in
theorem cutoff_excess (W : Window) {R μ : ℝ} (hr : 0 < R) (hm : 0 ≤ μ) :
    (p.truncate u hu).excess W R μ Finset.univ ≤
    p.excess W R μ Finset.univ + seamCost d R μ * S.card := by
  have hq := p.qbar_cut u hu S hs W hr
  have ht := mul_le_mul_of_nonneg_left (p.cutoff_mass u hu S hs)
    (mul_nonneg (sq_nonneg R) hm)
  have hs' : (p.truncate u hu).Ω ⊆ p.Ω := Finset.filter_subset _ _
  have ho : exchangeDensity d.toNat * ((p.truncate u hu).Ω.card : ℝ) / R ^ d.toNat ≤
      exchangeDensity d.toNat * (p.Ω.card : ℝ) / R ^ d.toNat := by
    have ha := HubbardSurface.Sec1.exchangeDensity_pos d
    gcongr
  simp only [excess, Finset.inter_univ, seamCost]
  linarith only [hq, ht, ho]

/-- Face layers of width r on each side. The condition uses integer
coordinates in the selected period. -/
def strip (d : Dim) (L r : ℕ) [NeZero L] : Finset (Sites d L) :=
  Finset.univ.filter fun x => ∃ i, (x i).val < r ∨ L ≤ (x i).val + r

def outsideFace (d : Dim) (L r : ℕ) [NeZero L] (i : Fin d.toNat) : Finset (Sites d L) :=
  Fintype.piFinset fun j => if j = i then (Finset.univ.filter fun a : ZMod L =>
    a.val < r ∨ L ≤ a.val + r) else Finset.univ

lemma face_length (r : ℕ) :
    (Finset.univ.filter fun a : ZMod L => a.val < r ∨ L ≤ a.val + r).card ≤ 2 * r := by
  let A := Finset.range r ∪ Finset.Ico (L-r) L
  have hc : A.card ≤ 2 * r :=
    (Finset.card_union_le _ _).trans (by rw [Finset.card_range, Nat.card_Ico]; omega)
  refine le_trans (Finset.card_le_card_of_injOn ZMod.val (t := A) ?_ ?_) hc
  · intro x hx
    have h := (Finset.mem_filter.mp hx).2
    change x.val ∈ A
    simp only [A, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    have := ZMod.val_lt x
    omega
  · intro x _ y _ h
    exact (ZMod.val_injective L) h

lemma face_card (r : ℕ) (i : Fin d.toNat) :
    (outsideFace d L r i).card ≤ 2*r * L^(d.toNat - 1) := by
  unfold outsideFace
  rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have he (j : Fin d.toNat) (hj : j ∈ Finset.univ.erase i) :
      (if j = i then (Finset.univ.filter fun a : ZMod L =>
        a.val < r ∨ L ≤ a.val + r) else Finset.univ).card = L := by
    simp [(Finset.mem_erase.mp hj).1, ZMod.card]
  rw [Finset.prod_congr rfl he, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, ite_eq_left rfl]
  exact Nat.mul_le_mul_right _ (face_length r)

lemma strip_card (d : Dim) (L r : ℕ) [NeZero L] :
    (strip d L r).card ≤ d.toNat * (2*r * L^(d.toNat - 1)) := by
  have hsub : strip d L r ⊆ Finset.univ.biUnion (outsideFace d L r) := by
    intro x hx
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
    intro j
    by_cases hj : j = i
    · subst j; simp [hi]
    · simp [hj]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i => fun _ => face_card (d := d) (L := L) r i)

end WeakExchange.Pair
