-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TileBox
public import WeakExchange.Ratios
import Mathlib

/-! # Packing two different hole densities in an even torus -/

@[expose] public section
noncomputable section
namespace WeakExchange

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardSurface

/-- The energy before subtracting its zero-hole reference and the band edge. -/
def rawF (d : Dim) (J : ℝ) (L h : ℕ) : ℝ :=
  if _ : L = 0 then 0 else
    haveI : NeZero L := ⟨by assumption⟩
    torusF d L (4 / J) h

lemma rawF_eq (d : Dim) (J : ℝ) (L h : ℕ) [NeZero L]
    (hl : IsEvenTorusSize L) (hh : h ≤ torusSites d L) :
    rawF d J L h = eTJ (torusGraph d.toNat L) J h := by
  rw [rawF, dite_eq_right (NeZero.ne L), torusF_eq d L hl _ h hh]
  exact congrArg (fun a => eTJ (torusGraph d.toNat L) a h) (exchange_of_inverse J)

lemma normalized_energy (d : Dim) (J : ℝ) (L h : ℕ) [NeZero L] :
    finiteEnergy d J L h = rawF d J L h / (L:ℝ) ^ d.toNat -
      rawF d J L 0 / (L:ℝ) ^ d.toNat + 2 * d.toReal * holeDensity d L h := by
  simp only [finiteEnergy_eq, torusY, excessY, rawF, dite_eq_right (NeZero.ne L),
    holeDensity, torusSites, Nat.cast_pow]
  ring

def edgeAllowance (d : Dim) (J : ℝ) (L : ℕ) :=
  (1 + J / 2) * blockSurface d.toNat L

def changeCost (d : Dim) (J : ℝ) : ℝ := (1 + J) * ↑(2 * d.toNat : ℕ)

def mixBoxes (d : Dim) (L M : ℕ) (t a b : ℝ) : ℝ :=
  (firstCount d.toNat L t M : ℝ) / (M : ℝ)^d.toNat * a +
    ((boxCount d.toNat L M - firstCount d.toNat L t M : ℕ) : ℝ) / (M:ℝ)^d.toNat * b

lemma mixed_limit (d : Dim) {L : ℕ} (hl : 0 < L) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (a b : ℝ) :
    Tendsto (fun M => mixBoxes d L M t a b) atTop
      (𝓝 ((t * a + (1-t) * b) / (L:ℝ)^d.toNat)) := by
  have hd : 0 < d.toNat := by cases d <;> decide
  have h := ((ratio_first hd hl ht.1).mul_const a).add ((ratio_second hd hl ht).mul_const b)
  rw [show (t * a + (1-t) * b) / (L:ℝ)^d.toNat =
    t / (L:ℝ)^d.toNat * a + (1-t) / (L:ℝ)^d.toNat * b by ring]
  exact h

lemma two_populations {ι : Type} [Fintype ι] [DecidableEq ι] (A : Finset ι)
    (h k : ℕ) (g : ℕ → ℝ) :
    (∑ i, g (if i ∈ A then h else k)) = A.card * g h +
      ((Fintype.card ι - A.card : ℕ) : ℝ) * g k := by
  rw [← Finset.sum_add_sum_compl A]
  congr 1
  · calc
      _ = ∑ _i ∈ A, g h := Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · calc
      _ = ∑ _i ∈ Aᶜ, g k := Finset.sum_congr rfl fun i hi => by
        rw [ite_eq_right (Finset.mem_compl.mp hi)]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_compl]

def ecount (d : Dim) (L h : ℕ) : ℝ := ((L ^ d.toNat - h : ℕ) : ℝ)

/-- Quotient bound with an explicit term for the integer particle correction. -/
theorem mixed_finite (d : Dim) {L M h k m : ℕ} (hl : IsEvenTorusSize L)
    (hm : IsEvenTorusSize M) (hbig : L + 2 ≤ M)
    (hh : h ≤ torusSites d L) (hk : k ≤ torusSites d L) (hM : m ≤ torusSites d M)
    {J t : ℝ} (hj : 0 < J) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    rawF d J M m / (M:ℝ)^d.toNat ≤
      mixBoxes d L M t (rawF d J L h + edgeAllowance d J L)
        (rawF d J L k + edgeAllowance d J L) +
      changeCost d J * (|1 - holeDensity d M m -
        mixBoxes d L M t (ecount d L h) (ecount d L k)| +
        2 * (L:ℝ)^d.toNat / (M:ℝ)^d.toNat) := by
  let _ : NeZero L := ⟨even_size_ne_zero hl⟩
  let _ : NeZero M := ⟨even_size_ne_zero hm⟩
  have hm' : (0:ℝ) < M := by have := hm.1; positivity
  have hmvol : 0 < (M:ℝ) ^ d.toNat := by positivity
  have hcard : Fintype.card (Tiles d.toNat L M) = boxCount d.toNat L M := by
    simp [Tiles, boxCount]
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Tiles d.toNat L M))) (n := firstCount d.toNat L t M)
    (by rw [Finset.card_univ, hcard]; exact firstCount_le _ _ _ ht)
  let count := fun i => if i ∈ A then h else k
  have hf (i) : count i ≤ L ^ d.toNat := by unfold count; split <;> assumption
  have hbound := place_tiles d.toNat hl.1 hbig hj.le hM count hf
  let val := fun a => eTJ (torusGraph d.toNat L) J a + edgeAllowance d J L
  change eTJ _ _ _ ≤ (∑ i, val (count i)) +
    changeCost d J * (|ecount d M m - ∑ i, ecount d L (count i)| +
      2 * (↑(L ^ d.toNat) : ℝ)) at hbound
  have hs (g : ℕ → ℝ) : (∑ i, g (count i)) / (M:ℝ)^d.toNat =
      mixBoxes d L M t (g h) (g k) := by
    unfold count mixBoxes
    rw [two_populations A h k g, hA, hcard]; ring
  have he : ecount d M m / (M:ℝ)^d.toNat = 1 - holeDensity d M m := by
    unfold ecount holeDensity torusSites
    rw [Nat.cast_sub (show m ≤ M ^ d.toNat from hM), Nat.cast_pow, sub_div, div_self hmvol.ne']
  rw [rawF_eq d J M m hm hM, rawF_eq d J L h hl hh, rawF_eq d J L k hl hk]
  refine (div_le_div_of_nonneg_right hbound hmvol.le).trans ?_
  have habs (x : ℝ) : |x| / (M:ℝ)^d.toNat = |x / (M:ℝ)^d.toNat| := by
    rw [abs_div, abs_of_pos hmvol]
  rw [add_div, hs, mul_div_assoc, add_div, habs, sub_div, he, hs, Nat.cast_pow]

end WeakExchange
