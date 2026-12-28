-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Sec7Volume
public import HubbardSurface.Sec7TypicalWin

/-!
# Plateau centers and their weighted volume

A plateau center is counted in just one localization box. Excluding the
transition region changes the normalized retained volume by at most twice
the relative energy tolerance.
-/

@[expose] public section
noncomputable section

namespace HubbardSurface.Sec7

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface.Sec1
open HubbardTexture (TorMom)
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ComplexConjugate ENNReal

namespace Retained

variable {d : Dim} {L : ℕ} [NeZero L] {R : ℝ} {h : ℕ} (A : Retained d L R h)


def plateau (s : Fin A.M) (i : Fin (A.nW s)) :=
  (A.Ωs s ∩ A.Q s i).filter fun x =>
    ∀ y ∈ windowBox d L R (2 * A.t + 4) x, A.η s i y = 1

lemma side_lt (s : Fin A.M) (i : Fin (A.nW s)) : A.side s i / R * R < (L : ℝ) / 2 := by
  rw [div_mul_cancel₀ _ A.Rpos.ne']
  exact ((A.cells s).1 i).2

lemma card_Ω (s : Fin A.M) (i : Fin (A.nW s)) :
    (A.Ω s i).card = (A.Ωs s ∩ A.Q s i).card :=
  (liftTorusBox_card_and_inv d L (A.side_lt s i) (A.center s i)
    (show A.Ωs s ∩ A.Q s i ⊆ A.Q s i from Finset.inter_subset_right)).1

lemma plateau_mem {s : Fin A.M} {i : Fin (A.nW s)} {x : Site d.toNat L} (hx : x ∈ A.plateau s i) :
    x ∈ A.Ωs s ∧ x ∈ A.Q s i ∧
      (∀ y ∈ windowBox d L R (2 * A.t + 4) x, A.η s i y = 1) := by
  obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hx
  exact ⟨(Finset.mem_inter.mp hm).1, (Finset.mem_inter.mp hm).2, hp⟩

lemma plateau_unique (s : Fin A.M) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin (A.nW s))) (A.plateau s) := by
  have ht := A.ht
  have hR := A.Rpos
  intro i _ j _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro x hi hj
  have hx : x ∈ windowBox d L R (2 * A.t + 4) x := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩
    simp only [sub_self, show torusCoord (0 : ZMod L) = 0 by simp [torusCoord],
      Int.cast_zero, abs_zero]
    positivity
  have he := (A.cells s).2.2.1 x
  have hs : ∑ l ∈ ({i, j} : Finset _), A.η s l x ^ 2 ≤ 1 := by
    rw [← he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_pair hne, (A.plateau_mem hi).2.2 x hx, (A.plateau_mem hj).2.2 x hx] at hs
  norm_num at hs

def scaledPlateau :=
  (R ^ d.toNat)⁻¹ * A.avg (fun k => ((A.plateau k.1.1 k.2).card : ℝ))

lemma plateau_loss (a : A.Label) :
    ∑ i, (A.V ⟨a, i⟩ - ((A.plateau a.1 i).card : ℝ)) ≤ 2 * A.ξ * (torusSites d L : ℝ) := by
  obtain ⟨_, _, hsum, hsupp, hvol, hbad, _⟩ := A.cells a.1
  have ht := A.ht
  refine le_trans (le_of_eq ?_) (step1_plateau_complement_card_le d L A.Rpos
    (show 0 < 2 * A.t + 4 by positivity) (A.Q a.1) (A.η a.1) hsum hsupp hvol hbad (A.Ωs a.1))
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold V plateau
  rw [A.card_Ω]
  have he := Finset.card_filter_add_card_filter_not
    (s := A.Ωs a.1 ∩ A.Q a.1 i) (fun x =>
      ∀ y ∈ windowBox d L R (2 * A.t + 4) x, A.η a.1 i y = 1)
  rw [sub_eq_iff_eq_add, add_comm]
  exact_mod_cast he.symm

lemma scaled_plateau_bounds :
    A.scaledVolume - 2 * A.ε ≤ A.scaledPlateau ∧ A.scaledPlateau ≤ A.scaledVolume := by
  have hR := A.Rpos
  have hr := pow_pos hR d.toNat
  have hh := A.hpos
  unfold scaledPlateau scaledVolume
  constructor
  · rw [sub_le_comm, ← mul_sub, A.avg_eq, A.avg_eq, ← sub_div, inv_mul_eq_div, div_le_iff₀ hr,
      div_le_iff₀ hh, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ a, A.weight a * (2 * A.ξ * (torusSites d L : ℝ)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        exact mul_le_mul_of_nonneg_left (A.plateau_loss a) (A.weight_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul, A.sum_weight]; linarith only [A.hξN]
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left ?_ (A.wBox_nonneg k)) (inv_nonneg.mpr hr.le)
    unfold V plateau
    rw [A.card_Ω]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

def centerAvg (f : A.BoxIndex → Site d.toNat L → ℝ) :=
  (R ^ d.toNat)⁻¹ * A.avg (fun k => ∑ x ∈ A.plateau k.1.1 k.2, f k x)

lemma centerAvg_nonneg {f : A.BoxIndex → Site d.toNat L → ℝ}
    (hf : ∀ k, ∀ x ∈ A.plateau k.1.1 k.2, 0 ≤ f k x) : 0 ≤ A.centerAvg f :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg A.Rpos.le _))
    (A.avg_nonneg fun k => Finset.sum_nonneg (hf k))

lemma centerAvg_add (f g : A.BoxIndex → Site d.toNat L → ℝ) :
    A.centerAvg (fun k x => f k x + g k x) = A.centerAvg f + A.centerAvg g := by
  simp only [centerAvg, avg, Finset.sum_add_distrib, mul_add]

/-- Keep all plateau centers with small local error, combining the disjoint boxes. -/
def selected (f : A.BoxIndex → Site d.toNat L → ℝ) (u : ℝ) (a : A.Label) :=
  Finset.univ.biUnion fun i => (A.plateau a.1 i).filter fun x => f ⟨a, i⟩ x ≤ u

lemma selected_mem {f : A.BoxIndex → Site d.toNat L → ℝ} {u : ℝ}
    {a : A.Label} {x : Site d.toNat L} (hx : x ∈ A.selected f u a) :
    ∃ i, x ∈ A.plateau a.1 i ∧ f ⟨a, i⟩ x ≤ u := by
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
  exact ⟨i, Finset.mem_filter.mp hi⟩

private lemma markov_card {ι : Type*} (S : Finset ι) (f : ι → ℝ) {u : ℝ}
    (hu : 0 < u) (hf : ∀ x ∈ S, 0 ≤ f x) :
    (S.card : ℝ) - (∑ x ∈ S, f x) / u ≤ ((S.filter fun x => f x ≤ u).card : ℝ) := by
  have he : ((S.filter fun x => f x ≤ u).card : ℝ) =
      ∑ x ∈ S, if f x ≤ u then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [he, Finset.sum_div, show (S.card : ℝ) = ∑ _x ∈ S, (1 : ℝ) by simp,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  split_ifs with h
  · exact sub_le_self _ (div_nonneg (hf x hx) hu.le)
  · exact sub_nonpos.mpr ((one_le_div hu).mpr (not_le.mp h).le)

lemma selected_volume_lower (f : A.BoxIndex → Site d.toNat L → ℝ) {u : ℝ}
    (hu : 0 < u) (hf : ∀ k, ∀ x ∈ A.plateau k.1.1 k.2, 0 ≤ f k x) :
    A.scaledPlateau - A.centerAvg f / u ≤
      (R ^ d.toNat)⁻¹ * ((∑ a, A.weight a * ((A.selected f u a).card : ℝ)) / h) := by
  unfold scaledPlateau centerAvg
  rw [mul_div_assoc, ← mul_sub, A.avg_eq, A.avg_eq, div_right_comm _ (h : ℝ) u,
    ← sub_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ A.hpos.le)
    (inv_nonneg.mpr (pow_nonneg A.Rpos.le _))
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mul_div_assoc, ← mul_sub, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (A.weight_nonneg a)
  have hd : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (A.nW a.1)))
      (fun i => (A.plateau a.1 i).filter fun x => f ⟨a, i⟩ x ≤ u) := by
    intro i hi j hj hij
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (A.plateau_unique a.1 hi hj hij)
  rw [selected, Finset.card_biUnion hd, Nat.cast_sum]
  exact Finset.sum_le_sum fun i _ => markov_card _ _ hu (hf ⟨a, i⟩)

lemma good_of_small_cost {ℓ τ η u : ℝ} {f : A.BoxIndex → Site d.toNat L → ℝ}
    (hu : 0 < u) (hf : ∀ k, ∀ x ∈ A.plateau k.1.1 k.2, 0 ≤ f k x)
    (hclose : ∀ k, ∀ x ∈ A.plateau k.1.1 k.2, f k x ≤ u →
      WindowClose d L R ℓ τ x (A.hole k.1))
    (hvol : 1 - η ≤ (A.scaledPlateau - A.centerAvg f / u) * rhoStarConst d) :
    GoodWindows d L R ℓ τ η h A.ρ := by
  refine ⟨A.Label, inferInstance, A.weight, A.hole, A.selected f u, A.weight_nonneg,
    A.hole_state, A.hole_mixture, ?_, ?_⟩
  · intro a x hx
    obtain ⟨i, hi, hu'⟩ := A.selected_mem hx
    exact hclose ⟨a, i⟩ x hi hu'
  · have hv := hvol.trans (mul_le_mul_of_nonneg_right (A.selected_volume_lower f hu hf)
      (rhoStarConst_pos d).le)
    rw [← le_div_iff₀ A.hpos]
    exact hv.trans (le_of_eq (by ring))

end Retained

namespace RegularSequence

variable {d : Dim} {L : ℕ → ℕ} [∀ n, NeZero (L n)] {R : ℕ → ℝ} {h : ℕ → ℕ}
  {A : ∀ n, Retained d (L n) (R n) (h n)}

variable {ℓ : ℝ} (H : RegularSequence d ℓ A)

include H in
lemma plateau : Tendsto (fun n => (A n).scaledPlateau) atTop (𝓝 (1 / rhoStarConst d)) := by
  have hl := H.volume.sub (H.small.const_mul 2)
  rw [mul_zero, sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl H.volume
    (fun n => (A n).scaled_plateau_bounds.1) (fun n => (A n).scaled_plateau_bounds.2)

end RegularSequence
end HubbardSurface.Sec7
