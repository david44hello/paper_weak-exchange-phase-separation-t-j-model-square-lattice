-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.BoxMap
import Mathlib

/-! # The seam costs only a boundary layer -/

@[expose] public section
noncomputable section
namespace WeakExchange.Pad
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

variable {V : Type} [Fintype V] [DecidableEq V]

lemma omit_edges (G K : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel K.Adj]
    (hsub : ∀ x y, G.Adj x y → K.Adj x y) {J : ℝ} (hj : 0 ≤ J)
    {f : TJConf V → ℝ} (h1 : nsq f = 1) :
    qf (tjMat (stdSign V) G J) f ≤ qf (tjMat (stdSign V) K J) f + (1 + J / 2) *
      (∑ x : V, ∑ y : V, if K.Adj x y ∧ ¬G.Adj x y then (1 : ℝ) else 0) := by
  rw [Compare.qf_tjMat, Compare.qf_tjMat,
    Exclusion.qf_tjHopMat, Exclusion.qf_tjHopMat, Compare.qf_exchangeMat, Compare.qf_exchangeMat]
  simp only [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have hhop := edgeHop_le (stdSign V) f x y
  have hsng := CubeTrial.qf_singletMat_le x y f
  rw [h1] at hhop hsng
  by_cases hG : G.Adj x y
  · simp [hG, hsub x y hG]
  by_cases hK : K.Adj x y
  · simp only [hG, hK, ite_false, ite_true, not_false_eq_true, and_self]
    linarith only [hhop, mul_le_mul_of_nonneg_left hsng hj]
  · simp [hG, hK]

variable {d : Dim} {L M : ℕ} [NeZero L] [NeZero M]

/-- The same upper bound works for lost bonds and for discarded origins. -/
def loss (d : Dim) (L N : ℕ) : ℝ :=
  (torusSites d L:ℝ) - ((L - (N+2) : ℕ):ℝ)^d.toNat

lemma core_loss (d : Dim) (L N : ℕ) [NeZero L] :
    (((core d L N)ᶜ : Finset (Sites d L)).card:ℝ) = loss d L N := by
  have hh := Finset.card_le_univ (core d L N)
  rw [Finset.card_compl, Nat.cast_sub hh, core_card, card_site, Nat.cast_pow]
  simp [loss,torusSites]

theorem lost_bonds (h : L < M) (N : ℕ) (K : SimpleGraph (Sites d L))
    [DecidableRel K.Adj]
    (hK : ∀ x y, K.Adj x y ↔ (torusGraph d.toNat M).Adj (place d h x) (place d h y)) :
    (∑ x, ∑ y, if (torusGraph d.toNat L).Adj x y ∧ ¬K.Adj x y then (1 : ℝ) else 0) ≤
      loss d L N * (2 * d.toNat : ℕ) := by
  let G := torusGraph d.toNat L
  let F := fun x => ∑ y, if G.Adj x y ∧ ¬K.Adj x y then (1:ℝ) else 0
  have hsum : (∑ x, F x) = ∑ x ∈ (core d L N)ᶜ, F x := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    have hx' : x ∈ core d L N := by simpa using hx
    refine Finset.sum_eq_zero fun y _ => ?_
    split
    · next hn => exact (hn.2 ((hK _ _).mpr (retains_bond h hx' hn.1))).elim
    · rfl
  change (∑ x, F x) ≤ _
  rw [hsum, ← core_loss, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x _ => ?_
  unfold F
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr ((Finset.card_le_card
    (Finset.monotone_filter_right _ (fun _ _ => And.left))).trans (torusGraph_degLe _ _ x))

lemma preserve_hard (h : L < M) {N : ℕ} {z : Sites d L} (hz : z ∈ core d L N)
    (X : Finset (Sites d L)) :
    ((X.map (place d h)) ∩ cube N (place d h z)).card = (X ∩ cube N z).card := by
  have he : (X.map (place d h)) ∩ cube N (place d h z) = (X ∩ cube N z).map (place d h) := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_map]
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hc⟩
      exact ⟨y,⟨hy,(place_cube h hz y).mp hc⟩,rfl⟩
    · rintro ⟨y,⟨hy,hc⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,(place_cube h hz y).mpr hc⟩
  rw [he,Finset.card_map]

lemma middle_loss (h : L < M) (J b ε : ℝ) (N : ℕ) (X : Finset (Sites d L)) :
    ((middleSites d J b ε N X).card : ℝ) ≤
      ((middleSites d J b ε N (X.map (place d h))).card : ℝ) + loss d L N := by
  classical
  let S := middleSites d J b ε N X
  let T := middleSites d J b ε N (X.map (place d h))
  let C := core d L N
  have hsub : (S ∩ C).map (place d h) ⊆ T := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨hzS,hzC⟩ := Finset.mem_inter.mp hz
    have he := (Finset.mem_filter.mp hzS).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    unfold hardMiddle
    rw [preserve_hard h hzC]
    exact he
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map] at hcard
  have hsplit : S ⊆ (S ∩ C) ∪ Cᶜ := by
    intro x hx
    by_cases hc : x ∈ C <;> simp [hc,hx]
  rw [← core_loss]
  exact_mod_cast (Finset.card_le_card hsplit).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right hcard _))

end WeakExchange.Pad
