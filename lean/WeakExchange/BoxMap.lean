-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PadEnergy
public import WeakExchange.MixedObservable
import Mathlib

/-! # The coordinate injection into a strictly larger torus -/

@[expose] public section
noncomputable section
namespace WeakExchange.Pad
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

variable {d : Dim} {L M N : ℕ} [NeZero L] [NeZero M]

def place (d : Dim) (h : L < M) : Sites d L ↪ Sites d M where
  toFun x i := ((x i).val : ZMod M)
  inj' := by
    intro x y he
    funext i
    have hh := congrArg ZMod.val (congrFun he i)
    apply ZMod.val_injective
    change (((x i).val : ZMod M)).val = (((y i).val : ZMod M)).val at hh
    rwa [ZMod.val_natCast_of_lt ((ZMod.val_lt (x i)).trans h),
      ZMod.val_natCast_of_lt ((ZMod.val_lt (y i)).trans h)] at hh

omit [NeZero M] in
lemma place_val (h : L < M) (x : Sites d L) (i : Fin d.toNat) :
    (place d h x i).val = (x i).val :=
  ZMod.val_natCast_of_lt ((ZMod.val_lt (x i)).trans h)

/-- Allow both nearest-neighbor directions and all forward offsets
of size at most N without crossing the seam. -/
def core (d : Dim) (L N : ℕ) [NeZero L] : Finset (Sites d L) :=
  cube (L - (N+2)) (fun _ => 1)

lemma core_card (d : Dim) (L N : ℕ) [NeZero L] :
    (core d L N).card = (L - (N+2))^d.toNat :=
  Whitney.cube_card (Nat.sub_le _ _) _

lemma core_bounds {x : Sites d L} (hx : x ∈ core d L N) (i : Fin d.toNat) :
    0 < (x i).val ∧ (x i).val + N + 1 < L := by
  have he : (x i - 1).val < L - (N+2) := (Finset.mem_filter.mp hx).2 i
  have he' : x i = (((x i - 1).val + 1 : ℕ) : ZMod L) := by push_cast; simp
  have hv := congrArg ZMod.val he'
  rw [ZMod.val_natCast_of_lt (by omega)] at hv
  omega

lemma unit_add_val {a : ZMod L} (ha : a.val + 1 < L) :
    (a+1).val = a.val+1 := by
  have h : a + 1 = ((a.val + 1 : ℕ) : ZMod L) := by push_cast; simp
  rw [h,ZMod.val_natCast_of_lt ha]

lemma step_into (h : L < M) {x y : Sites d L} {i : Fin d.toNat}
    (he : y = x + Pi.single i 1) (hx : (x i).val + 1 < L) :
    place d h y = place d h x + Pi.single i 1 := by
  subst y
  funext j
  by_cases hij : j = i
  · subst j
    apply ZMod.val_injective
    rw [place_val, Pi.add_apply, Pi.single_eq_same, unit_add_val hx, Pi.add_apply,
      Pi.single_eq_same, unit_add_val (by rw [place_val]; omega), place_val]
  · simp [place,Pi.single_eq_of_ne hij]

lemma step_from (h : L < M) {x y : Sites d L} {i : Fin d.toNat}
    (he : place d h y = place d h x + Pi.single i 1) :
    y = x + Pi.single i 1 := by
  funext j
  have he' := congrArg ZMod.val (congrFun he j)
  by_cases hij : j = i
  · subst j
    have hlow := ZMod.val_lt (x i)
    simp only [Pi.add_apply, Pi.single_eq_same, place_val] at he'
    rw [unit_add_val (by rw [place_val]; omega), place_val] at he'
    simp only [Pi.add_apply, Pi.single_eq_same]
    rw [← ZMod.natCast_zmod_val (y i), he', Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero, place_val] at he' ⊢
    exact ZMod.val_injective _ he'

lemma induced_sub (h : L < M) {x y : Sites d L}
    (he : (torusGraph d.toNat M).Adj (place d h x) (place d h y)) :
    (torusGraph d.toNat L).Adj x y := by
  obtain ⟨hne,i,hi⟩ := he
  exact ⟨fun heq => hne (congrArg _ heq),i,hi.imp (step_from h) (step_from h)⟩

lemma retains_bond (h : L < M) {x y : Sites d L} (hx : x ∈ core d L N)
    (he : (torusGraph d.toNat L).Adj x y) :
    (torusGraph d.toNat M).Adj (place d h x) (place d h y) := by
  obtain ⟨hne,i,hi⟩ := he
  refine ⟨fun heq => hne ((place d h).injective heq),i,?_⟩
  have hb := core_bounds hx i
  rcases hi with hi|hi
  · exact Or.inl (step_into h hi (by omega))
  · refine Or.inr (step_into h hi ?_)
    by_contra! hbad
    have hl := ZMod.val_lt (y i)
    have hi' : x i = y i + 1 := by simp [hi]
    have hz : x i = 0 := by
      rw [hi', ← ZMod.natCast_zmod_val (y i), ← Nat.cast_succ, show (y i).val.succ = L by omega]
      simp
    simp [hz] at hb

lemma diff_lt_iff {x y : ZMod L} (hx : x.val + N < L) :
    (y-x).val < N ↔ x.val ≤ y.val ∧ y.val < x.val + N := by
  constructor
  · intro h
    have he : y = (((y-x).val + x.val:ℕ) : ZMod L) := by push_cast; simp
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  · rintro ⟨h₁,h₂⟩
    have he : y-x = ((y.val - x.val : ℕ) : ZMod L) := by
      rw [Nat.cast_sub h₁, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [he,ZMod.val_natCast_of_lt (by omega)]
    omega

lemma place_cube (h : L < M) {z : Sites d L} (hz : z ∈ core d L N) (x : Sites d L) :
    place d h x ∈ cube N (place d h z) ↔ x ∈ cube N z := by
  simp only [cube, Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall_congr' fun i => ?_
  have hb := core_bounds hz i
  rw [diff_lt_iff (by rw [place_val]; omega), place_val, place_val, diff_lt_iff (by omega)]

end WeakExchange.Pad
