-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeSigma
public import WeakExchange.SpinWalls
import Mathlib

/-! # Hole-sector decomposition of the local correlation cost -/

@[expose] public section
noncomputable section
namespace WeakExchange.Wall
open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin

variable {d : Dim} {L : ℕ} [NeZero L]
    (s : SignRule (Sites d L)) (ψ : TJConf (Sites d L) → ℂ)

theorem sum_sqn_site (x : Sites d L) :
    ∑ Y, sqn (amp s.sgn (holeVec ψ) Y x) = Exclusion.siteWt ψ x := by
  simp_rw [sqn_amp]
  rw [sum_insert_flip x (fun X => sqn (holeVec ψ X)), sum_sets ψ (fun X => x ∈ X)]
  simp [Exclusion.siteWt]

theorem sum_close_site (r : ℕ) (x : Sites d L) :
    ∑ Y, (if ∃ z ∈ Y, torusMaxDist x z ≤ r then sqn (amp s.sgn (holeVec ψ) Y x) else 0) =
      Crude.closeHoleWt d r x ψ := by
  let C := fun X : Finset (Sites d L) => ∃ z ∈ X, z ≠ x ∧ torusMaxDist x z ≤ r
  calc
    _ = ∑ Y, if x ∈ Y then 0 else
          (if C (insert x Y) then sqn (holeVec ψ (insert x Y)) else 0) := by
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [sqn_amp]
      by_cases hx : x ∈ Y
      · simp [hx]
      have h : C (insert x Y) ↔ ∃ z ∈ Y, torusMaxDist x z ≤ r := by
        constructor
        · rintro ⟨z,hz,hne,hd⟩
          exact ⟨z,Finset.mem_of_mem_insert_of_ne hz hne,hd⟩
        · rintro ⟨z,hz,hd⟩
          exact ⟨z,Finset.mem_insert_of_mem hz,fun he => hx (he ▸ hz),hd⟩
      simp only [hx,↓reduceIte,h]
    _ = _ := by
      rw [sum_insert_flip x (fun X => if C X then sqn (holeVec ψ X) else 0)]
      simp_rw [← ite_and]
      rw [sum_sets ψ (fun X => x ∈ X ∧ C X)]
      simp only [Crude.closeHoleWt,C,Exclusion.mem_holes]

lemma sum_pair_cost (x p q : Sites d L) :
    ∑ Y, (if p ≠ q ∧ p ∉ insert x Y ∧ q ∉ insert x Y then
      pairE p q (amp s.sgn (holeVec ψ) Y x) else 0) =
      singletIn p q (fun η => η x = none) ψ := by
  by_cases hp : p = q
  · subst q
    simp [singletIn,Plaquette.swapAt_self]
  by_cases hx : x = p
  · subst p
    simp [singletIn]
    symm
    refine Finset.sum_eq_zero fun η _ => ?_
    split <;> grind
  by_cases hx' : x = q
  · subst q
    simp [singletIn]
    symm
    refine Finset.sum_eq_zero fun η _ => ?_
    split <;> grind
  simpa only [hp,ne_eq,not_false_eq_true,true_and] using singletIn_eq s ψ x p q hp hx hx'

private lemma ball_eq_thicken (x : Sites d L) (r : ℕ) :
    (Finset.univ.filter fun y => torusMaxDist x y ≤ r) = thicken d (r:ℝ) {x} := by
  ext y
  simp [thicken,torusMaxDist_comm x y]

lemma sum_sitePairs (l : ℕ) (x y : Sites d L) :
    ∑ Y, sitePairs l Y x y (amp s.sgn (holeVec ψ) Y x) =
      ∑ q ∈ thicken d (4*(l:ℝ)) {x}, singletIn y q (fun η => η x = none) ψ := by
  unfold sitePairs
  rw [Finset.sum_comm, ← show ((4*l:ℕ):ℝ) = 4*(l:ℝ) by push_cast; rfl,
    ← ball_eq_thicken x (4*l), Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : torusMaxDist x q ≤ 4*l
  · simpa only [near_iff_torusMaxDist_le,h,↓reduceIte,and_true] using
      sum_pair_cost s ψ x y q
  · simp [near_iff_torusMaxDist_le,h]

theorem sum_sigmaForm (l : ℕ) (x : Sites d L) :
    ∑ Y, sigmaForm d l Y x (amp s.sgn (holeVec ψ) Y x) = Crude.sigmaAt d l x ψ := by
  classical
  unfold sigmaForm nearPairs Crude.sigmaAt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_close_site,
    ← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm,
    Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Sites d L)))
      (f := fun Y p => if Body.Near (4*l) x p then
        sitePairs l Y x p (amp s.sgn (holeVec ψ) Y x) else 0)]
  have he (p : Sites d L) (A : Prop) [Decidable A] :
      (∑ Y, if A then sitePairs l Y x p (amp s.sgn (holeVec ψ) Y x) else 0) =
        if A then ∑ q ∈ thicken d (4*(l:ℝ)) {x}, singletIn p q (fun η => η x = none) ψ
        else 0 := by
    by_cases h : A <;> simp [h,sum_sitePairs]
  simp_rw [he, near_iff_torusMaxDist_le]
  rw [← Finset.sum_filter, ← Finset.sum_filter, ball_eq_thicken, ball_eq_thicken]
  push_cast
  ring

end WeakExchange.Wall
