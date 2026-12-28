-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PeriodPay
import Mathlib

/-! # Local quantities unchanged on the good translation event -/

@[expose] public section
noncomputable section
namespace WeakExchange.Period
open HubbardCoexistence HubbardFerro HubbardSurface ShiftBounds
open scoped Classical Matrix

variable {d : Dim} {L q : ℕ} [NeZero L] {R w : ℝ}
  {t z a : Sites d L} {u : Sites d L → ℝ}

def protectedBox (d : Dim) (R w : ℝ) (q : ℕ) (a : Sites d L) :=
  thicken d (50*w*R) (threeCube d L q a)

def goodShifts (d : Dim) (R w : ℝ) (q : ℕ) (u : Sites d L → ℝ) (a : Sites d L) :=
  Finset.univ.filter fun t => ∀ x ∈ protectedBox d R w q a, u (x-t) = 1

lemma protected_interior (hR : 0 < R) (hw : 1 ≤ w)
    {x y : Sites d L} (hy : y ∈ threeCube d L q a) (hx : (torusMaxDist x y:ℝ) ≤ 40*w*R) :
    x ∈ protectedBox d R w q a ∩ away d (4*R) (protectedBox d R w q a)ᶜ := by
  have hr : R ≤ w*R := by nlinarith
  refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,by linarith⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  intro z hz
  by_contra! h
  apply Finset.mem_compl.mp hz
  have ht := Nat.cast_le (α := ℝ) |>.mpr (torusMaxDist_triangle z x y)
  rw [torusMaxDist_comm_cell z x,Nat.cast_add] at ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,by linarith⟩

lemma three_interior (hR : 0 < R) (hw : 1 ≤ w) (a : Sites d L) :
    threeCube d L q a ⊆ protectedBox d R w q a ∩ away d (4*R) (protectedBox d R w q a)ᶜ := by
  have hw' : 0 < w := by linarith
  exact fun x hx => protected_interior hR hw hx (by rw [torusMaxDist_self]; simp; positivity)

lemma large_interior (K : Cells d L R w) (hR : 0 < R) (hw : 1 ≤ w)
    (hz : (cube K.k z ∩ threeCube d L q a).Nonempty) :
    K.large z ⊆ protectedBox d R w q a ∩ away d (4*R) (protectedBox d R w q a)ᶜ := by
  obtain ⟨y,hy⟩ := hz
  obtain ⟨hc,hm⟩ := Finset.mem_inter.mp hy
  have hy' := K.box_subset_large hR (by linarith) z hc
  intro x hx
  apply protected_interior hR hw hm
  obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup Finset.univ (Tails.fin_d_nonempty d)
    (fun j => min (x j-y j).val (L-(x j-y j).val))
  obtain ⟨m,hx',hl,hu⟩ := (Finset.mem_filter.mp hx).2 i
  obtain ⟨n,hy'',hl',hu'⟩ := (Finset.mem_filter.mp hy').2 i
  have ht := coordDist_intCast_le (L := L) (m-n)
  rw [Int.cast_sub,hx',hy'',sub_sub_sub_cancel_right] at ht
  unfold torusMaxDist
  rw [he]
  refine (Nat.cast_le.mpr ht).trans ?_
  rw [← Int.cast_natCast,← Int.abs_eq_natAbs,Int.cast_abs,Int.cast_sub,abs_le]
  constructor <;> linarith

lemma cut_preserves (p : Pair d L) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ goodShifts d R w q u a) :
    Pair.preserves R p (p.translateCut u hu t) (protectedBox d R w q a) := by
  have he := (Finset.mem_filter.mp ht).2
  refine ⟨?_,fun x => u (x-t),fun _ => hu _,fun x hx _ => he x hx,?_⟩
  · intro x hx
    simp [Pair.translateCut,Pair.truncate,he x hx]
  · intro x _ y _ i j
    exact p.truncate_kernel (fun x => u (x-t)) (fun _ => hu _) _ _

lemma trace_good (p : Pair d L) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1)
    (hR : 0 < R) (hw : 1 ≤ w) (ht : t ∈ goodShifts d R w q u a)
    (D : Grid d L q) (ha : a ∈ corners d L q) :
    (p.translateCut u hu t).weightedTrace (fun x => D.χ a x ^ 2) =
      p.weightedTrace (fun x => D.χ a x ^ 2) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : D.χ a x = 0
  · simp [hx]
  have hi := three_interior hR hw a (supp_chi_subset_threeCube D ha hx)
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => congrArg Complex.re
    (Pair.interior_eq (cut_preserves p hu ht) hi hi i i))

lemma occ_good (p : Pair d L) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1)
    (hR : 0 < R) (hw : 1 ≤ w) (ht : t ∈ goodShifts d R w q u a)
    (D : Grid d L q) (ha : a ∈ corners d L q) :
    (p.translateCut u hu t).cubeOcc D R a = p.cubeOcc D R a := by
  rw [Pair.cubeOcc,Pair.cubeOcc,trace_good p hu hR hw ht D ha]

lemma gamma_good (p : Pair d L) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1)
    (hR : 0 < R) (hw : 1 ≤ w) (ht : t ∈ goodShifts d R w q u a)
    (K : Cells d L R w) (W : Window) (η C₂ : ℝ) :
    (p.translateCut u hu t).gammaCube W R η C₂ q K.k K.large a =
      p.gammaCube W R η C₂ q K.k K.large a := by
  have hp := cut_preserves p hu ht
  simp only [Pair.gammaCube,hp.q_eq (three_interior hR hw a),Pair.badCells]
  congr 1
  refine Finset.sum_congr ?_ ?_
  · ext z
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => and_congr_right fun hz =>
      hp.bad_iff (large_interior K hR hw hz) η
  · intro z hz
    exact congrArg (1+·) (hp.trace_eq (large_interior K hR hw (Finset.mem_filter.mp hz).2.1))

end WeakExchange.Period
