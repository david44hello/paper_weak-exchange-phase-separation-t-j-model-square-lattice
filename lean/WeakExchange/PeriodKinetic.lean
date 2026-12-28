-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PeriodBad
import Mathlib

/-! # Transport of the internal kinetic energy of a finite box -/

@[expose] public section
noncomputable section
namespace WeakExchange.Period
open HubbardCoexistence HubbardFerro HubbardSurface Tails ShiftBounds
open scoped Matrix

variable {d : Dim} {L : ℕ} [NeZero L] {R r : ℝ} {p : Pair d L}
  {t : Sites d L} {A : Finset (Sites d L)} {W : Window}

lemma along_step (h : buffered p t r) (x : Sites d L) (a : Fin d.toNat)
    {s : ℕ} (hs : (s:ℝ) ≤ r)
    (hx : x ∈ p.Ω ∨ x + Pi.single a (s:ZMod L) ∈ p.Ω) :
    liftSite t x + Pi.single a (s:ℤ) = liftSite t (x + Pi.single a (s:ZMod L)) := by
  apply same_step h hx
  · intro i
    have hr := (Nat.cast_nonneg s).trans hs
    by_cases he : i = a <;> simp [he,hs,hr]
  · intro i
    by_cases he : i = a <;> simp [he]

lemma fold_step (t x : Sites d L) (a : Fin d.toNat) (s : ℕ) :
    foldSite t (liftSite t x + Pi.single a (s:ℤ)) = x + Pi.single a (s:ZMod L) := by
  ext i
  by_cases he : i = a <;> simp [he,foldSite,liftSite]
  abel

def bondSq (p : Pair d L) (A : Finset (Sites d L)) (x : Sites d L)
    (a : Fin d.toNat) (s : ℕ) (i : Fin 2 × Orb d L) : ℝ :=
  let y := x + Pi.single a (s:ZMod L)
  if y ∈ A then ‖p.F (y,i.1) i.2 - p.F (x,i.1) i.2‖^2 / (s:ℝ)^2 else 0

lemma bondSq_lift (h : buffered p t r) (A : Finset (Sites d L))
    (x : Sites d L) (a : Fin d.toNat) {s : ℕ} (hs : (s:ℝ) ≤ r) (i : Fin 2 × Orb d L) :
    let z := liftSite t x + Pi.single a (s:ℤ)
    let F := column (liftFactor p t) i
    (if z ∈ liftSet t A then ‖F z - F (liftSite t x)‖^2 / (s:ℝ)^2 else 0) =
      bondSq p A x a s i := by
  intro z F
  let y := x + Pi.single a (s:ZMod L)
  by_cases he : z = liftSite t y
  · obtain ⟨b,j⟩ := i
    simp only [F,he,mem_lift,lift_column,bondSq,y]
  have hz : z ∉ liftSet t A := fun hm => he (by
    have hf : foldSite t z = y := fold_step t x a s
    rw [← hf,lift_fold hm])
  have hxy : ¬ (x ∈ p.Ω ∨ y ∈ p.Ω) := fun hb => he (along_step h x a hs hb)
  rw [ite_eq_right hz]
  unfold y at hxy
  simp [bondSq,F_eq_zero_of_notMem p (not_or.mp hxy).1,
    F_eq_zero_of_notMem p (not_or.mp hxy).2]

lemma avg_sum {ι : Type*} (n s : ℕ) (I : Finset ι) (φ : ι → ℕ → ℝ) :
    scaleAvg n s (fun j => ∑ i ∈ I, φ i j) = ∑ i ∈ I, scaleAvg n s (φ i) :=
  HubbardTexture.scaleAvg_sum n s I φ

lemma avg_congr {f g : ℕ → ℝ} (W : Window) (h : ∀ s, s < W.stop → f s = g s) :
    scaleAvg W.n W.s f = scaleAvg W.n W.s g := by
  simp only [scaleAvg_eq_sum_dyadicScales]
  exact Finset.sum_congr rfl fun z hz => congrArg (_ * ·) (h _ (mem_dyadicScales_pos W.first hz).2)

lemma shifted_bondSq (p : Pair d L) (A : Finset (Sites d L)) (R : ℝ)
    (a : Fin d.toNat) (s : ℕ) :
    p.shifted A R (fun _ _ => HubbardTexture.sq2) a s =
      ∑ x ∈ A, ∑ i, R^2 * bondSq p A x a s i := by
  rw [Pair.shifted,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := Orb d L)]
  simp only [bondSq,HubbardTexture.sq2,Pair.deltaColumn]
  split
  · rw [Finset.sum_comm]
    simp only [Finset.mul_sum,div_pow]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  · simp

theorem q_lift (h : buffered p t W.stop) (A : Finset (Sites d L)) (R : ℝ) :
    localQ R W.n W.s (liftSet t A) (liftFactor p t) = p.q W R A := by
  unfold localQ internalQ
  simp_rw [lift_sum,Finset.mul_sum,← scaleAvg_const_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2 × Orb d L)))
    (t := (Finset.univ : Finset (Fin d.toNat)))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [show p.shifted A R (fun _ _ => HubbardTexture.sq2) a =
    (fun s => ∑ x ∈ A, ∑ i, R^2 * bondSq p A x a s i) from
    funext (shifted_bondSq p A R a)]
  simp_rw [← avg_sum]
  apply avg_congr W
  intro s hs
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (R^2 * ·) (bondSq_lift h A x a (Nat.cast_le.mpr hs.le) i)

end WeakExchange.Period
