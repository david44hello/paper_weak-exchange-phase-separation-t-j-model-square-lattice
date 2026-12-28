-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.QuarticFirst
public import WeakExchange.CellSurface
public import WeakExchange.OutsideCut
import Mathlib

/-! # The exterior profile of the jittered partition as an exact quartic average -/

@[expose] public section
noncomputable section
namespace WeakExchange.Quartic
open CellSurface HubbardCoexistence HubbardSurface HubbardFerro
open scoped BigOperators

variable {q : ℕ}

variable {d : Dim} {L m l : ℕ} [NeZero L]

/-- Resampling one coordinate of the product distribution. -/
lemma resample {D : ℕ} {M : ℝ} {w : Fin D → Fin q → ℝ}
    (hw : ShiftWeights D q M w) (a : Fin D) (F : (Fin D → Fin q) → ℝ) :
    (shiftProdLaw hw).mean F = ∑ k : Fin q,
      w a k * (shiftProdLaw hw).mean (fun t => F (Function.update t a k)) := by
  let T := (Fin D → Fin q) × Fin q
  let s : T → T := fun z => (Function.update z.1 a z.2,z.1 a)
  have hs : Function.Involutive s := by
    intro z
    simp [s]
  let f (z : T) := (shiftProdLaw hw).weight z.1 * w a z.2 * F z.1
  have h (t : Fin D → Fin q) (k : Fin q) : f (s (t,k)) =
      w a k * ((shiftProdLaw hw).weight t * F (Function.update t a k)) := by
    simp only [f,s,shiftProdLaw]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => w i (Function.update t a k i))
          (Finset.mem_univ a),
        ← Finset.mul_prod_erase Finset.univ (fun i => w i (t i)) (Finset.mem_univ a)]
    have he : ∏ i ∈ Finset.univ.erase a, w i (Function.update t a k i) =
        ∏ i ∈ Finset.univ.erase a, w i (t i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [he,Function.update_self]
    ring
  calc
    _ = ∑ z : T, f z := by
      rw [Fintype.sum_prod_type]
      simp only [f, ← Finset.sum_mul, ← Finset.mul_sum, hw.sum_one,mul_one,Law.mean]
    _ = ∑ z : T, f (s z) := (Equiv.sum_comp (hs.toPerm) f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      simp only [h,Law.mean,Finset.mul_sum]

lemma snap_translate (O : Region d L) (v : Sites d L) (ω : PartDraw d L m l) :
    snappedBoundary m l O v (shiftPartDraw v ω) =
      shiftRegion (snapRegion m l ω O) v := by
  ext x
  rw [mem_shiftRegion]
  simp only [snappedBoundary,snapRegion,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,
    true_and,partCorner_shiftPartDraw,partCell_shiftPartDraw,mem_shiftRegion,add_sub_cancel_right]
  apply exists_congr
  intro J
  exact and_congr_right fun _ => mem_shiftRegion

def background (m l : ℕ) (O : Region d L) (x : Sites d L) :=
  (∑ ω : PartDraw d L m l, if x ∈ (snapRegion m l ω O)ᶜ then (1:ℝ) else 0) /
    (Fintype.card (PartDraw d L m l) : ℝ)

lemma background_mem (m l : ℕ) (O : Region d L) (x : Sites d L) :
    background m l O x ∈ Set.Icc (0:ℝ) 1 := by
  unfold background
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => by split <;> norm_num) (by positivity),
    div_le_one_of_le₀ ?_ (by positivity)⟩
  exact (Finset.sum_le_sum (g := fun _ => (1:ℝ))
    (fun ω _ => by split <;> norm_num)).trans (by simp)

lemma profile_conv {M : ℝ} {w : Fin d.toNat → Fin q → ℝ}
    (hw : ShiftWeights d.toNat q M w) (m l : ℕ) (O : Region d L) (x : Sites d L) :
    Outside.extProfile (section8Law m l hw O) x ^ 2 =
      (shiftProdLaw hw).mean fun t => background m l O (x - shiftSite t) := by
  rw [Outside.extProfile_sq,section8Law,Law.mean_map,Law.mean_prodUniform]
  refine congrArg (shiftProdLaw hw).mean (funext fun t => ?_)
  let v : Sites d L := shiftSite t
  let f (ω : PartDraw d L m l) := if x ∈ (snappedBoundary m l O v ω)ᶜ then (1:ℝ) else 0
  change (∑ ω, f ω) / _ = _
  rw [← Equiv.sum_comp (shiftPartDraw v) f]
  simp only [f,snap_translate,Finset.mem_compl,mem_shiftRegion,background,v]

def siteAt (t : ShiftDraw d q) (a : Fin d.toNat) (j : ℕ) : Sites d L :=
  Function.update (shiftSite t) a ((j : ZMod L)-1)

lemma profile_line (hq : 2 ≤ q) (m l : ℕ) (O : Region d L) (x : Sites d L) (a : Fin d.toNat) :
    let π := section8Law m l (quarticShiftWeights_valid d.toNat hq) O
    let φ := Outside.extProfile π
    let e := (Pi.single a 1 : Sites d L)
    ∃ g : ℕ → ℝ, (∀ k, g k ∈ Set.Icc (0:ℝ) 1) ∧
      line q g 0 = total q * φ (x+e)^2 ∧ line q g 1 = total q * φ x^2 ∧
      line q g 2 = total q * φ (x-e)^2 := by
  intro π φ e
  let hw := quarticShiftWeights_valid d.toNat hq
  let ρ := shiftProdLaw hw
  let g (j : ℕ) := ρ.mean fun t => background m l O (x - siteAt t a j)
  have hg (j : ℕ) : g j ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(ρ.mean_const 0).symm.le.trans (ρ.mean_le fun _ _ => (background_mem ..).1),
      (ρ.mean_le (g := fun _ => 1) fun _ _ => (background_mem ..).2).trans (ρ.mean_const 1).le⟩
  have heq (y : Sites d L) (j : ℕ)
      (he : ∀ (k : Fin q) (t : ShiftDraw d q),
        y - shiftSite (Function.update t a k) = x - siteAt t a (k.val + j)) :
      line q g j = total q * φ y ^ 2 := by
    unfold φ π
    rw [profile_conv,resample hw a,Finset.mul_sum]
    unfold line
    rw [← Fin.sum_univ_eq_sum_range (fun k => quarticTerm q k * g (k+j))]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [he]
    change _ = total q * ((quarticTerm q k.val / total q) * g (k.val + j))
    rw [← mul_assoc,mul_div_cancel₀ _ (total_pos hq).ne']
  refine ⟨g,hg,heq _ _ ?_,heq _ _ ?_,heq _ _ ?_⟩ <;>
    intro k t <;> funext i <;> by_cases hi : i = a <;>
    simp [siteAt,shiftSite,e,hi] <;> ring

end WeakExchange.Quartic
