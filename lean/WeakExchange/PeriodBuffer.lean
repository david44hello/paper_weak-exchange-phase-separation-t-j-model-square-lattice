-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PeriodDefect
import Mathlib

/-! # Agreement across near bonds for pairs supported away from the seam -/

@[expose] public section
noncomputable section
namespace WeakExchange.Period
open HubbardCoexistence HubbardFerro HubbardSurface Tails ShiftBounds

variable {d : Dim} {L : ℕ} [NeZero L] {R r w η : ℝ} {p : Pair d L}
  {t x y : Sites d L} {n s : ℕ}

/-- The support stays at least r sites from the cut, strictly on the upper side. -/
def buffered (p : Pair d L) (t : Sites d L) (r : ℝ) : Prop :=
  ∀ x ∈ p.Ω, ∀ i, r ≤ (liftSite t x i:ℝ) ∧ (liftSite t x i:ℝ) + r < L

lemma buffered.mono (h : buffered p t r) (hR : R ≤ r) : buffered p t R := by
  intro x hx i
  obtain ⟨hl,hr⟩ := h x hx i
  constructor <;> linarith

lemma buffered_cut (p : Pair d L) (t : Sites d L) {b : ℕ} (hb : r ≤ b)
    (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1)
    (hz : ∀ x ∈ Pair.strip d L b, u x = 0) :
    buffered (p.translateCut u hu t) t r := by
  intro x hx i
  have he : u (x-t) ≠ 0 := (Finset.mem_filter.mp hx).2
  have h : ¬((x i - t i).val < b ∨ L ≤ (x i - t i).val + b) :=
    fun hm => he (hz _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hm⟩))
  unfold liftSite
  push_cast
  exact ⟨hb.trans (Nat.cast_le.mpr (by omega)), lt_of_le_of_lt
    (add_le_add_right hb _) (by exact_mod_cast (show (x i-t i).val+b < L by omega))⟩

lemma shifted_coord (h : buffered p t r) (hx : x ∈ p.Ω)
    {i : Fin d.toNat} {a : ℤ} (ha : |(a:ℝ)| ≤ r) (he : (a:ZMod L) = y i - x i) :
    liftSite t y i = liftSite t x i + a := by
  obtain ⟨hl,hr⟩ := h x hx i
  have hl' : 0 ≤ liftSite t x i + a := by
    exact_mod_cast (show 0 ≤ (liftSite t x i:ℝ) + a by linarith [(abs_le.mp ha).1])
  have hr' : liftSite t x i + a < (L:ℤ) := by
    exact_mod_cast (show (liftSite t x i:ℝ) + a < L by linarith [(abs_le.mp ha).2])
  have hcast : ((liftSite t x i + a : ℤ) : ZMod L) = y i - t i := by
    rw [Int.cast_add,he]
    simp only [liftSite,Int.cast_natCast,ZMod.natCast_zmod_val]
    abel
  change ((y i - t i).val : ℤ) = _
  rw [← hcast,ZMod.val_intCast,Int.emod_eq_of_lt hl' hr']

lemma same_step (h : buffered p t r) (hxy : x ∈ p.Ω ∨ y ∈ p.Ω)
    {z : Lattice d} (hz : ∀ i, ((z i).natAbs:ℝ) ≤ r)
    (he : ∀ i, (z i : ZMod L) = y i - x i) :
    liftSite t x + z = liftSite t y := by
  ext i
  have hb : |(z i:ℝ)| ≤ r := by
    rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    exact hz i
  rw [Pi.add_apply]
  rcases hxy with hx|hy
  · exact (shifted_coord h hx hb (he i)).symm
  · have hh := shifted_coord h hy (i := i) (a := -(z i)) (by simpa using hb)
      (y := x) (by rw [Int.cast_neg,he,neg_sub])
    omega

lemma spin_lift (p : Pair d L) (t x : Sites d L) (i : Fin 3) :
    magField (liftSet t p.Ω) (liftSpin p t) (liftSite t x) i = p.torusMag x i := by
  simp only [magField,Pair.torusMag,liftSpin,mem_lift,fold_lift]

lemma spin_step (h : buffered p t r) (x : Sites d L) (z : Lattice d)
    (hz : ∀ i, ((z i).natAbs:ℝ) ≤ r) (i : Fin 3) :
    magField (liftSet t p.Ω) (liftSpin p t) (liftSite t x + z) i =
      p.torusMag (fun j => x j + (z j : ZMod L)) i := by
  let y : Sites d L := fun j => x j + (z j : ZMod L)
  by_cases hy : y ∈ p.Ω
  · have he := same_step (x := x) h (Or.inr hy) hz (by intro j; simp [y])
    rw [he,spin_lift]
  have hf : foldSite t (liftSite t x+z) = y := by
    ext j
    simp [foldSite,liftSite,y]
    abel
  have hn : liftSite t x+z ∉ liftSet t p.Ω :=
    fun hm => hy (hf ▸ folded_mem hm)
  rw [magField,ite_eq_right hn]
  exact (ite_eq_right hy).symm

theorem localOsc_le_siteDefect (h : buffered p t R) (hR : 0 < R) (μ : ℝ) (n s : ℕ)
    (x : Sites d L) : p.localOsc R x ≤ siteDefect p t R μ n s x := by
  let D := localDefect d R μ n s (liftSet t p.Ω) (liftSpin p t) (liftGamma p t)
  let Y := (foldSite t) ⁻¹' ({x} : Set (Sites d L))
  let z : ↥Y := ⟨liftSite t x,fold_lift t x⟩
  have hs : Summable D := (tsum_localDefect_div_eq_integratedDefect d hR μ n s _ _
    (liftGamma p t)).1
  have hle : D z.val ≤ siteDefect p t R μ n s x :=
    (hs.subtype Y).le_tsum z (fun y _ =>
      localDefect_nonneg d hR.le μ n s _ _ (lift_admissible p t) y.val)
  refine le_trans ?_ ((localOscillation_le_localDefect d hR.le μ n s _ _
    (lift_admissible p t) (liftSite t x)).trans hle)
  rw [Pair.localOsc,localOscillation]
  refine le_of_eq (congrArg (fun v : ℝ => v / R^d.toNat) (Finset.sum_congr rfl ?_))
  intro u hu
  simp only [spin_lift,spin_step h x u ((mem_shifts_iff hR.le).mp hu)]

end WeakExchange.Period
