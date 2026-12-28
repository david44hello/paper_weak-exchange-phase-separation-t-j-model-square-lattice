-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PeriodBuffer
import Mathlib

/-! # Periodic bad-cell bound for all enlarged cells of a cut pair -/

@[expose] public section
noncomputable section
namespace WeakExchange.Period
open HubbardCoexistence HubbardFerro HubbardSurface Tails ShiftBounds

variable {d : Dim} {L : ℕ} [NeZero L] {R w η : ℝ}
  {p : Pair d L} {t z x : Sites d L} {A : Finset (Sites d L)}

lemma bad_occupied (_hR : 0 < R) (hη : 0 < η) (hbad : p.bad R η A) :
    ∃ x ∈ A, x ∈ p.Ω := by
  by_contra! he
  have ha : A ∩ p.Ω = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
    he x (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
  have ht : p.localTrace A = 0 := by
    exact Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun i _ => by
      rw [gamma_eq_zero_of_notMem_left p (he _ hy)]
      rfl
  apply hbad.2
  simp [Pair.empty,ha,ht,hη.le]

lemma large_center (K : Cells d L R w) (z : Sites d L) : z ∈ K.large z := by
  classical
  have hp : (1:ℝ) ≤ K.k := by exact_mod_cast K.pos
  have hw := K.size.2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => ⟨0,by simp,?_,?_⟩⟩ <;>
    push_cast <;> linarith

lemma large_coordinates (K : Cells d L R w) (hb : buffered p t (40*w*R))
    (hx : x ∈ K.large z) (ho : x ∈ p.Ω) :
    ∀ a ∈ K.large z, ∀ b ∈ K.large z, ∀ i,
      |((liftSite t a i - liftSite t b i : ℤ):ℝ)| ≤ 40*w*R ∧
      windowCoord (a i - b i) = liftSite t a i - liftSite t b i := by
  classical
  intro a ha b hc i
  obtain ⟨u,hu,hu₁,hu₂⟩ := (Finset.mem_filter.mp ha).2 i
  obtain ⟨v,hv,hv₁,hv₂⟩ := (Finset.mem_filter.mp hc).2 i
  obtain ⟨q,hq,hq₁,hq₂⟩ := (Finset.mem_filter.mp hx).2 i
  have he (a : Sites d L) (m : ℤ) (hm : (m:ZMod L) = a i - z i)
      (hm₁ : -(20*w*R) ≤ (m:ℝ) - (K.k - (1:ℝ))/2)
      (hm₂ : (m:ℝ) - (K.k - (1:ℝ))/2 < 20*w*R) :
      liftSite t a i = liftSite t x i + (m-q) := by
    refine shifted_coord hb ho ?_ ?_
    · rw [Int.cast_sub,abs_le]
      constructor <;> linarith
    · rw [Int.cast_sub,hm,hq,sub_sub_sub_cancel_right]
  rw [he a u hu hu₁ hu₂,he b v hv hv₁ hv₂,
    show liftSite t x i + (u-q) - (liftSite t x i + (v-q)) = u-v by abel]
  have hc' : ((u-v:ℤ) : ZMod L) = a i - b i := by
    rw [Int.cast_sub,hu,hv,sub_sub_sub_cancel_right]
  have hm : |((u-v:ℤ):ℝ)| ≤ 40*w*R := by rw [Int.cast_sub,abs_le]; constructor <;> linarith
  obtain ⟨hl,hr⟩ := hb _ ho i
  refine ⟨hm,?_⟩
  rw [← hc']
  apply Sec7.windowCoord_eq_of_bounds
  · exact_mod_cast (show -(L:ℝ) ≤ 2*((u-v:ℤ):ℝ) by linarith [(abs_le.mp hm).1])
  · exact_mod_cast (show 2*((u-v:ℤ):ℝ) < L by linarith [(abs_le.mp hm).2])

/-- A bad box always meets the support. The buffer around that one
occupied site is enough to put the entire box in one integer chart. -/
theorem bad_large (d : Dim) (hw : 0 ≤ w) (hη : 0 < η) :
    ∃ c R₀ u : ℝ, 0 < c ∧ 0 < R₀ ∧ 0 < u ∧
      ∀ (R μ : ℝ) (n s : ℕ), R₀ ≤ R → 1 ≤ n → 1 ≤ s →
        ((2^n*s : ℕ):ℝ) / R ≤ u → balanced d R μ n s →
      ∀ {L : ℕ} [NeZero L] (p : Pair d L) (t : Sites d L) (K : Cells d L R w),
        buffered p t (40*w*R) → ∀ z : Sites d L, p.bad R η (K.large z) →
        c * (1 + p.localTrace (K.large z)) ≤
          (∑ y, torusWeight R (K.box z) y * siteDefect p t R μ n s y) / R^d.toNat := by
  obtain ⟨c,R₀,u,hc,hr,hu,h⟩ := periodic_bad d (by positivity : 0 ≤ 40*w) hη
  refine ⟨c,R₀,u,hc,hr,hu,?_⟩
  intro R μ n s hR hn hs hmesh hbal L _ p t K hb z hbad
  obtain ⟨x,hx,ho⟩ := bad_occupied (hr.trans_le hR) hη hbad
  have he := large_coordinates K hb hx ho
  refine h R μ n s hR hn hs hmesh hbal p t z (K.large z) (K.box z)
    (mem_cube_self K.pos z) ⟨z,large_center K z⟩
    (fun a ha b hc i => (he _ ha _ hc i).2) ?_ hbad
  intro y hy i
  rw [← Int.cast_natCast,← Int.abs_eq_natAbs,Int.cast_abs]
  exact (he _ hy z (large_center K z) i).1

end WeakExchange.Period
