-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PeriodEnergy
import Mathlib

/-! # The local analytic input to the low-density cube estimate -/

@[expose] public section
noncomputable section
namespace WeakExchange.Period
open HubbardCoexistence HubbardFerro HubbardSurface Tails ShiftBounds
open scoped Matrix

variable {d : Dim} {L q : ℕ} [NeZero L] {R μ : ℝ} {t a : Sites d L}
  {W : Window} {A Y : Finset (Sites d L)}

lemma occupied_trace (p : Pair d L) (A : Finset (Sites d L)) :
    p.localTrace A = p.localTrace (A ∩ p.Ω) := by
  symm
  refine Finset.sum_subset Finset.inter_subset_left ?_
  intro x hx hx'
  have h : x ∉ p.Ω := fun h => hx' (Finset.mem_inter.mpr ⟨hx,h⟩)
  simp [gamma_eq_zero_of_notMem_left p h]

lemma weighted_chi_le (p : Pair d L) (D : Grid d L q) (ha : a ∈ corners d L q) :
    p.weightedTrace (fun x => D.χ a x ^ 2) ≤
      p.localTrace (Finset.univ.filter fun z => D.χ a z ≠ 0) := by
  unfold Pair.weightedTrace Pair.localTrace
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : D.χ a x = 0
  · simp [hx]
  rw [ite_eq_left hx]
  obtain ⟨h₀,h₁⟩ := D.range a ha x
  exact mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => p.diag_re_nonneg x i) (by nlinarith)

lemma occupied_weight (hR : 0 < R) (A Ω : Finset (Sites d L)) :
    ((A ∩ Ω).card:ℝ) ≤ ∑ x ∈ Ω, torusWeight R A x := by
  have he : ((A ∩ Ω).card:ℝ) = ∑ x ∈ A ∩ Ω, torusWeight R A x := by
    rw [Finset.sum_congr rfl (fun x hx => torusWeight_eq_one_of_mem R
      (Finset.mem_inter.mp hx).1), Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun x _ _ => torusWeight_nonneg hR _ x)

lemma defect_subbox (hR : 0 < R) (p : Pair d L) (t : Sites d L) (μ : ℝ) (W : Window)
    (hsub : A ⊆ Y) (ha : A.Nonempty) :
    weightedDefect R μ W.n W.s (liftSet t A) (liftSet t p.Ω) (liftSpin p t) (liftGamma p t) ≤
      (∑ x, torusWeight R Y x * siteDefect p t R μ W.n W.s x) / R^d.toNat := by
  refine le_trans ?_ (weightedDefect_fold p t hR μ W.n W.s Y)
  have he := weightedDefect_compare (μ := μ) (n := W.n) (s := W.s) hR le_rfl
    (show (liftSet t A).Nonempty from ha.image _)
    (show (liftSet t Y).Nonempty from (ha.mono hsub).image _) (fun z hz => by
      have hy : z ∈ liftSet t Y := Finset.image_mono (liftSite t) hsub hz
      have hzz : closeTo (0*R) z z := by intro i; simp
      exact hzz.dist_le hy) (lift_admissible p t)
  simpa using he

/-- Restricting to occupied sites improves the volume term. The
surrounding periodic set Y may contain every higher-weight site. -/
theorem support_tail (d : Dim) :
    ∃ C R₀ u : ℝ, 0 < C ∧ 0 < R₀ ∧ 0 < u ∧
      ∀ (R μ : ℝ) (W : Window), R₀ ≤ R → (W.stop:ℝ)/R ≤ u → balanced d R μ W.n W.s →
      ∀ {L : ℕ} [NeZero L] (p : Pair d L) (t : Sites d L) (A Y : Finset (Sites d L)),
        A ⊆ Y → p.localTrace A ≤ C * ((∑ x ∈ p.Ω, torusWeight R A x) / R^d.toNat +
          (∑ x, torusWeight R Y x * siteDefect p t R μ W.n W.s x) / R^d.toNat) := by
  obtain ⟨C,u,hC,hu,h⟩ := mesh_tails d
  obtain ⟨R₀,z,hr,hz,hm⟩ := mesh_threshold d hu
  let C₁ := 8 * 3 ^ d.toNat * C ^ 2
  let C₂ := 2 * (C * 2 ^ (2*d.toNat+1)) ^ 2
  have hc₁ : 0 < C₁ := by unfold C₁; positivity
  have hc₂ : 0 < C₂ := by unfold C₂; positivity
  refine ⟨max C₁ C₂,R₀,min u z,by positivity,hr,by positivity,?_⟩
  intro R μ W hR hmesh hbal L _ p t A Y hsub
  have hr' := hr.trans_le hR
  obtain ⟨h₁₆,_,hμ,hκ,_⟩ := hm R μ W.n W.s hR W.blocks W.first (le_min_iff.mp hmesh).2 hbal
  have hR' : 1 ≤ R := by linarith
  obtain ⟨hh,hl⟩ := h R μ W.n W.s hR' W.blocks W.first (le_min_iff.mp hmesh).1 hμ hκ
  have hm₁ := Finset.sum_nonneg (s := p.Ω) fun x _ => torusWeight_nonneg hr' A x
  have hm₂ : 0 ≤ ∑ x, torusWeight R Y x * siteDefect p t R μ W.n W.s x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (torusWeight_nonneg hr' Y x) (siteDefect_nonneg hr' x)
  rw [occupied_trace p A]
  rcases (A ∩ p.Ω).eq_empty_or_nonempty with he|hne
  · rw [he,Pair.localTrace,Finset.sum_empty]
    positivity
  have ht := latTrace_le hR' hC.le hκ hh hl (lift_admissible p t)
    (fun x _ => liftSpin_unit p t x) (liftSet t (A ∩ p.Ω))
  rw [lift_trace,card_lift] at ht
  refine ht.trans ?_
  rw [mul_add]
  exact add_le_add
    (mul_le_mul (le_max_left C₁ C₂) (div_le_div_of_nonneg_right (occupied_weight hr' A p.Ω)
      (by positivity)) (by positivity) (by positivity))
    (mul_le_mul (le_max_right C₁ C₂)
      (defect_subbox hr' p t μ W (Finset.inter_subset_left.trans hsub) hne)
      (weightedDefect_nonneg hr' (lift_admissible p t)) (by positivity))

theorem cube_tail (d : Dim) :
    ∃ C R₀ u : ℝ, 0 < C ∧ 0 < R₀ ∧ 0 < u ∧
      ∀ (R μ : ℝ) (W : Window), R₀ ≤ R → (W.stop:ℝ)/R ≤ u → balanced d R μ W.n W.s →
      ∀ {L q : ℕ} [NeZero L] (p : Pair d L) (t : Sites d L) (D : Grid d L q)
        (a : Sites d L), a ∈ corners d L q →
        p.weightedTrace (fun x => D.χ a x ^ 2) ≤ C *
          ((∑ x ∈ p.Ω, torusWeight R (Finset.univ.filter fun z => D.χ a z ≠ 0) x) / R^d.toNat +
            localBudget p t R μ W q a) := by
  obtain ⟨C,R₀,u,hC,hr,hu,h⟩ := support_tail d
  refine ⟨C,R₀,u,hC,hr,hu,?_⟩
  intro R μ W hR hmesh hb L q _ p t D a ha
  exact (weighted_chi_le p D ha).trans (h R μ W hR hmesh hb p t _ _
    (fun x hx => supp_chi_subset_threeCube D ha (Finset.mem_filter.mp hx).2))

end WeakExchange.Period
