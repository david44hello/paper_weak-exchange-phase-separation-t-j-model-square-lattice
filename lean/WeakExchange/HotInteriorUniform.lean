-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.HotInterior
public import WeakExchange.BalancedLimit
import Mathlib

/-! # Uniform interior estimate in Proposition 15.1 -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open CellSurface Absorb HotCubes HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open Filter Topology

private lemma choose_width {ε : ℝ} (he : 0 < ε) (a b : ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ x : ℝ, 0 ≤ x → x ≤ t → a*x ≤ 1 ∧ b*x^2 ≤ min ε 1 := by
  have ha : ContinuousAt (fun x : ℝ => a*x) 0 := by fun_prop
  have hb : ContinuousAt (fun x : ℝ => b*x^2) 0 := by fun_prop
  have ht : ∀ᶠ x : ℝ in 𝓝 0, a*x < 1 ∧ b*x^2 < min ε 1 :=
    (ha.eventually (gt_mem_nhds (by simp))).and (hb.eventually
      (gt_mem_nhds (by simpa using lt_min he zero_lt_one)))
  obtain ⟨s,hs,h⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨s/2,half_pos hs,?_⟩
  intro x hx hxs
  obtain ⟨h₁,h₂⟩ := h (y := x) (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hx]; linarith)
  exact ⟨h₁.le,h₂.le⟩

/-- The area constant is fixed before ε. The choice of R₀ is uniform in
the population, grid size and number of dyadic blocks. -/
theorem hot_interior_uniform (d : Dim) (α : ℝ) {A : ℝ} (ha : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
    ∀ {R μ w : ℝ} {L q l m : ℕ} [NeZero L], R₀ ≤ R → 14*R ≤ q → 2*q < L →
    ∀ W : Window, W.α = α → (W.stop:ℝ)/R ≤ 1/R₀ → balanced d R μ W.n W.s →
    ∀ (hq : 2 ≤ q), CellParams L m l → 8*l ≤ q → q ∣ L →
    ∀ O : Region d L, IsGridUnion (cornerTorusGrid d L q) O →
    SurfaceLaw d R w A q O (Exterior.law hq m l O) →
    ∀ I : Region d L, 0 < (Exterior.law hq m l O).complRegion.weight I →
    ∀ (p : Pair d L) (H : Region d L),
    let S := hotBoundary d R q Iᶜ H
    (truncateKeep p (interiorCutoff R S) (interiorCutoff_mem_Icc R S)).excess W R μ I ≤
      p.excess W R μ I + ε * p.q W R (Pair.innerStrip d R I) +
        C * (((q:ℝ)/R)^(d.toNat-1) * H.card) := by
  let M := kappaConst d + 1
  refine ⟨interiorHotConst d α M A,interiorHotConst_nonneg d α M ha,?_⟩
  intro ε he
  obtain ⟨r,u,hr,hu,hμ⟩ := Balanced.balanced_rescaled_approx d (ζ := 1) zero_lt_one
  obtain ⟨t,ht,hs⟩ := choose_width he (64 * (2:ℝ)^Pair.oneBodyWhitneyExp d α M)
    (Pair.oneBodyRemConst d α M)
  let R₀ := max r (1 / min u t)
  have h₀ : 1 ≤ R₀ := hr.trans (le_max_left _ _)
  refine ⟨R₀,h₀,?_⟩
  intro R μ w L q l m _ hR h14 h2q W hα hstop hb hq hp hl hd O hO hπ I hi p H
  have hr₁ := h₀.trans hR
  have hrp := zero_lt_one.trans_le hr₁
  have hsmall : (W.stop:ℝ)/R ≤ min u t :=
    hstop.trans ((one_div_le_one_div_of_le (one_div_pos.mpr (lt_min hu ht))
      (show 1 / min u t ≤ R₀ from le_max_right _ _)).trans (by rw [one_div_one_div]))
  have hμ' := hμ R μ W.n W.s ((le_max_left _ _).trans hR) W.blocks W.first
    (le_min_iff.mp hsmall).1 hb
  have hm : R^2*μ ≤ M := by unfold M; linarith [(abs_lt.mp hμ').2]
  obtain ⟨hstep,herr⟩ := hs ((W.stop:ℝ)/R) (by positivity) (le_min_iff.mp hsmall).2
  rw [← mul_div_assoc,div_le_iff₀ hrp,one_mul] at hstep
  subst α
  exact hot_interior p W hm hstep herr hr₁ h14 h2q hq hp hl hd hO hπ hi H

end WeakExchange.TruncatedPair
