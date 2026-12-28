-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SingleSpin
public import WeakExchange.BalancedLimit
import Mathlib

/-! # A uniform density bound for the multiscale Fermi sea -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface Filter Topology
open scoped BigOperators

def densityCap (d : Dim) := fermiL1 d * (kappaConst d + 2) ^ (1 + d.toReal/2) + 2

lemma densityCap_pos (d : Dim) : 0 < densityCap d := by
  have := Sec1.fermiL1_pos d
  have := Sec1.kappaConst_pos d
  unfold densityCap
  positivity

/-- Each occupied mode contributes at least one unit to the rescaled
negative part at the raised trial level. In particular no approximation
of the discontinuous occupation indicator is needed. -/
lemma count_by_trial (d : Dim) (W : Window) {L : ℕ} [NeZero L] {R μ : ℝ}
    (hm : R^2 * μ ≤ kappaConst d + 1) :
    ((fermiModes d L W μ).card:ℝ) ≤
      ∑ k : Sites d L, max 0 (kappaConst d + 2 - R^2 * multiW d W.n W.s (Pair.frequency d L k)) := by
  let F := fermiModes d L W μ
  calc
    (F.card:ℝ) = ∑ _ ∈ F, (1:ℝ) := by simp
    _ ≤ ∑ k ∈ F, max 0 (kappaConst d + 2 - R^2 * multiW d W.n W.s (Pair.frequency d L k)) := by
      refine Finset.sum_le_sum fun k hk => le_trans ?_ (le_max_right _ _)
      have h := mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hk).2.le (sq_nonneg R)
      linarith only [h,hm]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
      (fun _ _ _ => le_max_left _ _)

theorem density_eventually (d : Dim) (W : Window) {R μ : ℝ} (hr : 0 < R)
    (hm : R^2 * μ ≤ kappaConst d + 1)
    (ht : Balanced.trialNegPartIntegral d R W.n W.s (kappaConst d+2) ≤ densityCap d-1) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      ((fermiModes d L W μ).card:ℝ) / (torusSites d L:ℝ) ≤ densityCap d / R^d.toNat := by
  let f := fun p => max 0 (kappaConst d + 2 - R^2 * multiW d W.n W.s p)
  have hf : Continuous f :=
    continuous_const.max (continuous_const.sub (continuous_const.mul (multiW_continuous d W.n W.s)))
  let Lseq : ℕ → ℕ := fun n => n+1
  have : ∀ n, NeZero (Lseq n) := fun n => ⟨Nat.succ_ne_zero n⟩
  have hs : Tendsto Lseq atTop atTop := tendsto_add_atTop_nat 1
  have hlim := (tendsto_torus_riemann_sum d hf Lseq hs).const_mul (R^d.toNat)
  have hlt : Balanced.trialNegPartIntegral d R W.n W.s (kappaConst d+2) < densityCap d :=
    by linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hlt))
  filter_upwards [eventually_ge_atTop (N+1)] with L hL _
  obtain ⟨m,rfl⟩ : ∃ m, L = m+1 := ⟨L-1, by omega⟩
  rw [le_div_iff₀' (by positivity)]
  refine le_trans ?_ (hN m (by omega)).le
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (count_by_trial d W hm)
    (Nat.cast_nonneg _)) (by positivity)

/-- Uniformity in n, with a final large-L threshold for each window. -/
theorem density_uniform (d : Dim) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ {R μ : ℝ} (W : Window), R₀ ≤ R →
      (W.stop:ℝ)/R ≤ 1/R₀ → balanced d R μ W.n W.s →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
        ((fermiModes d L W μ).card:ℝ)/(torusSites d L:ℝ) ≤ densityCap d / R^d.toNat := by
  have hκ := Sec1.kappaConst_pos d
  obtain ⟨r,u,hr,hu,h⟩ := Balanced.balanced_rescaled_approx d zero_lt_one
  obtain ⟨r',u',hr',hu',h'⟩ := Balanced.trial_negPart_approx d
    (κ := kappaConst d + 2) (by positivity) zero_lt_one
  let T := max (max r r') (1 / min u u')
  have h₁ : r ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : r' ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨T,hr.trans h₁,?_⟩
  intro R μ W hR hw hb
  have hs : (W.stop:ℝ)/R ≤ min u u' :=
    hw.trans ((one_div_le_one_div_of_le (one_div_pos.mpr (lt_min hu hu')) (le_max_right _ _)).trans
      (by rw [one_div_one_div]))
  have hμ := h R μ W.n W.s (h₁.trans hR) W.blocks W.first (le_min_iff.mp hs).1 hb
  have ht := h' R W.n W.s (h₂.trans hR) W.blocks W.first (le_min_iff.mp hs).2
  apply density_eventually d W (zero_lt_one.trans_le (hr.trans (h₁.trans hR)))
  · linarith [(abs_lt.mp hμ).2]
  · unfold densityCap
    linarith only [(abs_lt.mp ht).2]

end WeakExchange.TruncatedPair
