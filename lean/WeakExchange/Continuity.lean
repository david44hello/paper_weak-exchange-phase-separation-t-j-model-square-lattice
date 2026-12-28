-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Finite
public import WeakExchange.Rounding
import Mathlib

/-! # Consequences of convergence along every sequence -/
@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence

/-- Uniform control near one limiting density, for all sufficiently large sides.
Both the density tolerance and the size threshold may depend on x. -/
theorem local_uniform {d : Dim} {J x ε : ℝ} (ht : HasEnergyLimit d J)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (he : 0 < ε) :
    ∃ n : ℕ, ∀ L h : ℕ, IsEvenTorusSize L → h ≤ torusSites d L → n ≤ L →
      dist (holeDensity d L h) x < 1 / ((n:ℝ) + 1) →
      dist (finiteEnergy d J L h) (energy d J x) < ε := by
  by_contra! bad
  choose L h hsz hh hbig hdist hbad using bad
  have hl : Tendsto L atTop atTop := tendsto_atTop_mono hbig tendsto_id
  have hd : Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hdist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hn := ht x hx L h (fun n => ⟨hsz n, hh n⟩) hl hd
  obtain ⟨n, hn'⟩ := (Metric.tendsto_nhds.mp hn ε he).exists
  exact (hbad n).not_gt hn'

theorem continuous_energy {d : Dim} {J : ℝ} (ht : HasEnergyLimit d J) :
    ContinuousOn (energy d J) (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε he
  obtain ⟨n, hn⟩ := local_uniform ht hx (half_pos he)
  let r := 1 / ((n:ℝ) + 1)
  refine ⟨r, by unfold r; positivity, ?_⟩
  intro y hy hyx
  have hlim := (limit_rounded ht hy).dist (tendsto_const_nhds (x := energy d J x))
  have near := (density_rounded d hy.1).dist (tendsto_const_nhds (x := x))
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply le_of_tendsto hlim
  filter_upwards [side_top.eventually_ge_atTop n, near.eventually (gt_mem_nhds hyx)]
    with k hk hnear
  exact (hn _ _ (side_size k) (rounded_le d hy k) hk hnear).le

lemma ends_nonempty (d : Dim) (J : ℝ) : (linearEnds d J).Nonempty := by
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  intro x hx
  rw [show x = 0 from hx.2.antisymm hx.1, energy_zero, mul_zero]

lemma ends_bounded (d : Dim) (J : ℝ) : BddAbove (linearEnds d J) :=
  ⟨1, fun _ hr => hr.1.2⟩

/-- The supremum is attained. This argument uses convergence at the
endpoint, including the possible endpoint 1. -/
theorem endpoint_greatest {d : Dim} {J : ℝ} (ht : HasEnergyLimit d J) :
    IsGreatest (linearEnds d J) (endpoint d J) := by
  have hc := csSup_mem_closure (ends_nonempty d J) (ends_bounded d J)
  have hd : closure (linearEnds d J) ⊆ Set.Icc 0 1 :=
    closure_minimal (fun _ hr => hr.1) isClosed_Icc
  refine ⟨⟨hd hc, ?_⟩, fun x hx => le_csSup (ends_bounded d J) hx⟩
  intro x hx
  rcases hx.2.eq_or_lt with h | h
  · subst x
    have hl := (continuous_energy ht).mono hd
    have hr : ContinuousOn (fun y => chemical d J * y) (closure (linearEnds d J)) :=
      (continuous_const.mul continuous_id).continuousOn
    have hs : linearEnds d J ⊆ {y ∈ closure (linearEnds d J) |
        energy d J y = chemical d J * y} :=
      fun y hy => ⟨subset_closure hy, hy.2 y ⟨hy.1.1, le_rfl⟩⟩
    exact (closure_minimal hs (isClosed_closure.isClosed_eq hl hr) hc).2
  · obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup (ends_nonempty d J) h
    exact hy.2 x ⟨hx.1, hxy.le⟩

end WeakExchange
