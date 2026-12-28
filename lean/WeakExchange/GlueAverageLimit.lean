-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAveragePressure
public import WeakExchange.PadLimit
import Mathlib

/-! # The pressure limit and a reference state with prescribed asymptotic density -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

variable {d : Dim} {J m R x ε : ℝ}

lemma scaled_exchange (hJ : 0 < J) (hR : R = polaronR d (4/J)) :
    R^2 * R^d.toNat * J = 1 := by
  have hr : 0 < R := hR.symm ▸ polaronR_pos d (by positivity)
  have he : R^2 * J = (R^d.toNat)⁻¹ := hR.symm ▸ Absorb.polaronR_sq_mul_exchange d hJ
  rw [mul_right_comm, he, inv_mul_cancel₀ (by positivity)]

lemma rate_eq (hJ : 0 < J) (hR : R = polaronR d (4/J)) (m : ℝ) (L k : ℕ) [NeZero L] :
    rate d J m L k = R^2 * R^d.toNat * ((finiteEnergy d J L k - m*holeDensity d L k) +
      (rawF d J L 0 / (L:ℝ)^d.toNat + J*exchangeDensity d.toNat)) := by
  rw [normalized_energy]
  simp only [rate, ← hR, torusSites, Nat.cast_pow]
  linear_combination -exchangeDensity d.toNat * scaled_exchange hJ hR

lemma even_eventually {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (side n)) :
    ∀ᶠ L in atTop, IsEvenTorusSize L → P L := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (side N)] with L hL he
  obtain ⟨k,hk⟩ := he.2
  unfold side at hL
  have e : L = side (k-2) := by unfold side; omega
  rw [e]
  exact hN _ (by omega)

/-- The error from the torus ground energy at zero holes is common to every
sector. The rounded sector gives the upper bound and the uniform supporting
line gives the lower bound at the minimizing count. -/
theorem pressure_limit (hJ : 0 < J) (hR : R = polaronR d (4/J))
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hs : Supports (energy d J) x m) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L →
      let k := ⌊x * (torusSites d L : ℝ)⌋₊
      let p := R^2 * R^d.toNat * pressure (energy d J) x m
      |pL d J m L - p| ≤ ε ∧ rate d J m L k ≤ -p + ε := by
  have ht := (thermodynamic d hJ).1
  have hr : 0 < R := hR.symm ▸ polaronR_pos d (by positivity)
  let A := R^2 * R^d.toNat
  have hA : 0 < A := by unfold A; positivity
  let δ := ε/2/A
  have hδ : 0 < δ := by unfold δ; positivity
  have he : A*δ = ε/2 := by unfold δ; field_simp
  have hcan := (limit_rounded ht hx).sub ((density_rounded d hx.1).const_mul m)
  have hb := (Pad.background_ratio d hJ side_size side_top).add_const
    (J * exchangeDensity d.toNat)
  rw [neg_add_cancel] at hb
  apply even_eventually
  filter_upwards [side_top.eventually (uniform_pressure ht hs δ hδ),
    hcan.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ)),
    Metric.tendsto_nhds.mp hb δ hδ] with n hlow hup hbg
  let L := side n
  let p := pressure (energy d J) x m
  let B := rawF d J L 0 / (L:ℝ)^d.toNat + J*exchangeDensity d.toNat
  change dist B 0 < δ at hbg
  rw [Real.dist_eq, sub_zero, abs_lt] at hbg
  have hi : rate d J m L (rounded d x n) ≤ -(A*p) + ε := by
    rw [rate_eq hJ hR]
    change finiteEnergy d J L (rounded d x n) - m * holeDensity d L (rounded d x n) <
      energy d J x - m * x + δ at hup
    have hc : finiteEnergy d J L (rounded d x n) - m * holeDensity d L (rounded d x n) + B ≤
        -p + δ + δ := by unfold p pressure; linarith [hbg.2]
    exact (mul_le_mul_of_nonneg_left hc hA.le).trans (by linarith only [he])
  obtain ⟨k,hk,hk'⟩ := (pL_spec d J m L).1
  have lo : -(A*p) - ε ≤ -pL d J m L := by
    rw [← hk',rate_eq hJ hR]
    have hc := add_le_add (hlow (side_size n) k hk) hbg.1.le
    exact le_trans (by change -(A*p) - ε ≤ A * (-p - δ + -δ); linarith only [he])
      (mul_le_mul_of_nonneg_left hc hA.le)
  have he' := ((pL_spec d J m L).2 _ (rounded_le d hx n)).trans hi
  exact ⟨abs_le.mpr (by change -(ε) ≤ pL d J m L - A * p ∧ pL d J m L - A * p ≤ ε
                        constructor <;> linarith only [lo,he']),hi⟩

/-- Take one reference state before choosing a surface, placement, or input
wave. Both tolerances may be prescribed independently. -/
theorem reference (hJ : 0 < J) (hR : R = polaronR d (4/J))
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hs : Supports (energy d J) x m)
    {δ : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      let k := ⌊x * (torusSites d L : ℝ)⌋₊
      let p := R^2 * R^d.toNat * pressure (energy d J) x m
      |pL d J m L - p| ≤ δ ∧ k ≤ torusSites d L ∧
      x - δ ≤ holeDensity d L k ∧ holeDensity d L k ≤ x ∧
      ∃ g : Wave d L, sector d L k g ∧ nsq g = 1 ∧
        surfaceEnergy d R (R^2*m) Finset.univ g ≤
          (-pL d J m L + ε) * vol d R (Finset.univ : Region d L) := by
  have hr : 0 < R := hR.symm ▸ polaronR_pos d (by positivity)
  have he := lt_min hδ (half_pos hε)
  have hd : ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L →
      x-δ < holeDensity d L ⌊x * (torusSites d L : ℝ)⌋₊ :=
    even_eventually ((density_rounded d hx.1).eventually (lt_mem_nhds (sub_lt_self x hδ)))
  filter_upwards [pressure_limit hJ hR hx hs he,hd] with L hp hclose
  intro _ hL k p
  have hN : (0:ℝ) < torusSites d L := by
    have := NeZero.pos L
    unfold torusSites
    positivity
  have hk : (k:ℝ) ≤ x * torusSites d L := Nat.floor_le (mul_nonneg hx.1 hN.le)
  have hkn : k ≤ torusSites d L := by
    exact_mod_cast hk.trans (mul_le_of_le_one_left hN.le hx.2)
  obtain ⟨hp',hcost⟩ := hp hL
  refine ⟨(le_min_iff.mp hp').1,hkn,(hclose hL).le,(div_le_iff₀ hN).mpr hk,?_⟩
  obtain ⟨g,hg,hn,heq⟩ := ground hL hJ hR m hkn
  refine ⟨g,hg,hn,heq.trans_le (mul_le_mul_of_nonneg_right ?_ (volume_pos d L hr).le)⟩
  have hub := (abs_le.mp (le_min_iff.mp hp').2).2
  exact hcost.trans (by linarith only [hub,min_le_right δ (ε/2)])

end WeakExchange.GlueAverage
