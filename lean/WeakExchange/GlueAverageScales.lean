-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageFinite
public import WeakExchange.GlueAverageLimit
public import WeakExchange.ExteriorSlope
import Mathlib

/-! # Simultaneous pressure and bulk tolerances in the order of the exterior estimate -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open GluePrice

variable {d : Dim} {R J m w b : ℝ}

lemma exchange_le (hR : 1 ≤ R) (hJ : 0 < J) (hr : R = polaronR d (4/J)) :
    J ≤ 1/R := by
  have hr' : 0 < R := by linarith
  rw [le_div_iff₀ hr', ← scaled_exchange hJ hr, mul_comm J]
  exact mul_le_mul_of_nonneg_right
    ((show R ≤ R^2 by nlinarith).trans (le_mul_of_one_le_right (sq_nonneg _)
      (one_le_pow₀ hR))) hJ.le

lemma scaled_pressure (hJ : 0 < J) (hr : R = polaronR d (4/J)) (u : ℝ) :
    R^2 * R^d.toNat * u = u / J := by
  rw [eq_div_iff hJ.ne',mul_right_comm,scaled_exchange hJ hr,one_mul]

/-- Both large-scale thresholds precede the choice of the volume accuracy.
In particular no boundary cost depends on that accuracy. -/
theorem scales (d : Dim) (hb : 0 < b) (hb' : b < 1/8) (hw : 4 ≤ w) :
    ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ 2*bondBudget d*w ≤ R ∧
    ∀ {J m : ℝ}, 0 < J → R = polaronR d (4/J) →
      Supports (energy d J) (cutoff d J (8*b)) m →
      cutoff d J (8*b) ∈ Set.Icc (0:ℝ) 1 ∧ 0 < R^2*m ∧ R^2*m ≤ kappaConst d + 1 ∧
      R^2 * R^d.toNat * pressure (energy d J) (cutoff d J (8*b)) m ≤ tolerance d w / 2 ∧
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], seaBulkDefect d L R (R^2*m) ≤ tolerance d w := by
  have ht := tolerance_pos d (by linarith : 0 < w)
  obtain ⟨R₀,δ,_,hδ,hsea⟩ := seaBulkDefect_eventually_le d ht
  have hκ := Sec1.kappaConst_pos d
  obtain ⟨R₁,_,hsl⟩ := Exterior.slope_uniform d hb hb'
    (lt_min hδ (lt_min (half_pos hκ) one_pos))
  have hb₁ : 0 < 8*b := by linarith
  have hb₂ : 8*b < 1 := by linarith
  obtain ⟨u,hu,hp⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (pressure_vanishes d hb₁ hb₂ _ (half_pos ht))
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2*bondBudget d*w),
    eventually_ge_atTop R₀, eventually_ge_atTop R₁, eventually_ge_atTop (1/u)]
    with R hR hbig hr₀ hr₁ huR
  refine ⟨hR,hbig,?_⟩
  intro J m hJ hr hs
  have hR' : 0 < R := by linarith
  have hj := exchange_le hR hJ hr
  have hju := hj.trans ((div_le_iff₀ hR').mpr (by
    linarith only [(div_le_iff₀ hu).mp huR]) : 1/R ≤ u)
  have hj1 := hj.trans (one_div_le_one_div_of_le one_pos hR |>.trans_eq (one_div_one))
  have hx := cutoff_interior d hJ hj1 hb₁ hb₂
  have hμ : |R^2*m - kappaConst d| ≤ min δ (min (kappaConst d / 2) 1) := by
    rw [hr] at hr₁ ⊢
    exact hsl hJ hr₁ hs
  obtain ⟨hδ',hκ',h1⟩ := (show _ ∧ _ ∧ _ from
    ⟨(le_min_iff.mp hμ).1, le_min_iff.mp (le_min_iff.mp hμ).2⟩)
  refine ⟨⟨hx.1.le,hx.2.le⟩, by linarith [(abs_le.mp hκ').1],
    by linarith [(abs_le.mp h1).2],?_,?_⟩
  · rw [scaled_pressure hJ hr]
    exact (hp (show J ∈ Set.Ioc (0:ℝ) u from ⟨hJ,hju⟩) m hs).2.le
  · obtain ⟨N,_,hN⟩ := hsea R (R^2*m) hr₀ hδ'
    filter_upwards [eventually_ge_atTop N] with L hL
    intro _
    exact hN L hL

/-- The tolerance for the reference energy can be reduced further without
changing the earlier choices of parameters. -/
theorem choose_reference (hJ : 0 < J) (hr : R = polaronR d (4/J))
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hs : Supports (energy d J) x m)
    (hw : 0 < w) (hp : R^2 * R^d.toNat * pressure (energy d J) x m ≤ tolerance d w / 2)
    {ξ δ : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      let k := ⌊x * (torusSites d L : ℝ)⌋₊
      let P := R^2 * R^d.toNat * pressure (energy d J) x m
      (-1) ≤ pL d J m L ∧ pL d J m L ≤ tolerance d w ∧ pL d J m L ≤ P + ξ/2 ∧
      k ≤ torusSites d L ∧ x - δ ≤ holeDensity d L k ∧ holeDensity d L k ≤ x ∧
      ∃ g : Wave d L, sector d L k g ∧ nsq g = 1 ∧
        surfaceEnergy d R (R^2*m) Finset.univ g ≤
          (-pL d J m L + min (ξ/2) (min 1 δ)) * vol d R (Finset.univ : Region d L) := by
  have ht := half_pos (tolerance_pos d hw)
  filter_upwards [reference hJ hr hx hs (lt_min (lt_min hδ one_pos) (lt_min ht (half_pos hξ)))
    (lt_min (half_pos hξ) (lt_min one_pos hδ))] with L hL
  intro _ hEven k P
  obtain ⟨h,hk,hl,hu,hg⟩ := hL hEven
  obtain ⟨_,hp',hξ'⟩ := (show _ ∧ _ ∧ _ from
    ⟨(le_min_iff.mp h).1, le_min_iff.mp (le_min_iff.mp h).2⟩)
  have hlow := (abs_le.mp (le_min_iff.mp (le_min_iff.mp h).1).2).1
  have hP : 0 ≤ R^2 * R^d.toNat * pressure (energy d J) x m := by
    rw [scaled_pressure hJ hr]
    exact div_nonneg (pressure_nonneg hs) hJ.le
  refine ⟨by linarith only [hlow,hP],by linarith only [(abs_le.mp hp').2,hp],?_,hk,?_,hu,hg⟩
  · unfold P
    linarith only [(abs_le.mp hξ').2]
  · exact le_trans (sub_le_sub_left ((min_le_left _ _).trans (min_le_left _ _)) _) hl

end WeakExchange.GlueAverage
