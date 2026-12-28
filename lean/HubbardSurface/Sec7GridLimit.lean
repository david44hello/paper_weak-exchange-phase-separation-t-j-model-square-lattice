-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Sec7WindowPalm
import all HubbardSurface.Sec7Palm
import all HubbardFerro.Typical.Section41Front
import all HubbardFerro.Typical.Section41Spin

/-!
# The reduced Palm limit on grids with a negligible boundary

The sampling grid can omit points of the closed lattice cube provided its
scaled cardinality has the same limit as the volume of that cube.
-/

@[expose] public section
noncomputable section

namespace HubbardSurface.Sec7

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface.Sec1
open scoped BigOperators Matrix ENNReal

private lemma omitted_sum_bound {I J : Type*} [Fintype I] [Fintype J] (e : I ↪ J)
    (f : J → ℂ) {C : ℝ} (hb : ∀ j, ‖f j‖ ≤ C) :
    ‖∑ j, f j - ∑ i, f (e i)‖ ≤ ((Fintype.card J : ℝ) - Fintype.card I) * C := by
  classical
  let S := Finset.univ.map e
  have hS : ∑ j ∈ S, f j = ∑ i, f (e i) := Finset.sum_map _ _ _
  have hcard : S.card = Fintype.card I := by simp [S]
  have hc : S.card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ S)
  rw [← hS, ← Finset.sum_sdiff_eq_sub (Finset.subset_univ S)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hb j).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Nat.cast_sub hc, hcard, Finset.card_univ]

private lemma omitted_tuple_sum_bound {I J X : Type*} [Fintype I] [Fintype J]
    (e : I ↪ J) (z : J → X) (y : I → X) (he : ∀ i, z (e i) = y i)
    {n : ℕ} (f : (Fin n → X) → ℂ) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖(s : ℂ) ^ n * ∑ x : Fin n → J, f (z ∘ x) -
      (s : ℂ) ^ n * ∑ x : Fin n → I, f (y ∘ x)‖ ≤
        ((s * Fintype.card J) ^ n - (s * Fintype.card I) ^ n) * C := by
  let E : (Fin n → I) ↪ (Fin n → J) :=
    ⟨fun x => e ∘ x, fun _ _ h => funext fun a => e.injective (congrFun h a)⟩
  have hE (x : Fin n → I) : z ∘ E x = y ∘ x := funext fun a => he (x a)
  have ha := omitted_sum_bound E (fun x => f (z ∘ x)) (fun _ => hb _)
  simp only [hE, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at ha
  rw [← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
    mul_pow, mul_pow, ← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left ha (pow_nonneg hs _)

theorem tendsto_of_grid_moments (d : Dim) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {U : ℕ → Type} [∀ k, Fintype (U k)] (s : ℕ → ℝ) (hs : ∀ k, 0 ≤ s k)
    (z : ∀ k, U k → Cube d.toNat ℓ)
    (hcard : Tendsto (fun k => s k * (Fintype.card (U k) : ℝ)) atTop (𝓝 (ℓ ^ d.toNat)))
    (hgrid : ∀ (n : ℕ), 1 ≤ n → ∀ (f : (Fin n → Cube d.toNat ℓ) → ℂ), Continuous f →
      Tendsto (fun k => (s k : ℂ) ^ n * ∑ x : Fin n → U k, f (z k ∘ x))
        atTop (𝓝 (∫ y, f y ∂(Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ))))
    (μs : ℕ → ProbabilityMeasure (PointConfig d.toNat ℓ))
    (hμs : ∀ k, IsGridPalm d (s k) (z k) (μs k))
    (μ : ProbabilityMeasure (PointConfig d.toNat ℓ)) (hμ : IsPalmDeterminantalProcess d ℓ μ) :
    Tendsto μs atTop (𝓝 μ) := by
  obtain ⟨C, hC⟩ := (hcard.mul_const (rhoStarConst d)).bddAbove_range
  apply Sec7Palm.tendsto_palm_of_factorialMoments d ℓ hℓ μs μ hμ
  · refine ⟨max 0 C, le_max_left _ _, fun k n _ => ?_⟩
    refine ((hμs k).factorial_le (hs k) n).trans (pow_le_pow_left₀ ?_ ?_ n)
    · exact mul_nonneg (mul_nonneg (hs k) (Nat.cast_nonneg _)) (rhoStarConst_pos d).le
    · exact (hC (Set.mem_range_self k)).trans (le_max_right _ _)
  · intro n hn φ hφ
    rw [(hμ n hn φ hφ).2]
    simp_rw [fun k => hμs k n φ hφ]
    exact hgrid n hn _ (hφ.mul (Sec7Palm.palmKernel_det_continuous d ℓ n))

/-- The Riemann limit is unchanged by deleting a vanishing fraction of the lattice
cube. The point map on the retained indices must agree with the torus coordinates. -/
theorem tendsto_embedded_grid_palm (d : Dim) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (L : ℕ → ℕ) [∀ k, NeZero (L k)] (R : ℕ → ℝ) (hRpos : ∀ k, 0 < R k)
    (hR : Tendsto R atTop atTop) (hLR : Tendsto (fun k => (L k : ℝ) / R k) atTop atTop)
    {U : ℕ → Type} [∀ k, Fintype (U k)] (z : ∀ k, U k → Cube d.toNat ℓ)
    (hcard : Tendsto (fun k => (R k ^ d.toNat)⁻¹ * (Fintype.card (U k) : ℝ))
      atTop (𝓝 (ℓ ^ d.toNat)))
    (hemb : ∀ᶠ k in atTop, ∃ e : U k ↪ ↥(windowBox d (L k) (R k) ℓ 0),
      ∀ i j, (torusCoord ((e i).1 j) : ℝ) / R k = (z k i).1 j)
    (μs : ℕ → ProbabilityMeasure (PointConfig d.toNat ℓ))
    (hμs : ∀ k, IsGridPalm d (R k ^ d.toNat)⁻¹ (z k) (μs k))
    (μ : ProbabilityMeasure (PointConfig d.toNat ℓ)) (hμ : IsPalmDeterminantalProcess d ℓ μ) :
    Tendsto μs atTop (𝓝 μ) := by
  let s (k : ℕ) := (R k ^ d.toNat)⁻¹
  have hs (k) : 0 ≤ s k := inv_nonneg.mpr (pow_nonneg (hRpos k).le _)
  refine tendsto_of_grid_moments d hℓ s hs z hcard ?_ μs hμs μ hμ
  intro n hn f hf
  let W (k) := windowBox d (L k) (R k) ℓ 0
  let p (k) := HubbardFerro.Assembly.qfPoint d (L k) (R k) ℓ (hRpos k)
  let full (k) := (s k : ℂ) ^ n * ∑ x : Fin n → ↥(W k), f (p k ∘ x)
  let part (k) := (s k : ℂ) ^ n * ∑ x : Fin n → U k, f (z k ∘ x)
  have hfull : Tendsto full atTop
      (𝓝 (∫ y, f y ∂(Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ))) := by
    refine (HubbardFerro.Assembly.riemann_sum_cube_tendsto d n hn ℓ hℓ L R hRpos hR hLR f hf).congr
      fun k => ?_
    unfold full s
    rw [← Complex.ofReal_pow, inv_pow, ← pow_mul, Complex.ofReal_inv]
    rfl
  have hc : Tendsto (fun k => s k * (Fintype.card ↥(W k) : ℝ)) atTop (𝓝 (ℓ ^ d.toNat)) := by
    have h := (HubbardFerro.Assembly.windowBox_card_ratio_tendsto d ℓ hℓ L R hR hLR).mul_const
      (ℓ ^ d.toNat)
    rw [one_mul] at h
    refine h.congr fun k => ?_
    rw [Fintype.card_coe, mul_pow]
    unfold W s
    field_simp [hℓ.ne', (hRpos k).ne']
  let _ : CompactSpace (Cube d.toNat ℓ) := HubbardFerro.Assembly.cube_compact _ _
  obtain ⟨C, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have herr : Tendsto (fun k => full k - part k) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hto := ((hc.pow n).sub (hcard.pow n)).mul_const C
    rw [sub_self, zero_mul] at hto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hto
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hemb] with k hk
    obtain ⟨e, he⟩ := hk
    exact omitted_tuple_sum_bound e (p k) (z k) (fun i => Subtype.ext (funext (he i)))
      f (fun x => hb x (Set.mem_univ _)) (hs k)
  have hlim := hfull.sub herr
  rw [sub_zero] at hlim
  exact hlim.congr fun k => sub_sub_cancel (full k) (part k)

end HubbardSurface.Sec7
