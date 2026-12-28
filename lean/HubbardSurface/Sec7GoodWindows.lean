-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Sec7SiteToHole

/-!
# Passing from typical sites to the typical-hole law

For nonnegative tests it suffices to keep a family of good windows of the
right total volume. Complementary tests then recover the upper bound.
-/

@[expose] public section
noncomputable section

namespace HubbardSurface.Sec7

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface.Sec1
open HubbardFerro.Holes (matTraceNorm)
open scoped BigOperators Matrix ComplexOrder ENNReal BoundedContinuousFunction

/-- The impurity on the inner window is computed using a larger compression.
The phases are sitewise and may depend on both the state and the center. -/
def WindowClose (d : Dim) (L : ℕ) [NeZero L] (R ℓ τ : ℝ) (x : Site d.toNat L)
    (ρ : Module.End ℂ (Fock (Site d.toNat L))) : Prop :=
  let W := typicalWindowBox d L R (ℓ + 2) x
  ∃ (D : Finset (Site d.toNat L)) (hsub : W ⊆ D) (u : ↥D → ℂ),
    (∀ i, ‖u i‖ = 1) ∧
      let γ : Matrix ↥D ↥D ℂ := Matrix.of fun a b => star (u a) * u b *
        LinearMap.trace ℂ (Fock (Site d.toNat L)) (create b.1 * annihilate a.1 * ρ)
      let i : ↥W → ↥D := fun a => ⟨a.1, hsub a.2⟩
      (∑ a : ↥W, ((γ - γ * γ) (i a) (i a)).re) ≤ τ ∧
        matTraceNorm (γ.submatrix i i - ballMat d L R (kappaConst d) x W) ≤ τ

/-- A finite mixture with the given hole probabilities and enough centers where
the two one-particle estimates hold. The volume is normalized by the hole count. -/
def GoodWindows (d : Dim) (L : ℕ) [NeZero L] (R ℓ τ η : ℝ) (h : ℕ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : Prop :=
  ∃ (I : Type) (_inst : Fintype I) (w : I → ℝ)
    (σ : I → Module.End ℂ (Fock (Site d.toNat L))) (A : I → Finset (Site d.toNat L)),
    (∀ i, 0 ≤ w i) ∧
    (∀ i, (σ i).IsPositive ∧ LinearMap.trace ℂ _ (σ i) = 1 ∧
      LinearMap.range (σ i) ≤ electronSector (Site d.toNat L) h) ∧
    (∀ X, holeSetProb ρ X = ∑ i, w i * basisProb (σ i) X) ∧
    (∀ i, ∀ x ∈ A i, WindowClose d L R ℓ τ x (σ i)) ∧
    (1 - η) * h ≤ (∑ i, w i * ((A i).card : ℝ)) * ((R ^ d.toNat)⁻¹ * rhoStarConst d)

private lemma site_sum_lower {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (p : Finset V → ℝ) (w : I → ℝ) (q : I → Finset V → ℝ)
    (A : I → Finset V) (F : V → Finset V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ i X, 0 ≤ q i X)
    (hp : ∀ X, p X = ∑ i, w i * q i X) (hF : ∀ x X, 0 ≤ F x X)
    {b : ℝ} (hb : ∀ i, ∀ x ∈ A i, b ≤ ∑ X, q i X * F x X) :
    (∑ i, w i * ((A i).card : ℝ)) * b ≤ ∑ X, p X * ∑ x, F x X := by
  classical
  simp_rw [hp, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset V)))]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset V))), ← nsmul_eq_mul, ← Finset.sum_const]
  exact (Finset.sum_le_sum (hb i)).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun x _ _ => Finset.sum_nonneg fun X _ => mul_nonneg (hq i X) (hF x X))

private lemma good_average_arith {m t δ r b g h y : ℝ} (ht : 0 < t)
    (hδ : δ ≤ t) (hδb : δ ≤ b * r * (2 * t)) (hm : m ≤ 1)
    (hr : 0 ≤ r) (hb : 0 < b) (hg : 0 ≤ g) (hh : 0 < h) (hy : 0 ≤ y)
    (hvol : (1 - t) * h ≤ g * r)
    (hsum : g * (b * (r * (m - δ)) - δ) ≤ h * b * y) :
    m - 4 * t ≤ y := by
  by_cases hm0 : m ≤ 3 * t
  · linarith
  have hstep : b * r * (m - 3 * t) ≤ b * (r * (m - δ)) - δ := by
    linarith only [hδb, mul_le_mul_of_nonneg_left hδ (mul_nonneg hb.le hr)]
  have ht' : m - 4 * t ≤ (1 - t) * (m - 3 * t) := by nlinarith
  apply le_of_mul_le_mul_left _ (mul_pos hh hb)
  calc
    _ ≤ h * b * ((1 - t) * (m - 3 * t)) := mul_le_mul_of_nonneg_left ht' (mul_pos hh hb).le
    _ = ((1 - t) * h) * (b * (m - 3 * t)) := by ring
    _ ≤ (g * r) * (b * (m - 3 * t)) :=
      mul_le_mul_of_nonneg_right hvol (mul_nonneg hb.le (by linarith))
    _ = g * (b * r * (m - 3 * t)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hstep hg).trans hsum

private lemma weak_limit_of_positive_tests {d : ℕ} {ℓ : ℝ}
    (μs : ℕ → ProbabilityMeasure (PointConfig d ℓ)) (μ : ProbabilityMeasure (PointConfig d ℓ))
    (hlow : ∀ F : PointConfig d ℓ →ᵇ ℝ, (∀ ξ, 0 ≤ F ξ ∧ F ξ ≤ 1) →
      ∀ t : ℝ, 0 < t → ∀ᶠ k in atTop, (∫ ξ, F ξ ∂(μ : Measure (PointConfig d ℓ))) - 4 * t ≤
        ∫ ξ, F ξ ∂(μs k : Measure (PointConfig d ℓ))) :
    Tendsto μs atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro F
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := ‖F‖ + 1
  have hC : 0 < C := by unfold C; positivity
  let t := ε / (16 * C)
  have ht : 0 < t := by unfold t; positivity
  have hside (f : PointConfig d ℓ →ᵇ ℝ) (hb : ∀ ξ, |f ξ| ≤ C) :
      ∀ᶠ k in atTop, (∫ ξ, f ξ ∂(μ : Measure (PointConfig d ℓ))) - ε / 2 ≤
        ∫ ξ, f ξ ∂(μs k : Measure (PointConfig d ℓ)) := by
    let g : PointConfig d ℓ →ᵇ ℝ := (2 * C)⁻¹ • (f + BoundedContinuousFunction.const _ C)
    have hg (ξ) : 0 ≤ g ξ ∧ g ξ ≤ 1 := by
      change 0 ≤ (2 * C)⁻¹ * (f ξ + C) ∧ (2 * C)⁻¹ * (f ξ + C) ≤ 1
      rw [inv_mul_eq_div, div_le_iff₀ (by positivity : 0 < 2 * C)]
      exact ⟨div_nonneg (by linarith [(abs_le.mp (hb ξ)).1]) (by positivity),
        by linarith [(abs_le.mp (hb ξ)).2]⟩
    have he (ν : ProbabilityMeasure (PointConfig d ℓ)) :
        (∫ ξ, g ξ ∂(ν : Measure (PointConfig d ℓ))) =
          ((∫ ξ, f ξ ∂(ν : Measure (PointConfig d ℓ))) + C) / (2 * C) := by
      change (∫ ξ, (2 * C)⁻¹ * (f ξ + C) ∂(ν : Measure (PointConfig d ℓ))) = _
      rw [integral_const_mul, integral_add (f.integrable _) (integrable_const _),
        integral_const, probReal_univ, one_smul, inv_mul_eq_div]
    filter_upwards [hlow g hg t ht] with k hk
    rw [he, he] at hk
    unfold t at hk
    field_simp at hk
    linarith only [hk]
  have hb (ξ) : |F ξ| ≤ C := by
    have h := F.norm_coe_le_norm ξ
    rw [Real.norm_eq_abs] at h
    unfold C
    linarith
  filter_upwards [hside F hb, hside (-F) (by intro ξ; simpa using hb ξ)] with k h1 h2
  simp only [BoundedContinuousFunction.neg_apply, integral_neg] at h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- A sufficient volume criterion for the typical-hole process limit. -/
theorem tendsto_typicalHole_of_good_windows (d : Dim) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (L : ℕ → ℕ) [∀ k, NeZero (L k)] (R : ℕ → ℝ) (hRpos : ∀ k, 0 < R k)
    (hR : Tendsto R atTop atTop) (hLR : Tendsto (fun k => (L k : ℝ) / R k) atTop atTop)
    (h : ℕ → ℕ) (hh : ∀ k, 1 ≤ h k ∧ h k ≤ torusSites d (L k))
    (ρ : ∀ k, Module.End ℂ (Fock (Site d.toNat (L k) × Fin 2)))
    (hpos : ∀ k, (ρ k).IsPositive) (htr : ∀ k, LinearMap.trace ℂ _ (ρ k) = 1)
    (hsupp : ∀ k, LinearMap.range (ρ k) ≤ projectedSpace (Site d.toNat (L k)) ⊓
      electronSector (Site d.toNat (L k) × Fin 2) (torusSites d (L k) - h k))
    (μ : ProbabilityMeasure (PointConfig d.toNat ℓ)) (hμ : IsPalmDeterminantalProcess d ℓ μ)
    (hgood : ∀ τ η : ℝ, 0 < τ → 0 < η →
      ∀ᶠ k in atTop, GoodWindows d (L k) (R k) ℓ τ η (h k) (ρ k)) :
    Tendsto (fun k => typicalHoleProcessLaw d (L k) (R k) ℓ (hRpos k)
      (h k) (hh k).1 (hh k).2 (ρ k) (hpos k) (htr k) (hsupp k)) atTop (𝓝 μ) := by
  apply weak_limit_of_positive_tests
  intro F hF t ht
  let m := ∫ ξ, F ξ ∂(μ : Measure (PointConfig d.toNat ℓ))
  have hm : m ≤ 1 := by
    have hle := integral_mono (F.integrable (μ : Measure (PointConfig d.toNat ℓ)))
      (integrable_const (1 : ℝ)) (fun ξ => (hF ξ).2)
    simpa [m] using hle
  have hr := rhoStarConst_pos d
  let δ := min t (rhoStarConst d * t)
  have hδ : 0 < δ := lt_min ht (mul_pos hr ht)
  obtain ⟨τ, hτ, hlow⟩ := uniform_markSum_lower d hℓ L R hRpos hR hLR μ hμ F hF hδ
  have hcard := typicalWindow_scaled_card_tendsto d one_pos L R hRpos hR hLR
  rw [one_pow] at hcard
  filter_upwards [hgood τ t hτ ht, hlow, hcard.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
    with k hg hloc hsize
  obtain ⟨I, inst, w, σ, A, hw, hσ, hp, hA, hvol⟩ := hg
  let b : ℝ := (typicalWindowBox d (L k) (R k) 1 0).card
  let r := (R k ^ d.toNat)⁻¹ * rhoStarConst d
  have hRk := hRpos k
  have hb : 0 < b := by
    by_contra! h
    have hle := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (pow_nonneg hRk.le d.toNat)) h
    exact (not_lt.mpr hle) (lt_trans (by norm_num : (0:ℝ) < 1/2) hsize)
  have hδb : δ ≤ b * r * (2 * t) := by
    refine (min_le_right _ _).trans ?_
    have hstep := mul_le_mul_of_nonneg_right hsize.le (mul_pos hr ht).le
    unfold b r
    linarith only [hstep]
  have hh' : 0 < (h k : ℝ) := Nat.cast_pos.mpr (hh k).1
  refine good_average_arith ht (min_le_left _ _) hδb hm (by unfold r; positivity) hb
    (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg ((A i).card))) hh'
    (integral_nonneg fun ξ => (hF ξ).1) hvol ?_
  rw [typicalHole_campbell (hRpos k) (hh k).1 (hh k).2 (ρ k) (hpos k) (htr k) (hsupp k)
    F F.continuous (fun ξ => by rw [abs_of_nonneg (hF ξ).1]; exact (hF ξ).2)]
  refine site_sum_lower _ w (fun i => basisProb (σ i)) A
    (markSum d (L k) (R k) ℓ (hRpos k) F) hw
    (fun i => basisProb_nonneg (hσ i).1) hp
    (fun x X => Finset.sum_nonneg fun _ _ => (hF _).1) ?_
  intro i x hx
  obtain ⟨D, hsub, u, hu, hI, hE⟩ := hA i x hx
  exact hloc x D hsub (σ i) (hσ i).1 (hσ i).2.1 (h k) (hσ i).2.2 u hu hI hE

end HubbardSurface.Sec7
