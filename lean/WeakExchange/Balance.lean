-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Excess
import Mathlib

/-! # Existence and uniqueness of the exactly balanced Fermi level -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardFerro HubbardSurface MeasureTheory
open HubbardTexture (TorMom)

lemma multiW_continuous (d : Dim) (n s : ℕ) : Continuous (multiW d n s) := by
  unfold multiW scaleAvg
  refine continuous_finsetSum _ fun a _ => continuous_const.mul <|
    continuous_finsetSum _ fun i _ => continuous_const.mul <|
      continuous_finsetSum _ fun k _ => ?_
  exact (((UnitAddTorus.mFourier (Pi.single a (k : ℤ))).continuous.sub
    continuous_const).norm.pow 2).div_const _

lemma multiW_nonneg (d : Dim) (n s : ℕ) (p : TorMom d.toNat) : 0 ≤ multiW d n s p := by
  unfold multiW scaleAvg
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => by positivity))

section Scalar
variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m]
  {w : X → ℝ} (hi : Integrable w m)

def seaIntegral (m : Measure X) (w : X → ℝ) (u : ℝ) : ℝ :=
  ∫ p, max 0 (u - w p) ∂m

include hi in
lemma integrable_sea (u : ℝ) : Integrable (fun p => max 0 (u - w p)) m :=
  (integrable_const (0:ℝ)).sup ((integrable_const u).sub hi)

include hi in
lemma sea_diff (u v : ℝ) : seaIntegral m w u - seaIntegral m w v ≤ |u - v| := by
  unfold seaIntegral
  rw [← integral_sub (integrable_sea hi u) (integrable_sea hi v)]
  have ha := le_abs_self (u - v)
  calc
    _ ≤ ∫ _p, |u - v| ∂m := by
      refine integral_mono ((integrable_sea hi u).sub (integrable_sea hi v))
        (integrable_const _) fun p => ?_
      exact sub_le_iff_le_add.mpr (max_le
        (add_nonneg (abs_nonneg _) (le_max_left _ _))
        (by linarith [le_max_right (0:ℝ) (v - w p)]))
    _ = _ := by simp

include hi in
lemma sea_continuous : Continuous (seaIntegral m w) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  rw [abs_lt]
  have h := sea_diff hi x y
  rw [abs_sub_comm] at h
  exact ⟨by linarith, (sea_diff hi y x).trans_lt hy⟩

include hi in
lemma sea_solves {a : ℝ} (ha : 0 < a) (hw : ∀ p, 0 ≤ w p) :
    ∃ u : ℝ, 0 < u ∧ seaIntegral m w u = a := by
  let b := a + ∫ p, w p ∂m
  have hb : 0 < b := add_pos_of_pos_of_nonneg ha (integral_nonneg hw)
  have hlo : seaIntegral m w 0 = 0 := by
    unfold seaIntegral
    rw [integral_eq_zero_of_ae]
    exact Filter.Eventually.of_forall fun p => max_eq_left (by linarith [hw p])
  have hhi : a ≤ seaIntegral m w b := by
    have h : (∫ p, b - w p ∂m) ≤ seaIntegral m w b :=
      integral_mono ((integrable_const _).sub hi) (integrable_sea hi b)
        (fun p => le_max_right _ _)
    rw [integral_sub (integrable_const b) hi] at h
    simpa [b] using h
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc hb.le (sea_continuous hi).continuousOn
    (show a ∈ Set.Icc (seaIntegral m w 0) (seaIntegral m w b) from ⟨hlo.le.trans ha.le, hhi⟩)
  exact ⟨u, lt_of_le_of_ne hu.1 (fun e => by subst u; linarith), he⟩

include hi in
lemma sea_increases {u v : ℝ} (hu : 0 < u) (huv : u < v)
    (hw : ∀ p, 0 ≤ w p) (ha : 0 < seaIntegral m w u) :
    seaIntegral m w u < seaIntegral m w v := by
  have hv := hu.trans huv
  have h : v * seaIntegral m w u ≤ u * seaIntegral m w v := by
    unfold seaIntegral
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono ((integrable_sea hi u).const_mul v)
      ((integrable_sea hi v).const_mul u) fun p => ?_
    by_cases hp : w p ≤ u
    · rw [max_eq_right (sub_nonneg.mpr hp),
        max_eq_right (sub_nonneg.mpr (hp.trans huv.le))]
      linarith only [mul_le_mul_of_nonneg_right huv.le (hw p)]
    · rw [max_eq_left (by linarith : u - w p ≤ 0), mul_zero]
      exact mul_nonneg hu.le (le_max_left _ _)
  exact lt_of_mul_lt_mul_left ((mul_lt_mul_of_pos_right huv ha).trans_le h) hu.le

end Scalar

/-- For any R > 0 and any two scale parameters there is a unique positive
lattice threshold μ giving zero sea energy, even before taking R large. -/
theorem exists_balanced (d : Dim) (R : ℝ) (hR : 0 < R) (n s : ℕ) :
    ∃! μ : ℝ, 0 < μ ∧ balanced d R μ n s := by
  have prob : IsProbabilityMeasure (volume : Measure (TorMom d.toNat)) := by
    have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
    change IsProbabilityMeasure (Measure.pi fun _ : Fin d.toNat => (volume : Measure UnitAddCircle))
    rw [hvol]
    infer_instance
  let w := multiW d n s
  have hi : Integrable w :=
    (multiW_continuous d n s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw : ∀ p, 0 ≤ w p := multiW_nonneg d n s
  let a := exchangeDensity d.toNat / R ^ d.toNat / R ^ 2
  have ha : 0 < a := by have := Sec1.exchangeDensity_pos d; unfold a; positivity
  have he (u : ℝ) : balanced d R u n s ↔ seaIntegral volume w u = a := by
    unfold balanced
    rw [mul_comm, ← eq_div_iff (by positivity : R ^ 2 ≠ 0)]
    rfl
  obtain ⟨μ, hp, hu⟩ := sea_solves hi ha hw
  refine ⟨μ, ⟨hp, (he μ).mpr hu⟩, ?_⟩
  rintro v ⟨hv, hv'⟩
  have he' := (he v).mp hv'
  rcases lt_trichotomy v μ with h|h|h
  · exact (ne_of_lt (sea_increases hi hv h hw (he'.symm ▸ ha)) (he'.trans hu.symm)).elim
  · exact h
  · exact (ne_of_lt (sea_increases hi hp h hw (hu.symm ▸ ha)) (hu.trans he'.symm)).elim

end WeakExchange
