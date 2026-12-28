-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.LabelLocal
import Mathlib

/-! # Uniform trace budgets on the five-cube and actual cutoffs -/

@[expose] public section
noncomputable section
namespace WeakExchange.Outside
open Filter MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped BigOperators Matrix ComplexOrder

variable {d : Dim} {L q l N M : ℕ} [NeZero L] [NeZero N]

/-- At bounded local energy the full five-cube has bounded occupation in rescaled units. -/
theorem five_volume (d : Dim) :
    ∃ C R₀ : ℝ, 0 < C ∧ 1 ≤ R₀ ∧
    ∀ {L q : ℕ} [NeZero L] (_D : Grid d L q), 3 ≤ L →
      ∀ {R : ℝ}, R₀ ≤ R → 1 ≤ (q : ℝ) / R →
      ∀ {a : Sites d L}, a ∈ corners d L q → ∀ (f : Wave d L),
        occupation d (Absorb.fiveCube d L q a) f ≤
          (5 : ℝ) ^ d.toNat * (Absorb.cubeKinetic d R q f a +
            C * ((q : ℝ) / R) ^ d.toNat * nsq f) := by
  obtain ⟨C,R₀,hC,hR₀,hcube⟩ := Absorb.occupation_cube_eps d zero_lt_one
  refine ⟨C,R₀,hC,hR₀,?_⟩
  intro L q _ D hL R hR hs a ha f
  let B := neighborhood d q 2 a
  let E := Absorb.cubeKinetic d R q f a + C * ((q : ℝ) / R) ^ d.toNat * nsq f
  have hE : 0 ≤ E := by
    have := Absorb.cubeKinetic_nonneg R q f a
    have := nsq_nonneg f
    have : 0 < R := by linarith
    unfold E
    positivity
  calc
    _ ≤ ∑ z ∈ B, occupation d (cube q z) f := by
      simp only [Crude.occupation_eq_sum_siteWt, Absorb.fiveCube, Absorb.nearCube]
      have hd : (B : Set (Sites d L)).PairwiseDisjoint (cube q) := by
        intro x hx y hy hne
        exact Whitney.disjoint_cube_of_ne_corners D.divides
          (Absorb.neighborhood_subset_corners D.divides ha hx)
          (Absorb.neighborhood_subset_corners D.divides ha hy) hne
      exact (Finset.sum_biUnion hd).le
    _ ≤ ∑ _z ∈ B, E := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hc := hcube hL (Nat.le_of_dvd (NeZero.pos L) D.divides) hR hs z f
      rw [one_mul] at hc
      refine hc.trans (add_le_add ?_ le_rfl)
      exact mul_le_mul_of_nonneg_left (Crude.kinetic_mono
        (Finset.subset_biUnion_of_mem (cube q) hz) f) (sq_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast
        (neighborhood_card (d := d) (L := L) (q := q) (r := 2) a)) hE

lemma cubeOcc_loss_le (D : Grid d L q) {R w : ℝ} (hR : 0 < R) (hw : 0 < w)
    {a : Sites d L} (ha : a ∈ corners d L q)
    (v : Sites d L) (Ω : Region d L) (φ : TJConf (Sites d L) → ℂ)
    (ω : Sites d L → Label (Sites d L)) :
    let p := rawPair d L l v φ ω
    let t := truncPair d L l v Ω φ ω
    rhoStarConst d * ((q : ℝ) / R) ^ d.toNat *
      (Absorb.cubeOcc p D R a - Absorb.cubeOcc t D R a) ≤
      p.localTrace (lossRegion d L q R w a \ Ω) := by
  intro p t
  rw [← (cubeOcc_mask (l := l) D hR ha v Ω φ ω).2, weightedTrace_mask v Ω φ ω _ (D.range a ha),
    scalePair_localTrace]
  let B := lossRegion d L q R w a
  let m (x : Sites d L) := ∑ i : Fin 2, (p.Γ (x,i) (x,i)).re
  have hs (x) (hx : D.χ a x ≠ 0) : x ∈ B := by
    obtain ⟨y,hy,hxy⟩ := D.support a ha x hx
    have hc := siteCorner_mem_corners D.positive x
    have hxc := mem_cube_siteCorner D.positive x
    have hca := Absorb.torusMaxDist_corners_le_of_mem_cube (m := 1) D.positive D.divides
      hc ha hxc hy (by omega)
    exact Crude.self_subset_thicken (by positivity) _ (Finset.mem_biUnion.mpr
      ⟨_,Finset.mem_filter.mpr ⟨hc,by simpa using hca⟩,hxc⟩)
  calc
    _ = ∑ x ∈ B \ Ω, D.χ a x ^ 2 * m x := by
      symm
      refine Finset.sum_subset (fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2) ?_
      intro x hx hnot
      have : D.χ a x = 0 := by_contra fun hn =>
        hnot (Finset.mem_sdiff.mpr ⟨hs x hn, Finset.mem_compl.mp hx⟩)
      simp [this]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (Absorb.site_diag_nonneg p x) ?_
      have h := D.range a ha x
      nlinarith [h.1,h.2]

def lossCoeff (d : Dim) (C C₀ C₂ R τ : ℝ) (l N : ℕ) : ℝ :=
  C / τ * ((l : ℝ) / R) ^ 2 * C₂ +
    13 / (τ * (N : ℝ)) * (5 : ℝ) ^ d.toNat * (C₂ + C₀)

/-- Simultaneous loss estimates at all corners of every unit leaf below the hot threshold. -/
theorem traceLoss_budget (d : Dim) :
    ∃ C C₀ R₀ : ℝ, 0 < C ∧ 0 < C₀ ∧ 1 ≤ R₀ ∧
    ∀ {L q l N M : ℕ} [NeZero L] [NeZero N] (D : Grid d L q)
      {R w τ J b C₂ : ℝ} {u : Sites d L → Kind} {f : Wave d L},
      D.allowed J b M u f → nsq f = 1 → 2 ≤ N → 1 ≤ l → 2 * l ≤ q → 20 * (2 * l + 2) ≤ L →
      0 < τ → R₀ ≤ R → 1 ≤ (q : ℝ) / R → 21 * w * R + (loopLen d.toNat (2*l) : ℝ) ≤ q →
      ∀ (π : Law (Sites d L)) (a : Sites d L), a ∈ corners d L q →
      Absorb.cubeKinetic d R q f a ≤ C₂ * ((q : ℝ) / R) ^ d.toNat * nsq f →
      let Z := nonVoidZone d L q u
      labelMean d L l N π Z f (traceLoss d L l N τ Z f (lossRegion d L q R w a)) ≤
        lossCoeff d C C₀ C₂ R τ l N * ((q : ℝ) / R) ^ d.toNat := by
  obtain ⟨C,hC,hmean⟩ := mean_traceLoss d
  obtain ⟨C₀,R₀,hC₀,hR₀,hvol⟩ := five_volume d
  refine ⟨C,C₀,R₀,hC,hC₀,hR₀,?_⟩
  intro L q l N M _ _ D R w τ J b C₂ u f hf hunit hN hl h2 hL hτ hR hs hscale π a ha hk Z
  have hr : 0 < R := by linarith
  refine (hmean D hf hN hl h2 hL hτ hr hscale π a ha).trans ?_
  have hv := hvol D (by omega) hR hs ha f
  rw [hunit, mul_one] at hk hv
  refine (add_le_add (mul_le_mul_of_nonneg_left hk (by positivity))
    (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left
      (add_le_add hk le_rfl) (by positivity))) (by positivity))).trans ?_
  unfold lossCoeff
  exact le_of_eq (by ring)

end WeakExchange.Outside
