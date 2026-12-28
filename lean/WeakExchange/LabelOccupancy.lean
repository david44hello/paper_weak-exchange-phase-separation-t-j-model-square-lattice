-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Outside
public import WeakExchange.AbsorbGain
public import WeakExchange.FiniteLabels
import Mathlib

/-! # Transfer of the leaf labels and occupations to the measured one-body pairs -/

@[expose] public section
noncomputable section
namespace WeakExchange.Outside
open Filter MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped BigOperators Matrix ComplexOrder

variable {d : Dim} {L q l N M : ℕ} [NeZero L] [NeZero N]

lemma cube_mass_pos (D : Grid d L q) {R : ℝ} (hR : 0 < R) :
    0 < rhoStarConst d * ((q : ℝ) / R) ^ d.toNat := by
  have := Sec1.rhoStarConst_pos d
  have hq := D.positive
  positivity

/-- Every leaf inequality survives conditioning on a positive measurement outcome.
The last two branches retain the unscaled count bounds as well. -/
theorem rawPair_fits_kind (D : Grid d L q) {J b : ℝ} (hJ : 0 < J)
    {u : Sites d L → Kind} {f : Wave d L} (hf : D.allowed J b M u f)
    {a : Sites d L} (ha : a ∈ corners d L q)
    (v : Sites d L) (Z : Region d L) (s : Sites d L → ZMod N)
    {ω : Sites d L → Label (Sites d L)}
    (hp : 0 < spinLabelWeight d L l v (readWave d L l N v Z s f) ω) :
    Absorb.RawFitsKind D (polaronR d (4 / J)) b (u a)
      (rawPair d L l v (readWave d L l N v Z s f) ω) a := by
  let m := rhoStarConst d * width d J q ^ d.toNat
  have hm : 0 < m := cube_mass_pos D (polaronR_pos d (by positivity))
  let φ := readWave d L l N v Z s f
  let t := Absorb.weightedTrace (rawPair d L l v φ ω) (fun x => D.χ a x ^ 2)
  have hbds (lo hi : ℝ) (hh : ∀ ξ, φ ξ ≠ 0 →
      lo ≤ blockCount (D.χ a) (holes ξ) ∧ blockCount (D.χ a) (holes ξ) ≤ hi) :
      lo ≤ t ∧ t ≤ hi := rawPair_blockCount_bounds v hh hp
  have hu (X : Finset (Sites d L)) : blockCount (D.χ a) X ≤ (q : ℝ) ^ d.toNat := by
    rw [← D.mass a ha]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X) (fun _ _ _ => sq_nonneg _)
  have hfit (ξ) (h : φ ξ ≠ 0) := readWave_fits D v Z s hf.1 ξ h a ha
  cases h : u a <;> simp only [h, Grid.fits, Grid.occ] at hfit
  · trivial
  · change 1 - b ≤ t / m ∧ t / m ≤ 2 + b
    rw [le_div_iff₀ hm, div_le_iff₀ hm]
    exact hbds _ _ fun ξ hξ => ⟨(le_div_iff₀ hm).mp (hfit ξ hξ).1,
      (div_le_iff₀ hm).mp (hfit ξ hξ).2⟩
  · change b / 8 ≤ t / m ∧ t / m ≤ 1 - 3 * b / 4
    rw [le_div_iff₀ hm, div_le_iff₀ hm]
    exact hbds _ _ fun ξ hξ => ⟨(le_div_iff₀ hm).mp (hfit ξ hξ).1,
      (div_le_iff₀ hm).mp (hfit ξ hξ).2⟩
  · change 2 + 3 * b / 4 ≤ t / m
    rw [le_div_iff₀ hm]
    exact (hbds _ ((q : ℝ) ^ d.toNat) fun ξ hξ =>
      ⟨(le_div_iff₀ hm).mp (hfit ξ hξ), hu _⟩).1
  · change t / m ≤ b / 4 ∧ 1 / 32 ≤ t
    rw [div_le_iff₀ hm, and_comm]
    exact hbds _ _ fun ξ hξ => ⟨(hfit ξ hξ).2, (div_le_iff₀ hm).mp (hfit ξ hξ).1⟩
  · change t / m ≤ b / 4 ∧ t ≤ 1 / 16
    rw [div_le_iff₀ hm, ← le_min_iff]
    exact (hbds 0 _ fun ξ hξ => ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _,
      le_min ((div_le_iff₀ hm).mp (hfit ξ hξ).1) (hfit ξ hξ).2⟩).2

lemma weightedTrace_mask (v : Sites d L) (Ω : Region d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L))
    (g : Sites d L → ℝ) (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    Absorb.weightedTrace (rawPair d L l v φ ω) (fun x => g x ^ 2) -
    Absorb.weightedTrace (truncPair d L l v Ω φ ω) (fun x => g x ^ 2) =
    (scalePair (rawPair d L l v φ ω) g hg).localTrace Ωᶜ := by
  classical
  rw [scalePair_localTrace, Absorb.weightedTrace, Absorb.weightedTrace, ← Finset.sum_sub_distrib,
    ← Finset.univ_inter Ωᶜ, ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ Ω <;> simp [truncPair_Γ_apply,rawPair_Γ,h]

/-- The normalization of the lost trace is exactly the same as in Step 2. -/
lemma cubeOcc_mask (D : Grid d L q) {R : ℝ} (hR : 0 < R)
    {a : Sites d L} (ha : a ∈ corners d L q)
    (v : Sites d L) (Ω : Region d L) (φ : TJConf (Sites d L) → ℂ)
    (ω : Sites d L → Label (Sites d L)) :
    let p := rawPair d L l v φ ω
    let t := truncPair d L l v Ω φ ω
    Absorb.cubeOcc t D R a ≤ Absorb.cubeOcc p D R a ∧
    Absorb.weightedTrace p (fun x => D.χ a x ^ 2) -
      Absorb.weightedTrace t (fun x => D.χ a x ^ 2) =
      rhoStarConst d * ((q : ℝ) / R) ^ d.toNat *
        (Absorb.cubeOcc p D R a - Absorb.cubeOcc t D R a) := by
  intro p t
  have hm := cube_mass_pos D hR
  unfold Absorb.cubeOcc
  constructor
  · refine div_le_div_of_nonneg_right (sub_nonneg.mp ?_) hm.le
    unfold p t
    rw [weightedTrace_mask v Ω φ ω _ (D.range a ha)]
    exact Finset.sum_nonneg (fun x _ => Absorb.site_diag_nonneg _ x)
  · rw [← sub_div, mul_div_cancel₀ _ hm.ne']

lemma labelMean_cubeOcc (D : Grid d L q) (J : ℝ) {a : Sites d L}
    (ha : a ∈ corners d L q) (hN : 2 ≤ N)
    (π : Law (Sites d L)) (Z : Region d L) (f : Wave d L) :
    labelMean d L l N π Z f (fun v s ω =>
      Absorb.cubeOcc (rawPair d L l v (readWave d L l N v Z s f) ω) D
        (polaronR d (4 / J)) a) =
      ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) := by
  let c := (rhoStarConst d * width d J q ^ d.toNat)⁻¹
  have e (p : Pair d L) : Absorb.cubeOcc p D (polaronR d (4 / J)) a =
      c * (scalePair p (D.χ a) (D.range a ha)).localTrace Finset.univ := by
    rw [scalePair_localTrace, Absorb.cubeOcc, div_eq_inv_mul]
    rfl
  simp_rw [e]
  rw [labelMean_scale, labelMean_scalePair_rawPair_localTrace hN, weightedOccupation_eq_blockCount,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  unfold Grid.occ c
  rw [div_eq_mul_inv]
  ring

lemma integrable_raw_trace (v : Sites d L) (φ : TJConf (Sites d L) → ℂ)
    (g : Sites d L → ℝ) :
    Integrable (fun ω => spinLabelWeight d L l v φ ω *
      Absorb.weightedTrace (rawPair d L l v φ ω) g)
        (allMeasure (Sites d L) (Sites d L)) := by
  unfold Absorb.weightedTrace
  simp_rw [spinLabelWeight_mul_rawPair_trace]
  exact (integral_labelAmp_holes_expect (l := l) v φ (fun X => ∑ x ∈ X, g x)).1

lemma integrable_raw_localTrace (v : Sites d L) (φ : TJConf (Sites d L) → ℂ)
    (A : Region d L) :
    Integrable (fun ω => spinLabelWeight d L l v φ ω *
      (rawPair d L l v φ ω).localTrace A)
        (allMeasure (Sites d L) (Sites d L)) := by
  simpa only [Absorb.weightedTrace, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem,
    Finset.univ_inter, Pair.localTrace] using
    integrable_raw_trace (l := l) v φ (fun x => if x ∈ A then 1 else 0)

end WeakExchange.Outside
