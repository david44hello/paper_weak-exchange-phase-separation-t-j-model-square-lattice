-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.LabelSample
import Mathlib

/-! # The Section 4.3 label law for a single normalized leaf -/

@[expose] public section
noncomputable section
namespace WeakExchange.Outside
open Filter MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped BigOperators Matrix ComplexOrder

variable {d : Dim} {L q l N M : ℕ} [NeZero L] [NeZero N]

variable {J R w b η τ C₂ δ_out δ_β : ℝ} {u : Sites d L → Kind} {f : Wave d L}

def betaMean (l N : ℕ) [NeZero N] (q : ℕ) (π : Law (Sites d L))
    (K : Cells d L R w) (τ η : ℝ) (u : Sites d L → Kind) (f : Wave d L) (a : Sites d L) :=
  let Z := nonVoidZone d L q u
  labelMean d L l N π Z f (betaObs l N K τ η Z f (enlarged d L q a))

lemma betaMean_nonneg (l N : ℕ) [NeZero N] (q : ℕ) (π : Law (Sites d L))
    (K : Cells d L R w) (τ η : ℝ) (u : Sites d L → Kind) (f : Wave d L) (a : Sites d L) :
    0 ≤ betaMean l N q π K τ η u f a := by
  unfold betaMean labelMean Law.mean
  refine Finset.sum_nonneg fun v _ => mul_nonneg (π.nonnegative _) (Finset.sum_nonneg
    fun s _ => integral_nonneg fun ω => mul_nonneg (spinLabelWeight_nonneg ..) ?_)
  unfold betaObs untruncBadCharge
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact add_nonneg zero_le_one (Finset.sum_nonneg fun x _ => Absorb.site_diag_nonneg _ x)
  · exact le_rfl

theorem Sample.spinLabelLaw (D : Grid d L q) (K : Cells d L R w)
    (hJ : 0 < J) (hRJ : R = polaronR d (4 / J)) (hw : 0 < w) (hwR : 1 ≤ w * R)
    (hη : 0 < η) (hN : 2 ≤ N) (hf : D.allowed J b M u f)
    (π : Law (Sites d L)) (X : Sample l N (nonVoidZone d L q u) f) (hx : X.Cubes π D K τ η)
    {B : ℝ} (hout : B ≤ rhoStarConst d * ((q : ℝ) / R) ^ d.toNat * δ_out)
    (hbad : (360 : ℝ) ^ d.toNat * cellBadConst d w (2 * η) * B ≤ δ_β)
    (hbound : ∀ a ∈ corners d L q,
      Absorb.cubeKinetic d R q f a ≤ C₂ * ((q : ℝ) / R) ^ d.toNat * nsq f →
      let Z := nonVoidZone d L q u
      labelMean d L l N π Z f (traceLoss d L l N τ Z f (lossRegion d L q R w a)) ≤ B) :
    Absorb.SpinLabelLaw D (fun _ => K) J b η C₂ 1 δ_out δ_β M u f
      (betaMean l N q π K τ η u f) X.ν X.raw (X.cut τ) := by
  have hR : 0 < R := hRJ.symm ▸ polaronR_pos d (by positivity)
  let Z := nonVoidZone d L q u
  let loss (a) := traceLoss d L l N τ Z f (lossRegion d L q R w a)
  have hbnd (a) (ha : a ∈ corners d L q)
      (hk : Absorb.cubeKinetic d R q f a ≤ C₂ * ((q : ℝ) / R) ^ d.toNat * nsq f) :
      X.avg (loss a) ≤ B :=
    (hx a 1).le.trans (hbound a ha hk)
  refine ⟨fun _ => betaMean_nonneg ..,?_,?_,?_,?_,?_⟩
  · intro i _ a ha
    rw [hRJ]
    exact rawPair_fits_kind D hJ hf ha _ Z _ (X.positive i)
  · intro a ha
    refine le_of_eq ((hx a 0).trans ?_).symm
    change labelMean d L l N π Z f (fun v s ω =>
      Absorb.cubeOcc (rawPair d L l v (readWave d L l N v Z s f) ω) D R a) = _
    rw [hRJ]
    exact labelMean_cubeOcc D J ha hN π Z f
  · intro i _ a ha
    exact cubeOcc_mask (l := l) D hR ha (X.v i) _ _ (X.ω i)
  · intro a ha hk
    have hc := (Finset.mem_filter.mp ha).1
    apply le_of_mul_le_mul_left _ (cube_mass_pos D hR)
    rw [← Law.mean_scale]
    refine le_trans ?_ ((hbnd a hc hk).trans hout)
    exact X.ν.mean_le fun i _ => cubeOcc_loss_le (l := l) D hR hw hc (X.v i)
      (lowExchangeRegion d L l N τ (X.v i) Z (X.s i))
      (readWave d L l N (X.v i) Z (X.s i) f) (X.ω i)
  · intro a ha hk
    have hc := (Finset.mem_filter.mp ha).1
    let c := (360 : ℝ) ^ d.toNat * cellBadConst d w (2 * η)
    have h2η : 0 < 2 * η := by positivity
    have hc0 : 0 ≤ c := mul_nonneg (by positivity)
      (zero_le_one.trans (one_le_cellBadConst d hw.le h2η))
    have ht : X.avg (betaObs l N K τ η Z f (enlarged d L q a)) =
        betaMean l N q π K τ η u f a := hx a 2
    rw [← ht, one_mul]
    refine le_trans ?_ (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left (hbnd a hc hk) hc0).trans hbad))
    unfold Sample.avg
    rw [← Law.mean_scale, ← Law.mean_add]
    refine X.ν.mean_le fun i _ => ?_
    have hu := untruncBadCharge_pointwise_le (l := l) hR hw hwR h2η K (X.v i)
      (lowExchangeRegion d L l N τ (X.v i) Z (X.s i)) (enlarged d L q a)
      (readWave d L l N (X.v i) Z (X.s i) f) (X.ω i)
    dsimp only at hu
    rw [show 2 * η / 2 = η by ring] at hu
    exact hu

/-- The actual phase and spin measurements produce Section 6's law. The displayed
smallness tests involve only scales. They are independent of the state, surface
and extra integrable observations preserved in the same finite sample. -/
theorem measured_spin_law (d : Dim) :
    ∃ C C₀ R₀ : ℝ, 0 < C ∧ 0 < C₀ ∧ 1 ≤ R₀ ∧
    ∀ {L q l N M : ℕ} [NeZero L] [NeZero N] (D : Grid d L q)
      {R w τ J b C₂ η δ_out δ_β : ℝ} {u : Sites d L → Kind} {f : Wave d L},
      D.allowed J b M u f → nsq f = 1 → 2 ≤ N → 1 ≤ l → 2 * l ≤ q → 20 * (2 * l + 2) ≤ L →
      0 < J → R = polaronR d (4 / J) → 0 < w → 1 ≤ w * R → 0 < η →
      0 < τ → R₀ ≤ R → 1 ≤ (q : ℝ) / R → 21 * w * R + (loopLen d.toNat (2*l) : ℝ) ≤ q →
      lossCoeff d C C₀ C₂ R τ l N ≤ rhoStarConst d * δ_out →
      (360 : ℝ) ^ d.toNat * cellBadConst d w (2 * η) *
        (lossCoeff d C C₀ C₂ R τ l N * ((q : ℝ) / R) ^ d.toNat) ≤ δ_β →
      ∀ (K : Cells d L R w) (π : Law (Sites d L)) {ι : Type} [Fintype ι]
        (F : ι → Observable d L N),
        (∀ j, SummableLabel l (nonVoidZone d L q u) f (F j)) →
        ∃ X : Sample l N (nonVoidZone d L q u) f,
          X.Cubes π D K τ η ∧ (∀ j, X.Exact π (F j)) ∧
          Absorb.SpinLabelLaw D (fun _ => K) J b η C₂ 1 δ_out δ_β M u f
            (betaMean l N q π K τ η u f) X.ν X.raw (X.cut τ) := by
  obtain ⟨C,C₀,R₀,hC,hC₀,hR₀,htrace⟩ := traceLoss_budget d
  refine ⟨C,C₀,R₀,hC,hC₀,hR₀,?_⟩
  intro L q l N M _ _ D R w τ J b C₂ η δ_out δ_β u f hf hunit hN hl h2 hL hJ hRJ hw hwR
    hη hτ hR hs hscale hout hbad K π ι _ F hi
  have hr : 0 < R := by linarith
  obtain ⟨X,hx,hF⟩ := sample_with_cubes hN hunit D K hr τ η π _ F hi
  refine ⟨X,hx,hF,X.spinLabelLaw D K hJ hRJ hw hwR hη hN hf π hx ?_ hbad
    (htrace D hf hunit hN hl h2 hL hτ hR hs hscale π)⟩
  exact (mul_le_mul_of_nonneg_right hout (by positivity : 0 ≤ ((q : ℝ) / R) ^ d.toNat)).trans
    (le_of_eq (by ring))

end WeakExchange.Outside
