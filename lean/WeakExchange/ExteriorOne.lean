-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExteriorInvariance
import Mathlib

/-! # The one-body collar from individual replacements at the actual radius -/

@[expose] public section
noncomputable section
namespace WeakExchange.Exterior
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w A C₂ : ℝ}
  {u : Sites d L → Kind} {f : Wave d L}

variable {ι : Type} [Fintype ι] {ν : Law ι} {p t : ι → Pair d L}
  {β : Sites d L → ℝ} {J b η e₁ e₂ : ℝ}

lemma lower_threshold (D : Grid d L q) (K : Cells d L R w) (hR : 0 < R)
    (h : SpinLabelLaw D (fun _ => K) J b η (C₂+1) 1 e₁ e₂ M u f β ν p t) :
    SpinLabelLaw D (fun _ => K) J b η C₂ 1 e₁ e₂ M u f β ν p t := by
  have hle : C₂ * ((q:ℝ)/R)^d.toNat * nsq f ≤
      (C₂+1) * ((q:ℝ)/R)^d.toNat * nsq f :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity)) (nsq_nonneg _)
  exact ⟨h.beta_nonneg,h.raw_fits,h.mean_occ_le,h.trunc_le_raw,
    fun a ha hk => h.outside_le a ha (hk.trans hle),
    fun a ha hk => h.beta_le a ha (hk.trans hle)⟩

lemma swap {α : Type} [Fintype α] (ν : Law ι) (π : Law α) (g : ι → α → ℝ) :
    ν.mean (fun i => π.mean (g i)) = π.mean (fun j => ν.mean fun i => g i j) := by
  simp only [Law.mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

def Price (W : Window) (π : Law (Region d L)) (ν : Law ι) (t : ι → Pair d L)
    (R μ ε ξ : ℝ) (fee : ℝ) : Prop :=
  ∃ z : ι → Region d L → Pair d L,
    (∀ i, 0 < ν.weight i → ∀ I, 0 < π.weight I → Pair.preserves R (t i) (z i I) Iᶜ) ∧
    π.mean (fun I => ν.mean (fun i => (z i I).excess W R μ Finset.univ)) ≤
      π.mean (fun I => ν.mean (fun i => (t i).excess W R μ Iᶜ + ε*(t i).q W R Iᶜ)) +
        fee + ξ * vol d R (Finset.univ : Region d L)

set_option maxHeartbeats 800000 in
/-- The extra unit of energy threshold accounts for an uncapped state charge.
Occupancy is compared before hot truncation and the final price uses the
original truncated pair, as required by Step 2. -/
theorem price_from_replacement (d : Dim) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∀ {ι : Type} [Fintype ι] {L q M r : ℕ} [NeZero L] (D : Grid d L q)
      {R w J b μ η C₁ C₂ Cw ε ξ e₁ e₂ : ℝ} {u : Sites d L → Kind} {f : Wave d L}
      {β : Sites d L → ℝ} {ν : Law ι} {p t : ι → Pair d L}
      (K : Cells d L R w) (W : Window) (π : Law (Region d L)),
      0 < R → 1 ≤ w → 42*w*R ≤ (q:ℝ) → 0 ≤ b → 0 ≤ η → η ≤ b → e₁ ≤ b →
      0 ≤ C₁ → 0 ≤ Cw → 0 ≤ ε → 10 ≤ r → r+10 ≤ M →
      D.allowed J b M u f → nsq f = 1 →
      SpinLabelLaw D (fun _ => K) J b η (C₂+1) 1 e₁ e₂ M u f β ν p t →
      let O := outerRegion d L q u r
      let S := collarBoundary d q O
      let U := hotCore d L q M R C₂ u f r
      let P := fun i => kept q U (t i)
      let g := pairedCharge d W (fun _ => K) η C₂ q ν t β f
      (∀ i, Pair.Replacement W K μ η C₁ C₂ Cw ε ξ q O π.complRegion (P i)) →
      Price W π ν P R μ ε ξ
        (collarPayment d ((q:ℝ)/R) w b (C₁*(1+B)) (C₁*C*3^d.toNat+Cw) S g) := by
  obtain ⟨B,C,hB,hC,hmain⟩ := one_collar d
  refine ⟨B,C,hB,hC,?_⟩
  intro ι _ L q M r _ D R w J b μ η C₁ C₂ Cw ε ξ e₁ e₂ u f β ν p t K W π
    hR hw h42 hb hη he hb' hC₁ hCw hε hr hrM hf hu hσ O S U P g hrep
  let γ := stateGamma d R C₂ q β f
  let s := (q:ℝ)/R
  let loss (i : ι) (a : Sites d L) := cubeOcc (p i) D R a - cubeOcc (t i) D R a
  have hw0 : 0 < w := by linarith
  have hw3 : w ≤ 3*s := by
    have h : 42*w ≤ s := (le_div_iff₀ hR).mpr h42
    linarith
  have hn (a) : 0 ≤ γ a := add_nonneg (hσ.beta_nonneg a) (le_max_left _ _)
  have heq (a) (ha : a ∈ S) (i : ι) :=
    boundary_invariant (M := M) (C₂ := C₂) (f := f) D hr hR hw0 h42 ha K W η (t i)
  have hfit (i) (hi : 0 < ν.weight i) (a) (ha : a ∈ S) :
      0 ≤ loss i a ∧ 1-b-loss i a ≤ (P i).cubeOcc D R a := by
    have hc := collarBoundary_subset_corners D.divides O ha
    have hfull := full_near_collarBoundary D hr hrM hf ha (mem_neighborhood_self q 2 a)
    have hraw := hσ.raw_fits i hi a hc
    rw [hfull] at hraw
    refine ⟨sub_nonneg.mpr (hσ.trunc_le_raw i hi a hc).1,?_⟩
    change 1-b-(cubeOcc (p i) D R a - cubeOcc (t i) D R a) ≤ cubeOcc (P i) D R a
    have heq' : cubeOcc (P i) D R a = cubeOcc (t i) D R a := (heq a ha i).1
    rw [heq']
    have : 1-b ≤ cubeOcc (p i) D R a := hraw.1
    linarith
  have hmean (a) (ha : a ∈ S) (hγ : γ a < s^d.toNat) : ν.mean (fun i => loss i a) ≤ b := by
    have hc := collarBoundary_subset_corners D.divides O ha
    have hfull := full_near_collarBoundary D hr hrM hf ha (mem_neighborhood_self q 2 a)
    have hin := (collarBoundary_outerRegion_dist D.positive D.divides u (by omega) ha).1
    have ha' : a ∈ active d L q M u := mem_active_iff.mpr
      ⟨hc,by simp [hfull],withinDist_mono (by omega : r+4 ≤ M) hin⟩
    refine (hσ.outside_le a ha' ?_).trans hb'
    unfold γ stateGamma s at hγ
    rw [hu,mul_one] at hγ ⊢
    linarith [hσ.beta_nonneg a, le_max_right 0
      (cubeKinetic d R q f a - C₂ * ((q:ℝ)/R)^d.toNat)]
  obtain ⟨z,hz,_,hprice⟩ := hmain ν D K W P b μ η C₁ C₂ Cw ε ξ γ loss O π.complRegion
    hR hw hw3 hb hη he hC₁ hCw hε hn hrep hfit hmean
  have heqg (a) (ha : a ∈ S) : K.pairedCharge W ν P η C₂ q γ a = g a := by
    unfold g pairedCharge Cells.pairedCharge
    simp only [hu,mul_one]
    refine congrArg₂ (· + ·) rfl ?_
    apply congrArg ν.mean
    exact funext fun i => congrArg₂ min (heq a ha i).2 rfl
  have heqpay : collarPayment d s w b (C₁*(1+B)) (C₁*C*3^d.toNat+Cw) S
      (K.pairedCharge W ν P η C₂ q γ) =
      collarPayment d s w b (C₁*(1+B)) (C₁*C*3^d.toNat+Cw) S g := by
    unfold collarPayment
    rw [Finset.sum_congr rfl heqg]
  refine ⟨fun i I => z i Iᶜ,fun i _ I hI => (hz i Iᶜ (by simpa [Law.complRegion] using hI)).1,?_⟩
  rw [swap,swap ν π.complRegion] at hprice
  unfold s S collarBoundary at heqpay
  unfold neighborCover at hprice
  rw [Law.mean_complRegion,Law.mean_complRegion,heqpay,add_right_comm] at hprice
  exact hprice

end WeakExchange.Exterior
