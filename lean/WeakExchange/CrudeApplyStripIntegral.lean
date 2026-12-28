-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyStripLocal
import Mathlib

/-! # Local kinetic strip plus the exact unfiltered occupation -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply.Strip

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney JointState Reading
open scoped ComplexConjugate Matrix

section Cubes
variable {d : Dim} {L : ℕ} [NeZero L] {W : Region d L}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {τ : ℝ} {P : Finset (Region d L)}
    (s : Side W τ P ι κ)

/-- The quantity q_Q in the hot criterion, without the rescaling R². -/
def qCube (R ζ ς : ℝ) (kc q : ℕ) (z : Sites d L) :=
  ∫ ω, localQ s R ζ ς kc (cube q z) ω ∂readMeasure W τ P ι

lemma qCube_nn (R ζ ς : ℝ) (kc q : ℕ) (z : Sites d L) :
    0 ≤ qCube s R ζ ς kc q z :=
  integral_nonneg fun _ => localQ_nn ..

end Cubes

open HubbardTexture (sq2)

variable {d : Dim} {L : ℕ} [NeZero L] {W : Region d L}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {c : Sites d L → ι} {A : Finset ι}
    {τ : ℝ} {P : Finset (Region d L)}
    (s : Side W τ P ↥A κ) (hc : ∀ y : ↥Wᶜ, (s.cell y).val = c y.val)
    (hE : ∀ x, x ∈ Wᶜ ↔ c x ∈ A)
    {ς : ℝ} (kc : ℕ) (ω : ReadSpace W τ P ↥A)

include hc hE in
lemma vacancies (hτ : 0 < τ) {Y : Region d L} (hy : Y ⊆ Wᶜ) :
    Integrable (fun ω => ∑ x ∈ Y, vacancy s ω x) (readMeasure W τ P ↥A) ∧
    (∫ ω, ∑ x ∈ Y, vacancy s ω x ∂readMeasure W τ P ↥A) = occupation d Y s.wave := by
  have := partialLabelMeasure_sigma W ↥A
  let F (t : ReadOutcome d L τ P) (x : Sites d L) :=
    obs W A (readWave d τ P t s.wave) (fun X g p => ‖field c A X g p x‖^2)
  have hh (t : ReadOutcome d L τ P) (x : Sites d L) (hx : x ∈ Y) :
      Integrable (F t x) (partialLabelMeasure W ↥A) ∧
      (∫ p, F t x p ∂partialLabelMeasure W ↥A) =
        Exclusion.siteWt (readWave d τ P t s.wave) x :=
    site_obs c A hE _ (hy hx)
  have he (ω : ReadSpace W τ P ↥A) : ∑ x ∈ Y, vacancy s ω x = ∑ x ∈ Y, F ω.1 x ω.2 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← site_eq s hc hE ω (hy hx)]
    unfold sectors F obs
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun X _ => ?_
    exact (field_sq c A X _ _ x ((hE _).mp (hy hx))).symm
  simp_rw [he]
  have hi : Integrable (fun ω : ReadSpace W τ P ↥A => ∑ x ∈ Y, F ω.1 x ω.2)
      (readMeasure W τ P ↥A) :=
    integrable_read_prod fun t => integrable_finsetSum _ fun x hx => (hh t x hx).1
  refine ⟨hi,?_⟩
  unfold readMeasure at hi ⊢
  rw [integral_prod _ hi,integral_count,← lemma_8_2_wave_occupation_eq d hτ s.disjoint]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_finsetSum _ (fun x hx => (hh t x hx).1),occupation_eq_sum_siteWt]
  exact Finset.sum_congr rfl fun x hx => (hh t x hx).2

variable {l : ℕ} (hl : 5 ≤ l) (hp : IsCellPartition d l c A)
    (hd : 2^kc ∣ L) (hς : 0 < ς) (hs : ς < 1) (hτ : 0 < τ)

include hc hE hl hp hd hς hs hτ in
theorem integral_strip (Y : Region d L) (ζ R : ℝ) :
    Integrable (fun ω => localStrip s R ζ ς kc ω Y) (readMeasure W τ P ↥A) ∧
    (∫ ω, localStrip s R ζ ς kc ω Y ∂readMeasure W τ P ↥A) +
      occupation d (crudeLayer d W Y (5*ζ*R)) s.wave / R^2 =
      qOn W c A Y ς ζ R kc τ P s.wave := by
  obtain ⟨hi,he⟩ := integral_localQ s hc hE kc hl hp hd hς hs Y ζ R
  obtain ⟨hm,hme⟩ := vacancies s hc hE hτ (crudeLayer_subset_compl W Y (5*ζ*R))
  have h : Integrable (fun ω => localStrip s R ζ ς kc ω Y) (readMeasure W τ P ↥A) := by
    have h' := hi.sub (hm.div_const (R^2))
    simpa only [Pi.sub_def,localQ,add_sub_cancel_right] using h'
  refine ⟨h,?_⟩
  unfold localQ at he
  rw [integral_add h (hm.div_const (R^2)), integral_div, hme] at he
  exact he

include hc hE hl hp hd hς hs hτ in
theorem integral_univ (ζ R : ℝ) :
    Integrable (s.strip R ζ ς kc) (readMeasure W τ P ↥A) ∧
    (∫ ω, s.strip R ζ ς kc ω ∂readMeasure W τ P ↥A) +
      occupation d (crudeLayer d W Finset.univ (5*ζ*R)) s.wave / R^2 =
      qOn W c A Finset.univ ς ζ R kc τ P s.wave := by
  simpa only [localStrip_univ] using integral_strip s hc hE kc hl hp hd hς hs hτ
    Finset.univ ζ R

include hc hE hl hp hd hς hs in
theorem qCube_eq (ζ R : ℝ) (q : ℕ) (z : Sites d L) :
    qCube s R ζ ς kc q z = qOn W c A (cube q z) ς ζ R kc τ P s.wave :=
  (integral_localQ s hc hE kc hl hp hd hς hs (cube q z) ζ R).2

include hc hE hl hp hd hς hs hτ in
theorem qCube_strip (ζ R : ℝ) (q : ℕ) (z : Sites d L) :
    qCube s R ζ ς kc q z =
      (∫ ω, localStrip s R ζ ς kc ω (cube q z) ∂readMeasure W τ P ↥A) +
        occupation d (crudeLayer d W (cube q z) (5*ζ*R)) s.wave / R^2 :=
  (qCube_eq s hc hE kc hl hp hd hς hs ζ R q z).trans
    (integral_strip s hc hE kc hl hp hd hς hs hτ (cube q z) ζ R).2.symm

end WeakExchange.CrudeApply.Strip
