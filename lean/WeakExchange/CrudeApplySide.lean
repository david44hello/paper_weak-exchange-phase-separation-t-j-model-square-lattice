-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CrudeApplyObs
public import WeakExchange.CrudeApplyHot
import Mathlib

/-! # The primary cube price as an integral on JointState.Side -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney JointState Reading WeakExchange.Geometry
open scoped ComplexConjugate

variable {d : Dim} {L kc l : ℕ} [NeZero L] {ς : ℝ} {I : Region d L}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]


def measured (I : Region d L) (c : Sites d L → ι) (A : Finset ι)
    (Y : Region d L) (ς ζ R : ℝ) (kc : ℕ) (ψ : State d L κ) (ω : ↥A → Label ↥Iᶜ) : ℝ :=
  (∑ e ∈ nearSurfaceBonds d L I Y (4 * ζ * R),
    obs I A ψ (fun X g p => tex c A I ς kc X g p e.1 e.2) ω) +
  (∑ e ∈ boundaryBondsIn d L I Y,
    obs I A ψ (fun X g p => face c A X g p e.1 e.2) ω) +
  (∑ x ∈ crudeLayer d I Y (5 * ζ * R),
    obs I A ψ (fun X g p => ‖field c A X g p x‖^2) ω) / R^2

variable {c : Sites d L → ι} {A : Finset ι}
    (hE : ∀ x, x ∈ Iᶜ ↔ c x ∈ A) (hl : 5 ≤ l) (hp : IsCellPartition d l c A)
    (hd : 2^kc ∣ L)

include hE hl hp hd in
theorem measured_integral (Y : Region d L) (ς ζ R : ℝ) (ψ : State d L κ) :
    Integrable (measured I c A Y ς ζ R kc ψ) (partialLabelMeasure I ↥A) ∧
    (∫ ω, measured I c A Y ς ζ R kc ψ ω ∂partialLabelMeasure I ↥A) =
      singleQ I c A Y ς ζ R kc ψ := by
  have ht (e : Sites d L × Sites d L) :=
    obs_total A I ψ (fun X g p => tex c A I ς kc X g p e.1 e.2)
      (fun X g _ => tex_lift c A hE hd ς X g e.1 e.2)
  have hb (e) (he : e ∈ boundaryBondsIn d L I Y) :
      let F := obs I A ψ (fun X g p => face c A X g p e.1 e.2)
      Integrable F (partialLabelMeasure I ↥A) ∧
        (∫ ω, F ω ∂partialLabelMeasure I ↥A) = edge c A ψ e.1 e.2 := by
    obtain ⟨hxy,ha⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    exact face_obs c A hE ψ hl hp hx hy ha
  have hm (x) (hx : x ∈ crudeLayer d I Y (5*ζ*R)) :=
    site_obs c A hE ψ (crudeLayer_subset_compl I Y _ hx)
  have it := integrable_finsetSum (nearSurfaceBonds d L I Y (4*ζ*R)) fun e _ => (ht e).1
  have ib := integrable_finsetSum _ fun e he => (hb e he).1
  have im := integrable_finsetSum _ fun x hx => (hm x hx).1
  unfold measured
  refine ⟨(it.add ib).add (im.div_const _),?_⟩
  refine (integral_add' (it.add ib) (im.div_const (R^2))).trans ?_
  rw [integral_add' it ib,
    integral_div, integral_finsetSum _ (fun e _ => (ht e).1),
    integral_finsetSum _ (fun e he => (hb e he).1),
    integral_finsetSum _ (fun x hx => (hm x hx).1)]
  unfold singleQ
  rw [occupation_eq_sum_siteWt]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ => (ht e).2)
    (Finset.sum_congr rfl fun e he => (hb e he).2))
    (congrArg (· / R^2) (Finset.sum_congr rfl fun x hx => (hm x hx).2))

def readQ (I : Region d L) (c : Sites d L → ι) (A : Finset ι)
    (Y : Region d L) (ς ζ R : ℝ) (kc : ℕ) {τ : ℝ} {P : Finset (Region d L)}
    (ψ : State d L κ) (ω : ReadSpace I τ P ↥A) :=
  measured I c A Y ς ζ R kc (readWave d τ P ω.1 ψ) ω.2

include hE hl hp hd in
theorem readQ_integral (Y : Region d L) (ς ζ R τ : ℝ) (P : Finset (Region d L))
    (ψ : State d L κ) :
    Integrable (readQ I c A Y ς ζ R kc ψ) (readMeasure I τ P ↥A) ∧
    (∫ ω, readQ I c A Y ς ζ R kc ψ ω ∂readMeasure I τ P ↥A) =
      qOn I c A Y ς ζ R kc τ P ψ := by
  have := partialLabelMeasure_sigma I ↥A
  have h (s) := measured_integral hE hl hp hd Y ς ζ R (readWave d τ P s ψ)
  have hi : Integrable (readQ I c A Y ς ζ R kc ψ) (readMeasure I τ P ↥A) :=
    integrable_read_prod fun s => (h s).1
  refine ⟨hi,?_⟩
  unfold readMeasure at hi ⊢
  rw [integral_prod _ hi,integral_count]
  exact Finset.sum_congr rfl fun s _ => (h s).2

end WeakExchange.CrudeApply
