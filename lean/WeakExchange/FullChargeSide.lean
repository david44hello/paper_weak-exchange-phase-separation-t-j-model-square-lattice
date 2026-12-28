-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullChargeBudget
import Mathlib

/-! # Total exterior cost, averaged over one shared direction grid -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullCharge
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ς ζ η μ τ : ℝ}
  {K : Cells d L R w} {I : Region d L} {P : Finset (Region d L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {x z : Sites d L} {p : Pair d L} {u : Spinor}

open MeasureTheory

variable {O J J' : Region d L}

/-- One-sided exterior estimate for a fixed reading. Both pieces use the
same random nonfull set and the same measured pair. -/
theorem mean_cost_le (B : ExteriorBoxes l I) (s : Side I τ B.family ι κ)
    (K : Cells d L R w) (H : SpinScales d L R w ς ζ η kc)
    (hb : CellBounds d L R w ς ζ η μ q kc)
    (hμ : 0 ≤ μ) (hm : |μ-kappaConst d| ≤ 1)
    (hζw : ζ*w ≤ 1/100) (hRζ : 2/ζ ≤ R) (hη : η ≤ FullKeepMany.tolerance d ς ζ)
    (h2q : 2*q < L) (hd : q ∣ L) (hq : 40*w*R ≤ (q:ℝ))
    (hl : w^2 ≤ (l:ℝ)) (hsmall : (2*(l:ℝ)+6)*w ≤ R)
    (ht : ThickBoxes d q Iᶜ)
    (hp : ∀ t : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q t) j).card:ℝ) ≤ A)
    (hloc : ExceptionMap.Localized R w q O I)
    (hD : deepSites R w ζ I ⊆ layer J J') (he : layer J J' ⊆ Iᶜ)
    (ω : ReadSpace I τ B.family ι) :
    (SpinGrid.law w).mean (fun i =>
      s.cost J J' R w ς μ (freeRate d l) kc (SpinGrid.spin w i)
        (s.nonfull K η) (s.mNonfull K η) ω) ≤
      R^2 * s.strip R ζ ς kc ω + s.mass ω *
        ∑ t ∈ surfaceCubes d q O, sampleBudget K q I η ς ζ A (s.pair ω) t := by
  have hr : 2 ≤ R := by
    have hz : ζ ≤ 1 := by nlinarith only [H.hw,H.hζ,hζw]
    have hh := (div_le_iff₀ H.hζ).mp hRζ
    linarith only [hh,mul_le_mul_of_nonneg_left hz (zero_le_one.trans H.hR)]
  have h6 : 6*w*R ≤ (q:ℝ) := by linarith only [hq,Nat.cast_nonneg (α := ℝ) q]
  have hf := mean_full_le_surface s K hr H.hw hq h2q ht
    (FullKeepMany.tolerance_spec hη).1 hb hp hloc ω l
  have h := (SpinGrid.law w).mean_le fun i _ =>
    FullKeepMany.exterior_cost B s K H (SpinGrid.spin_unit w i) hμ hm hζw hRζ hη h2q hd
      h6 hl hsmall hp O hloc J J' hD he ω
  rw [Law.mean_add,Law.mean_const,Law.mean_add,Law.mean_const] at h
  refine h.trans (add_le_add le_rfl ((add_le_add hf le_rfl).trans_eq ?_))
  rw [← mul_add,← Finset.sum_add_distrib]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun t _ => budget_eq K q I η ς ζ A (s.pair ω) t)

/-- The integral on one side of the actual two-marginal comparison. -/
def sideIntegral (s : Side I τ P ι κ) (K : Cells d L R w) (J J' : Region d L)
    (ς μ η : ℝ) (kc l : ℕ) (i : SpinGrid.Index w) :=
  ∫ ω, s.cost J J' R w ς μ (freeRate d l) kc (SpinGrid.spin w i)
    (s.nonfull K η) (s.mNonfull K η) ω ∂readMeasure I τ P ι

/-- Total read-space estimate per side. No integrability premise is needed. -/
theorem mean_integral_cost_le (B : ExteriorBoxes l I) (s : Side I τ B.family ι κ)
    (K : Cells d L R w) (H : SpinScales d L R w ς ζ η kc)
    (hb : CellBounds d L R w ς ζ η μ q kc)
    (hτ : 0 < τ) (hμ : 0 ≤ μ) (hm : |μ-kappaConst d| ≤ 1)
    (hζw : ζ*w ≤ 1/100) (hRζ : 2/ζ ≤ R) (hη : η ≤ FullKeepMany.tolerance d ς ζ)
    (h2q : 2*q < L) (hd : q ∣ L) (hq : 40*w*R ≤ (q:ℝ))
    (hl : w^2 ≤ (l:ℝ)) (hsmall : (2*(l:ℝ)+6)*w ≤ R)
    (ht : ThickBoxes d q Iᶜ)
    (hp : ∀ t : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q t) j).card:ℝ) ≤ A)
    (hloc : ExceptionMap.Localized R w q O I)
    (hD : deepSites R w ζ I ⊆ layer J J') (he : layer J J' ⊆ Iᶜ) :
    (SpinGrid.law w).mean (sideIntegral s K J J' ς μ η kc l) ≤
      R^2 * (∫ ω, s.strip R ζ ς kc ω ∂readMeasure I τ B.family ι) +
        ∑ t ∈ surfaceCubes d q O, cubePrice s K q η ς ζ A t := by
  obtain ⟨hi,hi'⟩ := integral_strip_budget s K hτ H.hς H.divides η ζ A q (surfaceCubes d q O)
  let f (i : SpinGrid.Index w) := s.cost J J' R w ς μ (freeRate d l) kc (SpinGrid.spin w i)
    (s.nonfull K η) (s.mNonfull K η)
  exact (mean_integral_le (SpinGrid.law w) f _
    (fun i => cost_integrable s K H hτ (SpinGrid.spin_unit w i) μ (freeRate d l) he)
    hi (mean_cost_le B s K H hb hμ hm hζw hRζ hη h2q hd hq hl hsmall ht hp hloc hD he)).trans_eq hi'

end WeakExchange.FullCharge
