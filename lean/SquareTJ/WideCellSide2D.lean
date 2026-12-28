-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideCellFull2D
public import SquareTJ.WideCellRead2D
import Mathlib

/-!
# Total price of one side without hot cubes, wide window (`SquareTJ.WideCellSide2D`)

The estimates of Sections 13 and 14 of the three-dimensional case, for the direction and the
one-body factor of the wide window in the plane.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Cell

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.Whitney WeakExchange.Reading
open WeakExchange.GluePrice WeakExchange.HotCubes
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.WideJoin2D SquareTJ.WideCells2D
open SquareTJ.WideFull2D
open HubbardCoexistence HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped BigOperators Matrix InnerProductSpace ComplexConjugate ComplexOrder
open scoped Classical

local instance instDecidableEqSitesWideCellSide2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ τ : ℝ}
  {K : Cells .d2 L R w} {I N H O Q J J' : Region .d2 L} {P : Finset (Region .d2 L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {n : Sites .d2 L → Fin 3 → ℝ} {φ : Sites .d2 L → ℝ} {u : Spinor} {x y z t : Sites .d2 L} {p : Pair .d2 L}

namespace FullCharge
open WeakExchange.FullCharge

/-! ### FullChargeBudget -/

/-- The strip stays outside the sum and is counted once on this side. -/
theorem integral_strip_budget (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (hτ : 0 < τ)
    (hd : 2^kc ∣ L) (η A : ℝ) (q : ℕ) (Q : Region .d2 L) :
    let g := fun ω => R^2 * s.strip ς kc ω +
      s.mass ω * ∑ t ∈ Q, sampleBudget K q I η (ς/16) ζ A (s.pair ω) t
    Integrable g (readMeasure I τ P ι) ∧ (∫ ω, g ω ∂readMeasure I τ P ι) =
      R^2 * (∫ ω, s.strip ς kc ω ∂readMeasure I τ P ι) +
        ∑ t ∈ Q, cubePrice s K q η (ς/16) ζ A t := by
  intro g
  have hs := (strip_integrable (ς := ς) s hτ hd).const_mul (R^2)
  have ht (t) (_ : t ∈ Q) :
      Integrable (fun ω => s.mass ω * sampleBudget K q I η (ς/16) ζ A (s.pair ω) t)
        (readMeasure I τ P ι) := (integral_sampleBudget s K hτ η (ς/16) ζ A q t).1
  simp only [g,Finset.mul_sum]
  refine ⟨hs.add (integrable_finsetSum Q ht),?_⟩
  rw [integral_add hs (integrable_finsetSum Q ht),integral_const_mul,integral_finsetSum Q ht]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun t _ =>
    (integral_sampleBudget s K hτ η (ς/16) ζ A q t).2)

/-! ### FullChargeSide -/

/-- One-sided exterior estimate for a fixed reading. Both pieces use the
same random nonfull set and the same measured pair. -/
theorem mean_cost_le (B : ExteriorBoxes l I) (s : WSide R ζ I τ B.family ι κ)
    (K : Cells .d2 L R w) (H : SpinScales L R w ς ζ η kc)
    (hb : CellBounds L R w ς ζ η μ q kc)
    (hμ : 0 ≤ μ) (hm : |μ-kappaConst .d2| ≤ 1)
    (hζw : ζ*w ≤ 1/100) (hRζ : 2/ζ ≤ R) (hη : η ≤ FullKeepMany.tolerance .d2 (ς/16) ζ)
    (h2q : 2*q < L) (hd : q ∣ L) (hq : 40*w*R ≤ (q:ℝ))
    (hl : w^2 ≤ (l:ℝ)) (hsmall : (2*(l:ℝ)+6)*w ≤ R)
    (ht : ThickBoxes .d2 q Iᶜ)
    (hp : ∀ t : Sites .d2 L, ∀ j : Fin Dim.d2.toNat, ((planes .d2 I (cube q t) j).card:ℝ) ≤ A)
    (hloc : ExceptionMap.Localized R w q O I)
    (hD : deepSites R w ζ I ⊆ layer J J') (he : layer J J' ⊆ Iᶜ)
    (ω : ReadSpace I τ B.family ι) :
    (SpinGrid.law w).mean (fun i =>
      s.cost J J' w ς μ (freeRate .d2 l) kc (SpinGrid.spin w i)
        (s.nonfull K η) (s.mNonfull K η) ω) ≤
      R^2 * s.strip ς kc ω + s.mass ω *
        ∑ t ∈ surfaceCubes .d2 q O, sampleBudget K q I η (ς/16) ζ A (s.pair ω) t := by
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
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun t _ => budget_eq K q I η (ς/16) ζ A (s.pair ω) t)

/-- The integral on one side of the actual two-marginal comparison. -/
def sideIntegral (s : WSide R ζ I τ P ι κ) (K : Cells .d2 L R w) (J J' : Region .d2 L)
    (ς μ η : ℝ) (kc l : ℕ) (i : SpinGrid.Index w) :=
  ∫ ω, s.cost J J' w ς μ (freeRate .d2 l) kc (SpinGrid.spin w i)
    (s.nonfull K η) (s.mNonfull K η) ω ∂readMeasure I τ P ι

/-- Total read-space estimate per side. No integrability premise is needed. -/
theorem mean_integral_cost_le (B : ExteriorBoxes l I) (s : WSide R ζ I τ B.family ι κ)
    (K : Cells .d2 L R w) (H : SpinScales L R w ς ζ η kc)
    (hb : CellBounds L R w ς ζ η μ q kc)
    (hτ : 0 < τ) (hμ : 0 ≤ μ) (hm : |μ-kappaConst .d2| ≤ 1)
    (hζw : ζ*w ≤ 1/100) (hRζ : 2/ζ ≤ R) (hη : η ≤ FullKeepMany.tolerance .d2 (ς/16) ζ)
    (h2q : 2*q < L) (hd : q ∣ L) (hq : 40*w*R ≤ (q:ℝ))
    (hl : w^2 ≤ (l:ℝ)) (hsmall : (2*(l:ℝ)+6)*w ≤ R)
    (ht : ThickBoxes .d2 q Iᶜ)
    (hp : ∀ t : Sites .d2 L, ∀ j : Fin Dim.d2.toNat, ((planes .d2 I (cube q t) j).card:ℝ) ≤ A)
    (hloc : ExceptionMap.Localized R w q O I)
    (hD : deepSites R w ζ I ⊆ layer J J') (he : layer J J' ⊆ Iᶜ) :
    (SpinGrid.law w).mean (sideIntegral s K J J' ς μ η kc l) ≤
      R^2 * (∫ ω, s.strip ς kc ω ∂readMeasure I τ B.family ι) +
        ∑ t ∈ surfaceCubes .d2 q O, cubePrice s K q η (ς/16) ζ A t := by
  obtain ⟨hi,hi'⟩ := integral_strip_budget s K hτ H.divides η A q (surfaceCubes .d2 q O)
  let f (i : SpinGrid.Index w) := s.cost J J' w ς μ (freeRate .d2 l) kc (SpinGrid.spin w i)
    (s.nonfull K η) (s.mNonfull K η)
  exact (mean_integral_le (SpinGrid.law w) f _
    (fun i => cost_integrable s K H hτ (SpinGrid.spin_unit w i) μ (freeRate .d2 l) he)
    hi (mean_cost_le B s K H hb hμ hm hζw hRζ hη h2q hd hq hl hsmall ht hp hloc hD he)).trans_eq hi'

end FullCharge

end SquareTJ.Wide.Cell
