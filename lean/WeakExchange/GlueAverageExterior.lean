-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageSupport
public import WeakExchange.GlueAverageReference
import Mathlib

/-! # Transfer to the particular observables in Exterior.Comparison -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open CellSurface Absorb GluePrice

variable {d : Dim} {L q p l N : ℕ} [NeZero L] [NeZero N]
    {R w J m ε P ξ b η τ C₁ C₂ Cw : ℝ}

/-- The local estimates supply two translation-averaged charges and an
upper bound for the joint trial. All geometry, the reference energy, and
the change of pressure are accounted for separately. In the degenerate
cases no local estimate is required. -/
theorem exterior (hq : 2 ≤ q) (hp : CellParams L p l) (hd : q ∣ L) (hL : 2*q < L)
    (he : IsEvenTorusSize L) (hJ : 0 < J) (hr : R = polaronR d (4/J))
    (hR : 1 ≤ R) (hw : 4 ≤ w) (hl : (l:ℝ) ≤ R) (hs : 1000*w ≤ (q:ℝ)/R)
    (hbig : 2*bondBudget d*w ≤ R) (hε : 0 ≤ ε) (hξ : 0 < ξ) (hε' : ε ≤ ξ/2)
    (hP : pL d J m L ≤ tolerance d w) (hlimit : pL d J m L ≤ P + ξ/2)
    (hsea : seaBulkDefect d L R (R^2*m) ≤ tolerance d w)
    (hb : 0 < b) (K : Cells d L R w) (u : Sites d L → Kind) (r : ℕ)
    {f g : Wave d L} (hf : nsq f = 1) (hn : nsq g = 1)
    (hg : surfaceEnergy d R (R^2*m) Finset.univ g ≤
      (-pL d J m L + ε) * vol d R (Finset.univ : Region d L))
    (hpay :
      let O := outerRegion d L q u r
      let E := Exterior.empty q l N K τ η u f
      let γ := stateGamma d R C₂ q (Exterior.beta q l N K τ η u f) f
      O.Nonempty → (Oᶜ).Nonempty →
      ∃ (νe νb a a' : ℝ) (F G : Draw d L q p l → Sites d L → ℝ),
        νe ≤ 16*b ∧ Cw*νb ≤ 1/w ∧ a+a'+1 ≤ C₁ ∧
        avg hq F ≤ firstPrice q R w a C₁ Cw O E γ ∧
        avg hq G ≤ secondPrice q R w a' C₁ Cw νe νb O ∧
        ∀ z, 0 < (draws d L hq p l).weight z → ∀ t,
          (-pL d J m L) * vol d R (Finset.univ : Region d L) ≤
            jointPrice R (R^2*m) (left O z) (right (gap R w) O z) f (shift t g) (F z t) (G z t)) :
    Exterior.Comparison q l N K b η τ C₁ C₂ Cw (R^2*m) P ξ u f r
      (Exterior.law hq p l (outerRegion d L q u r)) := by
  let O := outerRegion d L q u r
  have hR' : 0 < R := by linarith
  have hw' : 0 < w := by linarith
  by_cases ho : O.Nonempty ∧ (Oᶜ).Nonempty
  · obtain ⟨νe,νb,a,a',F,G,hνe,hνb,hc,hF,hG,htrial⟩ := hpay ho.1 ho.2
    refine ⟨νe,νb,hνe,hνb,change_pressure hR' (half_pos hξ).le hlimit
      (by linarith : ε + ξ/2 ≤ ξ) ?_⟩
    have hS : outerCorners d L q u r ⊆ corners d L q := Finset.filter_subset _ _
    exact finite_glue hq hp hd hL hR hw hl hs hbig hε hP hsea hS hn hg hc hF hG htrial
  · have hcase : O = ∅ ∨ O = Finset.univ := by
      rcases not_and_or.mp ho with h|h
      · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp h)
      · right
        apply compl_injective
        rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.compl_univ]
    refine ⟨0,0,by positivity,by rw [mul_zero]; positivity,
      change_pressure hR' (half_pos hξ).le hlimit (by linarith : ε + ξ/2 ≤ ξ) ?_⟩
    exact constant_glue hq hp he hJ hr hf hε m w C₁ Cw _ _ hcase

end WeakExchange.GlueAverage
